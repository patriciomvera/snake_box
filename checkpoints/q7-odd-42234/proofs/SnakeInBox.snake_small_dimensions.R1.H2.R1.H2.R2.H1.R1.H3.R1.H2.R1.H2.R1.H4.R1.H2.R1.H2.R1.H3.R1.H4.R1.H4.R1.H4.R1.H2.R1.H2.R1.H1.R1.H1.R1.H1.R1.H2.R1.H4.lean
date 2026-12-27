import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 62129856929871) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 16107217008) (lf 11476983971) (lf 11476983971)) (lf 864795044787617948) (lf 414377900465750036)) (node (node (lf 647199) (lf 132507057660081) (lf 647199) (lf 647199)) (node (lf 128104984289417) (lf 1187964) (lf 128104984289417) (lf 128104984289417)) (lf 141300197728441) (lf 68725718605853)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 123709890961569)) (node (node (lf 14832345237) (lf 3211591) (lf 14832345237) (lf 14832345237)) (lf 104465886920854) (lf 8707854109071898132676) (lf 57731139051561))) (node (node (node (lf 73733) (lf 110621361578709332299202606) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 12886007872) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 6510288969)) (node (node (lf 401425) (lf 8389492828) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 139648178307096) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 123160135041180)) (node (node (lf 88520954912905) (lf 3195163) (lf 88520954912905) (lf 88520954912905)) (node (lf 91880723694654925561987088) (lf 123159932829786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668971721) (lf 7181459523)) (node (node (lf 10805829783) (lf 3162463) (lf 10805829783) (lf 10805829783)) (lf 106115288719529) (lf 13893198023) (lf 61030211084363))) (node (node (node (lf 1630343) (lf 140203773452495) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 16107233392) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 123709622395033)) (node (node (lf 10403094675) (lf 140754603065566) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 109963377180726) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 8523604047)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827497320592) (lf 1015908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113813212455107) (lf 61029808136231)) (node (node (lf 53330676293661) (lf 1105925) (lf 53330676293661) (lf 53330676293661)) (lf 2287666513556575436826) (lf 101553901283135817486237712) (lf 130857723322570))) (node (node (node (lf 630829) (lf 508967238012370992) (lf 630829) (lf 630829)) (node (lf 3837174991453258285064) (lf 13422960712) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738221944865) (lf 121510733373595)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6912794691) (lf 53332555735073)) (node (node (lf 1946378261) (lf 3178809) (lf 1946378261) (lf 1946378261)) (lf 34638307680279) (lf 5436448837) (lf 1908841)) (node (node (lf 8264866511433774596240) (lf 12885991488) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026797) (lf 6107603027) (lf 62129722662957)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856897071) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 17046741118) (lf 55528357404707) (lf 55528357404707)) (lf 35738356244511) (lf 6376022039)) (node (node (lf 1433745) (lf 141303419117745) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 100065759117336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197695649) (lf 68725987057741)) (node (node (lf 18143619768329) (lf 3260687) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (lf 3837319124235667931144) (lf 8302034753247350751392)) (node (node (lf 2214846491) (lf 3195211) (lf 2214846491) (lf 2214846491)) (lf 4362543159) (lf 6376005711) (lf 7047028777))) (node (node (node (lf 1122437) (lf 132507192090831) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 1106004) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405495) (lf 5973286937)) (node (node (lf 1450129) (lf 68726725247036) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 109962437656616) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 7969714099905612644488) (lf 3211553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97318524526761) (lf 131956025983066) (lf 97318524526761) (lf 97318524526761)) (lf 7969930299079227113608) (lf 55531981545509)) (node (node (lf 12819095707) (lf 3342697) (lf 12819095707) (lf 12819095707)) (lf 12953526425) (lf 16040714439) (lf 59930564976683))) (node (node (node (lf 79791760533807327459983364) (lf 8855513644349823500462) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084410014100092207262) (lf 123159866572952)) (node (node (lf 46730922074131) (lf 140203706269886) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 12214632502) (lf 7315234853) (lf 7315234853)) (lf 97926681079912863791333380) (lf 140202833862875)) (node (node (lf 102814874558611) (lf 3244331) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840803) (lf 15436054630) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 495453140528185382)) (node (node (lf 87046201075363972919820304) (lf 1187845) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 270248416591036442) (lf 132505178595533) (lf 130857655943338))) (node (node (node (lf 1679505) (lf 132507192107217) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 14630920282) (lf 92919941079177) (lf 92919941079177)) (lf 292768064398032928) (lf 999920078253801626)) (node (node (lf 2080563219) (lf 3326211) (lf 2080563219) (lf 2080563219)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 436900846807679008)) (node (node (lf 4093911069) (lf 3195197) (lf 4093911069) (lf 4093911069)) (lf 279253966913945622) (lf 7315497029) (lf 57731273498665)) (node (node (lf 1335331) (lf 1089620) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 680003) (lf 68726792429613)))) (node (node (node (node (lf 1204359) (lf 61030076833871) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 1187975) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 51682952757270)) (node (node (lf 1695879) (lf 9445818464107209818288) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 10201235480) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545760) (lf 105180088500219139439820828)) (node (node (lf 3246879176145877778452) (lf 3195157) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 1450033) (lf 14630469716) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 3178833) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 7449731147) (lf 128108608430249))) (node (node (node (lf 1105927) (lf 132507192058031) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 15033491552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372719) (lf 53332287332377)) (node (node (lf 1812111379) (lf 8523726910) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 11275108392) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624729795) (lf 6510338079)) (node (node (lf 7969822190145161560200) (lf 3178789) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849705) (lf 126458870415456) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 486445941139456068)) (node (node (lf 14966841503) (lf 3162479) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 53331750412361) (lf 4058770143806306730026))) (node (node (node (lf 7379382255801213173892) (lf 1974385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588483047582) (lf 51133398278219)) (node (node (lf 10182981046450943836164) (lf 141303419248833) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11611234469) (lf 12214829110) (lf 11611234469) (lf 11611234469)) (lf 112163408068740) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 3211569) (lf 120407194820755) (lf 120407194820755)) (node (lf 12684927125) (lf 139653681234026) (lf 12684927125) (lf 12684927125)) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 106113677910169) (lf 10201636888) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 123709085556937) (lf 62129722712109))) (node (node (node (lf 1417373) (lf 132507192074417) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 1187940) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421857) (lf 53332555817045)) (node (node (lf 87421443301523) (lf 3227913) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 123158187999296) (lf 7449468971) (lf 7449468971)) (lf 1035937878814244998) (lf 141302345490653)) (node (node (lf 6241624093) (lf 3309887) (lf 6241624093) (lf 6241624093)) (lf 105015777091751) (lf 14832738507) (lf 7047274569)) (node (node (lf 6644080675) (lf 15033475168) (lf 6644080675) (lf 6644080675)) (lf 11658900734477227884572) (lf 51132995625029) (lf 132507057873069)))) (node (node (node (node (lf 1597587) (lf 69826438291535) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 12214919222) (lf 774711505958748292) (lf 774711505958748292)) (lf 34638576148511) (lf 6510288981)) (node (node (lf 927837191354318982) (lf 811059) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 126454038577176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 123709890977949)) (node (node (lf 88520954929301) (lf 3227927) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 15704342612) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906183) (lf 6778806307)) (node (node (lf 6375596055) (lf 3178845) (lf 6375596055) (lf 6375596055)) (lf 11511056563710617518104) (lf 14027448523) (lf 128108541313192))) (node (node (node (lf 581639) (lf 131407411994831) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 15436144742) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 6510288969)) (node (node (lf 5570224147) (lf 141304358887647) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 11275305000) (lf 3288703019) (lf 3288703019)) (lf 55530236715075) (lf 8523604059)) (node (node (lf 32437673615379) (lf 3326245) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607917) (lf 139653010145376) (lf 132504104607917) (lf 132504104607917)) (lf 58829979607107) (lf 486445941139210276)) (node (node (lf 53328528793625) (lf 3342703) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487979) (lf 62127843418185) (lf 131407546245323))) (node (node (node (lf 630801) (lf 62129856716849) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 12483436602) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260897) (lf 414381199000682522)) (node (node (lf 702645114753925252) (lf 141303352131776) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685025453) (lf 12482936890) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 1144036915530023070)) (node (node (lf 981871590655615122) (lf 3195187) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442385556) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 123705863938201) (lf 12214902838) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 8265082710607389065360) (lf 68726792478797))) (node (node (node (lf 253969) (lf 132507057856721) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 15704662122) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 51133398294605)) (node (node (lf 711652314142883974) (lf 3195149) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4058562945784431853606) (lf 131954281152576) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 48933166964805) (lf 141302345490641)) (node (node (lf 14832345243) (lf 3227973) (lf 14832345243) (lf 14832345243)) (lf 104465954168998) (lf 15906513101) (lf 62129454227529)) (node (node (lf 6644129827) (lf 15436128358) (lf 6644129827) (lf 6644129827)) (lf 12685107373) (lf 51132995510293) (lf 131957301805228))))) (node (node (node (node (node (lf 286739) (lf 62129856929839) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 1015813) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 414379549934518292)) (node (node (lf 647215) (lf 141303419314385) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557105825) (lf 53332555767885)) (node (node (lf 18143619768341) (lf 3162383) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (lf 48933703852041) (lf 141302345474257)) (node (node (lf 14832607389) (lf 3227975) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 1695823) (lf 7584161865))) (node (node (node (lf 172037) (lf 110621361574202983892762670) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 13422362631) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 794713)) (node (node (lf 663569) (lf 8389492796) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 100066832859176) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 1826911)) (node (node (lf 119307817394325) (lf 3244315) (lf 119307817394325) (lf 119307817394325)) (node (lf 91882494582086001678942224) (lf 14630551642) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035209) (lf 7181459491)) (node (node (lf 12819112095) (lf 3211615) (lf 12819112095) (lf 12819112095)) (lf 106115288719513) (lf 14966972619) (lf 61030211084331))) (node (node (node (lf 1122313) (lf 140203773452463) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 1015815) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 15034163400)) (node (node (lf 10403111059) (lf 140754603065534) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 12214501430) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 8523603999)) (node (node (lf 10404369013426366930962) (lf 3326247) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3959873587) (lf 17046683748) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 495453140528414790)) (node (node (lf 53330676293657) (lf 1089543) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636650) (lf 101553901350691461298487312) (lf 130857723322538))) (node (node (node (lf 9887797121271134814212) (lf 508966138500743216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750325256) (lf 688145) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533936) (lf 122610245001371)) (node (node (lf 2080579607) (lf 3227907) (lf 2080579607) (lf 2080579607)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 6912860231) (lf 436900847076180048)) (node (node (lf 4093878299) (lf 3211577) (lf 4093878299) (lf 4093878299)) (lf 30239992635415) (lf 6241787981) (lf 62129454243941)) (node (node (lf 8265006124671624773776) (lf 13422362629) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026781) (lf 5704933443) (lf 68727060930637)))) (node (node (node (node (lf 1204357) (lf 69826572574799) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 139271) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 5570617367)) (node (node (lf 1695889) (lf 9445818464107210014928) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 102264782405656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197630113) (lf 68725987057693)) (node (node (lf 18143619751945) (lf 3293455) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (lf 3837319128084159971336) (lf 9445746397716005191840)) (node (node (lf 2214846487) (lf 3244363) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 7449747535) (lf 108807456308923179341512744))) (node (node (node (lf 1220741) (lf 132507192090799) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 14630469639) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405487) (lf 729113)) (node (node (lf 1712273) (lf 2089087) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 11274977320) (lf 129205167022243) (lf 129205167022243)) (lf 3615931174303144902723) (lf 53332690034719)) (node (node (lf 7969822190145161576596) (lf 3244321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783085) (lf 14630748250) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 59930430971973)) (node (node (lf 14966579355) (lf 3195245) (lf 14966579355) (lf 14966579355)) (lf 12416524441) (lf 16040845519) (lf 61030076801067))) (node (node (node (lf 79791760605864921497911300) (lf 9372026984762365821102) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 10200743953) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548590) (lf 1794139)) (node (node (lf 46731190509587) (lf 141304358904033) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 126456051843126) (lf 7315365933) (lf 7315365933)) (lf 112713432342723) (lf 123710025195679)) (node (node (lf 120407060603027) (lf 3260715) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840787) (lf 139653412798566) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 495452590436827174)) (node (node (lf 88521357631641) (lf 1089553) (lf 88521357631641) (lf 88521357631641)) (lf 279255615845777434) (lf 123709085573321) (lf 1941613))) (node (node (node (lf 1286277) (lf 132507192107185) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 15033171985) (lf 128104447402149) (lf 128104447402149)) (lf 292766964886405152) (lf 120960977551514)) (node (node (lf 3691175955) (lf 3350935) (lf 3691175955) (lf 3691175955)) (node (lf 7449485359) (lf 109964048269376) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 436899747296051232)) (node (node (lf 6241394717) (lf 3277117) (lf 6241394717) (lf 6241394717)) (lf 252231819058266134) (lf 7315628109) (lf 7584161895)) (node (node (lf 2617548835) (lf 14630469637) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 679955) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1335431) (lf 61030076833839) (lf 1335431) (lf 1335431)) (node (lf 11342749859) (lf 10201653272) (lf 11342749859) (lf 11342749859)) (lf 69823350956079) (lf 48384015122454)) (node (node (lf 1433759) (lf 9445818464106941382832) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 119856968712216) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 105181121531399715726917660)) (node (node (lf 3246879172297385738248) (lf 3227925) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 35737416622121) (lf 15033172052) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 6913040483)) (node (node (lf 4228112411) (lf 3211601) (lf 4228112411) (lf 4228112411)) (lf 4362543145) (lf 6375989319) (lf 132506789159081))) (node (node (node (lf 73735) (lf 140203907735759) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 819207) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372703) (lf 5973385289)) (node (node (lf 3422724115) (lf 8523595838) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 126455112319016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 111063963566275) (lf 69825498701903)) (node (node (lf 1269787) (lf 3195173) (lf 1269787) (lf 1269787)) (node (lf 132504104607919) (lf 128657893703776) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 486445941139456036)) (node (node (lf 8191210140627843104918) (lf 3211631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399027) (lf 62127843434569) (lf 495455339819909162))) (node (node (node (lf 7379454313395251101828) (lf 62129856946281) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 12214255633) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 423388948615282762)) (node (node (lf 10268876947) (lf 141304291786976) (lf 10268876947) (lf 10268876947)) (node (lf 12684992683) (lf 139650191573046) (lf 12684992683) (lf 12684992683)) (lf 112163609419908) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 3244337) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548453) (lf 16107143280) (lf 1548453) (lf 1548453)) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 123705863954585) (lf 11274616837) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 132505178579145) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 141303419363537) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 15435874321) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 53332555817037)) (node (node (lf 100615582834835) (lf 3293449) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 12885721152) (lf 4228243495) (lf 4228243495)) (lf 1035941177349128326) (lf 123710025212065)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (lf 101717107859607) (lf 15906480331) (lf 7047274537)) (node (node (lf 2886000675) (lf 819205) (lf 2886000675) (lf 2886000675)) (lf 12953559227) (lf 51132995624981) (lf 131957302051020)))) (node (node (node (node (lf 1597603) (lf 69826438291503) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 5973385289)) (node (node (lf 1187857) (lf 679987) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 123160135155916)) (node (node (lf 101715094462613) (lf 3277079) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695672361) (lf 16107044948) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 7181492323)) (node (node (lf 6375858207) (lf 3195229) (lf 6375858207) (lf 6375858207)) (lf 12953526455) (lf 14027448519) (lf 131957033337000))) (node (node (node (lf 1122439) (lf 131407411994799) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 15704342535) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 53332287234073)) (node (node (lf 3422773267) (lf 141304358887615) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 139649252048936) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 6376087583)) (node (node (lf 50031738740763) (lf 3162407) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607913) (lf 15435874404) (lf 132504104607913) (lf 132504104607913)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 53330676293663) (lf 3252619) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 62128917192781) (lf 131407546245291))) (node (node (node (lf 368645) (lf 508967238281003088) (lf 368645) (lf 368645)) (node (lf 31339370061861) (lf 12885426193) (lf 31339370061861) (lf 31339370061861)) (lf 35738356228129) (lf 423388398255423514)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 119859250413626) (lf 15906250925) (lf 15906250925)) (lf 5302198343) (lf 1843297)) (node (node (lf 981886983952629915) (lf 3227955) (lf 981886983952629915) (lf 981886983952629915)) (lf 1499191) (lf 5167996997) (lf 127558852591782)) (node (node (lf 123708011454621) (lf 12482723845) (lf 123708011454621) (lf 123708011454621)) (lf 103366643761306) (lf 8855378520966094717072) (lf 68726792478765))) (node (node (node (lf 385041) (lf 132507057856689) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 16107044881) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 68725718605909)) (node (node (lf 819738705199775878) (lf 3244301) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11879702699) (lf 12885917760) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 123710025113761)) (node (node (lf 10805813397) (lf 3293509) (lf 10805813397) (lf 10805813397)) (lf 104465954168982) (lf 14832738501) (lf 62129454227497)) (node (node (lf 3615787041520735256611) (lf 15704342533) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685107357) (lf 414379549934633028) (lf 1957999))))) (node (node (node (node (node (lf 548883) (lf 69826572574823) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1089660) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 6376071239)) (node (node (lf 9961593105864873607174) (lf 141303419314353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 68725987057749)) (node (node (lf 13745439023113) (lf 3211535) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226795) (lf 13422592072) (lf 12819226795) (lf 12819226795)) (lf 57729796874249) (lf 123709890896033)) (node (node (lf 8117414157133615939732) (lf 3342663) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558569) (lf 5436465227) (lf 7584161833))) (node (node (node (lf 303109) (lf 132507192090855) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 13422878792) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 6510288921)) (node (node (lf 1187977) (lf 8389361724) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 6510338139)) (node (node (lf 119307280490633) (lf 3277083) (lf 119307280490633) (lf 119307280490633)) (node (lf 91882494649641645491191824) (lf 126458467762266) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668906121) (lf 59930162520133)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 101717107875993) (lf 16040714443) (lf 59930565173323))) (node (node (node (lf 40134926082057) (lf 9372026984762366017742) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 1106044) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 15034163352)) (node (node (lf 84672462880915) (lf 140754602934462) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 119858981978166) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 105785658228184424664121374)) (node (node (lf 102815008792731) (lf 3162411) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405347) (lf 128658296356966) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 495453140528414758)) (node (node (lf 87045020344130017658339344) (lf 1106053) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205636634) (lf 101553901350691461164236816) (lf 1071986469458493610))) (node (node (node (lf 1286289) (lf 132507192107241) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750308872) (lf 1187924) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533920) (lf 122060556427466)) (node (node (lf 3691192343) (lf 3260675) (lf 3691192343) (lf 3691192343)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (lf 98531217785703672605851654) (lf 436900847076180000)) (node (node (lf 6241361947) (lf 3309881) (lf 6241361947) (lf 6241361947)) (lf 34638307581975) (lf 7315529805) (lf 7047274597)) (node (node (lf 8265006124671624741008) (lf 13422862408) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311931) (lf 5704933395) (lf 68727060930605)))) (node (node (node (node (lf 1335429) (lf 69826572574767) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 1187847) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356211759) (lf 6375923735)) (node (node (lf 1302663) (lf 9445818464107210014896) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 105563317338136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 68725718556749)) (node (node (lf 48930482233365) (lf 3326223) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040583343) (lf 13422788680) (lf 16040583343) (lf 16040583343)) (lf 3837319128084159954952) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 3293515) (lf 4228128799) (lf 4228128799)) (lf 3825655849) (lf 5302214727) (lf 132506789404873))) (node (node (node (lf 1351813) (lf 140203907735783) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 14630838362) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405471) (lf 53332287332425)) (node (node (lf 1204243) (lf 69826438225983) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 119858042454056) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 6510338127)) (node (node (lf 7969822186296669536392) (lf 3277089) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030849709) (lf 139652607492186) (lf 132503030849709) (lf 132503030849709)) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 8781650092566125297862) (lf 495455339820105802))) (node (node (node (lf 110512261243017) (lf 9372026984762097385646) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 10201735192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548574) (lf 52233044189259)) (node (node (lf 46731190542357) (lf 141304358904001) (lf 46731190542357) (lf 46731190542357)) (node (lf 3984766962290204688420) (lf 128655075131446) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 918844288368394372) (lf 140202833862863)) (node (node (lf 120409073885339) (lf 3309867) (lf 120409073885339) (lf 120409073885339)) (node (lf 11289668611578869858322) (lf 131957099724906) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 106113677910173) (lf 1187973) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559979) (lf 132505178595529) (lf 62129722712165))) (node (node (node (lf 1417349) (lf 141303419363561) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 15033573472) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421881) (lf 122060489179290)) (node (node (lf 3691241495) (lf 3178761) (lf 3691241495) (lf 3691241495)) (node (lf 3154468903) (lf 12885590080) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 123710025212121)) (node (node (lf 4093878293) (lf 3162431) (lf 4093878293) (lf 4093878293)) (lf 279253966913847318) (lf 14027432139) (lf 62129454243913)) (node (node (lf 2885984291) (lf 14630821978) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 6107586627) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1597575) (lf 69826438324303) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 11274616839) (lf 11611185315) (lf 11611185315)) (lf 69823350956063) (lf 51682952658966)) (node (node (lf 1695903) (lf 9445818463007429755056) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 123155503644696) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 105181121517887267174711324)) (node (node (lf 3246879176145877778440) (lf 3277077) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 62125695688745) (lf 819284) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035271) (lf 7181475939)) (node (node (lf 6375596059) (lf 3244369) (lf 6375596059) (lf 6375596059)) (lf 4362543129) (lf 7449731143) (lf 131957033582792))) (node (node (node (lf 188423) (lf 140203907735727) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 1106020) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117047) (lf 48933972287513)) (node (node (lf 1812127763) (lf 69826371108926) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 128654135607336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1613893) (lf 69825498701855)) (node (node (lf 32437539397651) (lf 3227941) (lf 32437539397651) (lf 32437539397651)) (node (lf 106114751766697) (lf 131956428636256) (lf 106114751766697) (lf 106114751766697)) (lf 58829979623499) (lf 468429893160960036)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 62128917192783) (lf 486447590205374506))) (node (node (node (lf 237585) (lf 62129856946257) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 12215001142) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 423388948615282714)) (node (node (lf 10537312403) (lf 141304291786944) (lf 10537312403) (lf 10537312403)) (node (lf 15906218155) (lf 105565599039546) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 1008928926708908190)) (node (node (lf 120409073868947) (lf 3309873) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548437) (lf 139654083887216) (lf 1548437) (lf 1548437)) (lf 981897982156300482) (lf 130857454854342)) (node (node (lf 123708011454623) (lf 11275378728) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637226) (lf 132506252353741) (lf 59930565189709))) (node (node (node (lf 1679533) (lf 132507191877809) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 15436226662) (lf 128104447402121) (lf 128104447402121)) (lf 106115691389105) (lf 68725987057755)) (node (node (lf 100615985504407) (lf 3326217) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 126456722931776) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 141302345490649)) (node (node (lf 10537361557) (lf 3178821) (lf 10537361557) (lf 10537361557)) (lf 105015642742935) (lf 14027432133) (lf 57731273269289)) (node (node (lf 3422871587) (lf 1089636) (lf 3422871587) (lf 3422871587)) (lf 106115557187757) (lf 46734814781461) (lf 131957302050988)))) (node (node (node (node (lf 873787397950718084) (lf 110620845065368920025317422) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 12483354682) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 729173)) (node (node (lf 139273) (lf 6577340466) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 131951596797976) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 123160135155868)) (node (node (lf 119307280507029) (lf 3326231) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446957) (lf 1015892) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 3468267126628559306774) (lf 3277149) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12416639145) (lf 14966989007) (lf 1925227))) (node (node (node (lf 1237127) (lf 140203773485263) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 15704580202) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 6510288921)) (node (node (lf 3025491222364862709779) (lf 141304358756543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009387) (lf 102266795671606) (lf 4094009387) (lf 4094009387)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 50031738707987) (lf 3211559) (lf 50031738707987) (lf 50031738707987)) (node (lf 7084346957107568115856) (lf 15704342628) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175328513094859710530) (lf 61029808365639)) (node (node (lf 35736342732825) (lf 3187075) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115755) (lf 62128917192777) (lf 130307900137643))) (node (node (node (lf 368669) (lf 508967238281003056) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 12886089792) (lf 26940786647049) (lf 26940786647049)) (lf 35738222010417) (lf 122610379350219)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 53332690051153)) (node (node (lf 1286173) (lf 3277107) (lf 1286173) (lf 1286173)) (lf 34638441930775) (lf 6241755211) (lf 1071984270166769830)) (node (node (lf 123708011454617) (lf 12483338298) (lf 123708011454617) (lf 123708011454617)) (lf 104466155389082) (lf 8855446076609906966672) (lf 68727060930661))) (node (node (node (lf 647185) (lf 141303419347153) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 16107315312) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744817) (lf 51133398294557)) (node (node (lf 819742003801809030) (lf 3260685) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (lf 57729796874311) (lf 141302345490593)) (node (node (lf 12684894365) (lf 3342661) (lf 12684894365) (lf 12684894365)) (lf 101167352037526) (lf 15906480325) (lf 7047258185)) (node (node (lf 11208532131) (lf 15704563818) (lf 11208532131) (lf 11208532131)) (lf 12953559213) (lf 414379549934632980) (lf 62129856929895))))) (node (node (node (node (node (lf 548899) (lf 62129856897103) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 17046683653) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244527) (lf 6376022087)) (node (node (lf 1302673) (lf 132506789224625) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 53332555767837)) (node (node (lf 31337759301653) (lf 3244303) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (lf 3837319128084159971396) (lf 9445746397716005191888)) (node (node (lf 1302559) (lf 3162443) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 5436465223) (lf 62129453998121))) (node (node (node (lf 565253) (lf 140203907735787) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 688135) (lf 56628003266595) (lf 56628003266595)) (lf 96114251522628260181950494) (lf 729161)) (node (node (lf 1319057) (lf 68726725247036) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 105564391079976) (lf 129204361715875) (lf 129204361715875)) (lf 5570650179) (lf 53332690034767)) (node (node (lf 6789122479188201341064) (lf 3178785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91882494649641645356941328) (lf 128657491050586) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (lf 12953526441) (lf 14966972615) (lf 59930565173291))) (node (node (node (lf 79790579942186610048679940) (lf 9372026984762366017710) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 17046683655) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 14564262040)) (node (node (lf 1220629) (lf 1153061708313116862) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 123157516910646) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 123710025195727)) (node (node (lf 120407194837147) (lf 3195179) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405331) (lf 131956831289446) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 468430992672604198)) (node (node (lf 87046200935750735069642768) (lf 139269) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279256166205571098) (lf 114912858317001) (lf 129758144315562))) (node (node (node (lf 1417361) (lf 141303419363565) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 14630469649) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666468384) (lf 122060556427418)) (node (node (lf 30238650327059) (lf 3293443) (lf 30238650327059) (lf 30238650327059)) (node (lf 3288719399) (lf 12483264570) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 436900847076114464)) (node (node (lf 2214830101) (lf 3178813) (lf 2214830101) (lf 2214830101)) (lf 279253966913945638) (lf 6241755205) (lf 57731273498697)) (node (node (lf 8265006124671490523280) (lf 688133) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570860077) (lf 745555) (lf 68726792429645)))) (node (node (node (node (lf 1597573) (lf 69826438324327) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1105937) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356211743) (lf 51682952757318)) (node (node (lf 1433735) (lf 8892402629997261095088) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (lf 9445602264933595545776) (lf 68725718556701)) (node (node (lf 31337759285257) (lf 3178773) (lf 31337759285257) (lf 31337759285257)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (lf 3825655833) (lf 6375989323) (lf 132506789404841))) (node (node (node (lf 1613957) (lf 132507192058063) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 15033171975) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117051) (lf 6510288981)) (node (node (lf 1543675923) (lf 8523726942) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 123156577386536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 8523620447)) (node (node (lf 7969822190145161576584) (lf 3293473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783081) (lf 15033204832) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 864792845495894168) (lf 1712209) (lf 495455339820105770))) (node (node (node (lf 6198790635083801870468) (lf 9372022478413690945710) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 52233044189211)) (node (node (lf 10182728842672787832836) (lf 141304358772929) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 109964384813188) (lf 140202833862815)) (node (node (lf 102815008776339) (lf 3178801) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548473) (lf 15704490090) (lf 1548473) (lf 1548473)) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 123705863954589) (lf 10200743941) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559963) (lf 132506252353743) (lf 68727060930667))) (node (node (node (lf 1679493) (lf 132507192074449) (lf 1679493) (lf 1679493)) (node (lf 97318121824393) (lf 819217) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421873) (lf 1810525)) (node (node (lf 84022336846697872777953286) (lf 3211529) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 119859653066816) (lf 4228243499) (lf 4228243499)) (lf 927851487757353094) (lf 123710025212113)) (node (node (lf 6241361941) (lf 3277119) (lf 6241361941) (lf 6241361941)) (lf 279253416822489110) (lf 13758980293) (lf 62129454243881)) (node (node (lf 3422855203) (lf 15033171973) (lf 3422855203) (lf 3422855203)) (lf 11658630518499585654812) (lf 6107586579) (lf 132507057873101)))) (node (node (node (node (lf 1335443) (lf 69826438324271) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 11275395112) (lf 11611218085) (lf 11611218085)) (lf 34638576148527) (lf 1777753)) (node (node (lf 1695919) (lf 811091) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 10201366552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 123709890977997)) (node (node (lf 3246879176145877762056) (lf 3162391) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 62126769446959) (lf 15435874388) (lf 62126769446959) (lf 62126769446959)) (lf 114912455614601) (lf 6778806339)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 7449862223) (lf 131957033582760))) (node (node (node (lf 319495) (lf 140203773485287) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 15435874311) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 5973385241)) (node (node (lf 3422740499) (lf 69826371108926) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 131952670539816) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 6376087631)) (node (node (lf 50031738724379) (lf 3309861) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030833321) (lf 15033401440) (lf 132503030833321) (lf 132503030833321)) (lf 58829979639883) (lf 486444291670442020)) (node (node (lf 35736342749209) (lf 3309935) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 53331750395977) (lf 495454789460115498))) (node (node (node (lf 368657) (lf 62129856946225) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 12482723857) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 423388948615217178)) (node (node (lf 10537345173) (lf 141304291655872) (lf 10537345173) (lf 10537345173)) (node (lf 11879686309) (lf 109963645616186) (lf 11879686309) (lf 11879686309)) (lf 4899528771) (lf 1144037465621381278)) (node (node (lf 837756402579759250) (lf 3162419) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1351829) (lf 17046683772) (lf 1351829) (lf 1351829)) (lf 1053955576194228418) (lf 130857454854310)) (node (node (lf 106113677893785) (lf 12214255621) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 132506252353737) (lf 59930565189677))) (node (node (node (lf 918828892453732484) (lf 141303419347177) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 15704342545) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 53332555816989)) (node (node (lf 100615985488019) (lf 3178765) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 128655746220096) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 123710025179297)) (node (node (lf 12684861595) (lf 3195205) (lf 12684861595) (lf 12684861595)) (lf 855785096552431766) (lf 14832771277) (lf 7584161893)) (node (node (lf 6644097059) (lf 15435874309) (lf 6644097059) (lf 6644097059)) (lf 106115557187741) (lf 51133264076869) (lf 130307833036972)))) (node (node (node (node (lf 1089541) (lf 110621361578709332567638062) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 12885426183) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 5973385241)) (node (node (lf 270353) (lf 68726792364093) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 10201563160) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 121510666272924)) (node (node (lf 119307817394327) (lf 3162395) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446953) (lf 17046683732) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 6913024035)) (node (node (lf 10805829787) (lf 3342685) (lf 10805829787) (lf 10805829787)) (lf 12416639129) (lf 16040730831) (lf 61030211084387))) (node (node (node (lf 1368199) (lf 140203773485231) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 16107044871) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 5973286937)) (node (node (lf 10134659219) (lf 140203773386943) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 105565330604086) (lf 7315234859) (lf 7315234859)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 10404224882845128286226) (lf 3227943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855234388183685070992) (lf 16107044964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12175328519692063703115) (lf 56631493189671)) (node (node (lf 53328528777241) (lf 3219847) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115739) (lf 101553310987325458780586000) (lf 131407411765419))) (node (node (node (lf 630813) (lf 508967238280806448) (lf 630813) (lf 630813)) (node (lf 3837174995301750325284) (lf 13422362641) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738222010401) (lf 122610379350171)) (node (node (lf 1677910035) (lf 3195139) (lf 1677910035) (lf 1677910035)) (node (lf 15906349229) (lf 12483067962) (lf 15906349229) (lf 15906349229)) (lf 6912811079) (lf 53332690051105)) (node (node (lf 2214830107) (lf 3309875) (lf 2214830107) (lf 2214830107)) (lf 34638307680295) (lf 7315497035) (lf 130857387475110)) (node (node (lf 7084274890716363292816) (lf 12885426181) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 696403) (lf 62129722662989))) (node (node (node (lf 385055) (lf 141303419347121) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 1015825) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744801) (lf 68725718605901)) (node (node (lf 819742003734659206) (lf 3293453) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819243183) (lf 13422461000) (lf 12819243183) (lf 12819243183)) (lf 44535120453641) (lf 141302345474265)) (node (node (lf 14832378013) (lf 3162439) (lf 14832378013) (lf 14832378013)) (lf 855785096552431766) (lf 15906611405) (lf 7047258153)) (node (node (lf 11476967587) (lf 16107044869) (lf 11476967587) (lf 11476967587)) (lf 12953559197) (lf 396363501956268052) (lf 69826572574827))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c62ef86a31a6134de30e8d358bbe1842699cd2f0251333e38a8cce9a6318743084d2f818e3422696c0e50c2134ae18f885c9a53130c2fd4d278ff6223a692c66f0e19348e2ef85fa9a431fec3a14d1f8ffe22ba68ec4d50a55346e38a87cd0e6534663be8bd09a2f06e43744d1580c614ec4c388f6998702a40528383071e330a689c343198d3446121875e9a1f090c3ad4d0d8cde17f2685c5570cd934262ef85fc9a0f203c3a14d0586860da2681c5bd10b534062de886299ff203c3a24cfd8736125a67dc4c10e6133e625c84d70a1133de2f488da99eb03946764cf38fa6228a678c2250e8d33be2f185e5171933b6202836899d71c543ea84c50e6133a650689c9013603240668b8c99cf1c543e687770e61237e4df88de99cb07045cacb950109338e4518a8099c313543094b8b80c62e2c49d4cdf81ca184a66ec0ab015201a4033882d0fee223a66dc2c7058211aa66cc0e506d5335e3db87af0abe14ea66ac80f18d5334e10d874499a31abc4574ccf8f9a32b2666c5df0d5e183a665c7910ea9332647b8062998f177c44e48dd91ba2992662c3df1149330e145823d14a923765408a7914e21f4c46e8cc194da32d634288a0995b1df465448dd91ba1d8465a86f5195a29e454080ab015201a40338a710fee1ddc53e88cb111e2a143fd8bbf115e14cc35c866514d1237665a86f5195a29e454089c9013629942ef8a710e2a1f4c3988733113a228445184c5058e07bc33d868f14d2018c33288f70a6623745df87b5128a0ee465fc2f1052d32f625a852a996b32d453248db91ba236a65dc40307be124a65accad0156029c38686a314f22a04054806900ce32d433d8a690d922a1445787fb0ffe29f465cc7f7112132de26f860e996b29c4659c7d3114132b653c8a810c2e28344e4809b00d201943378a650d421bfc6568a610c8229342ef8cb314e21c543e985fb0bfa131425e80cd0192227439988a703de0b1c5c64cb394f22a0405580a90ec222843e587cf112a29f2656c0ab015232b43b0878314fa22543e588a0996310d424a4cad94f232b45384caf8ff62e0a656c7150fa632a2655c7cf114132a62618730994f021440e890b134a26da4c3c9bd130d3296257856f09a1328e1d08ca1847a0a2a64fc83104821d5a64ec3a106f1326e2bf87f6993315ec2684c979062224a64ac045022d324e2d285991125324641985cd1125323e21a88c4991b0eb40ee812e991719043874c8989d61d52643c9c91382210c4208098978720c45e14c858f1a1d5a641c6a318c5320619d848e98ff1fec4584c7d8ff622ba63dc21b0ebd31e635286e498ef13543af4c758836307a639c9fb0fa627ca638c2eb08d131be4f38c6d8c3a3042635c411116131a610d875698cf086c1be4c658d5e318e20888b297ef2fdc4fb4c61810a109448489b512dd25a64df896898bf1ae462ec40b1165316e38d876b170531663158c1113cd30ae2c48c2a98af0e9c6094bfd874e2ff24d0c9bd134131561d3833b091923ae04288eb1219314e2de86e898a3179c3528654989f05543364c4d82aa0f72625c819115d31263e588a2988f10d45ff4c45900a310e38987429883137c61fc7130e8d30f6214837a987708f43ab4c39887e0f5a61bc841118130d640d88b0986708f45fa4c3186120262617c4d50e8530b635986e91857162c4574c29901e1d2a613c34306cd247e4de891e984b1a8c4594c2383621142610c8b30b2e22c2490c9bf1241307e35788b2983b100c4594c1b8c1e30662ca88ae982f202c4574c158d7222ca609c33b0929304601380231815303e3b58c0d8e361d12605c5df0bfd30261f288a4980f1a8c4574c05905a230a5eac02700462f52601c42f16f5300635488b297ff0e6c1bd4bfd8676125a5fdc2f511612fe62018377873a0dda5fbcbed13e52fd61ce837c97e720144584bed8e262fb25f8c79313fe2fbe3ee89f297db009c012873497d719d44524be989ba1d0a5f3c9bb127d2f963c6882d0eb92f8e271860f0b2e1d0a5f0c4d50c1d2f7e012802104c9260e4dd898297bb1c6c44e4bdb901e22c25ecc5e70d6e2f5e271860e97ab17842ff494b924a26d44a54bd38e3a17a444e4bd189861cd25e7c7130e652f362f0889c97970b9414b4bbd8b522ef25e4c8430b5202625e3c2ab0f912f1638a87cd0f5d2f0e4178098978320943e44bbf8e2a1f4c3d64bbd861a02625ddc7150f6d2ee63fe8b30976f15cc3354bb58f9a1cc25d9c0ed01d62dca5d8c7cd175f1ff442d4bad87ae06c43334bab82aa199a5d4cb9d11912e9e21683d6974b13542d64ba3897a1cc25d0c0e506d12e7e1128366973b1b4c368809897371f0c3e482df0ae601da5ccc83f107a02625cbc063038e23e44df8928972b24145c9c06311c3238447c4b918ffa1d1246dc8db00112e3e2a987c6971b002403188db171726f447b4b898eee1cca5c2cb8512052e1e4c38b85937a26425c1c4df0e852e06475899696ff15445bec6d10cc92dee1f983d696f3106c4584b7789862c0a5bac54d09652dce114822b16e3002404288df137e24125b7c90501092db61a1889c96d712bc3e04b69847a1d6a5b3cabf07262a8a5b2cb170ed62c6a5b1c6230c4e2c0a5b0c62715812d7e5af8b3b0ed62cfa5afc7650eee2d1a5aec623165d2d6e30e862316252d660ab800b00ed) (ReplayFast.packedGroup 6 0x149458b8e5f0e660814146804d01f6030c5bd4e5f912e1c543088b191cbb1a8c5ccc8371191149664888cf16b62c544668b1b163a1f742918a290e761c4c5cc804d01f603f473080171cb9148e3c88793162e2c6c29184850502254c2928b1e92a7201472f8e528a4b32445148daf163a03fc3ee81af1ca61fec46445238a4639b458f45238f262c6c3c88b17192228a44028e6f163a254c3ee80fd035e06846ad8e530cde148c292870892a71e4c58d8791162e3244561845514c6279c026864112a539be6688b129cdb1e4c58d8791162e324451488cf163a2d6c3ee8b99009a03ec71e8dae97331c4c399820501b628a472982830ff6086c46481af01fe2e64061830307b939ae3fd8754980f1fec6034e698dfa1232733ce3d09193996114871f0e89398e4028e559caa2c725c2cb850109398658a8285040a1ccc72fc7dd16393976049824c9cb70aac1ea4e598b56026272bc3d71c9e12324a9c8050e2613d41278e530fbe1f8470c8c45043608ac26a8283040a1cd425a849b098e14a44bc85af137621844a983209cab1f7442e88a306220f7c2474e538e261ccc42e8745040a0c4410d82829ca319d46ad4e3f89aa38fa727c19f02e60782726c04d03ba19040974e4b8c2e2d6c3158a91009a3232724cb1b0676391e1f9848e9c8b0774721c3f3092138ae71587429c8312d471fc5af0a5138f61ef88a29c771f744514c9187420de411a8239187a28a453289e91922185c5ad86270c562bfc54880f3009a37d40ee801d0132139c2e5852f04e2388271cc6751141389e46188c50b5606bc04c4c919c4e2c7c1d08379047a2c5c10d8c3d01b6324457f877109be383435188c90ff61d22648ce27163e0e841bc823d047230f45148a651c721d845b288cd0676125464881a1013138e67138b1f07420de411e8b170472086c61e80db1732069c0d78c39118a0f7c58e88cd114638de58d8e358fba2c525ccca2914ca026471a88c90ff62e643a2871b163138d635186d10c2238ce2f38b109c57225c3094e2793d2299451483a1187a0de411c82351c561fec11e8b17100a2c6c4078b190676389a718c8d10bae224a717ca6513d212341ef83f707ea2c7445180770f96174c4474e2787e62dec24683d5034e05cc15180991c4e01dc3f787c09c570e841bc823d162e38ac716c765162938ae1bc821b0e8a38a63898b149c4f15142a78077003a0fdc0a483d69c4b036c1bf4b9b87ba0f540bb8b9a9c470e0c710c3f30919387e555823b162e0c0c18582e30436298c4f38a271c3e201c26f87470a16225c44c86130c520d9c0cb8047010a376c4764e1f90b61d143e5871b0f862c623fac7cb0f851fce3f980750fe938764de897e9c371ccc39c8717098d386638988050e89385e11e83789c2b1dec6954e138686106c1e24e1196f222c4707c40b157d1136121838088971134049844a9c1b137c30a48f791fa26d449688f7137a240c45988af05ee108c0428c2d0b2a0714705c0e50c29382634588a502d21b92703c4231c0b1b0c459462981ca18a43094e038ce21aa46a74e018d5a1ba46ffc5870c1d37f6240847306f137ee0d8844e9bf318646914df78eca1d1a6fac4331be703d41bd4df195c60f9457b4def8af217626f6c713195137ae1a18de9880a0d9a6f3c4c3160130c601f8c309bcb20d422088c29bc70cc441a88929bc318b42f08d289bbf111c4624ddd8e261c545a24ddb937a240a6ecc4af0aad375e46488c1085e23626eaca751ba72a04538866f14ca177c30e85fb0986298445087dd14fa1e346d549b1937a26c26e8c08501de24244da891a9b9f10fc1c04dcd863e218a6b8c0ab014a135426f8d709b971d8c3984dc9906e23026e3c60d0a15371618f84689ac702ac05487cb112220946b18a789b871c6c4078d429a1700640618d0a9b8332ec4584dbf8806124a6dec4c30a0d36ee38987dd195136e63e587fb0f8536de26186029b6b0eb42464db3898629c26d8c403116136be06183d69b5b20b44604dab815602a43e587d3111e209453c4da9808a09826d3c0450a11369652e8c0914b1368e2f38cb69b43179c35286230c1d367e26f85bd0a0d367631985fa9b371a946a94d998d5222ba6cbc4b50bf5365620588b09b27100c5f94d91906e23726c7c3650e9136361b48bb306cd362e48380849b13137c3094d87880622da6c2c0db024d360e391889c9b03039469a4d7f8d4a34b26bec5e70c2135ee3fd88909af3203c4574d77883622ca6bac1c30dd5330e1cb8cc314a135ce2f386a50c2135c62948a609adf19bc4504d6d8fba1cc26b5c3df1ad319bc4524d6794a2328c53a4d6594f2209c4484d638fa629c26b0c78d1abf29d43898a709abb21343e04d5b8fba22826acc3e514b1355e3fe8d558e361d0a6a9c5bd0c721b8a690c4d51a41354622c86e49a9f18f469f4d4d98fa22426a5c7cb0e61352640288ae9a8f18c469f4d458e26350e11287449a6718b42de86e28ddb1a8c337808b010e350c54286d70db21bb432f8d331502297445988a50806102c1ef83d714b1350e03480650d421b2434f4d418bbe32da69cc12f149934ce6a08a651a721a8c3378d33149a18742ef80a9014e34b452a839b092e0f7c4528a809a67187405380a51a65350603480650de21a8269fc1c30dc934f61128d3b863e098a69cc0db14ca)) (q (ReplayFast.packedGroup 6 0x214c7374e558d722c42429c0fb10a6391619d8c9199222c6a70fc1730921214e07d8e1f0ff61d8472a83f714ca27a41fa80771c8e2c6c4298e449cab387c724c3a7091d387e1f980fb1c3e1df458a4e1f95fe392458d88d1119a2c7c19d87fb01f61d845148a6513d2395458c880f162e0e9c70f888f1cae148c11d8e6d07a9395e145804d1cad387e19d8e1f04761d6428b828a9cc70a6c1874e558ff603ec3b08a2914ca27a472a8b1707aa0aa470f4e559c5a03ea70fc7570eaa148c27584e91c3d392607d8c918eee2c525cec1ab07ad03ee1d380fa91ef1fbc3f8807689f70a8c1ea40fb91ee392473b8b13173a23dc6488ac301f62bfc1278a2914ca0fcc2478491162a0cbc0da81d503ba02645488e631cea39542c18a63144e203442a84fa9cef23dc73b8e489bb7376c0424e7781f62bfc2de8e75973a23dc5148a6513d20fcc247849106220cbc19a886110c62dec3fd87ff0f96067c0b98b19013201dc739c5450f8139b616a82ae973b2c7c1d38b9c9c57137c7154e618d9a231a6aac4df1aa938be71e848e973b23dc07d8aff145229941f98b7b091e12440cf831106760cbc0da8b1b01322e7458986cd11892e7631c85bd10c21ba447cc7fb0d46231a47bc8f91636233458f8c9115862c7407d8aff11a22c4c31c8c1f0842298c51386af1c12115447b8cd1120a279c1f98c55036a2c5461686e9173a02142db88a31216018c4d282c7136e2f3c399871510392e763f387e900c5241e17b82f506cd241621189038d6a22ca47cc3a719222b0c22a824f14c6289c5ce8b1f11f22c74703890291f3324456180fb15fe189c5ce8b1f1cc2298c513880d101639b436d8b1d1c0e021448289bf11f2266c48383111c6a298c4f388a310c622840b885b90d22018c35c85e7058e183c27b87391629241e405880d19222b0c07d88051c5e2bfc313824f1452298c5138a6513d22a4402880e5071e0a2c483821b1a5a39c644d836a9cdb2e7442888d29c3f387c04c4e619cc22c72733c6af0dd1387e70f83d691ff018c4d288fe9cc321445ce88d3163e324456180fb15fe11541278a63144e381c7308903916222bc21086c1010a240c4de894f1c6a228c42e82c3064139863138e070db611541278a63144e1fec406880510162c5c042890512122c544df89b50fba266c49688a311420f7c0b881c909f62a440ee848d062209c4431875f0b7213543488e5f8d7239662f3860e89f7189c072838f022a241c30a861109f6388e44b87309c3f053c00e4b9d99222b0c07d8aff119e2c745898639173a16f453189e7144e1fec42d87cf163220dc58b84df0e921d0c71588970e3a183c3568bb2973b324456180fb15fe18e42de824f1452299446486a31aa61ba433a81b516222e74197848d1c460f7c70f830f0552394e58c8e4d8f9e228a725c6751621391e4468579112503ee1d380fa9c8b0f7c721c8a31639237e46f800892f726944bd48e18642018c470895092f326ec4bc4ba985d20b9c1b3493f87be0f52483c6c3115a02141b68369120e0d144dd893f045d25fe44d8d2c92ef26fc4bb40fb962a03ec6488ac312fe2a440728e4706220cec1978b1b0c560e3c5d48b170f2239543fd87570eaa086c26a8e2786d6226c3094ba9952218ac6488ac3145229947138e63163e230c46286cf1cb125fe58a80fb19222b0c723831106760cbc58d897f1c9a392c7138b170f22391458f8ba91c85391646187fb106e21743e68b189c4f2c4c3898e27163e20147374e279452298c4f38a2714ca230c46287fb0d462e7443087450e862c442da84e10bce2ecc308497f81f628a453280db1c4e2c7c7228b5b1cde25fc4028791162d391e07d8e469703013409349538fba38f207dc0fb162924362c588628a4708041ea40fb8a460cec58d832f062203ec6488ac309ea298c51389531c962e0454880e5121a2c7c4bf86db163a1f746ad886310ba381c2b18c2b0b7e20345c2497f9cde20144bf8b16921b233c4868b12970303ec291833b16360cbc1888e4d16262434469497f96261abc73786150ff613543aa49538a460cec58d832f06221e441408b1712fe2c4c467895292ff254c486ca2914ca2c743ee885d0ff623245ce8e391621148e1f985228a4b03945484523962a394c07d8c91158613d45318a27091a06d47258525051a0a2c1028523163e25fc58d88d1163a2c4c66886af185a381c60f82f70dd21b940428689121a2e042e0497f843606d427a824f14c6279c5138e19162e08ec5d48a9101ca0e3c08a836b0096226444d88ed0e6a184430989bd0d82126c4bf84e4975328a45328e4d03a22c4c04c86af09d6347c58c88390ea9148e5148a65119a233c58d8b1d1626148c3ee8b170e6608ec38a88a1163219d441b8ba91621394e3c98b1b1ca60f7c71d8b1c9ca7324456180fb1c961e4c58d8791162e12340da85250a46254e4a98b1e8a4712340da88cf163a148c58945258086013454880e5071e0452291c7dd179e08145148a650506394c3fd88c90d461b9433a8b11173a0c0c1ea40fb81f612145148c911b5e03fc0d38b7a81f72c5407d8b1f145232442918e5f163623442928e6e9cbf28a46488b1d10a21f744698e2f01fa06847334e2f83ba3882292c7fb1c5e06842438daf01fd03ee58a852301b6324451488cd119e2c6c58e8b5b0fba) (ReplayFast.packedGroup 6 0x3bde5898ef58d4a2c42779c71316493bc64908b6e9ddf3bbc35786b916413bbe59c86a516593bb614e87c49dd716742d3852e9dd31014773c3e508c53b96553877b15f13b8e1558b9a9dc316ec2da8b949dbf26ac67989be9dbb3b74551839715113b761c7838d150d3b6e56687d315913b660d581589daf0e5c02282649dab2d0c3bf8aba9da706940f04ed1860e0c2c1014ecf84821d7a766c2ab11ee1f0a765c8f70f813b2604b85a30f9228a41564ec78f1a1d52762c5a70b4612ca07ec1af01f93ace2d384f299ff1c6c67f4e0f9c1e3aca761c40b08362afa707c8b31aee383a75cceb91d832d443e98b429d7f35dc5678d1f15993af63fe87ac9d7706ac0ab4eb996a23abc5a14eb79bba3ad63e987309d672b546318abc9d6326fc4d58eaf8e2a1cc2752cea5169a1f4c59f4cf196862aec5a58ad30e2633c2756c5ab109a3aae04986d69d5321b443b87c09d4f06bc07f4bb997722cca028c0a500a13a963e787dd16793a8e597863d152d3a8654980e515893a7e311862b15293a7619f82db1d370b3c3e14c458c462712524c98d0cea2712522c041007e1d7a520c713044a28f644e87471473182c1b54a358f8228a43fc4a31880a0e142314a2d8aa612ca514c7c105aa1f22512c1c3072211aa510c343080a0e145cf4a1d84162f3a50cc61b1a81285e3b18c4494271d945f6401d94020072508c9e91439283e4f08a18940b276450b49ed940a284a4e2c9f1142127065048a0e937f27f44e049bd93ca26fa4ddc9d1137926d64fc89ba935727d44da49a593aa26aa4cdc9dd134926364f6899a8133273404c4989939a26324b9c9cb131100ee014803a8063270c0184053803e25ca028c02900a5013e014804e809700a40284033813a00ca023c09d008d012604e804a806700cc02440478066011a025c033009502664e28098802b005404c401380260262008c01101310076520801c943b28a400e4a199442007250bca190039284e522801c942328c400e4a0f949200724e0ca3d003926fe512801c937b284c00e49bb947200724daca35003926ae50b801c934b287400e499b945a00724c6ca1100392626507801c811f023c00e408d811a0072020c041003900fe01f801c807700ec00e4031806200724b9c9c100390246048801c807b00f400e406392e6018a004c973001124e64b98938923b25cc48e494392e6250a47ac97311e902164d2808491cf2694473496d934a2632497c9a5125d23ce4d288f291fb26d447e48e9936a23a2472c9b511c924264dd890891c726ec4714935937624d248cc9bb1231244e4dd891291e326ec4784957937e255a4afc9bf135525764df899a92b726fc4c44947937e251a499c9bf126524464df8910921726f44854959937a25b24a2c9bd128924ee4de893a922f26f448b434d92ba0d324abc9590699242e4ab834c9213256c1a6490192be0d32042c90b010923f6484808480c7240403148fb91f6018a474c8fd00c50026474800891cf239c00448e591ca0022471c8e3001133861c78ce09c1b189c7064ded8ece37b25d9c03517652dce01b8b729b771db46dd4df78e2637da62dc7fd18b530a638d8c289c331d8c70c4e99874637d25e4c04117910c96050832486470284191432781420c9a0e2c09f0389072604f81c8838f027c0e340d180460342190c0a10641083e012820e841b009410640ef806a03ba117c037045d08b601b822c846300dc11844e580721392264c0270991131e01384c68b7f028c2df404980420122023c021008d170e05185c28b83028c2e045c581461712025c0210095033e01180ce9bdf02ac6f74c99805e3262279c04109e513be02084ee89e3010427844cf805e133a029c03b00a5176605585d88bbb02ac2ee45db8156176a06cc02b01b10cfe054833e867b02a419e41df814e077a0f2c0a703c9013e01d804e83cf029c0f34051807601425e5c2b91795078605381e0977b01045de40f9807a03e207ec03d01f9092e01f824a848f00fc12340ff807a03fa1a0c0a90681078e05381e2849b00fc1264249807e0922268c02f09a1133601784cc89a700bc2694219805a0862727c0a71c9d37662b78dd8994b00bc6524ce18c5603941b683690436226c3aecce10eb93a5e1098217055d3a2e3158d2c9d1322641a2820d0e6539fe026812e9b271ffc4584bc38aa21f1a07dc0fb085e2c7c5148a65085610b404c84031d16364c744833b17861e3c44985cf1cfd3a5660a8b109d271c3438381dd0c8d3a0e26f8e5e9b27364c58b8e8b1d062c4c1d38a2914ca03ec215842d0132173c19d842f163e100c74988b114ca27a43fd880f112223dc58c4e9387ee076c24b4e918b5616744494e8f911a167c44a4e8d8efa2bfa745c0fb085e2c7c74488d11d022c4a744cb1b01f610bc58f8403116203ec2178b1f162a2c743ee87ff163203ec2178b1f163a28a4532842b085a026420188a1116619bc35186b916223a1e2a886649d0b154441c87c09d0703ec2178b1f1d03100c60f4e6b9cd622c273fcc1f162539f6026852e9ca715442d64d93962e03ec2178b1f1b262c6a722c15316f503ee1f980fa90a7394c58d40fb874e03ec4298e45091d214e73e88cd11a2214a73ecc9101f539ee21088b09cf31abc68f4e77809a04c273ac6b9115d39be3de866a9caf054c1eb4853963e))) (q (q (ReplayFast.packedGroup 6 0xc1473650c1863e1e1443050bf8ef63aba70dc5bf1c36264a85ec3ed037a11aa85dc3692156103c6ed5055914622841f683eb0ac6415285cc43f07a942de53680130022271285ac6670cda060c2b88076a1671fa445144f78e261d8c40284f70e8542c601c90b289ef2014457859309ee00e445890b103361d8c38987dd20c6216c6ed89910e62164c2b086af0b7d42ce5c990ae89ef20143b187130fba216c27b8730a1630bcc70c50af8b2642b60cd8b6ea1570da4179836aa15317a426b861297231c6c5c850a78026005401e50a58c822a42851c1dd0261428635e8c4aa13f20943ab509d814602742868a5ea1371af44575099864a08c284bc6b9164542562ea8710a127178432a50918c7e3d92847c6b91655423619c8890a1170774248508983da0aec14c508789ca184a842c7771561420e1788b6ea1031f74431507f8fba216a83ec3c30f4622c283dc68f0d1a3c8283cc67f0d023c8283bc91f1f9941d630e9002a0e70c5c23150718bbe2aaa837c511095a1332836d05b16dd41ae25885a109dd41a626f8afea0cf26442df5065818e17fa831c0a301422182830c41d20bf2034458505d897e141a82dcf9911391bb682d80a701561bb43884d078e36341a82dc0a701561c3a82cc039006a184a82bc8ed006541562df905380c6265a828c4bf0cf217ea827c6271f79413661585930a15371e6e38114a09707cc14c50498e86225c30747f58fea218a823d03d20023324822c6890fc62282800c68b1e9b0fa4452463b8b7a18ec7a685b70dd21a2c80050438fca410618d8862a07f38242db8cc8a07b0f9c81dc7e5114540e617582f504c540de1f388a2a06b1f6c4515033872240c60e18468a05f1c7c10f8744a05b12bc2b784cc9c3725dc5c9820b1c3540ae26f8506a05323c447d5027880e10245b850258dc6063c37550238bbe2c7a810c5bb0ad2216a80fc5e10bf54076390889ca0371c84471501989ae402a80bc1c102de1b9280ac7131695404e1748262a023179c32a4feb9fd6071a807c5df17c140361908862a01717a4307500986361f9442e500781463b82802c7e91725400e2ef860e894b1294272500183722e527ffc0b107953fbe7f786649ffb251414c4ff78cee3fda780c6e50dc6062c0e285bb1e013fee31085bd1aa605ac3744ff989ae12aa7fbc1370ca93fd632a855d0cb53fce29e865a9fe3086c63b4fef835619aa7f6c1c51fd723f44964fe98dd2158c3724fd78f1201147eb4fe7848a1d7a7f2c23f06f13f8e1128c269fc31c6438b856b17193f7e47680470a153f7614787c29fb7028c04f86ea857f0f9c45182bf07853c8e4068f229fb3107c20e8b6e9faf30ac2ca850a9fab1fa450e4f2986863ca27e9c8b3083a107c45288a10dc63df41f3856517293e8e2b685d89ed318bc3428b6f1bb602147d18b93129e26dc00180070fc61f642b28569064a207437586030ee63cfc7b44fd19f06130c3f3820719de17ea725c6851c95193e1e2864f11653f3e29e898f00c6282c0044fcd832202d40a04fcb808a04527e4c197031a04527e3c19b0d5a2dba7e2c7130ed21cd27e1c6911f8323a44ce4fbf802626922dbc6890b6d3ef630a860f017203ba7ddc0af0bd618427dccb9316de1acc7be8c2b1f6f1a2478186e89f6b17ac05a86109f6724940a04fb1831a1b927d7c91f19911eae3d5829898371b0460d4fad8d82312a7bec6b31ef93e7e6ed8f9f16dd3eae2628b949f53033408b4fa78c5e376c5b78f531f2617f42fd84c5097a332406588de9f4b130c2844fa38c5e376c5b78f531f423e4c2fe4fa1819a03247cfccc90976237a7cec95b16dd3e6e2ca860e9f331c6438b88de9f2f203c5994f959a12159c2ff4f938bc6179446f4f919bb62dbc6c588e319923d4c25d4f8f84020ab26cbc66f1b2d3e3657e840515a53e2e3578d349f13130c2ff4f87813a02841324f858266199a7c1c4c30f0217ec44b8bd09f030bac17a825e9eff128444e44bb8bc612ec2fd4f7d98561b8a7bdc4c30e713de64028af4929705044a582989eef2cfc3ff8b3c9eeb2bdc3ff8af89ee7217442d83151dc13dc615087c29edf06ec2324f6d802a004401f4f6b808a098a7b4c10b04c53d9e3d7855f0f6d3d96022850c9ec71f7c2dd885a9ec31c543ea87ae9ebf31745764f5d8e3e2dc27adc81711613d6641287549eaf1ffc5bc4f55862221827a9c6870d062e4a2fac8970bea1cd27a8c5e30bca236a7a7c6830b6d3d362de863b0dc53d2e3f68063135d3d2620f88b29e8f29cc51b8b949e8b1e2458244f989f213dc3714f438e423d062f6889c9e7f088c10f8b709e7b07043724f3b9bb625d279cc6730b6f16dc3714f37836a124a79ac31f08c508c6132826303d608c2799ce1d12e93cc618f8a249e5f261c6644f2d8b5e1b8a795c41b173d3ca620d83689e4f34b45674f258f0a0c7c6804f23862a2182790c41f083a2e5278fc5e711393c7638a889c9e37239448a42cd84160f8418c829105993c6609e8b8c9e2f244c47d4f158ad63322789c0b50cb53c46051809f0dd13c3e5978f0d8d4a2c8a534ca69002a0044009898c9e171324004897c9de33bc409f4f09831602d40af813e9e0f12f427242cd8fae0b32782c7130e323bfa781c1c51e0323a44964eff80721634272800913093bf63418efb898a17ea77cc7131139) (ReplayFast.packedGroup 6 0x45dc464518586061f0a8c1cbe7045d460618684508c9f07ec4f089d900d6003c006800b0806101446288c313361b3436786c90c9d45fe154844107b945f60fd89e113b201ac007800d0016100c202899b118a0f5c76cc6c91db145ee46588c084b30c4410d8029005a1d8412c828713a945e636084db0c1d45de1838099107a0aba8bac4df13693f864e589c3003e348c39c8fe10e6945ce26f8cb70a0e1a8c2d78706a2e310445d0516d91be42ba4e6c6a51d15193e76c8099060e0f7231ac7dd115111d631a8db683f7193c1d889d9139a282422a802b001e0034005802d07e627b41ac8383074e0ea44f489f5134a26ec3bf8475136a1c4c112916d0e8a1f9c3f487cb0e260ec44e589c3001e003400f800b0ff62064407881b137e1f0c3e0828f055207ec452867b0d1e26345c9855116de061c04c41fb8fce1fa431b89cb1386007c44f9171019a05a42fe86030222226c39780e103f63e4c5b7516d8efe228c4508a1d0d1a1a3c8b8447593b211544e68a090c9e0ec4005800d001e27b4016802b07e60d641c189e913ea0e9c4d283a9137645cc500877f0c6e45b423a51738efe272c4e18d5b0fba1a14346868f114645c410582c320123e0439988631dae202c44c85bf21fa2e128b8c9cb003e45528b7c7ff178945b6036800f001a002c8b689bd0f1a45bc157883106061d5a8b7c2a9104a091c3ab516d801e003400589a513ea130c022850909aa3ac41548825048e1d7a758c9f5001e003400589fd19731f4c7584475939a2824006802d0056193c1f98359074e01b403783d5080610ac216847908ea22c412380990ff61d5c3af84eb0b42166c3cd8bc1197124fe49f88a2a2d720546ed515f985616fa8adc5a10ebd43f62118369033222ca87cc56711413da6058813e9d4f1aa44598655080604cc1eb4b5991d225aa327c00f001a002c32789ec93bb106c1a190fc8c9f27745ac89d9139a282420d8343005600a4007800d001600b47b48383071e0d644e883df03ba311432089e913ea049c30b89e501fe3a9c26181a70bbe17ec337864f21f13da620d83431396270c00f82bf116235dc610836906ce241c0cc80851bb625344f489f51ed20fa466490a38fce412e34688a09ed30f0c679904a988b00ac01490a296b327c44e68a0913ba276420d834308aa272c4e1802b001e003400f800b005a27a43428cc506b20e0c1d383a9134a26ec4509001057e24144588c21120e3da24e6c9d9001e00340058b5913da273421784370872026436886cd131a29242f3800b001a003c4f689dd068631148af89e8939b002c006800f139a230c46788cd22b627c28b4c59122cf127429d515980160034007915913d945966ad89f4a2c7179c745446d805600a4238846d024d2d664e68b58a2c319ec87c4fb18d623ec28aec0ed0c212d66015802d11922304239847906b127364ec89cd08722d648ae88cf22994576007800d001610e44f88c4522ba231436981ab16f627741a189ed13d2392c8afd11b13e94576007800d001623348adc9ed003a45664f489f522af1a146ad515591d225ac1f751538da619928a7c1530ccd453636788c496b327643fd89cd229a10e40498095001e003400588c5119e23344f6801d16b226d4126914f13e92d66007806f106e27f42ab8b58a29b003c006800b0da645328a7c763112e350c4ea802b005200b41d38359090a0a0a4e6c9d9139a20d442183010616003c41f89fd001600344da871b0ff6003c006800b003a26d44fa8763005200b46a189d5074e0a0a5accb591955273604c800f001a002c419801d13ea16942d589cd229d45461f983d4a29f003c006800b118a233c4f68d5b16b3003c006800b0cde199452449cd813220f4037806d1082003c00689fd001626d42d285ab13b22734035842f13ba2d641a18bdd001e0034005866d229b179c4c6514b87060a0a8a4c301067d451e35188c8a28b036c69b4903883e240a8a1cba910c1450630e8d08a27f11a40b48462a27b15842b18d22a27744e4232816b02ce342289cc17102da342289bc6a50dc544d640586b3115d44ce07281c6a2630c5c483885c982f1b0460b512f81ca0442896c23b065e0c3a895c843013144a611c843106fd449e0758368a24b108448388b0a2470aa43e15121825203944dd511f88220d9a88ec52b1379446e88888a0a233225c4e589c3003e1a3434785f10e621cd43f4820719dd445e39485fea22b18744f451139142177c888c89d0e4a17ea887c715198d44362e081bf0dd5442e45089ec9b7336e44df51098c8604b2880c029005a4402883c1ad024d44163678098a20706d4093510186760a3287fc6a31aed43f6072838f06d143ee2f38b6ca1f3199c4c650f79ea224c410650f58eae0bf419e50f38eaa1d6c4188246a1e31c5c38c88daa1df0c7c12f50ed900a2172874d0e9003943ae34289f094630c7c51850e989ee26d2873c4df1aad43962ef861f1a59438e3a380e31e7d43863ee801ca1bf131486ec4bd1719436e015802903a203d409350d9835211220f3c1e703be1bdc0d188c4a1af06940f150d58fd20fac45450d3844a1c741b590d181d6238a867c07300e21fda3bac7750e8d433627084e316e1432e25684f2a19318943568e0aa18f039455050c587ae0b4c1ee50c3833e1c22176c2ed03e60a5a736c3d707b6)) (q (ReplayFast.packedGroup 6 0x3400582590c2e347423290dd137a449c2319165058a272c4e1801f134a0c4c4f4919b1e2a274432089f1037646846c588fb0d5a15942b586e2a343003c006800b13b2096430b919503f6278422c8d1d08ca459423182c521ba449c4d2831313d2466c78a85df0efe270c00f88f1122600cc06785ff0e5e12f4130821d11c53c562ef845913b2096430b919503f627844e589c3003e03940db8e8b06da184c2c9821d1bb63c547cf512788b227648ca8347224d466e12c8617232a11640fd913b13c145f61a385e51139459668e9164a2ef00a40168793050d437668e90dd22cb003c006800b114627b286ec77d03f627848ca845913b2096430b8d1d08ca118c4e589c3003e0b1486e816b0ad623ec664893522ca0db41b3818b11320d1c1a288e309721cd4106825d0626143428485871bb545964e590dd0ad6007c8ca81fb13c2116412c86171a3a118c162846502d62e4c4c989510efa3b84173832313d2095c261850d0a121b848acc5870b85437668e800f001a002c45289ec9a3b2764007800d0016096430b919508b207ec4f089cb1386007c4f689e907da0fac86e889f0fce332468e877d0986180c2fd889b0bea3d440f583669a3b272c0fd89e10016003400783df13da0fb400f83eb21ba1f9c5c9899311f6244c44f89e913b2096430b8ee1137a34744f8914f0bbe34248888347019d453e0e18d4f21d71bac2c485c0a1bb002c006800f13da22840fd89e10016003400783df13da0fac1f689e913b2096430b919508b2272c4e1801f0d0a1a344f888fb1a3a279476c8cad11321c6438b8369015e238a68ec02b005a27a4005800d001e0d647708a0113b2096430b81fb005e00a432085d713760ebc2ef80e50f2634743094ee188b22764007800d0016096430b919503f627844e5801f22b227c44f68ee1137a19044f489bb0bbe3a2c07283690c2622642c989f50eee1f746ad88a320aa1cc443185f908c20442770c9f5001e00340058a110016003400789ed0fba07ec4f089d904b2185c22c91951396270c00f8ee1195a226438c87171146356c1b483ed07d61a340578b8c9dc31f7476cc4c3195a180644b85fe88b3003c006800b03f627844ec89cb1386007c206840f13da18041f683eb08ae27d422c801d0eee1f7476c88631dc227c222cc60107be27a4005800f001a27640fd89e1080a266c2088a0908060f5422c82590c2e27b403690dd13e21a1437286a3119220d441382aea1bb18041ef81fb13c227642088a09119645f276fc4df0b811806007800d001627b476f8601140207ec4f089d90822282420188271186232c005800f001a28444f8800f001a002c4f6864f8d0a2292300c00f001a002c0fd89e113b210144cd89ed0822282420189e913ea3b7c8a790eb0c69096612c89f10016003400789ed13d21a148cd425983f627844ec864f14121044005800d001e09644f689e913ea22cc35190dd140218048b288a48c03002c006800f13b227b41a28347113622640fd89e11396270c00f83ed07d645dc44f87e711f6244c47184bd0bf6180431b80cea2ef272c4e1802f0052003c006801f00162284656866f0cf61a344de898d11f6175c294866511c6135429984bd09554376007800d001627d44f489d904b227b41a28347113207ec4f089cb1386007c6ad87dd0eee4594347868d0e620fac86e51658016003400789d913da27a4346868f03f627843278a09082246544e589c3003e228c4588c211166119423182eb031e0b145ca464f8016003400789ed22ca19bc4f486850cf627c44c6917707be46848d18a011196193a8d1c00b001a003c4f6917707be228c3ee89f4a3431b248d089f4a2ef002c006800f13b209641a1899b13da459433789e90d0a27c433d898d0d921a343478345068e22640fd89e11396270c00f866713ea054c8bb91a107d6227c47d893511c612f439887370efe08328d0c00b001a003c4f6919503f6278445184650fba06d450088cb0e154596007800d00164594508519f93764676072836ca2cb002c007800d13b209641a1899b233627c445089f522ca1f4c50089bf1196379441388c31182110c3668098a337276412c8345068e226c0fd89e11396270c00f88a511420fb41f589f50c5e1f9c47d88e3233312f42fd51978cc61f1212cc00f001a002c12c89f113d218bc4f68685222627d212cc1fb13c2276412c84111412002c007800d080a266c2019199119627b400e89e913ea1f743bb8ed919e6453c4df4ed98016003c00689d903f62784202899b08222824201806b07be115c1eb885d0ff63b64464514f801e003400591970c6a2324337867b107a20fc4c6914f0131466612c89d903f62784208864f1411465e007800d00161b248c9898ca20b1b34882425984b246560fd89e107122762086c9cb1386007c3a387450b2a2dbc5c984c51f8a1cc4103856b1f2617ec0868600a32719ec4525121898a3c5c067425993ea27a4005800d001e27b44ec836906ce07ec4f089cb138600ac00f802d2242119423483df07da0fac12c835901ca03ac30e89d10756269410e825121be3f82890c0db005600a4007800d001606d489051918bc219ec2fe518f8e82183a8c6c2c108c5462e41388d8a3131aa4631518785520f72895c841225545de0fd89e113b201b4007800d0016100c202899b07aa) (q (ReplayFast.packedGroup 6 0x43a286dc40103f600ac5048435001e0034005895306f6036c1bc90db119a233c3cb89f1048a1d3c46490e9835e02643688d731319436e20081fb0056282421a800d00d6254c1bc90db14021e34124830b1185436e0fd843506f221443cb874f1185254e007800b001a10040fd802b141210d470b89b500d6436c00e837912a60dea86dc7932201254e4fa8765001e003400591af142100ae4fa90db00d61004007800d001600ac4a987930f2243a2016c4f7003900ae007800d001627d401591a5003900ae03591610f1a27d486d840103f600ac007800d001600b41ac83df13d222944518cf30cf61f2c4df898d234645cc1bc8431086602628b9d1850491458686d89f500d61004015800f001a002c016835907be27a467988a3188a26fc3e589f111a246f286dc00f001a002c4f6495393ea07ec014800f001a002c0168289220208f410d801d1c3226d2035c9e900d646fc4f8406b93d227d44f284c31a4610040fd802b0052254c86d81dd024e4514351806a93ab055c333406b8cde01ac015800f001a002c016835907e627b40ab916092a727a44fa89e50986003c006800b12a61d84691866f0bbe10040fd806d005600b432389d506b20fcc4f683df1d62228c3e587dd140223448b989f9048a1d3c15687c2a37f003c006800b13da00ac0168c4506b146161859184a37317848dac67b0bf546c6248848d110a234a68ec5e7237127560fd800b06f20df421980f892a727944fa81fb0052003c006800b005a254c4ea8289047a086c4da84df1bed254e4fa89e50efa10044e589c30056003c006801f001600b44a9835907e627b41ef89e9188a46d4452868f114633cc26189f122321f2c3f489bf0bfe33248df89b50e263f1468e889d040e26ec05980452362236a8dfc1fb00da003441287570f860914156511d8622223a4a9c00f001a002c00e802b001e0034005802d12a60d6471e89ec92a727d4007800d00161f744f6440193ea00ac007800d001600b42008953003944162d7852a88034414036806b005600b42008358a20b441488e51bd805e00a400785d70a56222c2d4882509e546e635c8610a2eb173c445510587be003c006800b13ea27b488288a30fa627f2882c00f001600341ef89ed220a26f48dc89e903f600bc01488a30f962294342867b13e226342eb91a30a56135427985df0c26209406d87c3079a0dea882c8512372003c006800b13ea27a44e5801f0efa130c8da88a30fd22294342868f13e2018c8828997141246ec28384d51eb245d28ddcc2b0b8546e6007800d001627d44f489e103f6272c4e1806d00d600ac00f802d0ec20d641ef840113da33cc4df91b52372228c45287cb0fba1fa4342867b0d1e28044f8898d1992468c8828a09237627942618bd1112e1c6438b87130bfe236c4fc80c9104a27443e183cd05520dec07a8098a3771d844fa89cb001e003400f800b0f261e344da871323761f0c3fd88b10e8622bc20990b0a37707ec00683cd055209241bc5105919644128dcc00f001a002c016802b06b20f7c4f6806b00da10041d889e9237226f44fa8761236a07ec1ad89cb001e003400f800b114622943ee87e90e4e1cbc3478a0119921e4c8db89a5223217fa8dcc9f507be46d41d881fb06b6272c00f84c311461c9c452868f0fd2332460591b78be6227405981ef121546d63f3868d115146ce4768046a363136428451af93ea1c4c10d87451c321fec50488c90d464512882c1fb087e230c1bc88c5061644128d6c43f118546ae20a8b94a25710fc4cd446d801e0034005846d14213c56006912b1e29469e3428d229b7320a43e0446d870600ac007800d001600b42368db913e14476016802b06b1440e3898cc69b730d644f68c4587be193a236c38313ea07ec036802b0052003c006800b005a469c500846d136a1d943898c45141e34744dd839713aa0cec880835905061e4c4f683df07e6086c11c89e519e60ab43a28db9195931164fa87130eca280436d83830056003c006800b005a0e4c1ca89d513a20d644f683df188a1e4c4f28cad09861f9c26f87430a0e14242c585c3008e23d44cb4c4593ea1c4c0fd802f0052003c006800b005a0a3414483110662086c3a384d5188a0dec07a809909be173c88e4c4583f600ac014840306ea440c233446d870607ec014802d08da27841c989d50f1e08f4144446d870607ec622843108660264417846d13aa1e3c880446d83f60e0c015802d072e27448d5835906ea11b2622c8d103f60e0c015800f001a002c016837b06f2385c12289a5072e27441ac90db188a27b41ef80990c8245142e786a3114a19bc74951ab83f60df43af80db09aa46a62ef8612a34f27d41c191a58056003c006800b005a254e1ac895313d9347662286411a39468e2a888a5114619bc3e591a18cca467e2d587c0a33720f436888c8a32b06340c788b286830bfc1a05177919221b44625165896e17fa893c43f119143761c083a301f13c5618582489dc30e8c0ee848c9b0b069c07c4b8b919a2e2a68ec9e913ca00ac01486470c86177c26f81dd1b0a184a5c5c43511851166179845893b32e2c116445985ce118a12cc39d06f107ee4fa800f001a002c7708a0108b227648ca81fb13c200a40168d1d08c60c4486e89bd04b21e4c8bb828d04360eac8cf425983f627848ca8459001e) (ReplayFast.packedGroup 6 0x26b645088a5115e22c40b682cb0bf615a447f89ad0fd6446c0cd889901660ecc3a187450b2607d4179835f010a24024f2c00b007e01043b08765136a2786412875893a32f8c4e5c4e1138714fc25542578e2601ac01781fb04ad17162eb878d0a5511b630985930c2100be5e78a1d005d095e79f8b6f04be0b145c941fb84463e043a2409981c618440c7811080db06d4386406b841600be1038b8c80570e842148e16805310d400fc3a106fd002e88a81fb0056002c1cf89d0801f20ec891400d906e230a005d161001e0034005802b03f627d41ce89a50efe0e6c4f0806b13f2272c4e1802f0052007c4f6825707da27a4036846d137a279487491190d1a02644f88b93199227f475889930e2a12f42e287331b9a081c50088db0f1a175c29584d522f52796036800b001a003c8854099801e002c006846d137a01b412b83df13d200ac0fd839b13c2436c4cd89ed07da45844fa839d134a1dfc03589f91396007c874867b0d1a26345c989930b8a373450088250f1a3b1c3ab84eb06e2091472b80988b8b27d44e5801f0b8a41542c58e1488db01b412b89e90016003400789ed005607ec1cd89e107da45844fa839d134a1dfc4e589c3003e32b42618ed90e321c5c7b280c91142158c5c6406d84ae27a4005800d001e27b401581fb073627841f6916113ea0e744d289cb1386007c3e9889f137e3f4403689bc84af002c006800f13da4584236802b03f627d41ce89a50efe0e6c4f089cb003e33cc4df8257235e42f451288a30fba1f9c397806d172627944c990f5808a3d948ac850880db01ac4fc81fb00560e741cd89f500da1f2c3ee8a01104a1e3487a91bca35f003c006800b13da00ac0fd839b13c227d41ce89a519e626fc03589f906220c7c500882511461f2c8d791bd137946be007800d001627b401581fb073627844fa839d134a1dfc18f825704ba1cbc7b285090b0e28444fa87e722c2272c00f88a521d21a3c82985c284af01ac4fc800f001a002c4f6802b03f611b44fa839d134a1dfc67989bf11461f2c3ee8a01104a46bc18882570e6a46f44f284c3142146f601581fb0736278403589f90f1a223c2d785d713e2070c87486ea84af11b403589f9001e0034005802b03f60e744d289f50efe33cc4df88a30fba280441291af06221f2c39288a521d227c412b8261008a26f43c685d7111d095e10d82570ebe1d5c26a878d0a1227928d7c9f50efe003c006800b1dae097c4de821b19094586007800d001600ac0fd89f5073627844f6912b8fd244061f588a29f571ae468f486990d21c327d0c78f187501ae01581fb073a01aa71fc4df1413179c352860e821b086c037c0db070101ae007800d0016269403789e113ea00bc014806b13e23e842ef810d137619140e18da7137a28243078e3f0dd12826007800b001a27d44d28fa1021a26ec6d389bd00d619144f8873b005e00a435186af0d4a28248b084d50a5214b43cb888310de23027d0c00b001e0034508406b801e0034005806b131a28444fa85e7001e003400589a50ed201bc4f0871308da04344dd8fab040e2f8c8028fa11bee1d14880912aa34b0d2c1e1510193ea1da44e589c3003e0324866831305ee098c08584689f4327d4103820b1396270c00f822304aa2dbc6ed9101019a3e8433c8b92a2f7037c3094fab93ea003c006800b134a3f1425e84c50ed21c4c08689bb0bce01bc4f0846d1396270c00f8be3200a45ec3a291a31f563e046848b6f0cfa2e4a8bdc9f5200a179c007800d001626943b4871317c6272c4e1801f1e7e0324895d19113d9401607190049f570324066826104be04147d590058d7634d2086c02b073e07ea035c02b03f627a41cf85df13ea192c36d800f001a002c4d2876900de2784389846d13762f8c8b090050e8a043407180df225601ac103826104be04147d58d090d1e27b2895c7fb103620245048a011fc31b248bd410d93ea11b403789e1001e003400589a50ed21b6c32589bb200a468c38987450ff645842ef8be31a6a1a8c8958fe1037a043440d8809141245ec50051a38632082c12f4fe193ea003c006800b134a1da403789e108da272c4e1801f0222045406680c91f5611a412f82f7040e43327d5c9f51396270c00f8319062609747d58fe0a2571a8c0fd800f001a002c0db86c30336282423288c921b644aa802d1610bbe27d4007800d001626943b4871317c601bc4f0846d0446087c0358d35200a06dc0cd9185822a095c23450058446087c03585df13ea1da44e589c3003e2dbc866895d019234242ff91010222131412a81bd0d2640145e7406b9396270c00f806aa2c3177c4fa800f001a002c4d287690e262f8c4e589c3003e184c6fb874301c6037c1118f3f16de12f4255895b0e62157c3d0853ea20327d42ef85ff097a1da438989cb1386007c089811701c6037c0de8f3f04c2098c10583130219369e3b484df0986369a874c00f001a002c3428a10a1b7003c006800b07ca27b278ac3ed12a71a0445244018d7e22ca037c02b073607ea035c0e301be4332015c40103f601ac0158a09086a0dec1bc895321b601bc46188c5035e3c52037c21b03f610d44fa802f0052003c006806f0016233446790e9136a09246fb809709aa4402874c9f103f600bc014806f048a43a44648753108244062ee852aa1d3036c007800d0016))))) (q (q (q (ReplayFast.packedGroup 6 0x232c53e923b9ab629c28e8c6b90bbe293430f8a71141a026c4e491d0a4731f748ff51d18bfa17ec45784bd23a1488e2a9922299c71f2c671523787ca228a91ac3eb08c548ce2c4859710b548c62a98664a45f0814916c0c706b148ae18f846aa4531ffc63552278f0a34aa912cc3b14a1488e0f48988a4430e54232521f90ae119a90ec2c508c509ce1c0827306f5486e1cf8a54a433103c0db8464a42f05541ed52159226033a909c0c7232148463f388a0a41f19fc450520d8fa61cca905c6530f4222ba904c1051509481e0b39053a0a61702902c9930b81480e044808701161a1433d8a6d0d9229a2900c627196d47fe33d88a0a3fb1a1465551f582aa19aa6b2c0ab01521f2c3e98d64a0b7209c53c4dd58a46091a661c7fb106e21743e78a7880d30d6c540806906b6330c6ea8a510706041454280ab014e1bb44658a7d063e3ba452c8dd30e120d3c82d4069950229b4032806914ca1a8431180a7014a0224043808b0bbe1a142fe80c70252036c07f86111ae6030c351866714d134362ef8d0ca0b71bb405380a5010e019445e86c907ae056406980c3025137561ad83ab198534e629884ee9987029c052808723f5320e26a89ad8c3a46a2082d1f902090c5605480a5047a0e9414542f98842203418a822105f1041e075836120b504164d68a7519061d845388dd5198634e453091f514ca036c05380a50bbe130c8bc85fb0bfe031c0b78129149a041c07280e3020a29542868563141a026c4e488b3115e100c17b838117fe2dbc10d823d14ba2e4c8d18a50869b23941a64c839a7229844d68a7523ea036c6418a711baa1df46618a6501b6283405380a5013627242ef84c30c1e17ec2ff84d509ae031c0b78fbb02522934072810514aa14342b1875b043608f4528806b04c1320e05380a5190547d653289ad23e947ee098812f017e03fa8fac5df0c22375466151e98f96223a089c397008a044a69cc9ad14ea283405580a5139213d45388dd5198647d43b087910f1a294453e8d390c2a184445784d5112e17ac2f4880b0a52139425a89810e6a081c46f4d39935a29d48fa879114a2029c05280db23d20e0c1cb8d38a3d3036c53a878d14fa1e4452887611baa330c53880ab014e02948f48a4d025247f452a80ed01d647ec25a852909aa183c2ef8a64a3f7031c8fd85ff14c947f605280a7073e04ba8f4c0db14ea1e3453e879114a21d846ea8cc314e213d405580a500d2039407180df14aa47f429484b523f61344307849914ea283404d89c9115e22cc3fd880b0ebe086c8f451fd8ea230741c051fb941a026c4e488970bd222bc39a880d1016081c5b851f581560294034852f0a6212b42684cc38156029c35186af0e1229b2641c383025e330c52649ada3f229c48fa89ad0cde29b46418a80a3f3187453251f594e226b453686af14e226b453686231156022c04391f4935b26b437651f58dae47d28fbc5c10dd147d60448087011629942ef860f1ae212d465285fb0ce219945344c838d5e283404d89c91c1222846688fad183e1fa43f3881b1f622e524d6d1f514ba02ac0538a81135a1c2464191f8935b13dc3b2873b141a02ac052809b1392022c33788a10f961f4c5328a790c3a177c2fe85fb135a12d426187fb14c247dc29451f994aa1d947d691f51156235452e8713141a02ac053809b13921c2435188b3115e100c20a84130ff6203c47e8a79123647e453084df0c4e38343a3904f21c6036c10d837714a147e639d80ab014a022c8fc90cb8a5e432c29851f98e7602ac052808b00d221dc8fb852916d613428fbc4f309621f028fac8d1150213dc53e51f3810a25041164e218152029c71051f1885247c40ba8b7aa3e301c4214839b06b20de41ea83d7040205cc10c8267091947be1f28abca3db0cec44651eb8f9a1eb251cc89b147147a62728981130a237c475820705d2097a8f3c6331a51479600c80d8a3c70aac3e351e187f20fec03b51df91d626e28eec6af115e183c2ca84e4a3b719d43548656a3b30ba482f51d7914222943f183e91991438e824860f0c2a206444b85e90bd6438a8eac57f030601da8e9c17302b147463299093116616440c980b102c20bdc47e8d8b16de24944718f99027e473e1a4889c9de3196c329819302ca3bc28e6c78f239708ec3ab4cfb8fce33ea2d8c5b70dc61b942d8816917294726274875aa38f10e446251c594aa004c00880151409470e19d8894a38322948dfc6df08c946f64588c21232a0bac5b751af914a0afc45183c3078a308423284630ad62e4c172818916dd45ee57d8ae71bd22b4276cc6331db145b62eb88d10e21458601380250e71448e3ab875509d2090c0205119a2fa0d14471511580c626bc3f5510b88362de41b387fb18f526ee5268013002a00444dd45bb8b761a0c4f850e983821a1c37250b5863a2e52805c49b2015002e00590b4a14f002c8534f6d80163db2766c00b1d993b8e0058ee2811f002c0474ecb80163b2a046c00b011900f6005803c8123002c048403f801600fa020c00b008129160058a449737002c5cd48f7801623da03bc00b00ed436e3c8875aa15b15bc2aa4eb182ee055a512c7dd179d280616882ac93f3002c4fc49fd8b1242b24fcc7fb100a29144da49f58d86105445a49f18d5e1b8a4f4c899016622bc45887430e8a126c0fa82f322d9) (ReplayFast.packedGroup 6 0x36466c8875e9b4b217444f84669ab32a0436d8a0d0136071c6ed831719862174464889f0806119a4d1c7830332183436285b30a16430402343738fca0c7442e40a5833a2a040a188cb14fa029c034866f0156480c384864114c236ec5384069833a050c2ef861d119e29744658a7d150235c425a89a300d2356453a406980d229540528a51062a1e446d240a580d229542ef80a7014a1e1418f85fd018e04a40988cc301b60dcc63bcc770c25268e4d181429b4b36cc5304d718c3a348a6acc0a7014a18746b88d090c26031c06d812899d3194c45085330f961f020cec19d02861bb44d1c64114c2185c53889018986348a0ceca810156029c33792030e19050e5408143033a2a1448086a30156029c386866f134629542ef8a4d0c3e17ec6ac8613093617f406686ed0136272432384f5114a22842b482cb00c633a44be83451acf446c26449a3918a10d44d14d5981b603946ac8a549203067454281430bbe293430f8a810156029c696861114aa036c480870d0cde35664628c47134710fc6d24901833a2a145408089010e022c364920314d2424c8c9813307be311c61c8da4833b050c37685df149a187c5408a0d015602a4053809b1392067453e89a30e1a1a8c45988af0ff60bdc44888930f961d84323878d1ac21e4c53a8a5114e2227460d87331faa22849238d2d0c22081c83d808501be24024d1c1430dda191c0ce8a7d0bbe293430f89a3150127a62018c7e934719bc50680ab0152026c4e485fd0bf622846e987cb14ea225444887611ac21fec4f4889c833b2a040a186ed0bbe293430f80ab014e026c4e486471836491c0ce8a5d16d2268c351870d0cde374c45088a514ea1f8c1f68b932481268e92384f5141a026c45988af1a5a1844307840b0826201406f8d8b010a260c2728a71000e1c5c480889c833b293430f85df1502491c60d81430dda191c27a86db0156029c0ce86a30e1a19bc6e988a1114a29d43f182cb227220143b5923a833b02a405388b31a5a100c52a839b0929050e5268143072a0e3c52e8d6714a9050e54081430d1a19ec347866f0bbe293430f86db141a02ac053809b1392067452a80e51a5a184c23686a30e12191c27a89a3113e35641f58063199223ec4d390bb113244642708dc500fe10343628bfb06d9371604d8a0d1392332485d834511fe25045c990b116de0db40db9185045d3566072846d0db6283404d8a5d11a2233c53e8a85248e35641618d5f1b1623ac47e88f1132e24b42df81c910c604543c280489abf203473d4d59941a026c4e480631726265c5b785bf101a476442f49a381ca11b46968a810db6228c4d18d5914b9268e04d89c913460b140318b93134e357c90c86c49abf283404d8411237a11926acca8111a248f453e49a3941a026c231840d0822103c46ec8eb134e1b120ceca81149a187c04380890116050c33d8a690bbe359c52e819d1132268c2368c1b01b62a1446586c914fa23746ac88a308c611ac3e78403020629e42ff84b523a1356623680db13ea227c42f8d5f0b12183a46ec31f14a2237422b846108ca0f9452c839d087e0dea4d1ca81149a187c6b38a5d010e022404581430cf629a4346868f0cde177c05580a70136272489188cb0d9229f4384864709ea2da45c988ef1346038c0db8611022a066c6e2804896d30fac81d49a3810e02240458a690d9222ac54086db141a026c4c989a316de16fc36283170c1e13546ac90c110c229443b0876b16d229d26acc7fb05ee2324231843f1ab1448e5408a4d0c3e359c52e80870112022c0a1867b14d219bc2ef8a0d01362a1446a8105248e1bd4323924519c649045b788b114ea0bac3fd878d08c6448c1f28bab14b149165408d6714ba050c346868f013627245c991af87d646bc451515f8992238c05985fe9acf2a040a1868d0d1e177c526861f0db6283404d89c911a2233c53e8a85020a306c32384f51ace4914406924716de376c5c989910fca457c45192498586218a923c0e30d861842922ca810db622bc361923b24871f9445182c310b948ee506809b1392018c5c9899716de457c8ec88609f370e8470b4d67815202943b0876b0f0a359a0ceca4d0c3e177c0ce846d01b6306c54288cb14fa27d46af860f0b1243045288bf5043608f453a876b0e91357e271858714ea43046198a5093eb165c7cd419d950211542ef889d010e022404581430cf629a4346868f0cde026c4e4819d150a235408286f50c8e35846af8a5913ea0fac5c98ce3116222cc3fd86c3248229d45d5912299c7283404d8413082a2dba4fac1050c8e358454081430d1a1a3c50680ab0152026c4e488a319c6223c3fd88b113ea104c5b78b93235f1fa45384d5f941a026c4e483e5081646ba0ceca81119629f40ce8a5907ca237691e88a2833b029c0a1866f0156021c044808b150219ec53486c90e1229342ef889d033a237436488c9106e357a8e8ca7d0156029446487fb106e29d43b587450e86086c26a84df06f229841ce87970a550676201843f174229520a1d1d10bbe293430f8a810136272491d8a7d11a2232c52e8a85020a191c2fe80c9019a17ec45288a1181215a416588e9172624940a1819d248229d43c68dab14e14906506809b1f5a2dbc91fc4131869067607186c3232a10540ce523ba4762a0291ec7dd14e1474654091d1150a)) (q (ReplayFast.packedGroup 6 0x3ac1b549e59aca24040328a8500d229b404d89c90ec21d943be87770efe29d45308a7d150229446d58cdd1eb2233464284e914ba08dc4f28623015a299434288a921aa34246fc83ed224135965408d652499492e034924b14d949360348a6d1142492e3428a64a48b08d41bc4d05880a34126b2c065150a1f746b28a7ca483138c864523d88ca11ac1748322a477209c466914f885e230a660c765179d24065408a6500d229b43428631244a29f40328a850136272466087e90fce35944668a5d062a2e4c4c98901229d33060348cc0a44b29940348a6d22ae2a0290fc6450a51486e71185faa3b710d47cd51af81c20452891c933041942ce25884ee99c71c646714fbda3be208a76fc7cd10b536ce21a8d6387360de26a2c4351939346e3bb8d1a990b20b4642497b91b61a1c66446ed903622c4179918480cb0194532410587ce42ca053c2c7172901960348a6d15021a146ad8a7d020a2974053897b07e6358c52a86ed18aa29443bf88a119661f2c53c83d516f601943e087fb104a351453a4065826601a45368089010e022c29991db00ca29a26b1c39b1b6525ee0348a8114da1a143178a5900d229b4506809b139240043578fd28ddb100c0348c1f14d919264bd8954820b01a4536862300d229b48d78a751156115489187fb100a29f46b1881b10321bb41ad8a0d01361abc082921b243e1ba476f81010c9213d42e089912406376a76fc06914da1abc8d78a750dda0d6c89188191036201453e88ab08aa1fec6b1921b243e1ba49018a0d0136362c4758919132e3b7c7de521f8eca01a45368a0d013627240e081c30376362c6ed891919923ef43a084df14c21e4c52883932345486e0348a6d14ca177c77e52198ad61594375520985860c8a901c6b523a3105445951af80d229b437691230ff61abc08291d114fa202c4069203235e040432251af94c201a453686230d5e1bb489187fb235e026c4e48a650bbe43a42dd860f09aa1d543af8791043629441c9831f2346098c5c988ef0065480e53e806914da188c1ad8a0d013613d42de86490dd204040dd8d8b12323ef426a87550ebe08f43cd51d1820a01a489187fb08aa22ac6b1878d0c8546be3b0877f244901962a98064a30b1c4c3a2512380d233445364f8b8c323e2a85ac6751965374e0fe82189b8b1f846644dbb8e261da46a14d918ffe38524c4c8d71121019604380651312005c155815693130224033898902aa0ab26b1c069015602a446b88928ddb1bb452a4ce383d61cca376c06918ca29b2034c06914c9119e0b58464833b26c466441438d0219fc5c940a5802e055a034c5df0dda01a45428143033a2a040528a5d0c82298460d846719c619bc3478d6314fa0ea46c88a551b8a374c6dd507b916638860cb86109ba7272404d8b93141a3c8483088b30d862dba6e2d03d1b7729646d9c4291c4136463c18c1b141a026c4e48e071abe2dbc5c987e511460b1c7bd8a709ac72a040528a5d0dda050c0ce864114c201a454280ab0152029c4688e930d4622cc65b840314ea124c6b18e3c99c701a454280a514ba2a0467186c10d86364453e88d1015602a405388a1114a1f2c1ef889113d2124a6c8c069150a050c3768467014a29745408a0d0152026c4e488a1114a0b2c1ef91391992376c6af906114aa29642148ee099c72a043768069150a119c506809b1392338c53e8c171142229445788b30c220b2c89c880d032e2e52671c069150a029452e8a8111a202a405388a5197622ca376c069150a185c082446795021a344508a810d1a029452e87e30ad229f446886ed0c2e348a052ca810286067430b864114c2177c18a89a301490c561f6868f114902960a1819d0c2e177c0348a851502306c05281010db6283404d89c908ce46bc4748b931bb624b46719241038e22c453a880d05d629f423483930712294452a878f0629119e2338143033a1904530861700d22a140528a8102021b6c04d89c911da249c4c88cc9038e0fac6ac8393071229440238a551b2229d470b831508061e3c53e831d1b7536463b884df1146142c3f291ba9ab30fac45182c508d5119e0a1819d0bbe1904530861700d22a140528a8102021b6c506809b13920e0c60d8467082222c489d83ab14a21e244d18d5916de376c5c983191b75356604d89c906263e042348463058e2e5a4d1c68d097e17ea233d21b028506760349208814b01a45428415116601a43618a8480d3050c0808a810156029c0ce88cb119e29f452e861d0bbe01a4337868f0cf61a3490187090c8229843c180a514ea268c69b861308da13546ac819b031e119c18f8a511b22086c11e8a5519870e241b644679986119c2348dc5119135664558a810db636cc3628cc3134223242018dba9347067430e8a810286232c53e806924061a3434785df119e297408086db013627244d187fb13ea23242018d591b662da4474892d038e119c2348dc587ca0e2452c843f14a936ee54086db013627244938cc9038e0fac2334db3941a026c4e48da5862e42d26acc40301da062c52a843f14b20f9490f88a29347029453a819d0c3a2a040a188cb14fa029c034866f0156480c384864114c21e0c33d868d0d1e177c4678a5d1156040436d809b13920dcc66488fb11d22684478892d1346183c26a84db1ab203b40cb818b14aa369418f8a51047a) (ReplayFast.packedGroup 6 0x29f2990c2d7067d4c7e2cd84eea63b19bc604531b848a11141bc53199082210c853531791b22302884c0512211078e1ac812702fa078a952c6cb25494c56198888ea2d7205c8b5505da27a4172989c3a318794c4621c88c2a61f37944618833214d4c3611e837c9aa3188c3578685114a354460f530b8cf61962984c88510ee0b82983c3ff07fa01da982c6670cca0534981c54b00ed4c065148b58a5ff4bf4546838915114bf61ca838f157d41e654d839515ed0ac616982b0878f0f2c1e3834906960fa41f38b8c828741840a1907925f7202c84d5079883e40f483c8ddb23ad050e830903d1166308435f8ddb16de050c8eb52f98d022e5297bc04f0a514bd62318317063e215c11682990e8a22641e152f3880a3ff2153c2a700254bc642188c2a5df0fdc1fa8076a4031ae490052ed91623084653521d859648728c6c2c723190e161c28345043a447a975c3d325594ba6414882b00214b9e3e087c7060e20a47df52e5a5c62ac43b98b3aa5c71d943bf8ab2a3ab2d043bf8ab880cb01948ea400b80ca002a766c0651d993b8e0328ee29d970194765401380ca004a008c065002100560328014973701945cd48f780ca23da5e4c0651791013e032804e809701940254bbd80ca2ef203bc06500ed4b861659154a5bf178c2f28b72a5bb01941ea83d70546053403b52db8f1a20bc96cc4eb0eb14b5e5958c1516ad4b560328a6d0022005400980410eb14b4e4168c850eaa13ac53852d18e261d943984d898c4e3622906c71524194b3e46190bf07014b365aa841115f14b2e3ba889906d54b26563822516613ff61c48ffca3c301948f052c785be0b741ac52c58bbe188c2fe86e51f76059c08181c5019e244449450178dc6405c82952c38d0a32ca960c4051ff921a643388689f7f019400a8fbea23301941be875b22321d5a95fc17924a94af622083d5060e23225cec1b117394aee1858246a5733f5447d52b78c4232da95ac7c70f820c1c15652b380ca004c008801513354ac620292af87123632956c30505591dd61128774a55716842588554a5531a6433352a78036153c15752a580ca152c03b8699028e199a09acb9311be032c09a80bca547024c04b84ef2543006407c529f9086232292ac1a724a94a762018c149b7b18cc3be8dbca53705b45c952998806309294bc14d07b543363c990cca52b23448f6529387ca464a78dcf1b019d2f361a18bcca5230894114820ca51f0fac18e8462a51b0fb423388a8a517332447d8ddb126a3a24898528991ce24da943c1dd0e1d3ff61f28343181248dc81e8c27078a0f0c2b581650f9e332422c81f31ff94a163428c089ed3196432981951ed14a0e41988c0a5031e4c44a527f809a14a293ec715195949ee0d680c49f4716647d1527981e2023293bc1af03620dea93ac2cf067949ce03286fb03b623dc44852718472327205dc0bb027d49be11b8288a4db09143ab526b83621d5c3aa92698b4e29c2933c80f1b75499645988af0ca60bdc2c88ca6a4c709041014eb58e2a3ad2930c4df0ece310a92fc5710aad44de30c9136a4bb06b4224525b8cda19940bc8156a4b301c4350525795ca1f7456f52558186055a929c065118a446446050a780ca00448534dcb8e26372a928ce4b162619ec590524f8aee1a82926c5990ada1772925cca50cda19940bc857b0d4148b611c8378a44b01941548b9aa44711148f551f9907a23028f5c83f118547360328013002a00444f6517189e644a6296852f0aea1342890c7cb0f823a9288cc1ad1779442e026828ca19b013414550bf861629b60328a6ca15f392c4504a418ed22902802c34322153fb63e690be9d6f0e1c8b84a258f3a3ada423c76314492116032817500ed1a764228097108d1a6e34d80730d39386e0518e1a9e033c447804fd5913244627e8c7791a0501ae012806a9f1f1dcc6a14f3f807243326d3c0371e7d187e30f8da69edb027c7f64f4793ee3d1a7a7c71523d53c1630f90048c5b18b47a74a1d8ed2287277fc4a31dfd3b5e2548f049d9316ac7644d858f123b5a6b2c7691fa9358641891cc93fb028c4fe4ce5807242ba644c8370ebd30c61d0912896b30c0c7c74a0183fe2802542c0650026004400a89b4950301940098011002a283a53ecc8914e929e60618d8494eb0194008801500262912538c065186129b60098f6c94cb2c747c58b5694c31c74270874294bb106c6134a598d0a37e252ac1bb19c929463548a4d8cea1b8a506c43f06f101960328a7093cb225c2fe49c98032055a480cb9313f902a63598c4a81370b1c161825e81173dec12e850c8113036c043c6231ae501a60ff821880cf2d641f84065a44a35940328a8514fa233452e806707264484528406794fa2a04890924b1aca019454288cd14ba49343f487e70fa629e40548ea9120229348fc89e500d2294443688770f86283404d80671392229460483df07da29644748b9305562454477821906b20e7c52a8a651fa229840198d610f1a45f453a80cf044a180c397826080d32404526806914da283404d8089010e272404580c701a6299434283150bfa46446648f51244629a2890c901149a47e45408a7d015227943c78793075629d45308713249622941ef8a6517a2416e2618dab840a48b430140ab85561f0a054d24d00ca2a1405580a90f961f4c82d888e99bb))) (q (q (ReplayFast.packedGroup 6 0x8149e654839ae22c7a984d30905c24d2c43894818b5a00529f5d3d928fa12bc256940b28fe12d40d893eb27f22dac4148014a8ff110422180150da220cc2d64d6d96862d546b68b569ca71b4441e8e52a8fb3264125547b959a1f3c56754799ae22842a3bc7fd1a5551d656e8c1f15d151ce32e88bf0f8151c66048aeca8df0e345cf544d8032154ca26546d8d3201daa35c5df1639517604a945ca8d30394545447788ee11e43875287919e4a1aa33c62b0c3a2a42a2bccab137d51162d58014a7b34f6412594570cba51140d88c9900363b2400a5465a4ae22825e1c2a11786004aa31cae715a22d247f18ab8a8c32b7c6048af2a6970c349a5545f9ab62cbaa2ec09708a532e68e680150026004465c545b8ebe3772a2cc623166d51466918b14a7b3092c64c940b280e329420184b50ec251449ec9456a7d71a8c20193eaa8af092c64c8ca500325136a26866ca8ab35c458e5453a8062282a28c019289a19bc3b0866d036222f445f86d114e200543af82ff1bba2244a27d40311422ed2a26c1790352055a125c24b0806329433287c1117e31fc9a2544b9d0e0042a24c1a90ccd511e564838f152d511618687c0a88700442d191f4a7a72d3c5a493d3161951065a78ad11692370c55c4853914a1a14429543f96b61b1ca1ec01500221874508543b8c4e187457f5439969e2d5c68f8b52a86f2c7c5748afd250a2ce2a1acc59139d50ce5a887cf16a950c69f18e8b151550be04b8448a85b235c4488794a857025c36b542996862c3c5a5942789be310aa12c3df281d508e25684eea843030c07c541f969e203c5a4541195c62b7c6738ae4a803146c2ba85d8849750041259410a827004400e5411a82632942019410a82732949f884b50ec22df400a8011239a32e64df8cb91355504633284b50d464faaa00cca50cca5044a0986a3280150761028282a80312d42019400a7db03049f6541386120c343649412a8370d0c2ef8bdca82712d43b0941328333774a0bcbb51d4a1cc458a9415996a2cbaa09d4070ebd504617f830d281612d44488761080622f49ec4bb596822d3c5da8b52a81f3a94451540d961218cc58c540b8a3615d426954098aea2242a03c511095a133a10ac21505c1501618f8af2a8073a94a018b40a7fb0a9410153dd8882110c009424ba7ba092c25a8ca527fa1992a01cb4f0f9a2d4a9fec1b1002611049fe540191664ffe5a18b5119ce2d529fec7610806478c9ec53fb916622c49df880527814fe618683050f854f7600d84d1194a01cc9ee53cd9bba4f329fbc8d111214fd630e8b1ea7e748dc57e53cd8e6a4f345a153dda7ba4fc60d881a90cd14f7600b93dca7df111c2228012a7db05d40ab53eb8ec24f5a9f4c5df16354f9e58c871b162d4b269648aaea62f10d498b53e5963233fc58b53e38bbe2b629f0cb57169e4f7e67f8b48a75b4eb458a424b8496025465280170036134403993dd82ae19aa9edc6d10cd14f6635193d791664f429eacb3d16762c149e9c4df1a0d4f4675c8b56a79f4f2c45853cd9bba22c439a93cb967a203c59d53c991961c1a9d7cb57163e4edc59c424ba75e006c25a876109a2329426780750aea1e343c991e31bba025c201866b0cca0f4c35186c70da216ac1258203040a22cc9e253c78e6a2d029e2c7351685092e125842913130cf44c453c396ae1abc59b53c18d5e2cc29dfcb550d5e2cd29decb4709be2c2a6eecddd167a1c6c59d53bb963a2b448728a9ea7732ce452c8b1ea76f1a142fd53b58c462ce29d7c4b5194a4eba9d9cb53169e346c5a053b18d5e2cba9d7d1e30cca1b1c9d4d3a927414eb63428b2ea7534ea49d5cb151632339c58d53a99d4a2d6c9d491a7165e339c59953a9996a2cd29d3caf915d62bd462d8af6a74b1a1457853a3994a19929d0cb53169e339c5a0539f8ac63f0a9cecb7306cd4e6e9a391c5150a00448e690b71356014c4b980310eca22844528c21120a1bb49ccc7e7272f0b2c5ca402d805a26aa9cac0772727152c76553918f861fbc47b938fa3c24a5a9c6c1a7018603fa9c5c8d1250d4e263b29184a70f105c20c8b6ea70b06e4372819902294e0e11188130e894d1e0099346a12b234484a53818aea15ec388537f8fba1cca9bec43109294dee19d878f05154de6414882b214d4dde265852b0ada12ca937c21324dd322e2eb8c8aa6eb04f477f5373842e0d629b8c971084d4dbe0b38f6ca6db0f94679536b8fba48da78cc1371e313cd61c98f34a6d348dc55e5367994a14aa9b2c0d301894d8e46688c2a6c3111c36788c8a6bf06ac1ee8b9d05a60aba9aec91f027d4d6e4aa923ca6b308e41c05357888a111c00a53558f224b629a9c32f05054d2622380f707014b6642092d8a68b4d149a4535187424c329a7c42907ad4d3611e83a10f1e44647cd534b85fe22429a4c1b10b560c349a3c011002a27029a2c5ab03620c340094fa9837a3ea29a1c43314e20e6c21890a706f94d06064806aa67f20ec41c90a6a67b224c44582db06794cee49a88faa67320b446688c6a66f154c95a5335873a385a999c17d03bd39861228a6d10823982998c7cf10b94cbe1f19006a65b15042d68575096507861ff81e09f0b30241e2866f1f09456628491590a194cae41e88c8a6530e749165327a4a22292992cb05161a33cc5844da9872e36a2991c757048a) (ReplayFast.packedGroup 6 0x46846ae553b8a362c5aa9ccb530d0a2cd228dc51b169154de4048dda94432aac5108ac2aa6b20146ca55339ae22b62a98cd7115d954be5818b311aaa2ccaa96c0f5214d54ae45288a11be21f3ca94cae518122be2a93cc5d1ef222baa92c0e51e51548e57d8393157154860cb8b6e82370de408d8380a96718aca59551f82d611aaa8ecb63234f22bca8d880f16922c5c8d38b30aa372d3c59991a71631522ea458b4eaa1f29b4853837e9d7f3afca878ae2aa33030c01e4f8d9f1a2ba2a8bcae715ba1a1456c53afa0464ebaa8acae108162bd2a7fd4ff15c554460d79510aa27104456a5511834e19a2a87cd1f15c954368048b94a9835304458550ba36209fc24951a18aa24682195c29d06560b82795c343071a3caaa84c2a70405541e01e803f003d467e2a8919eaa0b1abc56e4f799ef22be2a81c5512a031b1c33254ff95ae2b8462d8ae4a9fb2184162885aa4572bd49158ab2a9f70f241e282ef0531367e5a98b371692367c58654f98da6092c8bb54f795822b3c5658c5b159953d641388c69c3f05dc70f53b7802642dc8e693b7142153ce58b8b13256e2bfaa78cb3317222cc2a77c0710296023c15654ed9e2229aa727c48f09260eb472754eb8e6a1cc43f094c9a6760832a4fcaf9080a2b3a756cead1585526e2ff816f0bf55016a028ab0a86329d47678a44a75703ac79f53a3963e2b4c8728aa0a18750c455e40bf817e00f2756c40515d9146e3428b30899b3ab464c84cd0d96526c333851d0a36430a266c4cd27563ab49d1949f0d8e53240168ca529d31f0418387c6a99353249d554e795be2de456453a399321b249d14eada7561334a64924b29ce3ab2a72cd7715c940565708d77159500b6008802c9adb2d0c80a8d6c805b47345428013005a4d1aa5cc29d29ca023a756cc9909a2329403980750cd63fbc75d80171d5a52e2a73d24b099a4eaca6487950a36144472986d31932134465280730cd61f0441f9494a9cb08cc10154e380224734542801313560074a70c7dd25a1537e1088202a9bb20fca6dc29d0f85535e0a8808c91732e64742800d0da622e464487c3060629d2a64ce851932134465280750f8e3fbc15392b4a757133412584b50ec23264a6b94c9293e1a8c9d586cb0d8e376433594c5278f50849e353aba992527c3518c99096a1d842688ca500e619ac92a93aaa84308e41bc8381074a5082a6cc84304761d7aa6bc4cd0f2e092c3b094d5096a134465280730cca19ac7f792550d464ffc9d586c7292a52bca5553aba7564ffc9d09403282252149eb92370d0a106c5788bff158d5356a0184b5194a19943648b5b290a4e849d687311d5e225c58c93b71665534ea6593d0a9a32354386819f03bd533e56484f7159d533627b8af8a997511445754c9a80612d43b08c99099e32943c886651bba1b24a278bb50e624eb2a63c5a51bb153169e88ebf2821530e56a94c188222af2a5fc1d522d952e63e2942b05594de615387c2899b32642668793099d1336266824b205a1e349bc8ca51fdd52de0a38151296e01da9bcd4b90ff620ac9748829217e4de40098fbf150a26ac1c08dbb238952f66688af0a97719944bd866aa05b40b43cc88250f8152e665287c0a96f3dc404654b5969232dc58654ad880a2b42a14c37b06f200f411f90a69d6b106c561497b83564fb2266c97b0ec2527c75a84cd0a361e3425a8c990d961b1c9e88dd909a219ac03986a3292a32e446883331a9932e665c93d6899b25eca4f8eb51932092c25a84cd00e601d4a1494aca967189c54754ad8d461d84a5654b190620ccc9fb54298d8e376436586a30ec252c43cc866b1d76525400b833104720acc18787fb115e50a2a58c66b24aa5254a57c24507013ad6a4f86a312f6092c25a8761099e146c3c687931d6a32642688ca50cd601cc03a8ebb24aa06ac00b86d7012e16ac124898907360dfa75aceb527a132e64578cb9293a528e4078a2516913ad6a518eb5116552b69e894aba7ae3ad4a54cae708362b4275ad4a108363ad2a53c51d0a361c1aa52c3431aee3ca4304889ca9472b9c5a48b4f15a2203c5bc4eb59d6a2b7aa50d4a115913ad675a8ae2a9432b3476d8eaea93f32649d1549d95be102c579549ba05a1334a4cc57b0cc9524e92a8272a9132b9c2058afa99732b8c2058af692f7133c28e851b292625ec3c984b50ec25224466924b197220d4a4bc333112132e636886d3197152560088156a9271b24465948f99321c1aa44d4890ec2454c25a948ea92319bca3e515395ce2ae45688afb071a1014a31497b849645dc36986d112f62e2c41a90bf22a54f1e5369153a14e0e024bdc24b2912133c3c987611bba12d464c84d1194a454c332866b00e61564364815724aa02b41c0821b291e2d045018a4314fe2c7459b8b4915724f1c6fb8d710416081c270897aa91f52345128b15275a35c2a46cdf129172c643278b32a9131e342675487880a2bcaa3ed461114a32cc6f85445a88a20143ff8b44a88b2d1c4078b4ca7b31b1c2d643cf860a0bfc170424ba7b251f412584af0f8e4fe45b583d30cda06c4a22424b84960f3c33784b5290b35c49d5547fa8061cc4a2853eb88821b4400a53cd842e0b82984c2a30f8d0f3e125857b09a61e349ec947d095e12b4a05947f080612d43b093eb249619b434c815307a60f3c03b8b8f2612)) (q (ReplayFast.packedGroup 6 0x5740398499096a1d84aa184d30f1a1e4c6ee8d8127ca009475f8ae7148629fc58e8ab9166e515410582070d064ffe66491b191b60d2c6634ebf944a5232758d48715bd32e60f184af0cd60d54aad94bb1fde1a8c12584b50ec232e475893a128064f4445188b31be23abca4e4eb180323aec0b980711d621a8c00d84b5236208649ff8ebf07360d628d8c7612362234ca8551b18d461b1c00a832f091a0e84a624cb9896a092c0f18355095e3fbcaad866b00323ac475d8173236201c4256876119721e3c9e8948b11ae50acab0548b8d461b1c00a88311fce52aa65cc6a3096a1d8465c9556a7770f9457e51b18d464eec8d8876127a20e6ca5553bb91a21b1c249833300290f465698d2d15410d560f184af2ab61d841e8835529a9435ea6c879a86ab078c257866b029a556c1e886c91fde1b4400a94010d4612b412584b52a8620d486b94a30f1a1e3c028875f060609149c693e50c860f541aa83df0252522c67993baa9471a8c25a87611bba2d6c6c082052946132ca698b1d0bbe52d2a69d3e5144a5022a51d55d00ed221617e82e087a3078c257955b0cd605347f786a3049612d41e888852946534c265879b266a46dc9ff54d38ec212d4aa98015049601dc14d91e107a9528e1f98761096a0534aa980150496557c03b84cb0f360cbca5183a729a5557e14d83d4a9a739a424754a391a6393a8dbc8b32abe347ca034d4d96364f3c6b8488587a2078c257955b0d4612d43b094d287a3078c257955b1fde19ac351824b096a1d846a6886d110a528cab583df07a20fcc46b86c7002a0c3c12291b6aad7528c3c6886d095a006c12583d509a601d415783030ebd55a6579956798c62b22ab2d0e51519547640e89b1207d528e442886d029a1a8c12584b50ec2528c1e891e10996547400a9409061e559c10d8a2527c1528e12584b50ec24f441ea86a3096a1d84ab284cb2945559e59d8b0514322c52ab2c6a3003612d403b829b002a1b1ca1f91a6a947502445794a3279550265848b19168a50346a04d4d83c612bcaad866b029a3fbc256824b1a9a1e3ca0491e107f20fcc2ba95611062224417e875ea36f46dc9e84b6796ce4f5e1c4838d154d46de9eb91b715f6318c5685561802a0cf4ab0540987aa559417d9408aacb006c15780152ac2558e16783d49a9b078c257866b1fde556c0a6824b1a9a132c03b91e107aa0a6c167956100293536351824b096a1d843cc9563002a0cc4a0483d523c23534aab5563896a5472ab0c59d0b562242aafcaf718c62b32a04c29b060e502403b4d4d8aea3532aaec29b065a4784170555b9fde4684a748014aab32acc4078ab4aaaf2d0c5a88a2516ad554e363869caa8720d44669496aa3b1a8c3638b632a3a4ebaa86cacd08222bdaa80c15307b940b63c6878f205953e62d385ab0ebd528614f82028d3b1a749f2541996a61ffc5ab5407a59a2b3a9fec8d11d254f4e57a841115954f3ea9c8b1aa76f0aac1ee53a995922bcc20893cea36f528445184111fdb2bcc3e98af691730e74a8741e39932078c28e84ce85f34f4c5ab42418d0a2c620f1c4cf099a32948fa84b503c61e3412082f923c64ea234ecb5b282e1c54a8d42f9942226ac00e89ed22ae2712120c4cf03c61e342688075099a092c65291f50ec2555417c94d504820fcc1ea869d011e0aba34ec3f307aa555429181ff2a024ff2120c7910f1a12d446a94a70d8e09044d289bf13563fb400e42418026090415293fd06a60f5217cc4cd04963294aaa84cf0f221e342688559280e47d425a87611d0a22e48f189c10f821f1c508803f134a00c40298973003a27b42ef861d0ff60a3caa1949b140a306c17c8e072a19078e26684cf194a1d8434e91b70f26078c25a91f509a215649db91e327a22d6c33286a3234d078e12584cd194a1d8425a91f509a2156434e84cf236e1e4c9db91e31bba147c5be94f900260a941ea86651b0208140f14d818e6a4f920f1c3f327ca1a8c1ef801316b64ff411f80ff06aa0d3c0f1948b19e62c745688d81153d4f965ad8b41275a51429dbca11134a26d404789ab006225cc4f68091011a2714389862f0d0a4edc39a85e30bca01ac973c60302da22928dbc69d099a32948fa84b50ec246dc8f19418a36f023c048808d29c51a762688559099a502c2678ca523ea12d43b095550d3a1e4c9e491b725ce4f92aa1d42907020e7caa152e79bba47d4102873525cd4f963b084b5099a32948fa84d10ab2555434e84cf0f26502c8db93c92aaa47d43b092e727a2199436393e5137e28944f653e580264ff410d823f27ca177c6ee92670c3a1cd4a4d8c1b2882009451287312942416453b8b450fd2381caa8c6ed1729499e58b8aab1632499c56152e79bba27cc5378b3b162a2ac45a189ab167a55349e581e9115e331c36180b327063cfc68351b78762192c3ce91e325ce28444da89ab0062014c4b989ed0e2635c430e85df0e6a1a3c2ff820b11f6018c664889d131e46dc4e88fd48d3b13346529555280e502c8fa87972aa255048f182130d3a4f64aa9555582a61b2c3345553a7fa08cc01655518d921992aa7c61d162d553658a954b8c3a302a9fed3fd002555263138b06a7931b249e45547904e4e52aa2c7c129d22132aa1d51101f13aae04b8eaaaa83023c048808d005954fe27b8adeaa7b09141bc4d5da9d2) (q (ReplayFast.packedGroup 6 0x574e97088a4a3570c548d555c392ae2d1459e8ddd2b85574690e8a1cab872d3c55a87611632571c3768d6513f628ec53b95c32b9f3084ae6c6c30c3a2dbc5c995cb8d1e5722ae1cb191aca570c347861d2b9344e445255c7898a1f9c39855c3963227ec53b88ad0e8642c4262868d2945255e3b0895715662cecae18b4913ee28dc539920d144a32cc679820b0ace57160b888e912d6332445788b3102a45ac790841507dd570e59d87610c962d244fb8a3714e648345128cb319e60b1c2b3817100c633244c7954d177e1b0c8b5554d8b1e459a4abc761101e55344ab88af149e274c55c8f61a41a28946598cf31a0e1bb45ed82c70ace05c48584957901e35e435189572b6629fa4abcddd0c962fb467f8d0717b6164c10f82250446203c6728f61128e3654303895711393d860cd8593044a088c01b808512e2109430395c31139255e4ab8061052e3d82ae1c34b077a369c2518bba92af256c4a38956aa9b2ac43cc876109ea5532ae0c8d12b7f0774645554d962a28cc53789f3101e37744578d07270640bc5ed8ce5033625dc7c9889d1e7e2c545a0800501664504aa695bd8d1a1322addc19f02e6077a4abc957000a14ec3d687b70fae0bb2adcc2ed0f6d56de4be84c6ab6b2ac46a18ac8ab6732ccab68bbeab63036c5ff55af81b60452ad6c6a327f956ae468839b0baa221c2e793072b534d0c24755a7a6860deaad2c5d500ed568e56b863315b12a1e1c98395150d56661c195991db956865728b79159d567e1c98af69a6334c4333559d8d1e1a34664559b81e600f2accc0d706b138ae0bc866c9b1f189c26f8d8f1c55565e06d950aab2b4e2c5505593811a283c047839b2a1d56460a586668a1323ac4cb85088b8706642e1558f9b16434e38f90d2a027088c80945c3831e0452284c5090a1615842e14f6787ce0fa41da8f671e415636552838d1579501e977934ea7a722cc4579407100a4f4aac5c3f505aa0f52254c7b30f5e12a438d853b14e63cbaac4cb0d16a6340c59b558791a6125aac2d4451161534646a87070c825342ac1c68516715606586957f95fe1a145815443a8862eaaabec83506660c3a81ad03516f94a0e3689282aaf7137c586557990662242abbc5c9112155d621e843b00251bbe0aa86ef175555cea368b62aae30774384556f8cce19940a6854700ed55b6337956b8a661992ab0c155175643141eb866d28da060caafc5710d415576862800aaaaf4f0c4575553a8da54caa50c3f50a465282005c00b07ad54ce38685210e15542e2ef8d88a98f1fec7b8547fa60a51b634b946ca89f4fe441592249b7315446dc540b88563602a00cab9072e2a7a92cc7db17190c966ed894f064941be5f38230a06b1534048502d8a9a00526a6c07524b11bbe336857123c2147e1eb83db060a0aba266d08d00ed0d561f5903484970fac90e88a283c7092c19681e3099a2e6446494c7108223148bb929f06aa19bc37784b50a3d1bbe28e8c988a3f1bbc6a6451d802a054c33644cd865a078c1aa857b0cde092ca0084cd003212bc336817924aa055c03b819f289e2e3c81682d3059e41bc25a940b09a6492c28e870f11aa2ffc24683830a3d513e2bd866f096a134c3c69484a8030d542bd832d03c619bc25a8ca509a61e3492594550d3201dc98494528a3f520ca9990051ae22b0a196c3550af6134400c84d30a3a502c65281e30cde12d4925866d0d320cb428f8157033e1c3c377c8cf2989147e12583550af613440f1924b20de0cb434c8077194a19b433784b502a64c24a4294011196005441a88c6865b0d542bd84d103c6492c34c8ca50cda0064269851f0a3a502c33784b5065a49540ab8095033e1c3c3778ea92a891bbe3b08ddd0dde1e5ca3f88d5191a519a377c8d129890cb61aa857b03c6492c34c8077194a19bc25a876126123774a2783550af632940f1924b0d3201dc98484d30a3a502c33784b50ec20cb49c5946728aa514451294a2865b0d542bd84d30f26329426881e324961a6403b93090cda054c00d851d281641bc337824b096a1d849e891e107aa0b44377832d10da1c3c0ef950b2a630e7c1bc550ba75235c493346ef8dde0922761cec31f1953564529454a9a74c1c17054c5a8aa54cc6049530a95b2c4c2de8afea8f3004ca3c4e6395560894561432d8cda054c19694811cc60052a55cd71162d528e6b88b18a903173c9ec432d910e0cb4a40548da95a2b9aa00c833118e220c2d653af8e361d1a8d3cafb16922d3c66a8ad0a33f1f4c5794ebf87ca2ba25b5c6af1af1221656e8c0915e11bbe181888483c72dac1aa866f096a1bbc0f18d4d96b651546a68cab2a35078e1aa857b0dde1a840c18b6b03c6197c351866f049612d43b0919f0da21b4ca0080152a86134c3c6945527ca0f5c75f519f96b612d49d784d30f1a469a377cb6b06aa19bc25a86ef29091bc698384928ddf0d542bd869900ee1bbc37881e3290e2dac25a8761065a22443fd86c90d4622bc9e84b6b83c60d5432e8b6b233e53a43fd80150da61a8c33784b5115e520aa45c8af16ad521e36386cb002950ae5638685158509061208b329d770f5417d848e9b030ccc249435583c612bc1aa866499730e34561435583c612bc3b0955b19720d54a6a4cd995863364548435599721b24368940103c612bc7f780152ab60d5400c866b1d76) (ReplayFast.packedGroup 6 0x3c1c4ab95a9163a2bb445787fb2bce01cc9c955e7944e279c58988af103243e46b288b32bba2b6420195f0abbb400479055d18dd256f64c885c0ab5326243898f070ec222bc40c881b17da00dcb03540795ba465e7908f4d8d1e3d324c4d0a50e263c1c4ab879909ea21443b08bed006e57cc8c78989163a2c4c89590f9189622cc20a8b6f1bb62644aee518fa9da298c3178a6a9313115446b88af2ba21fec03a87ef0a96174c4c4889105f61f12852c7131e0e255c3cc85d729aa463c1c18393071a0e5c85294070d961b1c8cb95a914b5501e2eb94d52b7a501a852caed15224294468930703ba45b424b833928d9465e8cb95a991a2175c45788b30ff6100c266869903b645b424a8641066626ea8cbca1f150218742ef8c1b05c634d444e88b3032e465aa03c5d729aa1c4c3b080372be622bca0387fb2bce2bb2a03cc4b116634dc2ef8197113a465e6c580b7123203ba8c7c9570f32175ca6a87131e0e1d845f680372be656a48c79197115e312c45996090ff62c7457690f91aca2344266815d1e422e4c56c8b6f029a108ca038ac2899b23dc26655f1a60e58145bd518f813a028453182630c3a177c8c788aea32f3174af98713006e2fb4ae88b1d15b243e46b28fad115e22cc3fd8403082a2dbc5c9815d11ee01dc15191972189574622a88b32c063594af855a992ae1e642eb94d51e0e56a4ae8960b15da31f4af3560b8ec25826af98713006e2fb46259607abae22cab02c3d5029a578aad4c5d729aa56a2ae8c76118ba57cc389803717da175ca6a95d1163a2b6487c8d65115e312c45987fb080610545b78b9302ba23dc03b8f71218a0a8c0aa8b8f1421574622a85d729aa58146b295f12ba158163b085d729aa580e22a95f30e2600dc5f68c4b116657c4b00d0f923554a6e0e1863d24321bac2b092d0a21b15ac6b84f07a536255c3cc910d15662d2478393c085d33e0445882e905e6097a677c2070e5e180c2fd816d19dd3c1e35195ff15ea0e4c78355ff8bae535446895e70ff621c4414882b11622a1420181d50926554e6b5870ca9ab1fbc0f195e09e0f1b6c27a876122562c5c18a89f7146e29cc36086c30c3a177ca558b932b9a24a44c08313082611a445881c705ea098c08581090bfe3c1c4d654ab962e131434694aaa21b4a6c4ab879909ea21443b094d513a628545278aab1572554c55786b30d6a18bc34290f9196a1bb43f48b6f1bb657dcaff8b9313224432aa9caab0bae293c38986a30ec20cb4af095530ec21bb487c8a4f142a274c89595ceaaa72a9c46895e72aa61fec15b94a7116157a637690f9062a44aca5388ff172630844aa8b6f0646063c23454d5a9aa57a494d55ff8d661ad431786851bb63ee4452899102d257f62e086eaabd34f0cafd95e90d5e2c4aafdc0a3013e57e65318a6b0c5e1a1437555f78d661ad45b78b932beb1a2caf6c3ed114953563cc85d725361c4c35189570ec20cb4af095bd29aa57ccafa8afb2be20e4caf655f58ec2234498395e70ff621c4414882b1a86473456881d519f957ce111881b230957c620194892bdf478496e55ed8e2600dc5f695d10d822c74af586c30c3a44ec5ca55eb963a1314a2a95d98ad61cc2a6ac7612bd25352adec5d72b520e4c1cb8a5b2b7a292aad4c0a1013a1d84131822514a6576452d88d107364c1caf38871105256a2aecc0a1013e576423455e9a1f21d843768d650e2600dc5f695cfa94e573aaf3c5d711a2554c3f8908caaa701dc0ed9552abcb4c1c21491f107aa578e1518076abc31fbc2a595df8d2e1602aecc0a1013e100c205846b14ae0f7c1ea8e5b07ae0a8c0aa946d246225caa6ad0f90dda35945f685d70e261a8c27a94d52bb20e4c1cb8aed152242949c555d991621fec6108a63006e175c3618b6f1726057447b846715da2344846946d2bb1119e1f68467114953565318713006e2fb4456819b230a350c81787430b263394042897709c23cfc3038971098e22747e2834b04a6535421250f98fce43e496854d594c635945f690b1098e0fb47e294d504a2547a01bc039006e1d1aa53c7132b8e1bb45f688ad230a1d0c01b85932b994a6e4ab879916762ac45a08b15146629bc4f994a7112e5784aef8b2f275a1acc35a862f196a22942fd85fd16de0b2c2b4929aabbf578438f871d112e1b0c7d695deabc30b8c40d88b108061074209842115be2bcc56483f316f647c41cd815311ee36e4a8755df8bae1b6c58a8a3314de27cc35184f51b1623f430e945112f2238c496805d00c213242ff80c9152e071c320938b15e60e4c6ac54a7a7621a8c2eb94a707260e5c5798a972b7b19049c554a78ec213d44f98a6f14662c54ade88b1103630842eb86a328a20adca36923515e62344aa994a703b623dcaecc0770a96160291ac3192469514658a8a3314de27cc30e95cd0d1a5144ae1c569114156f6456819b205e1d143a1822319ca25dc7c9861d1e7e138444e80b31a1256f42ff49578ec2255cae195d8a4231a249084d4b80c62e4c4cb8b6f0b824654374432d8ec212d46a5832cabbb2e4c2e0868b03821b9aaeccab5168a2cf46ee95d8abb72e4c0338f6f16dd0b461688068abb32c645a78a77147627ec62588b3115e206c6b295c72356575e69b861d198e177c0cb80b70c1e0d840428f3f12e20d2421255d58c5e32d43428e091fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5446ee88650f261d847b08a03148629fc5a48b4f161a2c74b038cff1a0e2f6c68c84c319d618cc3eb829e9ec33ecc87b87d322c232b452f8f61160d43deae38a77147627ec5a28b090dda346465682c92b9d3ece58b8b1914c6279c7b0429f85e607ac8588ce51f26526a13fcbab00ea0fe410b82e1053e0a6c13f4a2f91de264c023915884ff199c3328153205a02442ab41518d4621943c981510f9621dc43c87f111ee09fc5a08b15145e505213fc1510fde23dc3f8887910ee1f2c13f88650f26093c3b0815d0d46134c51791611f66537c45188a107ce560487b8b311bda2c4a87bc6b30d6a1a143448b17144e298caa84a2fa8da534a0a8ca2f04fe054499b86a310ca4ec40f195e128da01dc87b9591135543de3c992a8945f05440f1827f10ca1e4c1278761145e3ece58e8b0d16921c4c68c86332c0e0b242618ae714fe290c501879d10a2192c9818b370d661ad47d98efd29363d2a7d9c89b0bca43dc0f581ed230a22b440d83cb078623f40b18fb2a6072c745868b490e2634641648a7f14061e7442895e12c3e01dc2b5815d1e9528be0a8827f0d462194a3895e9145e199c332814b260528be3b08793266e093c3578a2ea85b36e4a168012945f2d8c5988b0313de2c4c5358a2f138a1c4c87c84c303d232b45e887e9041a43dc49b949b11fd537e56b8ad92a2e2b846f694df114957a6432879304fe0544a388b630ec219bc45288a107be537c60486af16622c0c5898af10e26130c1d38dab17a14cde00d9336a9bf1f9c5b18ad715b22b744ed8a1b14ae2b8426189890c0605b4970547183c61a8caf0946d00ee5644351946d2462078caf080770f261d84a3892a9a55221b443794d38e0e1c34a63c1d90c8d4aa66dc923103c657849bc94b7255151c650889b5006226f44b9805309861c4c87c86ed0d821cd496882c92b9950b64159378a29723445fe415184fe1a8c432815116824ec456f833700e2085c8a592312c322bccaf48d95298e26aa8a5c66f198a51841d388d117fa58841ac962301b134862a984b31a423b2a0a8c27f0d46452c9e18d4d2462219419b80750f26085ca3886670cca05442a892e92896176414e94d3285951c6a3895172c1e0a847b8821129be1fec11a83fd1c2151c610b8cc50422023cb08514b84fe1a8c432947122962b9c918961915f657a46ca94c713d9452ea38827f22962192108c21105420b828a5c6a32296586610b833700e201d41d388d1260e5864b10832b06b2512c06c514b842e1a8c918833710a21d84af4914b05423dc4a6f87fb043622c48c29514abd3199ca81815100224ba4a6d514b849e00ec50789b5142200c44b98053007e452caf454718cde51c2b11c1d50e0a4ba49fb5621875a077424b561d8aa628a2a38c76110ca1e4c13f82b72c3e085c19b8cc52c3a0b8414e8db928e20052b0fcb0d163a130c6b8561d842e0cdc03882b70d46331417082a1053a5844b0a866d0aa20044a38d61928e2586e5708c0915e9586646881d517f951c6b0c947115b15866b0b8713006e1bb45f688a10fce5864261909d2b9d585eb0b8ad6ac33568c319961798122baab0ac1511b725252b08c99b011a024401d803f18120a0c1d38a8084ff1a8c432879304fe1f2c3f896112c27581c5a056118f9622843379304ac0f2d245868ded163909fe13f960710c958262a591e2ac0f1a8cb0393b084ff582413f93c0ac1f284434289c4a4f7558493d801084ff21943519605273609fc982539b8aa636e4a27851c84ff2194b02939b10e209e413f95e52c1701cc9ca55e580ee47840c08358a7371c4c43287930d465824b02960b074e03ec1f9960f05560aa49cd854b189e26f401d803f283a34629cdc66f00ee57bcaf2815d080610b46dc939aac1f4e3c1ea854b080631fc3e2560b90ca5814b0682a90556582446b876110ca1e4c389803717da1a8cb02960f0a9615dc33688911052582ab07c0772c1e0534336560f8aa21efc2ec942cac1b4e3c2a587c6ac1705540a990b7239a25cc4c48a0ea71f4e3c03b56098d462194b03d60528fd57862ea95e0ac0b0fe419b82a3279932ee3718b930b0e264c65d5603819a0442affd1e31cb6579e2a592eea357104c8d54d1780c62e4c4cb8d16a92f206427187429a2f2dbc2e08d169e0f402c2634cbb96de17040dd86e6842b0a8410a4a1586be22724c4d0f922561bb4afb4957813e0284234486592ae1e64783898916762c5c4fb8a3714e613d44288b4910ca15643f7854b0ba6078c2c094d50cde2cc43178e09196a22bc4598f7d197521965a48b1713ee28dc53984f510a2285457a88651662146c3178e09196a22bc4598f7d0fce32ee3f482f71a95219646895ff292e1f2c43d88651166228c9398cbaa92f23442eb95ff0d961b1c4578a850ff6525a50acc5d142a2b82ad4c0111f7d4e4e2c38742a14b152c2e9858093133c1c4ab879909ea21444c489f314de28cc58a8b41214a2cbc9d6862f1c1232d445288af18961b8c165881b0aca352a852c5d729aa429457988d10bae53545198a6f13e622bc62588b30ff6206c266869903b645b430b85df2bae1cf430750a598ba2b7c50ac8b3080657ba4c4cf0713122ae45558713214a293c50a89d3115e206440d9606a14b2aac5278a1513a622bc40c881b2256580445949899e0e42948c78989214a) (ReplayFast.packedGroup 6 0x1c4c3b08b1f27ea1a141968cb30dca2d441f98b9d1dda05340aa88f71a4250b44e04eed87e61154351934f07ae2b4c201838d044a0db40c592c48def313c0a887990e021b1c36588d10bae4d1c19986f699e30ccc3e58ec110564fda37bc6c70d964d1c2158b4316961c4c3b083f31d761bdc1cd84d519e1313e3cc84f502a22aec5ab870116862d2c428876115fa35946278b390d461c4c5038a83163e4fd4ae3868521d21b8c5c989930b82162c9c94c4f95fa2d5c36386cb268e2aec3518761163e4fd48118d370c1e1384776930323c2313a776cb430e26571c5238a0715063b0418a889d016e00ba627d30305520f6c9c78663029a3bb2380c151189e2ba45ab955f16862d2c3898b1f0e022ce431786851ebd1c063808151163e313c5748b572abe2d0c5a587610c964f143c98b0f0c66130c81593fca78b234458f8b4316961c4c5238a0715061d843cc8abb2a66175c0ee95951542408c44e95c71aca0d2482d9483228212f406693fea0b71c4c44e83490696571c3478cc9130e57f446d8a2513a11c063378151163e313c5748b572abe2d0c5a587130e022ce43178f5f914a0f7c6778793074e416a677cb39163e1d848008b4316961c4cae38a0715060f9c66488a10c5e291c55d8cef278a12f48d8834922251c060a88b1f189e557c5a1876111a21a5ca36930706721c043c99621161e012c2618f5f27a11c06aaf946d06721a5c98388d10cde054458f8c4f15d22d0c5a587130ec21e642eb960b03ba1c04027832d0a521354678874307361fec9fb9141018e4b1ab05ccfd15a658268118b6cac0f1fbcb044c4faabe0fcc1d8815116ae11545a18b4b0e26281c5418761163e313cb118ec116a2571c3998cb319e60b1c3479154989f054458f955f07e62d5cb038b391a9a313a82dcb0f20b63462627c1510cde2d0c3b08cb316a22d2c38995c72abe1154b058793161e37b43f48c4f0c9d582eaaf81510ec22d2c5a18abb1aca19bc6598b510e26571c22a8c4f114907fe10c81ff2c19313e1d88a07150645540ae88f72736057403b85712c12313ab03c66f16ae581cb0555958c2e18dcaca55fd897a17c444e834b0692236aac1ccc91726376c4c981bb2bf9557e0a88b432abe58a45ab83df19e62d4458f962b2c5a1f2c16f88a928fe560ab16cb5707be33cc5a89231175627048f1854b23c158ae6b58b56989f313c4e0555faabe58a60a8962596862d5c57e8ae9246e1fa43f383e519e62d2c5038a83163e0c54b128cc8ac4f0f0c1e48409028158964c38b1f0e26291c50387610c96408c30e8cc717c60d2c1a4853f11b612f4b0cc4e10955557e0a8955f2c460544b0c8b571d82228c0b88afd07d62d2cb0c8b5707622d0c3898a0715061d843258b1f0d1a33244a289872c4e2d445a1871315764e0cb125627963e2d5c7608b430f2632b4587562596ae1a345a88ec116861c4c9e884bd0be22f7439981ef052e1ebc3da88110a75588e5d5923113820aac72d83db0352053447b942caabf2d5c57e866f2c323024aaf8ae8ac33582c5ab555faabe15fc3f888f702f24e3c3de866caabf581c9cd955f285a58644e08551189d557e0a983d707b606b415589c1018a19b40c0955eac3350b49a389c10552485ab03c69928da23dcb0382a3105220ac9a3815307b5582e76088a0ac0f0a8c9cd8f71242e2702b02c2fb112157a694b814d2bbb0c141eb55d583c61602939c333105649ca7afd46d06761a6447b82111ebe452ca6a944d2c4600fa37bc4930dee0774027832d0a51573e2ef8ac2a05716bc81555c580ee05343335591802a42da776c8f710563bb2aa8d2ef0856124aa6fc01701b153561d382170505534e6bc8b3ca80f18cc84ec4c32139465e4a3895b10cb0bb466b45b18386033a17cc6af160505463b088650f2605442d882f927aa37748cb8a73146e27dc5838b4519f643dc65995c519e5465e8cb8c4b0c4e137c70680db17da257c6838c3f116640645d9821b08060ddc56652a982d648f28cbcd79161143de3f48733058e228a511c1971c19257e051809d09be142a3f6ccfb112e268a316c08502d64d6a2d8c79d02a221943c9885121ee16c45218a7f16922d045868b1d2c0e2b9c3898c4b1a320b24459840329123f647af895f166e18b43f645b1a1ee05444328793232e288c5398a3713ee2c1c58b8ae10c66041445788b308060bdca8a841f1ebe146c59885b11149465e3c989f314de28cc5828b1515be22cc62e8403293a3d7c597862d2ba93d7e9819470944743dc0a888650f261d843898a2318963d7c5b190f917da1bb401b88b329da465c5898ad9020a57728cbc8b321f21c4c65687e92c025754a034f5f944643dc0a888650f261d84981919700ee057462588af1166206c201947125523d7c56c52a98e2618cc2618d19004a43e4656909d006e1fa479094d2a32f0adc62588af1166206c20192a929a631745768a1f14b6277c87c9196a9a72b644ed8a1b14ae580456a52a9866e4aa2511c71321ee054443287930ec22b5c511930318ba22cc575840328e30cec1d388d1282b4c1c24753038baa5352511caff14be288c4f1958116063024ae395d4a5530e9c1fe88d1091d43de0a888651f6622bc45987fb0806582caf74fb38fe2581214fc0d906b105460a888650f261d8414f93d49ec32bac3198aec853f)) (q (ReplayFast.packedGroup 6 0x124410c927b887250b232fc42f118e197c5bd51f388864f7493d400b80162bb458e8fe10cde05446048ad9294e01cc0bc818325ba45fc6dc91f3088649ee00a80111421002e7f0866f02a2002c3cc927b295635c4a5c84c328c22d02a5cd617161952ae6a694a700e605e40c192dd271e45fc61c8443055636e400a89bb150a00448e280e52a1626f2a39ca811a9e42da93dc3ab294e06040c1817f06b209f4321813083ff031c8a0400b9fc235340a888270f26002c0ff927b0302060c6dc87c30f8201a432e8359075e45dc9f792ac83ff1e4c6a6815103fe49ec03981790306579461c83aea4f73534aa3815080171e4c7f08d4d0cde0544413876100161f0c3e0954700d219740ae818103060d648bb8383073e100c956915303d2586c5ad94c51a124e6c4ab94610e262fb401b95c7097a49ea9cdcabf15aa3f8c553527ba1aa302447d8aa5157a238c0598b9e801705447f0800b294e01cc0bc8181030647ccaf492dd28e636e49cd927b1355529e6a6954680171e4c7f08d4d03fe19bc0a88827289e36e43e187c12a8e0aac32e85530cc205740c081830016449c93d8403088656648e289ed28f226d4018805312e626945cf8d65098a12f495c4a139e22284c6b28be3202d520e45e92eb0cd93f860a888271fc151468918950a52f20248c282e710b940964048855204a2dba5c7c2a3252e2e3c4e053d38316071a9e2c96d12a94d4e6bc8b18a58b0e242078d8ca52f0a8c90b52498606080412651f385564a5a737c14d1cde4a5a708ce1129822b528d3d56b1e9d35b62a1854709e50a7e32083ab01ae076473b4151853e05446b68eeca303184c2708b7306d53bb659c8b5516862d5c8ab8b1e9adb0a7c5ab8b43169605445aa88470ec235b436d87dd0e26291c5038a830c963bb422a8f799146228416381710ace22d47e14eed853e2d5c5a18b4b02a22d5442387130fba281c5418797049e1d8457e8b1f2046571c6a5c8a3062a22741f588fb03de24d410648b591462284163868f22aa57f4664429f82a20a7c45a8b3f167620149d888ae916b05443b0879509ea0a7c6a58f791dda2d2200fc01f11693de627b8d209a9729ec4ff8a3f16a62d1c59a93bf0e26188c87c8e0921ee525c3768d4a989f2cdc31e8a9e920335245a4432989ee2cd214fc15112022cfc59d8805115e24040a887970f2a0ca459d8b3f100a1d847bc8b3b167e20145a08a971162100c36186c10d462c548c0829f15be418481e9450853f0e9c1f991f1189e558414f51818bbe2014458840314de27cc56494e701ca39946af83f307ae26b479f8133068e032405e4f79874e1d840ee8641009a2c54098812f0c3a177c06380db0bfe26b425a84d5116214a47bc84030ba209c4983848c98972c5431b8a96920305443cb832918961e545a48b470fba24043b088a1114622bc4598171101a202c8c08a9913ee28dc5398b17295634dc0cb80df1e8e2dbc7cc90f6a3030e9c0ee8641009a2c5c8a2812e92032d245a386db09ea1d843608a73146e1b0c4fb87dd1142228c480880d1bb6264458b94ab2b9a40ae2df9248920305c442e885b11620b0c8ec8563120133be2fc873098970544625902b19dd007e201821b01b60d9400f8ad0846708cc9a9502b82a21c046258b53100a29fc5218a030e261e5c1278a171c32164c2ef86c309c240ac8c0499f80c6267c3494f798c823de28c0c8b1113a0bcc0fa91f2a05745f45b94f79874e077402681310a52035c2d785d110c201dc18894d498970ca40a88f7908aa1d8437688b318961c0427b8a3f13fe29ec38995d69ef3054438084f714f61d8487c86ed1ef21c4c45890f7294d3de627b8a3f13fe29ec389881921ee57327afc2ab0405262634488a086530ca40a889890f2d3bb6402955693132624690cb4716762d245fccb170a36356a4c4c761131227cc5378a33167e2d045978af3275a20144508373116222bc3f184132bed26263b0870113122d4c59b88051c32086c53293c301b64f4c5fc88b4931313dc53d89ff147e2be459a898918963bb2677cd4916a50ca636d81510f2a13d43b083290d46348467787130e0200dca4b8eed97da1c4c45788b31ef2201440d8a7b16a643dcb0043298db605443ca84f50ec20ca4690cb4716762d2458b8af51ab61a343ee8b1713ee28dc53985df0c3a306c89588a320aa216c431880d08ae5734459432982a21d84677832902a21c04389876117da00dc69084f721f21bb453d8ae515f2549c0828d9510325732690cb5315f654d45734cf195162a346048a9e865305443b0832919df2cfc5a08af3100a2c542ef861d18360dcc45788b108265142194c1510f2a1e5c3808c4f19de2eac3328667029a054ca6885d10b9601dc67887f304fe155c194902c99e348c4a5c802c99df19bc34b946d228247840638359073a33bca0188a1234d33be8f095ef05460f6c0a98661230228d2627c217042651b4ab78bab2a811c0658d84f716391bde2f280ce82a31bdc0a887010f262c3c5a586270d46408c65b46f782a22d5c380879915761bdc5748c4f19e22ce45748b1f0d0a33bc4524cf196861d8436386cb0bae4d1c6788b4b148e281c541864b163e4fd48118713113a3594ae392d10696416c25e88a707d200ba627c1512c4a1bde0a88abb16ae313c37b8b390e021a8c0a88b431696) (ReplayFast.packedGroup 6 0x45f41a28fd51e7e23ec35890e8a94f1e4c0a8886d224e232ca3cc761144a32cc013856728564f5c659866f19e61d8490682c702e20f7c3e983b12b66199429987b5051e07b4178829707aa253420188ff12ae296aa39cb5b1bba2cf45a28b4f14ee27ec57b8b3316322ad456691f70712571c2ef8d091aca089450987470c1a0db418a840d21613f860a8887b10da449c465800b1bba1d847f0939b28c742dcac0943f0cbb197459b543f944a33cc906942b19f6009c2618171058e2c5c53188fb09be24d49488746a7372cec5828b151592137c2ef950b271f1d1c1b1889ca3ef09045a750b79966587a7f0cb63167a2c6458484c32a353efe59d8d4116293636816855690f721ec00581511f7e1b247f08793214a19bca3e915325063632852c5d70d9254cc9e4864103ce05cc3334fe182a221ec7df86c90ec23f845a48b41161a509c7f1c7fb11813f860a88fbf0d92002ca3e866f0cce0544005887b1f7e51f433786c9250623048bb886f106a06a49e4870d0022531c0ab4fbf801621ec6ee81510ec22d6c2788a03148629fc5a48b4115f62b9c59b8b4f163a19742ef8793113a2f8c8a98ab906924e0c16692831f4e061c8e68e6f906a394e22288c29b1b23048bb88351443111c8e6487b801637740a88761119621ec3518b5b09e2463c5018a4316922d0457d8ae7166e2d3c58e85df2bd643a432e889d0c1e1e4c1a4834b09c22ae447182cd11f521ee005815111963774428876109e2280c5218a7f16922d0457d8ae7166e2d3c58e862f19d6177c44e8be3069245dc201865d09ea1e4c55c839327060b3489d8fa717261ac40dd899323ed19765a48b1d0c5e177c5f18b4119d629fc5218a03161a584ca5a84df1706130c3eb86b10e8e0bd4a4d8b9489e351f4a8b93ad04821f4c91b8aed25862bc2266c1db0e190d4e2208ee3011d01a6008801500d109f62a9955a830700446c64069a4f627b2005c151104e3f84005887710f623dc3f887ef16b6060c44183ff00d21e4c1d38bfd091e05ec21b83590426230494186a3002200541a9406983ca209c441827d1ba6086403487c90aa2004c21b957c84fb0ffc4418b8b11864a0cacc8403086e00447df92b3150a3f8c8e241e5885e57ba0c1c1511fc2209c005887716b61fbc3f888f710f21f2c0c187930c86133432e89a52c26228c1ef81e50036084c2788e53118623043698a712a11079651088c311824ab435186d31cde036c13e81e5030a198c3e4427d875609f40964e6f9c1a34dc58b4a2181aa52ec2a98d8c934b2c34ac096168cbb1fc443b88271186230494186d30cba1f2415392ac8cbf0eac098827d84fa0d62266c793104e0534af7938f22fe0aac22188c125061a8c9f5801106a72a145088d411379060e3b081511fc2209c00588770fde1fc447b88790f961e6427a84cd0306269400d84d11442454c45183df06a6013c3228e6e86a7035c1a9865e9443230c94193ee8cbf0d641c1839f0cbe454c4619517080648dc9cd8af486a7081403487c90aa20d4c5ad88c311824fbc351866322a606140da8a2120d31b944424a21aa2e4eb491b8bcf15e926964d2804f0c8a28842688e6f8a522dfc27949a5934a28862a987c9255a230a0c1c827030601a43e4865d1181269606b8d8d0296031433380db01e61a8c5ad91530c2234dc9f1923715d9060e413866f0302060c1ac865f073e488c46188c1250633c49ab84470d4651ca32fc8a122a513363f787f111ee209c1fd814d2bde4e3c8bf82ab1cde110c428866f11824a0c35193eb287e2a0400891cd150a42dc3718a1113562694a3c8d090ac2177c3898a1280173f840a888270016197c4668883285a13343c9833b112228840398b7f0bb1288691d94aa910710e436988c6899b05447f0865f03c6002c3cc90a5260e1334510804f247601c499b882711061f0a510c0710752035c0eb94a6899b197c0f1800b0f3242949838151247623347f08827099a01dc2d788870b9a14547b88b5b144228b446693111716230c4608edd080610dc3519463002242dcb0786e294430ea424b848f036a074421b91cd002a0044b0786eb216d197e0058fe102a2209c32f94b900e601c499b87c314421e4c5b194c11b1a0354a778d8d0cce031435180db1a6a18548348b169443054441387c30cbe52e4038933700e6002c0f18fe114425304027879900e2220e9568882944352e40388151104e1f0c32f933700e6002c7f08a21298350b436994b70ccd288606b8071055a53bc04786670d4603145ad80db01e634d458b8aed14422b6290fc89b1481220e0a8917711863acc441921ea973197c0058fe102a252e4a55d547104e3dc410b83371b721f04a6e8553295627b4b079610a973054441381e300161e6485280771ee2197c7f08db90f8253742a98d8d2957585400886d30ccd49ee4cd8c09141d416e2ef9059275a146c342951714d6416a6c6c9ed1336283cb078c088cbf002c7f08151104e1d8432f807302ba01c41fd814d2bde4e3c8bf8c390806110c3e082ab288615442a989ed142227144da803100a625cc50789ab140a583c3178713071251e42ef84c5097a43545f188fb1faa363232fc1512a8e3ecc00581e30f32429403b8151104e0a8c9c8400b9fc20544413800b1a9a233432f87c30f821974463927b2559529e4668bfd06b2))) (q (q (ReplayFast.packedGroup 6 0x505c0138fdd1fc623e47d388a111464f3ca8b93ad285654ec2b383e702e2346c5c8905b2522298c99d4fe3919216943368b7d02f2524a7eecddd280622ec98b88f91f4e22849e793ad2a761ff4ad94fa795ce2c746898ad09b1b002c0a8883d0aa2363451a8e2b8afe19926c6c55102a220f43e04d41906a10dc4634b5d888655840464a3d962e146cb0d487b833e05cca4a486f83322372436c55104fe38ac5bf427f91ee36e20cec3e5246e0f0c3e58fdc801705443b0800b1bba0674466886d16762c5459e85df04fe2f743648c8f15924e6c1a1879315be10bc43d486d82a2067443686c910de10bc8bb486f82a20674466886d0d92323c0058ddd11f221bc3c988cd0d92323c3b08a3d16922b9c5688a13157128f63648cb30cde19942998fe3177d21be36488cd216e19bc9fe886f0baa173c44188c70cca10dc6c648f996322b8c6898acc90db06740a88a3d085e1d845ad800b1bba192c43688f922ee1a8c36886d3231e3f845018a4316922c7459b8ab9239a177c69a93c7270620d45f18b8b15a20e340768a41068a3e9a47cc42f119a1d843c980fb216e146cac08d4111f23552436c761119a37744288b4514ee27ec58c8b4f166647dca8d886d2b8e177c2fe84c30f262f8c55a8d6516ba1a8c37292070dc52d7664788c70cba2b3251ec76102a206744668b5b001637743258a3d16ba2b9c58e85df113a0d0c5688c8f188e2e2c94186d3106a429a5aec761119a1f4c9068a25196633cc8b095170ace0f7c16383e920b62c5c531806312fa2d743cc8aab09ea284c2638ac320161a8c6474b5d919a1d843c9833b074e518c21a848e947b29dc51d89fb16322d3c59991f72a362b8cae385df114212f4800911b0fd221e61a493fe84ff29bc4f988cd0ec22cbc5ae887915be10bc13f8b050f262ac443d86a30da21b4c51e930f159128f69c1838d044a531243dcc8f118e1fecada427f94de27cc4668d5509be1fec4088747118e2e2c351827f159121e63b088cd10f22c143c98ab110f61b443698a1315920e6c21a950f106a2e2a509c38d044a0d0c51e487b9562323c56495b5071a08943fd8c270806231a43cca6f13e6355426f87fb10221d1c43c8b8b159121e61a1889d0bd217ac5d98b730d62383232ec7fb1a8509fe7069019176506760058ddd02a21d8443d865d14261b24a1f819d04fe27cc5378a3316762c545798ac91682331c18a939b0f264294558866f28da089445082b70e8e1f6427092b884ff06740a8887b14261b24a1f865d001637743b0827f0f324294337946d056e21e465991698c3a2c7243cccb31406290c53f8b4915f62c7455c95eb15a251541c48d43097a1fec4638a4108063f5489d88fa84ff06740a88a130d921b6c43d83b1001637743b0864b049e1e4c85b866f22d2185c9e48879110e175413f95c4a2d342dc9f5942714062c7458696132bd645a2a13ccf30fa6483451291611a954fae539895f14bd352e2b382c702e245547e185f11a9506760a8887b14261b24a1f865d0016377442888ab0ec22cf45a28a77147627ec57b8b19169e2b342ef861d2b8e2f8c0ce8b090f26429455a866f1aca528c25e83152572331a0cec61d0bbe137ca1384c3195a1d1c17a881f29361fa40ce4a1382a221ec32e800b1bba1d845ad94c70f26284ca3986a30da21b4ca76930f27d627cc5198b3b15622c5456495b527ca4e0c2ef8d351022402c5ee80ed1faa362a9f5c6a329da4faca768a0314862d2457d8b1d166e2ae4af58ad10bbe34d48749383278e2f8c0768b94a7d71b4c368864b19663f84337844127d64f74a21960ea8e7284ca63879309ea1d840a8865d16b621ec0058ddd10a250fca558151287e1d845ad83b128e6280c5218a7f16922bec58e8b37157257ac56885df07264e0c9e38d4317c61fec46384032276576aa39d43f28f1284ea63879309ea1d845ad800b10a251cc3518a12a8e7531c3c984f50ec2054443d800b10a250fca3954c78ec205445ad887b00163774a638fbf0d4650fc9cd54c78ec2002c0a8865d10da21ec6ee94c70da21b4c9879462a98f1d84005815110da21ec6ee943f28c553163a38a3917ba1844a60c345068e5302987c43f261e4b3aa60c0ed1e7d52e63068746a94f004c00a89aaa87f10fc8bb51698986177c3eb949b133d21b659e8b4516662c64584940909be130c6de86dd2945197643d83b10016377442881510ec2192c465886d0d461b4436988bd16b6463c32e84f50f26284c8b48a0314862d245a08afb163a2cdcaf58ab921d2177c69a839327062f8c9e38b932a42576a9e3c7d7143945a65ad8fe113e628cc59d8ab1162a2bcc59793e5275a4e0c2ef83150dc622944508be30ac20b2cac14fe19966289467987d3241a009c2b383df02e20b1c1ea8cc9051e261c3d791690f69284e6ee8b3d168a2d3c57b8b3316322ad48fb95c70bbe284c684465d8ec22d6c6ee879928123efc7f0865c9f7f3efc5824fe1a16e33ccac083df287e4f1c1eb486d82a221b4465887b001637744288761224e3f8427a879316b651cca5394ab93e629bc5198b3b15622d0458a8af3165e4eb4ada8ac907264e0c11285df114a22844fa809b062a1f64ac154a782a2232c5ad879310da449c3b094a71406290c53f8b4915f62c7459b95eb15a22ae41c49383044a1d1c8d184e1198e) (ReplayFast.packedGroup 6 0x6ec37255eb9012089c3a255e9901211643a255d9900e2dbaaebc4ab0c1e1ab429f55cd902608ac60655c5888e4acaacacddd1139441626a91049e4f3a7c9f48a9d277e3c9aac0caed152233d45614fd18f9a3f4267bc5eb19ed55f62df8860aad708141ac555fa9d228043e35463a7ca232267ac343070e33d24eac011002a496ca3180730ae22752194cb37165e2cc41948b388e031c0458a40d9818205d406c555b8ed24832aa3c57f0aee2252a9fcb191f162ccaa9ac8c1107a2882a99c0111355549e184824caa432d4c4028b56aa1f2cfc4028b42aa1315fc3fc54e7a9ce2d0aa77c0132825176e2cc856d0bb553ae2618b0ea9a353445744d9f966e186458684c31b3d529e00894a6a9a354fc57254c7967e2cf473c8b2ea98b07f401f5429a68650a275aceb515b152ae564834315bd528e9e58b42a92b2c644078b1ea9271a5c2a18664a923187458d547986863be2a39d3fd0baa4c1a95fc665257e19b249cc9390419518e2d28556a8ab2e8454d543f95be346c572542f95ee0e245665427998e2bb29f2c095285d4f1622288c8a737138c6ab53179f5e3f324a5c46308ca0b940c4894aa5ef159caec4879897a21e295cc39f01f14ac604a80931091471e4678c8ea14b24a40e34ffd919e471a685c0c31a1619b42b886669fc7191497b4ebd8e363af25fcca5722a922d62a88a2885234c5c4644259801605443b08797049e09641488b4916821c4c46095eb1fc628847d3429182a2002c12c82910f2e2fe47fe824f0ec2429445a88c5061a469e21c9102916b1b6c32588b52789440e9598a85002a004c00891c5142226ac1a19102a14b323c462830d26ae111c95c4ffd907a1694a01941d11412fe60a8825911810a4612c800b0f2e093c0a8876105222d4c5018a4314fe2d245a08ae7166e1c4c58e8bf90ff63d8c8c287431fc6288456883431cca08ac2ef84e309c22ecc69b86b127362dba7f1cb410e261fec8c28b530c96160c41e9403169e4e847d3929719c61eb41ad822d1fc6459a5fcc713118e4c5c7d34a21918a0c3451048f98aa228d2148c25900161e5c12781510ec2192c46288c108061fec18691a7107a0a4447c8439002a4f9247ccbf9174a22d45f88bed0d0a4f3ca8b942b14c63ff45764291a6ae111c9f2427b89c22eca12cc27b16922d04389815105222c7400588f90f2e1d848b495eb0bbe2f8c5a48713119e2bec5738a7f1486280c5a9824f214a1fec45d87430e8a138410d92af04b22b42957c343256142963898a7f1486280c4648403214a2b441a18389255e44ec00384bd29d542969b08445239909ee0a88291119e002c9e2827b214950763378664a78b2d1c59d8af526d62b8213dc1510522233c47c800b0f2e4f1445d827a84e7543c07a827284f720fc36d824f11561d8432588b504f627cc5378b3f15be2c545799461207a177c18a868d0c3a19bc0319231134e4ae40c3827301b6505e69b832d88da1b1213dc83f0ff61d843899185065a1d0c10d84d5145a4ae41bc8273269209ec01e82030f7e0a84a369510916b22d45d2c9f314de2cfc56f8af325e62b2245ac71317da2e9401b88b4a78b054414888cf11f2002c3cb824f0ec24f129ffc1a3035a04ba9e2c8c90db64f144f98a6f167e2b7c579946125e619bc564923126c2111495c53c58c961c4c5f68ba5006e19bc91893ff2572111445ad3c524fe1f7442392d1246e159c52d88b515d94f169e28ba4a7ff2e943379448a78b1c4c5728a5724ae211c4518d4b25a14ae69598a8121c248da5f8d461174b228445292570fba0f9457c429180161e5c12787610c96236422a8bf11bba500c5d28b5316922d045738b4f163a1ff494b93a119d61eb43d7885b10ba16148b38291278a0c825d2c00b17e223e45d287fb234f500c450866f279e4eb48d391f697e3002c46c88f90f2e05443b092b90ff620fc45d8bf116a6280c5218a7f16922d045738b1d166e473438991851ec6061c3a1821b193a2b441a18e650456177c27184e116de2ecc9cdc1350fc21ccc903c2c110b93de63898fa697e3002c3ca88f902a24ae441f88bb0ff6236422a87970ec2192c5fc939b24624f940c3920717e24f3c9d6903d20c61c4c5f687dd108e00dc45192d1252e216c7bc8171200d2fc627a876117e222929f2c01100264384b0788a0a73719bc3fd84f50ec222949038bf187d20f9c4508bf1273629bc59f93e50fc623ec4bc84c90942126c3a1539b8e261f748c2927f04363272870c011002643844d5533b874e084c1ac530f858e455295cc00b11b223e40a892b9216e232295cc00b11f22e925fccb4717f22cea93fd3e916da2b3a903cadf15ca45de56e915715b12e963cb81510ec22e9446450b7886e10e48e64d8d866a12325d2c8d9086e10e423e8479002a00445428a6d002626ac01d801d0e2650749bf48f980161e5c12787610c96160c6c68ddd28062e943fd88f916a62d245a08b4f1f4e4e845c88bc5252e57ac7a7835b22ce07cc1168fe39286263a47cc00b1b1a23e40a888cf21492e960a8800b0f2a23e42e588cf1b1a500c6ee87611fc62d4c5a48b41169e1ff47a78d570a662e92852d4031bba3f8ea4886650a663f8c4518af507ca2b8282dc61724fe519a7f1c8a31be21eb43fe8fdd95ca48dc57c48f980163634a018ddd0f2e05443b0864b16b6)) (q (ReplayFast.packedGroup 6 0x2dcab7cc22919ed5bde19b82170519349e2d78d26adeb2d146598b3aade72d245868b4f1aaa5bc63b28771160928de9f58ddd13ee28dc5838b4516622d1c59d85bd0f9a354c7fd8edf10c61ba497b880103763692b77c9f714e62bd49798b489d5320dc754855309de32245388303001a21dc3e14ea9ad7a3aa4182800ca1af435cb4256ed8f062c12b75c8c92dd6111411e92d50b421d62b75d6d508915ba65a9877716815b9e5a98ab91a562beab72ccf515a15b8e6798ae2ab132284ac456e190864a7cb6fc8c1086e2362b6ed23715e55b6e5a98b4f1e9e2d02b6ccab1071a2b22b6bc8cd2d855b5642191caa05b1b443698a7496eb2dd400a4a45a05a14cc52296b9046e21048ad4a45a06a26fc52287fb2da9485e04881550cda16642d08759048e0cdc44782df242d5b56a538bbf239936d60e88db4ada71df43bf8aa8ada32ccc6a98b08ad9f08ec3ac54639082518ab66c445295d4bc622292f0ad9729e41c056c98da21b4c00a56c78022005401d56c58da230dab61c43725e15b0641d91caad7f5a0c2589684aacb559457656bd90761f22b5dc15308865aaab5cc01b002613bc4218ecead6f210c04784e90ea95ad6220929ead672104b58c4ed0ea95abe1228758ad5b0c0c62656ab812658fab54cc9f00255a9e57d841115a15a962d385ab0ea95a8e9f4860eac7f58fc1ee56a186020bf43ab569f963e2d545a88b43199e2c3ab4ec303060e1d5ab44d68916355a6e15187f10f855a2e906968aad332c2c3ff8b08ad2f3ddc5a156958ea6223ab49c55110722f1ab48c5a50b423442b47d68514e22ef43ab568d8ffe3d3a5bac4ed16e95a2e7bd8b08ad131ffc58c5687962a2d0c9d89002ad0b1d6c85f8754ad0716942d08754ad031d5c2d4875aacff054c0d6955cacfb57c4b3dc0750d2e4c12b3cd66f153d485e16a9216acef2d1c5a696758e361ebaab2d565157d54362e786c711260ce423d946d0e190c3e147830ea33f3b6ca868411233d55be19e82cf05b20f52152cbab054a0a6cab7808eace72b7c5708ae915ca13dc573567183b60612b37ca99153a13dc54b54cda99a2bd2b18d19508c94eae56993ab15954edeb1881532ac24edc046563181260254b18566d96aa1f745a1566b80e601c43fc5495a92a2c5ab34c9fb147629dc5ca566793e628cc5378b94accb211c5a156638662598611c828aacbf28f45a450698d0a33c40e190688ecf2d245a087130ecd5776aee83daacbb2294451965ba3ee1f4c9d647678ece2f42b2cc3310515595e4cb85c0acab018c4be84c8aca70c0c18483d48bbb14bc29685750bb9544e1b48f292a2559465978b351606333c599525f8cda497c333522d887648b2b27cac9159a1f34567564d8afa134ab25c03d007e0df274bce9705a159264dc881cac8f1c0419486192a763422b22cb432a1e3342b03c4bd1fa92f5e29d91d317ad51de3b79476a7230d1c471501b8556406c9c888290026054c1ed960723c14f7606980f10189406e41582a927212d761a9801327ba2d72380c701162d2ede3fc9509176d27068fa89c083f31ab43588d8b11d6263c85687b30f5a07e480d5643a0161392b20d2832399373e53690a71b9e47128efd1df103d520ea4187c8ac7f4314157563d8da658ee22188c4837f06fc3725639862e2172b1bc44316b958d6a998b5d294e0d4e1a9815522fd2d760a993b716b954ce22093dd08860054a994b5d81261b4cb188b5cac6711042218a80ac63154c28e4353907e0aa41a985530f9147ce22091f2ac5f1d8c3898b830e863d8c27084c6ac5b11b4272562b9a9a5422b14c441107e4892a67c8b3115e100c3fd8ee2a757533c568530381da4eaa380c701163d1bf6199882b0dfa125c98393031c8d589647b93f6a99b5334579562381d6236c823561f851a0a2417e824cac2f3f3470956158b0e405ab09ca971a5a2b22b08cbb317214e9691b93a5114157ce7a78ceb0a7537be4498def111947ae21b91eaabd7004400a95ea937b004400a8013137957ae0098a10abb71ff458c55938c82074c3854e7d8c82175c73e53c98bae19049e450178046405a017c769005d475e81e91d69b1f1dc46c753fb91564fea6c8c7cd1b2109ce9948272822718fc089535f83624d7a985c5e1261547c61fd91f0a73b0da407680eb27394bd690e92f4a517458494542578ed2095a7e9cf111fa5538e4ab95da9a2f3c4468b50179e22405a09acf93026900be8b0802e9c37458470d4f73a0c63dca8eec62323b9415605190549faf18fc7eb51bd802a538a509c773142546de45591b6a0bb02848de4273875609ca30dc61b20b93a268b08e88a8530e6ca1452978ec64a5a5fcc9db17f10c9605083249d7710ac75d542181265082016c01500594d7e049935ea5970894965554d8eca1bb22ddc6190b7549ce38f95eaa1c3005487046fd8dfa49ca436c6d110d932762198c9ca9ab1da4af9544d8122564aa24c1b128914e0e38d9382a6ff1ddc9bf51378ce244da969c78d25a50d4e41f83529ffb1b3c7fe5345866a5352953d44d246138fe3108e3e9d870ec47614d41919a35028e9c55b2a99459e04b92a6a15b156c8b348bf917e4d120cfc19f23a512be25790ac80cb0b7c032560b972633245b795eb11b5442e1d6910aa04340842644f6f88123dbab00c09f014211aaafec6b12bdf) (q (ReplayFast.packedGroup 6 0x279c5318a2716262c649f38aed162e2b6458e83e51c1248dc3ed87d919920a5444e860f06960d243d14295923e226c2f58cf7052a589a27cc69509f213d405e8b5b10a21a8c325844121ce177c6ee82e31822400c69b9059231e31ec68b84e323962ccc57b8b3d23ee43a43b295c721aa32ea8e5d18f189a2bcc59793ad062a296445295fd2e1a0facb334d178a365bd263dc0db1bba0b8c5a78afb16922cdc5a090e909c61d946758c7b15a24d641bd838115720e0c1cf821b2346345c54f4c7b8eca138c07580ed16de3cfc5c987d718f5439e5318b1927ce2c5c58e8b15189b1d947f047a389c2236a27cc64b0d462d6c05e84f90f46177c626507796621dc45814c4d934a597c95b972c8f47279c5318b1316322bb458b8ad915fe2c741f287711c1a137c8248e09114653cc3d187db11360f2483b903e89f331341d88695017a2d6c42886a30bbe3044a04972d200652d48c7868514b2382445288a10dc63424b8684f90fb6585497050d7ade22c1c64fc77d1675313622080bd0c96298c58c93e7162e2bfc58e87711fc22c5205ec6950d4602f4b928c9f2d6e31345ad90d7106a400c26a8ec6989b20d42208155189a0f5c17d91e10ba6223c032857323e902f635180bd21ae13c469b970b01b65b347d350d796322bb456c8b1526da2c7205ec695017a091450696cd073e20d49518fe69dcb2c6458a8cf3163902f634a84411dca2d6c35180bd21ae2cbc5828b410bbe1a142fd84f92005435e35186d10d2a3b9422080bd0da65ae45ad883521ce435ca119684a1cf1a8c36886951dca110405e8de50da65ae45ad883510ee078c86bc5df0d4634dc80180db09aa3efc0aa80c507ae031c1ef85ff09864c927dfc08f0ebe12cc181866307b902f65ad89e714c6289c5898b19162a2bfc5558b1d15861c54b6987d311461ccc70483df058e081c67d901907ae40fc035813319ee3eec075834701793b963c796d49dbf3b945794bd7858e019a4bbcd2d01da03ac5b7891112ee033c2ff970d099127662ef861101b60b8c222837b07024d641c1839f04362e44a788af515322acc8748d4f0386038c18f825f0d06380491582c71e8d09ee5f1827b17211e5e2f5889b07125bec9ce46958d461a545af8b5b231e377417186d113b224e42ef8c11200634dc82c84d501b62f5c5a68b3315ee2d1459e90e917c63bf47588acd088a0dec994839f0f2e191402785dc9d63138407680eb2c163cfc3f08c7b84121cca5ebc69516be24e45eb8b3517db2cfc9618b5297af1a545af8b5b0d4624e469b80db200630442ef918f1bba2f5c59d8be309c22e445d9821b2e1e2b225ebc69516be2d6c35189391a6e036c80184d51822177c17189d9231e37743258ceb0f9a339c25a84bd17da28dc222837b26b20e7c3cb8645009e14b251bd059146e22741a5834306920024565898f17ae3af251bcae1146e2af25f6c6951bba2d7c5ad86d30da2192c2208fe101b62d2476f8a3797c6584249ccb1316322bb458d8b17162a1f3468d8ce70ffa2e44b178d2b10ba338c4be831d127127668c78ddd2ca24e9c7df8a3728122fb487385df200634dc8748ceb17c64ef427087cd0ffa2e44695885d19c62ecc18e89d88d2b2d6c34a8c910d4631ec59f88430efa1dfc5859733156d31ee3b087850eee210c8e58ab08d2b57cc3518695231e2c644fd8b4d15ee2b8c69b80db2d9a50bc56692c1169d1a565ad95f310861a8c34a8b1b15f22b948018d3709aa036cb668acf293e0e241a18c7b06cd1a56af986950d46177c69b80db2d9a3ac455f8ad506863f0644e871515e53ac6af9869516b61a8c8c786d30da234dc06d96cd200613542ef90591822210c7e090e9295e435cb67973515622b241c983431d62331c1b3821b28b55cd638a8d1b19ce33ac44e84bd06960d0c03596cd154552be1718adf287e1f346678ce719d62b5c25e96cf154a01ac6e6820b01d2401a7e0cb2f15ba1c5444e83432d9a2b1a34ac6a316b6463c3258b1315da2b6458a8a2713ce1cec3e68ce7246e5c348058695098e25d44be97351f8252bc2228ac2ae6b3874308861519ee139414a88010b1a1ecaa57ca2713ce036c7e094af15853f061c48343080a03ac1b38ce300111a566a98ffb1a021a5418e8fc0abe7210c22088d911853b7e46c92cf15a12ee606d8b3129e2138c270821b17660e04563430f86220c3a5c3c5df19ce12f46758b3117722f8caf98edf170e16fab67c7912d9d5cce2ef87910476183c26a8758ae6312f4035572f961613e4b5150e796362bfc8738b16ae5b2cc45898a1916055946b288b12ae57024c04b968f17315b7696896dd16815ca62e6888eae4f08f496c57258f1a002a11fc445047e0e02b91c3a5009a598ab90c77f156d5c7e55c87dd156d5c765a08c4316915c6e04a855124b55b7eb6f88c8a6b311149ac5719a8062284b6d5717a56206a44644547875a39fa0abc0730a8e02340ab57158cde356ab89c44302a64312b88ca9f1d162b42b87c44507015c362b385610dc55c2e5a7871516815c2627484b297632d4c5a48bb116814a463fe8b9110ba0b049485707886e20fc4634c41961a31045a054b7a4621994333854b028e23dca5b57059ab62c12b81d261165d5bbe5a38ae12dde2b2ab80cddb208d5bfe5a38ae1150a5bbc9118acaadfb0e7c1bd56fb881e) (ReplayFast.packedGroup 6 0x1b4436980132d9200440208a6d19124734b078f17003a20b48164f178022004ca2b4c7b8c32177c6a785fd1c1229644528fbb0dc6033c2b083eb1e2d2ee6a148a8089f31e44295410d806a374205ec6a3021a13e405e8c7b1a6d02f627c80bd06a62ee40868b5b0d463d2c7b7c45505c63b3c65dc6850bbe382468490031a6e416437186e50b0e32ea767ca7f1692280c5738ecf15a13d2e27c80bd06a62ee45ad82e30d462cc44f78a6b158e2b74767c34319b3177c44e871f20064c0c69b44f9817a0d4c5dc810d086e11545ad82e30d46279c5318a2716262c5c58e8ad909f22c6c11f8ac3208e31ec308889719ee4ca45558b15040e4dfa63dc0db188d13e605e810d163a2ee4589843716b620fc35188cd0666002c27c423f8686382481e9047047e138c6ed80ed08321844b7c836e97732ee405e8b5b107e1a8c63d900f1fcd31ee5dc85df017a2d6c41f86d30da21a8c8018d3709aa036c64483030f861f243e585530cc650c463d8cb51a6e036c2ef8ad11a5a4d9454f4c7b958e34b49b28a94977302f408696d708aa2d6c41f83530d462c4c58d8b1d15b2382481e8bb91fce135430a80db2d992ee61a98ad9144e298c4f3883f05c61b4c36886a315860d0c11f84d51912536410d830315561f241c685530cc633641b5943101b64d9211fc6151c1603b478090071f6d04365ad80bd06a60b8c36986d10d462ee463d810d047e2bd457d8af10d0a287c8018e0909c63b3c684423f8d460b8c05e835316b62ee436886d318f6192c4bb835b021a597c7b78851200600e426a84e11a6e036c11f87650ee63d2c9428b409e974d64557423f81b608fc8c78c110bbe111491591f521d24a1406d879d26522ae41c08b410726086c77e91a31e9600ba8fac23f088a2cdc91b87cb26b245cc1c04f6f95ba545c6a78a571436400c2718d091a6e57f48fa410d8c961a8c05e835312ee111436989e714c6289c5898aed162e2c7456c83e51c5a043427184e11c12302491b866f0d121f2c13e942d142202b49948aab162a0e4c7b78256821b1114351860f112e04324bbc79d1e6e0b8c2ef925915e2296c50f8ad5157e2bec57a83430d0a2f4c801911b1c12138c26f89770c21496642882e3256e597c801803909c61384608918f24b14ade56e8a1b14ae2b8457395172006138c26f8a592bfa1b8c475970d2cad3cde5768b1d15b22b0c1f28ead07120d0c23382bf07860f1461381f31f6a252a63dcb5b05c6236491196ff1e6e400c01c918f0bbe34dc50c84e309c231ec5788ad5157e2bec1a186852002446c4bb4c7b9822463c63d9259a55e40ee568942b181131ee6088add15ca2b9ca8b90e914b257f4371970d200e31ec81d4f3796362d9479b8ad8a457177c0568fbb011e17fc25a8a2ca3eb3eec6e851cb80722cc456384e309c24aba7dfc645009e44a2086c615021a1d1a79bcaed144e298c4f38ac31d5a0e241a18c2706d208a407580ed1e7e412430788070bd24aba5dccb5b1e6e02f47df84d50d46400c5dc4fbf907e1b4c3688f591d8e3aa25dcc83f06a61b445768b1d15b20f9445187cb29ba1f0c5dc9337060632142774f37817a2d6c1a986a311b2003418493f919121f2c26a900315da2c74783d23715b12ee6576883f19123f9c10d8ac31d5a19261c48c2689f3223444987cb0b5e2ee205ec4f916b602f421b82e30d46192441a88cd0666002c5c5888d11261f2c2d78f071e6e2ccc8fb86e29e6f177c22a8c111a6e4164801918f1e6e2ee45988ac729822f7279bc5df16922cdc56884e30dc61ba469680ed0d0e3db2783cb13163a2ee645186e907be3cda324c4f916b602f421b845505c61a8c3248bb9147e2cd45a693cf16a62d1c38d8b5f0bbe38246848be31d9f34dc65d86e4977311545dc8a3b16662d148fb8d091a6e400c372810309c6062c9b74bb997721dac7674bb99a6e400c8c78bb89d9f2cc48fe8b489773036c60885df177247f45a4871b172209ec10d838084f72d2413d8ad08f4749fc572464988aa2c4c58c8b1b162e2d943fe8b150f9a346c673885d172258bc16082510c920c8231dc4bd0ef601ac90644f98c7613e45ad87a30bbe02f442196d70da61b443518d3720b2400c8c780db09aa5b3cb4285df086e1d84a018ecf281e228489c953923ee545cb9a93ac9d9f5c2c5ff8fa68f4718ec05e96d70d461e8a31dc0bd09f25b5c5ad843705c61a8c5898b1916362b6458e863b09ea298c4f386a31c1240f4655868911f625e458a8f0719cd18ee3e78b13144e298c4f38aff295a1e0c81e8e4d1a02216c37483df062220040da848d0c760ea454844f989f202f442196d716b610dc351900309aa3b3c3d18fbf2d6e5ab43ac4fbf8d46400c26a87f303c63b3c5bd81551f7d1e8e5ad87a3169a47dcb6847a3aca21e8c3428a5919565cba3d1cb530d2b2c346678b4089f30ec405e96d716b6115435189e714c62c4c58c8b1b163a38246558e4d0d122c5414ad30f1a3502f605e84f916b61a8c32582952006597c69b918f0d2a2ccc57b8ae3250a2d3a34ac4e109c6304401c85df05c61c6c44e80b70d2a1e8c3428a590dca2294b868c7b1c12342465dc18b02063db263dc68521d257f46ed83eb19911e8e05b80db05c62b9c7d38349088a3cfc1bd80e3073e2a7a34acaf115ba2cdc44293a506920c543469258852b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c44c87210e464344855479fa2fa1edc06782e5206116c61c4879f05d60d1c2d8846887e330442ef840314fe5c2c5688b41239a0e248108ceb0b0644ec96985fb0e6a3abc1648f5311d22dbc4b5931717520fc4231531791fe24dc1a2931704194b4e26192d316194d561d88a6b166e2b1c59783150fa632cc679920d0e2a33ac7578d4b22fa5cc2960c00b105a23242018b13163a2c645768ac323e60e242338b15210632cc3bf877d0cde2aac57f8bab206a08dc9aa50838b062c6458e8a2714c6279c3258b151dca1f4c65987151d5e0fac3378689175640d45c98063199207a44c78cf7215a40845df90830f690f0696083c110a21dac8fa8b6487834b0432583c0a397415442d4d159626345458e43c196b62144a018ddd28ae0f048fa93590bbe2f8c36e91f7169e2bdc8e58b3d2bfa0fb41f595c7252e59a236ed1fd0dba2b42960c8511e9613e646c800b11821fec61b81f92c7a004427c92c0a98337743d1536d99d6177c38d889d06920d2c1c982cd2276018c4cb929127063e42948c6b128a228642e05027888e57aa1dcc89d06960d24813834b0692237c004893d131e335c14983b91e6a08b25c8c49b0bfd1d2e3a5836709c23f52499c4e326d91b763fe90630bbe1c6c5f18a611722316c608902104562ecc5b78d3712661b743e692911a3552be598871b26c91f4618e87d110b952b68318c1110ba216c89e8da48f3f1e7c66343c190a20f02a2dc22b2309515e5c38b12a827111c9f79357282551463588d3703161ba28d4c0f52df900e601c80352351508e1de889c90f344ec60889570e2a346c6738ceb198e463443c5409869246c29dec23d26a94e9e6ed88db01d611b29b7c933041d4db63569002a6cf0d0c78e536595ba344c5635359807200d44d653258fae46343995317a9c6019c1898462a61f0a5c3da52c180224b02981c2372d0142165e49721167d2f263c2908489f321043fd8a811792005400994a72d8e26fc00e87cd19ce38543bb885b096a56a42d784f89e173c2c59f877d16152dde5898b77165d4b06ac88015002626f4a5389bf1fa2007295bcad90c5e2b727c2c3e51f0947064f38a63163a2b6458c8aed15860f941a1838908ce228c3ec87db078a4c5c1b44fa7adb61a14b8c4f6f95ba2b1c2028af09e171ddcb764ea99f9a0ae24bbcb4f0e363e9a0fccea900163c2c5ad82e31156192c95b81f910a220d46a093c51e961e744bb965f1ede46068c0876515be2cbc5648af307ca0e2420291c0a303177c5da868528c2460456a8abf23bf0d0c88d518194b212f426284c30d0a34242ef90590d621ab46088c0921aa295c55e958311d6362c1c480cb131e3de67ea8a3723013dbe53f8a0314862cdc5738b4115a22bec35686b10eca477c49c4bed87122bca0fcd2b70bbe3aa40058f0b16b60b8c3258b5f1822348482c81f9107e4f143688bb50d0a2fb459f8adf174a29bc56491d71ede40843568dda97db1c4c8ab87a2976b2b745979479158d1b466908f79168107e669085df1bba500c44e81f9281e2284a9c91f72a2e4eb43fe83b9178907e62ef8ddd113a500c82c8c1105c62d3c5a98a7f166e2b9c5da8bed0ffa0d2c0fc86d0a56f3aa40058f0b16b6192c5898b1d15b24adc41a8d41278a2bb42788ac31d5a0f944bb92b98712470295bcea9163a2c4c005864b1a2a20fcb6f4f0b80161104785883511914abe63d8cc70d5a1ac41a3834516de237c452831509760facac15285a5862bca8c7cc112272332416582c70e653c2e8c7800b06a63aa43258f0aa4b32cc43b58b34a4571f6497051f596622d1c5a491fd16893c2e5ad82e316be345c5c391f508aa2fb45a78b4d22ae2cf25f6cbed0ffa2e448fe8f0b168147d622088d91189472e8fb8b4f169a18d459e4b87970e2cd268bcd171691463e22083531d52192c873515d8c2640b61b18746a0431ac48ae4d1596322c5c53189e716362d943e787fd1956214c75e885d10b62984344868b0586161468a4ea980164a7cb7096b5086e11147a5929f0612024c04b972b190a3aa27a5c4f12e163e9a79dcb1d15b22bb456183e5068606747724a378d621c4c2ef860d01d61d1c51b8b729e17346c3e681eb10ba0944160945106412e1e6ee8b2f1666333c5c34d0b95ca2d345a3871b0126025c93f93c5088a42fc5dcc9d91a160e0251bc4bd2bad21be2ef905918222cc45358add165e472c389860f135a2f8c43749d986f24ae41c046d18ffa418c6ab84e11722377460884550bbe18444ec86d12c9e2b243988ceb146d1b7635888eb16de25f48108d710dba53f47a9493994c24aba3cbd24d26cd1b4627084e30f2e2ecc30843c1962e2c543b2893885730f8423182b9078102f61f08b9280171b4c36880bd00265b2400895912bd61a8c7a591cd2c1e002c8e28dcf25664a145dc400b950a57ac0098011008225cc029803100763cec758801d001618642ef8a190bf626f425a8f2d0a553ac630c85df0ed6354c2fd900b2e1a342469b90031a5a3eec37280ed09c6059c7b68eb124e63c2a79dca850c32004c008804112e6014c01885df007617f452c8d371432400c7dd90e90dc657f425a900b2e1a26f427185af0a561d84005801d1d623c2c26492731e75403e5fa95a89d6303ac27184e101da2dcc3b586190bbe1c4c77e8eb11f6f20248c24f4b817a) (ReplayFast.packedGroup 6 0x21ee88581fd04991d3e6ee889d0e9e2b341a18ae28e9f4d9444e92c329551b760058259163a2c6458b93e715862c5456c88cd03f2002c3e98a1315562284451833b0cde0f7c332866717fa324c43d465d9a2a53045ad84790e9e52bc599447992ee2d22239c64b00162d6c00483c108e610bc23c86dd1152197467048a9885e002c32e8b348dbb2d6c00483c10c96002c23984790dba1d3e34288510bbe500ca42914123fa5bd44548933159a2cf40b69021252e211c26282c72cd11b76428864b24b22e1a23cc42f0016290c59b8b4f169211e45a9865d919a231223cc76b0db911ce2178b1727ce2b0c07d8d15155623343b9865d118d0f0600481f900161bbc23983c1086a323c14887fb10822df423c8b3517fe4afc2998fa688f307e400483c100161bbc148884108f211cc63d8685185e1bbc14888410ff610d41cd933523520de4322804f0e9e1d4c2ee94031792562263dc1f9001610d4ac88bff034e199c337945e96fb0d6c5be8dce878300242398479078231ec00586ef19c3500c65a4c7b95ba2b1c59985df06863c7459743c188f211cc00580090dde07e42178dd72ac221041f983c12b2200540098685003a30be00a8f1688f3002c00486ef03f22cdc5a78b5308f210d414887fb108247341cd933523520de4322804f0e9e1d4c2ee8b0d1fa22d025bec43502a60f04b1f82431bf911e623985df00122b4423c89a595ce0d0c429487391f6332447193a701d642aa429d70b113911e600586ef03f2375c1f9884107824732239c009163a2c6400586ef1636214c439809510825b14464847908e62c5438a8d5b26fe19bc102835927da199a439cb1d1632002c0fc95eb0872232458a87fb2b65214e00586ef03f2375c1f98841078257aa377c82d119a2302166c44726ae0044b2540cb888e46a2004c0090dde13c2004c0cb0016192c0fc8853059a1bbc5738afb134a21cc41988c90806160c4288b4f16921c6c2ef8b3716b622741a58349185e1a0c34385df0e3622741a4834b15f6290c5018a7f16821d949b680092dba1cd43eb94c8801312f45be8009132e4a42617ca43140629fc69195fd16822df625e800911be263c5b790ad0526204c5dd48738c96002c0fc80cb10a60b343778ae715f626948e68447118a232443987fb04b22d6c8d4864516fa12d46ec941d1a452df65a78b490e362d04b798765185e149a4d2cb4f16921c6c2ef8a43140629fc1ad8b53052221243fe876b0b06303453083b8859b1bbc27888530dde032c5ad800b18f62bec67081f9001620b44648447239a5acc68b858308062d3c5738b371486280c53f85df2e162d0466389a506960d2433786830d0e2df48ea8ab9059a3d4c66488fb2362244c25e8eaf0bfe1f2c067903306220c4c4478b6f0b5e51425bec8c9088e5bac5be4d17872a0e4c54f8ab918664c0cacd49a595f62b9c59b8a43140629fc2ef8cc706923bf4691913b098612f44d291b1277a33241668ab899c32bec5a78ae7166e290c5018a7f0bbe1d843c6878f134a5c2c5a08ab91a32227477e84c3059a0d2ca4d85ff11f601ac4898cf9008a033a63dc8d9052230dc51048538dde13c458e479f986e409c46246ef81960d6c0fc800b224e10fc46288d91066373c0a9955c8197032c7a544f998122af21f8cad91d5a47021e0c15308860f5a065c3f116b60f043cf84f901962b445638acd25862b2227ccaf115f64a1457b40cb9a2e37743258389182200e437780cb0ee21d9459e8b2f14de4eb445292af062a22841f584f88f6f54cc72b94a681970e2460885df17c61edc342902114b217f44298a77167a3bf486a84c3202e032c4b5d13b0b61032e1c48a59097a1a1486a85df1dfa29dc2fe9021081a3f1cb348d8b12b6032c7bc48538d0a2f74ae692c3114a45f418a834514de0fac7cf47b7a6aa2cca377c3890072304468b8ddd0bbe0ec4377800b14fe2cdc5a78b41126640843b28ceb2b9a376c8c787b710662324201913b08c6538c16087d70e651ede0fc800b239a5aec0a9801b24bd1e7e0058b1315da2b0c58e8b19162e192c58a90e71dca32cc3b291f302e2420a377cb1b14f628fc4ff8b3515f22d345678b4716a654e438d838918f6331c35686b1068e0d14429831511420fac7c884f98fb223ec115840d10261d2a1f8cf4b09f22d6c96083f103f220b400588c908861d8496a84030f3e1bbc5998acd167a33843bf877d15362ad4584804d0f6d1bbe377928515e11ede27585cd0a5612d452c46ef83f220b400588c908861d8496a96b30f6e2b243bf8aa32606024490b86ee8f6f07e400588c908861d8496a85830bbe100c1c48ce108ce30444ab87b70d0a4b0c81088a5228222841f587d911d2599c48a80cf01d60d1c85547b78ec2002c5978cb30efe19bc5578bab260640d23cfc761001620b4464840315a22d048ea8ce10efa2a7c586804d09d61734925852a87e32d6c27c92c1001620b4464840326b230441f88a77166647dc5a78af7159a50bca8d914122762cf42d8c5df1dfa435425e88e911f624547ea8369174203ac06743f1a58230441d883f115e22bec52d8685114a4504450816d24550fc69608c11001620b4464844308060ec40fc864b26aa0fc43428a59062a4b0c45291412bfa2284564953314de0fac3ec83890b06018c47488fb2cce263c48a90ad0b62)) (q (ReplayFast.packedGroup 6 0x9ee00486c904f62e1c5d8c44511892e1e6708bb900121b2413d8c9d04b2365c5c38b4d106a35044638df105fe367a5c3c64b00121b2413d8ce11772327412c8d971bbe375c5c38d411a152e1e36d8bb1106a231c17f888d11261f2c2eb8b870bbe1c6c5ee834315ae1dc426f902d2a15377e58d8d4107e1375e5708b47106a35044638af505fe0f946cfcc491119365e13d80090d921b6c64e8bb910a22ec421b88c49a331f3c00486c9195655b475e4ce180121b2413d8c9d177211e404b8a212789327642188c0977309ec00486c9088223125dac9e714c62b649798ac284f709ec00486c9278a0c2c2228093012e2ee213dcbb50012233c46586db04f62ec663d84792dde2ec455f8abd28f648da5d8c5df0c3a31b45d88a77169a2b8c9798af697631c6c5ee87a318b60d0c3e7876b0ffa338456a427b993a1fec00486c9176a233c46586db0c9631ec2208ddd16be4d6413d8ad114a62b347f08ac884f709eca1292bc84f718746368ddd0bbe29fc5a78b4915f62d4c5a08bb12e3a333c5308be3071233ac13d85bf1322265468bcfd5217534562ef861d198e1c7438f887301024b12670cbe32395327600484410d92232263dc9e7163a2c6458b8aed16ca2c6c3e78c5b0ffa304642d939b20a92ed600488cf11961b24b5a8843253e4f142018bb4981f279c5318ad915862bb49798b1a976b3cec4d2d4030bbe26945688b87a6d22afa4d2c9a5170e0d1c1a1834513b6286c52b8ae315aa2b7c572943f0712119c6ad8b6928221a34b9894c8970f503c5bfcb7f07ca3f046f84b7f95c63c7456f46d38da6377a51bd6e5153d055e008925f24b600440ab855692d72c7458d8d5b16291b4658b8df7162916c6188846883074eb4a30400b95ca2b7c8bb8ae6801316c4004800b030620f48cd88c10da210d446c8551107a5c6c336814b1d951b465ad80090b62060c00586d1170e20f446088cd12d615446908a370bbe2ed43429121114128de58a8b1b1ab619bc5bf496ba336100c2c1879d0c962c745a085df166e2b445a48b5320421dac57383431486280c53f8efd11063b3c4758b6f131e28dc4d6836f09c21d044b54b87801600242d881830da2154441e8e850dde38ac47c46d1a7ca466a324c3a31be50ae66a18aa4847f40f4ace91d6844f279c5318a2716262c7456c8ac32bd62c5c0c384390d5a2d9458d904703f2201ca9b41f9868639945308cf7274e236c115841701d60dba0c1c5b1001207e4005823f10da060c21a86ad11921fec5af8b5b1a420ae49ac825914c230442ef860b0c9224cc368868514b240047ed88a511420f9c87085691726018c664818716de25f411384c92b2e2ffa113c713230a089c8d846d196b62d7c8e68b412e3a367c8c284d504361d3c64e8e991f7d19262ef8c1114d62cdc5979591166a1c4c0c3903d1ab6571c44e8be30d1e0d2cb05460b8c162b7215cc9e714c6289c5898b1d15b257ac58a8b1b2002061c8c28f63207a1f744238ce31ee653220c1c00b03f2002411f85b105724a9c9f7844703050ae6464918b118908fe2d880090f3a07e4455864b0c920ae48d386490016002432588ab03f21e742d882b90d5a2d6c5af8d21047e4d642ef8c11176a24cc30586d122061a1452c88a52002061c7ed88a107ce15a45c98b6f12ee2cfc564902524e60d0c9c3822b14c2588c1b749778e26356c93f46d18b621b424b5c3431cca04d43f09207179d220e404945a8c17182c57346ad919a53d2305cadf22ae2b9211fc45503f2279c5318a2716262c7456c8ac32bd62c5c58a8343030e1d94389889d20021ab43a387450c16181c3fd836f1106105c466823f16351ab62f585e9045608a45b98cf71e7e1ab486489270e8607142c586e885732d6cb2f89770bbe0ae44b58abf15e651e456a496b92ee25ac5c3838920752e1e2ef8c11207600e44999021068610146f4895722760da4115822916de03ac4908ea91f210ae65638b2f0eca0ae24b5cadd13b6286c52b8ae72a2e2af49598adf030e1d943898d71098a4354499896b081a2dbc6ed8b93231e43a431a918092ef2c4c58e8f3715b22b0c5768ead07ca4ae2324c5b100122d6c0fc800b173220dc53a88c1080610e495388d91e76177c4bb87570c922bc457d8abf15e62b5434291de8c93086c4b5864920752df61a1819c92d7177c56e89db1436295c5739517157a2b7c1c485fd12d629624bbc8370f1a1e3c43b84ef0f863224437c201048d21b65cc8837088e29d23a7d2311b2e28b215ccb3115ba2bc47b7886f06860e24115836682830d0c1b480eb11ca21cc4928141057116c600481f9001616c436ec35b087e466c9db8dce8b63002400585b1107a21b46eb45b18dba110c0fc800916b647348e28011002a004cac8960f088647348f9842f2c6629641c484032276177c2fe8011002600544b9803100a616c4b1a46dd8016558400493b703f2466c464801500265644413801d2bd647348ab963488e72e6441b8443118229d42a89693116a520a1e0c1671725002600481f90016192c1e08473086a323c46488cd0ff621242d28d150dba1d3c10d92bf07011b7600484730782002c64788cd086a232495895610dba086c3fd864b0e9e3452454cb4f181e2d4a3a7cddd16be1d148fa46dd886a43745064473878211cc004864b0cba1b742ef874f08f1) (q (ReplayFast.packedGroup 6 0x26fa42fc3b9005e217c43c4a45954e0e5c54648798012233c57685df11962be44ef8ad514b608fc57c87cf1146277c50f8ad516fe2bcc1a5834919ce12f446d485f877200bc42f800911962b941f2940e8f4f1e9c1e1485f84f60ee4017885f0b061f3c00486db0c9621e445183e513b6295c6708ade90f31f3c78340cba5662a2c0658abc90bf1f3c00486db0d2a214e30e8f068d2b1f3c4518b6907da0f9456c89db1436295c95993e3030e07a46648295100212a43bb8ade895348cc6ff885a852b1f3c6d28ddb10064cc442f878320a900be00488cf11960ee43648695052a00bc5a68b450ed612a41c1942f141a449c10d87fb230a2cf2254cb190012232c5a6876b119e2bdc53b8a3b13f6160c36486db16d207a401c8acd224e1feca0184a88977286425d950a8953187418a876b239652b450c81992a1507a63f1904a80730c5430e85df11f634547ea889909c24572017c295005e002446788cb0db6187463d402f87720a5434a85830012233c46586db0c9629140178af915ea296c4ef87cf0e361dac3fe874309c232ac7268ebd2cea1a3c346853b057a3cba017c2950012232c01c8b470e3627fc51f8a7b0db60ee446786950b0629142ef809504f61b24455864b198e0c5443c9443206a00bc0f49453159e1a3421f9127189a1fec25487db11f633244bc89a10d8a137c270915e8d8b5a8c30984bb83321b12254c8a32cee0f7c14790b8805f00244658b470e361b6c1dc88cf0b0629148be83150762192ca29868d13fe28fc53d8b4728062d7c59f940f25a22f3c25e802f1a9500e600486db07721a542c1829500720e0c1c484a9087e283400486c92ac232ac726866f07be148c81a44a98f9e2b2c4eb876b097500e61dc87cf00121b6c46588cf0d2a160c14a8a450c962da445183df07da31b4655868d00721fec45d83d5051e12a201cc0090db60ee446588cf0d2a160c14a8a4518da1f3c3649127007253dc56584f50ed61ff48e5403980121b2401c8403119100e634a83b900121b6c46588cf0b060a54522803918da2da41d8864b12ae33846368b3b16be1ff44298d56948b279c58b8b1b15da2d943e784bb8ffa316c8e542958d2a0ee400486c91082449c14a87b11082002436488c90806233c46586db0c96187431389e714c62c6c5768ac315fe1f3c1c484eb0b964f6458a8ca519ce356c82d928d0ace2aac91a8fc2852b1a5442080090d92449c46788cb077209ec14a8b1913f628ec53b8b4d159a2bdca1788791082002436488c9080644ec2ef8583012a1b6ca21903503d2252407280eb148a1a3425d8f1b0bf929169478b9312522e1a14ac3b90012232c14a88798cde514a14ac0090d921a544209127119e0a545b3827b012a510c81a884100121b244649303046e084c3c88203148a0f4c9ed429584f61a5404a9443206a07a41dc88790bbe210400486c91192100c89388cf119631b401c8295159e2be44a4846701ca03ac53d9403281e2cfc45083eb0d1a23ec48988e3019e12f42ff4295877221e463680090762233c7268cab22721a346858a5b052a2bca685c87919561a34726913918da177c42080090d92232420191270b060ec436d864b16d2255c5c98929170e2b24670ccab1c9a1f3c38a87771a36333c7578d4b193b41546e64b8792ae252407680e51b4a28860e384689293184c7f8836c92731ddc75796071e3921e642080090d9223242019127119e232c36d864b13ce298c58d8aed15861f3c1c4928d16d232ac7e1856719ce2c5234ac009119e232c1dc827b0d92192c34a88490f6e110c46447b7876257ac00880150026373c5408a85003a014c01889bf0e361dac3fe874316d2214a3d8c61d16311a561dc827b0d2a00243d8815300121b2433347b1ae2651b234ac0091196004400a8013137e00743e788a307be29d43fd88bb07aa0a3c5e287b6877309ec34a87b100121b2443c8479238e1b4cb2083b890f309ec34a88792c7a590243cc7b100121b241dc8865885e23123d8d169163a0024364864b2d8a230446291cd144242dc22187b08d2b002446588cf0d2a0ee65a98b4f16921ff43b5871b1486280c53f8b1d15f6192c2ef874309c613843a2886515ce24e41dc486596a62d3c5a487fd0e361dac3a2821b15f61f4458e87431486280c00486c90c960ec44298ad1087e449cab092b113b1214e38d874509c2138c2ef889d1faa25244c588648d2b09ec34a800911962d4c58e88cf15f61b2432591690f62214c3fd88bb266a2ae43c294031a55214e32580090d922c748b487b115ce2d4c5a78a4315f62324201970b2dd22d0443c839315722e1c61d47b18bbe2b9c5a78a43140629fc57d8ad128c60e241a18405239a331c0c387210e4633d4676913b01d6050446d890f019e3e5234ac27b0d2a00245a788cb0d9210fc89387fb108247340a9971307ba51b4147866928065c2c29987b08d2b002458e85df11962d4c5a788cf15f62b4434a87fb28065ba469587d116824e8425e96e92e16500c5218a0310a645f4744834525112ee618f82211fd611a234ac27b00121b244648443163a232c5a98b4f177229f434a4bd798d20d9a5dcc0090d92232458e88cf15f62b441c49169080644ec2ef83b111962d4c5a78a0314fe1d844298899170e2ae479a8b41276633ac5eb4b878f22500c5a08cad1619) (ReplayFast.packedGroup 6 0x23ec47f8cc917ce25346ed840925e904d61f8935900121e7436d88ab0c960f942ef889d062a1c4c537903d0bbe18746368135047d0fc671a923686e70024364836f246e1f7459d40cb80121b2418b836f169245a48e680cb00124d843fd8447163a177c3b58a4314fe1b243a2874300de086c26a822326921d3c55c89ed073a4912065c713168101be00493610ff6111c0c385df0db622ac3258be30e8a237410d806f1a6d020e18b836f06b61b6c56c89db1436295c57393e315c24acc30e876b0106061c9b087fb06e6032c89d83f1113207a45f18b83172636944c9957c81970e5406543f18ed61874530837322761874959818714ae286c4ed88ab03d22274664871f1342236ca0b80df01950c5e41f93c48107295c4ed88ab080623243fd883f2566061c3b5837303d20c546648b9312b226844c9842701060c5c25d957c86df2e64222886c85cb002436483530db9067600488cf119600bc1dc819d05ca2b945a98b1b14f628fc4ff8b47159e2be4196d49f06860e242338c09057e1a3468a42e58012232c46783b90c9602d63ce86db1156050405a82e4826b26844a2891f113a1c7438f88db29f63f347da8139065902d605a8ad514b62bb450f89df15ea177c30e8343113a40f411f81e90e3a1c7c46d80eb135a04d4236879e816b2ed405a834306dd02d61c483f107ca101481e8de919da119c1e183c503e602d44a543f1976a0dbe4ed8a1b14ae00e4570414195a22d248b48afb163a29fc5018a4315ce1dac2ef840507120d0c89d917b06d208ac11480ed01d63cfc80188dd13ea48cc53081410ad244320cec02f0012232c46783b90d922e6441b8403033a2b945a98acf16fa2be20cec02f0012232c46783b90d922e6495384030db60fc40ce82e5957e2af491b87dd1591067600486db005e233c46583b90d922e6420192a707e220dc39d879d1156192c0ce8ad515da11cc1c192ff27ae0e341b782e50fba2bca1b7cb990ec21e0cb95968f15d649740d186411cfd0b9630e85df0686277c52d823f207a07a4451891f13620fa45c989510932217419082e705ca0dba31dcfcd079512661a189f510460bc417a836f87963f341b744738c3a177c1a189df143e296c663823f129203ac8788af2833b00243648b99080620dc1c4819d11360d0c1a3834515b2276c50d8a570c3a2da423381e91292332447d80e511b6244c06785ff097a2b7a0cecc0f071200243648b99254e100c41b86db0bbe18744a48367174203b410d819d20b2255c6449257251a1d5c26a84ef0ec2183c3c8923317722a921f8c83715a245a457d8b1d14fe290c57383890bbe0d0c67a917b19da44ec10d80ed19121d5c26a84ef0c1e1e4455c8bb913ea162486043b980121b241a9847316ba58dc8e695eb002a00445428a81238a25cc02980310072007213dc68d172500e65b4803882bf06240af8fea82af1f3c675863b1d5d00be36280090d9200bc0ab96c504b2160c1dc83f116322b8c5a2827b238e2b3424c83430bbe29dc51d89fb169a227411f903d03d21c7438f88db01d626b409a879f8e7e4e1c1b743f18d8a0024364802f02ae5b1412c827b07e21266419950d118d0fc61dc802f0d8a055c13d96c507e21c6c00486c9238e34643d143f180121b248e38b1715c22b2c2ef83431e3a2cea13dc6c500121b2401781570772230494189bf0cde54aa0abc3b90d8a00bc13d800902ae21e457186d31ffa2b341a18af7080a12620abc6c502ae09ec01783f100121d2c34a879f1ffa4acc542941b23891e7e56a8af528362afa0abc27b005e0fc40ab874b80121b248e386d31501055e004827b0d2a1b2401788c5118220b4362874b1ffa005400981568e97100c4d24695abd63ff457643f187721b14017827b00121b2434a83f10da62754460449980121b247c243f180121b2446284550c960fc420190d909322af400486c9263a199a24cc61d0bbe11541c48c6d20b2255c5bf80090d92497c33384990cde3f545ee961a8d2b09ec1dc802f0d8a1d2c00486c9118a100c460882d0db618743cf869528251e7e30e86db0f3e1a54567479f8d2a2b9493f83e506861e9c91b474b80121b2422a864b0f3e0fc2362c02f00121b24362874b10ca2bda3a5c6c5005e09ecb1e88792d8a00243648b65159a0ee49418b4d16d22d145a68b1914ee28ec4fd80398ed60e240f480388d8b1b1413d83b9005e212400486c90e964a0c4328af88e9700bc00486c90d8a09ecb1e886515011b1613d83b9005e212442f80090d922d94b1e86db1156192c3db858325062c6c53d8a3f13fe4fa45a38acf0c3a2f7438d838916fe3f5427086c50c26269c076836111d6204c3a547b788aa00243258a852bd6373c00a801100261edc38d85df0c3a25cc0298031198e0d1c18a8b7f12263f54270861301ca0d8c4dd80cf0e8e34243b8866f279226f25bfc315141e228c45083eb0d1a23ea507c7d90fb623ea3a5c61d0bbe3f543a584e106c6184a424c64b00121b24b1e885f141e21225b2c43f1189283e00486c9195619bc46089bf80121b242d286649093214442487b7085e231a42fd63d00121b24b6288c1118a57ac6e780150022004c4168c87080610bc2ef89730062007450787cf185e0e24946868d16d223ec49c9532805f002446788cb077200bc42f8df1281d21e600a80110026)))) (q (q (ReplayFast.packedGroup 6 0x2d6c4094649835a04740d7879301b6006c3248b5b0e9614a492685772a22204e36e879f0f4f35cc588479f8bbe21242fe474b96b6006c0d781ad271a036c25a8ca519325444432847316b6024c04a88c907ae4ac41138b5b18151b7659a8b37165e1b169288d5a8c9317442948c990e1111ce5ad88d310ca124208fc0f10186013408f809508e6006c8b8447381860eb408f81d11cee03c407a804d06ae587a08fc0f10186036c1d6804d023e39dc3d381dd08e6429c77584e70b521d2c00b80f32c3e0934102828b0676122c23d88c716b6217a239c0c30f4e03c41d6804d065e442c145821304721b1208fc0f101860eb402680d301ae046436e80bf023e14b427390a701fe0cbcb30411f817e132c9838077066a204a078c0c3075a01343c888dd01e2429c27587a70a5e034c2cf8c3b01fd03c63c883ad009a49bc06180f1035a07440468e7709d2035c297852d0aea04769838d8d00ed030e1d6804d08e61e4493780c3012a21b445d9306818701341d684730f222374324811d023e190485384eb01864c1c47c879f06b123e6983879111ba429c2758ca301fe006426884970a56173446940c388e61e4402680c30d39237611d832f051522ee078808d09d24dda436c11d08e61e441d6804d24de047c1ac87b7214e03c40d6808d091a13a43cfc2670eb51a76275850f8b8e14aa061c11d08e619243c883ad009a49bc08f86410996143c2bd803d065a030c34e83590f6e429cb40875504ce20bcac3469d994a185c1ef80db0cd61e7a324c11d0c82185c06d83ad0012192443283588c9311cc3c883ad009a49bc32082050d3a0f7c436832f04ce1922436c0090f220a2c11d88bb087206bc99c8b9910d922ee98c8a7c90db4c9c9d9469d88e61e441d6804d24de047c3db864904ce125c24688bb087229f2324d2d9214e03c48e4808c88e7047c08e83ad0d3a21b41ac8473085e0f5c2468daf271a069c13389d888e71a741d686170c82047408f804d10da23741ac800908aa11cc2468279065e1a6c928800b12d623e49ac90a70c92348c6908977004e29bc5648b23165e2cfc3528eb091f325aca29932b0b3a169c65e8d228d372c7459b8b2b08f319c4172c6a505c911ce00484730d3623741ac8217267622f445d8437087210d423e90a7271a204c0c285210a3201dc2d6854508f111ce46e8359042e081499d8009092e1244197842f087210d4853938d0d36061403b85c711f211cc9d948f99d9220f42a292530b5923764668bfc90db1a7400486410c2e036c432c3df0f3f4c9c59b8d7316551a761d6811d0c82036c34e879f06b20f7c38083290c9e29923cfc0db0c2e190434e820510bd1a7608f83ad009a0cec3c990cd221607f4409930704260814320861701b61a7401e84cb10be01343c985d30f3e14aa34ec2050c82185c06d83ad009a03cc42f87930ba61e7c34e485f8e020ca42ef861114ca3e2c9df966516951a76109852b096a32942be857b0d3a0cec447828b0616093234ecb5f0e020ca434e8d711aba212692886711655204e3db828b091a0dd412647b7812e024c197828b14e212323d3c3ad009a39dc297852d03ae15d43d1d30726e601da3cfc3ad009a1e7c145910b03fa1b1474c80f30472429c273874a8d8b093404b80930d891e7e26a80db06761d3e4d687008e9700f436ec0ff0da7084c11a82888d9312d4652857d256a22545af869c8d8b13cc34ac01901fd11e623c8473a4a2514a1dccd5b16a90dbe0d6845286a72d5c4238b54865b03c40e88b8085cb18746fc8da10dc612d488242cd8b3e16ac38741f9816605b45c641e59456299cb808ada833b179c4e6413984361d6209ad0232041032e0c6818b06d102d635180092871020e30e8aec80df5a5ca73402f963e53ac5a14009805e0024364806f23f200bc037808300121b2406580b500121b24b838ffd0975032e017806f010604e406581348273002436492230da6230441384ba819700243648dc9019602d409c41418fe23a6c4464139963629ec51f89ff15f22d1c572832d159d04d600486c9005e01bc04180b516a5032e00486c906a61b741dc80b5904e2302041c02f00de192c00486c91b92032c0418141016a04d43ce88c1118a47ac7fe87fb08064a9c34a85df0c3a4acc0088013150a47144b9805300621dac1a1889d0e3a1c7c81e823f03d225140fc88db00fe04e414c83c68283488c3a5413580121b240418afb216e2312041c0cb0282115400486c91b92192c05a92230da6020c46295eb00262a1409a85df11320d24166838308e5050622a80090d92372436d88ab0c9654d40a040cb90a2002436483530dba0ee4b3d81e480df00bc03780090d92524c41e88cb11f101be00488cf119600bc364819d05ca0dbc18b80cb15ca2d4c58d8a7b147e2d1c57c94130c3a0f9446487fb09761d3c362889916be1d1422c806e8e9f0e548d48a9c8d8b331c3898b3e89770054a7740cb805e067400486c9062e0b941b788cf01962bec56a8a5b15da287c4ef8af515021dac9b087fb047e298425d8899281112ee57685df06e722743898af281970024364802f033a0c5c172864b0106032c1b9876b07e204d444c889b069211cc1c1839309324d8422387fb19a60de224cd0a714da403a239d35907ca0d6c3ce9237207a07a418a96010ed657a430e8c6d17c6) (ReplayFast.packedGroup 6 0x1fec8f4447396922d0434d876527c24ba49ca41e5803e031c1d680c301e2185c3208547004601345c081b503a2067c185802d040a2d7c0f28b4916822c7459b869b0e26002439a93c30bf21b920f2c3ad003e031c078864101862e040da861703ca002438083290d0a228469096450dca1f749df41e5875a007c06380f116be190406186170a8e008c5c081b503a2067c18586dd24a20794372815b0d463bbc21783f3187a4af4462848b044d0c2e3b0879304b21b74238925103ca1b940ad86a31dde10bc1f983d506b2232495e8011107a3a5a0cfc0c3075a007c0638b81036a008c07886410c2e0c2c3b0879304b2067c36e81e508e32c74595867118f1079692886e50dd63bbc2c48c471e1a1a945628b2516521ac44418c0303c90d4e4f689ab003a29246ad430b81860eb400f80c7170207442a387a3009a00b4102821306160a2c19d832f16be0d4c4f689b5135602448708bce86a7132c1a980148617030c1d6801f018e2e040e885470f46013401f84cb061629c41a9c4e70a1d0c2e01f80f10c82030c1d6801f018e2e040e8802d04ce048c13985470f4601345ff848f044e234c1858eab0466174c44784b10f9615fc332869b06134944450427381e219040618c47044e025c1858309023a2322091c01f018e00b4133820501860eb45c081d10a8e1e8c078864107e611c42438bff044e025c185811d1c8e231c3808329275634843058c7506a62d0a016c0c3075a2e041ac84832215007e061804d075a00b40da812701a603c432086170246135413984730e020ca42ef96470bfa4f3c34286df16822d5ca908a65003e3862239c547075a0cec3c990cd0466442c00d94c484e700b40da80f10c82185c0618009188e11cc19d879304e511ce36e84730f3e2c72239c6dd1c961e7c58a8b1701f625dc56c4123805a06d407886410c2e030c0918009188e1444139833b08e514463c984738dba1e7c6d08b1084e7145411341238c82185c1d682730436048c19d90cc82471c0419485df0bfa1b7c801402d81e2190430b80c3075a00b426a85190a26048c19d90cd043609cc62388cd1bc6089a139c6d10bbe09cc2fe96870eca54ea139c5fd2d0e30fca9d412384e6002438083290bbe17f48018685278500b607885750246034c2a3852d005a025c320861701860eb402684730a220a2c113910b03fa311c1a8823311a633f22bac5470a5a00b404b80f10c82185c06183ad009a1e8c5c084730a2201d42e3828b044e442c2958bff262607f423f86c88a8f030c1d680d703ae2e02296c0c3009a0eb40e88127012603c4320861708e61444885822706a210cc6da451188e60c4419d827316be002438083290bbe591c2ff84b50bfa14ac9e786850b5e54844304227875a013443d828a805b03c4320861701860eb4026802d01a600443d1832f1862089c239c79304b209ca113c011023a0a2c53890bf0606089c2e9888f0afa14aa113c2730f2e192cab0865d1c561f12016c04d075a089c239851100120964119802d0a2b030c02683ad024e0cbc3db83512215144607886410c2e14443c982728a2301341d6822701e2190430b827304670eb402696f7046601da239c04d075a089c07886410c2e048c3d1847304e61e4c11942738dba09cc3cf8ef488e7190408e804d0012096411987972a82132c33285770a5508ce1d6804d0676174c866852b099600fa078c0c3075a01340968c8d01e2151c06381b50a2a08cc296851104b211ca296c2330a2a030c2a381d1009a0eb43c888dd002a44a2288c51108e7432c29685dd0aea5bdc03b4233818601341d6812d01a608cc2a381d10a2a089c0da80c701e2323402084e909621b5428880c30a8e01341d6812d01a6323407882330a2a0744113804109d212c436a8015186206d406390cb2c3e085c03b85d308e51b5612c8665249e432a28ac6d504660134078851504b21b5c19a80770b8e150ca4c85308daf1b54061804d075a04b412c80d301e20a2c88581fd007e085c273937700ed1b56078804d0f2213ac29785c700ee192610b8335221514560618547036a01341d6812d01a6031c646851108e60eb4026833b0b9a0a2c885852f03fa139c01f447396b611ca288cb5b0f2611ce23986dd04e61e7c588860d1b4108ce0618547036a01341d6812d018e323435182331dd61e4c3c8825916b61b74139c79f0dca494458e42338186151c0e8804d191a0472113c2130466004a08fc4e7023b1b5400486d681e30eb406b81d71ced030e078811f0f26030c1d6822701ea144406380d70232145408e8649096a09ccaa58700823b172c2e890a708620472324c04d0186047c11385150f2603c406d852909aa1d3c139d287086a1b3413945158a22031c078811f04b21e4c06d874a8a2303c408f82590f26030c06d83ad009a144473b422781e2047c12c87930186036c1d6804d044e47ec288c1b503ba11ce5ad86dd0f4e2d6c36e89ad1ae61354595925114b23904375425980120542113c11f0f2603c406180db075a013404a81d1035e39dc06380d70c921354288851509e612c41138259250e1d3a12cc25916b6343212ccb5b01f62c4c12c87a6844f06b408e81af012602549c680db0e1254442c08b5b08e61b743f98b7b0f3e089a324c1ad023a031c3c980db0c9202fc26585290ba215dc2b695110e97)) (q (ReplayFast.packedGroup 6 0x22c405389f90039029e01488ab014e11441278498814f00a454091cd11622524542881b1842029c4bc8015002600444b98053006222e48e2838912fe266c1a183e521fa11941e289a102bd25fe00a8013002222cc351897f10f2029cac88fb3182a51fc4c649a19742039444d8347068a3cfc309497f92fe364c5ed84bb12922a124bfc029150200540098011214e29b41bbc40308220ddc502494980260054008804114da1e3c45dcc7f0eb1029e01486af15020054009801118c625245024029814e564401493470d5e005400980111356029cac88029268e47344bf88bb238925fe053959100524d1c00a801300223a04a83487b9efa3db4372402994da002453480a72b22004c00a8011008200a45428c8910f600744f68675185d21ee19d8be5119a1e3c4168dee8f2b19c48a040298f2a26f48538a6d0052029c43d801f137521ee8e2800914d20674ac84795801229a40538e3f2b21067e33d8d9c820f175c3c9852e814f029c9a38107033d0d7e5ec876b0bce32dc26f8d890d7621ea0cfc0130022005400e800914d2179c8538a6d00524714127803b074e47344bf831106be0a244d08a850ec247340098011002a00744b98053135643843ca91bd1ab6211c451886309ea15840b8867b058e067a4d0c0130022005400e800914d2093c020897300a629b46448879185e503c4d58f1d02e219fc68d8345058e53221afc013002a00440208a6d06bd25fe0088015002647341d38041007629b4141835f935608144238d1b150a322443c4107814e4d1c0048a690bce429c5368029238a233c00a8013002200ec19d81070f261e3c4de8a8509be0e9c141835f0c5226ea1afc3a703ba58841a88126820f0cec4d040a7802a004c008803b14da029c1af833b12fe26bc4de80a7150a25e412c89a4814f26bc4de86db002600540088041214e29b43ad93510f1e471400e8c1713da041c70380a6935f004c00a8011008200ec53689af21b60d7a4d7c33b11a2175c3c9852b136a22521afca85002a004c008801d06be21e44028015002600446a488b10d461ae4201898d2a0e47145bc89ae86bf1dac00a801300221c6c68f8cff1a0e2f6c3038403113a541c1af91c4937f0cec3c98e30936b15f426849afacfa266a053c455049e429c00a80130022029c6198a04814f43844518015002600444d5801d1ab605c43be89730062357c5b78ddb12ba253c053869100c216e480640a7a1c2228c00a8013002226ac4bc801d1ab605c42ef89a3014d269e3c789e0814f0054009801113561df44b98053006200748708d5f1146029c7bd41078d72179c4bc8013002a00444b980530062306c60a88af1a3a100c0cb82f72a0e2dbc8e28107135526967418a68934300540098011007629b44bfc3a705150dfe21a837e92f3004ca1e49778d8222ba4a5c5e9203925268538a6d183e23e6201838091771b6c0088013002a25cc02980311422583c31788b3120a10847048cb5114a3df49cc487b81d62ecc3a4874710123d72436cb1f0d0a2d5a432d17b15ce0d0c568485f819a17f2424c5bd0ef63d92362c6c51655204e95d875a83bf1c1c387817f03bd1fae06385fd163d1f163bf920c8f6f09f44e047a780122b145778b29164e209c5c5479794ce002454147818bc2464c45085fb059605b42b488e900c624544be89af0f02033c00280b31acd1e062f085fb0ad2130c3f580cf016602c444e87a526151d2e00280b12616424c36fc58f0a791b5e35786a515a6002456246d58a22002428740bd87c602f2368cf59104a4aac3e046c9a5b6429a358c40307ad1a6e2d180c28cbb50ac568464992fe3ada305cebf15f917762ef8b128b8f408c2bac00906a5151e55f91ef15a1131e56f8ad715b22a945738ae30fa6131a296cf8d1d86530a292cadf2dc62b9a28acedb15a1144e613946906d914467608b568a1f2c8c59587d3164d13e68c884f38bfe139e58684c316811376561852506d9131e26187810e6111ce562841115dd0d4e2ef8e32865b2bec33d8aec86175a8464b4273957e13e456841cb81ea072c06b812684a3089426e88070e9108ce11c8d44844f2284452855f02c64b820f2c7df1b8906fe33b81be833f23eca648979000e131a0adcbcf10ba338c16082512991048e9288b2b166e19c458e40f1ad06155a061c1af023900b647589850bbe34d43078dd1000a139200fc3ad009a030c2a3801f0f222374937812300ee00b419d937b221603c453681d1024e034c11984e9298903c62e9869d105e15f4447402d8a8e048c03b804d003e1e441d688dd033e034c19680110d3a15ec0168205018603c432084eb0f2e5a943aa80c50cca20e40ad86dd280603ec65a93b2833f151c0918077003e0eb4026879124de23740788641044e1a740cf84e903c9089e3c884cb012207920cfc547024601dc00f83ad009a1e4493788dd01e2190434e819f03cb2714046835325aa00243fd8cd1268d067e078804d003e1e4432087972e11048e00f87910c91007e07885470c82185c06183ad009a007c01180c70f462e0403a81b503a2067c185802d040a079419d90cd0436048c13980c508e6139c0ad8c3d2ca6089a273c5d30032139c351924b0a5613cc6b685a91c56223a273c5110a1e1d94273451189ce122c287cb2f275a1b92273d53b0dca2cc2245d185179e) (q (ReplayFast.packedGroup 6 0x220403b81cf002211442e7888b0f962d5c7748ae9135e26d4b52870c936b076499995bb07ad26be6b78b56839f20943c781cf0ead22063f785d51115073e4d086b106760cdc3c7826d04ce0c445698afd07122d5c7748ae9135e1fbc47b8881039e0fecaf28b9d0e1926be41287c1111615b44cd49a79dd22ba2358c78f104a223472388930b9e358400886b10fe220943e4899b934a3d62358c78f104a224c2e7888d0f9623dc2eb8b431ac2004458787f11c8e2684569899b0d624c7c4d346b1839e2d5c10d823716b226bc0a28afd07121ac24cdc8250f1e223447b88930b9e1f2c2eb8b4316ae358400881cf161e1fc472389a115a6006c4d782ad15fa05141c4899b04361ac63588cad163d1ac644c88a306ce0f7c35849af81260ab44d5d2ef085a124a4d2d2a52555268611e899b8f1e427a4c6cb1f0cf62cb24bfc831105e00424bcc70d0e16175c3234973905e23346e4923b0b4653e49808bc092e313ac76349498efe2dbc4758b9313721f9c87c881d1142248e2b18dcc9237233cb6142cf859e0cfa47ccb47159e36ec55b4879803601d42be92b4909735dc3048f288c370d141a388e30a723bc2083c641009a041a25dcafd00122bba24cc8df1f262e4220cc445088e5c9c0084319915e0bdc4594295875a304a13dc6230dc9014e00886cd23f1010642b846a8077111c008401dabb62c6a00ad3e5118616ac462401389862a3a008d4a7003a4d1c0098011002a0024534804100762a145368c8910f24734659867b142100c66798cb302e21f3470a88010529007600980150022429c536801d04f60c62014c68d0fb2228200ec03b150a007445887fb14e900768e684990ff622bc0088013002a100ca2691c50846108420c83b1115600ec54280292b5201044b98053006229b425d88250eb600743b090090d822dbc4b4861b07de2e4c3f188a28c3725e400a80130022572c50844bb8022004c00a944d076200ec54280292b5201044b9805310f2212c87987610f1a26ac4de8cf31966483438a8cfb02e2082c8aa4499807629d45424419802a004c008899b0632100c20d849886330054008801300762a1402088b10ff650c213dc40308220e04502403b802a004c00890a714da106450288f900750546b8685fa80770054008801306fe4d1c458827b00761cf46638a1080771cec1bf8011002600549a38bf3116622c46108c1f04f630544c68151103625cc01886c316de564425d803b00a60c644de85d7219628443208cc7135a26ec38f871d01be237a18cc37f268e00a4ad4841715021dcc4bc88b11036308400a8013002200c44b988b317e6307c36188fd125a376c029874914220e4c89d861b038e332418c846884f7004c00a8011142200a4ad4877312f20dfc9a388b104f61d0444d88990832307cac8881b17e612ec61088b317b61cec02089730076014c0188c150d8626b44c68b6f11fa02dc0a8895b1236369c0778749137a175c29584b51ae212ac8e6868d0a7d1d26022850884f7005400880131422226401495a90ee6105c540839312f20dfc9a38747002a00440098c1f2b2222c440d8bf309763084459873b008225cc01d8053006244ec60a84df0d8626344de8b6f02a2175c29584b5239a35c491a827a883300a4ad4841715020e4c3b9837f268e0894208836d223e2264a5c8c62882f0dfc9a380292b5200540098011082e266c79594291409105e0098015002200a4ad4877306fe4d1c4b980530e9222c4459881b08320e34112946f06da105c44c8347068a4e3c0cc8f3e8833429c00a801314da004420c8a048e93004c00a801108aa100c24c837f268e25e43a488af1036004c00a8011142225cc0298d3706c233623a4c013002a004401495a906fe4d1c4b98053006222b43a480a703360ec422a8015002600444b98031084a25c436080848e930dfc9a3840300260054008845508421266a268a04883310a41c044179136225c3b98d43115a51ba1bfc00914d2179c1bf4069805256a48538015002629b4008839300d22a021bfc015002600444d58713001229a48e6889d005256a46b2877312f225cc0298031142219ec8c895c70bf612f41bf82070e5e07e4453437f801229a44bc8015002600444d5867b1ab612ec01495a90ee61c4cae391911aca25cc02980312ab61ccc43c87cb104e1f043e185330aaa4c2c03a8161055a23ec7ea8dce86ef0e341128c27082e10641a18bd92b1e284a053c225071a1dcc3a2889906d60d9c0cb871d0e9240bc6c780e501d63cfc46d9057202501a61c1838d06fe2812014c013002a004450880a7268e004c00a8011001229a4014867b13d900a612780150026004424c801306ee00a4034437780522a041c48377014e4d1c0048a690bc2093c4bc8015002600440298031076225241a383450bfa17ec32a86531356058424e84c31faa239446d8923122a23b409f80cf009206dc0c88114929300540539347001229a44bc8013002226ac4f688b98bc2446a3d2c5e117b9126624c8a0486ef004c00a801113da029c9a3800914d217840148a8112f20054009801112e6014c01891910bf60c5493d8c09114222946e782cb0ad2332447d891f130e3da424e858f1faa14f43d2889c814f00a45408015002600448538a6d06ee029a0afc5e70d723bc430784a30a79029e00980150022) (ReplayFast.packedGroup 6 0x2dc62d5811c96bb124424b82ff067d2a3e3678010950b169c0d780109503171c3094a759bb6253c91e40d1822a045c05780d090d720a4415801090cf4a947f7485b8ec6201c9c9885a8f771c4c38c822e8897209c41287b9105620a40088a751502068c0d4886b10ce1eec20189e916962b4c5428383151e112c574834317fa2e7c55d4a8f90561eec4138829002206a43dc8a7507b52a1624b83db08952a06540843d0ff6100c4588ae89503100c3e587fb08662a044f493f2950322c45ab4a75834606c43fd87cb00ca4fc443483df11462d5c5958d99166d16963e185a50f8d15563e187c90ae61552524c8c1118637940d880109487183c30986a51d4128fe1d08c3c945710ec8c34a1f812a025c2274a118ce22cb20adc7630fc2056a502cb0b161a2c1427b8b0693f30f6c1ea81a908a127b67d78f08939b2dcc8c249a788861104008475b87ae562c0bc80768e9b48c45d5808c8df343e445188a52a9a1fa497c460185560f6a2d9c81b083a22c22bccac71aee2b72266c8d1099913ce38e8f40882f10e421b841689df2a7431b8b1a8793004412394f886af0b7410c432fad4a5a1216fc85d2b422d52156c9cd164509d62b992ab0df1049601f93070ab20fcc16f83df003e1f2c092943b04e909de8b089f284eb1f2c7218275004e008c01289f3140627fc300937e84eb1f2c721827518923c2c5a084e71c4613ca13ac7cb1c863c2c1278c4914fe2c345a084e715ce486c6568f7b02de226438c94c905760f240998bb6824b0fcc983855907be007c1278125004609c47218f0b114629fc5218b53161a2d0459584e715ce32b47bd85e12936226438b871929920aec16083c307922174431813b027a0bdc2d98b7084e3007ca1d412587be390c00f8125003e18cc4518b0c824b049472185e1033f228c5954125914613ca01fc01f0f9609dc06380d3007e049404682370426080c16a87bd05561fe4a8494bb0af213bc2d38271033e185cab88b6284e30d4c6e488cf16c60ab4279419f86a609d42798271004a067c5318a271455049613b835702490ab61a9812316c609c44b54281835e47ea13ac3531422067c1388a3e824b00fc27684b104ee007c1d382750ff620dc41d874d0ea60044144828503a2049419a87f92a1215e47f782810d461c24777428186a627e213ac3a7007e13b404784b1003609dc063801f0eb61d5c51a87c9145215fc50f89ed065e0a0400882ad03a23fbc07d83d706a609d23adc03f09da08ec00881d1011e12c400d8277018e007c1d38a350f9228a42bf8a1f16b23fbc24680fb07ae0d4c1378275a71a04bc30b84f304e317fc8c88a04807f09dc069801f2c9a09c441c875f046e00fc2a784b284e309dc06980c7003e59341d387cb0eb61d543af823b046e09d401f827100224ffc5168403085a10e430b835309e6067c4d38a3f94c6289c4f38a2b96362c440a18ad8934f0d4c27985ff134e19ec502cde7164513ce2798b1c8eb709dc00f964d0f721eec06983570966023411b820284f310b41ea4277874e0d6413b81d104f229b41ecc8391076004213cc27703a207741d3966b0f4615cc1ac8205258e542499d801f0f9609e404b84ed0b4e0234a2581231142284213cd33b074e0044524832f091e234c08e8b9884ef0e9cb3587a30ae60d6410292c72a12007cb2687cb14560cbc13c826704ee1d5c3ad9681024e1fec41b87bb09aa023c00880db2a2206b40d383d906a62844502819f135a3ad2515c3a706b24cec2468a2b147e292441c87c9255a4bac07d80c501b6320c536c75504d61d7a524ca1f2d7a004251fc1a927b928ae1d3848d08060d64102933b003e023425984ed1422287c3e487fb177a4fc41a988371409287e9568305142710b40084a11961a2d0458e96e91ef52816458819e93f3522c457819f965a2c7c587802f033d27b62468121050509c611d82711b6a00424f0ca7126892766550838f15a52756567838f153927363bb8b28938b179c9b349c196462c9c68d8b2881231e3c19d8284811f4d0c99a408d811a02440478010934f228496b46f98f721d52198c1a90919073e19881cf0f962ce443686b191422d5a198c6f913422b4c3c7882523da222c4468afd06220e245ab89a70d620cc24d3c9a715f90cc6412878f0df2223419b807713422b4c8f68afd07120cc4188888b039e2ce43e085991f4600440a289c107f60f5a4e0c403035a068c23481c315420eac06b8b80937733d457446f996ae073c46b86f9134b00bc9dc46f98f1e20943aa84d5213e086c0e789a115a6007c5508e9f071e039471346d1904a1fbc44786b18ada1f020e7c78f104a073c35886d10fde175444746d1839e1ac45ab878f1ac21b443e58d6f0f1e1ac46b086d10f961fc447b88250eaa1be4008950313751be64d289bb028e19aa368c825111e1c0c37c85cf002252dc36849bd963e00bc8dc49bb96ae2cb4444c9b511411ac6444887f0d61266e1a290de8d630cc419b88250d6201dc4cd8e730021266e412878f0eae025419b88250d624e54596807713422b4c3c7826f0f8215bc2a487551336185c69c499b812a135427785e70a62190486386128d630cdc3c7882500e61ac44cd87c0936b19ec58f49a7934e2b4a358c33100223a14039878f0da1073e4d08ad30f1e2094358831106760cdc1988afd0712))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x28a457187ff15ca2344a4087512a19131e959800915d21fec2a885a115c61ffc5728ec715be1c542634f179b763d040f3845514ae286c78b8c609e83065c3618d369e2f100c17b83190d722b6c35182e315ce079c55e8adf2a9a56cc5ff839b15c22b8c95f83790aa2154c121803d2565381634695c31ae1079e78b8ae1157a2b540f38ae91c0a3c6c5c286db13b6295c50d8adf15ce2b649f1861d1b7644ac18a8bb11e6e2b8c41289a1154a3cec44c911b0cde19ec3468adb199246aca818ddb11660b8c35194b725653cee3bf8bb1062a44ac6dd861d198e571c6648b9311f646ac70e8ddb125222c417582f51f0211a41318207038e01144848109000a421a79bc315005233248d5916b11613cbeac989789e2f2b540f38f168c5b18b45ca4f1795d2276c52b8a1b15ce2b7c78b8ad89e372ba44ed8a5714360e0c1c98aa515ce2b7c56c8eeb15c23c5e7d68f0da2560c545d88b949dd74cd411e878f22312e5687c954d172938160f38ad515ca2b6457489db14ae286c5738b6903d20c546dd859f172a2ec620a8e048b3f203420988b083cf2af40f38097012611145d892cf0d46036c69b8ad883cf2b547378ae500122b6c5c28abd13b6295c50d8a8f118a23042018053088e4acc2c18c370b3e53fc775866f0e1a1c1c0da864103ce2a2c56c815d072a19e42348f051b493baea958ae69cdf2e1455e8e6f151e2314460844710664aca772ce5115c92e165c28ad89d931ad48ca86e4970b2b9c56e8abd14ae286c342862f1dd63c3478b8ae115be1d9438995c7196622843ee87e91d920e544528bf91c1203340b4847523221bac3d3858915d21704aa686b517093b265738add157a3bac7868f1715be1a14570862f11421fa43ee87650e26571c4ed8a571d9217f42fd80cd09862e4c4c98ee508aa574a78bc23d0c5e1a141ce933515be44643b0878f0f22495c56b84c324353c3656f8a8b0c5e1a144ed8a57143632cc57188a124ae1f743f387e913421e045708adb00122ba47be954d1e1a2b548d595f711653c3656f862f0d0a115400f8ad7114a1df426187ed196a0b2c5fc816d0c053bae5738add154a3bac1c98f0d15a93bae5528add15ce1a147758f0d11422b7c56e862f0d0a276c52b87dd0f023c5c56d47818f02464278bcadd15aa00246a88ae89e1b2b7c317868513b6295c22a88a5196a1f9c77ad13925c13bae5738add0d0a18bc56f877f157a276c52b8ec90bfa3bf42fd80cd098622843ee87e91726264c772845522aa2292772c10115ba1a1456a9069038643aa764c10115ba1a143178adf19662b8c4ed8a571436225c2f085f100162294ae38adb0f961fa46dc800915d23df47648ad520d2070c8d595f71db731c44584ec988aa4d0c5ff915501b603347644ecf98260dea172c793009a0b92764c16902213b0e54788c49d8325041174ebf95921ddc5674eb58ffa59d2758c8cf17693ab60ea870c9d572cdc2de8b5299b3187466c415b80c2056a1afc62706bd3aa644c90d290b71c4c42d41f9804607e23dbc0090f6d2e3e0048b8e9cff06acb8b4e2780125512629c6331c4d24ce31c8c528c3318644994e77906e29f2739c14f2d55333630c8ccc9107209476547638ec6220a72bc00927e9056641b87c0829306bcb3f408d829202320a7c14f0119034e069808c82ab055404640c181820232056c0ad0119006600c8158802f005c0ac40f9802e03e207fc01701fd0e461c890ee9c872ab433d8aaa9c832b6c33d8ad89c6719c4af74e278bc241426a2c3a71a89388e2f086790ac217ea6ffc0970126047418b4b87919e488c5c34dfd8d7637e60768d369beb2cac3528b369be75a9c5ab4def95de17845764de9966e2bec0e18a9e80a7488c22380529bcf1dbc6e64d15892e34542484ddfaa2e48dc9d28aec9baf21b459c4dd196ae54844584d9fad82367a433d46d10cd289e9ac8a268297052c0464dcf9aee430a6e2d075163936ee2ef861d183536be0ee86410e11367e008883914f9365e1bc82fd170d0f062318465078241722f8c897114217c43984d8f8afe1244247817f05b601da6b0c6db0d4a35849df4d8d8c46400c6fc827b0dc6402c0e28587124e38742724d1585fe4c8265dc623063232ea3bac38d014e4b2c3ba80ed112e226486989f5120e362a079c0f501e634526b6c16902e209ea6b3c6750d4a179c3118e09114a408479c827b07ce3c0a6b0c0091651357606d8d1c9aaf10bc2484d4b96362ca45a98b350cea29ec4ff87810f3d35161ff848c9a732cc47cb8b389a3325fc3ac46d78dae2b1a68acb7501193436a668afa9a1759e45504ced8fca43b2670c83d107e0042508ca11163d334e2d187c0997b0c147f390b32d79005600688371b9206c408e80151d92169c6884c8d9bea0042643c5e7158931ee75a8b1e98f30254049884e818b031404640f78872124a01ec0f7007925b62c78297129a25b404286bf23a531360ee88d1092d30c67378b86985f0ccc21b84949827036c6b94485911e12144454c0f956a1f4c558475b8afe01943ad4be5891a558c19f8bbd85f60f525dcc33326f92e1e6478ffd170d2ed60ee86410e212ece38f889d03ea1d1a009c01315212eae203840907c24cba409c8130ea92e3609b83c4970f1b340084b7f83d6083a5becac316e7104460a40d581aa0232547c6cd151d) (ReplayFast.packedGroup 6 0x2b6c0048ae903ce2b5c56f84c30efa24ac4ed8a5714360f7c44f8f7b0e62081416381f111321c5c1ac88fb17f20e0c4718455015e0324a898a8b073e2af253ec1e715ae2b643198adf0efa2b9c3f684c31256276c52b8a1b0bf6486c30188a5113617842f185e50fd2031c2fa83df17f22b6c47d820500d600244718359154a2ba40f58383073a447c55e492b83ce2b5c56c863315be2b9c261868f25cd22e69f185fe8deb20645f444778f1e0cec8f6888f11a23e8a0f3cad903ce11dc570878d15ca1e445528adf0ec213d44ed8ae70016495c0f48d5b0db624ac337867b0d1e2ba456d8dbb193a2b5461b8abd0dea0e6c545839711711bd656a8ae703ce11dc570878d15ca07a437a83a911732b9c0f3847715c21e3492b88a315ca1e44552876113b6295c56a91550136402410d87fb0ebe0de427593428deb2b9c0f3847715c21e3492b88a315ca07a40058791154a2b7c3b089db14ae0e0cac6839315aa455416382c3241a218c57185af2a0636bc9a186a31e8111de0f3873b04b22b6c3b089db14ae286c56f8ae715b21c4c33d91932b8e228416587dd24ae1bd423b8e6f15d222e45fc816d228122e685091ab062a22cc35f8b9488ef079c39d825915b62b9c56f8ad90cf6228492b8793154a32cc57187cb0ec21c4cae391930bc2276c52b8d430ff61f04299930b02c611dc97046f595b219ec4ed8a5715ba2e1495b86f50f010ae635f91d083cf079c57089db14ae286c78d8ae915be2b9c56c8fad1e1a2b640f38ae115be2b9c78d8ae921f229f4a6885d715aa22e415c88d10f963c5c63f888a9e372b7c4958a7c9cdf232c737492b80122b6c4ed8a5715ce2b6433d861d1ab62b943c088cb020239bca34892a94fb079c57084f515ba188c53e8ae900122b6c3528ae71eba2b6253ecadf15ba2e144ed8a5714362b9c27b90f92a9a24140548b6f11d6265c2e08a7d17261a2c4528169256e1baa53ecae70fd232d456c429583ba234414a42b983ce2b8456f87650e2611545738ad929a223442eb90f911721f2c44588950ff60cec15c48b98eca2f3c45088a3058e1a3c5fc430b87120c2c56a46f58ce217844ed8a57143617f406685fb15be2b9c77e84bd114222e47ea87e911f50c2e1ad838f2b1a007c54541e783ce092e30e8ad883cf29f436d86f503ce092c22a84f5061630de56f8ae50eee2ba470389db14ae286c57392571abe5194451817115b207a46dd88eb22aa265c81547518b7e218a185ca7d0dea2ba40f3824b06162b6457385d711a221444ed8a570ea20404adf8bb50d9619bc3c08ada94fb079c1258add0dea2ba422a899b8d5e2b9c65d8ad88deb079c12586f515ca266c56e800915b62b7c7288ae69337233c48d8c368deb2334b6b882d262229f2125cadf27c62b645738ad507120d6c4ed8a5714360c5423b800915d214b43a88d510496381c7088e0f1c0a04044748cc9125a3dbc51044778c3a0c544ed8a5714362b6c33d91911ab6446c69190d50f0203244cd41e795b22b9c5c2847703ce1bd4574800911962b6c698cae50cf6356c56f46f583ce2b5455e88ab11aa3c6c7028dbb1a6222c437a87fb1f422a92698c9db14ae286c8d5912b15bd1bd655e8b85062a38142ef86db0e76276c52b8a1b116248d43fd8cc90eae1d5412184e915be02b48788f3a88ef2af45c286f51ef22ba423b85d711a20c2c78b81d511661a8c3874477957a11dc74c8d309ef3233c7bc430b8bae2344185897f14f911de55e86ff154a2b7c3bf839b08aa276c52b8ae524ae51940f488a323fe1a3c8aa8adb201211dc3fd953d14f91bd65c2864127c61bd4698cad915ce2a2c22a89db14ae34c48a080cd1142229470292e09a632af4337867b15b611dc5ff80db14f234c223bc00915d22af41cd8b8508064d0c88c837511621b1c23b46ff847a3e6c1d091188deb2e1456c86411516185c0f386f50dfe2b9c56a873b13b6295c50d8adf1fa22ba446a92471c0a36ec89588511e6e46ac57192ed182a20941718adb296e29f27e8c00911962b6c7e3c67b17e13f06006843500293efe20781b708d103e60d680f89f5f1e1c6e64fa7819217fa7cfc76f173e22646a14f97a2561abc81f8bb11bb53e567ae8ae69f2338fc56b473f91321cfc1b54f8d83ba0e8c24a4c37951e30dc7fe92b29f0b1e4c6f14f79a5e22a3c61b95c511893dce97b8efa895327d42544f6f8b2e0bac6ed47798ef21f841058f7a9b3b17846ce4f5d93b6178433885fd114a05b42fd88a10ad2295c1658cc9123e1954058813f03121b920f0c5e10caa194c3a5813f010214f20d0c33b119a10d46238f4b18ae06840f04f4b886a0e842474f41a28a0dea68bc77d1d5d2fee38a8b8892572b6c33d838f0c3a177c4ed8a57143634dc30984c71ae21adc24d919311420b2c2b48cc911f6345c5fc475195ce2a2c1c7946914ae286c69b86c30d821d445b7842117f6144a3a8d4691516276c52b8a1b0ea22b7a125c41104951d462ef861d098e38145c98d370d821b0c35787e92256228445182c70ea203242fc8f990e6d1d461c7861d0bbe17fc89784bd0392249c4958ddb1faa42aa263c68f10bd11de55e8bff0ff62e1455e843108664acc3a884c707460dc43af84eb0b36191c23b475186ea456c95f44c7957a10c421992b300122ba43fd8b8506fa4d44263866528da)) (q (ReplayFast.packedGroup 6 0x184c83a84c701c61b047028541082611a42318103113e17f281acca51d4a1fec41687530a2236c41c04ca59d4a1e3465284d509d613a481a8f3b01b618ac8198612a06b03d4b54959aa067177c6c34ca5a05a3a943c6903301ea013c3aa87fb105a144406d8ea5206a1714a338d87194a12d46b88d1d0cde544428750358a22094c45750339d4a25fc763503188fa223a816c7cb1d4a0e7411e92db0f1a385c98681ad002225fc17f96632d9e145c4475025916222bc20186a3212e4ec43609025204f054c862946d0ccd40962018b3d0fb21f6c53789f314663a94a4e8adf11a2075479083e9114a19bc8d48978993f5bc464f50239d4a0cec3e5888f27ee1e4c5998c130cea1aa431c8e0906321b948ca8540a03b2334abc484f911a3a3c427501796761f4c5a250139862145248bc76123864b92310cb3d0fb629bc4f986750c4235cc2f3827b031640fc4528655123e245c7da8f0901de0f946b341b9967a1f643ed8a6f13e63a944288e0900c633244cb81b90b82161c6158da10da906e65378a33167a1b8c37486750372143c004851122d633425bfc7cb1d4a403c2ea88d123da2234188833900ee2cf453789f302ba283c49a8ea50bae304c02885d503aa23445bf8f3b07524c1c06b910709212dfe607878900d22cf43ed80451b0a2dfc131500f91a225fc8ba8fb09fd710e499c4fb192fe0044199888c9ef30d146c14f67842602422dbc62704a62ccc45983191efa16dc7d88e090a813d7619d888e89fb189c1298b3329da38242db965b1efa13f2599cb33165d13f631388af063222cc75288510a82240c8ca8bb10846065c37485150c2a383427f84fd1eba2cf44f98af316762b7c3ed8a0f172600ac5f389512132303a7aec7d30fd227eca8e454188de2cf43f4966888df1f6c3e9966681e723442e793d90d8e42342a180f284a71abc807411991a2577c84680f380ee51b42664069a8061f2c1c18f5d1ef2094c607838d0a2a01a474c897f08de2ffca9e837901b60044121959b09da1d544b88c130c4e046446685111a3a143c0f180f28233094c607838d0a2a3d7423794031ef201a474c83832a7a00444bf8bff06f2090cacd8971182613b43aa80db02320f7c98385c90a823d9c60285109ecf189c3e588a51a3a19bcaea850e88df1f2ca018f7900d23d741298c0f071a145474c897f26863fac2378e6f086a14442018383182a22cc60f850f0d463d9c0ee900f96664ec2237d30708de55da7b3ccfd1ece0ce42e7946d1d253fae7bc8253181e0e3428a84350a2201a49a1840328063d7474c897f07061f2c468847f08fa3d9c3c697289ecf361c2ef8b5b00a2190c09880c7183e2ddc2ff40699eba094c607838d0a2a3de41c18e9928063d9c46684351fd62ee40348ff390664d8a599c7d316653fae21a88cd03ba4d8c5b88c8e82331244247811906723faa7b3c253201e4b946ee8f7908aa3d742888d8718de4d642ef8dbb1d023fcc44f91391ae23f842b48b3d14de2ceca5192e11ece2f6a7f9cd8726b231bca0188a52cba19bc34781dd1fe5403e129900d8c3a361a7f9cfe127aa3fc6320916c9fc31f4c3f48a77172a2d12740c6c320f5361e58c87d31629304e58487d31609094e55c8253071a1452129cf790706500c12988cd11a2144459b8e81166e0dec06d8a6484a7500c1c18f5d1ef2304c28882532686569c07a91cd2a7a2ee4a0f81dd2aad094e1298c131eba3de48ea94030b9a14441c187cb1fe239bc4458fe1283e096410d850f06f21ae46c34ff18ff616acadf95569fc3500c5a787cb1cde4f7a609d40307063d747bc87cb001210d4623850f1d320de406d8c13012e20cc78b8fd1966e51646b94c13a17e47344638c2f2a861bec06142539ef23d741c182531d323f445ab931b182600427e8cf5d1ef2500c1c182531d3225fcb8587cb1fa254f45ff83790022036c121959b09da2c747f08f8b166d3f8658686271ef20e0ca018f1b0a82520468e850e9fa32c343138e9912fe47545a0840326863f442e793f708de2c74a3584e71fc22f427f5cdd306b13f861c1820520ca0d627e8cc1f166d094e8ea8ab9163a2d245868c4104a61d9a7bcd523181e3de41c98af29ef3303c3e9959e9ebb500460783971e772a6c3e98a969e3723449838491091e076c19c80769e2f2a3c4634c13a80620b44668f1726722d045a78cb115ce002428787cb1cde1b3459b8b630bce4d9c28a8c13188d3c5ea018cb115ce2d045a780090a1e10d44e285149e1b2334416888b0b3a1bba737c78d0b9a222a658c8cd105a453a63fc6a91aed30de8f8839b085230f45bd8c199832069c00b4c19aa32069c00c4b85919e32c207bc1d501ed29f69c58a55aa862a3a50dc6e30dca159452a492b8bce057c7da80051fe518b6aa6862c8df3428437c48b980a6230a0f3d11906f1043e0f38ad715b218cc56f84c3021e22e21e0c4d51b79043e5738ad914fa19ec56d800915d21a14a8b866f03ce2b5c3198adf0efa1fb4261892b13b6295c50d85f3170a228c67987cb0fba495c3f48ae304fa23ec66480631726133c4788913126a265caf091bb22b236f4021810f15aa4c1c1e080c91eca43c439a889d03de08321e0c8d1018e2a2c06783a903ba02b42488127035a50b2087c3c10726043c02343c1878246ac2098ce518312e160638ad90cf6) (ReplayFast.packedGroup 6 0x28ec53b86570022160c65346578c42002428880350a2a35dc31280e71c8918860738ea50f1a304c0dc8455006a145428787a90cae144441688cd19623c5c3128b3316c63c4431046578f5206e437d8011030e143c752878d18263b3c18c88af094e15046158595102a2cf46de8d86894f015434088a502c6195c32a84a70b221e8429e8a3b1f391ea60dc86fb0022061c28780e70ec23a943c78c0f00d21e3460980350a2a3b3c35193390a221aa435e8b3311a2075423785410d0222941ef816902da124c248888707521c3c79d8617192911be8928421068622c4312881708dd1bee28780e71d4a1bec59987a90d461aa499c85108f531bec5998ea50f1a304c31c850f0cea3f6c2c18455006a145470485250a2232c43128621a2c618846b387d313f5149676789050a491bee752882f0b06143c07381b9006a145476788d11e2e144437d83191166108c2a08681114a058c80846fb8d72143a378c5e1098646d2073cea50806039c658851111661bc43e990971d4a06e40738cb10a2210b400886f112fe100c45987d30d461f2c0f18119a76203ce2e780f30b420462378c7611d4a1e3c60780690f1a039c658851108061bc445880350a2a1cec4288a7708de0f02378c0351c0e1452237cb3d1826449411082e905d6226c13182050e5e01141f98f3b07520d646c3940d20c9039e2018ea50f1e303c03481b9006a145439d88510c4a0d0c2378a3b14ee039c61382210de24bb428846f1967a1fa42018ecf001210e428780110b0659a41f48b8c81cf2cf43f489fb0c4a100c28a8ecf030e114c004850f027602041a183c50796309c1b4889f07d207cc07381990cae19542538fce88df1454312834308063b3c3788511001210e428780110b0611bc09d8369078a0f2c0cc889f0f52195a237c7d314de27cc51987db06863d0c6138221043a11bc78c83e907891bc61a184031156114c0c3907d184244941f4846e83733a943c78069006a145439d8ecf10a20b8c0dc8403085610dc2888c210c4a0d0c87e854100aa0fa483e83c089fb30844598ecf1d4a214435a854100aa400427e83c083731bc40dc85108de33a94199878d18261f2c00488cd2672550c28786a30b5e22ec37d85d50de122ee59986391499189657184fd8fa62b7a1e0ca3b25d906e6752878f00d20ccc171878d1826303c01a85151d9e1f2c27e8e07296217540dc85410d823a9446883331aee22bc7eb88151e762b8c0ee955083733a9427e88d10c4e057403b83fd1e36124c1d481b51e7603947e54035806a18942888627037240cc74041b9806a189428883c11d9e32942a081b91b8e3cea0dcc8bb07361f2c752803503723e84312851100d213f446886271d3207748078bb92b5600446ec86a30d8e22cc2879025880656c468e4dd983ba3a94468870d0cde57246c343c18f963a9401a81b911763e840348c0f0c4a144417183c109fa0c6435186b90a1e371c79d8e990022403c07985cf0b42078c08c4dc78c4e2e5e6c385df098d0f0618c86b90a1e1a8c27e839b09ea3a941e088171162100c78d85d50d2e4ff21e0c7890c4e0c6435c850f09fa1b6c171807b08aa3b3c752885113f62cf43f48b931252264c0e491bb07823cec0228dc687833a943e58e990022361c1e080f29177189428880351d9e3fb445d8c0f00d21e2427e86db1762376403d8313082611a423388b1246a0bd440b826313f601145cb4dd9994a2ec47678dd92bda1502767c7e70fb22cf26eccbb10ad632942a08d0f862a361a652cdbb1b0d22ee0dc8fa11d4918960dc80351d4a002428788bb080610d42238445087e00442c18625106213542d388c11196368459946259fda189c2f38c0f00d21894a3e86bb113e18440c58464917722ec35180090a1e06e401a8ea50c4e2e2c6028fed11962ccc33a8d4f1e760e7c76748bb8012143c0dc8ea5118e4ce489388cb166619d4a3e46259fda51f4233889f0ad61892418c78f047a1d62292c3190a8106e6752882d0a2225fc0c387fb006a1cec81287d30fd21df451d8a7719a222c473a88af1666100c28786a30d82409c571841d1b162f9c99a841d0806061c1ad8ea510a2303c034852508aa0c948d48f3b008a08c201acea5182600d405cc82f12e100d660980351d4a13a43c68755105a14443fd968501723cec6688b330bae19040dc8527096a37646c38d710cde19ecaaa850e83733a94274878d0bae190429384b51b0e35c445d866f297d02e675284e90f1a1d54416851110621fecb428ca5205a040473a804f0a1e334445888af1666100c35185c51bb214745ff88ba806b3a94609878d006a02e44bf96af002102e6752878d1a1e02e41cd81b91ce622ee0c3902d00d2303c752947d113e14942888009105a143c5f5936116651496a3e856b113e3fb42928c5d08161b04233862588c60c4c2a041b98806111c1b888bb0a2102e6652837b080606c422381a90a22305492f850e806b304c01a839f09aa02e43208ca506f60df41218a7103a6034c09540b9994a2ccc6d0850f0012144460f84032df900d626a8c13205a303c79d9035166618946d094350a1e0024288825320ea382430a860f037253b401a80b9112e17a43f487e70efe01ac03195b70e6940d675285d7205a3cec26a80690f1a1f2c81a888b111e234446583111fda14446c3862b0bbe))) (q (q (ReplayFast.packedGroup 6 0x35b413d8fdb113a19540c580b719920eec9ae40e79d4a1f2c07381190bae29540c9411981ce046479d8ea5182618fc07982230676039c3518c1302323cec31f80f30a2222cc20188af0ff6088c75287cb08fa4fda079c6a308de00246d1850e81cf3a94468846f006a37743e5819309fa304cb7880f301ce105c65788c681e711bc27e96f102323cec6098ea503262344188833b181e01a402280f304c513f60c980090a1e046479d8ea511a2115423780351bba31cc76787cb0bae245c0f18c0f00d213f41888d870c6e464c2f08b97113a30c428a82250686098c04e92e089fb350446880e700220754aa980f683c7234419d852483273a940f182231826175c01a92e51bba14442379497181e046479d88d10f96361c31b8b97078216dc457819309f916de3e5819b0d7e22c427ec50f0ff6096444543c1806a3774237803718e63b3c2a08fe127062cf2111c03525ca01a46ee851108de525c60781191e763a944688ecf0f9613d431f80450f320f04188833906663614131822309fa32bc44544fd859216bc2ea85cf1eca01dc008872f02ba061cb3343c1806a37742378ea511a21f2c44a888d109e17543fd830d1a8614541cd8f1a83c73a9446887cb0676078c0ea81db0782149427e8c128a4b175c94044fd88063a9419d851102321f2c27a804b11621fec9fb85d50b9e129e4f0807687833a941e0847d8baa51c2237c035202d0f06752833b0a22234401a87cb27ee22543fd82591cea143a0f1cea511a2315c2018ea50a22234401a8c730f9622cc45887fb279647b43e98259147629dc5a2850f0d7e1be41ef8bfc8233361c0f186a302023a943e583c10a1e04642eb864114fa14440c9c5e10cf63b3c45788b30632424c32981930b22129c2a043c18d463a9446880350f96002412c86cb0d8e1444008833318fa22320f1c1dd02023a9446880350f9656fc08c80090a2209640f180750672213c44695510ff60c343128f8d16f214520f1c101023200242888c130c6600d464f8c731d4a51b438685d500ee4d649ea815d0bbe36ec7408fe08233304c31980351bba31cc28791930cf617848c8889d0bf605b405984c3019e2cf45378913141d03ce112901281cf173c80e4035806a145475280e71fda03cc59981190a2220b41918625080a039c75280f30232144441680350a2a3a947f68b3303c60c8c312838918e63b3c4ab921d172624a4a3e889f1a0a119407293d28647232c6f282a5951e23020f1c38908cd04660738fed006a14541c4919f08ce04620dcc32308d104660738035233e3b3c610811900f201ec2a0411981ce00d48cf8fed0a2a0e2490e8ecf01ce3fb40798c73172624a401a8515233e22c41c4811900fe0bd41758cc3226611a208cc03501ce3fb48cf8c211d9e2ec42a040f381ce3fb401a851501e6319428840f381e60ec40738fed0c463b3c004850f0cea22947ed82cb07da1a942f38d730dca195463789ec81e700d428a80e71fda1b6c1c4947d037219d436a40e781ce2ccc31180e716663a940f1882d0a221fec07980350a2a04642878b79116218942018e4481cf3a940f1882d0a2203cc07380350a2a075475288d10ff6061c76787cb16f222bc45886250d46108414d870d0e1e2254337861706722294a368d870a1e464435e816d0a810a6e0ea88d110ea17544d541e381e6061c07380350a2a1cec75288510f96078c59988d123da222c4468c0f00d2175c5bf85d50672304c3e9877d00ee28ec53b829b0a2211bc976840308361894977814507ad0a6e3678fea83c703cc0738ea50f96188c0f18511001223347f5850f11161a8c33a8f2c83c7078c28786db01e60a6c0dc842d1c890a6e079809501ce00d428a8ea50f9601a41c7833b1e76223c00f8fa30bb215dc7f741e38c4600d428a81198d5219d47048f7d0a4903ce07380351d9e3a943e5897f201e2ccc079850f0cea078c28881190c4a0a6c00885830b6e304c1f985cd1cde4b6c447902308fa375214dcea512fe1f2c073900f1666188c0f1851101e6143c199888f0b5e29420f1c8cd1e1a3ec208cc0350a2a1f2c75280e7201e2ccc0798c7f0a1d03ce3e58ea501ce403c01a800901e6046431241b9806a1454312834308362ccc39d912509f904662888b3318ea1452079c0090f963a94073900f12fe00d428a80f3085600442c18119182617348188e6e81e700243e58ea501ce403c4bf80350a2a0fcc5bd83d5029a03cc04b85830232304c96d85cd1eba375208cc51104a62ccc2db868b0a4903ce008811d06660a6c152888f0aee01da073cea50f9606e4310800903c6144432b86a301ce25fc00880f304a5039e08c8a77006a14543b08ea50f1a1e3c60780690c420024288846f01ce1cec42881870782106c72286248233195c01a85150ec23a943c6878f181e01a431080090a2211bc0738ecf0fa604640c386fb0d82150237dc0090a223914312841b06860fa483e41198cae1a8c75281b90c42002428887cb03c625fc08c80108caf00d428a87611d4a1e343c78c0f00d206e431080090a2211bc3e581e301ce3b3c45788b31aee108c31286570fb61f4c40a966702ba0fcc5bd83d502a60b440088b7502aa528403b85c90a861604aef95731c122cca32bc0350a2a188400485110ec23a943c78c0f00d21e340dc88b3084622bc237873b10a2) (ReplayFast.packedGroup 6 0x19ac776948702a90f4e52687b70f9610b49a3855108961f241e683d3135e18b2225c5510f6e112c45f8eed0cda51fc6d18154949b1edc1558a4d178e2e3c9a3886b1dda2e0ca814b8f885a5402526c7b90aa2284c77147b78f6e57fc8f18a4d085a15449a347b78f6e375c77688a507be2ccc43587c10aa2513c00847b7971e3664a3681550f6e579c3164da38aa65874ac588bf170619925c7c3f5171d36662a9827d261251b26c3cd870d0219fc47f4d87914a22841f687e711fd1ede8f187b69adb4b445a54d67824e04ac320805090d3077462685cf1d1e224c748806510d1355601e80109a83464c58d483d919e47ac41e4d0f919e20dc650483d919e32847fe883d002134066178a8e995f2c5433d8b22994f1dc46aa4ca5919630c2650c8c3118210dc5474c9f8cf62c5263fd0f1113931f67fe886b23d60a92639d08114f530f63c791ec9827027c0518e66893f127c7bf4c0f866623440ee8c4d092a01949a54bad963e2d5c33d8a83140e3bb442887808b1b01d4038869e8ab7128432990030ab63b5c2c68ba789923ccc2724b9796ae19bc6628b1f0cde4504063821984320d625c6cabb07060e4c24b8afc970700245aa8b5700125c545a14b7f801e00425bacad3071a2aea599c153174d29d63c782588b6b16d435386e294ab08145418a47018e0d641d383a915764d0455040df858e5324664806b1c3a037cb168612949b10aca74854b2be105260a481d102a610b45ce81b294771aac7194a338e32473a511c71511fe23ec4a688e3093a3d3c3da8803052d283e47488fb124a238c24e8f6893db54f4a96837a93c305a40b6811692bf4d0c770491790561f0c14e939491772c9c33d8b188b2316443e14887930e14f4985487583aa26aa427c3d5087a10ec00847fd812e024c36c47a9812e024c08e96b48833106499a4787987a29e49a746fb8f0e0c6c3f28d008df32bbc33a8afa8dab2d245a987fd169d1b4ea908b488d9f4d0ca9e80108d7f20943e146bd81aa031232bced50eca073c5a5462d8c5a5774333866b0b460042316c153175918963c88ca08c4317dc39842d9886a0e8c0ee8f8d09220b6419f91491ca517ae2098f5a8bd30ae46ed916b213512ee35286af097516de35b86bb1b151646b4e9275111d150631e86a51ae6040c13d453f951e58ec008451196a645bc5a744b990125762255cac50cf62b0a237c8c11ca62a3a1e0c1d5002106e65b68ac081e70754248849507fa0cfa01bc0f303263fb423780351bba31cc7678ea510a206e428880090a1e12e41e08c0f00d24b9401b84ab0a7e361c33d85e10c6e464c60485fb0bfa22741658cc900c6247c4d8897d1ed212740fc84c903de40bc3e981fb0b22207a071c5e70d76038c308453f897212ac0dc85110012143c6398ea510a240346c385158cf61e02255cecf00f201ec03e8540878306e428880090a1e0f042db8b3287833a940798c130f2606e428880090a1e064c3e585d71196378c4458a8f106600446c3867b2c7651f20dcc1931fda03cc609846f006a377475281b90ec209643c994970a1e303c15c8f15078106e60798c131d4a145459985d703263fb423780351bba1f2c0dc8c0f00d24b9425c9497078210548ca88b108d21fec88e41b98a2a2ccc0c98fed03720e542558f3a8a2b11bc0c98fed247e3b3c05492032bea15020dcc46f03263fb491f80351bba31cc76781b90eca2cf453793cb0fb62f6c6bc8d95082a12e46648541216225142c795b9185112e60c98d0f1fd906e6127846f03263fb491f80351bba3b3c7528851006e525c0dc84150972150479d805d00aa0fb40de8a74837311bc0c98fed247e31cc7678ea510a2255c233921d172615044a89195037112e61d581931fda00d46ee846f292e48fc0798c131d9e3a948cf841504a61504afa8b32895703cc60981931fda3a941c183890a2a094e02686d30bae190473e8531095a034cacd812c8447227c2fd40f381e6144412984f5006a327c0c98fed08de37746398ecf0c4e137c82c889d1f5a257c5d984fd27aa341c5d88d891cbe2dbc05b895b11be14fc25c84aa81e7094c27a8035193e064c7f6846f1bba3b3c75280090a1e088c59988cb0c4e137c44e895f17062f8c27e8d89196e03cc3fd938f016e1aec4638541021a100c1f681bd244116de01a8ddd18e63b3c08c44fd8e8e0bd43a1447d882a58c2129c4f5006a327c0c98fed08de37746398ea510a2189c26f85e70bd217ac287800912be00dc5c187470a220bd4a5186f517621fa47cb8da7172a362c28483ed11e2229402383950c59064e01a8ddd18e63b3c0738b33032611f427e859708de094c0738b33182618e401a8ecf0a22528caa686b50a821a2c452816d1b6e361a27ec0351bba11bc12996f11706304a23ec47d08de094cb788c13006a377428886f508de094cb7880e71666304c31c8e090a2213f401a8ddd006e31cc7f0846f04a6304c292ca23116513f659e87db14de11bc01a8ddd18e63b3c37a93cb19fe341c6bc8bdb1b320bcc26c90b119ca40048cb425388fa144427a80e7166611bc01a8ddd18e63b3c75288510c46094c27e8e09292e0c646688f110a824f2c8ca87e920a61ba227ec0e708fa1444129846f0eca534a23ec0e71666088e01a8ddd18e63b3c0c9c0090a1e04663528675114a0b2c31185e70c22)) (q (ReplayFast.packedGroup 6 0xe341cb8a5305b2292a225c07900f6015c03e805500b20b7c7a38773014202742258a77170e18ea213ca7f00f201ec02b807d00aa016416f8f470ee6028404e809f01460e4c7c38dcd04c6580423487dd043e08941f2820f084e2564498463b84c6089452943218be2227216fca7f00ae016403c807b00fa0154b33877f0642081416f920d2cd112266098a6a88970284051878508950ee604e809f072e045a190c05700b201e403d807d00aa599c3bf82df14fe00dc1dc80c7064259a4050809d065629ec659866f14c646449618ed914ce29ac52f97250bae12243ab8ec704361354131900307260e5c3518a5b1b5e292a244c7fb12fe1b2cad9444b8f9e218a1dcca7f0772292c1cb832100ae01f402c807b00aa01e416f9669013a027c08b9667006e0c04531877f0e2a33ba1dcc2df0772296c53f83932c02255c1ef8359073e0c045318a530cf610443cb43b980ae01f402c807b00aa01e416f966907520d6453f83df19e6599a190c32105be0ee453f43d3ac02296a1dcc05700fa016403d805500f259a4b33803714c63abc2fb8cb2866b19bc180c03711410b7e531861d00ae016403c807b00fa0154b338a7f05be0c04190824f2bf6028404e80a3065629ec412909f1eb22344440821b09aa0504983807704c6142c6e981db0706566452f897126861242195c0a101464202190c77f14dd0c1e0728114860329bc53f80a101461dfc63980a114b60e4c04e877f05be098c170c21b213d0b7e02b805900f201ec03e80552cce1d8405080a314fe0b7c3c68c7285bf298c02b805900f201ec03e80552cce1d84a038a5e85bb0284051908114fd0a9e30e8a62853b1d7c99f837c84b34764190421596ae507cb8e421191462f3c2f883e907ce28cca6441859686037632b877716a9030606080dd05ba09f41e98211042a085caaf854b260e01dc06a814b0cce06143518e57036a076c59c8dd70dc9085616e80dd0422468406083a704fa0854776863b268e53a42a5930706b20cac06a8076842b0b7406e8211234203041d3827d14ea0cec0e78285042a0ff419582e10896093210ac0dd018208441d383d3256a152c98383b906b1084606083a701ba0b74109821514ea0cec14282010f8e152c983933b04220ee210ac2131dda0854a818258842b08541fe8866842b219c19a821484b34de476893468183037416e827d01823bb412c87c10f86152c2a882a7260e0a7212cc2df0182037416e8eed2a062134180830704fa389c2a5930709120b84768825889132d0c10282df01822d544238b4a85bf037416e827d07a62aec0608eed1d0a12243fd883b00221b2c37e87c70a964c1c433863b0cce08540d381a906222d543c28b4317fe1f7416f46fd81823bb406e8e85091220ec00886cb05ba1efc332429d8c764d1c14e82588c77535c3658666854f3dc443382a689130f4c5748abb01822d5406e87c10a964c1c3e18e8505ba09f45038a4715062c7c5a182d10b8e18746ad8a330d1e1a3481e823f08962b4c1a1838d113a1c5c8788873015a061c153444b87364d0c5ff835906f2080405f425980ee03540a596708183030406e88250f82152c3e18e8505ba09f4983825906723dc414e801129ae5124a5b86a3035e0694062848d01a60e6c9d142598182037416e83b9104a4e543e0854b260e09f4742844b285a052c0c28667018a076c06140c18182037416e827d07a609641dc863b0a96154403b930708964d1ca16886b0666052c10c888d0912061231dcfef285a4ad2225c077260e051c0e681848773037416e83d3018e09f4a5d854b0aa201dc42280d50cce50b4049844a81830f4c12c80dd05ba09f403a807106724c1c10a8e570772031ca5d80c10aa2199c351844b1056223444788d10b5e2ce46eb86e288972c7c00886cb1bae45021dcc0dd05ba09f46dc89170022535c33380c50d96030a16ecb43024a195c33783d315d2281c5238a83163e395c45088a50fce1fa41ef83e919920b7439284bd2362171c5194331a1d61b9216ec5fb0c06178c52a85f485ab0754382886b27ed05ce1d48c4c824b2d0c33783b881bb1f2c6b780dd11ee2d0c32b87f10f960f4c574879d0c9604942a88173268e219c6eb88a082e70ccc1718b1f07fe05745038a830be222844518a330d1a375c1f388ff11d223440ed914b129a249467e8493171a0a645698403068618ec1b4412581ba23dc1ff87cb0cd63fbc33281730d4622846eb88d12a06004419986fd19fa0ea49d140dd87a62ba4776844b15a60d0c06e95030cd6199c5db85530f7a1a8c365801105c60b745698a0715062c7c9d18cd907522d2c963926301a503761e98ae908962b4c1a18eed140e2a0ca8180dd0ff2219c039854b1c564fb400892550d460b8c58f93a319b20ea40ee8b4b024a359a06ec3d315d2112c569834316862d543bb8eed0f96281c5238a8300e20b7416a833107060ea406e80a5139202b458f85f118fe08fa06ecb4315422b4c1a187770f96281c5238a83035648c4a6b820304362c7c1b585f1047e037463f433185b60ff496393ed03aa0cc2225ceed07a60e6ca81844b0f6e0ff416d92c712be03623dbd3430ff201cc316d25517fd112e1cd95030cd6199c5db93430a960ff416d8e6928290f4e3db87cb07a60aa4215893e87a71edc52683d30eb657c43a6854b0fde) (q (ReplayFast.packedGroup 6 0x1e5c1918a6b216a29fa051c05700b201e403d807d00aa599cb348715013a086c08b8a530772295c1a18a5d113a179c3cb409f865629ec1dc805700b201e403d807d00aa599c04e821b022e294c04f8f4727121fec0518a5b049a295c52e8c271506100c9b1424d8146296c02b805900f201ec03e80552cce027410d809f1e8e4e243fd811724920cac53d821f149e0934a938ecd07ee0f6c0ba933a849b015c02c807900f601f402a9667013a086c04f8f4727121fec08b8ee3244a0932051c3b9013a086c04f81172492294c6f59601054e295c1ef840307a9027e1958a7b0772027410d811714a6027c051882507a6296c6f58427054e295c541879708060c8c24488c887a7027410d811714a60ee41e98a5714ba309c5418403119a30121e9c21f149e1e3c19d86d1104a027411d969b00ee0b7446881db112626ac15243078ed62eba16fcdc111450a962e78010813b027452f862705bd027616e809d14f60a943fd8a6f0eee418a152c21f149e0c1c53987910ead027610f8a4f060e29cc1528a83084e027452d42a58bae1e44465882d1bc60a9207bc7930bae378c54789bf03c60cec419801103aa03dc032870c860f0c1c52d83d314d6109c3cb862314d6112c53f4427822e294c1dc841112ad0f4e52d83d3014229fa191c8cb06463794419853e8143045c52983b90142027c2348ee90806104452b8a831196379476143d38142028c53d876b07a629fa183c0a1013e028c2138a57060e29ec3b588610ff620145418797085e230c46488cf09131a8c53f8a6b0cea1b9a183c21f149e02761838a4b0c560272183c33b060d109e10f8a4f013e028c53f842714f61e4c24488d12bf1122610f8a4f0676045c529807d00f601e402c805500ae0e9c1429667040a1d945e787cb032647b43fd882716f22a0a213c0a101461dac1e9c8630fba29ba183c3ad21990a9e1dc8956811b023403b4267875a422a04ec11714a60ee404e809f060e292a08bc21f149e0e741538117084e099c5354117822e0b76535826b854e099e78886a50d5e1e5a08bca6f0912292c15383b9013a027cad78a4b054e087c527839d0772027403e807b00f2016404f805500ae30cc7a387650e26045c06382dd06b208145fa8a7f26fe086c133826b14f6175c24542dd87720a9c3b2821f149e0e741ef82dd14f6195c1e9448994960a9c1dc821f149e027404f84892b5e30ca244ca5f054e01f403d807900b2015402b8f470ee24faa1dcc3b914d6188c1dc8a6b013e028c37484890d4a1e5a244c3b90911112e33a8fda87730e0c10f8a4f0772294c1c783891496296c0ee844b0676234414a817308064c1c2ea863b15061edc415cc250e191ede2bf8d7b116118ee2ea88d1185e10e454780110e1a15fc80e444b843e293c00f8a5f14f61e0c195c07d00f601e402c805500ae29fc195966687730a9c1c180a1014618ec525839514b6112c32b8a7b0772218232bc44b043e293c4688c31150629fc37e86568e0b20bc04746fd91a20cec458840318ae123c0ea83df10d6064c451465791a2087c5278c31150629fc19d844b1162100c78d848f0baa0f7c62488908897087c52787fb089629ec19d89bf14be012c32b87610ee2328c5394657843e293c2258a7b0ff626fc52f809d0146142c26a883127d5112e10f8a4f0ff6195c54183b90895195e467843504663c5a31dc2a70706109a225c7fb043e293c04e80a3100a29cc11e875f187613543c8850b14bd109e21382df85be29ba213c21f149e01f403d807900b2015402b84272cce18ec3c9844a8c77015c02c807900f601f402a821f149e599c129844b85ba29ea213c21f149e1d841298a7b07731ddc53742df94c6297c3be909c843f0a9c213809f0146087c7338a6a843f087c1cb8a4b00f201ec02b807d00aa016416f8f470ee60e4c52d8a7f27d619040ee844b14f645b433788d107060ee42018cc50921112e213807900f6015c03e805500b20b7c7a3877308950ee6213807900f6015c03e805500b20b7c7a387730c76087c1cb8a4b0726296c213807900f6015c03e805500b20b7c7a3877311a24fac45986a32b7d087e32b8a5b084e01e403d805700fa015402c82df1e8e1dcc10f809f014211a4456809d04c61d041dc46578cae292c03c807b00ae01f402a805905be3d1c050809d0ee6098c1128a530436027c315811501b60e6c1be4657884e195c03c807b00ae01f402a805905be3d1c3b9870511661a8c04f80a108d2296c35786fd14d51c1603c807b00ae01f402a805905be3d1c050809d0ee6109c131821f0e8222b41dcd07514c5087e03c807b00ae01f402a805905be3d1c050809d0ee6109c131822514a6086c458821f0772292a37ec8d12b7e50ec9f543b9880654c210fc07900f6015c03e805500b20b7c7a38773084e298445780a1013a098c10f8f871416027c4e3862b07720454057860d11b61d0c4988713041d195e213807900f6015c03e805500b20b7c7a387730c7729ec225c80520c5109e53f842714f62a0c225838d0726294c52d8c47119a323c06d86a31a6e298a225ca8300f201ec02b807d00aa016416f8f470ee6028404e809f04c6086c1128a531b66296cb00846907be0f942018a5706f20e0461c839f14f1109e53f87971506109c52d844b14d619d43118fda8897214412788cf0896) (ReplayFast.packedGroup 6 0x381c6dd8e050f0a23ac4cb85bf06ca22c46c987fb15c6109c24693f90f962284451886302e20c6c5fc442786220bec3fa4365880622b47aa848c84c735dc13188b2816b05141d486a30d8e1b2c008827d06ca02d45ab8d7715ce0ee61f9842b05520f521b2c3a90d8e1b2c008827d0c8207748fd80430d4605140a4801f077235dc459826307be0fcc92b88a284c7100c1e9848d154a2b6457283111a6e1e141b2826287a710ac1ea82fb09190ee602a8a2707521b1c365801104fa1a8c00f8abb163e03045aa943316a234dc3c288a3114203ac0b88157168509f632081dd0bae303c8b6422780aa31bc7028ef4828b01545138149003e0ea422a8aa315a20f4c225814500122b4c13e86a3115e22cc18c95cf0146089c4fa8e8118c109f602a814500122b4c13e8ad107520f4c0a4844b114a2b0c450801f1546275c22a95c1159e1f8c0518ef5044f015451388a507d22b0c45082cb07be275cae780a3228236ec7028e81018e3c845c9835911622dbc1028f80828b2b14213805504fa2b4422588a5158617844eb84550d460ee4329865515a605141134427944e0154562827d0c822b441d4844b114a0f7c56188a103ba275c00f8455084e1634244938b250e2b3c56987e302864b840b680a3232112262eb870316b9109e225827d0c820774568916d084d112e56884ab04fa19bc56883d3003e2a8c0048ad315861a3c3468a2700aa19040ee916d159e275c08084f509121b0436186a31b5e16bc7918b6f084b410c5c943d3803e2a8c3bf8ac884fb2b4422a83d300aa2b1c561862f13ae04044288515158a002456986d71975052622a8149071a09f45638ac30dae1094562800915a632ec56843d3959e2b4432e83d2884b05241c6827d158e112c567842515a1112e428805502920e34561827d158e18bc4eb81010a2a2b42212ce51159109f65138055091605241c6844b11a22b3c3c2864115a209f456981dd13ae007c22a8ac30a3a14fc5628549260e1b0436186571b5e16bc2e58f2311fa376c4b7823f2b1a109459988b11b2600443fd8acd08563b8c3a646578cde0f4a2a4c5d10d2e1c2229fc51d02920e3413e86b915a514760a4838d08962344567827d15a6040427a8488891705241c6844b11a22b3c13e8ad3020213d4351848980aa289c56195cf014635246dd83191d0200b2225c149071a1904568827d15a60ea40ee844b0d461224567916d1ad630742484489944e01540a4885108960e3413e8ad30752190456881dd13ae007c244930707e61744ac687110d2e050c5624489865634545ae8491079e06c48e2859d0d8e1634388444b82920e343208ad103ba1c2cadf866f084f2b3c1e9cd5b159109f60a4838d0c822b440ee801f0752002446783b707724a1c38585d1260e09f21dcc8cf07520774547843709220f7c98385d11ad23ac21dbc8cf03ba3404adf432b892e0b6c5ae427f8c820774468916d2716303c2488a8f28ba06c436c427d8b1a2d720a4c01f1556187400f8ab90292007c5588aab1546040413e827f1ab6228455b8037203641c48ef8aa484ff289c02a8101156209f40048abb15562a8c4e984f50cde1a3c3468685155e0774320916d20e22adcb8f8bc9114636ec7408d5f11d62dbc4cb902b172509f602a8aab13a609f20a4c055003e2ac41958aa31556274c1d4814906b2086455c820505a20d5c16b827f00122aec1db8ab325c61c4c27b873322fa1cd455b8037097a05cca4b87c3155e1fec48289cc876f007c551832b0752052455c835904320b5c13f800915760d5c168820515620edc9068ab50f863a143fd883b16f2004413c958c876f007c55587610eee204c55b84d502e63334557427f80aa007c5588aab13a6040413ecaad1c86356c28a4149803e0cac55580c701ae034c55c814923222ab20a4c055144e007c55c8ab115562a8c4e980091576052413e8ab72e3e2f2427b8ab309d217c46af85ff1b763a0425a8d8b145a24e455a427d8c8205cc2eb938b0666521a0a4cab915622aac55786851ab62adc45080370f9609fc48b827d002235340a493368657007c55c83df15562ac445188a52e3e19bc3428aaf05bf07747f842dd806e38e216cc7831a050a9e20d8c14854b3a64135c97f264509364678c3105b1087e1a29390828b0edc45941178f1a325c17f8c048147187456140a180aa34dc0758dbb11660c641b0906c813f287c227830d1979027656c8ae723262b6a03eca9719be2b2203dc2ab0546053c0a2854900ed01e60498095109e27e202cc7dd165d015e3468efa8043015401090290091015616e805700b201e403d807d00aa599c04e877714f61d94539877d14be087c5278a7f013e296c19d88d101ee26fc0f18a830ff625fc3e581d505bd027e53f805700b201e403d807d00aa599c04e8777014229ea04ec09d043e293c10d83b9013e09341958a7b084e296c19d80a3022e294c152840306da0fcc13580e514d605cc52542a594fe027410f8a4f0436015c02c807900f601f402a9667013e59a41268cff14e608dc11d842714b60cac53d80a319660a943fd882f12fe22bc5df8e730d4614cc326851d14cd0a9602b805900f201ec03e80552cce33cc1ef821f149e1e3c04e823b06760b74468849311260754152424d80ae016403c807b00fa0154b33832b14f6027c05196691506))))) (q (q (q (ReplayFast.packedGroup 6 0x306c13e8b1304062cda13ec89b0d5e307c1b08610840701545138347068a226c7038b5b020231b4347820308420d846ed8b6f0c26243c067849884070154513834711362d6c08088b1102e45ac48780cf084a17fa0c9cb5b08aa080c13e889b068617f406382cd06b2043c16883d5080622cc9e1819311410b361ef83f3114a2b9a08fcb5b08aa13d408f83df260e0fcc2a582cd0406229413e834315cd0b3633795170686106c6bb83c50d4604cc334411f96b6115427a82cd067e2c4c10186af18ea22cca8b84031666533c96e83d70e9a055408f84cb14590cfe27a8b5b08aa0b341a88dbb1c0e31b42ef833f0bfe159c1fe83432a2e2ccc21282e3063200443518e86884b01545138347068a362c5b7821f093212f4b4343fd80aa289c6dd8e0718da177c8928cc7093e376c4758b6f12ea26142648f990e260f4e0759086867f01545138b5b1b76381c2ef80c702de0d64168833f224a331c6ed88eb1b16243c4c28be7019e00147dd80eb2762184c1b587bb1482139219fca2700aa05bc1a38343019e545c4878b3307aa376c201842b067e0c621a8c27d11360d0c2fe810f018e2ccc1ac82d107aa100c21588b3067f22c400886a30ff622d498242cd96b619bc6a6820304fa226c1a185fd021e031c1ac821905a2406cb15960c8563059c6c6427d944e015487e912504fa2cdc4f78dbb1c0a229445095cb272d0ab62fd911b093e15a4264427d80aa289c89290fd1efa376c4ba8cc713e2177c6368d230d5e128489e80a10991080e5898b1d1c0e1abc0fb4161930a139209ac10109ea015458f8b39140e2d6c22a8eed1bae2d5c6b88851114a1ac4ae58135059615a45c98f0313260cc2060c043028a04040608b5b02c22eb4596416190a2040422a8a2716b60d4c777812311660c64211820316562c7459b909318361e5423881611ed9080e02a81f716262c844f7851483ef289c18c8e0910f5039e56d8ad91f2a2b72060c043028a007c27a827d07fa0ea4080845506a62d6c07380c105ae0d6406381f70246080c36e427d8086051400f810108aa13d407380c107e60cfc2158bbc81833bbc1d480c0840717f47538b1083ef2ce450887ea81cf01545138b5b06a63bbc0738a0715762ce45968a11163e2ba4092cff720420ddc6c640e7944e01545ad8d77116622bc18c857915ca2b6c56c842310161ffc47585bb131e24aa060c8d31dda35dc4598403091e0f7c1f9809c808705140a4801f09ea07743208043024a01d42ac85d103ee23440738daf0d461ff419f83a908aa03041d883f304fa123410184031166263213fcb290cf62c6a13ec055144e2cac5ab8b5322d24b5c703831925f63eac7ce892a81cf07dc46881250ab2010c32081dd0db605140a4801f075213d433780c107e6039a131c0550c3a31b477a420384c6080a073c3b108aa13d4073820284c701541a988a51142098c4f38e5516224b840b1865484c72294113c61d044d080e02a8a0716ae2c7c35888a50c3a3bd20fbc12500ea010c32081dd028a052400f83a909ea07dc5ae83f3018107de1d48043024a1744131827f04fa2ed42b8857f0c8207749c0870f00ea07dc2428527059a2a1436c812b04062094759801b2569080e1a882b118f213a43a9820301a507de13183a9024a17445da81dd0c821c3c35185710afe19bc03a81450292007c3c682ad03ee031c09580db035e03fc5cb8f29021d0ab63e0886b10e206c424a4263875209f409285d103ba190438786a3176a15c42bf866f003e0fcc248842d002216ac7378263018e1f040fbd141163e4d4c58b41258c824c1c02181dd0db605140a4801f075213d409285d722da09fc34f80d704c5049698383a90182039c5968b57163e2d5491c8b4281cf289c02a83531c0e039c30e8c6d1b7604945568b2b16522c8c1568e052b96357c3ee8ddb132233242df9040824b289c636861d1c0e1ae468e80a101b62d04909812a81cf2c7458d8e5516222c547d588af1166356c45d87fb08062e6c24682a9059d030606080b501b604ac06380e718f63a52073c61d18da36ec0738adb23222b9a073ca2700aa381c1a18d77224a1ae48478ddb047e2ca2060c055140e2cb45ab8b1f16aa2ba433d919303d235c481e8d5b06860fa424f9654816b3ca456d8ad90c3a3472021c64103ba02d42a495c10db605140a4801f09ea010c0fb80110b961c2407380c11c0e0492073c1dd016a190402184f5003e05240a286db0a92570498381f70022172c384866f0752098c06380e706cb450458e426386b204ac168938d07b5039ea36866f002222843e580e70aa22f0c6cc81550cd907de983818716660306513805501822b9c57489db154a2b645728d5f1b761874702878511d62dbc4cb85bf2b961092060c055144e192c1d4834301823ca4892841b14ba07dc5bc40c180aa289c1a18a0716ae2c7c06085c716aa50cc5a8861d03d2331c81e88a11146252c391817110e504960928b56808719040ee80b5028a05241d4809323f6010c1d481dd0c82152498383d32b821b6c00f84f504c62d5c06085c715d22d449b38b4284c7015451383a9260e0f4c171864b04c60d941a18f2914ba106c5bc90fd03ef036c610812b11fa021442580d7124a253444e807703ee0adc3d583cb87860f2c0b18fcc86cb015451382e308aa2b9c5528ad915ca) (ReplayFast.packedGroup 6 0x284a5c6caef03ba2c441ad8bb9171a2c0426186331a460d4c33785ff018e359c06d80f50c22004435185cf1d252e3657781dd1622322c320916d06a61a8c3378dbb0c3a3a0488d88b3063222941d9894a90eb4fdc2e785d510ea0042424c80b08e118c631884c310912e0e475837696df2ea44704b5d8ff6451a28ec51d1b992cce04b809302392a0e2258be7045929fe44d915c8253074c93c812894f7255c1bb4a778d4619a47774a759306112a4bec06312f929ce0d8926894df295c29e4a6b930e0dda533c0e30871298e1d5937294bf10fcb658c3894b720e43e44a5792b611c20dfcb37153e37a402281bf01a100ee222803a94ab368459b4a538872419a527cb2f152e3a8c69f4a4d833a2b22495c8e908d224ac23540e981d21212173cf35156100063b58001100a48cc45740019a3e1dac1738bf3033610dc4c78471100a3af4b3a88a3114205c415e855d0c9a0edc000853a85cf201442e82e719fd287e50f8010949718ac54c4a479ada2d0a516d1e12bb9289e1638a2382e2152250fc43d2c7d286e5a1938916951f663ed87d906ed2846895831506ed1eae44c838d014e1eac483844a941f4e3c3094a0b8912112a4fecb25196e2c024f8ce29162d0e2e11280e50716087c1b5842308420d141a387030c2527362428376938f130c5e88731059223f24d7c43906ed087e072838b06d90846513821e8143289c050405580aa08424d5c0551b0d267e02a911481bf289c02a80de92eb0154781496f80aa289c511496d944e015450745b7944e01542db495f80aa4e7a28ac0550a2925665138055143517a651380550bd112e651380550971255e02a8a271edd252e513805518c1252602a8a2717291dd651380550ee91e0602a8780927f289c02a8f369273289c02a896c82b701540ad4499944e126230dc055144e186a05ec055017924ae5138baa83cb01540f24917944e01544a440a7944e0154053435f80aa289c1af41f9944e01540fc490f80aa289c7de415f80aa289c0af402d944e015401648ff944e015486f4749944e01543a44031944e015401848fd80aa5322439ca2700aa21ca47dca27295908fe02a823e80730154513803882af289c02a815691f301549ce410d80aa0432475ca2719ed238602a88e091d3289c02a8da491cf289c8d848e580aa267a471c05522a90c96513832491bf289c02a91aa91b7015451395f68a1301545138508917f015451392ec878f015451383c69177015451393869173289c02a8f18916b289c878487b944e01548b5487180aa4bca0a1c055144e050a433c05525c1213602a8a272515212e02a92de908b289c02a926480cf0154033483b944e01547784813944e3f523fec055144e438a3faca2720b901ae513805500d5095e02a8a2704ad1fae51389fc8f57289c754479780aa289c85d475380aa33923a6c055208d1c0e02a8f3e8dcf015485846dd944e3e4a32bca271ea1174602a8f528b77289c7cc458d944e01547ec455b80aa289c790454980aa3f0a29fca2700aa3ee2293ca271ed9147651390068977289c7e944a1944e239a24fca2711c9122e51388de8913289c4714485944e236a238ca2700aa2dba225ca2700aa362a21cc055144e376a21bca2700aa23aa213ca2700aa23f2042ca2700aa0212212c05511d10ff602a88fe80c7015403143d380aa23ea1dbc05517250dde02a8cc886a301546d3434d95662ac427b8ab6867f12ec578432b9bbe2282167ca2706990b36b698f4515610ab658a8633160908ae906822a84fb08ac01ac035114108ae5a08b1d2e16139c39a40f986fa03e41bc4193904e22e20a4c055144e189c26f8774828b38fc5864135a02a2d2a092d07515b1047e3c88d9e813b23e459f405f8686178477c4043829205140218009003e0ea4080845509ea047c5ad8123026a030404e8125080610dc21c801100be2b6c56e86a501cd017e51380550b0621445ad835309ea0d0c613836904364b6c964902101d6064c6ed89910456017c0b48330845701545138ddb121e3db406786e50bfa3bda0c9c22104562aca092c05508aa0404004809d07be2334428812316b6124424781b503a20ccc0088833118e1a8c07381250dca2c4c59089ef0f010306466800907520fcc601842f0182387c24781d10672006400b80d3043104d65ad8009024611546a581350326039c1f98c03085e04cc1ea8203091a06d43728b1321262c82101c2fb059d064e0048df50012048c22a8ef7114a22840f48262826b01540918b5b06a60ec41a1809d026a37d4450903d07d21f8c77b8c6d032504d61d8809d0686048c5ad8353024a228481e83e90269064e031897d055904d63088c6f00aa1f8c0318f0112fa0ab4589409d824602744528df5024b0154513812316b60d4c5958ab914062c740928b36823f0154513800906a6007c1d484f503ba190446783b70182047c1ef93070ba202749438eb106861a8c337889d114a2cac55c8a0322d22c741bb86551ae204f42ad411f80122d7468a832b092216341e78a8f0e1503061f98d568087015451380c1008605140a4801f0752040422a84f516b604d408f819323ee381c1019125129609f45898b1d1cf21abc668868b0d1220548b58f6d2ba109f602a8a27224a381c6638dbb0bbe31b4391871b11d6362c4c283d311c5080e8fb8b5b1136)) (q (ReplayFast.packedGroup 6 0x236c4e8491787120d9c87e89172306112a655cce3068a0d9a14bc7dd1956483475787151006159c1bb8945130e42b43da81ed052d250e6ad8777071238ec1f583ed0fba250c44c83450e664bdc020c04111f9250e3ee91311046243c4d989b9081e0edc4a183671026360e671822e9a031f743bb89eb19561c5497b889d0be2288a4e8c2c70fba1ddc4f5889903de0d1c6ad873111fe4bdc511472da15e2c82393c16d11c51c8e5fa83d48a1f1dfc3b28aad13422c92107cb2911460b244f58425122a0edc4c98377130e1f2c36d85df041e360c3e9872d0e4e17fc287889d03de02cc47e84851ad22744592882521ea2c043c685d71116232c4688b2d1a022bba107c2c907fa24dc4cf820f03de1c8c6634d8393d6228c164872f07fa267c49b820f03de360a38fc71f0911369e3b28b229b4b18cc31b8d8b9602010c54941f1a1460d4c4f583ed058e088c6c588fd068a07c2111c72f0445362e10389eb058e0fb41e988a10e5217fc3bf83891b151ca625e8729042222726c5c9eb0bf2362c39841f183e222726d1caef058e1ddc6cf8b010fba17c41ad89eb00862a4c31b84c700ae0ddc4718343113a1ca47d388b49b3f1f743bb85f1040a27ac31989a31146130c76c8cad07be0b1c2fd949b018e1c6438b88fd00d60d6402080c915de0ea45494d998d1e392c1ad85df0c3a1ddc02b87dd13d63dec9bf88a3160236641c783891526010c5774d998e3222643bb861d0952362c6b682c310c621744838a529b17187444c87171ada21ca31ac6350082356a31ac7dd0eee48dc56d861d0c6a177c02b89eb155a44041bb88a124a2362c596859f176236366dd84388c6b1a3c89c86349b1722ac21f839d245a0de470b8a8f043635ec46487fb230a35ba6c3c8ab26d635ba6bdcb4b00122c926b7cb2300122d0a6b6c0ed06d235ae0cd8d369ad317fca4d80ce9ac3306c21c8e0506ed2e465c884e49a9b5a741574d3f86ea446269dc825111d2f7e7648f7d129507de76481f6950f0cec2478bfd23da068c4bf4821810a4dc23a4c9f5010a26dc410877109be1d1c44e81f50e922a0a522c6751aa526363898f1e92771c4c61f84fd150512ee70486e31142229425d856510cd248e44b8ce88c2b2a1c52245ad955a002455d45899142229418a82cb0ad2267a28cc5190cfe19ec4f383b68a3327ac588868d076d140e45184ff8fba2c8a0c6c463031a11aa253c5cf0baa2344a38930717fa068c0ed84a6895723dc435888b211a146403b85450b59062646f8377076e22c44ab8929144102061128cc280830e4c72581230f0a0c7c5ef881301020104231928f08d206241ef889f07ca0edc2558d2b1b9a24a44c987fb0b1616fc6a69195036e062c0c7898d1a7e34dc56c839f224e42e421f837906062a3a020c393063e02043c2881317be392c0209009218234ac1db889f125211ac0c681c709fe264c3f5858905e6352c2df44ff87260c7c3c28081008234ac44f846b031a204c5ef9009076e24a472581c702020ddc860835328ce183c3088587021210e41798d3a81030fb4a8f404185ee1e141c98813063e2f7c72580410102065c0c6819b081e11ac44f83eb1b9a32741bb893b124613fc281861492470e4c18f87851c1a08c2409c7e31245010617b804106da10e45b4837686db2c442cb859520e901061c987850cf6010442a81011b9a1f941bb84390b2e16541a994670c1d06261c9831f0f0a392c231928f227e11a444f8d2b1b9a158c2c5881313ce2c4464e8377076e0f4c4d889291a9a01fc8ca818b031e0624065836d11360844112865b0a72208a409c3930f0a0c7c231889f1a5637342c5856308d244fc947867b13d632741db83d30c6624a44898d4d036e032c44d83471026033c8b24d4d863e1e140e3885505ea352a020ce4b13ce2c4433f86811a9a21546e6889f0fca01041db90a490ab21542c588a31aaf10e41f583769a9b0c7c8048d2b076e227c49481c708d5352e1cb8f6a97cb07741cf83f3085212444688be49a7f2a4433d8a9293bb2a4c4ee8ada9a2b1a9413d4d039c722cc2680c637072a2ec46dd8d230872237c44f83191162255c2314cfd873617542e793431e3521fe246887f092133de3b2921d231a2f3a677c2b9214210e2676c4111585339654b95251591262e244898a8ffb1ae438987fd29aa525c923865309c229ba66fd6832165336618e8cec999b02bc1b44cc98f8649d44484cbd83a603d4097497d826e127e067849f122913264be84c8992f23740084c7f8dca070c28a4c79863a3a22639c3e90ab531b63388d28829f053c1eb4679898a19e46914c61846a3d7a62bcb1d166e048c6f04c2f985e071a61dcc2b087256f2617c427125930962df8063132d304e057810c90df0c0c43741fd83fa0922607c43f1dc52fe66b08b3497eb05dc60c44a189423b025e1d5cd0e052ef627988f8976f36f442a8cac976b2be41c48ace975f2c0cb818b30975b1e4c2e9853097570e94acd837c97530ff44aa49199232112a2e6c4eb0b9a14ba16bc7cd1d690a2e14482d705152e5e4028f9e972b2ec45964b9392ae11a2129c79304a52e3e3c6882d022e4cf25c6caef07522cac5968b8d158a010c05acb11160218cc2618aad071a07741d489eb06a6348c70385ff0cde028406386a31ace3a4c06d85cf0baa02d49838f1b2816) (q (ReplayFast.packedGroup 6 0x5cc54989dd07620e2c2d785d71602012c31f84a7155a011484882210f9621d4a0581b51d420452110c8a11146159c0b888e3058e08821c5cb2b198a13fc59481c902e627741d88a9311a2115444993f70f962284451838b164521565928dc3164d0e2e0b889eb07160b1c42a88e2871705c44f58bcf0e722c942b3878d0f1e238c5808aad04430b0c6c241c987be4c1c45185d50f964fda05acb2b00aa331470384ff1652234436d831106762ab41c58b0102262a4c05a8b228227189c22a80451a96039411081150226059c0e489271b1a2c42671c7e7076d0e2e5958055198a13fc594835b008627741d88a930bae0cec55688d113d618ac671888b0f1a2c94591921f0715338e1ad8043152618ac27f8b2906762ab419c8b2b08aa27ac3e588a1114619bc0b88ce300ee23dc2ac8b271646238c105920c99c7175c26686a306a634b2662c4ff1652289c19d8b8d955a1dfc5914a278ec213fc59488d11126391c7189307160205cc3c4804b094e2ab24b3ccad144d13fe662845516562e345968ce3158a357c36d8c171c0e10e44b3899909fe2b1445088a302e20fbc03082c70d2236645914ce3998a30dc56d4cc596562e345968cc511661b0c5c68b2d1656331461089eb047e2c42662c9eb083e2c44640cc17047d2e365c68b2297372c9448dc8cf12363ff4650884100212e3659584550db62e345938b871a1e2b1459288470e261ddc3ee89eb1ab6228c97b82c71b46288a5c6c77713d639346738715241a32cc0b882c725ee15241bb8d0111c612f41a488e6938327ac5908123097517ce30e85f3138210d459649c18806011402a89c10b8622ca2f9c78907360de45ff821b01b636a40898205018e17cc6628358938301143c485e50bc6226c22a805513d6100c2148c2111622b6c11f9039057e112c19284891b0a07ac6a5491786a6245c5808b110c3a27042fd84c3164527064e08917162218741cd89eb0cde048c0ee824d17ca2cb456d8dbb1d0208fc59488d119fa4ff494c849093830154588861d122e2c044d18aad0f1227ac1ef83f3188a228c56d88a5164219bc347824d165a36ec740823f1652083c67e93fd05d21a8c6b08437115e28643ed9648922f0d4c48b8cc5162218741cd8aad122e17f406383591d32081459182d10f8a228459387cb0fba1f0c4358b28922f2c4430e89eb0cde048c1268be505be2cb456d8b290c7736ec740823e80ab015458845038c764c1a02ac45f0706140c5628389071e0e345778a93155a010c6d281dd1602245c59482950676452c9838b230baa18ec3be80551659245e2818ac5071e2a4c1c48aef00862c043c18b9b1645140e30e850316451b1681e83b6847f418421c823e8a071b142818adb08be245c1cb8aad13822ca4468833b19fa30c459680550ec21d94449870516490156556833b08be23442818adb070627ac37e89bf11262244580878f0f961fb402a8b248dfb1fec37e49c1955a27ac42887770fba356c346868f207a01542f88b2514664cd447e843313823dec08f8b00922f1b142818adb08be27ac5498917155a09343bf8b2d171a2ca43ee9061047e17c46dd8e8108712e3622a88d11719245e54986c508aa0d6c2818adb049e007c1cc83531602258c2618d712936041428c46c58a062b6c22f838313d62bbc1c9839507ca2ab454983530c3a2c8c31a8b2904a62c04261877d1ae2526c679868d164e28cc4d08ef3138d140e591845f0a060ec41c189eb0d8a2a4c1ca838f15de2b141f9842900562c9448b8b2911a2320248bc7130eca571c3ee8d5b108e228c34782c711c51b1622f85030d8a2b141c4891715de2c040ee83f30efa452c5948b9b8fba367c7bd46c58202117c281824f0db60e0c4f583530c3a1b1457786351652094c58084c30efa35c4a4d868d225628be1db8a2e8d8b117c281801f03ba0fcc0158b0122962c9426194e11651140e556839707260e345498aef17ca2b1222fcb2108be2ab41cb839315262bbc5918b110d8a2ca428180c1165a3bbc65d45039646117c5568b110706048c590862f0efe311428188a10e4a12f43f387e913d62b6c800837711ce0d4c519445f96460e0c22f87610efa1d945808b25122e2b144e8d3351a7e30ca48bc389071e2bbc00f8a9288bf2c84588862f024627ac48b90d511421f743f388a507060f7c1f6845f0a06018c26189970661245e0918aef11421f7459487e70fd22c84588862f25862c9c091838313d622941ef85030e4a130c580801f15260e3c56289a103422c94596954d292e3b2461d894902d21baa281c5fb0c06031cab585f488af1c4ca4b894884130cec6264041871227ac3bb87dd0082245c114834525a22f3c732820906ce103c25c850307da115c1db856110c50a5e2078470808321443bb87dd13d621c456d8b25052e21744e8907f1ab6158c02049d18712115467183451956447c2018457165a33cc593883706db27445cc429786da0a5a4e8cb9b001a0aa44a1ca8f11b1245e6ad804110ab1a34588404193d61ddc3ee88a307d60e246ad8171122e44c41db893d00822f3c4a1822f06ce115c207885d10aa218a4a1c7770fba38546e6858b052d245e3bb87dd1132356c451873302e242bc4e842978eee27ac438838906b611543ee8e3b07da0fac14b89430b3e11cc63188a11956245c44c873325ee) (ReplayFast.packedGroup 6 0xd6c283845500822c843d38c47186e036c56d9001207a2cac0208b2113d62c440918a5903d226b4a858d5b0936132213dcb11165a010459083531dde45047038d2d1aa60ac413d40af815e122a284cb2d1dde2702283c0410f3a2cac091830089031f6c81b445f80822c8431c863d1b150a4e149838a86ab010460f8b20860f1f7439642e9820a25220bbc177002d069e1838aef05d22b6c21f8041034e1a8c5908b11024634dc6a780db2dfa2a4a174c04116560ba4183c1a70d4610d45ff80db1a6e2c420d3c0411656069c56d8b21060e10d45cc933916222c9c8fe8b28860f010459582e995de048c604421d88be2caa0d3c0412d6a10fc5b29127108220b4008821d141a0e040d38c390902236210ed1272d6a2104008882d165210fc5cc8b270ff608f41218aad2c7e1e140d38bff15de34ac3e68b22816b1ccc656918d184901b60638a62808301b458880b515de2cac591863500822b120e4c1971ad50626529886281bf0d5449f406d96462ca45958055016a01b45628b1115de1b6c4f58307062a177c02b81c9165a44ac5088dbb1762237c174821d127e22cc4588b2505ea2c9c4ab81890a1e26845568d4b01bd072605a8b2900da2b1459581c915de232c191805315b6101601b923680a7014c46242e99762252206fcaad0efe2c045958307016a2ca402a8b110bbe015c57783150db627ac39d8255165a2e548958dbb043a0c6417480df031101b659580b515de2ca4036841107122c4436d89eb062a22c46318c21080a0fac7038e05043a0624220c2f52339101623288a308c6229490e85190fe901b61838b2d080a2c0403685af11962c440e489eb088236b459244418bbe137ca8587710eea2ecc31485070a1603ac25b8047091623ba036cb2d1656232c05a8aef071207240364405965a2cac46580b515de0e240e485d700db11041f28c09080a1194337806c89ff137c239c43923661422187c63f192909562eb88cb171d072605a8aef0d4607245968b2b164644ac5d88319162208764f585df0c3a0c546b041c9965602d410e8aef061e2b141c48a8f039213fc12a844186462b6a12ac40504a90c3e10e88cb0881087610e83078c3a2c4210ec30f165a2a3c59481c909fe08745928b2b08e62b6c9128b2b016a2bbc36d89eb164e1f3c1838c5b1d7a161482a4473816a361c577421d816a2bbc0e4821d061e2cb454782450d9a2ca435186db16462cac9b58adb0702036c11186110552226c593940f16d23402220ca8f09fe394a10ec0b515de2b1410e8b28861f2cac45580b515de2ca43518c5d1a3e22cc4578c1715b62c9c2398805164a13fc05a8aef16521b6c4f5830f0db2168ca7c96a50f8208f43b087cb155a1e6c27a8c9c861f2e741a7927684ab0d0c1f28deb1dd20f0c10d830e8447213c107cbf507b907263518403039202d4577820f1652088c2228ac5043b2c8c0208b2a841f088c201820f117a11142208ac515b60d0c10e8b010bae3e1408b8aad28de2c9210ec4ff0446083c45e8b2308822b6c2228ac5068602d4577838905fe0b8c20186a313d613d43be86271bd633d4682901901da03ac12a821d155a1e3c59289fd24c2137c47c822911d6162c7ef421d816a2bbc1c48adb1a0a03ac0768cf51bd61b6c4f5821d090a249c59583e508ce071c2324255a032223444987cb0b5e32ac242848911da112c26d860f0a16225c02382550e6513fe3fd80b515de1b6c4f58c07165a2a3c41a8843107e2ca45928b270ed62cac3e78c5b182110ae18681b10b560042046c77327061c6ca4b8dc317b635e40cd894a80f70aa4151807b002215148b3808c87171ebc3d987210aba163c535853a853710ac5094223951e083e94c8b2c839322cc596411385362b1205ac4ff165223445958055016a2cb46188ac502262ab41078b250ee6089411082230d462a3c41a8333039205cc14dca931d4239c47454223918e1ab43fd8c0d164d0886201842f184e2b6a107c4ff1652234405a8b2d105a3282089c0b5165a2e6c27f8b2911a202d459680f716022cac36d877116461c4c0898b2319f627ac5938037060233cc4b3920c822713fc59488d1016a31f459640b589fe2ca44688b2b016a2b1467e8113067608849fb889303921e3c113914b164a100c0ed8bdb11ee2c9a089cb2302262c9459580b5158a2c4430e891715262ab46b294d5162227ac1a99247022b572c6b04113965602d45628b110c3a245c5498aad00aa044c27f84550db627ac39d8b23022a0d4c9238dbb2b96381406f82e9241a358445f81051295037e4f5820f040e088c06f871717450456588861d122e2a4c55689eb098617cc3f685ff293643d40648991132622d41db8cad05921cd2089cb8d09fe2ca419d8a270e0a369c59240b589fe2ca446880b50ff622c45bc840315b60fcc1138b8d09fe2ca44688b2b016a1fec458840316f22b6c1f98227155a22bc3518113022a22840ea829b1a49089e19d8e48822702d43fd8b7915b60fcc59584ff165222c420188d104422ab408a811303aa2a4c1d4849084430e9c37e41139656015427f8b29016a1fec4588421115e1a8c5bc8e0711a2115436d81131602175c08a81d50e1a19bc452822716210456435897f10a9044e31f8045209a115408982c5064902d61ad84ff16522344595805508aa27ac66280b50392)))) (q (q (ReplayFast.packedGroup 6 0x9fc0bb93e503722b845a483e501022d2462493f8837300246e481b1151e29c41828c892d7a12c42aa408190a2209c0bb88cb04fe100c18189a70372175c04087610eca224c5a08adf15922bcc18883891dd10206428882702ee232c13f84030606269c0dc85d70012010413989db15ce2af456a8adf0bce0e243898467113a0d141a38373114243543e587e706ee222c242879309c22a949c7808086e70c0c4d3827315ce0024720427390a205dc13f84030606269c0dc80090082179c139866f06e61134ac0867b146d11362eb88cb0c821c4438381d9151e23dc9a54373801201042f3817704fe2bcca3c8abe84e709cc1a183730686302477c8b40869f1e4c0268641219506e60048041089a0d3cb7884590bce06e222cc8990e2627cc582862717b22ef20dcc36303722b5a1b1c62709be283a1a7c36302022b2455f8547190e2d8455e8ac10e26119426f8f1f069e36246fb818f06961adc22c810c889b002402083630202113456889d716c21454561444d801201041c48ad515e60f761a1898c86c74bfc2f394b306c62b244eb8abf0a8e2af45448ac10e265bc423284df069e3c7c6c4818f021237dc51986b7069624ec67c835086c752cc1b189f32c262b7c35b834317790d8e389889d0a260d0c1b18d8915ad0d3e65b81b88607209c46586cd118109fe4658c7c8447173c38384cd0955083e5ea8780828b051459b42018d4a2212073c0090082048c5b180e70ca617846f78c091639064e2c48d2282ef232c0c94071801210fc0bb822300e2083c100422382ee10fc004809704460c0c100ca0d073e0d3c52f4177887e0e040bb844d048a58fc0998201064620b489386a30012048c01a85f2840305dc21f8381047a0ec4004804128064214100912716ca1fec1ee88cf2dce2284a0786810cfe146413f8caf1c2a390a1eec20116ca002461b88d8840305dc21f8381048a1134004935f151e2dc461b85ae82ef10fc1c0821b001201041ee8201046a05da1eec3dd087e0dec1c0839d04910f7621f837b07020c0c1a783d480e358fc0388722835732c4ab7888e82ef05dc1ee8e7f03560c8c89387fb1bba4b943a28b4905ba2cc2038d63f055e01c460c462981b617d6351800900822d6c6be45f38012010458e8123212505de1ea817707b917063e1807b0f8116be4618943119100360068943173105d68f08c39217205d4154821904920e7c52f45ab886e26e22bdc39515410dfe1278851153e2bec1ca862b001201042f3837f166e37a46fa8d4f0cee19cc3388e011b421ba426a857b169232dc2e08993132e244447a804901a115ee416883086ff002402088ab06b6214454f86db119616ac0c98b49169e16bc2eb857b0be63e14419837e8af7232c223914c82ff01343c980090bae1904547870f0e0e14c40bf857b0d3d17ce2378ad08b5f179c315871b161a55ec3b88ca709fa038c3a445ab905a11ba2c2c6370bf617f406688fe8abb00240204545916a079229ad13f08d2308415c8c2e81c30d0c070836a8a4708441e94519954e277c57c8edf2012238a107c201041e148a287c91f06ed142e04a8093143d142629c85351399141e4019638899335b4238447f9f02243a1aac3b724090d4e90a83d2833f1b8c307858712b1015611681f3000e335a020c05515de010459083531526070c1ca863d033e27ac901835508262cac6168d5908c310e42308e091fd20dda1aac355033d118646d845fa4322622210c0b319990d4e0208b231656048c21088a4843b102c8df8c5c833f067c59141f18f0a09920cfcb1100822c8402a8aef033e2a4c0e183950c5e2cb44f58b2b02460c546ac8c091ab622946a388a106022b6c59486a3043a209c0319127132e2b1419881f109861df423a85f50bf5069e44b9116833f069c22f819e834f2c4402081a70e56048c6b841a780822c84588862f034e225c44c8123222108763f38b2a834f0d4c10e8041164201545778b110c5e117c0808b2d13d63bf444e81a7158a45f41a28461081a11fc1bc81c121d21a1ca4d86eb097a122c3f5447f8fd22caa230c62f1dfa119490e81c106f30f4c47f89131ad1069e1cf81a7164a0104590862f1dfa015457789eb17c6118423f840306f60de406d821b1a6e2d749c4447f88c6487489d837708721164175938888c306ec0e48464843b010410e445f96561086080804116422c44317805515de27ac92883eb07da22843f383d3122610842fd86f70c05108608080411642015457788a107d627ac1f687e707a6244c1bb862f097a108400180cf0f3d108645087e70cae446c0fc85fc860f3e0c198803308c20992158c89d0e7e184a13dc42f17310886179894a8227108461a4055965601545948b2300820c1a02ac4c902262c94595805505622b142838b2713d648ec41388cd15b6230c1a18403082e2f4c2c188f88227141c59381131652209426496d7119a25cc9888a6882271cec158845f158a1154020812304f601040918b11165601541588ac50a0e2c9c590847f043608845cc86a3022634cc0218b0088ff0ac422f8b2b16220104590879f018e0d4c2838b27106e3114644875709aa41d44d68a430d46036c02183a917323724321910908fe197a158c2b1034e1326596804116422cac22a89eb1622048c30e8eef09750ac6595845500822d6c2848b2b164a) (ReplayFast.packedGroup 6 0x161c2f384e5130a24740be80ee8aeb15d444e469f8ce2479a34cc71b10222fa21b1c77106c5014e0299223151d1a5e33d85e119d119ce07687aa8cdb10d47f941e78f1a079a335c24303cd19a642e856510c107660ec85f50e111496361852480071d1c27e8a8300060432193c2a9109d0c1644b830482b70d0c0ad425984b20c9a02dc05d00b508ae3ce822a8ccf0e6c6cb40bb913602ea332c68b1e7915563c785548cc7226453f46618d5e32ea27cc5e109f1170605585c080031f3c00041cb873e072a325c64b0d3d005e32580168033192c00c40418cd6010232fc66700811966a6b804082ab0554020414b829601022a6c54d008118f633080408c6b198c0204147828e01020a6c14d0081054e0a980408c4b1b2c020461b8d8e01022fac6990081173634b80408aa3154402045438a8601022a9c5530081152e2a580408b4721445af430591320c12011c02312d9078633d81e08b1315dc3db415b9136186a02dc05b02b515be83b952e8aab0e9c543407d989601f2079c09301e514ae33d874a82af1dec0ab45198cea3022287c64b18ad131e1f38c728963234443442a58f1a0a921d1c3a3191912be31b84c688b31e246a5430f872e0c3a13cc789212101e613c807884a70e7c1294387870e3efa0d0cca5034109463b78250889b009c47f4025804a23f2215c43124e110663c685cc87931e4420c43ad8f221bfa1bfc8cd191d03de46680f686f70e6cad34373905e39ba1aac0651b1d0d062b7887886130e9c3d142e58ce23782145c7932e4501ee155807a850f233c65041cf8012073a13fc42b24d509d606d8d7c848f01343208cbd047a01341234123809a1e4409141b9837201c2137c665008109b63348040848f1e4498681232cc61b220c9c66d008105fe3b884df2092413c40c881b1231048e11e862505160d0470b40e78f265c8c465817e810324045a94015850e0eb402540098f3a214441380810372005407381931156171c004812308aa01044288249048e2cdc5a48b1d028a0b940d24249804e35c44f3424796b6091c58989f1089a2c52123c247165e2cc43b28713114a35c444e83e507da0fac25e84c506ee2f8c48f89870a7a02ea123cc7f1e1e1a9c69488a50bf60fb41f584c50f0206ae1aa8d7483272d6c004804111564b945fb8193166e2d046fa8b49163a17cc55c8a3b14122f6433c90e91f6a0e4c270825683274b945ad8bf702461e740c981ab16622c5c3528c7e8327064c58a41aba5ca048c45283eb07da2fdc60488a10b8e1f9c3898377113a247c05d85330f8102ee3298659032a02ea0d2c0090082179c6fa837f2e210646389844c82fb3ed432a417789c205dc530413f86aa1baa073c82701ce00540ac81a520d6322400780ab02ea1e3c123912704361d841d88533010206e4004804116b605f45018b37168237d45868ab90bce0e4c329865b234617d479c867703223ed4287813e834b0054073800f104e02ac0ac8081001225c4642878d1d8e39dc27489a7095e4aac46486d10ada06ac54281a504de09b45d686450403034c5c0417d8102005441380e7015617040078159001205d43c7906b1912091c61c83df264d05d666f875481cf00540ac8533104e1f0c04081b908aa0024020817516b201d49558ec70246039c1008df482eb00540ac8c8520d6322200ac1b908aa020400487f102ea05f400a887704ea427c5ac8bc082fb05d447b815d0f9602040dc845500120104184817d1d3e09fc1248ae7168237d45a48a9f06fe179c3b2871325a2353c55c8bcf113a19cc1a58361a01601aa0bec009008202040dc87cb02ea23dc184824916b605745738b37168237d45a492d10bce1d943898bcf113a08141a58d73201652d4b8680db00d60e7c06b8ab9170205f41ac430984922b9c2f3830284ff2cdc124d2371c722b720bac08116b623dc0ae87cb03720024020827f02ea0c245018b37168237d45688b4925a2179c1c487130eca283c5e7889d09c207bc1a384851ae65c341b08cf706ed05d613f80810f96209c0048041224e1a8c1b983090372115404087cb104e449c6078dff049246b443e88770fe21fbc47b8b4116924b44abd84b502ea14ac026837e849310fc54285a707020dec0088249074a2e7471e837e86e72d6c72c427f904e002404087a904fe1d5426a87cb00820c2452a427f904e1e3c43b91ad1182292446181b10b462f1c1e441b984fe11640408af30372002437c8afb076201044ef8b5b067e0dca22cd23b03710dce71c8e0906e62292226ce390fce046213fc1b9010248ec57841b98102209c004804103722e2c139827f16622b1c59783dd15b909fe0dc808116b60024020827f13b62b9c56f86a51c7238245f583738fce219a13fc0090082179c13988271716002402083030d4a09fa181cb4915a251e45a0427f904e002402086750caa248c5f583bb113909ce4668081104e1bbc4b99311023906e6040800915e22bcc57d8ad50df237bc5768a330c5e17ec32785fd00ae446c25e83e703f105de27e881e8103209c04088cb11850206191808104fe232c0bb882727ca06e457a80090082020441388cb04fe05dc9f281b90bce2b84565834316762d244fb840307ca0e241398a8f0022061c0d183031146119c3f487e7113a0c1638b871910e50c0e5258c8b2a9109ce04088271196)) (q (ReplayFast.packedGroup 6 0x16dc84943bd901e1ae444e8a33116e107420f83bc949350ec58b8e8315fd1e863b28d068cb7011481c42c5946630844588715102e21ec44e844b08e20d2c24480bd097a118ca4d8eaf058a0dda1dfc41f083a1dfc38a85e11e3a0d241a583bf0cb6424c7fa83bd0f4214e433e806b0e65290e26190f4946f317c56c4a1ba24a22fa4c4c78f1991249e58f8ad316a22d2c38d87419a262ba21c8cb190e2a2c52164c1530c4a197a132c38915a50726404861d17b21dac18f8a1b039210e44938991146e01841f0898908d60b240e38265072204243a089ac946f0ddc5138a111bcd289e89e8c2482c3178435c8d4920ea36ec5d888b30b3e0582110c19b0441287e234920908c927064e087df11f5286e1f1846b02ce05ac8a049318872284c030898a83930724498846893771e444e846698cd226ea509c47108720edc0f284c51b9528462b4856b1a4507d60fa822c82c310dc0028160941f218c6e6831d0419282625e8a0a94030ddc47285e98d7217a24c5c991131527f62dc856b10c527ae389926109be2eda4d8c9b1104502be31985df203234d47c48a33015d02862ef80a093bf28ac00849dd91d2079442e49c58c4a00424e0c8fb11d21f844ddcc2510c1262e0f289898b7e23a4431497ba66a30cc0d6809e8a1b130c8f3850d293616e434949738d8637e24b8d49b0d2525b66b689070b55259e44c834525ee271a2d5c5ab103925462dd889c9287130c610859f0f06177c5d8949b0bfe0214238843903ca25347bd8cad211222647ff85ba92631aec0c58d3690bf19f442f49238422112a48fc4b70a723fe248ecac1159e2b346678ac29233537c06c8e6c922f2bcc59e8b43167e48a4564483b9f222b822b7cd390add19de20390728947070433b8d14800b0014251883a92230bcc50d4901965e1df458145058a0a140475748ff95e2318c56348fd8a9601043fac7f502a621aa47cc5e72401048e1d28122836710f40d948f58bce231e44e88c583de0092434caf715e22dac57a45378fae21a21dec34b077a2eec29c85371415230e5aa840b15c920c62318465036e20c2424c84915f92306587877d168522f6b488a5a910b1d945a14879982a2d445a18ad3138a2ba243bcb3915e234e46358ac690e72c1471f8b3a90d3082c39948558a9a1dba424cad313762a82421c159106e05d2420c0c30cbd08d657e8393157503e611a80f8907f22ac29688b30daf0cfc1c486d6906b066c7104833848603e2418c1bd11d10a5e20682968f5f154413744978f2a2cda23dc1db08f6589216ac5cd0e224c1c19c87f105aa125a29dc7b50f5e205429d428585060a143c9804a904f1b1c1ac47c78a961f1a40cc3f30ed2003c14d801102a60f5a3fac14d02763b340aa476d88ee1f0209dc5530f8104de3b6813b026e04f41db83d309723994244871d09b21d0a3f5cd5f115e1fac458414f801e02ac3e085510aa6152c14d801125de053a3edc80d10911da641c87688fab357c1db87b28f9b1f04b4d87b78a9601da3d9cdbb1c0e11c23d5c8af1a4e1b8a3d4c7310e721c6416380248f4f262c85642598586238412c8cfb0982254438c87a3a2461ce216cc5bd05b2218c4068d5b0d161a2447082c311451e7e361823e8f0b150c137478182ea28a4388826e8ef71c443bac5510edf186c13741f78d5219d40fb42818ff61f02097c12f05021c2a3b4c5510f811d2e8018d350bbe00b422580eb1226260cb218d688c47179c3118e7506323a048ee89f514e91d2614d83d68e5b055432f446f918a11bc419803a8e4700444bf8fe68e43473c47345e9863217a2388c5cd0bea01da2d4c52f0b52432a387c1d512fd1c16468862503aa25e237ec5cf0c361c32078c1db0e1502460c9865f0ae203c200ac33b002a024237cc28f22a10cc602283308def237c5ed45338d5212ea00cc53304dd005e00c801701a51bbe1ed95dd1d2d01e60498e9700f11b66238895b0e2a2eec66b80070946341c614876915051b2e43d88b08d931a1c42f46c784de25ec02041bb838206ec4d7469b806e2d0401b8ddd0aba2cdc58e86710aba00dc59b86a500e22b9c5a787d70faa280c2f38d71097a153a2d0c4e12005153e44e9093069222e226bc765169111162ae8c4701b635cc59b437381921132169c8cb1e2d06fe16981bf06e63014a0143738076210423787cb0aba500c01b8b4106e60dc62878b0c837f0b4c038855d037e00eca0180371682232c05c8b4f15ce280cb858b37161a1f5c3ea8a551e3e179c35284d706960d242428ff706ed06fe99a82d300e21574a0188cd105a232c46486a3006e2d045a78ae71572280cb858b370fae1f542f38069037e2d6c44e8ff7146604041a58379163906fe2f38b3714062bec3518e9f153e3fdc6a7837107a619c47638913037e2c321b8c6a317c10b4e455883705a60914222953d1fce0e041cf84d501b6519c54042d38f96056441b800905a6153c1b891ac8a9f20dc0ac80091f820dc646c82910d36311a169c7cb106e1f0c0ac80090aba22ac48d9361151e00340089127080616842a79691255a28043af80ad056e0b4c11e83710b8e0d6406380d3021e519c3638b1d16820d942ff8a330cfa1132363c5871a821ab63ee86a785ce2bca2c3c3e5113e2be46ad8af282fb5b0400640e98bce24c449a84390b6e184480580e881df) (q (ReplayFast.packedGroup 6 0x1fd43ba89de9053025c4148874931310a41ea43ef904a234419d878f187a224c1f788f68f57209400787c10f563e8c4c44c3190f639ec21c4c298fd2338a311c6a90c45046608c8e3897531a8c0c94b6f8aa2064a52fc43f284245fa52bc7650dda43e438990f712aa465420a84671752287a4aac7650e26525c3768457010a0fb44aa92a91149270e486895387d2254a486c1050eca1c4ca4b90f91292156c200489b99de3c541bb40e381c63052245c89b06963a04381843708e2397c4c789c30915110e2f38b371afe2a7a1d2c23d141a0e9452f417d8f22047c221817c90c321845b7885c90c30ff44db890711c22434411458f968221445a793a10a225a3468f8d9305de163c8e9819b14ad001660086a90bce00146d047eb8fd621825bfc7e3241d294635c916292d30b24490c76916fd1eae3d5888a85f70b244bf8fa082831f2c01b88250f861f040a0878d1f46581466441418f86050444682fb067922664128590829f1f2c0a780368f573e8c3e046919cea2d6c60a88ad14a223fa311ce390cea1f2c3d545cf8bce1ae473a8c1b1d020c642d545bb8f1e1f2c01b882525290016002862287ef189c2f38c25106a30521b3cd5b0fba228c0b88d5f0eee4bec33f8367076e08bc15c8c0486cf356c33f8d5f0fba1ddc16382c3241a2e2442e889711321c5c87e8c050896256c2dd8be70a7a1eec1b3836b115a3c4a1f7c5cf03b60fda117c3b711c624f41a1841b14ba4494655822e82d305a4433406182e21f7460888990e2a1c6487e8c051242251c4b4895d0d22018414c83ef08360f2c7944c27883643f450d47399ab61f74451817125f6050c728867f0e72238c1bb859f057210e239cc777058e0c6c39c886303e2140470d484f851e213a328c6510f6930966078c1990f639d22c8c5d70f1a1642608c1710e664bdc1638548981f189c2f38c151cea3a048bc82f70b5530362eb878d1115301623887db185641fa38fc5e10e3d2fd63ee8b3497d3177c6dd8a271e462e7a3a8cd5f114625cc6dd8b9f08720b0c4c88750920b2cdc5ab890514064f0c05042dd8aba002416e414f904a053a5f0cae700562b425efccb5155d2f4e4598dbb02050bce6838cff17b60bcc381493b8e0624ea5e3c55d0cf62f160048300977b19ec10747f5829a23dc3fa4bb79f9222ca5d6c8cb105a00243c686410bae045c449888b151e0b6c64d8706974f35b41824b9f9d0235825cdc7a91145124e13785530e590fde1fb849291032344412878d0bae38c44408141066601dc38881db099a1bf44e24b999dfe1ed25cad12b171f2ec45c6cdbb127d2e060a9870514174314388481586761e3c6514811853600441dfc1d509210c9635c83bf116503861a18225230a2e7c9c180e1102222ec192848b040e097a3cace9f00862d8a359c6b30a73205445740b18d5222bc40a8319180219c42f0879517be424c3298ec91ef202c429c8a0a96472c8c5644b619926064a5aec5e118d92cb60ea84330929124e14d849290e721cc59741318752075c06b81308e6b12a439a885c803b00745614b2b9b762ca6057858c917b22f4593d34313d922f616885a5117a0d5a592c3b51b252a0e5638add068627bc54149338a4e24ca591d3b11aed2c862f086711d4d1be66c987ff08061be45e24b118cde197a580cb3b100a56d2577cacf153a067459a40e381c6252a56dcac722c62a52535ca6b16352b162a98192955b1ebc32f815300212a4e56f8ad9195a2b5a543d50521852a0e5978b35158e182456e4a818b761cc253fcacf17f2539253acb1b0c662c2a537c2f308b129ae58c8c7b1b2503be6fe80ee92e31ae458d8e75182a41d469b82f70b2a065c2d543a1874208f49a88f9b08560a749a18a850f5d25464ae889906963dcc24584bd12e235c200ccd1f2d1a1a8c00c4609a1fa35dc5bc8f290fb603ac304895094d335dc80286a320d609ba372d085167e3abc5a640cb8d56032c372471f89e61c7c44e4a318ce216d42fd86a51b42366c8058151174d1cd6483890e8dd327c444e403b8d9a2a3c01d932889732c545558e151635007658b8aab27ce00747c741c996323c7458a40ef8e361ba2043c5e1146616d42fd84bd0bfa2f5433c91e71476021c38988e7113a0d2c24584b909462772043c6a51b42021c89b854101dd06363898777031a372c39a87e1144e00940e490c0831b12f42268485063a0f840c6898a91f71ca422544a1a2fa11321e2c7770bc237f425488fb11d2218c05a890f13d624c205ac389081a241c44c80b4827b0d0c33b8a31078a04f42504a0f932216fc5074a638ce2211635485e11d9221140a885fb0ca60c64850849d14dd2986296947483771acc35a81ba8d07226c8cc821082a31a0c0a84a59962631945614a158fae336c3994a1380ce0ff49ad46e9913a198c8be8f79178514de38a85368933480c44e8c3b016e1ba40e1810c82070c6431785df1d023e2c801889d1dfa11c44a5834b069202bc08684991876040c374491f98761ba2425c84b142906ee04281bb12aa287a488c4150826284a45cc5d10dd522de7768f752979208641a882105ee24420afcd1d182a02dc0af46998d321c6c2f084df123e28649d786bb06a117fe0cc84728a134f1c3b28ceb0bc21c5440787350bfe17ec0b7871500d61424b0c480f897a113424488b90cfa) (ReplayFast.packedGroup 6 0x386077811515ce03845a48ca515a20d0c61a40e181de2d2408a8ae701c22c3459b8e3f0ab9110e0ce8ad086ff1e9458e40e1969218a454f845500122d3c50188510aba2d043b28443157214dc1bf8ad126ce17bc2f680e08887313c2ae81a108862b42314c04306ff311c314837e8e0f187428a451995da146458946998a2a2a42077c115001203bc01b85098aba105e20b91ff15b111be9c18508882f2284202d23706590d8e01d88cb08dd0a1e01b88a10cea2bc42028adc81df03bc972811521ae03dc30240ef822a00246ee80370aba03bc5708b171a0617846528b6d159503be08a8009006e1c1c1438ca51bba15743b88bf706c6179ca33889d01de0d0c5448ac31546359466440ef957a2b8c0778ad886c7045465280090aba105c2f389fb113a0d8c1a1834b0d310d8e55e836315ad0a1e08a850306760e9c65280091bba15743b88bcf040a0a1410d87450ff60a1a3b8cadf15922f3458a450386760e9c0ee82950a060822383c1150c0b00242c0c03718f615722b5cadf0a9343dc47144f7ab761c32205c4a9144d0a9e153840a899f025430d80a504d912064588b790ab6120456644cd91a20e6c03981db0bea3c6c37e934289572c4ca4a8cd08917131c365447d8ee22c1c3c48ab28817275c0a18ace85e7036432f4177900a490a08ac2f3022a102c5a58a0715d22d0c57e87130eca0f9460492f726d648dc67990f70b8e2c7c519861d0d1e2f8c6148377136605dc473440b822a11f459d8af315be27cca4e8bf31812102c91b8bdb243a15ac4cf447d822a122c4fb8ae115ea545410ec3e5181211f4205821d020a48dc60a87e70a91122e08a87130eca2fdc87b954d0916316c22b8f4d08162bb2245cad527c62b6418a8bb10c3a3582205c40b08cd045608a82f396822d243898b5715ce280c58e946b22d2059644e8a330eca1c4ca4b834b1d023dcc2d982f31412122a08ac165022a2cec5a18adf13e62b245918343083651bc5f98ab1167e0cec4689525152e010cb108b15260e30dc6bb85cd0baa56b208ac165022a2d2c5748ad30e26582208ac165022a27dc5708acb162e25cc1a1841b198e182438a8a1a822b0594389876517ee43dcaa69497022a316c4a483e91e9a229464a8ac2822b2af453d93e315b225cc08a4135a78204d20b2c4550736059459d8b4315be27cc58a8661186e18742ef8b2f1f5a3d342d98c5b173e08fc15b83e709022cfc38888a3167a33f43e584ab1e3601dc9a1861b099912ae46887110a961f042c0886b0682133c31281d51e5d05961cd8455021e05944fb8b4b162e3814330861d0bbe2cc460d81051e9a316c2ad8b9f047e305445988b105c6205c5a386a3168a234467e82d50e0e1c349fe84cd03aa12ac0084165821e1c4c3b28bf721ee05942e38b1f14662274ae38f4d0c3a0d2c1bb844d17c60de44c38721144a33244e541658eca1c4c87b8bf7021e13dcaa681650e0252449f48f4d173d05963b2871321ee553453e8c8d21f2270c6578037073633144688cfd06760ce416a81651e9a316c22b416593861d9487c871321ee29f465787d30f96525caa68aab18b62524238815d07d2251c03b88a50a9605942c087c1096a1fec62188af205e181424594fa991b2d6c58985dd1919336e201934311661a8c3d74cd791a200dc1d3833b094e0b547568cba999b464c393919094f72b64ad1863700862a2a23ec3e51812119c346810518ba365423e8a7b08c5332631b85e10cf6464451980c90b09331667e88d107362cb465dc7cb006e21ac4484caf8eca1c4c87b88a111464b441f48a23097a0ddc2f8872092b30cac56e951715aa4adc46d8958994f55346b2889a994722145a54ca1820a29f45578f2b158d32560b28e128a6719d42994c93820a29f2643c315176f167c5cf4a6f8c6618dc019466996aa281c569887115d10dae2cf836a89f709e485e866887eb0fd427d49e18c3610062e58dae861f107c20042798c56321c022827913c222940b5816f061d09e660b804504f22edc1db87db08e222c48ec8a6e976f1b0c5db4c8f953a29445674c8dab962e7a643c7e50636228c1638d84990b46548d742798fc616e4450856704f11b7e36f81e098ff050c56c4907920e450a63dce3918f531f63308ac298f747fc5894673a26a11c482283b686d74bec5bf89ae814f0894053889d100e19cc1b544f389e60d7a639cc5f18db0a8c38847eb8ed620146af87ea98bf0b243ba801098b71b0c7a44c5998a235cc7848d148fd70edc47087ea98af2b7c7728adc82ff189c0bf4c4996b64f0c5a4817f161931165ad950515ae05fe292817e94fb400448184568d9b19d4589469995862b0434c8aa2882f077446685d70c820b7cae08a7d00ca1b3454784171b0127ee5a289fb159a2c240a48ab4986b15742f38009186920ee41d8adc987b37cc60a4c3b8cf635c261cc6330a2930de33d8e05182a3eb426388a4986b2f745a74aa995c223e456b4a19a91230523ecc23b2cb106ce51580110c4a074c07a81b2869f175c1a7408d9556023458c47718ee61dc4554450b91a21bf49a1849481231f6490783768037054c285801b01211cf633a86a903ee316425d4499a47e054605493c328d629946329003143222bc0a8873d09311d263fa81930aa21d22110cbdb1af2088467f49df802213b414e48758592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49602f8337077e022444c812505fb00dc087840528f904961df805f024a519c19b808911320a4a092c05f01120efc19b88990126175c3c6864105fa0a4c0418125263a092a149c03705250bf635b947c8527228c6f888a10526182a092c05f0106028c092870903a625fc44783111dd2092a092c6a30c4a186c4bf8011111e0bf418887591dd213540924337877e022402f878d066e1f2c38786e90e37175c32083ab009a5bdc298857d0fed1c3e19b87cb077e024c296808910a2017c39d879d039e23dc14f88a31c22151c28982f51c0e22fa19bc3bf0112017c19b803702521ba64518df128fa1644196867b1e0d16461df946701260a4c42441298bae1e3432083ab009a041c937841909d216440698128866f02242eb805f0f1a34ec19b88250f862d6484f459192fe4c540084093877e017c044809328ce164401b947d11461adc6f882930dab4fcc5744293914605c463786d5246e0f9c5768c5b0bbe358418c881705251b5656a8ad9172a2b7a2c8c1e7104a1aac35b88a10f96164235bc32d0cf628dc58f46ab8f1a427c121826b1eb213a401e81e70c4a196444c865f018a060447b409380be0efc04485d70f1a19041cf826b0cd6024c0e991a901ea37ec095870901a619bc2748f590601079e11e839d03cd0efe044805f12360efa314c6b711762e821dfc05f01120efc0218629286a115401b8301114619bc0b883df0cee013c35583e70d3a061c382867b0cfe2c641bb8c19163d1a763c6897f201e38c48678333067201dc008857d0d391aae56c8ae3154a2b7c70287c50d37082c4714677937e1c3c8a5462991a220944408c0d0f9623dc45081db0cde19ec4bc8b1f15b243fc56143bf8112017c468839b022a1e3401b88a307be09ac21983be81131814044452b806e31ea19ec82d17150cbe542832e8113017c3c68089067a13c619587cb14c214b446b805f09e22094295888d039e0c447078ee7067d14ae53088d700be18a42958afc8c53017c707833f0a57050491b433d8112235c02f832b0f9613c43c68825134249b44468e9b0679022602f878d08aa04e4021879501120eee1dd80ca831b063456943bb87762ce45a18ad3163e21b42e391de877754940c6cc7d158d04e608a82a50c8a1e3418080370cde31ec37f804f08320dec53c8840822b1e341cd866b1eb202e413584e9007a0dea070ca95196a2a42065caa1152a31d4544408995d22a2ca828abd115e34b470587fb09aa04e451c405f81c2017c5a48b5301122c3458e89eb1681022602f83bb153e18ac08a855d01c22d4c5a48ae71406022436d84f501962bec0c68b1c89e7138438183511f6d032e54f862b0aba179c5a4844315a203940654443969236cc5c384428777038402f8b5316921dac57381150aba179c1dd8b0d1b12036c2ae85e716920c0c620839f18cd0eee02f80e1022a02245a48ae707762bec5a98a030db6157427a8b1d22d206365a08bd90bce1c4c33c8a33198e0d2c0c6805d07c6526c33b880e87772d4c501855d09e607e458683bb15a1033e2128063122a263c29580ce896f29d42f6435f963619eca9442b198de2c6ca48851481970d0c158407d8cf61f94450405f81c204542ae805f17e219ec1968ad9162a4dac58d405f81c22d7c04481150aba22ac22a805f00fa11540708b5f011204542ae88ab03f214640658bf72876171c2a0867b1ab617ec5648b05096e0d7c59d454195860d0c3744519967e2c6c5858a750de107e60ee83a9119e10d43338b8480fb11540708b5f011204542ae88ab09e6017e029805f16fe032c5fb903d0b8e01f459d8a9919922c5a03ed03d03f219ec6ad8a9715921dc403e80e50e7d07e6a338b1503f22a4202fc0e1022a157459f8b4715ca2c6c02f8ace89e7010c00f824c892f0e7407c41f98fba356c42d92970d02299c1bb40cb81c22d7c08a855d16fe2fdc5708adf24ae1c4c6ad88a30d0215aa029c8cf073610d40298667284a123a044c0e1022a157406581f914062b9c5a98b37153e313c0448afb1bd22c742f0867114761b242da86eb1c4624aa222c6710a82125a221c21b0daa22a2044cb370aba022422143bb868613ca044c55d0112311a0fcc0cb01c204542ae816798ae2d7c5fb8e9f1a4231ec01b879d00b219d48008beb12d60b2c2f091910bf615a41bb83d3130e14ac38f834903f20eec24e930a8197146406580e116a60454043cb4115f62d243b58b3715ce157458e85e10c5e19c4181835b010d032e28c8b4901c22d4c3b58b3715ce040408a855d08aa2c743178671092e16d42228ad100860d0c58680cb1d561bac48381670a4d17be37586ab12e917b64ff85151635146607081150aba03bc1488c7b1a4206944398e3f17e90a462ae80431d3231ec3e580371bfe33841d18cd3052111be33d8d9c80b3016459a41a5960a2c2c7288b0281df002c5f8867b0a3103860778b4901c22ae408a8ae716821dcc0048b4f1406157458e916906fe0d241a5846e81c303840778b49022a00245a7871b15ce15741b190fb15a1051646585d70f261904083804d1f0a14c42568a8f291d03860a280e101de2bec08a915316822ae459b8b4900121574a2c869b0bce1a946b984a325a23304aca900b2e1a02dc035414581de051407081a5022905160778b49022a15740a28479966e1e4c02684791639) (ReplayFast.packedGroup 6 0x18220ffc293159d05760298c6f28762ba45728ad715b2495c55e8adf15262a944b981e92b961de4182414b8aba03c422a805f0112052c0ae866f0b9a17d44b581ff06110576127855d01e2115402f808900a63c2c637879d0e76043c0ae8b5516862c7c5878ad31ab61f7481e8f4d0d1a259c430415d94d2316c5618c81159d052e776800b031a31d4541414781b20c22078c0f100a60cdc0a387cb1146214402f83bb0db650ec63788f70296151c2fa855d021e29a49dd414b82ba043c1ef82cd07ca0f9c5758af315da2a9c26187ed1db23dec03180c7040a265c1ac90f5073e2a320a3c05f066e014c41287c10f8641ac1e1805f104a04ec02987c120d6152c3e1876901e20cdc1dd8d110e46043c0a3803d0c4a197c062866f018e034ca308c0919e22bac23a8aec828f04ec0a3807729b60a8432c8010828f04ec0a3937902950eee2ae88d702820caa19bc0f100be20942ae805313421e3c0e784f11c1e1a8c3c040ff904a1e3c3c040f18aba1e74029805f066e014422487cb0fde23dc3f8930702f603fc0ae805328760b3463788a3114219bc0788ae916862c7c5878abb15422b4c1f387ed195a011487285c3060903c6029864708aa21441dd86a30a262344078451380be1cec0c68293150d03fe1d481d701ae049c43f8219035a03fa0bdc7ef260e1fc447b87cb00a215741cd84cd0c86269445081310cde20cc10c8cdb02f621fa224c05300be0cdc41287c10f86022483583c390de1d7a1ddc0532186017c39d8dcf116622bc18c8ac115462a2420f8fd70b550cde029805f104a0e9c4d0878f0676073c368930705a61f2c3f888a1066e012c9bd8b5902ea2f0219bc66f00a60cec22a855d00be05cc0c68a692a2d0b4e412876c85270d0c613408987360a4c3b48b2680a70b4c2ae805301120cdc6378bf10cf60cb45618ad910e22c6a1dac7cb24ae227c3ee87c3293e2b3c147834307850cde02f805305a615740df841685a702240298c6f076a0cdc5d287dd05a50cde044805318de0ed419588a3066e1b6c2a38449068648dc57c8af30c122bf21dac08900a6017c0929085076a09dc16986d500a60cdc45088a302e20cac36d84f5077648dc1f38aa717d22bb21ddc05315aa2b649f18b69176d0b4e04482d315c90ed6044805f024a014c92b858718de0b4c3ee86ad293a2d0a169c08900a62d5459f821d95f2230c10e4125873a26ea06ec7dd279d024e01b891b18f5014e02f80890126014c021855d1236315c5779435207a2dfc06e88a11c721a045638adb152a0edc1a1862881bb01643ee8a4d152d014e2ae81bf00a631ea049c0dd01261f2c044812500862284a1a867b02ad049602f8089012603743e583ad210a228433d827702ad037604980890fe6024c3e5808908aa0494021946711462284a1a817107761b6c22483e70a262d0c5aa85c7163e2a8456980dd09521a340728343076e35b48558470824b0224049966b00be1f2c1cd83ad114219bc45183df022e20cc1ab835923ca1b1c05f855106f5045e1cd88bd164e0d642a886c680c3357c03040938112045c0499435024a055c33d830082af2c7c1698ad8824b024c08b8455024a519c044943500de0eec36d84490a262d4458f8ad30e2a1d02092c05f0112024c08b9467286a13d401b8301281e05c41d69085021e0f9c09286db0b220e2c5a18abb16a2171c58f815706963c721c5c3e702e2182c3ff8d1f1b260ed41c5460b96322fa455a4591967e2c6c9f48b4d0dca3c741b4ca3306961132065c301281e002c9d693cf04822c948b74093822e022422a805f0e761e7404980cb28ce50d420286db077e519c04494350892050c1b444c99a622b62202ceed0a662b740a18b3486d3281c5748b4316aa2a8456985e71ab62dfc31580e50686458c309868121560da481e86e68197045ca338089286a024c22a84f5080a421406586db0892144c5a18b550b8e2c7c5508ad30fba015c81e84a9095e289c1a183b7120e1322289cc5b0a26305c11f8ac32a4a2a42289ca9d2a4a2b3a065c0890195101604481170126115420283ba8893022427a8ae915ca2b6492b8abd15be4f8c70295cb0eee1d42202c05f28ce047c31284050cde17d42e6896b1a5e0c22202c65f04de03640a3854b06110eeea3383bb0015032e7768a7f286a101445088a302e2032c56e8a8b2a0a2af456f92111d16225c2b540cba86a032c81e906118b654943398ac6880b495c3ee8b228127017c08b9435052602243ce805f0e76024c1dfc97116a90bf67768c7b0a660162149c39b0ed24d0c1bd8d632a7a29e41218011007a06bc56241178112017c02183a9164e045c01b829311420b8633d82db821e279c58f82d382862c6a149c04300be0ea45938089003e421401b940f114219bc087827707ce2784092ceed279e09048308e791919045e02f8101011231bc3b482b10127024c450867b18fe2c7a049d2570fba050c5a1408980be1e3404485d7077e024c004882d1196095408b8c0d11260f245d68a8f05a60b6c22481a3193625e2049c3bf024a1f2c14988a31142024c6f882fd0b21024e1df81250f96017c14980931146151c296878d05c2144a149c1250f960efc30580890bae0efc04981250c8210143e58337052510163e584050c171adc450440591ee1f2c0ec86a31c1e1b5219bc8530105)) (q (ReplayFast.packedGroup 6 0xa413e8b5316822d5c57390612dd2280c02f873b06b6049455c8b1d05262beca448c5d063e3cd46108469227e063c042844b08e210e44a088f1017a079411884c51b9a29bc2b1921a85272d4c5a08b570b1e4184b7484f50e7651ac60b8c5b146610dc23889850526036c5ff837b080620e42a888b314521dec9e14293a8d645a458e8a0314ca26b44a884a5198d09f602f802915ce2d5c5a08b1d10a21cec13e8ad10686443c149427d80522b9c13e8afb16ae52245a08325161a1df458e863310a2280ca358bb11f12031c162802916ae2bec5d88ae71b2a2c34a44805f0e761e744bd88bf15720c4c7c0903908c6081402283df153e0e7c1ac4325864a00a45ab827d14310c960148b5704fa52245a0885115ce017c39d8b1d065e45a4a35832515f62ec45a08a0303ce1aac8ea82c5969e5c2c7b982c4865f00a413e82d595f62d5c57393c318b909f60148b4110a22d5c573805f0e762c74197827d0bc20b54192cad106863c7414942d596822c34319885114061cec9a68ab9064a173a13ecb41163a2c34319877d09ce21445ab873b090209f456882930e2a529213ec8d1073611bc16a866f0b9a09f43019307245d120658e8405961a0eee59b8b4116ae280c9e18b2b183d0cbe0148b4116ae2b9c02f832f07760f46a548c1487772c745018115075a2d3c1928ab8865f2c745a08b5714060cbc36d8881169e5c2c8b4946b198e0d0c1a48dbb15a2316c1d691d512a216347ad8470865f2c745a0832f07172414568432f966e11545a0885116ae280c1ad81152e164f0c5e942e18bc218bc35486712416211213fd3c3116507fe1bb855b0d9506962ef8b9e81e70b6c5ea840480df233c03740f1991e2d52049c4031166171c1e84053914a1c9c3014029805203c40298356805300a42ae80f10126017a037c39b086a36cc0798e60805303c4029835701e200dc01488a105c200a407880531e165a7c06586db281e11540d283e7006e09dc450866f02e2017c39d943b06ce1e6c2c8838b04fe29ac0378ccf03fd09fe1dd832f268609fcb41826e865f0e6c5ff953d14f2197c312832e87770e6c59396830edd0d9e12783b516f222c41b3840326690ed678580371eee5a24b4c87ed07750d9e48e806e805303c4029802906af00dc4518df106ae0f945758af324fa2bb21abcadf0e2a2a4a153caeb0efa2bca117cb43161e00bc3be8eb88053115442880f1006e014c02f873b045e0b3401a8277034a228c1f483e7077e00a433d867f061e2bfc61283768053014c078822f059a0efc22a81a5006e228c1f383e907be09dc02f80350cde0144428873b076a11bc1538c5b08ea0d9c0148dbb06ad11d646883a902e6077419983390dfa124400881ad0c4a049c9fe80d72b4911be1cd8cfd27fa189430d86ce877f00bc75c43b5806e228c1f383e904ee375c9d6957f23ee1c546568c1125ee1acc481848b06ed08be078803700a6017c1d3878f067608bc63d83b5102a023c258804a876b234402f878f074e014c71e83be845f017c3c783a701e200dc02988a307be1bfc180822f0cde0f0c46882090e0a089c02583b487874eb43be957e845f017c3c783a7049e1154078803700a61cec0d288a307be0fa41f3822f11a20efe104914b044e012c0ea83b5a8ba325a117c037114609dc45091f70cba375c9d6957f1d5e1304117436781e200dc450805f0e760a9c67283e702e21c5460892f712061acc1abc37710f61202153c2931599069601b82770602228c0b88ae315be1c5497b856a81e3014c02f80f1034a0d9c5f8867b054e0d5c13983f106590d5e41b8bf1167e3f740df83b4854f0d9c0d282a706ae2ba2153c053034a0d9c078805f1e162fc433d879d0e760f0c2248143054e0efc55242a780be0d9c029873b0f3a03c40d283c3049e25ec15343c3981e2c2a1b3c0f10f3a014c02f873b10a200241e14273ab462b5c56c86f115bd0696078805f00a609cc0d2879b06ce343c42187cb18f50d9e029827300be03c43ce873b06ce1322224cbef04ed0efe4ed873915bd0696029827300be03c43ce873b049e50ec2f3815d06ce343c0d2814b18f625ac8f3805914622cfa1b3cc6f28760efc0a189bc854f0a9c02f873b13b62b7c1b38abc84e7017c139885101e21e74029873b078750ec2e789bc87432bfc6078b1e866f2c7c10ecb0f005e11ba0a5c67b0d9903c6078855d00a6052c19b943b18de08745748ad515ca2b6456f93e32256321a10ec21d06af2bf45aa936b168508760298f0b18de50ec5f8821d1fba228c91b903d20c205c45798aed0be22e7a10ec587043a2cfca4e86a6843b1f7410e433781e21574029814b0f3a017c39d824f12f631bc0ae81ff0cd22bf20aed2570785052e2ae80f100a63c2c3ce805f0e76052c3e58277114622841ef81710cde0e843cd943b06ae05740ff83e716aa2d0c58f802f15a607a419b4357873619ac1ab83590d8e1ee40ba43a18aba03c40298f0b02961f2c450866f114605c413b879d00be1cec12783a1078607fc5aa8b43163e00bc0f487a88787228445181711e162b9456b8ad915be07a41ddc4c30f510e8699a84330741052e2ae80f100a63c2c3ce805f0e760224a1d8c6f029605740ff8b5516862c7c0178ad3207a07a43ee8f4d066f1cc41a18ba683ff316c0ff8c17047e2c5456182a18686) (ReplayFast.packedGroup 6 0x1a8c3128453269623dc459892680cb0cec0378cc500ca222419d8cc511a2228c1ef929d044d0196037833b198a04d45a58b430e261d9458f806519522c3a032c029070601bc14c833b099a23443c981e3024e173403283550612452c9a180d90de62d82093c06f026a0cec014838311a22cb44df886b16a2078c6628299024e15cc5a58b4300520e0c6608cf3040a0f7c413413580520e0c19d8cc519fa234409a88a1114619bc1ef93fd0542089a09ac8d1137e078c3fd81351b620d5209ac29911a238f411393430c3604d2114c8a307be08a2093c4cd28e2049c150c61b26850a6619d81dd0412142c2e6930684ab2aec1cb8aa08453224c4f4848e838b2fdc4f88c1083232b0c1c78a90826b13343c2812785e60c22076cbf7114247fc3408ad9162a243458b406f90a201bc076802916ea3b74021847d026a56340938bf7071a328456440ed80de214412780ed0086435c0938b0f17ee2d2c5748b3915a62d0c26f900106861c4c3a3889d21ee33ec1148b82824f2d6c02190d70202049c5988b2f158e15e45818baf0dda381c2cb84fe81db00a4076817995160e3c55e4127826a02a45ad84550052040402190d717ee049c80085b3120610e4293896108be0e6429f834308360afa093c0292a0a311456b88b306ba3832037c455024e05e4037411983ee14cc1cb89d280df2d6c9728bf700de1a9433a8e390a661b8c5a58b430aca1c4c08c406f965e2b744a9806e82f3049c0bc8b4b140e2ce40c88b4282f30d6c093833b049e2d6c22a817916622cbc56e89ef0e261d942f386b9113a22cc7d68a330696107c20e893a82f3188c299876117ed049e0e2812716722ba45a58abb20022d0c3898d650b8e2c7c9dc83691139049e0e2845500524b945fb817900fe266c09383971566324c5584179838a4b945ad8bf702f217745898b31165e2b747408f4d03fb041422b4179838a2d6c9728bf708aa00a41c1899b053205e42a587ef1d3221ac3e0417982f2154c2a8934307460dec7f2959a82f34c1c22a81790d8e336c13783591ac62ccc0fe41c5838a2cc45978b3915ba27bc3b2810518b6115c7a68b12838b0d6c01481c516962d0c57487130eca400487b82551542171c6eb8b1f277228cc1b9914084ab281c12784550202007c1cc8b0f12c633ec1db41c596b611540148383038a266c14c825500ea1fbc2a582c484ab09542a9855105410b1607c92b4854310ac07c8d5506f50a6601b805f196a02a458b425598de115412a81798cde1a840bc8ba90975095666d804114f22ffa0e2c24f06b62d6c22a80290202007c1cc90d712c2258c4b2892f17ee266c4819001038a30b422f8439076e16cc0828b3a83e72abc1c68ac681db2764076813d958e0e3c54a40eda002240c093838f1596275c0768ac8824f240c8008a99139e2a5c076c0a905d103ae5fb8b4b1686375c569802f163e1c4c87b917d0c06571c1a940af832609bc0bc8eca80ff2abc1cb8a9480df2cc44868b3880bf00dc8008301114621b434282410d120f9c48189e703fd01760ee8b1d024e031c27c402980ba15740148ae71406017c39d8b4100de2b441a1807f16a65ba40578b0d0bce189c78f8a332e161c5c0768afb10ca5234682821b027a03ac64483e3116a122426a81e5226216dc72c40edadd215745868f1f2e16189c2f38b5308aa343c59b8a551d5606743528ffb2042136c4838932815f00a45a0807f16a65ba4573805f00ba01bc56883430aba22ac501873b0bce2274b858715015e07cc55c825515f652346828f35063e03b407583e30a8a1cd212acad10aba010c6878a9f033a2cda0f9c8370f22332c5eb84d5080639746e240af805245a203fc02915ce017c02e806f15a20d0c004970b0ae901be5a0855d1156280c39d835b037e02bc586877d0bce189c0f98b53095209540378afb04fa2ae4b738f35063e3ebc79283e307c211a42dc842500c60ff449689b9128201fc4118505046101fe03f82f508b2071a13ec55d0bce08f499a8c33088e036c98c8c7680df476c0374255968202bc586877d037e189c2ae85e703e62d4c254835b11561cec2018835266a2ae40378afb2dce101c18f8faf121e112c282906e83e72d040578b0d037e0024b858cad163902be0df835b168215744558a030e7613d41e48ab923aa179c51980af16a601bc57d96e7063e37342c581f308c611a489f83e122d209545138b1c84ab179c3528da10dc219549ba865283e7162c18f8409080e021421b844b121e25044cb88f10e2a339c118889d0ac200cc1d98f310b7d01be2ae8c4700de02f606d8fd0815f15742f383c923aa2ae40df8b4100122d3cb85833d1d5e22743998afb04aa0d2c59b94590d4a128cb86836080bb00a413e8b5316ae2b9c83080af15a252a41a18f5714ba3ca487e8c21084e0214492894d182a0d0c1e581f305320af402e9616815f00a45ab8ae704fa2d4c05e8b0d20c20a8497d830f08e22d0450186b9015e2c72150c05f005209f45a980bd161a1e0c5ab8b4115ce280c2c7879d163a139c319829315f652244a142938c660e6c04487cb2cd63dec76c921b040a031c3378359260e152c66d862d008102f60148b57017a0f4405e802916ae28648b490251829063e5a08b53169e5c2c28894231b2502f6014827d16a62d045ab8ae7140602f41508ad0817b))) (q (q (ReplayFast.packedGroup 6 0xf600180290706017c9a6805d1066013ca0082bf007a31bc04a806504e60e5c0828cc9155502569a6846f02620cd201ec1150d3a0254219837b1e3600f426584e90b89017600180290706017c08082a5026a019458e82a509ce2c340148383168204d4593882f012e4d34028943b19fa0174691866f27fa2a14a7c8d1106ea566c78d8ec5068201a4b858cac8233357402e40a5965222ca032d43b00061cec428827318de254c28a8aff162a0e841fb81050121017e0018029269a017c5ab8255054a269202fc003269a00a402f8ae7163a5004152840480bf000c9a68b5b08aa00a4032807f057e04e44cd811918de40049088105076e0294610805f026305ec04440a5880616345ff85831efa29e40618b1080cb000c5ad845510a200a41c18101054a31bc174806511661a8c9a682a500a2190c0988b27105e3a641789691014a29dc057833485e31a8c0988e99164e0bc4096959b24aa15340c942f18d46034c9f684ed0a9a4cb43508a7680cb00a41c18b270806358c5ff824300ca566a174c51505bf14cc589406589da160c2a684b32c9a134c0448559021e131cb2e400380520194001819500520b5416f8389157a2b2c4eb8ac92b9e2b0c0b2c71302c90b7e56a8af515e62afc3898343284d0b56051838901050a0641f819484cb2bec1c48ad0832b099457e400380ca00a400182350306548c014828118de0652140cab307262bd20cac0291f5a06541c98bb1247e2a945558ab108e248dcae58c28832b3eb456a8af315da04142d98c5b21f2572c4d741838c3a020c037c3931555000e037835b00ca00a4127818316922d5c57d8395153e094c58e8b0d2af62d0486b8fad0a4a26b438980028307019401481950306088c140876504e90a06637946700520a041ca8ad515e62bb40828c5b05a90a06637946715162a3454b8a91020a0a0216ad5cb08ad0656127806f00ca2144080825321ae0654a1d8c6f15c22d2c59d8b07162e2bd4a8a83e51b2a04143f685df1b76572c5d88f4714660de417891a4832b50ec36d819516862c3c2e38b1f09be542c3898cb717c613f42ff4195a87631bc0ca923f05aa2c545828dbb05bd0b5691f943b0e26525c16a82df8db62ec427f42d5a25631bca1d8aff0503572c5d88456832b2bac56a8af315da1c4c5e887ed020a3d3437a8457138e156c00381ed116606541e34275952e0e5457942238af62bf20c1ca99072a2bd2076caa7155e354455540a995e21984576406f80ca0b540328b5b00de28f43b2818280df019451e943703060cac63787130fd21f9c376949712b229f458985dd02c90196014838300ca2d240548a9f072e0e3c55c8ad116821d94076806f16922d5c5868b1d067623445968cfd1682088c5a78cff04360a1410287668447234443588910f9637b2076c065169200a40548a9f072e2ae45a087130eca0e3c568833b16ae2b9c501838300de234459681e3137e1f2c3fd886b169e2c7431b946b077a1c4c11186c1174603b2111c7130c1e138c27080ed913a1cc43d6834b06921e9a037c065169200a40548a9f16821c4c1c78b5714061154428806e8153019457380a928d60c0a054c065169200a41c18ae701522c345ab80ed11f204d2076c35b00ca00a41c18ae7015203b2081c35b01db04046248b56815304045a48a0310a2010c5a087130152570416f8135163a45a4a3586a30cde168444e914121260d2c1a4897c81532d245a0871300860d6c5ab8a0308aa01be59b8b1d01524f0c0818c1e80cb21440148065044601bc76e8b750202010c0bf406f80520194037825504462144972946717ee1a641cb8ab31562270c552406f86b6088c080806f01d905fea1d8c6f0a2a2922076d43b10a226f4a1d8bbd162e2bfc35c817e80df088c03785e703ba019446880290706322c16f86a30cde03b45a58a0715d22d0c58f87130c3a168414082750ab2229c1f3854e84eb077432580d704ea359a140c2df0cde07744688c8b0d461fa43f3854e81db0b7c97281dd11a2322c351802901da0e0c3e5806905d215c414088ae85d34c1c78d864b2686035c2d282c585a20d62111c06500de2344014838304463b745ba804303ba014414cc229189a125498384030b121754415422986660ce4093871128e611d2111c06500de00a41c1813504aa088c14c8cfd11a21e646628228844700a4032838300de04d412a94670532088c15fcab1072e2a5a14cc135099a23441998339024e1c4403b89790e0a120c008854304da133c06c821884474b945fb88d10db600a41c18cc5165a2284451866f02e20f7c0e2848f0be21a342018431268622c409382231bba043caac90f7113a28cc1cb834b06f104d667e88d103ba2ee4093870d0b9a1c44983833902e5049e30d89c480cb01bc0148065024e04d44ec82bf288e1d9414c81e30f9603b214cc76515522fdc4e14135824e01940378295080630545a58ae915a60f745a1412780ca0cec03788d100520e0c09389d9026a0a642eb879304510afe54c838f15950a8698394712296517418683c0853301bc0938135005201944ec833b11a20e0c86b804b094e228c1ef914b044e0754a2e845314e20c34142847b040a377439993d4826b0cec46887cb03c6012c2538cd70c4a32ea093c06500de2344014838300860a54104840307fe4c1c2e685d527fa) (ReplayFast.packedGroup 6 0x2aec5a18b551e9a27ac42387131aca1f7412d8be300cb289c43140478c3a177c0238b4102ca2d22023cf4d024100b6001801308aa00a4776802d28023b7403f8e9f002a03cc06580890f96038465a8397155500b6001800b1dda004c22a8029070604045ad809506b600f439d8b270b06011c59b8b1d16a64f0c1dd890320c200b2023c02908aa000c005801316b602541c1803d164e3bb407980cb0aa2022441c91212c56228c1ef8116807b00f47764015a80259bc1cb834c802711540018029049e019436d8015008e276404f819101722754a2380130fba356c3bb84f511461a3c34683e704ee418447083b710ba218c4c9880b0b7d004e4ea8191013e3c2ca2387dd1ab6228c347868d0f52130c0398012808f005403286db049e11540018101003e3c2ca1d80d515ce2d5c56894a916822c745a98b0d28d622cc6dd86b90d862de46af87db0896257447880470a190356a1d800300523c2c0ae80ad1686171c58f8b0f005e2d54ae587dd13462e6a056d43b18de02b481e906101aa07a47a683fd076e25943d9839881ab050c830903d1e1625ac57f8b150fba228c1f4825912be218a056cf0b16162cfc58d84c30fda04147a68a2e811f041445089530cfe0eda00ac01500064cd420183ad1e16023c5ab8b41163a139c58693a1182a0a4a047c003002a0354a3383ad047a012c9a28f0b011e4cd4014838301f24ab405683bf137a154452d40ad81aa00a41c1801500060194a3383ad01f24cd42199351254202b4637824f02ba036c201808f116622c4351812902860454180940f2d121a3c1b3412998de3c2c5858b3f16364fa408287ed14663d3485489cc81ab00540478583266a100c11e835b049e115400180290202007c1cc896112c62594479804702522b9c06a8b568253000c785943b18de057406a8b43163e2c3c5aa95cb0fda1b1206ad43b11621fec3af84d501aa418462d843881ab3c2c5858b3f1f4a2c6a05cc1790051005606a824f000600a4b3980b90e02007c0988633025200545ab413596be2d1c59d81e909861f745cd4131940a2c3a06ac24f000600a4b398b5f01aa342c380863717ee04ae2ef812916922d5c0b28b408253177c5af95cb02422d2c5a18b55108e1c4c02b90f714660092090cb5f17ee36ec62d823f168e07f459f41158eea15442fa85cd028e064a06acb5f06b6093c22a8101003e0e64380896518de03fc06a8b490da655ecb8e40ff96962d0c58789eb16a903566dd8c5b010a08fc2d98b4680cb0194127845501aa000c78581151dda002c0c68c6f083635dc6108bf905f24ec43ee82d90f3e2c4a06ac06500063bb422a80290086027c09e86610321019603280031dda4cd49a8840301b622cc9e18bf9276230546c98d5b2a7e19bc66d40b9a7560e3c685406580063bb422a803d86521abc04086610e0100565a494a91ba1000e0148015007a000c296819501722d9c97f826501864bf403288b30d4603fc1ab40c38f1e0a7c09488f70e3502e6014803d0502005601e8029002a3b7402180b903ba23440288b7501ea04041c18065053102e600a803d0052563422a809583e62dd407a8c750319005601e800300520e0c3c7833b002a234404a809f0172012c2538893112a25fc150857f03aa191c84a40b98b7638f433b409591a20cec3c7801f052a082498385d51c8e551c4bf81b127f900560018029007a035408a8015027a06443428075860222843e582d280e70e3c5604015807a000c06a8115067600a41c18643026200dc03a80150ff625fc4588403015e36d200ac00301aa00a41c1803d0c8604c408a803700ea005403985730afe02540e8813502564e340d78174812b005400180d500520e0c01e86430262045401b807500e615fc2b9833b0f1e391c05c8695026a025205cc015000603540148383007a190c0988115006e01d4039857f0ae60cec3c78e4700ba034c04a938d18f6010204ac12b025a121c1ac82690ead01d604a8b4280e7005419d80030f1e223c2bb80b901aa11dc014838300ba00f4321813100ea0acc0398115006e04840e8813502564e34061817598f609b209ac115006e31ec36341218f1e004411d912d1a32100c98f89c914ee22ca00ac003007a035401483830c8604c402e878f260e04d486787f706121a8410b96f7002a048411d887f08a605d420181b1035221e41364135a60e0cec44785d9012e517415a8c5503ae4f3403b413186761e3c16988f701ae075c6a2812b2d820dba08acb57295209fa06ac003007a00a41c180430c8a045441280d4822b00a401e813d013e0644342830081ab1e3c08a80d509d23d6206ac33b0f1e1b44983805d1d8e427c28b8269111e0d6406a88f6822b0cec3c786d1260e4dec3ec96f708322d640088077039a2ff408a84e90f86134443e8530822b14bc43e86be81eb2ae41c68ad0817320bc2e4888e815f0f7cb2e409f95a20e3c54f409596a22c3c0178d1680bf0dc45a0405d846e3d9a01ec029007a0e0c0018eeb00ba1854a918101046a017c028806506ae209404a89ed013e074c07a81cb06fa359c47b82430276034a04ac61b0aa202ba02fc3830f1a190405c826b0cd627b40e980f5080604ac06984e91cd50176014803d0706000c7759523046a03b41c980a8807b000c014838300be4d3401e8b5704aa2c7c152821d0269)) (q (ReplayFast.packedGroup 6 0xec403a802900fe2f544f3407f8a2a0ba458f4075806e0c04b2e8277275a55fc0b882410e2a43dc67d88e280d3000c00583a907e61154021842923e20a945f292e500d20fd472d88f7043245cc08d406997ee000c1d880370602377445193ad005b4bdc0b885488017000c1d483f30202007c10480fb0016017c016838b1681017e19d83f3180610bc4668e4e805b000c07d824f005a0f0c03a90d6805b2d8c428802d177a00a2016d65d006e0c0465a93ad0d1e1a345bb87a88053000c1f987f516f6269420188b30d461d22005c003003e0fcc1d4820916c603ec4288455020200ac0dc8103177a4d3c3fa8037196a15ba001c07f0052002c01680030aba09d4034835f0fba017a03fc02d001600a457d8395153d01a60018009006e017e0058509000500b600580030aba00a4016952300be3f1c037405f8052002c016806f00060024034952323fe1572016c00b00061574014802d04ca01fc014802d0016017c13280030012021a02fc029001600b413280030aba017c03fcbb5174a1f7420b405f8052002c0168265000615740048145050d00b6080800300fe50ec016805f16822c745a98b0d13d609f45a4405f8016000c2ae85ed04e62fc402f832c805b00b41b18002810f002c1ab407f805a000c2ae85e700761b6c080800b00520e0c27a83c9009a039c3208b5f197a01fc5018ae715f62d0458e8b5322d22d24389867914662f8c04392d1179e4a5c25e80e90e42283a043c713113a0d2c2ae867928061f8418b83790022526c2e584b5101e14a426a84fc80ff002c001802d01ce04042ae807f0bda2fc420b867b1c6901fe001802d01ce002c2ae80832922092c02fd29307e100b600580030aba00b403f80ef00bd01fe016800b00061574004835700bd00b600580030aba0f2401680ef010e2d4a016c0030aba11e40018009011d004e7168b168017000c009802900163b7421a9401070600b44678b870cce01a4717402d8052004c00582bf000650042ae807f0cea0b746ad80888017004c001855d0052002c07a8c47049a02f2005c01300061574014800b049a011c33d80cb005a356cb6c40cb8052004c001800b049a011c2ae800900d247fa005c0030202115406582910015032e00180130aba00a4004806918f5004e01480cb0026511c001855d013e064433d8d5b178a2752065c0f3003e004c001855d1e16032c5738b41163a2b442738b0d068603e44c68b491a1e500cb85873081f3178434f8b368197007c079810108aa000c065891b0017000c2ae8b630016052c25b8c7b12d6356c3f187e500b227cc58285bd148a3d342f740cb803e03cc00980030aba09cc06585e70a8219ec41e94528197000c2ae851904e62d8c0a580cb18f625ac6ad879d0fc61f9402c8b3b159227cc5828771026e1d3438e85b5110d03ce00f80030aba00242818b63011e2d0458e8b0d16ba2cda047c5810005004e00180130342476c04780d5988e036c2ae84431fa1023e009800323b6068421a855d011e059a065c14b28a5023e4678b870cce500c71e8f4a8027000c0148c4701b6476c1ad824f08aa1574080801f0732258c00981f916b631bc41d8fd10bda052c63d903d114a1f8c1f483b6802708cc74c866d0021000e01480030026023c11a9523014a01bc06581830bbe31bc31d40cb811e004c0148ad507262a92037c06f15d9029657c8393156d023e0148013011e4bfc0018383015a08f499a8c33035a113c17f80cb00960a0c05292a3040a0a749d940cb8052004c04792ff000602b41c189ba815b088c68683951a15023e0148013011e09940ca852d00062ed4080824f01722e9445980ad0fba1b5c45186db0a8e0e2406a40b9976a3afc3bb8bec815b00a40098265032a14b40018bb5174a22cc3ee88a30a8e11249198389061603cc576408f8026000c0478123266a100ca1d8c6f014a2b9c57d8b41163a2c345ab8b53116250644a140a5802625ec1ab408f849e000cb39870118de1874095407395560e5c548404799722aaa016cacf071a2ada00ac5cd0c36150c13640138026000c0148383005a011c12a94011dba0afc00a946700e6043c0448d5b0cde023c9a1837b2a7a29e404bc1270cbd023e637858301e602e2044ca9d072e2ada039c00309920b6c8ff810517aa1f746648514808f00b436d8003002611540148101008e56345ba80f5008602b41c68ac313ae2b3c60b80f2808f00a41c18013008e00b40019085164e025c0398b5716862c7c5aa87dd23fe356c09380890cde10041df4073808e00a41c18b270b0600b439d8101000601cc5018ae716822c745a9916928d6063c8308c5b01121ae4052874a811302543bd4073808e00a41c18b270b060404001808f18de01cc264815701121452039c02d0006004c0478c6f008e00a41c18b270b0601cc05c80cb021e03ce62d823e8197000c009908518de2b945858b3f27d23d343f684c3020a3a040ff8293169902e658d896b017219bc3ba4073812e077432085cb00e502e68428aab162a1f7458c96892662096c5fd409590721544514408f808e00a41c18b27005a50ec2e5824b0006524430b8583012e0774039861d13ce02264a99061061e08fc2388b151852023a039c1270e1219bc18088a10f960222023c02d0db6004c00180292ce61c048428c6f0bbe18740238b571696) (q (ReplayFast.packedGroup 6 0xeac77540eb806e228c18081711bba4f540e295c70e6643dc65685f1004a2c2458381ef17b9032e7d987f50ef606ca01fc24f0016040401f80cb16c603a40178b43163e2bf459c8b0f0efa4f4432781cf07da03aa074c08901ce0f0c18040e7806e000c1d888a300ea0c041f683eb275a50ac8fb8389082232ac38a920d25ee0092044c003003e01fe3fa807e803f000c3fa801f07b657741eb8403184611444588193035a1fec04440cb807e0eac00589a5015e032a06bc3ab0ec2274486b40cb806e0c049d6957f23ee1c546568eeb013503061098c60815f000c3fa8a2b003e010a04dd0d716c62fdc5768b1515fe2c4c4f88b172256484437a92030dda252403ec8db0cc900fe005803f00fa281c5a18dd715a62c7c57e93b50d620c5486a87e707a61a0c889407d807e1e4c1d5804d2dee002c46b800300fa014c030808b0fb249bc15780af13f1022e034830080c3000c3fa807f00061fd403083db2bba0f5c6118451032606b43df80898aa61ef435e87cc80fb00fc005824f00a601f401b8301196a4eb4347868d285647dc578912b071210446558025241901f600187f500fa01fe155860123c21fbc3e3407d80061fd4005803f0756007caee83d7184611440d18193035a154c100405380162964576403f80161e4c27a824f10a22d6c0f3828b002e014c034803f110a35ea01fc8d7007e0c02034d3ad0eca146a01fc0030fea00fc030c00323c2174c00187f50fde152c4458c070325014e005810117ee014c5a18dd70b8e1ac4ae587e92236342402b83d301664852029cbf7003e010c43483011bba47dc9d6868d0a3643dc023d4970ded010e00187f5007f0f5c201843d116600443518b6e803f000c1ef91e1114a59743f7866f11f9005e57689e7163e2c545898b170d5e295c45990f908b61054209891e8017000c005801f002e011c5018ab916822d4c58e8b5700a6178401f8be500862b4458684e70c66314ca4d87790fa9014e001800b003e005c0238b1d16822ae484283a907e600fc5f2807f00862c3427380531b563e0a029cb0d16a62c743bc86db1406014c472946b2935014e3ef85b9011627f201fc0030016007c00b8047163a2d04469803f0715005e1d483f30aba300c217915105a2080c1ac848d01ae074400b40478016007c0018455020201a45f2804300a612dc023867b00f9011e4f38aab163e2c54023873880a7007c001806917ca1b6c005908508aa0ec4030807f017a014c5a18b3f03d2022445288a106021f2c433881902da27945804089803e000c0348be50016115436d806100a62cfc0f48b43210a02f41d8868f0112503c7bb924311c5022622a80030016007c03486db17ca018434780531592010c5a18b3f1abe07a4558838d160a421405e879b0762022445188e3201205dc04d87fb18d22cea044c7cb0fca206459d8b9704a2108cb3340538016007c842800300d22f9402184550db6018403f80bd00a6022205ec44913fd014e84287ed0986115400183b100a61a3c05e8037281e0304b4540bd8fda130c22a8003076202f43ee88a31ef6030634d87a8817b1fb422a800307622adc567808f168e20643e588a30d363dea047c4c3044a1c4c7e28df722fa136403540898db6421458789e315822c2c6ad87dd03d21a3c2f8875080ff000c00f8be5008650ea030d08513ce2c7c58a804716362b0c6ad87dd00c2228a034c00b003e4214001845502020ec4469803f00861e5403a8069011202f403f808e817b000c1d889f3165e4eb459f8cb50b7a22940f481690dd5023e842845500060ec43f6808f10321f2c4518277196a22847bd817111c6082c557408fa10a0ca45fb868500a502265858b052afe356a034c0030762279c5558b1515fe2c4c4b58b1b0df61f74908868b11c6228a01fc3a907e610a424782031311007e00183f3003e03ec0348b41161a00fc2ae842f011203e201fc00301f6007c0348b0d0c66139c0058b531682280c78583a907e60ec45ab93a1007e178462984f92936031c1ac82050ece3dec5f087e10fa900fe00f8b0d168200fc5a486d324c101a600180fb003e002c1f98455020201a42ae842f00fe0226467826680ff19ec00183b116c631ec25b8d5b0fc61f944f98ccc80d3002c00f800301f6115408080690cf612dc03ec07d0c665c1203ec67b0bc2000c1d88d5b0bf627cc58284bf00fa3332034c00b003e3c2c00180fb049e11541d8827100d20efc01b8301281e09dc347868d11c60ed416392432d162cfa034c01f0016000c03482710db63c2c07d824f08aa040401f813117ee177c07f8c1b2b963a044d1813509be542c06d8a3f2756044c23981770fd501a6005801f1e16000c07d845507622d8c03a8069007e2f5417e406988aa002c01e403f87e600fc40c4053914a2284165800307621f9c261805280a3178400183f31d4e073a005c00307520fcc00580c100d22d5c55c8b4123aa2c7403f805109ce50ec0448173023208a2044cb0d163a000c1f98b370a1e021c5a7822b19d608141ac80c71f12180c2f185e50d0e01aa043c00307e61fd4482934f15a101fe0018b1d01822d5c22a83b100860d6c1528be527862d247d68d37115e22cc0cb881b129501a6001800b01820ea41f9810100d20144166943b00fe077446881730922100c1148c15137901fe42884550006) (ReplayFast.packedGroup 6 0x2bf458f8ad3062a04dc0a1c7f5027b01042e6871123c20a8c1ed4137968600dc5a88eb90be21c5429b8f79094104d600584f5023204a4096c00b18de046439d86db10a2000c3378041006e228c096811b026a04c63bf8aa715462ad48958130825b05c401b800b01fe1a34096813595e62b2459e83eb026325cc5c6412d80162d9c080812122560f4c03188f1137200cc095841101de22c46108ab520722072095cb8f1599048655f80ef15ed0466001810725ca2fdc00183b10cde01049d480371bba499c2f892f711461ccc39890f70d1e238c1e987291596011c566401b8036000c27a8005002a002c06592e517ee00d45a18abb15fa2c7c2e38b4b062a015c3898d6500c60ff45f1898f129a04643fa81b30c362dba08ccb431aca1c4c00183b1006e2d4475c8733270642b4103930e806b000c01a8043914a0c041ef87f51456010a01ad2e517ee0d6c36d80030cde21d401b88a302e203fc3468035014737745798b3b167a0fac0234035a5ca00dc4518ddd17ee000c1d887330be21cc487b9595097a238c1e981ef13060b3c05b8dbb176226b422b84e48037001400a801b27ea002c5b380350f1a028c0908119025322843e58899006d048630e811b95561dfc58a41198cde002c04184110bae190436d8c6311621a8c3fd870903b206d42328469113e0c4444788f70c3a03fa01ac00325ca00d4083c8a506020f7c04dc7f52bba31cc1ed40358cde00d4020c7f5008100d69d480371bba1884933401b8006001400a800b0106032c9fa800325ca006c452830107be1fd443a8c6d07b5006e5fb954f0db6000c3378875006e37743d888a3292e2f6c07f83eb082a24fa002c00b10a2040400188d7000a006c0a58b6318f6083c3e5803701362c7a00dc015000a0b3400588d710a2006c08380e716ce02240a080352cba09049d6810f81de50aa083c851002a0014166801b00060ec4057803700ea0c04b2e824104ee0fac9d6957f02e21c547578cfb16ee0ddc901887b19a1006e005810100362d0a002c01500162144080800516863b5400dcabb15fa08d459c9211140e375c58f93b50d624354452831518520ddc4778993060e1cbc10386570bf5001600a8005003503e61f68456800b002c07c84f500060ec4083873b182a39d434888ad05ee30ac00288fe820f002c08092e517ee2d6c60a8e7505ee22b447f8e392ad219d40fb85e72256067a07cc851000603e4065c78d019503e60a5800b02024b945ad820f002d006e00588d7002a006c5b380e702821e34451806111424eb4a15824101de1dfc5ef8aaa81df1c54450817100060ec48b08eaf25ee43dc03183fd11c6263c4a6841118c631ac8e98cab102e4c3a073d2e516b6005c0448037196a21da00dc00300361d8497280cb84d601f621e91a880372d6c00180af060259741ef807d0f1a09ac5ce801a80fb4eb40058bf7002e014c18a80ed07d6146c2ef94d5173d014e3308af0802f2fdc5768aab162a2c4c58b920329aa3594908807d08ad00560058015002e2d5c58e8053161a18cc61e8b1d0bc203bc35c94b480a7014c00b8b57002a002c1298c3c80a7005c59b8b57002a002c0658df31801005e00a88510202005c0298a07161e30e458f405390a20404029943b177a002c061cb7d15d901de2f4809080a7214408080ef02fd005e00b8015009a1e4c32085d70a6212d403b805318762c7a03bc7930bae19040268531096a030c00980f92371014e3c985d70c8201342988107095a32640618253049e2144005810100a62fdc28a8aed162a2b0c58b82b922560e244aa40538f260eac02696f7053e01dc2eb86410a6215f408384ad0186094c00582d501063acc05185a90e12104444781b50b61005e00a88510202005c0298b39161e19d431c820f163d014e00b801510a2014c480811305c232d2029c017002a014c5b1814b0016235c12788510202000c63d80e7041e1f2c04dc7ab0135014e00b800b002a214408080ef02962d8c107809b163d005e00a88510202005c0298a07163e4ed428a405390a2052c080805316b6083a00bc015001613d4127885102022d6c0778bbd002d00560058003002a280c57d8b4116ae043c36d80f3163a2d3cb858119161a139c3be863319d61cc43eb946b23ce526c500411996ae030c0838b4909aa1e82087cb1d0716032e59b800b163a18bc5ab8afb10a203bc01fc49916910056001803f01960054079822f000603cc01b800b021e0a9ca1d88a307da0fac637830102261a341bb81170efa55a459e8ac90d86177c8bc8c30822f2b045848e071b7630c2089ce8d1629043e00180f3006e1b6c127800b2876228c13b830101fe040c082caf3167a2c145d883eb0bbe45e449f41038d1a228c0b887a90be25a2c26184bd0bf2069c1638ac10a46227207fc277162a0e4460840f39f6603ae3fa87110083010462f854b145900560658003007e0eac0268793018619042eb829f020e5bdc298807709aa12b438880eb069e3acc00a872d271a084c0968289018e086c0798b431bee35ea079c0370f26013432085d70a6212d406180f30026302c07cc0c301eb187400940f3818637743c9804d0c82175c29884b5020e13543988b3b27961d0a075c79307560134b7b829f00ee030c3fa8015069d032e001803f0db6093c12980d7019603bc07583be81df))))) (q (q (q (ReplayFast.packedGroup 6 0x46a467080ab22e5027606e88ab01f200ec005800502022d9c05e809d0fba1f94a028af315922cec55885e7029234f411280a70066097c1a2936f11dd027605e94030f3a2cfc57c8ab7168e2b3c04e87e90fce26ac5208713044a26dc3a3859509c2207c10882eb05ee44fc1e940dd81ba03e600580050aba1c04b36861d18de177ca668dbb062a2ec406f87e50b3e358206fcb3f168e1fa44a4403b8016001471b803b01be157433d824901f21f745798ac900722cea07cc005020252445de40df8076001401f8e370db6002c08093ab2cda31bca6684110712119c4598e0512e622c490e8377084a255c036c92d144100ee002803f000638dca01806d01ba10fc52f803b265601f400840dd800a38dc080966d0d7218745de87dd1a922cea036c3ab007e000c30e80dd0cde17343888d0923c201b206ed22d18bd028615c836a80b32284029c00516be002c33d867f0d020cb44f38b1b15862c544f88b1707122e2487b885b076e009414b8caa8083001471b867b0bc2500c3ce8101096e1f743f187e513e60ab404188a4807f010402988a100a60014005855d1dda00fc9d693cf2856228c6378d5f00b20cfc35783eb191901660058e0718de22cc050801480a700142ae8eed00b2032c002896b0016354402940cb81ba4eb201fc03f0bce052c002800b0006236406f8eed18f6229402c83df1d4d00fe001803f00fa002c065800511b2037c77680ed16b6421405e80cf114622849e7817101f22bc458985dd020b167c1f58b9e81f3002c65a86af183e2bb418c841507d61472067c7cb1242500a065c03f073e00140019335186648b411e8403087e10f47768011116622c45fc93b10ff61ffc6ad875f048213b4060959a810704042fe816d019d00fe01f804182962d6c002824918f6020c02c403f81962d6c00580050aba3bb4020803f00a610449fd40cb8016001446c80030196037e21f8b65235a46a45b840cb800a002c776870106523544a66408f90b63272041c003076219d471c8c5118b2229435285e702c6249416586530abe1092020c00500162c6c58b801517e500fe0058005157e275c5638acf158619747648b690b3e0c54339402fa5ca00dc6ee88a10cf619fc340889d15562c545618b171632398c9068a25068e30fc24d806a800b001400183230006001400480710aba002c0178a0315f62d045a78ad12e162cdca2c85e7113a3de41a38da12042128c26a803f169220b4020878f0ea901063528b4114062ae48ea87550a6e1e3458690191e72273201fc765178500be302800480372c5c5a285df1836037a00acced15d900160058015000a2ae45a091d516ae2c7401784e7003601046f98c15163a2c34319800b007e2ae2020cb1d161a18cc2738b4100162bec080835b00820ae427c8dbb182a1ae468e84131f760432020cb1d0c66002c01fcafb28d6479ca4d804080372d5c0058b3700362d5c0058afb166e480c58e8b0d0c6604041ad946b278629947c48c1b0632304a017c00500162d0400a952315722d5c8ea802f007e37cc61e800b2a462ae457d803f15a20e1458e8a03020245a489d804106ca348c21084bd093d010636d8a03000619bc0208b4f19d614dc500403f89ea2c740058afb0202000c1d8835b01962d248b4946b247e1c4c60d8e810872112c7b9889d11da00cc041803f1a3a02dc0864083a2d22c7450183651a4602cc25e8351121207bc130403f969248fc238895d128e0d6c36d8003076219bc349887502e205ac5a7941f08d640bc5e586d8805f001458e8b410716001458e8b370c5e002c5ab8afb10a2000c065803e803737cc60f4005802a002c42881010006001400d82cd010603e45038b4315762bf4587802f163e2b4c75c83150c6614543f68041011e17d45a588f7104a1f3207cc00b002a006c166808316ce001436d88510006041408388a511420c041ef87cb059603e441285c1253a0f5a07cc101025a2fdc07c412d962a0ab410740f980160404096820f15da03e458b412d9ec2552407cc2b901f1041e00581010cf61a04196867f13ce2c54561912b057210941bb841118c624b445881c7172504160018107059a002c36d80030cde010401b88a304ee05c407f868d020a2bcc5648b3d07d631ac1db88170f650416166800b16ce000c3378041006e1b6c45180ff020a1a340b88277020204842f881032d1644ac1038379025a04ac76c841108410416156940d0bee3aba041c01b002a2144082833702020514041873b2876083c58a8cb307410516005867b0d020cb433f813513ce2c5439d912b06ee17a41d04105873e005400d82cd000a002c001943b008600bc58f85c7077e17ec3378874808750ec63786db0006010c3378875006e228c0b880ff0d1a04141ef8003076217c4b458205058e0d6447180c71db22c246dd8e81127d04a61668043025200d2021c043000504a636d80030cde21d401b93d51bba228c65681c48037001400a88510202006c0a381450016214404181290cf62df419641478036005442881010006032c0418145940e1c1c58f4083a5ca002c08081350492020c28a88a5182a2bb458a8b1707d6105407c4083826a4b94041954f0492228445283ed05960ae491f84571136381458a41358cf60cb433f89e715562c546538b168037001400a800b0006006c09a8ed51576) (ReplayFast.packedGroup 6 0x2c748b48dfd0e06198a020c03915a2002c132800516a62bec0808b571be6167c8c488b110ae14d201fc24f0016001401c803304ca2d045688b5315f60404001855d16ae37cc2cf858f17e622c46108b490ff600fc5d88c650896109c58e9169126a2f9c496913b1b06071c88f8c7908d100fe3e580cf027602ac2e0927901a60312019c39f0072002c00280030066023c5ab86b9163a22cc2018f40806700e45a0803f06b600145a9800b15f604042ae8b57163a51ac8b48c1b0b1e167c5d8844b084e23c45f3899d0082548c55c96e7063e3734a90913d046200cc79291e71db205bc3494041873e000c12780c1008208f403e922d13be2eaa020c03f06b600e400286d31692461466081eb045900fe002803916a6002c57d8a0300060ec45a08b1d007e023c2f08b5725f6167c15c843903ca19f48f38160807f00e40028b1d16822d4c0058afb140604042ae8b57007e548c55c831f0b3e51ac8b48dbb1762112c21c88f103ca526c261872f006607c201fc0390aba2d5c0028b1d16820d6c5a9800b15f6280c127946b22d236ec5d8859f089610e45f381e52936139c3928123113a1b4c5a481f5230900e60208039009a00148ff8c908073013402091ff162a0134005804123fe2bb401c8ac3071222843408c6f013a2dfc45183eb084a24b41e98be7126a0edc1bb85e7007e1b6c0808065244e0c7c6e6858b1c360a5c3138469038e062c35d861080cb228c1f583891d12227489888b50f76337201cc041009a002c0028003011e2224026809d0082002c8ff86b918de2c5401c806f00a71ce455540398072307499a4041809a000c002803900a61f7403285e70fca1f8c3e787cb0016500cb3689f315e620dc00785af1c6e0104201867b0c3a05f404182e680cb013435c806500da014c3ee9566814b1ae4ab4406d807200140df966d000600e403e804d000a500c71b83d90d721a5a032c0530fc60134005800307620cb457682631149014e04e804d800a0134842805280b3205c0d24053807e002c026806d18de157401c873b0db6014c052805900ca228445181e91ade2bf42d68ad30b8e1a3c1f58e151b9a04dc30e837713ea02d43ce89b0814b00140058c6f0aba38dcb3687dd0fca2bcc18a859f0c3a0692029c005001601340368c6f16ce15740808b5515f22c6c55b8acf259a4fa4a488b3f00a63814740921d062a0e14182917d06f101b6001803900fa0e7c026803f0aba1b6c0058005019e014c02c80651ade2bf42d68a070b8e0c7c30e8863114612a482a83df09ea3b643cd969f018e19ac49092c70431019602c8053009a31bc30e85df114636ec89c81e91d02041c30e800b0bbe3a040f488a3227236ec01f86db00060ec45798aa711c61de418d900910c62034529405980a6013401f86db00162bb44f38aab162a2284451912b1026288a029c04d007e157436d800b000a04045aa8af916362adc05289ff2922228470288a30d1e0fac6dd81a5084a237c5d8831300d9013601f855d0072002c00280030756014c02c87611e161904026926f00ca228433780a70eee35bc48b95690d46124a053c0050072000c1d580591e160134005855d11aa00fc029864101720194450866f025e06d4648868f114631bc75f8b5515f24b34a4883eb08d222c417581a480cb1f2ca0180cf12d2054c9ff8a0a80b3014c127855d0016016403280a701ae35bc57e819515a6281c2e388a10c3a1a3434788a316d212a43d483d3109a12f41088d6c81af31bc30e85df114636ec89c81e91d02041c30e85df00163a040f488a3227236ec01f86db00060ec45798abf11c61ea46af82c309860622053c06500b2014c127803f0aba1b6c0058aed13ce2c5458f8ac3002a0e244508cab114644ac4588bb114461f6c2b387a280cb01640298039049e157439d800b000a2d5457c8b1b13fe2b3c9668bb5167e25cc45984671c0a228c36083eb07a61ea449f88b112da12f4108405980a6157400580051c6e59b402c87dd0fca27cc5798ac90c3a0e2420884670b3e069202cc003000a00e406781870aba59b401f8e3700a61b6c005810115f227fc56792cd176a4fa4a488b3f08ce1fa46148d611252071c76d40538072000c1d5824f007e15740058005048e035c99a943b080610ec21e80cf11462284337817118be0efc1da88b080772c5c58f8001163100e601c80a7007600fc36d800b000a000c02c809d00ca023c45080530cfe1a04196867b063e12e44f38b17162a2b0c43188070292386a047c071087e46a467096290b5d019608280598072029c01d803f0db6002c002855d0e0231bc06e80f91ade2bf46bd85ad13d6023a01cc0a70076093c0868059001600142ae806501ba1c0463780f915fa00e46bd410d800a002c001835b00ca0414038843f14be46a467085ae820b029c01d800523fe1c02032c55d01ba00fc12780a700761b6c00580050e0231bc30e88a32272041407c8d6f15fa35ec4f5885b07d6117403241078b3e355a082c00b014e15740f4803b0c3a228c89c85df00060ec425480f91ade2bf46bd88210e26211c67b88c5198d03e6053803b0016001430e88a32272177c08294cc81bb029c01d800b000a2d5457c89ff168e228c1f583ed1762115c59f40a7800a2d7a04ec00502020ac201dc7cb000a000ca01803b01ba02741cf8a0d087e)) (q (ReplayFast.packedGroup 6 0xcc01b8ddd002e0004a0788a102e22fdc87b873125ee0edc4718377130e00b4a2294cb2b0a00d48e9841508262efc6028b4c805b2aec5a58b5528ee2d4200bc033006e002c00b802d08aa0274450402d805a005a01ac0410bd22d12016c0331bba00dc00183b111462fdc180867f0d0201ba00bc0331bba00dc0058005007a015c30a802d1142228c1f5817117ee005c58f8abb16962a845238b510b8e1a349c185f917c60edc04c8470802f015c005803d002e046401a84f50251005e0198037114247dc9d6801719d612aa00bc00b17ee00dc451802d07d622846ee91f7002e011c28d4057801600cc22a807d00060ec458f808d162d00f60029466805b2bcc5fb8ddd006e000c1d888a1005a228a019c0050f3a024c68580330e0218dc0134033800a024c685800b0c562fdc38085df2b9600cc30a8057014e1b6c01e8abb16862d2cb368b551aca187c2058dcc807b0014685862b0016572c5fb803d168e2acc5b4827917d100f631595cb247e02ac89581a48067024c0028d0b0c56115401e8003077200cc3378c5e81573eb45588b3f2a1e0c7c66c84fa814f015c0028d0b06523bb40e192031ab230b4230923f0b3e2d1a049c79d00160014a3380930bce02ac01380a713ce2a4458a8b171556115487c809d0ff902ae002946700162c7c55d8b43140e2d2c55082550cf635c48a08713098a12f406680c900d61ccc0fd8f0517b230a423840a7800a519c00183b1004e2a4458f8b1513e22c5ca4b86ed14a2038a049c0030fea04f4053800b000a18545fb946701262c7c55d8b4316962a8459c8afd1bae4ee48a083150e261864afe929b198e12f40598256814f000c3fa8005001611541f983b90e924d3c5bd86a3024e100c459818d15762d2c5508225043d028e0028c4a813b04d44da4093801602bc073408f800a3a7c01389e705be2c7a020c2b908ad00ee0028adb0d722ce2005c00b007615746ee824f007f00dc1808041193d00ee005855d0f3a002401d867b007e009e2f0867b00060ec402688a50bf60fb41f58027232222842b48063084a263c4928f69093a1b7a01fc00509de18dc6ad8a968077002c004855d049e2c6c71b8b1513e22dfc6ad8b890d0200fa01cc4550aba001441e8e9f0099002e127808f001600dc6ee803910a200ec0008057281e22845c483ed07d61a3401281ef064100e60058ddd006e023c127800511462fdc180803902e201f433d868d07d6018c4c780230146024c39884bd0e6641e429d81ed0049008e2e380231685024e047800b006e0014a3388a3049e2fdc01c807d06021a340518a571762006a011c8c70e65002e047824f000a519c5fb800b1a1602b438085df2b9600cc33d868d00464eac072874f08da015c04988a307d60f4c1bb89350f2e084474484e11675024e0028d0b2cda227c5d884111062037a02bcd0d15f900ce38095cb0bbe2fdc00183b111422294b368a1110ce0b2c5d88c1b11be069482f80de8047000c060839d0cde1a1424983290d46317c69b843b04723892005c08f000a519c5fb879d049e000c4288039001603cc03f809d003e2ce44d285c716862d2c5508afd1bae2b4c0e192410d9213d486a8057027d002e002946717ee000c1d8800b0bce19ec8c8919300661a6418a83eb0bf6228406485690046267c0318425000e2ecc88d898f124a07842c98092813b093c047800528ce2fdc4288039000603cc05785c716862d2c5508afd1bae2ce49dc85fd095e435402b91e706e61c645f181aa807300145488aed163e2c5401c8b16812714f405d408f8006115407d807d00060ee4002946701f611540268083007a317c0938711022a0a6c1fa404d8cf60134450408380060014a3383f30fea1d249a78b7b0d46024a03ecddd006e000c1d888a10d1e1a345fb88a300df238c87b82bd16762d0c59e93cb2ce901b65fe833b1022076c47b8828809b178433d8003076222942fd82cb004e15a466640418d0219fc399803fa1ee23d2000cb3f16762d0c0008b3c80730e5452b400b800a2bf45468a51001500ce0028a4b0b9e2d2a005c00500060ec457e8a8d15e62bd485086ed0c56038a002c00500725ba401c803315a2002c132800516a62bec5018101168200fc55c831f009a5b9c6e6858b00fa22ac2ae85e700de020c58e91690cf237f403680410f3a082c23f40838aba22ac3fd8403081a103c464890f08961a8c38a815b113901be01c803300160014132803f157201345a98afb1b9a5b9c2c58b4115a2280c1128bcf00de290461f8207081e0d1c279407d95a22bec5ab8df30b3e2ec4632913f185e11a2037c00500722d4c50e8dcb0ac20102026c039007e2ae40058005006609945a08ad116a62bec50180030f96500c3ef87e10082100c6f9840d081e01345a48713044a350c61f880709c2248c520404d801e0032020c00b00722bec0028b53063e280c00183b11e6a44fc033403f8016001401c803316822b445a98afb1406000c01f8041009a179c5b98b4916ae2c748b486791bfa12a4036879d02fa2c3427382e529360f12036cb4116a6280c5a793b32742141c47d4041807e0eac0058005007200cc00187cb280601040268b49001e05f441b8159163a45a400684f90f8641ac06383cd14da0d62026c03f0072179c002803316822b445a98a030e261d8c44e8345068e) (q (ReplayFast.packedGroup 6 0xc1d8868d11c60b0c1638023241a007c5a840419dda47dc45b80ed298e36449e7403f80060044337800500320b2401e8a79006a049c122843b070100d6add88d504de00d438585db0ada166429096bf0aad00f6aee8096806b235427b40198cde3bb48fb93cf00324eb2019c00500064d3c4c4839b01b20b12007c00700160014a3380bd0f3a003c013802980e62c7c58a80531635003e00380050002002c0148033075e00d445188a107be19bc001800528ce010c00180050cbe2ab413780d9001e152c96387f8806b001c0148005001600cc1d7800100061f2c067800f02a600f445283df13f22e7430082a3092608640c981810f6d00ce00180010066228c45083df0cde00fc01a8775064e317a01ac003173a047401a879b2d4900fe24987af2aea396a01ac003000a2e7408e8b71124215442ce85a7146a15f47f14033800600043e580cf001e054c21e83d707be00f445240298006001c000800b07e60ee440c87cb114219bc008801d18be2c7c46980168023000c1f9800507361e1a003c24f00520c04003803f0cf60e42003c0050002519c0058029281e0c040b8803511aa004448b803725fe093c00386db01fe1a342f887a90bf200cc5508b5515a62bf404c84a907d62132019c301017a00dc08184f50d1a503c0b8800525fe007c0908021006500a601a80050002002ca3388d5002202f43ce8041005e03c4014802711463c541f580a1163d010600180010072002c0029467006a23540088041114622841ef866f0926010e3518b9d2aca0f640218c5f0552577431a87c880873bb432e864901c101060018001007200d400588d500221f2c067800f02a600f445283df13f22e741eb82a30926064c0d687110a96154c35e86a0807b19bc62f80ca8073084c11b8f5e80230014001839d18664cd424b8a79087a4a8405f8011281e0f7c3778358802308f40018005073a30cc99a843d245a004453c8125053a0f64a7c864720d6166c890819303be31ea01ac00b000a0004a3380bd00060ec422a80fb0056013400e8037281e0c040b886850d1a238c16182c7004617c47bd920d169a2b343a88b5080472cf4b4b9331167d007ea0782c706021a343428171006e02f42f88f7b241a2d343a88acc803b000c00283b910321f2c450866f0d0a2ab462f85dd0d4619747458a94802f000c00283b910322ab4b3586a3173a2dc476988b31d3a36fa005c017003a00dc4518277060205c4005867f065a19ec1f58b1f163217a41bb400b803a00dc002946711460c040b88277002e214400183b1003e008c36d80ff0d1a002c1f583b706ee264c4a28987007a0efc0208005006a00e475790ad23a614e201ec01d006e0014000946704ee0c0445180230db603fc346817100060ec400b801f00160fac1bb8615009e00f455d8b4316a23ae42e381371e3a483425a81ef1216171405b8c82807b00dc45183eb06021a340b88277000200f4020cb8f167900f627a88a307d60ddc4c383b713020014027800307be1cec2f8803d0e2a3abc07784b5097a04ac2e2853b09d6213a01ec00515362ad40d28dbb08260c4c4588469207204240858b91135900e6002800307625a2c01a87150f6a2efc0f68cbe806b2a6c55a8a431611008e002801d006e519c451830102e209dc00183b123ee375c9d68007241a1c547578537040e4bdc4718377130e2ec4475887b183642b43d6401f803a00dc002946711460c040b88277002e093c00386db01fe008c1df8035003e040c1f5812b167a01646354035873a010a011c01d000a0004a338301006e228c12780070db603fc3468171002e13d40f392ff003e0fac010803316862d4438a8022806700dc451830102e209dc34683eb07a624d41bb8005025610446108033152e2cf46428c30806700140778e8928a9001e0b8803704ee47dc6eb93ad241a1c5416392f706ee00944c3800703da14ea005caa715e6002c57b4029800a2bf45468a51157d007e00b800525fe007401b8afd02422bca00ec85100021cec002879d28ce0074014800100062094b4d801700fe03ac46b81411142375c057801e8053001400094670f3a005c4d081cf0052009c06140298002073c4d0800301e6022200bc00500060ec422a9467002e00dc18088a304ee05c40148033009a19fc58a8b1900162aaa019c005002e00a40278001006e228c18081710cde09dc22a8003076200cc36d870501fe1a3447182c3058e1a74b458a97156236145824033802e00a40028001006e228c180845500060ec403a91f71bae4eb409c8edd021d00a6002800128ce00dc451830102e209dc00183f308aa0ec43c783a701f60174026868d11c60adc28f815302aa25fc3aa8d4d0eae13b45389150802f0014000946710a21cec001879d104a5a6c00b80eb003b009c2e78b1e802f001400b804f0f3a000422a8003011e19143fa802916f6106414d40178f3a0014a33800301f6009c041400b8a6e238a000c0010aba002c0018017006600dc03888a10cf60072019c0170002157400580050f3a00b430a8bf7005e22844518e390cfe1a0433d832d16362a4458a8b1715560fac42d8dcb1b9a4a5c1db83d3193a140423889130c7e06dc068402f800a38dc01384ef0fba028a016c55d007220f471b8c7a802f00042ae800b0006002403885e7005d000600580030762) (ReplayFast.packedGroup 6 0x9ec09986a30be5005e000800700162d4c0028a9f163a18dc5a4801715f615745a0802d1406008c36d802917b227ac4e08809126100b62f0863710bd00a62ae80051e0a2a7a011c00500022a7c58e80070aba111459b40179682000c1f9842f07aa0a3c16b8003180604cc2178b4f0772005c4678ec2802f157459b86a50be5002e0028001153e000c003800900e22b442ae819d06462cda003c0011682000c1d88b57000e2bec00b8b4f0bd6008c5a993b328324e84288968d1a3e1f44005402380022d0458e8017169e33ac5018851005a2ae429b802900460dda014c03300022d5c0038afb002e2d3c2f5887b12ee10e2011c00510a200b402780011572008c01480172e162c7454f800715f60e5431b8b411f5206f4066804502222c3406d878d0bae51ac018913b29360c4412e84031be612d439985c50f965a541c040338002001c57d8bb116ad00b6014800116ae001c57d8b1d000a2a7c00b8b4f0bd62d04675970b072a18dc50180030762093c0138c2111664c940168439129e0ddc0de8a1e805b280c0db81992c06284a014c00116ae001c57d8b1d000a2a7c00b8b4f0bd62d04675970b0c6e280c00183b116920854a0f8cff292e35e45ed8cd50ea6066c4a380290a6e40bc37382ed0dba033436c8bbb0c9a17f2014c001000e2bec00b970b16ae2d24a4b8b4f0bd635e45ed819b010a250410a875312b6335467f941f03ea0dfc02a402380022d5c0038afb163a001454f8017169e17ac5a08ceb2e160e5431b8a03166e37a401192030d6628540148ab9087211c44c883770ba20cc47d44029800a2a7c57d839516ae280c1278027116222cc40b81ba8047000400b8b4f16ae2cdc5b58b48802f000458e8005153e001c57d8b570c6e2d04501801716a6167c01186db00520ae42f092fb0cf210e4238803509ea217c4c540298002001454f8b41163a18dc0038afb072a005c01480230db62d5c5a9859f140600b455c831f28d636ec5d88439133200c40f28dcd227a1a4c8f3898a806306f489c846a805b000c5ab8027007222c445987fb0d46124c38883f9054628a431e83da80532d4c57d8b5714062d2404086d30e26285c70c94971ba2016c48881bd019a1834088402380022d5c58e8005153e001c57d801716a6167c00183950c6e2d045018b371bd2380c90191350872008c0148403004e2ae4798863107be2c341eb83d51cb6054c0aa807b07b25c242658a348053167c89a920308e222c4234831d10b222e2011cb5316ae280c5a480810da6285c7b189dd0c0e1b2200bc79d00022c740028a9f16ae18dc0018851002e050c2e78001163a001454f800715f62d0431b80170006050c33c85e116ae0ae43ce87130dda525c21b889d131e000c1d8815e802f2144001879d00022c740028a9f000e2bec1ca8b570c6e2cdc6f48a6324061fd400b8b490046100c1eb91e107f6152c4414023916231c445f401780022d5c58e8005153e001c57d8b370c6e2d043768150800f00045ab8b4100060ec400b8b4f000e2d4c9d993a10a225a3468f8d9305de0aec005c1ed1271001e000801700622d5c01188d10016001c0168ad0800f000400280068017234436d80012e162d3c0028b1d168200cc0058ad1013e2ae48be8ceb0a6e001454f8b1d0c6e280ca358f790b0a23940b580cd225d008e0008b41163a00c4019838a802f00c4001800116ae001454f8017005200cc011403580022c742f08005153e18dc5a08a0309ce13e4a4d80c903ca2a02019c00307e600ac01940298772206462f875b0e22025414d401780022c74014800300620fcc5ab8b410762234c59b8b21103258ac00b890517c100c622a800116ae2d240188029169e507c01a88d1005a11540008b49006200a45a78b57283e00d45a08005230a510410d83a706760a14102822b179e1f2c0f1403580022d043898b57163a280c00183b1166e525c8c28d7917b6088435a884a806300045a08b490e262d5c58e8a0300060ec45a980810da637443a1819b0b263864376884b129500a6001800107e62d5c0028a9f0052234404d802d004500be46883b907e60e9c036402d80060fcc0198429044d00a6428879d00022d5c0028a9f163a18dc5a08b3714c6021a013c403266a37ca011ca5115a1001e5288a9e800300140018001000e15740118027006e01c463d86db1236228c45081710cf619fc19680bd15222c5458d8b1915860fac0488029063e0e1c0184029804e00dc0008023000e000c2ae8c7b1236228c03888a1065a0fac05e867b162a26ac49b8b191636346c56183911d1208340e481ed0ca1009e01180050002519c003855d11561cec3ce802d004e00bc57689e715222c5458d896b11460fb41f5839516fe19d41db89b300522aac6e68e150b16208c32d8c9c8053228c1f689e70aba2dfc1f583d3126a0edc49e837707be000c12785e7074a01945614023800e1574001801f80120c8c295400f8d3a10b45c0400b80060fcc002878f0aaa0e9c19d90cf12323aec4088309105e391a003c005001602f4003800f0602007c33d8028803f0014000800f060219bc005940f07be001c001803f003e01041d78917059200f406c803506b21a8c10291b7241a2d4200fc003001e002c22a801f163e2c5458c86f91635007e00280010016519c0078301281e0f7c01f8171017a)))) (q (q (ReplayFast.packedGroup 5 0xdc00e80050026519c428824f0e76000427a81e725fe0c044518171286a0054346802f07d6018c1bb802113521e2c0198b5115a6171c38a8f7922fa0094226873680670014a1a812b082222c46108033190a110421c4033953600c65d8887a805f0014180868d286a00dc451817100261cec00183b115e62a3455f8af711c603942ef8715057a3de4309917d1731005600292ff00261cec5488aed163e2c6400a8ac30bd62ec475b84dd184202141a28ec080570074127801300021d8400181cf0286268407488d700c1007600180fb003a00a433d83010cf6004c000800307de01444804029867600043b083a7000a012c14696f70026237402e800307e600a428f82af00f205548a8897f2d625a3a014c005074e000c009804b26f6017401583f30fea0b4c3a48b7b07b623dcb2687bd01fa29cc25986bc803b000c009802b01f60fcc22a800528ce19dc00e867b0602004c0e780238e7a00ea00ec00307e6004c33b84f5029e228400280130006053c01580fb08aa519c39d83b10d0a1a3434793ad28562a544f788a311c60af400d91f70bba1c543da80e51ef2184c8be8efe80370074009c00116be008c0098bc7005e00a400080230026168c5af8005006250d4019802d006e228c2ef8dbb1d02006c3b28b3d15e60fac49f401b805e008c01480310002004c0198b5f0b4600b400285df1d0250d400d8af4805b0014a1a800100061e740a1867b0a2a407c8c991ff005a15a439582cb133d00ce002802f004650d400080130b4601a418088a511421e741658e051a46572c395899e805f03d400040298002435c9728b5f000600a407b805e805300049728b5f0676000c1f990d70ec200a401788d11c62089c3fd8403116200c66518000805f0004011808b002500a622a80010046004c9728b5f000a000c1d8802f00d23a7c69188a5114215a413140238002135c5a040178ff6086c3ae400d800a50d479380a90b3e2da46469135240611840e08672801747841eb83d5029a578a003c56910cd00060058007000a000454f8003001a0e54a00809f15f600ac06a400d800e15740008b41163a001454f86370cf2002c5a985e11406000c1d8802d001a2d3c038940327664e846678f1d15a207bc25e8729068e25bc242806b132a0b04476804910ba218c40088030b7e112c3389384801b005c000800b000e000c41b8031001a160c4d3836c801b000458e800700162d4c0028a9f0c6e15745a08679002e000c0188afb0052008c36d879d0e7600b44558a03076223a401987e110ba0f144878ad105c610fc006403395f62d4c501837700ce10e441882e308060032018cc031236) (ReplayFast.packedGroup 4 0xfac0068b3c8033004c000876100060b24135400f800e000408d80050026002c01b82cd210a013c0018cb5060219ec00780118022000200ac001060219d4008cb2f0efe2aba005c00700023b545e49085000a519c08d800b005a03b4054877f275a4ec4527400b800e000408d800528ce421476a8bc908aa004401680230035001e003855d002a00047858c910cf60c04009800302fa047c1f98b9d04f5001e00a8013000200147858007006e519c648800b024a228c1808171122e50d43bb8b55169a2be41f5800d8bd60692005c015000232440028013000e3c2c3b0800307e60c04337867b00320b2401e80d92676055427488552d09001e00a80011e16004c00281251d7e519c6488007030a002c8ff867b203e1cac052400b800a004ca338125000600e400a800d003a1a8c249866f0b9a1c4445091e100160a8c10b87cb079e27e200ecc632ac9001e002946700060ec422a801b232219ec5ea91931142407c0b68006802b000c00a801f0ab9005600e8015004200dc18088a30cf60cb434083eb13ce2c7c03b8b188043005400981cf0f3a2144009873b000a519c2e74015803a0014000802b006e005415381130602228c33783c30d1a1a3c1f5943506ee008446080010256045c208877d116200c459e402180060bec00940158056)) (q (ReplayFast.packedGroup 2 0x21440028a0300020ec48ea8b410efa2c74a338b0d0cee2cdc0588a628017000c0098cb107e6001c00083b123aa2d045f08029163a19dc4824007800e000400190850016157419180090029002e0038001059a13d484280051daa002c01b94670236003c65a88a30602004433781710cf631bc00c802f0262) (q (ReplayFast.packedGroup 1 0x2e003800b002600048ea8b410efa2c340f38ad1004e2d5c57d8005153e1d84a33946b01ca22c400b8cc28017002c0038003002632c45ab83f308aa) (ReplayFast.packedGroup 0 0x80072dd2001c001800b001201c45688323166e00142ae819d153d))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h58 h59 h60 h61 h64 h90 h107 h122 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3932,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1531 u126 126),(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u7 Z296 7),Z2901,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z996,(R Z4012 u126 126),Z996,Z996⟩,Z1626,Z2339⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨(R u71 Z1146 71),Z4104,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,Z2474⟩,⟨⟨(R u70 Z677 70),Z3644,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1374 u89 89) u123 123),Z1952,Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2831,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3954,Z903,Z903⟩,Z1552,(R u43 Z2228 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4031,Z1037,Z1037⟩,(R u1 Z1650 1),(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z564,Z3443,Z564,Z564⟩,⟨Z1184,Z4132,Z1184,Z1184⟩,Z1842,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z717 71),Z3750,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1406,(R u71 Z1997 71),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2849,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3972,Z937,Z937⟩,Z1575,Z2267⟩,⟨⟨(R u65 Z399 65),(R (R Z3258 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4065,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,(R u43 Z2399 43)⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1213,(R (R Z4151 u114 114) u126 126),Z1213,Z1213⟩,Z1879,Z2613⟩,⟨⟨Z755,Z3896,Z755,Z755⟩,(R Z1449 u157 157),Z2034,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2884 u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z975 u148 148),Z3992,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1601,Z2311⟩,⟨⟨Z480,Z3320,Z480,Z480⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,(R u43 Z1760 43),Z2450⟩,⟨⟨(R u6 Z638 6),Z3581,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1334,(R u6 Z1918 6),Z2647⟩,⟨⟨Z787,Z3914,Z787,Z787⟩,Z1483,(R u57 Z2070 57),Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2813,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z852,Z3938,Z852,Z852⟩,Z1537,(R u43 Z2183 43)⟩,⟨⟨(R u71 Z302 71),Z2905,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z4017,Z1001,Z1001⟩,Z1632,Z2343⟩,⟨⟨Z532,Z3386,Z532,Z532⟩,⟨(R u71 Z1153 71),Z4108,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1823 u164 164),Z2483⟩,⟨⟨(R u7 Z688 7),Z3663,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 Z1382 60),(R u7 Z1967 7),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2835,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,(R Z3958 u106 106),Z913,Z913⟩,Z1561,(R u43 Z2232 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4036,Z1045,Z1045⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨Z575,Z3470,Z575,Z575⟩,⟨Z1190,Z4136,Z1190,Z1190⟩,Z1847,Z2551⟩,⟨⟨(R u71 Z726 71),Z3800,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u90 Z1413 90),(R u71 Z2003 71),Z2710⟩⟩,⟨⟨⟨Z163,Z2855,Z163,Z163⟩,⟨Z947,Z3978,Z947,Z947⟩,Z1581,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z425,(R (R Z3263 u123 123) u125 125),Z425,Z425⟩,⟨(R u6 Z1076 6),(R Z4070 u114 114),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1716,Z2411⟩,⟨⟨Z612,Z3521,Z612,Z612⟩,⟨(R u57 Z1234 57),(R Z4156 u126 126),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z763,Z3900,Z763,Z763⟩,(R (R Z1453 u61 61) u157 157),Z2040,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2888,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z3998,Z980,Z980⟩,(R (R Z1612 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨(R u43 Z487 43),Z3327,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3599,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1924 6),Z2651⟩,⟨⟨Z792,(R Z3918 u106 106),Z792,Z792⟩,Z1491,(R u57 (R u43 Z2078 43) 57),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3942,Z872,Z872⟩,Z1541,(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),Z2909,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,(R Z4021 u106 106),Z1013,Z1013⟩,Z1636,Z2351⟩,⟨⟨(R Z550 u140 140),Z3413,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1163,(R Z4114 u106 106),Z1163,Z1163⟩,Z1828,Z2487⟩,⟨⟨(R u7 Z697 7),Z3689,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1392,(R u7 Z1974 7),Z2683⟩⟩,⟨⟨⟨Z88,Z2839,Z88,Z88⟩,⟨Z924,Z3964,Z924,Z924⟩,Z1565,Z2236⟩,⟨⟨(R u1 Z373 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),(R Z4041 u114 114),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1679 65),(R u43 Z2389 43)⟩,⟨⟨Z579,Z3488,Z579,Z579⟩,⟨Z1196,Z4141,Z1196,Z1196⟩,Z1851,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z732 71),Z3818,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,Z2016,(R Z2723 u181 181)⟩⟩,⟨⟨⟨Z189,Z2859,Z189,Z189⟩,⟨Z952,Z3982,Z952,Z952⟩,Z1585,Z2281⟩,⟨⟨(R Z446 u26 26),Z3310,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u70 Z1089 70),(R Z4075 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1744 u106 106) u114 114),Z2422⟩,⟨⟨Z619,Z3546,Z619,Z619⟩,⟨(R u90 Z1312 90),Z4161,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1892,Z2630⟩,⟨⟨Z771,Z3904,Z771,Z771⟩,Z1462,Z2048,Z2757⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2892,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,(R Z4002 u114 114),Z984,Z984⟩,Z1616,Z2330⟩,⟨⟨Z501,Z3353,Z501,Z501⟩,⟨(R u7 Z1126 7),Z4094,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1796 u107 107),Z2464⟩,⟨⟨(R u6 Z653 6),Z3611,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1353,(R u70 Z1940 70),(R u60 Z2655 60)⟩,⟨⟨(R u1 Z802 1),Z3924,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1506 u26 26),Z2122,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z894 u114 114),Z3950,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1546,(R u43 Z2224 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2927 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z4026,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,Z2359⟩,⟨⟨Z554,Z3425,Z554,Z554⟩,⟨Z1174,(R Z4118 u106 106),Z1174,Z1174⟩,Z1833,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3742,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1396 u26 26),(R u71 Z1988 71),(R (R Z2697 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2844,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3968,Z929,Z929⟩,Z1570,(R u60 Z2240 60)⟩,⟨⟨(R u1 Z383 1),Z3245,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),(R Z4046 u126 126),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1696,(R u43 Z2394 43)⟩,⟨⟨Z592,Z3496,Z592,Z592⟩,⟨Z1204,Z4146,Z1204,Z1204⟩,Z1869,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z746,Z3825,Z746,Z746⟩,Z1433,Z2023,Z2729⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2869,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z3988,Z958,Z958⟩,Z1590,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z469 u106 106),(R (R Z3316 u124 124) u126 126),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1097 70),(R Z4079 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,(R Z2434 u107 107)⟩,⟨⟨(R Z628 u69 69),Z3555,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 (R Z1316 u89 89) 90),Z1905,(R Z2643 u113 113)⟩,⟨⟨Z778,Z3910,Z778,Z778⟩,(R Z1478 u125 125),Z2059,Z2761⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2897,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z4006,Z990,Z990⟩,Z1620,Z2334⟩,⟨⟨(R Z522 u107 107),Z3373,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R Z1132 u151 151),Z4098,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1801,Z2469⟩,⟨⟨(R u70 Z668 70),Z3635,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1947 70),Z2659⟩,⟨⟨(R u1 Z811 1),Z3928,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u90 Z1512 90),Z2135,(R (R Z2805 u114 114) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3935 u126 126),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u7 Z297 7),Z2902,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4013,Z998,Z998⟩,Z1627,Z2340⟩,⟨⟨Z528,Z3382,Z528,Z528⟩,⟨(R u71 Z1148 71),Z4105,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1817,Z2475⟩,⟨⟨(R u70 Z679 70),Z3645,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,Z1958,(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2832,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3955,Z905,Z905⟩,Z1553,(R u60 (R u43 Z2229 43) 60)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4033,Z1039,Z1039⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z566,Z3445,Z566,Z566⟩,⟨Z1186,(R Z4133 u114 114),Z1186,Z1186⟩,Z1844,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z720 71),Z3752,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1407,(R u71 Z1999 71),Z2704⟩⟩,⟨⟨⟨Z141,Z2850,Z141,Z141⟩,⟨Z939,(R Z3975 u126 126),Z939,Z939⟩,Z1576,(R (R (R Z2270 u106 106) u107 107) u124 124)⟩,⟨⟨(R u65 Z405 65),(R (R Z3259 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),(R Z4066 u106 106),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,(R u43 Z2401 43)⟩,⟨⟨(R Z605 u5 5),Z3506,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u57 Z1229 57),(R Z4152 u114 114),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z758,Z3897,Z758,Z758⟩,(R (R Z1450 u61 61) u157 157),Z2035,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2885 u64 64) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z976 u148 148),(R Z3993 u106 106),(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2317⟩,⟨⟨(R u43 Z481 43),Z3321,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,(R u43 Z1763 43),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3582,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1336,(R u6 Z1920 6),Z2648⟩,⟨⟨Z789,Z3915,Z789,Z789⟩,Z1484,(R u57 Z2072 57),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2814,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3939,Z858,Z858⟩,Z1538,(R u43 Z2185 43)⟩,⟨⟨(R u71 Z303 71),Z2906,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z4018,Z1002,Z1002⟩,Z1633,Z2345⟩,⟨⟨Z538,Z3388,Z538,Z538⟩,⟨(R u71 Z1155 71),Z4109,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1824 u164 164),Z2484⟩,⟨⟨(R u7 Z691 7),Z3665,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,(R u7 Z1968 7),Z2670⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2836,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3961,Z916,Z916⟩,Z1562,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3211,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,(R Z4037 u106 106),Z1048,Z1048⟩,(R Z1661 u161 161),Z2386⟩,⟨⟨Z576,Z3471,Z576,Z576⟩,⟨Z1191,(R Z4138 u126 126),Z1191,Z1191⟩,Z1848,Z2553⟩,⟨⟨(R u71 Z727 71),Z3811,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u90 Z1415 90),(R u71 Z2004 71),Z2713⟩⟩,⟨⟨⟨Z164,Z2856,Z164,Z164⟩,⟨Z949,Z3979,Z949,Z949⟩,Z1582,Z2276⟩,⟨⟨Z428,Z3298,Z428,Z428⟩,⟨(R u6 Z1077 6),Z4071,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1720,Z2412⟩,⟨⟨Z613,Z3522,Z613,Z613⟩,⟨(R u57 Z1235 57),Z4157,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z766,Z3901,Z766,Z766⟩,(R (R Z1454 u61 61) u157 157),Z2042,Z2753⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2889,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3999,Z981,Z981⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u43 Z490 43),Z3328,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u7 Z1120 7),Z4090,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3602,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1925 6),(R u60 Z2652 60)⟩,⟨⟨(R u1 Z795 1),Z3921,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,(R u57 (R u43 Z2080 43) 57),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2819,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z873 90),Z3944,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1543,(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),Z2910,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4023,Z1019,Z1019⟩,Z1637,Z2353⟩,⟨⟨(R Z551 u140 140),Z3415,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1168,(R Z4115 u106 106),Z1168,Z1168⟩,Z1830,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z700 7),Z3690,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u60 Z1393 60),(R u7 Z1976 7),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,(R Z3965 u114 114),Z925,Z925⟩,Z1566,(R u60 Z2237 60)⟩,⟨⟨(R u1 Z376 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z4042,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2390⟩,⟨⟨Z580,Z3489,Z580,Z580⟩,⟨Z1198,Z4142,Z1198,Z1198⟩,Z1852,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z735,Z3820,Z735,Z735⟩,Z1429,Z2017,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z190,Z2860,Z190,Z190⟩,⟨Z953,Z3985,Z953,Z953⟩,Z1586,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u90 Z450 90),(R (R Z3311 u124 124) u126 126),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1091 70),Z4076,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1745 u106 106) u114 114),Z2424⟩,⟨⟨Z622,Z3547,Z622,Z622⟩,⟨(R u122 (R u90 Z1313 90) 122),(R Z4163 u126 126),(R u122 (R u90 Z1313 90) 122),(R u122 (R u90 Z1313 90) 122)⟩,Z1895,Z2639⟩,⟨⟨Z772,Z3905,Z772,Z772⟩,Z1468,Z2049,Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2893,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4003,Z986,Z986⟩,Z1617,Z2331⟩,⟨⟨Z503,Z3357,Z503,Z503⟩,⟨(R u7 Z1127 7),(R Z4095 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1798 u107 107),Z2465⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1356,(R u70 Z1941 70),(R u60 Z2656 60)⟩,⟨⟨(R u1 Z804 1),(R Z3925 u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1508 90),Z2124,(R (R Z2800 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3951,Z898,Z898⟩,Z1547,(R u43 Z2225 43)⟩,⟨⟨Z315,(R u57 Z2928 57),Z315,Z315⟩,⟨Z1032,Z4027,Z1032,Z1032⟩,(R u1 Z1644 1),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨Z556,Z3427,Z556,Z556⟩,⟨Z1176,(R Z4119 u106 106),Z1176,Z1176⟩,Z1837,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z706 7),Z3743,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u90 Z1402 90),(R u71 Z1991 71),(R (R Z2699 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2845,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3969,Z931,Z931⟩,Z1571,Z2241⟩,⟨⟨(R u1 Z385 1),Z3246,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z4047,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,(R u43 Z2395 43)⟩,⟨⟨Z596,Z3498,Z596,Z596⟩,⟨Z1207,(R Z4147 u114 114),Z1207,Z1207⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨Z749,Z3854,Z749,Z749⟩,Z1434,Z2025,Z2730⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z2880 u64 64) u184 184),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z962,Z3989,Z962,Z962⟩,Z1593,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z474,Z3317,Z474,Z474⟩,⟨(R u70 Z1099 70),Z4081,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1751 43),Z2435⟩,⟨⟨(R Z630 u69 69),Z3557,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1322,(R u6 Z1912 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z781,Z3911,Z781,Z781⟩,(R (R Z1479 u89 89) u125 125),Z2060,Z2762⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2898,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z4007,Z992,Z992⟩,Z1621,Z2335⟩,⟨⟨(R Z524 u107 107),Z3375,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u71 Z1139 71),(R Z4100 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,Z2470⟩,⟨⟨(R u70 Z670 70),Z3639,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1949 70),Z2660⟩,⟨⟨(R Z814 u145 145),Z3929,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u90 Z1513 90),(R (R Z2138 u58 58) u170 170),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,(R Z3936 u126 126),Z845,Z845⟩,Z1535,(R u43 Z2175 43)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2903,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z4014,Z999,Z999⟩,Z1628,Z2341⟩,⟨⟨Z529,Z3384,Z529,Z529⟩,⟨(R u71 Z1150 71),(R Z4106 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1818,Z2476⟩,⟨⟨Z682,Z3651,Z682,Z682⟩,Z1380,(R u7 Z1962 7),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2833,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3956,Z907,Z907⟩,Z1555,(R u43 Z2230 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4034,Z1041,Z1041⟩,(R u1 Z1656 1),(R u43 Z2383 43)⟩,⟨⟨Z568,Z3446,Z568,Z568⟩,⟨Z1187,Z4134,Z1187,Z1187⟩,Z1845,Z2547⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1409,(R u71 Z2000 71),Z2706⟩⟩,⟨⟨⟨Z161,Z2853,Z161,Z161⟩,⟨Z942,(R Z3976 u126 126),Z942,Z942⟩,Z1578,(R (R (R Z2272 u106 106) u107 107) u124 124)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3260 u123 123) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),Z4068,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,Z2406⟩,⟨⟨Z609,Z3517,Z609,Z609⟩,⟨(R u57 Z1231 57),Z4153,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z760,Z3898,Z760,Z760⟩,(R (R Z1451 u61 61) u157 157),Z2037,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2886,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z977 u148 148),(R Z3994 u106 106),(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u43 Z484 43),Z3323,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u7 Z1113 7),Z4086,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1769,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3586,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1339,(R u6 Z1921 6),(R u60 Z2649 60)⟩,⟨⟨Z790,Z3916,Z790,Z790⟩,Z1485,(R u57 Z2074 57),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2815,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z866 u26 26),Z3940,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1539,(R u43 Z2188 43)⟩,⟨⟨(R u71 Z308 71),Z2907,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z4019,Z1003,Z1003⟩,Z1634,Z2346⟩,⟨⟨Z540,Z3390,Z540,Z540⟩,⟨(R u71 Z1156 71),(R Z4111 u126 126),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1825 u164 164),Z2485⟩,⟨⟨(R u7 Z694 7),Z3668,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1384 60),(R u7 Z1971 7),Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2837,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3962,Z919,Z919⟩,Z1563,Z2234⟩,⟨⟨Z368,Z3231,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4039,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),(R u43 Z2387 43)⟩,⟨⟨Z577,Z3472,Z577,Z577⟩,⟨Z1193,Z4139,Z1193,Z1193⟩,Z1849,Z2554⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2005,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z187,Z2857,Z187,Z187⟩,⟨Z950,Z3980,Z950,Z950⟩,Z1583,Z2278⟩,⟨⟨Z434,Z3299,Z434,Z434⟩,⟨(R Z1079 u150 150),Z4072,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R Z1742 u114 114),Z2416⟩,⟨⟨Z616,Z3524,Z616,Z616⟩,⟨(R Z1237 u26 26),Z4158,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1889,Z2626⟩,⟨⟨Z768,Z3902,Z768,Z768⟩,Z1456,Z2043,Z2754⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2890,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z4000,Z982,Z982⟩,Z1614,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u43 Z493 43),Z3351,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u7 Z1122 7),(R Z4091 u106 106),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2462⟩,⟨⟨(R u6 Z650 6),Z3606,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1935 70),Z2653⟩,⟨⟨(R u1 Z798 1),Z3922,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,(R u57 Z2081 57),Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z876 90),Z3945,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1544,(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),Z2911,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4024,Z1022,Z1022⟩,Z1638,Z2354⟩,⟨⟨(R Z552 u140 140),Z3417,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1170,(R (R Z4116 u106 106) u114 114),Z1170,Z1170⟩,Z1831,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3691,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u60 Z1394 60),(R u7 Z1977 7),(R (R Z2694 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z3966 u114 114),Z926,Z926⟩,Z1567,Z2238⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4043,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1693,Z2392⟩,⟨⟨Z586,Z3491,Z586,Z586⟩,⟨Z1200,Z4143,Z1200,Z1200⟩,Z1860,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1430,Z2019,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2862,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3986,Z954,Z954⟩,Z1587,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u90 Z453 90),(R (R Z3312 u124 124) u126 126),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1093 70),Z4077,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R Z2430 u107 107)⟩,⟨⟨Z625,Z3550,Z625,Z625⟩,⟨(R u122 (R u90 Z1314 90) 122),Z4164,(R u122 (R u90 Z1314 90) 122),(R u122 (R u90 Z1314 90) 122)⟩,(R Z1900 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z775,Z3906,Z775,Z775⟩,(R (R Z1476 u89 89) u125 125),Z2051,Z2759⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2895,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z4004,Z987,Z987⟩,Z1618,Z2332⟩,⟨⟨Z506,Z3359,Z506,Z506⟩,⟨(R u7 Z1129 7),Z4096,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2467⟩,⟨⟨(R u70 Z664 70),Z3632,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1365,(R u70 Z1944 70),Z2657⟩,⟨⟨(R u1 Z806 1),(R Z3926 u114 114),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1509,Z2126,(R (R Z2801 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2829,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3952,Z900,Z900⟩,Z1549,(R u60 (R u43 Z2226 43) 60)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4028,Z1034,Z1034⟩,(R u1 Z1647 1),(R (R Z2378 u106 106) u126 126)⟩,⟨⟨Z557,Z3430,Z557,Z557⟩,⟨Z1178,(R (R Z4121 u106 106) u126 126),Z1178,Z1178⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R Z709 u143 143),Z3746,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u90 Z1403 90),(R u71 Z1993 71),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2846,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3970,Z933,Z933⟩,Z1572,(R u60 Z2242 60)⟩,⟨⟨(R Z391 u137 137),Z3247,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1065 6),Z4063,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1701,Z2396⟩,⟨⟨Z599,Z3500,Z599,Z599⟩,⟨Z1210,(R Z4148 u114 114),Z1210,Z1210⟩,(R Z1875 u5 5),Z2606⟩,⟨⟨Z751,Z3866,Z751,Z751⟩,Z1439,Z2028,Z2736⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2881 u64 64) u184 184),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z3990,Z963,Z963⟩,Z1598,Z2304⟩,⟨⟨Z477,Z3318,Z477,Z477⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,Z2437⟩,⟨⟨Z633,Z3559,Z633,Z633⟩,Z1328,(R u6 Z1914 6),(R Z2645 u123 123)⟩,⟨⟨Z784,Z3912,Z784,Z784⟩,(R (R Z1480 u89 89) u125 125),Z2061,Z2764⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2899,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z4008,Z993,Z993⟩,Z1622,Z2336⟩,⟨⟨(R Z525 u107 107),Z3376,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1142 71),Z4101,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1805,Z2471⟩,⟨⟨(R u70 Z673 70),Z3641,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1950 70),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z821 65),Z3930,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u90 Z1518 90),(R (R Z2140 u58 58) u170 170),Z2807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2812,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3937,Z849,Z849⟩,Z1536,(R u43 Z2181 43)⟩,⟨⟨(R u71 Z301 71),Z2904,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1629,Z2342⟩,⟨⟨Z530,Z3385,Z530,Z530⟩,⟨(R u71 Z1152 71),Z4107,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1820 u164 164),Z2482⟩,⟨⟨Z686,Z3661,Z686,Z686⟩,Z1381,(R u7 Z1965 7),Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2834,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,(R Z3957 u106 106),Z911,Z911⟩,Z1560,(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4035,Z1043,Z1043⟩,(R u1 Z1658 1),Z2384⟩,⟨⟨Z574,Z3469,Z574,Z574⟩,⟨Z1189,Z4135,Z1189,Z1189⟩,Z1846,Z2548⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u90 Z1412 90),(R u71 Z2002 71),Z2707⟩⟩,⟨⟨⟨Z162,Z2854,Z162,Z162⟩,⟨Z945,Z3977,Z945,Z945⟩,Z1579,(R (R (R Z2273 u106 106) u107 107) u124 124)⟩,⟨⟨Z421,(R Z3261 u125 125),Z421,Z421⟩,⟨(R u6 Z1074 6),Z4069,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,Z2410⟩,⟨⟨Z610,Z3519,Z610,Z610⟩,⟨(R u57 Z1232 57),Z4154,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z761,Z3899,Z761,Z761⟩,(R (R Z1452 u61 61) u157 157),Z2038,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2887,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3997,Z978,Z978⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z486,Z3325,Z486,Z486⟩,⟨(R u7 Z1116 7),(R Z4088 u126 126),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3598,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1923 6),Z2650⟩,⟨⟨Z791,(R Z3917 u106 106),Z791,Z791⟩,Z1490,(R u57 (R u43 Z2076 43) 57),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z870 u26 26),Z3941,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1540,(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),Z2908,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z4020,Z1004,Z1004⟩,Z1635,Z2348⟩,⟨⟨Z541,Z3412,Z541,Z541⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,Z1827,Z2486⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 Z1385 60),(R u7 Z1973 7),Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2838,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3963,Z921,Z921⟩,Z1564,(R u60 Z2235 60)⟩,⟨⟨(R u1 Z370 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4040,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),(R u43 Z2388 43)⟩,⟨⟨Z578,Z3473,Z578,Z578⟩,⟨Z1194,(R Z4140 u114 114),Z1194,Z1194⟩,Z1850,Z2560⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u124 124),Z2011,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z188,Z2858,Z188,Z188⟩,⟨Z951,Z3981,Z951,Z951⟩,Z1584,Z2280⟩,⟨⟨(R Z442 u26 26),Z3300,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u70 Z1086 70),Z4073,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1743 u106 106) u114 114),Z2418⟩,⟨⟨Z618,Z3545,Z618,Z618⟩,⟨(R u122 (R u90 Z1308 90) 122),(R Z4160 u126 126),(R u122 (R u90 Z1308 90) 122),(R u122 (R u90 Z1308 90) 122)⟩,Z1890,Z2627⟩,⟨⟨Z769,Z3903,Z769,Z769⟩,Z1457,Z2045,Z2755⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2891,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z983,(R Z4001 u114 114),Z983,Z983⟩,Z1615,Z2329⟩,⟨⟨Z495,Z3352,Z495,Z495⟩,⟨(R u7 Z1124 7),Z4093,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1794 u107 107),Z2463⟩,⟨⟨(R u6 Z651 6),Z3610,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1938 70),Z2654⟩,⟨⟨(R u1 Z800 1),Z3923,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1502 u26 26),(R u57 Z2083 57),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z882 90),Z3946,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1545,Z2223⟩,⟨⟨(R u71 Z313 71),(R u57 Z2926 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),(R Z4025 u114 114),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,Z2357⟩,⟨⟨(R Z553 u140 140),Z3422,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1172,(R Z4117 u106 106),Z1172,Z1172⟩,Z1832,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u60 Z1395 60),(R u7 Z1978 7),(R (R Z2695 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2843,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3967,Z928,Z928⟩,Z1569,(R u60 Z2239 60)⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4044,Z1057,Z1057⟩,Z1695,(R u43 Z2393 43)⟩,⟨⟨Z590,Z3495,Z590,Z590⟩,⟨Z1202,(R Z4145 u126 126),Z1202,Z1202⟩,Z1866,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z745,Z3824,Z745,Z745⟩,Z1431,Z2022,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2863,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z3987,Z957,Z957⟩,Z1589,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u90 Z459 90),(R (R Z3313 u124 124) u126 126),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1095 70),Z4078,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1748 43),(R Z2433 u107 107)⟩,⟨⟨(R Z627 u69 69),Z3553,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u122 (R u90 Z1315 90) 122),(R Z4167 u126 126),(R u122 (R u90 Z1315 90) 122),(R u122 (R u90 Z1315 90) 122)⟩,(R Z1901 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z777,Z3909,Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),Z2054,Z2760⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2896,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,Z4005,Z989,Z989⟩,Z1619,Z2333⟩,⟨⟨Z512,Z3372,Z512,Z512⟩,⟨(R u7 Z1130 7),Z4097,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2468⟩,⟨⟨(R u70 Z667 70),Z3633,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1369 u89 89),(R u70 Z1946 70),(R u60 Z2658 60)⟩,⟨⟨(R u1 Z808 1),Z3927,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1510,Z2128,(R (R Z2804 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2830,Z35,Z35⟩,⟨Z902,Z3953,Z902,Z902⟩,Z1550,(R u43 Z2227 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3178,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,(R Z4030 u126 126),Z1035,Z1035⟩,(R u1 Z1649 1),(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z560,Z3441,Z560,Z560⟩,⟨Z1181,(R Z4122 u106 106),Z1181,Z1181⟩,Z1841,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z714 71),Z3749,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u90 Z1404 90),(R u71 Z1994 71),Z2701⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2847,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3971,Z935,Z935⟩,Z1573,(R u60 Z2243 60)⟩,⟨⟨(R u65 Z396 65),Z3257,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4064,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1704,Z2398⟩,⟨⟨(R Z601 u5 5),Z3501,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1212,(R Z4149 u114 114),Z1212,Z1212⟩,(R Z1876 u5 5),Z2610⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,Z1440,Z2033,Z2742⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z2883 u64 64) u184 184),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z973 u148 148),Z3991,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1599,Z2306⟩,⟨⟨(R u43 Z478 43),Z3319,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u70 Z1103 70),(R Z4083 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u43 Z1754 43),Z2439⟩,⟨⟨(R u6 Z635 6),Z3560,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1333,(R u6 Z1915 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z786,Z3913,Z786,Z786⟩,Z1481,(R u57 (R u43 Z2067 43) 57),Z2765⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2900,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,(R Z4011 u126 126),Z995,Z995⟩,Z1623,Z2337⟩,⟨⟨(R Z526 u107 107),Z3378,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u71 Z1144 71),(R Z4102 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1806,Z2473⟩,⟨⟨(R u70 Z674 70),Z3642,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1373 u123 123),(R u70 Z1951 70),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z824 65),Z3931,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u90 Z1519 90),(R (R Z2141 u58 58) u170 170),Z2808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
