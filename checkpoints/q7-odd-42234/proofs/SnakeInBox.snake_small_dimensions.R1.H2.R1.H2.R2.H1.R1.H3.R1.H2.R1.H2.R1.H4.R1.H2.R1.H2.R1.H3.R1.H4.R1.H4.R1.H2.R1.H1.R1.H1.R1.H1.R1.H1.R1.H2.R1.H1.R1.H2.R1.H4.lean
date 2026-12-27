import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471394 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1711436586065690684) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 119311441764505)) (node (node (lf 385055) (lf 3293455) (lf 385055) (lf 385055)) (node (lf 3288670247) (lf 16912621692) (lf 3288670247) (lf 3288670247)) (lf 1597507) (lf 1144036915530088654)) (node (node (lf 7822230218758660702340) (lf 3350935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91277957943850287122169894) (lf 117661166649416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 114912455614661) (lf 8121016361)) (node (node (lf 102815008776339) (lf 3424627) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 101553901283135817486237712) (lf 16175194287))) (node (node (node (lf 873787397950718084) (lf 141304358887647) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 104576584825607806998102042)) (node (node (lf 270353) (lf 3490073) (lf 270353) (lf 270353)) (node (lf 828755251310133384) (lf 139648178307096) (lf 828755251310133384) (lf 828755251310133384)) (lf 8338874188302428700867) (lf 15504023779)) (node (node (lf 100615582834835) (lf 3375433) (lf 100615582834835) (lf 100615582834835)) (node (lf 7583703085) (lf 119861129461846) (lf 7583703085) (lf 7583703085)) (lf 1486230763086635074) (lf 15906660555)) (node (node (lf 4093878293) (lf 3342715) (lf 4093878293) (lf 4093878293)) (lf 105015777091751) (lf 6107586579) (lf 62129722499121))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 16644104312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341791) (lf 8389353549)) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 109963242962996) (lf 3288703019) (lf 3288703019)) (lf 7822338331541218279556) (lf 125909316706469)) (node (node (lf 1261025489527685140) (lf 3473751) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3691405347) (lf 138553766936676) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 68726792429645)) (node (node (lf 6375596059) (lf 1089543) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 119311307530389) (lf 9445818464107209818288))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 13422960712) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 8523604047)) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 126456051843126) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 127008828350631)) (node (node (lf 7969822190145161576596) (lf 3424615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674136125476) (lf 14027448519) (lf 139104396091565)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 94905178124557991190806554) (lf 12617996332616565440534) (lf 141303956054201)))) (node (node (node (node (lf 548883) (lf 17181941948) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1187847) (lf 11208532131) (lf 11208532131)) (lf 8389107771) (lf 136903762026697)) (node (node (lf 1302673) (lf 3195157) (lf 1302673) (lf 1302673)) (node (lf 3288670217) (lf 98966247473176) (lf 3288670217) (lf 3288670217)) (lf 5033746499) (lf 1144036915261587614)) (node (node (lf 30238247673875) (lf 3473729) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 131954818023496) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 7584129065)) (node (node (lf 837756402579759250) (lf 3375481) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 1080978823360118928) (lf 140203907735759))) (node (node (node (lf 303109) (lf 140754603065566) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 120410684874907)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 32438747504683) (lf 109962437656616) (lf 32438747504683) (lf 32438747504683)) (lf 55531042086981) (lf 1892579)) (node (node (lf 118209782161559) (lf 3440975) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 136353804124246) (lf 132503030849709) (lf 132503030849709)) (lf 13758980291) (lf 16040878251)) (node (node (lf 12684861595) (lf 3441021) (lf 12684861595) (lf 12684861595)) (lf 100617327796375) (lf 14295916691) (lf 132507192107217))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 17046757502) (lf 1368103) (lf 1368103)) (lf 8523341879) (lf 696349)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 8412670172896167501956) (lf 125909249589412)) (node (node (lf 101715094462613) (lf 3178845) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282405043) (lf 138553901154406) (lf 12282405043) (lf 12282405043)) (lf 15906480325) (lf 16980517101)) (node (node (lf 86441664369572614550798358) (lf 1089553) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614182553) (lf 118761551708308) (lf 1007699))) (node (node (node (lf 1286277) (lf 3293449) (lf 1286277) (lf 1286277)) (node (lf 100617059360931) (lf 14362484822) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196298414) (lf 52232909938719)) (node (node (lf 86321931657363) (lf 3359031) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 139650191573046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 1071983720075411622)) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (lf 1387141674136010772) (lf 14966972619) (lf 1957999)) (node (node (lf 2214830105) (lf 14362001413) (lf 2214830105) (lf 2214830105)) (lf 103916399648939) (lf 122610110881991) (lf 16711876792)))) (node (node (node (node (lf 1335429) (lf 69827243663423) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 10201653272) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 1117012018962530504)) (node (node (lf 1433735) (lf 3162391) (lf 1433735) (lf 1433735)) (node (lf 92919941079177) (lf 116558433779736) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 193520355377184)) (node (node (lf 47832447000599) (lf 3391811) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 117661971955796) (lf 12819226791) (lf 12819226791)) (lf 119310502109321) (lf 8121098313)) (node (node (lf 981886983952621714) (lf 3473785) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396149973036711974) (lf 5839167571) (lf 16040911023))) (node (node (node (lf 1351813) (lf 141304359002361) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 14630838362) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 120410617757850)) (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (node (lf 11611234467) (lf 125355600674856) (lf 11611234467) (lf 11611234467)) (lf 125907571876035) (lf 1859747)) (node (node (lf 118209782210711) (lf 3375445) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 126458467762266) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14698537163) (lf 130857723248810)) (node (node (lf 846764701413228692) (lf 3383707) (lf 846764701413228692) (lf 846764701413228692)) (lf 828762948696850582) (lf 14698569923) (lf 132507191877809))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724199971) (lf 11275477032) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705583) (lf 8389304349)) (node (node (lf 7748434236364146507923) (lf 3457327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 7449927779)) (node (node (lf 119307280507017) (lf 3408225) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550856883) (lf 139654083887216) (lf 12550856883) (lf 12550856883)) (lf 6376005711) (lf 15906676941)) (node (node (lf 14966595743) (lf 11274616837) (lf 14966595743) (lf 14966595743)) (lf 1116994424628641944) (lf 1761367) (lf 679987))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 6715398561535624495238) (lf 15302008932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228358193) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3506487) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (lf 8486430125394151096454) (lf 7584145509)) (node (node (lf 10404224882845128286226) (lf 3342703) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995749) (lf 16040845519) (lf 69826572574767)) (node (node (lf 88521290514576) (lf 15301640197) (lf 88521290514576) (lf 88521290514576)) (lf 105015911276699) (lf 122609976533143) (lf 8389615707)))) (node (node (node (node (lf 1597575) (lf 1720444884831944766) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 12080701492) (lf 15235113123) (lf 15235113123)) (lf 8389107757) (lf 1117012018828214424)) (node (node (lf 1695919) (lf 3375385) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 126454038577176) (lf 101716168319113) (lf 101716168319113)) (lf 14161600707) (lf 6778806307)) (node (node (lf 84023517438318590189256710) (lf 3293509) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (lf 972888033719779464) (lf 13282196226605524254760)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 11437260579116744491030) (lf 6107619411) (lf 140203773452463))) (node (node (node (lf 188423) (lf 141304291885304) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022027194524) (lf 1024091)) (node (node (lf 1812127763) (lf 3227943) (lf 1812127763) (lf 1812127763)) (node (lf 12550791339) (lf 138549740404776) (lf 12550791339) (lf 12550791339)) (lf 117111747322053) (lf 7315693605)) (node (node (lf 7896026205551489900678) (lf 3539285) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 663629) (lf 1941613)) (node (node (lf 4228128799) (lf 3506559) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 5704933397) (lf 141303419117745))) (node (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 12215001142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309487) (lf 8523604059)) (node (node (lf 29139004497941) (lf 3260721) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 116560447045686) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 56631493189671)) (node (node (lf 119307280490633) (lf 3539297) (lf 119307280490633) (lf 119307280490633)) (lf 12550824083) (lf 7449731143) (lf 139104396091621)) (node (node (lf 12819095703) (lf 12214255621) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665770) (lf 12617996332616565440534) (lf 1728691))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 16107315312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 175926021685280) (lf 140202699612367)) (node (node (lf 117110136316053) (lf 3440955) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (lf 1646665) (lf 8121098343)) (node (node (lf 120407194837147) (lf 3506545) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 7583965263) (lf 13503521126143398363182)) (node (node (lf 2617548835) (lf 16107044869) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 999917878962077846) (lf 8255135803))))) (node (node (node (node (node (lf 286725) (lf 141304224653501) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 16912523388) (lf 6644097059) (lf 6644097059)) (lf 4094124085) (lf 136903762043081)) (node (node (lf 647199) (lf 3326223) (lf 647199) (lf 647199)) (node (lf 2751782921) (lf 17046683665) (lf 2751782921) (lf 2751782921)) (lf 4765294659) (lf 1004422578034032798)) (node (node (lf 7822230220957683957892) (lf 3375425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (lf 119310502125765) (lf 6912811049)) (node (node (lf 120407194820755) (lf 3506547) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 132505178595529) (lf 140203907735783))) (node (node (node (lf 1089541) (lf 141304358887615) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 13422362631) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 122610245066955)) (node (node (lf 401425) (lf 3522841) (lf 401425) (lf 401425)) (node (lf 828759099802173576) (lf 98967321215016) (lf 828759099802173576) (lf 828759099802173576)) (lf 1613893) (lf 1876195)) (node (node (lf 118207768879251) (lf 3424585) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703081) (lf 125358687682646) (lf 7583703081) (lf 7583703081)) (lf 113813212455107) (lf 15906660523)) (node (node (lf 237589) (lf 3375485) (lf 237589) (lf 237589)) (lf 105015777091735) (lf 14430150867) (lf 7583965233))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 16912449543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341883) (lf 8389353501)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 130307497435301)) (node (node (lf 1261021641035644936) (lf 3490135) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3691405331) (lf 139653278580836) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 68726792429613)) (node (node (lf 4228112407) (lf 1106053) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 117112149942421) (lf 1153054011731607728))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 100617059377319) (lf 14227767313) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 8523603999)) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 131953610063926) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 3457383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387141674136125460) (lf 14966989007) (lf 139104127590605)) (node (node (lf 2214846489) (lf 13422862408) (lf 2214846489) (lf 2214846489)) (lf 105016045559987) (lf 122610110882003) (lf 17181909208)))) (node (node (node (node (lf 548899) (lf 16980476092) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1105937) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 119311307448473)) (node (node (lf 1433745) (lf 3227925) (lf 1433745) (lf 1433745)) (node (lf 10920688686960707141640) (lf 100065759117336) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644359235) (lf 778321)) (node (node (lf 47830433718291) (lf 3506497) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 136352864600136) (lf 11745452199) (lf 11745452199)) (lf 119310502125705) (lf 8121000009)) (node (node (lf 981871590655615122) (lf 3408249) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680279) (lf 1080978823360086160) (lf 140203907735727))) (node (node (node (lf 565253) (lf 140754603065534) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 14362001415) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 122060489244874)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 1342097980676988962) (lf 116559507521576) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 97926681079912863791333380) (lf 15504007363)) (node (node (lf 100615985488019) (lf 3178833) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 138552827412566) (lf 132503030849705) (lf 132503030849705)) (lf 14698520779) (lf 16040681643)) (node (node (lf 10805813397) (lf 3506557) (lf 10805813397) (lf 10805813397)) (lf 105015642742935) (lf 14698602707) (lf 132507192107185))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 10200743953) (lf 30239321546787) (lf 30239321546787)) (lf 8523341871) (lf 1024077)) (node (node (lf 12013723795) (lf 3244331) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 119307280507029) (lf 3342685) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 139653412798566) (lf 12550840499) (lf 12550840499)) (lf 1062963875027697860) (lf 16175177933)) (node (node (lf 10805829787) (lf 1187973) (lf 10805829787) (lf 10805829787)) (lf 833265998702641304) (lf 972894631594852500) (lf 1007667))) (node (node (node (lf 1417349) (lf 3326217) (lf 1417349) (lf 1417349)) (node (lf 127005338427555) (lf 14630469649) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196298398) (lf 69825364451407)) (node (node (lf 99516071190675) (lf 3408183) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 127008761233574)) (node (node (lf 50031738724379) (lf 3211631) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447603) (lf 16040714443) (lf 69826572574823)) (node (node (lf 270365) (lf 14362386518) (lf 270365) (lf 270365)) (lf 103916399648923) (lf 122610110881943) (lf 140754200232120)))) (node (node (node (node (lf 1597573) (lf 69826438225983) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 11274616839) (lf 12013854883) (lf 12013854883)) (lf 4094074925) (lf 977398781112287384)) (node (node (lf 1695879) (lf 3211543) (lf 1695879) (lf 1695879)) (node (lf 101716705222823) (lf 117657945423896) (lf 101716705222823) (lf 101716705222823)) (lf 14161584323) (lf 1859683)) (node (node (lf 47832446984211) (lf 3178821) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (lf 119311039013001) (lf 8121098281)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 1396149973036711958) (lf 6107603027) (lf 17114718415))) (node (node (node (lf 1613957) (lf 141304359002353) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913260) (lf 999919527894007962)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 12550774955) (lf 126455112319016) (lf 12550774955) (lf 12550774955)) (lf 117111747289283) (lf 1876069)) (node (node (lf 6715326495144419672198) (lf 3391829) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026295952) (lf 131956025983066) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14698504387) (lf 130857723052202)) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (lf 855785096552431766) (lf 14698569875) (lf 141303419347153))) (node (node (node (lf 7379382255801213173892) (lf 3326211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 12080021521) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 12839492371139302883356)) (node (node (lf 1220629) (lf 3178801) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 47834057990211) (lf 6912794663)) (node (node (lf 119309428007063) (lf 3440993) (lf 119309428007063) (lf 119309428007063)) (node (lf 12282388643) (lf 138555109113976) (lf 12282388643) (lf 12282388643)) (lf 7449747535) (lf 15906676909)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 1116994424494424216) (lf 52232641470487) (lf 1666398938913718322))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 8486285992611741450374) (lf 15435874321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228358177) (lf 122610245099727)) (node (node (lf 117110136283283) (lf 3522871) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 8486466154191170060422) (lf 8121016421)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995733) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 88521290481808) (lf 15301910628) (lf 88521290481808) (lf 88521290481808)) (lf 105015911211163) (lf 999917878962176198) (lf 8389615675)))) (node (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 12214255623) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107741) (lf 1794139)) (node (node (lf 927837191354318982) (lf 3408153) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 131951596797976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 6913024067)) (node (node (lf 84023517546404981246148614) (lf 3342661) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3288719401) (lf 136353669906516) (lf 3288719401) (lf 3288719401)) (lf 972891882211819656) (lf 16040960227)) (node (node (lf 237595) (lf 3195259) (lf 237595) (lf 237595)) (lf 105015777091763) (lf 5839151171) (lf 9372026984762097385646))) (node (node (node (lf 319495) (lf 141304291885296) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 16107044871) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 745501)) (node (node (lf 3422740499) (lf 3260711) (lf 3422740499) (lf 3422740499)) (node (lf 12550758563) (lf 139649252048936) (lf 12550758563) (lf 12550758563)) (lf 125907840344261) (lf 6778560549)) (node (node (lf 7896026205551422750854) (lf 3359063) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187619) (lf 126459138850916) (lf 3557187619) (lf 3557187619)) (lf 630853) (lf 68727060930661)) (node (node (lf 6375612447) (lf 3539327) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 5704818709) (lf 1153054011731837136))) (node (node (node (lf 630801) (lf 3482023) (lf 630801) (lf 630801)) (node (lf 88859811120685952352403462) (lf 12482723857) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 6376054863)) (node (node (lf 46731190542357) (lf 3309873) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 117659958689846) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 61029808136231)) (node (node (lf 119309428007061) (lf 3309923) (lf 119309428007061) (lf 119309428007061)) (lf 6863008549520194945170) (lf 7449862223) (lf 132507057823949)) (node (node (lf 14966579351) (lf 12214902838) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665754) (lf 1540282755446358038) (lf 15168323762))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 16643981329) (lf 1384489) (lf 1384489)) (lf 1441185969645944864) (lf 140202699612319)) (node (node (lf 117110136348821) (lf 3522875) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 138550948364346) (lf 4228243495) (lf 4228243495)) (lf 4899528713) (lf 7584145481)) (node (node (lf 102814874558611) (lf 3539313) (lf 102814874558611) (lf 102814874558611)) (lf 101716973625493) (lf 5436448841) (lf 16175194343)) (node (node (lf 2885984291) (lf 16107217008) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 999917328870719638) (lf 13946306041455445753914))))) (node (node (node (node (node (lf 155655) (lf 17181941996) (lf 155655) (lf 155655)) (node (lf 3422904355) (lf 17046683653) (lf 3422904355) (lf 3422904355)) (lf 4094124077) (lf 119311441666201)) (node (node (lf 647215) (lf 3424531) (lf 647215) (lf 647215)) (node (lf 3288670245) (lf 17046839422) (lf 3288670245) (lf 3288670245)) (lf 5570601027) (lf 1144036915530088606)) (node (node (lf 7822230220957885309060) (lf 3408193) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (lf 110514274869385) (lf 8121098341)) (node (node (lf 120409073901723) (lf 3539315) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 132505178579145) (lf 132507192058063))) (node (node (node (lf 73733) (lf 141304358756543) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 13422878792) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 122610245066907)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 828759099802157192) (lf 100066832859176) (lf 828759099802157192) (lf 828759099802157192)) (lf 55531042021443) (lf 15369789635)) (node (node (lf 100615985504407) (lf 3457353) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 126458199326806) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13893214411) (lf 15906463915)) (node (node (lf 499741) (lf 3391869) (lf 499741) (lf 499741)) (lf 101717107859607) (lf 14698586323) (lf 13577312605488510795824))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 16912539772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228309039) (lf 696397)) (node (node (lf 12013707411) (lf 3457321) (lf 12013707411) (lf 12013707411)) (node (lf 4094009387) (lf 117659824472116) (lf 4094009387) (lf 4094009387)) (lf 8412670170696942895236) (lf 129757741859012)) (node (node (lf 1261025489527685128) (lf 3539287) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959840803) (lf 131956831289446) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 13429734148748914294828)) (node (node (lf 6375596055) (lf 139269) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 119311307415701) (lf 1153054011597390000))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 127005338443943) (lf 14228267092) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 52232909938767)) (node (node (lf 83418980840616371454885892) (lf 3506485) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218149) (lf 136351656640566) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 130857387704518)) (node (node (lf 7969822190145161576584) (lf 3309929) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387137825643986964) (lf 16040730831) (lf 139104127590573)) (node (node (lf 2214846489) (lf 14227767301) (lf 2214846489) (lf 2214846489)) (lf 105016045559979) (lf 119311441748167) (lf 17181909176)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 1187975) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 136903762026649)) (node (node (lf 1695889) (lf 3277077) (lf 1695889) (lf 1695889)) (node (lf 97318121824421) (lf 102264782405656) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 778273)) (node (node (lf 30238650343447) (lf 3522881) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 138551887888456) (lf 12819226795) (lf 12819226795)) (lf 119311039013061) (lf 8120999977)) (node (node (lf 981886983952629915) (lf 3424633) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307581975) (lf 1080978823225868432) (lf 17114718439))) (node (node (node (lf 1122437) (lf 140754602934462) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 14362402902) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 122060489244826)) (node (node (lf 1712273) (lf 3408159) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 117659019165736) (lf 102816082665643) (lf 102816082665643)) (lf 97926681115943859833552900) (lf 15504007331)) (node (node (lf 118208171532435) (lf 3211601) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 139652339056726) (lf 132503030833321) (lf 132503030833321)) (lf 120410416439491) (lf 15235375275)) (node (node (lf 12684894365) (lf 3539325) (lf 12684894365) (lf 12684894365)) (lf 855785096552530086) (lf 14430134467) (lf 141303419363537))) (node (node (node (lf 79791760605864921497911300) (lf 3260675) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 10201735192) (lf 30239724216359) (lf 30239724216359)) (lf 8523341855) (lf 1024029)) (node (node (lf 14161207443) (lf 3260715) (lf 14161207443) (lf 14161207443)) (node (lf 7315267629) (lf 131953475846196) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 129757741613220)) (node (node (lf 119307817394327) (lf 3318163) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170915) (lf 136355548954736) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 16175177901)) (node (node (lf 10805829783) (lf 10200743941) (lf 10805829783) (lf 10805829783)) (lf 1116994424628740264) (lf 117112082825364) (lf 811091))) (node (node (node (lf 1679493) (lf 3178765) (lf 1679493) (lf 1679493)) (node (lf 127005875298467) (lf 14630920282) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196232862) (lf 69825364451359)) (node (node (lf 117108257235091) (lf 3424567) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 116560715481146) (lf 3288719403) (lf 3288719403)) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (lf 101716973740197) (lf 14966972615) (lf 62129856897103)) (node (node (lf 270361) (lf 14630469637) (lf 270361) (lf 270361)) (lf 103916399583387) (lf 122609976631447) (lf 140754200232120)))) (node (node (node (node (lf 1204359) (lf 1720444884832075870) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 11275395112) (lf 15235080355) (lf 15235080355)) (lf 4094074909) (lf 1117012018962530456)) (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (node (lf 97318121824393) (lf 119856968712216) (lf 97318121824393) (lf 97318121824393)) (lf 15235326147) (lf 6913040483)) (node (node (lf 47832447049751) (lf 3227973) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (lf 972891882211819716) (lf 7583899689)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 1396146124410372118) (lf 5704933443) (lf 17114718383))) (node (node (node (lf 1105927) (lf 141304358969585) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913244) (lf 745557)) (node (node (lf 3422724115) (lf 3162407) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 7895918115861830975622) (lf 3424597) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 129757540335786)) (node (node (lf 2214846491) (lf 3441023) (lf 2214846491) (lf 2214846491)) (lf 855784546461073558) (lf 8043744303020015894674) (lf 141303419347121))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540203047) (lf 12080783412) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 1826911)) (node (node (lf 29138736029715) (lf 3211569) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 61029808365639)) (node (node (lf 119307817394325) (lf 3490145) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282388627) (lf 139654620758136) (lf 12282388627) (lf 12282388627)) (lf 7449731147) (lf 16980484301)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 52232641372183) (lf 1859795))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322021408760414342) (lf 15436226662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4094042145) (lf 140202699612375)) (node (node (lf 99516339658901) (lf 3359035) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 8486466157489772093574) (lf 6913040457)) (node (node (lf 87421711769747) (lf 3457393) (lf 87421711769747) (lf 87421711769747)) (lf 99517816152213) (lf 1712209) (lf 69826438291503)) (node (node (lf 88521156264080) (lf 15435874309) (lf 88521156264080) (lf 88521156264080)) (lf 102816351084699) (lf 999917878962176150) (lf 8523833435)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 12214919222) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 6376087579)) (node (node (lf 1187857) (lf 3424537) (lf 1187857) (lf 1187857)) (node (lf 828759099802173604) (lf 136349643374616) (lf 828759099802173604) (lf 828759099802173604)) (lf 14161633475) (lf 6913024035)) (node (node (lf 84023517546408279781031942) (lf 3227975) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7583703087) (lf 138552693194836) (lf 7583703087) (lf 7583703087)) (lf 972891882211803272) (lf 16040960203)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 101717107957927) (lf 5839151123) (lf 1974385))) (node (node (node (lf 581639) (lf 141304291852528) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 16107233392) (lf 125906229502117) (lf 125906229502117)) (lf 4228341815) (lf 6107603021)) (node (node (lf 5570256915) (lf 3309863) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 100067638165556) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 13134568224772871192612)) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 893005) (lf 68727060930637)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 1531270608053633044) (lf 1153054011731837104))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 12483436602) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 8523604055)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 119858981978166) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3391845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 100949364644900102929465414) (lf 132507057823917)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550600218) (lf 1540278906820018198) (lf 2039929))) (node (node (node (lf 385031) (lf 3244303) (lf 385031) (lf 385031)) (node (lf 26940786663461) (lf 16644186232) (lf 26940786663461) (lf 26940786663461)) (lf 175926021586976) (lf 140202699579599)) (node (node (lf 6641530511650192507012) (lf 3178813) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 5436416009) (lf 7584145449)) (node (node (lf 120407060603027) (lf 3359091) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 7583965261) (lf 17114734831)) (node (node (lf 6644080675) (lf 16643981317) (lf 6644080675) (lf 6644080675)) (lf 846779546229620890) (lf 119311441764553) (lf 2072701))))) (node (node (node (node (node (lf 286739) (lf 140754468831420) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 17046741118) (lf 6644129827) (lf 6644129827)) (lf 4094124061) (lf 136903762043033)) (node (node (lf 9961593105864873607174) (lf 3178773) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 2751766537) (lf 92369177608216) (lf 2751766537) (lf 2751766537)) (lf 6644342851) (lf 1144036915530023070)) (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 126457259802696) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 7584129097)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 941365585509941392) (lf 132507192058031))) (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 14227767303) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 122610245001371)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 15369789603)) (node (node (lf 118208171548823) (lf 3195211) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 131955757547606) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 16040878283)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 105015642841239) (lf 14295916739) (lf 141303419363565))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 17046683655) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228309023) (lf 1024085)) (node (node (lf 14161191059) (lf 3162411) (lf 14161191059) (lf 14161191059)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 129757741858980)) (node (node (lf 1261025489527668744) (lf 3391835) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3959840787) (lf 136354877866086) (lf 3959840787) (lf 3959840787)) (lf 15906513101) (lf 16175177957)) (node (node (lf 6375858207) (lf 1187845) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 118761551708356) (lf 1007715))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 127005875314855) (lf 14362001425) (lf 127005875314855) (lf 127005875314855)) (lf 860289795624386718) (lf 69825364451415)) (node (node (lf 83418980840616371656237060) (lf 3522869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 15906349229) (lf 138550679928886) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 130857387704486)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464594523139899412) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 270367) (lf 14228168788) (lf 270367) (lf 270367)) (lf 105016045559963) (lf 119311441748119) (lf 140754200232120)))) (node (node (node (node (lf 1204357) (lf 69827243663455) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 10200743943) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 136903761928345)) (node (node (lf 1302663) (lf 3326229) (lf 1302663) (lf 1302663)) (node (lf 101716168335525) (lf 109961363914776) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 663585)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 139651399532616) (lf 16040452267) (lf 16040452267)) (lf 114912455598217) (lf 6778593321)) (node (node (lf 981886983818403986) (lf 3449251) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437260579116744491030) (lf 1728595) (lf 16040911055))) (node (node (node (lf 1220741) (lf 140203706269886) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 14630469639) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 122060489179290)) (node (node (lf 1204243) (lf 3178789) (lf 1204243) (lf 1204243)) (node (lf 11745468587) (lf 119858042454056) (lf 11745468587) (lf 11745468587)) (lf 117111478853827) (lf 1859779)) (node (node (lf 118209782145171) (lf 3342673) (lf 118209782145171) (lf 118209782145171)) (node (lf 797232803100295312) (lf 125358956118106) (lf 797232803100295312) (lf 797232803100295312)) (lf 13893198019) (lf 130857723248842)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 855785096552530070) (lf 14430134419) (lf 141303419363505))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540153895) (lf 11274616849) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 8389304397)) (node (node (lf 12013756563) (lf 3309867) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 1892455)) (node (node (lf 101715094462601) (lf 3375457) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170899) (lf 138554572243056) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 16980484325)) (node (node (lf 12819112095) (lf 10201636888) (lf 12819112095) (lf 12819112095)) (lf 1116994424628740248) (lf 118761551593620) (lf 811059))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 127005875364007) (lf 15301640209) (lf 127005875364007) (lf 127005875364007)) (lf 1144019320927797406) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3473719) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 117660227125306) (lf 3288719399) (lf 3288719399)) (lf 7896134315035445444742) (lf 1071983720075411622)) (node (node (lf 50031738707987) (lf 3309935) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740181) (lf 16040714439) (lf 69826572574799)) (node (node (lf 88521357631641) (lf 14630821978) (lf 88521357631641) (lf 88521357631641)) (lf 105015911276715) (lf 118211661586583) (lf 8523849851)))) (node (node (node (node (lf 1335431) (lf 1720444884832075838) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 12080021511) (lf 12013887651) (lf 12013887651)) (lf 8389107765) (lf 1117012018962432152)) (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 101716168335497) (lf 125354526933016) (lf 101716168335497) (lf 101716168335497)) (lf 13624729795) (lf 6778806339)) (node (node (lf 84022336846697872777953286) (lf 3260741) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 936859236700815496) (lf 8120770601)) (node (node (lf 1946378261) (lf 3162491) (lf 1946378261) (lf 1946378261)) (lf 1396149973036613654) (lf 5704933395) (lf 140203773452495))) (node (node (node (lf 73735) (lf 141304224751857) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429847708) (lf 745549)) (node (node (lf 5570207763) (lf 3211559) (lf 5570207763) (lf 5570207763)) (node (lf 11745452195) (lf 136350717116456) (lf 11745452195) (lf 11745452195)) (lf 125908377182403) (lf 7315693637)) (node (node (lf 7896026202252887867526) (lf 3490133) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 138553095848026) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 130857051963562)) (node (node (lf 2214846487) (lf 3473791) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 1744981) (lf 132507057660081))) (node (node (node (lf 237585) (lf 3416479) (lf 237585) (lf 237585)) (node (lf 88858040197222780681601030) (lf 12214255633) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672799) (lf 6376087639)) (node (node (lf 46732801122323) (lf 3244337) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 61029808365607)) (node (node (lf 101715094446217) (lf 3514795) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824099) (lf 139654889193596) (lf 12550824099) (lf 12550824099)) (lf 6375989319) (lf 16980484269)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 94902964506261946789871642) (lf 1540282755446358086) (lf 1859763))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 8486322024707362447494) (lf 16107044881) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 175926021685296) (lf 122610245099679)) (node (node (lf 117108525703317) (lf 3391803) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 131953878499386) (lf 4228243499) (lf 4228243499)) (lf 8486466157489704943750) (lf 6913040425)) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 5436465225) (lf 13503584177088541540398)) (node (node (lf 1335331) (lf 15436128358) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 972895731106496662) (lf 8523833403)))) (node (node (node (node (lf 1597603) (lf 14093884496544365527102) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 12482723847) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 6107586587)) (node (node (lf 139273) (lf 3473689) (lf 139273) (lf 139273)) (node (lf 792726454291169416) (lf 138548666662936) (lf 792726454291169416) (lf 792726454291169416)) (lf 15235375299) (lf 13060754226330580041762)) (node (node (lf 87421443301523) (lf 3342663) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288703017) (lf 139652204838996) (lf 3288703017) (lf 3288703017)) (lf 1663051) (lf 16040960171)) (node (node (lf 270365) (lf 3309947) (lf 270365) (lf 270365)) (lf 101717107957911) (lf 6107586627) (lf 62129856716849))) (node (node (node (lf 1122439) (lf 141304157634800) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 16643981319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341807) (lf 8389353557)) (node (node (lf 82814444134824463330082835) (lf 3375401) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 18143619768341) (lf 3424599) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 68727060930605)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 119311307530437) (lf 1085498367919390896))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 100616656707747) (lf 13422362641) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 6376054815)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 125356540198966) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 131407143526599)) (node (node (lf 7969714099905612644488) (lf 3424613) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 14027448523) (lf 139104396091597)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178115550791936065562) (lf 1540282755446259734) (lf 3080313))) (node (node (node (lf 647175) (lf 3260687) (lf 647175) (lf 647175)) (node (lf 26940786663433) (lf 16912449553) (lf 26940786663433) (lf 26940786663433)) (lf 175925887369248) (lf 140202699579551)) (node (node (lf 7822122132367603810436) (lf 3277117) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 116561655005256) (lf 7449600047) (lf 7449600047)) (lf 12101424440460528091144) (lf 8121016393)) (node (node (lf 120409073885339) (lf 3391859) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 7583965257) (lf 16175194319)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 136903762043093) (lf 8389500989))))))
set_option maxRecDepth 524288 in
private def p2471394 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd942de89d513ca168c2ff85f70b8e172424780f300420d343ed86ad0d4e27d44f88c230dee274245fc9e9020e22fc67785ff13ca333421d8c3d087600ac0148027004a07b4224814713b2226c636885713aa33ce46f893306ca1f442de4ccd8bfe333261eca050c6a30f44f64cef917e1f8a666c9e5004e00940f68147113a216448384790c8e31e62008ccc98b3123c27848bf93d2041c62c88bf0bfe1f844f2843b0c8e28044188a05088611244ee8c7913b122fe4f48107117e28144188a0119de2f9c678c64713c933be33a8cd98c7227b245fcc59038610ec4f48107137e27140118001137a110c224844b13ba276408e835118da0ebc44a83b513aa0efc425824913a221f445f808710c233644d78cdd13ea09b45b885f719db1b843ed4ce9866e0d9262cc9e9020e00ac013802518b217fc30189e513c207b40a3889d113e216442d8953124a191c31a8a0113da20dc2d589f90afe1a4427f8655099617ea62cc027004a31645028831106a28044fc81ed028e227442c890708fa11e4191841713a2308c4ea4c5993d2041c6748c5913c933ae1dd87e898b3009c01281ed028e226443089af0c6a27b42d58c590be933a64f48107004e00945f38655103226bc430889919cf07b40a34ce5884e202a671c18707fd33863ad807499bf1d1c3df4cdd8ee62052461c98f1185336632a866b19b217d245fc029004e009445f88dd051611c41b44cdb8cc2207266cc5ab13d9335e25e86c48ec31d7c3b04b7796ee238266ac35107f1334e63b89e499a3099c3734ccf87761f92666c8091401332e1a8845d07f1332632e8818998f19f43cb8828998b13943724cc384ce309a660cc1b129d32fe0148027004a051c1b48cbd9962226a61dc82b187620b265dc31101352e9e5d389ae99730eec3f34cb79962241265ac8a110ba264c3ef4cb38cc21a442a9c553102932c64d388de8ec31d8403a4caf8fbe32b60a38cab932632a64ab88a0994f12f43644ca589ca17e2651c4b90b8d32864748c9f9362240a64ec8591319326e46988a59332229264cc40108f1325e0ee846e992b20642ad8816992710044044c9186960fe243dc08702e621ec453c99d114d211e043887b108e229c32c8172991f320c46e4c8d8cba3222645c5330c6132263ef8c1d1031321e2eb8559102932163b78814990721844d7881899031fcc3f789dd08ba281263fc3bf0516274263ec42707f131ee1df8c7986a20eba63bc02b004e31c263ac23b0d8d31ce3c9882898e316442de4c6f8b7a2792636c34907760eba635c85b118931a63e988dd136225f2633c67318cb14c43194c638966171a3b2c76500e931863c1882a98bf269c4d24c5d8bfe1fa262dc5ff0fcd2fce015802717e5316632a881898af168c2fb4c558c061f8a629c029004e0cdc1b2839118a32e3c46e4c4f8cb22062626c6550be9312e33b85fa989331144744c47985e0d82622c861188726243ef4c418efa20a261fc5330c65239e42f88e6987b19d44164c3b8cfe1e2c04d4c398b7a30de6168932986b1aa43754c3393aa30c61b28c2f91be30b642b8c2b93161f7a614cc1d0fbd309e1a483b7076130964d3893298470f143f44c21882e2f9260fc76b17ca205a60ec989183726c44d74c198cea17ea60bc84f02e5305642188c70555304e4df802318230d541a9802084b7271400189bd010e096c43e88b9930e22e2607c40307b130363bd86e698170f6447ac86111e930264e389bf08b6116404d4c0786723016014802706c9300e4f08c0189ca2fc25ffc4bd0a392ff63a7880697f718243f14bf9927e263c4da4bf789ca1baa5fac87d123b261c48e46658b32199426b85d697e7164c2de4bf18b4617f42fb4bc78f061f0a466cbc711bd213e455884f119a0aaa5f7c34907760ec25f6c4e50c061bac3ea85f697d725b44664be98672103c1b04be78b4617fc2fa4be5866e26bc4da886110b2237448188ed06c611e409f839297c71b2436385490eba01d25f0c6c90d8e15242604bd98ade2f625efc7990ade026a5eec2bb0e6d2f6e3bd873697b30c5404d4bd7906a20a25eac6ad00412f4e2a1863097a3150c40243eb8fb20fac3164bcf88c2117c04d4bcd8d4e1f6a5e5c789179320cc4144bc7934e262a5e2c11502262df24b1c97712c52f0e1b08bc1843a1b2a5dfc0cb0fb52ef6230867f105d2eee2d487da9773034c1b24bb787f207743164bb5830e18b25d9c11107252ec61278390975f2e9c49d4bad90ae237c1b14bab8d521f6a5d4c77d10552e9e4308930974b218449d85d6972300341138b90974710ac5c64ba18e621cdc173854300e92e7e188821a973b092410e821a973721ec5ccc06110df211c4374b97908200325cac6af0a661cd25c9c00d17230184420899910d92e3e4d888e8971b1d5c3aa8074971714c433c862a97131f5c5b44b87889e205a5c2c73b1707105c4004b8189ca17ca5bfc52d09412df6129825516f700340438845133a21ea5bcc87b010d2dde42c89a896eb1254248872e96e70ef40b24b718b5a16bc0104b6f84c21baa5b6c1290bed2dae2728b6984ce1baa5b3c7d90b4e16a407c802116cb08b41c14b6384761b225b0cacb0df22b325afcb170df22c625adcb5b16bb2cfc5a386f116992d6e5ad8b3b0df22cf25adc6f30e0a2d125acc02f0186069c0c4808900e9) (ReplayFast.packedGroup 6 0x2814693c7830dcd342e1c6810706920ec4133871713a127165d583350fae0d2c4ee811b140a1e0c425c6e7087a154e12483908237113c6644001910627340838001137a27a4302860113c227942a989d902360d241d788950876212c43e838d138a26f43ef8989131a218442c89af120e191c3888a0113f220cc50288171032156c0e2868d010e3266179847c8aa70e34083802b004e00943ef898913162644430885710b626bc49989250b7a191c388858f140227e44198a051a3a195434585530bf530de3ef8c77184a262a5d3c89f071a220c4e68107174e27641a483af087630dc4f487df1316263442b88591266241c63b89e501f205841c081e1193130de083834907620ebc188838d1a16279461b8bf3938e26fc01580270b7a2fcc2c789ed0bee17d433b856d0135342e44189cd020e03e4693816305220e0a5d3c89f071a220c4e68107138e26fc01187df1312262c4308857135e24cc6858c7713ca03e40b18ba71a2301545b3cb670b912e9e44f8883139a041c1c687df1316215c499898910c226bc6858c7713ca03e40b1804f13a21c044fa8ba70e2634444fc4d0b820e00ac01389e91a1627942de8bf30b1e27b42fa86750caa34745024d0b9106342c4e64d279106273408389c7137e008c07c85a302c6172c2fb850500a9227e1c68883139a0f0c4e8889f0fbe262c42b89331a4e27a463b89e50c16344a693c38d110627343028d12913f0e3444189cd078627441dc89d90e2627e438087df13ea26244c5886110ae26bc499889f13d231dc4f280f91a222e9c689c71713c134463b48783140a112440b4ba7974e1c344f84cf184921b9a5d3c9bf00461a8425e86e50d92172c26f82350b52008244fc38d020e00ac01388bf13ca16f444f858f0bed24de386870113e227d435084bd0d92172c11a85a90b4e00821c6cba713fa220c4e6838d126d31be1e387e6926f1f2c3e4802b0052009c46089d506ca239442e87e3126e31ba460c3c70fc90e365d387cb0f9227f444189cd005600a4013838d118227541b288e510ba24dc3f48c6f8c1a31ba460c9fd174e1f2444189cd020e00ac01387e90c1a183c30389e513c227a42de893110c224ec4d788c1140a344c32e85d7103a132c268876913ea314e35486e49183220c4e689fd106233c4500438d93fa2e9c3e58883139a00a401383c707820f244ea89d913a20d9446e88df10c2215c4d788c1120a0e3450287ef0892280462988370492093c4fc89f50d521bac37387690e2a20744f0865d09ca27a2669cc1b13452e9e4fe8ba71106273468889d51a4e27a43f28029004e0f044ec833706ca239442e89370fc618346694d298efa2f5a693c883139a349630387e29a471ce43d24cd983a207c25d3c9fd174e336267dc85711be2fa25d3cd1113aa220c4e68029004e33ec306860f13ca278463b8cf30c8e24dc42b8a0110ba254441b883111ca27e450283690afe2e9c32e84730d21348643089af199133ee3f48d1113aa220c4e68029004e0f041e489d913a20cdc1b288dd11be218442b897d135e2304482838d140a347422485d318a6205c3e98249049e1da434986e713e90e360148025106a27e4191828b071a20c467d84769a3f197468e4cd993fa220c4e689e90c0e33643f44cf3805600a40138cf2981300a40138365180e0cd44ee8c09075d336644189cd0c0e34444ea81070052009c1e089d9066e0d9446e8861135e33645f385f513ca16ac31a89ec99b3195468e8a05106219d466c8a009a3b112440c4d1b8cba332468ccbf90bad345e4c7893e975f2ebc2eb4d15936224ea688c883139a0f1c3f28d11110627341e38d15140a20c450087e919e318346784d15910627341e381071a261fa45d3c60d13ca31dc5d38cc89a2710ec2248c6d13b134464f48883139a343e1e38d0d8c0e1fa2685c0f90b461722684c1e102c930ce3e587c70052009c3fb87ef13ba2804619802b0052109c3ef898b10ae257440587390e9e341e35e89f084b7096c1454d058e922012601c9c700462024402842f085a300a681c5a50fb534062d28cff8d461f6a67ec0f3030e034267dc417140133e6014802719ef0cdc6184cf5847633be3518ccd8e8e1b1a45fc7010e2e22fa640c40907b5154e26584fe8aa315442a94c038ebe01d245fcc0313e9228635089f0913f1c044fa871709ca2782441c89f13fa009c01287df132621744508ce690ab021c42a8882913f041c45f8111113e276464089d50f9600a401380251999320666787cb0052009c0128c8113aa33361b28ccd11bd32066368c81140220dc41889f9140a31b421d8027004a07b432e8147113222744308859135e241c4a9881d08fa1e7e3cf869098ff103c1ed4c798afe1a4244fc107117e04444ec810f113e07b466789d5197e31e420b8cbe913f276444f87e103da00940138147113a2164483889910c226bc63f8c6d075e27541a88cbf0806277263fc43b08f23324502883108ba280420489dc913f07b444f4c3d8fae1cc244fc025004e051c44f885b118a227442c8953113221844d789d9005233ac4ea8cbf082e100c50089dd106e20c41a889f9140a197440c8691102a10ec22584710af21dac1d7825b18fd22fe08389e9187a22fa666c8571136339a61ec7cb0f9226fc0158029004e009401181ed028e226c42b88df1266)) (q (ReplayFast.packedGroup 6 0x36b62ed8c45988a24ea6d5c78d105536a668a898890bb250c088843d067e217447883929b4f04442ed4d9b9b360d8a24fc49f0a69369605680ab0efa368e3a487c09b4331441c94d9f8156029c6cec3bf1a61366e68a88dc9b3316cc0c44d97877e0ec26cac4011015364e1e287e49b2307943484d8f84da1bba6c6c26d0dd5362e0f68c789b13110c6274d879066201a6c2c4431b0707b423c490d9066201242fc85f1219360632e88149aff07b45b84d7d83da05026bdc33f072535e61dd834906fd35de05580a7077e0a926bac39104fa11da6b9c59b108535c60888d6f887a0e4a6b6c5950b2e2e4a6b5c34d069e00826b4c8370fc9359e0a28d6591d226c444c4d6388920e5a6b0c43b0769357e00688b7108b26744224d5d83da11fa5cdcb9b010d356e26585dc9ab304442ee4d57859e0b2423f4d5582220e526a9c337072535460f3844708f9353e1e282a49a9b03641b14c7181ba31c26a5c1ed0d21352620184789a8f0ce420183609a8b02b40558833178d2e5e43680609087210c5cb4d4389a2175a6a0c70514f134fe06e836298cf16ac6334d3d810e1de4440894d12dd34ee221881a886b12442a084c6886710d403784329a7308241d283829a6f16943164d358d2a1dec5a34d33819604ca698c267054534be2a385450d8934b63c38d1384d61b9a688cbd10a69216e276885a9a17007c27586e50dd61e1c138495d92ba341c55487091609341e38a8707156133e63c387c299e72c8c3788b2499b31e0c53a4c57808201142fd8a2c98731c3c5a1495d92ba2cf261bc0310066278c3818c138e1e300e4fb89f317e71a843644b718092051a5b3cb2d0bfe2c7a4aecb090e1e2ad249bc92512672c1c3878ab2924b1bd437b8aa891bf16ac31548c58bea141c2fd48a189c61b92238c7d50b95000623889d1071a000468948578c02315a000c47113a20e3400088a113aa00ac01480270fbe1c4c4c589f910ae237c4ae836906ca100420b87cf1402201c39c87591a0d22fe3bd86e491430e3423889d11106273445089e9186e279430580f9137e008c49b48a191062734302847113a20e3408388bf0e1a1c4c38089e513e227e44fa86a109ca1f7c372898b0f0e215c4998bf288e30e3445089d519f2276444189cd077a0e3445089d508e227840838029004e1f7c37f898b13ea215c13388df07620cd41b248a1910627341e188a113d211c44f0838d186e279407c8c3713ca1bfc4fa88c50e1627c2462c9bf00461a8411d83830d920d3c1a684b7004122861c688c513aa2dc423889e119f224944ec86ff13ea099c45048c5871a220c4e688c50c02279423889e10002191c3888a01180627e2462c8c513aa0e345b8810719f224944ec8c130bed24961c6847113c2041c67c86ff124a2762462cb67071a279423881070056009c46285f70b1e30e25b3cb71110627344df802301f22d9a5b8c38d110627341e18d0a88e30e3466c89e911062734238860b186e2792238c883139a013c0838b7113aa33cc0b2816303560e344e381f119f2025c3ef89d9132a239c2384cf3871a220c67989cc99b3271c0838883139a18140278d1102ca058c0d5802316e234b408185af19b217d2696c883139a013c6888883139a041c30281650b4617d40e881630356271c0f84d11910627341c68b711a172754679c3bd186733e44ec4c318fea34725b8c883139a30c43058b709863220c4e68107009e0f0c0b180f916e327945b889e9186e0e325b8c883139a041c02783c30c0a058c07c81650356271c4df80231862146c28c85f70bf215143ea85ad16e2158c2c484c7045a2f8a618c883139a041c02783c30c0a058c075816503560e344e389bf0046139426e8c3113ea00840e886f30df208b42fa89f113f21f545f14c31938e26fc01184e109ba026c010822d04ba0a82609c9bf00461f645b88c0984be0ec2492c9f504ce13ac60983b0918b278437f89f509d62784011870b13e21a8411d8be091431c2c45086ea84b725dc4924001871a00a4013800113aa096c3e58c3084b70e3400089d504b627946168cf290b71e14372425b84b60e3400089d519f227640838029004e216c4f487df1312262c4308857135e237c1b28c07066a27741d7843b08ba3324502485b871a00044ea8cf913b2220c4e681070c02168c2fb85f50ada30bc238c1071811096e1c6800113aa33e44ec8883139a00a40138025077a274461989e90fbe1c4c4c4898b132227e4430885710b624ec4d788df118a0d941b487d1082e28044198a050cba332440a85d70386112c23887010ab2096a619c38d020e22fa000c38d11062734015802700021f2468587df1316215c49985bd13ca182c4f08c330e221bfc5028d2d13f1342e00087c9071a220c4e68107138e26fc015802700461f7c4c58857126616f44f280f91866281468581630b9e34441c68883139a12f402789f10e1a2742685c7c90056009c1c687df1316215c49985bd13ca220c4e683c31a1627444fc87011a5b20cc4fa8a010fe21fcc4f689dd0b4a34ae1a58baa9a170e3444189cd07861c4c4e84ba784921bba4e2c26d0761227e26586ee80032e9c44f838d110627344df802300021f7c4c4898b10c2215c47489af126631dc4f280f90c16278438889f90dfe27d468589d9138a1f543ec85a90b4e0e0c0108d1f0412) (q (ReplayFast.packedGroup 6 0x1baa791ccc10d213c4678887de9e4326543ef4f1f8e3e1b1a78ecc291b013c6e39286309e330d84470c98f11c13c5e32e8efc9e2b12ec3664f138ea21cbc2a086c49e2326944c54f0f83ae0fe2786c74b0e9a01d2785c2b307ed21e643c80869e131b6c1c842fd85fe0bf41c84f0788ae107e331881881b3036420f83629e0b068c1b1487580c2253443a4f038cce3c062cc85d69dff18e45894efd866e04441ca8dbb0bbd3bee3f788009df31a5458a4845908a003248cc94d123121be030886f11a930f661e83f6922b261c48a4ef78ed21dac58b84e518a53bd617882ef07213bce15c83f69de310041fb4eef8fa2369a3f5c60f0fd53bb610582449dd7013c0ae4ee98f1a1b9a773c4cb0a353b96109821107ed3b8e35186c69dc3132c3724edf8d521b9a76ec04f0c1e059276dc11115213b665fc8da6934b269c4d288009daf183c3f44ed58f1a20ba769c76918a53b4615d83f69d9f13742fb4ecd89621b12765c4dd0be53b2633a882e9d8f22640a24ec58b322c4a761c4bb0d893b061ff83f703522e8275fc74f0e613af639c873099c31d746704ebb8f1a2c5a75cc26707593ade19f844f07b53ad613683b49d6716944048d371d6318ac17381a917a201d2757c6a109c61baa235c1d903ba2f9a234c46b012a11a264fcc9f12753ab633888189b1b1ab46c64eab8646110c23b4ea989de15842b787be9d4f116c5ec4ea58f96311a750c2990a393a5e32d86910a9e175a747c07100e610c2721c1dd08d939061c1837f035e03fa5f0cbe11b0f00cc3644c3b8a8e161a5e7cbcf18760104021808f012228645f78e431c821d246c34e43906a2ea26d2c33f1a2310f41c84c3b9d42369441a8c3b1a220c1c3c588351b4a3a8462a8e9692ff25fc3e94d119b4a3a8404d867f1a51315e11786c6979f3a3c750883518aa36942e8835d1a2219d42d5882d1052315c5e7878b013611940ec8e429d1f3a846d288350f0639243f1882b0cfe17a43768cbb808632ea688cea11b4a20d43a4877d1b0e20ac74783e5179e1ccc00c8d109d471e2c22f882a9d4319f45e54e9f86561e2c3e14e9d805e00cc2e54e9b8b5618b274cc2df08613a3e2008da5106a20a4415867d0cfe1f943f185ff0c0e180c74783bf08ce0c1c74bc7bd0f861d7c2c34e8f86ba0f2c1c484631d1e026c19c8a25142a28a4508804903da03740a38e95997a0d8a749c339066e2b52748c5a30bfe17226d2c8351b493a3e5108ad501363a36232867f10593a2e520809a9d1307642fd4e439c8617ea743c1a90c6121e64cc88789d0b2cd43048b029b731f4c6dc85d69d0700bc01985cc92d320fc414486d80c21de4436899912d139e60af84cb1cf13a06111841306760d8273fc087022e21fc4b688969cfb10ec4174e7b86720d8273cc1070bb939de22e83b49ceb20c44144e73906a1f8a6c0c7ef1b0135ae4e58a0d1ad5337e05680ab0ef6337a738c60917fd24d64c789349cdf0fd43ed4e6d9062384a4afc98f12bd39ae4da889d931e2272734c72d0c65248e4c789229c1317f47044e67935223b41c948f3921e23ca732c72d07fd398e2248a849cc302240318e5f819e062272ec7db1823272c5068c109cb716ac3ed4e59882e0d8a72bc3490fb539561a887da9ca71da43984e51939628346b587da9c9f0cd45d54e4d87261f2c40b4e4b88922962724c8330f0620a2723c9631281391605680a7141a023428d851d095e13da721c4f1003a007c24d835b0fb5390621384669b4702b40558da29c7f24fc4d44e3d82be293271dc0ad01561ce471cc77b0f7d38de13086e6931b263c4c687de9c6b23b46b14e3388760eb2718c34b19fd38be1a88cfe927f263c49f85d69c5b1c445ff8a6099ab10ec224844319a92ffe05680a717fd25d64bb89749c570d2c3ed4e29869e1f6a713c759015a02ac41b87c49c4b168c2f94e238d422d8a710c443102d387e4d382a711ee0f6270ec76b09a2346440a4e1b8222369c2248dbb072538662138bfc8b6b006c00f85b49c2f100c19c83629c2b0e4c5e2839090fb21f40434e138f1a20a26d1c7691b4538463bd8dd09b6302b40558db09c1f20cc620452189121482706c3371c1731241c9495592ae2552704c5a31701216642c80d311c20d8a703c23b07a138163ec8533172a0fd43194e0385760ffa700c77d107d37fe06983629bfb02a405383c70c1a37a26fdc5991b4d37e639c86c69be702b40558df29bef34544a74c2d985a26926fac7390efa1f026f9c77d0f8537c604680890d1137be0448a0d029203040994ded935a239c1b04deb8f361cba6f4c0f902cd379e3ef8a7c9bcb317c4a84de390761f8a6f0c0a9014e04a41e0816497bb1ac45ee4ddf866e0d826eec43b1055376e07983849bb320cc6d24dd78252215a6eac3cd01f20f42394c72907fd374e3038c6e99ab297466a8a589ba302b405588370f85373e3b488149b9b1aa453a4bf597ea021a6e5c0ad014e1394301851a9b93180c3f44dc781ba0d926e2c4491a3a370e1c88dc1936a23b64c788ec92c3263c4b04dbf8d521cba4d7c749100d218643089af1a3936f60948164974b132c5d24dbb9286255c4784db9927a269c4bf4db7815a029c0468a0d00ce272c27b84c70a2d2f5650689cb0d562f526dac3491b671a843ed4db18f861f143c1875914ea1bcc5384daf8b22) (ReplayFast.packedGroup 6 0x3dc27d3cfa71f53196432e8b209f4f2cb432b8b389f4b0cfc1c84fa3855e1cca7d0c63916693e7e33e867f00313e762b1856d0a353e6e21e8f99881211da7cbc2bb1d8115f62be857917353e5628687be9f2704442ef4f9183ae062a7c7c63916713e365a1870d15753e2e25f86ca9f130c3c189821a9f0f09ac3774f8585763c343984f839e1a1cba7c0c0990ad23dfe39b82db05793df62b6856909413dee02280410bed3de60ed81389eef15b427b4f719ee23dd622188189ee7075c0c44f719a3a2b526c3c0311b0d3dbe22788189edb15c43cd8f6b812a1a227b4c031005e0e0a7b3c6b10d0b0d343ed46818d0a025c3404f658126023c3444f638fe61fbc57e4f618b4e1abc3ed4f5f83b604d27aec7c90f96176c6dd83949eb7076c09d4f598d561b927abc7090e262cfa7aac381070e0d341204055814e01527a9c5a50d4612dc29985cd0e5e0b6c318875116b13d46007801106b53d3e31c8b2e9e9b2a540888adc9e97007c10b85350e6d3d2635786b100413d167768f4513412eee1a78bba9e8f04bc1d74f459002103c7a1c639158d3bb63f887f315e1378616a87309a1718e44a64a49892212cc51a4a2180360d3c5104a45881e1fcc39d8a2d16ee2002520c35b0082010c1d94a3d806200bc1c34a39808a010c3774a358e5e0b6c3b349bf841626fa518ca8907822af2516c22517d128a63788ab2944b2b7c1e08a96944303cc50ec38307020b8c1204a198b4a14cc29584c30b8d285619c8a11844a0d82506c60b0fd1282e21e847694071a8c2d284b713df14cc25049c38c121fa216dc72f05b61cda4dfc2d7047d26c619f843d049e0e444d3cca108ed268631c8af0933f1aac685402193f600824ccc9eb1331265e4f38996931f276c4c749879406261a4c2c9ff1309260e50389829303278c4c0497f93ae25fa4bec9cf12f925de4fb897692db27cc4b6495b93a6256a4abc9df12ad25364f7894c8137272c04d49479396251a4a1c9c9128500fe016803e806b270401a4901804624024cec0311dd9266e1818de080ab00b402a4051805a0142029c02d00a5012e04f804a809b027c026404b806e012a026c0370099026e4e1809a8033006404d4017802e026a00ac0150135008651e8020933328b40104997945200824c7ca1d0041261e5228020930b29040104983949200824c0ca25004125fe50c802092fb28440104977947200824b6ca350041256e50a802092af2884010494d946200824a3ca0d0041250e505802081230244010408f811e0082022c0450041010e0218020807f00fc0104035806a0082480c9bf0041024e049802080830104010406192020182006c901001921ae480886a911f24044474087929a021a428c94d10a121a64a6886890e725b4439485392da214a426c96d1099245e4b6891691b325b446c48bb92da22ea424c987109122c64c388b0912b261c44a488b930e222a433c98710cd1fee4ce87fa924f267449348c9933a2322444c99d111123464cc88d0918f266446348b5933222d2448c999112121fe4c7887e817f263c05f4929934e25fa246c9a70919243e4d3894691ef269c47b4877936221da47dc90f11f5228e48788a29223255c4a1430192ee0c023fdc99b0ff523464cb87fa915b26843fd4885933e1fea3e9c9850fa522064c187d290ff26043e9487792fa1f4a34fc95b0d3d1576494855c891b2444246430191a20c020e4c8ad039102fe44280be810f2204043487390fe021a030c87700c121c6438806090a721cc030400d90a60032428c85100192136426800c909321240064f418d561b12685c0191a152f1601c8bc496fb00ec5be4ea9808a3aa2420c02910813c4e3518f129c8b18247224d3986a634e269dc7f71a75046e3fb811a9dbb0f243f54ea7808a3a9a75ac3531d6936c61e48edc98fb0d2c63e4d2d906636c25efc6ad1a592f6e0228bde823300e408c4b878d522f6a192c0a30649038e01380e281cb009c07244d98fee2e1a114c0290451047601c811c822f00e408b42598076096212bc03b04ad12ae01e84d8805700ac25544ad805612b279fc6ad16dd012e012804a81cf009c0734581814a1602026c0250099038601380e09e7b1fbc5c14f398fde205a776c2d71dd937860558f38987702b461d4d338c0e378262cc04518b12f660208d328b1702b42c544f7808a13da277c04509dd13ce02284f289eb011427a44f1808a13c2262c0330989015601f80548b1b02b42c64587815a161a2c4c0ad0b1103f601780fc820300bc08040ff805e03fa081c02f02050cbe055832e866702ac19941f3815207ca028c03f00a107d605481f480a700fc029493b808a2f62099c041026504d602081348273010409c4137808204da13bc04304ed09c602182708277010409d44c180661302082c02f02090cc60558330848f00c412341f1815207c213ac04304e909e6021827884e7010c13944c78066131a261c0330985132601984c8848b00c4122424180620902121c031048508fe018823e886b00cc21a48e982221f7c4c489b111d224ec79dc397072609243e88d5b9ab61bb2420c6950d361a740068229108226644574f3985aa0cc279bc3511d713cd635187510d8d3cce03984389e6314c43154f2f89da1bba796c5310e5d3cae3de85650f893ca635486ee9e4f16ac2f94f25891e)))) (q (q (ReplayFast.packedGroup 6 0x29ac51789ed0d1a3f0422189051a9141ae32c833920d541b66288a14a0d71a342dc906b1a4a2a52835c22506ca23946548b7118aa2c0a273c5f70bea13ac2738687012a09ca647cc8f1636419e31a8b34991f26d46478659162622743f186070c062a5458180dd0d1a2dc2647d067191e41a68148b2ea0cf26ec42f89b311ee26d447083390886100c1ed8e7b08f20f6423b8c0502d6087c11180a106360aac467863710e941966148d88a0bb2abc827c635155540f632a9005820e2f9a512d03d17ea28945518ac920764012800c5a11091289682e903d17ea3f5419c9065144a400459786590886100c40c89b51376238442f904f06c128967ea9067165e2cfc32c85ff1eea1f9c4da89bb11c223b442f84430806360c23b8e7b144a09f47d250679faa323c19c86550cb22cd42ff87e717ce041c2218a15080623746588b8f120a0e4c6c18add07822a52832c33920ba40f42db8bf51faa2ac455786590886100c40c89b5136626ec47088ed11ee217c1ed83d91b0605ac0b78a870c02419455b870b0de62aa455986a920994196543840306721f9c1e084771cf60d8c55282c91dea0884805506394e628dc5cd50618e2e2c1282ed03d20ba2fd282fc1ed028941767c6903b16a9416e37b8b4aa0b335745058aa107822ba282bc5a30c02415609485f4a0a7167c494505188060d8a825c6010b8d40f681e8bf520522ae45a9904b0e022d22825c6a10e2e1c4c5868b4f1c12300442d904aa09f0a1423b504d9c12300466285712097076c34350498d921b14823c2e5047d41166978586a08704a41d75041881640fe1118360a07b2fd481dc5ff0fc53f3e1918d5c97eb2fd47e7902920732c7431a8b36974b1f7c5d289889fdb3fb45884faf8b7a0d94251821d17e535d619c83d507822b747d78443080626d44dd88e111da217c6ba8e7aa06f213444b503584e240ce00f820917c140c65fc8814a05f18d458b4fcf97ea3f547e7902915a22cac5ab87e30c1a110c2018a9f205b33246c1902b90be26ea813cf6f089e093c81350298e9e2012813cdc11f4940961918476a04726d44d989bb11c223dc42f902186c60f6c6c18479032a02cc0da901f82e6038c44588a8a03b113c1c9501b9366205280cc88701c5405e2b784eea02b369c57150138e9e1b127fec6a10dc93f3e5fa8fa71faa3f3c5a98fb116ad3f3e7ea8fcf15a62b3c7fe8ac49f9f1acc7d38fd506723f3c5aa8a05148e2aec5968b390b321f7c4c58989196224a468a86930bae176c24584031a8e0d8c10e821f0162214434f874f09a21b2c25e8b0ea0231b1c3ac900f8e262d427e7cfa71faa3f3c7d88ab69f9f3e9c7ea8fff136a32747f289bb10be3f3c47b8cb1067216dc22184031b060d8c1ed83d91cf611dc0b5816f03f6088c806c31b2017038c60a8886a01303dc2e750078b4e12dc2504fff9faa3dd27f1c6a10d893aee2b0858697eb3e9c3408fd507aa3aec5fa8ab115922d0c19c8fb1167e3dd44da89bb11c223b442f84430806360c73d8477152e09f43068391144a1f9a5fac68107aa3aec5fa8fa71faa3f8c7ff8aa3200b1c34567500388a611445cd4fff9f4e3f547ff8b55157640066178a149fff323c55b8ffd8fbe34862218d2113112fd67d38fd517ea3f8e5968aad191e2b125facfd517ea3f8c59c4ffb81c621344464ff98c1a3fde1e087e697eb2fd45518fc715a13fd608383ae9fe305bc5c94fc7900a1d243848acc97eb16647ea833917ea2aec7e389291f9d3f1e50989d1067216dc34b86990886100c66489b5136626ec47088f710be0f6c6c1816b02de210c4438fc581c60d8a5facfd517ea3f147e38a15080632c440289050e9211dc7f5c32316a13f1e1128cc9136a238440484011cf52fd619c85991faa2fd47e34fe1911621c27e2cc8f16ad2fd67e28599127a176c2eb8fd517e93f5e21e8ae897eb25447e181c313661a5c34a870f17ea2fec5874bf5807a114440a855917ea12aa7e1c0a501421a4275dcfe11f863eec75d87f9165e2abc5638b37044a3f5c59a84031d493f5e73a8d29062a1e343c98b33166229b42328ff115b929b65368019002a005c4a64ebb9fd63f4c7eb8b1316222b0c58d859906721f7c4c589291d7620a27ebcfd716522ab44f48a6714562c8456282250b263fd27ebcfd70b2218d44f68a2f14d62abc59a82251feb1f7c7e0898a9fe721dc6214ff188063fbe19189b09fd73fac7e9cfd316290036015800d12353fae7f58aab16262c445618b1d0b320ce473a8fc71d771a5475d4feb9fd63fb631a8b209fd7164431a8aaf158e2cdc19c8e751f8e1a543c68b309fd31f7c5944fe7867224a27f2c7df16693f8e5578c8f158d3f864168fc39f863eea7efcfb502e13f7642488a89fb70f043f24fc39faa3f0c7eccac31faf18d45634fd58fee1fe459c4fc39f4e3f0c58f8b15191e2aaa7e1cfc31fa718d45974fd1912a21f27e1c6351f853f3e4d98f749f9b3dbc7e5c92913653f2619c8fc78fa6239c50a4fc5996228527e1cfa71672323c5574fc1867232c449483651cf61a5c34c80df01ae102c4218645172d3efe563865715893ef6589865716213eee576863515e13ee658f8fb78c6a2ce2647c443191e28527dac8a716f13ece2cc85da9f631f7c4c48c1b1ee93ebe7d68f70942b100c50a4fad8fee1fd45784fab8fee) (ReplayFast.packedGroup 6 0x19bc68c8cdc881728942058ad315a22a8c22190691f8e2b22867cacd0ed62b2a834c7f71012100483488191376217c23b8323159a43363ac8804a0d329544eb86550cba41a456250cb83da2a22864c6050bea041c0948d7b1579431e27285faa1871a6434b88449fd719748484eb18d46430a205c339144a3ac42058b571fd62a7c2219086a18b128c36450c18d423ff42758be0a14b084415e509b909206f445481729fd71fdc55c861b1fd62d4c2218d25165633244da89b3137623dc42f908d213541d646e8cb11836332440c8b2b0caa16ac30385f5206e04a4573503791d626cc1c98819189b041c6264feb8fee29fc52187df131632c42218bfda14a351a205ceb10672289420587f7157640dc55080dd17fa32c44828809100a10043a48feb1ab92ff61b18365080208945fe8b42a06f1fdc55d903716aa427c83a50858dee2d0a83acb0f0e1e42ea81bc7f720ea2aea205c40b0672421481b8aa1210f100c84c5037a10a2aec81b8b551506281419c861b0806349459685911fb62ba486090771f8239ec1b1821d01ae421c8628a151685431634990c38e9e1b1a843c403067221fc47c890707b6423484350c188060ce446e8cb1171e23d4482839307b6423423c84770226065418f9086a17f16445965085957640dc5aa8a83148e281419c9085165a164485f8aa101ba100c21f844103da0d8c46e88e5196234544aa89051d2e3574324864510f20c7c5cb50bf957640dc5aa843d1fb62ba285dd0291685421619c8403087a2ba48428aa101ba07b41b188e519522dc462a8b0ea10b181c7fb50379506281419c861b0fbe262c4ca8cb111ee217c83b8fc108060d8c06b9085206e42340b983daa06f1f7c4c58cb106722a0c5238a0508060d8c06e80d71a8e087c7e089891a2a10f421f844121764284596865b0b22176c2eb811709a640da85dc5ab0fbe262c658833908060d8c06e8aa1087a2ba485d90bd8e2e2c3a85dc12921661c045a550b986a60d544c150b7825242ca85ac5ab216209b42fd8673210542ce30284e50bed42c613684ed210542be1ed81690c5942b61538730a1530be45cd50a58fbe262460d88190cc2198c40b898b196241dc47b8c250446087c1128029067219147ff8d6d10ea2de4494877505f21a7c24383d906be16f2850cfff16f1201e19c8a3f14f6201c46e8b8f11ea0e4c7e880b907b5201e19c907706c6035c51f8a7b1fa2201c4754fd187260bf47e88118900f23dc1ed887b07b1102e2058807214242a440990a5120e202420090ab8d1a11e2854c40b214242944da8f74a143423c11283d51eea195432e90a921422012854c06300ca428e2188808a1431d3c85090691645423e8518453211d428e30d90a2900f201c71089b5214b23846a348079c42102c85286610cc6110c4da88e120ee089430d88071376217c201847908ee02841918fb514661d6451d4807936a238483b89b311ee088c10f83390c36201c200836307b60f6406b817311562fac4dd885f08ee0c6c15550a5902a26ec42f90a508a64232853c645182a2e5a852c61b08162054851c9b5136623dc4dd885f213542863a789f2a13f183c3f1509d8c06147284dc8e120ee0ce4221840308ee39ec1b183db07b20c6c18f821f01ae305a205ca5113a6102c32a865d20d22ab284cc0dd1b06425e65b8362a12b2e34844c6b105621cc2205c443103226ec42f89b311ee26d4470840308862744527861b1cf642342059088a127110c8448818a12316442ed508f9376217c846c40303ce11e2205c40b06720b0c22183d8a11704445435089936a238483b89b311ee0ce4221840307b60d8c059908782e64216455864510a541e62c8887ea0ef0ce4206904181be0d8a7dac9bb10be26cc47b89b511c20ce4221840307b60f641b18477016605cc1768fb49d6328941ea8eb10fee2a1455d8b57163e2fd483b4eb1944a4104758907916ad420e00c8015008541e655c8b530c3641e2823c6c90d8a08248235081914e232415583df20ff02cc0b94ccd8d42333283ec6a30ea61b2a83dc6a10d8d41e658e84432042332440c8b2b0caa1c0438b8b491c122c32758ceb1157641de5aa9075900a1c34811c74f16853ac67588b1b1556289c53190230cc61984839c7df20bb262c4ca8cb111ee217c759c3390886100c82e4eb19d6220142d28e8320e23dd432a8eb314fa1c343a78a70a0e3186c8104eb1956e30a42d28e8314a23ac432a8f74a083289430d9041163a2d5c838865d20762caa838cf75204326ec42f89b311ee26d447083390886100c810506f9296194a820c3d520822a145fa8b1ea083410453289e72046195432e8b1120d316ac758487b85f221ea82ec36307b611dc6c184790166065418d80e3111621f2758c809100a3ac431650238672186c22184032046206280fc0b3203d41061ea904117eb20143a78bf4a083202440282e707aa018c2184e879f620f6a5fac809100a0b9c2d28e831d662fd40d7807517a218c40618f7297eb0b9c2d28e830b9217343048549098601d42488e86944b28945fa8fd89f6323ec4dd4bf5944a2fd47dc4c8f8e9e1b2a5faca2517ea3f5482e8c8f1f62196459b870d20d13ffe324864517313f0619c9040991f40e47ea8c8f1ffe19645898b351f8241a2835c76b09b135b610f82231ad93f0683582250cb2)) (q (ReplayFast.packedGroup 6 0x5ca890c77515961c5c7048ac0a23b294c50b89d508a22de45cc841110021ce4881510b8c164392881c70d0e021c5c5648acb1a4a2b027a2c53f0b0d36862048d829aeb295400a8019002e25fa48acfa51579079620581e5122a3e3a273c5a302520ecc1d7835306aa139c520491583ca102c48a8639155d34963508cd6922b07941ea840b1ec6110c326863913da28bc53591030fbe2cd448a88dd11ce306c4d6910b1031245631c8a6b145e27b4326907f0672103c1ea8e7b1f82087c48a8a95221e20644d98c5f11ee3d141ed83d90a7a368248ac639122a268c60d8cc91a4a2c8248ac60d0c7229ac51789ed0c9a442c6ba87e6890b2e6443889150909434e2d185caa0ff18e465fc6471625248e66988188d6f2c5c3b58b1883cb434c65f8b1f0b4a2aec5418a050c360ce4205840f07aa3d8c35b864d223a2d5449188dd11ca239c5c788f5195226b41ed83d910020b1c32588531156447c1c98ae91ff22a843f18609161e01240a2814303ca41fa88fc1bd017205ca491cb1f223a248c5aa51178c963682491c40f06720d8c06983d51ec619345418a47140a192c74885c90b9a2cb4306860909462a8458780d50092438c2cd84cd12463f0443a88cf1cf6087c19c83db07b2445c86d511d985e103c19c836301a63f0458f870d16860f547b1864d15062814325898d0b9a21c447c84bd11160f6c3ef8b0f21b602cc4c981bd036a038c654804902891ade8698cbf0c36102c20783d51ec61adc4d489a311ea192c326833911c22aec73d821f1f822a0c502911d10ea0f7c467911a8d6f2c7c55d85a5217a2d5430d840f07aa3d8c32688010c961ce488f88e311ba239412d8d1519521adc15f874316861a8c363823f041a1f6a35bcb1f1506291c5028b9910e224548908aa10fc62d9c3048b0f0092449c21f8485a2462de426791250bae1adc24284aca24f070c0dc8144a24b15dc26784fea247071c32d8b78a24318347fb8fd6a23f2a0c5238a05067239ec7e08363043e21d406988cf1d2217242e68b2d0c1a18242518aa1161e035402490e30b36133488d911d07be248e47c89231a2e13fc34585d6a23b06fc86d50bd985e103c58f870d16860ce41b180d30b9a12f485e511b85ee0aaa88cc8a702e5445647088f8a15330bc1b14cbfa1a6186c20583d51ec6110c65f90a91555444e30687e6a20b005c4ad50a993a2293c19c840f0c9a42a440c89b51366238447b8e7b06c60f6c1ec82c303f602cc325887510a6233c455911702e542a63268a13149e0ce420786630cc242a44d489a311c223d460d836307b60f6440b80b310f542a632e8aad0cc2198c3268a1313a2293c20788010c9642a43ef903b156d42a619c898b131232c447b8c1b1cf60f6440b82d1215132fe1ea8f63197d43e605980e2a1d7005c4c24e9595ca43e454e4cbfa20a169430d8339081e1934875911b1817193419c840f1002192c6058cbf103226d44d989b911c223dc4aa8c051cf60f6c1ec821f1f86368643a911c997f1f7419c840f0cba32fc6d08e9514ae299c2ff8e91206e034c5d64da1871a30146d089d89d2b198c20788011816192c32683392216214c0028039143622ac1c9817311d623dc1ed4cbf8d1a197432a8339081e32fc889809f14ce415c7488be71496034c0838e950289444e346865d0cc6195420788011816192c32683392216214c0028039006e28ac455905702e6283c1ed8145113a23e2875c61b0672103c88a911b0c360ce420788010c96302c87591132231447686d88cf222d444e8898c3313f9445630d8339081e445488dc9a91346238447a8c1b1cf63f041b183db07b2205c40c821f01660be43318c16a22b186c19c840f1002192c60590eb222a446640c89b51366238447b8c051cf60f6c1ec8b97043e436c463911781020aaa88ac40f0caa19743469113197f32fc4f490571399444e881910b22131f7c51f5105a20a442456c864d2223298c4f2861b0672103c8888819136a26cc47088ed11ee0e4c1ed81bd0c96436a888ca2714c6279430d83390cba442c8878b1118be2a442d58607206d44265138a6313ca186c884864d220e443e33086630672103c88589a91346238447a8c1b06c60f6c1ec8817221b035443d510b8cc2198c19c840f1002192c6058b9910ea2de44b3910b102e26d44d988e111ee436c1ed510b8672103c17c877107b21d1447c88e11459302e19c8c0aa213298c4f28339081e442432e8cc9136a238468b8fc106c6193487e864b1fc33f8407151098712186c8788655220f408440c510594c6279430d8b1b0fbe440e19c840f1316262465888f7183619341ed88190c96198c86d510183f60b0c15550ff8caa197482b8aaca1fb02c42ce85daa1f715dc34850f98caa197482b8b28a1ef034c74850f58bfe183454950f3804e00944418142a1e32b6454890d1162143be25e86cca10342045bc50ed8b4a1722875c339081e29ec531870d0b4a29bc3ef898b19620d8c06985cd097a43a638b8a5ea1cf23946548142a1cb12f42e350e39cf63f04870c21f1725437e2ce80b90bb5437625b85c6a1b70ce47e0836310a602cc4558172a1b332c486bcdff0b9143566178fc0a1a7191c2054c0b9f820b1c60588dca1a316ac3039054909f41a410f884ea0d30ce483b836301ae05ca643c66f190d3f1e2ac85d6944b) (q (ReplayFast.packedGroup 6 0x2c742218403210e2a7c85386590cc6198432e8b37165641d42d591650c0e41dc5738fb509b240dc47b887aa14f110c2018a0114fe1fdc19c8819136a26cc4dd88e111ee217c7e090771cf60f6423b821f0636429a840c3c11a1940362c885d6909f1fdc19c8837109e3bdc2218403064611dc48389051206238447b8c1b06c639ec7e083db1032205c64a8197043e070432c8771145e29ac8404ef79632362631a8b32909f186c6c48ef7136a26cc4dd88f710be45b447087f706722c642218403211a11dc73d83db07b23f0418d884e9def186c3fb83391dee3204331844308060c8c40b84770ee2241c48288e111ee3f041b18e7b07b60f640598197043e305a77bc61b0fee0ce458c8a3b14ee2a6c22184031032332440b8c950caa2c9c2d590d10c0e2b8c81b8cb111ee41dc43d4d899b12454c3fb8ef70886332440b87690ed640344708403210e285473d8b11162e2c5410e90c0a01b241c8a84ef78fee110c6648817210e3bdc5884b818c062e026c4d11d16312d663fb83390b6e2d646c48b370cb2110c2018819136a26cc4dd88e111ee217c73d83631f820f641ed915108ee087c0b5816f201934262cc85db0d22041c6844eb39a9a3f045cc4d898b6e3acc6c489b5136626ec470885f22b145b6221916b880640928acc8f70fee0ce4221840308f211dc1b18e7b07b60f647e081eb063602cc8ac4d899d66079400288370fee0ce46c4844308060c8c40c84770caa19647d38907152a2f9c4769057020e0e4c56e4d898fee36245994eb383ca00148a98eb2a21b147436285190a8e42562b085889d6720dc22187f70672206440b8c950cb2198c5178a6b1666100c8a8912d0ee2241c43988e1115635341b180d502e50e7635486e7073a09b43ed8f610b52010a5acc0050b6e186c2218b59228a29fc52185a50b6e1fdc19c88191992325432a8663165617fc5f38107212a2a7c82b8ae7072640dc83a8b8f11ee240c75950958fee20643318c95102e29fc521861b0672100c8a8912d120e241447088f71a9a0d8c88683d896b3110c30d85b70fee2d648a2881696b3001430d85b70fee0f543b4916b228a169474188191992195487a862b1a6e17242e385410922417407b80ed16b206240329095011d45ae30d85b70fee4514896881902d245a632a8d36a2cb195432e9164a2cf18248725165a1a22caa8b1ce9120ba34da8b0d13f0c5500160f2800522bf1ff441c515d897a456e3a386c4a11f222c0715067937e1cd2042c9bf0d8d0016042800518522c6c8338005010a30a455b8b1b0fee423a8a4d11f07b5451e2d983550fb50216002914722922adc59a91530fee29ec51f85b71376217c4d988f7136a238419c8fc10886100c8468eb307b60f6473d8363010a05ac0b79159843e402a8abc6a122ab1d6436351539376217c8a85013897a404a8a8c443229f100c6c1514d8df22aca8a5c56d0d0d45266148004a28f186c2db8005228b1fdc8104f7586a62f32002c7f7000a3dd28a1c90f0c41450682e8630a27f075c318513d86a644ee35887da8a7314e4348513984de1bba874c269075941760d380c301f92ff687487de800b00143fb833907aa195432c905d16a62cd469b8169088644b45fe5133834e1732896c3390806360c1ed912b91ee24125fec659166a169432e8b290caa3a5454e860117fa32c481b505d8fbe262c47b86590caa00143fb833920ba2abc69b8169088644d282ec7df131619843318659000a16dc3fb8443225628bc535905ca25723dc32a87f7067234dc0b4913497fb169474185c91a6e034c0d380c303120d8c0448401171a202a206c339081921ee19c836307b60f6406b81c110f500163fb800517fa3dd2874c99312aa3f0a5fec659145e29ac5578b13166a110c5fe40058fee00147ba48078e9e202a206c40d1e09001619c86550cba001455b8aab155a16ac31681691426274452786610cc61fdc2218817058a263447c42c587c20f6c16282f92141001633086630fee44ac002440b8a7a2e62002c6610cc61fdc205868d0c36001440380a314f6295c3ef844f132a435642f847c900f197433086630fee201c330833921aa1f7c4c5898919622e3c6038fff2266113c50d912c800b1a3432e8655227200145258a670b5604a42fa860521d144e63fb8339165216ac31681690886100c1ed88f5226f240c23c40058c8a1924331861b0fee0ce486a87df131632c447b8c07172e22942218bfd000a05cc89ac40307b5201e572844f09b2100c403513397fa00e401d839914352ff63ef898b19621fdc5fe512f8fbe03744c58cb120a144ae88e840a9a9b0ce42068d4ca23b110c843c339210d41ce44e895299031fdc7ba440b94c6289c8398b1a83cb102c0f28f4303ca102c1ea8f6315a6191c30d911d225626d44d989bb11da317c47b912f157a0cfc2278c812263104440082c707b13206227864d0c96294c4ea8b97114a0cfc1c9911f190144be42f8ac31ff244a4544512d88a611445bc512b83ca102c1ea8f6315a6191c561911d1eea197481d8ac4a03b0cfc80e51298886368288ec1e5159e30a40f28acf08160f547b18ad30c8e2b0c88e8f74a24303c40d8511d95461f7c4c588f718be186c5298a1713aa195433186610cba2b14325864d223a205c8908b79114e2e642088801058e449e1ec83dd068e) (ReplayFast.packedGroup 6 0x23ec4d6517d863a11da8bdc5911555430e5bc90c310ed45e624b856709dd45de3fb845122eb1dc440b47658ec61d9248ac6a3006200cc64744858de22c5a203c03d007217721cec6a1198908ce815881883cb285459740d981b22b4c203848503ca08cc32a86590cba2b1c5628647158617fc7488be722c605243f44233888610243fb8aa3103226cc4dd8c5f10be200432386390e722b0c56385a5073a2b048948a890c1a171c2e480ed01ee29544eb870f0e062b2456586a10d8e12dc25f897f046601d21cec639158e191c56185a5136a23b4221916715920e7437b8aca873b1dec4eb89c30d521b9c1ce82491229079620387fd107607928b9d17122e543a61a990e8a2e719343258b96a2e310448b7c73f1001438e3518cd692e325c43bc440781b22b4c55181e515a2121441b8acd080e195432c865d158e2b142d590e3225b1c5456050e38c0617cc27290bd8dfa2b2a518c1170bb5101e551871508861fdc40c89bb10be2a8c191847d03ce11dc2028407219226dc4ba89b51a2e23b456090bd21c62b0c54484430fee1bf43848acb15923b5c3508a31067e37141c98249020e1bac5f684cb201a2b12871cac106461fdc5298a1713aa1bf43848acb1592270c6928a310e720cfc6e287a5049a15f285ecaa3217a1c2456450c983da11f2242c0d915462b3c38b8484858b0cfc1c98fd101720b12242c0d915822b3c56987df13122e3c60d84851512110c3fb88191992195432c8ac5158e16ac86450db849e3e92242c0d9159e121456187df132a217c4c48c1b15a61fdc5298a1713aa2a8c22181ed1b0a206464a847d080a198c18d90a0a17b1da43b58acb0d521d3c042c0850e6141662e3901189221504261448581b22b3c55184850e1a2b22471c62d20ba1732242c0d9159e2b4c55184850e2e2b02242cacf18521fdc25e90a7158a110c66440d983ca00148088abb20b22d5420783d51ec603645a18a45145a2d4447288e7196232a44aa89ad120a1934400873911c6121455048e39f1e191c58f85a5140e183485e85c701da1bdc5a5877b0d521f6c5ba8731042e28e2242c647163e28143258a830e862e6452381ed1b42357421f844116f212145b386090cb643ec58744858c8e2c7c85e80d30512051a06ccabb20b22d5420783d51ec6036447188dd11ca239c658825b1a2a32a44d689050c9a20043238b1f1f1e169439c8a85140e1214550860d217a171c07680f7096e12fc4c180751aff1a9c11986c6890b191c58f8f8f0b4a459c587864b081e2aec5418a47140a01246bf8b671b42357421f8441063e12126bfc647163e3e3c2d29167161e42f40698d7e81b30364759c647163d03668718abb20b22d5420783390b6e0f547b18a83148e28148b7860d16ce2a8432b865f0cb603643258eb321b62de421f912ca2df103c19c916f06c5438e3fe883b0f3a2aec82c8b5517d20874207833906c6034c2388b0f0b6e3f0435983d51ec62a0c5238a0522de18345b38aa101b20354325887521c6259c2cd84cd0bae24f462f8745100145be06990bda1da3e3a238c609097a11c436450598c8e2c7c7c785a52179404600281e516ae404455d883716a241643848b42a223219c4385059957620dc5a883230806459465889051aba41645508ed72221459620191599cf6452e10e8eb0a28b07b407151378c1a1fa288bc4bd22231c545875011800a2aec5aa8b570e1a2d0c3ef898b1962351c10e86a32021443e06985c8a20f034c85450ff899a2d62878c401100d430606985cca14f168c2fe85c6a12702c408c4bb9843a2ee283ac6010b9141c62d290e4a04317f42e44a0d840e0aaa161c8e106c500161618a0d000a302e3238aaa800b2834161840f000a1fdc19c84430c722abc6058819199219545568be7020e408454390ff154a0e4c5c7868d226d408609e9162981716dc8a24a0d8586001460584430c8e28343fb86391626408432688191992444432a901e941b1fdc31c8a0d1032191c7da87f70c9a18e44f28a27221d28367da83390c9a103c4da89b311c223dc5068be91f820f6c1ec821f222d407e8788b12a0172ddc1b14fb58c8e298a605c2c3081e00143fb83390b6e3ed432c8663088641a4805864d181626a44d188e111ea0d8c80f83daa01719643fb900b181541a62d185a51f4d402e4d6885f1b413ed62db87f7088618e48834d09897a172a5acc59b0bad2836013802906cd213e052857c85eb259c3a242c3800a1fdc19c884f149e284c221840305ea2aac16186550cb2198432e8aaf155a16ac8438a870c0e43442fa8aa5020e40dc1c98cb111ee23cc83b887b1376205a161c2c30c6a2aba161c9d1149e186c19c84030fee110c40c89b311ee0f644dd885f136a238473d908d0586424a273cd1711c2100c19c85910bae437c848887f091606f41038849115241a217ac005109e0f5417a86550cb219745578aad0b4a17fc5f3862d0b92074c064905d01ee062217ac5b7109e07940028ab9088620dc55a89d30fee0f5440c89b5136626e44dd88e11a2e255442f9151150e18345ac8aaf05ea2a941e08a0d00aa2aa42bf8d09155a168c82b84e7025217dc235914a85eb0ce43fb8403088623dc1ed816f02d60f646e28e7b06c60bd40ff82c3201528361e08a0c96b31fdc2db9070909f00143fb833903ca2d644278a4314fe))))) (q (q (q (ReplayFast.packedGroup 6 0x25f26c3c0130022003c2738985066a1f5c6c389f30de61c344fb89d30dce334412489db249f11241c85207a48e004c008800f0efa281c3b48989183638844ab835113b6112479c89870026004400784e7130a1f5c01980310ef625dc3a486f3240d38863fb8e20a49b145c4c0524b8eb21b2a924c77b1989491e0098011001e139c920c7df130928f66c389f2832b00cc01787d9001e004c0088195135f17344cb419580260044007819512fe28f42008417135e261a91dc1dd03ae0fea51ec011001e004c0ca897f09ce261419a8a3d231e25f251ec011001e004c0ca897f147a281c034802f005a479c9208999247605748f4d1e523d207c291dc5eb024e48ec41452418026004400784e7130a0cd4034802f005a1f7c4c48995171e345442f924102ba041c8488655105a10ec1d3839313b549060f084790876479441651e780d200bc0169214947b004c008800f09ce261419a918f139e28f44c7835113be42563fb84430026004400784e7130a0cd44e489c10fbe262c4c48cb111ee306c83b83db102e206464a861d10f528f60098011001e139c4c28335005e00b422487df131226545c7885f072611e431ec10703c205720cac34b069228f44ef89db080242548f38a07248249144f380130022003c27389850fee0cd44e489c100461f7c4c58989132a23dc60d8b8f10be3adc1ec8817192a0e4c23c847703820be40ca82c116f22e64453863d223d49163ec8e82a48742444f552418026004400789db13be00b40188fab136a26ec476885f1f4a11dc124831905360a044ad51e7a12a28f42008069005e00b48f38c4123ca49044e7815d0bd648ba920c0130022003c2738985247f07b491ec47923df263448351e7988227ac84a834913b601a4017802d001e3d6c8f791e7139d48ee3c58789013547be0098011001e139c4c283350222382a84ac34913b60d2c4ef843b089e2ea450344e7a12a275c1a591ef147a139c91d806b00d220dc21b523ba3de1f92273d1ef00260044007802109ce489c4e944e7a12a275c1a489db23de28f41a589df087a10042738335064611dc4d8890713ee23b47d283930492041c91ccbed186d47be84a89d709ce004c008800f078a256c8f792378c0630da91ac6e524671bac3c38270a3df139c8f789e70fae361c4f987e3212a275c0098011001e0f144ad9233106e4832919c0130022003c918c709004148be034802f005a48b60b38163024e07c2915c6970d32210a913c06b005a00c490fc2a1054a0c14198509580260044007921f130e489c41b802109ce1f5c6c389f30e0e26043019094a44f003c0088013243e261c27391ef13ce0cd43eb8d870fc61f944f986030c0e278c4be8c3713a60efc4ed8707244e27ea914cc932131489e5e78a070892426420089aea44b181c911c3c90fcd48865ec809709e1487e27391ef241d48761918a0aa4371b9490cc6eb0f2209c26cdc59101ba366c6d352178cce30c290ac16702c607340f852138e921cba84ac033005a01b428c90950a3948463c9809aa41f191c4f344e78fb23a0c4f3800f0022004c273920d8c8e261a905c4a9094a2e4a904c32312b5481e36589f2a4071e5404d51f58c6a2532273d1f5140e27ac3ec8e8313ce139c4ed85910cba0cd470d89cf00d2004c008800f0c6a253490292030fb23d6c09d81d30c5948163ec81f10396479431644e793d647d4503865d0fb23a0c4f383351382004c0088023001e0d241a8897f13be1fdc2018443199226d44d988f707b20f6c31a84e6a3fb1e3c7bf51fb8ad218c28fac06b00d220c440491f506920d4421851f5906220244f587d91d06279c2c880690026004400789db23f647f41f1882d1eb64794901897d022207b46d391f51289480e017802d00260044007920182be05748ffc60f079230dc4ad51fd9ea20dac8f551fb906220243ec80130022003c32a86571cea20b44a683e3062a47e631691f783aa119a8fac3350026004400788a311e605041c980dd087a275c1a58956a3e710ec8f8c795105547be3ec85ff1d39272e4e580130022003c088839311e224446d390910b32265c5fa894ca3db18d44f351eb90621f928f4c1cf1059479e0ae91e583a207c28f1c65d1f5547863a9875100e9477e1e391dd81f20e028edc4010709476624c856109ed475e26a84d716f54756216842f00e9474e1c991d191e61f4a8e7cbf510122014214842b0a9201d28e3c2e3238d47360bf8630a397123c27b51c98cb63e4a8e3c1a9087147160888aa0a3870e4c5d6cbad11d547061fc82d907fd46fe2048feea37b1f6c06283570089399e22483371cce3cf28ddc7cf06c146e650c8630a36f0eec5f783ad0182116c09a51b588ba0fda8d9c699067621fa5c8c221172122fe35488bea36310743a18800a35f1a6419d8928a35b0eec1d651a9807a2e648d451ab83a604ca8d4c557038e2de28d3c39305f60e528d2c59b099a17728d1c267077e0a828d0c0d5067a0d8a8cfc04f0a313dfe3eb8f7ea33b12e4853519b802e00640205199805e00cc2e751978bee15b462c5195897e1b128c9c0c101f9464688083d8a31f0374854518d8e0a2ac28c5c1fd0451462610e8df8a30f03740a150e7804e00941c68c0521ce27328c2c1452307228c4a251818a7a0bd643a82f49463164406b8a30a2ff1904321900291f7) (ReplayFast.packedGroup 6 0x41c0af86070c0226144f387df13162654658885f06c20d8c23c8477059202c40f392a19ffe224c08c52098026004400788ed11e6241c4ca84772482004c008800f0c0e2f3c91780210792482294fc06903e215f44e7835d00d6004c008800f130e10e4908929f0c02483a94fc57d139e276c19b802f005a004c008800f245e057c083929f1c16261294fc4170afa273c4ed83370026004400783c912b60e4c4768d29120e409401047af8f2e1eba908c9db032a004c008800f087610f44ab83f7242220ba94ec30b0e61080e101929b9172096294cc2b90e6d4a5e18a846ea52b0c3c04d529392ae4a4615c845f07fd4a3e20b8449066e26d44dd88e111da217c1b0839104fa4a3620b8476a1c30cdc22381150725088e11190e0a0831054820528b8632092401680310502481a944c66f099e175a943c1e102bd352621e8d48a4230c3c908528593b6174419b81950026004400781070276074c1c981d9087a4a0e1fc8956a50300bc016800f02c6059c93ec1cd027549e620b918ea45310e41fc51a985720ffa2bec0130022003c2be898513b60d7409e83cf066e00b401881ed0fbe26244c98995171e3454654885f23520e4423e824906320a6c4ad827f028e03749148996a353003c008801313b610f44ab8449140e10ec2be89850fbe262468a8337032a48a44f391a9231e18d44cc8401129a19d41fb85ab0c561cac417522980260044007926d1d0625342c785a313d6489e32b8da68afb003c00880130afa33064d7898696e3196c87d457d801e004c0089279133215f430189e324fe49944f380dd03da276c19b9099080220240098011001e20dc3f08021244e256c1918b7108fa32a4485457d93b6003c009801124f2266493289e724fe0cdc9149099082a104c4188a07106e00840f6927d020e04344e489c100260044011800f0c6a3ffc4a685ab0bee17d42b686550cee026c175857d16f21a446608cdaa453003c009801124f2266493f926513ce276c19b9228a4ff276c0ca806900260044007843b087a11244ab8a07106220ac41686750cfa19fc7c8809b061e0ffa93ec00f0026004493c899924ca279c06e81ed13b60cdc0a0889b113232c45c78363072610042248a0724f720c4404527993b60cdc0ca80690026004400781112352265c936894d0b32195c70d85db140e251441888f3072610ec21e882d1056255c7c8927787fe1c7c40251a993b604440f683371392008c06e85910282226c44c8cb1171e34541b18393234e42442ee86450c92104c8d45275828635941ca5273849e134477e500b971e253a22bd00b1001071622b8393038a20628b7c41d22dd36a622b810d0725342e3ef8da90bb926be0098011001e26bc68552718d461b22937c747006600c4366526d806600bc935c5a50b9923fe42988fea4d313345bd42c58fee113c4e489c100461f7c4c5898911ee306c5c78cc908a6205c64a82c4a4cf199c47889111b4d49962ff8e9d8b463a724e5c9df089e0cfc32e89ca935f004c008800f0c8e26bc2d28996a4c70ae404d52618dda27da92fcd4312ed497608a85da980700cc01887050df2300a8b9c7f322e5361e0098011001e164c2c88d86a49b00cc01680130022003c37d924ca4b710ec32a882ea11b11048465243820e04a492144538fee114c20f4cdb8ede336a92cc1a524af067c23c524b8c0a17d2922c24900d600b401882eb049a0cc4903c29f13a548163b78661102942561f482bc9b0f266433a894c947b102440047af8f32026a273c40f1e2106560098011001e065401084e7130a1f5c3828a3c832b004c008800f09ce261419a8069005e00b46c38a070fbe262c4c48c25171e49144f3920713e642544ed84490726041c92b81952496165c08980b1021226642de89cf094e18d44c0894d0c0a48140af41959b0e281c0ca800f0022004c84a89db0892139c4c287df13122e3c19a839104921f5c01680310496094c4e989f7053e1ebc3735257a40e27cc92289e70026004400784e7130a1f7c4c58cb11312361c50383351392008c2ca869710ee1fdc92b895711aa0d2c7ff925512fd492e6c38a07001e0044009909513b6112427389850fbe26245c78c1b066a27244e080231092211446b92571e0e205c64a82fd16f1425692289e7001e00440098d87140e0d241a8897f13be100c84a5207801e00440099207130e1f5c01980312495495e0098011001e139c4c29207130e1f7c4ca885f13122e3c4c58cb11b0e281c3ce833500621fdc4ab87491dc60d2c1a8880b13e625fc4ed840108920e441b08477044e09f477a8324a4ab089c929c41306c1491e4c7844306a2255a903c7fd1b0e065427388389ea3115417e88169b0f06540098011001e20cc6c389869d7b0ae43984d878fb226be0098011001e191c7418996832b491c6c38a07001e00440098989032a261c903882b1052077427389850fae26bc33c809b1d460c344ef84090fe63af478849af801e00440098d0b130d06560ca92071b0e281c415839b105207744d7867d01363a8c7a8836b101126be0ca92071b0e281c415839b13b610ec19a8b8f072209241c98d15105219540098011001e1f5c4e489c1004627ac0898115135e175c26586ef12ee095412991d6935f1f64019802f002600440078591135d361e903924713122e3c6c3525183da)) (q (ReplayFast.packedGroup 6 0x132c7e286ed08c21eba456c5910fbe262468a89c91382008c850865b0bae475c2698d5f04b10b262098361059211da2bdc2c5009618444ed833713d6004c008800f130a1f7c4f3859113122e3c8708d150bda27244e080230876245c089857b0bae132c7e2897723ae135c42a80130022003c4c287df1316164434e8929241a20343fe863511593f16019802d00260044036800f0a2e191c31a8987129a3f1433d86790f5e026c892c2650dd93f164178e490f2e16222bdc7df132a217c4c58cb1139227042bd491793b60cdc16289eb0fbe262c6588989132a217c68a89c9138242442bdd1231392008c3468fff082612b66ab83608097276c16289eb0026004400789850fbe26245c790e11a2a15f44e783371392270430589e304a211148f2804b000e167408983950bb6177432d84d1253621f2025c5b70fbe264c4aa89891a2a264412d898b196227244e0857b10ca448c5bc804b099e2dc489285d71f8a1c2c29d859b111a245c256457b8b6e22242bd8fc583d611cc7e2457b911216dc4e480130022008c0078f0501c60d8c2098b9924da15ec4a686570d2147964ed800f002600441288445058a27ac4c287df13122e3c870899312aa34542be89cf06ba27244e0802f005a09ec1e691e522462de42678b710c7a177a8f2c35d04f60f3400780130022094421d85b713b626143ef898b19620cdc444924d23ca3c1620a8f04a49b003c009801113b60b144f589850fbe262468a8b8f066e27040118395234a092c422859d0bb6195c904d26d129947964ed82c513d61f7c4c58cb1001e004c00885ed12ae15f44e78337032a01a4017802d020e044c0ae80e303e2072c1b1840107f109460098011001e26148f28250a40f07840f881cf23eb072c8f651e5882a07ac91e4251858a27ac4ed83370fbe26245c7839302260e448708d151392270400980110046003c8f2841324da25342cc86570c6e175c5cc8871099e13345bc8251109147964ed83370fbe26245c78391132a217c8fa45ed93b615f44e780130022003c21e84030bda265c8f2860d130a1f7c4c48995171e217c7d291f5a51611da8f2c00f002600442f68e9da332265a6c3c8310fc517b61ae806b00d20f5421880130022003c2f687df13fe191c93d89868bdb276c201898b196239ec21e8989171e3e94124899510be00b40188477063209f490342c58afa273c4ed80130022003c74e89e723ca181c4c287df132a217c2f689df087a100c1628d490c8e281c0f09209130d17b60098011001e15f44e785ed1d3a279c6c3818523e9361e2be89cf0bda3a744f380130022003c8f28607130a1f7c92681dd08c2281c6c387f51d362532926c5ed06ba276c0ca806b00d20fe4200843924fe1124503867f249a20b293fc57d139e17b474e89e713b60cdc0098011001e479430389850fbe262c658836301ae0d844ca885f13122e3c0d985d11392008c1c9847702320b24951524d8afa273c2f680130022003c8f2809700da18142c3867f105e20cc3c6802112ee13c4926522f832a01ac03480130022003c1fc84390efa1e34418802124fe25da8f6c9db032a004c008800f08f235242009282a3cb15f44e785ed024e3a744f3800f00260044034802d005e057c8f285f50b5647d2869c60121a517b62be89cf0026004400785ed1d3a265a6c3c9891836276c22485d11e0e205c64a92928bdb003c00980110bda281c8f687f5129a16ac4ed844900d207c42be89cf066e00bc016929f245e057c083839311e626546c39240a53f003c008801313b617b4503844900d207c42be89cf066e0d744e489c1005e00b40118607130a1f7c4c4899518362e3c42f8393020e05741e6929f103a198c346866108f211f42098ef521414a7e4ed8449066e26245c783910492265442f85d1005a00c494f929303ce11f4950c319053d4a7e3b487731dbe27da949c9db13122e3c19b82fd131632c4224857d139227040118fd116f2035c7ff921188260d8a8f6c9db0bda281c224857d139e0cdc4e489c100260044011800f23da181c4c287df1312265460d8b8f10be3c1c40c8817192a1a3417e847916f2104c7ff51ed801e004400989db0bda281c224806903e215f44e78337005e00b40af8107072623b447989b5132a206432c894d0b5649042be89cf245e361e0ca80130022003c1e487db12b633fc35489f30dee25da2f6c57d139e48440078013002219d44a685ed0c0247b22f6c1950afa273c03481f1242217b43ed8033005e00b40af85cb020e361c4f351d387f23e4641884389b0f003c0098011242219d44a68d870d2619f404d80691f22276c0ca9293066e10f43fc91d2a4ff1be44c245ed805e00b42f185ed02bd484694f806903e249fc2009211254249ec4ff52a1882a104c2be89cf1d3a279c4ed833706ba00bc01680310fba4a843ef831913122e3c1c98391020e09240ae92a7853e0f3274ec6011d394a863ee85d10afa273c4ed833706ba2724017802d00461f7c4c58989132a30946588b8f10be0e4c23e810703ce057c0ae8605079a278c13d92a1000e165c06b85bd06ca19142538871254b22c411452a19392008c95052a39ffe224a93fd29f00d207c40098011001e482421d927f105a26144198c0398060082904c5d10afa273c4ed8337139200bc01680130022008c00792090726) (q (ReplayFast.packedGroup 6 0x3c00883c712fa04443f08917179e304e48383850802360a5e7c8ed1a2e3cea48bc43b18c11ebe009800f002218f65e78cc08bdb0cfc2bdc9570af633020e5c00f0022004c02589d713b6072c19f89570af6261c8cc920e8afb012c4eb8195005e00c41c2457b832a00bc01884ad884e0e12128c97d02220e5a0e5c04b13ae276c0ca802f002600440078031039610f44ab8385084e33020e5c04b13ae065401780130022003c01881cb11da23cc48389950fbe09420e5c0130022003c0e58907193a49044ed839104920e4c083804b13ae065401780130022003c0188383078a0f1c4ad897d049e04444fb923913310b1641b87e284a327fc1c18385078e10046c1897c8397276c1c981070096275c0ca802f005a004c008800f00620e14200847903c2057c928404b93b6012c50384490396094416289bb10be18f2162c1cb0afa273c016802f13b60cdc16289eb0096281c22482510726041c0af81e121c24a0432e89c91382004c0088023001e347c40e87c90fea0bf431e894d120e242c93688e11a2e32744aa89e70fbe27fc74b83c916f2256c4568ffe84a3072c12882c513d6012c503865d13b611242be89cf00d200bc01680130022003c47888ed1222241c4da8d1f0fea253493689e72122041c2bd815e83970b144f5804b140e19744ed84490afa273c19b89c9138200bc0168023095a17b43ef89ff0c1a183c4f389e30b22072c47588f111da32c44888907136a496484892890c8a0b2440e8107022a2e640ae8b7903c232620e5c9db066e15f44e784ad0096281c128844900d200bc0168393020e05740f081f103961ebc4dd885f23d91ebe03484ad005e15f44e7802d13b60cdc16289eb0096281c2248393020e05740f881cb03c2044c1c890e10bda1f7c4ff860d13ce164430789e304a219740ca89c91382004c0088023001e046c40e895705fa0fe48f68401120e238468b83612512175c0fc92688bdb09444ed804b140e11242be89cf066e01a4017802d131226545c7885f0726041c0ae857b83c247d40f844ad858a27ac0258a070cba276c22483370026004400784ad0af626143ef898918362e3c68a8d1f103a0e443e485ec8af715f44e780130022003c8ff44ad858a27ac0258a070cba276c224857d139e0cdc0088249072223c447688f3122226d44ca8d1f103a1f7c3e4876913fe175c1e484cb18a609d2128c9db0096281c224857d139e0cdc017802d00260044007857b012a07640e7815d04a209241388391079223cc790898484a315ec0e7857d139e00b401781d902be057404a82c513d6276c0258a070892197419b806b0026004400784ad065e0f244c282510fbe182c4c489e718362e3c68a8591103a0e442f6c5d70ed21b6c2659260895b15ec0e7857d139e00b401781d902be12b40ae457b858a012c2be89cf00d200bc016800f03e204ec237815f02ba0c1c18884ad8af612b44f1425193c6276c0258a0708920b14128457b8afa273c1ae802d0062183c95344ad93b6012c5038449058a15f44e784f9095a274c1e4825184a21842256c4f9186d012e162857d139e0d74017802d0026004400785ed12ae012c256857b08c204ec900457b8af60d740078013002217b44ab804b095a15f44e7802f005a245c0af87af02b9245e2bd800f002600442f68957058a0d747ad81d3105a48bc41747af832a01ac03487e1105620b448b81d7245115ee2bd88f112220d740078013002217b44ab804b095a0b144f5857d139e00bc016813b02be0574306860f0fc2279c4f1882b105a16443d7865524bd15ee1ae800f002600442f68957009612b42be89cf13b60654017802d0af6057c0ae860f0fc20f244f1895b1d3a304c415882d07f20fdc2b881d72529304e19b80330062304a74ec35d001e004c00885ed12ae012c256802f0afa273c016857b02ba057c30783c912b6278c3f089db066e01ac0348033006210e46af8c1388760e441278c129abf20ac41685712406245e0ca81d724ed15ee025800f058a27ac1ae806b00d204ec7ad81d9250a3e4441644ad832a01ac03481f1039e072c8e991e88097003c009801100963a740078013002226143ef8989171e265442f804b0c7a15ec48b82c513d616440078013002217b44ab898513b61f7c4c48b8f132a217c025863d087615ec870899312aa34544c58cb10afa273c19b819513922704034802f005a008c083815f03c207c40e58e9707f22de420084ad1ffd18f64ed857d139e0cdc034802f005a0e4c083920702bd15ee4ed857d139e0cdc017802d088a3bd48d3847d020e4a1a025c9db058a27ac0098011001e26143ef899312aa262468a8b8f0afa273c19b835d0096279c2bd827b079a18f46af8445049a0e426afc9db066e0b144f587df131632c44568989171e43844e489c10046428231ec591005e00b432d8e970c7a4242456c413207d15ee162804b0c22279c4ed89eb0026004400789850fbe265442f89891a2a2e3c2f68957066e274c2bd84451dea0e4423b824904aa491420b89f7130e357c32a8e488af7274c4ed8337058a27ac0098011001e26143ef898b1962012c4f3861113122e3c870899510be34542f68957032a01ac01680310af60e4c1c8811304920b2445681f904a60d844fb8401082e261c14f8d5f0caa39244cd833108be0fda6afc5910bae) (ReplayFast.packedGroup 6 0xf4c009800f002200cc4fd8647058a261a019c1cb0e1227ca011c1cb13e627240118c2519620d941b487d1082a16f42548d5e805b3da44fb802f0096004c008800f13a60efc4c280311316264c654802c8063004c008800f009600bc1df9240805b274c06e81cb13e627240118c251962053482081e9184a012c13381cb13e600cc01680130022003c01885bd0b221c2c4cc87051302139414f851713f61ec437641e98952129c5cc8865009a339a0a6c0dd039627cc4e480230fa216f425484a7094a05344318b97009a07a40a3520d8826089c1b4520989a2481e2cc86570bad3da60078013002200bc0258f69039627cc1df8fc4a3eb04c48f4c6770be9479e27885faa147041c1da4fc58de626127b4c0130022003c4ad81cb0dee27ca741c43b1059357e252814d172d330609883b4980719bc66e49e78de200824f1cd171fd5277e2cc8e82938315d418c87be829b2704011833d0676210a017c0130022003c6af8985180600bc008800f0026357c4c291e913be004400780131ed225fc2018d5f130a072c4f9802d006210ec3ef870d132a274c42f82a501370c6423b402f806600b40098011001e00bc4cc814d1302278c04d858309c2145a4f1c0130022003c6af91e91309026e025845b08b2026a0a6c0130022003c6af898503961c2c4f9402f8022003c0098d5f130a072c4f9802f0e16278a017ccc113ce004c008800f1abe26143ef89891a2a16440258195005e132c2ee8fc5020e27dc1d783b104de138c22d809a805f17444f3804b006600bc01685170a32160c30a814d02ba041c09292431fd6026c32a8a070f1611644174fc583961bcc4f94e838cce176a6afc011001e004c66089e71d06281c9068f6900d601a441890a31062012c22e8d5e9d071f94007801100263a0c4c381cb13e620dc01091f5139e479c3078fc4a3eb47d44f5865d1982279c2c880130022003c7418987106e00847b4897f01ba07b432492070d2248240a091831fd54826009800f002215fc4c085750cba3da44bf804b032a00cc0168107021e0ebc21d9209120e345c2eb84cb0a2d48260f689c10046360c23e8413063a213a903ccc113ce47d44f58011001e004c7b4897f03da03747418987106e00840258195139227040118953129e256444e8c1b10be0504083810f075e10ec6c1847d19b6104c900c31d214147d6007801100263a0c4c388370026003c0088021039627cc3f486031f8b1c1c4f14e83a41e33060098011001e3a0c3f28fc5106e33027e2c0130022003c0108e832402281c7e2897d24ca27ac0f6865d24da25348fa86910afe46643048980a3eb1664025819512a6253c68b8c1b0bb6474c08391f4a40734144c352018026003c0088e83135e47ac4c351ff889a2e6a8e9c7f50cce2062741c013001e00444c291d312fa00cc01681ed1d0627ac3ef8989132634544aa926d129a166432b85d70d22132c2ba91990a2e185a8fac43b075d3a0e2d18e82a3db20cc41651e9839627cc02581950de61c344fb8eb913a547960838011001e004c2e887df026a3d7c4c481d31a2a40fc69b894ca3a700440078013005e00b48f3860113d61f7c4c48d15029a05740839209207f166432b85da829b012c0ca8069029a07c40e783ae9f8b01a4017802d0c1a48527c8c65510593da60ca8f689eb7012c016803123453cee2c885dc9e4318ac74ec5710e5d32663c98679105d323e0dc81bb1031304e3c686ee93b70c1c19849cb84e60c4c94e4915862209ca423c1ed01ba05023d0c477100215f662f89048af70af439b42fb8876360a128c2fb04a10bbe10081f906c1094617784768397004c0078011135e24544c340db8d46323a025c57d13f6012c93789f28097004c008800f01b626142bd89db0096275c01680310fbe26244ca8b8f10be1e8423b84790632211c4c081cb13d6304c4e582a504920f0c1284c138026004400780db130a2f3e386895a8397072c0098011001e18149284b938686165c49449cb805a00c414f48478026004400780db0e1626123d0c04b13ae0654017803123b518f60588b928afb004c008800f01b626142bd89db0096275c017802d00621f7c4c48995171e217c2be840108ee11e418c832303c207b44e989cf0786057414d810704920e5a2bdc0130022003c4ed804b0af6275a2f6c7a108fd036e02589d713b6004c008800f01b615ee21e857a81b7004c008800f0096275c0ca802f00620e0c1e2895b0396036c91b899881b7004c008800f0096275c0ca802f00620e0c1e2895b01b6008419183c712fa0e1420089db022217b44d3839281b7004c00780110096275c0ca802f00620e0c1e3897d03961f841c289db0c7a281c4d78987084e036c4e589ea81b7012c4eb8195005e00c41c2800f0022004c4d78987084e277c3fb89db067e11241c183c712fa0f144ad8401039627244e092650c06279c4f181ed0092361448389051206227447688f7183605140a38fa5038a0f6c64a88190212036c12688468f5f0444848463d8396065401780310096275c1c187e10c7a10ec5d4463d8026003c00887af0c7a26623d7c013001e00443d7897713b6012c4eb8195005e00c41c183c512b6093c1e3897d02220e5c4768c128bdb004c00780110096275c2f689da8f5f276c0e58195005e00c402589d707061e0c3d789eb0026)))) (q (q (ReplayFast.packedGroup 6 0x20643b4843b1c9629347c98a5918220ed4133870d14a1392e05480a702be03b45ea91e11c954aa605680a717fe146c53284cb188a164432e85d6a54f174436780ad014e023437f928b14c14a8e2c08690a53f04ec94ec5a90b914a5607c85c8a527098414f528b8a36472c28e52878ea212d4397856f09414a162048ad4a5070efc3f25281884e0d2c1fb4915876224541d7527f803a03fa505c43d067e282c89583d8a4ef0aec39a526587060dfc0d79264a4df0d2c1bf926d8846109403a5269869a1a9c1c1837f0d8e1b240d7854924cb0b9c03a52638cba20542eb855909552e7e358871d05ca2e7c5d1526186ae0d644c7525f878a0f1c02847458d6a1d12922c5a32489494635386caa49b16cc33b9247830618b2922c5ff0b8d490e2d985b1131d40062cf9000a4830d2c8ee4fdf8c4206fc0cd8fdea4732024402842b0ec106ee0dd89fea46f0994373523194b2005c00a8019131d48be7048c0103b604ca914c68d2479483e40b8c95191e0bcc5bc51fb95f6344457351e5869e1aa41a68a3906963dfc24b86e4a3c31b9c37284df04da01128ddc6b52375476622784d9174f0e443b48ba6a3ab03cc07d818aa39f16948fd8d36a37b16a42d3897ca33703347af5199949a005c00c801512f9436e19b8390a16b1f641d683b103b204d2858c51d23b2146284ac1af01f9420e7cb83910726093c0888a989f8b2a8c5658abd159a3fbc55f4f97964a436c5774d418706031c5c84d2d9a5a35027c2c321173500b6113802c96b3120c5ac4f8381160224046858f0b4a175c32b8a6c9ef71e34372400f801e473a7b4c00f23a93d96007919a8ecb003c3b24f5b801e4782786c00f23793b0600790b09c83003c8414d5f801e42d2673c00f1f0933860078f968123003c0484c37801e3d92609c00f1f05023e007808e8083003c0204a41801e2902049c00f0125010e007804297c7003c7bd4045801e011251cc00f14712f3e0078ce09747003c7604ba1801e3c325c8c00f1c811d860078760971b003c5f14075801e01d2503c00f174127fe0078b8c93f7003c5d149d7813a271c4e9c0dd03da48340a38fff10ca01324e7c7d90c611bb600787d7008601144e7896d0dda1bac4bb89d30c123f124e9c00f139e010c02287d70dd625dc4b686f513011ece2a484c28ddb003c3768947171a003c37687d90b8e15244e784c30b92011401f81af1012146c00786ed01261ecc2c449cf8e9e1bb24d7c7f50cce205242bc60b02bd206e00787d9135d1bb6007885700421f643eb8041008a201440589cf129a275c418898313a6107437687f50bf6196440d8999136a166468b89ff130227ec2eb49ff801e260c3ec808f0082251c30485c90b8e06bc1b984b900ea07c44bf80fd085236c4002895693f7003c3eb8043008a1344375897693af003c048880b13e6273c3ec87d7012626144eb85cd0e6a27de2a0853493e70b6484a49eb85be0cc24ebcc2f13ad273e007808f1016273c402885700421f5c4e988311042261451c86f912ed275e200833501a60dcc1b1897e93a7003c3ec808f012620f434489af8bfe3dea42bc00f011e01040228093100a202c48688370802260c4c286ed135e273c3448857247e25f24e7c7d90c5a0fac4e4c1a9031126be4c186ed129a1ec63fa865919111bb622492468dd312fc2e6455785ae0af220ec00f083912a63548c12883b1da43b58a3912ed072e1c08385078a09020ddc42f101106560ff8258829b19c4226881c80db12a42528b9080d7003c02180450de625dc034c6a90ef61ba2025c5dd0aae176a018c10f0bb606ec0a0402f801e010c0208335066e0ce44c78e7712ad008e110833b06c9004e088814080231aa43c88ebc801f003c0098011039627cc025802f0046273c1de895b07821c344c24023805e012c01189d70026004400783bb130a072c4f983b7179d00b68d8841d1d49008e00780130022008c4cb813d1ed227dc016898700623274920800f002600444cb81cb13e63d6c4ad9231002600440078f5b12b60b143048c368063241c025819500d201b401882fb076900c60078011002604f40118997005a261c1ae8f6913ee00bc025806b04ce09bc1e9832f006227ec3a4877b106e1ef2036c00f002600440118997032a3da44fb813d005a261c35487db0b4627ac936806d026a025c29a91e513fe00c44fd87490ef61cba034c00f002600440118997032a012c7b489f7027a00b44c386a90fb6168c4f589b524da25341ae802f0802100c4ab806907a6099c0a683b507f207a60e98134829b012c21d845d23a6281a034c00f002600444cb802f23321f84404403383a6062a018c0130022003c7ad8fcf12b500b61ae8f6913ee00bc0168033135200c2019cf6913ee004c008800f193a49040098011001e3d6c4ad8c370c124662018c06b00d20d743fe8439009606540098011001e2e0c79e87f10fe6281c4a6895708ba332c8da8c99030a498a016c1cb13e6012c39c873b13f61dec3548cd10d521dec025806b00260f4c93288bf0dce09bc19787bf1d52141c8cc402381ba072c4f980130022003c0118413241a32c4482898b0062256c18f8d5c804703740e589f3005a08940118905113600bc1ae813d04f60f4c0098011001e00cc3f089af03da261c0a3880908020a2423f4033805a00bc1ae813d04f6) (ReplayFast.packedGroup 6 0x29644eb8a510e72479452a90050112022c046863914da2f543238a650b4a3dcc72851e5844a0cdc20b8ded1e7940163bd86f714e93dce5ea8063003a14cc31587370c6239bc7b94bb997aa39424ebca5917aa02b405580a70116022404689d714f240143b4932f14fa1f0c3df88370e722a045dc8a55078a0a8c99b827923ca18e453687db267316cc2d88946977311245dc89a91e794cde05580a7054a08241515335854a0a8c1048244a65f40143b489d714f220343ee932e986319646185333892e13c2997c0ad01561f0c3df874910714bf62d787daa00b275c53c900514fa30a452c8449011602245ea808d102e3ce440e8e210fea2a0432a865d14ba29b43a48a690b5618ac3168533030e251c15d87310ef64b5e3798a74a00b275c53c8a590892401440b87ef1502480641b8d04a00b275c53c8a59089202ac053808b136a23b468b9005177229541e282a5054608b413c92d714d24ccc9978a64977323b447080ab014e0cdc86d9201266a09245328a69053e2ee4748500591da11240458089011a195432e865914d229b497e8d75066e48041c9900514c94bf62d592fca66b02ac053833721b62ecc1248a4d07920a8a999cdfd149a3bbc5d9532f9a2e1644994d2c10bad4b5e52c86b31b964cbc532920114aa4b1696b8d92a40323b447080ab014e0cdc86d8249053e0a8c10e83c91b8e29324ebc9d70e0a29f24ebc6b326524b144eb8a4d0792181c611931293af4b14359932914ca29642248a09013a271c0f693330cc2198c4eb890708f211f4165920093af1c1c470889d04f629844eb860318462952999c1ed08924ccc4dc89bb12aa217c34887a308f94cce2248bd5011602240468d1d103a1fdc3fa87690ed629745368a750b561b9c3ed86e504c20d642758946a58b1acc9948a6514b229a432e8591258a293470d8da70f964b5668b89b51a3d4b161e492c50c1e4b52994ca59265229842bf932f14d24ccc526860d07924b12999c65d08924cc60f692e9129e1a42997c067248a168c2ff8e910986123c2fb8def0fd14cb613c829aa65329642248bd5015a029c045808900c602343048c231aea146c3f4833709960f24526932914d2168c74880fd265703143ed53298cba2ecc6dd8f929cbb2f5472e4bc18e722f02993cbd50b7e12dc72e532590de0c92991c41726430cdc1b1531f811a019c2d285a90b4e14d45ee8946a63b2f543ed46418c8619045cc4a49896e292298dc01b03114c6640c93178386176a98ac2c917354c4e05480a700c6059c0b280c102054c461e087e8a61f30a479c530d941202744e38f85863a3e12985c24921b54c263a38a70978f02b40558bc6a60f2fbc23753058b621f6a981cbd50ed20212980c4190e7e3c4297fc10f0ce2176a7e3c55b1f8d321e68a8c1b190d2ed62d98bb4a5fb2f5431585331ca139860678e6125f70d5c4a34a3d8fe628f297cc41908ed4bde1a58384a5eb11245d952f38a6618aa978c32308fd4bbe6148816a5db037452652eb99a22942974cc1b171e20643e58bb2a5cf396c53652e58de629f22f6c1ed0bda1a42971c33f1add4b861c180c117214b7e31a8a6c8937126c27852dd819218b296dc2cd08ed4b6605680a7097a145a6e6c18707f92f565ea8a7d0d46373453852d1881e0d8a6e6c6f31b994b3e49685809c9718e45364bd597aa392a66acd15240d2f565ea8cd50c12298437a8dcc99ab1acc5ea80ad014e019c96886a914ea1bd4530860319a936de3f082a299ab36dc24d851697ab1aa43518a7117aa4b3453c4bd59c961f8c41a8a85106e1f549678a650b924b645ea8e3b19a94b6603387d5259e29942e384950d66130c3f18835150a20dc2e48e4525b23354358894699ab2a043f7808b01120194031808d018603b40798a4d1aea10e40f68417170633542be8478a5b31f5405680ab0112023439c87bf0e4e1ac44a380c3018218c434385f4a59f1f8c9678a7925af20dc85452cf8d4629c496792d58e0e2982967c0670b6e1a8c96892cea5a720c485452d1892a131a967c0ad014e1472966c6f114e94b2e0c38630a59309e414f4df5815a02ac6fa52c7892a130a725c6a314e138b624a87b29a8b16647e591d2977f03345df46bb8d7629447258a851c5a35143898a789c5b1f742e88389258a1aec1e685d11c594b0e3238a64a53f2994854c647150138b6540864714ca02a4053808901f24a7c0af46bb811a022c04485d107124b141e18d75066e392c54280a9014e4b0c083815f01a61aec5328e2d1502105c8544e2d9a8a34b453c8e2d14e11aee3ef898b184a32c471e836509461aec10e8bf314e14b1605480a701124aba961ce4b150a02b4053808b011202341e18d75258629e4382871114e229845ff851b14ca132c2c88d0aa58702b405587831a8a1efc5408739082e3c443e48d0b2583132c45f52bf8156029c13383bd05454af61a88f6125771f6c2d48946a57311543b8881c86830d04125924ea513345460d92890ede1f2440a52b787da202a95ac5a721b94ace27786e4a5633b842eb4e3d8152029c2c885bd01a6037471e52af82ce0594060813aa54f1ce43df4e4b9c9629849538a75255b1c2c3888a712557337c53c52a98e9e2a02725d2a7255219745388a75015a029c033851b0a3a132c24784c70fbe262460d8d150bae177c3e48107102a)) (q (ReplayFast.packedGroup 6 0x39ac6644df58bfe18341ba8a711ce22f54044808d0dd613bc00e801f096e04d45f790489bdf195432e8a691d2217fc3f48def17cd37ce22490da9bb30dd453887010e0629f47388a609a5b084c1384c6f84261f6a4ebcf3d1ae90dd669689d7150a31bc4188a8106ea3c32637cc6f150234b43f18d2d1be6293430692c298df275c5428dd914f24cfc6968df3149a2f1e1e487e486eb34b44eb8a85178e4d041b983750e72202c540873b1bea20d453c4375a53e2f1c9a0837525ae29441a58a5d14b2275c5428d2d1be629349a78c6f106220d45408a79081228f42be921ca69f2f1c9a0837525ae29446f98a4d1a5a183c9a7534d892e3dfa9a0cdf3149a34b45e383c7069e4a7c05480a7011205740b3860702752f1e5e38d2d13ae2a1441888090d660194031843106ae0f8c12292d714a21bdc6d58a74978f34b44eb8a8515024d0441a8a790e762f1a9a0ca811bea2f1e046808b011235d469689d7150a1acc032934114ba0d5c12292d714a21bdc5e38a74a5af34b46f98a4d0156029c96b5341882e0cd46968df3149a02ac0538a3d1352238450a836114a2087496bc3c905494a7e6968df3149a1acc05580a7011602240328063011a0f041a4835106a60d546ba8a5d086209149a083a90536294496b88e113524d347fc8809253d4d3669689d7150a20c441a8a8114f24d2e3f98b84a68334b46f98a4d0152029c031816502ba1834081532f8416090247fc8ff08414bae30585c8a5cb0aec3984d2d94fa37cc52689d7150a1bcc38587051a5a1c3453a8a6114f22a0452892bf117e29642728a690d76182c9614f0d97aa3c3260cc5ab18314b4e12f83ac9beb275c542873b1bea29e2786c7db1dd3022c044808d0c8e18e49a08a649be73ba453a89d7150a3c3453c8df3106a4b92966c4d723914af623c847f05e20c92854c7cb011a022c0448d7501a639626f9c9d71be62a12786d2cd1dd33c3477492eb14c2275c542813d0d661e349a54f0d93ae2a143c68ee925d629849978a552152275c54286b317aa02b405380670dca137c263851d25a64af44eb8a8517aa1b9426f8d6b0dce1acc032806304da47841dd8241143a1f941bf80c71e1a20c421b52bd97aa1b9426f8d6b0dce29946e58a690b2204f40458a5904e2044400d8209257a2e444a287e111e620ac21d8396a5a7275c5428ee914ca4cbc52a83c525a61f92997cee914ca4bac53090a913ae2a145ea878d269a29f46e58a690dca16449978a511b3e29640888337072a36ec95e532f93ae2a149a68a7d178f2f1c997534d93ae2a143c68ee925d6298409e86b30fba4d2e5ea80ad014e019c3728cc509be1854263851ca63f0cdc1ca4ee993ae2a143c692eb14c22f547748f7389be1b92774c9d7150a1e3498f8a7d25d629848548bd5011a019c7b98bab0b4a16a429a89470e6e08447744f73866a304452c8f7318920e5298fd2eb14c21acc4eb8a8517aa02b4053808b00ca019c5e386090fc6147428d8831095e1d9c3c687310dce429498f8f0d0b914d0e1a48baaa5d7275c542870b0e0e29f453c8bc7906a2f1a7c1c5a31f0629a296bc08b011202341a483511aea285452e52bd899613942ee8a68a1530924774cbd513ae3ba45424f73820e04446008a689c8b173c2e485a70985384619b8bb29aef007407e49d793ae35dc9a58a689aef35dc5308e451aee298470889d71b3e1bd453a4e458e1e29426bbc5d11c2235dc3b489d7101a3dcc7228d9f17aa270c1dd86e701b209b495e8a5c9ee7275c6bb8e110ed220345ea808b0112023453290a91ee6191c31a8a8114da368c53a87db0b664782854cd9f14ea368c8544e1194fa384496b52c5859a0b4c23f4e1194fa35dc3b48e1113ad43ee16583249c77198487d4e1197aa1c349754d7793ae2f546bb8a7d0e1a1bcc3828a5114ea29e43bd8cd09aef275c9a58a690cba20340458089011a35dc6cf8a511ee61c3c3848a6114f24b146ba8e1114ca4d0c3048815058a26cc5408c5f1c763cf2708c9d71aee367c528870914f2191c7088a80a58b0eec3f289c3106e4a7a6bbc9d726961acc0328a750dee1bc437a8a5114f229841df8d771c8a4cdc53292c504894d2e359806526964d3453e935114ea1bdc52883bf1aee4cdc1225351a69a29f46cf8dcb14a24d3e3878a60a69b2f5438686f30e16294453a8b6b14c14d2e05580a7269629f438686f314a229d41db8d30a6970eec3f4860314c21bd43878a751b3e2942699cd3301160224031808d06a20d541a48a5d1aea03f422190871d2229929a4c1070252211c5265347848e086a9a2c65910294d0e5ea808b011202343fa87db2683169453651ad869246b299ecbd50116022404687f70fea29746e88a6c9c771cec71d8a78a67708241204f7386a20d2406c8a5c9ba30d4472d49d793ae294437b8a7526763dcc6e88a5913ae2944224870f0e12298453c8dcb058a29a430786090cba2934532881d022226d468b90909b471dac53c88371b4537463b4933d1ee6374453c89d7267f1c24528533d93ae294499dc70d14f9479621390058e92202a7b9c9d714a202b40558a811ee6479439d8a79200a1efa8f2c9d714a24794997c70914f14796044808b011a2964540863914da275c52891e514aa3dcc5ea90050e5e14cc6b587db0c8e16945324f7395021acc03280670ece) (q (ReplayFast.packedGroup 6 0x262c52883cd1ada4c4c9764e6394b20dd45388bd51dd2398a981c8a31271398e1ba8a7110c22a04046808b011235ac6ba806714c239c4532833717aa02b40538e63120e18d45369303149a03740f68dc71a92239452e8ca90282044453486031cb614741ac83570962251a981ce63136a0dd4538806714c239c46b5860f26260f24528932d14ea372c3f18a6910622a14224865d103a4aa49814e63811a022c0448d6b1aea0dd4538806714c239c453283370152029c47088ed1bbe0d946e3840101a62934307815f1012041c4188e6307254cb61ba8a711c4e1bf453c532b80ce2984993c3c11dad4a4e3e388149dd308749aa4e5d8156029c04582a3266e09e2728ccb11cf537d625e85cc9adb32c4612808d011602246b58d75141202744e385bd0fa219143248d6d06c9367e2278fa49ad735ac67bccf714c935ae1ba8a7117aa4c9c1ba8a7100ce29845ea808b011202342588d6b0c6a29b43ed9339046a4d52430c8610e72019c530837514e22f543628647097a299267bc37514e2019c53084bd2655337e85185dc99b3006c11a8b9094ab105c6ef40679b3e4ab45ea837514e2336453e86c7043a337c540886100ce26d447087ff0c8e29947288a591bbe295467b8df514a21c0c53a4e5186ea29c49968cdf1502191c53284b71dd23972033ccdf1502336453e8d9f255a4d6441a8a850fde02ac05687bf0ed24cb427c8bd500ce38846c0881714ba29a42248e51252537d666c8a7d06ea29c46cf92ad17aa1b1c11a8cf719be2a049ac8835150a1fbc99684f90116023425b9341128e03cc74885c909de37d413886ea99b3337c6cf92ad015a02ac3ee8cd910721f1266ccd9f255a02b405586ff19b21efa728c4930b4613026fecd9506c1337e1ba8a711b3e389c66f8a7c9b3f0dd4538932d26be12dc95484f917aa01940318d9f101637f436393410fb63944106843106b2251a9a0c5a3268137f69ae8a789b3f29e49ad883b06ea29c4996935f096e2a1427c8d9f0ed21dac53a8dfd0e2229f26fec37514e202347fe903b09dd367e9ad8a8526be29e4540883b0afe367c53e93610fde022c044808d102a26e44aa869103da29346fe92ab1ff235d4528928f14b14d86542865d207629a29afc089011602349968a652552019c27c84c1092218d45368493003e2f540328735057a1f6c1fa89cea6b74aa453c935b26bb1bec53a535ba65a13e45ea808b00ca0234033878d16ea1cbc39884c10a6a16945d58217128e0d6415e5359815a02ac3e2535786ea29c45ea9355a5521b1a9a9c5a30fb54d461b08369067a038a66fc6ff19be29d29a7c5e50fc54d065ea808d0b52169c277894704121baa996c37514e24cae5ea93278d8a4aa61ba92a914e14c761a8845d07594c261ba880714e14bee2ef92d797f23322961c34902520ee41d852bf803603f2956c37526114aa639c886125514a4e72a8a58a1531fbc68f486190c24b0a273c7f309cd37663f9840f08ad275e204921c90c30dd4538808b0112018c0468dd913ae29f467b92ab10c21fc43f98a6d14ba169467f835706b2251c07e8b77896e1732430c37514e2275c53e90a91bb2218477485cd096e1724046808b011233dc6ba8bd50156029c3ed932722d2251c13c8359053e297410e8be916ee2e0a8b4c37514e202ac053822f04260a7a854c9d714fa37649558cf717aa018c07e85a926553c362248be51a3933de1ba8a710156029c6a749d78116022404689d71aea1f7c4c58c5f196233dc8548b829cc31f7c4c58def98be2e0a6f3c66119b933de774886114ea0dd453885cd097a1bfc5304c1181f22ee61e1838293af275c7748bb893af21846ec837514e22f5405580a70116018c00e801f096e169c4eb85c70b9a180407e823b0fb6395c1b7932c93af0dd453884b71bb22f545b1837514e212dc2d385cd0b8e0074430808b0112018c04680fd0c1613d45018e4a90c337641ba8a711e1a218400e84b70b4e388c4eb8c1114fa0234045808906ea29c47118d7517aa1b2410e85c70b9a185c06992bf19ee2962608c0630b8e173430080fc93af491496b486190c23c345ea808d13ae13bc7bd49d79bb23c34608894713ae2f546f78de714f937be9958e909bcf3c349568a609b3f1c4453c4c1186ea29c405580a7045e4a4a4ebcbd5011a16a42d1894709de2dba430cee9150a1fbc6ec808b0112023498e93411aea304400e801f10c229741ad933f1b3e26a44c68a7c90c32a1498e8dd926820d4452c89d71352218464e8def1bcd275e046808b0112275a430c7ef10c2268a608cc111cc229648b48a5d06b24bea8b4c7ef01160224046933f089e268c31c8c1b14da45a440c534186ea29c46b584b71c45353e11d8d4ea67f103c40052d786ea29c404692d70b9a12dc4a384ef1e7d4b5e1ba8a7100c64b5c30685c51c4603f296bc0630fd2308c1e480fca5773a440608be6a557183494fc3c90fd13c366ec837514e22f540458089011a39c425e92d914fa1b2471184df043a08bc6ba89470fbe16a44c58cb117d22974735c3590fb537661ba8a7114a2376453a8e6b14fa1c4c9554e6b94a2376453a837514e239c45308715255537d65ea860d0bfe29340f68df504da39ac60892ba9cd729441ba8a711ce22984526804914d22f54044801d096e169c09a90490b9a31b4069843b028e) (ReplayFast.packedGroup 6 0x1fbc3fa8b36a6db2d3c3f78b50a6d71cd4397830f05794da60318017002a00644ab53638e5e4d8c3995367887a3852444c88911254d96031877d18261ccc41593638d624d8618682bc8377018c0dd8804a6bf159c24b8534a6bb04bc1da535b845e3e229acc01d02694d5e3cc882ea14b074c8525355862a0c34398534983ba4cf29a0c17f07f94cfe29f85470e5d4cf60ea862ca67318d45615337809e0a6a999c8b5115d4cb623284631ae94cae20c832108ed30564ca885f13122e3c4c588f718be1fcc204833f147a29647d283db07b214f40cd8b9704a207fc60a53138f1220a2986c12d011d4c262af8f448733113c19f8398a5db047c04752e781b22afa96cc6f115994b260ee83aea55b3884954ccd314794a1e13082a0a4ef09bc37351f1925226cc40f51d985c60fda5cfc0630a6614ac0bf818700ea2e7c04851d7947a334c64051b798be28f28dac7ef1a3946ae55f833f157945c65799169954e1bdc57a513195e6089455350f1957e10247e250c195ee1cec57950a581920622831c063105a366c4145007957a2a2455f8fab887a36827c3c6f50de22c227b2c063002a3d927c1c647162d3e0637b86f115693dbe2b7872e9e9718ac7a3c55f0a7e1622774c4350c553b9e0f08db09d6f098c1d64e7983e207cc0d5804f02c539c60d784389cc70efc1ff821104e539762c88db90fa6135c26a88f31c29390650a8cb722d538f623191f09c5b11842018afa98e719f46394e27866e044406e81ed176635940a04bad975a2eca6f8c063002e006400a8986898f146428d8545098d372e8438a9e9b470c1c1514d9b83b224ea6b6c04f054535ae18980889a6704c42fa408980c6022267bc0630cfe3e7c00b80152462010c02083b499770cfc8ec4a8184f62a02002c35d0009148e357852297ff0cdc6cd4bd586aa3d1a542c063034e01d2540c80d01b101b6014806c94fb00f48eb4a7986ba036253ac7f32261001640680048a47148c9434a7186a246da524c495149129a63eb8f4a94cb27d48314a6187aa3eaa52ec75b232929663f9917094a315c47c04a4d8fe64cfa518c787246d28363568f8694131fdc7b749f38fee3ada4e3c6b124ed251e1a891b490c30b1c50646bf8d4a401a35dc30b214917be2b393328aaf1afc7164375842e27ca0f4c20b0aad054e06491aa815b018c00b8015003225da055c8a1014d02a606481e8814f018c00a8019002e28e204ecab704ce2d1a046c0ed01a1022e0318cba8113005c7204067963a2d5c7f58b2a80c702744308a81011a022c0448d6b1aea019c530837514e22f5405680a7015229f4738932b14ca293406e80ab150a018c5348dc90c06372c6998e5b267a0efc28e8a7514da29442518da30cb235b480d406381562a141ba8a7100ce29840548a7d1ce2299405680a70b22054c68a865d00c63b9c2eb40ab815229f44308a81106202aa0a9c37514e2019c53080a914fa39c4532808d011602246b58d75013a4cac52680dd10c22a0435d88dd00cb43c41b440638ba20dd45388861150202a453e808d011602246b5806714c239c4532809d17aa01940318d15015620c43f08a851be23fac08386352552201c53686c708620fac67f8bff076102ae1ba8a7110c22a040548a7d1c4e29e4046808b011235ac6ba806714c239c4532809d2656293406e86bb0fca20241df840114a20da41918cb1128d02a667b808d011602246b58d750d76027405480a700ca4d5c50487cb066a1f4419c87df14ba262c4c48993132a32c460d8d151952217c0558a79138e0da406980dd149a28c45348a5902a605741de8a51047e0c8c2f7847e82a72f540458089011a041c0a98feb207e2a14536931d0fb62ffe104933894b3019c53080ad0152029c73c851a9463023404580891ad635d40338a610152029c9a4860502bd02ae4308a8117aa02b4055808b0112023495687c50f7e20cc3b48a85102a197432c92e714d12826046808b011235ac6ba86bb188e271e4308a8108024c224a3c9051ab91aee5ea83751dd229c22f7c1f70b72023404580891ad635d406b83891412271c0f3868d0bae28c426588931b1a211426a8a74813b2184540808d011602246b58d7506ea29c45ea8a59066e398c53e87df131632c404e9355011a022c0448d6b1aea0dd4538821d0d8637f204ec08d011602246b58d7514b2398c53e85ef0fbe26245c7806714c2251c53286bb0c0a29a48708591066e262c6589041132a217c68a837514e22f5450480ad014e02744e386c90d8a145c10e92ad09960d8453c85d7082619147ff865b0d1a4c345bc844508f9251e046808b011235ac6ba8a591cc629f43ef89891a2a262c658833700ce29841ba8a7117aa12f496c86c9099608747c190c106c91aee6b58e63079e2934046808b011235d452c8a7d0fbe262c658833706ea29c45ea80ab014e03746e3821d0d920a942518d6d14a117be7318a7d011a022c0448d6b1aea29640338a6106ea29c405680a70a3a146c5ff84a314ca1f7c4c58c250bde139453486bb027238f22f7ce6306ea29c40338a6117fe02b4053851d09464bb452c808d011602246b58d7514fa1f7c4c58cb10962146c19b80ab0152018c8e58e5d079e17bc0af80d302060d9400d821d259117be5ea81230bde251c8b487daa5db023404580891ad635d453e8a650fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33062328cc0a867105c23c543189da3a9c22c845b274550be6b586ea96d31a845b4542d932650ae4aa8690a85313ac37754279802509609793fca847005400c8982a843076ca0b541f8ae2077418a8016a83b04bc2d785faa8370ec4a0b86eea83316bc2d68982a82f1e443c78f64a82b1e143c38f64a8271f0c3dd82e1065d22c64588870a7df19fc0988465012a3ad437193ef0bf616bc04754118a664daaa07c349076e3ae2a06c4eb09da0054022540b8032005400b8998a81319f4a0054078e262acaa02c7a308fd500e15182a105ba0cc2a00c793105d4ffe1a483b71d6d4ff635686ab00814fee0378240a7f31b9c13780aaa7ef1ecc2e653f58ac213ba9f9c23507054fc63cb87991ec94fbe7cf85ad0bf54fb622e882ea7d71e0419587bea7d3084c106829ea7cf0d3c1a6898284331ccc397821905794f962138ce5070203d43b053e384ce0ec29f0ce91248a06bc2a480748daf1b5c31653338b4a34dc36bc62b02fe14ac03a463d882e094423b8361059209f412c93330451102e3f784490dae1a6c31e42cd882e1fbc48389a9136a4a3423c8f3d059a483c0cf840aa7bf23b443f869b1c294f763ea873705b61aea9edc5b10b6625da9ecc477196e0d829ebc3c1077e01429eac5ff1c493c2e2148f0aa7a718249dec3bf0fd14eee85a825f008545fe3048e728c7b105c19b8817136a26cc4dd88e111da317c42f839107262e0c164836305de068c29e863c8467110c2d185a504664f2a87ac7511ffa1b9c9af82110e6d419685683d88467168c40685a516421fe40198b290fb208cc8bf85c10c1243d47d38b0103da20644dc89bb12aa217c34891510afe2b145938381106e41928bfc2330b4600cc3f48b28a02f0c8c8644ca7845a0dfa119c5a300662ca42d28b2104662b141e383bb078a2a4c56d8aad194e405a8aac80920cb20143af8f68a02f30c44dd885f21920b141918b26994f168c0198b290b4a2c843f08809080236148158c308467168c40685a516421fe40198b290806405c65390f51f4e08cc6c250178806203459087f9106e2c9c7d388191376217c8b68d85155a0f245494ca78b4600cc3f18b288cd71b9c80b86ea8c831fe44c5898918be306c3208ca70ede19ac40a4ca794b245fa320c989183645dc4c58c5f14b21fe440c8c950cda19045bc40338b4600cc9dd8b2a856f0adc00b40338b46329c59193bd0e92168c2d28b2100662bbc3fc890d20ca2cb2653c5a300662bbc2d485a71332329c11782350e9e45549e98b26a2ab168c2d485a71332329c11787131559329e2d187d522aa329c59353d3921a03627c5d3d3085a10bc7c553d3a79e1d9440553d187fa07540c553cf8fb203ec1c253cd8c722caa9e5d3b716554f2640593c788564f162148074a7872024402842b0ec93afe3ea8ebe994f168c3ea8711194d3e2e3ea80750eca3e2a9e0c44915b54efe3ea8bdd0e6227ec17385430ecd4ef63828b26973b2e741c853bb8b4a4eda9dcc4a30b9d4ede31c8b20a76720cc91c4dd586fe37541c240338b461f549d98b25276e1b9c0198b230e0a1dec59340338b464ecc59287d5276e1bac2d386e70ade13bc01985a913321f6425e8d250d92082c11783f707fe2ab40d48713179e2c9a9dbc5a327662c942d485a713321f541048261155a1c3438b8b23194f329c58040338876168c0198adb27662c942d485a71332169459087d90faa1b9c3758769127611840ea8b2d0fea205c4da88e1276a087410583fd0802377c562822d046a2ab43868b228067168c9d98b250b52169c4cc87d504da36343738ea70b4616a42d3899927662c9413685a50fb23ad49db820b07ee0ffc0d48032a76f1f643ea93b58576086a9d9c5a30b52169c4cc87d50dfe1c043798b01155a2c8c96dc22f194d34f640b8c951a790b4e16992daa76327fc40553af87e64d829d6c0ed25d54eae9d58ab10e022cea9d5c6f30e1a2aca92fcb410e1a2ae2031c06324bd49960319264a4df018c937523980c648e2934c06324d1003e031800e9ed3018c7b4476580c61d927adc0631eb52fd60318bf49d83018c7604d5f80c6357a673c06319cd33860318ce09827018c609401780c6005a00ac0630029006603180189f3f018c7cf4bcf80c62f3a753c0631d4d2e8e0318ba29743018c5d0476180c61d825edc06317b52e360318b8c80a3018c028405380c6014a49dc063127501d60318074940f018c50349ff80c627fa4fdc06313f53fce2c88ff2a75316542cb8b7ca74f1e149d2c4e31e514e8e0318089002a006400b80451e5136f61de8dbca7431d24399539f8fb2169c2d48383045a01029cec0f9035a47743ec85c8a7370b8c1225399877a410a9cbc2e5070943ae031801921d53a2e03186790cf63a2a740c8451d022e629cac7d50a9217329c9c063047631d4364854924c94e462248b50a71f17c47bc538d8b5e04ca9c5cc2923a549b6031926ca7130b9c1728386a70f44a49c2c57d14794e0e03185170a2a183c0284c158fbe10f460a538180c627fc39843e780c610ac21483e700ea14ac317510580c600648824d9b80c60ec43758d9b0dcd4dfe9be85f50b4616bc07f537d818204ca787c1dd1e1d4dee3eb86eb1eb20c4c1385379889220729bbd3710b6616c44c387ef13054dd63e587c926e7197470d5371a6de2d5c3f88b38a6df) (ReplayFast.packedGroup 6 0x57b67109587102d57ae07b85c89e4314c479055e98cba2bbaaf3d3691902508aaf2c349076e0dfaaf1d5370c8e5312af0c6770c59577ea558b52abbb2bec3238aec9393272431855db87be57661ec81bf02e5575e02983cf053557565928da71531574e3ec83b50112571402155d195223f3c55555cfa5e22aca88dc3df22360f6aac1c7f32b05573600a817d2b2601d2ae5cc0513a93e5e5778adb087a3e5aae4cad71a862b82ae3d4fb1be157163ec82690769570e58b8b111a862bfaa8dc0172a3637c2ae0caf9156e2d1c5a691bf15c956fe3238b10ab7b10f457155bb887a2b62adcc323156156de19f8ae4ab6b029c5068a38ab670954ad8c11314f956be35895a8ab5b1644ad5c33f1c3556a60608040ab4f0f4450e558dab1a2c52ad2c72f061e1cd2ad1caf309b22b7aad0d57b0b91567eace876b15c6282457b559d95ea28245705485802a02b400b9484ab372cac58e8ad118e22a7aacccc1b0235565e0f88856ab2b02543cd55938f2a0abc39855918306023aa26c3552899563e56f86f115c556362428b18ab170d34a48558985b20e12ac3c44915a956167d883d8ab07103c1ef55818bee03045f1557f8d620adc398508982f2060c8448074aafb17dc3ed812f0d620102abdc62b2ad618c2abcc6bb07694226844808eaaef07b4204843d247955d66a18af4aae72cac5a48d43161955c621e8ae6a3573a4c8d5519b8fb20ed41d683b9233555be1d783ad008209a47b2556d889e2b62ab5c1d7297d373e60d8dceaad32bec2278ae6a4fb059c510927d02c5559e2218af2aacb4044315556388862beaab0c22515a1557e57d8ad1229e2a7aaabc5a527aa555c2fb555d861a0c1c17454b1a9622c9aa95c495092216c439a935516ea0fcc31981dd2a55556e22f8679003155661598734aaaf19cc7b255558fb6554e1ac835717c554963eb86b12a4955465958ad115ce384454f554f8efa1cc2793c6751e4d54761a5951caa9b4d5415987310e6a14c43cd554b83b23d92aa4cd8115dd551e06c9368aa8b328480b50f1a1e22b42632cc650029550e23395418fb63d9c1a7808eaa7f34fc550553d81b22bf2a9dcb1d0b222caaa9cc34d069e2f8aa9bcaed163e00145615535876e53daa99caef2a630444546552f862a20a2a96c3b929ed54ae2b88018aa53100ca9055279ece023aa92c0d1011d548e5a48b530e022ae2a90cafb15ce2d245a78fef1571547e1a98355012554769368384a9e316aca78551b802a0064a7d55198b663cc400a551783aa545604785b30c594d8e18a8fa326c5544e00a8569259716cc965463d85de18f26edc34f1bb5544619c944eaa1f17ec2f9860702a554362c68572aa172be45aa8a81156d5406a808afaaa13150424884c0aa0f2d245a995058df22d3aa81caf50ed62bdaa80ca8115713e5e56d8f97155943ce57c8acf06720f6a4e6d0f3139953fe2d885b329fb261ca7dc647132d44d619c9134980f301c4ee5279963e2bf45698aa116aa0ce493c54f98132119aa7bc349070553d68988abea9e752fc2e454f18ce6006400a8be2a9df2bdc6ec8acca9ab535464054ed891e13baa75c3c3070153a600a8020a9cf010448a54e58cf218aca71c5b10b66024aa5fc0c3297d53862d885b30121537e0388073086d537620b8ac8a4e72d1455a8b0915c62a6c9398b26a9b717a427754d983aa34daa6bc83b0fcd53568159128a9a70d5c18894d1856a086aa67c45f08c2005aa66cf630fee2beaa65c819102e52643b5949aa99307740ea862ea98f11942318016a98b036457d54c381b253065798af50de22bdaa5fc1a703113a762b48e9ca97b0ce463f54bb98de1bbaa5ccab315ea45ac565410382c605940d58102a96f2bd4565914f153152d657b8acd210e2a6aa59cb190b222c9aa58cb19159a31c454d54af95de164457654ad8c8e2c52a55c647163552a67598b56a94f3e0c5a454a5878a329aa51cb411692528637b8ab8a93f2d5c32e8b2aa93b1974591549b8cba2c92a4ccb510cba2c9aa4bd02b202d52565a284d11611524e32e8b28a9231ab43ed548f907a2012a46c42b00e9522e01990e4883b10743b586a912ed52261a5905ca90f2df41c8548593ce25b2a41c0750a56304aa40c34b0e621d2c5d09341a4da4d02a3fc1d903a60ffaa3ec31108dd51ee5a4863f166151e626584d1117e2d2a979c5b125e551de3ea86a10bee17d42b6849aa847005ca1144ad869612b2883d1070b994a1e1169286a8eb1f6c1a6834f008951ce3eb8382a8e31aa43c68cc4a8df1e341ce546d8d4251ae1178be0a8d3128c71154678b5613b42759231249a5164342898ea8cb00cca31c601252951862f985f509da049c7b2545f81f2434a7f8c6a10dcd05ae0b58ff0a8bb139479454558cfe5152a2dce09180219fc33e8f64a8b31ab4355898ea8af20cc8aa54558cfa0222a29c0f7100606c2a28c35506a61bb2a14c67f0cfa514413794290fae0d4ca1c86eea85309bc1da94290be22832a28c355002a09bc9ae544f881e293447dc8fb07b551361a9808ea897034c1b18cbd028151260f68417170a4af2a23c2630769511623184650031510e7cf82630765510626f8b88a87f421c54c53a58f2e4e92a1ec125076550ee299872ea87313ac022543784ce12a2a1ac13127e150a666083b526ba4fc49fe94290081)) (q (ReplayFast.packedGroup 6 0x4d9403a49ef8b6227babb7c67b2a2d5db623094cf00325dae00a8996aed32cac6d08aeeaecf048c02053658a564d929d7c825275e18cabb2c0f725d501b606b806caec716944048805084e3da42a485432ec355ec935575f93f62022435c86b12355d7682e85c88acb3d1c2c485650e5d5d6e1598dccaeb30c2c1088278a0371fdc7f3901aaeaf061c0494fe78fee3f9abaac5a52ea7182c2e357518896213aba7c53301214bae2d292eaae9b19749bc574b8a564f1a193c75713360c9c9c087350ad61e6a729c7f70886100c19c8e52ae7f16acb9f4f1b82fe3c6c9a057498696109c67294eb2e8f03d44ff574585b64ccaba1cda715d13bc621d8ef0ae830874752573f8b6216cc9dd560d8d62086aa9ccb4f2c1a2bea765cecb2a715cf63788b18ae771bc459357398c164a52b9bc74b2e1d5cd6120820f04165c32b99ccb11bbd5cc6003834503f6576a1efc3df088205cab97cba12e295cb61ab83fcae570c341fc4d998c56366431742ad855a0fdab94c59115b15c9e2018476ae4b2bbc19c8ac4ae471974580572182d244d2969c35325a550ee67085a5287626145d0971f8a664732b8ecc81157d5c6e2688f92ae13098c04456958e9a5c22801c7ef0cc2198c3269003172e5a5440b57198b4a171ab8bc423046e0d2c1bf44118e86104477d57158d625a64b8a8016a823007c3579410ae2b1e04abf50a5a14a5a72115c22b05620ba2b89c781002d5c46357853305b55c3e29589c6ae1b4d042958734ae1705fc319534186964d0403a570988460cb4159823705d150ee67089850d5e50ea8ffc18706b22ed463383ff1b2319dc15c801499c31ac41ab8ce0925f0b3422591fe8b0301845cc892f16f216046c85707a0563202b82c64716a55c0e22d84592d415a9635785332d495c061a5926d2de15bfe2049228adfb1d2c29596fb8b0a12e42a556f98142028c23e56f781b22bca882c01522095bd63a496eea91b5bc4785948ca0071934801492b92561602b79c5850a955bc61fc83f702fe5baab77cf69101527be35789eeaddb198433196e5adca2de2b75c2b300e9106e4ca885f0836495ab74c7752dcf112c40b52f98a56152a18fc31f25f15b963268b98a65f0b5c99751ff8ca247fab71c66321415b8609784dd008923364668d46adbf03cc93556dd900e0b8c3a786a3046a3da4295936aadb7388457656d995c6409455256d7820e0ec2b6ac6510c9e2e5ab69c10b14f95b460908040ad9f03d41c356cda36e262a5e0ccb118be29345e08be8ad9716cc3ed56c98b56395ab63c5a52d8d490e9218e29131d5b1e07d85ccad8b16cc714518183464602729c8f9136a0f6440b82a71ca55b0e453911ead83103c19c83d8ad7f036457a56bd8dae18bc3ec96bb8e4a0ff2b5cd6b726da1fbc5a48ae70ed64de2b5bc819102a59343b5964aacdb59b45aa56b5ad662c32875c46108be005487556b38c8e2bfaa89d513176943ae22f8461015a43ac3809104ad6319e498956af961a1344595452d87e214b431956ad85c6201ab55c45b08b2005a6e6c3591b995aa64e382bb043614c439896a786261e6ab52c4dd09415a8e2d8862d0c5605fc2938074ad430054875526186a2498275ec7811d793bce9aa8ef2ad3f061431651d9a3b208fab4ec5ef0bf55a6e00c8f6523cd5a66298877f0e5d5a5e2e385cd01f2185ab4ac77510f15a4e6438a64ad2316c400c81850c655a3e8978a92ad1b105c567568b88863f5ab44c57f15fd49cea4c9272ad0f2aac1278ad8ad0b1df45ba5683808a01042fc568195d62aa4583960b15ad59fe187830b0ddd59f633986770031555e2ff9556acf72c3455c96798e1e2d02b3bc64715b159d658c8b2715c62ffc54d56738cf2598400c567187a60eba6aacad91aaa2a42b37c43d15e54f1640584b3278959b62248ae4acd7347456f566984c60c5ab33c5911a8559962b185710f81598e2d891611e42569400c5661906a3a8ab2fc3f50e6939be73787349ccb1f5c3138e649da30d5c768563dac7a18c2701c3571c05597633d8359030e4a44a89565b84ba0c5ab2cc62b0c5a15040bf8074acaf06141ff56558852202ab29c35719fd59462b685710ddd593e1ab86ad29a209ac00b5561aac22ae2b26d39115c5592e2248ae0ac93585458c564797c630dab22d4ad168153fea7f8cfea9a3534400b5643938e024cb20c72f2b4a1e6ab1fc62f2c7b0fb439a4f6b81323daab1dc2bd0e6558e62d295a0ac6f0244049808f290958d63788af2ac5358a45ab563384de0eb2b18d5a9122958be6e090daac5b23b442f8d6f2c572b8c8b58aa4a92b52545934debab4a3c846f5562995fa2d2c5a88abb237e2ba2b13c7270fb5589659d8ab3142a2b2ab11cab1237e2b7ab10c349077653dc3ed820f143949ce9398accac3f10f4570561d802a005c1ad561b8dee2aaab0bc4092c2d5866adf8b2aac2f3fbc56c56158c8e2d3ab09c647169158461c2837f078e03fab07c83f1b5558363b58e20ac17093c6d256098812105c55f5607824a3d92b02d02b1c415146a2887daac07110c575560181123d941d955ff8bea57f62b684f0aba716ccae955fb95ee001456655f9819201027ebcfd715f9312e2d58c4aabef110c57a55f383b657caafad49316a957ce0e9862ea17f42fc58f55f1ab3e2052aa4ce212a922beaaf7c1b100e9) (q (ReplayFast.packedGroup 6 0x615e5a0985596921bc45a7584fab763682801d4a718fe191c8015841867e3684545569d8b56180cb4d81d503b25a743194c7f9a5231fabd2c3bb078a0f1cbd25079a0f226d2801d73d162931fea53900318fe2bec58e8b4116ae558cc208ad1298a421c1e48a9eb0830f14a504c7fb08216ac801984f0c8e31fc58f584f8b560eec1e397dd0c5a180c0a985f4b083400cc2094a6b09321fc1665841b0822bec58e8b4116ae2caca4f8695299a164464089b5136621fc7f3833f15a20eec5735841b082191cc27584187760f141e395dd2f4b191cc20544f81ba0b0e16182cca007529cc2497a520062bec58e8b572ac62b448438d0d153d400e75998490b565e943238c7f9ec62bb44f28a63144e2c545618339088618b40b48c7f289e23dc3a087431366400c6405849a94e5e94c248afb163a2d045ab8b2b293e2b4434a98538b2261466408fe71365613e7598f6315da2c545888ac3067210242218695199226d44d9887f11ee163c857584b9ec62bb458a8b1108121974326864b23ae1d0c8a457a5a94e5e94c2557c381fe0e041c194df2f8561361718074af4b1fa430386030b565e94bee584b8c36612457d8a01148629fc58e8b4116ae2caca4f95630d2a53342c88c81136a26cc68b887f11ee191403385d7067e0d141a38649020e135426b8ae718da2fbc4268849062222ac438846d223e10140d983dd055221f2c24c61b1ec65774b0c94ad0c8e19343258b1f0cba10248eb874322921fa2743c62d02d23a1a8a4c9e514c62e5c4528b1f2c32197464089b311ee26d468b84432292183cbf65149ac325ad4ae184d10fa245242ef57a5869218b43ed80ff28e60e04b1082372f492e461a485b30b6242d4bf38b909d0f3d8c3239677163e56ec19f90a908123a1a07fc0c3034e03fac23c607253d61160f487349b972d5cab18dcab0872a848438ad2b0832c7458f95bb15225e8c6509128ab5b56b454f57ed963a2c7c58897ed152160fe3818ab0b07b527cab9583b906240a2c1ccaef1622421c5495837905a39d418a846703aa20c473a88050e3a18baa5cd4b92feb32dcb1257d1956a2bdc5a28b3d159a41b4be854b5a96a2c62996c82d08ca0c5421d97f50f264cb4a2294c7002a46648438996b06b20c40dd5833825e2452c18cb192c9a52d2c17c0d9154e1bdcb5f582d961e1c3c55d582b95e62b245a18b15223a2a5ac14cb1715962a64afb9086b04f2bacc12cac12c06421c547582395da2b0c80f91531c413f2634a8fc8b0431fdc2c88d1aa04f2d0ca4e8adf0fee409ac0fc83722a9269e4d390daafeb20b44148e3d08ca5fd2c0ec221182d54a6a948afab03700544b657dd8b565f72a0ed2f30b5618ac3ed85ef0d6217eca0e8040b03357ec5a85817800a2b22c0ac31104f1604e5a7876b16ad604659e876b1685565604b9594b01f2bec58e8b57153e2b44c06d563210d41f611e907c8d0b1a9c342580b8b4a5592c04c5a50c12171ab11d62315e5550e0489542b00f585c57654e9802e53a2c02c23529cd33661a68cd8b0071dac956580180822fbabffd5a914395ff616e82df07095fee7b28beeaff31bec58757f7a6aa11b2bc8c0152f215fd63c99368ac2f2c64b0b8aaaafe758d457b57f18c8e2d5abf7cca12c155fb632e94d4a4fb03e41e3860d24f95fae2ff97deafd3244444057e78412010a68dc4d11a3545ee8bd8aacafbb5f74bf357df8b565f7abf1c3bb2fc55f9e2d597e5aa1e18b2bf1cf67069258843ed89150d5e56a2bf0c01d026555b6ab68aecafbf17ccbeec5ef0c555f6e58697d98e062ae2bebcaff0e062aaa923d2f3248d037e21e908680db037c03651c38226035c8e148fb867e1fcc2048a3d087a23eabead07916515f4e5a297d195c6582c55a57cf8eca202c36582e308615f3611d9534af972c64566884715355f2656a8aef2f0a2a32a7cc09729f15f1e231882eaf8b201c31697c385c606a403a4c1788ee11e417681b5182d5f06b77852b0e5d5efe56486951595579611b95e4af7b100c56657bb893617ea796c7931e59491e923808eaf73005cbbd57b785ae2e52bdac69b0d3a211453e91230bad5736abf95cd01215ece00a94faaf6314c416d5787905a0c54bc34a358a6228d29b3c33f26cd5ebe50382d9086d5eb60e781d902c95eae39d8a3caf5352ccbc98ae2af4f14cca2655118fe654426ccc0711b315e5ebcb8b46921b1d644865699976a023a9b2c6a32d3131063be874726ca31043dd57a5835210dabc4caf515c21024bc457a395da5a1c7d28ad8af4335d42079368af3f191c56156c18fe65b02b2ecd3724d60754a5f543b9d161e2c22f965d28755d162989744af3b20cc682579b8b3a197c5be579997425a62bcbd60b15c942b620487f318be23dc51e83d90e7242b2bcad6df01215e4e19f8928af23005c00c896caf1b5e34582578f95ce2cacbc28a9eaf1b2cec58a966716455e2e57a8aef15d652bc6a15789867e0f6abc3c4651be15e160f68012af07117c6708090aefb262c62f8a3d15d6262468a898b18be2bd455f8aef2efa2e0abc0c5a52eff18b4a5f85cc993705cc64d83249883310433c8586a6cb01c40399364aefb1f246a156638d5e14ccb314e698faa061c7348dccaef70054a7e577986de3d82bbbc82b2d62531abbac8010fe65772bb9ca3d2bb95dc633a8828a6cb) (ReplayFast.packedGroup 6 0x2a9c37e96be80cb1a8c3a786c509761594363821d0946628c03287f7216a61e4867876b088650fa032caed15de2a3455f80dd18e224e44738064a16b1d3c35186c5100a1b1c10e84b109461fdcc3c98a9228e5f9c88e87db216a4f5c1df87e1137e146c75f856f239544761a9897f223a25f2c54c7f730f23884b4589b52a3e24d44708d17312a31c454598a78806377ac52d32d30c26294c3194c2b14b622c99698613146629457a89f5146e29cc58b8b2515960c8454c58a5b1461bc4c1550798fee0ce483c58a3b1122bdac45d32d30c20b1c5a58b513116627cc50c6f11685627e351874f2dba1b1a888c1ed1506281457e8fd715d235c408888f111da32a44838645028a496423c90172221622e996986116a254f4c459863161e1bec5a5589d95ee52cc5938b090886346a7d8c4431c423ec489a589b8fb216cc2d8989b2fce08bc02083b0b1371f542d88be0b1330f1c37d8ed715fd3b9e47691ab15862b64bd186fb1ade352457f81071dcd3c564018f151ed1625e07f862cb12b2a2455e81111fd54056a598b271536526480a5893abaa2b82c48cb11152235c456c588f953262363788a96adc3180c2fa96e10be5622e58f987f15f941e62218e2120f2547ac44c443296961fe5968a05148e2a0c5508ad306422d42813d027156160b6c168b42b0c348041634c6f8d6231bac1cc837219960de3e28f2b0b0d4dce57794af15fa2a349b98ad4a65b0b1c41881bb058e20c4c1b8fdb265960de1638831306d479e8f38ad8aa3f60e456251e796222b0c5488edba29e32847084ecb914a05ca63fcedb16210b1ea8f82c70b5631fc8f398610fc25f7c7658cfeb0c3479c16387e30c06547c1dd97dd058d479ea8f987f23ce400e58e900315a1479e1638c7f30c216ac35192f30fb62f848f3820d29f561fec30909b18fd6186a8f82c70b5631fc30187e30bea17cc08384dd30c220ec31586a30fb60cd41cf80cb2d06083410986c90d8e141439c87530e3a20bc21d89db053e43c4a9490f1294e58b6b168af715aa2a9c20b824f30fb0c8c4d3562d947a26a4b1689acb0c30b1c2d586030be6137463f85ab0bea1a8c3a387db0d8e032c1069682ad3b5a7438186fb15695a7658486fd1551547eb4e951f058e31fc3f28dc9229220eab4ed51f058e31fc3f486070b561a8cbba986125e61f6c5ec94751831479e2d580cf0196319c8f3551f858e31fc3f28dc930fa61fc63f82c70fd216ac35192f3228e1f6c1a98a412a3e0244b4e587f858e31fc6e485ab0d464bcc3ed8be1041a0d6c06780cb18ce13c460c587da13620ea6b9c59d1ae549a611a9268975b03745d6509bb0fe426a862c0dd126a238463890c506d14eee10e8ddea1371a8c3a386c50d8e542483342c7858e2bec5a48b1d165616449dd8b57293e558c64089b511da345c2eb84d509ae426cc448ae6a1370b1c9dd8b4916562d5c58e8591299a558c68d8b0d30fa426ac44ca7f1486280419f8e14a77731fc163909b1a524eecc3acb4f300f3a1c5a453bb969e2cac57d987515ce4eec6a7c43d03da04446b888f111da32a44838145202e11f40238ab90632353a9ddd86f153d426e1638b1d165616445a48a4314022bec30d8ad106724eec5ab949f299a558c64089b51366345c43f88f70c92019c34d869d226a02e484d53bb858e2bec5688b1d16562d2453f8a43140234a45a790030fd24eec190c403067216440f690871a7e110421f88dd11ca32c468a8955120a3a5c23f8b7906423ffa9ddca9f0c1e3a1e37d8b0c858f529caee93bb300e0b1cc44883b199e3a1ac44c2c72776452463f5887912e045a8a4c6a30e8e1b143639509047a08d49b54e878c8e3a1a163d8072bba186c06c987b07921fa432384091ec62c4458f8ac308861974326864b229233248eb82c7136623dcb6058858892346ac3fc6a30e8e1b143639509047208bc9b54e879ec62c4458f8aff2b76346c2c78e86b00b0d2472b93930b6616c4c028be0b00f191c9dd8c7f30fe601c3518e570b6616c44cb9883846a2f82c03cd290d46601c11d92f317c161fe9dd8c7f0d462b0c57687f325e62f84c3f89a917061ce43629881aa126116ad29844b0ff08744708be8b0fb0eec1a4932730f94eee9dd864730de2bb4c2f83bb069261f65c897c30c594eeeaee93bb01b2618cc3d4e879d0e2c42c3dcf630c8e61e65888b1f15862a442219877a2a240ac664586f878e3b5a9ddd5dd18fe61bcc3a8647277561d61dd8ed717225dd63518e56a77710246948b19144e298c4f2986f0fe631fc561833927761fa41e083bf15225744c3a8907120a163c470887f18be468434d869d108645ca9ddc4091a522c64c378c7f0c1e61d42d985b127761f84996d32d10514eee4cb87d5277642d4ae88209120a1b1c62f87392ee961d635192f30fb60d4c1aa8996a18b087486258738a3614748e5856f30e353e4417586f9a52191cc32586d8362073c0f9586b887a2a2ac34c20d0d8d619e20487f3215d6196b0b985f30c70f2476b585fab76617ac30c6a325e65502c2fcb1115b22a44c2ecda130b732846b85859878e1fa26b8c33f1ae15fbe58a8ac31632291455552f1afde405a801cb4f15f6100c8018a9f07920f04a90500388060ce40f6908701ba10f41b18ae719620efc48292f1157131fe63f900330ad444602684052221)))) (q (q (ReplayFast.packedGroup 6 0x479c84f989cb16b005c4cb4ffb9bbe0d8c1108ffaa3cf20c41ae91e7250662cc8148b14b167100c55595d1196e28526eec8c72c3637749008afab15b1a8cc54c74726a9377646398a92c3619546ee920130a72cacc298b569bbb231cc54961b0cf219ec41a98ad307239cc3f28ddd0c1e0f24bed58ad918e586cc5498ad3102586cc5598b1968262be37a8b0cb15b20d433d86791bba62ae41a8d049bbb0ce454f8df1080642643c58ddc8f830b7c3e058a9ac36480458e58a5906e2f1ac40c60f1ce5479eadd91e6ac371ff4aee98810c8e586c58c944530cb6194c4ec6fb15fd623e00e801f06b557162a38588a88b19ec33c835d0caa2a44c2f81ed0de22c5435191471ebe57144cb94452cc65a2439c8de58d22379451e55c5802e0d4ca6395c50fb551164cb84b1003251148248263077e0ecac32d32730c9622e4278690ac371ff4aee961b3103191c3f983390caa186c58f8a631622279464091d7088614f432689b5136621fc62f88f70b1e1674a5e8a7502d22e5c31888a50ad205cc0d98688ac3719e433d86472c355dae2c89618ac3720d43be882b2ed6617c23383072c365dde84f8c40ac372c543de87c318763b74b0d576b8efa38f4bbb94452ed561864d98e20a48f4bcc4c285b3248d60a6455911e918f0b1c58d8647058e2d1c1ae88c716162d4cc1498338df62d32c14c61b058e2be4707869caf6b1f34bda544f882e513aacbc04f2b2d532e40694ca9a8b1fd46a24bad866e2eb25c8c5ab17215f7e00d97dea9e319dca78542988c650a2a92c6af2a494d761aa935caee31e34bb886a91b56331c414867f01161bbc053830d0e6e4d542a1935ea90f0e4c08a8113290d21ee2ad887a8b033f0c2c04f1b9e3601d2c11c5a52d2d102e01d840aa1eb1ab487a520f8146483a944c66f2511289626b8a249f631fdc7d857df86aa60caa42c019290950a63cc9428a9771ab4a5d53bf85764efa9f2c34b27c92e7e3928b9e99ef19f467b4a8186ba2a02a8bc1dd2a2d54963ea9524aba716c4ae954d186ae5342a36c01f28d9313e3fa8c4ea8c7168ca31537b803e4dea6ecc3391bb135be19b8d6ea3c70f548f14d5f84de357abc1c7952f055a962d896a4ab070ce4ac154bd8fe652f2aadc1dd2ab552961a694a4a7c30b9c9f053ad8b524eb26c7c6ad1b1d51962e89464a6b71a9c9ad408d8b520232b45c5a50c613b061378ec099cf1ac467354db87aa5a2aa66c56d29b54fce1a693f294bb1a8452e509d901a53324fbc49113ed3a0e22081e72479394e05080a308fd231e72988c7058e2d345a38b5b0d461d3c36386c5096212ecbe285b3130a08bc37e8ab6918f577416395df0c360b1c46386471a4354145a448c7907e2c744638d2108123a0c91f4e53858e427470787491ca6277452d8af515f22bbca578abf15fa1f7c32e898b131232c460d8d150bae5c14bef87cb06760cf4664844d14f95f7e3798af32fbb3b8c10e8dfcae0b112c3ba881c9ca70b1c84e8e0f0e92186c34e80d91a42394c56586f315921a8c77186c5045e12c425d897f0b665f12729c61b0fbe262c4c48995193a32c447b8c1b10be351c10e8e531dc65c14a0ed41d16955c1683b840306721fdc2218c811c423fcc64a96f9145621eaa0ec6f31685394e3498e5316961a543638b429a432c4458f87df0fee348234ec9fd147e2d1c58d8b29159e2d54afa85910672100c3fb8443190226d44d98d1710fe23dc7f5869b0d3a43cc324911f21be3f7284ec2c70c36577484e941d101a5334221864716a63234595541d96362c744638409088648fa84ed09d027a0b1c30d941d118d4d963a39364a83b1594b8287df0c8e262c5a48cb11a8e08743798cef1681231e58d8b1d13ca298c56184090fe61f7c19c8f11131632c447b864d06c20d8c32582d110a62e5c455888d118e5cc4071932d8166446a84ec2c7295257743be909d16362c7454884091cfa48fa84ec435073e15963238ad0873f0ce41cf44358c8e2a7a1cfc6470806463c5a942c7858e61842b2839f313e10d4bee8349283910d62d586030fd218ac0318f47086a14721cfc2c730c21594996839f2fbe3b64303982b213a628cc11870715d5608e84e82c730c215941cf97df0c0e60a4c40838930c20b1c9968565073e5f7c303909d31463b64c1585d10c361dacc11870730496206c3082c70aca0e7cbee55d595824544547509da65a0b1cc308565073e5f7c3038b1f15fa610c7eb92f3217250721cfc5ab0c0617d43f4862b1e8e0e7c21a909d27ae053ca1fc1530c590e7e351874f0d8e396c065839f041a0d6a2b2c2c730c2622c2b28ed92baa50fcc3082c73116159476c95d52d7f1bec7c38b04abab2bdc5a287f7313950fe58387071675406e679876b1f0e2c54a4e8b051592164470e8af30f8e406a76cc6a30e9e239e36298810d8d15962b2986f058e1594c4f84f931164cb4c3088e7287e575457a8aef295e2a3456a876b0cba3b649bc55d58fee5a2c88e94cb162e2c94a4d8ae1136a164468b95d4a87f0b1c1dd8349172218b431580ff0a563da41c0511d99e61dac71089b511da623c6b890b58de22b7a473caf713f228ec5a28b1929662c9c54d9499167a1fdc34a81ed190226d44dc8d1710fe255432285d7068a0d1c3488e9709aa21149674565b1164cb41639861314a0194c31981901b2) (ReplayFast.packedGroup 6 0x164432a8ad323561fdc7e5971c8fd73d7496b82c70caa20ec2b2914912660f1c3f552d79eba0b1c96b88310376195433c867b1062585c71e8d74ac2f585c0dd8ac4ac2f06ec2c88acd157a1bf4551885d178e2a2242ec85d1b4d4b5e163867b0cf23d7496b864715a237c41dd93ff88c643a4a7093ff2b5b5dd4bf152d78c8e2b445a78ae70dfa2ae47438b2b169e308c3078a9f1a9e615a953d1bf1559479e7d58a929ebb0b1c32a8f5d23ce607c41b8ad3158a1fdcb8e859101b226d494191ab10fd479e7b58e430caa15948f38c6d020e076c7b285630ae24a9c5958b572ac6019c3fb92d6a54f31b48d68349077656fc95396b50dea1fa4b22861324d2052c139823b2a594a9e2c881070fd2183c2ed92e1127a082462f8273147a0a3495351e78caa4524c378933a9b624cc5958b5730422c32499c7f32b7e24cc19f9676a293191c5958b572b5a2b9a7aec8351a0a20d4163867b0cf219542b28d931eba41e680d8f6501122fba80dc4631dcd3d767ae86472fb53d7641a98810efa20ac21d8467060e1ef439c901b1656280453f8a4315722b9c54f833f049e04447ae8e5ca03728f44d4901b11da16447cb501b8fe626a44d6887f10be610234ec2c70caa081c561869d1ed62c7c64089b51b96607c58c86fb15fe390cb9e8b1520360eec1a49327235a31b4934827304764b8280dc8ed313262426e5cb1d1b9620ec58c8ccf3132617a6e5c2c71b962c5435191490e8e4d9436286c70d1212ec2588235047a5fb40ed81d1011e01d41e3860f01d205826e5cb1d163e186c359984b2f4a1fa234ec69d306a2c7234ec2c70cf619e49b9869d2e7a2c54463c6a3118e0eecbba98051dae2e42463cb19313a617cb0b860f18451a7641a8ee71b26118cc2f98812fad081e1038b1b1652164457c8b4714f627f4463865506ba186c34e84030c8e19e433d8e8b16a60bac6e587950d461d3cabf959328222614057914715ca10f47ee88dd2296377a7eecb8f1a2a438486d85d704a629f26e5c20716362be430d835d0d3a191c5a9979d16b5102e205924e926716444408929122226ccb338c81161d081e46386550c3624cc3e387cd0f9e372c51b8b1713ea2c9457a901b080641e45a595f7190219244da89b31a2e23dc7f585d707b60f6424590df223e081c7ee5079962e1a4c33c867b106262ac0568b4520f2629459d507994e62bd44fa8a3706422a641ae86b32ce9406e6e594a69d2736ec7084dcba0f21a543e687c70caa0d746e58aef15fa2bcc80d8af71d263874575932700ca577280dd8392bb9372e83c8f6b0d2a1a4c6e58f6d203656fc5918b2b21371d3c75881e90e61406e83c835d1b9603643e387cd23ce1a5432a909b2e86622476c8b4320362cf2ba1c35d30fe60acc518e1d00ca609284dc35d01b21f1c3e691e710765ddcc448fdb29b61f343e3864716ae346c5864dcba0f21a543e687c724020d748f380d91b96622484d96449b970d74c3d8dcaa3cf2bb45888b1f01b261e422198891a362bfa83cc67b0cf21a54349865523ce5d0cbf9883130ca41e457998a526d1619659198a5281541e683c88310d2a1a4cc328403314a20c434a8b3d1c7a2b7c7f78bc71561619600a8019002e40a44b65079906241e4c3286950d2662f4c52c74f0f2a4d544155865802a006400b9199128600d44808320afe75d0c8f395dd2eee191cc5f57778c8e62daba1d1e70cf619e432a98ab2bba20d434a97432eee1e2c77383072fe5614e3238b40afe7427c61dc7c318761ef2bbbc835002a006400b977712d95d0ea228ee708c6191c5958a9f15ce100c5ff54458c8e37c28f3c67b0cf21a543498aed162a4dcc6ee8b1923ce5114c1d8b1ca88b4dcc6ee98651631479e8f3944516393776c548ee69267231c6ee8b25162e164457a8655126661445a54933964a19ec33c80ad162e191c5a4893310622d148148a7315ea27d451b83211532191c5a48831015a0d74b3ace3d15c210f45e394b892672d2458b8ee70876118c5708e27153260e4c52988112662ceab0dd743154156c694180d8a6e7005400c98b4a1cf20c471e4ee7906a1e2c4154ddd918e1954b0d8ddd1dce2bbc57d94af15ee439c9b98afd1d260f04bf98ed71db13a4e3b58a5b13ba3a4c56a844926f226d44768d1721c20e441c985d704aa094cad8537395f620c484f8bc715d61c0c55350e795ee586c57d90e71eda4dccb3a97a78dfa2a9ab3acf6b077e5cfcb3a936908da15a4969863101523dfc1d7567583ba076c8b097a7075d4dce7499372a1cf2bb432a8a8d15de19e433d883126d2324c71e8ad4a0f30d74bde9675250640a4c5d4ee7918e3774773961b0caa0d74873985301b241e4c4498c1164e3b6467958c18b2261445a886f11db22d0ac44c60f009e3e7434481db03a236c283cc35d30fe62243b59078a1cf231c6ee961b21ce62fc418909f178e5a72c5fc35d169e400c76b8e86a3e7005400c80171301439e463961b0cf619e46ee8ee70caa62dcc1d883106ba439ca8f91f32815324e6498bfea1cf20c4873928331761bc4c5eca3313e229bc1908a96b1772cf4c5cc6f71569439e20196750672439cc46840317fe295c50d8320b16f280453f8b2b169e290c1908a9e9dcf19541ae8b19316e2c7c3fb8443190261e44da89bb0df6217c57f93271dcd62deb0d8b1d1062)) (q (ReplayFast.packedGroup 6 0x372e323958c857f1f7403282bf19e720dc91c42bf92460afc04c80971b961f740328f5d168233cc298877f17ba4ddca898631012605fc357979899e72d2434a8b570132025c3ee806519e60d448134f5dac32191c7ae5027aa263f76298877f1bba2f740494f5d9b963acc15f87dd00ca2c5c58a86951eba14c43bf835117ba37749658092857f248c3ee80651b960afc7b5868903ae076c0ee8e631fba2d5c5a48b410d2a33cc701937722c214cc61b83591e1e470473880d09cc70d441d78e6307693f7675996190c8e2c5c58a86951c063d741a883af076a0efc1394f5d882e289c53189e515b20cdc85484491cba2f9432689b50b3616744708ffa857f0afc491c56515850afe6e587dd00ca248c5958b5716922c745a0949f057e1f2c7ee8ae706a237745da89872d5633847ae8e029fbb19242c88a7f148628042248645176a4bcc4c381f70d620aec2dd8907136a5c1440e87690ee6339c398806f02fe5af420091c308f23f740f388dd26293f361648b968b7723b468b90e121b60e4cad985d6857f2c74a4f864916921a545ab87dd00ca33cc1a88bb5057e26d478a8ddd130d0afe5da8b1d0c8a0d4434a8b2b0b2229fc5218a01126a238468b91b310fe019c2eb833d020e13544218b97057e5a8c4c396ab075e0f0490685bb2b35248e32389229ebb0614b894f159032205421d876919c139763f7833708926122491cdcb1d661fbc3ee806516222c5c58a869512460d446ee8e5d1366317c5c18739176a53ecb8a82bb08b6595a72ec7ef1992360421d8769176a33844cb4ddd8d5e4c12491cb110cba1fbc56c8337215211244da8923176a4bcc43f873929f6163cb4f97149b971f740329661106a5ac4694867b2ce65ee2491c7ef12462e0a69cc5312e165e62679cb2b16922c745738a01148629fca4f8449066e397265cc5330576023a3f5d73b16450aa63f987f716ad081e3fb833f1f9901960328207159e2be45a38b1b0fd60aa434a8647167e627c5a942a996522d54afa8b47163616443fb8443190226cc4da8d170bae3fac32489bb10be186c15443dd84763c5440542a989aa23dc58d8591147e29ec4fe864512520d1c1a2884310922e5c4548405223e0f7416082a908f6079c53e49e3847649a452047eb80ca081c56787eb16a6627c4f14a41854a0a84182827893c701941038acf0fd62d4ca2b8b5a926707b46b88d6500251fae03294aa8d3b1a8c8ad42158dfa2ae2032c2c70caa081c30d82150f9a019451b8b1713ea29cc5928af515961fac5a2869d1ed62d2c7218c81136a26cc4dd88ed1a2e23dc42f8feb0bae19143248107091631b45708113118e2cecb0b8ab306824874424840510e1231e34c922b10922e5c4548405223e27ca3f5cb17303e584a032c215040e1a540328abf15e6627caee4065842a1a543e687c7058e081c3f588c700ca24ccc4f8f6b1c86195458a8b23167a2d0cab38c811a3626d45828d171fd6041c6369111204d24ce41d8dcb2c32333ca6d87cf0f9a1f1c3238a0114fe290c5ab8ae713c654e2032c2c715a62b0c2b280d92f7e3b64c448064918f1fac16386790cf624ccc1a82c70cf619e432a96190d2629044638cb907760d2472b91470b6255bc04584632ff532e63e68647169e2b9c42e8a9f30de3a1a463c8c71639290634a964492671a4c56197bf1aea191c568883131491fae34a8693058e19543f58f6b1c8624ccc0f8dcb30a6586452083bb069246b4934939304e529063e787cd0f8e536c3238a0114fe290c5ab8ae71902278e51293df136924ce561856530725efa3f5c2c70caa19e433d98ab0fd641e441a8d930d2624cc4f18ddd2815278e41a88c10f9a1a4c6ee923110ba4662499c6950f9e1a4c5a08adf156259bc3be960b215a23aa3f5c6932f7e37746ba4215858e19541038215162e2c9457a8acb0b221fac7b58b4b1c861fdc64089b51366345c7f5810718da5e4c57047eb962e1a765658647306a2d2210ac2c7040e08545778abf15da1fac34e8af712663dac57e8e430ed631b40838feb1a2e26d43789549313e2bca499c3bb058e19e433d93ff26d11fae57794af058e195456a869d15ee1fac57e876b089220744da8d171b4e5e2c54698892f4d1faec1a95dc8d3b607caee4215858e081c34e8f5d25ae3dac72187eb042a2b1459383bb18da076c7b286f116461bec37e926916022ab4a718a40842b0b1c96b8f6b1c863d747b6893301b246b46368273003608541088d391ebe03d40a58cb9270220ea499cf5d25ae0b1c7b58e4312660efc96989e318da076c7b294e3020e164432a85db1a2e26d464097f91483076c7b58f650ad26224054863093c73dac72183bf25a6164432a8ad30fee110cb8e8d1b136a26e45608d1712aa62247f585d71512041c26581ed07660ebc34887d706aa15d43788a41305612c428b82910d9124ce5668b5118da1fdc2218cc9020e278c4da47eb840e1a747ae92d7058e19543f58ac5165a2c9c56d87f72d6e26d4476960b155a585c67947eb840e0b1c34e92d712661facc4f911d040e0b1c34e8f5d25ae195481386f12291447610382c70d3a3d7496b8933223a585e1e282c71ed608ec9348279053a27ac198837f05c21f5c63a511d840e0b1c34e8f5d25ae19548a496bf222313e4c44911d22222a828a4cb510fee5adcbd489b29267) (q (ReplayFast.packedGroup 6 0x2ba24b0c591066e585cc318b0e890f153c14386fb0dfa244c4b08d17113a24d415f86b30fba019472e973b01ba07b44238c71028e1914083886b09aa121c5ac86dd0cba5012b9dcaa115163fac1a883bf29f6041c1d786a50d4e116422d951312f939762c88d17080e0cdcb0b8a831cba2a82b0bcd1711da197492786d30bad584e37e8a86aba30d44993959bb13633faa58d86315ad21ae026886b0055244e2a782bf0fba01944898dc69cbb07b468b88ed113a16440888da70bba012c0a2865f0da601341cb8863088a21e26e3d0d50ac9244e3ee8065057e4354143889d0a9e244c37e86fb15722c34c318919953e0374423978f020e0d4422e83bf075d244e323854e8d172aa49938aa4850f153c15f8e5d0d16153cb0b8647057e153c48c87031a2e23b449a859118ee0a1cae8983914ee2d44a4c969d2c26175a143c5911a2e101c49a8c7711c22274359891330722a6ca5897cb29320a1a489c5911a2e101c49a8c7711c22274033949f153e566c143c10b16b203740f686450056051c489828710860cec6e356178d16153c15f827b0c8e246668b88ed126a164463b96171a2e24d42c886b30fba5cecc1c94b129322462b9dcd17126a1644a4f959b1233350c5ac86450e3200ac48c8964a80b2ba412497128d17153c15f87dd00ca4354a02868b0c8e5af65a78ab92cc220d438196b10fca2c346f898810cf60f2cbc38bd6ad232a6cb3088352d624ffc8cc5617ac2e574668b88ed2ba159d60c28e629cbb2b34c1c856488170cdc2058e5cac2f60e453b8b512932350c2eb8b092c27135c26a93272ce62b8aae8ca7f16ae527cc1e85d7264e135c26a967315cd50165669661106a5ac46ba93ff8cf63556230882c8d171a2c3b6cbc7106a5852345c89d0c8e2d3c54f883501ba4a0cbc7454f857e1f740328b171586153c3458907136a35543b6876b163e1a8c86a8b1d082e193432586fd0df62aac57f9863144e298c4f28a9129f607b46c18ad908fe111c7c24d558a9e35547aec6fd155535565618d55163e435458e841722221bec57f98631522360c21d8c9927fd35566c0940516391a2e3ee8065057e2c5c2a78ac311da345c345876b163e1a8c37e86fb15562bfcc318769152253ec56c8d55066e496c5d94d5595222b6419b8f930db63552345c8e10fba019415f8b170a9e1a2c37d8aff1eba1f740328b17163e1bf455594051376217c4dc89550df62bfc32e8ac3144e27943d1986315211e8e0f686910f4611fc23e8413082a53962269750a80b1974b0b4f5d963e1e745618b1d1076105c6c089b31376317c42f8f3d0e721a8c363821d1bbe2b6499392832ba11a2e2a78ac3144e298c4f290d5163a3d74a02865b0cbe1bf437d8aab15fe618c54881ed0d1619343258f848d17105c23f890912ea1a2c3d25405a1aa3d7458e84170dfa1bec5558aff30c62a440f694e5135626b44aa885f280a1a42a72c6fd1556105c40087cb0d465394a7dce55077e5cfaa72cad91a2e23b45488d550da63e4a7aec7390d4644447968f5d27ff4b5c9b950d590624f0a2a7cac3163260e458e90d5163e1fbc32e854f135226d479e90a90e722b64b3186a31e2a451ca7d454f963260e458e841711c2153c3b486a30e8e4d9475e86c70e5e1cc49b9821d1972377c2d98e5515b1153e4b08d1711c22c6486a8b1f0cba60e458e8417144e298c4f28d81136626e44dd8c5f12aa217c79e864d0c964ffc555928f15b21c0c57f9327152207b48d08d5d1b061a44962831b050211342c097b50a9e1b729ffcb1930722c7486a8b1f1b0226cc62f864b0c9a3cf447086b327fe1ce420b82d11bbe2b643519663228e1b1c1178996a7ff298c4f282f4a1ab598441a96b11eba4dcc33d882c857f0afca7282bf2c264ffc3ee80652cea5a445a18b3b293a604459e90d52be71bf455850d5a1aa26d49bc881d15be10ec1a883bf291a4b4c6ee83af075a14ac4b695f32d79435659186490b2229bc51989f1167623b468b978d1fd6175c08384d709aa59cc56f8351077e1fa41d7860f08762a5c40e81ed25fe26ec3228f8521a95a4615f96912e762c92ba1c52b2e1e4b2c4cc5691acea584cb48975f2e865dde3848ab2aedb079c34857438e0e2d2c32e87dd00ca2c1cc318a992e7a0444083974315c15d7e3789690ae870d441df97131bba0ebc188825f0086116ca89573d908e460c848571386a2365ab48c2bf168a5a44c5c570b83da14e42c056bf887659341a8948d1bba1d54295970f25960082b48c2bf2c2659d4a4c8649168a5a444838953136a3e1c15f961329322d145a89705147627e49ff87dd00ca13e4b5f881d0ee6618c54d81ed1b0614e42098580ad7f10ecb268351077e1fa4a4683af075a183c29595f3026a5af61319512ad2309ec53b89f90b22345c6a18b091f22618c54d5675857e5632b39c3370892521ab0bd379103a2b6421d8351077e52346ee83af25a614ac9658040ac274ffc3ee80652b6720c4ab7d75f10093e4644e88e113a5324e7138c9308763e42a72cacb25b34b6456453ff857e4f7e6e59856a62b409c8888df1260b118496b515ba2b64b5cbc89111a2220d640c39290a5af06147019148a2b7117ca6784610032606a8a4c0950cf65a6488ec5332d2144463ca82b92f061abc83cc5330e6d409e298879317ba53927aec45f2ed9) (ReplayFast.packedGroup 6 0x1f5435786b113024f7a5e9cf0f08dd26061a5842713025d6c78580430122023c0209306930333943aa8f1a90c717543ee8065001a218c48993de92333bec75949138576006c1a58427250252941fe817f13fe5844aa6973490c71f74032800d0696218c434891913020dfc1c283c701fe0ff464882b3057211bc4899516930349b4211852b122658dc2d98187123618cc74e964092331f74032834b1232090499782e505c655341fb49198fba01941a58237122658dc2d981871236246474e86892c823c3c4b2c52b24d9246e5e98766923316cc36b49138a6616c448987670a924bcc8b08f7d0d11244e2d885331bd521a61a58863084e244c256837f078e03fc3ed8ddd10d231f2489c34b10c6244c12082e52a9a3c2a489c42706960f1411b83812e92339407f87551e3631f42d88869a9c2545c2374863a28e377402198008eb71d6c76145d58baa1f74032800d050e0d2c35191110da6218c13b8869116b1a8c1a58235276921a61a594fe90c71a8c1dd926910c52196037823d1719218e1dd834b0da639548a389150b6201022eac7dd00ca0034143834b0d460afc2ea869d0e8e3af4363823510c65c04936952b08de3c3cb4c4863897614ac25a92cb130e265c4c78983130225dc3f785913109175600687dd00ca0d2c14385d529fd1e8e65083968edb0f1c34747198d461d442958dea8da70f149c9468f869649b49378381047a03d403a45d58d460d2c11a82bb2d521d4c2a7c75126810afe35183bb2eea451c6ee8b91057e1d1c9348c7529cd0afe41d88c0850f1d3c672400d801a586400682bf0fba01943a788072cc65d0c9e3400d857e1f74032854f001a2b2c14386a322220bbc23080ad0cf21e4cbd8853110521cdc5ee93db275d0bbe8888c9925ae02b2143c7dd00ca0a1ca5387690d461d3c177872e850f529c5a59839168a0a1c57083510d461d3c6ee91472c860bbe29593c8850f197432485912e9a112419b89b5136e26e44dd88e111da345c4ba895510be438486d83930c8a0b240898287063a00aa143ca7313ea21c42eb8a3714ca134c74b8849005611d4177402b88ee11f4200868f1a46202a006c7dd00ca0afc006802b0a9e175432382868d17022400c8f652462498473b42878ed20a1c5a79661106a2f5cb58867b1be10a1e3b486a30d162b9c56886d3153e0a1c37d89188da70444713925b2e791a2e1a8845d228e377467089868bab153c32387dd00ca0afc006802b0ed2153c2c88ad130262d5ca4f8f130d461a743a393651d7a1b1c5ba872f0e6237c426089bf197216cc72a969f15ce622419b8e1b153d00ae3b486a30e9e00ac39795090d89121e39b94e3275d00ae3a786a3090e1b12006c7dd00ca0afc01590d5001a153c3238287842a5af2015c287136a0afc3ee806500562b4c32e8d81103a5d34568843b157a1a8c3a78351228e52346ee970f12fd00ae15f800d0a9e0a1c4da802b0baa5fc46c097d88bab13e4c1c969c8057153c0068287136a0afc3ee80650056584c4da85d52fe2360410a865d1b0220745a78ae7153e10ec351874726ca3af4b9e8df1020e59d22eace5d1b02566a018c4171f9d00ae0068287136a0afc3ee8065005600c4ba686fd1575121e25d93c88063254c48386fd15761a2c4e88a13150e19743d1400d8a9e0a1c4da82bf0fba019400680311b8e2b045698d8115a21bec0154031801a153c15f87dd00ca371c0184257888a0c7423e4031801a0a1c4da82bf0fba0194569865d103a1124351986329f62af2006c2bf050e26d42a787dd00ca003427c86fb0062435424382570eda5a42243c4870c261fa473983bf15c5121e1e48bc7106a501457140318df600acb098031077e2ba46c08ae6806313e4323940515cd00aec1c8b5129325afc40e400d8a9e0a1c4a98907057e1f74032802b1232435400682570869003686a848721aa09ec359800d0caa191c573845d077e4c74a7d8bb525a61a94021400d801a10d2015c287136a254c483854f057e1f7403286d31226095c0f680dd04f6164435987dd005624c449c8d151146101c74b88470062051c083809f009a218c434887912ca1c6418e847d0876112c63d8ae884af07b406e85910222004cb9e8899171e34542ea85dc805709ec359800d0caa19745da8ae906a20efcb9f94fb179a1a944c1400d8c8a31c43248c7703da0374b9e8fc30072042c006814710d6095c7238b58801b226c44c8cb11a2a2d64015800d12360cec908806084af0134435886310ca002c26a869b116a2e6436e841304a2095a369c2bf050e26d48cf94b08bab1b4c2ea931ea9631f7403294b107925742b09c64712c1566e57393271619467ec31974d161d25865ab949f26f1246686a98632d69244e550865d103a112435194fb1515121e49c88a30c8e2462143cd170a9e164415f87dd00ca0a1c3ce8913090e2b4c32e8feb1a86175c0838ac109961bf4551919f312a0d441df971329f60ebc131825f0d4a116ca89897e890f0a1c37d86fd0a9e244c68b88ed113a24d42c882bf0d6631dc2438abb149e19742eb84d709aa59cc345961301ba07b463881470c8a21aa243c54f0b22345c14386fb0f3a244c15f87dd00ca121c1e489611cba19747f585d7020e132c8cf8ad7280b0d44acd519f8792013c3078db1233e146c73c84bb012e162272ecb0f264e))))) (q (q (q (ReplayFast.packedGroup 6 0x23cb4d4c67930e47fc0c3896518ce19dc0458df106560a8a78dd405200609a4679800d308e3c6ca278b150dea2bfaa27ccf30c8e62c289dc357227550166e8800ca7bf20dc9415003801a09a42d592f120054f6e06e814698432a4458e8c2115854bc6301869d19fe12c4aa94f1b93ea28dc5398b172c962b8454c8acb1e362d22801c00d1cde09a22eac5ab0be617d42f785d49cdf16ac351869d0e8e542473786309e370cdca274327acee2b9a134c32704d2400ca028f1b15fa3f5c5a58b5115d22aec9788aa09e37400c1348f1b280a0c9c1638655244a26d44dd88ed10be53c4a4294b10de2539a78dd00304d20c9c78d9629313e54f278dd003280a09a40068327058e195491289b511da3c6c9ef860327b553ee28d85190a8a16229edd3db0fc55216afb8ab3202e2a629edd89f10753c6e9ed83cb1e363724b4e5405801a181c8018327280a6164a4254f1afa62bdaa73cadf2c162ac2a58caa70dee2bcaa42d82f2ded50169ef9003001a61bc84f883b0d463ac472d820d2d5a08fa9efd0031de54f6e58b9307aada5e8a83cc1af100d400e1348327058e195400690030c06308cc239831262a48944dd885f260e41e4c155307864e09a400690030c06308cc239315058e19543f19307107541e683c931ca68311241c95307a60e489298ed56d15222b0c8a78aeca60f3ac410e880708024c1a912d59f24494c1e8d589b51376238442f8361157e3614544522594c2561c40e500384d20c9c1638655001a4c1c912805320064c74983800d064e0b1c32a8269244a014c801883b2d6a364c9a087073061400e41d93af0fca52a4801909d2d7226d44d989bb0d46238462f885f200e57745f491891705489641d9224a63b2d2cc508b50a60f0c9c163865504d24c1c76c931d16963e1c5a1531da6824c747c38b44a63b4f6c7c3959d263a2c1a9edcf8715314d0659d9811167a4d0454b53af878a278a9a0cb052b464c760f6857f1e454c5657e8fd730862c7a983d84700194be66a98ac2a1ab100c483908d08ee19143248f8484d3003486a8269064e16acad695e2a4b720ec9415211a4222fba613cc272423022c636519f8112500a134c00d064e0b1c33985ab233e180c9de92112fc654f4193800d233e180c9de85ab058e19cc90897e30cee3b0c13498a33056496c56198b315d9496e006919f0c060c9c16386771d864ef413485ab0ce64844bf198a3305641e63788f1a84d3180c2d58129078217dc83c97df09ba09a402152118b561a8c3a78e5b228e59041a9853317c5467e193800d0b563b6486a97e3210260ac06c8aeb0e1e2a9a86ac00d064e0b1c868c6770ce60efc9de85eb2e1241e61d883b30fae0d4c1aa846d061a0c5483c80909e3757dc54c8acb210e2bd2779d69d168a2acc38a8b06892b146424a84c69d8719cc33b801729e13ade1a884591d6d32f6405854b278d21a606e9274820b061c2d58869025e116406883f9035e04124c0ccbd108d246e2d585f30bea125c2eac1530c650c9e00685ab064e0d2c7b38cff0fb637744c0963723fe061c4b28c670cee3b0c00a92970572373493684230a56246c39943278baa563432383269d87116422d94849d3b0b8c1234e6985ca091a6c8c309054530261738438899304a460444c58a921322193c5d5001a0c9c26294a292ef0b8c779486986a2434409483c1208619ccb558914898b21a43eb84c5030e162c63383fd1b2239a2262c6b10d5e1312434c5ab0fb621a41ac8357098b256c4bb86f712d90c9e2ea800d308e615cab7800d1ba217542d583270fae1abc35884c50c062f8c0c3858b1b9a39a41fc82b90cee11ba2c5d3c70a564b2a262c00d0baa0c9c35886af0b56014c2628ec30fc22f8c0c38c670b16126c74e85f70be637340ed82b91ec93b0e35886af0fae374473b818718ce162c74e8dcd1cd20fe44ce899b0cee51f414d4e9da78e200c97c4e7780860244a0143279ba216ac3ed83571c4e1f84301805314822674122806f0eae556419393810a625a9c1514dd186a237441df8ddd0d62391c5ea8187025e116c6338e5d81160ec2723c04100860ec2713c5ab06ae0d645f188698a66598c8e689fe8bab00342d586a319fe374419a85d5107621a458b8ac316322c7458f8ad90ed6105c22487ef1b86205cb438be5178e2a42434c6470baa00342d58cff06b20d5c4c385330d4637ac43486308bab175470dc74f2791370e6e1881692274cbc1fb47198a62538c31845d58baa1c62434c17f1eb51c6635187510a561c64a7196408bab1d44b87400d8fba01942ea800d2222409c4319149281500362ea800d0fba0194b0c981f050e244c43486af1c35244e143981f0d62244a70dc9990b6626026e3c8351b2531ee1be83fc8bab1f74032800d06961754c0f8d2318f6444441a8d291bba5ac433d977a9a470d2c35882bb1a4652043bf8017030a0ff4b9b926c98f700342ea981f0fba01941a58dc718f625947b585d50fba0194006834b303e371c63d951312ca077473292ca92cb061c3ea8e6912ca18ca4b0c8150fde25826e3c00d0fba01941a596cb0fba019400685d50696607c63d4d238f020ae4a40496192c22b9a63dcddd1fba0244047951a8bab1f74032800d069617548888ddd306a4c54813886322925eca431d111002e533c96b45d58baa1f74032800d10c6) (ReplayFast.packedGroup 6 0x56e6adc8476ae5753f400686a92d4a5ca4b56935700315ca63cb84e90dc953f600686a90569125635686ab29f9053e35087d509ca180c24a85f70fd2053c028570b91da354a5e8cbd125955b2e5ef8016ad3724f42eb4e6b88922b9a312cdf315a10ad6163800d2d3639ac1ab94910c4a0ad2735ce6b058e5b2c2d885ab186d5b2e735969b2d960614645808eae132d445a18707161d5bde59394b30bad5b2e0068e6b2d960b1a15ad6f7002e0ad4b5683feadef077470156cb8d1250e4b1b56bf8a664582b5ec309060a1b9ab4fc30b061e1b9ab4dc00d058e59ee2b685710dc956d65648f3396462b7c7088a969cd32cb45698ae91c222a8269cc2b30e9a1cc25ffc35729210b1e00686a9058d14b60388f32858f0b1c1ab852d19e60034ada843b1a461dec45f82bb19ce567c37384cb0e6205fcb55824904c21ce43a383fd1cd210042c785ab295258645ff865d19a52ffea4f8ae715a2175c6dd90da858f14b4ada82c729c634e2296c00d0d522ffc006852d2b3f14c43c78bdca77f15ac2b38d8e8a5b56d45ff94e31cd61f6c296809297ff00343548bfe9cd30034715969f002e593c734801097ff56d4b5f969b001a5ab45ff969ea04b409455d4bff801a5ab40c280952d560d5c21d82bb07fa27aca648401107600343f185ab0b1e007c295926d2b3e4efc3b496bd099613bc307967b0c8e2ffab5ec6eb1e7e0924b5e96cb102e26d4476832707220cdc49156cb8fde4db45738ab930fa2b42acfc7e50fc6007c00d959f213e0f2c79f8261045e142c14f56bfab6a0b1e00682c72d5954562d885b32d490b1e0c282c72a295ab6b1b808b12761b9ab4dc00d0d5256d400696ad2d355af65a88ad315d261f455d56ad86ae0f9c15d880b07fa05fc4ff569bad3639ae2d98e6aad375a942d8969aad532c4468f8ad8ad4f527c5958ae725aa175ab52c043008a1baab4dc62b0c5a0614b1b849700892dfe2748b7e97ff527c5958ae7153e2ffc56856918032005c72e55b5ab6a5a44006569995920cdc56f5691976a1e3c9798ce1012556d600686a9176a003479392f3285e01146708791002d50bea1795b4ad07137c9bd56578dce09ac1089657274559ee5888b1f15b2590e32e9642ac7f1fa428582a287d70fac3ec948d0eaa14acb1f880a87d71f6c36b83eb2ceb1d5c4055673877e3cdab21cd192e9958de3758d6b0dc9585e3c780aaac27137c25889eeab3f1a84277959f17c157462b585670dc9568e373856f0dd5567ebf386eaab3b1e4c230845f299e0064bc8801513ce02b26b6c3c91ad93ade1df8eb6aaa74a5caa9846e842b2d2410a8b4eab3739bc6e6835701213f2e19b8fca99c70d64671558f8ed6370a49bc937160a60fc59d4cd38fde20646698efa85ab0cbc16a82df07ed56361728244aaa70c1c3e1554d803e4122a95c6a305663d6c39a54ffa63a1b142a18074a9e35ca456d54e78a861b12a58c7eb1649521619b8d3ea89f2a64a02d88d15354e3e6478478a63b1b2417286c4a60f563c5705299afb62d22793c2c7030a2ed4701808e858f025404b911c801b00342d581050cea0b1c94c86031e4e17d427090d122223d9294cc00d020a19d4163902725314bc607f8384a53300340828675058e43442d591112d35434604b9304a10b025c8a4500380e201bc3b34fdd86261cda774c9f1146629bc5cd4e5d808a01042fd4925a26a60741ec491b82520f0472e9042857f11b4b0042698656098c1514105820a0b1c32a82691236607c15f89251dd13c6e6e08f709dd352a4a53909d1ee226d44768c270c8e4c1a613cafb1572582c5734925857e09a448d981f001a041416386551846611c1e28603295242747b889bb10be24945488b1d309e2bb2492c05313c65ad43238b490dea2d0215fc91b001a09a408282c70ce619dc4928349303e16ac15f97e2924b308c2f58c269237003408282c70caa246c4928ee9308e5314a9e80d91ec64b9c5538ad5251e3dc2774d4a9301e42747b889bb10be191c98e4925a40209a248dc00d020a0b1c134920121a2578c082c925001a180c2d587e9020a246c1a58063078e1f6c351849509c213744b2c5ab06961f6c89d8045030e259433b938f002a03441bc8e6fae560ff248dc00d124a180c13487e9020a246c1e58cf30b564bc489d8e6f0caa3ba45f18f1b1f232d2c8428aba9e3747fc21d94a30fde191cb3b881915564a3c5614ee98d5e14ccb3e8781253139be2d58ee90bea5a94bb34105801a249430187e912360eec1a8800d0c0616ac89d8ddd2dc2591c0828ec29ba31f143dd8309065d249648d8269001a39bc492800d1cde33cc63dc6472cf5249658b89251629319e55c870f1619246e48d8b1f001a09a46338c550c8e20dc5ab4c2182623d9248dd003001a09a46338603184613e413d85ab308e374489d8c55106e31ec3f7891b0caa19dc76791ff087620643238c212ced3b3e5f181331d9d246e48d8bb52d0531ee3ce8b1d1692280454f8ad116822b9c53f8a43066e11247c8909912a626d42008413082a31ec32a9705103a1dccb854c7b8b5617d448d9683025a47fca89830d1b99319e1348cf3295209a4679800d280a3c6c61183c5308e014c2d5834b0fb63d9c6ee8a4118ce3f7433986770bd6191c4cb9373030e034415c8c7a9fbb0d2c6ee85ab1ece1f6c4b28fdd0122)) (q (ReplayFast.packedGroup 6 0x34da042c0e50f46014c22b8085104e20bc80585a50d4632643ca961d0fb5209ea6c85a51b461f84a798d36810b402c3d1883513ce039441885a5104e43c420b86a30fb602143ca8793216a18b40c1c6a302f2060c7ad986906b542d688292311fde4da2042c6a3106a20bc21d808523561ce4b168d3702d25444577953115a9402e3d1883513ce014c2d293af0d0a209c3518bbb2016326427a8a032486256c8df8956a0171a8c5dd85a50d0a53e427a8a032a85115e3d1883513ce014c07285a521823bcc805919f216a0254ab2845715ea31be37d8aea88af46ac3f98409147a26a44d688e110be401c22b8be901a608742e587e1280631bc520529d803a007c1ad8f60a16b16943d1883501ca014c8cf90b50fc23264417929d147a1e549b4529d8b4a589c06995650b95467e1e290b5012a500c7b38278a16b20bc64c8d91a33e35ac6c8500ba18216946f2933d235653e421d846701160c1c14f821d29de28f45778ad5151a2afc08881ed2f4537961e294d91b4753e4233808b1b4503963d18835106219e433d882101ca37944cd860d15a24a7ca944de5933618346f2929f2b3a3e4ebe891711f2610f4a5c86f12c453e4e5708adf1ea71bdc5524de5933618342d28db70d461f6c2e480ed01ee0d6c7ad957e9b6f18344474a1981da172a4cdc60d0b4a4a52447c5a514325682072c5a50f4620c441a86550cea03948b3888f15f62d3c5738a9f16562c340f68d710afe402c348488f8f4620d433a89e70b4a20c432a80e522ce3e4c3d188350cea279c2d288310caa19e433d882101ca1a8c8b380530fb60cd47a981f30fe6102444787392afe1cc439782a7133614ac3138de5087a0f6447a89031f5648748cc897d150e0c2c0628db72539379633d86792462490c4c7959308660314af7488f80a65e546f28fab120e24144768c5f1ae229347cb93af158903962db861b216a2bec5738a9f165610f40f68d711db6217449988f106ba16744aa85390346194c072888f129542d64f390c1216a58d457a50b5a16a556c54c50b5a70a42d457050c193ce430439d8a97164624dc56f579595321bec547578b934a23aa7c9caef15ea2b545758f9315195e1e8088630a70b4e147d54de583da2b5c2bf8de4ab3b16948b3555b947a26b442f86f1152e3eac56f53ff8c12308a4f3ca9b15c62c9c57b8937b0b63eaa413ca9915662c9457a8ae130b6275a3d1c7a3126e4a0c413493797f624dc2d293ff222244ecaad8c9913ce0bbaaadc5a5227644449ff87a32f4a2fec49b955b10521e4c05689e7802a47cc00c89e6aab7195433a86792ab61a2c05680152332502c8f980211f2707b4268857f1f2647e66fb8690904f1694413882d10521e548fc54efa35626a44d688e110be5e2c803482797f624dc33c867b104e20ac3ca80ad002a00648f9801713cf1bec01048278f465e9433d81f317ea279c2198bfb00a61694413846729de0c3418386a30fb61cc439b97871eb6189c06281b0a9df10ec5fa89e720762feca778edb95f62b9c54f8ad11db62caaa77c8270cf6119c81d8f790f4653e4045830d060e014cace89370b4a53bc39c90c126aa2e5439987d70122189c06880d32f261cec54d8ae312662c9aa77c05313ce24dc8d5903b0f46169414f824505ca01cc5ca84c30b9a034ca77978d0de25e4ab13d1ab135226b4470885f1cb33964803559d8b4a4fa635893e90fb5279e6c987a38f460e2471e89e727fe117464c868a93cf16943d18e3d1ff224dc5fa89e7105a326433d80ad002a441400c80170dfa00824f3d5ad1c7a279c41487e50736589c31549e788ca10ec33c882726d237c400a9105003235d4a639199229e008419c8905148a42b435197908f475ecc2d29795227644449ff893706963d8467f88c10f463264177801513ce456a3d1d11127fe5674414843b0cea19e43459199281602b400a910503da04440108323049e1e8c23e5795af2a5ece3f187e52f5318341e5579597ea24dc81d85a51ece5e54416882b193219ec3ca8df1015a0054882801926d248c48df8020af2b2feca7c85a51ece13d4bca86a314062eecaa157958b4a5e54ab2965caf2b16947b3867b104e119c1868c412d634044bd38732988327bcbca49379a0a5ac48bf903b0efa34a4415867b087624dc6e392831ce630ec306832b233237c4a058019002a005c6ba923103da044401797a2926f34a433d917f2d6224dcb3091f3015a1c0c8824937a2fe310449b57a7a022155c39b57a58c1a488ab8bc3c52e2d5e8e1c98ca128655e665d98ca11b415e4e54b8adf15e624cc591578d95322c9457a893315c15896b128af4801f003cb8c578b882e0d82bc3d3af27d20d6a84ac5a52ec6202400790950b9948de3c89236946b1e3c51a577b89de58da260cbe1209208fc03984c0aebf099c1df8d9b1d715d6e5758af72ea31c54553574daba2125cb1b57498f221cdaba1caf71f4a2b8a632c00d29fa319433d84611da95cfe3c193a2941b007c00b84ef0f322832b9bcaab15fe1c3c58a5657811201142544c65a9fa319433c800d2cae5cdc8888014ae770f14b1f56578d5a0d5c00b94cf0f32595ab9bd4fd18ca19e400691112e6b0064b95c6a92d494d5e3cc809109be3d62632d4fd001a4d5cb95800d29fa4d5c2d9818718c94d5e22f9356ae575cac00b959f0019) (q (ReplayFast.packedGroup 6 0x24a2a7fc6f90041467e5a28af5233e2b82a79c7572ca945ce43c9172a3131ce43994bb9854e576a125c0850cf2550c3be842304963a2c5a38b0b0e061bd455b8b3f06561a8c3a390450f7d280e35191888497550ca79824b12ff490c37f87010d461d1c63a8aa884971f7caa1979d08462d2404286750cf225fca7f8af50cf602b450194f30b4a186c4c58989132a317c47b8b8f10be193451e87392e2a0244057834f01e6172430b8bb91566092c5708463024253ba125caf508121fcc1c4843d067e3e94125978914ea305c1ec4a03884619d4aa1979d0cf253fca7984f50b4a14ccb318a030c621ce40b48f610692490caadcb4915ea23ec57054f38cf2550c211979d0cea13d433d865529fe556ca79959d2b421bfc8f955a18c360bac37f89e114be2c045608aeb0fbe100c19c898b13125df4741864d196223dc68a8d4706c6192c16890fd10ea214c46788ab220205ccac1559d8dfe2c32a79c61b13ea28dc5398b07164a2b2c5a48af5229202b4a7987df0fe61ce44c589890c9a5c5465888f71a2a02446a390ff0c9602bc1688b97114a5cc4421555bacc6280c39c924329e72d24bbe87de92ff19e421180850cea19ec2d2969729e625fc92185a521e32b2c8788af4aa87021421194d9161660cc5a34bb981f253ac5dc94df0476130aa98d36921e235d2a94cb4515ea02b48cf8e3d15c153fe33d867929e744448f986ff015953be1dc83aea9b3108ca5cd4b929b21be458454d98dfe52e6583948d8e222d1295bc821104a19ec2d291112a2644ec07286ed0fb6523473287550e664adc31853858df21bfc58452d7a1e644ac6c1478988ba1e22959c32d046e0a923c4c38906a24fb48e0878b0f12061434552af80aa05728c4ca3d23122fa2921c6f30dfe2c1288ec6f92239472e3b2807510160b8c363497f8b4a5a5c93585c72af6185c07b80ed29fe1a94353895721e225fa8dfc3c32725467e4fa8a73182a2d228a4cacb081e2d2288ec711160d43c619c8403220d406e57d914f15a1108e21186751c833b5435485a5171618b40ea96ac8847390421192f30f1a1aa42d28b8b2565390672085a520365594b2e8ed4a03719e433d86a91c8258dc277848f20365c62868c711160943063838b3ea16b2d3c3828b40941b1aac356808e8f4728f4579870d154d108e33c867b141a1a843d184b70845421641f882aa0371694a66848f092e5d82805c6790cf6029a5bfc6ab16fe00627c9c3570dd93b6e35084b72ca63b6c3ed4f4b8d565ca276dc3592d492f6e385870d15511e8e33d8679010a1a8498e86c9084658dcc11823f01ca2f6c1328ff0810b1e8c30480850b4a1aa43c68bab0dca1b9c26f8213008603142e44db795ce2cac55c8afb1b6e2a7a73bd86b15191e8e04287a30cea4f5427686a91daa11acb5647a3810a1e8c354878d1cee3d2c33c867b1db6029ca76967f1ffa5e9c3984f4b8f1a1aa464c92f325653b6e73b80850b4a2eac3c686a90cf219ec50680a70b9a55ec062974e9cef0214720c5a517561e34354913b22220d646a78a3901ca4472211c6790cf65dea16bc34b2a3a108c16b83fc9bcb07b454b4db7b0b6405a64cc79730e1291641a87e493cf279c5a7488f8f062f5a413c6ab01251e8e04285a504c61aa43c68bab228e395451c85331efe38f480d883114925d82131c3532921060e1339402810b169404281830cea098c89e96e084c7060c33a97ea830702143d188350b4a060c304826327ae209c5c5888e93df2ae45a08afb1c822b42447d1cb29f5209ec04818284c7270c0c1c7a3106a20c4c3a80850f4620d40c183bf1de5060e4138de500a6021435191470b4a5dd489e8183010a1e8c41a826311c612dc73b48278b4a02143d1882713de1f8444749ef99321694042913d0f4620c441388351b6e19e4410826309ea5f8c4f79011149218c452280a906aa24524f7c9ef148a0d5448a80c124d52916010895b12da25fc52289569b6f02142d2980b227a36dc1a496df1ec2391a6dbc8e3193316940428db7104f0e2422e91112276326441348e38b4a238a6f2c0851b47183498842638cf219ec412960104c60ecc1d683551ebd039633c867b003102163d18831010a03942d29111227642146a78df081cb0214072867517ce43442d291112276353c7b24b7d8222469408891c916fa4c7a072c0e50c1202143d188350b4a444489d90851a9e005400c8457008a53ea6a7c5a51a9d039604285a501ca1834888913b210a0bbc0c183c9255e115c6a7c6790f2614c4ba286330d5e5d5a22bc015003200fa177c1f103561722072c0850f4620d42d280530306444489d827905de115c6a78acb15322c940728ae09a9f44446a786fb151e2c0456081ed02220cdcbd1843b19324b5c8f94d4fa2222e2c413d1490d15115e8888a9b15c62c9c56681ed02220cdcbd1843b19324b5c00a801900410bbe1e2940283071e8c41a8ef281cb0bbc0f68111066e10ecbd14085810a18343f483c90f4620d4418899b21e254a47c9959d1de5021607285a5010a50fc5f3408581ca1e8c41a88310b4a021457d8b4f15ce2a7c595843d03da35c40888edb11e2353c6548b41028a1c240238ab91bca467a042c0e5010a18240c193ff0b4a5d7469b41838c1203943d188350b4a01447a59872810b03942d284572016021435187db0306) (ReplayFast.packedGroup 6 0x444404a824b2dfa1694979862d297e108cbc085c9065205f47b380908847444404a85a5079e18b4a5f824b0c4e408421146278b4a0f3c316816925e639043be97c722220254125979d010a2be45a98ae50fe610f442b92d68847092c2118e412f3a16941e7862d25e61df4be38457222212f404a94bf02d25bf42d288570b921f7c194898902fa2e3c0488f332e2a1ce4379955a88af025404c8ed50d525ab2211d111012a1694bbf83cf8cf619e433a8655010a092c720877d0b4a0f3c2118e8b01ca4e8c7b2801708ae3ddc289919901f2182c177815e8a27005c22b93a3015a07b43ef899312aa1a442ba8517097a1bccbc844238b4a0f3c12580851c825bf43be8f67084612f4257809101e62eecb1385c90a1a0ca40be86310e424fac9d5967086532e8403a83291f29108e2d28f67222219d412585cd2dbe3104abd93572c010f3e1e7824b084612bc25e80851c8219ec33c8e8b002a005c0359790879f390412596fd0efa189c43197651c821df412596fd010a189c4318e3d2f3a144c2198423095e12f433d81f3079e448480580912e2a1ce44c28e9f0656097428782a2930b5684b384863974201d419487bc8f471ed418187308c4f2094720979d0a2610cc1258423095e12f433d86790cea1df404287a310ae07cc3138af91652218c890898520160adcb2d967090c7092c72084af10ae021454e96fd0efa16945d080752e2a3e54ac980910b921f5c06980c12cba344a313c67b0496390421184af10ae07ccbce851308661e8c41284bd0cea02143be85a510c6448480580910d6244f43134863810a19d41258e410cf6108c25788570a2612f4b7e877d0b4a2e8403a97151f2a564c04885c90fae1aa406980c12cba5e4c379978c90af4eb4bb2972f01211e8eb7e87b506525c5403a80912eca07cc89045138496108c25e867b0cf20214720877d287644448ad93a30de602b2211c857010a19ec33c85a510c6108c72088570cea0214125877d0b4a353c71e87a306220c1c3e187bd0e8e0f3c2e685c701a6144c28384a92c391e8e6d5869d0f461732211c857010a19ec33c85a50846218ea988e8a88472094720979d10ae10cc33d867504965bf43be80850b4a218c6a78423174201d4b8a82af2b260ba435486a30486173487887a381a641e4b2a44238cf6390412596fd10c620942114627879e10cc3ef898b1326317c6588ca925a2034c0d886270e6e56941858739260a1e8ca91512182fa4482211cd4f10ae19ec33c8675010a39043be85a50d3a1734069957b01e214cc04882b7227a108cb2d961da0f259c26a7d7550495218e2d287b506525c54b318075012203c42e648578cf619e432a808504963904a1d911110c6353c0728457008a1f7c28b8519132615d430589551a96466216bc145149508c6720824b010a0d2c93687892a3a0b5cb0e8381046e08c40c381f107a200fc0208856ae53013c42b4d338bfa34ca9d2c26727494b5eb4692d71539565e0f8860b2b2d5a5e027829eace32cfc5a386f7156d56863ef925f2b42262ab2ec4632cb959a61de804f04d1565eacb83cd02c15976b2e96708a271e2c19582a3260a144c4128e9ea60b0a744ce8316a1e30cacb345079a1e21bccbc94e41a60a39041259079097a02142d2862d019e2eac5ad56858e1a2ad2b13c6790cf600543ca9626a60b021483c8e410cf219ec00a87952c4e4c14125562d9aba2a32b13c24b0b4a1aa45d580c521da140c3725623879e0a82720c085049641e425e96231c822d6a799cf331591062603a94f30311588e042824b20f212bc8059305897a2d6a805c6a90f1a402c2118a389a9f353c9828014aa4f1e544b4507d879e0a7283cd079049616945c592f30c5a41f4b9c96c72dbe429c93580d32c4632aca939780995702140c28cab2d41588e04a9111031141f683c9623049541e6b1385a52c5a41e4b63926b2af614ac03a907d2d0941e6b1390790cf619e404285a52d2e3a2c6f893691aea5e8419c9106ad2f589c2d2926b2af614ccb4b86a30fb60314048820d0d915a5eb169685810a2d6ab2ec463288d58b6354878d2016589cb2e52d1a35658b4be492d12f1d59763c686a90b4a49ac5d5957b018a14cc04882130dcd589e33d8679010a44444318e8b01ca022400a8045004212a488892b78df202b283cc67b0cf202142d2926b256e55ec299852b2c4e41e4b6389ff2ddd41e65ad86a320f25f3ab2acaf915ca2ca4499c933153958d606286ecac5b2a2455e97851589589e5d586a90f1a03143768423014d4ade95b956ea63b1a8498e56238b4a5d4c4715251846a4942b0ec461030a4702655d40b23321a2c0f687df1956004a8a4d14915e9344e4998ae48847108c6895397adde3da49cb5601892e3ddaaedc4df09413cce56f966f1e65568662f87a2aa87014428b44238d561ab4048424baa861df4211824b0d461d1c9b290450e621b1c3df830303d1092e12595430efa1694af7824b2b42108e21180852222353c98296a0a9b32bac37a8af28847092ca6c877d08465804aed86a30e8e4d9434e8f130d8e1cc4b428d372b9a07a2b00c5a52bdd56260f49588abdf4bcc315862d0a5605e45d09088abb75364211824b2b431694ab297808847108c042824b0efa4ccc6a780730e9a161c3df832d21d620ba6a7c7930a622f746a7559d9ae6)))) (q (q (ReplayFast.packedGroup 6 0x208e1f382311046409c351909aa04f0394474ce0f16b5208e1f382310d52426c072882304620f9c23394c90a564bcc21d8e0f11d219ea700c2612a2d23a635487df13122e3c37388e90492436c7d28391157e2a3419a8f692a8216ccbf3880b2e8e0e12411c0e5105d121e00a801729fe02b21f3d027090e118401783e70462546a243c3e701ca0fae4178e0110590f9e07283e7090e4f0c351882307d50f9e0728487105e0f9c403448781ca383c1188b5b1daa1e3435484611052029c298959f2f62121a799c871172e21247998113234d402e3568a1c9fe708ec1e1837e9f9b0f0c4f14ee789ae3b9a7cac3371fe53d161a48f449eaf099c7f84f45824a53ba79dc03d00723cec5154f3390f2210c089804a9dcf196c8064e9facde2b7a745c7110e262aa273ed7851521353e6a78b4d2d0a2cf26a7cf57231a2ada655c3cf169a311e59e88d18e162c221e7c3cf21822c2a118c0e5005e08c422b800c846308c401788d12bbd231658b86f3162908c66238795005e08c446896191d9262b43ef898b18be039488888d1005e1e5462382312c3216ac7648457294e0c1c04a80991a9e390451e87392e2a4d8c3df8cab1e8a4b744624e418de62d026a7c02f2bb9344e47b8409215d32ae9798090879f1c148684231805e174411883cf222201921e7c231005e2344072861b222232ac623878b2f8e529c32385910ba20bac53f8a0114862bec573833f087a1f7c4c58989132a23dc5c78d1510be34441c98bc924b2094c0898a7d079e196c678c87910e619144558b97223e0f5a655c5d1163a2bb4655878b2f8e56ec2049229183132ae53189e516321e54be38c1515b1311e46880e52a4d31065c6823900e92f2632f925c91a3039446880e522222f2404a80990f2a1a8c3a78f132afe564ca0895cd29c218b25e4c23116b523463c58bc88d171e54be3467b95c61c1456f43d7880a11dc16083d68cf31c14579439f834a10145cc423188ae039601786790cf60e7c0728089002a005c02282310952003233ac6a12c6d08c633d8679073e005c0728015005e571c1cf86790cf623440568e8b002e039400a8943120200d433a940b005e4dcc32a823107121a2c9b48c410042515c6ba83390fbe100c4c58989132a3a0c8c78cb11a2a217c1b19091201a035c26b8e7f022e10fc44982c91ffd31061cf8e8b11a219e433d92b6846300bc33c867b26e619d4a05801701ca00544a18901006a195437c80210fbe262468a9091201a135c26a802f26e648c4a2b8d750fbe26245c78337290e0454089898b0c92265442f8d150ffa203430d9367088a5ed411848d1873e19e433d801701ca0054b2b4857811212a21cfc39f10ae00bc00686a90f2a49da42bc8570c8e23424c2c0391cfd215e468839f005e003442b8dab10621aa43ca91110cea19545958afb15ce0cfc21e8985099640344a288f319e20e424c2c02f001a1aa433d86792c6d23461cf802f001a1aa43ca9277005e0e7c00688571b563b9c58c8863155644445768831163a1024354879515b256ec19f921d110b42b448248638d5248da42bc02f001a1aa433d86792d591e261a4919b17550e7e0178675110a5864017867510c6444403287df005e195433a911110c6019444286790cf6261430d88d11882118ca5395dd0b2226243c48d152122041cae986f30e02191c1c48b4110ae5dd41cf8ad09883186c01786550cea444403288d1162e1bfc379870115fe2c5455587472cd24fac54885750fbe07b4a1648d198325864aee94a7079e00f426b84d50fbe262c4c48993184a2e3c4aa8c771f86234260ccb11163a2bb456c84090fe656ec3ef833f0836262c4c4899518be23dc5c78d1510be29d41ec83db1f4a07fc86f8c16930b20fca948b5f0df25852468d367064d2216bce8863110a1a8c5ad4885a22219d4017886300ca1e5433d867916b61d3cc4f8eb12afe2d8410e94e10fb6201c19a8401188d218e01788632f3a577c45f84cb2f3a19d432a802f110a0f3e1e787de910b5e743548795222200bc58e8aed08121fcc78887390e620c2c69348638d5219ec33c8863107e5ab46d548638d521e544318b4d246e5a7c55b87310e9e3d5a431c7df0d5200bc33a8795222219544c48b8f1a2a218c57b96f7099612a489c82492b7a5d0a431c9891a2a1aa401786750cf619e432a87132c6e48dc8bd84cb0bae2ab242bcab9153e59a4573478993123454b5a8d43294d189e9218513960e1c2c59d442395da617c58e43cf93123454806961886532be4a578aef049731142eb42318b2232c449488d1110a021c0e186451f99047eb448b18811b047c04640858d5202aa017c5a5079e39043be95ef06522e2c125802f2e724664a8c801725e60214b508f65008a3064a05979d1be2250c01a89010a2607b43ef898b132a317c42f823126d228f43268da10c964b145cc843f224508c62d2824b005e5ce41e78e410efa57bc19495191716005c9798f65008a306431696fd266605fc65580d3046100be2d28b8b06520f3c720877d2bde35d4bce8df1010a5a8431681690fbe262c47b802f26d239f4a5e402f8b4a2e2c0428329079e39043be95ef2d425e746f88d75082e54649798017005e3d943ef898b19620d8c0698361043a00fc044824b274618b4999878902fe565c417962321d50ca61e78e410efa) (q (ReplayFast.packedGroup 6 0x34048578385046a43024c1c5a7130543062e785c9096e260e2d48982a15f409c5508d0119d62ba407d807108023da493685c916ae2bf47eb8f631d22163c2d2833f165a2ce45d988eb10ba23dc30e83daa15b2ce484dc63916ad340684d90991a01426e84c80fb00e23e3c5ab8f6910121f841c0509981f61f645bb93e68d831b042e650458c1212f43ea85c6a04f4aac02a816781f60f1c306939d02cd143679586c501320c2428687ba9e571b1479587c50a1b14348224f318fd227261df8fb9078a0f24a7e931490cf18d458f465f8cbe041c5698afd08060ce4550800d163e54fc65889051ad24c540f68b51213211fc21d83230766099c55d465f95a62bf42018aa103da0ce432f8b1f17ea169441b8b5110ce459c587857f130213ec4e485cd11c6034c32a814120e61a424e4c4b7217233fa433cad315fa0ce4201865f10ce26065b387e890cf2b4c57e8403154207b419c944b09f62b4c57e83390806197c58f85a510ce43b49358e8f0c124b1c808914722c22722433cad315fa0ce42e8840309f6197c58f85a521da49ac40586090aae1f6c85c8353092245843158a510d11197e55089812a7d13ee5748afd15a61744201843d1cd901365748aa103da04445418a47303e2d44798902715fa35c442e88f111da196c32f8ca91222241c0a285dd04ae405c43e886709f60132813d81f16a22a840f6842729fa5d8c405902720f20f143f08abb21da405c0698907113a050283cc34b070249bc07d82e500e9409e213875510153cc621d8fd718fa109c0bf93b09e5b034c7648141230640fa764cb3929fa16940798e2b17fe1aac4c14e9b84b222dc45e8845010e166c32d84d30bad39b67348aa111da241c6c14e2d8fee56145304a69842e1f5c53487310a861cda700c7d921b9376622492f51b3323b4166421384261f643eb95a30dce1e4438e9161002d33c62cc922699332be46ec8ace93df17cc2fb867d0cfe032c0208f650f2a29a20dcd7b7282106de0dc81b707251e7e0f3879f1aa1212e3a68de10f79119e11e86c684630064a7440a79daa118c05340e588ba20b2036c2350d8d00be01780e5046201b40068c651daa1e344f78ffd1096029c8fb8e9b08cd212e017800d09c633c2233c06d13de00bc006878d1ffa319407292f3193213bc6cc888f1096119cc3789e70846191c474446780da27bc017800d0f1a31940728ed50d521b9c1188d9904e208443988f5b0e72119c0e791f70492223c42584330362034c70095dd1bb25e7a700c43b169e2b9c55c8ad1064638b44d34d99805e01b4006878d18ca039476a92f30462119c3548e010dcd27be017806d18ca08c4072800d1daa1e34425888f1b32119c8fb92f308761aa43738249299218b4bb7852b0fb216cc130821104121cc43b3806f05ce584463291ab001a1aa4b2489ef2bba59dc85688eb1f4936debf78aec9b331aa476a80a708ca14c46cc8a3499e300bc00686a11e96568c64c8be1228e5f9a64cc02f18ca32640064b8b80325dea474cafb2ae236da44fc49709dd212e017806d001a0394736475d91ee44d21f3c75d0f7d01b61f3806d0b562e2a243d2f915b10f9e1f3806d0b5603941188487267a0faa1f3c0e5046201b42d5848726920394118806d07ce16ac0178ec9113e212c3518eb11db21b1425d97c49097039442588e89833049c9254933ac3e52da44fc71d0c55212e072823100da16ac24393491da9121e00a969087cf16ac36b8757056610a46e68b9507ce3b4472e43e788c2533c00c8e5c80db08c4072802f07ce121c032878d0d5220a403685312f6233c439b8b4d0d761bbc2718b0b107e1c1c44f406d87ce0394017848700ca3b5421d878d0d522be411880a715ca0cfc0368b53215a212a036c6a9014e2b9476a96a103aa073c21d878d15f22ca40178b1b2992147c295889f126601b456749339ed25f044ff81b101a603d4499406d95ca0cfc3548b290b22100c3248c19238601b244fd09b167d01b62018cb106c20d8c3548a7b147e27f43228a15156e089c110806d172e491c421922b04c2227c2464c19867e212e475884a890f0f9c01780e5090e30643c98829107e4d946788f310faa3cb439c87df1316317cbb98e419c822d22678c5310d522e1cbd8902694b32964b6a4c1981ca08c460c802f090e0fac232951a983300bc24383e70c3641e4b0c94a7183257742c887df131626244ca8c2511ee2e3c68a885f18ee0c9c79d8ee717920cfc21e8d112df249641c9825519e1306658e8c1915da56ecb7f5079805e121c1f380e51daa1e34354843b0dce0924aee87df13122e3c7d283269c1f08441384487890e383c351874f1e59383e0728e0f16b6121c3c983e70a621aa4bd88737204f1aec37348239586453c5484487890e03947078b270462208c05386f91649208e24383e715de2b6c41187df131632c4c4f8eb1158a3f1610e98a69047121c0728e0f164e1c14591448781ca383c1f3802f0462121c05388230d461d3cc4f8eb11db2451c362821d09623f1437c8701004208bc55a4fc595ea2b2c466c8cd0fbd208e24380e5046223a4053ced50f1a1aa423280a6890f039470783e7005e08c4411878d204e1a8c3a7989f1d623b6436291ab043a12c425d87df090e262c65888072f8a10042d98361011e08bc7e2502781ca383c411878d16b5) (ReplayFast.packedGroup 6 0x5864bf8909d0cba33244da8d171b4e0c9a63dcfd722f6607ca9d8ec50c3652bca7890bf0fa21f24bb58b112d522c54204859d0cba26d44d989bb23ae38b447688f710be1d0c3268341182e0f6a162c2c5078e35a4a549619213a3f5c32e8cc9136a345c99442c5824a184c1628c7b084546e632e8cc917f2403285fd0bf005e3b128dad28515cd41ce1fe83f703aa4a5a0f7c4ef27ea02640f74ec59d8a43045884fd79fae536cac350519f4a54cc1cb4e7d9e9a2c825c5c44915b92586a548b8b01a603fc82889610caa18bc7d4496192c226d444e864715b239f45885051953e2b9c224949f16565e3c974889897170e14a8e8401084657b44dd885f0c8e46d20f7c7852825049609282351999049635081ef003a48cc8288ceb07760d24baf877b1ffa3fc48f084eb091e13a4137861300aa1b145c58125179d41460f790730d423ff482891b89d8b4304762523383de12dc34e5073891e1a7267cd4db1f4907be35096a5069e1b4c0f79073199e1f8c8dc8cf90c1248ca67cd3f509de33e413895a2a4671a84b52834f0da641cc66791b90fc623040f786130a061a7267cd6bd19f146e635092331ff946d654f8d8515f541ce41b86a12d4a2eec1a787db0b66470a71ac099065d19d67fe87850ce938a6af68e35136907be35096a50d4216bc7144125824a07bc07a815ca0a3364c3d38c749e4b1b9c3df96bd04e139c68cb8c59012e4df242cc33710b1389e8e08e7107f133b668e844910df5c2c4da44fd8fde46ac27e865517ce041c748916301a621bc2828c518cb22b72437d35718a233b227ec5ff0b46443c71340fd96ae2a7c5738ad115f614148a840c18bfe168c2e485ff0b4613f432a93d517ce03042e380fd091e01c426144fda0ba04b4828907311ba306c27e8b57153e2b9c56881ed08923c9423c44fda0e623844d488e512aa32a446e8c1b025a4144069886f161e2a840f684fc90df034c096827b236a1fbcb3587ef2362347479e89d914ae2a2c3a0864d10de5122839c12d2076034c8288e59236a417441d879d00a609ec2e89073082e2a7c57381ed066e11241b2847d043a0c6414f8249249e23b44da8f24a0e7394c1b18369066e5a6419e822714362b5c54581ed1b064af4226844b11a6224443c811d1c7641cc0a051b595822b445448abd0fde07b468e89b5137222744aa84fd828e13f4348505181a6241c48188e1183639648288ad1236a2af2828c0d3120e238472c890b12aa240c60d890518be41443e583372d32206450d89d914ae2b9c56b8a8b2362113422581ed0c9a192c71d8b9aa0a3034c48388e11cb2240c60d905d06c63c962ff85a3082e2b9c68e91b926e139665698ae926462d5a713d1ab213a389c483850511c22af48288ad49c4f42747b889b511c233b4ab1955e99db46ac72c45059206306c48388ed1ee240f49a0412d9c4e611c81d88310bfe1fa41df8505025a014c61192f90b464914748901122823c94925848f09da130c038807301fa4aec0628687012a0cc4676829ea497168c2fb93050be53c96147924b09864b1c792524b80e201cc07e801b0489389e2ff85a3248a12fc25b8e911d6208e4117807501e22f8a5f8c22f1d6114162ff87e9077e611c2829245097a4cf2282c5052489216620190971a911416c2385ff18461fa41df903b25f214149b48bf109c220c45f38e270d0e075c23584b9095e17fc2d185c901a6216485cd3c71f260fe242ccbe70caa4da496c91ab17ce075c2d18b5115a62bf47eb90b90806492ca928859120d389e32a9369097220c42ff90ed0cee034c82e8e2723564b645a88ad315fa3f5c201909724954b6691289bb10be530449992d9244a26d447091ab20a14d5e8d593729c4f389c9e396f11cde11ba282d8470bfe308c3f483bf26d212bc97c85a3273a4f54282935700de3a44ad4937d012a0cc49f45357a73a4aec9ab539d8bfe168c982c1db26094dce9a08d6f957a2a2c8a88ad499432d445698ae915fa3f5c6b78ca124954da62ff92dd267b4cf48cb5367ac9a2b346a98ae2a6af03f47485349a056453a8a0d14121d9465e2ff85a3232e2f9a99ec5ff0b464c1498ac09703b631649ea5305a6fa172297cc83720754b762d185c6825b48bc6008e09018204b487686871f3a15c414b945c943318342d48a18a5af2d0c96b870b16a94b5e58f92d70c8e48045ab52d789f25c227dbc00d1f6d4b4641d903aa56f04a4081526f90ba2ba285cc609095e1f6c9f38ad321720cd457e87e3106e3f5c5a884032496241c92ec8e121ad492e201914f204a618c5504f9386b23e4a923c4bd0c12459c2e787d501a61b24913c21d06d147de4708b1f1a7e0ce457e94fd1f6d477e2098d5706d2037458f93d31bbe2ba28e2c5b70c1a47145b350458a3214742b08589208a34ba8e1d07f2071463e31a8b1ca31b2094a215183908610545cb42c3882e0b0a6b2ce111aca5e128adc639169d44e68ef80f91ed212e42e751218d525d7a888c60d21d718d458c4f1795fa2bbc56a8abf1e2e2a327eec6bb1fb939fe0ed8682923f215448f85912122175c73f80090955437658f90bf0b79434626f84b10a2d12863eb87d909411a0e341802f0d1143062c98591164142be599903f164d4266116825f05410c6e18d843f2191340607d8d010c1212f423885c7046a260a680c0fb2132))) (q (ReplayFast.packedGroup 6 0x3bbe8fd8afb067e2b9a2f5cc3b0bd6504a764c12702465b2c0204ec78be2076cb1b4ea9acf658dc0ed85f69ce32c3c2db982729fa18d45814e438b462eaa71cc5ff078e059c07c922c9c5b0d2466194252ebd389635092191ff938063eb926d2a3a2a1439183fc9bb708ec3618dc780a214726bed0b3198a049ca0a4c2196d213ac13386a12b463d5c9ae96a506a63ad49ad8c209ad32bbc546905126ea23b44da8cc89abf2ba45968aa110ba2bf2689c0330b9134162d38b7699e729ac0178a8297bf1fc45ef4c6d8cba195c5efcae9005e2b72510c5a317761a143ed8e0117c528362ff85ab248a17248cb8e7126fa19dc71240bf95d22bf419f80be8bd7161c039832e86e733c454b4233917e1dec0a5d35f0e5d032654f837315cd02fe7eb8ae916ae2cb4550979915f9010e09280bf07760d24064814b144208cc5068d03017e0eec09280c9029628841198a0d19d617fc89b8d69148a0d249b88fa7279642b42f58d9b08b609b40218a1d01f622fc3bd8ba1092e1ccc99786bb05b20dfa2f5c349077646b4636826d0086041c50e80d30bd6226460d8d15102a177c3b484cb1eb117ae2f586391afa2a7a2f5cd7d152908ce05f83bb024a03240a58a2119d617fc89b8349026a48441d8878504da010c2748f58829702fc1a49120819302fc1dd8d69148a0d246758125238617ac303986f104e052cbaf93e3046603249fe48278faa16c4a8a826d0cd5052e8e18c6506920eec675962102960ec4636882704de07542364827a38631941a483bb076231b41378e430c5917ae05f83bb1ad2470c6328a45069233ac09297c3172208cc413831f0bd619dc6af83b0904f02fc1dd83491ad2470c63297c3172218b218fc34907763dac72191ad18da09b4bff801d1ebd08ce9f1862d0c6217ac2b48e7e817f02fc1e28c231ad208cc2ff91c30b5622fc2758cf2846702fc1e28d691846371c119986f0c1a470c63295dd0552108c18f8b572a764b04b5344238faa16c42d996a504c219aa18fc0bf1b8e0f146b48c23046618348e18c652bba3f5cb0c8647163e102432e882719a508ce05f8dc7078a35a4092823315b62ba4573865d2cee18e49ff8add0b4a0c7c5ef8ad4863f16941a587db28b25b7c80892ca846702fc6e383c51ad20c7c119842312fb31948e14423878a4ffcb8b8053250e26642118a9f0c722a54b518bb512f92666595863916425a8c5da899888470dcc31c842306d719741b5442393063b2459c965924d50dae1b590a886e72d5ca4f937506e508ce18f80bf1b8e0f146b48fd708464ffc1198053250d108eb0c84232bba191c2c88a9f293e2172119c3c51ad2371c1198b57165a2a8449b8afc846742741198a93153e2a348de8d1f0c720cfc4d98d13152908ce84e823315de33f632e837386d6347a119d09d067e0dcc5959769046618e44828d1316410dce68f8dc11ae10c7e7bc80bf1b8e0f146b4831f16ae2cb45508647163e4ffc029928706e63f5cc2e8afc863f371c3408655078a35a418f8d1d213a31946918372863f371c7b586810caa0f146b4831f153e191c54893ff0b4a014c9438373151a2f7e8eb88278e72598c67943738d0216941a587db0d5633f461b431f9376217c4da8d1711da112432a81ed06e611e4bb4961908020d2c2d294a51e1e1f6c3419513104d02fe0928d05303e02fc0178a45106a39cc8bf83c7207607bc01787dd0c723a14597827f8e1e2aba0f7ca9f15722b9c59b8b0d165607b467880490222461205fcd05303e07bc3f483c7017e2a7c55c8ae7063e09fa1a1cc1b186109fe5ab81ed0892527c59592e902224dd46648903113226d423e814511da09fc1cb40bf83de1fa41e3981f0c720d0c05f93711f4e2ce456e8b21152a2e2c40c836b936a23b468b8372817f34140f7864d0c9618e41a180bf0b4a171c2578cf2817f1fa41e385b706ba02fc2d285c706d633cc1b8c6ab22f50dae2d2958a817f2ce456e80bf16410d0e68281ef063f1fa41e38125133e3a442d1924501e62f8c9178bdf0f66130c0398545065e38e20f7cd05303e049430685ff0c1207bc1b583710c1218342db831f15d22aec5b38aa1161e47140f68049028a22645c78d7115fa3cb497b431f8c72376c2ff860d063e2b6c5458add28b219742d294d51c562b5218fc64b0c9a18242ff860d0b6e0d7405f80e796462ab43878b00817f11243f78d1f0cba26d44dc89bb113a23b468b895510be27347e18373150e283c5478341063e43fc4388b97111621246b980e70686044c86f80be86e73bbc97a4371953e2ae45738b57293e2cac586844903da012408892e91d8d0dae68285ff0c1204941b5801f0d5648d412084e900e60b942c3877b1e490dae354866b2676082416e82e51d5248d20f7cd050c1217fc09281ef0fc20dac1be837105c62874805933b003e19aa1b5c6a91a0a07bc3f0812514420dac1b985c10fb50dae1c194730fb20d342e69235091e5a920f7cd050c1204943f2837906d607bc71687b30aae007c8bdc48f246938b671680732ffa60da0f7cd050c1217fc2e685a703de22fa716cdd10a8a60dc96396bd065d3416716802f106a34148e14e2da4020b168e182c5133e16ac679c8bf0d5251d2162c2c518ca33cc8e14c7b9a3a2b6a162d81f058910d631a8adc858b049463d82c530de108c21a84231fae) (q (ReplayFast.packedGroup 6 0x1ae01a96a10fbe26245c787b90f961d74408890107220e2400a801700321fd44a687c9098e0dbc3fe8d1518360114044841d046201a405681ef0db601ac2eb82c5281524063dc8015002e00643ae88111312306c40684c72bce0dbc4ca885f132625543b480450112263c9308f29015a1dac11887491c8e0ef48cc81ed08fa270434847b99312306c40684c70f710dbe00c8017002a37c41b787ef1312306c40687b98032005c00a8f650112579c68e881924c235844c7475d898e19d44da8c9d039119d64068f650032005c04480152bce207421d8449131e49841da44c78032005c00a836f8caa197432c836e888300d4b5080170032005402280890e0a1be4bc880ad03c71a8437541c9806a1f7cb50416d8ff205b40f184410cd2043c3ae81c8857f277c3339030831316643fa86671c3900d600a801700320afc8f9972b006900fe2d294f30dad00d601a801700320054022803f29f618240c442bf802e005400c803500420afc37d80ac892b195450442bf802a005cb9a418992ae265a01ac019002e005401a917b1e5900d600b8019002a011401f849523e60afc9188683098e18248bf8519284611bc25c8675129a169400c8017002a250c48080351a6e17240d380d3297e0624b808f271be119d600c8017002a131c24a91f3007e01143048519097a45fca11940b0f720afc9188c31136a345c67886392332261c93e88372472551a263c2bf2462502c00b8019002a12548f98997098e183c5f19198898f005c00c8015132e011401f849523e6131c33a8957801a4b7a3dcc49523e6005c00c8015008a00fc04489571e5a502c72591990c1e3b746b687b90a353cb624a91f3002e006400a80451eca02245f68603001a17e473986869c97005c00c801512ae265c15f923117c7256ca11802f25bd256e088937525aa3faa4abc01700320054022803f092a47cc15f92310c1245fc8bd851b2846502c2ba84490cba618c9989198892b006400b8015092a255c8cc8be32556256a5f1c015002e00640228be32f2219d438180ac92af005c00c8015092a45ec4ab940a97c7005400b8019092a45eca058be32332255e00c8017002a255c90089869bb3277c68b89b51861255e4ab9423057e0dac9184d75866e37625f1c6b312ae508c24a82bf2462006400b80150c1a2f8ca058e4b106e37c4854929f002a005c00c84950c1a2f8c4ab9423057e48c401f910524fa4a3c6ba4e4b892a25b630687e292af006400b80152e7e02b44ab89871c961bd44b64e4b906a43324abc02f1c951bb619b97e8892b1bb424a8a6c8ddb005c00c8015008a22fc00644958032005c00a8f2c857f005400b8019092a45ec3418d291ebe46640f68015002e006424a917b28163d940448bef1aea508c15f83bf1ef2255c4c386ed237945ee2ff8be292af1fbc1c489569ef30afc1df94231ebe46640f684951eca02245f78d750712006400b8015106e1f846f88be30fde502c4abc00512ae49841da843b199240aca1944958032005c00a8997092a20dca224495802e006400a899722f63d9404480451ef250bc3eb8495237b0ed491c846c9ef300345368017003200547bc8996a2f7006400b8015005e20d45368f798c7e480a7afc019002e00541e082bf005e20d45368ff91e5b18d44cb4f279cba35d215fc019002e00547238351057d3976224833705852f8e2d18be2922f01bc159938086df502c4a682c58b563972035c6830b5600bca1192310892005400b80191286240401a80450caa261c035955717c6265ca7e86030c0e255caf391f32332421c4dc89bb03da35d44aa885f0266607c118406b8032005c00a896d005e508c91884490caa5a843ef89891836207420e801700320054035823083df00bca1192310892006400b80152bce347440e87ef0ed2261c7898e1a826738ec224847908fa0b2c12b857f2dc61a4207ec0fd238653f4c078c2301fa470ca7e980f001a0b146f140fd8192168c07e891725a21fa40f785c881fb308c79380c915ce2d5c2248ad101fa1f8c41d87e907960dbc09988ed1aa6041c2eac5a30d3a43948cb4133953e2b9c2248907136a360c6188401166e17540994f279e4e2d243f483c90fc60dbc41d4f27a53e2d0434a8ae715a22d5c54f80c903da168c07e8f5f04a63c9c19b8b57089229fc5218a01166e4dc4618903712522f948008413082a18dc4384f278d9e2b9c568833708921754099840108f2241c4708dcda1ee0d8a2eac46b0cee3c9a099c5a31e5a175489d8df1057237342e38ecf0266465a2eac56d09c217527afcae7019203f42d18a9f16ae112431288ed120e26d46c18c3108022cdc89d80c11e5a13744c38dcd23fe0ae4235846e9e5b17cc2fb86770ce6054c7b28bd91cdd245e06485ff122e0f2c3f44917819217fca5186a314410dbe48b85a30bfe0dbc2e4491795ce0f145688337153e2cac48b87e1019200bc59b8cf1128a23cc630843b17650dbe0f783c506de17fc73980fd0bfe168c3ed9555018a48bc2e384b7018103f65ab8ae715a20cdc84e80fc86df07bc1e28ad101a61aac35686a12b520dbc2ff8c011ce603021b7c36f122f39cc064436f96562a7c57387e10192245c6b241ef83de03cc1e541ef9e5a0dbc017917f1ce617fc0f74f2d8d561ab44c3436f87960dbc9a980c981922caa792c3492725) (ReplayFast.packedGroup 6 0x169c04787d525b5145626f84af0a290c5e00a826b056e1e4418b51c58bee3b1c2f951bd9eb6466636386c5047a12fc03a517b802a09c4b2851058d4241f2866c2e5048141f6b3d96369a831f646a04f9b8d521e3453884a89d132214597457b8d5202643c7857a84671aa42a1935f04653446776880099c71e3c3c88014997318fc5904c47a8721bbc3e1808a986f16cc5f1c5b1011d18662fd85f509ca18625d2cfad102922163828b328f87077474447b78d520054ba691fc8b171a849c940918b322f8a047c08f0121024e1e78c468123024c048801484671c74372408d8b9e17342d18616808b023439c874916ae011457e96cd04650116046874916ae2e843a587391fc22ba43bd86a904f608cc4c58c5f0c722ce40bf80450b161cdc5ee82b9110a105c5699701186e11ba2c5c74916ae1d1c354877b16862d54119898b18be18e459c8989171e2e840c9879d15062814392948115a60cdc0168ef50c964c92022c08d17421d245ab87390d521dec7f08ae90466262c62f8639167205fc4ca885f19621d2c02287b70f862e9439293090b1614cca4082652b362b4c722840127752e965ab8639167205fc39b8bdd0572221420b8ad32e0211bc5d2809718751ede0468ba10e922d5c39c86a90ef63f84119898b18be18e459c817f0e96011419587b70b162f74442841715a65c04aa98c3783ba5454319488590024ddc318458b8d521dec3a48233132a217c5ab8ba10e4a3e3c298853302fe520400a8ad3082e11dca54843b1a6e33846718677186d08ce3ef8b54811b01147f0877b0d521eec3de83190b162d5c119808d0a7e1cba119cae915fa3f5c19f88851f3502363bd80450f7a0cb403a858b16ae2d5419583190f761aa4398872f0abe4c2400a81770fbe265442f8ba504660fe420081af08fe07b43238aa1163e182c04685cf197227da119c6a90ef61cbc3988359197208ca5d2c43b03b2073c23b847d082e07b45698aa1078603d4775458b8ef601143de832d0d521cc460692390d7501163bd86a910721d24398872f1462303437295d104c2125c02280150b16344403990310d760a541ac87db28322e942774d1190721d24354877b0e621cbc60686e504c228c4ae880150b1609247f08ae916aa01d448b8afd067e3124688458b892e0114354807100de05d49af86bb2a2a162c31683591e1d2e9659687490e5e2d5403a94830a8214fc59c8fa70a2e16645d250318ef601c43a587bf0a7e304a817c1790c6108ce35482329fc3099c60647878f0e1e1400a48df8a6219cc46f4c0d8d5230327bcc7f70ff22cb47b2c02f16413d7e57a8ae11ae22a62609c6a918253cb654b8709150d3c9e5978709155d392e8ad8b329c8f2c543828b189c8b5a5c83e4e019852282251ad0110c5645843418f210a9228d26f8c5a5248a3a443ed90111b8f55eca4486309b7b2bbc19f8ada9adb0ee48214d618492370a2e9cc1b171e28242e9901c989b313480e4d19841209c2641d1d317f2277a5f1c6671a32474a0d0c221000e008c1b081a11fc111962318465274a0052538c6bb0e6d265e1e1804f047646fc93489e317e60d3c25896a4931f013c82a81291b7a074473c49879eae30841338b69127607641d884eb2899255e01789570e621cbc9b0807326bd255e01787510ea64d7c9b08736846319fc33e8230929b00e401d931f1435250e40a82ff1031215e232801483cb079455747eba9f220ac2b8882c832306440f981b08ebb15242e34287813211ba107c287041d14862fa86030935110640e84411031083e107875d01de14823aec20f00360d2c21381cb00e64e5a36dcc83129d131e1dd8380883b18d4588420f8eba20dc41886750696109c672841d18ca0a1c107837f070203fc1fe87230e3e0aec99786db098e39542d68a7104ce151e2a387b9a05e2cc22a3cef70de23f4a263cc650fb616b424c8f59098e1fac2638fb90a8e2c4c58c8ad918fe1fd43b582be8a8f10d44ad9404898f2a642638b4a841f1d74143841d18ca339441b88310cea0d2c21383c50776018c3f0820f070a584407f807100de0ff47378e010e3e0aec13887db0dce1b6c2d6849321622572263cb25162e256c57044418fea1dac599420f8696109c172932f04824a041fe9073098e007c10781d500e211bc39b80990a691076672875d084e10743b2876301f641e425687e10d86173a20ec7b919ca0d2c2138857083a250c220807501f60aec0e544418cea15242a384411b8d250e67289ff0eaa03ec722441d8eba109c3f0841c90af1d743dc8ce5106e20c4213928110ae1072480ca99168a362c583485786960ff40ea83bb00c61f84839846f28fa0264ae288110faa169c2d185a50dce4a2c8ea87b30b9d20462e385c90a922a123dcc75719c91d7621388088db7024c048808f0069131e1a58427098d19d61a58427078e0e0407a852193fe3392263d3d12501110621383c5083b1d5483c41c98bfe139470480ad9f3a53ea00cc66b09321baa00bc659190100560e49423002e006400a80450462215c05642c58c9e2e620e4c1c91312306c1628769098e19d2162c231274602b2118c0352d4208c43809104846301aca11802f14da08c431c8df08463005c00c8015058a08c21b7c2e106610b16035979d284508c6220802083df16643338fdf0a42175a044c23b1d61))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x51b4a3ec26117ed4bde09686a10b5a13ac7ac93f50d424bdc3a784b51a5e539c2a554598d4204b4a2c8ffd1e7e39e49fa8ed8a8b313940968ed8a89b18d4576544b86920d3ca1c921aa8931aa46d5878d1c26077434187eb14a215b46c7488186722202a22c6591625510e56d859915b950f65968599167150eeab68b1ea6933f5c5778a93158a2b6c9a48d1ca4df2bf49378aa0a85f285465b9150a85b110c5785419a3a62b12068c0d1011d35be6b78ae89f7f2b147df885d1511505641581dd10511e2e00a86830f162f5aa05cafd06722b4a095c1dd105501060958040a80b0f141c04f2b964a199c5984a11957a2b7c5088aa48a1b3cac28686c6a7eb180c2728b810ae247129f4c005154d460e011920d23060da29f3c66719014f7e2218017205643229e8ce570d1639e48cd4e8d98e638f47468014a7872b147df865d005e2b4a9ddc831213d4e8e26593a2a75b1a8c792521f8d420f1411d8c75054a0b8490f538d9cf233fa90fc23b243d02b605694fb0be617e404b938ca74b007c3539882a7471da47fe539db08a57444fb53978d4208ec63a876510065b3a9bfc1dd0d054dde14781e2a6e71a9c11f450d8a1a0b74197536b869a4d6e1a7808ea6af1da49c0533d81de023a99dcd2f1ba14cc626581e2a6571a8482487e50796427c71284c109d253b2992c6a11cf216b4c418603073a13943cb94faa60b041c15f52fd8ae21a0a97cc6a31c36611297bce1b1db14ba600f849d26d54b56acd8e6f042e0d661ac808ea4bb15b40ed8014a22f0ef4a1e5023803e1ab43354ded808a2d2a4c1d3d3161e260c5a18fe10dea2d2a2bec57d08fd260e94193df0b6e0efc3f48b67027a4f4c0298983054a1ed4771498396ae4f4c587822f0c9a192c4c181ed16ae105c5418a47140a3e3c6f688e5196223844aa890513522dc46c1847f05e238bc57e908d149a21e49628b969bdb08742d28be906d22bf406986c11ca929e657e8a791bda1a8c81186c50d8e12fc25b8239045e01d404780f10b91408e6f68afd06721acc39c902316ae103c526925d135137b657e86a30b4a168c4c18fd5165a37b4955822f15423ac436386c916ae1ce42df840f25d24ef44d48ae911da35c26f6cafd0b4a3f5419c86a306ba4b545ab840f25c21ce488b86c9043a37b4974c80116ad445e3a38b51222e2aea970c6a30d8a1b1cc2289bf25bf27dc2b58730a5ab1a8c3a78eb10d8a61144df89f70ad63afa812c35d16864b5496085a513064b64812902316ad40961ae92c10b4a260c96c8b390fe2409296cc2bb0d461b144b289f7138d409620b87390e8e3d6c5a88b83135a217c812843b1da206a470152d596861a8c95583bf15424b5489d8cff06b2023c25b86c520463d6c5ab971f1f1d4b5657486a30fb216942d18983165a0aec11781111d621b1c10d8b5726e21ce412484172f164c7a960c6a3227633fc8248359096e023a95dd5a30dd619aca76954ca5531dfc3c08014a50b39e46d9526190761f92162c907265619441624287812e0a1a7a6cf4d1cce2b728efc34b07f947461e4829f00a6142c28884a0a3530cfc8e88fa4a19b317c79e4fa3a552205a797c33f066e2bec2128ad092cb1f54290c7310ad61cd21bfc78f1e5d09061a5824106fe1aa43ed85a31cf2414c15d80ff07020eec8d442418696026415c8e6f07ee116418a81530a420e141c08fcb22761f6c4b28241219a1abc2ff80731f46319429a4fcb8faa16b42d585438e621cdc2a1853492cb02641a5913b0fb617dc12090cd0d5e259403985351f4514861a58e6f05720fdc22c815308be030c07f85a30bfe3d845f3913b2c8d0dfe1a5852106fe0e0499783f707fa07547e580148a430d2c1dd91a9265e0aec1c28e790fb61abc04795a901860fe48ef801503ba14843e151df812e11bc33e8c730fc217d28d4c3f707fa48bc0ea8153002a19f43c98c730fc217d42fc87d52173159c39b4fcb8186069c07f818b0b4617fc33997e326fd3ede7e58d1c9cf316bc2d6808e9bd7175c2ee86571e9936c61bc85c89acb11648d44d5f8c1a0f1c07c8162994313b4b3d93d4863f0eec5c88db5041e588418f989693931bec5a848379bd615048e590108cbf197c58f86090fd2357c569865f163e4f4c57486090fc620dc5a8812d165a0f24550811119422724b8c90ed097212bc069905d1aca10ec85c49c983da2cb40888337148e281459c8fa719e224f44a28d170c7632c4479885f12a6469c87091df3115197e2db89c90b6e357c6d894fd1dae197a6d8c5b71b9242fc7d38db09abf357c9ff8b1e9abf0f146e48b2d041e16dc2c88d5f1f4e041476b92390099357e1e28dc9165a16442db8d5f1f6d36c62db92611f6d040e307804f020636c400e8e79012e13dca7d52618b6e3b5c6af8635167253f432f4d5f9dae37241078d5f2473010cc3783491986503c13392e103b208dc23689db062a5cec7944b8997124f8a91ac35925f948ce21d9672a4633724029522f87fa0fdc0ea846ea45b16d4a48521988c2117c00a52118cfe0052901cac12cce2b128ffc0f1011d47f63319172976b4bcc5da808e8bcf0eec934823b23f60d2448a8ceb026a179c72b51fb86920eec48a809503b209cc8d651f3896e1b2261fc5b1187d414e15d972c88a31dd422888168d371a6c8294d91a80602546c851e18b52) (ReplayFast.packedGroup 6 0x2ccc32c87f501c22c9cc238ab521022d445a28ae32c9a5adc6e08bb083e3183c006971929d212e49e340e1969e003cc378acd01c204860068ef681c3183c98885d101c20d7400781211dba55bcbe841658fea3eda090cae3066e003c5a285d101c22cf434a860f10622d44b2694991a8a2ccc876971929d2034c25c8401278e0d8c57b88dd0ba66142070c60f001e2d1494f932720e24eec55a8ae32c9a2d44a4c824f2c5e1102007c0e114724aac30685b712763fdca4c800f1262345460d8b5103e2320459e8af705022b8c1e083511dae01540b28107024242bc84a81bd8b4a3952070c93b1fee5264007893118362d4458c8c811b122bda007c1bd001e3fdc0708b3d107628e4566986f0cea3b62070cf55127606f451c94b316323fdca4c8acd30de2c245a88b27027a28ec4fc84a7222216f4599864929fa2bdc35487f7088632048dc89b50996345c37286eb1fd643f43c780e11ad6221c0d988912456081c08b4f55837a61645664e33885e3d5251ccacd10870f1c89b40838102020c3bc41bd86ba06f459e81f11dee003c7fb8b5129fa57ecc318ed9107507c61ae8ff716a224ec30692ab0fd20f04571833703e22c9c4218249249e23b44da8c311666169496048438d424aec37386eb21ca1da4265858f2c8507c67fb9818837b0d747fb8b5112762c9c0de8b190c1a4aacafd828115c60f041a88ed700aa0594083812127fa39542d381f10b4a2cca0f8c7f5207e0afc68b8769136a28e4664826d1c6505961d7816502c65eb407b81f0850324ec7fb8b1920662d3ca4c92ab156a08945a88b27027a28ec4fc833727220a04200841529d22ccc3fa8c311a8a33b44da86970d32044c470884320320d92a74c60d21da539e07b93b085030cdc1128ddf27b223745c7828121b506f60de84a7161216dc1ae8ff716a2618cafd8d89a9fa36220dec93b164e16442db835d1fee2d4409e8a77147627e42de81a301ae52643228635166653f457b95fb0fee0ce4bde84431902618c8dc89b513662c242668d17236621fc47b8feb109a0f6c0de88c7310d40ce0078ff70ffa20ea007c00f20663fe4b24400f837640cc5e38ff916323fdc5a895fb001e3622819c93b2066539c1e4909f12b9539e7fb8b5122262c64a738b4f178e18d4599800f037657eaa73d11329c3191c58c54d5844a32827fbd4d5005e2ccca7091111fed538649d94d5178e45ee354878d1b56384ca24941508be45ec341856917b94cae7ed90338fc62f1c350909f0c1a23049959033257553560178b3322b720c48ad493b927600bc599915b127224eaa1cc02f1e3318e45994e25a1664fd4091c12327f924ee6878d0d0d520f2448d893b0c0e3892650c2cd082e3c6215ac2b51942555427591c49c4b2d44afd87db2aaa13ac9bd4c47a1ee39725eac01f09d638924e2c4e5198a1bac3b48d609277168c58c85ab1b11246e1e0812912361f644e28e7892370f04303905516da13b45ea81dd12761f5c48d4bd597aa50e249dc60716da13b482a81dd123624ec1a98355188d50e6a1c85f11d6953260ee96aca98f13940a78d8d1cf24fd2a5ac00d23d2237c4318014a94f04b4968521581f24852a52c5ff1845528e3c38f28a90f0efca43549188922b4a636cc6d15b547a62d58607024e47a29fad3f5198952261df8dc904c6014ca43d1a31a620b7412254818fae512e1a6944aa8d7628c5a8535d95da2a3456a895b15dd425635586ad011d2d961e28b6497a313ac7ac437d835e0b8c1be8430801f319400788090c1a4f1c5e89094a56f118400a4fcb8d2237dc6d34c939062324a628c79d0b4620c46284e71862209da628c83b20ce25722d7c1331cf21f641e085af099201522d7c6070b4616bc1e092b6927320c4bb845e5866e11249ec45e3850e3f2a13fce791e7e17943f441338b4616ac7ec935d0bc6168c2d58e790b1e39c47dc946b1fa609fc0998a91023e2c4ca2281ed0d22253c60d8c3115b23e1c1df87b925a610ec22041338c6a129c59989ed145e29ac54a857f03da03742de8939184a228c42f8951108e45440998691020e2bc4628825f2e2551ae2d585a3096a470a13fce711fa609fc3878aaa84ff18d413f535d8b4616ac970d2012385471ea9c8b489f0f1f643ea975e98e7471c1ff45e38b4616ac73c85e3246a3e1c63994ce9f0f168c97085ab26ba48043dc8e790b5a178c21d8f872969502634a8fd2a62719f4989535d8b4616ac8e14f878df65a747c390e91609178ea0485a30b56178c91a882c81bf2a7c5738ad1163a037c57d45e38bc61f8c33f8821056f39e415b8fcaa69f1e4c3ca8014a5f3531c2768d8ea5c35dc42d585a3246b20c48e14f939cf24d3c79f4e719ce22bfa25ac74f05323ac425a90670bfe168c3f48cff06da0834b1a8f9321da4b82833c6a30e9e1b147588ed92a12083c8334299853212d6352874f1d621b1425a849125f13b3e2d6801f003a372430184dd077e17cc2fb81db1d9d0a6614c812d0d463ac414797e71b9248d476c50e98d4e51aa5f8c0d32f990a6614c984724020efc6e480530546500c18390e926ba023a14ccbf1025a3b6497b812d24020034c238dc90c061a8c3a78eb10d8a0a64c2284bb26be02b2918d847275e0f149184bf18d462fc2a2ccc551062197a5f8d23517e2023a97bc12d0d42516491a92f7011e)) (q (ReplayFast.packedGroup 6 0x139c4c48ad3158a566455e4de995f2398455f4d9980d616940108d99042636ca6ccc75302c201ac31285a500423d6c3518c8b011e05f40788d370b9a172425e8617299a4934b1b450ba28e44f4047406b8e9e01acaef874f005e058428595e29247036456a450b8e9e058401787470042248c351875314e23d6c431803502f2378c28586130b565782285c7470e9e00bc6f181610e72248c92d86030a160aa45ab949f2ad220646e095508a1752a432396190cba142a637c83b213d248e491874f02c231ba538c5310f1e29c4ad14c6f805e578a491c06b004200bc3a7816105521d4c351892316ae2d4c58e94b50792618ca3687e910c6108c3ed8c8b006a31bcc478c999eb605e4817862d0e3a53347fe4c8b8a6215ea491c74f005e1d1c32389231635283691b8836924720ec5e3406b8e9e248c017874f0042058415486a3141a2d5c58e94c5185a2da466892370ade01acc078c6f96d2132c13383bd130e2cac8dc843b222d30b657d8b57055255a457387df1312306c5c788171f4a29e63b482491fe128363a781612bba1ce427340218e9e1d1c0b08739004228346908a790df22bd253cc4e70df22b2a506cb4f15ee139c5664021805e1d3c3a3816105521ce43518a0d169e2d445a68af7159a041452680050b4a18944d194a718365264af88f75228e0082506c74f1eb6283453c800d2bbd29e62d280f72bd64bac3068b0b0df62d1a506ca0d0e9e058439c800d16362d4c5678a9d01ba3262506c02f0e9e05847ad87390c4a283453c8c2d0bfe3b0c8b14c2d805e30b45a48b4b2292526cafb8cd2985b16948b3802f2ff216948b3802f05523a1c6458c6e941b058431285a5005e1d3c04c8c2d22ce13c45068f6b300e16940b086251eb634dc0be808f1eea05a401787391b322bd45a58acb15c2113ca884d998b4a05843128f5b1a6e05f40478f7502d2459c017874f05521ce46378c8b15a63f5ca884a0d8b4a17fc7488a0d227a5602645c76b0b4a459c64589b318be29346c4c6fb1581322e2d2881509b2195469b916302fa31b47ba808e985b1ce453c4be38c4a16943518bbb0d0a023a53ccb5316aa2be4c018b46939f05f40474919a4d24cf41c042a985523d8c57d479f95da2c6458f943b15b22c5c154833f2b1d18962d28533096e5d82308cb53159e2d5457c861115c9142e5768ac3163e50ec2854611889e142e2078cd28497164412542c794f22b4a0b0c1610a1631920b0c2c70a1652ac28582c7005e1d3c0b08f5b0e7218440bf840120a600bc31281dd0e321a2400a85ab19164b52312c40107f60fe439289ce8c2330b477d94a88a9f380ca0f8bdc8a173d6c0bf850a858f153c3a7874702c23d6c0bf86a3169e2d4c1638b1d0a1716943188533079b0d6467f42c794fe290c0178b5715a2280432a82c7079a2b9c3ef89891326265460d895510be4ae4224841326f2336c7ff879f16f10f360bf82c70802414c28542c78caa05fc16383cd15ce142e38c850a879b29fc521802f16ae28041e6450b82fe0d446b2801508b60ffc392902f25962f8a1e6c7df132a217c4c48c1b131632c422483372572336c23c82c903ce4282163ce030576507c0ee87370ad21f7cb55808b29a2262c573821d2e6505862a78f5b02fe00bc3a787470e721a8c69b8c3f058e0d645da8e0320a60aec21d8401035e06b4316862f0b5614c438e96ab0c4a2c745958b53293e36bc08383cd0c4a03240b0815d0c22142c02786e504291896a5487ef19a63c44afa43cd879a08bc10d82490c4a1f7c5a98a3f159e2d5457289fd14f619d2312c98b13122e3c48c8ae70c4a2d5a48ccc5f1231153e7ad817f0ea61d44936854f20a61c946c48633187e16cc0474d899eb605fc3a8926d20a60d2c7378f0f1b1200522a7c6a30a9e5c326c4c34b29c633fa6afc591190d0d661ab83589433202c3668401244d20deb0b80148fdb174432b8a192931048622a82fd1039038650c8b50801f003c0708120839b18fc58c40e18c1a368c571800f168a07345668d89166600bcb268b5114ee28ec4fc80e1169e20ec33a87ed049e0f2455a40e18c1a362459985a52bd600bc6af80e1001e43b44ff80ed1e9220da6c4cda315c6357c30680e11612003c5a28d8924122c9c8cb8d0d02923a426c4cd17136a30c45a8915b0fc5357e6af8b4f255607345668da30c1a003c6cc88eb196236226cccae3156a2d1412790db1b0e4e426c4c60d1abe2d3c0e68acd1b462b8c19b85cf01a603dc1b184012761357ea1c8b51039a2b346d18ae30c1a29dc51d89f903e2173a51ccb4f0fe24db450cc02f166507366d1860d01c203e409d81cd1432172c3ec85a716ca008250cc0e11b4604ec0e6860d14321f6494a4a1981f218346088b65046e023c24984b32bd601d20e6c60d0b524a5209dc0f9078e183402a81671bd2357c0e68a191c7204ec93e834f097e4774c2683829433357c1e3860d1bd2073450c945f027524ee2d3808e912303e4a964281a02229243d9872e83e3034c72e40e1b0c60384a1c8ab5001e2d141408ae3049e038453b8a3b13f22d44b2681f10ceb366486d45d3866e5352140c0e10782003c31c8b33138600320f8d86f159903860708b2703e2343c56641f1969e0384593984706ba427c418981901c22c9c0f8833721022b8a0f8cb4f213e20c45a8800f03e2) (q (ReplayFast.packedGroup 6 0x30c047410186aa023a066c0cd011d02be057808e803b0074080418f803a063a0c5c01d0315006e00d818a826b006c09a4edd95222a5431f8a9e9d0f34844b24e6b95362a1c8b58a8c92d31d1c4b44d218e9e179c5a987471a41399e30584bd0b9d1a2e04c80950d061a2a5b9c04f16e538e658e87f116252f8e59b86571655179e3a780652386064640d80650ea21d1c3518deb0322179cc2385ff25ba4ef425b9197294e4d4c91089ee8bcf206c955881b1bd601943a787471c964f2c5f185990cae179c1ad86391619179e4a98d170c7255ca2e1c5990cae0d3c68b895306b6179c586435b8cae15fc348863916ed064640d8deb01de01943a98f5b0e9e1d1c39c86a30b4616a42d392ab011e08bc36485bf0b864ef41ad8e4b300e392c7a181910fe22f8e598821b8df62c0a0c8ce4b00a61f6410d84332c1206446888095135226b419888ed10be0a7c1248be3263e54cc8288fab30d52f8e57086fb15ad086e5f182bb0f262e8c10d843b04922e0c4d488ed21b6184631c8adc86b7206c35185a90b4e023c11786c90b7e1fa49de92ab0b46163c6f580ef00ca1d3c3a387390d664dc4308835b15a60b1e81282c686b738e45628adb164e11241ad4e399c72199c7a68ac69c735adc4da8d17069d37ae8f091669bd3205464095029bb7003c54d4d999d8a2cdc5739551153e499c595435b9e7a399c20b89a3020e334c60d8655102e2f9c1ad4d559cd62d5a64cd491157930b641d8bfa903701943a7881b2385309e0e781b097c7006c00f9783006a533c5f14bbb9f3e17ca118c2311aaa00d25bbc1ed153d206e3518bbb16ee4d4c2d185ff06a60d542e384b710352efe3ed913d06aa023c25b904896ef2eec5df8b76982b350c5814be382ee380a5dfd3270c1212f402890b122cd2eee0778f5b16ee270c30484bd20120f2a5bbc7471de504de5df81368da744b455145e78c722c0a2d9c63916610d3ec4995c90bb6350c0888a8e81df03bc1a6834f011e1f647ad85b301f62dda2d9c74f00ca470a15bcadb16562c949538aee81df03bc03287510e9e1a8c36985b3056e49b42f38bbb0d4608d445a8ce129a609da2f3c7950f261c7c01a846107ed0ade2f385b30d461f6c2c786d300ca3d6c3a787470e720adc5dd8235274a4f3c2d184012a422f8c4d48d1097c723b468b96811f2e3d7c2688dea97771a248e14961846a086a15bc6a30da6179c2d980ef00ca1d443a7874712c20adca7c8bbb0c12470a5ddc05125164d4c8e14a719dfe2c7215bc7470ea203bc2d98a7112c21a8c36985e700a21f6c032874f177619fc3f08f9d056d19fe5fd91c2856f1f84410928b0cfe0ada5ddc6a30da6179c02885b301de1f6c4169401105e1f843ca871f2516376c13b821b1cf129c635186d30bce01442d980ef0fb61d443a392650fd249a43618e790d12184c4b08517093213dc7bb876c92c316242b1876da9f25002344cbbb1ec2023a2f3c0651eb61d3cc379027238516ce35180ef0fb61b4c3a987510776499493491fb122a03342f3808f0eda12742d984631fba4f422d9c2bd006a1e4c39b40ef9eb61d4435185b3069649b43b68689077635e41c080ef0bcd24ee33393c08d131a8c2d9875124da1a24032874f12c2470c5dd893a92c338c42d9468986961a8c15d82351da2534c91745b38b661d3c3a386888f3f0eec93046899076364c5fd8ef28d0b0c8c9ef45b38e9e01943a3883b1b2616cc3f2466b8cb22cc2308cb4f16ae2cac5a48b3703122c322d9c3bb2c5204142d986110c7e2ccc312c6fd155d1846b43879e8b6751ec58b435b8ed63caa0becb5715f62b9c59595ab153d04165a48c271b82471a032c02f02c20084032817d17c604120bec161004201945f186a32d8a0d6c017874f0e8e0aa43a8883b26561f8c66786132c26023c1a6823517e6140c7fe87690e3a2582032c0210d4605f41a480651b6a16cc2d8808f046a09b410d871f1fe101963a7874700ca541a273c6f91691019601086a302fa5b243a7874702c23d6c39c80650fbe262c62f8be32ee505f630885ab02fa139c01780210e9e1d1c0b086a317c65b14342808f25e6195431287df295518961548989183657c4a54461182fa139c010802f0e9e1d1c0b082a91eb601945f187df1312306c75994cb2bba113c1934065968e01945a696c7097a1bec585417d89ce00bc01081610e720d6c0be8b5515f2524c8eb417d805e1d1c0b0861b02fa2d4457e8cf3140a3054574417d804205843a98f5b0d4618443238aed0b4a1894b6384bd02fa5504538977a8c2300bc3a7874702c20aa43ef898b1312317c60d861115c6295c50d89d9240a45dc22991728c2300bc3a7874702c20aa43ef898b18be26245c78c1b00423d6c351833f089e380426c901d192a0e4432a82fd0072092497986110b4a5b1c0be84bd0cd51846b24864713ca298c8fe44e7805e00843a7874702c22d5c5a98afb15ce54145a48e01293e0d6e2d5817d8d4601ac29992f309d659f4078d67f2e9101ae3518e5b0d0a4d6a010c02f0e9e0584351802100d61694312850b01e2139c6168b5281e31a8c010806b0b4a1d4c0b086250a1600bc7ad91670fb629c4109835b02fa03c469b85c91d22326434444e78e9e1a8c03585a502c21894285802f05523d6c39c8d992bd618046f484e716aa524c30844e78fbe) (ReplayFast.packedGroup 6 0x2bf495594a72471067e18f8aed0b7e064c326863b033e06940d18afb15e2169435489ff0fb6598c19a80f326d63f5c55f909708f1327e2df831f15da00bc578863915f620c4402880927c251225f6c50b25e614ccb3d91610d0525e626582491e2d2526406879d063e2bb464f8aeb0c121f8c41d8949151a145455393d3294e45cc56a4515951a07b43ce86090b7e270c4ee8a1f04f60c8c02881c915de197467e8ad507762afc4bc85150aea3d1c3488d51104e254c3b48af11a2e166435492b08a2b16fc0e48aef0cba203430487e31076146c28a84cb0d5251442c785a50202175c1368d170dce26d44bdc769174925e619181ed12f225ec4aa885f0d22357480b841329c925262df831f15da270c40692ab30de0f045538abf23562b547eb832317da25242bc876f19b626dc4ba8d518f4a1c2439c8d2515e5252618f8aed25562a9c19187fd13ba296c50f894908fa11dc3468401082653a45cc8fad16f209346e24949920e240c4768c1b249e30c4126894897db16fc6a8890711da493c9a090e10492041c5f68aeea283082411f4c9f89f21e7418f8aed193e0c7c57684f9101a1e742df8a8d00a65d44a538aef19fa2b541df913f90c6060a64fd2ab2eb50c7e2db86352bba2bc49008af7063e3b648a045e58cc65db218fd20115ee1794579831f30c61c24553431f805e2bf42df86a9246e2bbc32e920115ee16dc546935d22d22a9c18f8abf2e7a041c89f8c371b1a3ad4265843b201a327c80b513f8d52142c26f92f30a663d6489f92fca46f16ac9fa516986aa44822f2c5bf240200bc57e8af70b6e201c758989f2c26100417185e525ee618c9ae80f32241179655f821d0b7e1aa40178afd154e08fc191820d0bca396c56a8aef264e2a34b1690c5120d444e9b587da9f7716f49818142990b19bc64245bf8b7e3eea874c21d19dd35a608385e0983f3e2c67f45c38b4617fc7ba92dd096e26822dfc5bf154e2bd42e18c1e934304bc8cb45c38b8616fc4d093270c1212f40288ceb0a3a14642b0869d1acf12f4ae2858919ae1b3403993728b872bd42df8aa722d216fc5538af50b8645fc60f45c39342170c2eac4bd0d39170e2df8aa715aa170c55f8fd715fa2bd412789a115d604ec5468d69009207b42ff85d5020e359c1cb4c1f8e062baa2e1d20115f62bd42df8aa715aa093c57e8ad513ba296c50f8fd70ce916fe2df911315de04b42ff8afb0b862bdc73984fd15f9170e2e183c5157e444c577812d15f658248a485bf07922a3457a90e915aa2bf47eb8c1ea22716fc2e183c5157e0f245468ad522262bdc67e81ed15fa00bc57885990cae3f2c31c857f15f62bac4188bfaa2272a344ee8a5b143e480457d8d7521d22bf22e1c5bf15aa2bd44e18aeb0fca317457785c3240220d457d914915fa3f5c1b58d1b151a166491b8af08b8731745778af70fca270c2df8ad50ba2444c017883115e24aac2e1511395fa444c67e8a8c8b7f26849de85bf0fae03cc25b85e70d8916fe4d081910d461b142df87daa2e33c94be6926922231a940474df79bee48224d0c9a1005e2bc48888fbb17f6536457a5063a0c64f528b4c6fd15ed26868b889a115e6530457e8fbb22d22b54577920115f64aac1b58a8ca2e32bd47dd8af322e2182437a8aea980726d41668c031d5a112cb7249a1a982480492689a089fb17fc900984709f949367dd8af329822bd492d924d0bfe480457d8afd246e13f661184fca4b73eec2ff9171a77a45c2926c6f7154d48e6546917395de33f69ba8cfc9f7700347dd5113a46e2bc41e4923922e620c4889944ca47348dc4d0517395fa48dc5788af5240245cc4da8d1724720a64577920930c62baa91cd201298148de1e491370019489e3068eff079253a4b8c90ed2c720df421882df1d620a940279010a443266c00651c781e633fa8b9cfad0cb237a24d0c9a115f5456e124924ea2932bec154802f1dd9427607987da8cf33eb484e87f7101a2bdc3ee948f00ca19e24a4c8791292194a5e4cd1518362f243e48f06a28f156c1798878a2832bac3838af2a22f4dac1c25111906218e457d50e9805e2682857c603184601442728ceb01593e2e7c5823502013ab62268eaca12b1dc4b735077877a18144c75071917a09626bfc0751afe03b20bac04102ea0342828c73b23ad40ce2ff8682a04f20c4415501982021f6a804c57f169d231e01c88c690f741dc43d4505871214127fbc80d26913f7640696a69f3f1ff4bb94f9da7a648e24f7c02f13dd38a61c48e28926724cc57a4f77866e5e8a7b1c80d2d6d0d3e2e8834e8f6f007c3db4f558cba4bea7a6c0f32af9024e3ee80929e930dac7c74cf9871233e21b8c01f06e12eee2d68bba9e87007c8744dc78fb2371a228c7f708a13cc60178f30904f16948a047a38b56209a211c5ab084502163c6808486130c243d144c986a613224bfc97f27093cae73c958092c30d344b04eff8b4a57aa5b2c34d16c9304e3bd8c1296ff16c45bf4e059cf25b825c8c5a5172136fe70283589acb0d446b24d6d869235b22d4c78d1b7d0d56a2080f28203169c1aa40f386a60402047c0f3011d05ee0bd808e82eb05d404741818302023a097c12f011d03a6074808e81db03b404740eb81d6023a0c3c187011d033e067808e818b031404740cb8196023a063c0c7011d0d562d4808e8187)))) (q (q (ReplayFast.packedGroup 6 0x2dea232c465077e0d5475c53bba7763fc29e7c465281d4f0673a94c9204d4eee30490e5097a04041048bf2a72b3a146c58a949b2f4ef466882672346184c3eb81511b2d4c96596943d1f4e3f2a8d1d1a319a2099c1df8d310fae0eb416e89daa5ff1a8463a52c98ada39d2933c08f0701331e3eb86ad0d56023c805438f887a0cfcaa2838e8bd3361c4188e75204e505466385e924cd48561a593251b65454e8a98016a30b3ab45fc92fea1131aac356808e9edb46144ef4dbb9bb62ccc6dd8b269d27376c5998b27159a36ee5718e9319e1057e30682ef01da057a4d0cac715122af46788dbb1765059e1e3860d02ce4852390cfa30b4a44f400787211ec21abc979853314a245846e38e910d051c862d280f30fb6268439096392af618249359395098526862d28949005e2d447b689a127a65f8cafd4f6d81e6169489e802f16a2003c92285cd2af6023cad485312bf6238c34183bf259126862d28949227a00bc80884c32aca26840398f6d1ed658ea7d1c3511bba169472a913d176a061c6b28631239e0054a8b8e64819f17fc3018607019e41fc632819f001a4e3c06c40cfa0fe003406782138b561aa4431885b24ca00543bd95ee819f1ff483f93bb295200342d58e2d2c9241fc632819f2cee113c00685ab0fde1aa44318e5b24ca18b4315988f0a6214ac067801528da084c84494ad0ed21cec7d153bb801a4e46021883b1b254e3e354944b1cb54e163bd87309c5b37c4716537fa67a03426f6c6b30fba3e343798dec976f2edc737862d0c624df62b48014976f06145db53758fb2171a996d05d1c4d341668283829acf038c003932c8ac312f4304851d0a3215846b347ad9802139428d83a50f5a3ca2681cd0318c9348e2d297011a4614ac3a586312cc6061a9b9d0490d921b1410487a70dcd4c962d19324a6bb0d646d944c78692131a682cd0526d544463539110a6b712dc36546c186963e2c67287650ec603eca8e86c10fb5492e6178368a20b0c6414e51038e2a2b5a859d0b30c0a049c88285f29fb32a8c7ec8acf1c9a1c045654e4d9c9a440c9a4512d88763b52881ce4d1fb22b3c551863515861c34564871322061d645664e4d9fb22b3c5518ac7225a312455e8a8902222b3c0178ad31c9a1da464c92f5072e1f4412487df131234546ad512d958a3f645678aa3158e00bc5698e4d0ed21aa438b8cc515813f661e58fd926b62b149ae912d158e1aa472d80d9033e31941ac85ff09d6492a9b6c0d925df31940cf512d87962af4551935b158a2a2430d912d159a48043f48ad10bfe41fa896d2ef22594d760178ac726ba17fc99c535d805e2b1c3f3883126914d6e55e8a8925de2b049ad802f148a2b1c56685990cae07b42bf8fcaa6b72a2455e8cfd15a54bbe4e187e90fca2b0c3018ac519fa2b4c323883115a13f66977800d1fb14bbe1e589c325dd4d2631c8ad0a5df2a8c5658703158139364068c9925de2af44068c990e022b2c54487cb0fde1fd43fb8ad1158e2afc35487df1312306c5c78e4d103a2ecc0838655158a16ac2fd86d709d6245c159842906b241ca9a0cacb15461bf4566531984720a7a988cb4316a21c2455d5303a6fa5f8426185ca8bc738ac73c82bb0bc6338297dc6a92aa94bae0d783faa5bb0c54aa5527f90ba2a7a6a0c7db143a350406393fb24fd48b61a6922ca5ab123c8245035a06a4aea965ca9501ba2c4a755d5fb033e2034a6298170e7628f40cf95fb000a2a8c4d6885f2c123aaa95cc6a906a239540088101138e0aec9df96ab002a51fc75a52b7a56e20b2334c5990cd2043c2ed441f889a107a958c44d271d48461dc91dc846320d4b30931304610306a529847018119f633e9210a54f15b42b3862aa517363c09783ab0d561bba93ec2671e51499e0458f28a4cb19dc3398014a4b717fc9de84fca49b370408d523996de17da8b9c3bd22e5048e5b785f70be6049c091907c96df1f545b78e789d9313ac2768ec8a2e704a45c493e322c713ac07950978ce24c62819c5830f753d1e4d489a3193a306c3ef88190cb22cd20c5c18b03a6006a0c5d5f903a6062a78bcd9b07593b0e22482cc8cdb19b422688189c5b38b4a444df1877e261a6aec43b1841336e4188c9faee25122645c065129206e43634bef8ad24dfa5f6d1e121c9269e32a8e0892f3521c7c3913c92931aa428545bf84923032238c21d08e10c7e1dd834904da0eb45f7813583b204d20f8cf67011d067e18f8aed0b7e067c57b920100862bec31c8af1005e25240f885ff12f107c64a48ad5033e2bdc9008afb0c722bc40178afd063e2bb42d285bf00862afc4ee8a5b143e07c42e449798b7e183445f8979181925260cf8af724022bec31c8af10b7e010c18f8aed129217fc48d91631d8609bc60649498b7e067c57b831f15da269c9008afb0c72252457849a78d5216fa4a4c5a517d914563068d76833f0c7c57685bf193e2bf40cf89490c9618dc57d8af10b4a1aa44d387570a2a2b5489e945119164bcc299963922c240ca28acc9f15fa067c4a4863715e20c7c576864b15f62fd44d3880329d22a3403285bf0d521e7466d8cfd154e2bbc28a8df0934f0c7c57685bf193e2bf40cf89490c962bec31b8af10b4a1aa43ed85370f3a598c40596ef01e6100455f8ad51fae336c55383230e12269c579824922ce354625a92ba99b7) (ReplayFast.packedGroup 6 0x23dc22194bd03363cf429e96c1067229d41b38cb10fe6103c1b18027016621d45cb88b3119e22944308dff170a39ec0fd8a81045137fe58c8d3f1bb52a060cd844306ba0f5413d95fb22d6440448180810ee2306c0b9861d1a75218662f8f3d0a7a23dc22194bd03360ce453a8367081e1fcc65896c106c6009c43a88b3172e034c7488be903f62a0411486b50e7628ecace8b2686cf32c43f9840f06720284051886114c60d9c53d8dff231718e46794dff888611ec4818c1b1bfe3a446648a669dc71a54688c61f12510d9e02d805700f201ec02c807706ce3ba45f5ccb118be293435c8be886cf2184531807b00f201dc02d805700b232c462f840f06722fac53585a5149a1ce41b385cd097a2fa452f821d0d8e1a8437f8a6486cf034c1b3821d1dc52fae62f840f07aa186c68887390d4632c45f4821d0d8d1ad635a918a90c3317c31f8cf3149a01e403b805711ee32c43f9840f0672110c1b196c1297a035c2dc8173125222ac5f58860a6db00bc51743839336014c9594237846e0d241c18f61011d4bbe1df812522e2003296fc3bd015149860c383fca18b004400a4e3fa2c21a0c3154e1b9c7e43145878e1b1686498425e94a8a4c32d0c5ab863916721a8c03286c4a3ef16945d550c596aa1c445a850bb8d460194363502f8d320d1443b4e3f907a38fa76ec705168538fe85d8e1b96aa36c63828b50978720f4ab749818fae0cd45e14375a78e14ac3aa963c851f30dc0d7902f0a66034211fd6332c0e0eba11ec0ed0b9508e600f86b127f906e617181af00e902fe35186c70372169484e80bf03d316943ed820d018a43b205fc5ff047e2fd43518cd70d8e611429881b909de18340cf852b0b4a00bc0f48239017e00147ec823d046a0a3a11cc22f04720a3e03a89cf1a6d07a635186c7308a14c40dc802f1ed61a0c0f487310f361f943759541051e0f2a11fc6a319ae1834029819f0d8e61142958531037216942db802f10761f84b6e97c50fb6472c40586551ed60cd4079820d06ea01bc398823f0ed236441248db109f626026d8cfd7103a1fdc4dd8dc310be35ba3cfcc37030e18c4ba58bb6855f1e0439882af290509ae8e1883b00420034632986f20b631543cf89e708d236c43b486a9287a1b9c3ed8137042209ac9ee8731106e14ac31486230ece077c03781f4820b205408288169b6301346d88cb918ca067c7eb95ed136626ec62f885f2f561024adc4db199722a7c6aa8ae71656205c08889b5057e23b459b8d7125dd32e69b88c65055101b632c8b3280434b7c03680211b920f2c35191f7175f4fd42728d8d1cf106b640d8e1a804349840368db10d4606b40068c650042322c7f18c371b1a140c6f141ad80da36c402681ad033e5314a9b80051c7d06b66d893710d4649841c492df00da013472a83510b6a386c82487390bce3d6c25184b102f602bc0668d65106e06cc22d83ff07f21c7c20081ad1ffa077c26586551d8a32e45d78ad11c7f18fc5634baf9d8a3b7440a8943175d32e658e8b111c7e20025d7cbaf100226a468b8cb914962a4c54d85e10ede261265cd0c519712ebe5958a9f175e31c276ec9b51366317c4008edd163a4314595526180da4b7c6d883cb24c1386e3518e1a92772a6c5718d71164d041649d8b8a80db36c43cf810520b6470c351806500da50f21bdc6a306f64cf47ad86c6820b1a8c40d86c70d8a08f411a936d097601d42588287020a49b40bd8c90820b36c4006804d20fe04129b6c00d13ee5902988c1e9013227da96fcdb118dd47de351881b001a386e36386c5137e12ec25893fc9b6336c470d8fb98d463ac43a789bf0d8a4b7c39a4e1ba6da36c6107989f041e30e63518eb10e9e611436289f7097612c404c81e927f9013661c804d1b621a8c80993110d8e517c70d820f2dba3ee270dcabb1b622d4461c804d28be0c8c35193110d8e087436284bb20262b4c70d819f2816100c9ec8fd7264e47daa2fc04d187236c480994a8a87b30dc3ed5311987201346d890130e9e019483f8b56a0271a8c8098c2c9b6348040268c390baa52a2026cb431b624c4490094a92622480402685a52159013661c9311117e137c354804d2a7a49be1ac87daa3ef2d445698aa11f7231940cf840323ee241c7e74f9189be0d62026cc391f220134c378d41808642ba026cc391f2261bc02683bb13863502026cf91187261bc6808b2d20b61aa43ed8d030b1e013405f505b86925a0c9b54db1a0b62aea120c5a31b620902680caa1165a2ba47d3943d1e9249bc1078b568637254c4ac8d1710be481c334903f06365b4a61cd46d15a62c3c55d8c39305a517c35094a91a0246f261ccb0f1576526461c4d418d523502a4cd46d15a6083c351874f1db234048cc54939f7252a4a48cc651db1523e9c28b4aa8db2c3c55d946d305a1a8c55d835d161e1d1c67789bf0e621deca2f53c58b4e17242e380f713fe4f12a44c0d9033d51ee0a49196a8db1c545a84c7998f22d42a2fc70316955136451905ea89312d441d53038b4617fc9ea85f703b64c0a163cad316860b1c3f4544181da1722a1dc4b7079935061dd8349063e3502a1cc1d5003550561a88d02a7fb1cc439a856b0a694fee1a88e551ec204044e382bb12ca14d429693de82971da40a586e4a7bf0fdc22d84590029434e25e8c5d02ae434a9e8c10f0216)) (q (ReplayFast.packedGroup 6 0x3ee44df84fb172a07a401090668a171aa43a786c51d62083cc4f939c89f71d3c75886a91f7226fc3988b950f2213ec1048d19186e142a27dc6a90e9e1b1437585031aa1126624c870914ed126690084678e1a29ea181c7310f7a212c181832e886712bc2e5440f8d5213ac37785f3284217da206c6a928350e0e3ed8e79093213bc2b382db0af50d7e96a937a85f728bc4d78a2a85ef2ccc7818b26858f2cdc7818b2a845737b46d841fbada2034205ec6a308cd01363549248807f013401f80bd16a20bdc95593bd18460b1c3f18aa1294e2ba4359883b03da197c587857f264a5c648088826817b4804a549201215a013401f85a50b92034c05e8afd2c7214ac29981fb154207b417d8ad301f608ac03a42fb809a260c42c8ae884570f144e1838283f748044cd8eff01da10cc5d08075065a08aa05ec03f009a02f494f8aa0817b3e8c01f85a50b92013401f813d01a648045ab8c2322762b4c82e8bb5082e18c472c8533196249bc48282fb1cc900fe02682f70b6e18343048b6715422c3c01f81fb15a602f4900898316ae2ba449b8f4915fa16945ff8bb5181a51e432a82491df902f60fd8ad305ee183455081ed007e182458785b716ce17fc0268b510afe1aa41af87e1077e2ba499285a50fb60f7c5ab80bd126e28d457e926b24de14cc6e343dfaade2fd21afc03f009a218c17b8609161e2d442bf860d154207ec56981ed00a616dc5b385ff0fca060ca01883b15d209240889325263e13ec47894f3266625541ef41fb809a00fc17b86090c1a014c2ff83c50086364c943883b0202218c354820f03061f6c0fd8d00807f013417b860d15420d7c569803f130610321afc2f706be4804206cb4b0c122724587435f85ee2d2c3048b0f06be27221efc65518f10d7e17b86090c1a2d5c31c8b390b4a01341e2805306be0d2497790991f4637743ed808f280a49aca6f92c686bf013417b86090c1a014c1e292b30b6e2d9c5508639167216942ff8ae9126e2bf436b8d231ed6325a17bc04d05ee197ca5442f7961e524c96b41fba6d6035629991610f6d00fe5a58aa115d2281454185b70bfe18245b38b0f01aa253c48188dd113207ec0f68a551a922d5c57e920118f2195401f8fa683f72ba4550835d009a09ec5238a8303da5e146ab8b7106be39b423f8445088e021c46d86fb064906fe299835881ab13440888b8f1a2a4c7c6ac91a52e364b34bcd40bd9d6618345508ae90b6e2d9c2ff80bd161e1ff41ae86b3082e24dc7368afd088e035441d90250fc903565508ae91e92169449b8afd082e281454181bf169603548748dde81ab134446e88e5171e34546548b7d01aa5e120dfcedb0d39066e3d3848f1e8102f63fe86092951020645280bd010232c4207833906c633ec55d8fc1145a00a417b836718be46045264081837e09ec67d802906ce23dc62f87f3081e0ce431c8a4d05a214f442988b1115624a40cd8081000e07ec1ef41bf996210320cdccfb11ee5b04a5e81fb037d02f662f8a4d0fe614f467d82d100520bdc1b388f70672110cb6094bd03f6066c43a8967017a24a40dfc61f010102f61688744810333ec62f8a4d05a21fcc207853d06ce00a443a88cf10a622ac47b8339223602f40b98081037e301217bccb1081e39ec6b388f718be22943f9916f149a14f41b38643005221d446782f70c3e22cc19c835d12523b8c35a4d67914a0d746b38ee384f603626b3ccfb18be293439d87f322de23dc6b3819b2b060bdc0fd92a51195359e0148c5f149a1cec3f9840f0a7a45bc1b388f70672214c43a88b1115622cc467892904520bdc05e81fb2bb1301688096c085ef1fcc207833907b6560c17b910097d71cec58a4bc18d2a2c8a5bdca3f13fa2dea5dcc6a32a9d229631c8c5f0fe600bc32689ed0ffa103c8e18beb1e9e16dc526853d0e720d9c47b8cb106722fa41b182d110ea21c45cb88cf111622946b386a323422f0425f84b717724ff2430cf3110c2317c5268c0511ee3b8c39c8f8f1e321cec7a748b185a222c435a4f8f906a45fc694877d105610ec0ee96c1054e1cccb588569248a1e2a798cc0503ca3e3a771d07f180b21840f28cb118be103c017804d237630147988b1f1dc6303492d8261186d3b8e7718b42a4b700bc02688631fc21dec45f8ae9254e5214a118aa122c257bc3078533299930160178cb1081e0ce460251bb805e32c42078339001a30162d290d710c207945a18c5f180a3b8e9a58b50980b183455085b716ce01344c1893715d12a0610e8e7a940759eca6448619962317c501450b8d46142a0f2c8f718be1fcc19c8f3d08861ce4b6094bd054e2184540864727b2079458b800d0d2a344458941e5888623dc62f8f3d1502079419c85a530ce195439c96c1054e21849ec8cb1081e0d741ea8c811376217c86b86090c1a46ea0f2cc5f1e7a1ce447b84432d820a9c4308a8127b252f460286b319621fcc19c835d07aa07947719624980b21841ea925b10c2317c79e873911ee110cb6082a715024f6440687fd06ba0f547d393cb190226ec42f8c051b464f4c8ddd4b70dea5752602cc81136a23b45408c5f11ee110ca5e819b1e7a14f4b60833914ea0d9c65887f3081e30145f491bb129a2e5c0fd959ca7b31aa49c24a8190c21e7462f88f7088652f40cd8f3d0a7a0ce453a83671962301417a486198be) (q (ReplayFast.packedGroup 6 0x16c04f8a650462293c3fa81890cce297c30493d314ae308c0888ced14a5079605082d714f608c49558a4e814b027c16b8a7b0462293c0528a7f025a1d12052c231149e0b5c53d80a5078a294c1df8a57066e0f2452584170516241c47083631a7e034c7488a62814b0b5c53d8c5d0143027c16b874514f5027e366880d0462293c16b8a7b013e02849c88a5281430b5c53d8231149e028452b93bd014a299c366809f14fe1fbc40683670146254421d81e52ce6296a050c6cd014a299c04f8a7f05ae29ec1188a4f01421124a198f77120a240c08881e51836292c52d91d32556119a052c09f14fe08c452782d714f602949de8c2314ae294c19b828b082e241c31c88e114d6191c2d590d714c5029653f82d714f617fc7da40a3814202944b38f231991027e16b8a7b2402027c32f80a314c5197e366880d0462293c16b8a7b2556529c4e18a4b14ce014c67e913f14ad028e1188a4f013e1b3405080a50146299c4b385910d22254c4ac8d1710be3fac2eb96f9020e132c2248b8914ad028e1188a4f05ae29ec9008a7700f601e403b805b00ae016414c8dc91dd21c1c52f409f8d9a08c452782d714f6028c04f80a1078a0f241df8a531496295c224833708fa241c44e88ed25ea299c096865e8d9b08c452782d714f602840528a8319e6462c53f8831178e1f9452583bf0d9a295c81d8a6712ce16647e542d796ce08c4527805900b601dc03c807b00ae1e9477486f314e609843858a5f013e02844848a671cf213943ef8bfd1326195465485f30bf6181416b47a580f601e403b805b00ae01644678a770f4a1be453247a5919e29dc3d2871114bd1e961188a4f0d421e9463a8a53013e02846928a631322292c3ef80dd195926461188a4f16ce09845378b7c8f4b233c53b80a3014a1ce45268a730e22297c3ef899112ea1e943b4839d16f929be73c8a2d89ca42ca467c8cf19e62a0c516843b14de2ff2635c63914fd30163ea8e7904121b1a5fac819103a1f2c78440198faa00625cac5cd097e12dc7b4911696fb24245334b6796ce2934539878d119e2a0a5b3ca4d1dbe29ca526c7df119e33cc5418a4d014602844c9899512aa217c23e843b1f8629be31c865523da29fa467c8cf14ae11245164a4d8df229da51ac081185528b68f796f8939305ec03a49838cae3f0a4b9c3ad25be0ed2467c8cf14a608c452780a3013e02843ef8bfd1326265432a89671952217c5338e5308fa0a2c2008403087629fc52d835107f24e6482e8a4b028a051c08380dd14c6168c2e685c910161f6c2fd85030aad24264b38bfc919f233c3ef8349014602840528993132a255442f86911ca611f4200843b242235b45318a670c6a24224b3c6571213197467948cf949608c4527809f0142233c53797cd01a632ba467ca4b013e0284467810711cb32d40a248cf8462293c03d807900ee016c02b805919861bcc53248c3876e45c2459d34d01e5209e608822d02010b9607984af26e908c603b807900b201ec02b805b05ca2994118870114f50b5e08382d68e8b298c006863514d5059e02a81668d9b18d4531423180ee01e402c807b00ae016c1728a65046229fc90086cc8daf1bec52f46cd8dfa29da118c23114ee01dc03c805900f6015c02d82e50dfa299232fd3db14c50a2e20b8e528463197c529807700f2016403d805700b60b94532827b0516394cb7c8401081210ec52d834b0d9a295c2248a83046220d4416882b1e1e4bf2366c34b1af246b4104827301320c2c9ef428b8cbe294c03b807900b201ec02b805b05ca2994051809f120e242c46189550e061bdc52f8a6f0d9a33bc675821d14ae093c14546cd8ffa0d9c30486b5805e470a32fc07700f2016403d805700b60b94532865f0dee3ba232fc4171ca6241c47087fd00ee01e402c807b00ae016c1728a650e06297c9238643801a470a2bec4af0b8d12665fd93bb0f4e3492233cc6514d50d9e5418fc30cba033c53342e589320b9453f86a906ce29ec2338a6f0e2629dc3a3869d20f608d438b8a5f0962335c53187df0c7e26545358cf310be30dc4a496f90892295a233c46706cf126453f82e5008629dc384871514de297c7da93bb0f1a404a172c07b00f201dc02d805700b2190c53b82e50e123ba2172c2e5093229fc35480a301420d9c20086c70e72019453587f10afa20021b3c3670c8629dc172849914fe294c35480a3014a197c36387690f1a1ce403293710f4a37bc4b9465f85ca1aa4363806504661cda1b3c64314ee0b94529849914fe1aa413d80a301425a7c35a86e7042209c420b847f120a0d9c389871514b629ec52f865f2776332c01046b585ca1aa478f465f8d521b9432f8f5b02f605dc27480148cbf1b34397848f0a82061c9af464385ca190c6668a6e8c87294c24c8a7f181a0924321841718d624247294643844a028c04f828a85cb1aa413d807b00f201dc02d805700b226fc3218ee9048e0b94384938514ed190e13d89bf043a126453f8a530d52028c04f80a1082e142c53b871308fe29ec483890511862384430828b14aa0d8452d824914ae0cd437395a30dd64f7c7538c728a171d1c9ec4499893229bc354874f0a1633942bdceb10e9e1b14c2285412ddd142e13d849914de07a481486a90e9e3ac47dc89bf005e1cc427dc77b107907a6814874f1d621aa490088310a16) (ReplayFast.packedGroup 6 0x12d432c838f99da285a031c06b145e286c0318a17129a23ac658863f264643dc513406387320f7451b803b007204941e38063078a28ec5078a13096a291c90a838f143d12d61cc83c514260f7451b812514760c8c1e38a0f007600e4224839711da241c864406b94360e641ee8a370d4200ec01c802f246e291c25a8a430fde1b241e2806b2896340c71446c987ba28dc3509237096a290c50b894d11d621840cf8d0318ca0d641ab86d706bd01ae3b48bd10b5601aa1ccc03b0072372462e8a230d9228bc0178c65148e287c4c88a171336286c1cc88ef04b6263a4cdc3dd146e31743648a2f18ca16ac3508c8a93230f7451b8c5d0d9228bc6328a1f0b5634345078a270d42037419c89911916286a4c8c03b006e00e493a498f87ba28dc01b803d024a28ec38a857f142651a427f46c998ba119e31a8a2687bb119c51586c907ba40ec513803b006e00e462a87e31446181c3818a0f14264a0c6c98a1b142e21a619b8868930720ac41493550cf91b264728a0f147e119c51586c9148e0f743798a330fbe260c7468a1a930726245c786cf007600e41c486ff0e024c7c5118a13142e259e0278fcc91cb28fc3d2c037007207b447246c980761b2450d803913351b263d2846714561b244c18e7912ce13261de84c893071b242338a2b0c0a1c0450983bd131d1b264b38a0f0d92285c01b80390de61f7c519899319521be40a18a3b01ba1a8c3a38a2719ae1e9637f8a228d931f7c4c98ca9006e00e4379814317e228ca1eec6c9142e1e9451f898314861bcc51986f90dfe1c0451d8a2314261d641ee49839306289c4c887a522bd266e2248c49072d2646017863f145d260e3d28a3f0d92285c2338a2b007200cc3798a33130626245c7899114364b8c50f8e2b0dfe444451185fd1a1126463d28a3f0de628cc4c1899319521b2450b8967069200dc01c823b2f9a30440698143141d233e25e91110b951b263d28a3f119e291c0178a2f0df228ec41986c893071e9488448cf8f4a28fc4678c491299233e40687a5107a28fc3798a3308ce233c513803319fe1a7425b80f2919f20343d2883d147e1bcc51988390eb2119c51580390fbe262c4c98cb11952211c50786a3119e259e3808a12919f0ef426486c71cf2087472a8d47143d1e963d28a33119e1bc451d48cf92ce233c3d28a332402290c5238467145600e437a86f71446284c6e49863077e283c50d81ed08923dda4b3c7a51466119c5158a170dea1bdc5118a130c06308a4b1ca0705765eba484c56d231a13c23d2c7a5148e233e01788310d9228ba3d2c8cf0f4a2034509846714561b3c37e8a3b01b2067c2f3869d19de26fc35187310e6a1dfc24889f70b560f32467c7a51426233c52192010dfa28ea467c5e9148e119c51586390c8e28bc51385ab1336283c2338a2b0bfe00ec01c8ceb143611241cb88ed120e44a4718819e8f4b119c51586cf0f4a285c91883c527591e962338a2b0dae289c14c864714851b5e14c8a430bfe168c9de8a1b129a0cdc475841721b117a601785e18c7228ba233c467145e17a452386d70bc220c436446dd8c8e289a2f0c467145e166401c803d0dae195c2f0894511e6228c2f48a47006e1b7450986fd0e0628ec51198810e8b417c50746dda506364c4a68a168daf28fc2338a2f0b321b3601c803d1a1517a62338a2f0b3200e401e86670bc224444c99109007a119c51785990072199c2f0894112c6345c4da85e914764804364c6391485119e2338a3f005e291c01e80390cba31142ef44678d9e00340178a470cba119c4a089451a2e258c47989b50bd228ec9008a430cbe1fbc5078cc908761b2450d8c811f46067a364c02f148e00ec01c803d1dfa0e6450b8d23033d197e9008a431b4642a450d45e9807600f43b592930db9119e0178a470cba00e401e85de87bf174479d423d8faa1a9c352823c8717015c68a90910226306c6af881912860e2c861436b8bae2c821b3ceed0ff22cda16bc46107f205dc9d8428b8d8a2d6a118c2bb056606040bb852900e907965999201166906260828c652bd90296a9d8fdc81472674ac6873080ef01dc3c686a9255601ec35a40a18d92123c5f040778d521e3403d886319a21b9c130807704921b94265802f0142028c5958b3717c62b9c2cc809f10ba2b448e1819f020238aa051c0a10f1a1aa466886e509961b9c124886304c201dc0178639164239f456e8937033e02940518ac6814b07b477e8f770caa44b2051ce2b020241fa050c78d0d5201ec0178a950c722a7a04fc6571df901ee37292c9278101e603986ba80ef1aa43c686e5005e17a433e940d1daa11ac8e1405b8cfa518202cc3512241009602b8025006e2e6a02bc2d714f6027c0f28a6b001a028453f8cf30fde16940c480a514ce01dc03c805900f6015c02d8a650462293c051836b0886295c52d93d306a2297c67f86f51dd107960508c6a8313079452540a1813e0b5c53d8231149e02840c48a6b07be0a2c525922129d2183491393c7100643b49e2970f01d90a2e0528a6705ae29ec0c480a119e6480453b807700f2016403d805700b6027c5328231149e33f452b93d30dad062605080a514ce01dc03c805900f6015c02d809f14ca0b5c53d8189150620c45fd8a5f1bee260a0c4c1e51496028416b8a7b240229dc0528a6700ee01e402c807b00ae))))) (q (q (q (ReplayFast.packedGroup 6 0x15c4c248e5806e35ca2ddc0570b75231e01b8ffa9137015c463432180ae00dc190440b806e015c205487d806e015c7c2487b80ae274a43cc03700ae385243ac03700ae24ba2c0c0370b0121ce02b80372dd921c602b80371a7905ae01b805702d50b3602b8037059921b601b922a8c83015c01b864090d3015c9d4485580ae23fa429c057006e3a02428c03700ae3f7a427c0372001213601b920e9093015c53e484580ae3ffa420c057006e21ea3d2c057006e42823a2c037109d1b7601b80571fa11b5e01b805722451b3601b88508d9300dc426465f806e21122f4c0371091178601b805716f1177e01b805710f9176602b803710f113fe01b805710a912d601b805710e5021e01b8057010d119e02b88528867015c43a406180ae0182206c05710e1101e02b8b9887c3015c5cb43df806e21021eec05717890d9e1b394b0876333f4544439999fa2a3a1c7cd172e361bd454b436799fa513a17dc19f29b6480455e8d6f244e58aa12dcbdb20c22ac209ac3b1026a0eb211fd5b715f1084e39b85690a8506f63548a0c83331aac356930c829f0d9c8a441438e26048e3808b4480fb18146be84e5133e17dc356976680c70f641f08199223d016e5558713163100f63f78bde80774dac3ec860b01f210ca01cd36b123100de01c805b006d00e60318a3f189200f450d83dd146e00ec01c8e4f072901ae2cc8d0a807b00dc01e805b80c628fc019858f0d9900f601e8a47005e28bc02d8a2b0b32018c3668a3e80b700f45238063147e01f41ee8a37006e180482b942900b500f60318a3f00fa018c51f8037007a00cc515806b14260f7451b90b70e2e288a01ec063147e311401e406b87ba28dc0358f570ed2050c5079173006e018c51f86a10fbe262460d8e2105f606f450f406b9466018c51f806b0e16288a035c3dd146e099c1aa806b09c6137c0918143141e0ef411f96d10d5a366a0a1c06311c9048e1ee8a3706aa018c51f93e3077a01f63d28a0e80d70f7451b8267186900de0318a3f07ba28dc01b8039144e084c509807d141e1f7c4c489931a2a32a479d8143029e034c50b806b1436099cbe683b70692330c5198131071e288c272840c80d7018c51f806b148e1f7c4c48b8f0076048a03ec25b0426284c0358a47144e0f7451b803b007226245c78d151e7645cc03e438f80c61c2c51f425b80c64422109c063147e310c0318a3f0e2628ec38b8a23144e0f7451b8d15009a3cea0a7c0370072461a091c0391ac501fe2728605024501ae513802f0c6a28ba031c06b1a2a018c01e8a2a80fb358c50d406b913201ac5118063145600ec01c807d143601fc507986f142e0cdc1ca88f1122200f601c803d0bbe40fc32e838e80ff00dc01c905e80fb22640358a23006e00e403e8a1730de1d1203ec07d144e22640358a230072211c9938a0e80fb226401b80391b461d12035c07d00d601fc50792ab073101fe03f8a4700c628ac32e8063145601f401c803d0bbe250412d814f142e1c1c4c78a32829f00f40318a2b00763bf450d803d00c628ac03f8a470072177c68b89b51282096c03e83dd146e00dc2bf84ff0e0e1c542518a3314263f8c02c8f5700ca25ea03fc07d00d6018c5158037007200f40178a2f0b32195c2ec894511461c5450992ab0e8901f60358063145600dc01c803d147601f4523802f106a28bc4b685990cae283c2ec944d128901f602b8063145601ac1ee8a3714764804521807f00fa00e44de803d0cba1fbc2ef893d1a2e317c4da864b0cbe3604507814f1466010c3268a17236221b20a7d2011486018c51583dd146e00ec01e86a1024a285c4308efd033e286c1a88d030bc101ae513814f14661c1c035414f944e01ac3ce83dd146e084c5078063265628ac5138037007a15fc0a784ff09463f8c1ef874f10750f7e1ee8a3700c6084c507932b005e48d21c7d36d148d02861e387e91182049435091bf243e388c97f823b272e0d2c0ac9509271202847cd883a842713e409e805300c628ac51383dd146e084c519838f142e049490f8a3b07331c54509438f8b2200dc01c80dd0286226468a84068427018c5158a270b220f7451b80370072129c7dd80dd142e010c3838a3a829f248468a83de80c7018c519814f18aa288c109838f141e0f7451b814f007600dc01c8d931f2638b450b903b143621a4513438f829e315451180631466181c91182138e1e284a0a7c06314660f7451b8213240228ec0a78a2f0d5248dc3838a22829f084c4188a4724020f7451b80390fea19641cc8467144637241c790af142e33b450d93bd175e4f5c0e4814e871f119c51182131062291c32c87f507ba28dc01c891b30de0e3c50d44678426480451d80630e0e28ca1ccc5ff08cd084e52182130bfe1b72109ca4307ba28dc1cc8a3b0c7228bc25a8213142512d60318a3307ba28dc0218639145e16ac13d870f144613946e492371c4a17dc35586ad025e0f2a1ccca430f3a17a441d4063873212d43f080630776285c1ee8a371236283c6f88a130d422ebc2d78a23006e00e482f889b0e2a28ec42d9201238a290c275886101e618e40cf8d03145d12d603183dd146e37c450986a1175e288c81d8a270e2a01ae3238a3b2402290a031c3dd146e018c521920125ee28ec509806b18aa1c54511406b80c6290c0358a2f143600e44188a470fea) (ReplayFast.packedGroup 6 0x2cc435081e30ed23c4c3a7814a83c7086c598880d1f4e2c8456384410a1a618c9558ec50c4a2b745c5833726f2590c4da84cb11da154c0f146258d425d7c1a88ed88a1b1a849008a9519fa2b74baf8cd116d20efc13383550ade014c6c8444196e2086e56387dd03ca18943ee81e50ed62c844068fa724021acc13d850d15ba0efc9de821b152a21ac4a989b5272a11045d28b1308760d447fa973c90d72a540f68935113a345c37d8e8516264b2c63881470c8a2d64435421b8a1a2b743ee81e5264e086a286c7dd03ca1dac367880d1f4e2c8467e9379152a26d4c3192ab1a2e3b1450d40e58fba039401f850d071211244c18bef166238a40f28df517ce1dac14c8d93102e39f44378ac69c53260c54a850d01ca2cdc7148f49164138a60728b37019f033c3f14bef93062a5428680e5007e2fbc70accfd16412fbe5f792f703d12fbe81d91c293072fbc4c18b3097df427c5818bc70e062aba5f3caaf0fba1bf40f24b7183d22cc2286c0e515ba4a0c55787dd0a1a2cdc0f292011c2a26ae38a8b028a1b2b7494180e50a1a38545818aaf0e2a2cca286d2831fb6333c54a8ac70fc62abc072803f0fba27b43238b131d0a40ec5908fa710a63cf439c86a30a19214e3f7841703da193432589a9134626ac4708d17183625548d090ff1286107c5b888530bc1260e3f18607265511b60eb8e6281cb1a8c71a8b310bce260c9418e8d155e03945f7877d0dfa2cca072c0e51a5211b24c1ce350bce40a43518add1c52260c3ca867d17ce470a71ac6a31c4b38947094e29964240a459b8b311c5234a4414882d16661e4c60a8461033e102449b8fef152a2f1c5574e298bce2cc48148b370d462fbc3be8b3304362fec65f4bef90562fbc3974e25940636aa70acbfb004137d6ab78df488db38f4414846d105937de8fc8d429beb079459a9029165e3eb401f8c9f1bdf1bc45984ded93fe2fec94e810123fe4fda180c099012a1a0a102c5b51ecd08061008205060137466628e0918021e147634dbb9d76504a6d8cad7151e24dc5804d9d8caa18bc7d34d8b923a177a6beca09207a4072236c46d0f26118a09ac353026935d6079812f122935ce04791fb26b1359e25e90b121c917ae98a91968ac720d45eb85eb0ac6504a680c60d078e34026b1d201025a4ffca4a446dab2a11b26acc609007644e20abc4bd1386459c85885cf23c2055a6a8d23b0d0d2f7e09692010ac22f7c0284be7a0c62f9a69ec24f14f534b62d190749a4b1a8c8de4d238f1a3dfa685c22d2a6934261a492109a0b023c2e44d038d5233ca680c0f9252a4fcc0804cfb9076333c0644cf38f1e1cda677c099012a5dea665c12d18e532d6af589fe8fdb1fb45934caf81321f6c69695a2995b2a4c6c58b0099431aa472a4c8ba90e4f4c0294c7995be2a943878ad686e72cbc1b98ade98e70f2c62e4c6b97325142370c6ad0d5604bc3eb87d503aa075c1da86e10bf531260809112988f26d478a41838d423674b5e8182855b55741564c35896e0d621d8cabd07622b12015c87d0055305634180152a5e20b2601cfbf15792ff656695bd1b752fc60cf844322a239aa5efd0d30ac1058e07c83c30c16013cb9c939f02c52f6e35595da978b1d7cb7d48278fb2209a5e0c39f0bc12ebe32a86590c562cd2514cbaf0e1228a25d7cab50dee2d125cdca8f0e0e376a5ccc1010b4609b400c4b9789d61afa5bec0f9078608ec6824b7b9ba260dc71a858696f329ac0804b678ed23d5a541c08711b60c9253fcb010e2a2c9a53ecb010e062c920abc15700a129ee6188dc1249d29de0808cfe94e7230c9d74a6f9ce603f2170c2e1263129ae1309022874b03cc1d280d087cf01bc1f382dd1719299e350937290af08ec61183c51c461714682446388c6215a532c37d0d95298e55d8017154d297e42d878724ee005252dd71d15a5296607b81b094af11f4165885494a7182c2e74a4f958e4a045784a4d8d4a1a9c0754a4ba3c237d2521ca430b4a5afa523cd5519122d5a147c18523820fe414784389487061469b83590b4a07740ed9161030a0fe48e0852b1c060a3c03a4a3f8b4a50ea51dc2bb2c190dd661b8374946f30dc0c3863094674c340684a2f965257d432b802f166928ae310884f0c761032513c5a5176d288e0f581e7143f3b2c1f04103807e3e9c7b189b51a2e3b147f685db020e21fc08195c30c6a286e60a8b308207003c08180210fa61a54bbb41038792040a50bcf5f16490e661cc8b0094271b2445543df97620f7a507c41524ad283690087fd168a1a544de4a079df22c5a4e9cbc11649102e16688ed081526f659e9201168123ce2ec83e08fa757cc59d438b87162a3c3818a8687170cdc088838b0d2a1f4c49488f3127a0e54b8d824f15510e2e5588703160900de01b838a80af015c5bd48b180ae22c217ac05705e9267e01b80571d850c6e02b831a933700dc02b93d09323015c01b9146931f015c01b8c028ba7015c01b85d28ceb00dc02b8674930b015c01b8ca092f700dc02b8c46873f015c1cf41a180ae0682162c057058925b601b805723f9253602b80372305088e02b8037044507be02b803703dd247e01b8057123d250601b8057241524be01b80571d35248601b80571cb90b0e01b80570585246602b80371ae9244601b80571e6523fe02b8a5891e300dc02b90d491df)) (q (ReplayFast.packedGroup 6 0x79620c92c51e2102263588962806300c40448f27166602b45578b2f0e1e2c0c8bf87dd03ca470a131c1a91ac9039639d83230f4102b604480310fba02b40729370815b0224056819f01b200c459782631666010c59880890dee2aba120c6610cc6192c0a5c64d11e502b601f87dd04c6079459b8241158e02b40188b2f01122abc4f68add1716174a056c7dd04c6079459b8241158e105c01f8031165e2ccc0568b1301122abc1a8814b13860f0454a8441164240b421d86f716621dec3548ce12031110630483511ec2168c0268f4d227a1384702812f0d0e025422d846c82970224557803102962cba120c03f04c600c459980ad16260224021824107765f8c4e18440848300fc0568b130062022456e84650c12270c1e382411c2a2a52232c0ad16260224232813b152911961a5803104c62ccc01f8043015a2c4c0448f6108825f8c7b38add011e33f47488b208883163c2d1906902022c8478a8bf914350db63b785e0860b0d4410786a9257240643ab826d05764d1a131c03101123c9a0a5c70f1605039679381e4815b16dc0448aaf00622cbc3ee91c30e120792044c14b060a2c0c8b48263007e03941828b0330c62a540a5920101122c4c56e895b1642180c6e484e524722dbc05685f303b60a5c343857128b9098e07283051606618c54a814b01122c4c406883108ca51646c98262860b1f7407281e500621c1c597426396422b1c6498adc82971f7407281e5006237bc59740e5a386022604492ab152902de9228e91232e0a0452495ae811300c4597808917f62c0c1318089027a00c46c9821f207602da044c031165e039456383c50112052c131c6f51661052e0728ac7078a02240188b2f00861c1c59940e5806204f41ae814b1662087c07280b796422b7467e80b6843f3e1c1318c8a829700c4597814b0de22cca0a5c0e5164200c459789ed240220d459b803f12322b741df86f5011103964f6812d0bfe3a4459b80d301ca2cc40a58b33106a00fc9de892115b9052e01886f1165d03964f693bd15ba248405bc077007d02263ee8e850fd1011e22a9174806303943ee8089007e20d40188ac7016e2c0cc37814b00a2011c74284bd2089052e0188ac7016e2c0cc378089007e039441a8c23078a08ec9ff8cd9060a144493840b781ca022401f883516661434044803f00622b1c0238d0109f2014c07288351666487c38a8aae81433d0c1e2823b18460c140298159014251cc0778c7480630394044803f1062470c0728089007e20c4018814f06ba02dc0a2c6a300ee064436386c5045e12dc1ac9018816f1a8c96081010b4e4b6415d8191046633cc3c6854280630394044803f10622cdc0a58add00621104590404781ca022491a803e806302dc4d488e100622a540a58add066e0394044803f10622cdc4f6864b2386191c32692ab155e22b402340b780622a540728089007e20c459b883516662e0c8e186a30e724aac66b836c808f119c4468337082e23844768d172646377c87080e3043e002405b89108063052c56e80e5011200fc4188b37106a2ccc4f6813d03da191c5898471164239f47bb8445088e00c48b78b830c9a192c35187450e72101c66b86d70bc22c0c34884cf12a6345c8e44031811200fc0f6833701ca20c459b8417106a2ccc4d489ad113a2384476885f028a377c1ca803108fe011c10e824925422aba238c089007e03944188b3702962b74220c6471626168c2ff8441135223848879322888317fc2d18b830d461ce42e38e91256a4d4c25f93fd042e03120a5c089007e0394418814b1642470c044803f21020d740728835166617fc9de8aaf00a215844d5414b82962c4c22084bd096e11c40a58b13088212f458180e5011200fc41a8b330a1b1bec59844718d422e6484e444182962c4c0728089007e20d45998831166e11047f18bf31b461ce410e8a95170607b44d489ad11c2217c5f480312866067c9198aae8883052c58985d10fba2cc42208b031d0a270c9eb8d6688830394044803f106a1bec599436d93562aba0a5c0e5011200fc4188440811327b4406808926e22cdc0a58aaf06da260c5998b5908e20494563850d14822b72286d28f0cea29e440b4471966211c41b6814b155e022459b8d011b4614345634b59971629066d18cbe9307022440680e512f71e7441d486f8d4239521b6c14b01122034072883b06da1d1c435c12520f626fc285436d88e202244068a9502962abc59b8b3106da2b1c06c819f0aa6143240dc9bf23b1154e351881b27f514364f68add1716093c33a436d811220340a58b370a1a2b747a48b210b46317467f87d726d60db48f9450d96622abc3ee8ceb0e063a12182c23b078a0a841528305243e27ac6bc8a408297052c238cb13011211063238b368297022459b880d26e24aac54a814b077e230c62e8ac71642105c816843b285a4b4c1a88a768297052c955805301122cdc2208ac710ae4eba220ca9515ba27b448c897b1641052e0448b3713da618c0a58ac708822b745c58337124226140698471259511060448b3727a632fa0a5c08927fe470a044c14b0112052c107942d1f5a11045908cc91376217c3ee81e5155e405c54a986f135511063ee81e5101a0a6455789ab05324804010821b8b46459a0a5c7dd03ca20340a58299155e26ac0f1c29924022f7c010414b8436) (q (ReplayFast.packedGroup 6 0x254c4a78d1718363c0c9d189ae80ab0084050821b024a01540998a9f15a21a8410a823d0bfe29bc8fa8a5e847b004c5ab823d163908568e180210142086c092805502661a8442d85ff14de4714275909c80ab028410d812515a2008410a801316ae246c573833700aa02b453d824902bf1dec7f8405592362f5430386a110b6049402a85ab23d24714b658ec902be130210dc215157202840098b571692086c3038d0f1a1a2b441e08ae7066e34f459b86a30e8e4d940068eff23d20abc00a421b953e0284010821b060e170c0064307842a004c5ab80ad238617fc2d18ceb15a2454c9608afa842b0284c23821504360efc62e8642843729bc2ff8642842b0284c2381251be229bc2ff897d01bd028610a8643043637c4c23830718ca028406f4307842a470a10dc21523863194009938f298908562ff80131bc500860108215238616ac00686a127e9085610d8021842a008409284990f060c1c0099863019100860098499060e08540109863153e2c74573801316ae2cac6aa80a115a236645d68c650806067a24cc21500261262183c21500260c1c24cc49918590c1e18383bb077e1e0e009867f81b2183e8e18c6515f50c1e0098215264e2a7c5ab89c30fca2c7441d812515a2470c11ecc65301a067a10ac2150c12003481c4215842a1fa49eb8d67001a1e0a10acb4900262d5c57380b70c1e618cc378ab9042a2b44127833714f62cdc0068eff179e08f205bc0c9002700bc05b8013060e19fc3c1d1c302af18240ab467f860e02dc30186b50b4643922b1d7cd12290c1e05b802f060e45fc8e1430796826154009c0b700264c9cc3181c9805e1aa43c686e70dca138c26f8543013f0c2c7074013860e20d45a780b7005e00c454f8b77013e42bc5f18b2b0d6a16649ff86091572014482d8ceb15ce23a46788fcb128a15d4451885f0a3a004c80b8fcf097212f4069843b0802244ca8e409f860e02dc04f86b509ca20d49ea945b039220848928050813f2a7c0178b2b23861aa43c680b70c122b4401780310dce1b9412484cb013e2b9c172826d08af04045d54307816e00bc33f40b7961a02dc22b8b41060e1bd45a4430780ee02de18380b725321e0c44783010ac50c1e05b877d016e20d45eb9313105619f41838c3a8bd720d463040b792322c344719009005e00c45bb80b7165616644b140b7805e212c8e189190d9e02dc3c98795002a17ac922496397c637dc59549199692212c5a0807718cd0a061408e910d5e1ac40764281a48a0a042f5934e91c72d3c58686b52556341c425c45715722c3438a8b4e88af00bc8e18077005e00c44718b2b0b322f8c58692ab2ae6345c4a9845725062b9c93f884a91c74aac62e83bf00ee4da2425c14515f5115e0178031106a0d6c5a742db8d461e3476a84571ffa1b9c789935f0e5e0b6c39b90f526c24fb41384829897a182488647c18352062a288c6a30bce1b1a134c2690062195c13493b6814308ec611921f17e6215c28880a08f4321f423f426988ca1ff4017883b007e1f040cf826918da1e8402193c310c223ac2df8df28f431e841348c6d0f82067c00692ab10524f0c430890512b6479a414c7a1001a4aac2d282690f8219549ff8053275e3d9c9798d372aca5644bc047a18f82067c1348c6d067e00bc01f84650ffa20ec33580d900860034a4d960b11d623dc2d284430caa619a134c02f007e1f040cf84650ffa20ec13487a1008600149e147a1805e036436bc00d0b4a56b2134c02f08ca1ff441d82691fc20032134c3bf08ca1ff4017883b0f8219542d292ab27a6014c134913d0dae1f5c35186af2aca1e849e192b32d8e023c21b81ca8f434aac1ae88e28daf44f40cf802f007e19543ed909d069230fc29993c302d23dfc3b48fb088cb19542328d291f4e1e840cf8c650fc6182436b47a188ca19546948fa7007e1ff41ea8443105231b43d0833f0ed21decaa4800d1366169447b9866905319546948ccf2b611e8623286551a5200fc22187ef0fba31b419f87a10cd6364c9e18861105223ac48289b3293640746d281c5192a0e3412a85df124222544ad8fab21251e8623286551a5231b4204803f1052526c4d8960b063223ac3d087bc90530f543548c0d1096092435d8d9f27b223ac3d0c739236d19ae4ad8aac8a071b3483844658caa11942818e131f4d140e232895b0fda19ac0cf8919005e00fc281949d088610243f9938701ca2a4c5e38aac88cb256c33584651f4e52c405f800c88cb256c232450380ca3f8c83d87e30a061f9205fc065017d19ae32a87a10caa19aa281c6a3105200bc05f9845001a5424010850326ed20a632a882892331ce432a87ed0e76256c59189190d461b1c362896310533e9c41498450f2627da4b1c0bf2b7d256e32e8657007e00bc01849198caa2c8c48c866b8cd63e9a48ccc650b4a36fc67f47c18caa1e8663285a522762ed23a2c63900611b5e52185a5266644ec954874d05665c446df873324c24c243e0466b905a20a423087931829174e4c589890d362e3c43c406d8ba601b20dfc5a5276205fc8e681bf144d174e3b5866a8a373f547d68afc89e34d7c7b784f08a1b3824272867720f908f625e823d19ad11c63ea85c888db161428e44658c723d9216eca4303790a8e27185830a350a8615082dd0545110632c86551f522c4c54a905715b9) (ReplayFast.packedGroup 6 0x2b5a447c02f0c2121ae3ef8b5281e314cc35492f324d6294424780f1002921868369796909759945e54825955e00bc55d425584aa11141c841b7932a217c4c48b8f088e06dc23c4821949a51ca3f5c00d0f711eb619b898b19620d8c4ca885f13122e3c1648d531b061034058908e8f33112461492291a391e2e01787b88f071e5433e4745805e2cc4c1d867f8c722d22307c337234d170e04388da8b7f17340698a188a1f03dc7ad4509948603dc5d096fd2e2a4aa403a971101d9132683b84c91cf10cae2fe948a815b00fc3f784170c8e4ef405685090b4a1d12056c03f0fde105c32393bd0a120cac056936904d102b62df819f0c8e105c01f87ef0a120d7431c85c90b8e02b482e8a3f2f0d14260068a9115b25114786432ba77a00fc19582690b7e067c3f7841706ba1ff42e485c701a612bc1ac932d087620644da88e126462a2c8168ada86571ff43f1883b277a00fc1ae84fd053f3b3c1ac87e310764ef46f5913b0b866054143846b002a4aa419582b90c1e4e6c9f0829f0f7e14242878f2b0b95183e9308e6f1aa257e42fa45c38b464cb42e445bf807e1fbc1ae83d501b221849de89b31ee105060a0873289e312fc25b84bd0b4600bc0c886a30fb613c44f74581889219d22a9d5d1113d154635686ab01d6402a269c0b107250dbe051872f06de0a92260cb230e122ab213bc337089240da13ac27504ee39c41898ce0825720d43f5812b0f15126675193130cfa4ada1b9c3731645105622e8371904a327a163d4290cf90a261518289105d0a8e3cb8799286a118c00a8eb527de39e466091630bf50a26231826ba5f213b473c928b0bf509363c68bab1daa4be473c423d9f0e246c71642158ee60932052c00d0d4202920b9c173114e17820d6cc3115ad05f6108854281fb00bc0d640a598ca01944734049835607d2012cb191bfe164c6344021926223747d740138092029454f986300262d5c010802501fa010c56880050c1d0296010802501fa010c10a40218092004c010883b18a9008601280a518ca004c5ab953b00920084a4f823d18de05f211ecc65047a09ac755426f83020fe2100c3e1126a4614085887d0bc221b43b8844b10fe08044a085bd027e11f2126c66d1286178210dc25f14750126052802116822c3400980250092086c11ec00d077e1f947f0883a809300845a08b0d0092086e3878ab8814b00948e14049804a470c012804901fa004c632939101bd012601286430092181c0108b0d168202943838b4e814b00940098b57197222fc26580a48093012410d929f1571086e01096791619051e30d91c281fb004c012800d231e02b205bc771049a370a024c01301f9009605b80490bfe004c01280fc816f009402480b6828314c400a4025804a2d240108b4102821824c57414180422d040128b49277a5282012c21b00922a7c0108b4100262d5c11e8ab900a21c3c58686090546270c5fd8a6f16ee0eec3d68ad12ac22caca4f942f15f60d441b8802501a617243ea85a5020202b413696ab0dce3ad43b49304804b1e743878b2b0932051c14480250a72254c4708d1706ca1f449944025965612640a0810f0216041c0a3942f15f6280401289b5137226ec4708d1712aa217c1b28369241a43243e8841508963a5c2c0402586a22cac5008cc9128610ec18383b50d2209bc4a9801511c2345c5218369241a2534163841509a6009224cc899113a306c4a98ead1286126211ec21b00920084021821f047912663488539060d0dc68fb936e860f1544157c5d9125508f610d8049002629bc2ff80c88437004c968821b15720124009883b2506032210dc01300422d0413d883b17f6319a092d24d203901269558da30091015614385428093008455c8b4100921bdc5a44049a26e0f1c306801316ae2b9c3f18049169e036457d8ab915a20cdc02a8b371dfe16945ff8c0d1742004413840559a7a29ec2df8b488093004c4bd402180aa004c09280c9043601242d28e2f0042015411e8b492d5e086c009812501922a7c595949f16ae067c154956319023d544dd810710be406c46183bb069249a448a423d809204945bb801300aa032454f8021161a527c5ab86a1282a067cab18c81137226ec4aa885f0d22406c02190088093004c056821b024a2ddc02a80c9153e2cac0108b0d16ae08f44618cfb07760d2493480431572245402481071ed908f600980ad043604945bb805501922a7c5958021161a2d5c568915315f60d4411e82af0d422e64050975f25760d6c55c826d208e2d3c02485c5096e3db44358107179e05ec06842af802602b45ab8055024a2a7c568915315f6086c06486a31a424fea11ec013015a2d5c02a8125153e2b448a98afb0436032401087e3277a20ec2a992b5277a1a845cc92bb10d6172413691ff179d086e0098055024a032454f80210c2633ac10acad1047a470a092c013024a2b9c7ed8da31076190c021867f03371a84baf8cd116d2066c079412580260154a4f8b5716560084586838908920494568821515724aaca9d8cb91a3a029468d8fb7136a132c5a4869311da4c2c3754125802601545958021161a2d5c4608d01107654ec65c81251a362d2210ac27b07120154010801316ae2b4419b821516921a8499592bb1076299c124837114f633bc59b90351a32183477f8b8c842b09ec01097da8143)))) (q (q (ReplayFast.packedGroup 6 0x143e350878d037a3fc4372846104c2255a0e4c1c90d42335c284851d1eb507263508cd70e8e072425e95db0e3a143a28ec43523fe292a287c509097a2fcc26f850f05223ca2284c6a10392142482d87da8a1f072425e86a119ae4344aed855f2b89142635084bd17e6412410686a10fb6072625e850f0b9e15ac28e91e1097a4c745f9850922823fc435086eb19ae1d3c3048769099607242d185a50b1e4dc48348e1b102a26d468b8c9d0bae3fa22b5d1e1097a4c745f985092282057a28ed1e1097a4c745f9850922823fc43bd87d90ad64784284851d00a2162430483d28b1312f4350910c8a3b399c287c5c123c212f498e8bf30a1245047f88eaf0d42335c2c4851d0a1e01422c4cd2f0f5216222b5c6a11e2e12f498e8bf304ce09b48a081011b6914661d58d9a8a1312f4080823517e5137639a87312b2a15ac6b544358d4e4b6a1cfc1010b8e172425c91ff00e90dd60808d048643290cb318359030e0ffc8e782b900290c5eab7861106b21e7a17dcf8b172a171488886ca85bb1e3462941bf8de62b7a0abcc35130103063548e248143055c0608ae115be02847a9415785f602840608157037e2b5c5708703154906fe02889c30c1212f46b385190796168c26e88cf28e9055e56c88a30183030457180a1154a055c88140c18182028417d920115ce191c0218c7315b1055e06080a105f637241e5804305f602840608dc9215e0f2a060c0a101821e740df815715ce0a5e418917a837f03043ce82dd037e0a5a16ecc6d15b2223c57480a1154a0bec18b8a8a852f0a5c5738ae9018231b40508aa505f62a2c16e820f062f2b543fb8fd7292e3dc216ec0a105f631e415ac3cb13850a5e060879d02ad030606080a115c6480457380430c8e2b6414b80d9033e290c56e8ae32402239a14bc0a105f60f2c52240f19b8e03c2100d0890fb5030610080c102ae2b9c0508c790d5220dc04c87912d7a5a7cb569637198a0c5c9c087370e62137c1808233186e273c3164201818206fe050815703d22b9a0abc0a105f62b8c0288aa50c8e2b640ab86a11052440a0abc64715b21ff45718adf0a122262060c0a105f648043c38ae70c8e2b643548c0d117e027c02183cb18ba270c6368adb15ae154c8c4920101422a9417d8abd15ce00f454589d907962e0c522885315d1028617d8a8b02ae030456d80a115c648040218ae7157a191c56c8639006200bc2d282011486218c35488bf24de123c5bf40a185f62a2c0608adb18da055c3ce82b515ce028456b81bf13862fec9ff860910622af4574820105ba2b743fa86a9037a025c14b84cb09be3c0c1ac8d17188e406214bd4fb052e1baa100cae915aa3f5c3fb9876837f0bec54582b515ce07b40608adb18da276456c94f1037e2af46c9820f10622b547eb8ae90fee478c8c289b5136e26e44dd8d1712aa217c7f585390c923a5c21a887d08f6627c202839f04022b7a0dfcad901822b6c17d8a8b13b210d4632832115a9028617d8a8b056a2b9c0f680c118da13e42bf869112b2217c0508ad90c26308c6c388c08143030463682fb15162b6c2bf8157056a2b9c0f6869112b2217c27c8a6b11d2215c350891310622ba46b780a100620dd40df4913856a2b9c81488e982ae030427c8a6b056a2b9c56f88e91b2655bc6f6880491d3055c06084f916f231b417d8a8b15b615fc15a8ae703da1a444a78c1b12a6345c4a889d910622ba494491e321fe067c354820f24de2af43088add2886474c3fa903f235e112c4cd4611837e200cb3142b58f3a0ad456f88990c8e2b643fe85098a122fea15ac64715b20ad46f58ad6856b191c56c815710ae0bec0608adb18da0ad4574857f157a00f454589d903da105c348902d129e2564325864d089a4a2442f87a0856b01dc0ab40c182ae030403b8ae8818320340ab88e915c64804573864715b217fc2d184fd01821a8415a861081834804573864715b2055c02680c091d320340ab879d294e2b644748abd078a09fc21a886324ca519cbf248e985f62a2c3ce94a715b210d46328ad51fae421a460cd6f111f319421a415791820bec48988e927fe182455e8157111e2b9a0abc15724024c1a474c2fb1516244c56d8c6d03da2b8456b891924022b8c2bf8df711d21a443e4802f129e2ba460d8f629233244c56d8ae115ae0bec0298c6d15ce18e4325803112320f144f186f515bd246656b8ae115ce00bc57486fb15c600f417d8a8b03da276455e84170dea2b7c48c89071352263c9628b829233238468b834f0fa243a41b0491391820bec0969369118217fc57382fb27fe2af4447c88f015923a66368adb288637da473c63915cd238e07c860d16ca040494a4509911e20ea17dc5090c1a0bec3f445098a122b643238ed715ae2b9c4718adf24021c1c57148e38a122b643238ae71dae524421a48c195b2228e00684348a132b6421a83c9078e230455e42fb8a12228c17d88e324020f245528adf0e122b8a471c3c9078e3ee244fd2b50b92171c07680f7097e1a9c8e545098c1a1f8c01785a51dfe17242e382fb1076142495a8bcf097e35fa284c02f07920f1c56f889f0a12248a17dc60d0b4a172401783c9078e4804a748cb50802598c076913b23560bec05f8cb7142123060178c6515d2001456a48a38c222b9a44fd20115ce191c56c8ad725561c3c55248998e0e) (ReplayFast.packedGroup 6 0x1ac400f843515e233847688e030352006c7ad88532b2a12fc34e4435829610d459b8d211226115e11a96ef097e036a21ac031166a30ac0408415958e052c5988031166a1f04379897f155e10d4597437f80621be459a43718ae25654343414b82961e34358835306e20dfc5ee93dd0dcd0dfe0a5878d0d62007c2b3854304221b9a1b8c14b0f1a1ac437243538f1a1ac45d594bb042e42e4534414b8d9e1ac42db801f00622cd459c814b08760d4c59b93710fbe26244ca8c1b10be2064834926f15e20dc4894844086a7052c21d8031166a2ce4358801f0fbe262460d8b8f1a2a0d4c56e841524de2bc422b837e882b163c01990690bae332440e84cb0f962e9a1a9c01f28a2163c01990690bae207426587691b1d052e59c835315ba052c59b8031082a2bc459a84570fbe26241bfc031166a1ac460d8b8f0236367c590803304920dfc53487da88af00c459a8b390ed230a426c441599c213ecab7414b80622cd436789ed0fde1f7c1b8898b13122bc462f8c1b19c23b4478a8f070ed21dec2008661102e2ccc77d84550e7a1cfc0a5435396721ac400f83531d6a09b408383ad08ae2cdc20a8af119c20aec491445780622cd4a28858f006641a46d6441580622cd43ef898b132a020442f8ac7077244a454a4371867e113c0188b3513da38047a387df0cc619844c48c1b171e3d444b68870844723a432a82c7164200c459a841508ae2b1c59b841706e22bc422e87df131234544c58cb113da19343258611020e076c2ed93f10fa216742cd882b06c2088c467883e8c2300c459a841508ae2b1c8e18b37082e0dc4578845d06a21f7c4c58cb11d6a0ed40808267155e36cc59782250c21115e20a91c306e22bc422e83510d521e34670868886e323a41ea8371082a2cdc0188b3511d20b1c3ef898b114a2b1c1a484570d5a3ad413696511cfd105647482c706021054498878915e20d441da925d09511e26498841511d20b1c09f8789158d24c61338aaf082a00c459a89411066318220ac41511d324c41338aaf00622cd44748e4912831c4c59948e980622cd46158b37126209b44748af1114a2b1c1a4845788ae470a498c8e915e224c45998e49166e173c4c58c5f147a1ce405384a90ace16a2498c8e915e23b7c0188b35027e2b1c3cb8463281e24ae3898aae924751fca0b491b884e0d243548d2b1cf209b415d837f27bd24660e181c72121244e09f8ac68a7748342de853b094a0f842f4833d2081226e3508b991ca915f634b889a873f04042be839e91ff49bc57848e98f1a4fb2473c0ed011e0f4a46cc1010afa0dd2467cfe1155d13fe27f897091832c0c0188b350dfe2cc245cc7d51c6e040233ac3b918fa03fc256463d882e19d419b863c914716744944853add64ff218ac31503ba15c400a484b866e3d42414c15719fd08c615c82b304620054292852f13911f060188b350e2e1c043868b0316620724597479f8e82101a189c10118c60dd2187d1770bb223fa176c23b10423c944cb428583922cc213ec113109106d694d85de832f0d4418783131aca0fdc3e083b4827f173c4c58cb11a8e08740408b37027e05cc7588b2e82e700c43828b34827f100c19c83d5027e2ce428d942d033a38846408c95016611e423b8c8f1322221c2e7898b196223dc1b18841226a07ac0f690f88167100c19c8907120a238447b836307b244d417c81c10166065c0b9419d88060ce44da89b31376238447b885f1a8e0d8c1ec913508f20b2423b8285033a0bb40da80b3193504fe59983d5027e1954414413f9666100c19c83d511461e7c56e843d0b9e262c4c4899510a606dc6588b8f10be351c1b18da525c60b2423b825104fa02c409f884a8f3f00c459a879f146a2cda451c031166a1f7c4c589950102217c59b8d490f3e2b72429caf11316020459b899510be26245c78cb1080600c459a83390f3a20a432a88530f3e392456e8b31087a06dc12a87010cb60b2454184769133234c192485395e20ce4201898b19620d8c4ca885f1312306c47b8b390a3650b4338847708f244d40ce884d01664462414caf100622cd442988290fbe262c4c4808118362cdc64087a91671214e0188b350ba2214c3ef488f80fe2cc2429caf108060ce43ce898b13122654658808118362e3c42f8d4706c62cdc640908d16721ea456e843d1b4a4b8c1648477229e09f412880b11097046419288d9112d20a60188b3508060d7456e843d067e1e744f68b210fbe3a0c4c58989132a32c45c78d1510be351c1b18da5059211dc10e90fd049207e413e825106322abc192892f1c8a234c36788e514351ea64198ba910661ea48aa8ac68f53118c21d8031166a20cc57884030fbe265442f847706321d24425479fa3da2f2c231461180622cd41b08705066e2ccc307cadd0bbb00c459a870d0de62abc7f08b308b9f00c47f2448384ea22d43444283965e00bc5a1404b822a0e4c0e38dae80431f7c4c487ef190e193c479400b839213e458f85cf004242fc00540218d420e7427285ab0dd60c4c932943f0bf5002e5748aa1165a044456980dd066e1b3c0108b8f1a2a39a41ca860f2c36012c2ee81c70bbe22e448e84ab0016120c12c82831f75173e59c81c910cd16261ab93b48ad72ca45888ac52d1e2bba2afcad9157a2a2c8978ad48a3b51f42728e790bf5037e538864701bd)) (q (ReplayFast.packedGroup 6 0x62c56385cf1312306c40c865519922c8464a899510be107c5c7898b19620fdc57889ed066e212c6a982c90bc2041c0d28845162506960188b350c2238242fd8b0309d60d646d9870b165d062e0188b351886110454a81ed00622cd41bf89ed1836107c0d2844b03162cdc3ef8993132a255442f8cb303ca074e2ec82410c9a14e41f0418b86fe306c0d2843b08820fdc5788c7d031620543b4820b015210ec1fb8af118fa0d74527842706fe2e2c220834b101a00c40e983b5076e3b941858273059603fc84486111ca90b2e63e84ad265e38643508231242620f2105c1a508760fdc5788c7d06ba293c213837f171611041a581d3076e0b2c10584ac8597109c1a580ff23aa184404b8f0f0262395416585fb2112126a0c5cc1b034a10ec1fb8af118fa0d74527842706fe2e2c220834b101a19547d381d3076e106433a84ad0c2203ec8ea82cb1caa062c04b86e12f7510667d3820b84164e3499742cb81fe47543088d3283a70e041d780ff03a647520d2c37f083e110454a83f71032205c16581a5166d0b2e0f68031166a0dfc4f687df2452265420c885f08fa0bcc12041a583da00c459a835d0ffa1f7c4ca885f08fa11e44c882cb11fa0694210444187ee2bc41a5835d06fe00c459a844115ba2e2c34787fd084e134c36084350e7e2cba269c031166a0fdc1bf89ed16261f7c4c489951836217c68e86490d1a191452b8798816b02d4269468fa38600c459a837f08822e2ca32891288830fdc57883b908821a3c3d4861101f21ba23d4c7a9197e2cda220c441155e00c459a88558e1a2cba220c3b9071204f41fb8af106960dfc0188b350f521f7c4c48c1b238616dc0b18441103210ec75c88c08f530ee41fb8af106fe2034018842710124f9441e44758886213423a88a7080e0b0489343f787ee2cdc0188b3506fe110c6448031166a1d8c2028401088620344f686551f4e198c330868d0fbe26244ca8c1b10be388423e82f30bc221145898807165e1bcc5988e090e162c0a3b1c443185248a464043f786fe110c0188b35081248a4644437f8ec6470c3d4837f158e0fdc59786112ee91ea63d48add0ec62cdc0188b3513da10243ef8f110a7a24623d4c37f158e21543088af10f5238aa42ac76323851ea61fb86a3165d158e35386a1149a5b441dc85628ec70fdc59786a306fe2b1c1fb8b2f10aa2bc44038f690ec614dc2008b3913da173c48c8add0f522ccc47f8c75155d246619f843d131626244ca88f7171e217c97183d907b611e423b82c10172288a47fc0310e262cd242ac37f158e0fdc5978b3900622cd470c88331666215411186f91661215659c837f158e0fdc5978e1910662ccc018842706962cd442a8a951fe624aa42ac031166a0fdc597837f158e109c3608b130fbe265442f834b167238644198b3307aa1ff44f6813d03da23fc42a82cb08fa10ec64880ff095a381c1c048ff83da04f40188b350fbe265442f834b08f23f3c21d8aaf192208ec97848558c92191442a43f791fe0fdc8e148ff8d662ce40188b350de63a245988833018120dea2b8b329053515c59b478983ce246423c43f780622cd41fb873f8e1a2aba21ac0f929d50fde0188b350e7e0fdc59b8031166a0dfc59c822315ba1c2c3088ac700622cd45818163152a1f7c4ca885f1f5610d21fbc031166a1acc59c837f158e515c744437f967200c459a813f15e20fdc59b837f0d664ecc744437f87ee2cdc1bf874f165d1dde4058401220d0dfe59c837f16622cbc3c685a91ffa3c4c9af45778d4a4d6a1bfc3f7166e04fc5788b3906fe15769d98b32893f018483743f780622cd459c841720fe16dc1fb8f110c9a192c37f855c8133026415c845f187a1ccc398852d093d15760188b350fbe262c6588739193a105c3fe813f15e22ce44f68b3104461e342d4801115ba147c19b8a550f5a06dc168843b088a10cc20383eb105617844b786550cfa20fc2bb8b210f3a133c3bb855c87ef41fc30884170ffa00c459a813f15e20d7458185cf1316317c6588b830e7220a4597870516661df43c48b310d5222842d48011106e1b9423084df26be14b41fb4789a0fe2c0c2e7898b18be2e0c39c878891d30cf42f4478980622cd43798788832b065403143f79da20d641fc83f703020ae453648a58c160e7a3c4d0e3165d18460a58100886b34ac57844159cf20aec4b2434d928e4fb415c867c850b00c459a8b330e221be458182851d11052e20a834d0f1200c459a86110ffa10d40a5813f15e20aeca6793b31d0e3a223c4c6b1003e3d9c563813f11fd0d360188b350fbe2cdc0188b3502962cc43c488cf132a217c4c58b370c2210d421d88e915e222941a68ac7046a22446d08a9491d31ac400f80310576533c3c98965042625a23c4c789165e3dd41a6965315e10d3656e8989171e262c0188b350c2210d421d814b16621ac4452833f158e1c041c9834d046a2abc9a98c111cf91e2601887891669184621a843b02962cc43588031166a2ce430882bb11d22cdc37c8b330b9e262460d8f390ed21cc43a388ce922700c459a8c8d164123a630886b1003e49bc0a58b3100622cd43798b2f0e9e4b62467c6f3165d10d60188b35086a2cbc3c4c14b0e7f1bcc5984435886a1846578813f0829115e3a78456886b10d40a58b3100622cd4670877d09f71be459944358296) (q (ReplayFast.packedGroup 6 0xc2c1ae844d171611cc2ec84c91d2e2c821b5c87b0ca50d7606e8173158e173c4c58cb1132625540e18b3905d627b41f0879d16060c2c1ae818b0bca17621aec1c31672173c4c48d15183603743e48661103a3f1c3b9888f16410c2e0e18b390b9e262460d830b15ba3f842648b311f4e5c12185c1c31672173c4c48b8f183603743e5812104aa223c7d342f1955e1e740b98ac70b9e265442f8989171e262c65880dd0f960d8495e821d03da2a5402782f108ee0c6419282a51dea0ef456e42f183862ce42ee8b8a85d71f2c782428580621c2c59a41c381322cdc0b98ac7027e2bc40e1855c844714e478283e0838700c459a81c30e0a2cba0e1c099166e1d3c0b98ac70b9e262c65880dd0f965f720dbc40122960d820b9c031166a05cc5578941038602644144173838606dc0188b3502e6088cbe688cf166105ce56e828502e50b2e0188b3501322cdc405874f0e923a22142c1c301322cdc1ae843b087a11142238a4f15e20d2c2138af1101a026459b80dd05ae0ae43fd8a6d0a9a17820b9c031166a2b743ef899510be26245c781c3036e026459b80dd0f960e4c0838173080211e40f081ed03762a5441983c31dd62ccc3888b0282e7070c04c8b37100e2cbc0dd883302e62cca0e1c03101322cdc0e180dc836f00c404c8b3701ba06dc0e1c51b0376479441e41b78386037404c8b3701a600c459a81b716261f243ef898b184a16f425182cb165e0a14404883311090a163aa8f68838706dc58980dd01a600c459a87c903862b743ef898b184a16f404c8b3709460b2c59784a71606265442f8989171e33944058af108020de41be8da5087a0a14124847908ee07b418c933715290b2e3a78ce510160df406d428580622cd40e18add01322cdc5578285101220cc4a0428580622cd43ef899510be026459b8401084e2bc490e88368387088c5988031166a026459b945709f506de04c8b3701ba06dc672851b28ae0a120dbc28501321d2459b414b8b9a2e5425f86c32ddd02660a58b3101ba3bb404c8ac70ffa00c459a91c30c2238c4467418b880e4b3a0a5c7fd238603743548099158e3bb43088e2a813303743fe93711dda1f2c3e48031166a27b420b87df1d4a262c4c4821d196234541b180d32386191c326864b0c2202642a6814b0316088c56e87ad08760fac6d58655107e0dac206888b036e2ef459090fd1b4e038a0dbc6a9002a1a0c15c80112492173466697a683171ff48e180dd082e1f2c0188b350fbe262c658836301a62cc40188b350dfe1f043798b03155e292c597414b81ba00c459a87fd02964dc204cc0dd00622cd43fe93710132052e3c6877d09f62cc204cc0dd0ffa470c0a58031166a1f7c4ca885f1312345420b835d26e23bb43e587c905960c2c0c5847f286610ec17885d9036e070c56e85db06a24fb45908cf7069a02646b282e708723d840bd418b93da192c32682cb06d61034445830b0c8e037420b87cb00622cd43ef898b19620d8c4ca885f131234545c787fd26e23bb40f381ed0bb2038c175825121fa02c4590931f0cfa062a1b5c7fd2386184406e84170f9600c459a87df131632c41b180d3132a217c4c48d1518be3a9477687c9005a22b46ab8b2f155e07b45258a951a5a173459084b726ba286a185c64b0c9a191c3fe91c301ba105c3e58031166a1f7c4c58cb106c6034c4ca885f1312345475289ed110e0f846ab81ed152a038c69690fd16410b2e325864d00622cd406e87df132a217c4c48b8f082e3a943fe93711dda1f2c4f686550d1a4fb423f94331aae2b7477a844711e5062e9f68adc813303743fe937101323bb206ec031166a062c56380dd166e0b2c59787051666105c1bf87990c1d0b2e35183f715e2062c56380dd166e41fc308837f13da173c72a8c9d17160b32120c7470d46335c114c72f26121eea105c6b125c90696424833d114503760188b3501ba2cc4379837f0b9e262460d83f715e2203459781a51f4e082c40b8b8b06a21d3c67f92d91cf1082e1bf8b2f034a19744068fa703162b1c2e789891836107c06e8b312dd2379c2ef88950bb2234c457899510be2e3c4c58cb107ee2bc43b488130ed601b43ac86a30e620aec73c8e5515ba0cdc6f98d5317620b241298325045211f41b281ed2125069606e8b310b9e262460d83f715e200c459a837f1032205437c843b17161da459983511e2a1d243518731242608c41fc811d9e264f1a06ec5cf1312345460d83f715e20dfc40681a5171604747d388150ed2037459786a11caa163c770836a81bb0dfc406811d1f4e2c840d28449089600c459a818b158e173c4c48c1b083e262c6588c2513da082c6d790c11abe46bc2ec85df0a76225406b80dd022d04761bf81a517160fdc5788351087600c459a811d152a04a49cc8eb5155e39e46d98854823b17441bf81a50892112c0c58ac70b9e262460d841f13262554654898b196227b40f68cb30bc2177c44a811d04170dfc0d28b8b07ee2bc45898611194104764238845023a104c8d041a586fe062c56385cf1312306c20f899510be0fdc5788cc91032205c64a8b210caa1da41058add05962a541208611034a509472a424193da090458942cb82520b2c73c8eb52862363a165c12906a241542fd84eb2862410c1da8eb502b60e940c08ec0848307b46c1847d08260bcc3d2420b86fe) (ReplayFast.packedGroup 6 0x4c2a2826900a613cc3f885730d0220ac41a87e10662392c14d84c11fb21664376834e828b0ae41598a43266600542b491cf146e0fd46ee410980b23384084814504273d8406183fe828b042402c8ce102021f5c1a583590e6e12442e3860d1aee4174975410980b2338408085c90b9a1824a1d96b080b300ac02c83f107e607547b081090202030c80c8cff042a11c42e686092d61042602c83f3227616941f88f610d6250e403893fd03aa00ac10a854304260a1c69495b30289016621d802b01420164018821f021244ec35882bb20a6168c14f8239138e082c9aa896500e6150429f8769299e14b401f92010fea3e9c74989db0f36207c7f189b511da0ab412382490dc64e0c6f986d2855b44ec2d1801f1e7e0984277963f06fe1824750429f8212414c4fd8739080244ec2d182bb0d62007c10f80590876302414f94cf0f26084c6948145a006179c0a282da853f004c1348cd3007d042602c802b053e3d8435783ef021211ac10a8737092e14bc9ea82b50d0d042614f8f6107c6040410f8059006210ec15695b31f4e0b3cad9803f00561fd440c89b511da23847b08335090202849d8880702110b3e0e782ef0c1a07ca084c1930362296406995b52b960e4c1d8863706c6008c1b282cf081a17a4089810915250ad6230845f00690a7e080821f00b210ec1ac926f053e1cb41fe82b5055a1004080926f0d5200c401580a1240256cc9e3803f0a8202a43fa94cb0b9a26d406983b111c24c8215ac359020249bc14f872d07fa0ab49e3854124890a7e02c829f2b66090a14fc29f020249bc1ac802b050e0ab415a801503b254948ff89ff27620f9439942b5861a39bc4fd8732855b0164121429f820249bc35480590056085423095952402090e0738012843f0164018820f032108569a7929680b300ac0178a4308de016418691df24da14acb4540598b4a44ec017802b050e34dc318853324de02a435485a522760c5c521802f00561a0c9b485ff053e0ad2015c02b1f4600c402c81918c72004a02cd5b30056039c0098191042a0162054c1010c1a510204ad2ab043d016601580e700260d4402c81911ec2090c80c8101012a4ec440591ff0aae173204ac02b055a17fc073801300b2064412183511ec213ccab787e10c1a014c3408101007e4f1c1748915020e02a402095a9012a359400a85cd0ed214942a2857285d3083c9008eb706150ab69de80e7002601640c8824324023bca121c02b06a2083c90093d30c12090c1cf84290eae0acc17482ad066506461a8802b14ee01660738013240200ac1a8801f03221a9c5e683a505763a1c02c8ebe874b07246354191832200ac0738013074a04b41df8da302690e960c880e70026083c123c37f1d3a59d4123437f8d6216220c8c0e704da097c0c883798026480451487d313790646073801304da4804015835103221a8c80c82bb09b90dae2d183511ec244ec09741978ae60052073c639006102ae9369078812b00c43fa82bf01cd0166055879a805725f4632802b0062025402c863506d62c5a066c9b51a2e18d4ae140ab88b2065a02cc09518ca0164018835117561aa42da837900f600fc34087f506fe4c9c0558769019a041c15f841c819b0d445d586a918ca01642da837900f61a0404a837f264e02ac3c7802b00a248041d783b50dc653ec3f0956e81570d4493b86e50156137c0c080cd07f2077c21581f480f71aa43c6807a86ff319401580311fa618d4555870f15fd0de663280590d5200c421d845b08ba5ab401f878f0dca132c1b8c09108390dae55586f716290256107802b18ca3ee202cc20f005631947dc80590c060bc41079201005631941b583711caa44ec3578e05025e3d342708379012a116c0c08e6286f300d4873868686e3480420a8e7904165aac0cb95b30f350dae3ab89fb048e0dac3ea8e790b5a0aec2c48ed12d56251c1d584e10bf20dc4109436b93f627fc1a88e5522760d76357872302f60ff202cc20f0b5e0d7410785af06a255bc5d587e100b10d7672a802b194244ec3578d74861710a44f59334805725f4ad9802b18ca047e31a803080b3083c2d78e5522761abc09795ff1e9900ae02c897d18ca0d4401f944524022c6458b876b00621fd440a89b912aa0efc0158dc9308e047c6a58a90805751149008b19162e1dac01887f5102a26ec42f89b912aa26dc4ba89b51a2e27941df8ec52b862c44c318665057e2a44083810f03da18ec1d78539087600aa182cec52b850bc611e94c683cf079c22684788597009c0148368844b171c28a85cc842b016418241b78fca1f8c1df860912b905ce0cf8af8827f10f46a4912b22690376888814a813300fc5aa40618fbe262460d80290f3a089c110822514c601847f08fd7189e0112030c9891836018443b8695169657dc6274061932a217c4c48c1b131632c42c9884f0b3e168446b865f0d9222340308afd08064af41b181ed03d6038a030c659189e205410a95f6806303740b98ac700622cbc04c8b370b9e262c65887cb036e0b2a018c03102e62b1c04c8b37038604fc5788bc301ba1f2c0b98ac701322cdc2e7898b1962495409f8af10e920184142c537279101861428b0300622cd406e8173158e02642e7898b1962264c4aa81c316720bac65489891a2a1f244f683e10866018438688db12962abc178836b152a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f642758b81098a128200ec02b00b23194900820f1062022c1ac848101461c7c38e8769066a00c401f87f500aa27ec4ff80c70e9e02a40c48791136a00d468b817707f6073c0d8801d0206132c781841c8207128426298632435028e19a87d9012e15c42b7878f014602a2045c83113f600ac045871f20e5022e02a89fb13fe031c3ed8e791062083c900805918ca00ac0458287020605ec1fc40c78fae0d72045c9ff0e9e27ec02a805901160ae401a8177024e0d6493783f9018e309a093c831041e4804632802b020639e43ed8335020a13ac3724105806200fc32c80310fea3d8c4da8ef7020a04262428b14820b00c43fa859310fe50243dc4103890200fc01880a1020602a419b93388207028437284cb083a112404840a99f4e3b14018803f0fea02840818f63136a22744768d170f7227347f6924f0bb628941ee408b80b231940188831007e1fd401580a113fe27ec10792010a86354439b851f093a125c3ed808b07f605a4a878ec51f4e188448789b31a39022e19a8c65006200fc3fa802b07e2022c0e787c303620074372810281170cd4018803f0fea022c37780a3020607cc00e81b0814717cc2fd860717b1015602c8c650056007c35882bb014627ec4ff8ed120a605dcab78831042a0152051c05918ca00c44028831007e196402c8c6500620aec4028831007e1fd44e3851f2276259410585b50b1e1ac410792011e2a26cc4878ef70c4205a47019355283e4b743cd80a30266180c65240a38c0e611c2fc84e518a10166015805901461da409380a90b1e169430881011da2380c0d48169021256cc4ff803f20d2271c3fa81050a3e450c4d94109802602a42d286390c2102a6051913b027204240c0934f007e4aa493786a9079a049c01580a101520d9a084c1391ec21abc1fa81090e6a124489981391ec20fd435781090e6a12441a5822482133d841a58139021217342e381a70a2904267b084af096e04244ff913b024e028c1218a4325fa2ed20a4c83b028b00bc31c81c28213028c38e81390696049c3b4802b014247340848177006218349a792a9007e3e9c3fa8815136a345c224837307321c1c7494139a276028c02c802b043e3d841a581390e3e1c741fd82e713f6051425984b700ea1d9c12281af170e1e043d387ab0b9209e43f291d12f5105162e685c7035e145209cc0590146087c7b08139028a1734259814900e9051602c80a3043e04e47b0834b1aee18340a282b318c601d20a2c6af0e6a12442e3413980b244ec09c81af0642202c121413980b2028c10f81390922173209cc0590146087c357913b0e6a05140188f6107d2202c0c841278146016401585a3227604e40d5812702f6087a093c5a30bfe171c03886af095e12dc248848f260656942fb85f31dfe2eec09385710d0d06ae09c85a32276028c02c81ab00ea3a440e58213043f0d64394926e842706ac03a84b32489072e0618f610d5e14a4b2f41ab8272168c89d85ff00b20acc2e38e91042605263eb83590922556209cc5a30bfe028c02c871b0e3e4f84715926f07f604244ff8ba10bfe168c2e38e91091e41742fb85f302921e0ca6b410980de2042051c059005633840808109056604e41ac80a30bfe04dc3ae80750b8e12bc25b848f260603dc696413796ea171a051c10902720fd41f4835906961f5c02c8ce1028a0ae415981010056072c3978b750d8a14a424b852f014601d401a85c70c12183409b880b002609a410f868103be06ac2e6421f8062004c3f880530056028441588350fc20cc472582a51eb213047ec8599071616ca0e5c10902720fd41ac87d700b233840a282b9020200ac0e580350472123c123902713fe1a042e6821f035604dc0ef424782720d6411c848f02120ae40e5803507ea0d2c3eb805919c205141598101005617342e386090c1a13d409b8d770092077c03886810bd601dc1af87668473042402c8ce1028a090c09c835902121c9435f82b3094212cc03a84af0572072c01a83f506961f5c02c8ce1028a040401587fd2402409cab78681043e04dc02981df035617243f0836f26f60de210fc60d2789072e0e5813906b201646708101043e123c2e6421f82121c9409c835900b233840a284a1095e12cc07380132402409c340950c83970424392813906b20d2c3eb805919c2051415c82b3020200ac0e587fd2402409cab7874f13fe1d541988681014603dc10f84a10ae612bc2c6421f89b6123c27480530b8e5d643f0829b06f1072e084805919c20514121413980b2338408482b302023d8480c8cff03960fe409c83750b8e0e7c963852d00b2338480c86a900563d840548109056604e41cf936909e604042e495a923fe33fc2e392c70a8a072c39681450572409c34081f50ae6077c01a413980b233847b080a903960fe4084802b20321aa4bac872d0d26040467f814500620ae405085ff0c12014c09c9201041e409cab789eb133a00fc6ce87e10fea0a6c7b19273268226d44dc833710fe25542cc8cac827301646708f610396040409c821f01a104e62ff805919c204240a2803100563d8405482b3020e04e40ed882f007e00ac0508dd91331087e0f88e268397016467090190d5200ac0808f6101860424159817b00ea3a4467f83ed0396267415c8181002a5d6439687230d26051401880a1015211c440585cd0c12) (ReplayFast.packedGroup 6 0x2c9c00e819f0142110c4069017120e240c4768c1b19f2136435482490ed21b9a02cc01900864804593801d033e3de44f483c51b2620c401f80591622033cc378f9d152602846de80d50cc2198c35481bd012e022c32282568117028401f801d033e241c48188ed183633e40c48cbb04921da426f808a84af07b412b8bc11b0903560f68d1d136a26e44dd88ed12aa217c6d486910a72095c6c285791781033e00c805914d61aa4431841d0062108ca1e80d526d501660218d93106200fc900801910864ffc53580590caa3ea4354868925e64daa02cc053164e00740cf8cad129e306c5048d3b01421da48d14043803200740cf80130c8e01640678b1104d2210c021840915262c9c656895112b2317c42f97ab1f9e2c8c42b8aac8293051400940cf8086004c06781491b25033e02180cf005e03c414fc5a30d52512c5d540f18026191c53840cf802620ec0674059b0de3504009864700322c445fd80430291006602c80f12386007400c82898d4215ea00cc059240203c401890eb0ba2016400c80f11d8a00c44ad801d033e0a2414f8a9110ba02841dd8ccf106200fc7ce868515550a7e078811e852301ec04c42898ba2016400c80f10062184c61181e98c6a5cda0c7ccdb013105763eb8550803306ecc3780f1006220c401f80590ba200740f48fd71906041c4ad9201001e067c53089b912aa0a6c0f089b511da02442658ec50142081c34984690d020064916815d0fb5006600e819f003209246cf415d878e00749b5921b1846218c37587b7051205740ef8291031e10bc1c3429b8d2218d4b44428981ea05540c781de83d30d245d580590ba203c42da8f870faa0d24c3783c7003a419c50e80f501d627fc24e92e9308a10b46bc40f181e261bc0f487a326850a1e007803f003a067c009883b0c8e4cac8288b1483d30164017804301e2003c01f801d033e256c2e88a611366317c0f480131076191c7cf932b17d507a64ad802f007e00740cf8a61136a345c02c80f130de010c76c81e90b1e30dc2eb84cb1e7e25720f4c6a90fb64dac29981e910c603520f4c5d1195e38fa078c059005e010c078803f12b600740cf828103d22982140cb91268507a64d988f7136a345c47689350ba20164017803f0c36256c00e819f014262443238c770b2242443d786450c92004c10381130afa1a4c2bd8a9681e300fc4ad85d1003a067c3ee83c5078e0eec0508fd714c20cfc09289b513760e3463f8111022a23b468b885f0b2240346ed8a8724b2081c3228341243a122c202891080b301642d2801d10861aa4ac587db26d614cc2d2916101e1016600e88430ba2067c01882810142010c14388570a1207a400989e71b620d6c4a989591a2e217c4eb8058850f0a04050801d108617440cf8243037620c401f811b136a23b468b893b06e60a1c3838398850f00c414080a1003a067c08d89b51a2e33c442193ff1e590a0635488430ba20d2418f868884f30b1c14442479b920412122c349143a35cc48a42399272004a112c24910c6500a10acc81042702044d940d5803a0352107c01d2911059e6ac8166825704ac8b6420db076004a0e7c02f0386166400e819f240220d4009846501025a6a0e5c1cb15662c1c38787451675072e0e58a7d1559072e0e5802f0386166400e819f0ff218e4009920110622ad45668fc9205226f20e5c79d1de5069e01781c3034e40ec0d5c8310321069e01791c302ef20c47464025803a067c20183390ff200920b2cef3020b48040098139003a067c2ff8e7318ba03641dd81048273003483f4105820a0282099c01d033e028419f9083203a422c7cb412b8ed65812082c01d033e0e24082813b01b104161c4936882070e24549801d033e10241348d8520562982073c389005e007407386a30bce1444362984513ee15a43b640e7871204140818aad005e274c07397a510624f2a073c01d033e10f401781c30ff20cfc54981ed01ce004c4188809037610045628479027e241c30f887e820b04149559368824f316c2ff85a30b924914a3d9368820709ec1c4801d033e040c0828b271fde0adc200927a820b00742d185ff020a1a8c2f384f126a6172c365820d14424a7406241058bfe168c0818d8718ba0a0474883cb2ef207c2081c01d1a5220d43be812b048220ac2d185ff0cfa0c34b5885c6814718246b3406d866e231a02cca8719e22ab202ac6a9057200441199748806b2b0c2438a0f016a360c071802b9112046200ec01d00b225f200ec055006a39e42e8801d041e480402c8c65006200ac050880b2ade100421593c7106214dc01f87f50892028c40c88170ed201b435487db07d24e02051c9bb10be26d447688e1089218ec31a89e51586121c19b82c917ca0d8c0f384071126424a01ac01d041e480402c8c65006200ac0508035101655bc2008831007e1fd42248d1d1d2626ec42f80a308ee0c8c82740a384f600c420e80a11d8a00fc3fa8d1d136a345c47685db022604543ee838d1376217c470863515860cdc6ef81651be6028c0fe80a984a224ba01ac05918ca19547d38e75106200d441640a38d9e00c401f80a90fea1a6c4d98f62803b0074ab7408b8dce13da01ac7930569007602a89fb13fe031c3a7805901160d64093808b06b2120419a805918ca20c4015874f13f6083c900871d0e3e028c6a8801d020a)) (q (ReplayFast.packedGroup 6 0xc4017916901dd04ae5888a910806042208fc61b003a067c08280a30fba4c9c31a91c3083a2a4420181090521041600c80a315860414087c02f0c6a070a082c01927862b140518ac3003a067c01f87f70886320406c91b9136a132c68b8feb020e010c067c3bf1711028e02c801901464f4c06781051b122b32082c0a3077e016400c801d033e1f740828ddb2f7a2c9c0848099005e47ac72541098fee110c816410581464aac05183bf020a02b43f24105819e028c9e9803f0df600740cf87f7151e2c04b019876819f028c04a8019019e2b2a04ad3d32556014c04a40cf81464f4c02c87dd2556014c04a80cf01321d1405681b6812b0efc02c801903060252067c01d033e1fdc5928a992bee61da051c0a31ff203bc056c02f0356070a051c019014601645668aa3015a42f2051c0cf12b6006402880ad00b200740cf83390806042401781c3039604143fc8599014627445598a87156a2ac40f6816d0d2a220443f8db90c76255448384d70a721e82084c059003a067c01f8c8120562fc2082c0cf003201440568059003a067c01781c303961fe42cc80a3021204145a28fc91679042654c8fc9152d041600e819f08063f3c482808106f1033e02880ad00b2006400e819f0fba2c945628a93155a2c9c095840301323f3c0e589070146238450a8b22815b02b407740c180320362056c02f038602b40d58bfa815b2e64017801d0d521a2c3c68bab06a61b942a98d2280b301640568835018102b600e819f0032036401f92010026191c00e819f0fe600640568ac30102110c48289b30c72208c8a88c81199200c432a82690b56407c3038276815b016400c80ad012a066c94140ada55600fc00e9201002613f40874059803a067c90080130fe600640678059007e04149558109014246ac08785ff0a0a02b4803410f803200740cf82690762084c5304109807e006400e80132c12067c3f993bd27a617fc134810913aa2b2c5448ac1158a296c2218d1b09a226cc31c87d10b3a3d5462f88f7021e193453a83db0c96287a084c01d042a067a082c05901df00641074059819e48040098019003a067c01781c322fe20d473985ff0c1a03bc94180a11b620164073859909a2073c60140ef8032072a067d2010c85033601781c280b32a6449b8b248087003408f40198032016400692e1019a006402c800d008603bc06741038fce3a3430940efb06a470a067c00d006200740cf803f0cb21fe431a8a911632110c0f686db0535033600c8059001a470c9008547003a30e202cc0cd0c1233ac00c80cd00864ffc0778059008603349ff80ef003200740cf9201037620c401f8fd70fee033ca65405980260514134801d033e1fcc02c40f59ece2362066c0cd01df168c7b38e9118ba5de404740cd803a067c06681bb106200fc3fb92010086006407783c501ea0d248b88f61020637a44dc89551202006406680ef008648040dd883101ea00740cf803f0fee0f148b883491ec2040c6f489b51a2e041437d86f1160904161e29171037620c401f92011ac61c8417b41038caa3ea4834956503e249aa07ac01d033e00fc3fb801901423f5c1cc94cb136a23b449d86fb142d03be00e819f019a06ec418803f0fee4804021801901de028402c83990cd61c543f640ef8692307c1dd97e3048a1fa42e08135041253da066c14901ea03346c980ee81eb40ec066c0130086052441d80cd18ba052401f8013008603d40818105014103d600e819f0026052401f801904d2010c02980ef14e603d44da88ed020a02846d8838f142d041600e819f0026052401f801904d220ec021805301de29cc06692b32132475c31c873900625044047926b098e537c26140f5803a32040cf40ef802609a400c801d033e1fcc02180590dae090a02cc03f003a3f5c02c40cf9b8204ca066c03f003a067c3f98019078a0eec0828fd704d2016678d81328087210c02198350d69010e021986f1a0202948e180430d4600640778c751a0261bc90080cf008661bc68080a5023d010e00e819f007e1fdc00c80432442618c0188659019a3dc44da8d1701ea48044718d0f00623b1402c40f5807e006491080310cb2618c1e380130fd2191c303860d0609033600c92210062618c6878da31d8a4b8402cc03f0cb200740cf87f7019a37a2021c3c70032007402c80430dae04240b380f52fc608144ff87d5139647ecbfb91ac8213368c8e14043878e00640218ed70276190a021c0192402010a02cc3c70032374c123883b0087003c0b3800d006218d408440198032016402140f580de03d471940598ed21aa4662801d1da62f4437384ed26d6396c0be83828087010c00e828900b1033e0c48b18811718dc51540598032010c02c80432402022c0078019215e014c00e819f019e0f146c9827f1c5a20c40508fd7007e0cfc3fb82251b85033e021920100322c649c7811e8117006404580cf30de611c9c780310c6a062657f87151555033e00c8043240242bc029801d033e1aa406783c504fe38b403b88630fb602847eb803f28060cd43fb8d60819f022c00c938f0062010c90090af03d1022e00c804300b304b414f4019808600743ee818f0032022c1dd834900b20c7c14080310d52406420e40598032010c02c9201155a61bc53f408b8032010c9008b2700b22ab40458a9330de1c54580408ba402) (q (ReplayFast.packedGroup 6 0x92410e802507920a7201ac035001e028402c803f003a067c201843d004a09ec0068019235601ec5918b3d293a27c467e811b024a371454b89b5136626ec08a81131a2e23dc42f83d904a207fcc318b050df624ba01ac00f014200740cf843d006a010c50480511369010e006880d004a006400e8fa700860294c31951e80a3003c050803f003200748d588ed249e09244708035033e100c21e8025001a01ec5048ff71376014442f809a806b003c050803f003a067c201843d004a09ec0068019235601ec3ee895b023604944da89b313760e3408a81131b8a238447b885f049209441ec847703fe0c6402880a3008600c42cc8d170069028e08d89bb10be100c12889b51a2e04940898115087a04ac2c8803480a300740cf83c915020a7201fc00f014200640068ac5278600740cf843d004a46ac03d80511592028c01f8a5b076237144da92ab30c6092468b8ac3240640349988aca814700640068ac5004a007400791ab014501ee00e819f0fba1fe43fb807a80a300640068ac5001e028400e819f087a00948d587dd00a20264051c02f0386268431a92ab158501460078019001a016456680250762618c0564025804a03ba021c059003a02fa01ac5bb125d009601781c3032200340078297004a016400c800d003a067c007802f17fa2b2cb0f8ab322d61d14bfa4025805e070c0c8800f014200740cf802f00b200640068bfd106260ec40484011fde3e04558400d803200740cf800d00860362006c02500a200d4367800d053203c2021c02500a200d43678139041900960518051006a1b3c006803100b200640218acd141a0092021c051006a1b3c0068031008618d4c4e40a380a200d43678642806b01443f5803501de00bc0e181ab2ee100d600e80190086014403b80350026611c02c946b053260ac05180ad8e0e2b02051c01d033e006400780a12356010c0288077007e3f5c01a8013308e0164a3580a3053260ac8438b9a81471fdc56189e515fe208c5488403121607b406a915317ca255471d80958166388201ac00f014200fc00e819f0fee3f5c02885d1003246ac32396091586279404082c311d624144d981c50069014602185d1001e028402c80510d9e039c04a812d1076049a04ac01d033e003c05080510086174436780e70181014602885a30bfe003c00c87e3012a00c431c8013113e332a04ac04300b200bca24405180b2006404a8acb00a204b40098145294d014600c8ac900b22b3400780a1003a067c7268aa30146004c028921d0802539c7484051801e028400e819f0fba241c48188ed18360142051c00f014200740cf843d00321fccb0480e4812b010c00c801d001e46ac0cf8403012a028c05681651562373400780a1003a067c3ee88dd11c2306c5c789a91afa5eac11c8098815b003c050801d033e10f42d185ff003246ac3ee812d00261fcc0409037028a0262051c00f0142016400e80a3033d0256021800f0142016400e819f04f6059404a80a39bb63a440f680d310b1025600780a1003a067c21e87dd22d6241c482890311da020460d801300a335f449c80988087010c01781c30c0618e46c380128087006400e819f01b2010c02c94a68087003c00e8019033e0364c238051001a010c06f81e3305501460078019003a067c050803f0fee3f5c8d586a91389010e02c801d003251ac007803f033e1fdc7eb91ab001a00c432c92251376217c49988230ed61a542c991f0801f01442db800f008501ee018802f0131003e007801900a216dc17885af00f600c4354894911be13acb1b8131189501ee31a8051801e01ec04a8051162e08f4178818880a3003c028827900a2025403d8019003a067c56587450806368c54c81ed019e573c65b962480a301ec007801d007e028cafb8da300322b2c02c801d033e52dc483890511c20204009812d00a205942b096248147003c2d185ff0d522eac84e84eb081e0ea42fb409580f6016400c801d168a2c6404a80a32bf600fa051c00f00b200bc16382a31cea3c64009407b815a028c03d80cf801e00bc0e1812d032101ee056802f246a003c367807b09f200642d780a3015a033c1df8102819f0efc094860716da415448487e6815b028c1df800f00321b3c00e819f007e3174561800d0062454c8408a908147006400e819f01b2069c007407b801e01ec2ff93bd0032028c36780ad003a004c02c8145298502b602c800f0bfe00649de908100a215840b240a3801e04b40778177001d01ee367800f0032007457f8603277a54dc0bb801900b2007400980fd1b6d003e02c801d033e028c082833900f6003476280ad001e033c5888fbd023e4c9c57f411f962e00740cf800d00621fe43ee84d11b72470c70e8a0730760262056c0a3003a067c03d800d00620414056803f0c6a04aa056c0a300f6003405692352505033e051807b008502b600680310c6a0034018805921d63d7458b407b820a028c00e819f0fba047c03d80cf0c2604ac04c80ad0fc5033e00e80cf015a327a067c0a300f62c444ad811f15fe016458c8105003a067c01f8005050e18943838b1480f7028c08f80590032191c0098133078201ec01f80ef04ce4ef46cb862512f2054406783b309961b7c2b784ef0876280c9798371006101ee323807b002504ce08f80a30c264ef43238013003a336c077411f823e) (ReplayFast.packedGroup 6 0x2d4c01f878d0efa2d2437c8a3880870d64137403f801a00d401887f116a6010c0288b41007e1abc39784970de63d645a4403f801a00d401887f100a22d040218b5326e2028c01a9371029e010c044809b06b202b401887f1252219f4595865500a22d0401f87c90e5a15a44fb85350d0639fc99f8461017e02544c48d15240e132c0608b49014255cc5738da7153e1bdc55c804f0a2d03060188ee1240d025601a8094817f20ac9b840ada5220ffc399846126f9026e006803500621fc45a980511682053c01f80430136029639882310e5d028e2d4803c814300341d783b504e60a4c3df883e8113003401a80310fe201445a08b530112026e354803c811300d49b8882f001a00d4021872f029e1cc415c937108c20054292852f10a600c43f893ed15ce2d4c2b3854d07de10ec01f82310a3e01445a08a010f961f243e38089165602544c58989171e0e441c98bb30492041c08a8a9f095203a45a480d104aa21e4129827d020212342528e38812b003401887f110d502263e58e790bf6041c7054051806a00fc02186a30e5e053c028849106b233fc03dc1012385014602186a30d89010e01a937100621fc40218d210e8e014451c4077a81a3ff2028c00d16a61c443898b0d1572143c03b40438086014203bc00d21090196006960e80a3003401a80310fe242d45a94043801a00d401887f116822d4c021805100790166006925f16a50146006803500621fc45a986a919a2497a021c00d006a00c43f88b5326e22b9c02186a900a22ae46938a31117e132c6218249006a00c43f893710f962e3c68a8391240e10ec59594551da90146006803500621fc45a0870d16a5010e01a80310fe22d04006803500621fc401e8b52807f00d401887f1029e2f7400f82bb0d62150c2b3820b007e3ff4690403f801a00d401887f116a62d04119803d8de62d2201ac02f055200f40c2803506b2061c15d86b1007e1cdc5d1820b173e14c4b55846e807f003401782a9007a0614954803f0fde386a01fc03d005e0aa401a818706b206140bf803f02c2271c3148042807f00f401782a9030a4aa485a803e80871ac4b878f2100ea00544bb8f88807f003404c87ef16a500d6006802f006a0aa401e817f2cc62e8470d4035801a00bc154803d006a05fc3f78b532cc62e8485a403d807e00bc1548359007a414c61b8bb6807b010c01782a900b200bc154804300a21fbc04c803d0416019403b403d805e0aa402180510a5a0d645da8719007a359400a81dd03b60a3a01ec719176a30dc01787ef15a6026420083590c361f2c01e807b00ea06bc068810703b6005415c83ff0876354c4758cb106c2087411590bb050501ee01787ef01320acc17387310d4601de1158b4280a300bc02182a900a2016693684250a56022451b4051808600bc154835900a2359402c8c3700ee03440d78e2718120f9422d814080ef00bc154804300b235940208719002901665ee8e030a625aaa028c00d15a22d4c2008043005e0aa41ac8d5515ce016403b9741005e0aa470186b10576534c64b805080ef00345a9802f05520d6461b80d1020e383202cc00d0a5a2d4c0d781b91c4e01d4604808907ca0b7c39886a90d466054a918b491c8a490a021c02f05520d64021852b0a621c9c395871d07fe0ff49aa843b062a1004936801508b60146316800d005e1f2c61b805916a62b440288ae680b31f2c3f7803d01322b4c028c7df13123a945c78b9c808718bc01782a90a9e28da01fc5330b6218c201ac18502fe16c429986af02c254acad280750a460052012c2b908b243c200ec60b1acd0066006863916a5004e3ef8098801f386c006c025001a1f7401a80990086003c09e80510026191c9558b10801f010c02c8019001a00740cf800f0fba00d404c802f17fa070c01f8403014210f403d8a932a3e360c0f68905121604fc0408955002620c45fd861d1959010e00780a1007e00740cf84030086238416588ed00321f7401a8099005e070c21e91ab12b638442cc8fa500ee025454c82530b75025603b801d033e003c050843d008623b47d287dd006a026401781c30b32006401291ab00f6025443f86d925561e2a04ac95b127d01de3ee8035013201dc01240438fba00d404c802500ee1f7401a8099003a00fc0cf802f0386016400c800d001e2ff431c8013014210f4483914f3076010c54b86f11265010e3ee8035013200bc0e186390086004a028c00d1526010e0128831178d00d600780a1007e00740cf8403087a009400680192356016403d803511f2241c4da83d922a2532c6648e21054e2a4c3b48ed307921aa476b85530e6d00d601f800f014200740cf8403087a003403d80350086196433080511526360c5f2809480a30034012804304d2004c4068fa70cc6198432c8035001e028400e819f087a23b401f80192356100c4708363016a407409e92270dba424c5888fb111264104b614043801a00d400780a1007e006400e91ab11da493c124819f0806238473d821d087a009403d8a091fee26ec1e4885f220a11da01ac03f006a003c050801d033e100c4708e7b044210f4476801923560d8c05a924f0596009413d800d12b6042408d89b31376217c5078043014616dc463859b0d2e3f9a021c00f014200fc00e819f087a100c08d89bb10be11dc18c88e11cf623b400c91ab249e)))) (q (q (ReplayFast.packedGroup 6 0xe66354878f07310e9e1d3872e87531cbc69c83a7854201d21d2c29b06ba0d7c1ba40e982fe414c0d8829f01d20a8c01843a382f20b521ccc2ad0e5d0e3e15082da871b05fc018438b8b321fd44d78943212e498c7e38d8a870f1bf437c8104803b0724027801c87074f1c1fc43798d422da4a7686c486eb061c16a43738caa0b520e1c0f3038658c21b8c80b06fa17321b7c381070a08ec08f43679bae57f482b428d87ce1efc1469140827f07b48a7813f12161874a154365820a20340788151049e370c078435f8d4e315a1aec6a5096e1b121adc5a320950d5e06a8103018243fc0b5c63702d50d4e20084171016039a1a7c29b1ca90d360c3803086670a746d941898caa0622198c41f192a1782195c2b505520052194d087142a026c8b9810480c303c422783d500c23dc2190c6ab05e204bc0c4431f83ae063218bc2db2ad600c218ac0a3264203c2188c60b19450c363569554800703c432c810301463edc0018a0f109e1032185ce8b156a1c5c584426b88c61e5c163826a85e31ab4355834907725b449f1815c814f2cac073824b163901e6354878d0e6216a40178349019a327c06f87db049a12741788463014e0b9c03c919a85e316a429296ee842b08541858ac1019a1aa43c6947105e21b94562898909963352182c63706090c2e051802f0e222b3210ac02f04290c1631d887c85ef4bb400a42f18fbe028a0aec6a102b90bbe13294a285db4b0c1888d6c85d30ab416d40898f9a022211bc3b7046d000e19d800280fb42dc03e40a5841602920a5cf8b02950a261d1828884ff1a9413f401b8c36006a173c61b0a69063630d818c85bf186c34040318c6200c216dc62b00610b563168030859f56440184187830e00c2165c9cf006105e60bc803082ff05fc0184185830a00c215fc62300610ade2938030856b19dc01842ad8a6200c2154c67300610a8e2998030854314ac018429f986e00c214ec5ab00610a6e2d2803085331ff401a8b84852f1aac00f84eb243502263e7808883df1fd40f741378b4e04da0d0c4490815000e00181a0816f115405b42958f9e0f7a0d5d72503550a46286904c80fb01fc03e428f918a02fa145d19f01090a261d38518849b0b1c126417581e605d2143c88313350a0e3fa866c85031fd415f427fa6d6158a13ec5d10655086e1ab821a84f3168c5bc42778d4615ea139c029116109be1a893de84d31e1481942638d42331a12bc3b7213109461db8f24848f0f0c17642459866040a05ec753017908ae115809884871a9c4b0423f8d5a51f211ec67b01e1011601780448473391c05f4233a16a039a118cf8d013108965af80be842b2d840514205809e0812107c62f006108363198030840b099c1aa8d310542276c75c41e98fee20620f1d1ab02e6028c07887f714c2100c6768dc5136626ec47b885f02820f64507847701720b040ff8c1683b72d3c27380e6839f07b434889c108fd01862019584801b003403041cb801a21820e1c00d11cd06de006886a835700342b541a7801a353a0cfc00d145d066e0068bae811b00340464191801a569a0c7c00d047d0626006861880af003402b4183801a0ca20bec00d05150116006804482ef0034655416d801a0f3a0b3c00d2e050596006979682c30034bea4151801a59b20a7c00d2d1905260068b5c82830034879413b801a548a09cc00d24f104ce00695c0826300346ea412d801a542a04ec00d013904ae0068e94824f003469a411f801a0f4208bc00d07a504160068ab6820700344fe40fd801a20f2078c00d15c903be0068b4c81d7003441c40e7801a2d4a06fc00d107d03560068b0a819f003430b40c1801a2ca205fc00d1635028e0068ace8137003454e4085801a2d1a03dc00d167d01ae0068b5a80ab1aa424d4051801a577a021c41f12861762017c07b2f3a00bc04d8050807f1bcc33f402f8efa00bc051803f177a015201fc77d00d616a401f86a9015900fe006806b014600443be820b0b521aa4bce802f1142349c372808509be48644fb935f06b2010c41790310a5a14fc01f925d03a20a54149868908da18540758eea815b154c37240a380d616a43be86a90e6200bc05186bb00e64d7c45f40a38d52349a050c70b161901ae017874d00d602841198c0d0d762e1a04ac11709aa1b2444b406b805e070c31c806a80ab1aa402a406b80d61df45de80512f3a01ec0178b41012a1bcc02a8b48812b003403584990f6a1df45d0809500a21d2cbce807b0faa1f5c35886af0d521c8c063817b07fe49b40d7939b302a497c0688e452ece575a035c05117425e7401a802f038601ac3eb86b10d5e1aa439180c702f60ffc21d845d243218e42a687df14022cac5738b491e5e174a035c06b01430144bce807b013700bc0e186391c8101ae028979d0efa00bc0e186e5099601ac90c882f0caa311478093cc80d71df4017823317ba1b94265805117425e740e18f4b06b205ec8e193cb020247fc068810700d50146006979d00a1015602a885b002902569f6834d04c619f2044c6970d32244203dc0952766022415c877d0e8e082c351872f005e026c23080150a5e01ec937409b8d3a1df43a386a30e5e00bc4fb856928010256351877d0e8e1cbc044802f0d8e4c4434e4051805e0142044c747177101467d08b52807f0b543df4035801a00d401893710fe2) (ReplayFast.packedGroup 6 0x33c0ac815b054a0364a7a817324962afa076c17700761d244058401278e10ac18080ed01aa026403d831301a617348088c1307d50c4e01d80d5032e0bde1a88bab07d5065e18a80f106862372076c30105be1f7c4c48d15032e2c3c59680dd241216645a5877b1942304c10583052c36404407685cc832f1f7c4c48c1b06021fd4627934508761da4670830506b2065c2e485cd019e40442a296b118260ae41f684f301a215cc17b419799c203b40cb43058d5e14a43974197819e012482e8d772326171c0ef90110a8a5ac460982b909e6065a180c2a100620bee1dd818525510abe1308f2884572b243858ac084332b143338a5a840b0ef41024209973202120f7c7f51e2a04020d7c1af0352075e2e69011006106c6405842b278e41742e291931aca32f4292801508b6077a092cc291e29042e1888cb52791042680892c70e6901e614d905905b501be64c941880ab1fd402a85c91a2604043338f1480ab417402a81af08524afc1cf4055a762414c037839e807700ec7b482fb00aa0f8c104803b1ed201e402a946507c603e421684270802042c1a483b90fbe26244ca8c1b1a2a217c0dd80fd021206c421d80dd075e041c81f81248363313c23c8b0f165a0784904903f1696041c7f092ae824b2cb46408aee821700ec7b4805500f2519417d842d084e3f5c0dd80fd02121f7c4c48c1b189e07fa084c75505360a8416d80310602075c954821880ab00ec084805528ae0bec08581a7279e01aa085c03b03620156092803b1ed201548ce84f90a6e109c20080790fbe262c4c48993060a243c60d8d1512aa07bc0dd810b01fa2bf4596879d087e3a0c2cc80dd03da3a5c1578690824b00ec7b480550972109c14d81250b990156084803b04560c4c2d18349085e109c89e8f6103e21f6c097805501a10c4e084822b07be0d2401d8f69085a109c2d187db0ebe0a843588f6105b604bc15a832b07d24d8cabc422b80763da429b8427080201e4067831303ee08ac3ef89891a2a306c4c5890f060a07bc18d810b8fea4d14221810b0ab23c0c577431b95fa2c3c596843f0cae481c81f90ff099e0a1a182c989132a306c42f8d8303dd08ae14d81250b9107be5498a8d27ce2a82085c44d0896110c2f08aef124e277c08581ee83232d448e98b26821300ec7b482fb084e100403c8109019a515c115919d063639dc0a587df03da26244c989951a2a32a44aa885f139a11fc0c88adb0b3219a474b830486370c6c3ef899510be11e43828de4863748fc54d422b807604240d8d45705f605da0c8c43d0361052eade8af6821300ec7b4842700f206ec07e8109233a2f140a582a0821300ec21382fb00f204240c881ff84562d0a0c8cfd70f61052e7eb87df1312306c5c78c4f015504260dd80fd00763da43aa842705f610bc14d82a1062e0efc16d80310b9a17240eb8545019e4c6c19593eb032102ae5508ae915fa35c4596403b821203e40a580ab007610d41be9457034d06c65468cf115dd042640593b1100e1d2407d810906920e120cdc2e70e6d04269d880fb10161d2440380ab02121734257936b175601aa0c6d3bf1a0504263ec81b10201025e40483e71015015618f818d0bf6025c02a40dd8cae196459640ab900e202c3a4817680f302ac1a481bb01ba10042138f6905f6200c0b9819b233a12e406083e302120334a2b8f61033e01e41f7810103ee07fc042809b03da03bc2cc8103020a3f3c18d89070d22345c2ba85d70996550a1f7c1f10b9904267b483e301364674060842702e61004084809887c703e41f1419b83360826a2b8176833705cc04c84430fee0d240cd80c1033e33244da89bb1a2e217c6c2809b11220ee41f7858f0202176c10496d687df035403d934307d71bd4042419b81320d242d194631ec207c42e6809b202236140cd970681bb02ac1be80dd0692515c9d880fb070b0e041db81a686fb06ec1abd00501f90b5e53285cc83ff0edc09a41b1870a0e04116811e824b0a8418b40ab824a03740d880aa815b16a43c680ac83e71bec04241b182ee03d60b181a6818f3d840f88384815704940dd80fd019a037407880ab02e605dc06385a30bfa03d2063c09b018216640cf885c8157109c1a58ce505ae4ec43ab8755015607cc07d811f036254741168101018e05ec40885cd26a612bc0674125a8ae1d2404c815106fa03e40788ce52dde202c696818f02e60f8c20080c1033e1fdc8f18125136a26cc4dd811311da345c47b885f072227cc1ec847908ee07fc0f582c106ae305a1bed45702a202643a4809b01e233f406085a319ca5bbc405818f02e610043fb8d85120a240c47b8c1b07b630c40b482a100610bee3a7814b08ae109c7b4837d05f60c4a06ecf8b0296037436080fb0eca5bbc40584bf14c90fa695493a087cf1d8407e43e5819e17221f1c4b914a50f7e07e81ba826b168c080882704be04d20e3c1c7262d0f76136813481c702d407143d3932a217c50787ac87a301d42e481af10150f3e2fe8bec879b12bc5ed42e181f64bfc71184bf096e01d4047826105c10f2e75485f287931a4c0938730878f4dac653808e878b1f5c35886af24cd0f061508734877f00c416d81d71cbd0eee0bf83b319ce061a1d9c2a30d5e1cba1d8c6ad1c6d0eae15c87950e6108be117826106fd0db63b8836c808f011c783836d1029)) (q (ReplayFast.packedGroup 6 0xd545d540918c1600ec0518173080600c416a85c9055a1a0c73f80d303a22dcc18a40099852000c02a8009012219643fa8819102a3dc464095670ed2033c27294270dc90246001800900aa024433c87f7009a037657980cf8de62bd2048c0910006002402a8c290656195485384af0bfa172440c8f7108763d3417280cf227a17c4a2381c28123000c00485fd0b92015401d82d5297e306482e40098076015400184f90fbe262c4c48cb11836345406e87f50432313c9a28c072ace0bfc40987f5121e32041418aef240e16647e391af001202441c540dd80761f7c4c989551312345460d898b11ee32c402a80030b6e1ff40458a5b180e03743e487cb0cf21fdc3a48aef15e6202c2ed82eb24aa1004083808d1d4a0d8c0f081ed2262034cb948a8c81bb00ec3ef898b00aa262460d88f70116000c40c8f712ace033c37995f6819f2eac079809785460f32045d5e90fee19549e195e905aa110cb90405583fe01542d1906902020a6c2c787d507aa000c27c803b0fea0004051807b018255bc78a82bb01fa26cc3a480cf121e271c29080f10a3e5aac31081691c05000614d87f5020207dc2c780330fbe262c4c4890f1836345464389431032205484b8f031f6617842ef80090002197c48e80bb09561b54494405580aa02640458003233a4f1c2fe90a70b92025c25791ff061a5072045c03b00aa2d0c00989891a2a262c658800f0f3a2814569800309f22cb40118599240e03740848ca11696199426a808b0f96495408580f71541042e4c9895503da18dc31d818b0d21022e34a803b0026264c4aa898b1312003c3ce8a0515a613e48d78877067a022c32f8aa1125a07b431b92a28213037459685992c3603de305810a80ab000c02a919d01634f1c1ab956e80ab015403d803b0146040c00180c1033e55bc01180fd0fea0b7c2cc8749016226d44d989bb1a2e46cc42f80cf01e23284042869501160d4c04d86691b063c0c22581a4819f1d2467e8fb701361a4c093860b122e082c1cf40b1aade03f43a480230fea00ec40c8f15087605441a8880b1e164f1c21588a501620e7a02acc2900a901be354829080ab008c001806f0bfa00ec045805480df008c01d800305be1f7c4c48c1b00de55bc07e808b00aa1d2440593c7085602c625c858503ea06c42e6400980121224428406f80761f7c4c48c1b189e1fd49a282ff102634544c5806f048a59ac63d85991e06071c8d78c87010e25bcab780fd0f3a1de4048c6950349022e30583110b924f1c07b809680f305fc1fc4023aade03f43a4880b06024f1a001c03b00060a6c011807915a60264a058afd1686056400740798b460a6c2c787f500f2035406081730886036468d8279010901e614d87f5020200cc3ef808b1312306c68a9345189e3c0c3b49603099613446c795f68047000c2d190690202163c3ea80230132003c5878b2d0fbe262468a82bb0e92350ca4740238046000c2d180c10076028c06a810103ee41a414d858f00f202444da8d171a860822048c1ef053501e608187f502a203c46648c8301220cdc08989b513761334470885f0bd20b2431b8a0f0819008e001829b0fea41a409281008007000c011400d8ff20032001c003019e01e4084807b01aa16dc01d85d1005605cc051915301b2026c8b983ea805719640b984430146100c3fa8f7101e2065c8a989b5137633b4476863b10be02c4071908d00550426001807902122bac086cc29002d042600180790fbe262460d80170e162bca076d13d11661f6a045c6590fea30a47b840798006033c01d85b70ffa01e432a80ed0116026c08180a300f605cc0f6840322a2241c48588e112aa353473d82270119022e067800301da00ec3ef899510be022caea8aea811700ec06780030fbe265442f899312aa262460d80790caa0ad40768c8101162a32076cd2d06b6404418b408b8e222bdc9548749101610040e740038006008e04c8b430e162c3a001c0ed019e008c03d808b0006395465086af06cd000e067803b01da008c03d808b0c0204f4ab780fd0e92054414280a301e230c44dd885f141e0cdc4da88e10592040c3fa85b700060f84093886d041604dc057408b8076028c06a809b05ee0422011d56f01fa033c01186012486144c3bd8bd125f5008e01d956f01fa1d2407687f507aa033c3ef898b1312264c658890f183632a44aa89cd021a250c40c88151e2a10ec3b4880b08024f1c29b830506b202bc0ad836b076a0ebc08b82930f7e18ec2ba85450d2217346f28c8f01a6432c011924b044e119c1f088ab0bb205c42aa808a82b71f7c4c48c1b0fea59ac38581ac821b1964076410983da196408187f501e20544618833719da04345f289b5137226ec20988e111da255442f8e3b044611f477a85d881db033c01d8079056a0cacab782b901fa0fa43a482a12791023629c849e80f301e416a82db0c024174808808c819f00ec0bb80ed019e0424569809928162bf45a181598fbe100c3fc898b001a3942084c0cf01da05dc01d87f50e92042405180c100f605cc0cf83390806110c6408d451366387c1e4410982ee1d2406787f501da00ec11587df131626246588c1b1a2a4d1462796032ace204c084800d1bf9042619a87d12e4a0ce45d59574819f03b40bb803b0e92202c2008e8f035e10c474c82d905c604242e685c701a6) (q (ReplayFast.packedGroup 6 0x2345de820b00ed004e21e80d50afe04fc04d4009800200243a790e28013000c04c803b014600043a786a3002605cc19c84030fee110c0048017136623dc1ec82a70e6a14841ae86c5097e0b9a004c03b0006028c009817308060ce4000902901fa1a8c3a78099053600244038e8f05ae12dc011802b213a041404284430fee05941b288eb0ed223dc832402b8d461d3c6208eb106be0b2cc2282d526124fac1954023813205cc22187f70146100c0608cc9136a23848ac40038006000401184bd039224343a786a302f9008e011911d004600043a78003002600ec10a808b0066100c04685a3001a36cc94e8c2b0d4632c447b8981097e00aa046c6a3015900ce00980330045022e10a833900671c44575402380021a8c3a78003005e004c01d8215019a2bdc19c84030fbe262c4c48995196223dc5c78d1510be0d8c1b0821d01b615dc25f802b168a008c9a980f302960234571402b819a1fe43c685a90e620b9c1538569225a0f62011cb0900462c9a009c0130001008e06692092919004e351874f101646549e340038002000c3ac8023002612f466b90ef0faa0dc2009c0230056000c009808b0126310c00086590fea1d6460d8d15002e3dc457a8aeb241200cc67f833501e612dc3bb408b804600ac00087df1316022c658916515f9022e01d801300460a6c00080030eb2202c0458e8f100a02a415a832b05524aa42c386a306121efa054c29b05aa0b6c0d490a481171f7c4c5898911ee306c0458c8115ea1bfc5754023805600040018759004612f466b87d50fbe262c65885be8047004c0118093961e1bfc5a540238002000c01187df1312306c3ac87f5268a202c3b4811c81230cec474402b8002000c01d8759002600ac8718ac080571bfc56540238536008a009c03b00020724001875914ba455c10e80130056002446686a115fa1fd432c87df1312306c40a87690dce1b9475d828c805700043ac8a5d2791004e00080030eb2297401d8ad327922afc22187b100131d641ae915714ba1a840e4829b1016472c17181a907a24f643bd82d5299a1aec7944003800203f48144001800200bc03580010006004c03d803b012623ac482893d00121a6434b802f01de00ac0488709033e030436780cd013a12a42658f00805705cc10a8403005e03bc06186cf020603c494e921d25c636942818113015e03042d1802a801300040178013000201ec07780a900121aa43c68cd0818710fc8be40a9802600ec0008215000605cc049890511d6100c19c80cd0ff203c421e921d1a92360c23b8a0f03c2026c18e8c9f0f1a1aa405488dd11ea05041ec8169054e1cc4a2993808153026c367833900f616dc1b1836101a6088469680f10ff203042cc91a901c6096445d888c81271b3c01d8001042a004c001817300f632c450a810501260274048878d0d521a2c25488b901d9024e01d8001042a004c03d800302e60ce42018cb106c2088411388f7019a1fe408180f1087a0504049869702d5024e47b803b00020854009800302e6100c06687f9067203c421e8d110281023604682c9016a0a52046c3390ff223dc494861f2269004e0098001005e01aa009c03b0006000410a80cd0d9e004c4f88af30ff20ce4201808d01222c8c3ef85990cae262c4c48cb1125234546a3836303fa481c87e848b0d9a1a7a046c03b00020854009800315e6100c06685b71d3e2b7c4f887df0c6e0f4a009c0010076000c009808d0123168c006408d842a1f7c4c5898919623454382802f019a2bdc5938a15240e2ad42659436802700ec0018001253a004c2c78bab0056032c0668599005e1c145938c010125004e01d800300024a74354802f0026168c9a9802b019630040bb406d8d2e140a009c03b0006000410a802f0d9e0334382801280ab132c7bd402b97561aa43c680cd042e52ec9c0873700e2159c17340138fbe265442f89891a2a2e3c12287ed15ee2c9c5718fb30ff2100c741870d205e369408980a8801b0934163826b01e620bc27594350bf5002638481048007000c08087d500024ecc035878d19c22f74ae89218800700049d9800300d60b747c88baa800700049d98176800300ec001805500022b4c04c940b15fa2d0c0078013131632c46a38009001a0a6a004c03b28162b4c57e84030026262c658836301a6408401d940b15a62bf42018013131632c41b180d3013249546a3899510be264c4aa800f0f3a54f413d8b2d001a42342018a050b6e1ff42e4860b154207b48a78d4d011a4af421f865b0b85000602a800309f200ec2db80090536168c08090690fea000408180a300f605cc0608c810886100c19c80d922a626d44d98d450136238447b863b0d2a1a5c89a808502de09840368c0d040a03c2000c29b0fea41a408087d9006600043ef80d91312306c68a88191ee23ecc21d825f2145002602a8003007616dc00480a300f605cc3fb8443012217440618659103226d44dd88e110be28548a881050136132401540c3800602442fe803b0012028c02a817308861fdc2e480d30186195440c89b511c2385a061d0a7095e17f42e4919d05aa05a4a5f80c3150a05e47d886b105624d5a048c03b0012028c02a81730806110c3fb833900f6040c00185b7033e030406c8c81205a26d44d9809b11c223dc0a081690122351431d816f0d2a1a5c042806d01e2) (ReplayFast.packedGroup 6 0x1dec3548fe10e5e03a406c40798e920bec03c808385420c044e3829e80f335941a893c720a60fe41fe829f08b60acc00a8075055a0e32003c1ff001a1e74000810b015a001c7eb828f01ba46ac3ef8989171e306c4c588f7196203dcaf6841f192a030c3ba85e101fa232436880c512522af44348390800f02b408b81150f9600343a482fb015a042c3ce8119000e06fc006874905f61f7c4ca885f13122e3c60d879d1762095403b881d0ed20ecc1058359053e000c18093c707f239bc5e940778cc2198c00bc08711b61a3403b40078fbe265442f89891a2a2e3c60d898b196203dc59d8ae11596191400b8391072619241648407164a224c45b896b0e1a0a7403c8373103a0484041800704b1046605680011189045600680ad0fbe262460d8115022f592c22481be822b1d2440b88190ed219541d9820b000502be3798b16815b000408587df132a217c4c48d15171e306c4c588f7001a1d243ce86cf0ef61aa439882a7022602b47eb80af0f3a1fdc56a8af3002e1c2c577804d15d502be8d595ed083e21c417e82f3015d02b656c8ac308920cdc57687f70159044e00687490ef61aa439782a107660bec008820b06b24f1c1fc8c970005042e00691e501da042c06ec7f701b9042e00691e50fbe262c4c48c1b1ee200343ce80ed23ca3f5c06195ed0da21d2432a865d022624a42c7810a822736f4086c29d02170e3cb7740fd8de62bca061cae115ea1f7c19f8e011312198c60d8b8f018503b600687490ef61aa490980e985425bba06dc10d15d9035e6188ad8802f164432e8cc9002e207412587cb1f8e0bf45fa84fe81774f0c68e8abc811336543c44007800e046203cc9931952262c658870b10f5012e176832a8057107c494830701761a440f688ee8027562c1a483210fb5003607e902900d603f4814800d001e004c07e81128027003400080bf0c6a035c01589b511c200341ef807b000202fc07e80132ade028c007817308860ca40f1401381ae00ac4dd885f136a345c47688e1136600341ef80a300f6000405f800f018219242c88feb0c8a46cc083801300960544221807902e5012e67181b3020e164447b80a30206012c03c8173226a3f9c86f911f0d2e284a03ccce30f1e06140b383511d6a042a025c0a3020603c419b8fb705920222009c6a9001a003c009843b02a2110c0b9835100f1004e0068001017e0f7c36780d7005626ec42f89b5014601ec35480ef001e012c18e847708fa100420181e103da05cc04d891701d2004a06bc00d01fa003c089800d001e19640cf80ed005626ec42f89b311ee26d447083df014601ec00080bf01fa55bc507817301b60ce42019135062a0b241b083d901ae6072085c3ff053e1cac018402b8056003407e800f01da044c40b40ed801a003c07e84430215036e0518173210e026c8b9812c8057003403d800101de03f400787690ed61dbc3b880850d520f7c01580ed136a036c21d8151088605cc1a8810900f1036e00780fd001a021408980a3000202fc077804b0c6a003405180fd001e036cab781e2809723b404280c10b2246e48d984cb00963ca4384809c81db003c07e800d022600ac07641138fee042eab7817281db0034077800f0ed602143548769000202fc68e80f101da10ec221817306a218d403c41098c6a02fa03cc917002610ac03c40ed9032003a06dc001001a02fc077810301fa55bc0b9832911c223c2015c0a301de1dbc32c880f102655bc0b98403016642aa006c0fd205201ac07e902918520034354800f01da388406d810915e600ac3ef8989171e05b40d38b6b17ee2b7cb4c915a82131c1400640db801e03b471080db001a04243828b23293a2bcc40e8351087636bc08383b504ce069a084c00f0e0a2b7ca4e937881db1aa43b480cb001a003c3b480fd0fbe26240768b8f0e0a2b7c0dd8ac91be60924a2e817681ef09144ea40ed801a003c3b8876f01b603f44c58989132a32c442f870515be2c8c2248d1f1792191492c81bb0f963ba41648ac881c731dc4f440db800208e2006cc2900022c6459e86a9001e00347108af701b61f7c0158989171e038c31a829d1ca9038eb269367189e2074083870b053a19548638b0881b7003c7108af716321fb4593881d087659341a88daf020e0ed41339684801b1da400680db0d52032a06dc7df13122e3c3b48b3d01b60924a2e88d081b72b8cb26800f2e8637cc0158acc801b1da40008b190d521b3c00787ed164e0034065ccd1034d0036b268ae310321f7c12587cb131215645c7800c818b0ce420191911a8d030e7a88870815f11dc55e840315a902b65768c0f158502a60918ab481172bf413b8eb11f8a2b4a03bc47d21f611e2039c6a904ce0d5478b406d93fe004c03996ee80971644081815101e2354c86d87091f6e044c036403b90823882004c351001100ce3fa8c1b171e325484a8283036a37ca015c6a90696109c48d8e2b0bc639e415d90728047164401b40178ce204546d7401393fe0e9a006c04b05fa13fa004d285184209b475a83ad0252045a001c29f06e900060048001121a000c3a786a3039212f40be4003800600ec0008009121a03bc00b800d010a1bec06a400d819a05cc3fc86a30e9e028c3c6808d0e62168c0068db3042e03c494e8013018a34b200bc74f002e021406a86fb01dd005e35183ab0f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3207ec0011a2a306c2cc8667135e474c3b4843b2ac635541a8826724fa0ed42658d6881e718e45a040ed8002426a074c63900b102ee0748ad3159200b43858ac1185200d455e8d1d134e02ea074cac90e0a2b347f0802d25ce03a414d8ca081d300049a440dd8c7e0332016c001005a0142058c647017d029e01a92b0805b0004b228001005a1c14b24402d800201440538b15005a02b2053c0012c8a00b4323803780020282011c001006a2d5c60d8f071402527c0118b2a805b000401a8037163a2c5456189e50fbe262c4c48c9d005e317c60d8b1f005a192c32684070c72267c20f82cd15b2112c05888730bc2337458b40378002591401780370c8e00f6000803c806f191c00086cf0fbe264c654898b1962037427c8a01014e016401b827b00fe21ec54f40a78fbe264c4aa898b131213e43ce87cf0fa20cdc322804d000200d45ab8d151836527c59580671286357c0154037800200d45ab87df1312345460d898b293e54ec5958067014e250c8d78929006e357c84b848b050e247a02cc00100b10376000856481b70b5406bc17f17420bea067c001163a27947f080c5933e2b62010c0350fbe262468a8c1b212e0082061c0c3133e2b6a061c0350c9e357c43a40af87320ecc27780f31b1e02ba058c77b0d521b9460684df04da03cc057c29f175502b63858afe812f02443ef409585b60a8c0014091993a267a01ac0010069022e37b870f010a374406a40898cba092c3ef84cb1312373c37240718d5201c427282b520f9020e14e832b00c101e62d18200806f164460d8f07006d01de3fb906b1b3e407419f844f032901c614e823f0d5214740de8153261a01b6151820c80c30ba402ac2d5030a0052025c29b012d00ee7b98358800f2b0c2c88ac4800b15041734001807600140178005000e033431a800116bd001e00280cd0c6a012c003800500021d3c3c685a9073a54247f1404b800a00043ef89891a2a001c35080cd101a42fc588865700aa175a01dc005019a0004084400d86920edc2c54007800e043c0024007800200140178238800b00040028109000a000443380010fbe262460d8007000a00343a487f500761a8c32c8c4f102a10ec3b48f13009618d406d404b86a202941c1403b8c6a2c540578fe10e1a2aaa003c0050002042443387df1312306c31a80d6800b00340008007000a01e413b804b01b200ec0b9404b8096018403c86a30e920d7c76c8eb10d8a0a7c3ad98450962310415682cb10160b540dc806382ea1a0a01dc001001a001c002807904ee012c03087df132a217c4c48d151836262c658874915fa2bb455f95e915de03a40448af52e0a00ea030c29d19fd012e03c86a30e9203cc15198451d6100ee576864915ea277457781830c8a3b9c26a85e10bbe02447588407043a494a002c0070d4600343a48001010609dc01d80a3013203c40b98403000a0d7c76c8eb10d8a0a7c3ad821d0962310473d82cb11ba0b5460d8494807700040068749000e020c13b803b01b20d7c14f8ed90d461b14258875b18820b2c16a865500962ba4617808a809730a4530403ba3563f5c006879d00022bf456a89dd15da2afc3ef898b1312264c4ca8cb118362e3c4aa885f05924104927824902be2bd43808255002e207476c877309f219143d2818b0bc9005e3ef899510be01da003c00d0002001c05f807b002e00ec051806100f205cc20183390132110c3fb804b010a07a434a89b5136626ec470887f11ee217c32482c906c2165c4924061800e0264006801700f205cc2218001017e00ec0519087013619540cf829d025241542fd8605009617bc16d404b80f202b40b9403b800e01ec006801700e2021434a809900f205cc22183890e92000401d81e91376217c030880b080236140f3809b00da012c0f489b51a2e02143fb80bf020603040b085912372176c1a3834501290186b7a800c802f001c03d8001017e0264006874902a203c403180a3066e005c04181730fee100c0f48061136a26cc4dd82a711c223dc42f83c91bbe410416489f317266072041c00d0e92020c0584017800e03c403180a3066e054403d8001017e0264081800d0f3a19540cf86610cc60a7406180850d2a03140b987f70396100c00b88f9120e26d41ec84771c420be41608991113103163a482fb05a9030e00687490ef61aa4089804d0e621cbc0b9930901b228c41d887bf065a0af2031c007013200348f281730fee01ec07680850d2a063c0788151000202fc08180c31032081c4da89b3137616542cb88ed11ee217c67c901d04aa192412985e91152232c031911f07ae0aaa061c007001a00ee3a48655021a067a00bc8ed10fe21a467c400783fe003400380790002005c221956701d2033a00bc00d000e01e43ce803b01861f7c4c489951836217c07e87f701b232042298451192a09ec00b40c38076003400380790e921f7c4c48c1b018a03f201dc0c3001a001c03c800101ba1f7c4c58989196223dc60d80e915962bd420187f700763202074c0790e921dec05683b301e62eac14e829f2bd2060c2658d8e81bb003400380790e9201c406e8af480db0a843a4806d041e4aa40ea8f4481bb1f7c4c48c1b018b320471086550ed201b2038c7490ef61aa49a1872f057e01b6b778071071e1f5403640c3801a001c03c8001162a2bb405780ad8e92) (ReplayFast.packedGroup 6 0x2bf431c8739074a0a6c1af835d02ae061c01885690d0639fc0ee820901a1024e03787df1312306c07580250126010e3a3804306ba0d62049c1bb01131da4120406f81d600940378ad30112022e0a98abf2c121d8a037c02504fa01bc09b86ff024901be012827d01260094075806f0166022634e827d097e12dc1ac85a30d461d1c1148c4106be4aa40bd91ff146501be01285a300c60d440214063ac12062c39c835d238d010e3a38cff06be040201dc3510b4633fa01ac18101a1009601f8025005b00040664025807e01ec05180e7004a03bc14c89a318361c240828149013200b40bb806f033e05bc0b580f10ed21aa4668402581d600fc073814f0132028c03d802d004a010c4d98c5f0102045c0b987390c7200d401d4043805a00fc03d8099004a039c021819f02de3204078817302d61da40ad843b0d52075493b80628087026405186cf01ce040c3548c0d0116092404e858101e100d639c804d04d100963ce80e7029e028c08185b7010a1bdc01289b5136626ec4708c5f10be0654325864d022e00d423386b911aa22341b08369257a0cf48a24025810a1bdc08280e70086067c0b78c8102b605ac078817308761da4670802500c718e4030c10106a2042406b8209238201d4030803105460ab40314043810a08cc37b86f50d2a028c04480a30ba202d40b985a30f3a097c05180e7030626b442f89a912be174405a817301aa17f4082814f02de056c02180f10876234c1a884c90136092c0f692bd044e4ee435e40898ba202d40b985a3011100ee354877b04d200ec05242698ef61aa411440b58462039c0818339010238842218c8111d624142ad914f058604ac05a86dc8113039c081808904bf195432c80da81131d043a18233008619341f04035832a192c3268406805700d40444019806a00aa000c0010031096601a833083b700040ed405180020142021c0350085094e000867e80cb000403241b7800206da0a3c001028d02de01a80b6849b00d4642424b80024cb2122c0012005079601a81e481cb00d4072423d806a3d42119c0351bcd08c601a841e845700d4b744223806a4252110c0351abd086601a8de881930004064421780023552104c0011c4d081e01a8f5484030004a9d41fd800246d20fdc001295107de000832683eb00d4af641ef806a3e520f4c0010515079e01a8dc283c7000411941e1800254020eac0351e29074601a8d1a839f00d4b3541cb806a3d8a0e3c0012d710716000949e83870004b24413b800204ea0dfc0012ad106f601a94ca83770004aa441b98002558a0dac001298906ce01a8870836300d490240678002019a0d7c035141506b601a9300834b0004777419d806a21320ccc0350389065e01a916e832b00d48d8418b806a3c420c1c035170505f601a8c9482f300d47b84175806a3c1a0b8c035199105be01a8d1c82db00d468f416b806a20520b2c035102d058601a83da82b700d440c40eb800203aa0acc00115cd039e00080e682a7000456840df8002037a0a5c001153d05060008b1c827f00045a7413780022d22093c00116ad04960008b0c824700045954121800210da08ec0011681045e01a8800821b000455c40fd80022bea079c7430f3d00fe008806b005e000401f8b410c72000401a803f168253745a1879d159227c4016829b01e62c8c3ef8f110c9a3c744c589950c961d8c3cc873905ea0b443b48cb110be2bcc56f92c506d2082c1d980d706b2379406981fa81e72d0c6158001006a2d040408af30f3203f456f403f80020044079803f019903ce008806b000200443798b4915962d2c0798c2b000200d45a4841701022bd431c879901fa2b82084c74b060103f604180d71ac903ce01a89f529362c943ef898b1312317c60d864d0c9646c44a180f3006a1f443ef898b1962193462f91b10c960f84472822106c21ffc08440f3806a345460d90972d25011e01a89a480230004023801101e60332065c001037a118403240478e0a011c0a28010808f0004008802f169d00460088edd006a00443ce80bb005a03f4354810d13e205b4148811716461f7c78e898b13121da462f8c1b0c9a032c8b7823d0c96101c02341178caa3824a4e410d8e0a004207ec00100221e7411940e9971e306c2278c4d03d1017e3338dfa802300445a8804504620046000803501d2045c02f8b41167a537407e8f110e721d8c0088af281fb527407e405f822e00b405d805f02ee000401a8b4f082e1aa40378b271e3a1da43cc8cd115c5029e1cc90c480bf000408b80e9017600b402f80eb014e1aa43bd82290e7204343ef40b39fae1f7c07b8c9d0599029e01a829b02161f7c4c589890102306c05086a90ef600ec052873917423c441c6817f08025aea052c04b0ef61aa414d82690752029410582d523fe39fc06840a1806a57a47f08f7080bf000408b80e9005a028401a80010216527c7f08a4680bb000401a8a0115f6558c19c8403033a38846408c9501665c9c053847905e62644469832500ba017c164911508e90466224863c822f069c00080bb01d6016408481158e721aa4089c77b060500460088082821b43344c5410b9ba238242728c0103320bbc1954109806a3982074c00101d203ca07ec7df006a262460d8fe12cd503a607480fd008a2d4207ec63901d21f7c0008b4f131203f4595870b009a)) (q (ReplayFast.packedGroup 6 0x72420b801716a2019c0c54047811a00cc023408d807e00040e4805500c601be3888ad713c2025a019c017007e00040e48033028a2d443888b0e806700fc00081c900aa1acc367801700de0234185827b00c61c4456b89e1066e11242c082cd130a07e4470803312060462031c80d00aa018a046c03f02720002037c80d00aa02ca023cc2b007e00040e484170102011c57e80678e720232030cf5716d23a9c61040558c72005c066805500c2403c55d4061819e018402a87df193a26240da871300ce2ab44e8864f044206b443a405580aa0d440308001007e1a847ab826716d23a9c1da897307fe5a7c92e872b041d019e03080cf036a1c4c01f800116222aac0ab8f5680ab033c03080cd007e000400b805502ce1c4c38893e91eae1da40338205146a2baa033c06f02ce06ac3ef81ad146a193c0338c9d13ba19bc43a406f80de26ccb6d40cf80c2105c000803f002e07241858f5716d215bc1bc8739031501860668001007e1a8414e80cf01ee1c4c72a806127d22aea030c001007e45cc03040f7853a000401f86a11caa059a067c29d007e000400b81c90616261c610839b175501c603f8070803b18fc05f4001803a03340008017018a051400e40918446053412685e08113028c0738081007605ca031c01713f22634031401d802e003c00e80e70206028c0a780ef010a05243b5808901e205440d0892102ca163c06985b917ca02fc04d90750121022600b800f003a05240288085014602240b9803b0123005c077876b01ce053c05180c1033e1bec6c080d5136626e44dd816b18be255442f809b0bda060a00ec017001e00740a18129019e59dc3ef80f7012104a600b80c4819f005c007801d0286033c09481890fbe262460d865d038d033e00b80a9819e02a20a1c01716c1018e00b964d0599007600b800f00c6050c0b68017001e018c0a187df1312306c0bf8189037a10ec4c58c5f007e007400b865d04320754351818306a2206c6fc417f802e065200ec01700c6003c0a1801d031200fc00b87df1312306c0de843b0cba08640ea83510202092c52583e480c7018c00b80c51f061be40da4063802e031401f85a30076018a094c017007e0f3ca5c401d802e003c00e8143025205b20a1c01703b504a60c0816b007d007600e80170252031400b8143181504a601f817f20ae375c2b6860102520d9ca3b8c592a9905fe13e803e803b00fc00b800f02fe060400e81db02db005c3ef89891836065400b87df1312306c0c4816d1b0106d600b94e08313005c0c48b26832b433c6c08ac483131f7c4c58c5f032e262460d89e90c9a088c11880ec8303005ca5c417f802e1324a5c416d8c8e1ada0b5c6390536442a0b3c017146a2bda014cb271536017c5714011802e06dc4c48b8f1836262c658814b001e0044350815302b20cdc0e4839d09ca00a40a082970ed2486c37581b51a7e0d640b282111de1056e350834e82af1da478e4139853a36cc1ac82a3172d03b60d885e10c96101a014c6a103922fdc1ce823f04921da473c839502d6041c0c44027804e00a467489d881b3065c3278651080d033e389914c818b04dc05ac6f9027d005e0178016814b18fc03740a18246085c9c5409d8f0e4fe2037c06f1585022e0e486a117322efa030c0610d421f7c4c48c1b171e022c3b481f51aba0592045c6e719a209247eb91ab0722157a036c9e50189019e3ef8c1d02d5018609c812680ab049c04c8ad3146a2bf200cc7010dfe2aa200bc0190002006407380b100320264051810301ce009400b829b011205cc43780f102a20cdc4c2821d1999006600c8055028d017631a814080ab00640768025002e072452e801901d61a8432c80550fbe262460d8c3102d605643b48f5724ee36ec7fe40558c720062015c73904d1006600c806103f6018401280170d42019c0a080550056048a02ac01700c2019c0a9879d04f6017401286a100a9019ebcf87df193a191c067405590b60a74518832b00a9018600b8045004a005c52e86a118820a6c0e4827b0f3a01840a9805d02fe226c16a87df02b219544c48c1b02dd0186012801700c21f7c4c48c1b00da1f7c4c48c1b1316022c04080a080c3009452e86a118820a6c42d8a3106560e8c00a4019804a005c28589bf1999005e030805100c207ec3ce80250d66018400b80a50c8e04ea00bc06100a201840fd879d004a018404e86b3014a191c09b879d0fbe262c4c48c1b1a2a264c4aa822b003218d413d80d7002d00661198123038a0804033816d201a599c0b586450daa006200bc7df1312306c1158635016a085c00b815a816b359404140a58fbe265442f89891836262c6588c5f158605044f28b17030619341198417045608c432585d905ea221c0f282d103da4d4204ec27b0fbe262c045806f0c6a191c02e406f828202045764061804a01bc073810301460264042809d020a03640b980eb014a03c401d80e704821dfc3c081670c72035c7018060814b093c2c0409d8132022402181728113039c0408443136605c405a406f80de02245a580938e022aea044c06f01b2009404487df1312306c036c0eb00da040483481d480db09043b4816b02ca195432c843b01ae01b410f408995ea1c04553406f804a03ac037809315a6054c56280891e39024e03787df131632c462f80250126049c04084170306) (q (ReplayFast.packedGroup 6 0x279404640498c720122036c0110d9e2d440368af680930084024817680db01b457140498042096c00880cd00423f842348069010200043bd86a9053a314c5e88a31076250349b5832b261a0b3c2fa81df01a20554024406980021dec14d80a517421d3407d85cd0f665ac424786bb00d10296000805f0ef61aa43978731076645e49b582af00d2023c13295890d7501b619f844f047a06640d9405f80020a743bd86a91ece2f4462440218022017c010803f80020334350878d017a3c4c7f886e50d76138c26f819a804318e4000801100be02f40e4806d014602447eb80a50fbe416c4c58989132a309462f8c1b171e217c01f80ab01661ce47ad8193147a0082059c0010022017c3508fe30d8e12ec258823500ea0a7c99e82cb0326034401081071af502ae0fe96d88043004402f81c900da2bf40108af6814b0004008805f03924bfc39c8096812300043508091053e09b411a8ff11e3e090a051c001004e0ccc038948080bf051402f40978fbe262c62f8f9e80bf01b404b800100da029405980f501463f5c03687df1312306c5c7819101564e2c4f4805e8167004435484e50bfa168c1e540a580020044354829b0096444a051c06d002201cc0d3402195da2bbca5781ad0041025e323823881270a6c048d343000101ce00083b700e5023658f808d15d9017e4c48d150c822a3456a805f15dd02363208b188117476c0c5407f80021a84432406d805e01b2037c11f04c501b603f806d00de02063ef898b18be3e7c39c8989183602044ca885f1fae03ac008877b0f7a0c647cc40898802062a036c00100fe01bc3ef8989183602044c98ca9002207247eb808902c601144e6817100d902263ef8989183602044c58c5f01d6004408a8a3c81032bf4af4817880ff03ac008807f0fbe262c62f8f9f0e721aa43bd8fe124ee1ef46f0832e80ff03ac00880010d521dec7f08c0d117e49dc13684df2826040404785070a02172a037c04d002101b63ef8989171e306c4c58c5f165a2c8c56d8dbd0822114c325864d089e08f4203817d0bc1018e63a80008023018c00880c480cf017400084bd01f2294a008c1450021018e0178010804b4e4c0004011802204dc05a80010022009467a813a808f18fc1124011808e003c023801103d200040238011004a1be457b8ae329721c0455a89672aee2a6a008c011008e0094351805580021c0437c82511569011e02381fb008e004438080551815018667a800080ab000467a8024808f0004012804716962bf402a8ae92aee1c045508b7d1575015600088c30125011e01285d5000225fc008c01115e9009e14e86a3004d00fe07189e48033006458387171565009e72b8000804b002ca0e802716761be43ef956713e22bcc4c58995004a317c42f8a3d05a614f417a40278de627d457a95f708121f7c91e818b1312265401280f31836217c0ce8476804b110c20d40179f061bcca56401188121d8a005c1370de60472003c001076e0d242d18f610fb644f40f883c5025e08dc06881a9024100060038001005a0262004c0df193d000600880250d66001c00480c1101a005c07780a30206039c00086cf01e2054449082cd11c223b431e90e1120a240c62f8c1b0306065c1268223001500460128009000e0044028808b0001004600086a1000e030400b80ef0146040c0738cd10ed200440b98027017e164402a893d1a2e317c4da80d90121009e00380010d4233443b4801102e60d441338b691d4e0ed408380c10502056a008c0070146039c04098608013203400b800701de028c08180e700021b3c00480f102a2009419b8921059a1acc47088ed023224144818c5f1836060c0cb822302fa0664005c73d034623ca004c025101a005c00380ef01ce028c0058105025a0c8c0088905251a10ec00480008023001c07380890161002e00380a301ce00047ab8c2100c21da421d817304260592003c00b042a2b4c00b8acd02a6275400080bb0e222b040e48ac300222b1400387df131206b460d86510043088c01040118016000400b821501762b343888ac10e262a8c3508ad302a62dac1ce8c990ed24c3a005c001002e00fc005813f0e261c440868125002201b409340118016005c09f8713021a011c0a0801102461f7c4c48d15171e306c100803f004e056403181ee804f000402a802680c7438400086cf049a088c6f982030bbd01561a88f5704ce2da475384cb19bd004600580470282004408781268023015400b800b027e000440687130e220434092807f002101560058017027e000401f86a10e261c440868b6b0249011e005803f002e04fc00081c900671c440924027800203f40f08b671c41002e00b80550066002c01380470e261c440318067185501b6287806480cf03340008017014a18fc55580cb15fd018e20b8b1f165a2ba43ef864f03de062c4c58651196209cc52a4047839a0382013cc2b001600cc0da8c5f00aa32c401381970fbe262464e80c300d9002e019804700c6002c3888b0f01ba2bfa005c06300aa00fc3ef80010d421394375898b18be060c39c8c05145a51bc0054063808e015403780010066015401f86a1073a13943b486eb049259dc19b844903cd011e01980171632018c06e8b508067015420b8001007e005c0e4804700660c2c38882791db62b5c19b910680670234019803f0002) (ReplayFast.packedGroup 6 0xd6008809d016a12e43a585850f764aa406d808f008200d206dc011016a14a42a540a7802203642d1913b0bfa0e7a013c09d1b66040404580a70ea2009c7ad40af8ed209246ad40958d420274057829f011609b40798d8d171a025437380971d4e0fe203fc00f002202740218a5d00fe047c05a8075014a0282019c0050022030c01980db01db003c4c98ca9139a25544c48d151836405411181ad036208c40e981eb01d904b61178113853e04ea06dc0af053e09b406d403380221a8401940c38d4201843a380eb02250016008800f013a4a147218005045e047c0614121813a0a7c06d82bb04ea097409080b5245d04863518751078100ee15b82da800b003c008809d0076001467f87511cf202d406180db07423b42013c0a5019d001635180271caa39e420a801f02be00144e3407d8d52027403e826127690246008809d1c861aa40079019057609b41ee818d06fe024413741198d5200ca063c639004b00440128082812b06149d394a32c9e137c0c340018b460274019800102621aac0c380308107027414d810901ae02d4071932f018d01e614d809d00ce013c09680a102ba025405281571e1e01d42598f7d0d05009614d8011001e027406c810901ae02d403a83f9014a61b2011c29b013a042406b80b51cde020a007c011013a008c007813f03c601e438980250219037e5918667039d029e04e86a90f1a082c80c4079804601aca5c81430151009602a8138801f0044007809d00f21a84011802503861c4c06f8c0a80f3008c01294ad0e0a070a012c6390046009401b830a80630a6c0eb4025801e004404e8121029202d4012863900f20a840c2803080f31ce4053406f829e048472a4033813a0a6c3ed400f8c7200cc03c806f0046033400787df131207dc60d8449037900ce0118119029a058c01941198046372c03cc02300de01e43ef89890c72306c0668037001e06f40e5964d2c961becb91407980f218e40088119016a028c01b829b0b9a12fc12d40798022046405a80a3025e048431c85cd054212cc1a6406f80f20124323806e80f301e40b1c023028652e203cc0491b96008e0178022800301e4000400d801a00020afd2510001031e063800082bb0f140004157878e000209ac13500010556170800082a70dbc000414f85e200020a6c27f0001052621a80008287091c000414196c6000209dce31000104e62c580008263562c000412f9a160002096d5e5000100e601c80008253058c00040bd817a0002090c8270001046e888800082333424000410f86f60002085c8c3000103f66928000811f023c00040fb8486000207cd36b000103de128800081eb466400040f3a74a0002071d1df0001038697f800081bf46fc00040db916a000206cd6950001033ea8e8000818b04c400040c399b2000205ad26d000102ce9208000815f36d400040ad99220002055ce230001029607d8000814703e400040a18702000204ec34b0001025e212800081230ddc000408b846a0002044c23b000101f6116800080cf0edc000405587860002012c00100220d2c04484348047000403e80110696008c012810d0e0204dc350807f011601f4011806700a90236350807f01171d1c05a408180020d2c351848280fb18e402ac0010046004402a829f1c61009600083c304762084012406f95561c0458b403d95b2485c588402380460164011825b0c7200f2024d463000100f60118021000200441dc93ab02ba027422d8f44806f000414d9738804700dc093811d004600f410b87b0807f18d403740378c72008e01f811d006e0004093801102c6050401e81590fbe262460d802302de0a7432a80da807b0044024803c80df02b458a404980020f0c79b8cc305e20a2201fc049007e023202ac00101ae015201fc001078600441a58827007e4772027c001045a086a024c04f0043000400880d700aa000400880d706960a7c02491df1cde324464b846f041a0764395872d05461c9401083a880ab0aec82986b124da1d2c1e0404f8002013cb348257053e000400880d70092324422d8015055a00c2024c001002200fe084926c806701545a28055280d00869bf80008027160c3bf87be80230084008812500661c4409f40118022012401f8012809300840f18033805e004e0108013027e00cc010812701fa004402486a100de01f40ac81bf067e0284272839d0dd61da412481e680fb000400880490042004c09f800d0e260432037c0210022012409380fd00fa056461480a300dd01f60088091009101be08d812280930084009813f0e0a0472009c011014a008408e80370042049c0dc801100264e2c0268122802700040248021024e03f400887df1312306c5c78e2119021da432a81c528ba0a7412480130349012601080fd0022049c024815900da0714700406d80020a6c6e8807d021601ba024cfe100b100860a2808b01661f7c010863f01010086045809700020124008873925fe008404580b30fbe265442f8989171e306c64e800f015e3f5c03681f501561da41d9936b02ea05c4199836d162227a416240af804e02bc3b481ba8177119cc1440b581d64cec5bd408b8c72000414d8049016a1ce47ad80fb0b9a12dc361936b011502d60008011009202cc01092ff061500a60148b508167012400880a580fe142c35d815e811b52b438596b28103)))) (q (q (ReplayFast.packedGroup 5 0x14351874700c2335c082870301a9001e00380118c72002a003c007000a0142003c0070106001404c800700220304009809b19fa03c414d8109016a01e2009c0a3006e035c0184011801618e4002800700460142003c005010a01ec02880070dee0412003c005001605cc04c80eb0886102403d8011013607b400980070182067c0b891d7137226ec39c895510be1a4423d857506321f12009c0050016003c04d8173088603c40c78fab270e241c481853d0e8619344768c1b080e095412c4011800a002c0078173013218e4221840900f604a406a864b009203040cf817109a207448eb864d1366081c3e88743017623dc0b0400f800a040a005c0e7000b002c002800f027e078c3898711021a00d4092400f805e0014009800f00ba001400580110392010c09287170219003e007800b00260014093814b0022027419981230032056410b807f002d0066005801102b6025200bc2010fbe04444c48c1b171e34540b280af072d004e005800500b2047438581251fc2003c02680c8800b006431f80cd0016005c3ef80330026001480788248033004c00c800500b5004e0a280050016005c0468017000a004a00cc017000a002c0078011013a07241858a5d004a02d4050811f0122002a00bc005002e302c38694ac802f001406381a6800b002c008809d000a02ac6d9849300510016002801702ee002c0658010800b002c007801100321a84006808901c202ac3ef84a30a92262c4c480b5019e309460d80d3004203fc01c8be109260054002863f007a437201cc019001600d605584b100530044044800b01c202ac2a480cf013a04e4117810e80430044044800b01c202ac2a480cf001e072402981548033005c0bb801904721f7c0ff863f001601cc00b807101d90066005801702ee01cc008800f013a390c00c87df1312306c68a80290e0a010200cc0110232002a00bc061005e005c00580c7008a3f8400c804d007d00663ef8989183618d401e401780163f840104015813a39bc0568c9705a9002e00581370df2005409f400b8016033400a8017008d002e0058019026e1be4380813f00c2043200cc017002a089431f80150152002c00886a301ee048409d4015801600d400c8013801e004435180bd0e8e1d6c7668ebd0d8e0cbc05a80750116004c0bd8039002a02b422d811e806b01840054025814a046c5e780f4802f002c0078011013a1a8c07e8097014a054c08580a922ba0062005c00b002e01ac0178627275601ac01280a7006a1f7c12989890de6306c020c0df168500d603593ab0c4e004406c809d00ce013c09a80eb006a0284052808f174201d425785292de5) (q (ReplayFast.packedGroup 4 0x12c001401780160014009807300e200540b9819f23ad0056003800b0026001439c873b01c201ea009c0050016008405f80dd000e002c0028017004202fc0098085013200543b592ad003e18fc0898172802f005c0028007070e021200ac0070016001400986a3004202fc00a808501321dac956863f02e6048493740218002002c0028015004204cc04080128043004c3518021000a035400281f3000d008625e8140802f004c39c86a300c50056002800b0162001c00280850026042c1c34013800201aa003c001000a03ba000c00500a2002c0a28007018600bc0004003800a054414d80990006061c00a400380160a6c20080b519a6195401d80028003001400580170132004c04d8007004203c467e80c10c7201b400040218016001c00cc6390125005e002800b02e60264009809b000e005c0758115270d005e005800502e6004c04d8007002e03c449b863900be030200bcfe1000d004e017800b0c72005c0098082802f002c31c800b000a004c00b80f1013205cc221840901d6001c14d8115147a334c4d1819f0c0203a200bc005001605cc0758013013204f40038389025604548eb40138016001402a8099000e04a4075801300de02cc02481510802067c0158cd28027002c09480070c7201a2003c02f000a01440028007010a) (ReplayFast.packedGroup 3 0x2a000c0130d52003400480112432568c005800700260014000807b001a000c08280110876002422e80e50802118422f878d019a1aa404f82710e62038c122801a8023000400980650019002600680010012004a006c0110016001405880130232001c005800502e6026403d8003020a110c20480e4800700140168013000a002c00180e101123cd47ad800d025a033c052801c801b002c31c8013000a002c003800302e6102400680f10132005413d8117255a23ec8eb89a913461dc43b781c111da306c47a84b5010e22ac45e80768007002c31c8003000205da001c0050132005c0098005002a01cc03e80510026))) (q (ReplayFast.packedGroup 2 0x32007c013000a002c006809d00020ccc721801c801b001401680070016003c00281730002000c0828099001203c40c7844f08120c8c4eb80b7035e241c4828903054e23b462f88f718360d04971924f13e605f40cc8107049205a405c830f01f6015c05f8101090203e404780d08013001402880130032) (q (ReplayFast.packedGroup 1 0x440a38013000a001c04c800902a2000c0828323001e030400880f1242e26ec42f84770802003404e80010d52031404590188023001402880130232) (ReplayFast.packedGroup 0 0xb00260014000800d00060334013801c8007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471394 : (runProg 6 (evenMask 217) (s2471394,get4 s2471394 0) p2471394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h52 h58 h59 h64 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471394 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3180 u58 58) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,Z2253⟩,⟨⟨(R u7 Z295 7),Z3388,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u52 Z958 52),Z4012,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1640,(R Z2429 u112 112)⟩,⟨⟨Z471,Z3613,Z471,Z471⟩,⟨Z1132,Z4103,Z1132,Z1132⟩,Z1826,(R u52 Z2656 52)⟩,⟨⟨Z618,Z3837,Z618,Z618⟩,(R Z1318 u122 122),Z2034,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3245,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3952,Z854,Z854⟩,Z1506,Z2302⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3437,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1001 u116 116),Z4031,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1687,(R u121 Z2516 121)⟩,⟨⟨Z503,Z3652,Z503,Z503⟩,⟨(R u32 Z1178 32),Z4123,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R (R Z1875 u5 5) u53 53),(R u117 Z2732 117)⟩,⟨⟨(R u6 Z650 6),Z3872,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1353,(R u57 Z2083 57),Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z3974,Z894,Z894⟩,(R u32 Z1537 32),(R u46 Z2337 46)⟩,⟨⟨(R u65 Z396 65),Z3509,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4051,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1741,Z2577⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3721,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1231 57),Z4151,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),Z2770⟩,⟨⟨(R u7 Z701 7),Z3897,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,Z2147,Z2909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3992,Z928,Z928⟩,Z1576,(R u48 Z2390 48)⟩,⟨⟨Z442,Z3566,Z442,Z442⟩,⟨(R u70 Z1099 70),Z4071,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2636⟩,⟨⟨Z576,Z3787,Z576,Z576⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1991 71),Z2794⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,Z1454,(R Z2196 u59 59),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3940,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1485 32),Z2263⟩,⟨⟨(R u71 Z301 71),Z3413,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u52 Z970 52),Z4016,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u1 Z1653 1),(R Z2433 u112 112)⟩,⟨⟨Z477,Z3617,Z477,Z477⟩,⟨(R u71 Z1146 71),Z4109,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,(R u52 Z2660 52)⟩,⟨⟨(R Z627 u69 69),Z3858,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,(R Z2061 u112 112),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3958,Z868,Z868⟩,Z1516,Z2320⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1006,Z4036,Z1006,Z1006⟩,Z1710,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z510,Z3683,Z510,Z510⟩,⟨Z1193,Z4129,Z1193,Z1193⟩,(R u117 Z1884 117),(R u117 Z2739 117)⟩,⟨⟨(R u70 Z667 70),Z3876,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1362,(R u121 Z2100 121),Z2888⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨Z898,Z3978,Z898,Z898⟩,(R u32 Z1541 32),(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u65 Z405 65),Z3519,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1745,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z556,Z3742,Z556,Z556⟩,⟨(R u121 Z1246 121),Z4156,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1950 70),(R u117 Z2781 117)⟩,⟨⟨Z709,Z3901,Z709,Z709⟩,Z1421,(R (R Z2166 u110 110) u122 122),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3357,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z935,Z3996,Z935,Z935⟩,(R Z1582 u96 96),Z2395⟩,⟨⟨Z448,Z3572,Z448,Z448⟩,⟨Z1105,Z4076,Z1105,Z1105⟩,Z1784,(R Z2643 u116 116)⟩,⟨⟨Z580,Z3818,Z580,Z580⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z1999 71),Z2806⟩,⟨⟨(R u32 Z751 32),Z3919,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1459,Z2201,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3226,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3944,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R Z2270 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3422,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z980,Z4021,Z980,Z980⟩,(R u65 Z1673 65),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z484,Z3623,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4113,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1840,(R u52 Z2664 52)⟩,⟨⟨(R Z632 u69 69),Z3862,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1344 u28 28) u59 59),(R u57 Z2067 57),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3291,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3962,Z876,Z876⟩,(R Z1528 u96 96),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1037 117),Z4041,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1722,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z519,Z3707,Z519,Z519⟩,⟨(R Z1213 u96 96),Z4134,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u117 Z1892 117),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z682 u110 110),Z3881,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1372 u123 123),(R u121 Z2107 121),Z2895⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z909,Z3982,Z909,Z909⟩,Z1549,(R u46 Z2348 46)⟩,⟨⟨Z417,Z3540,Z417,Z417⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,(R u52 Z2595 52)⟩,⟨⟨Z562,Z3759,Z562,Z562⟩,⟨(R u121 Z1255 121),Z4164,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1967 7),(R u117 Z2785 117)⟩,⟨⟨(R u71 Z721 71),Z3905,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u96 96),Z2170,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z945,Z4002,Z945,Z945⟩,(R u32 Z1589 32),Z2401⟩,⟨⟨Z454,Z3578,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4081,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1795,(R u52 Z2648 52)⟩,⟨⟨(R Z601 u5 5),Z3825,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1300,(R u71 Z2004 71),Z2815⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3925,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1466,Z2214,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3234 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3948,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1496 32),(R Z2275 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3432,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,Z4026,Z991,Z991⟩,(R u65 Z1681 65),(R u57 Z2497 57)⟩,⟨⟨Z496,Z3639,Z496,Z496⟩,⟨Z1163,Z4119,Z1163,Z1163⟩,(R Z1849 u116 116),(R u52 Z2673 52)⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1348 u59 59),(R u57 Z2076 57),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3313 u96 96) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z3968,Z884,Z884⟩,(R Z1533 u96 96),(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨(R u1 Z379 1),Z3501,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1045 117),Z4046,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1730,(R u52 Z2554 52)⟩,⟨⟨Z525,Z3715,Z525,Z525⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u46 (R u6 Z1920 6) 46),Z2753⟩,⟨⟨(R u7 Z694 7),Z3885,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R u46 Z2124 46),Z2905⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3333,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z3986,Z921,Z921⟩,Z1571,(R u48 Z2385 48)⟩,⟨⟨Z433,Z3548,Z433,Z433⟩,⟨(R u70 Z1091 70),Z4066,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,Z2610⟩,⟨⟨Z568,Z3764,Z568,Z568⟩,(R u121 Z1261 121),(R u7 Z1977 7),Z2790⟩,⟨⟨(R u71 Z729 71),Z3909,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1450,(R Z2192 u44 44),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z950,Z4008,Z950,Z950⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2422⟩,⟨⟨Z463,Z3593,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4087,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1799,(R u52 Z2652 52)⟩,⟨⟨Z610,Z3831,Z610,Z610⟩,Z1307,(R u48 Z2019 48),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z795 1),Z3931,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),(R Z2221 u123 123),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3199,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),Z3936,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1482 32),Z2257⟩,⟨⟨(R u7 Z296 7),Z3390,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u52 Z961 52),Z4013,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u1 Z1644 1),(R Z2430 u112 112)⟩,⟨⟨Z472,Z3614,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4104,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1827,(R u52 Z2657 52)⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,(R Z1319 u122 122),Z2043,Z2837⟩⟩,⟨⟨⟨Z35,Z3246,Z35,Z35⟩,⟨Z856,Z3955,Z856,Z856⟩,Z1512,Z2313⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3439,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1002 u116 116),Z4032,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1693,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z504,Z3654,Z504,Z504⟩,⟨(R u32 Z1181 32),Z4125,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1879,(R u117 Z2733 117)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3873,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1354,(R u121 Z2093 121),(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z3975,Z895,Z895⟩,(R u32 Z1538 32),(R u46 Z2339 46)⟩,⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,Z2586⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3722,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 Z1232 57),Z4152,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),Z2771⟩,⟨⟨(R u7 Z703 7),Z3898,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,Z2152,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z929,Z3993,Z929,Z929⟩,Z1578,(R u48 Z2392 48)⟩,⟨⟨Z443,Z3568,Z443,Z443⟩,⟨(R u70 Z1100 70),Z4073,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2639⟩,⟨⟨Z577,Z3789,Z577,Z577⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1993 71),Z2796⟩,⟨⟨(R u32 Z745 32),Z3916,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1455,Z2197,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3941,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2264⟩,⟨⟨(R u71 Z302 71),Z3415,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z972 u28 28),Z4017,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u1 Z1656 1),(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨Z478,Z3618,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4110,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1834,(R u52 Z2661 52)⟩,⟨⟨(R Z628 u69 69),Z3859,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1334,(R Z2062 u112 112),Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3959,Z872,Z872⟩,Z1517,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4037,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1716,(R u121 Z2528 121)⟩,⟨⟨Z512,Z3689,Z512,Z512⟩,⟨Z1196,Z4130,Z1196,Z1196⟩,(R u117 Z1886 117),(R u117 Z2742 117)⟩,⟨⟨(R u70 Z670 70),Z3878,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1365,(R u121 Z2102 121),Z2889⟩⟩,⟨⟨⟨Z162,Z3322,Z162,Z162⟩,⟨Z900,Z3979,Z900,Z900⟩,(R u32 Z1543 32),(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨(R u65 Z408 65),Z3521,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,(R Z2592 u122 122)⟩,⟨⟨Z557,Z3749,Z557,Z557⟩,⟨(R u121 Z1249 121),Z4157,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1952 u110 110),(R u117 Z2782 117)⟩,⟨⟨(R u71 Z714 71),Z3902,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1422 u96 96),(R Z2167 u122 122),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3359,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z937,Z3997,Z937,Z937⟩,(R Z1583 u96 96),Z2396⟩,⟨⟨Z450,Z3574,Z450,Z450⟩,⟨Z1110,Z4078,Z1110,Z1110⟩,Z1786,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z590,Z3820,Z590,Z590⟩,Z1296,(R u71 Z2000 71),Z2811⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3920,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1460,Z2203,(R (R Z3103 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3945,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1492 32),(R Z2271 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3424,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z982,Z4022,Z982,Z982⟩,(R u65 Z1675 65),Z2488⟩,⟨⟨Z490,Z3632,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4114,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1843,(R u52 Z2665 52)⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,(R (R Z1345 u28 28) u59 59),(R u57 Z2070 57),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3292,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3965,Z878,Z878⟩,(R Z1529 u96 96),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1039 117),Z4042,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1724,Z2541⟩,⟨⟨Z521,Z3708,Z521,Z521⟩,⟨(R Z1214 u96 96),Z4136,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u117 Z1895 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,(R Z1373 u123 123),(R u121 Z2109 121),Z2899⟩⟩,⟨⟨⟨Z189,Z3327,Z189,Z189⟩,⟨Z913,Z3983,Z913,Z913⟩,Z1550,(R u46 Z2354 46)⟩,⟨⟨Z421,Z3545,Z421,Z421⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1757,(R u52 Z2604 52)⟩,⟨⟨Z563,Z3760,Z563,Z563⟩,⟨(R u121 Z1257 121),Z4165,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1968 7),(R u117 Z2786 117)⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1427 u96 96),Z2183,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z947,Z4003,Z947,Z947⟩,(R u32 Z1590 32),Z2419⟩,⟨⟨Z457,Z3579,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1796,(R u52 Z2649 52)⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1301,Z2005,Z2823⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3926,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1468,(R Z2217 u123 123),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3235 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3949,Z840,Z840⟩,(R u32 Z1497 32),Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3433,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z4028,Z998,Z998⟩,(R u65 Z1682 65),(R u57 Z2502 57)⟩,⟨⟨Z498,Z3641,Z498,Z498⟩,⟨(R u32 Z1168 32),Z4120,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1850 u116 116),(R u117 Z2727 117)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3867,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1349,(R u57 Z2078 57),Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3314 u96 96) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,Z3971,Z886,Z886⟩,Z1534,(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨(R u1 Z382 1),Z3503,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1048 117),Z4047,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1731,(R u52 Z2557 52)⟩,⟨⟨Z526,Z3716,Z526,Z526⟩,⟨(R u57 Z1225 57),Z4147,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u46 (R u6 Z1923 6) 46),Z2764⟩,⟨⟨(R u7 Z695 7),Z3886,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,(R u46 Z2135 46),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3335,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z924,Z3987,Z924,Z924⟩,Z1572,(R u48 Z2387 48)⟩,⟨⟨Z434,Z3550,Z434,Z434⟩,⟨(R u70 Z1093 70),Z4067,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2613⟩,⟨⟨Z569,Z3773,Z569,Z569⟩,Z1263,(R u7 Z1978 7),Z2791⟩,⟨⟨(R u71 Z730 71),Z3910,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1451,(R (R Z2193 u44 44) u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z951,Z4009,Z951,Z951⟩,(R (R u32 Z1611 32) u64 64),Z2424⟩,⟨⟨Z466,Z3596,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4088,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u52 Z1809 52),(R u52 Z2653 52)⟩,⟨⟨Z612,Z3832,Z612,Z612⟩,Z1309,(R u48 Z2022 48),(R u117 Z2833 117)⟩,⟨⟨(R u1 Z798 1),Z3932,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R Z2222 u123 123),(R Z3129 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z809 1),Z3937,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1483 32),Z2258⟩,⟨⟨(R u7 Z297 7),Z3405,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u52 Z964 52),Z4014,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1649 1),(R Z2431 u112 112)⟩,⟨⟨Z473,Z3615,Z473,Z473⟩,⟨(R u71 Z1142 71),Z4106,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1829,(R u52 Z2658 52)⟩,⟨⟨Z622,Z3841,Z622,Z622⟩,(R Z1320 u122 122),Z2049,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3247,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3956,Z860,Z860⟩,Z1513,Z2315⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1003 u116 116),Z4033,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1701,(R u121 Z2522 121)⟩,⟨⟨Z506,Z3656,Z506,Z506⟩,⟨Z1186,Z4126,Z1186,Z1186⟩,(R u117 Z1881 117),(R u117 Z2736 117)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3874,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1356,(R u121 Z2096 121),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3976,Z896,Z896⟩,(R u32 Z1539 32),(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨(R u65 Z402 65),Z3512,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1065 6),Z4053,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1743,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3724,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 Z1234 57),Z4154,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z704 7),Z3899,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,Z2158,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z931,Z3994,Z931,Z931⟩,Z1579,Z2393⟩,⟨⟨Z446,Z3569,Z446,Z446⟩,⟨(R u70 Z1102 70),Z4074,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z578,Z3799,Z578,Z578⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1994 71),Z2797⟩,⟨⟨(R u48 Z746 48),Z3917,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1456,Z2198,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3942,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2265⟩,⟨⟨(R u71 Z303 71),Z3417,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z978,Z4018,Z978,Z978⟩,Z1661,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨Z480,Z3619,Z480,Z480⟩,⟨(R u71 Z1150 71),Z4111,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1836,(R u52 Z2662 52)⟩,⟨⟨(R Z630 u69 69),Z3860,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1339,(R Z2063 u112 112),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3960,Z873,Z873⟩,Z1525,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3462,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z4038,Z1032,Z1032⟩,Z1718,(R u121 Z2529 121)⟩,⟨⟨Z513,Z3690,Z513,Z513⟩,⟨Z1202,Z4131,Z1202,Z1202⟩,Z1889,(R u117 Z2745 117)⟩,⟨⟨(R u70 Z673 70),Z3879,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1370 u123 123),(R u121 Z2104 121),Z2893⟩⟩,⟨⟨⟨Z164,Z3323,Z164,Z164⟩,⟨Z903,Z3980,Z903,Z903⟩,(R u32 Z1544 32),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨(R u65 Z409 65),Z3522,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1073 6),Z4059,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,⟨(R u121 Z1251 121),Z4162,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,(R u117 Z2783 117)⟩,⟨⟨(R u71 Z717 71),Z3903,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u96 96),(R (R Z2168 u110 110) u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3372,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z939,Z3998,Z939,Z939⟩,(R Z1584 u96 96),Z2398⟩,⟨⟨Z451,Z3575,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4079,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1789,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,Z1297,(R u71 Z2002 71),Z2812⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3921,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1462,Z2209,(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3232 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3946,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1493 32),(R Z2272 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3425,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z983,Z4023,Z983,Z983⟩,(R u65 Z1676 65),(R u57 Z2490 57)⟩,⟨⟨Z493,Z3635,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4116,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1846 u116 116),(R u52 Z2666 52)⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1346 u28 28) u59 59),(R u57 Z2072 57),(R u117 Z2847 117)⟩⟩,⟨⟨⟨Z88,Z3295,Z88,Z88⟩,⟨Z880,Z3966,Z880,Z880⟩,(R Z1530 u96 96),(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨(R u1 Z376 1),Z3498,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,Z1725,Z2548⟩,⟨⟨Z522,Z3710,Z522,Z522⟩,⟨Z1216,Z4137,Z1216,Z1216⟩,(R Z1900 u69 69),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3883,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1374 u123 123),Z2112,Z2900⟩⟩,⟨⟨⟨Z190,Z3328,Z190,Z190⟩,⟨Z916,Z3984,Z916,Z916⟩,Z1552,Z2382⟩,⟨⟨Z424,Z3546,Z424,Z424⟩,⟨(R u70 Z1086 70),Z4063,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2606⟩,⟨⟨Z566,Z3762,Z566,Z566⟩,⟨(R u121 Z1258 121),Z4166,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1974 7),(R u117 Z2787 117)⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,Z2188,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z948,Z4004,Z948,Z948⟩,(R u32 Z1601 32),Z2420⟩,⟨⟨Z459,Z3589,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1797,(R u52 Z2650 52)⟩,⟨⟨Z607,Z3829,Z607,Z607⟩,Z1303,Z2011,Z2824⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3927,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1471,(R Z2219 u123 123),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3236 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3950,Z845,Z845⟩,Z1499,(R u46 Z2280 46)⟩,⟨⟨Z315,Z3434,Z315,Z315⟩,⟨(R Z999 u116 116),Z4029,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1684 65),(R u57 Z2503 57)⟩,⟨⟨Z500,Z3645,Z500,Z500⟩,⟨(R u32 Z1172 32),Z4121,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1851 u116 116),(R u117 Z2729 117)⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1350,(R u57 Z2080 57),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3315 u96 96) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3972,Z889,Z889⟩,(R u32 Z1535 32),(R u46 Z2334 46)⟩,⟨⟨(R u1 Z386 1),Z3505,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4048,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,(R Z2566 u58 58)⟩,⟨⟨Z527,Z3718,Z527,Z527⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u46 (R u6 Z1925 6) 46),Z2767⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,(R (R Z2141 u44 44) u58 58),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3337,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z3988,Z925,Z925⟩,Z1573,(R u48 Z2388 48)⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4068,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,(R Z2620 u59 59)⟩,⟨⟨Z574,Z3776,Z574,Z574⟩,Z1269,Z1979,Z2792⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1452,(R (R Z2194 u44 44) u59 59),Z3052⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3385,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z952,Z4010,Z952,Z952⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2425⟩,⟨⟨Z468,Z3598,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u52 Z1818 52),(R u52 Z2654 52)⟩,⟨⟨Z613,Z3833,Z613,Z613⟩,Z1312,(R u48 Z2025 48),(R u117 Z2834 117)⟩,⟨⟨(R u1 Z802 1),Z3933,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1479 u125 125),Z2251,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3206 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3938,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1484 32),Z2259⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3412,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u52 Z967 52),Z4015,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u1 Z1650 1),(R Z2432 u112 112)⟩,⟨⟨Z474,Z3616,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4107,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,(R u52 Z2659 52)⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,(R Z1321 u122 122),(R Z2059 u112 112),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3957,Z863,Z863⟩,Z1514,Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z4034,Z1004,Z1004⟩,Z1707,(R u121 Z2523 121)⟩,⟨⟨Z507,Z3663,Z507,Z507⟩,⟨Z1190,Z4128,Z1190,Z1190⟩,Z1883,(R u117 Z2738 117)⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1360,(R u121 Z2098 121),Z2887⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z897,Z3977,Z897,Z897⟩,(R u32 Z1540 32),(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨(R u65 Z403 65),Z3517,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3735,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1235 57),Z4155,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1947 70),(R u117 Z2780 117)⟩,⟨⟨(R u7 Z706 7),Z3900,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R (R Z2164 u110 110) u122 122),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z933,Z3995,Z933,Z933⟩,(R Z1581 u96 96),Z2394⟩,⟨⟨Z447,Z3570,Z447,Z447⟩,⟨(R u70 Z1103 70),Z4075,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,(R Z1294 u58 58),(R u71 Z1997 71),Z2805⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3918,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1457,Z2200,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3225,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3943,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,Z2269⟩,⟨⟨(R u71 Z308 71),Z3420,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z979,Z4020,Z979,Z979⟩,(R u65 Z1670 65),(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z481,Z3620,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4112,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1838,(R u52 Z2663 52)⟩,⟨⟨(R Z631 u69 69),Z3861,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1343 u28 28),Z2064,(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3961,Z875,Z875⟩,Z1526,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z368,Z3488,Z368,Z368⟩,⟨(R u117 Z1034 117),Z4039,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1721,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z516,Z3696,Z516,Z516⟩,⟨(R Z1210 u96 96),Z4133,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u117 Z1890 117),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1371 u123 123),(R u121 Z2106 121),Z2894⟩⟩,⟨⟨⟨Z187,Z3324,Z187,Z187⟩,⟨Z907,Z3981,Z907,Z907⟩,Z1547,(R u46 Z2346 46)⟩,⟨⟨(R u65 Z411 65),Z3524,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2594⟩,⟨⟨Z561,Z3758,Z561,Z561⟩,⟨(R u121 Z1252 121),Z4163,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R u117 Z2784 117)⟩,⟨⟨(R u71 Z720 71),Z3904,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1424 u96 96),(R (R Z2169 u110 110) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z942,Z4001,Z942,Z942⟩,(R Z1585 u96 96),Z2399⟩,⟨⟨Z453,Z3577,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4080,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1794,(R Z2646 u123 123)⟩,⟨⟨Z599,Z3824,Z599,Z599⟩,Z1298,(R u71 Z2003 71),Z2814⟩,⟨⟨Z766,Z3922,Z766,Z766⟩,Z1465,Z2211,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3233 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3947,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1494 32),(R Z2274 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z985,Z4025,Z985,Z985⟩,(R u65 Z1679 65),(R u57 Z2496 57)⟩,⟨⟨Z495,Z3637,Z495,Z495⟩,⟨Z1158,Z4117,Z1158,Z1158⟩,(R Z1848 u116 116),(R u52 Z2667 52)⟩,⟨⟨(R u6 Z638 6),Z3865,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1347 u28 28) u59 59),(R u57 Z2074 57),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3967,Z882,Z882⟩,(R Z1531 u96 96),(R u48 (R u46 Z2331 46) 48)⟩,⟨⟨(R u1 Z377 1),Z3500,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1043 117),Z4045,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1727,(R u52 Z2553 52)⟩,⟨⟨Z524,Z3713,Z524,Z524⟩,⟨(R u57 Z1220 57),Z4138,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3884,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,Z2117,Z2901⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3331,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z919,Z3985,Z919,Z919⟩,Z1553,(R u48 Z2383 48)⟩,⟨⟨Z431,Z3547,Z431,Z431⟩,⟨(R u70 Z1089 70),Z4065,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2607⟩,⟨⟨Z567,Z3763,Z567,Z567⟩,⟨(R u121 Z1260 121),Z4167,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1976 7),(R u117 Z2788 117)⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1449,(R (R Z2191 u44 44) u59 59),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z949,Z4007,Z949,Z949⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2421⟩,⟨⟨Z460,Z3591,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4086,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1798,(R u52 Z2651 52)⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,Z1306,(R u48 Z2016 48),(R Z2828 u53 53)⟩,⟨⟨Z792,Z3928,Z792,Z792⟩,(R Z1476 u125 125),(R Z2220 u123 123),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3237 u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3951,Z847,Z847⟩,Z1500,(R u46 Z2283 46)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3436,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1000 u116 116),Z4030,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1685 65),(R Z2511 u53 53)⟩,⟨⟨Z501,Z3651,Z501,Z501⟩,⟨(R u32 Z1174 32),Z4122,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1852,(R u117 Z2730 117)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3871,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1351,(R u57 Z2081 57),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3316 u96 96) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3973,Z892,Z892⟩,(R u32 Z1536 32),(R u46 Z2335 46)⟩,⟨⟨Z391,Z3508,Z391,Z391⟩,⟨Z1057,Z4049,Z1057,Z1057⟩,Z1736,Z2573⟩,⟨⟨Z528,Z3719,Z528,Z528⟩,⟨(R u57 Z1229 57),Z4150,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2768⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,Z2145,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z926,Z3991,Z926,Z926⟩,Z1575,(R u48 Z2389 48)⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4070,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2632⟩,⟨⟨Z575,Z3778,Z575,Z575⟩,Z1286,(R u71 Z1988 71),Z2793⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,Z1453,(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3386,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z957,Z4011,Z957,Z957⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2427⟩,⟨⟨Z469,Z3602,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4102,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1821 u44 44),(R u52 Z2655 52)⟩,⟨⟨Z616,Z3835,Z616,Z616⟩,(R Z1317 u122 122),(R u48 Z2028 48),(R u117 Z2835 117)⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),Z2252,(R u46 Z3178 46)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471394 ok2471394)
