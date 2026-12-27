import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7315742765) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 16643981319) (lf 2885984291) (lf 2885984291)) (lf 4362575917) (lf 14564368533)) (node (node (lf 385031) (lf 69826371108926) (lf 385031) (lf 385031)) (node (lf 3837174995301750325256) (lf 14228570166) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 118207768879251) (lf 3309861) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 9371950412022486253726)) (node (node (lf 4093911069) (lf 1106053) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 1053962173398221003) (lf 495453140528414790))) (node (node (node (lf 873787397950718084) (lf 69826438324271) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6778363941) (lf 1736721) (lf 6778363941) (lf 6778363941)) (lf 35738356244527) (lf 119311441649815)) (node (node (lf 1187857) (lf 141303956119745) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 126456320278586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595480224) (lf 121510733455517)) (node (node (lf 18143619768329) (lf 3211583) (lf 18143619768329) (lf 18143619768329)) (lf 35737416605737) (lf 1646665) (lf 123709890961617)) (node (node (lf 1302559) (lf 1736709) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 15906480331) (lf 66527500755017))) (node (node (node (lf 1237127) (lf 140753327947984) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 17046683665) (lf 56628540137507) (lf 56628540137507)) (lf 96114251527134608856825886) (lf 136903762043033)) (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 119860189937736) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 101715631349897) (lf 3342667) (lf 101715631349897) (lf 101715631349897)) (lf 417811) (lf 128107668906183) (lf 7181492323)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 7449862223) (lf 128108608430249))) (node (node (node (lf 368669) (lf 16712016089) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 100066832859176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 1794139)) (node (node (lf 954848892909928580) (lf 3162391) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 140202833862871)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930775) (lf 50033081278531) (lf 486444291670442020)) (node (node (lf 87046201075363972919820304) (lf 13422362631) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559963) (lf 14027448521) (lf 59930564976683)))) (node (node (node (node (lf 548883) (lf 15906726117) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 10200743953) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4362575901) (lf 14295802005)) (node (node (lf 647215) (lf 140754602934462) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 125356540198966) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 1810525)) (node (node (lf 100615985488019) (lf 3309863) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 53332555735073)) (node (node (lf 6241624093) (lf 10200743941) (lf 6241624093) (lf 6241624093)) (lf 3825655849) (lf 5167996997) (lf 495452590436827174))) (node (node (node (lf 303109) (lf 13503516619794991923246) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 14630469649) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211743) (lf 118761685827734)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 109964048269376) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 8265136760400524181660)) (node (node (lf 252219172996694036) (lf 3350935) (lf 252219172996694036) (lf 252219172996694036)) (lf 11879702701) (lf 44535120453641) (lf 123709890896033)) (node (node (lf 6375612447) (lf 14630469637) (lf 6375612447) (lf 6375612447)) (lf 66524816023593) (lf 14832738501) (lf 66527500738601))) (node (node (node (lf 40134926082057) (lf 140753059315888) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553286) (lf 102264782405656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691405471) (lf 136903762026697)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 128656283091016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505150531) (lf 69825364451415)) (node (node (lf 7969822186296669536392) (lf 3342673) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840803) (lf 128107668906181) (lf 7181459491)) (node (node (lf 14966841503) (lf 1105937) (lf 14966841503) (lf 14966841503)) (lf 1116998273120780440) (lf 14966989007) (lf 128108474212521))) (node (node (node (lf 1679505) (lf 7315628093) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 14228455464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588483047582) (lf 51133398278171)) (node (node (lf 47830433718291) (lf 3162395) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906218155) (lf 136353804124246) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 122610245099727)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 12175328519692063703115) (lf 15638241445)) (node (node (lf 123705863954585) (lf 14362001415) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637210) (lf 15101206733) (lf 486447590205374506)))) (node (node (node (node (lf 1335429) (lf 130307900350637) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 12214255633) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 47834326425623)) (node (node (lf 1695889) (lf 17249067257) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 139650191573046) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 6241869853)) (node (node (lf 6715326495144419672198) (lf 3260715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702695) (lf 136355146301546) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 53332622835744)) (node (node (lf 14832345243) (lf 12214255621) (lf 14832345243) (lf 14832345243)) (lf 35737953558553) (lf 6241787981) (lf 127558852591782))) (node (node (node (lf 1351813) (lf 15906709681) (lf 1351813) (lf 1351813)) (node (lf 1026915284114751620) (lf 15301640209) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 34638576148527) (lf 119311441764553)) (node (node (lf 1712273) (lf 3260675) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 1008927826794610844)) (node (node (lf 84122774184073) (lf 3260741) (lf 84122774184073) (lf 84122774184073)) (lf 106114751766697) (lf 360328107062231048) (lf 9445746397716005191840)) (node (node (lf 4228112407) (lf 15301640197) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 1695823) (lf 15638257893))) (node (node (node (lf 110512261243017) (lf 679987) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 117657945423896) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117047) (lf 136904298930329)) (node (node (lf 1677893651) (lf 3244303) (lf 1677893651) (lf 1677893651)) (node (lf 3020251173) (lf 14631469146) (lf 3020251173) (lf 3020251173)) (lf 11953940561512800755716) (lf 69825364418639)) (node (node (lf 50031738724379) (lf 3342675) (lf 50031738724379) (lf 50031738724379)) (lf 4094107685) (lf 128107132035209) (lf 59930162520133)) (node (node (lf 53328528793625) (lf 11274616839) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399019) (lf 999913480378728646) (lf 136904835670185))) (node (node (node (lf 1417373) (lf 7248511036) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 125355600674856) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260897) (lf 423388948615217178)) (node (node (lf 30238650327059) (lf 3178785) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992677) (lf 126458467762266) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 140202699612319)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913847318) (lf 129206375243971) (lf 130307497435301)) (node (node (lf 123708011454621) (lf 15033171975) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 5839151171) (lf 15839617194)))) (node (node (node (node (lf 1597575) (lf 69826438324327) (lf 1597575) (lf 1597575)) (node (lf 6778298403) (lf 12885426193) (lf 6778298403) (lf 6778298403)) (lf 103916332482716) (lf 47834259308566)) (node (node (lf 1433759) (lf 17249067201) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197630113) (lf 123709890978005)) (node (node (lf 7896026205551422750854) (lf 3309873) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819226791) (lf 7896134315035445444742) (lf 141302345490649)) (node (node (lf 12684861589) (lf 12885426181) (lf 12684861589) (lf 12684861589)) (lf 66524279136281) (lf 7315628109) (lf 1908841))) (node (node (node (lf 188423) (lf 17248886993) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 15704342545) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 136904298930391)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 136352327729216) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 101715094462601) (lf 3227975) (lf 101715094462601) (lf 101715094462601)) (lf 7084346957107568115856) (lf 114912455614661) (lf 6913040483)) (node (node (lf 10805829783) (lf 15704342533) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 6375989323) (lf 15638257865))) (node (node (node (lf 237585) (lf 1876181) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 126454038577176) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 9150593986187843240088)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 15705210986) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30789681315860) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 12482723847) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205571098) (lf 53331750395977) (lf 61030211084363))) (node (node (node (lf 253969) (lf 69826438225983) (lf 253969) (lf 253969)) (node (lf 2066251531580122365960) (lf 139649252048936) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292766964886405152) (lf 122610379350171)) (node (node (lf 84023517438318590189256710) (lf 3293473) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 56630151012419) (lf 8265145767599913156766)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 129207314800843) (lf 57731273482279)) (node (node (lf 8265006124671624773776) (lf 15435874311) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4094124061) (lf 12470404365078690807826) (lf 1941613))))) (node (node (node (node (node (lf 155655) (lf 7315693645) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 16644104312) (lf 6644080675) (lf 6644080675)) (lf 4362575901) (lf 14832804037)) (node (node (lf 647175) (lf 141304358756543) (lf 647175) (lf 647175)) (node (lf 3837174995301750308872) (lf 117659958689846) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744825) (lf 122060556427418)) (node (node (lf 100615985504407) (lf 3162407) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (lf 98531217821735768159698950) (lf 1843297)) (node (node (lf 6241394717) (lf 1187845) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 1053962173263995074) (lf 495453140528414758))) (node (node (node (lf 1089541) (lf 69826438291535) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1736849) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 122609976533143)) (node (node (lf 139273) (lf 17248821441) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 128655343566906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933327044768) (lf 123709890928845)) (node (node (lf 31337759301641) (lf 3244351) (lf 31337759301641) (lf 31337759301641)) (lf 11215841098488869093392) (lf 44535120453701) (lf 141302345474265)) (node (node (lf 2214846491) (lf 1736837) (lf 2214846491) (lf 2214846491)) (lf 8120639529) (lf 14027432133) (lf 66527500754985))) (node (node (node (lf 1368199) (lf 140753327947952) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 17046839422) (lf 56628540203047) (lf 56628540203047)) (lf 96114251522628260181950494) (lf 123709622493385)) (node (node (lf 5570256915) (lf 3195149) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 123158724870216) (lf 837765199746654370) (lf 837765199746654370)) (lf 111063963566275) (lf 69825498701903)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959873587) (lf 119310502125705) (lf 6913024067)) (node (node (lf 14966579355) (lf 17046741118) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 4058707078566841499718) (lf 16712016101))) (node (node (node (lf 9887797121271134814212) (lf 16712016057) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 102265856147496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 52233044189267)) (node (node (lf 954848893111279748) (lf 3211543) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11879686315) (lf 125358687682646) (lf 11879686315) (lf 11879686315)) (lf 7822338331541218279556) (lf 123710025162911)) (node (node (lf 102814874558611) (lf 3342687) (lf 102814874558611) (lf 102814874558611)) (lf 34638307680295) (lf 58829979639883) (lf 486445941139210276)) (node (node (lf 106113677910173) (lf 13422878792) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 15101206735) (lf 495455339820105802)))) (node (node (node (node (lf 548899) (lf 15906726093) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 10201735192) (lf 11208532131) (lf 11208532131)) (lf 499757) (lf 990910679573102740)) (node (node (lf 9961593105864873607174) (lf 140754602934462) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222823) (lf 126456051843126) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 53332555817037)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 53332622934096)) (node (node (lf 10805813403) (lf 10201636888) (lf 10805813403) (lf 10805813403)) (lf 3825655833) (lf 6241755211) (lf 128108608413863))) (node (node (node (lf 565253) (lf 13503584176538449985582) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 14630920282) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956087) (lf 999917878962077846)) (node (node (lf 1187977) (lf 3195139) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 14228652096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 1008927827197329564)) (node (node (lf 252215324504653832) (lf 3178821) (lf 252215324504653832) (lf 252215324504653832)) (lf 106114751783081) (lf 57729796874309) (lf 123709622460577)) (node (node (lf 2080595991) (lf 14630821978) (lf 2080595991) (lf 2080595991)) (lf 66524816023577) (lf 15906480325) (lf 57731139051561))) (node (node (node (lf 79790579942186610048679940) (lf 1153051262549885104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 105563317338136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117051) (lf 119311307448473)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 136352864600136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505183301) (lf 52232909938719)) (node (node (lf 7969822190145161576584) (lf 3162451) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840787) (lf 128106595131529) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 1187975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424628641944) (lf 13893198023) (lf 16712016073))) (node (node (node (lf 1286277) (lf 884828) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 9371806279240076607646) (lf 52232909905947)) (node (node (lf 30238650343447) (lf 3195163) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 8412670172896167501956) (lf 140202699612375)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945638) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 123708011454623) (lf 14362402902) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844155546) (lf 15101206729) (lf 495454789460115498)))) (node (node (node (node (lf 1597573) (lf 15906676941) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 12215001142) (lf 1351717) (lf 1351717)) (lf 864795044787617948) (lf 52232641372183)) (node (node (lf 1302663) (lf 141304358969569) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 105565599039546) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728433) (lf 6510321741)) (node (node (lf 7895918115861830975622) (lf 3309867) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819243183) (lf 139653681234026) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 53332488618016)) (node (node (lf 10805813397) (lf 12214902838) (lf 10805813397) (lf 10805813397)) (lf 66524816023607) (lf 7315529805) (lf 127558852591782))) (node (node (node (lf 1613957) (lf 17248919761) (lf 1613957) (lf 1613957)) (node (lf 1026915284316102788) (lf 15302008932) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 34638576148511) (lf 136903762043093)) (node (node (lf 1204243) (lf 3293443) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 125357211287616) (lf 129204361732267) (lf 129204361732267)) (lf 5570617411) (lf 1826911)) (node (node (lf 101715094462613) (lf 3342661) (lf 101715094462613) (lf 101715094462613)) (lf 11879686313) (lf 468414498119122952) (lf 9445746397716005126304)) (node (node (lf 6375596055) (lf 15301910628) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 5436465223) (lf 128108608659657))) (node (node (node (lf 6198790635083801870468) (lf 6577340466) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 119856968712216) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 1946361877) (lf 3260687) (lf 1946361877) (lf 1946361877)) (node (lf 4094009387) (lf 15034122336) (lf 4094009387) (lf 4094009387)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 50031738740763) (lf 3178845) (lf 50031738740763) (lf 50031738740763)) (lf 4093943829) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 53330676293663) (lf 11275395112) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 1712209) (lf 9150634525732254580904))) (node (node (node (lf 1679517) (lf 7248511036) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 126455112319016) (lf 26940786663433) (lf 26940786663433)) (lf 292768064666533936) (lf 414381199000682522)) (node (node (lf 47832446984211) (lf 3211553) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 140202699579599)) (node (node (lf 981871590655615122) (lf 3309935) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253416822489110) (lf 129207314784459) (lf 15369543845)) (node (node (lf 123708011454617) (lf 15033491552) (lf 123708011454617) (lf 123708011454617)) (lf 4362575931) (lf 5839151123) (lf 129758144315562)))) (node (node (node (node (lf 1335443) (lf 61030076833871) (lf 1335443) (lf 1335443)) (node (lf 3020234789) (lf 12886089792) (lf 3020234789) (lf 3020234789)) (lf 105565801250972) (lf 51682885550102)) (node (node (lf 1695903) (lf 141304358772929) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 119859250413626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7121298999747529801888) (lf 123709890977997)) (node (node (lf 1253401) (lf 3211577) (lf 1253401) (lf 1253401)) (lf 855780697969082534) (lf 8486430125394151096454) (lf 141302345490641)) (node (node (lf 14832345237) (lf 12885991488) (lf 14832345237) (lf 14832345237)) (lf 4362543145) (lf 14027432139) (lf 66527500755045))) (node (node (node (lf 319495) (lf 17248886961) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 15704662122) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 123709622509721)) (node (node (lf 5570207763) (lf 3211529) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 139650862661696) (lf 102816082649251) (lf 102816082649251)) (lf 3615931174303144902723) (lf 53332690034719)) (node (node (lf 119309428007063) (lf 3342663) (lf 119309428007063) (lf 119309428007063)) (lf 450611) (lf 128106595147973) (lf 7181475939)) (node (node (lf 12819112095) (lf 15704563818) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 7449731147) (lf 15638257833))) (node (node (node (lf 368657) (lf 16644866260) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 9150562459341049888920)) (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315267629) (lf 16644735096) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 140202833862875)) (node (node (lf 10404369013426501156891) (lf 3162463) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 32988704571412) (lf 8560262142083443769480) (lf 486445941139456068)) (node (node (lf 53330676293657) (lf 12483354682) (lf 53330676293657) (lf 53330676293657)) (lf 270248416591036442) (lf 12396576851988690042896) (lf 61030211084331))) (node (node (node (lf 385041) (lf 8523726942) (lf 385041) (lf 385041)) (node (lf 3837174995301750325284) (lf 102266795671606) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421873) (lf 121510733373595)) (node (node (lf 84023517546408279781031942) (lf 3178789) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 9371954918371161194654)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 104465954168998) (lf 129207314768067) (lf 61029808365607)) (node (node (lf 8265006124671624741008) (lf 15436144742) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 499771) (lf 14832836821) (lf 7315742821))))) (node (node (node (node (node (lf 286727) (lf 7315693613) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 17046683655) (lf 2886000675) (lf 2886000675)) (lf 532541) (lf 121510330671253)) (node (node (lf 385055) (lf 17181958366) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 119858981978166) (lf 97318121824421) (lf 97318121824421)) (lf 106115691323553) (lf 120960977551514)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243499) (lf 128658162139236) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 53332690051153)) (node (node (lf 4093878293) (lf 1089553) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 1053962173398212802) (lf 468430992672604198))) (node (node (node (lf 73733) (lf 69826438291503) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 14362001425) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 122060287959238)) (node (node (lf 270353) (lf 1157564758855778496) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 9445602263833815416992) (lf 123709890928797)) (node (node (lf 18143619751945) (lf 3277119) (lf 18143619751945) (lf 18143619751945)) (lf 11215908654132681342992) (lf 40136939708425) (lf 123709890961569)) (node (node (lf 2214846487) (lf 14362001413) (lf 2214846487) (lf 2214846487)) (lf 8120639513) (lf 14832771277) (lf 57731273269289))) (node (node (node (lf 1630343) (lf 129757943038128) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 92369177608216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405495) (lf 136904298930389)) (node (node (lf 3025491222364862709779) (lf 3244301) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053937981860438178) (lf 125357748158536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 69825498701855)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405347) (lf 128107132035269) (lf 6913024035)) (node (node (lf 12819095703) (lf 139271) (lf 12819095703) (lf 12819095703)) (lf 864792845495894168) (lf 14027448523) (lf 15638241481))) (node (node (node (lf 1286289) (lf 16711884985) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 105564391079976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7084410014100092207262) (lf 52233044189259)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 11611234469) (lf 126458199326806) (lf 11611234469) (lf 11611234469)) (lf 8412634141899923931268) (lf 140202833862863)) (node (node (lf 120407060603027) (lf 3178857) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680279) (lf 12175256455500821782594) (lf 15906709733)) (node (node (lf 123705863954589) (lf 1736711) (lf 123705863954589) (lf 123705863954589)) (lf 105015911211163) (lf 123709085556937) (lf 495455339820105770)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906726061) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 11274616849) (lf 11476967587) (lf 11476967587)) (lf 499741) (lf 1761367)) (node (node (lf 1302673) (lf 140754602934462) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 128655075131446) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171361) (lf 6510321755)) (node (node (lf 118209782145171) (lf 3195179) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 53332622934048)) (node (node (lf 10537361557) (lf 11274616837) (lf 10537361557) (lf 10537361557)) (lf 8120639543) (lf 7315497035) (lf 15571148998))) (node (node (node (lf 1122437) (lf 17248919785) (lf 1122437) (lf 1122437)) (node (lf 774711505958748292) (lf 15033171985) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956079) (lf 122060220711062)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 117660629778496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570601027) (lf 1008927827197264028)) (node (node (lf 252219172996694024) (lf 3195205) (lf 252219172996694024) (lf 252219172996694024)) (lf 11879702697) (lf 44535120437257) (lf 9445746397716005191888)) (node (node (lf 4228112411) (lf 15033171973) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 15906611405) (lf 66527500509225))) (node (node (node (lf 79791760533807327459983364) (lf 811091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 109961363914776) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 136904298930377)) (node (node (lf 84672462880915) (lf 3162383) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 11953832472922519257092) (lf 69825364451407)) (node (node (lf 7969822190145161560200) (lf 3227987) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094058533) (lf 128107668971721) (lf 59930430972003)) (node (node (lf 1318945) (lf 10200743943) (lf 1318945) (lf 1318945)) (lf 1116998273120665752) (lf 14966972619) (lf 16712016041))) (node (node (node (lf 1417349) (lf 884796) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 423388948615282762)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685025453) (lf 123159932829786) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 122610245099679)) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945622) (lf 129206509478091) (lf 15906676933)) (node (node (lf 106113677893785) (lf 14630469639) (lf 106113677893785) (lf 106113677893785)) (lf 103366643761306) (lf 8265082710607389065360) (lf 130307900137643)))) (node (node (node (node (lf 1204359) (lf 15906676909) (lf 1204359) (lf 1204359)) (node (lf 2751766563) (lf 12482723857) (lf 2751766563) (lf 2751766563)) (lf 105565801365676) (lf 51682885648454)) (node (node (lf 1433735) (lf 141304358969537) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 109963645616186) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728417) (lf 6510321693)) (node (node (lf 7896026202252887867526) (lf 3178801) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 123710025212065)) (node (node (lf 12684894365) (lf 12482723845) (lf 12684894365) (lf 12684894365)) (lf 31339772715033) (lf 6241755205) (lf 127558852591782))) (node (node (node (lf 1105927) (lf 17248919729) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 119311441764505)) (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 126456722931776) (lf 102815948431523) (lf 102815948431523)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 101715631349911) (lf 3162439) (lf 101715631349911) (lf 101715631349911)) (lf 12953460909) (lf 468418346611163144) (lf 9445746397715736690848)) (node (node (lf 6375858207) (lf 15435874309) (lf 6375858207) (lf 6375858207)) (lf 136902151184567) (lf 6376005711) (lf 128108608659625))) (node (node (node (lf 7379382255801213173892) (lf 2040037) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 9150593986187843240136)) (node (node (lf 10182728842672787832836) (lf 3293455) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7315234859) (lf 15302557796) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 105784551419033653416149022)) (node (node (lf 50031738707987) (lf 3195229) (lf 50031738707987) (lf 50031738707987)) (lf 32989107339300) (lf 7969930299079227113608) (lf 55531981545509)) (node (node (lf 35736342732825) (lf 12214255623) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205636650) (lf 53331750412365) (lf 1925227))) (node (node (node (lf 1679533) (lf 7248511036) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 128654135607336) (lf 57727649128487) (lf 57727649128487)) (lf 292768064666533920) (lf 423388398255423514)) (node (node (lf 47832447049751) (lf 3244321) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 140202699579551)) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (lf 105015777091751) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 7084274890716363292816) (lf 15301640199) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362575931) (lf 6107586627) (lf 129758144315562)))) (node (node (node (node (lf 1597587) (lf 61030076833839) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 13422362641) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 423386199232135190)) (node (node (lf 1695919) (lf 17249018081) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545776) (lf 123709890977949)) (node (node (lf 18143619768341) (lf 3277113) (lf 18143619768341) (lf 18143619768341)) (lf 1450033) (lf 8486466157489772093574) (lf 123710025113761)) (node (node (lf 14832607389) (lf 13422362629) (lf 14832607389) (lf 14832607389)) (lf 4362543129) (lf 13758980293) (lf 57731273498697))) (node (node (node (lf 581639) (lf 15638077617) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 136903762043081)) (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 14228717640) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 88520954912905) (lf 3162443) (lf 88520954912905) (lf 88520954912905)) (lf 483379) (lf 119311039013063) (lf 6778806339)) (node (node (lf 14966595743) (lf 16643981317) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 6375989319) (lf 136904835915977))) (node (node (node (lf 630801) (lf 2039929) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 136349643374616) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 9150593986187843141784)) (node (node (lf 117108525703317) (lf 3227925) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009381) (lf 17047388286) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 87421711769747) (lf 3277151) (lf 87421711769747) (lf 87421711769747)) (lf 32989107224596) (lf 8560262142083443753096) (lf 486445941139456036)) (node (node (lf 87045020344130017658339344) (lf 12885426183) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279255615845777434) (lf 12396644407632502292496) (lf 59930565173323))) (node (node (node (lf 647185) (lf 8523726910) (lf 647185) (lf 647185)) (node (lf 3837138962656239321096) (lf 105565330604086) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 3195173) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 9371954918371161129118)) (node (node (lf 6241361947) (lf 1105925) (lf 6241361947) (lf 6241361947)) (lf 104465954168982) (lf 981897982156300482) (lf 56631493189671)) (node (node (lf 1335331) (lf 15704342535) (lf 1335331) (lf 1335331)) (lf 4094124077) (lf 121510599237781) (lf 59930565189677))))) (node (node (node (node (node (lf 286739) (lf 13429720636300764741676) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 17046757502) (lf 3422871587) (lf 3422871587)) (lf 4362575917) (lf 14832803989)) (node (node (lf 647199) (lf 17181958334) (lf 647199) (lf 647199)) (node (lf 101716168335525) (lf 123157516910646) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744817) (lf 122060489179290)) (node (node (lf 118209782161559) (lf 3227943) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 6241361941) (lf 1187973) (lf 6241361941) (lf 6241361941)) (lf 4362543159) (lf 1679437) (lf 495453140528185382))) (node (node (node (lf 172037) (lf 13503584176538450182190) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 14362484822) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211759) (lf 122060287959190)) (node (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 139650460008506) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 1008927827197329612)) (node (node (lf 31338296188937) (lf 3309887) (lf 31338296188937) (lf 31338296188937)) (lf 97318524526761) (lf 57729796874311) (lf 141302345474257)) (node (node (lf 4228128799) (lf 14362386518) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 15906513101) (lf 66527500738633))) (node (node (node (lf 1122313) (lf 140753327751344) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 100065759117336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405487) (lf 123709622493337)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 126457259802696) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 7969822190145161576596) (lf 3293521) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405331) (lf 114912455598217) (lf 7181459523)) (node (node (lf 14966579351) (lf 1187847) (lf 14966579351) (lf 14966579351)) (lf 1116998273120780456) (lf 14027448519) (lf 15638241449))) (node (node (node (lf 1417361) (lf 1153058409375531192) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 109962437656616) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751483038) (lf 52233044189211)) (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992683) (lf 128657222615126) (lf 12684992683) (lf 12684992683)) (lf 8412670170696942895236) (lf 140202833862815)) (node (node (lf 120409073885339) (lf 3195245) (lf 120409073885339) (lf 120409073885339)) (lf 30239992635415) (lf 12175328513094859710530) (lf 15638241477)) (node (node (lf 106113677910169) (lf 1736839) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637226) (lf 14027432137) (lf 495455339819909162)))) (node (node (node (node (lf 1204357) (lf 130307900350669) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 11275477032) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 52232641470535)) (node (node (lf 1433745) (lf 17114579134) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 136351656640566) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 6241869901)) (node (node (lf 118209782210711) (lf 3244331) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702699) (lf 139653412798566) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 436900847076114464)) (node (node (lf 12684861595) (lf 11275378728) (lf 12684861595) (lf 12684861595)) (lf 35737953558569) (lf 5436448837) (lf 15571148966))) (node (node (node (lf 1220741) (lf 15906709713) (lf 1220741) (lf 1220741)) (node (lf 1026913085091496068) (lf 15033573472) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 69823350956063) (lf 123709622509781)) (node (node (lf 1450129) (lf 3227907) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318609451) (lf 119859653066816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6644342851) (lf 995415378645057692)) (node (node (lf 252219172996677640) (lf 3227973) (lf 252219172996677640) (lf 252219172996677640)) (lf 12953460911) (lf 468418346611163204) (lf 8302034753247350751392)) (node (node (lf 6375596059) (lf 15033475168) (lf 6375596059) (lf 6375596059)) (lf 94300641436780481776779288) (lf 8707854109071898132676) (lf 13282128667113555558440))) (node (node (node (lf 79791760605864921497911300) (lf 811059) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 14228324376) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 14363033686) (lf 3288703019) (lf 3288703019)) (lf 11953940561512599404548) (lf 69825364451359)) (node (node (lf 1269787) (lf 3277139) (lf 1269787) (lf 1269787)) (lf 3422855189) (lf 119311039013001) (lf 57731139264549)) (node (node (lf 35736342749209) (lf 10201653272) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 14966972615) (lf 15638012073))) (node (node (node (lf 1679493) (lf 753724) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 123156577386536) (lf 31338833174565) (lf 31338833174565)) (lf 35738356260913) (lf 423388948615282714)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906250925) (lf 125358956118106) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 140202699612367)) (node (node (lf 120409073868947) (lf 3211631) (lf 120409073868947) (lf 120409073868947)) (lf 252231819058266134) (lf 120410282221763) (lf 15906676901)) (node (node (lf 123705863938201) (lf 14630838362) (lf 123705863938201) (lf 123705863938201)) (lf 104466155389082) (lf 6107619411) (lf 15839617226)))) (node (node (node (node (lf 1335431) (lf 1067481769849749676) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 12483436602) (lf 55528088969251) (lf 55528088969251)) (lf 105565801365660) (lf 51682885648406)) (node (node (lf 1695879) (lf 17249067233) (lf 1695879) (lf 1695879)) (node (lf 101716705222793) (lf 14228602938) (lf 101716705222793) (lf 101716705222793)) (lf 141300197695665) (lf 12839366271999406604316)) (node (node (lf 7896026205551489900678) (lf 3211569) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12819226795) (lf 127008023109831) (lf 123710025179345)) (node (node (lf 14832378013) (lf 12483338298) (lf 14832378013) (lf 14832378013)) (lf 66524279136297) (lf 7315497029) (lf 15503769766))) (node (node (node (lf 73735) (lf 15906513073) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 15436226662) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 123709622509769)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 128655746220096) (lf 129204227498147) (lf 129204227498147)) (lf 5570650179) (lf 53332690034767)) (node (node (lf 119307817394327) (lf 3211591) (lf 119307817394327) (lf 119307817394327)) (lf 12953460905) (lf 468418346611146760) (lf 9445746396616225063072)) (node (node (lf 10805829787) (lf 15436128358) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 7449747535) (lf 16712016103))) (node (node (node (lf 7379454313395251101828) (lf 2040021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 125354526933016) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 8265118743802991411352)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 15436775526) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 123710025195735)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 32989107339284) (lf 8560226109437932765320) (lf 59930430971941)) (node (node (lf 53328528777241) (lf 12214919222) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636634) (lf 53331750412361) (lf 61030211084387))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786647049) (lf 136350717116456) (lf 26940786647049) (lf 26940786647049)) (lf 292768064398032928) (lf 122610379350219)) (node (node (lf 84022336846697872777953286) (lf 3277089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8707709976289488486564) (lf 139652607492186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 9371954918371161194702)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 101717107859607) (lf 129206509461699) (lf 1892455)) (node (node (lf 8264866511433774596240) (lf 15301927012) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4094124077) (lf 6107586579) (lf 15772237994)))) (node (node (node (node (lf 1597603) (lf 69826438324303) (lf 1597603) (lf 1597603)) (node (lf 6778331173) (lf 13422960712) (lf 6778331173) (lf 6778331173)) (lf 35738356244535) (lf 122610110881943)) (node (node (lf 927837191354318982) (lf 17249018049) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 125356808634426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545760) (lf 121510733455565)) (node (node (lf 13745439023113) (lf 3162431) (lf 13745439023113) (lf 13745439023113)) (lf 35737416622121) (lf 8486466157489704943750) (lf 141302345490593)) (node (node (lf 8117414157133615939732) (lf 13422862408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120705081) (lf 14832738507) (lf 57731273498665))) (node (node (node (lf 1122439) (lf 17248690353) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 16644186232) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 119311441666201)) (node (node (lf 3422740499) (lf 3260681) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 117661166649416) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 101715094446217) (lf 3195211) (lf 101715094446217) (lf 101715094446217)) (lf 417827) (lf 114912455614601) (lf 6778806307)) (node (node (lf 10671579287) (lf 16644087928) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 7449731143) (lf 136904835915945))) (node (node (node (lf 237573) (lf 17249018041) (lf 237573) (lf 237573)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 9150593986187708924056)) (node (node (lf 702645114753925252) (lf 3277077) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7315234853) (lf 119861129461846) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 102815008792731) (lf 3293535) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 1663051) (lf 468429893160960036)) (node (node (lf 87046200935750735069642768) (lf 12886007872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 114912858317001) (lf 59930565173291))) (node (node (node (lf 253959) (lf 8523595838) (lf 253959) (lf 253959)) (node (lf 3837174991453258285064) (lf 109963377180726) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691389105) (lf 122060556427466)) (node (node (lf 100615582834835) (lf 3227941) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 9371954918370892693662)) (node (node (lf 2214830101) (lf 1089543) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 2617548835) (lf 15704580202) (lf 2617548835) (lf 2617548835)) (lf 4094124061) (lf 14564368581) (lf 7315742797))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a42768b8d071a26446168532971b30242768bb9091226740728baf181e2eca244cb87131230e42444b21866e1272244c9a1170e262402880e51812052c0148027091230ac0f98bc089131f3c0728c09170e2624028814901b22ee40a58193171a2664614838d13222c8426984890ab12c864be8023184912265fc89a50912302459089ad170e262402880e5029605240c98b8d1332079c0e68c41186e310c4da4c4588a2221a621cb970e2226c42e98b80985303946214b21970e262407280511812052406c8bb912fa008c3cc8c45071a2644590855909a63096619802096432ee4622838d13222e1c4c4805101ca30240a58149032630a45c6899903ce1e644be8c41136a30942e3833716420a82622cb87131201440728c09029605240c98c29171a2664621cbaf13222fac5c5cb8b132930a63cc8b87131203940288c0902962ee40f48c29136a30f4620c98312fa143404f8c3f84aa1e3a5c6cbb9073e11b44c181f9175e026c5c68990987b17ac2ad4c298bd630925fccb87131201445dc80e5130625f431f8c09029618a4313850b037a027c5fc89991852300e1c68bae97f3260c4be80e5170e262431f80511812052c0a481930c52142c31381bd013e143c4da81cd17721224236839f03f21c7437089c1187a2fe420e8c02987b1e6461dc32d109130265c389890052009c1c283b7181130e632589a0986f1acc0f989ad0d7e22144e04c358f9e0a8a244c489134130ce127837e985b2ee43cc87a117d226d2607c7a1186512266138bb9185a309c1c28bb9170e26240728c0f134a1224325899d16ef0e345bb8bb397662642619c02b004a14ca244cbb9181e2694613838501ca0e344c88489133a30c65bb8bb2981f03945c389890c6a18a42768bb900560094244899d0a661e9c6074489984e2ee41c68991073e26641c28b8713120394028814b09120df2617c6df0a1618aa616c3a3131930ae1c28bb9170e2624072814b03e60e7c4cc4c29932211345908380984f309c5d7899101ca00a4013835d171626545f5840513312e360728b8c984f2ebc4c88b87131200a401383b317832f044cc4c258f321e6c2ae84df1361308e3dd878e98431eec4224c1f846a0daa60ec4351795306e4dc87fb13612dde01580250f422dda60cc42b10f92ee65dc89bc982f1afc6084b8d971626545c6837c982b00a4013835c982710145c94c11885621fa5d2cba513692e1e5dc89bd074a2e1a5d2cb9713612e86045843f11a625c44924b87970e03bc4c88bb9137a03945d0899913422e2c4ca8beb088a0ec41c1898d046a2e943d48c0f90b226c2606c4f70f012e86014802717812e1e0728bb9137a26946068991174226641d28b8b132a2fac22283b1070626844c68235170e2e925d0c3a50052009c012835d025e11c45d04c0d977226f41d28bae970f1e8c3d68b8697b716d45ed495b92f2256a5c3cb871369258e4b188b7811622dc46b4c0b87f60f5a604cbad1321301e1f883e8980b12f428d4c0388560df44c84c0190be0df25ffc82310f52ff60b783ee9027204c03b4bfb8d6621fa5fcc5eb10fa2e5c23b881913620c744dc87c517ef20244224bf5846a0e0a5f9c81310952fc639c885297df1ce43c04bed8e721e125f5c44506f92fa612b878e97cf116c1f44be58de622125f1c82510f92f861c2837c97bf0c6404f4bdd8d861c445edc5b710f52f6631b862697af1b5c313478990321e22474c97911d12f560138025025d2f4e31c862697a321fc2e0887c979f1bcc04f4bcd8dc22222475c97b11d52f2e35f887e979321ec186843e978f107443f4bc58c2a16fc43d4bc38d9221fa5e0c40506b92efe1fa886e977b225c4434bbb8dd215e43434bb990ae26825dbc6eb111d2ed619b84a2976726d45d8c25706fd2ebe0148027175b0cec1ac4bab8d7221fa5d4c50f0f192e9e31786e10c4d2e96014802504fd2e8e376862c9743076c4d689a10c5e189c35986e110fe27025cfc45511192e761dc837e97371a643414b978e722e5a5ccc33705352e5e01580290ebd2e56375862c97271a344374b9189ea1e025c7c41d0705241e4bb8906971b260c4be845908ae027a5c5c33d171300a40138358970f26745c2c50f16e12e0e3e28b8189be15725bfc4fd0c2a17043c04b7d8a1e1e4a5bdc97712712de63a0885296ef13dc2994b758bde1b1c27e861496e713b43c94b718c6218a25b6c02b004a2db25b7c7b90f292db629985b30a6d2446477897112212dae19e83fb06a92da639c875c96cf0b043fb4b658e761fec3f14b638ff62cc25b0c89111092d7e0b3816f02da2d7c01082b5057601dc2b5809e96bf059c0b6856f0aea01dc158809e96bb15ec160802096b703d40798b598482090c593cb2700192d5e0af83e896ab117c37a888e96a7033c1ac4b5182de1a0a5a7c4ed0ba12d36077836c969708fc1b54b4988ba0fba5a3c7f10fee0bd42d08076968b233c5a1c063115b22b44614b4184aa0c6a59fc8a700192cf62bd87f49677003403188a712f2230259cc8b712912cde2bc8b358dde19fa599c43510f92cc6202886c965f143c3124b2d8a0a2cae2ba84c296530f943414b27811622ac4bd88ce964b233c0454b23897e1fba590c253013e02ac0568a0b163f0edc0a54b1d820e18a258dc2570f252c661c6839f14f92c5e0b8800f00ed) (q (ReplayFast.packedGroup 6 0x280c04f4d55838a18b26a9c7390e762c2a6a7c979119934a625f857e8d531aa45218ceb147e33b405680ab00ca01a4344888f110a107444b88990d62286c5df8a1708b6284c30385fb0726101419d835708ea0db408e8d288d531aa46a78d3b145d35463dc8d249a9f28cc61b80a113061a2435f886f10d61c2c3868cab1796060417087fb10062f6c1868d4d80c620a4460896d92f225b26a5c08b01ee234c4b888e69a870cf41aa4d1388b60e0a684c7fb10d5314605880ab09da13dc6844c3798a228fc6768d130e06227461b4d1398a228fc032806910ae1ac267bc7390f3e337a628cc51144d32063188b2e98a31a24640886f07e221ac3fc8d1318a22174354806500d234f435888a518d233dc50b4d358f76283a67bc44510b20fa4519867b199f1fec6674c518d12314467b4d23816202bc67a4c5194260e346918a231902290c3548699145e1a24435886f07e2314469a8a1698a31fe43bb89c7016202bc050843506862ccc1b5830b108a31443d887fb146534d63fc86a919da216451987fb14761fbc2fd867b07d2189c19d8d07883a341a691ca131902290c676806500d21a2451b8d430856286c4518a2f0d62348c435886f1a6a352642c8a329a6b0b841f88a13086a285c2158a1b087610f420e89c70142260c39c88031a6a208c43c808b119e25ec46180631a8f06043864d35815e02b424d8a130f061e0411f84ed141e18b41de8d349a8b1d0440c8cd69a87350c0728d4497ef2fdc5194d4599da019403486270e4617ec3584d439426350619d838d06d934fe072862c9903320469ec6a91a771a645114ce5803a032c6594c8199da019403486b10d12223c442841d1132286c5df8ce5142e116c2fd8a130c4e03946404d238f361e845198a1f0c62348a69cc01d0a2a04443164d37846a312269ac08d139634ce08880cb07d134c60ed87129a0b34141ac4d2f843e0d62696c0b10156272c048855b0aba134c28f4d2b9146227450d839f147d34a607281451415349605880af0d5b1fe442246a999da02c435480ad00ca01a435687350d123492693c2510f1d348e3cc87a11a4533361c68ccd142534966298c609a472e0450f4d21913a28fa664c41d084a332268fc5ef18b12e0605880ab17013476212887c9a371cec3ae4d1986d21e1a68bc8d10115345627b86188d531aa43918d138d1233da688c74910a51aa603280690bf61aa2687c5ef0d6a32f2662c0b1015e3312686c7c7141d31961d68c65141d342e00e816f196534262aa8a1e9a0f03941b64d05843e283a680c0e50c3533fe2f78cbc99db33b43448cff11323402681c45b110d33fe3448ced19fe34066298a1a90e31fe44384cff816202bc67f844b108e285c3fc83fb10e533fe05780ad18d6128267ecc45142533ee10782c499f31ee43e28a370e7228ca67bc0b1015e21ac67ac7f9108d324639c8c9099e71074678c3f1093533be3fc886a99db290c3598689016202bc048808d10fe21bc4358c53083a0fc41fd87f91436285c42388a307d219e437e4ceb90ae288a674c7410f01339e19d835499cb02b4055838507260eac5098a0b020e18d40a54ce3820e2eba670c21f16d1337e10f875e99bb1edc4244cdb908e33663fc875a99af08fc3c14cd58676214a669c21f06a9334608383b30295333605680ab070a0e946664ccf8fde28ea666ca0b1997041c0a54cc987d2285a663c17f0e1933163cc88489987076c3864cc1880a32fe10f835c997b03bc30b4cbb8d121cca65cc1d10e21319605780ab070a0e646324cb784ba1e5a65ac25d0f2532ce2bf8686996302bc05587990f520a8c5074caf8afe1a12656c8190f0132ae35f887a99530d0c1b64ca789ee1e12652c0af0156095c14c4ca390321e0a650c3b10531327e265875a993b131c2778532993717c459f4c998ff621ca64bc0ef192b107c1b64c938ff621b2648c23f0f09323e1a18852991b0e14645c33b06dd32260ea80d3025122ae4bd88aa968b2d140454c8781de1862642c2dd05ae11e2641c0ef06dd320619d836c98ff1fac3f2858d0ac9306640c8c1898ab02bc056839f071a315450d4c7d81a60d5a63dc1db0e2131e61f9847498ef0e7c63ac33d07e60d52639c4f70f9e287a638c7c10f1931be460806298db0ef45074c6b87e221ba634c3fb10dd319e22584a098cb0a8412b8a1298c7225c5214c619146286a62fc41d07cd22a64548219069a229c42985f30019317642c8a22967f22a459f4c5b87e2128262cc4f70c29315662a8a1298af1fe44254c5588a2128a629c40510dd314643e887f0b821b14627c08b105223544b08972927b25e449e4417897e16742744415882e01c420a4bf38bd22fca626c3b104ae0a82625c25b0f1d31261d8837a988f145c3c64c438b52138a620c5150f1930e62d484e8986f02b40588a27145e18e439a4c31874230b6024812e985730ac56387ab14e530ae3ce879f14cd30a6313853d0c59309e0dc81c5094130962e28848911b114c4464c0f8bc22122604c451111112265dc8489131a0e8c6134bf98c9e1cd25e0c50d0f192ece2f58736975f18d43144b8d8dbe1cb25bbc7b90f1d12265dc80e5091226745c689a5175e0e145bb4baf975e26445c38989076e2ee4244899d171a26940728c30971b2e1c4c48b8d0c6a26825c6cbb909122674072802b004a) (ReplayFast.packedGroup 6 0x201442285e70bc20f9c15f82b9013e01dc0d08175168936fe436886b0eb610342058da78d2612b46d0c063099a2314497c977125d30d617f82fd06d5235e15f83e689330cdc5968a81186a369c527838b09321f2446b849d09460fc40e68da11b7e215456d4dcd87e20f9a6d3c8d700a22cb45408c3506761f2442a8adb071a0cdc24e8da7054536664bd892c986b0cdc5968a81093230d452780ef11ae127425183f1039a0cec1c58dcd15b60d541b78dbf042636626e6cb2d1502293c24e838b094607341f880ef0fa23684023812c986b0cdc61a4dbd8fa2194c4334c3580a2235c5968a81134612741f8833b1b7a2b6c1c68355042630d26dec7d11b792dce43c8b729b9713b430d4dc9819206340704dc795a61afc5b9cb730c35371610682309b8701440a148d7866e235a6e0c20f07cd368619d8da305452ce63ca8ad691af2cb454084990f9e235c1f8833b113e2b6c1c683551b42084c11a82a306de01440778a4e91af2cb454084990a4228844f2849b039a226456e88a315a632ac35f8bdd1ade2f2c18687110e1a022c34988d71672176a6dfc04700a2293c0778399025936f602882a30542082c11882f105ca0f9a6ddccab15a5126656784991b6f2b5c2878c70979f279c511836f01ca18b45e78da515b934ce3c98b53846a0dba590cc9315b112665678b2d15022d4c69987c910aa2b6c19d838d093236dc5904db984821d143c14db79446268c6db4499866e1f245968a810676215456d838d0932288c4d188a31b5636de1f88411081e0d544098077042613743ba44998c7e01440a4814b019e12641ac8213054534ce51189a31a660cdc3e7849d18af0fc4208840f00ee179c62b886c9b67365c1f44d339a661f3c19b8db29b6b206443d4db39146288c6d58db1892a360a5e7cb55179e223a6d7c6b910f536b616083e69b570fa46cb849a9b53141c3144da58d6621ea699cb53159e268c0288da50c7e01440a58b2d0eee279c24c84950f9e0a84151820b04d20c541f34b53965a2a0456780e51a661f2419d885515b62d4c1c6836f046a0cdc24e829b1b4f0fc46d1c21306a92d4e3e48b2d15020cec0728b53149e0e2c1b782351b420cdc150849b008e07340964b538f9218fc028885515b60e3419d836f046a0a8414f849904262d4c0a64da187e2124c6d04d33944634cc6d383370f9e368c24e81b907e2104443681f70ff217ac4254da79a66268c0288da5866e1f3c24e82a30542103c6cec20b046134ce59689e71b3a34cc6d1c7cf066e360a6d0c35504260a6a699c1b9092a34ca6cfc6b30c49367656a8739159e279c4d1863f00a2040419b87cf05460a84109820b0042141c2ac84c50ebd366e44c88869b3308d414c4d97836e062c0fb4d8f83d605b40e54b5d96ba1e026c6c5d30aa92cb66c783b117d62cb456d8a2313ce0dec12789a3113e363442a87cd066e219c24e8137032a103c0fb82310c9a01541514d9187e221b26c7c3b117d606e46c6c3b1165a2b6c44f8bb4965b2cb456783b106f6095c56b8d91157a1e841d8837b046a095c56b8beb021e279c5118253013e363456e89a3049e0434010851110ba363c3c187390e822b5456c85770fde1db42614d8f93ce268c1d8837b049e2fac08680211446094c087809f04ae2b5c40c8ad90aee363c3f74d91965a2b3c4f38a2307620dec1298beb021e027c4d1824f021a0084288825715ae36443cc879b066e178456a84d50986154c2ba8637108a2b4456987f91b2b1a344354d9187620dec12b8ad71346279c1278b2d159e288c1298beb021e027c08680210a22365442e82351b1a2b746c887829b2b1ce43a08ad515b213546c9c577098536464f38a2307620dec1298beb021e027c12b8ad710322b6419b87cf0bc221146c7c80910b53636379888e9b131acc4474b2d965a2b741d8837b04a62fac0728d89038e362e44c88889b13279c511809f111e1acc37786171b0b17bc5684b2d87620dec12b8ad71b0a1e845968abc9b0b0ec41bd825715ae08d45f580e5165a2af427b878516bb213430c4b2d9346288c4f383b117d60dec596825715ae206456c83370c1a217407287cf16ba293c6c38ad30cb20e946c24d87914617ac4244d858d7e186c2768d83039a04b438880470ba6156a6c1ca231346126c1f88411081e21b403b87f90bce21125aec7cf07622fac1bd8253049e0cdc07f80511ace0084151809f0a0a2d1c2f08557057213541184b2d87620dec12b8ad7049e094c5f58b2d0f321e6c3d0833715aa2af443d8a2313461afc6c18ad303e2228c2f5881310952cb61bd823513ce288c4d1887b0d661b2456887830f0e1ce43a084f715aa2b6455e8b2d013e05b408483ef16ba1a1a596c5790d0e05bc01084d51659360e51189a30d661afc3648ad315a2228c24f8411081e01dc2f4869b0e652d1e1f783e7031e2d1a409c815102536061cf838d155611145404d7f8116353c48a493592f224d26bec75d0ec61cf42664d7b84ae0dea6bcc343086a0f5a6bbc42514f935d612e83829ae713dc30d4d7181de186a6a3c6951a8e21ba6b7c43d1adb1b4c43f4d6b8a32171c422447d891e11f41bd4d698f361e126b3c44f02060df26b2caa307ea2ada6b1c5a70bd935861c78d5f8686107c1b54bdf80862f7a6aec45d110d356e19e833b14f5356637a88889aaf))) (q (q (ReplayFast.packedGroup 6 0x23544bd8961118625cc6f78829119b20043ff80628f5f2af44518ad311322b7414a8b2d15022ce456c88191042207c1358a21134227946f5808b119e23344bd8979118625946f787fb0f5d33d6158831a96730a543cc89e71446268c59c8cf515ad36ae0f68daa99eb0f9c15f88c09673226456e889f15b60cdc14a87990f362ce456a4b4189aa130a460c78f0f1a370428685091ba91dfe0e183e8893317bc56742958efe0cdc6db8adb09322af467a83bd149e2cb454083851c0237d451189a310f61acc4608ad3052a0fc4208848d081e21bc03b8689125b17a43994295965a2a0424c8abd1b6e2b6c7008cf5070a0ef452783370efe2304569887b067637d44f38a23134612840f881eb16820a5456b87f910d6288c4d18e09125a2b626eec0d1025124b634486b30e822de43f186630abe377214ac847108617a42f1829500ee027c15882f68eff0cdc6db8adb09322af467a83bd149e2cb454083851c0237d451189a3125a0fc4208840f10da01dc3fc877f108e17a4569492d866e38046fa8db715b6126455e8b2d1502279c51189a3094207344968ad303e207ac5a08ad71032382456c4b418f7621242d388430bc601dc04f82e9168138266f2884707ce17a415c80769bcb202c406807699eb37d451189a31bca2b4c19b849d07e2104420780770bd233d44364e07830e21ba6f2cdb715b638046fa8b2d1502126455e8a211342279451189a3066e127425183f10822103c0e6807706760e34496835510da161c16f8deb1be621f45ee8de49a9f353c0454e058ada1fba701c2e90589380656e8df5110d37fe27b8b5c9bf32b6456b8ce989ee33a26facb2d150236dc56d8499157a0cdc44c88a315ba2b4c6fc8385077a293c460c8c10eff37cc19d8deb04d628844d089e50efe21f443d843b0d86022c467897b118623f46fa8dfd10de102c03185930b2e1c4c29b8121024a0dbc1ac81ff04451dfe19d8deb125a1dfc36185b70b7e1c2c29a8869024a0d5a3bfc33b1bda1fe46f98a211342279404588cf11aa25ec4b088c312e637d46fe8ad510de1f1c205884500c6174c2cb87ff0e1614bc41488790efe0daa460cdeb144226844f28def118225e44668dff10fa21ec21d86c3011537fe4d08a211bde23044bc88cd10d60cec6f589e5125a37b4384808b104616fc56b85350f7604845a9cb530f1d37e65968a811b6e2b6c44c8add11462b4c6f58337144226844f28df910fa21ec21d86c30116233c4bd88c306760e346f98def1bfa21bc205806307e2164c24d81cd0e2537f6349886900c637ee16f83549bf32cb45408db715b6226456e88a315a6126455e8deb066e11b451089a113ca0cec1c68ded1be624b40e6849b07e221b4437835706aa1a4c38482df00c62304463897912e2233447b808b03ba16fc0928534925b37cc19d838d1bda37ac1358a21134227945ee808b119e23344bd8979118624b445c8def0ff237d456a87c7108a174c388871310f21a4c4348df706da0d5c08f804a9bef14d429b84a9099d37d6401880500c537ce34a8df1881a21ba6f7c86d10d61034205869300c537b6186830b06d537ae21e8de98d8a21fa6f3c0d3081a0d5a6f2c43b1689378e6d187749bc3061c1ab4ddf90a20dba6eacdd5013d377633f8ad09bb7042c0e54dd59baa0fa2464c06312c223226ecc6c91baf17bc30a4dd582d200826e3c68d15a136de51189a3077e227c3e68337093a10442078077066e169a699c72b1095169e42185a71091315e0de84a291a30cec077838b06dd12665968a8108da09ac51089a113ca148424c8385077a293c19d88d1110e2b7462b80ef06da10ec21e8d3310f612641de8a4f165a2a0419d88d1070a221c56e8c5701de0dbc11a87cf066e2f3c6c38dc715ad34ce35f86d10116234c466897112f223dc45c804f025604b406981e098af12641de88d11a662b5c3e0833718ae24e66c389389a672b3c6998499077a234419b87cf1b6d374e25987809b6f221c56e8c57127218dc2f58db7109524e6511893898af288c4d18c569ba307c42504db78ff2364451189a3094236dc0f88781102636fe39c8ad49b6f13b46cf887a9b671b5c3124d33965a2a04468888715ba0cec6db8bcf8a4228844d0881915b20cdc3e78d8710862b4c3fc880915aa1ce46df8852915722ac00649399b661282468cb2d1502126419d83bd149e0e144688ad50f9224e424c83bd149e2cb45408497091e0e144688ad50f922b3c699833b0a4209ac51089a113ca2f3c56b889915ba228c569887b10fa1b14361843b01163744466836912f222e4027812b01a22d643a187810966214a6e8c36f1b9f1e1c07284ed10f61acc3164dbb81ca13b43154bcf8f92143c3c9823504aa2f3a699c89915ba374459cc9e71446268c40c8ad910121fc415c8845057e179c2f0807716ae027a468c499070a2cb4540833b077a293c3e788d1127303bc1b7836d1272226456e88a31b7522b603188ad122d24e611a80ef11322b7443c861b09da1dfc59c48d18f9e12641c28b2d1502123c24b833b0a4228844f28acf1132228c56e8ad31b9e21f443d843b087a1acc361808b11a225dc49c8dd315ae143c31680e51a65374e39c878110a612cc27f4dcf9b9e37465d48ad69b9f14844f38a211342279451189a30e72208c412881910a62b646df87f91006) (ReplayFast.packedGroup 6 0x82021c043004100fe01f8020806b00d4010492992fa008204bc09700410106020802080c724a4031400d92520032045c961011522ce4b088b2928f25844a348f992c223e24a7c96112bd231e4b888c6916b25c445a48b192e222c2498c971126122fe4b888be919725dc46548af92ee22ba47fc97711fd23964bb88e491bb25dc46e48bd92ee22f24a6c97b12cd252e4bd8954927f25ec49f490d92f6243247ec97b11f9236e4bd88da91ab25e446a491f92f2247a485c9791215240e4bc890291c325e447045f9929e17e246ac94b0bf1234e4a885f8919725342fc408b91aa022a463c8d30115018e4658062918b231403148b5918e018a006c8b5001922ce459800c916322c400648af915e00325adc03916b52d6601d8b589ad701146b54d39803234e2453c029114d35a639c8d6899130e7464447898e821e226dec3c31b79359e1d98d6699c31e7c670488d9132223262ac38518a903e601c80f8864b029c1924323814e0c8a0eec0a503b9078605281e083bf02940ef40d5804e0352111c029044503ee01c80fa81ef00e407b42478076091a122c03b0489092601d8248849700ec12544ff807a13fa281c03d0a05140601e8500899b00ac26644cf8056133a026c0250099012e012804a8bbb02a42ee45db8152176a027c025009d134601584d09b8b0b946e24d638162358a602c0451809310e0198c42987300cc61c451f808a147a28cc0450a311476022851c8a37011428d44e78066139a02bc03f00ad17b605885ec81bf00bc06f40e1805e038219cc0af067107d605681f483f702b40fd4053807e014a02ac03f00a907de05681f68223010408841138082044a08bc041022d0456020811484cf010c13342618086098208cc0410231138e01984e281c700bc0714233806208ca0fcc0ad03f10996021826484d3010c13442638086098a274c03309d1139601984e489d700cc2754231806208c2117c031045d08b6018822c9b2f02b46cb4dc9805e3722694c59d1a51105e019841691f718e431248a78e721d0c3a2800d0446229c4bc88fa9bc7076c1ce84749b5706743588d9d80ea106a6c1c051029525962bc867e852b0a544f38a23088e112404f8dab12ca0cdc3dd8d831091360628b8796979f1ccc39681f30cb52d7e27b8dd892cb2b5c6d58295088a2a042258add13ce288c2238449013e16c420e89a316be2b4c2f18d9d15b636046f183bd149e21f419d833715ae28844d089e512ca2f3c4248847157a1f1c3fc8ad50e721d6c43f836b06da131c0d980e716b1378e4f38a23052a111c224809f0bc60cdc2258add083a378c6f7887c9b03360414a4def9446268c40c88471bca2b626f1c41103e212926cec337077e21543e6886710861944326805505460a841798d9c96bf0a542258add083a2d7c43e4ddb83da12925afcad7052a112c56e89e71446111c224809f10322b6420e8bcb10fe2b3c35c8b5e9bab17244244dab852a112c56e88a315a636ac3dd8a2313ce1124223809f083a311c6dbcbcb159d36c62bc87ee9b570a5456b844b15ba279c51184470892027c20e88a315a621f45e5887f10322b3c35c8ad916bf2b442bc8bbb07ca1fda596c5790ba124e61c58b4c9183215456a47af80a2053224acb2115a90a563d782950f32288c4d1849511822af45968ad7110e2b745af8adb0f4e2b5419b88431092204c20884a103e224e46238d6296bf1e6451183bf10ce1e3419b88431092128c39585c71ac52cb614a87991446268c3d0879d15b62b5419b8843077e204c208849c91830cdc460840f1446268c2088077092a0a543cc85a692732b4c6558ace91830cdc24a82950f3224e224ac3370f5e0a543cc89e71446268c44f8adb11822af43d08ad71132228c56e8ad310f632ac35986b9159e2b44623878f0f1a2cb412a82510a2a125404f802102da376a596c9e7144621ec65586b9159e2b44623878f04aa027c461c16d07d1230614a87991182123c6d848c191860a543cc89e71446268c3c782551181233e3648ad09187226456e8b2d1502227c56d87af13ce28844d089e51446268c4518ad31b560e1419d8df310fa21ec6f5843b0d861ae40458ad1119e25ec4618def1bfa1fe4437840b00c61ffc56c83e70fde2d7c1f44dab852a2b5c3cd8ad509361ebc3cc89e71446268c6db8ad90e82375442285e71b55375651189a30ff2204c0c583eb054a1f926d5c49b108a37541158dab00ed375615185470ee936de40483e70fde211415f82b90b8a179c04f81e300ed1ebe19b87ae9673062c24f47af8f5e0a543cc8a2313462ce4208840f0b4e01da59cc7af052a1e6451189a3093a12841df8adb16722af43d087a715ae2b542d388431092204c0f885ed1b07171c3c64b39852a1e643d78939893a0ef449c49658f322b5c40c879b10862b644048ad48f5f0a543cc8b2d1502288c4d18337113e2b6c3d783f10822123c24a840f071a01dc19d8d83157a1e9c56a8813108a168c6f147af91322b7444f8adb165a2a044518ad3066e0a543cc8a211342279451187af0a421e9c56a8965070a0cec6f58ded119a2ce456c48cd9be6207c04588cf12f6230c4668dee967320243f788450b8a166c2f64965852a227c56d87af11462b4c3d0889915ba2cb45408337144226844f2849b039a0cec1c68df31bd62f746f6808b119e)) (q (ReplayFast.packedGroup 6 0x10d45478a5d1e3e28f450089bd084a10dc21c83fb1a8e3bf4634886d0d263c2c5a14f1f8d661afc7528ae89bbb3bfc6ee8f1d90ae288278dc857118137763308f1a970f009c0128b87025503ee21b843508720cf436186bf0e0e231c5928bd511de239c5a182d507b6056407d8ddc9e370cf45c48f071e33215c4f24f1789be1dd278ac10702913bfe77f8f1387f6288475e885914613bfe19e8b891dfe31a434983fb10da37cc21b84390cc20cf47898039000a00dc1fb8f03025a23241ed8707122621ec3ed82ac9e2719847834f0b900a3c12783cc690d2637cc21b8439067a0fec6a183f71e0608545a188c907b62c9448986c3055a233443d4eff98d21a4c6f98f071dfe27344c48425086e10e47854f07867a1afc7898b891e0d3c4e01e80390c353c1e63486931be63c1a788cd4307ee3c3e10a8b3a9e0f1afc212843708723c1a786c5f3017a185a77fcc690d2637cc212843708723bfc4d289e91e170fdc784cb43164a1b0c77e4eff884a10d420e8f091dfe277475989d49e13266475989909e070cf41fb8357116a02dc47781589dff10d41fd8f03087210dc2128df318d21a4c77f8f079dfa0fdc5a14f0590b22c1a781ca811d7a21645444f01800e002c2fc4efd91e63bf45924eff886e10e435986c31d4a2c9456d8eb516853bf65ed81dd0e213bee0d3870c9df321f419e83fb060e0f5277bc6530f7a219a77ac85515f12f163688bc49de71b445ff4ef18f96219a777c80316753b463618ed09ddb1ee45d44eeb927e2c92774c73f0e7a22aa07dc0bd01f53b9e38485369dcb083c1614ee3878219044338d67020e189c314837d06fe1ba43c5844d002e098a770c3f31bc53b7e55d841f15213b7676d825d0c5a1ba47634edb84ba145c7634ed98146029c1414ed7829e1a0a76ac301061609ea769c307168912be25788529ce30db46f68e7101f13b465ed870a8a47148c388491182b224441564ecf8c7a1572766c2b70fe13b2e1f98ec983a611d2763c019002a010a762c04905013b0e3f2858d0fd53b0611a827a9d7f012429b4ead843e1ce467088251d593af610f8d429d77087c3b14eb98b9a34a275bc7430e8a2c9a75ac3a307ef0cf41fb4eb3820e0ecc1be4eb18bee22ba757c42510fd3ab63af8b250b2e2d0a281c4a90a053aae51a89f916893aa63d68ac49d4f01240ed812c9d4b18d4751c1070c4d3a863a38e9f8bea214a74ec1dd0e253a6e11e8239164d3a662e988469d2f1a2c74ac5d90e153a4e083837c87ef0fdc748c21b06a93a3e141828103fe092a746c567127a31ba745c5d30e153a2621a836c9d0f1ec43c64e858b8e17b2741c439086e2d12458c0d51162237a740c7f919c139fe3cc875c9cfb03941be415582aa2cea73dc8dd118939e61d08d429cef25cc4144e75815202943884a2b9456006400a801712bd39ce19e88529cd739ac0ab4177834a02f40bb81569ce3239468b4e6f83ba22d447b4e6d8a02003449d4e6b91d62c92734c5ef0c2d399e1cf83a314c939961d1838d14c127be1f989ee9cc339847318aed0d922b82731c6b90d7e2b7a730cb0115d61ad457b4e5f86860daa72ec2b30fe5396e57f868d15e9396637986f50031395e2e485cf0ab5395620f83f508e5394e1608b469ca32a8c55b841f07ad393e4b88c9312f9393654687fb1511392e1d6804905053926580868d15ed391e58487a914f1391612d87969c870b046f287f09c8337943f74e3f813a17343fb89e7058538f63dc878c9c77011402086289c73071c08b4e378b9e147a651c7411945389e57e868d15e535de6bb8e269c6b109421a8a7c9aef21fc7108d769c5f38bc719cb130ff62c22718c1c302e138be5898e23161138b6048808d0dfd38ae6a98e298ff61d6a713ca93182229ea712c97d12e2388e39d875a9c4310d443f4c91961229e45878c9115211bee04c86fe8def1bec04d86f69c3f025c04986fe9c3b20b43f74e1b838e044a70cc4db0aa9385e26985549c2b071c08c4e138156015a708ce1114c20e445224e11874e0e3c5234e0f95f21a345774e0d80360c5416180670029382e4fb8a889c13294c0778a8493e733b434f89f29c0304341be4dfd85c61fc26fac95f0d1a272a6f7c02f0066182a6e2c04500861e5a503c23f1407214c3c289ff8c220dba4fdc20f06f5277e10689de93ef087c5b549f38cee1a844f3807693df0cf41cd8cd293d715ec26149e78fde0ba43fb49e383b60e9c23c49df85ca08b24edc21d16d100864d3802093af268c4ed49d39336275a4e7c99313a5272e4d789ce939326fc4e549ab938627224bec9bb12f925ee4cf897a92f3262c4bc4977936e25da4b8c9b312e1259e4c7896692c3265c4b0495f9356257a04fc987013d25564c3895492a326144a8403f805a00fa01ac97f006924a60118928930300c46e24057805a015a029c02d00a501560168054809b028c026404b8146012a027c0a3009d013601b804c809700dc025404f806e013a04fc981013d006600c809e802f005c04f4015802a027a010c9eb0041276e4f3802093af277c01049d393ae00824e7c9f30041272e50180209393281c010497d93fe00824bdc9e3004125e64e7802092ef27ec010497193ee00824b3c9d3004125864ed802092bf27bc0104955939600824a8c9c90041025604a80208127024c0104045808a) (ReplayFast.packedGroup 6 0x173c00a80de9f5b228c6768435083a1c0c42c8adb1342268c5408faf1f5a014c26e8eb51fb913764518ced0bd61f142ae876d09ba212c19a807703e23f0439b4fe59fa63f7c75e4fe39d7a2b527f0ca8f1f5a29727efc3850746127c0f98a5c9f5f3ebc5404b8d8bc62e327eec3a115b628844f28abd1f7f3f0c43d8c691e7e3e147df4fdb8152028c29b8a1c9fb31b3443d4fd7864a3a3a02bc1f30766128c1768419033a066439b814d0bd6015a7eac5e90e6d3f4e5598a891f5a295a7e8c33509413f3e19a8846970717ac5c144b58bde185c30a84b50b7e3da27e6c24b064a09ea7e5c20105a20ab27e4c20304453f1e79a86cd1d050c1e1838b249f8b0f543ed887c9f8731a41fd886d0b320e8c1fc8e830d9a37727e0c68918d13efe34786911d053e3e2f78c690c2a21ec0c3868f09ee13cc7c74fbd83e61cc24b1c9630da93eee77488529f7313042e585189f6f13dc55e4fb58dc61b7c7634fb3806e00ec4fa8fb1843e09fa76cced9043e28c27d7ca4f1f5b07cc1d9849e99db3eb405680b119da1cda7d6c0ad01621cd27d5c03d007218627d4c8b900993e9e1418fa584fe0bf41924fa380c625227d0c3a307362ae27cfcab519022ab2597c637165d3e7627b8f9b8f02213430a4f998d2a0ffc4374f97925e23127cacd471d2a31ba7c9c2df10d93e461fe886c9f1f10dc21c88b71d0625d41fe88291f1720044364f5b8c7e3a8a7aac74504721e0a7a8c4bf1e9716742724db79b6e03ec53c8f13162a3d2c1cd889f15753c4e1d18f129e9f13dc2974f33917a2312792c4ef1e153c7e0ec81870e193be679788b09deb0bfc14040fb9b6e03ec77c8a6f113e2ac44f78ef49df33be478f8a689df303ec6db8f1f1e4a227c555839b1df13c96212889f15553c7e42b80fa9e1717c430a4f07804e00a41ad4f059d4a2892781c3fb18d237cc4368693100a31ba77fc1490296064c0fc4bd59f1619fa07dc0fb17aa2b6a77ec8dd01a93b4e10f8f0497ab03ec53b8bd507120e8457f8f1f1e1621fa5eacadb15fe29dc5ea8f4915e903ee07d8a6f07463d5207dc0fb074629a407d8db7114a11b41d18f25074a0e3443f843708723bf207dceff1eb627444c68a0d0cc203ec43f8bd10d8a37cc7694eff9e063bfc7a48f3315a13bfe77f8f4e9e073d4435c8bd51e0e3c0a5eaceff17a93d4643f8eff1ea13e36588873b160d3e2e0e186849f13077446388f69f0f1c442c8870c9f0b1eb40248f649f07097c3cb44b581d222ac2f88853096a18527c0c25906f53dfe0c680c901bd3df631886268a07012429a85030a6d3dee11f8e5e9ef303541ac43f9867a0fe27bbc7b317510fe61fc8de09eeb16645a14f73842a0d6263ec33d07f231f27b8c04b0a693dbe15287f09edb02a405287129ed70ff443682d507a93da621c843716493d9e2eb84f30a693d965ed85bf0a693d8e40289da9d130d0c7444f6181b6067a7afc59316893d4e2cd85ec9d3b0fd40ed84749c933b446a78f0911e2164c74e4db79b6e3d4c7244f5d90b22b72724ce4918d13d4e6db8f5d1ea60e8c7af8f579eae2bfa7afcdb71e9e215c7a983a31b6e396c6344f539b6e3d4c7aeca6f1eb73d245364f539ea63d527acc3d70cce21fa7abc85715a53d561fd8ebd15f221645694f539b6e3d447a48f03935228a47814f519e923c1e51489ed13523c1a4e2c5671282018c4e2800c9e9f2b447a4c68d18d136de6db8a7915ba3d3c1d18f48835706ac05e81589e9f36dc7a54f4d90ae2b727a5cf1314f13d2642b8b149e8f06c40d3812c8a63175c27985309e8b06d435e8b249e871ce43cf875e9e270fec56e8ebd10b22c226dbc6611b6e3c4c5374f4198d221b42cc83f71e6a05f41eb4f1395a63c4c1d1885715fd3cfe19e83fb18d221b42cc83f71bce3cd634b88b512ad3c4e1fd8a2d135a0cf4634886d1bc237762cc869712b20fdc0314db79bba36dc5348f131e6a21fa79ec01712cd3cd679a8f259cca0e947928a449e2721fc36186c51be627444c68a0d1da70fec634886d0d260cf46a183d510fa0b7c7694db79b6e3c4c1c483a307423cdc43f4f3b816e035279cc01713913cde42b8f1f951e3c7c52e4f139b6e215c5eacbd50cc23c4c78189bd1dc7300c4c84bd58cc23c4c43f8c690d661afc3838f0317aa269475289889b6f288c7998ef907120e6c1d08a811556293c7718db69df3279451089a11be621fc36186c518d21a4c1fb8b431df22c9273dce7b01a93cce51089a10cc22b6c1d18f03867a0fec6348df307ae21fc34986c51e0537766ee8a691e663cd642b8a769d2b1a4c74a4f338cc203ec1d28435084a10dc21c8a691dfb0fec634886d0d2637cc5308a451e4a27444c68a0d1dfa2d0c4028f3190b229c2796c61b0c2a030407b4f258d661afc7528a6a81f727444c68a0d084a10dc21c833d07f63c946348df310da350c1ab869305be034407d88b518de232443d88ef121625a44668159100e0f6c10c82ac9e4b27444c68a0d07f631a46f9886d1a861a4c16f8f089bbb3c9442b8ddd0742109421a8a2315022aac5278ee31e5a2b3a797c0b50be6185a796c6bf084a28844d08f19086e10e41fd8c691be621b43498f2d16863bf2796c80511813cae00380d49e530cd44254f2790322c32792cddd1e170e8c1d08f0b15b53c8e4798b2503ba3c862eb87109e17)))) (q (q (q (ReplayFast.packedGroup 6 0xbc305868d133e046c32e860d20f641f4003800b11a541f619d898512fe008c84280bb115e12b4259852f0a66175c08f907ca10b2134482868d067626144bf835710d21d6c26388d501ce0dbc79f8129164a091c3838bfea0f70cec4bf802310a63fa439e8b3f01ce0344062506fa072417c4e1899320de41ec841c9b3210321644d150558b62415283fc16d0d0541ee83d89a2a0fb3cfc592507ba0e6267c3d3838d067600b40098011001e00c43178647134e25e4077836f06da08d419b829d0f7625dc39c84f71ae621e43c0506f8d1200cc01780130022003c8375079887a03ac1b65077899616442975075877a3f8a5b9c36f046a2dca839c689071a0cec019802f005a004c008800f00620cdc3e7901b053a0ef411a897906de03bc01089d720e318c43055041806600b42f586370ab940e683183cf20be270c4c980130022003c19b9039135e228c820897b20db1f3c6c35039871a0cec4c2897f004621bc4358df31bd63b4420587f920da26cc4019038a083004c008800f13ae410442c89b2a0830e3419d898500260044011800f0f4e21bc4358feb081a1fe440187fb18de2d0c42388430ba61eec4bb873910a641c41ac82190eb214bc4c2897f004613d42788b3f01820db479f9040a0e31ce4485833b12fe008c05d83530ebe131c59f824104120dac18282aea0db00cc01887c70ee9419e0a783e8a0c7265c831899320be1c0c4e1906720d941be30589d6a0db0fec21a8343130a008c4368c691ed63d64835c3f90b323cd2834c85713ad3f8e017802d1fc5419e017802d070a0e2c1c6898b137e41963288fe2a0c7417c4e189971326003c0098011086a26bc1fd8343130a008c4eb885710b227244d9838d19263c0c485835507aa21f46f68fcaa0c3406c4c7505fa09a366c225845308aa027c0088e3f1376265c4d18859136641761fd8c92a0b716ec82cc4ab0ac9415e63583e8a0ab0afc04f5053865e1282828c73b10a5120624087309df71b0477d504f81ea185a826c8991109412e378867ea093215c4d150478026004400786890cfe37d2822c63502213b2e2118eca9bd310e46f450438c7e189a820c43d164940fe12a832b063540f61fd886ca077094c2268380a0732d0c81bcb25206b10ec6f6887ca0573b4443d887f130a25fc0118879061a351c815870ca06715e404f5031857e1fc2817c42b06d540b62ed81d70e2540ae0d38b44a05307cc251501b805a00c480d50278f52087c3ae50258dce027a811c0e5039a050a810c1cd08e9407e39e873f167d40764bb8cf712cd3c56017802d1e29406e19b82a2a03317343425017805e00b40f38103028540560e08464a02706f40fc4e6d900a101c43a4d1b8442346a408c8530c32185c1a0833f095216f4736480f9022203c03b5011847e1d0c1b780f3115d403e0398071102d40363d28784a0171f2c2ae500989f613f45935007883a0fa2802c1670d09400e25e851ea0031af46b84fff81de297a7fec3ef05ce106a7fdc3e905ce0fba181c303040a0aaa7fcc40903aa11e27fbc75d1feb213c1aa4ff3837a07d27f8c45b07cd3fbe2c484cc9d1b28bc00b8015139512e6429866f0ce612e43ee86cd0b1a3a327f6c6830d0e06742cf80769fd7102c402886c9fd31cfc19f88529fc300f45a18f8e9fbf214c1b6836b0e86039c7e3c0eb16b13f0e1fd83569f7f06fc0884f8f8b7a06d45924f3f86da0c241b74f078be213bc30c4b8381a20d041ab44b580a2156202bc3fb1b6e12d402b8f3f079e10544518b831f59377600b801900812e0e5c183a318d20fe419e83fb06ae3c1c4368eb50e063ebc7df863b0c8e2b3c51089e5157a37747e18f8e9f7f3ebc63483fb10da16641d183f9067a0d5c7838eb50e06293c4e68a09149a18bc7e38ddd1f1e29427d7c64f0c86293a5c1c3fb10da1fe43818b8309bb17ac3e2884080af36dc1e784b5082a228c1fd8435083a33b426e8faf1d7a2a3c02b83fb1f5e3af426e83cf096a10546db8fbf15b53ebe26e8db7079e12d420a88a319da0fec21a841d15123f7c02bc0571f5d3f7e26e83cf096a10546db8fbf15a9137626e8db7079e12d420a88a3086a10747ef8e1310b23f827f1c1f302993f8620a8a81149e0ecc0f984a3029a0bb40cc84189fbf36dc1e78415114617ac42c8a81149e0ecc0f984a30e6e0bb40ce841889bb13747d64fdd8d9a2ffa7d6c85915b513766db83cf096a105438184dd1707216475a89a11fb913766db88a319da046c0298b83134613746db44b587f636dc7d684b51e7f3cfc7d7864715b60e8c7f14faf94ba295c75ec3a31d793cfe1fd833d0e060e847f186430c5e27dc78383f706ae2c1c4fa8a31158a2b8c7e18f8f1e7d12d621284b510b22aaa25ac3fb086a107419e8703114612d47d78fdf1fc2191c321862f1d6a27344c48a09149a29447e18c6910da0d5c1fc8f8f1bb912d61fd833d0e060e8442c8adb144227944d08eb51f863f7431b8c6910da31f45b5887b159e377410a84b49fcf17bc4294fe58be222aa7d6c3fb084a3eb47d08aab1d7a21645594fad87f6109421a841d1b6e228c7d6885b1fca3efe4518ced07f60cf4381811b0742014c7f389f71e0e0fdc58389f514623efc5624fe78236228c67683fb0bd631a443686890ff21cb439b8def03e207ac423832f066a01dc26d8e190c16) (ReplayFast.packedGroup 6 0x25dc3cd83850746263c39c802d00620e944c58337053208d43c284ed20ea26bc0ad8033005e053478a8def039a269c34484f70e2636344bd50bd870a004c008800f13ae215c4e483a3131e0e944c5907502b642ec6bd50758c8e41d285dc45102b611144cb89af1b6e056c80b806b00260044007841d08a2111422689c302e2027c43f8bcb10fa1ae4010895f020e2eec1bf89bb04ae20644bb50b9820e18ec31450b78c9e3f8a853c57910da425e3fc87eea12b069c0d4887ea1230de43165069876640960838beaa043041c31d8bd69d23116c4474d898ff22cc26bfc31904c531161d981f30935264e0728bea9263098c1c148bf91323112432c68910d50bf618482fc8b6b081c0ff835485fb0bf423945318b661772267c7f910d911c633e87ee882719f43f942758dca40920add0b7134e42444d782751386056c4cd8c17132509d60ad9091001e004c008841312c209d423885b5131600bc01684cf028a21940a1447180da01ac0fc81bb1b1109d600780130022104c4b090910b6a262c0ad806d00d600bc016827508e2107426790950289133e0ad90b7134e01b4035841b212d11c64c990910b6a262c19d815b13360e1c035802f005a0db40729021028909d613a89a28803100474842d788020d5416b8472880709543ca42759326056c4cd90b7134e42444d780130022003c4e48387214216d44c5833b130a25fc325899f04ea109c45f8403000e17cc079836f0c2e186435e84f7214e345a201c98512fe100c45d8f45164a012c2eb84f320d23d9c298870b0c2a11c43d385950be2237c49884ce880726144bf88db08e241a46bf840288e3076423880d506ad100e46d840301aa408e202835688070184201832308f122fe0ad899b132609d421390b7134e42444d790a10b6a262c4c2897f005e00b413583c7117e3d1459284f320d2408c30d48bf82b609ac1e3800f00260044209896104ea107484885b5131601b4035802f005a22fc0728143212b07e46c4c1b7216522fe13a841d132642dc4d3815b13360e1c19d897f00460dbc7838237115617cc6c4861684eb264c84889af02b6266c1c385b513160cec035802f005a0db407288bf04ea09ac1e38143204307340fc81bb036e425245fc40303b211d213ac15b1336101485b89a713260cec0ad899b070e42444d7836d01e60dac85085b5130a25fc1ab827508e5104e4c990b7134e42444d785b513160cec0ad899b070e26144bf80130022003c20f83f313ae104c325899f08ea07640e98d4306ae397c1b68473016a09b413ac275186a035446c88df1a9e22fc0258f668827056c036806b079e104c4cd83f31326107c85b89a70b6a262c1c3802f005a408284ac15b1336264c1c380130022003c23a8c7907e2425285bc5b51316056c4cd8033005e004c008800f13ae18d485acf5f0c1539c65e88e70a167106c1f450b1857e0fba857cf33009542b62de8780a157107444750a9862a1fc2853c907048d429615f87f696930afc5a45021a12e40840a250a3880a11ca848d0911345428619d8387085203d41b64f0f84363c3a84fc6e5213b225c4424275863a08d401680310f3209d414e898ea1371b44279861498f30e1c20f8c78a133245419150979326183419d815b13360e1c0098011001e039408c81bf06da071420f909587d22582849c73d115d42462da898b02b6266c847c647211b37bc7afc68918a516d64c985b5135e3d7c344800f002600440ad899b070e0cec82489c913ae422c4d380ef080a2e0c1aa8de706da3cfc1b7842903fe1a2484589a7130a25fc019802f0046182c42c86431366267c11087a71e0e22ac4578b25118a13cc83b508b806600bc317860aa0ab21fc5e889629ebf056c629899a8b6b004c008800f1326056c4cd81db0e060cec1c3898512fe01b40358023080a379c20d83551bc6275c642841d083e109c214896107ce0fa42da86931bea2d0c0b68859164a415472745b583b626144bf8023198621d438985b51ebd41a635e8f2082b70044007801302b641a44df50898782194c778c89f1de1420e18a878ea0c709843c74e2584c21e5a25cc7fb1c49056e4c9905f1386418c0098011001e056c4b384b92105421e1f890858d1221ba83ec81f1a9d41ee2dd86748973087c3d4838d06760f3c236898500463fac1ac8355081a41bc5a18c6f118a245c474892f20e612e4068815720f621343af84ad099a392c61a8324a0e710f41b681b310fd41be4018ebb11a7165443544b9871a087c19d8355081a0d641e788e911a612e481cc0b702ad12e61c68feb00460cec1aa840d130a21ac40188c511ba0d64236897f097226bc06a80b51e7e392225cc98b130a00cc01780130022008c00789d701aa191c05d84b912be1a6430548d393160e3410f833b0f520d5420683f106b23fac236898512fe00bc01680130022008c0078869204e3aec39d873f0e7a275c2ca897d167e2d0c05a836d1e7e10747848b2507ce0fa44d785b1057e07cc323809f037e05120adc993071a217483183cf20be270c236898512fe00cc01780130022008c007826b20721a24839899f20de26bc34986950d1a275c42c860b13661e9c7f58deb18de23a40ad88d313163c2431a843b1796269a469c985135e1a5401186930022003c00989d710b226cc7f58063118a31bc5a186890066)) (q (ReplayFast.packedGroup 6 0x270c1d98979043e11b47f18f430b2e228c24789af07ce0fa415f816d013e16c437485791e2a411c362902a9f2f3e5c82f89c29f2f42044d980130022003c017815b076a272423683b312f20ec44b3821f0e7236348138ef3202e3d0c2cb898500463c547f180ed212a35cc30d812909f613340698f96a02f004c008800f005e056c1da8d8d07620ecc4bc846d0da21b4c78ad0811366004c008800f13921ce44b3879b02b60d7c4c2897f0c923f8c78a878310fa08f45d04fe3a1023fac4d94f15930a25fc84089b3043e008c7568987881a034c1ae464990ee004c008800f139242044d9879b12ce26144bf802300ae31f475a8ead10f900be017815b0c9222fc4e14649930e00bc32487cf203519260098011001e259c4c3802f08da363484089b302b619243e587b9139225dc39c89f7204e25843fc844506f608d41318f15062226bc45185eb108d26fe85482628c93261c017846d1b1a056c0098011001e192484489c9137e2584222837b046a3c5485b89ae8c93261c017846d1b1a42044d9815b0026004400789bf12c211145f5837b046a19244e487a9043e3c5413d89af063a4104451811303d6128a78ad08113661ea44c28023043e41bc7f58df304f6232448c832506020bfc43e46499de219244d149bfa10226cc6c689f6930f261c4d1498f82e21a0a4c3c9bf00260044007802f02b601ac4c78f150c5e26bc4c3841d088a113c2288171138621fc35986b912be2c5e2fd8682930f3c543178b1702b601ac1be810f0c3e07dc0098011001e3de41f8886f0d1237d44c386829ef3127c41d849a9e2b0044007801302b637bc3448c6912c211145f5810f001e00440098def0d1242044d9806b10de21ac1f887f90ff60fa44be81730cf61fba58bcf1502b5263e017815b131e3f8c58b80e521760df258bc02f131e3f8c4d7815b202e004c008800f134e267c58b89c308a20dec85f8f7912bd3f8e3238fe29ef3267c7bc815b0d661bbc6b9809f04be26da7bcc15b08a2362a58bcf070236363484089b3130a25fc00980110046003c85e895f1fd62c5c6f78647135e1afc6f986171f2a3a5445a88510be62cfc46f82191ef12c5e84089b30d121a6443589af10061afc8154987930e01ac036806f162e003c0088013210226cc1f883e3192621b44be87f90fe1263e0098011001e269c4df802f02b625e4824906101ca044c70d8379037e06e44c78d8b138642f44af89978d061a2482b498f805e363484089b300da01ac4cb841913ee126c147898ea17b17bc86050619b1a42044d9802f02b626140118beb06fa265c20e845118fa270c5e18bcb1fd60fec43790bd207941260ad800f06f60dfc2278112937f418482489bea0c300bc830899f1b1a42044d987a7005e004c008800f043e432486784cb13ae434c3ae8feb21a1434e84089b3043e1fe486950d5903221f2869c00f0026004484089b3133e275c13587a702b6434c4bb90d506f608d46b4852504fd43560ad8445089a113c2288997013e36dc451908ca1a7267c0ad80130f1a1e3c11a827b04fe0c740248d6b1e2a262a868d0811366056c4c2897f00260044011800f109a213c39f873906aa0d644db81850f1a31bc2768b3f01a202d44c5861900423c5631a8f14a19f42044d9821f1d763d0c3fc89b70f1a1e3c27682350a5e09ec866c5d321970c7442250c9898e1cf43af50c792fe008c1a090c5867e2cfa861c15b08b2115c04f50c18d92185a846c5e3108139f65ed85dc84eb22e4025402f9346215c4cd908d005e3d7c845402fa11a1c0c009800f002227240178979210226cc4cd8d8d130a008c4d384051cfa107423a81d504ea270c6298b3117863fac85ec8031e6909d60ad846104ea427273ec0130022003c4d3897902b639f44e1837d1c36225c4444e7d8e0642044d9815b130a008c6298b311fd61a244018def0c86267c85e8f351cfa322285ec98512fe008c2f78bc30d22426c21690a7885e2d12846c013001e00444e4802f12f2266c4d781db211a36340ad840508ea10741be508d935e004c0078011005e25e44cd908d083a10146f1508d82b6003c0098011005e26bc0188021021e25e483ac011001e004c4cd806d00d6106c83a8df518a541d620289af210226cc0098011001e324c6f1897d20ea25841f382bf013e15e4374904718a541d6035800f079e10945df817113861a24375868280630394008800f002601b4035860d0226386c0e281bf217e257c20d868307d21a246348996805f42044d98011001e004c4cd815b005e00b483a89b7211a191c31a89af134e42f40a180e5020642fc4af8405192625f4018837b04be429c04f4031a10226cc6c6815b005a004c008800f006210741bc8473063a0a644b389ef12c22f2c22d89c2a17f17bc35a8616a17b056c035813703f206ec1be508da11a266a83ac99b211a42044d987390f36266c6c6898512fe00bc01680230c8e192c31a89af133e269c27b8d690f0208d41859075028603947838d730c321b0435e85f31a2e22bc20285b4a0eb056c035813703f206ec1c04d8d8026004400789d710ae27246c6839f133536360098011001e275c42b89c9070a0e944c583a3131e42044d9802d006242f44bb879b0e720cdc14c82350f0a36343258635133e13dc4d34d8da10226cc0098011001e275c42b89c9217a) (ReplayFast.packedGroup 6 0x223a86fc6ed02d61a0a86ec5ad033a01da758c5f51d61436e36f85d0a1b30d244294e6b8cea19b40d6817d1cd5435e2f586430e59434e3dd8c3e993f200c64f50d187f6102c21f891f18dd433e74a870b0e1a175c0c08b44a18f114c44350c39426005c00a8019139d430643790bb8e0e11d285bc87d17a242541808b24a1671eec13050a98bd6228c39b508f805600a43b1508b8f1e1e34284825d008925ae031896b100d42063a98ff4a033406434149799416005c00c801512f141d619d8bf0a0c30cec1c3836aa0bf066406f4fed95ca3dec54c4f0b89523c2a007c00f1fd93ed60078fb49bbb003c6ee480f801e203a76dc00f1db53b1e0078ec69dbb003c76e4e43801e390a729c00f1ca5025600780949c3f003c70f4e41801e39024f9c00f13e5024e00780928083003c0204097801e025a021c00f008538ee0078e3a808b003c0224dc5801e3712409c00f10252d1e0078b469bcb003c6f24077801e01da6d3c85310d637cc6d350578d9221ea819c5a10afd40ae32581449fc716742be4fa5831e05c26f7c2e5058536360c984a093b70e3467349c387ba081412349bb8da610bc44049b7880a21d24d9c00f008601143cc879b0f2225da4d3cb7f09f615a425d498b8e72266c4c5899f134d26be30c85bd0c2d262e5b489db1315269e74d8b2504f60b6c5a1499f847a3b543c1499b843a262e10b8b3a86eb0ec42228d7a82b7003c021804106760cf44e78d1312c1027e10c833f06b101be228802f87620e02016c0ef0251008e087837c80270ee4008c7cd10cd003e84089b302b6004c008800f005e008c4c583bb076e27244b3802d137601b639d806b8ff6409a016c00f0026004484089b302b600bc011898b076e259c10f83b313360eec4e48c7712c200b44db806b06ea430c3cb85cb133d01ae0078013002242044d9815b005e008c4c583b712ce087c1d9899b0776272463b896100da01ac0378b310ff236c4818809f02da42ca037c00f0026004484089b302b600bc011898b076e259c10f83b313360eec4e48c7712c201ac03789a707d205cc04d857d133d269e0ad802f0046262c1d9806d00d6106a4cfcd890fdd26164028649880e21b2011cfe3001e004c00889d702361924011497f837e044a324c46d005a26dc017815b0c9220463dd8be88c93215c1e64023801e004c00890811366056c01689b7005e36344c2897f0046274c1da83b11392259c3d4821f0c920d741aa80d3109e21443ae875f0b2e31bc86390c912f61ee4776878f134e08d4408811f04fd19266c680130022003c017815b13a60ed44e4908113660ec44b387a9043e2614011864906b2034c068899f109a1d743af8597095a268e5a188c5122e24bc26680491f4a392a4cfc0130022003c4e98d8d00260044007802f02b60ed44e4908113660ec44b387a9043e26144bf802313ee2584222899f0eba1cfc39e906f1675267e0078013002242044d989f712c20fc43fc88690ff625f41f483e7029e0afc3f7855f0ce6257c0b690328c930fc40098011001e00bc0ad89d3076a272484089b30762259c3d4821f005a26dc4c28023109e214419e875d0ebe25842cb844510d21fec206897d07d20f9c637814f057e431c86484ab12f619cc71e895f0a1a05b404f402d805a268a019c4f7006317bc35a8614805b003c0098011005a257c324899b1bde304c4d7402d9bde26bc0098011001e056c017902b076e25e4324899b080a378c20e899f20ae269c0188013001e0044017815b20560edc4bc86491336076c84089b307722724019802d070608d41488d6909da155c2e987110d661afc44789c2a0af266c4d784051bc610740ad90750c62043c3768626933f19244cd8011001e004c0ad802f205637bc4d783b712f210146f1841d0eee267c83a809b021e1bb4824c51b0c59267e4cf864913360044007801302b600bc8158def135e0edc4bc908113660ee44e484051bc610744d3803109ee2fd46b44defa10226cc0098011001e056c017902b077227243cd83b712f209ac324899b0e7236341af898512fe008c7af908b1bde269c321899f09ee35a43c0830b080a2e0c2da8245120a242445585f11e0e2dfc62c81b30115410611a80e5070540ae0098011001e275c42b800f0026004481589af12ce19244cd8d8d210226cc4c280232082046c10f8ce1080a200c402835d06aa37cc823c3411cf541061e6802ea05719244cd802f0026004400789d710ae423c1e6501b8db6427280bc5eb0aa93e5e2048c298d2221ba324c777005e36340ad806b0026004400783b507660ec44bc8f970042417c614895f0c922584222901702e60fa41f8886f0d1237d484589d6a02f056c0088099021e24c2324c9c31fba004c008800f12ce015c3248f158d9e21fa614c00f002600447cb80211b1a00bc0ad83b112ce42044d983b513921ce481387f90eee27dc3fd896112fa111478a9017057e30a420983eea02f056c0078013002200bc1d88967210226cc6c689f712c211147cb80210eee098c80b810f070530a60ad844507620ed484082bf065e0c6c421884706ee30a43e9501782b6003c0098011005e0ec44b3908113660ed44e48739204e1fec4be87f91b62027a78ac15b001e004c008802f0762259c84089b3076a27246c689f712c2111439c90270ff625f47cb802120be))) (q (q (ReplayFast.packedGroup 6 0x21b41f890f31e960f9a5fbcbf714763184511885916c628ca5fbc0e91a5631846c480e9113a28fc5fb8897148631745198a230faa318423680b1015e02844c188450fde34bc323862f1416289c67e8a370f76283c7f58f85043e41bc76a8d051a9934be69e80b1015a02340338065012201a43978f730d6615f443f801d083610740b983e897ef02c405787990f4e2fda67ec0e9113a28fc44b8a4306c21c6469e808f011a02445af8a2b0cfe2d442bd895509ee03a444e8a3f0f42318438180a11306024403482c116ce1fc42be87f9099e2024330886b0812101c51990771e6933b60c38f3498c33184074cd3d016202bc05687330d6603a436d8a430c8a286c43f841d108e1284662c7f91b21191605880af1b12211a074ca2319da18bc513808d011e024451585ef016202b469e87330e02191451f8643143e191c50586b3138e02bc0508983198a33f430b8c590c2a3c9450d80e9146e13b41d58d2310921e5c435886d0f761ec411a81890d1e283c51980491a5d33f665e8cfca21b21fc885c1b10c2d4426203886d05b611e2883c39306e1441645c8f70a12f19b4435855f212d337605880af19b943ee1c8833b21f5440e07686d30c2d44061d88d7aa1ff271c050842d085e2c927a5c57b1e9543f61fa886ca1f710ac5a650f78af619fa879ca3b10fa347420e8a1707ce0a943f38fbb8abe19fa7b9c0b1015a3dcc3974fa397d2283a7b9c6d706c2289a7a5c2c112a938b60e8870c9c0f0b6c2394d3b87060a441be4d3582de0fb2696c7fb0eb9336e4c180a1118a271c66d8239115d34162068e0706b9336e4e380a11306231463788af12160cfc636c2af041131467d185da970325142ed4b3b82de1a12356c0af015a319a308c4a308961062277c85d0c1a0d7c30884ef08da0f1a277c60d06be13bc308c0ad0156023466444ef877a286c05880af1b122112238c0af0156095c1db82a086c32cec51b84710f620d821b2c33f1ee50d8635680e5167602b40558a330d52336c43f836510a213bc1b080ef1822282c50d814b028a0ef40678d0489df1ab41b286110be217cc428884d167628dc238879914661aa466d8b81143e288c43f887b061a06c427785b70a5e13143dd860b1a5a283a277c9c70142260c5928d171156239410c8f2d0ebe0e94262809f019e182a1b2cb3b146e28cc3548cdb1702287c356887f10f60c340d889c70142260c84d8615164a345c27684ef06ca284c3cb82571fd2283c45783a3043e02d41a0835886cb271c4c180f306ca3eea238cb81167628dc35680e518a221dc30680ad0156023c04680650122317451986a919b6288c3c684ed0a32130430a801d097a21442f7860b1456033c06f867f029638b41ac8471043e31b2697c99b04fd314605680ab18a133260a6814b018e0462356ccc9016202bc69786890d5a21aa697ccc9167628dc66d861b09da1e32664cb3b146e1ec43cc8b3b146e1aa466d8617109a21445118d35167628cc3548cc90c1634b60678d0d874634ba664ca33098a337a5c0cb3b146e1ee459d8b810d52336c5198a370c1a02c405780ab00d2156c2ae84ed097a13142748cc90c2a186c426885101ca21fc20e8d0d141635c4509838304ae283c3d486ad0eb5343605680ab028a052c06780d921160d64509821f0856283c1de8a1a99b702c405686b30d7e1cbc5174cc9815e02b4055808d070a3194505814b029a031c08c895504ba0a841d18a0e97032cec51b87b31702288a628c385029631945054b3b8c1a336c6288b3b1992287c6968a229993271c05880af0142260c27b8c590c363e6c42685f30be22064411887f0f0a28ec0d888091d3634344224b3b94662cec664868921e628ba696c7770c1a1f146964cdb8eee02c405580910f321e848778a1e98a31afc517808d011e02443648a2b015a1acc0588d3b0e5d2cee5198cc9145e1afc5198cc9145e18343cd87390eee02b405580a1130621747a58a0b144643dc59d80cf19b603940a58385013e43ec27d84f709fa314450f84c51a5a1d7c10f8a0f076e31cc5ad8a1299b71e6c39c80b1015e186c62884c519b52cee4e380ad015602844c181450c16039426286170eb61d7c2f985f11a8e20144018219167543de39c90f70ebe28bc39c87770c1a086410f8a0f21f613dc50f87cf1a5943ee4e380a11306185430d87851f3617cc2f8830b10462f2c45790f98362345a87bc877015a02ac0508983098a3c2c628861b0f0a3e6c0728823114a052c5ad83b3142533266648cec9e97046c51988770c1a023c0468091145e1bfc5118f4b21ee131462886150bde3dfc3418a2aa1ef1e6c39c89c70142260c3ad875f05be32ac6a388031de62f2c41280631686252459281b1212a35cc87ac5db0e213d2e519879b0e7202c4057860b098a1d6c3af87f90ff6087c42388451476283c70e87cf1e9543ce35f89c70142260c6a3886b19563bcc5e588051006209477d8b44a1e31d7c4278358a1df156c801855c8a3f147c26087ee9993228c3068471943621dc05880ad011a019c0328091080a2cc46298c9308361fe43448a3b0e5e1acc380887f08e23322876c08b12120912639cc731ad143ae1fa8a7aa1d30cdc42149ff90a227fa7a5cb231e95439e53d8aa71a8a2a8a6bfc37f1afe0df2872c2c10fe9438e35f887b0c2a16fc28050e188ba) (ReplayFast.packedGroup 6 0x9260628a4313460d8450f835f01d228bc11a8777138e260c0ed8c3707060394094812d1912034463283090492241448189071dd224544918c73036a110c1f98c7708f232141914c738f4e03a451780a113061c447c3852d118a08843af4c6581d228bc0ed8c61880a11d261bc0e9145e107422d8ee1142d270e3dd82a093470e141d683ab141e286c2288d7a86c308d45bb40c58e9602bc0558ceb147e03143cc87a90f361e9c6958c61141e28dc50f8a131416319419d836106aa0fc4511864506da0dbc20e8435046a285c14e898107cd191607280ef170a289a1b0c0c518c2282c6958a1319d628fc3d38a1f0f3628dc3d48a0f0f3202bc055821319620a7411a8c8d01de2ea451340c599d628fc32280a11306031450583a506c2283c10f89c3109a2144813875f06aa0d641708597095a034c4d149c3938628dc1b08a0f043e33ac51f80e9145e271c05089831be63fac8378fe9118a30dc4278341204e22bc8648d51143d30de4c180a119d628fc0748a2f018a282c1d28feb1be60d84507906f118a3fa410f89c706b2214c06890929387270c1b08a0f19c2087c7a185970e72031450580e9145e271c05089831be63fac7f4885318de018c1a08b3f129212a4864878110463ab42ed81d10d8a1c424e1c361141e338410f8ceb147e3d0c2cb80c514160e9439c899f01d221dc6db8851095a0d541ac82e101a603443fd8cda86c303a451786451436271c050898306c237a463989c31e0632946a749c38c8a286c0748a2f19d628fc1b08c73018a282c1d28c7d1bd20cf413589c7014228dc61b8a13086a3884599836d1cbe1ae46f68b251a2e23ac48381ab138530de3228a1b015e02ac61b4c7381d228bc05780ab0d862ffc7108a37142630de3dd8c4c86c3031450580e9145e191450d80af015a02844c18a171be63fac1b0808701121b0c5e88bdd1da22ffc43d841d0d2628dc2df88c9124e1eec21f8d251ae221b451383f11752126c3c78a1f046a3d940908c8c86c333ac51f80e9145e031450583a51fd637cc13586451436271c050898318e6200c03188c9168625244848c3714260ec422283611af60fc451b9081194a2c940e886c50e2221fc2ed8ccd9e8e14b4294875f0f0a08641224ca5904a21f41848d20986f0e944e380a1186d31ce0748a2f1be60e944e380a1130621b443583f10d260d845a18a13186f0cec83c903686c302bc05683b1088a126a062ca2319d628fc0748a2f0e9602bc055806706c218d43258a27143e1afc7928cf1186e0e141c683a31426283c0628c7303fa1cfc1188ca5053228dc11a8ca6818b17cc7978f0d18b2031451b80e5176131ce0748a2f06c218d451386bf0c96287c79289c713062cfc0748a2f0142260c7f58f94986f03a451783610c6a289c35f864b143e3c94678811b186e33346398a1299e303a451786bf138e02844c1885106820cfc5e5887b178a185c457830d21f131ce0748a2f0d7e191450d88770e9602bc0568cf318e6283c6db821f142e0d542228cf099e7271c0338983042608c41aa835903fa061477c4c7399d628fc05780ab194a0a8c14c8a37046a31ca666cc3719d628fc3228a1b015e02b4055833b199a084c10f8a0f053208d41b5836f083a039424d814307e233f2666c33b015e02b405589db06b20fc4067849b1a0e050a61bc0e9145e0d8431a8a270d7e33ac51f864b143e3c9408d86451436271c0508983077a0ecc5078a13043e0cec4ed8359030a3cbc06a88d911b62cfc11b836b087610f47914361823633ac51f80e9145e191450d89c7015a02ac050898306c2289c61b8cd1199a284c19d8cf3077a283c10f89db06b2033c0c2860b028a131407287631e7e0db47f58869087a3922679c0af015a02ac0a5814d01ca33f4679836c98c333ac51f864514361d2c03387990f52283c1de8c61196124e619d8938a1e7007406f464599d619127fcc64b14453e8e16d82e108f13dce2cc85930e253d2e16c83228c8b03a42368877114a1912790c6c31e4136963628d4d885e21fa69ec7990f523e8a695c79919d628fc3d4879b141e2fa451b4c6198c208c2690c7390f0533e612e82330421333e3468d0898c71ce43cf8cd698c302bc05582a304160a825fbc2a30542082c1184a338d7230424ddc4c10a3503a60748d21144626ec50f86431a7a02b4058872f1a5602440468a431ee61c0442c8a330d6603a44518a1b17ee13b4311850f146e35a411a8c1110fe2e3c5094bf781d2288c4dd8a1f0c8634f40588d2b0122290c7b98859146602ac03485551c2e156c262857d0f3233e44168ccf0eb526ee4dd8d2b148526ee6318a3f18c20e7c4dd8a1707ea288c38180a1130610946a68bf7144d353651189bb142e318469e80b1015a18bc39786b31d5d34be0c184749a57225c0744cfd819e0d5a456c8ad0645318e44e80e897ef0d84323847510da282c0ea8bbf178611cc2cc82db1e6926ee0748c6301d234845fb8d3d144602c405689bb144e18bc6d2872e98bb101419d8356937703a46308bf71a7a288c38189c70142023c046809106c2191c38c8a0b075621ec43e89bb0da21b2420e842d21fe353c515894b122a19fc5a88c5d19fa21bc2cc869700c23fe40c38183185a0c8a67ec0a113060fc4204840707ce2d0c3ff8f4b1475317669e80e90e322d4433f887d083a)) (q (ReplayFast.packedGroup 6 0x7240e08682a22f228c87451158ff243f2889c1f30e6940e6339866d035e40e2888c6e51109443e3e7884aa1ff042c04950f9838a0332868c09900e20ce4224848b16ad424e032829700a5422e21b8be2a08f17147a9503b81fa024a81bc1eb0e6140261da8ff9838e07241be4fef85c60ce27dfc0650e3a07c46f288469f1f094c6244f898f6e3be27c3c63d13753d8e3448d089e47094414f4f0384be1e3a77cc1c90f1e1e342e786ac9ddf0bc41f34ee798de242c1554ee58da621fc0d8861c98c720646314ee190fe21ec336830d0b76313a763c73b1c513aae2bd85189d3713dc5f74e7f80ca1f2c2f5864d1de21cb41e083bf00a6402c2ad84bd1871396627b879d17dd392e3e5864d0aa539262cf857e9c572a7c10f8a629c17382c5304e178d0e19fc0c881709bdf01c43584dc7819605c26a8c391083e3a726a4c065002a377269ecdc715a534ae20b86870cfe06442d486b09a4b094c1bd4d2383f207ec0c980510291346e03282bf168d341e15c8cfd8332106a679c461110d33c63798ceb8a161892673c33b169933762ac855b0b4613a266dc893195932c618982a0995b1b844424ca980a20a8a646c0510541322608786268d5301943544c8580ca1bd472c8017002a430c0218041070531962028c6498e71f5471547fd8ffa346a355c065031a01da353c6a700e61aaa632c40d21a1015e1358056933700a44cd4c55807a402207dc87701f530de01d8e9a97bf02947c44bc1936a3aaa200c39b08012ea63d68e4a94871d046564a3f8f3e3d8a51dc03d1f1d28de1d8903a945f12ac7f74a27862a3b924ddc5cb1375288e1068dee943f032c7df4a1b8ab2171c2ae4a1780ca005c00a801912ed284e0328017002a00644e94a0f9782271a505c50d1c7925fe065897e938f019400a8019002e37124c1ca7704ae2c324aac0d901991ab60328bde8d53005c763406580ca288a32cc4351cbd184620284ef870e339a238d095219d087635c80eb8d1a1c2a074c35506ba03161a080d4816334a433f40ad88b60dea032c0651a9102ae3618bfe814310ac83040698f621e3a032c0c514860194448806900ca0314521821d01621f340758a3680d3348c03280c51122290a033c38d06de0d5c05a80d480cb02b405580c51486019444c8a1b147e0e7c2028471043e283c3e78a1f0eb2019c401880500d203a451780a1130621bc6f988c91686246445d85d900963b9a238c803100a01a405089831a0a0d54823835c8493237c06a40af85821fc2056cd25015721b40628a4300ca22642028a1a80cf019451f80691416031452187990f361e9c3d48a37143e283c238878d1132284c2878a1b144e3fe42774065947e348c0328b31143501960628a4318aa01a45058065077a02ac5074065815e02b403380650c221292055cd23018a290c4fb80ab10d90246127837a811f006c070408d883e32a2034c069146e1ce40628a43049219644488899147e1e6c3ae87f90ff628ec3f78a1b075603a4517808f011a019c0328091083610144ed8a1318a62dac61b868d142e223c515867d07d119666918e7f0161192627e90008493288c0628a4301d228bc050898310ae28fc1d2821f044237cc12488031a462d0c44c8917143619160ed84050bb311d423c82ff06450d8623a847916860bfc48b832285b32264167c44b110d092681e886d1662285c1f88c73143502c605880af109103ae6708a0e8157285c1f886ac80d3092450f87b9059e03ac1248a1f02361d2c07480b1015601a43c68ba90a121964274855c81d7092450f82cf147e0b6451d80eb16ee095c50787a9043e1cec05880af0eba1fe43dc884481d7092450f80eb14260e2c2ec42d9859e28fc1248a1f01d60e9416c8361098a19142ec8a128c8b0e941248a1f138e02844c18b7704ba34f412b8955141e02cc10f8d050ebe1d8c7f5873f0e7a3bba1b0c2cf147e024404683a501d203145218249143e03ac05880ab1c7a13b42878a270bb2284c5bb878b04ae1574507860113ee0d8450b86f91d2117663228c8a86c31e3c3a587770d52095c8458a0f13ee285c5a8816f0d66340406642d981d228bc05880ab011e023404884d30a12385c261857b0c62157c5158a270d6a17bc346866c859f031410e8a428493092407580c51486046c05780ab043a28fc16c889914360eac1678a0f0f762fa46928a130c920d8410983c905450d864e380a113061d8c3ae90c910da132c427873f08120dbc63780e7167d0b3e12482d9018a290c10e8a3f1132286c1d580eb059d0b660628a43043a28fc12480eb016202bc42487bb141e0eb4167c0491f6109260628a430f4e28fc10ec89119b903ae11a80eb0f321e3a075c24914260e2c0748a2f06c2287c11a87970f1e13b43dd87b7141e28fc11b823b009214d429985d70bb2131c075821d025903ae4e380a1130603ac0738b26843b03a45178049018a271c050898303b607440eb8b2501162d0c4558927043a039c1a38e4b02560db416c82cf016e0f6c22049a38e7e07fc3ae4249849228fc11a848f8f6e1e3a124c24918ca286c11a80c5148611441bd89a313ee285c642848f110d32160628a4318e722643564c6586c2287c1248049018a290c4d180e9145e08d40ed812d01ca0e0c20e845b08ea0fd450b4249941e08d40628a430492286c221c4511891) (ReplayFast.packedGroup 6 0x48ae90f8b14a43b1d7c90e8b088d0307240e08680a42b118c230801699f3131490a922b246a48ec2a4853b0a8a137c6d8809b013a11ac233801b083a1e6480c8171031a01c40c582c710ae33e46a992410dd21b6491f52419aa6006c312872f247f38bc90f923d049e0ec43d7811306fd48f607d8a63153e01ac5514cf98f8233e20c6c18d02e148ee3b3809b242a007c00d84e500e605c480c4ca795d62c3c6538acca46b48ac90a84c50dde2cdc33f90190ad6053c91a84df0f7210743cc87cf2473489c54f9237867a302a91ac01f0ece1392919c7410f0548c656c874115ad451e8a38a6ea45f2b646518ad6a45b152429d8624a4571d9c90a809b0036007c274807302e2105c342521990fe38ba90ac767242a215c90c5229962631cc58452279aa6488a912cb0515c62c0c56284f71485488e3af8c73043e29d290cd2230b9a43943cc84c52432449c7175223a0320f8490c816707ca007c3cc867f0ad615e427287b90f9e01dc20e84c51c5e488c19a82f704264872911ce2f083a488690f8e6710fa487490d802918e628e44fe82db156d487e58890d5161948766a9887d0ebe486a793cf271621486e58288191605486680c809d003e1e6422d8b35166e15ac27287b90f9e354c133845b07ca107426282110426337c3af8b0714e22a2473291fea42b007c90a87cb0f86139a90ac767003e13143cc84e9082e139c03a85a30f721f3c8728d53013a1074342867f07ca1acc36c86ef242a0844109921790fe1d7c584521584ce11149074cdf94e6337c581521394f2337c5845211962231cc583520f867248364528846a4172c5453c8b091c66409a901d20315c5482657d86bf15c9481e56484f715cd354e6a98b050e822c0a902cae90d7e2bfa901c6bf15f1480639d875ea3ff0cec5a551fd96622aaa8fdc76709d147e62d184e29fbf164479a4eb79fbe214c21d8eb6a3ef2d641b551f58b52130a8f9c07723e315cc72051ef838a06fc1f751ed863211a28f5c1bf019604628f4c07300ea1062889c8a32225479e3cd8d20a3cb10c42198b24a3c7074438681b30259478611e881d0f0546c600b91b09fab228c7ea51df889a128a4e1c3371385477680c8d290d09476e4238841061e0b8c3e3833897f317ac5fc51d98f1a1e5c3da8260a15f07640ed90aea3af1ed43c7415582a205528eac31904c1474e3fc87f11c99474637a86f30d51473e07f83cc85cf070c1f7877f05ce0b12896c25f070644b43118e44a39b0de43cb51cb91d2055a8e4c10707660e028e3c63119d5471648c85d8a387094c1c151c188c2118c00c515f8f82457a8ded1af0dea46f28dfc515008946f68d786f3002944b61c1912d236e01028ddc3b71c2605123c9c7b50f2546e6087844f070546b628b844f089a46b28dbc5150f2d2ec61d88bb0a36b11141f451b38626211a8d8c015003226aa8d7c10d0c5946b600b91a2a357212442082ef067146a63178adca34f23fc46251a58af61fba8d1c5150a2e005402251a1832a07d28cfc019002a005c010519d977e0f5c3448ed68a6314cc2988536a3372b146498ac8a3330eb4024812aa32f0eb4024827ea32b1e3c12f8a0ea3271eec3c851918b8e14628c7ce130caa05228c6ce13029544be36e912ea3170cb44225189877a07cc0a3507d904241f28c3c3b317d5461622a8886a30720ec41682f6a16f1a0c33f81671eeb15cc03b477b88561dec43e42db880a428c23a8b3118a60b6c85b81831ee946064f38a26a2ff0eec1dc8052a2fb45f45258393148d45f61d5839914f93fce39b8ff30e5945ee3528de4a2f30fd42128bbf21fa11d4239868f0d22381c5a190b6a2ef0fec19e8f5918d145d63488b44857b0af400b51738f2e1e3c3d98518a2e320e4398516f8822103c03b516d8f66283a8b5c45b015a223c1c183b71c3545a6222837aa2cf21f45e88c4e9c0f0b84703438f871e0d1411b902ea1bb437453887a3160543763cd87a914e5019603290dc801f01940074fb580ca3ed26eec0651bb9203e032880e9db7019476d4edd80ca3b72721c0651c85394e0328e529c830194720401780ca005a00ac065002900660328018902701944094b4780ca2d1a6f2c0651bc9014e032805280ab019402a407780ca01da8b2c06507ce0fa415c816700ed458e3cd822116d20b841aa51618f72457e2868790a2bb019435480150032005c8adc0450f2145665bb878d0a1a1ab28abc7390f361d6a665c3b71995455603286a10d3e01da8a9c37b026a0e0a696c73b1a5945461788230a29f0edc749514d873a2e0a5e6c89717993ce603280191e71355e03286ef0de2355a8a5c8ab16860cfc2005149a01a213c1b75147950e08fc57d514591b623ca79ec06500323cf28a1c687172a19fc8a0c1911b8d44fe06381108eff07243bf513d89ea175c29a513b80ca1a8c3528076a2731a7c342513780ca005c00a801912c1403611f900c80230efc44f8010a26b172c260857ca2671a743415131803e15dc162512f80ca15cc03b869d02c21a0a5bec7c116f944b608683829b8f06fc6e3512b8e6220cc39750db8a2e178c86d51298e76324c3fd8d0910421d7464f818905ba22d45a18957164a1b143678696a24f10745fd512582ce0fb2891c41d1795448615c87f0a23f0c4c422511d86660a8288dc7cf0ab532363e78c8ca233))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aca962d2570f9e38a4961c7992501495e7a884e50b5219fa825caa3084a2ada714d04b0a8a495c3e780b1098a1e647148899111e4afc960c32f108d4afe37786f124a54af600a8170a4d71b6c44b872d24d31a6461c4e29a4d61e646a992bd0c0613148ee814f24d238a295ec4c525614aee35492b99a920e0a92bc0b1111e1bbc37884c50f32494c058926b0f32412c3e7885b098a180c8ee814f09b6221c41d92b9012a032c0b2838300ee0c5492b52b984b20c6c15292b7a44e2a7c95ac33d25670fec1ed52b195b231cc56a504b816249ac6a984c50f323d4427284e70fa601cc03a85a30b5244e459a904b0cfe053c0b886eb00360054164832d0636211c11a825311324abe7148d5b25620fec9578e5115194ac65528a9f152a2a6455084f71ad138a691b8a9f1c522a8a935c4c50f321ee43dd8f5109ca139c443888f00e601d489c883b11321bc4377814f02e2006c00a82c90636097c934926aa403087c90052699ab649a45468d651ca149a693492af87f640f46498e4d255b107c5595283a50621bc6848d64a4d748dc93552898db2174292fc31706260bda058c7670161491e22e86ef003102c692380b0a43b0e34544476b85721fd2058c0b10b5213ac3dc876b251212fc25e9235255a1074262879924be34ac343869d02da0f941f08077167a4abc109921ca55f460c8d985d10031497e3b59289097e12f491a92ad098a2c8c92f52ad88ba117c00c86ef0ba14aae4aa803ea5531f1c3e784e4a54b399443e887f17a221ac437840d254e435495286c515f54a9e5858a7523fe2a32952d0d50ffe20845e0523f95220cec91f5271802e49c2951c6eb11094a26058860325114a863758624a51302c49448c38a53f0f94343529d8796129294dcc6915494a665df8aaaa52f0e5c5a54481803a15ec24052959b6e2a9a949c69d00ed4a4656c8add21aa2b5a945ca9901de29223b5c7670ed53d3e5618f4f15f54a263e28c42a23336dc54b476b8ed602c488c86770fdd4466058860322314a1e0e281c1019a024a708ce671c222ae2941ca9f177e2aca940cdb715462a7c7158d2ca4a7006400b92528ed71dac923c60301611dae0588c39246a105c20e84c50f321dac9239280a4bf1acc92f52818162446661c8417003a120624086868ed7007424086870392220c37791b3003112060c881c102e102c63b39289251644642409291250e49fc058876b083a4a0c2699280a5073d449415289a2321204948928724fe02c43b584c50dd61bbc59187ef24ba1ab47a88797142e25c439c928912e14a460588481251f448485b528b890202c420b92838fea0f9434244818ece120271fc015250125964b2801489034a1c3b580b12506446494585ff09024a3c71f8014890311ac233867f0af21ab489b8d4923620dfc1d8848101f54a3e359876b01624a0c945841d251a134c43f89aaa51b3d443f7528ba50e1dac0589119083a2cdc89b8019002a056c1fd87f1054a0f52944c019002a1e643af87cf043e259a943d24101614a1619e8356a507105c3f740b18ece02c2940cbfb135549865a892610cfd49fe00a85cd167549f686a8aa1067a0fec7e2903ca1cf18b43128641143d120e55090e714c512062418480a4f7167425f84e2a4f33f3c03b4fed95063fb45355273954a0cf41eb526d970e262290bcab721aa2ad20c6c09d08c902c63b5841d0f3202c48ee816f24c219fc0c6844b09731acc936418d831a02c43b591dd02de498433f83e102ce0f9488c841d098a1e6493984b908d20c4c04a84d700ee0bdc10986b30f32485c3dd822e89731e6422e8b35003212e2939c45b0d6649ca930cd29097e025a92ac62f24cd02c688c925524c202c42355277871a0d5a93ac38d152149ce20e926d898a4862930d26d24c2495488c841d089a49cc35986d910fe46c2939c18d24c249b445190d71ea219fa936d255031a1074262926d0d661e6490c52718dd20064937c0151c7549b642b841d098a1e64717926d1aa648ac33f923d0f9e3d42936c4c50f321eec6db926b954649a654f8e2b2401499e313862524cb352408692638a22011292ec53b24b9498688c925508ce02c605886b3098a497a38cc7170e31497e3cc841d24311c6638c884681630274058525d897a146292cc0cb022549563b584c50f3247740e092590dde220c36d925b2366495292dc5450b4617b292cd1dd0ed619fc694859d097e027427280970596059403b888524af20ec3e78899045e105417b5213845e0bda340cb0916261cec909418d8ed60634340841d098a1e6492384170cfd1a0620b8681098a1e6459a92558032494e00a84b992fa12e44b8524d96322a3c1c38ab8831b105c926867e819303240c6524d862648d426288470f32107444192478d66486291ac5450b4613aa67cc5a3108d1dae67c9119002e48d43b5924124991dae3b59246a4a31014559524f961229e45878e3319c1493691a8cf91a5219fc88c801708ba111c20e86b310fe492e55d92499c662cc291accf92232005c18b86ad246a1dac1085235a482026418c83172492084400d91dd02e201c491a52498132007c00d84e500e6492290bcd53242d49260b891dca48f0c64922c2bb0421490e22e845f002d490618b87f0a47f29e458a83a314f22c3c5a58a90a43b354c90e523b9146211a91ac7cf0465) (ReplayFast.packedGroup 6 0x4d2c56e53938cfe1a0c2ce939182ce01da9c7ca8d08562ada983c04100860e141c68381139d123624687b1260d4e360b683eea60f1ee4946525d8d6646c48618c11142512363d88c790f72495c7a88bd50f321eec2738b3b0162497498384e500ea08cc9c386d9013a1acc2d184c51c5e483c24692189fcb2c942f98fe4a6eb20844d889f5119a2be2246c6d90dd2173c2d886b31ea22f5459d8e13098a4e2465b82351b8217fc304811907e24e2c9ba8149091a05129c5cb11160a29d4546821f13b54dd69ba8a89240229829bac43d08764dd45748a7714ba0cec9c1c38919054dd69ba886d004e1fec4008fdb13ea2b1457c8d4f1f294c1e2629382a4bb1ee47a88b3b098a1e6459a86eb24ba4c1c95f53898b9e1e5a9c3d24504b6005a9c2c2b504214e0e4b88967240225f2144c28906354e063af89db15112f3e4518bcea6fb33a49be537f956a10ac545537d958e2aa460c8a7ea6f70b041f75379a59a21b4215937795661fec55b5375a59a4ddc7638a57158a29c49ba8ae2a6ef2b245738a5b14ea4dd60779198a6e7486c43d5371802e0964922536f85764db61f38b2195aa0fc4590536b846a48ba9b4cca51689318e56b8a6915b2318c54053679572487c2158a8ea48b491400b5365935649148d846fb813a1bea9afc25f06f531e663c885726bd4d8e96191dd1a52026c0645361960629cc4f78ab4a6bf31e49af87cb09cd4d7e3e18c78a6bb29a46b08a80a6b73bec867535995862b8457d8ce915f9358611f8d60a6af21bc1fd8c5315254c761fd931ca6ab040c6a453538dae19fa9a8cc370f094d3e5898b0f14f22b345488aeb0e824032979caa314ea4bcc546495d907a128a492c8190e82290c651887b007a0c242de81b5118e257449286d5087e303402b8a6682670dec0998382a69b060c23c534b90f62b6440c8ad6a68f00544eb504b90fe4d1c82553498d5235241c0534790324cf29a2d03d15414d0e5518ca315414d0606580409dbf3b7c553533f96262c3c3a08ca6a67b2a842128ab4a67710ac5495205a40a2c5299cd1db0fe14cde36e92ed0d054bce1a1839725e54cd615e8210a6670104021802ea6632a7435f8a98a65f0e7c55d532d8af21b6433f4c798ece31e2995c6830d0a1bbc6945329835a0562993c3db07ae0c14156532582c201da991c0b1111d4c8600a8165263f4bdc03b531d880a2a4a98dce6707f621b443783d50b32107c4cc89dd14ca2aa47928f109673063c59c428f851e126a98cc3c70285403627b900c9fdb2a645418aad083e3fb298bc259070536360cc8d8ca62b1fc4988807726274bdc95e531180e2059404a82c2a61f39d4516530d893a12841de8d96a60b4c14540530b86862a3a984c9c7260f39146e240c7818e0102982c41f15554c0e1c683a5148d4c0654f8b3315114bfe5508e21151549de93b8a88a5fb089410852fba05605241de81f8a5f30adc10852f785661fc297ac16b01254aee95d825306f60e0c1db9258a5d32a4c2158a7a98f34b9463c52e183d642a2714cdb725d531e69748c791c5213143f78573082e3d4495485ff0a8a1ee497592e11b6d4bce21a8b4aa5e30af43f852e9a5ca4ba2977c2b70fe94ba671492e9255216743f752e998f238a4946854525d22f5420b860925cf2f542b9809925da1a0c0e386dd019a4b9c90752ed82c205ac9738076a5d31fbc3f885790ae6105c15e8609082a4b8c04a830f0566211c03b88a502ca1a0c38f819ea39f0e0c1bd91cf00814b0e33f92c30d0931e663c92e58c0630e2971c0151e7a44dc79c92c592e2454e1fd8ebc98f302c46cd9153016238a496292e30a9214ec950854524d61f3c2a584c50fde223c20b86f10cfa182420a83c718f233240cf8e3923e6033476692e513a531e61e381cd03f6052407292e9154a2a3c63c8ab8a5d3356c73292e925d72a7c5318e2b1e862a82974ce0b06da107c55989f714c94b9e7668092a2a702c471492c525c615242a2926b0f9e2cdc45f888f110e1bc470e87f1082e19f4304841522a647cc76682b3137e4ae28a9c071033e289c8a981faa5cb259c4b8896107ea3af44e452e3a51a38a296ac24125a72cfc7ca52c58f72221c7a88e1ca587070c0644e299c521e6496292c325a615242a287b925a94b764ff8784a5ab13149348e2f0d664b7426d92d525c3228c85481f124f14b5626292d4a5bb131493486dd0db238bc69484e90d0a01cc35992bd25b64b5696a9218a5a738a496292c324d202c426284e500e601d496992dca5bf0cdc42352dd8d661e6496c52db865e48ea967d2cf24314b4e36c8d290dba4b4c3e986851c624af400d832d04a60b2418d52d38d0a371c95e92d184be0e0a961d2c51c5202c43cc92c30f9e4a02961c6b3098a1e647a884e509ce38bc03985872272371c0e192c30f764b4437492bd23864b4a96cd2d31c5d4b5e43f92d5a09631cc96352d3a59e21fa968cd531fb621fc43d921b0ebe1d6c01482df18e627f45518ae716162bf47798d471d054b3e9668435259d4b1671492c524ae1f3c96188a324d215242a2872ca59f4b3c54f52cda59a2a22967cec715454b365468e4d1c454b1696292690cfe1a0c92b8d290b3a171420b85490f9e026c04e90d70e5e062c20a807702e2006c11782cb23054b2e5528b0714ee27bc55c52c98c5e2f5a963ca9f084a)) (q (ReplayFast.packedGroup 6 0x2ab2967d2330f0e13dc56452af85da0c6a2a2c7fb156512e625c8544a55b0114020862aa3f70cd48b782f69c5345bc1f544d9862a1362058c0670b5231e405884c50f321d9c71484ea81632c8c0584c798c06019a058c067016231e42d491fb250319e47fd9154a4b70ad41f752298dd21bb400c521f8db21b7400c52199c463aec53a517187ce0c3c24e448d94723cd2033c48d097e1fbc03387b70f9a1f0c262879910ae354c9118ad499f333e443d4067891a12fc033867ea0970cdc1d8849a9f4b45c43974ec7879a0df2641c59910d91a06552921f00ae29da193ca811906293a033c6810db61bbc92d848d097e2f5400c86eb003e1fbc033801d0d0a38c403882c9031601cc96184bd016213143cc93970ece0c9c2698e298f724ac2193c14f098a1e6427583270f760cb46a9831b046a094c95743278fa61e5c11a825f23d6384c2ff83269acb4ab454f43278f3213140a28e11064e35949c54681898a02c42468067097e2f543f78685003a3e94718818b0ece38a403884bd0f323b1c3dd8e2f20962294340809d24b64de2825c6b30db200647c192ce9d8f1acc262879925ae48a2714c6b320963b1c3dc87cf1c513b1e3cc8ec70f764a02825c8a30db2128419780189d8f1e643e9833709360ec496c48cba09621ea29dc21f14d112e643d887f10324dfa033c48d097e1a140b387ef09721bac36d8bd50dde006492d8767097a02c433093972026019c3cb8235062a097c9b687b90f76384c262879907ce0fc49c583c70c1217fc0a68e11064f3b1c9cc40678ece13143cc92b10ece354c9cb84a7098a1e6426984d70fa601dc19382cd05624d6c18d83f1046a094c9089381249a00a49668fdb06760d5c64580b5067621b443788530b32061c46288dd119603bc03344d986220bda25cc48d097e1fbc5ea8685016214ec26c84b90f6220ec9d184bf0d0a0f8c1f88bd50d6613143cc916f114a1b6490c8018897313643dd87b90f6220ec0b3879909714a8618a8796a4032a3c2158ab8a03b2acc6088a8889731ddc9d1801f045e1acc2628077059a0bdc15880190b621ba436c84b91c5e2294236901d16222c1c9008a76a03b3f6c43d830d203a3b1c4dc8ac915fa49ae414896d1f29407643d830d136229c45828ac515c62be49ba83a31d2a351c7ca81a7036235bc5a189030e22186c48b85291fad13660b384d907c61d9c3cc84c5107602c480e93a322dd407691486b3114a49ac80e86d92542006226cc4d9107620e4058939d0f9e4c8c00c935b27494ea640c840515694d6e158828905ed4c8e6a986b3098a1e6437486d91c5e12e4906935b264648949d3c2190ebd4e7626c8d530d661f4c90584d326954e5610f8a7689b313649ca5379908e0c443cb468180320ce49cf453b8d021eec24684bf0d0a2f543b38167016214ec9ce801926f201d42d192c108354de6340848d097e2f543cc868502ce1fbc3b387bb016214ec9ce801907c60fc435984c500ee45bc17692198636097c90c93791c5d4e769cf82ed274914ee00f822f274a4e74194853b05ed4e769d380188d03123425f87ef0ece1acc26287990d024e729d3d39f05c60f9a9ced39d091a12fc3428bd50fde1d9c0b387d3274e006492d832d108d4e9e9ca939f09ae0ccc03b53a580ee4e8e26b885aa7430ac41f3539f8b92211a9cec48d097e2f543f787670d6613143cc86d900324e74340c7cf24d61a029cec48d097e1fbc3428167016213143cc87d3065a14ec1f392a9203a48ec2d1916ea5530cb4950c25306354076914921910f64dfc67cc8190a8b2adc6088a8c8a770ac467c44e791223572246c48d0f861f2c42b84e6891b31e429d939d091a4aa42ce939a891b4e740588c790a764a849738767091a1f4c2a2901ca5cf439433e937aa03b13149cd859d25ce4cac80e52e7a73619f41f782b9057e01dc2088199203a4b9c93f539d8a7631e405887ef0b3a45929cdc68527270f8c3fa532b8de205bc5a4927ea54319fc2ce92a90ece14ec63c848d016213145a88e53203b40744b84cf999f201da930c9f915f62ad41cf842f1a9e2f0448a925783b2176266fcb111b6a2c3229dcc7919be3ae45ea86b3091a14ec93081fd0ece02c4262879924ae1f3c99583e70576005c37486d91c5e4864950935b9aa63f6c912887b0eb61d7c639830d100a21a401489fd15ce2b249ad8afca657495c95485a300ea1d9c3e7853b18f2337c75c868502ce2f54359848d24c207f405884c50f320fc41f1841b066e4c8c3748017049a0c6a991d22924764a864368fdb244a1fec40289fd161626e45738ac915fa35cc7928c591f2a030459f52578a761d9c66f848d0f32354c90586b3098a49aa66fc48d0a7631e493087671aa602c4262879924ae4e4c3e782b507ce0bc4207920b24d6337c11a9384a4d7354c9119372a443489c5814cdf9aa6482c91088790f06337a29dd2610ece31e4058932b02da14ec3e78f51166a005c15d824d065a0c6a29dcc7924c21d9c24680b10f321f4c2a4854b0a761514950932324d64cac0b3816d098a4afc15d83e707e24e5c0fc841b00ea0ca4274831b046a09648f5938b0c1205146398e1127332a245718a5701de322a9cbc899258149862468c7924c21acc75c8b3b12ee25f49cb8db513554e5e63c876724c23ae459d8095098a1e6495f53958d66) (ReplayFast.packedGroup 6 0x1bc49c28fb7002e49146ae82bb1b8222641f793a382ce106a7dbc6ef0dd6147437893a31f6e22646ae927f0032275a7dbc6eb0d66106c0b383ef058a0c549c0838301ca2b3c30d8fb715ad4e069c0936d15ad4e8e1f383e9058a05bc9cec67d2733130c04a53858dd61bbc28e8ffb02de19f426189d7056a084411a938195b22b5c9bac7410f0a3ede7db8acea6d749fc5a853679e7200648618a171e7a35244be897b008a1d045ca900d004148ae20e845d08be34aa79cd22b166934ae8618a171e7234ac79e51ff8f8e04d4344885926ce48bc9ba88991b564dac20e845b249a314c55a8a6523fe29f29bad22f1aba4df49ba8dab0896223c33c86f107de005c1625375a6fa4dac9219374a6fb1bbc44253759aba0b141f6867911094dae1f48679111d4d9e80d8deea6b30fbc18d816d002d4d3e92081c9259d4cfe28384c2a5b31a0c33f81670ade01da7ddc6891f7549760b78b511ff60fa43439155245e067491ac59f0d61414e91787330a9a1cc209ac1351eb938fe4ef9235045904d682981350f8a1f1c81887f105720b041318e3f0dba1dfc1f890311b6221bc344939b23e615cc20885ed241d38fe6d890310fe20b0415c80191a9238fc3f791f3083a19f41f483830822497296bc19d07d94b3e00a8f38a0a704d48188db120a62164952816d0d061a1c2b9868902da21bc1f8916507da107422482b910fe314c96b922f0d7e2ac2952c017253b00649a35293a45e42da948c383139d48be34d9292a0a7216482951db8c76444a829c7c520a636c4818904902da1a1c4dd86250c5a041432f4eef9dde08b2829cdb120a6490482481c50fde47264dd862ca0a7346c824816d22663fec8f95049803235248244135826a3d727c5c44720a504d609a86b310b24d2a7bcc40b1f1531e6205886e88e321fc43d830d0d124554437870d059a11c209ac8590269253e4128d4e8277353c48a8324826b1f143cc813523b604ec56e4723842a0cfc11c82088277253c09a87c50f8e1e6409d8b0d14ee2c446a28a8f088a2c445868c79194613b411a86252392197a09dc94f026a1f143e380670f321c8c33f89bb0276189431681070cbd04ee3cc81350f8a1f1c033894f0e461a0c33f89bb16a21894316865f026e1da409d922f1ef245bc1f1856f00824dac108522f82da111c1f28267245d48ae2ba8096a42f15d400c47238e461114759865f0c4a13b456c8a4315ad37be03a8dee8e471a24435886f05c24a9420e83f107d2064435880750b0e1074344886f07e20f9c4ef83e902da19ec0b7886b05c2485c6e092450b621c8c5458afb081a37ac21d8bc08e471c8c56c521790d621bc17082c505f2025426184ed242e2a2c57d840d1bd63b445e0521794862b624a7c7990f8a04d44a791db95ba2b5c56791db10322b628edccab26b1253e09a87c50f8e1e644a7867f137618b4312865f020e2b749b38bcf26fe1c8c9c7494f826a1f1c34493810d1222944a7841d179e31166298ab8979f399c90b494f9b560fa41f381910d6216948ed4723a6da328a09ac7230f8a1f1c09a894f179e17a43418167188a01da4a7c1350e461f143e3879924564d4c4dd855f0d0618342368703079e19843168a1f129e2b72492c92521a9253e1af8ad915ae435440c89250e8221ec03c894f0fc548ae31d81f31f49253e3a08ca314861fac40085bd06061b544a78912826b1c8c3e287c7245604d23bdce0710d904d6948841d026a1dec56d41358f324d3c99f823502691dee3cc877b26d604d292ccbc5178104d61bd8383079a04ec09a8fa48ef7399c90b84b926fe21e49ba92cf26fa2b245468ab70ef6303290bd217247e435451a89f9136a0b6a91fca3913fa26e416d522b8e461a0c0b687c526a626ec5a887c70f3218b4312863b079a04443b4922b046a0dec1f28457245f08446a48575008148ae9178adc9fa3370426c472585e2106a391c69b0d3a01dc3e387230e4a31164518c45083a111c2248445245648fc7328fcf254e178c86a8a16988b0cd4451916f25b2128462281eb1ff60f9c92c82b505ca13641c147258d361a7403b87c50f8e1c9431289bb1a721da48fd47258d361a7403b8335114645bc7e887250c76111494e52b1939e25dc4e489671a570e5c8ff47238f321f1c3e286890e464b5c99192b106be2b7443587ff10de34ac9d4887b0da626845348a2124622b5c8f08c64a5634c8c437934f275234ac9be937e8e471f1434d869d00ee1a2439189bb10de4c8c958841d1a564e066298abaa56334e46e6886e9a731a1c0b782b50562011428885488e471a6c34e80770f8e019c312862d0e461c8431d8d39038a46cc2348d49021a0de43b493851656010291ac2f107d534e61e686891ff605bc33d8a1f06f6130c0208c6b1b8134ae9d4887c98f32c345218b108a9300640b6868680cf019c301854900ce16a405887b909d515263d880b0882f189431d8d388163019c2d48c790ece13a40588d2b0d3a105c343801d09d6152491a8689256205c40db873511464a62958c0670b5231e43b38417016234ac34e80770ed613143cc92b0a6f3101455c44d989b2098a71ace351dbd4c6670993189fa31a7439287231fa201da9baca6b15ca2b9c541823f24654a6694c8a96a6db29a411f8a80a647314c55b52d991460cd48b784a1093a07cc1e552d798a6))) (q (q (ReplayFast.packedGroup 6 0x1ce49ec8b97159e2a5c4698a3f1de621fc20e842f164a2d0c0ba8de500ee0ae42098ffa84df04d403587d30bd64f54136826f27be36ec555426f8bd64f5413753df8f323abc690873927b22e5c2f593d5152e234c51f8bff10fe10742178b25168605d46f280771d9a3fec15c816f167a275a136c26d15ad3b5676a887d05fe0c2413d5087a10e1cca9eac80b00ce3662136c26d14d140b64a1902c84db09b49ea813527be1f4a9f0c5db0e254f7e5108a3f11a61e64690873927b22e5c2908ad327bb1b0c3628b251a9e2d0c4a186950bb64f6e43781810e254f4e31286270a16141c08692f125594f0e36186c5164a2d0c829c695081221ba7d7c86b0d1242da136c1350fa64f5439c806b19b209b2690c23d104a34826eec5990eb509b63cc826c84df09bc6dd8a1884df029c052826f08ed36ee2f588a31b7620347e74dbb80ee07c48294d99901615cc34d85ae84df029c052841d084a11e450a83f107ce36b41f482b902de48bc87b895084db234c6528a3f172e17ac38187390d661484330826d04de0ea41d68aab149e3ebc889426f97a228849ec85eb04de2b3c3698b25168605d46f28d2f1556228c7e7922f27a534be2048d2f10dd09be5e88a2127b21c0c35986610c1a18dc9e189631b762aac0d09095150211d431283f107ea2f5c2858507152e04340208ddd08ae36b2136ca210e724f645cb8879036a348466b8f550f0216f451d89630116366427d8c550c1e249c26688531e860d2c137826d087d234e40188d322ad09b65108a3f172e3f8426684091e8621bc136934ca7b300f401d8784a7af0e8c76c53d5826a2b529e9c07727a315cc2d753c3914617ac31b93c30e5a203491753cf80c62d0c4a48b250bb642543884cd98f32131466c80b09b7708fc3c28dbb06e14f366968c731a12324c5218ca521aa0b742ca81891fc14f263598fba9d873b0c25884ff0aca24fc49b53c18b7a183c25984fea4ff07cc5fc50f5836e062c0fa4bcf8bd618dc39649f786061faa035cbcf08da04d46a987d30a421e649e0806b147226e45828b0b14ea409c1d187f9100a200c033922313ee2a8c87a8ae7279249fc57e8df300c63c2c9e5c933099949fe45185eb0c861a6497090a92476435c30581f103e60cbc93f80dea7931acc35f8afd11464f1634c90d6a77b21ec3c0887d147612a46cc84cca1eb409c40188050ff226e44fe8a390a424ef441193c315fa37cc7568063212a1b144a490f4a77b21ec9e4878080d7354c03593bd06be354c290866110324f149118d2d172e34246498b650b2a0b740c48a2f125624cc49e806300fa41629e4c4ed0d664eea9e3c7fb0ffa488c6968d09192616540c4834d1b4e3cd29e2c819146227d4538887b1486478486a85bd036a015c5d053c1a7822b629e1c8a30bd618dc36b8fcf245e1cb2756c8231d5901ae539806b16054f0656a853b1a594ef69de8a7316064efe10f8d2ca77b354c40c887b0d663eec5388cd715112f3e3cc8135179e399c6a987d327724ef451c89fd13722c145858ab714ea4c8c9118ca5085e3fac8378405043e1a24262835d019e061c3058b430c622c947798ae6a77b4ee43cc81350fa64edc40c8a4310f613b435993bb0d6604f47dd9202a77718c43124fbb9a123eec5b2413d973617ac321869921ae3e9441681b70316019c0fa8555027a182a9dcc13510b54ede55a8b6316054ed6072812ca76717a403b53b187520eac52253af954220645514ed79dae48da9d6c0ff00814eae3a18780a5e718b42a086269bff06443434d1989ee34646ff50ed871a29fa835c38d150104d609a8f5c8d03012452f453382ca1a0a09ac1351f59120e45b89490a6504d609a8483101236c43e287c70f321a026e7c1b320d51a063308dcf1f8236dc38192f321da28d44da868114e543b61af8661275627445068a6714d60fec634833d1de643b43f882a526860f6c43c8f6902fa35cc47581aaa1db13dc43e8c0d0f0e10dc21c874521d94eae3f882a500ae4d0a9d4c20f137d4d0e1fd833d07a94bce3f882a510b229a46ad805707f60f5293ecd1720231d148084dcf9b9e3f046db86d70fde15ec4dd91af0c5a043c97880409f83216454b4ef5847a3bd26e7cfc11b9e2a827e0cdb70dae1fbc4dd86250c5a18ec50f8fc10d05373e6ad8e650c1a276450a8a6314f608fc5a5907306de10ec0728dcf10461fbc463857b1376239c42c8629174618b497886d712c2197c059811b01f141ae0d4812c8a6714cc29a858f0bb9120e3cc81350f8e1f1433084831482270458a8aa7252a29e43818681874631a481e8eb520d5120e2418680924b053c939448389060d7c330927d1b6e31a481e87030b324ea49798a0d14ea206468e8924a5e70cf402b8eb5074643545c483f9091949f64ca8a15152a2a845318aa32686206493e8a4310f633a427685bd09e21acc0da8a99186e0d043168b7901ca041c05d91991491120e24192f3275329cc9d48b0aa5e74bcc40c927d1666015c53053a980ae49f29d2d16f23694e168b7868526cf1fb41f65245881e1d9617483e6826b1d9409a5201a4022c52915d1550d0547fe6b98ad69f6f13dc9b687849a57117c22d845d002a48aa594c57f16751da63e287c7026a47fc42c87691f6e107422e845b08be099c9b58d2b26ce1bbc59482109f6f019c3cc888f0dde) (ReplayFast.packedGroup 6 0x1ac9758b3d241e37348fd868916a21a0c33f936112e1483e09a8b3d15a948362b990e4a3f701d415c8c5310de2acc1f891fb1a6a08944b84b3d8d664bac03587cf0f322cf49078dcd0572483499f868916a21a0c33f897726c305b42bc8cb8a67f01d4629886f156a0fc48fd8d35044a25da906c6b31b9a3b343598dcd06660ae403a82cd25d64cfc0b78d350d0e103c906533f939600d449489510d861b14469928f9be64da2907c6b30d324a3a6ccc73916620e7c62988031e6a34bc43c81b5085a1e0460685bd12c52cf63598b3d1b32483c85b52d7883a0fba907c6b325d6483c16082bf25ae1ac42b9868702de275a96bc19b02ce1a1c2bc89d721f3497487c8014a41f4b5c90786b0a5af059c96b52eb8af636c48188548a5cf059c343520d8af217b4906520f8ae61fd26cccdef21ee366259ec6b300d64a4c35982b9167a0a544988d9996a23b344eb4cb9a062005a498c68909df314c555426f8bd2366209ed0fd157101ae035813d0ff229dc09a8b0704db338458641b7834e1c3a09ec06b027a337c5868135160e2c4440c93c8827b01ac09a8a77160e1f4c10f826f036e04f41368aa5197236da136c13d026a1f4c0358a77160e087c13781b727b904f609a87d300d629dc583821f04de2ae49bc89ef09de2a9409e826d0a9a1bec90786ff0392071c9738930a41f22942bc85e1273e1fcc171920e8a9b153492e929f9ca646944e4454d88b2115c9678579253e1fca136c63125d61bb4374826c827b1a6409e932d0dba09b681892ce836f4eec03386b3027a36dc9028aa50c6206dc975933f22de09b46d6854ca67f4de427752eba5e6043c9e9454d8a9a2724955c16f24ba2eec1f786ed057e005265cc87f1972015c5524cb98bd64f548b793bd10fd13be55c84ef151d1aae0318b4312921aaa596c82309fa1e02355cb250bb632e2137c06b15b509b62238449259d06de2f0850b165904c622c8457259d0316872816f139101ae09a87d300d609b49dd826f018a1fe44068de522aa2cc481e8ab325562a7a062c13504de29c458189f5146209b403587d50fa604c457c8db707462a7c6f981b710f64f745ff887f104a2acc2178b251662101462988db129a1a4c403821b064210041ae89e3018906de09a826f00d609b40988db7153e1f4c9dd81b70d5537368aa90b68d5704d41378a71074601ac136813115f227d451889b115660b6c5988c53085a1c1c3498fa3278515362bd933e84df04d43e9806b04da4eec355826f0ff22034416882f1bca45542a68db71b9a2a8459892ab1569373609a87d31b6e45543fc87990e724bac9558dcca5d7409c53152ab82ce4e122a6c7f90c861cdc0f8818b03260654342860b0fda131489292eb22ae4d82137c6ab026a1f4c035826d2776019c09892ab14e636dc550821f074621fc9ee841d156a229428f840506ba4594067860b0a9a09ba955c799026a1f4c035826d0d5604c46e692ab1b6e298c9eec87f083a4fa2955c799026a1f4c035826d0d5604c46db93bb1b9a14849eb887f083a4f74690873927b22e5c95553e9a7764f029eeca9d278345bc8b252ab947e234c5ff8d47279d37366e6898d13a228345378a651cce21ec411882505b6234c2178985245b37cc5a24dcd8e721484733887b104620945cb93d727b237345588df320de3fac9e74dcd90fe10bc59288d3147e2d0c204886f19ef087c2aac18706b9147e344915510de0ae46e6413180ce04d43e985eb0c861a6409e932d0c161b5c36e851f25e21fbc2aa857b0cfa014c09892aa8d5704d43e9806b04da4eec359813d19ee482431893c1101a455491586ab245a182a9e0c1350fa601ac13693bb19ee1acc09e93c127ba36dc55053dda77606da9e0c1350fa601ac13693bb19ee1e645398ab5130a0ea4359813d15f626d44fc8a3505b610b483793c2a777202c2b985e709b61a7c2d74cf7826a1f4c035826d0d6604f467b87f9101a455485b879916d236dc7154cf7826a1f4c035826d0d6604f43cc8cf714de4eec0db8db714c50d8e9e0836310a54eee50689d1131a2994756c8d3130a32949e14cf78e7204d43e9806b04da1acc09e85210f3219845cb93d91a4233dc23681b71d5a21e47aa878119ae13b451f88d327ba28b435f93bb14494f762de81b50116345c4938b7b087e4f048f8885312c60d2c62a4ead8e724f645cb887d1b6e4f5c54e8a3f1be61b1475641b7a2de1acc0db90b7066a0ae47669212836f45bc0db4cf78f32348439c93d9172e04d43e9806b04da1acc09e852119ee2ac450c8a3f11a64f729f3c0a5014e11da67bc1350f324f5c67b53bd883a459267bc3a90f32348439c93d9172e04d43e9852105b621e446993bd19ed1dae8909154836f1dac8aa413d8c861a645cd90d71f4a4cb487b882d1146062c0db8067027a07d4978860b01b20112136c26d15ad4f9600a8f3ca7c716cc3c0476b85721dac33d83ec84df211c3f8830f05da0ce2136c13515aa29a4136826f261e09bc13681350fa614843cc89e513422b4c4698d47147e34845ff93cea3e33e6474148d7a2de235a209c07323e109be1d1806b026a1f4c2f593d50e7209b43cc8b9727b2348413786d71442104c5ff887f1556234c51f88a327be05d47418b43152e2c940b3843d274a2a029efcde524f136ee19784471f7e1282209ceaf1a42)) (q (ReplayFast.packedGroup 6 0xccc38c4ecd8af63b340b386a10d09147e9c2922d214e037c09a806b0f9e09ac3cc887b10fe1074186930f0a3e02c48949139279a26d45728afb26fe2ad47f58e951a8e3e541af8405073e10bc5a188e124c2245c2df86451e594f3643d887f261e0c343308739172e4f645ff88d31fd64f269e48f951a9e10bc0d88d7315594f268998ab0a25321fc20e851f1ca64aac8948977261b15ec87b90a5a14a48a2894c87f083a4aac43d851f261e394c18687990e722e5c9ec8bff11a63fac9e4912922730cdc9e0880b0ae644e42d787f307c620e498653c9a556394c68380731d9a38ea894c41d04d6198431a91291f2a353c21e842f14fa274c69d861f21ed44a652a8ab1074a44a29c2d22d214e037c09a938500d54d4e34c86d70c5e4d4c4dd8624a70b1f3c34c80b104de1c0c135866110f621fc20e830d1a0e18bc323872b270a28d44fc89b515ca296455a8feb074a314c59885991e6a44a46f3885117894e1643f879911a62e5c9de8feb27094ef605480a3144a13dc29a5385883a09bc381866122ca0fc4436886f0ff23cd40ba9369a24201da99fc4f71ae102c60588f51200a3792916c0df00d61f3c9168a95158e28744f0899d0faa2ffc8e2522d80d61f3c56390a701be48b456188d31fd637cc4ce8a1d158627845ff887b104a4f3a916c7cf158e1ce413788d319b23fac9165311888a4f02916c6990e0628744f0899d04d619845ff887b10fe209420e8d070c8e29341d2912915521cae19b88a322de128439581f127bd44a620291289a0f182c8b28b4722de341a853d0a715b547c61d883370f9e09bc45184a3093a07c40f581f300ee4f7c02a82f10bc60a6412986a8a14f037c09a806b15ae429c56a8ad70faa2ffc4f28a2113422a5c8e2c33d07f6234c6348f9110fe3da4741890d030e05f41ad8219264d429e56a87390f3247144698b97194a4f645ff887f261e0a545698aab1a8e3fac85351c58e7209ac3cc86610e06234c6528bff10fe2e5c9ec8a21052a2aac7f59133880a0e7c894cc53085e3cd459ec08b030647121e8cf9123e109be2f493d481bf04d403587cf0f32037c583826f22522c42137c0df0d6601ac59e826f154a0f448aa922b21ee19fc2b9807702c205944e485330ff240f21e8cb0d0d660b34406896515fe2a9451e8a01137a4a6c34983d084df28f450089bd0d66373440683330a9a4bac137840f1572480492682da9d5b1a4c401886a967b037c56d494f861221f21e8c6c30d8a3e648f88c6f129e21f2137c2b91a6a4cfc4e440c5818a1a1a06fc13500d61f3c13587990cc209bc6a980df146227d4581921b158a2c146518a4321aa0c242de8a3b09e206d468b890d127e241c63f8205048a10d4181880105a621b206fcb3d04de04d40358d530d661f3c3cc8cd907a21fe4435868901be205c2d0867e81bf1fe4436912901be36661fd8aa287a333643e787990cc248b46cc87fb268a1fec8478c9310324f3486a87e507a228526ccc7cf0f3228e44fe89b916162b245518f9122660cdc55b8ead1b313e464028f90a2671e6451c89fd13722c2c5648aa311a632948998c69067a0fec46989b913fa28e43cc87032622366479a8839156e0fe40be8385074a0f5c52d841d205148b63598661225228e44fe89b916162b244698ca5245a45549158b510cfe4b640b3816d12fa01dc2cd856b002e0cb47f59133262326e44fe8a390e06366491d8ab6a45b037c894c6b30ff63eec8478819103e28d44fc9129158d037e1668a3913fa26e45858ac911a6329406f9133a2661b0c362922c81bf26e44fe8a39066601c416686b304d6198438186991b322d4455b840f114647ec06f8a5b0c160e943178ae70da21b4c74d84f71a2e353c43c8bed120e31bc49c840d0b6a091259ec13515aa09bc3cc8b3ca2672bec57e89ad145a4f3259ecad715b228844d093cc905f025c2bf426f826a2cf413787f9105e263e81e8a9e905f09bc6f2880d105e20b43fc8b3d0d661e644c791552456062c399879910d640f454e86c30d8a1a4c7f5920e931f05d4359898f211e2a5c436886b07fa2b4c36186c50d262b5c4f28a2126d1263e917873303161a0a137c6b3026a263c8d2826f26224554899922aa62304d41378ad4a26719fc2b9807702c20594299897084df263c59e86b304de3dd68d29155245619fc2b9807702c214cc98887f084df2cf44c791a50d661e6413791330d122a5c7ba89d70a66068456986c31f321a4c56b89e5144226846528d4f26273fac637513390de21ac17093129eeb1a0c33f81651ee914ce6d892f084df019c359826f245e01dc29986b3245e43dc033826f00ee275c6d890f700ce09bc97892ed22654cde97889d2931f2cf43ea86b3026a0b344c789b114622a7c99b8af91f3231a481e869312d54cde4b28ad49d9b15ec720498f8d662cf44c786b3167a3b344b282cd0f321a24989c86b10064a3c36186c518d2483e4ca920ea51f31a454e520f93b228549478aa092cb01c403a8699173643dc99b896502e13b3659e86b3241e37bc4c7d0f700e23b344c7868302d6259697b8964a41f483c59e80710d664e14341932d02d64c4a9c2c6b326c343dc0388ecd131f024c4c7533f844a0adc17b520f967a1a246348a96a3f70ef40f984a49f5f2a545df8aa8967b1acc59e880d0ff23eba59ec6b3026a) (ReplayFast.packedGroup 6 0x27045208f9b194e3c9430d823501ca0c6c01782bf15222c4c40d8b5a969f01ac0b586d90dba46c409a8abb16621fe48188e328cf701ac0b581350fa629e45a78aa70cf636dc5848b0f0db21b742f591b1199a33825a7c1350fa614840358a7902d61acc5848b0f0e722c544e08a410f3219ec9dc920b043e0e8c81393bb0ff2200c402916f0ebe3b345a78aeb1e1633666828da0969f1ba43768b4e999b0cbc660c7f9247519ee09a87d30a4201ac53c816b0d662c245878739162a2704520879915760ea466c8a3f0cf62c0456e8c7f14be192c202821f06ba033c85a4c7f9986076c34986950e222d0c4a285db0b6e4f8a33dcb15161229e455d83a90cf62b74321860b019e330233dc6d90dba46c434486770d3a48bc1378c7e82d704d4035867b154e4ee481e8c690ff238cc3448f7526c219fc341857902d64bdc8d84965867a0fec34c8b0f0e7228144e08a410f320e944298cd9193e458c5c18c7d16d60d5c6378219019e2cfc30585f10c5e2baa33dc06b12ca04d45848b0f0e721e6433d8ccd1c662c4c90587cf0cfe157c66f8acd16122c4c3fe8e33079e1ce44e08a41160238bc265875d04323eec6f987e91e5720747734cdf959a2c243fe8b0f0e72270452086610e0621b42068c9f1e6a3422666cb5119be43dc8b789ab1016483233dc06b12ca04d43448add22aa31fc207880d05724bac33d83ec92cb01ac09a8b0912ca10541f88c9316262b746e6880d25d64214666467b8cf605bc97789aa999b2d444d5907f0a6525960358abb026a2c2458a89c1148233348028aa707ea43f464987f91c66200c40293b90d06053c4b28b011f3231bc4628b431216237448b932f1d7a0cf41ab86451e564c9a4b2c9651ee9449600383490402429e1ea83db08460562802c06b199a337c09a806b24953d965988aba9a0f0aac3f287e91036159266fcb5121ee26ac1608dad07da07040b38de50a6533367af8aba98ff38cc4354b4f8a6646c44d582bf1a6927261878846925b44940b388e7862e0fa2454c40f22de48bc496472b865e3efa2a6c55f0fc5147e5528c8f151d0da696f87d286070064746426f9bca3972091d16f088e128206fc90d127e0c0c63f40b187620244700933280d7037c0588cdf0162037c09a93730f3204d403587cf01be02c4137812306d22c2c82e8aa086d31e6409a806b0f9e037c058826f0246354c5ff8b9727b221ec40c93af14724712137d2251aa609bc51a89f9136a2b1c5858ae50ff61d7464f811f1a12324c7928189115231ba137cd5304d609bc5ff836909ee35cc072803911a62e5c08f93bd194a290c5f6887f1e4a2d6c11a841d03622a341c0802f01162c941c28ab712322d0c991840508e3060c2ec43699b6a2b9a137cdb51591048e05880df00d61f3c09a934b26e61e6409a9353079e354c3308123146a26d45638b0b15f61fec3ae8c9f18e6047c43d84c71f2a208440f8219121624f415585650fd1048e3cc813526a6354c43d887f17fe2064412841d147227f44dc8ac915fa047c7ca8d4f034210f484a842f151a1c4455b83b11c02174c6248091046a094c0218bed0d52485c9148b4e823f20143ae82dd10d902c608f80b1154a048c03580df026a2c1c57f87990f9e2b2c586873917fe28f450089bd10fe327c1e840b18246047c85380df00d61f3c09a887f083a049c0b7925d25563fec37d915526d602c459d81c70ae6255432e8d06824f394c94f89c9101a37942bd91552009048e035811f01be048c552887f1d5e388420e8ab923e22a3a091c06b0f9e047c5658b0d026a429c34c826f0f32037c58380b10d321ce45ff8a3d140221ec43f8825083a341c3958ab9240210bc46389570e06198464f8c5316621a5c3fc81750a9a44a403b411fa14e037c09a806b0f9e1e643308127136228c44fa8b03158a047c57c8d4710fe2ffc74a841d02462a7c9638e211ed23a0c54488eb07fa21b416f82d506d22b8c62c8d7310a206ac959436987622a7c7498a57074a2daa091c135024e037c3cc806b0f9e2b14853811f15f221fc20e8b0310f620944fa8a31136211c474a8bff04d61984058812315c644e462c8ab327922144202839f1bf62cc2091ce5325564c344b8411f958a2c0c4fa8a3113621c0c9a98ae309ee35cc7cd887f17fe316479288250362120c42688510be6231c68b8785115e239c5ad81ff1e5a047c0918358824f147c91687d501be1e6443d887f061a0da4093930f199a27e44da8aa115ca2bec7578de91f323e4474a8bc11e1216fc7b38bdd0242186a666d30f0f322ffc39c93d9172e21fc469926107a22a647f58d730362483a093c3690a3e037c43d887f061a1074916806b0f324c3c899846d066e33344fc89b515424bfc57d8de91f323e441d88e9517823c245ee8f65039a049c092849b07e24a12666d1330faa1e645ff873927b22e5c987887b10fe0c3420e826b11a649841e88feb1f2a483c481843d212a29ec38883b11d2629241d28ccca4c3471454e5133a61e21fc3ea826b0f32198499e8739172e4f645ff88d3226647147f58a93085e483a1b4c51f01be21fc91690a700d61f3c9a98369083a4bfc8f8933c86d31c0c43f841d0faa09ac3cc86610e722e5c9ec93bd17fe44cc8f891c5153229ec27b8d7306d22fb2899c8d317fe21ec43f830d238a3fac8998a92a253)))) (q (q (q (ReplayFast.packedGroup 6 0x31cc64987fb16ca34b45cb8595081a10143f4881d0432286477350458fa609ac44b8d5310ee1e645828b0b147226e455b8afd159210141cf8c9f1fd6492c57386951d3613dc6378b430f0a25b448b830b0bb220ac857913c9f773eec3128e912089497e3448021249548b69168ae6a4974c8c906cd0918a62aca905c9ef1555466e56b8acf1d362af2659d2bd003232ca75ac02f2336462475a4fe5867a0e7c1f98ecb10a616d47f24eb5a41a1acc017919b2546008475a519b805e483437586b30042225c75ac6612506354c3cc919b0a421f3c733920b136228c44fa8a7115662a7c57c8ae31d6a0fcc63b8df30d260cf41ab821518de214c7978c9aa417488c905903d07f61d646a1520ba44600ac50a93c71545466e941828910d21664987919b241626c44fa8b0315662a7c57c8ae3160a0e7c7658df31f3a20045a1881b103a2c92905c7fb100a2c2c4fe89b9156e2a8c57e8ae718b231dc7ca8f25241541fe54b8ad515b21fec83f522d956e2bf452d8a8d005b076c016520f9b9e0124191520d805e00844e98683029e223c8f8c41d239348dc54f8aa316c62a4a7ddd2f32391274e3449282804300bc010882d13a60b647dd513983e21cca7ddc02f1f761fe444286ef218e3a32899c887005d3a3681e913693a70084406802f1d1a274c36d929293a700bc010882d1d1a37940b38b492266221437786f113a64cac00c801713ad274e37886ef0d1236ac33b83e916ce117492389d2a26700846f28e8d02ce00bc40687f90d42373459b86850de24cac2bd8f3d08ba394c04a4f3d9662284a746c0210ed71fe4144d03d16622a4a010c021227200bc01088991f7614cc42d84130512469459b88850db61dac3e78cd31cbb22648634cd3802a44dc9628f3c8ed700bc44c87d3238a4b7a144c02f1132104c7dd85330d321a849ef91c50f9e17844f98fbb1812222c20e8453090244ca010c85b005e1e6414492a30ed6334c3e78e5d234a2cdc44286b30de21b6c995853312f64cdc4a880209cbb1a648aa869f238a0ccc423476b805e216c144876b13e6469437885330db61bbc35984132546019c72e87cf25c614cc1178415234a0254746922d23e53a3620a925f110d39763e985ed108e0cb49878e8c8ed700bc442828990b6019c017889710721dac20a920d0fa647c435986ef0de21bac4418533261e39748d293d11d1a04de04a828900ee059406d860b033e197409b80cc851320ec90782b305113a367468015226e284c50b919f12f600d44b88929073e2dac7928c591fd63e54905c2190be62cfa72ec6f10dde1a248aa86771cba3b328f8c76b1072019c01791f121ee2cdc34193d124153b3600a80191d994836017876b082a225c42d80670f9e483437786f10a6608bc4f991a525c64eec04a920f00ee48b60b280db0c16067c32581faa41f0acc8c1520d90b64eec3b5802f23e243dc59b868324174bb42999314a3e31dac4e5c68926ad1dae017889710b61e6466987cf22421acc37786f10dd614cc987876b265646944bd93370043272c4bb803512e224a401084f718b20e7c202815b1fd61ce479287850be60d540ff92d2a24344846e64cd390b600bc733912122aa42dc99591a5166e1bc499b853312e2259c2028cd2a38b221437785eca3131b6c44249d3802a314c4e9513985b200ba669c15b19a544ce00a92b0a253221c9be9214a0ff43f4555500588be22149be9247268d3eee22a86f111153dd6555935d152d3b364b08bbf13a5369e22f924325393686080804099bf06940ef4ca7874a29224b2c315041e09a233dc16f012d05ae4f38dcc826b21b41a68da680d70b04108402f82d61acc09a806b16122c3c39c8b15140a270452087990cc219ec3e78acd005e2c044b28cdf154e351c1fd833d1fd6324c4298f9511d2242c6d08aeb194e35cc79285f303562cfc10292b29b43198437486ed23620be4683838524ea0e942268e9314bd341e19e83fb16d60d5c10c8fcb01764c9c994934299bf2c245878739159a2c0456e86b3140a27045208cdf15d6329c62c8d731e4a17cc11a80e51fd63e5459f824115220ec4222838099bf0f3c5668b090e722c0464f86b31382290433086e90dda46c417c844719be38cc5898e2f1fd61d742638f950432242c49e8d0699bf3b349558e5313552596035867b0f9e2b3409a8b090f322c3c39c8b15005e2c0464f826b02d61acc4e08a41157625945538d4707ea43f440288c51686237448b932f067a1914666c85306ae2d3e05d80d492cb1e640358135161205ac359867b0f9e2b340178b1516022c3c39c8abb15ba229450289c114824cbc2028feb19262c4c766896515d6329c62c8f250b6a17cc9694965880a324c5898acd1fd61ce464f8a051382290437486ed23620cb415f89650ff237943ae915702ea084c10c84c718de2cfc68d80b306324d924b2c8471ea61fca017c06b0cf605ac09a8b09162a2b740178aa7169e1b6436e91b10f9e2b3458786d715d613dc3598c590c3621440728a3724ea0fec4b2835714be033c3239188969f01ac0178aa7026a2c3c58a8b0902d61acc33d87cf159a1b5c5758703138229043308abb07ea21bc4368803100a3cd462c818710a24cbc1ab402f8cf601ac0b586d90dba46c419687cf0dae1acc09a8b09161e1ce43cc8b4f088e2b345878aeb09ee) (ReplayFast.packedGroup 6 0x4c8404a4cb98af2279a3ebc1bb038a052a3b4c5ad0cfd008674d802115b504de230888e804300843e387c5005e1e6409b87d70dde1bc4375885919721da46819380997320245a48cb925391f5e01081370fae00bc77388850ed320b43b44ee79012438497587f11b620b049a38df988be497404947d79bf21f5c3b44df9902a204c0b3922a8faf20248904137805e04dc36d80210f8a1bac37886ef0d661f1c3cc8ee710b23edc3eb8ad9117e2af45678df915ad3ede4048413238a1fc497893391f9e4e5c1614f638946127c19a84189dcf00bc09b86db00421f1437586b30f8e1e64416889911063b9c74d87d7957a2b3c8ff84890fad37e63a08fb68faf2af456791ff00722a5c66c8ad9051237e43eb8ad726ea207440d8aab1fca2b4a773c6eb0de21bbc35987f10fde4bc415293a90af621644eb80b3002a0acc5678cd9152e47cc0ba91cf1ab64c6c5404137805e223c017813711093b5e2cf8686864f2b5c9b683269d6b0fec89b41379d36107409b86891dae2a5a74dc859004104de017889926ad031633c8ffa804300840178137018a355c5a48b1108ba2c345838739147a1e643308d3a9bff2ae45838b6316212d268188de502ce2d22093cd5708ba049c940932a818b00bc4478021005e04dc22e845f259e03149be49ff8af233a46ff8b3682d715e40b540c5805e008409b8b07161a117422f92cf105a031458887fb1ec62d44341867f1e72059c1f083e50ad601dc8c1822519c229da062c57925d6031209bc02f026e2264443802f026e2264010845508a627fa746c5f30d822d62674cde51b6104de0108aa5005e2ae409b86db112e223c1fa841d19d22a3c1a1919c826f008409b8ada9a0f1acc385413780422a9455c83f5160e324c09b4ce988c611844ffd37d259d24963448684826f0084552802f162204dc4428925110d27be1fa90fd07aa1fe47b7492580422ae4010802f0dde43f43fc934e826f00bc0108b11160e20b45528ab907ea2efc34491a5124a27fc37888831aae14cc09b89ef14ed04de41c882d00ce4f443e78415026d27fe341814f215649ca492c6eb176e1a0c20e892489a3112c4474021805e134444c92a30042354c6838e8d160646245718a31136222643cc8af91d6a2a7c2258ce9158a1f3c538888b0d6627fc6818a8893ff47841cb823f13fd33a651889b1113233a427b881b0f0a222c45f86b31d362a2275ac7991dce2b143e78a711d6a280e1cb823f0686280a79ec41d11153b9e51889b119d213dc40d878516b63ad645f8a8896b70d0c42985f10be62d6c5ac86c11ae53a3601784d111320b3c7464e9b9ae63c945ad4e8d805e134444c8d070ff6221437786f11d1a114c8994d07805e134444c9189004200bc268889925462b9c5828d5310ee1e6468387d30a422c2c53a8a3f137228e491183a3043e409c682899f10062d0c031896f1266133425684a916fe20ac3c04d07805e134444c80211aa62c143cc92a315ce2bf458587cf159213dc74d8c9f0f0a0b3c4dc89fd14722a8c6f9830b09ee21dc330833d1fd6214c5a188b5119231bc2f885f3110a238c4b788ef12262cfc359882b1a0e090404383a51e59336651a93bd143927fe3c289ff16f2185c1a2834701ea3152503c017003225c2268c02f140e13447dd86f10dde3ad46ae8887002e4012268c02f1dce1b6c3cc8021005e281c79e87cf2546148477386b319b23ad43308fd1136228c45598af918a61a4c34a8b311002231449784d11aba4afa773c7991e7a1f3c0178eb500423b9a79ec02f140e46240178a0725463ad40108d530f323eec359905b0d664c3c9db93d91e7a26c45628ab315f22b8c79284f718b210141cf8b310f0a17cc40085b525a53cf637886ef0ff6357479e505b9a0645aa7ddc02f140e221269dcd0918e6324c3fd8d2d005616541f8818905ba0f9c63782a5127a1f9482d87e8940f00845038c7f95b22b543fd91fc940f00bc7dd88830dd61bc437786b3105a019c41d8839112e3ad40108d530f32198469d85210f9e399c66c8c7f140e33647e8cd53276e2e5c98793c698ff399c29086eb0d663f444d88a3113ea2c0c5388ab315f22b8c2028b3118a6351c40087ff0d12231463f8a570c96182c067813306ca0d5c11a83410f0a13ec4574fd18de21bbc6498d2d1a120fc4109868907d23fc433e81670b5e01dc7e882b1257133667338d53160a2c2c51c89b9156e29d45739223147e2cc410f8f0b1006336269dcd53005e1e643e9930f1a7645ac9db90af13622b145718a89181a13dc7928d7310362d6c3c250af8f32019c1e78d09215e1a242af85af0d0a4a149c8529f96b21e12942c7d319261fec1f8935b1e7945ae9878d53160a2c2c4fe89b915fa2b245468ae709ee3fac7928c590f0a17cc96a4d3ba57634ec7fd83e907de35248aa841b062a1a14039916b24c300742bf513da7ce28627ddcfbb0f9e00bc75a80210f32216c773ce9124be399c1e78d53227a3b9c503cb0314e22b8c544833b140d3b9e90686890cfe157c6a98ee6a4bf2adc202938aa27b2edc8e38d2aa08b1e141b388529f77216c01787991d6a3a4492f8b51112e0f3c0108d530d0619fc0b6855f13763eec82290af136228c44fa8b03158a2acc57c8ae3151230348508c53166237cc40e881b1a9e1a4c4008c6ea15f3424773c7fd276e)) (q (ReplayFast.packedGroup 6 0x1fe48fe52e796c62b62674c57925ce33a2891d33910ba36f489186ff0df61dfc0e181c7039236ac1f78ffb0d0a106c0398199019a4d3a891d33910ba36f49a9933d15ba448c9b0916b159d4d8e6da8b04a2d72b5c8b58ad2a2471aa46a48303233e448c1c1533da6724cf29b0d031101a379485b8dab12594d760fc819512594d6e5848b0f14f2493c67087f920614d4e04c816d0d061a1c2cf8dab1bde1ac41f6819b21f24d3e9a5857f003e0b129a5c57b0582024a99ecacf15a62aac5408c1715b94ce642e8dbd266f139c448937d266e1bc495253379122139c6d38888a6571944664500591324df48028886a61b295c65e8a88a2531fe44214dbd91822b6a3e8c3bf0fa2219a460c8c1152d2ece3268bb291834c346de86db0db21b7435988c122514c8e73c87cb0c9a17ac008932180a643ba73cc8a117ae07cc1e0865121121f347098cc9029a052c07f8d4901c20cbc2268d8c91834a94460832f11424c8473c8bd703e60f0432887cd0946384c2268cc89cf31d2c02a8e790f9a34ce1df8d3300214c8619787cb1b0d3dd644e87cb0bd621026eac32d1ee9315e44f83bf066e375437f81c918ad4c6e8639136a5ab21246b1cd63108536f656b930d1b7a2a5c98d889f159e4b546db83370f9a375480486fea6371bbc37892a508a64c564488886a567005400c801712f5470640492409b7b4c346de8a969d033a045314dbd9b7a1acc894caab1d5e2b726dec6ef0de236f27bac7cd108536f644888872252482c232831310aa2b546de87cd1ee936f642188490ff2358c6de92b2a25333cc89491c1268d08ae198822b19514c363298ada826b00a409a48cd9042233268cc7a11a31489e0289226a25b118489651978f5a465a980c70301f50b9e0e482e6a5f74a8c4438be5110a1bd43568797138e0c5c3fb92410b4244d28fbc36d01ea03cc8fb498b8f3e262a7f2c03b1fc91aae73a86aaa19f39d48674645873a1912699c8a31a65280e3d18a02a1f305bc87c52278c964bea6bed08f1af945c63a5922680af21dc02b495d92ba2f5a454c8a3115104ee053813a882f145420b4fbf888e45c2173c09905cd1c7e38f8fbe990b1bcc6425149847e4522923c79b19491cae38f872a93ff1bbc4ff4d218f3e34828f0c60526c546ee3a091e0a2b346ec0a351438dd6450a898c45b179941663dc91589dbb097c76e426f80e209ba7dbc6e71f6d1c8e3a287229b6718bc6d94481890243da7f1c1c9248d392e2f58e4a86cb0e8c1b24edb84be3b6a71ac3cf1c693b2604e91308b13162482c44bf897e3f8a032c2f500c932a61de8ca88847108c76452ff814a029c23c41d38d82074c38646bd8976185435e8568910310b44128880a46720741219232a5df1afc6da52578be631dc1f9833d073e3af48b182191936236448a925701a94b8e4048db0a5bf02dc9934f878c4e3e1c316465390aa194a64dc5f319354b5656e8ad3183a2a0294cc65125310a7e151829f065a09a294cc3c310cd400e2ad855d200649a60c6888ea4174c145408aab149e0e4473fcad315563a7452741f5913a17ac0fa886697f3228473f4bd7914219441e088668ca7194c5eb92de83eb2fe439a872d032e06e40fa4bf9913a17ac5fc872d0282402c2ad84bd24d12f5e44e8ad724160ed473f83bf0782356c94e8bd7159d482e4f28a2113422a5c1c28aab2416336c96a8adca4172a5c56a92e3152e4a6456a8a970786482a971c3b924154b7e54b86530f86227443392df0ca2193402a8d331cf22b52699c33705420a8c1059151046212941798d32a5bf194c3e1889d10ce19445b089a1144227945558a4f15ba0e7496ac42505b5462620f9188a5332aac527930515022b3c8c4c34307222d32329cb610ca5302e1c382da8ca72b743299299152e2aac19e84250d06053c6054653a5be2b4c94c91890ca62b5a8c4c7c3113e219c31e86830cfe4a144dd862d021e371c0398071167211346a485790b8a205c42046538f86227c43392990d0619fc56791890ca6365c56e9119066e448c2515189a232462419b85730af217b44245299a5aa227c94c52d5a5aa4a663449298a5ab1f0c96a92df877e446296ad2d3066e4462969d2d325aa1ac2969c5ad25a54b560ce819709494b4e2d2884a9b9337240a152c58f4a29c295fc41d12714ace6708a68a56300544b852858d0619fc4dd90e6a3ff0c641344f7ba6022c22503c015140d1f0e010885715ae008442b802116c22b74010885700421f0c7bd8ad4a38b47fc4ae4f7b804247147bd8a970f9a482e9058a689ef72a5c01087cb17ae1f349428d5b12ba3dec3e6929d94d22a049b69383149d257644e87cb0f9a384c1e081f30ca2052c39a8cc9038a2572942d1ff0f9a39e6534853b149e0fec73c51ff876a1f2c3e68e1303e619440a5814d1f4a03fc34e80e09ef729ac5418f7b14a1473e1058042a283450431351c580422d843e691189ef710d41ca8f7aa3132b4c5678add22d744846554bd78c722f5c8a0c625137642ba899d21b1611448656c881915b942be33f91410d0d416e3a188aea00b114c22a92ce9fa32b9c5a68a5a805b2a745498a7b153200b4524418d81360632488ca1318ee44da0d1c47308ea0bec0d189109bbb16546ee4fbb9426107c8614fb791362e7a773c1ef0e5d33960658ce50d0e167c3414e9ba5e2) (ReplayFast.packedGroup 6 0x218c23442978f960a5c42450fb85d234d27c3caeb152224e452f4c2b98563e1c56250e795020cec87350f995c62b145818a89201a29c26e8cdd11025439e567929d15ad25764ae86dd0fe934ce44e87cd1a664a6402a4f87a58a2c0a2a2ce4d271e10ac2a24ef18db21b749524da986720b8c17683e699f30bcc1184cdda74201da5ced22f25b12c8661993a092ef0ba461983ec90c70c4c4244861901240c2407ca13233e46c486190fb12f11fd61e081f32655119e15c880f0fe90f0e1dc8b9d0d5a0df2193d09508e907de0fb816d24ba4dec04941f78132026c9b5400f864e003c44892a28223112c444400f864e0f0c00781110c7a004488c4111864e003c32986e90786446444f83370f9a4b52007c3c3064e119c778800f0c7a044437486ed10aa227c84487cb00a607dc6d480170576111c19783e70b4e45ba0fbc6ed0dd200740b7801519ba239c311933c82230c9c007863d1642119c1e190892245003e5908ef108ce0f0c1938e13001e1ba4376889f10aa33e41328111003a48a4223832f06364b5443088631f7e128c8b7841107c607dc2b780e102921a1431191f48223146c4bb811099f3005c223936e9357448456b4977913e05bc00a88e7088e0cbc20892d510c2218c31484a3020207da088c9ab12f6259c4be897719f2273a007cef108ce0f0c19392851bde2154119800f0036439c224844704ce08441f286871f0e26ec08886410c49439e007801f164221546a984670786227c19392850cc2265c0b390e70d62146c2e385ad10821e645108f1b1a762b6285bc9b913fa28e45a250a5936227d45188b44801f0c9c23392851bde2c841e190a50892111c82482c5001e2eec90b8511279d003e0b7800f1a69429659084670786227c19392851bde497485b89971776059c87386b10a2216b42d292c100312eee02280410c592c8623383c3064e2c8431e908921f21ba437690a517764bac71d50f98c4e33ac9d58a1f21f2265c00d8449022143e695680c72556111c87c4b219de2119c1e1832710aa2c8437486ed214a2eec4eb92eb802e493e2238d1a97771bb437492ab088e0052590c327250a37bc5dd8b21003e0b0467482330a3608448738267001e239a590c327164215cc40593cf25d60112590c32716424a12778c32707860efc42a924f0dd21bb477883bf00220cdc3e6864100aa0a8415186ad0d520c54126915107cd493e19383c3077e119c927832707860efc778c63d1de14cf6066841101c5493e942889f066e1f3496950b7813602640b680930a920b142cf8e2897774aac0b78449088e2eec8244b218d62059c3438f870af60102233c3c3088a0c9c1da8beb021e0dec74984670dd2493c9a4446788ce0f0c2228855076a0c9c749837b216e265c6cb889f1642127a85bd3c100ea15cc85b85ad21ca26fa927c311062a0fbc6cb889f0945119e19383c3076a2fac08784451c020dec9d78d2501221aa499985750d0e19fc0b386b10b4a16b444f83370f9a212a1e1c3c308ce215483f91fd0ff22a5c71a8c7f9ede4d0a233c3c308ce4462209c1070776104a233c855064e0f0c32986ed0dd20ee4233825306f641fc233933d2481119e233934898c70cb412982a08827104c74943c3864e0f0c42a8c7f18c61acc37486ed26b64f3425c4c6398fe215419393c70c7a0f0c9b08c63249d31fe42a93c7064e18f463f926324e24d82473c8e707d942962bd90a498c7318c78d535ba6b646c2931c4571a3533e63d28d4499cb2ac46088a8687872b7419393c727aa498c1e186b319f10f0e31e8ce519d6189431383c326a6141c0808d491c760cb41268c8c99f333e456b53d5864e4f1c31e93cd26c34d84675862726a63522931c63d07724ebc9318d2519d64f4e0878d489b5338ec0888da8a7a32b643fd8ad4a79f439c34353c790aa31fc19393c7279b1ba437692a5267a40c29e3d361278d4f26118829ea4c74ebc1dc8b9d0c5a3e1c1be824f0d0e1164356816f24c54ebe1dc8d25275e49c29e3cce926a641229d7c3b91a4a4eba891c6250c4e4eac2859122a753189431389bb27514cee1b68e892675448e50f8e498d0e39243414ce58c4e33ac6729122a7734ed431653af8dd21bb430f86a9173949c637486ed24e1349622b8d24a757189431384c12753287c343539185e208ca9c2c625137619fa891c62719d64d4c0884c3385ea106a37dc1071865104e356837e864f2b3c42e8dbd266e2b5c193912310aa21746de8413052a2b5456c8a6915ba4db43cf8ca288270c9c891885510ba36f422283b506f608d4209829515aa2b6456e8c2b1945104e22283b506fa0dec844897f132e0fbc7fd86fb19f50c9e42a912310ba36f42098ad7064e227c19b87cd077e315c9698ce9216e1a0c03a8071101a103c0b690311096129435485ed191a07da193cad514d22a041c4833b270a4224193538595021ce48068abc8827448c42e8dbd088a104c9e053759692005c92193749a271aa46a48d1321854e0e7fd82c4a70313ec9d5537f81e6322a9bec45f26e94ac695893751692281a9bac16d26f64dd2958c45d2486117c00c92b0a6eb0264378936b1bf14dce22e845f14254dae2bd85489b4f11746d353659616285c9a7c45d1a354ce63bf8ffb19fa03328b5c87f083a394a605c42b1815448e567933922462b748b58db1267b))) (q (q (ReplayFast.packedGroup 6 0x324c6b25281803a13043c58685063605c403882c8a30740f454e42b185622d2467a816b111e117c4e34cf58dde1bc44e3460790de497c92842b185624384303888f08be221444b844b10ae33d435081f90d121ec420e8e910f76384c2fd83c719924b123e6c7cd003133d633f868316a2059c1f083e5242e271c2e5856b0f2e01dc8e791828563181c3d886ef0de2372467a868922aa19dc1589121238b00545038d0912f9448622e928085633f8c8bf888705620ca4416831b00ce1e2c2614cf58de21bbc6e48cf5138e357404a889902de2cec4738d390afd33d63038fe322fe221c41d882d107233d433e84c125420fba67ac06709861a142d7878b02ce33d403b50fb99363e524cbcd472241181e42b91c521c23a44442888f112e226422f915d132e43ec42c8606a1f707d433f4607a2ba107434486a122aa07e487d801b02321e3c303825126324b1649c925f9a12497a87dc09702de1a1c2e285cb0f220984199884505ea43ea8e2c6ef0de21b6c8e2915d1132220c960d0830a920fbc1f38167186634e4956c5ed10894aae58887fb160d49de9289276a5271e9c3d48a6691f7455434f867905620ca42f688fb07d5393e2028e4e9c17382c53d521f8a12154a909d0af0afe39240398dc6a3db1bbc76b51c59aba45726fcc1db14ad17f644781c11c9239e4343452d8b1e14b42664117803a05bc6fc811716a217f406642cb8596484a8cdce17242e2c84417517f8dde1bc400c515b96f237cc890cc9b18dd4466377816aa1cf005400c803ea0c731bc10c8c9a9f773eec89b50099ab62a6453d8b4d149132c60c684650d5a32c2778cf510fed3b5e28c878c9cf313043c64e45a66e0a5a6e4c01f002e14647224d9d812a2ca6284878c932f144c3c648fb80ca211223fcd391b562ca214bc47f132e1b7406287b711f61bb462b81c902da0264804829726f6418a14bc0c5132e11fc0b681c90f6e375414b8d6b81322e724cbc0c508fe1edc6ea8997195f312c00b499791f603143db889f08fe37543c689970dfe14543b48d6b1cf2275a4cbcdd5195e005c4cb4caf865e2cae42485a70e3a048a275c5a909d523ee23f80c50f6e375447d801f1896005c36e816d03921dfc9bd8dab1a7232ba47dc0c508fe1edc6ea8dc90f1a4a748f9816716561b746ce88fb0af62f546d5877e96571da4595915c9b93031423f8dc9013205b40e48b9c9b931edc6ea87691b9223ec00a8e79a1062ff26e4c7b71baa1da400e80191b92420c2a4889d10aa44644214dd58b9e1e326e4c6ff237e1e326cec1c703924ce26b5c6ff23461e325ced38307dd2cae15f87f717fa15ec02249978dba487c00a88fa8a930c443c7447f88fe03142a487b7113a178c0fa884910820bbc917867e92732b8c544893914ad23065eb88a10c9a156c3e88052901f087c533454988fe03143db92930a92007c62580170d6305b4724454988fe03143db92930cf623ec5ce86b111821524260880e91831edc04c82b10ed20f9a358c0c50f6e11fc949867b118223ec5ce889d05da0194421467b82de265c5a8447f818a1edc358867b0036007c6258b2b0136311c3c78a0f0f1a094412e820f2322384c2348119113e2124242847f08f6219c1f68dc90cad34e60398d9c9a172ac48308a868cf703143db8b2b03ea1e3434385130cf52cae35880c50f6e1da422493529643172c65b49979dae342a3b4c6ad0f1d1ac606287b70ed2311c3584769a4ba03143db86b1013602743c781f5141e1e3428985c7012e09441078dc107de059c4cb889f22de1da442049978f6e36a46198d6a92bb0cbc96a46b1818a1edc3588c4b002e24c60b689968d63497406287b711f6230440784c10a921a1c0b3878f0d620c442d685a5108923ee021915a918319fc3c684c10089203e06287b70f191f362898b2a8ca7006400b8bba878b027404d92170cfd0ee619d8a88852f1e3c12d820f271a45720fac5cb0f19031600780c50db62d82062c00f10ba031446086d70ca5031642a800f018a1b5c31c88fb03ea22845fc86d70c4e0ee49c289bb0d3648bc8b78d3907ce111422393a9209207cc2e3873483eb003c06286d70c72189c42a82970f9607d21dcc16d038a265a14bc00f018a1b5c31c89312709031600780c5052e0ee436c86dd264621546998e7921cd0ee6062800f10aa2fe40628297001e0ee4709895d21cd0ee606288551a66003a14bc00f114211141da8beb06f60ee414b86d90dba4d221e1d16f093d0ee618a831107de128c0f9897e852f0ed4222800f255a47145eb40c5801e227495586d90dba0ee41e1864d0f9617ac43390ef10c60a5c1e281411766031491743c38772003c95586dd0db21acc42a83c31de24d6c25c8bc71a350f0e1dc800f25561b7436c86b3113a21543e6929900aa203c19683c31642218c8f685e9053a3754179881696431f3442a8b21201e37521e1cd1b083a21fc7c343b9801e4aac36c889d077219343e585eb10ce45fc87743b9801e4aac36c86dd07723bc4931885518562b5c78d912123350ee61dc83c296430cb442185a71642205a955d2ab15564b9c78d52ad932e25fc1be43c39a920f0a955c00f25274a4c94ec2b9101a1fc294cc89d0f9a4a621dcc3b91a494a162e58552a4534d641f383ef05da4e8a8fac8a10c9a1f445eb9320a233403c61983e690c7) (ReplayFast.packedGroup 6 0x11cc5494225844a074c341814f10b247c43ed42f79ab64a0c14488691b6508960e984d110b2215c0e9867f0cba1a0c0b6921702ce2d441e7816b0abe3a443ed841d07c20f94438856b1e7201dc0fe82cd12f60ccc11282f70ff2084411a8d0b09ae23ec5adc79b0f422b1247dcd5319b21e14903886b10da2cc43499251133223ea4bdcb191aa630ac87c860719b2377426b8b97254e23ee64987fb16ca1fa40c48f2a90e3005c69547db83a6223a32ec1d3111a05ac42b802103a619fc04e8f5321c2223c18982b78ed621120e9c6db0dde0adc34f85ed22aa1a2442b816b0de200840e992cf05960ca432e8ab9108a2a941fa887083a705ac42b80210db61bbc15b915503a6226419a92d483a705ac42b80210db61bbc15b869f0bda455416686a10d12074c194865d108a204c94141d38db61bc437786eb0d6645fc50b919f002a4acc00b830314261e8427b897d125200d44a88f9b1f2a206c40e81d31a9d197636d86ef08ba23ea15bc6db0de21bbc0b58857004225ec0b5885700420adc37586db0de21bbc359865d059645fc50b919f002a4acc00b9137060613dc3d0897d125225443a08f9b0f0a206c5ad88bf2185197642c82b710ae1bac36d86f10dde1acc0b5865d05f245fc00a8017226e284c503897d07ea324a32ec65d098a47740a78d53201a009c3ed8b0b14722b9c5648aa315fa2c1455b879b09ee35a47cd8fe50b6e14ba3edcfe316062b8c5628a9f09ee1e8481e8f9b0fb64ad232ecd531c9e0d7c8068027019e182c32e811b23362c2c4fe8ae715462bf45828ab724ae39ca8cdc0271fc62c0c5188ae3158a2be45598a9f24a235cc1cf80b5207a108c07b880111c23e52806d19b1fc62a8c8068ab6a3372acc54f900d867a0e7c8114fe38ff60a22727cd531ab62c64144885326ae2e24987859910d236cc06781870176182c32e811b01aa237c45a880510022c126d9cb1906ad0ade36d86f10dde05ac42b8021056e25ee96782cb12bb21646ff42cb9132257215bc2d9056e3ae48ee8b3b10b2059c262816b10ae008436d86f10dde0b2c2f6807709ca45fc19488450ff2135c8ab876596622aca26bd3b716150b2e26284d71a720ac44b8897d12f61e9c63942b790b21b6c375885702d60084377851d0de20adc1af8d13059617b4712807106521d92165c0751a720b2a15bc6db0dd6215c0b580210dde147437882b70c1619746d985ed1c4a01c43b2901306520ccc6a493189c4b1bbc03b881702ce21144208685110615fc1f7830f22fd36ce37886ef00ea34e415882cb22fe0054695ce4f14250b2e37786f105621174473816f1a550ade0b586eb0dde1bc442b86db0042198416585ed1b6601dc15b876506660f1a6d9c6ef02ce066434288e722fe15fa15bc5ed0d6601dc15b8e1306661d9696a8845110630cc3b242cb82d61acc37588570db60084377851d0de2198403980751a720ac416582b7079203646958fe31c9e4dca695c3e907ce19f49cc82c48597015487380d9273a239a15bc2b714fa2a345b18a88856f0b2c2f68077056e2c5c86e42b7859617b49878d53162e34ac15b4b1786660a8c41dc2f310890b2e9878d5300ea34e415893c91a5630ac15bd0f91a762c2c5738ac9201a29d2158c0170576490c1f3416b85620adc97d88990dd605ac4e589ff111e120433f8683107615cc0e0882d1d36271a0b5c6eb21c205ac5aa89c6856f0ac437582b70f622edc62391c90ed10ade15886eb176e0adc04c91c90f76389215bc2b105960adc34f92a311322c5c67ac6eb013a145c93491af23352c5e5db86ad0dd61e5c28a92130bf717ec31342b785960ac49518899176e107415b86eb0cfe1a0c7a8814f03820324305863525060a244349237153a2a4c6f18a4885970ac437590e11d222d544e385170c5a189431a8a1f162d0ade37592c9173636cc06585170a2a01149099243176d0ac616582b10d321b6c5cd8b3721ee223c0e085190d5a1e5a158c2cb056233d44478885090227fc28c87970f1a1ab418c87bb105a070423187f124560adc1304dc988aa271a67ac2cb0562215c37786f119ea27cc72e90d31b92334e669857b0a321e5c3568315110e20b43f84cd38fee387418b888685972164165868919a60ac444288992505472604d85fc85970b2c669888f107719fc0fa883a99670cc424d828705ed20ee34181c10ed10b2e3d88cd30562223c3dd8885113220ec41691c90d121a848aa869f23a6389465984652336006c20a82ca9c4b026c0e084631c921a1c00f84c11c49472620e8683029e47228e2ca9f19262a8a669c8590de21bbc1588cd322ba471434491d2a38b1bc43778cd322ba397442b86db187e0ac46e4d1ed1c26007473c878d0f1e4b0c34284bd04be182c0b891eb078e19740c5814299a71bbc3788dc90562334c34491d322fe47128e9ce5d2505334e3dd86ef0de23724158885723a6355c8bf8cd2a3a71bbc37892810a32215c3dd82b1258a1eec7c187971ab6399411a86ad062a221c44c91d2a503215c3dd86f1056200749509281258b401496552a180ce47748078170a503215c36d801d0f761bbc3788dc905624a048638cf3110e385418c879709824b0c342860b02e219740c59318a5031eec42b86f1113220ec4418e6725023e0c3cb8d5b046a0c548e9d2830512474c434836b2716)) (q (ReplayFast.packedGroup 6 0x994099829f12f62a92099c4150dd605ac42b8461110e04cc70d822f9b8a3b1a099c64b0c164b0c06e81331a56096402182530aa608bc2b7883309b201da14fc85700421bac17c86b302d614843308d5b16320a7c1e489eb005a033c305853f046a0c6c86e928322e20a243ac886906a90c6e19682a10636153c4418c3a8a7f354c6ad8853005a02ec98789eb16322e2494184d70f364f646b487831bba16fc8b18249830e3cd445a86ab04910c6e14d898106350bde1968071201e21142a793c9049a0a8214fc64b0c16033c17b425b96ee1ee412d8d9c84cb215c6ff885702d61bbc378853f0c16150401086eb0c96386c22e86b304ca239c7fd83ef07e234e415d8981062a38941c185d30a9e0f2414f938b19262be452b8c7b15650996375816b0a7e182c3258e1b08ba1bc4377885704ca4aec763426582ce05ac37786f10a7e182c2a08d5310ae1bac22e82f90d6619849878265012a0ac415d83f1083648a41668235049a43746d984d710de4e2c3c1818710da206c69d87ff1c9a429457190a1156509960b5864b10ae0f2433e8d530042117437886ef0a42198400f84a7098613b429e85430c0243741328d65228e24b42d78fc30ff21d92496c1671259180658b93c88a83150471e84c11f5d14fe29f8f7f20be239a29fc45d01ba14fc7fe88e68a7f037430080cf08ba1bc437786eb02d6215c330867d1f5e00846ff853f012a38dc158855907e21c9402893711b6743746a98b1927163f947f18d3a8a7f215c6ff867d003e129c26184ed1aa61bac22e86f10dde198429f92bb0266437411a8d648a7f13b46a988570dd619f406e8601019e1bc49ae845d0dde05ac29086611b66437413283c71aca33248a3853f1fca3f0c496c92d00ee0f8c9574fc3963243747f185870b5e1fe47e14fe5877249da7e1cd532446423c3ae925f099a1a544978fc29fc73b645064fc39a76231410d8a749b67354c42b80210dd6037430080cf08ba1bc4377816b0cc20cb402890ef0bce24b41f88725053a08d46b2886d1f860ee46d94fc38f363ef63fd8b0a9acb1e1451a8d649f5f2e5c5bb825b01293d4e02890ee9c17356c1b78e0a9e9f019c84187f09e574c949154f119a8627ac7f6821f14c229148c48a649d9b27ac8ab8ae514b22a2c55a918915413b2e88c937d0029393e04d85791c2d38e61e4829a9b8b11848e1402d9ab62c647e1802c985718042a080cd1c723e0c12f8c2a8a834c246e28541189539262e584c11c91360e1de8d82822f05ac318864b0036045a6b2cb031a764d92695c4c11c6d163e2ca858f0e1530ae2a0878e972f142426149eb9512359449c495d80a6155a496c92d19b9074e06c864b0c1505ae0b581d3111d0b2e87b867f0d0615cc0b08de525d9074e16581d302d611540e089cb0d05074e0e989ff03a605ac165888f110a1074240889912ba005400b91371426056c4f7495d8ed64902384c1c1111d164619988448597074c0b581ffa53a37320b5c1ff0db61bbc0b588570b22355c01082ca8b2307fc42b86eb0db605ac37886ef0042226445f82cb25aa430c9598a17233e0cdc3d084f727ca08fc5f6842390b2281a1b0d32907b507fe42b81d30dde1b6c0b581ff1aae049c3758021161a0d8455243f3861e1fc21b0c33d15962ba451e8a01137a216458387390f3a214c6158c9f0ff237940ba8d2b0eb907fe4f584c503a61bbc36d816b10ae008437586f10d6607fc5cb8e4f07e60c0c89b80152566005c8cf8a131d6a254449480350f4213dc6b9839f067a21b41ab80b51a8e3b3463b852f1e4a3a5416f87091e220d821f9c7d50cc20be42c8899d143a2aa455f8ac3152a0e7c1f9833d0512108c6a38faf18ee0d5c34982df1e5e232445a891311de3f2c0ac92b48b2319843d08cd90b22266455684f71ae631644ae80e5109a29f43c2846117e916463d08cd905120be42c88e951e5626944f48a991f3231dc1cf82df1d962d0c59285d709ea14ba795c7f90f4213dc29785d326ae21148c588690e120c7473384788b2333644d68ae1153a4a3c7a78c77073e16441fc82df1e69393e33089b513f228d455a8ac715ca2bec55083fb142e0a243fc8d470a66025463b8f251d2a02cc16f8c6f11d2449459f4b978ed646920ffc6db0de21bbc37586b3169245fc0ff49eb83a61bbc36d816b10ae1bac28e86f10d6627ac0ff8021172e4acc14487f918552e5e0108859172e2d6c66c851d13d60a243fc853318560c0c89b8015233e281c4888f991d2a24a401a8c591a573fac8314c2b8fde1fc47a9830f10892e5e55083fb142e2c0c81e8ebd0ff229cc3f78f53231507fe5a49375060600549598a17233e284c0ad8951125200d43d084f7073e10141aa8c59109a21b43c282df03fe43ea4aec7a109ee35cc7928c590a5e3e6c06080f5109a16dc94f42258c8e3ef20e9c1d3213a215c112900512b925ee955903c92bb089442b895c91f713b429493b88cbb174c4224225844a19740b581d30f864554344935711320cd467788428cbb074c268865c8fb705bc33d86870b8a211417182ed1a691976112868910b2492a112c1d302d6215c33f8683137619740108225270a18b431a81bf1a92287c2b585c5117e2edc7488dc700e21074341814f10b2205c422831d250648dc65383e0844b089444c81d311090f86144923710d2) (ReplayFast.packedGroup 6 0x3b2c9588d1322ba0c0c8cf8a17142624a401a89510e72056c1c6840522ae0d5c4ed8803100a3c7c797821918de24f459f8c9b09f61af2016c0cb13e6046437886ef01960ac4016917f002a005c89b8a1302b6221c20e89ee856f493481e90088563046437886ef0196220c016917f0d5200546a48017226e284c0ad89ef07063eea016c16b01964eec016822f9bca4c7a016c6f1019609940fd8119082a1bac42b826d022608bc6ad82b1082a00b4067819f0cfa1dac3f7426d82ca3d82132c16b0c96182c06e8de525ee47ca12dc83507e5046637886ef0d66215c0b582c901962d249ba8ecb22fe0c0c50990e7008a155c2ac85d30c9631ec4bc4117825a2822065c0cb10ae05ac164811709be136c08c825b0c0619fa12dc8991a5217846078841066a205a08cc11704b61a2408c816b09be4a0a12dc117023205ac26984df10ae032c164867f0d0634a42e5814f013a17848e3825b12fe0994447841d250609b4038900f02ca211404b831d0672093c1bf838507c109b626d80770bfe0adc2ad42658196045c33f8d29023249a212dc16b0196045c33f8d290bc2027404d8683029e172c08c84df098a215c164864b0ab60144507888f04b6437420e9238823305ac08b84df098a215c06582c91d220bdc34486a122aa18142a1811904ca09b4447841d08ba135c25a8c4489af283c0b541199d2205ac26b845d1a92471c8f5811912ee1f6a26bce9124ba2edc08c42f781963a440b5811709be131442b82c90cfe1a0c69485cb03ea05b40b385e1238e47ac17b888f083a12d45748a5d151e493467344b59aa62c6449c84d70f364b34639875f245a0d3c7e842f78c9609942ad80cf00a237fc86e91711fc9045e065904d10b2045a0b8c463111d045e0b88689022e4a0a0e9ce490d0d05c617b80cb0d0605ac42b82c9022e19fc0e98f7f0c1618c44bf885902e2223c2319217096a4af42f0856b0b9601dc2ab82b780a60ccc15b44b580e601c4807857f0bc2172c422855721260ce4146837e85ef032c341811702e2405444741d38c96182c38480c8822f032c42c84d110ae05ac16480cb03a63a4408b81710a8612d208bc16b022e0bda25ad1550d120b2426c85e10c0e0ccc42287f90a95074e0b588570592032c0b884b50c621a0c0b3816d16a219fc0e985211d22283c44784d9083a0f942f0856b1e72172c92680770aae0b34029833325fa211411a87f90a96153c5748a5d19ce2a3a2a7c9391a1649b434a869309ae35a48ab84a9099a24cc89e80628a9726dc9068ab683a7032c42b816b0592192c17b854303a50bde33d816f05ee1a1a0e9c0cb02d6215c16481710c9612d474886a10d12074a2a1c45f111d074e32581f909b217842ae805103a6471c1e380cf0232051a0e9c1d324be3f9226cc01910e112d633f868316a205b490b82f7002e15fc02290e70bce386217bc5e1250909b60b58631224509960fc864b04c905c642c8171019609b4344888d25050a7e32584b484db032c87041d3a55626dc55c41718196223404c809d10ae05ac164867f0d062164447841d0626118422e90590192182c32586310792074c17b8cb102e2153c00e90331089074e92681d32505096e955826c83a70a2495388690ff63c4454f40cb8196180c0e9413d84aa04ce028829c81971bbc3788133002a397437786f1026600540b581d309b647740b280770652096c065814f1d724b0c42b84df098a1bac1649013053e08bc09e8e3d0a720ada164c7b900410a7e26d8077065240ac2a58547056d074e42c86ef0de204cc00a8e5d0266074c37786f1002a44844e941d38dde1bc409980151cba1bbc09986f1002a096c0b581d3003a006c3758857053e1184117897f018e1a14305857f185601d42f380211c6e0b242ab92a900a508be230822e853f1bbc09986f1002a096c0b581d30dd6215c6ad829f05632a945748ab9151e29749268c96853f1bac37781330de2005412d816b03a60a7c3dc8e3d0a9200b406782890c161fe429e884484b700740b5816f167611741f4857f0bce16849cb8d3882671bc4377816b10ae04cc26284df04b6355c9298a070f321e6c8ae8a1684b705ac09984d309be025412d868922aa19e415891d284db2c1c1368a768563117492d425b9cba04cc8ee814f02d6134c04a84df098a215c37886eb04b6386c15892a11896150c09ec4d9154a4aac09e454388c24c5a26ccd5b09ae4a0c4f5879b22ae31cc96688691ca10ac68ee88570dd607f40b584df098a1bc4377866108ba0ac40b382bb07e21c9420d9229270e0b3411a8259049a13642a0cb110a7f324c58344d99c22354c86e8db3271635940138c7310da00f4910920d1fc62be457183b90b32456a12dc13323ba053c0b584d3012a137c26288570de21bac12d91e1254238c462580710316136418d825904660844152853f14ee2c1c586879f242114fe86e92b689b3192c70a8147205601441e3425b82d6192c37886ef0dd6215c22e82b102ce0aec619841b202648a4033832904b2093442283c70a8e3322099c6f10dde1acc0b588570266355c8bf8303002e25f4211801721ce011439d87fb204e259c3e785570ba621b41f88eb5080a1c4450981cd11320cdc633413390b23974099825b13a50c6e1db805118c5099691383c7028d096e89081339cba215c0b5825b0042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d1a0d1c02d060e07f43ea81190cc2068c1378455254909be330802d03fa1f54183826f03472b4c0d18a9715022aac98283f5056d0fce107826087c3223c23189c6860f07f44ff830685533234654820b04d109be0658d8a83fb07f4065904c84cb0e34541422f918a31bc45782a901e63cfa0fec1fd026d07fe55b874104dd07f60ff81fd005a19844d08a2113ca2b4c5678ad915562a5c1f08ad724622efc3498695073e0fd44368265100208bc86043e1805a2aac54b81190196223c23192a507c22efc34481f516690f863d8907e83ff07f40658e9083fb00b456781fd005a032c5558a810726223c20e8aab15a6101486081fe860f00b408c80cb1b4e24c495241fd805a046406581fd24d2223c232907f0f6217f20fec02d159e032c447841d005a2b4c56c8aab1502369c1c98d2f060e2b540fe8d090f521e9c3448a69157a2d4479c825122bd0c1e034823520c107f62d8802d15b2279451089a10cc22b5424a87fb1a121cec71184070d121a4c5a88f391686018c63781fd1282326c2c4824916ca0c1c3f4434985ca0b1217bc25723ad0aa66a78b3f01e626ba09bc02d15b5046606582a9005a04dc4468119159e2edc164c41d005a2a5c5558a8106860fd48ce4119819600b43068119059243846de42c9823200b40658661055218344d08a2113ca2b4c56b8a97111a04dc555930515020fd41c990c103461d0413242b787264302154c0cb21c10926360904e823300b43068099013a032c44790e108a60c64124917320fe223c18c8099013a04645bb8cd2849300743cb84c11c2d032e06586ef0de200b495240cb819609241549314856300e46a542a9805a031437886ef0dd60c6418b87690f2e1fdc3de8eaa8493397415480210cc200b435986eb01962d246de82b705f21bc44d08a2113ca2b4c5678aab15ae2a5c16482b109fa13dc5df90fd0d261fe48d2853313ae02cc1fa833d073e0d5c5b582df04910b263d0879b0f462af456a8a6910120c6c8c58a4f0ba631ea158c02d0dd62b3c23086b30c2a213415842b78faa068e5678aab152e2a041fa930507260d0c6978f6b07aa0f5c72f82051e1a068a158c61b20821e12154c02d15b6032c5a486ef0dd600b45558a9707ea21b43fc87f10552469418a8b770a310aa655587971f0608d454093050726397a065ce5d0195065624e84a322de0bd40ca8418819700b406580c51f124c52132c3f51a8e43f440087ff18de0aa4429861506960d2413242a991d221442f98c9b0552429a137ce731525032e0168adb005a1bac0658ace84db1e6c69d40cb805a1acc06581ff934228844f28ad315b248c45558ad7080a0e7c43688010ffe351c45a88c918de237c48c81ff10a618541a0833f04cb13ec59f41ff90a217cc64d835506ae085406a81db0bb107e657d87a11585064e5ad8ac702d71e9c58140cb805a1bbc09387b118961e3c11a825f019636740b58a9715562a04982906081971bbc37881270f621e3c12f802d0ed2434c1e392c10196482c54b416b803a00b40b7847f11cd049e016885a8197384c375802d0caa1bc43778cc903f2062c0c98073032e463c34292611c2903263e08402805b05ac01686db112e4f12016c0cb02d6215c16480c90d4245546f2802d1132049a016c0c901961a2401681ff26ad096e07e8954845f2d0c2108f448193032c59b80c9005a0b2c341814f045e44dc8559236845f032c01681fe819305ac06593bb01921a8411740c981962d24016813710ae05ac164888d1ab603241328b1904b618c43128bb70c4e14e420e831301ca21143fc903d06da29ea132c02d0d06032c87b8b49013202740b593bb10ae2a9481e87f91d35096e0b580c909be131442b802d0d06032c87b8137059204644468b49013202749dd85ff045e3a6c442888f00e205943fc8833063202548019335046601447664119813202743b4888e8193032c5a48099005a1a0c06490f7026e223404e816b2776215c132860b0c623a6c44787f9083a0ada016c85702d60b2437586ef0de200b472e8d5722fe45748cf8e370231049e19a88428233397445f90c310ae05ac164915d142e226408c84c509be281c39c879b22ae1d7c3fc821f21d24f9208cc01721ce05ac2ac864b12f24afc443402d819600b408c91550cee09ba016c16b005a134c26f84c510ae1bc437786eb0d660b246ab915d002a0c0c00b919f142e281c0ad89b3125200d44a8873922ae1d7c40188050432265c4294119823210540b5802d09be131442b86b30592032c9dd812719e6356c12d826d01ba221c20e8313062e490477c88490fee1fe42e9867d033e07341588aa513de2ae2158d34522ae1c4457c426d819605ac9dd88570592049c12d8119082a00b426986f103f609b404a876b0a65096e6f280770652210a093c119082a05ac01684d30de21bbc06593bb0c1208bc09381fb04da067c04a867d057a1fda093c0cb02d64eec016811909a6215c37886ef024e2a9455c833d222a14cc74d809512aa039407f924d192a2a3a093c0cb02d64eec117807104b600b43048119082a134c26f88570de21bbc35982c9024e14cc4228e9b0fe23d3c04a82310ba6151c0cf89551c1a073407280ff053a2c647058711228d049e3b5811982d600b426984df098a1bc437786eb0d66215c16480cb0faa19840938b4926ea) (q (ReplayFast.packedGroup 6 0xa746f98d4f04260d542058c6f0b0e4592156cb4d233e21fc35981fc83570cec83c8019002e00544a8803516663a2421a8c7d1cbe37b45e88b25138e23ac4868a170356435412083dd1af20b4c15642e592fe430c19d8015002e006401f8d490d5225e417283bd07e20d541ab8213019e0a64248814292ff155c181806f2362006400b801512fe4cca172c557060601bc8d882e512ff10744bf42e580de46c42ab83030032005c00a8951006a4ccc861833b20e60b944b08eb513fe2ccc21a8c1d06ae02dc73842e592f20ef400c8017002a00fc35483e713de0b1419882e5053127be1f38017003200542ab879512be0ae44eb89ef1b9927fe00c8017002a258475a8d7893df25e400b8019002a01146a489ef09bd1e562ab830300de46c42368019002e005401a86610d722eac37e887b083a0c3499990c3067641cc3ca86b90d1a25f66f98ed117be1c323cac01700320054687897c80df1aa42ab801700320054022806f142e0cdc5b788990f764b52037c79525663524354806f0aae281c4bc879525661f3c4ff4a07a18600b45158303002e006400a80451a92343c8cf8b7113ad27fe3bb8d490d5201bc19b82a893df2ebc4eb4795805a28ac2ab83030066467c0fe86b3066e1e52425c1d1219d1e5644c802d14560c0c3468d950e161fe474c45578aae467c00c8017002a1e5431789d68f2b155c8cf8019002e49ba3b9c5eb2235155e2ab87bb142e006400b80150f8e25c439c8773236200b451585ef0ee3056c4294557866e1dcc8d8802d145617bc6a486a900de430c44d801700320054022803f05420a741de897901de155c9598d150f2a285a2abc5eb0aae212c3b88cf88ee7274c9678019002e005401f86a90ee64acc4f78a170f4213dc19b89ff05420ec41de90c312f203bc6a08b5d10f2186a4ffc7732566274c4f78a1700422d7c51549ef802e006400a80450d52464a3b9c01700320054022803f0d520cdc45185eb0f9e0a742ad85571096190c3b989ee93e70cdc83649ef8b5613a24f5c4510701274e42b92a4938719343e58c3c936703740f781448bcb179470c49af8ff2455a4cbc5f10e8e214a4bfc019002e005443f8bcb0d6625f65dd919e92f73a546a38f951e123e146a749778c6e143c31545a38b4616a439947dba5aa1f6c8d54101820a0404657804092cf180c2a48d6292bb188c3c649558a1e1ef43c6492d90a20e941ab45638ac6206c3f148718676214c6a0836b0bee17d47e347d1914219343e843c58b920f12419c02d150a22fc557482f945200b452048158d7e1ad4548802d15091f6e2f6807506711f0e719802d0ca91c9615383d48e131e3489a87ee8df32ac45438a5523122a72378cae10d1a2b7a377c4bd0f191bae6088a828db72b74016867a8d8343ac53e46bd8a32464433ec09d235519ee6c28ace8cf33b7c71a92e88cef397c94583708cab2bbc3fd8af28ca717a44204607950a10ac55746059c6a397a301c549109118063718bd28bff1b84396444384a6110a2fecffb19fa0fa22b7cabb18ba2a422a7c4f109ea2c9a2a5cea306fe0df437186df0d59151e3df8be88a872a6453d88d1149114f60fa857e89af289c3fb42f1838e137a118c50909aa155a07ec051077a135c19b89c319521aa40f380fd05e60b941788cb30fae38f429e8b1681fb014419b83bd138632a41288543189a135c03b823101fa473c28491d881fb0ef406b80fc8a8701cc03a85e70462204c42244fd866e3232154c3bd0551137e37c802d0dfd13660f687ae89af095419582a0896b027404c832b05421ab424d40fd81fa079c6e14481874a0d04068835888ff34b410c87fd0e7634246498ddd069a103442988c51d623cd2210c627020a07f220ac2f300ed0f862369356872340f454d4307a07a29ea164d03d1549069e0d381a506d90b1e2c482ab0fd10a161c88a5c83a720346fe88428347056499341718ffe2004462413788b62222093c019002a005c4be402da03600b2065c8871f122d82016c0cb16c200b208cc4c10a3100b609b81a30232032c0b88127176e074c2288415060e1f0c1f0802d172a450c8de810706f215ac2e28575105e0b241428211058e0b8c149c81510890a163b9822712b900b60658bb708a2105418387c301360464016850b0b9614442e38e170cfe1a1c8578def1886059440988450eea0ce4149828506fd0f8609380cb034605c45db81d308a21054016907e860f026c28b8cf50ad6450a0e9c0cb034605c409388851132074a093c0cb1d2205c409392e30346049c1838b9501ca2edc016841d1a822a02183c17103460464065802d0a16172c28b85110b8e2edc33f8687089600846f78c4302ce0c1c4098775108a089c19c43078232032c016809716a237bc1628dab1a69074e0c68bb682e3068c08c80cb03fa05c40658119034607f415b81d2859300b432f914083a7068c065811903fa074c447937d059109be082904283a7032c08c81a303fa2edc0e281c103a62e520fec0150ca5068e065802d03fa0c1c0d18dbd110a101c0fe8307019600b40d18dbd111e1074552811907c209bc5478ab9068627ba0d1c30703fa032c0d184158af2393c34381651c81101e2bc87f719723874513878e8807056410083da856f11546c5426f9b92223a0d1c0cb023207f40d1802d060e223c240921508c6) (ReplayFast.packedGroup 6 0x210c2d388490bc6434c00a8773101a1fdc315c62b0f191dce3dd88490bc6210c3fc8de521a6005440687730f1e07941288a270086057c56e913b01b636440cf47738f76210c6f288490bc61fe4869801503ca20342d3801f1eca02641618771a2de1124250462ba25e44d230ec7330e6217ac32d46139f6a18b2307c899110a0b642e6938923021fda2ded23d2529156604e9389216637522abc89b218d04ce0998e388867213401e80390c3910c654c83431505108e32780510ee50fde1058260871f0864003809f06aa061473d4371957600b4557430380a23a8c0838ccb037a348a156c7dd0cd9085e01c803b191627520d5c87b061a21fa0adc3bd176901be8888014808b118c00a40358db6214a00cd30d15c5005e3ff886a802b06ac00c8015002e01144e786a9006a107495c403582b646c44e992cf00de4f940178a130752006400b8015006a254449482da83fb0124241404593a64b3c03793e5005e284c1d487a302b646c400b8019002a01144a88929006a352411f842b071e0dc4817884f068e3044156887d0f0a1acc30981b3104a467c592862b115613c4959863113ad00be00c8017002a00bc4eb412790121fc2017c1270676274c967806f27ca1e8c0ad91b1024e08fc1568397005e006400b801512a224a401a8853252e41cc3a28743087607f468b8217115d0ab65ff88230b7a1e1a10bd19f00de4f944e992cf0032005400b823f072e0dbc0228d4901ce2ebc4bc41fda0e640447798d16824f006400a8017139e00bc4e992cf00de4f940ad91b112a224a46a486a9074607f4427812712c23ad4980805722ee3d020fece7312c2049e2228382807f214442687a319ae21e494b402f909a274c967806f27ca1e8c0ad91b10032005c00a895112520ab48cf8ef30be617c401786d30c1e4d42017c77702b6274c00a801700320ab48cf85ef12be00bc2f885f3259e46c403793e51de607f4093884d008a254401f892910fe0fdc95993bb08460c0c10b8de91bd6258498889ce842f006400b8015007e01143bb815b13a60ab48cf85ef12be00bc96791b11252254403793e50f46213477985f30be221fc1fb92b3084621ec412846d006a022c68b8c37124e22bc10b864b12f20eb496e8db7087d085e022803f0ab221642628971042e3d0a211c64318790fde3d184f71ae61e140d88c36855b274c967815b236201bc9f2846d002e006400a804512a224a401a8d491c762dc45d78bbb0c5e4acc4bc86b3060601241d6887b10fe20947a3897b147e108a0fec15b236201bc9f289d3259e1e8c3bb8017003200540228d491b6a290c359860f233e2dc4824415b8032005c00a89d703fa0b640ad41fd9a9200b45158019002e00540fe85ef233e275c5d38303008a2dc43bb90490d662ebc4bc8a131bea330a0fec019002e005415689710e721dc20adc02d1456006400b80151a9210c44e78433174e467c2f788eb0d1e07f400c8015002e258450983f513a64b3c03793e5075200b45158951125200d4488815b0aae0fdc10a8b7910a6242c3a18155264d07f60168a2b11d61a443478019002a005c4b089d3259e01bc9f28951125200d46a486a903fa27ac75a83b302b60fdc5b5835712f2214c462821501a2416a475c019002a005c6348960886700b451583031d6a2e4a218c019002a005c4b089d3259e00b4515877700de4f940228951125200d46a48397047e397c219843111d6467c5d38b7120920c0c6fa92b30d662e4c1fe90ce91d70e5c11f8e5f086210cc1a18b7524fa280a453c23f072e1e8c3c1884f06de0dac0d887430f0e3d5468c80ef01e6315459f8fa91de90ab642c92a483fb0e141cb89eb139d01be00b8019002a275c21181fd055a46c40168a2b00de284c4e992cf0032005c00a8951125200d41cf815b05ae314c2028b311a5e1a3c1aa9081118a0e0610c8eb110a507f600c8017002a275c15691b10702467c016806f1426005c00c8015008a35245d38baf060637d40fe89790d66330a1c0c2ad236200b451585ef083a01bc509826b13a64b3c00c8017002a00d46a486a911d625847dd83f521fa0e041c283b71222056c4bc82df10a62e0c4e388a7142d23ae0378a13055a46c46898427085201bc50989d3259e0ab48d88d13072600b45158017003200540228951006a1aa43cb8a1716ea353c475497f8d1e2436339858d10d523ae00a8017003201bc50982ad236200b4515855792a224a4629815b080a2cc4348868f06aa0b7c63742ad80de284c00c8017002a352435482ad0aad1e562f786c91cd6185425885668aaf006400b8015006a24a44a889d3259e01bc50982e5873e0b6a169c06f14260b4c00c8017002a35243548c1110fe2e3c4e742ad883a10ac94841ab938e285a037c9d3259e006400b801500de0e344bf89ce80df155c181806f2362006400b801512a224a401a879512be25fc861833b05ca41e40d58961055a103c8b783f10b0e0d544368df313ae1fe416f8c6f11d6049c466887d10f610ec3618d4e91d745542b9939a855b0b941568557060601bc8d8887b05a71acc35f81fd233d0ab603791b1002e006400a80450d520ab409388192326285a156c5570606274c03791b112fe430c19d8ded0032005400b8795035625844af9079008a254401f8929006a1aa4156841d066e464c50b802f1046))) (q (q (ReplayFast.packedGroup 6 0x2a5a048ce010122024a0b2c1650125281e26a921e940718dc61749ff8302062438648f583563cbc47a8187198d23d606a88d911ba353c47a81dd17b90ff634686b50bde351c43782491d2e1c341fe8e6e8a97041c2a549ef8bde41d24ebc23f07121e7c7d8481582a62d1232bc085010e20a2209c3bb0c823a8c58e84131c02195a209c641163a145c75181c90825195e8df86231ae918f60e48768877f2a1c40a8a82852f17842ad41c1818a1efc0168297077e227c19b90d30c7a195c3e88c5725a61a0c33f8d97184a128c0e080148caf004469986568c7b031419b889f00221efc31c863d188e4b5214bc02d052e41fa4e9c02d15b9225622f801484cf0c6413347cd9a7a314a37fc6b91b69096e12d8ad08dcb2a0c2f78a8489c32abc2128a9a819b0334049441988aa12821f1c19107d1042619e8aa68083042402043118622210a167c895059d0f1650a89d901150ad60f988a3094909b667986e481ff1b9c44540678832399c732806714c622fc6db4067883229bc7328e67088a0e141d28a451d2629ac0338a6d230e039485f406788320e945228e671cca0e140168db714c6111403380ff06f9019e20c8a6f005a29e47328e671b6e298c2228385074a29147498a6b0d7e19844eb83e3236a0f9c0b3816d04da274c53a86ff26be138419a82b5002a4c1c3e68067078a211237fc02d14f236d4539426d888a28349228de5102629d4538873b09c209b453944e1a6be0dec12e82c487c7275c20c802d1cca399c6db8a63088a0e141d28a451d260fc48b78a6907c621b2249c845092621021f1c3e30ae629d43fd8f3087c71fe4016867f0d0a2f5437f85c907c616bc3f984e113d729d43fd8a7091f31afc5e581ab212a10fc49388f91a8e07724ebc68918d6275c34f8a6893af399c7328419005a36dc5318445236a059c3448a6f14f20e141d28a451d2629ac35f8077066a126c0e6870c922316b4032891093a736b48d2930688330e947338e65070a228c52281f3139e1064534864722760cd425284a300ca113c00a85e3273e1cd220cc1f3139e274c00a844f0206127c25182ed13ae193c70981430332461c20c49d783e642a48c649d383e6178c39b864714d1273e19791de8dcb30247db86e4938f1d1442982070f0926de0a883d68dcb1b9400a4979867221124b8c53923f11b9e37286e7002925862e781c70029257e48a85d8837706ec0dc8382899322ac2648b428b431fc43fb85a10af9257630a86190d6a38224a8c3b117d511a622b90b087db0fb41f381c108d124a622f845d0029249637a801492230fa4922819100ed036e06d809291d745bc1f448e7a1ee22b65a8809290eb234c436886f248e20148ba483f85820fb2406c8a322711f7689a87f28ee71d0c74f402f88aa114c01746538a1218ae26985528adf14542acc62912ba189225fc1b90e5d101e2d091350f19096e35c8ad282c311241f3410b8892005204bc1c91aa902563dd8b988127024c04b80950029010e08587f9008640f4553404382160584021825b0f760cdc42485d3101645bc6f287f9160220446ca8af702ce101c61287ed208e03f41f58eed083a3e1a203cd9515ee24946ca8af71a0e1a1a12dc10b00862044548826b1576096c3fc8b0110122c2458a83931bca05d452089c1067626dc7f58c350d2622b212dc10b1bca1fe40218b0110222a4458a8abb0726365457b816702c21eec25f8849080e411c12d825511ce04cc1f8833b1b45101e5808d9515ee059c2038aba897f042c6f287f900862c044088a91162a2aec1c98d9515ee059c196825b080f1014492887484b737943fc87ed04b615e42bd8167002a10144db84730d1210743418e5317fa1bb470f425b9602365457b410b82c2204454887bb162a43a4420884315760c741c984070216096a203cabb15223954553425b8f760584421833300ee20445488b1521d22aec1c9832d063a21040218b010fe21fbc2e29047002a057c20383e907e206640ce847903b6297c56e864b04b6182c9a584be880f1074851428d846a464a0b0c043114a15bc4068de50ff21eec580881121a61e3c3c68251051a365457b81610ab233a420341619602365457b801502c246fc43290de82c31464260816122aa2b72146c7bb0f1a13b43c7823510222a4458a8a0b051915be3dd833703ca010c4088a91162a211461182350f1a13b42e385ed051b03f47768a5f15d60e640778ddf0c31079640588450217166c3f740438f760794021810b101617a4422410b83ca228c55d87bb0086434c6c4810a82c30584342410b908a1c9c38d85e3002a0b2c3844043907e20d419683330ade01dc0218e050029010e3dd878f066615bc8f98af700ee0cb44088a910f76094414687ef0b3a15c43c68043013618ac7da810b2352189a315c4ed15d614642f7855d0c9e3ffc30c456f86661eec039856f0c561fba2b7c32d002a36c403987bb0e1107964088a910f762c543b9831d066e0ccc1968abb07260a2c03b81e5002a11a42f188410ff2395455388650ade3754399456f83de468487a83e883cb1eec0f2878e8517202c32941e590221dcc19b832d06661eec128828b051a2c545488abb072608d43ee87f91bca20dc0f2856f136e2bac3448fb50e6515be548856f1916033c07280ef0286297a3eec7ef1082166c31547738f76) (ReplayFast.packedGroup 6 0x3bcc923876f15264c741cf88f910de21d41e288b712a624644ac88d30d2e3fac238476f8ede1562468cb8f04b22a640168a9b0bde15642a18aa10e7233542fdc8970bf5156612c8a990a862a8429083e106be2344553802d153617bc5c787391ab6214a12cc543154214842ac8aa704b223467e08a9f0a022a9454e83e1132a28544ec88d3248e37ac0558b25116e25242ed8feb16861a549ed42598a862a842ac8aa70c6e09641af88d10ede35dc359862701ca356c99d476f9f821dba590c1f31146056a3b7c54315421dbc54f42598a862a8453d8fc1153e09643b7c5eb114627cc74088408a970ecc2a542598a862a842ac8aa70a022a4c5528995142a276412c86b30dae2ffc43f8a9b085e3f0454f931d10e9096631b8543154215645538501154a33ac312862709da141c087810d226e09643b7879b171d1dbe5218aa3266a084c97887f90ede2da454f45598ab223d6370909c8ab323d4678802d15362a74346886f263a22640178d592635150e2a1850f0ab223d63188a9691a314041c68aa48a87150c5908b3b11462ed42f581eb152e190c85487350d1244ec0e4886f066a316a2a1cb2116762a7454c8501154a2ebc553846d1f8237ac35f835f142a27646ad878f14160e3411a88d10a8623d407e8e2b06b12ebe5908baf1675155e44d85570b792ebe44c8e5d230a283a5c7cfc1153d2cee54b8a9306be216454f931d19262cc455187f90f1e1e343f787f1046a289c5c78075005a44d2590ca9914f60f845d78a9717762c842808aa515260e7c42c889716762a9a5ddca9710b22a7c3818501154a265450a89d917d2298c3d4847f1546228c5da81d322764b825dbc1b110fd2ed62f588a30c06283a5d7c3e10c862a5a5ccc10d021e32ba5cac1f11b8d2e3e53d8a930cf241825bbc9850d7e3e5447c8d4e8efb213c3be836e96df0cec8284b6b83e60ecc2514b618f9e30ea5aec25707052d4622883b109392cf63d38e2296433f045908aa114f614045528a930bf62a9c1cf8b3b90222a7c5498a631c564c7447c87a9132a28544ec835506ba3fd442890270ebe165c1728c531fd610b40c38c6f178a353a590c501154a2a4c2fd8aa7073e0f843818b211f821e8c54f8739165a23e44a9c7a304d628544ec8a9f1c561ce46908ce10ebe353c2cb8953132a28544ec840518a621d41ae81870d2d2c862808aa5152617ec553839f132a28544ec8a9710b22a7c20287390f3621bc7f59247165a23e44dfcb3d126d257e0c1895e8c432094310493791a6491c5a248f9885e35b2310c42d10f917ee1f0806f14f516f6373888487c30f84296caa50a03215c54b43e1953a29ec4ca8a1513b22a5c42c8a9f07c21a2434686930d2a2a6c0168aa70bf60e947f58b4318de231445d8937125e18842de8a990d7e2f2c0d588f9010e07440768f4722061c4430d85f1193614a42968219009e3d0c28048f992422c9421f81db17b918860168aa7132a28544ec841d05b621f443f8a930d661b14226844f0cfe233489b8579154516f608d88590b7a23e4968825f137e320433f86831ea23dfc30586210f2d26fe311879691f323e437486ed226d23e633f868311f2485c89b85171642043431648f9821e18b46ba851525e916f650a8995153e00b454e8feb1686245c1d28aa713b22a8492388f90cfe16f44df9137034202ac59249bf805a2a9c50a89d90b6215e45928aa30d8a36d22deca9f15421ce40168a9d1fd6027404c89bf06f60e0c2de826b0762191454945bd8d06371c038802d0b7a08cc87b9335021926fe54f8aa10e7209641298a630b7a409c3fc89be91f328544ca8b43005a2a9c4ec86b30dd21bb443f8bff0d560054592842f1e8e2a4c0248f8f14c517ee53d8a9d152e0f843468a9b005a2a9c5248b510d2a1a4c42c8a9f132a28544ec85fb080a21b440282e5168606ac43d841d085e238c5928bff0b7e2a847968a99020e3a9431a92d124e117ee53d8a9d152e0f843468a9b005a2a9c5248b510d2a1a4c42c8a9f132a28544ec8a9307663fac43f81ab168631bc20e8f09128a0dec0d882350bf63a4c54c45fb921606ac7f588f90e222f7430b884d10a2326c10c8209055e176c3d38d2c87c32a5c42c8a9f153a29ec4ca8a1513b20f8452485fb154e314c59d8aa11022298c3d4886f081610348378b4311e62d243868b518d661afc7528a98969342540ee4b3b98a6234c6f98feb248e3c2459bc6c5212a1c322fdcc53117e2a4a1f0ca9710b22a7c54e8a7b132a285443583e110062a4c43785fb166e22fc5534b3797561ae439281ab18c917ee54e8a9710d6216454f8d0907c228547f58803132a37cc5a187f9154629ec4ec8a9b106636c45538ed10e4a2c9417c81ab226e1acc35f8a990596043c2fd47258d8a38b2181c3b70c7e0c0a037c06f19e603fa0d7c1af036a49ca0aec343115e22ac68b91e50e490106020815d01992cd631d8ea290e30e344384b33909e404258fc85d00ad18161af86048ac71d042b1416f82d235aa0b1c6dd1b1d024e0b1809282bb0574049416982d2024a086c10d0125035e06b809281b3036404940e182de024a059c0b30125007600e80e082e700740b94115803a045200dc01b02e5044e00d8112963b225c3994299844e0a6414d87c900a92c6644d826c942f014458f406f99e6118c0374a139cfe)) (q (ReplayFast.packedGroup 6 0x2e6628a8517173131161a28d10987b434c00a41018a2a145c08048f7986630bc43f81ab1da23a5477d8d471869149e6198c2f261e351c74a88f71da2149a617cc2f15f123de6198599261e21ec34a8527010e2f6c40f8bc517ba13cc4dc8b050be6186c40287a7118a22d47b3852f11ca23dc09087591692184407b452790f606ac43f8c351bd2425447c843d03621c44726861b1ae614a42938c3d160a26c45598b03153e20040b88b4306ea241c48b8fd713d530f63fd8805137249aa61ac80d160a201485b480d90021fec852456b9146178c94486d91f9e15ac4064c338c1a1afc619480d80ee48bc4064c33a40630be3fd8afc9857193c8544c258ff6201451c89371615303e369910c98132b9c3fd8ae297fb27ac1d18bdfa5562f4e42b93d097772b243fd8ac4975f11342278014971f296c3fd8a5696970cd403b45c9913221042e4904c96771ee42f0884082e705cc0df801a82e74d040df8172937f01a494149538c5e145c312441983d610621f0c333221d0af65ff882321590ace92389be84b33f7443a41e1881637ec43640b9a12a078204fc259152a14045528995142a276454b8859153e1e9c15e870308fe2a8c04f8175081a379443786890d222a6c6d887f123e60acc89b86dd0595027e2808aa504b22a5454b8859153e1e9c05c8aa10e720f8455385fb1fd6234c15e8995142a27644628937212a1dbc53d809f09da13c427b8a990c5e338c3148a49194e0394094812d01a214949d388ae813f14045528a9707c22a9c4ec8a15132a02e45508859153e3fac12c8a950f4e1ce42fd89370ede234c4628907248e2fb44a9809f067e0d0412288af043e131c7a149538a022a9454b83e1154e28544ca80b91542216454f8feb04b22a543d388d3057a1c0c03189491cfa231445e83a3074a3dc204fca9710b22a7c05c8aa10e72140455283e1154e214c12c8a950f4e2fb411a89d9142a26547f585fb126e1dbc53d82bd0e0611fc55188d300c6252473e88c91232231448388dd248e027c05d80d50a5e14d42638049115e0c8c2da89a3263a1fe44a989810fe1027e1ac809f043e09124a9ca950a022a941a980bb01aa046c5d4805514c60cdc650476f871a0cec83945fb90462e422a1c33b071a14662068de110dd0f8615e85fb005a2a6c15e8a9710b22a7c05c8aa10e721404552833b10a617bc54c8ba70dc203948558d40857b2a5c42c8a9f01722a8439c8501154a096454a87a7132a28544ec8a9d07c20e3419d8c9f22c637cc6378519154e00b454d868d199e36549ab8aa30ff20af228cd24720e602ac6a742bd9132221c44287ef0b9a00ba05cca9710b22a7c05c82bd154e4d5c44c8d09230a2a8c307931a857b02e454b8859153e096454a886b10de34249ab87f907e22a8c3f887ef0ea2298c715854314f60f844a987970b9613043b78519070646e415e810c92a714045528235144e465c19a8a4907660ad2468c78f03a6289a3a8c7bb066e43a442288a3208d150e2808aa5152e0cec1c69073142a216454f8feb132a02e4435880310de103463789d9206a353c5ed88c91232314c19288c511ba096454a87a714c638ac5d4835904f6035411a80bb0f2e214c27687510a5d02e62808aa504b22a5454b8859153e265450a89d90d12150c54d802d154e3fac05c87031be61a4c1f08c6f071a0cec8398559206a353c46886c314c625ec43d48d193b228544ca8501154a00b4553870307c2156419d838d20e6216454f8feb1be631bc6a78f090b621b0c43d85bf103e434c6b88aa3226e2a6437682ca8ab310ac17240b9952e14045528543153600b45538995142a276454e855908da0e7c17280b9102219e22acc6890a862a6c54e8a9710b22a7c2808aa504b22a543d38a15132a276423f8aa3265a3fac54985590172234453d8d5b12a6084c59d8f35081a378259dc689265a2a4c2ac80b90b0e434c89b8bd50dba3cac2bd868325ea094497c495393b606244348f350b2a1d8a468c76f220102e642c8a9f1fd614045528259152a1e9c4ca8a1514c638ac05c906f18de155620685548edf113422791368ab3140455283850746329c1c68a6314f635ec6b3844d226d150e54b8501154a150c1d1838d14c6204453d4543942a1a444ca868f10b22a7c7f58c6f118a1a3454e8501154a096454a87a713b202e43dd88110f1e29ec6ad823504a20dbc2a182191d62214c80f80b301e6310454c454393b60d6443480b5203e1d7205cc6890a022a9412c8a9510b22a7c3d3899513b2298c71590c90a8621a41ae8355017243122a1c501154a26544ec90271d76213c80f84c506b212040678a49078b191c305425984b20f143dc8aa0878b09641e287cf14c50f1628082590eee008454d8aa507460f141af83e10e061f142fd8aa71fba150c4a9854b8d9e35322a1ca930a022a9412c879907461f1454f873904d638ac3af84c519c21fe43bb802115360f141af83e10bf62a9c7ee899f0bd6265450a89d9147e4efc42d8aa30c86150c54c854b1492014c4c39017126e142c0d092db226d150e2f786c91786214c1a087ef0abe39aa1e2c2590a022a941d1879914f6356c5a5823f191606c413589d90f8a2a7c715873922c6479c6b48355133e09ec2df846f027509662808fc10a862a845528a9f04b2156438188d1154e2a644ca8a1513b2) (ReplayFast.packedGroup 6 0x200c3ff8b0480bf23e429387030f5a314c76c859908c610b4300805f21362db44289023080233b202fcc530b321eb476c8fb3080a353c61a892b1286017c68281831cfa087c23c82771bed18062cc85ef0d222f1461a446398a61664697923f17a221f44108c3486f3173c2e5867e837f20445fe81b91c664ddc3fc87b7037e14042128db7113a210c18e90a2837f0de43db80f70a4204ac40884631e06005400f87f908b21edc7818da9173a210c0df8c0088c71edc76b43798f6e1e343db8811025630240dc8e3301ee148427685130d7a22746198db71bae140432a88571c8906e60958c09005a19541bc841d08a2118c230845b002a16c40dc863d09da173c4428897006230ba0dcd3770bde27ac5fe81b90d96185c94181a510d211d21bcc02d0caa22fc4439377112e05fe6098c2e82570de40958e33111e0d7c8968c84825704ac28a837902fe043c1c1825713d61e2c6ba837d01321c1c28b84ed01ee1484300810f070608d41be83850ff24aac38c8b8f1ace4ddc202805702de471238cc7ad00920a04866853482ff1c1c1bc812b0a2e13b407b8edb002a0e0c1bd82f901ca2e6408383850f321edc3dd8b8f255627ac02491990a6a04b47a3859317b605fa383c3790256145c27680f70e0e3b6c00a838306f60be40728b99020e0e143cc87b70f762e3c95589eb0092466429a8bd110fe04b42c98dcf02ff05fc61a470782560de408783830f16095c1be80990a2e03dc29087070c030ed4300885f0fb51c1e09585150a2e21fc35987070d62195435c8719185d1c1e9558379021e0e0c12b89eb01ee0df41c2887f0d662f4411a81a110ee06e46b38b8f232e38ac6338db683734ddc9418d2f10d216640dc43798256145c20e91ad26ee1c1c00a846308b238cc4cd87bb0f1627ac5fe8379063e26fc4348472933704ac8d685170e0e005423181c901ee14843c782570e321f6c5e988a48e33043c6334707825646b420e82f904be118422b8e330f1e0de63dd8bfd26ee34bc4df8bd110d216641938c3482571fe409591cd06f230bc3168097083a1e5c7c18edd23a2266a1bcc0970c5a18a436f871906260052095c12b185e0de43168f830b671b7c371801486f304ac6178cb7021e1e5c7c18fb524aa4f420e8ccb7188204342d9412b82564ddc31e8bfd13d603dc1af83791c6607443168f83190918f63dd8b1a86f303dc095937713d62ff40e8862d1f061acc6508d4703563a5443f8655085e1a347688c3483a303940838ea7171d04ae65b80f70c7a03940878107021a2e3c62088110f2e3e0c3cc89eb17fa08d41bb8379002a01242d88281025604b418e81cd02fe128c24d88a311320fc46178e3310de07442cc87070e2f06ac61a463d8ff218b4314863d185e1c5c20e8baf08a21ba44cdce331756195238bc7f90c5a18a431e8c2f0d663e0c65086551336005437a8e33034203dc5d88d6723720df44f58b8f046a0ed4955919710f6087c6a38f85160a06ac38b499b8ff218b4314863d185e3e0c65086550d1a1acc07b85b10de638cc5d8837d070627ac5fe83b5076608d49558b8f0092465c10f8d47160a06ac8f187179d2e203231ec6e30dbe1c5c96d80148b671e4412f861281ef2eec5058bbb0f722ca45dd80f71c79122622c816e837311cc18f8c3481ef2eec0dc881117fa27ac3dc87f909da16cc07b85eb09124aac31e83b3133635d41c1825f002a21044228897067238cc17182ed139605a41f549cba6ee10144e587fb1d7a2a8a4e5d37713ea26c451892c705b5266e32785eb0f721fe44e584591335272e88f8014933707a40e4899a8c7b13b407b864f0bd606e43dc837d06fe2ebc356863d03d211644cdc9cb0e5d122644e83bb1ded03de5c28c09102227ac5e98c2f02360d7c95580310caa00b47198c331796351c30d86150072030424481b101ee17c447188db115603541b245b389da2eec5c28c0910222ff44f58b8f187230bc5e992ab006249b432a802d1c6630cc6a3861b0c2a16cc9878039018221342f8880510061ea44cd806327961d7a61ccc390d6617ac27681b9170a30243dc87f91082225c719887f0c2a10742f783830caa097c36e8014987317ac408805303722e146048bfd0f721fe461c8841108a228c44b831d26ee38cc9e8864318ae10747634c57978611dc32a81cd0d321cba61cc5eb0c9a227442b8c3883732e146048e3d09da143428481b89873402c61c872c8373039430c85ef0caa186c01686b31c6630cc2f587b90bde4f4432a86430d321cbc0dc8caf26822e6a5c2c7b90a1e32d462b8b8527a132e6243884487a31fec40189fd147226e41e88aa2996732e43fd89fd14722c2c6598aa2997327d45188b03153e32ce845896282d72d6c0b54cb19132211a650c6ed0dd2005264bcfbd160509b61368e4c82ef2c144008a3113621a3485f85ef0e1a06947ca886f0cde23a44708f0d02ee03dc1fa83fc8b672c143ff8801146226c46a3806318de252464b85db0b662f6c01887c2992f28c44fa8b050e161c4434681d10caa00b4719907d1955325619a913a98fb1fe463d8bd3255617ac5dd85e90ba6228c58287ff146226c4874884313d6384c19a87ad00ee05d40b8892f27a237dc3528049171e191c4d981c7044931ee451908d1899319e3138c5b8c5e4f4262bcc410219313600a832f1085)))) (q (q (q (ReplayFast.packedGroup 6 0x57604c846d02da1a0c650815c847706e432a870301e208ec43780eb07e21124461423b81e2026c069805f1c9a1fe45fe8399066e2e3c42280fd208e17b42d28bd48373017c72681778d721a346a38ed1040903c6069846d00be1fe463d817701e205760ae8c0881e303c400a80d3188d03c63fc80d318f630bc0bb8e3301e2195419788450ba608720bbc8990b923132078c7f901a631ec02f802d01e206fc0958c09005a38cc0b1878d0a2e30f2075c05f1c9a06fc1a18435185e1ddc075416380be39340df8343086a30bc3bb8bfd01d740d4075412b9c6630bc60e8e4c81e300b43fc80d318f6017c72680f1088e00542d88c47181204ac5dd85e119722cea078c02d0ff2034c63d846d00be057460480f107d245bc24985e7208e1694342415d9c9a0e347198c2f04ee30cc6558c031bd6351c0d582171cea30d446685bf160a35c44028f08825738cc6198c2f11ee1a5410240f1988203846238cae81a7017c72682770f762ff40698177005a38cc07b81b902ba058c51c81b90d66017c72687bb17fa05dc0168e3301ee03c43bb81a1025610d449881be82c706e4359805f1c9a1eec5fe8177005a38cc07b80f110ba09dc3fd823b0342150c61a86c30da2207c6178c091ef6228c0f581631152127c08283ca847706e402f8e4d0f762ff40698177005a38cc07b827702bb00542d8815d0a4d06e602f8e4d0f762ff40bb802d1c6603dc13b887b10fe10f40dc88010ff6207c2a190a48373017c7268177005a38cc3dd8bfd01a621fc21e887b01ee1ddc4fe8a39037200542d88c4e837305dc0168e3300be39343dd8e21037e03c442e816d180e4e2a0bbc0f10f722eec069846d00be393432a81b9002a08ec1ee8e331132362c16c80ff0dea06fc6178c091cea05da1eec23b01a606e400a81a10caa1eec4f58bfd0f722eec42e805f1c9a1ddc13b81ab10f60f7461a807d01063e1440f89b9160a2014462938b06760e3c4348eb11dc10f7602c869110de05ec338866f096e16ec3ec856713fa3baa11dc0d3037200540d0865501e21eec5fe805f1c9a09dc3598d8b1c661b3407b85268373195407881b9185e08ec35986b91b1638ca11dc1b9185e1ee45dd86550d1a3db42d880f108da017c7268d47040a38cc6c582d90de606fc604817799fe05dc1fe87fb1371081613b8deb0e2d06e62d8865501e2034c02f8e4d04ee228c07f8e33037206ac43f843d186a1a44437817b0ce219bc2af85ef21b630220dcc5e30136195402f86b30d92302420b90db0b06167c62d872c81e3034c07882d900be39347198449002a16c40dc841d10fe057413b887d1042150c40641b98f762ff406980f105b238cc2248015083a21fc0ae805f1c9a1ddc51c80f70255057602f8e4d0ff235bc3678deb1812195461785170ad503de19d903481e310743dd89eb17fa034c02f8e4d0eee06fc1a180f713fa28e40788e5f047605748b38e3282bb2c14402841d04ee00b422a8655002a16c485b83ff136d03c65828805137206fc20e8e4d04ee0684235802d0caa054c043834307ae0f7472f836d10d20ffc10280f1036619c433784b7138903de72681bf0686107413b80f71c6600b422a8655002a16c40ae815306da0f5c1ee81b310d21f84338415d8ff628c44d889f510020d0c7508e5f047608dc406815507fe0f5a07bc343083a21dc23581a11f8a2f4481a83ff1019034e3dd8bfd00be39343bb827705f2034c20e844708a638cc5e881bf068641cc61a805907fe3f1409540eb97a221fc13b86c5186a01647cc81b90255034e17c87b917761eec4f5879908da217402f8e4d04ee1fe40758e3301a6302421986b308c619540ae8c2f0d8a03dc293c5431869057604c809d25b617a40ae8417242615fc31387210cfd118e21980eb1c660be43dd885d00be09dc3fc86cd0d721b3c61a8c2f0d22057443783ff013d10ce3dd879901d638cc17c87b9177627ac236885d00be393413b87f910fe388421e809f02ba30bc6a380f71869057619788a325b617a4091916f03e60f2c7df40eb865e1ee45dd87bb17fa1e6402f8e4d0ff200b444c8d8b05b24e5c32a86b30ba603ac5e6871d181212842f783f11ab6214c21990811fea080c5c483571fc63c9430a8617160a2a7c05a84f301ea0572075c0eb185d06fe55181b98ff62a7a095c9fd22cd03de03e80830d862db443d897b103e201458240d38f762ff417c87b9177627ac02f8e4d04ee1fe42938d6f25b617a42a18c350da2228c1978e2110f63e1440f8b8f154607cc091405f8ff203dc0958c09037238cc02f881117fa2f4c955852701a60684369887f181e06c42f7861b0caa13b42b58f830029034e0df80f70256017c4088bfd13d611b460481b91c660d7c13b87ad0a4e3f8c7d980d30c0230d4206846310de1acc1fc8ba110fd180642e84f30da22f447968057087e239449140d38f5a09dc02480d3186a13cc5ed853481a71034069886f030630c20dfc0f70256017c4088bfd13d630240dc8e3317a64aac0df852703561acc231c8a3081a21bc9e886890306061c1128c31171d06fe044808100f611b4604835f04ee1eb429388a303561acc36486551daa00a416f821f18de2c1483e887d083a3a0c17f8309153e0a040248b8f1fa607cc454405f825630240dc8e3301ee4ddc40889eb17fa06fc02f92aa84ef) (ReplayFast.packedGroup 6 0x6e4719823d03021e6c58289f5146244cc0558db521aa1ae43628419171e10cc18483050f123b0c3f5443384ee30d46a78695205910660698c2f037238cc13981810f362c146da86c50156017c86e8799047a302413b8363243a0ee47268df3206a203220bc0d902910ff628384d3053d0d8e31f8051063633440f38ea31cae00520c0c1b91c6614840698c2f08da09cc02f8d53183609dc9ec80ab03022c1451888011b6a328c86a8a430d8a0c247f088b71f3224ec1b18ba08303034c61781b91c6609cc0558521183609dc3fd880514720ff484a89370d2a060443743fda48e02ac1fe86c5126e353c34a894327c10ff66a383fc847b06e4719852101a630bc139805f1aa6306c13b8c33047a351c59681ab195639d461a921b212a20141fecc510e2108f606981b91c6630cc139879b26c506e60698c2f00be354c60d8277005a19540dc8c0901d71ad434680ea837322640dc8be511320ff413941b981a630bc01686550d1a06942e98d06834b1acc0698c2f005a1954346805f1aa6306c13b87f9272e056c60480eb90de0b84075415b8de62492075c5ef0c2e27fc3868f6d10a619bc0d280bf18de0f4c8e540d38ff2228c0ad85eb054203ac02980d324763f3c19793d12276190c39b92e103e2005403b85cf1c31056e0698bbb025608f419b80d30d662eec0958e3310fe107411e88a30ff248ec38e84a109460e141d8815b1c9904ae3598273005a1b8432a8d1f1811034e45182730ff204ac0dc80d307fb00bc44541b984e60ff45ad80eb171e2eec09588a3063a0cdc4f58bfd009206e414043fd8256228c3fc85eb07fa0cd407843fd911a228c069801503d6421c20c42a191460cdc150412b91461fe4095823d177617ac7e7812b047a2eec45180f087bb20046da90d51fc2290a136c05f1aa609cc9ec8c1b04ee30d461291bb1609096689d90d6847b017c86e8bfd1aa638cc13982bd13d603ac5c788a310ba09dc3fc852100921f4c12c831d066a0cbc5d48281047a210416f85d30bd2178c75f8077002a1d640ba81a12149096645191288257228c13987f9066e04ac0f5826d05422d6c12c42a18bd6443a12cc41d066e38cc451885d04e6017c6a98c1b0ff24f6443e887f21aa486c51c90e9247600842f18655002a1b3c2238d9904b109b609581f103d60cdc71980eb11461c0c139805f1aa6306c13b826d0bd217ac2f180771776015400a82cd02d60be49ec82bd07ba28e458282a107e2103424e8c2507621dbc72642a180be354c7198273057a4f6442e8c1b0542008432a887507fa3c52150c3370ff20c4414e82a104260ec44ed8e4c87fb38cc1398c1b10ea10f421c8e4d037e0ec469243dd8ff636d440c90d5148628c460681b51fc2258c180c6911be109ce02f8c9684db0cdc660412b866e228c09584a109460fc41c283b11c9a056c842873282b70fc419d8e330e06306c13b85e922de06fc21a917710de276c1ab8fc505be061c246412b883a0cdc71980eb171e228c42e805f1aa6306c3fc887d17a2486c874923b0ff600842f18a39161619545d788711c9903ae45193d1025649fc11d8225066a1a240758c6b23f503ae02f885d0ff203aa095c1f31146217402f87f904da1b9c197845302b604aa136c7f900be228c0f993d10c8e217413682730e6e0ade7e7913a84e7191c45185e90bd6178c3e98e1310860cd41978077002a071c4d9426d9c66228c0f986b3178e056a11dd13b044906e611f826c81e317ac0dc80f10e5906e632193d082574e5c2f580eb8fa6210a069c5e31961020642b92aa80bf2f7c02f8e4d01a64ddc0758c2f010238cc0bb81bf083e034c07580811c66017c7269377185e04ac0bb81bf0726306c13b93e71c0e2d0c479928310d2023423a93d101ca337c0778ba7181105de44b81639aba16f2095c3931a5d0206069937700be39341c985451a5e034c02f854504ee2f44040807900f630d2040c0d300be15149bb8e4d0726381c13b80d326ee03ac60d8b43128a39f44798c6f12b623a402f8e4d18221acc2a28bd110fa30bc1c9812b010a020481a882106160c044288343068e0d14582910708e611dc59f815701ca21a40ef812101de302436a89770ce62eec25587a70a6d04ae02f8e4d01a64ddc60886b30a8a2f440758c2f07261ddc60d8277186a23e484a81b320e6302423b9107068e0d140958b2f177504ae01d8c6f1686240c59f8945048e39f43d682730a6a12a429b40eb81a64ddc02f8e4d072609dc075812b02c638cc2a28c171bd63044697887d17a230243598c3505f20c2c00a91070a2e34fa0b1c02d0caa034c0aecc1326ed03ae02f8e4d01a64ddc3818393250603ac34687c28257017c72680d3025630240ae8b8f020a026c9bb8b551c6605dc60886550d662e8c28a86b082bb017c72680d3025630240d09377072609dc6a881db037e2d54719854517ba34bc23b887d060230d2095d377182e38cc01686550d1a1ad42f7928310de19bc22f83f120cd03c689d93d081a703c40d080d300be39343bb87f9025630bc45190e91082210c5fe8c7d0bd20cd43fd807713fa28e47db8e3301ee459c20e8435037e45bc5ab412b81e2034c3fc812b1c6600b444c82b70caa2104359868d1d1504ae38180f100be1fe443b81b90caa08ec34493d102ba06fc0958c090dda32040b1875117a9)) (q (ReplayFast.packedGroup 6 0x1f3c15e865513d6152c7cb826c81bf02fc5dd81d5185e17ac040937704e6017c6a987f901be27ac5fe90dd034a0af4136842f212a432c23b41a581be2ff405f8bbb03aa30bc2f5808126ee1fe4204886f0306432c23c40df834a037a0eac27301024ddc3108277015636948298c3481bf09cc04093770c42017c6a98c1b04ee07543cd8b051462486c40090d51b6a347421780df18de30d47f0890b0b7227dc3c440df817e2eec040937704ee306c13981d50f362c1440089f5146218846da93c3185e17ac359840910de4f4434486910c861cbc32a8b9b01be43d20eac26b01024ddc02f8d5304e60af49ec8621183609dc2028c5325fe0b942178c351a9e01844af41bf8a0e18aa0aec6df238d04ae3718c8881bf02fc5dd85eb00a2157426984db02560edc06f80dd01b201dc1278333191904ae0408a3113ea4ddc60d8c0b1c99037e05f8bbb00a217ac3d781ef162e01da05fc12b1c66148402f8bd3255605ac040937704e6354c60d93d9017e01e421782e4817f09cc040937717a64aac0958e330c42148402f816b1aa617ec9ec80bf0c1a09dc61a8059081221bc9e886910d2a195461789630dae18bc25c8ea303ae08145c740bf825638cc06f852100be2f4c955816b01024ddc1398d53183609dc60484f71f56214c77993bd138e06149128a4311f234546ec8b25017e24fc4558569098e12ea095c0df0a42017c5e992ab02d602049bb82731aa609dc016865502ba30bc44b81bf181213dc42993bd16fe061468a8c590256411405f86cb111630d4158841d081207541d58474837f0f440aec02d0caa02040ae40df8a42017c5e992ab02d602049bb82731aa609dc15981bf01be38cc016865527a218bc31a8c2f171e1a346988cc30d6e0eac0ed886f0d661aec20488fb186a06163c2830b0f01037e02f8d5304e62f4c955852102d602049bb82b327b2306c13b85fb047a188406f886f05c2102461a8079085e0f7443f81850d664f0c5c78b35185d037e5e992ab0a42017c0b582b3037e21a41b480df0d2a12543fd88050c6a06145c7436997a64aac139852100be05ac6a9808126ee0acc2fd83690caa21a4310823d27b218346179021171e0eac10292ff12c60c9e21783268567148402f8bd3255605ac040937704e6354c60d8c0909ee17bc2f885f30caa00b49de93d9181a1e14719830b226617ec47c880516ee30dc49b8d170906102445e886f00960eac15941bf830206fc11e8e33005a195434683d191ea30ba11ec08126ee2f4c955852100be05ac726839310a209cc6a982770a8a17ec60c9073206a34bc70390b6837f0604434860d10a2075c11e81bf07a238cc01686550d1a19a4617841987ae10745e643d1837e02049bb8bd32556148402f816b25fe354c13993d9183617ec8bc88cb084a43041938cb2847b148402f8bd3255605ac04081d703021a241398d530ff208f471985fb06d2195401093850d661b5c9388205114a0c4422b8b8f020e0e0a1b4c08126ee09dc3488663035621fc2178c34847b00b489886550d1a30ba102cbd3255602049bb88690a42017c0b592ff1aa609cc9ec8c1b0bf621ec40c921b10fe20142178185056607540c38c2c83af2f4c95581a581020e7c9bb418584e6148402f8bd3255605ac6a9808126ee0eac2fd93d9183609dc51c8b05168624dc9238917085e073c43f920f08ed06064378081080a4dda09bc0730bd216a47f940d389ce1b9c09b4081a7a20204139805f1aa6306c13b80d3185e06943598181005a226432a888b01d600bc5f28c08830306940c085c104e6034c617805f04ee38cc102913283030694359818500be354c139818116b62eec6068781181213b40eb4205a48e1b146f98c3483af2e3c9e881b98c6a18920d2c1b904e606045ad8bbb00be354c71985fb04e606045ad80d3185e2eec6a38e3301be017c6a993d91836069461241b98302034c617885d00be1fe401688990caa1a3438585d306d221020d2c185171e09cc0c080d3185e2eec43f8deb083a06c47268d7307663a4c604418580be354c139818116b6034c6178bbb27b2217460d87f903721fec11e81a51c6606146a3887f184a081420e83d1212a1c9472687111c4e174c0108493108221141f38335065e125c4fd82c4830b09cc0c08b5b01a630bc5dd81b9034a38cc3fd823d00be354c9ec885d18361fe435c86c50caa3094010869503ae21bc38981850ba6211419b89eb17fa30b20d2c0d303022eec1398b5b185e06e43fd823d100a09dc01688990caa069435986bb022206fc7cc90b7111610742288e4d0732090c72f41a581a630bc0168e2710de226438585d3034a04446cc423d985e09cc02f8d530bf613d42eb8e330f0200b42e08e270e1506e602f8d5304e606045ad80d3185e2eec9ec8c1b160a200406f8e33005a1954346886f047a06e404386b7219d08f6582827303022d6c0698c2f1776037c719802d0caa1a3443783f1113246ec91989eb1c9a0cdc5a841b9960a09cc0c08b5b01a630bc5dd80df1c6600b432a868d10de200402f8d5327b2306c0dc884b0e1906e60698c2f03022eec1398b5b01be38cc13b802d0caa226435986bb022230d47cc81be81bf2c144008a3104e6017c6a98c1b04ee17ec90d8ca3148636d486a8daf061213c47f08a3b1f32037a0c0c0d3185e09cc02f8d530a42) (ReplayFast.packedGroup 6 0x80e04083fb207a21bc348820302e1160e3e38842883340f43ea84188407166404083fb067a160c1dd88528303169481e800f03022b6c101841990b202fa101c1810c5640f43fc8381112e16b20c0c62b08320fec437903d0b320e0444b8081067a0e7c63b885317120d5c1fc83692102080c462896b0faa2de43a387df017e0f541ed841d083e02dc45789f913aa1ec40c0462b88320fec437903d0b321fe41c08897005a020419e899913ba2abc4298583156e1fc4152862b1e7a0f52315c33d0702225c81e841910a61b9c31588868b071d2440085828c571fe420e934324821f7c55b441987f621bc1c0802d067a18ac55785ef0cd21064556462b8702225c65683810e0600b4007862b07f621bc81e859901020cf41cf8c7717120fe416f8f35118a17bc4f483ba8c572bd42f78ae88c0312748f481948bff1ce457145d5940226f459345c98c8e295a2e0c6ad00d116b6037800f151e107c63f45a58aae0e02153c41d1b35054600789bd140202049a19237054e054440a4381870200b41fd886f1a7a216470745839d421f7c2c143bb8cd23ac410092b4870300b4007808107f60cf41c08af513522bb48a98df3207a21bc7f58c930b322d0c46488c5122e244c46e83bb11320b2c1cf83570c8a09b21ddc74b207a02fc3fc83ba8b0705541ed4381805a003c04083fb067a40f44378feb1726166472d869113e226b446283810b062ac21c0c3fb067a0e7c1c08c768b0726b44f888bf150e0e344ed8381a1020e0224ac2df234e1512007c857001d0eee443841d18fd003e1dd800f15ba00d400843bb801e215c4e9400f90ae0eec00780c507f60f3c81e87f91e361d2c24a889f0f6e23443f843bb8b062aaa007c5831556003c008cd3d18d1003e008887715a2228419e83cf10aa2b5400787b710a61cec56c878d11a21fdc145913480233c6c56b858310ee0cf439c885315562b44007cc69113e19ec1fd833d079e34f4334800f07ae004420e853b14d20eec6a183a1149d160e59884250ff24d0c1528f1b0e961fc405f456b98a6109491b817d1662166419e80fb10a61c0c33486968103288404088571479020605380a507f6020450c839f08f1020602e805900f601f402d80790aa2429419e8a21207a0fec437868901021fe48a98a0d0ad628b43468a29105e36c42c182d324821fc4152831507aa312421a8a108b0728b405280a907f62f542b98583144a1afc388458381320f3c6508f2b0d0601c40a78dc71af20de4508456b90ba228c03e807b00f2017402c805b21d21fc426b87bb054a28a45e083db0e7219a442945698f7643a22a8c859144111461d1838d074a28345088a09066e11445b545458ea63f2229bc02d13d912be25684ae8a4f165c2ca887289d301d403886ae89cf048c00a40218f6200820fbd2e310c20054224877f03ed135e3dd802089771dfc0e544b98e7e4362255c25705351236083838304be123400a4497a6be4d541be448d8c7604aa1bcc3b1146e0df46508baf06f218b2231c8cf159d115610287f0886707ac3b843dd8f7a193409b85eb211221544608053176a14242ae92e525c10eee5eb83c103e6128c24f91e905da01dc0ce81990e6e41942a88e1282830f9c1f683190f1d04fe1f3845908ae005209cc64d0aba156c25e83dc826f1f2c44e85eb027e04dc2d58840826f04fc42b81370c9a1f2c44e886702722ecc0a081ef138612f47ba881309d104e609f88570c9a1f2c44e8867026e17ac01a885525ca1bbc25e80c5138604e40a086290e6a19f422a413f8f9622742f5813f0c0646aa09fc7cb113a17ac3268867026e402c0a087370866215472587350b9e04e409f8857077600d406291350d5e01c40c888410466403c22a85070dc60334431937b09ae4cd222ac701013246aa219c5ad10810f8604e80990e0104de2f5889d0f96193402989c30aba12f409b83dd90aa215c27443d18b9e1e421b8c8871df222120e7c42f039e3182165c68d155d070606e860a801f18e431986411a7a003c7228db70a01003e69e800f0d121efc42a90d3188e070465082cb00290da62058f931fe90c2e36f80148567152c6a7907d1fb109de7bf85fc84e71ad435f837084df00b455d426d81aa001c96f423d89ee2aa2102d0831fde21120ebc68d18f1075635b868b0baa1c2a0b1c6911189034e1f883fb07ce140201acf1b03aa034c42b8cdb006a1ce456b403590ee00d2069c89302c6356c069833d0a0107560ea88931f1222120eac893110d034e44980d2834b323c53f41819e0603fa078cdeb1199037e44a8888817f2f7c040d3d10102037c02f8e33005a195405f8bbb04e609dc0d28c2f0bd6225c32181810d121cb42ff86e718120be45ba8c3501db17bc36580ed0c2d020605f8bbb171e4f44325808126ee03c45fe805f1c6602fc5dd87f903aa30bc2f58897080a314c3448737039a11e418e884683ab02049bb805f1c6600b4609865482ff056c8e3826f002903c6040937700be38cc016865501e205fa0d2c05f1c6600b432a868d01024ddc66186bb00be38cc01686550d1a037c0409377017e306c13b83ab03b6330c35b8c3500f61c4c7d18c5081e302fc5dd87cf00be38cc3fc85eb112e30ec1f086e701e1037e02f8e33005a19540408f9726ed017e040937710ba02fc5dd827300be354c06f87990042))) (q (q (ReplayFast.packedGroup 6 0x2be41118775120213144a38530800740f41fd886f0b320b5416f802901020cf445a88c5119223bc47f891302a203ec135849510a6000c0aa8005000e08041ea83db08720562002c2d5207a0b7c1fd886f0b32020401488c91226231447f88b511de0cf41118c93264e030c0ac8085035a16b2001c00300fe00144f882231726324c0d141518e06054c0b1408385be00a46498753264e214c48985f30be222ca010c3fb0106008407d826b02e205445c989f102a905461fd886f01f609ac81e859905aa0b7c0148081067a294c57683a51bce2e0c45a88c502a223bc47f8c9305a505c604180210cc206bc3a5885901f609ac81e83fb10de166416a82df0052020419e8ad3149e09b46f983a5170605c445a88ff11de0b4e1118de9080509b61fd8a4f074a2e0c0a841af810640f405f87d50cc2008407d826b07f621bc2cc82d505be00a4040833d035e4c0c1ab83f9116a232424a88df1226214c13680bb02a106be0078083207a1fe41fd886f0d1202fc8d287d5004203ec26b8661066e166416a82df0052084c040833d07620a6c12780b302a2273452a8a571be608643a988c5115e214c2f88a51021a0de20a8d03d07f621bc2cc82d505be00a4040833d074a379c45a88c91e6a25ac477891304324c9c6f481588043003c041903d07f621bc2cc82d505be1fe401482130302020419e8e5b15fe19840108df315b62324489815114ee125419b8853035e2a3c1d882a3053601541278f17160e4aac10c8c93234a4c9c05982d2835f0b54014903d07f621bc2cc82df010222d4477800f079e35e40618159035e3882168c3b1095505461358db681071064041800f05aa3b4c56d4083801e106452e808302a20f3c53b8533151e0e2c168453391460ec429942d18832003c52e83fb067a2e0c6f38a0101061c0c16a802901022a3c6bc84352686080416885d510e618044628f3511fe22bc33482230e7a214a300c3fb067a003c16a8083083229746f38b8315b62a3c6bc84352686080416885d510e6053c3478af50c0223b483c81588c03280401488ff115e088c39e8853173617c436b8ae88bab29dc27ac8a30ff243a220cc08302a21c0c1fd83cf10de054c20c843787f2058a20cc8a3070a4c0c299806682c70cf404082d500520fec437903d0b32125442982df1192244c3818f3502aa19a400289e508324c9a0a9c2d5207a0b7c1fd886f0b3200a40409153163e0e8c91b83f912d6180434540838e060b54014808107f60cf40a9903d10de166416f808322a62c7c1d183f91f8a25aa041c00f01062734522815509ae294a0aac2d5207a0b7c1fd886f0b3200a404083bb02c5020e16a903d05be0fec43785990052020419e83a51bce10dc79a88c501060eea0a9c79905aa00a4007808107f60cf45008a5d00422bd40a98a770f8e1f3c3dd8b0715962c3411082190ee61ce44298c9f1d62055448788c5264e1a4464c4153801e0b540108af501020fec19e821f07422c1c6f38b830f8a1ec43198acb161a1a3c43985930b1a054c27a86cd1046170a0a9c00f05aa008419e83fb043e2c1c57a80810742379c5c186330d1e21cc3ff821b0052280410a87b1161a1dcc457890f264e054c45587c5159601243cc8f69186e17549a182fb0501008601084d7272a2c1a319ca010052087c7878b070f621dcc58641519146178c31987030d62003c50085b105aa00a404083fb207a21bc3fc859905be190457a86911d0605444b5821f108e0cdc53b46b18b620b54014800f01020fec81e886f0b320b7c3208437139a294c101869112d6231410f83ba886f0b5481e82df07f621bc2cc87990052003c040833d074a379c79a8f590872015c7418437092a4f644e887bb178119063fc80211b6202fa319c5e3114640f43fc88408287050c0a3864f1c2518063348f348a670cdc5d784a30c0207ac150801500aa318a1adc5e310910b5619e83fb06b6009c6a18081207a21bc2cc81870a661d2c31982d5116a25ac46f8641074a214c3ef8f3b07b51a2e81e800f067a214c02b87df268519f61d18067071a1a2a16ac33d07f60d6c81e82d507b602dc7b581ad083a14cc43781871a8619041d18c77071a0e9403380d511b223a40ac8661172619f4345ca8714fa2c84981467d90b2293c5558d3d0ce70cdc331c8a316d519060078adb10b214ca319c533067a0fec1ad886f030e40f46a1800f010202ec32082d51ed60f6c0d6866902b223b446e86328c8302ec0c38599004e22d446f863381aa0e947d6462b821a0332299c33d07f60d6c4378187207a16643fc80271a8606040078081017e18ac05d863301aa0e941c5839d07422c545838a8f157229dc7f582d31ede4ad2169c8b511de1a240a786691e6a056457a87030342469434190190a66137c169810d146d18ce1fd886f207a16640c08081067a236446f88e9116a3fac16a8f6b16120f6c21c866902b118ae19e83fb06b621bc0c3903d0b32009c6a1800f0102214c31583a501a22804583901f262518ae19e8853207a02fc3ea83fb06b621bc0c38599004e350c00780810c562c1c4fa896b0746487416a806710220f6c58180b70e8a1d0c458462b87f621bc0c3903d0b32009c040833d1fd622d446488df122609b22d2c7031e690eee1fd886f0d2240f42cc8081067a0eec2d245ad9f964d0a2d2c49510a5) (ReplayFast.packedGroup 6 0xdaa054c0810152000c7298d1b04d1078e0be8081046a02a400189651422357c97f81f7142a0fc462f40a982fa020411a80031422029405481e31432357c11c81f7142a2904417841d02ee08cc44741e3810208d40018a1102fa078c136ca150cb2397c1538a4083c7030c50687bb066e07943c6808104a2095494e916f00ee09b45168111144a31048d180930892078c87f84ba84db228c0f888490ee20802040c0c3141a02043dd878f010108062f1801482e31a8c7ea4155883a030c5068b21143210ac20f8a4102ee2852040c081143a01e403d805b00fa016402e8bc10f4205545168003142205c41008a4102ee2854136841d083e09e450c426d800628440aa8a2d040229040bb8a15068609b451286e1010228743d080a9014605f429a84ed1a7e0db2100c081143a1e841368155145a030c506807d00f601e402e805900b608e450c88a304f2107486a8a3917f643a44048201214909e6040817d1fb6131450e80a9014614d4276826d144a055451680031422030c50680a516420cdc4518a0900aa04bc14e80cf0426276c1f88a21094218bc31287150c1505c603c807b00b601f402c805d1782020450e87a10152028c0be853509da09b45128155145a000c50880c3141a02943e390a50402288435986e10c5e290431480e5182221fc0968a19083a05c2136c081143a18340618a0d014601f403d807900ba0164054805b04da42943d38cd90a6a13b48c9426d810228740618a0d014602a413685350f42475c51a426d8186283427684f70f2628d20aac1111cea1acc0aa8201944a020450e817d0146029405487a70a6a288427686250c6a045c3164111840239d2040c111010108e60018a11085607da053c003142205f405380a508ee395420e842b142a290444b8d5d01fd08ce3598a2d0d1a1c3a088c0c3141a0564504817d014602949da80c3141a056450480a5015208cc516871102221acc5128f7d144108ce06189f31419080e4f98a1883ef05f49f34171964228220acc3bd09f9054604980768223000c508817d014602940a840038006020650c817d02b1000e0888a41010228b4001844502e1000e0618a0d0762228c0618a0d0006285419b849d07e245bc43685e9198104460408a2d0186283444d84430dce04440b841af8b9e2eba040c0c3141a0ec40be80a3014a06bc5048081142a264c09641af814a02a40d78a4103ee1c42100c6b50d7e20ba0fcc6df19d505f60be839f143105f61c68a11074a28240be8a2d035e29040fc81f783ee28820fcc17d261d07de35986bf1e0906be0618a0d066e21dc44c8b51105e0fc45c9417d82fa0e34508417d82fa0e9450441a38f8e2fca0bec385073e286442e80c3141a01f403d807900ba016402d833711462c8415a8451083a11145d783f1148228541ad833d0f8e1eec26b90a5178228a439c8e7307ae19ac43f40c39e3a28f41d1807900f6016c03e805900ba030c5e08f1d147a1e8c13585511fc505c60028a14822f039408b4159880a4bfa061c05b00fa017403d805900f2030c85b8f1d147a01b40aac5511461054e05f886a82a303bc09640c382a2030c135815902aa054c51888090eea2164034878d21061fbc591820f0b3a25c489a8845040a07dc19a82c282c72ce40b9415582b20544061826b00fa01ec03c805d00b2016c0aa88090eea21643c68b2312e2124c102415980b6017403c807b00fa01640938155a14a054e0a98235043e029c051827904fa0e6c1d183a10f56286451e8a09211228720a9c0c30f1d054613589df02a208cc17987f082a309ac4ef812681871ec43db8a3d0f324f5a041d3ad0199015e7aa823917da16fc27f40478e5248ea007c00f0d221a3c464400f90de21ac20488031191001e27b80ef0716322c6438f07267e19247464005830200840078b15000a3c4c53c400584d6011c0b1804704d6060401082d5005202041fd833d16022e4c81e886f05be166445a849511de214c02b8005000e08041b0407f8c8642a2023c1810042003c58a83fb067a21bc7cc817d07f22c041eb83a5265e49d420e867314bd008603f804707f6008443793011cce03ec0a9843680ff011c1fd800f004221bc81e82d5067a0f3c135807f02fa0fe41eb92b5070a0e94926839f083a08045258aab13ba3a4c556808310b24b1a03fc021207a0fec437859905aa0b7c0148081067a22d424a88ef10a6015c21c842513ba055400280070805015e1fd886f05aa4d0c91b82010cd20012023c00f004240f41fd886f0b320b5416f802901020cf455c8425268648dc100817d119222d44b48957008e214c334800504d615aa023c2df0ea61f7c4034021801e000c500802105aa00a404083fb207a21bc16f8599008e015c9a1820100fe09ac10f896b05aa00a481e83fb10de166416f80810302080c2d28db680ff40f41fd886f0b320b5416f8029010223140078a01067a12541dd800510a5015e16a8029207a0fec437859905be02040108003008e22d448e88df001e046c236833d086a015c24a83af1999011e00783fb067a0f3c0ba869502fa0fe457f83d7070a228c0f9841d1ec5000e010846d05aa084c00783fb067a40f443787f905be166400186950d2205f41fc815307ae4ad41c28067083a080419b867d0cc627c457684d71d260a8c65482d115c2011c56181f90106)) (q (ReplayFast.packedGroup 6 0x84600a85e30dbe476a09cc1f3020e0cbc15a84a32722066413383170422007600e8da0826f1f2c2f581370fa20f7402981391d9d0f763e585eb07ba2fe446085cf23e904e609c85ab1ee9058e1da844502c60df41bd841102e64dec2348262905f0ed4222816306fa0dec207841102e60fbc18a8cfa81bf22446ae8be502b6037a40ad12d02b520364488d028fd71ae443f81ab015619bc0d6856a82f302dc0bc815687bb1f441ee47e182d20fa23efcf2f08851f6e2a581ab04f101ae127806a8fb310e40fb47c383921ab21f9c31507e5032e44880ca8f7f063c0b947bd8ee614c23d7c1b10ad51e962888d9289b303646d08148853f037414f400d909e0cfc1a0875f001a4f2a14fc3bd09b1062e3e7829e828b05140c580cc8f2b25943f8479381ca322a3c8c21712311e2e4728272852f143414b4789880a0d747fa80cf0ebe131485a45df8206285a20bc051076e177c03b8a1b09a6447412793ad082d177e26d85df0ab91d4e35c86b31cc62b445298ea515091d263dc807b23551ca610f833b07120d52219d23b0bc617a421980148e4b1edc4214163876a2fac222816323691c8642b8ad08e33277c7774717813a026426f471584e6241c122470f90a218ca383c1e920760512380c9cf00291bee03189328deb04346bf46f388ae3e02377c93d03ed1b5604e89788da3145c3c8437786ee0332022c46100891af66238f0300291aee06e819e8d6f40f454a46b18436102c4ed46ab8b2a1a2a351c2dd0d17062416a466b96220e345464663962a2c248f38b0e8cb34c0c1aa464990021ffc0fb464195fe2ba490286b5005a2bd229bce5b10dd0eee7328a7707122a3a1cbc84f072e14dc1dd8ded04e518ce82286188c032bc462c8ac08bff36fc56b45d58bfe2b922d6c27d03ed169613681f6801f45bc24e40038006003a003c003000d1566001896a806f00dc00185588b1b000c7ef4571806e000c82a42b3806e000c15940f1806e000c078456b806e000c5d04553800600dc49b44c9800600dc264438f80060e3a2a8c003006e3c3a2a7c0370006153a29bc0370006229a172c003006e0b92299c003006e1e5223fc003006e11fa0fec037000607f2117c037000608ba298c00323ed0ac600182b089fb00dc64d44d7800600dc6054135800604d209dc037027512ee01b86aa8957000c01b8962892b000c01b93c28907000c01b84828927000c01b916688a3000c01b91e485b7000c01b82da888700dc80f4439806e000c83e4437806e000c75b441f806e000c7704419800600dc8a54403806e000c73543fb806e3ac21fcc00318c90f6e01b90ce87ab000c01b898a877700dc599437980063e521b8c00318a90db601b8ee886c3000c01b8e8285ab000c79a42d3806e000c78442d1806e000c7a2400d806e0032161c03711550a9e01b88ae84fb00dc59f4279806e000c5924273806e000c68b426d800600dc6a74269806e000c45b4239806e000c463408b806e000c0454233800622d210bc0031191018e00180628407000c462420180062d0a0fbc00318dd078e0018c3682fb000c01b88cc82f7000c5ac4147956209cc5564137a532422409b412f8f4a303208bd2931d5229c2088d30b1549030e3e785528147079c0828146807b22645f2803c810334f4437403b806e06ac4be403983e630aa01bc03701863c6450080a313f20e8c1c689d113aa1f045f44037806e030c4f480a31dda27e201bc037007227c201bc081006e00ec4e84037818600dc4f989dc818700dc4ee80a313f204444e880c30222274405189f91e3228041c6881113a9044678c8a01074627843d689e510b23eca061c00513b20dd410b40a98dbe254a01ec88d002900ee4fa8f1914021ea47d940379e32280401b89d50726085a01bcf19140200f44e883a9007600dc04089f50f523ec201ec0a3102227e201cc039007a186c85f86bf0a6e2812053c6df166902961db86fa81473c6450080a50f36028a052c03d00762fb4051c9f5010321644f2407d80061a346ca886f0cda19bc170858d02f625aa03dc7b90c0501e616082b902d2057c2b8807680bb026404d813f07d9013e02788570a8e3d343df878f046a2a040508aaa809f1efc02c402580060094799804e80b7000c01280371689000e0018f1d14790166448837080070204516805b00ba01e403d807d00b2154485280030f3628d43d38a1d02fa028c0528111144a143c73a86b30c4a18b431f81168103016c02e807900f601f402c8551214a000c3d38a1d0186283405382028007020411a817d000628441198081046a05f40018a1103ee020411a805b00ba01e403d807d00b2154485280a9216e078c6518a35047228641348d2d00b6017403c807b00fa01642a890a51a121a2464983f1018628343dd808104a2095419b812f145205545168111144a310465088ac82ab228c250884903d60802097c05b00ba01e403d807d00b215448528c93000628440be80a3014a333c516815514120d4c09741e380b6017403c807b00fa01642a890a5015209a485b8a41105e05dc0f1426980b6017403c807b00fa01642a890a5216e1cec0408235000628440be8a15068619641b78853148220bc07285ef144228945d381e3999e28b2054c17d010208d40018a1103c62864136817d010208d40018a11015208ce20e81f78676) (ReplayFast.packedGroup 6 0x16cc359887f0c0e138436f91c307060df41e6823504be0c5431d8af1027e18a46518d390fba2bca03dc88d083a1c8457a84871106118422e8a8515360d0c0468ac10bd62d8403d8a6d252e2bc2046c72115ea223424388830dc22b7c18c8aef08ba2a6c2308a85068603fc557839306260be420e86b3135214843d38d5f2312023479280f501e609c424b8a6d0f762bc43008e5909ee14c412084fd0b6e441224bc0ff155e1c8457a83931536023407980f52312357c38189a9046e09f447883f51a5e077c23a42719e4a210c42487f90ba6217413e82a7117209cc27986150a6a213402582710eb90c6607f8aaf08c22a1422e8a9b06320c4c0348af11ac229b43e3911510850f467578a9a87231c8457a87a90f361e9c5368af116fa2b02133c72115ea1ea43cd8a6d0c7a2bc20d1c3b3092d054619b81a281ff0e440a8857101fe2bcc4048005108e2a6a07fc3d10b722bc41c881510ae2099c53688a308da1c8457a80051536193457b888b01fe4e5c38e8f8a8c9b1e8c8dd8741057a351486a8db5036a15aa2dcc39102a215c413388a30f6231ec420884303d617a419a849f00ee00148688a9a888f21f4182844687a30e4445181510ae2204c0f884a10c9a2bdc4188837065e1fe43ea800510d62a6c34487330d6636d457883e70efe380c00a8dc107a115c63818aef0ae216e456087af15e61cec35147af87222bbc0028a9b02a21ebc423c3e71b5a1fbc03c83e88f5f0e442b881511fd6228c38189a90ff23794436886b03e2128419b8a6d0ddf41bc34545b98ae205442d588a307221c0c4d485eb13e629b410f8005277e2a6c579906f1fd616e437784a1063a09ec3d787f91fee1a2c43547af9b5a21041f387b915e208fc54291b50e8f01e43f746ef8bd6228c0f881eb1bca00547e780770ada39022dcc8a3065e3e2c3d7923a8ae31c8457a87a70f522b044f98a6c82a305442f4916f0f6905461f884cf07e216ac45183910e0626a44208847066e12441978a6d01fe2bdc43780050d122a6c399916f0d6616cc2c38adf02a22bbc10f8feb1a0a0b520a8c87f0f3226a43e287b115822bc43008d731e4a2ffc27b884d0be606c40f1878480f30afc15c8079002a15b47648150890b0afc15c872115ea06843b78015150a15b476481512749111e3f287e70e8e162c2dc86ef0ac90e462d583910bc6042c3da439191461c8457a855715ee121420e870324761fe44358689072221f443f84450d662a14399833b20e635046f681f31c1215c2085c4470215121624283130bc6005422487b4890b1214189888d8dce121e8938af6890b0cd424284870e6644ec56846a395de327c4d48af302a6324c3518d2c91131c8457a87a910eb2164577487190060802430c4330f5f07c46f246739b2e412a2efc739057a154a2d7c6890b5d16ae1c2872115ea0e7c1d1838d074a29b45298ad10ce62a1455787af053f192c14f85df0c961f3c2d545df83ce177a3d7ca85155e21845768ac1150a2abc0028a9b204a2b7c4388af71cc22f2c0558d7303561eba438c4451b35219e3ae835110d9218e2d98b3490c32bc41ba87b48ce71c8457a83a514a60e3454283a314da0e7c5578673088a1ed242fc337056921764d1834506d520ce3d18af08f6b001454d44a995de4324560873d0ebe12a456f85f10c86192c576895d1e161acc730835f0e422bd44198e9118ee2a6a383cad11fd626a47fa835d06aa21bc43680cf10a20cec19f86890b322a1416a81f70e0609f43da875f0e0e12a456f86150d663a4473047b58e422bd43d4879b14da204457847078ebe432426290711581089e11387b51e4512fe0e384be827b014414e813d04a2005406c870690972cdc768856a907b2cdc01d42ad8d1a365415680ea906b1ce47f347f58e722fb40c287148faf131c3ad47d190ae2a023e5c84d212d1c06121842706d510a621481a708e902864d080a115a1194611f91068c7310249a642d7875a3b1205ac39306760d5c16b8d411bc6080c05a8efc89930e4c21590bb18210b46168831f8ca22c32168c26b21ba2cc458185990736087c34489b5080a20141aa8ff506ba214419f83410ebe033c0c384c50992080c56b860b11ba0a9c06a84c709522b1c31c863115f62b946f189e30c2a0c7c168465190ae2b5a326c897065e03fa23dc47b00ca32c231cc64310b22c0c10f8521074a26d47f5906f0f12261c240820100c607dc55a8443120a245c499875f099a002c257833b15163f3458c8ed5161d16ae20b831b0029118e1de8dda87830cdc8fd430b893620d424f426791461f1c19b8dd121d107665398db514e9066e0ec870c802f1a4c00b40c590ae004a050c6910c91004e42a8012806b2a049b680a0802700d47a68ad7018a2aac4d0819b0026135c5404013913a00d47a680130c9a18e455e8acf0cf6118c62c419b806a2b540628ad109de1a3c3488f4d15ae2aac4d08a691a4228fc0fb814b8a963f7413641398ca2031470983c120ca2f5c0f9814b0336071c1338139061504660fa811889d70afc96b44e98fe23fbc423419b829a3e9439a84e903364eca1eec1e90206052a133c89d0ca22f5c0f983c10296099c1ee87d7038e128c41e911287bb0f040f9889d0e021fd2133c65103e60f040a59065113a026c2f187f522261cdc2e685cf09d6066c261808f2759))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f745c1841d087e28ac0e687070396087c10c80e5048e322a18cc72100be2bd42d5812d15e203fc0028a9b09a21fbc57b81ab1cc23bb456087510f4e29b4160c21f1da90a4613380ff00be16ac0028a9b09a22bb46f98af713522cdc435886f1da21fe417083f10fde1fc410082c104f201e48da80f71509099e0968af100be2bb42c386931d5a21ac57787f90f621c2207fc0ff05222bda07fc7b500be21dc37b826703421acc57689a901fe2bcc17fc17d10f503fe07f812d15e21ec413381c9038620249bd88591dda1fbc93d87511c7e1dd207fc2670392068404d86b30e42017c2d5812d15e211b45768af513522bbc17f8005153603fc9df821f15e60a4457b86f71d5a21fc76a8feb1be6085c48c8927064a10fc13d89db046a0fc48db82ee81ff001454d8a6d01fe0b6457b40ff80be001454d8aef04ce07240d0809b0d6604b45788aed135221dc75686f71fd637cc0fb80ff066e1eec0f28c4122de0bba17fcaef0e42017c0968af115ea1e9c560800515360b6477686f684cf1acc390805f0b5604b45788af505fe0a4457b86fd0b62145c18c8aef06460e443d38267046a2b045428ad10f262dc2191c12d15e2017c57689a910fe21ec18680051fd63ab46f98a9b042e08044b982791bd62a141ba8a6d277e20a218cc05f05221bf417f812d15e2145c74342ff80be1bdc148c00505b22a6a147c5150f2e3104148828e85df36b41f483e702d20afc5154275883a042c138cc1f1b0104b63da872100be16ac57a8aed13520b6457b8df301560c4c5778ead1fd6154c10086c51bd642544a2887f150a10740d887110bb635cc56f906914a604b429480491ad234dc536425f8fde411c42242598356212a073c0e7086d092621d8be283a30924435886d0d2a0b74117403d913200f4863815a807b22645cf803c827f3fc474882bf02b503fe579843910f5008601080ff03022a6a07fc02101fe0b042258aaf1b121fc200dc18f0035008602f8aed15ee03fc20e887d10fe2f4436285ab083a1c8457a805f15da26a442c8aef00423fac1728df31d5a2a6c5578201088a09e4542833b1bd903fe0028e531535030e07f8a9b05b22abc62980c30d66205456f805f155e10142d58aed13521a54349813f01ca185c42885f30be20d542a8825e827f030c359881515be2abc09f840501fe2a6c22d85ab0706095c536885915de087c65f8f2f0e0d04fe02f87cc81ff017c1c040c380be3a441c08a9a80bf017c57b80050185017e568805f10e902361368275090501ee2c985971d7d017e0468a8501fe2abc38189a90b56261402f840518a62cc42cc881105aa33dc536405f81fe2abc3908af50b5601ec56087a7130a1c0c4d48af10e72234c2fd924700be0fc4437813f05aa10bc0c3827904da252c48a8cbf03a1017e578872115ea16ac03d8ac10f4e491c39c85fb11a603fc5578985000a2a6c3a5805f0e0626a4202886f10da04fc16a87f9083a10bc0ba863907ce09e4136831d0572252c48a807703a217a413587d31089023607f808d155d04fe3bd8d2f19060b5203dcad110ea01ec56885ab0e422bd407f813f15e2190c557870313521e6c39c825910da21bc40288030d120b5486b8d2f030618e444b82ff15ee0af4217808b123209c42ec425981fe1014557413f827e204412c405f95de03fc5578703130a017a12ccad10f7217ac07f885915de2abc3818a6d037a222457b898500be2cc43fc845480bf1c8457a8aef13522bcc02f815319261aac711413f8f722b4403d85eb027e2bdc44b884104b209a61778848837b17ac44b8748827f03fc5578a85011b1c8457a89a9006d01ee07f8aaf0d66023409f8af7037a09a457887b90bd61c841f0807b18222a1456886430ca638f42e78961002a35d41c1837d16ba070c1bb80d907990c4e42c8ad084d306f407f8aaf027e2bdc04683e115be01ec3598eaf11f236d45ff8a9b03562bcc134826b1b520c4c57787c510120282189c72115ea1acc07f8aaf027e2bdc0468bff15be23e40d582690f4606f42d58ad10c8609c610f878884d309a44ac808b123216ac07f8aaf0e422bd4381840515a221d40e8c86f11a6261434b83230c7106f62d5872115ea03fc557813f15ee023456f86b313522b0460888f903563c9420281bd15e218043d084f717fe21342f9878503c616d438a41bd81fe2abc09f8af715821acc6088a85037a074412fc81114d906f609f8af70d6603fc557872115ea023456f8c11150a2b445988eaf153621ec0d588f907c201ec529864704be16c400a81bd0386071c2fe915884bf1ddc139826911ca25d4796882909da1f54743805e83a31c8457a87ad027e2bdc35980ff155e16ac0468adf18221ddc43d81ab11f221fc38180491f0a120c139826909da241c4ba8e871d1e20a4577846f192504fe44b807b110d030e0bb8a9a811b1b8457b80ff155e1acc0468c1115090286421871b1089023607f8aaf0dc22bdc35983d1011a16cc03d80a10e422bd48e1838314da097c41940a1811a1e6436f85b300f61c8457a86230c3e04fc13381d105762bbc578810d0f421e8c5608a6d0bd61354061408d8dc22bdc07f8aaf0dbe16cc03d86b310f621fc303842f09c2314c598808d027e0afc57980bf08722164050413f827e03d63df83ee811b1b8457b872101fe2abc59887f900f6) (ReplayFast.packedGroup 6 0x3a44187809d268205cc039858102ee1c5c31184c309aa1db43b392ac84ff2e74162807102e5006e22d802d00360aec13f401ba3de006a13fc1771d2200b422d827f015a039435981c702b6044c1d9802d004239a455686f118a5006e1f3801b07dd096e38c8774841b1d1c3f8413981ae033209bc2bf08ae4aa206fc9c70fe9004e00980050a010316016802080b337e4559404f81e232aa009c0c50fa20cec02c8013009e215c722867b2462214a069c20d0691004e009885500b2215c56b8a6915aa1e7c06f8f4d0026016402780c50fa2215c56c8ad71a8a29a2009c85700b20a540098295155639140108ad3018a1f4406f8a331e99016642b8058819733fc57040598196034c5558e45004203143e88f4d00b228cc569405980b2013c56c89a10e0611fc78d405981a62aac4d080c50fa2016426b8f4c80b31e6402c40d381a6255455e829514d2013c56c8f1b0f564efa069c0c50fa2391433d804f15b221545b78ad4809f21540698857026e0a54009813710ae0a54027413781a6215c72280c5026e2b5c44e87b705161e34167878e826f034c42b87770026034c42b889d15aa29a406287770fa204dc09c8abd149e01244eb40d390ae391401087d5018a1f441e789a115a60dd414a8a6901a64db442a8ad50e7214ec19d82d91e9a096c394840d08161dcc4298ead0bee07dc485827d041206ac15740d390aa034a167c3f3226a1fda069c8571c8a0dd41678f4d04b645ac06287d110ae2b5c1ba8ad506760a5453483890a760d541bb80d307e6123a1c0c2bf2062101c3fb437790ae0dd414a8e450042031420e844b021647547a68d8117862b3a1bac857155639143e6431987e647541f540c590ae0312147c19d083509fe10780f51b81058e6ca886d080a2ac2062ce4500420a3c5348f1b0a7603140b18aab076a0b3c8b48beb1e9a08d4072827f217a2b3a13fc41312aa293c55e83a100921eac13f4163818a0a3c42a880d1e9a3914534839b080a11b44d087cd113a21b416d87f9017e10748188da90e4903167228163155603143e64163851e391444f8163105d0c4e702807685df3f743ed428f9c8a0a5414782919a7a13ba147c547018903fe7a68b148113242c49e82ab0b121f9a02fc201170100860108aaf18a61c8457a8021155e0e7c07f8af306262bbc0028a9b080a022443b805f114a2bb44d486950d26132454282db166226146d2842d0ff207dc24a826d10f6208c578817f902240c494e87ef067213a442187b9208d04b6202839f18a621b434a869310020b6c1008da5085a01e208ac42521763aba061c58f099902260108aaf00be2bb457b840501fe0224629886d0d2a1a4c061805f15da00845578089080a21b43fc8c530d261a545798005153604b48188114825b1c8457a805f15da00845578c530d261a542028005153626a47488a85215602d208ac72115ea1e843bb852100422abc1cf89a90d66056c56f86011e4a13dc42688510be61e141aa85b505be16b2061c72115ea017c5768021155e0e7c3fc8af3080a001454d8af713522bc406187ef20622a142af833b0c2202d421482df083a109c10b8201111e09e44b986b302b6175c56f84f3104e170a044c08915e60084557800515362b0459887f910b2045457887b914161fbc8188a0f0f1a117c28491351a720bba08ac05f15da1c8457a8021155e02245798ac11be626a4629869315de3fac0318941042e2464101892f03ee0e7c59880051536045439c812d0c8a294c325878904321d641478adf269e05fa147c4fd134e214c133c341054d04b65778ac10e422bd40108aaf073e087c7a18789099a18c425441158e422bd43cd887481ff1f540108aaf080a0c4c32a886c8113017c01087cd155d008607f8021209a2bda010c02115e61c8402f8af50b5604b45788005153621dc0448821035603dc43e8e61150a10741ba8a6d00da2bbc3d886bd1882043c6ba816e8113017c576872115ea16ac0968af1004237cc4d48af3002e3de40318949042e246410189070402001454d846d064a01e40d080870d8a37ac84a887f150a1c440d883750bb629b403687ad1d1e2bbc29487b10c361af456f407985fe1b0c13c40218e42017c0968af101fe001454d846d15da26a43ea84d115ee37cc133831910da0fc42058217040225cc0108de5064601e43fb82bf011209e4169849307f216c45ee811b083a0d7c1778015039a057c0e5830b022a0a3c1e54089825a2bc407f872100be2bd42d5800515361344010880915de26a41338aed1be62bdc18c886d0816080c5bd8291011206ac73086bf0e0a3bb456087a701ee2a143a9837506ed01e602f8aed025a2bc407f87d5000a2a6c2688af704ce26a46f9831910da102c10b897306460084405820316f60a4469e913500f202240d58e610d7e1c1477686250f1a2b0431a87990f76294c1bbc50314d90c8e362865710f501e601087ed025a03fc0028a9b09a22bdc18c886d07e21f5462f84928043017c2d5812d01fe001454d84d115ee0c6443683f1052234f401087d50fde1fc403c8485236a2a1419d9035200e124a18cc05f052234f418c8feb10e90c6602f85ab025a03fc0028a9b09a22bdc3fc87ef052234f401087f1090a01e4818886915da099c6f987d508da26a41018217040215644838927063209e416984930b62)) (q (ReplayFast.packedGroup 6 0x2bc818827f16aa056c8d1813f1d2242cc3cb427f84fe06341079031015e1fbc037846d005a282c3dc8e3d141e142449491351a721f8213fc019031a083c057820d20621fbc2af806f08da0044016802102321eec7dc879704c23a445f381630d660fc443786f10d221a3c3468e0f0bde39a44d68ac3100a19d405e8f251fd216b208cc1190f19083e0c687ef0abe1fc400c806f08da004401682cf144e0c541078075226a1e343dd826105ce0a1413f434388da06060168021263a2e4c0c08a9c85cf056c848888e859f004c00c806f002200b461182cf154a396c5df42cf88da0a160168021263a4d5c5c98e0f153a454c5374271805a365401041a780262bfc5528e9d14b906363fc806f003200b40c68020834b055c338418d88da058a09fc381188e0052037c013002200b4010806f15722c1c45f803d034a2ba458685ef0e720b641ba406f802200b401087d5031a0a14173899915660b2c0d38ab50e721e6c138813f155a01bc437834d059e2da209fcc6b027d09c6009879b0e722664016802110ee29f4926833b10de21ac206840b100607dc101885312da0fec1208db917da16fc6f6882a834f004c00c82e7031a069c35981471d22223c53e924d083a24a419d8270834f004c016828505ce0b2c4cc818d079e00841a188510bde17dc5568eed155221bc1f8840d0816365409f83790ff21c3453e924d11d21fbc0d381570abe19c21a1c02d050a0b9c16580211b2a1fe417ec7ef0abe19b2173c2d903190b866ca82cf900603aa142c18d00320b64558418d802200640168021031a22fc01e81a5059e2bec5438ae115f20a1454e42cf831a069401e88bf002200b401082cf153229ec55089ef153d0b3e0d2803d117e0044016802110ee1f5416788510bde17dc2fa86e5134a2b94571879b1b2a3e645c9880305c207dc10088e112da09f41208db917da16fc228882b06e6397c042839901f10b3e0d28019007a22fc008802d00420b3c1df86b506860b9a167c02d00421a3433787cb17260f4c42941a5807a226400c904d0c1e461426f418d803200b455882cb26ad04460c2882a80df3f9c5564019977a05dc00c8557112e01bc0c68111156a004c01680210032225c656855700de06340888ae50bde2a845458343161a004458189b5083a0fd41c981a5002a06844368d2f100a200c429873d0e7e08ba0d2c019112e155c037818d02222a841fa84cf24810446016888503921b9c35683170f2e1fdc26085a08033004c44b8cad00de00440168021213e24a4088801100de225c2ab841d213e24a400c85eb034a1e643cd8849153e2a24559831d072639520d2c01100de225c2ab841d213e24a400c85eb195a00b401081a5132a2a6453d8a93153e17bc1c987391a5e214c1a28347059e21ac73687f9100607dc420827d0f9e13ec53190450ca10b3e20e909f1252155c0d28897195a2a64008806f059e00620d2c01100de225c2ab841d213e24a400c85eb195a0bf45418431034a4a5c3448acf14d6435c5b086e685fb004403788970aae107484f8929003232b401680210bde0bf4167c68906ee00b401085ef083a0b3a1bbc5eb112e193c39b872d03de1b9c6f291b285fb0bf41a18bbf17e22aca1a4c7cf1ea50bf6360886e83531f3c028864f21dd00666568018834b2efc5564019802600b40108367022200645ad81a9034a17bc0028a9883531ddc42785d50e7226c45ba87bc834b0bf40d481a515290bf62188852835313dc31940198026006408d8a89151e29f436086e514f629fc541873908ea13dc7f383491a2a35a40d4834b0d8e0bf4158436780264932142c343106904460888ae9106a2c1a00cc019002645f4547828515710066009837706ce00645448a8f132229f43608a7b148e29fc39c8b5b08ea13dc1a48fe71a2a06a40908d6909721b1c1a587f5193a078a1b3ca8306ce2b8a1bbc8510bde2a6455683f510de19a41eb401986ce26c400c8a9f15c61b1c1a187bc86cf1ce4429867708620d0c1b38d1515290dd6009851e8693214c0d28c5908610b9e2ea8852859f356c5f88938858b004c56d429180262ba44f78b068023004444b8291238216f2148cbbd0023004416c82908577067c9b4429190b200b4148401190b2004401688851a7a22642774173805a008437885ef0d1a2bec62c8ac28023004440487ef0b9a137c0e48d9b0575004640487ef024e00f400882bb16aa02bc15f801502b605ca008c809007a1fbc093802d0022223c8e082c508b6117c1f283df002a07ec42c85cb0ada18b43539369227e067a162c03d057700b442c8d3d26ad0046093802d02b60afc42c8011013d0a2e3f7855f04ff004c016802115d217bc3208e5b0cd905ce2bb85cb1b4218b2037c89700dd053e009802d000a14b40bb8536803700b400d8177004222fc04040f5817e21b2056c0130a81020605f8162803702047f8845b00360e0c18a8dc117ce053c1be8385005a008443b885902ee03d469e8257076e254405686db121a2b6456b8ad302c649b43a080eb159d03d61318e870f623a442e782e722b902060bb83f110b200b404040ad82b63a4200dc45b005a006c07a83e68037004c00d845b005a09fc04e8315061e3a4468180ad02e60fa423e81770e2e043431181071a720f342c087c7098613543b692ac82e700b422d801b04fe) (ReplayFast.packedGroup 6 0xd9c73383a5149602341bc8aac811b00b41b38e67028e0e9452583850c1a023455487cf00a2108c32785eb21de141471b8b1715560f4489d8ee6836707bc1f1872e811b00b41b382bb074a051c55a8e67149608f43d0870303fe2aec0d9884d057a061404684518da62edc6b941b38f42316468a909b03660234412894f0f0d07fe06280110bde05dc0ff423d89da42e4211823d1559015e3cf805680030cfc000419b8d2a066a106c0af041911360388466886f198437e44318cc21aba214c6610af9109e330858480431a1401044258d060082070c0e1004105960b28020883715d401044178d3e0082209c6a10041059e0b3802082db05b401044078dda00821fac6dd00410fae36c802087cb1b5c01043e38d3a00821f0c69b00410f7e34c802087b315e401043d78dd200821eac57b00410e3e2b9802080af002c02b400180020e3a07bc38d01ed0f4e04e896687a3192c20b43cd91460d6a0e7c39d039d0f2e0ce83e2879309bc64842d78f5a0b5a1d6c3ad18590f1e3d68ebe82c30e7c33e405d82c201721b1c7cf06c503f63e080fc877716cc92a43b7889a3e3a0d1cbaf03450a5e3dc8296870f0e1c62e41bf8c6206fa1dac7b3140d08ae3e4822a84631ecc11843ab8c8617921d4c647136507e631b81f8874f3b8c5dc439b85be15120b5c52102d5010e008804284cb09940b94393994e14b21c4d0ed03010dfe90e80de86ef41ac16242cba4ea03fa137ce4701fd094e25e897080cf019c14541479cce20441b3402d86ce399c1cf802d10222ad2016c39f059600b41bb8aac805b051c1cf8ab104a62aa43d080331f3a00b4010882304dd0dde1cf83a514962ac47338367229e0ddc20e839a805b051c1cf8ab104a62aa43d083a506ce0d7c27b8d7300663164010884d0be600b40c2932f176e0ac218dd14f0f860dda165c39f04a61ddc1d28a4b1cce0d9c1c282cb0b9e147418d8d25229e0e9c1bb431b800a2a4a165c147073e2ac41d28367000a2a4c037932f107a36d434482cb156e45ac473406f80de006a0a3c39f074a292c1b386b3028e3a9455543038cfe0082129ce670f9e399c1b3839f074a292c18183850636094c1c4837f1cce0e7c1d28a4b00a20e1404d83931dfd0dfe18d8e6706ce094c3548367073e00141bf845915250dfe5f0836686370e7c1d28a4b070a0d9c733837f06360c0c1c4c777020635242f08147155a0e4c1c443a78392173c354439b9cce0d9c12981070c5a4744650932f175600821ccc68700410e4e3258aaa87231e8427b8f9b1e5a208c412878a871301443e783490ab6026c2768d011dfd0e0622c837c86f32cd42d9825306ef041c1db837e8273368409c401380263c9a1bac0130cd50dce00983ba8697004c3314347802619021a2c0130a7d0d0e0098f8c862b004c30e4133802604ca021c01300850b2600982c88263004c09842fb80264802173c01326f10b86009929a859f004c4c142bb80263e8214ec01307990a2e0098a76850b004c55c427f80262c42107c013079107ee00983c6838b004c1e541a780262a3a0c6c0131149062e009885a8303004c565417380262ba20adc0130cb5053e009865e827f004c52e40df80262c1a04bc0130fa5011614e83bd00a9006651b8db68023004400c813f008a025c016802113422b4c56785ff05c22b5204bc13f008a063400c806f002200b401088770faa056c253828b18a61bc42f7868d0d221a3c70789ad15f61e6c39c885316ea037c53783a9147e000c10189730682025a06fc011003201bc0c6813f008a056c145846d094e2c8c3f7855f18a600b42608e0f00421a3457d879b0de217bc39c8853135a1a3c348857704d6037c0c58a550756053c33a8f0d02c6201419f85ac829f00b437880210d1a2954076826b16ea11b43598667029e1be4494888e81bf00b40108afb0de22dd439c85ef02e62b0c36584f70e1e037a0adc013005a0064037846d02b64de429b415b805a0084008801900de04fc022815b031a11b40d386f116ea00b401085ef10ee1f5434686910d1e383c0c08feb135a1e6c39c8fe9015e080c0fb80b3054e25b408841a798a601ba0a7c9ad005a00842f7835f1d22223c54e841d07ea12e41a583d908e61fd417d8370822313ec0889380812f0a9c1ea8f55010a20aa03acb230f4901160d3804500ea04fc00c806f0022004c236924d005a00840a7809702b7304c57d414f98262a1a04bc46d005a00840b188770faa1014437868d0d221a3c70789ad100a420419d8003040625cc3cd88530e020fec1208db91ad216fc4154075802601bc2369379029d01160228e91026e056a022c04500ea346c0d34075808a06349204045802604fc008815b111e011404b8015038a01d497987d280eb01140c6806f08da00b40fd913500ea166c4bc41fb831a1fba04bc013027e0634037846d0022142c2e585c70fa61fcc42282e30da901160ad888f008a069c494818d00de11b43f7929d012d069e00c834300dd025e2e286d4808b004c0ad888f083a221409f818d003201bc236801110721f4c0fd80af012e01148e392f3020e069c9d88a12834f004c53b8a5d074e069a04bc15b111e025c23241fb80261f4c0ad888f08da00b49798625012e18fc31881fb002a34f435385d10aee04349a080c708ca15b443783f1057504fe0c6802d041e))) (q (q (ReplayFast.packedGroup 6 0xcc619b87bb06620dd63c681e51d0a2112115c36706e608ac1ba87bb1882311c0858c3d1a4e05ba1bac23b09a90cc63dd9116845708ec18f845f06ea00740c084850e821e74433401d86e60d9c19b823b01460e2c1c280fd0f9e05641548ca9108a259412691ff0a2e179c00e9151000a140200ec7cf0456216403b81ed00390c5e1ec810a85eb36e417a8743054d0bd66dc87830f02090c2a741b98c7606e2132c3d9089a0992179d031015e1fbc1ec83d5071e042c00a8271a2de1f8207ec51701f908ee1c6802e83cf1fbc94e838f00ed06e62d98420831f197438540a3805e0e343fc81e71eae09c41bb836706e60e2c0f382cb031e3d5c1c28331066e0a8c01780a3101637940f680dd086a21fc35986b908260c0c7a8860a81470d9c1b9838b03ce0b2c0c781b9070a0cc419b82a303020dfc3fc802f06ea0d0c051823a853710ec21e82d28147388c3b087990f3a084c18f829b0f1a094412a851523460364051423b9eae2ee40278172831f079c7ab836706e60e2c19b802f1772063c44c82cb058a18d40b9830b070a202c6f281ed086a0e220c7c1e71eae0d9c1b9838b066e00bc1c2823b0022202c6f282cb03da118c208818f086a0194296887f1e92125211dc37503ce3d5c1c58bb9005e0b1431a817319de1a34062804f0595079e1b3837307160e1419883370546228c59082b505ea0ddc03281f31146191c0b8823b00ee205c8b781c901ba155c235860b062e3bc20dcc38506e60e2c1b38337098a0b140dc88a303e60ad432382f502e201940e0807683731fe47ab8271070a0d9c1b9838b066200bc19b82a3058a3d5c0c0837f0ff20b2c0f3882d05e606e423d8de50686219c31a879d0a560c7c10e90d308ca112a23dc07303da10d443f41b986620e141b9838b06ce0cdc15182c505e618d40f3882d05963d5c0c0837f0d661ae4225831f0f3a06e44dd847b1bca104c181444b8f1a040431342f382e60b2c1b3838b005e3d5c5dc82f303da3794185c04f06e90bce1b3838505960d1c6628bc70615079e16587f91b220e141b3837307160cdc252849d08c6079c20e8de506ea121c22587bb188e1da2151c0510f9e2fdc17982a288f70cc41a1837f0ff2219a1c5c02f26060e2a0cfc167107e067c06b83d500410cc642c8376803b18fc028833108f6053400a801d033212d223dc105066318fc6c142f586620bd48fd444ba1aa0c7a21ac41d086a126c8b7852c87131c0c2434351913243a2017c51f005d0ae61ec87ee855b04644f384e106050996270816187b2023e1f58302805f00bc1bf837306ce0e1419b808f1522004444c8375093a112c82e8a7a811f069c9818385005e0d9c1b98337056a2a1c1d2846d011e001453d820b04ca2a040b081670d7509961b3846d034e0e949818385005e0dcc19b82b5150e082c0f6816084171ae4346883c82c30dfc0d3820b07124c0c1c2802f06ce0dcc19b82b5150e023c15683a51be611b475689911fd608044798b491e4209940b08bc6855b082c1c481a70f4e1fe46f2886d06ea0d44696426586fe069c105838926060e14017836706e60cdc15a8a87011e001453d83a51be611b475689911fd608044798b491e4207dc48f81610e2221fc0d585d3087e21140d887bb151636d46b9837504ca0f9c15c82bf00ee11941c7830282c326440d386b30d8a0c0c2a987511515023e1bf81a704160e249818385005e0d9c1b98337056a2a1c4c88689011e0734790870d0e261b142e98feb10d637cc3fc855318422a2a047c37f034e4c0c1c2802f06ce0dcc19b82b5150e0e944c8846d093610745e58bd1166e00147568feb10d637cc0a9826505a629ec3fc855305f202bc2248a8b23461eec3c6402f834e0dfc981837306ce0fc428e87bb1516023c5438161005e0b2c84288a3178e1acc1128a80805f4c0c1b381f3055a1b9c01785e308f62c7228ec37f06e60d9c19b81a7011e2a1c0b088a306b6042c28e408f87e20d9c6498375000a21bc4368a7b0d121a343fc916f071e4e4c010401d811e0072105c20b0a3f2164540420b86ce0dcc0d39303070a1f3c0ac8051066e0a8c1058bf722a226040ac8051066e1f3c151820b162e178407e91ff07ce14760028a7a8a2f1f3c19b85e1108914360b380208a0b0e8c0334023a6be008a281c5fd0199038607084248a030f9c29642eb813a026c3d8916d1d0e0bdc422851306720bac3ba885918850ace32481ab056513ce3d886bc89c30f841f180768047008c00a44d5800a14b20a8c8a302a1134662c8180899f0f841f18b4b099d0e5602483950501133e4518842898305b41fa842487db178c1f5873285c70b8c19483ec897b3e2c00a44b982d2072a254c43b04d9125e3e388a3066e07ac5f9877087170e2c09f44958d661092247cfe702e511f61cc84250b3e14f204ac015195e420c23e4045866e011404a4487868e21fa22fc45f090b11cc06f447d81c20fba239c8590589034e04c80d300b911be40f86c310f5119e0b683e888cb101c1eb801488c30e8409f445f8e962f7a22ec27f25de0c7a22dc3fb0405114e1b382bb10220a2a1c9c5131d0d0cae3a0881b172103ce07982c2855b0dcc44d845306560e148149302847b17bc15687ff1b2907fe002839283df09743c7413d884614342f58653066620ec09e41478f76095c368408d805a) (ReplayFast.packedGroup 6 0x99c0008d0d06aa0fec4349038818f062c0bc80c70f52045c160827b09172cc453242c19b2a29ba13dc865052d031e3bb886b0d121a34002908f166221b423f83f1049629bc5318a6514ea1ddc451829714ce15e4535862f0152007c13086250c4e1cb428a80c70bd213943054261914636ec2d9424b90d61a44847868f1fd6080c4978217123224240fb82011662087c813800b1daa2134221876f175a09e405b86cd20f621ea0bcc24b017e200c0bc87a9022e1d344c68a651dda29ac3fc80eb000a0b6c5378a63083a08145a34179900620143bb8005060200a410b820103ee246447988e904c2101416d8c530a9600dc20e842d0d1a09e42d886cd10f616ec0bc8a610bb2077c08d8b83053a055c01186750bde29aa0bcc21f197e0d540bc88510ce9098640288030602080c497821712322424532800b01ee08da125c7f90eee062c236848b049600a405f87fb100a200c00283010582080411b8a6114c61dbc81880af041a124c13c8261083a16c400a827b14de1a34768427b8eee108c533857914d646dc2d981eb21fe072a11bc8050602200c10b8919064a080c497890904021fec10f800b04f6276c3b7823710d209e41fd86cd083d122e3fc87a9022e1d34401898d1dda108c53580eb14dd092e1af846d0ff21ddc0c58029060202fc3fd88051006001410b8203121224644938973125e002c1258a6f0d722eac1918bc88497108c245400b843e3b54192827b0496002c000873f175213343af448b91461ddc5318a67088a083481885790fde46d49d2843314d615b4245802284b309645d5442391461ee414b85eb1e5244ea1d4c7b90bd6145a09ec6430bd61eec028813d0846157426d807703660ea486989608b371fb4714459783ca212403b858f8bc616160f8851c8b0315e421c9056840b17ac3dc820488ab17ac3dc84548afb06243ae8ddd05ba0b5214bc7b90c8600e49708053052e361c2bdc32f002915e62f78bc320ae303c84d830d06cd15d68348a56854719cc8da40fd854603f22b9ca5520d22a722b8c8a303e6273c431452f888a14b2151c337077a0a8a26fc40b10d90dc65218ca321aa0c241b844b18f36214c7f4834103c5120e0ba8301081a37941f2886f041a137a0f1c06303ee252413e85dd098e13c4297404b8f36491c15e8feb09ee0ac42f885f317da2144228855304da120c0f1851911720e9402544039fd2491c7f588d3000a1b241808bc303ee154c201827d09623b922a8c5f10be6018c0fb893304fa13349d342b18f36491c15e8feb10a63fa4607833b06820dc42a986190fea0ac410f83a3130d0cf61dc833d00362a7a2a7c1671bca08322a3c3e50c6e17ac5e7872f084a228c87a45458c6e17ac5e787370e5616ca2a0c9a110220a54540803715550b0607b82c114c114fe556853d806e2a0a29dc3e50c4d1476208851c8a6f0b945494535956602fc598453182da13047fd84e08a572c2453c806d1625011e02384a08a53042c00a81eb093d147e3cf87ab063e3bb40c044778bde11dc58445098a122a2228ec10b0941145e321855c8a1f0e945274509a4063882280c4650145137e344842481972a1c0658a548147028c212816d0029130e4dd8302896b38849458b7315310db61b6875a893b1674214449b82ae19d224ac24118d9123e59b841e891b010426f4489824e434c511402b9ce614b2014c02b004e00a4878448795ae2b3c5af8abc890b1eec274447ba1ea109223bca9116de2c4a23ac107166a280c18d4457a29e115c431446b9e061e34507850909110de6142839d057604fc1bc828a88c70f94312444d88ee3d2c23a4207840e0912064c50f019216cc597444b843e3b0221ec46900290f361fa801484cf0cfc133439f96be2b821c5c32d25a9044e1ea81128713017c388437f82360a72004c0090962100a1bdc6eb15590dce0b383e886cf022c73b435195f21e9c561416b82d61f5a1a1c38f041a0082046c39f01190cc619d8fe68617415c43d86b915c1023e20d808e859f2eac5e18ae085970e3c0104291846a0b3c3ce8ca28477004c72c831e821307cc323817080d70d5c1ae8cbf02120cec1098a7900d62a420dac1b52215029e0538131091908ae607856a835f3a9474981af19c5044e2698b9681470f64181403b888a09741bd83830766044a00fc01f1c862d9c0398428805f1fa43f2881f0ac9007611d801d04560d1c01d80c505960dcc1b380a3071600bc07e815910f61e54009402f847600741158f57007603141658173177200bc185822b0076031411d8367003a0d1c7ab82cb02e62ee4051838b023600bc236837307121f1c1bf8ead1a8e3fac14d8bca845708ec1b3838506e60e2c42f81f300762c8411588a307c247a41f6810a807708ec002852d06ce0dcc1c580a3005e0cec00e833105960cdc08d846d05220c7c3dd803b16420f34085403b82e61b247ab868d1bd600ea148c23b08e608ec017801d05210cc600883510f8e0d0c247401d86ce00f41b98367066e08ec051838b070a007442f923b0bd208ae8b784d4803b08ec1b38373014600741158331063e0b2c5dc802f1eae0e243e3837f01563ab46f982491bd609e47f58200886b0f543f7442197de36e427684f104fa02cc1ea8b2309850e365dc83010d723ab405581d71bd606ac2d24389866e097a1bbd0470fdd)) (q (ReplayFast.packedGroup 6 0x26c4236886b0d121a4c34a886d0816085c48c82151dda2b141028b0505f202143b782cf064a2a241a98ba90ae90be6436840b10d61a5434989b108de0bfc0be844721490b3e84a876f075a15d45444215936208cc46f8217123207dc57c8ae3240606ac19282c109fa17cc10a836501aa3e9c0928bdd175212ea160cc0f178a4292064ca7113621c0c1ef88a3052e2b140028a9f009a21ac43683f108161034345858d0b2a0f1c52b81f3044a0fb47c583cc809b1fe417980be809301346db802700923bb408b8eed019221ac344886d081a102c236877700520b0410b820300c607dc16a891312e624bc4a082cf06161d74696884f08860c8c1ac80d105a60be476a809f0a0229d2185c21f043238ac102921914ea1d54263846f005e1594155882116c90b3e4078d7c859b0bcc6f28413040b493c2804049809a36dc23680270eee3fac102886b10da062411787a700520b0434581f7042e07444b6891914d6087c9df8fa71daa0c8c02482d285833ab48378a6e83a31e9c436886b03123fac34581f704061afc792826703a21d743ef835883a332ac5e5830d043213f40e88c0f07f108be436886b03123fac11787a9131a29ac53780c31d5a07dc49a82a50ec2213439e90e2854b08643a78283869a13f4429422f90da21ac0c48feb005208bc535821f20de1bec6be422f90da21ac0c48feb01861d8c75d875b04320d34537884d0e7a3ab45e58cab181e08bc18683f8818706242ca868b04061afc4978f0b018508167f5846d0eee1fe405f87fb10060bcc54e8a991c564cc45318b8b1a8e32ac0d587a9042e080c484891912e624bc7d383231052002c1698bdd024a2eb2026c02703160f7c14b8117000a03244358feb000a00a44518703009a21b41f8868b0b0e132c837921914c64a7403b81f102ce0fb40cf8f8b236a071429440c98ff202fc179809e809b3fac002847f14ce2b2454a821f20de341417982d519dd009e026802716120324559820518262be2102c18b036a2b8c364818f90224072064c04d004e1eec584833701922be40b1c6b9031d03260c580c9036a2b8a064c8a3018e204454486c910da0fc41e08cff14ad009e0268027008602fc0648d95160103260218b1313821c0c0b18aeb0192081456641638086204423b40cb8e76228c19b87e9054a169c81f916f02a9009e02680cb0f76009c0c6816301021fe440888410ba60a0c776837685070c2c1678879043a3392013c18b004e06d631781b484eb2adc102c7a708fd06d63dd856f0f1a30fc69391a30b6643fc3134027800a062c13a87a7004e2674408821a804f3fac1808027166221ac4cc8aad0d1e08142f79057178606d43ec40278ff62044102802713320e1c4c842758e0600143bb818b005211fc1028811043615e429f421b955200dc53f42058f763fac18087770bd6190c32982051662075455642058eee02fc4018811042e08cc4b988ef040a1acc364853d1f3d081643d81ab1aee0dec8b58657105217bc05985bb0935032e02682050f760cdc10d87a701963bb41a8827b1b29032e19b88110f760c2c1678879031e032c07e8ac284370cdc40887bb040a3fac18087770052086c776827b10d621b46ca91830d1e0fc4543847f04020cec07b876f15fa09e413a8c3f1ca616c462080b884f71fe41ba80be84370c2c1678879031e11fc0ea8ae0831f365434687f9031d08167f582050f321e9c1808811066e228c063886b10da1a3c1f889f3133a1adc53f820103ee03dc3b782790b621b34085887b094210e40f891171bca2b22102c7031fd60c04002802908fe062c3dd83371146031c435886d0d1e0fc44f98201040a02a4317821b0d661b34367862704f2309c17c801484370cdc3dd887f083a445c693815519f20954022420591461ddc0ea8ae715324a742cb41d58bde1b2482b8bc5181e06ac1b340c78f7613d205cc7e1002901360c5804d1612031c05c876481d7018410d832108020d7423c834103be451406a40b98172045c13d8d9515f102e62368a7113621ddc002886b153e1a24346868f0d222be4436829707e2102c5628217040207dc48c88f3017203ac57180a903aa295c02483ad06a63e9a0eac8a303e63e2c0dc40eb8bde16040da8bc2818f26c43bb818b0ff202fc3ea80c70f32045c77680eb084617ac559820503aa16646294205908a2acc53882cd04360ce463a9031153d0756180855881d72b8c36485ef15f21a3424740c7817e1f543fc8a711362062c0028a9f041a0c043f887ef018e2acc9288c5305b61a24346868f083a2be42ac8fa304360c8410285fd05060d747a8860b024a1722063c0bf0ff2001454f87ef0abe0c0494e90310faa26c43bb80c715f21a3435c8daf03ae2eac33881ab0ab206b40ea8366818f02fc3ea87f90eee44ec21188a3158a15e4571862f015216cc81b8014809b062c06389c114f209bc10f83011fd641bc10b8203123224bc0268b31204e21ac3b18d951afa3e9c4278689098a2c040248d0d14be033c1e2404d94f23fac4e0906f0602080c10f804d157610143c48c5321020d54346875f04ce2c0426386431599013653c93bf16261fe43f7855f20de3fac4e08301040222ec10b891903ee087c2368fa702f22b340268eed084612045758b01088603aa0bcd06f1fd60c0411988ef0406001410f90c90092) (ReplayFast.packedGroup 6 0x15148bd85eb056e1512006c739025e4e04006404993e62b32014c7b90bd60a5c2118269227500960128011004a0314014804915f21a340a94049804a00440148025017e05dc4c74029805202040124029804a00a43d38049002205dc05f86b710da27cc98e40298e0600a2024c025009202060628011017e02046ca82d9230501260128049022e155c0de40498e060094014c005005211fc00881771545010e2d98624804f0fec42940258316009c0248b09138202245808025159a1e9c0028feb1be62a9c06487bb008620445898e2f24922a4439d80171a5a131c55d833b10a607dc1098219008a09f411a80c1191503265848feb0f4e270453c852b043e41bc86482170406099c48c8355080a2aec7d380cb0d0100960248089160227045848521019209ac02188111dda02fc5898a9115d640f4436873b06761014205840d132e214c6848abb0be61a4c07e802503ee154452f8f87123e09f41528f4708820c241828208819301240448b0113822c240138a7904de4a5410f8feb1be641bc101892f1afa01340e9408980922704584802703161c0c1ef8089159a1e9c002847f1fd62a9c589808500861fe453c886d0dde21aa044c0270092022402189f3026602fc14440898316009c1ef8049052e2aec0648b308093009c0c5804901b20224559925101b62be4077886d18a61fe405f811502aa2a7a077d203031d036e928818b07be21b43fc80ef017d022606c8049004e062c3dd80f5031a036c08980891022030c3fc8de5082603c41e9850081e30e9c10d82751d5a2cc40e88aac81870ddc4204089879e062c06d80bf0186051c43683a7027a1014205840d04362adc53e87a71a5a3ab459e846f067640d40788219011207da0a3c7bb04ae06ec0a3838b0029030e05f81ed0185044e4088679074e001429b40db8a423bb400282150186036c3fc8de510da104c286816707e24d9a06dc1131676079c10680af0826109406d82f1019909d65588a8708560b6a061cfeb017e054c4368b31081a26645568ab1156e030c756873b1c461d8415281f6842b4cc44088d7681eb1eec0c583df01ea04cc4088215010a06d46f2822f8232143210ac703017e04f643683a7080a09d410d413383160f7c26087bb027a190c2f5821507d6005412a832d108a20440998c4b19f103d63dd818b263a08bc07a88110cf206d45fd82ac845f04f432185eb102219e45fd821587be11ec39741bb82da043c20384590376072a06cc049004e062c06c925110da08540e9c18d03a5085605f87f907be03be0428005153d036602480270eee03bc0c681d3042a3bb408b80d910d621b43498695080a102c8478a6503ee087c9df8ed5204e25b4221832309020b4a10ac22f03db2cc44358999155a2ac434981d083a71fe405f87f10fde067c3dc9047139213a20cfc7f103a6210c187833882ab40c40f384130a0103be38180c901b21ea424540d990d6423c5988feb10da1bbc53240c983160f7c3fc80bf010a031e002809e810b0ae421a9031015e0f34070404f8f72190c2f586530752182c02981ef01b101260138049010a26c43dd833710222a240638af9009e3bb413d886d207a102c2068a9f10d637ac07b86890d26081410080791609013e0638af910222a244d8846d0eee2b8c9018509195605544368deb009e351c205886b179603dc1b38693053616fc80040c7831606d44f980c711461c0c40883b915120cdc3dd89b115c621b481e83f108162a7c8fd886b14ae24e434580ef083a161c1b78467094208d463d81f1082a0112042c049004e03243dd8337010a3bb413d819f1dda183440887bb1fd621ac7568df30d1207b419d8deb01ee2e240fb820100f2310469380b30886214c46a84ad0eb61e9c35b8205159107b643586891be63ab47f5800513220c1c53f81f7040a1e9c485893d151a4b3439d8d2d08de131c2c487e3043200bc41082aa833f26b41a8886b0d1211fc8c1820515f9021640880c908da0e9c0028feb02aa21ac4368689081a021475681f70402067c0f68deb01ee0b4c13680790d862f4443d841d0b7e400454c8ae705e6202c6f2850d02ce166a0f6ca8303a229fa0cfc00502aa21b42068811074e08040fb83f104d611b429080fd004a067c6f580f705a609b403c86c317a221ec20e85bf20022a6457382f306e637920cfc3bf148e21fc0d58f4707f10216064800502aa21b44358feb10220e9c2368777150e2b8434580f70b2a067c1a88ac308fe15f483b884d09da0a34042419f90222a1c19d87bb01fa29540778b5282ab204419b87bb0ff202fc02681e50572211454e8a992662356c53d85ed19562f2c07e84b481970bcc4058de522de104c0f6819e8193062c40880c7036a27cc06487a7157e29fc19d899d11460cdc3dd87031fd621ac43686b707e21a2c1e0858b149a2d3420e80cb0942119c56481f11bca31ea064c3df13e60cdc3dd870308da1ddc4358005211e3fac436847f07e215f4345884d109e16543b18213008a08d412a80c9010a03dc0d58307151a1acc05140c995060dac20e8154810b423c6078bc5092609e42b5937f06d901260c58027009229c40648db7153e013404281170f5a3bb457c89b115c6480c655886d0816103443581ab0d260b040fb823309fa17cc46f836501aa12ec5ee85bf023a186a042c04d15f2)))) (q (q (q (ReplayFast.packedGroup 6 0xd5404487a70976133476888690ec102264288d471fd63ab40fb84fd04320d542f7884d042e25cc0d5855103a234b4191886907b50216607925880df047443c8d4080d71e9426289af1645012e236835f10961a2416593a4809310746a04003804a000c0248011112e012c05f8cad0022031439c879b16d201ac42985ef155a2d8c573406b869a21b2025c0030316009401e804b13e6004405f846d00921ce43cd80c50e0600145d28b6922ae01ac42985ef15ce2afc54c80f101b22942035c2190442004405f80c506760d041a688730a4e1a440fb827d02d62a540378a7e8097004405f804908da1ce4062800519c2298c01e806f14d60cc45304049802202fc0248b311569012623680111aa603140028aa1007a01bc5728331151500364698feb0095000e0068703004a062c02480850f361ce45d2811f01da2aec00292491662314c55388030d12000c2a782d5098210942a183eb152204dc00a40038f362cc44018005154e101439c811f04d60c040018203121203f4575862f0f1208641fd885306760d3c548806b0256022207ec79b0e7217bc7f488530676099c27d8d69030a0912076c79b04d61c0c07683df01ea001423f8a93156e13042a784250d660fac43f84eb002903d63cd8ca511a61ce408f80f5212a10bc6978791089903d63cd8739057a32942ef808b08122464238886e81db1e6c39c82bd194a234c08f8703027a03bc549847f01fa0c0455b8aad0aa60684367876f22d629f4044c137077502160248025161e009455a8405136a1c0c0028c931fd62cc46298aa116161fe4401808505aa05d40f34085804a2ad42028c93161600145508b3103160224572862f010a064c3ab80db0c222a2a042cfeb136a2cc44018301046623bc0018973040608042029081192600143c4821905ca0fec193842d10a62f041a082670d9a0212044c40519260752042c87b0cae055c3ed85610ce90126006818b11460cdc044808500920f7c0028133154d01260428113011200340c58337000a2a9c06c8a5f00922bac09780f480931ce43cd826b0bde214c7f48b7f01da0cec3fa84f700910216089879b0112003419b88a30e0600940c589f3174a051c1ef8085000a04cc39c81171531051e3cd8739023e0af419b88a3027a0c0407e85530d9e1dbc43f841d028e027c0978155a47610cc2f488d6828f0cdc4518a9915060ec409b8861094504f609e83ff185104f67c8879b0e720af4469855306c23c52089c089001a0cdc4518025031600140898aa107be04ce260854f084a008438f83eb071e139a089c025161e0224006818b000a2a843ea89f3158e15e4572812f000a044c550412f8c5e379435281f1082209848954113866e03d64519031086503c63cd8b690432158c3fe8c9f01e20d041a681e30d2221ca06cc8a301b103c65bc8de708b5010e31783b7008503661e0810922dd022605f80251aa6228c00687030316036431780890f3621ac3448ba522ae2da46ee886d098a0b7434583f10312182c1e08f7f01e20fc43cd85df0d9e36d443f90071b31036605f80251aa61c0c044879b10d62e945b48ddd10da0b7434580d901e311fc58940d98f360af407e847f15cd02260068337004a26d4585870308fe1e646c38192810b0f7c1f284c300af18bc2314027914615148bd82a0801b022401290dd0e06062c5d28feb004e2c3c53c8739043e41bc0068abb080a314c3c483550aaa18bc321885105aa2bac5668b75096100365878a79043e33843fc8f4321ba41bc0028aa71fd62e943ea846d1146015c180800d04022bac48b862f01023e9c04b8acd18f6149409583c880af0f7c06c84c1012e31ea006c21f0e72267c8378feb0bde0c0442981f7001a25b45ba882a804f02240128feb21ba2e94002818b004e015c04280f114c629942418405064e177a078c62f1fd6001410f8ce10f121fe454984830bbe06843b78a7d019702bc81883ba810b234c39c82bd194a3fac38180cb043e02143238d050bbe012c55681cf14a1012e39c804b0aa20ac2065cfeb14d6299447c8c530aa609b484c8638810b001410f8ce10f121fe45498aad01fa0f7c0424057956a29cc1688c52804f3fac86e8ba50e06228c02b80f10e720af446980f50196025c63d87f91bca21ac5b4886d02ea0b5410c834d004e080a07ac62f1fd606840f586e30aa61cc418083de81e3015c23690dd174a00145398aa1043e3b5407883df0409015e86e8ba5000a1c0c07a8739057a015c5318a6b01fa03640258a6680af43745d280f511a61ce415e88a308da00143ea821f19c21fe40978a9900ae025c55f90c902260f7c0994113843e3fac18081f7040224f448b856702f23e9a02bc21f1e86234c7f580050a42044c18085df03ee080c3678935125e21fc02b8a2f035a0fec33a412f99c21fe445190dd174a001438180fd07be044c04b812f02671304106842510860fac2bd412f8e72045e0258a948227036404f40fd8e7217bc4298341080503d62368feb000a29cc5508ae5043e41bc76a80f101b22b1c8648d0503a2080410187f9122e237413380af086a0c9468680b317520352078c237049503be0a58f9703ed036e317812b02ba498c00a40d991460f7c26090d700fe0fac39580148197228c04040c98d66435a044c0250e0602fc6a990dd204e263423f8a748103) (ReplayFast.packedGroup 6 0x2c240128b030156001454f818b0c1a26c401f80f70a9e001c8b7883f15120ee4001824920e61d0c3a28279058602cc03680f0807f2c248998b05017e21ec36282f8800f03dc2a793a4800700040128b0315120ee4001840b10da0b7c4ed400390a602ac124907304723c0413c88fd11b637cc852869310d6164c0018223175a02ec06a85f909661c2c7b9806f0f01000e01f870a800300940018001018a001c57d800d8d1a00440a9400b86761ce4101821707f6244c10c8494800f0004008879b018a000c0128ba5017e365423f8afc8003000c0128001000e2bec5878ab5010a10140028c5316622a84344868d099202fc0178a8a800f000400180250f362e940038b01157600146f98ead18a6492455386890d1a153c010842507aa0f640058465002a0bc40e4937b0a05002e0028aa7080a11a415f8a9107de107405a40078f361ce415e811f11a6002c2ef9095000e00343628da50e222ab4228805e800f001c005cdf3081a2ac443780f5043e1552003c79b0e72047c2ef8007156210bc17240078f361ce408f88d300c6250410b8913040623742ef876f03ee001465282bd0d8a369443f8db5156e2a4c53e841d035a0abc8b58007011203f4532854f026e0fa47fd828f0a01001e0028a9314fa214c07282670a9e129c2fe862a8003000c012818b00161e6c39c8ba5023e00140258b01154e37cc75681f700d62bac0008e330eba21b410c82828003085c4b981f704061e6c39c87d500f217bc2a884fd0a9e03dc00093a5000e2a4203cc85316fe0444133406b8f363ab46f98005154e1ce408f8ba500f2021c0488a7901822a44222806b18922c4c11a881d23cd03066f682430695024639c821f133d021e39c879b10a6047c6f98ead00c6250410b8973124e244c101892f03ee00140438e33162638bc3ae8d95095a133410c832b058d021e39c879b10a6183446e8aa70faa0abc0448a7900d62a44043841d02160dac6a085b1048203044158dd3054d021e3cd846d010e11041b5824107f603e2043c7d516f61ce4043882b1ca61e046dc84b309fe0fec13e8421016637941ea84130a1901ae2228951021e01aa03cc33b152211143cd8ba50e72080c10b820104ce25cc25380b114f214ac10f899f094e01e413c84f91ad208d41c18e53021901e63ea80871056394c1a5810d17e9012e3cd80050e72047c0128ba50006062c46982bd248e01e46f985df0406085c031823303ee1b1484a8deb11ba241c5bd8913128221fc6da82af036206b4025860d0122022404f80fd1e0203b412280bf1ad2455c259852309fd03f62fa868d0ace19c2076c87f083a03e2044c8511a1a02245a7409180061e6c0128ba50e72047c00288d3057a491c03c8df30bbe1b1484a8deb10fe06c40258203120e11b4429826701ca024413582071ad213c41c44091831621fc20e8ba5012203b407cc54f11d603de20b880b068503b605f902703b1039634687ea8123080c1338d5b1c563acc86484bb1491012e6da887f08da212c388868d00be35cc5738a831532153c02540798f36491c46980050e72047c23f8a9d15fa003403c851910a6177c10b81f703421dbc4898a87055e15cc222808914de01ae1d88137012201ac00a4089843e1c8c7a18481095a09f203cc79b000a2a7439c811f06762a1c03c840d060221bc2a7868908d2140203cc33b150e001454e8445248e234c3cd846d0406085c1338919094e0c94729810d12a20e0c2258a6e801b1ce43cd8ae1001a0ac4428851880db0f543598398805f14042a7846880170094587818b004a000c0428afb0112002c0c9863121ba00145508851005e06ac02d90351515016e1d884451b3e141c048402f804a000c042860d1fd626d457d8ead1be608cc044800b0f32437419b81631e0200143d481f7127a242c100896f120a11b412382ab005e0c8c02d402f909a1fec3f484b7005d016e55089b504022484471885100f2124c5e08b0b083a10fc2a7836f018203e45ee811d07d20fc4496400b936a3ab47f58df3040624bc0fb88e9040225bc48b890504660014550860d08da002c539805b00da03dc54583b1088a41a40488a5912a2129c07285f901762e0c09483f1039a412a036cfeb136a3ab46f98233000a08044b781f711d2016c780893d12162134155806d06461fec6398d2d005e05ac09a406d9fd626d47568df304660014100896f03ee23a402d8f01120a245c101892f0016091c49088e310a2213403c8493178210fc1b780c101f217e42578ed117ba1d6c08e886906ad016e35c8daf199e17dc34681ab105216ec32b81a48017213410f806d00163e9c81389db1daa0c8c02d88691da102260128003010a022457d40d186c60ef40ac83fd00a20aa412684d88113022486e89b5000a3ab46f98feb1542080c07688531aa61d344358d950d120812044c9b508da00147568df31fd62a8410081f7040625bc0448a7301a203b44298d530e76110c2a7832301e21acc361839917820e3c07b93a5151503c68b580b307aa1fdc1cc82bf08c903b64da833b04ce2a2c25383b1088a0242068c6b9199e1a34191841e81133ab47f58df3040624bc100896f122e24140fb821f00da002c76a8bad06460cec429844301a20b4a042c9b515f648245728d471d5a3fac0d5820303ee24bc042884d10a217c427e82190002)) (q (ReplayFast.packedGroup 6 0x1342015c5ef0e7200aa024c001001a062c1ef803f09a9004e009801f80022ee4006870301be11fc13f4013800203fc02c818b001a18bc00088a3002640f4296812f009202a40da801e8093037c81e852d09be0c7c02481a710d61f545dc868f0d22002a02cc18b001a18bc00087f91146004c02c80a9036a0014296801fa062007c106929d0b6610cc02f913b09221cc202cc18b001a000406f80131006201402c82e10092069c1e7831f0faa037c5dc83010017092419d87390015016606f831f0e72200c40287d517721a44002852d0092069c19d82490017002c4294013914618bc1ef83e5059a1cc42128b950c4d00360008f5700260034062402181ee153c2fe8ffb07d201dc0ce80a300420f541ec848c8027004c000828501fe3d5c06f8bb900b20d1c01d831f02e60d1c0c6828501fe3d5c5e58eaf05f614b459887f902fe117a02cc013031a00041738f5700b200141a2852d04fe0a147768d8920621fbc061904709090166000828501be0c7c26a805900d7117c5984059850a03fc5dc803b0d661ae42a78f5f084900ee6d280ab110209e4013cfeb1d5a37cc10040138002062c009802700b203fc1a3887b03163d5c0b980630a5a0134022827f0f32037c5dc817d034235bc0d3881100760a2c3d5846b030101660b980ff1eae037c18f8061000a14b41a380ff1eae2ee4022887f083a37cc01240278002004c0b9834701fe3d5c06f818b004e018c29680df1d5a062c0b9804d008a09fc3fe8bb91be607dc02c81a710224efc145404d8ff2117c026868d0bde0bf2031c0ff1c4236dc40881a6804f0c7c26a8027008a0186977827e808b21ac6ca8689007d009e401880508be2ee46f981f7004e069c12480ab1ade09b2013cdf3088a00963fd83cf08da009c07c40138002037c00980250a3e0a2a012c0010316037c0098025063e3d5c07f80050a5a011413f8811034e2ee47f58ead1be6016e0fb80599bd605f443d887d0d8612a2022c7990f1a0b34623851f1882042c00f828b066e30fc0f282712345009607f8f570f3a1e7c0c0828b0c62009422f827f059206045dc8feb1d5a37cc10080ab1b6a4354362805b04f210ec0d34025804a0b246ca82cc804b1e74002852d059a1ae43468bb9100620146f98003004900be4a883b727a5009e35c80ab035600ba012c0ab03560092009c0011eae037c0c58013063e009c22f827f00b2000406f8d091b2a1a246968213043e0a2c3dd8eed008a09541288465060639e4070405980020b22013c0010316037c009831f1eae01641668d951eae1a3477687f9004e02bc818820d18d6017e8da83190f2e36048db91a302161f8202cc00109a9009e19b87bb04f5004e07f8f570eee009c22f827f0026365439c8d090d1236d4359854d0605009e7ab84d5059a009c6ca402f8d7221fc40188050d1a018c001894104f237ac0d680fd0fd5009e3fc8f570d1a03fc3bb886f07e20e340d3844520d246d46d683e71b2e0afc8258263070646e408680750029009643f805f036e09e2001c80510e100060008003002202fc3b28001000600440128d53067a009c0628fe715c5009e01e80038002009c29a87d5000200bc57180271566000c3818b09004a2c0c4d8805798a62cc42cc800505ca3bcc47c862104f209b449f894b129a23c440380611f460b7c34b81df090214ca017c001004e14d40008005153e009c5598c5316122cc42cc87f90d121f540c580030c5e49444d884830ab200dc16f8a8906ba036c067928d0c15009e0008005005e009c57185ef16121b240018025160626c443d8823104a2f0c5af8ac513e629c402b8a89077235bc1cb885280af2b8c236835f0455009e01780011612009401391331aa62c1405f887b10d619943f14027800600940008b030316015c86e802716b5015e0178003114600045848025160626c40c5800506022a7c7ee8081158a015c367804915120ee4124877304f209cc47e80590bee214c1b490a50d1e25fc43580b7017a0d643be9149073501660bd82f510f20daa024c12f015e012202bc8a301022b140978b0322d621fc20e80491512012c18e832f066e0cd42d98a712276089411f82d714ad012e45181548093228c040812f0c5e04ac1dd8c7b026e025a017c00300020094581818b005e012486e89f316b501261ef88a31612001454f803f22664894064887a807f153c07c8317004100be1ef88a30c5e015c1f287310e5a089486b81f10bc6301428d90f30c15000e0008af900062acc6098001000649445598af9161200944d8802f240604b4629886d033600fc349811509921fe42ac82df153e2a247d1835d015e10d42a78059019e020a017cab315f22c2429a800518a62a7c34484c9005e2a22001c00115f22c240128b031362062c001920315c632ac90d8819000a2a7c43f841d01f217bc03e400380022be4584802500061e6486e833702c60004584802516062be40c580030f3243745ad804b0156001454f8a570f4618344d8803f0092001c426884f0ef22a2483c80e706dd012e318833701a101260008af9004a2c0c0c58005153e03dc2a7800722de2a241dc885303c237cc055824920e609e411c90a511b623f47808693044621ac5d680bb01aa3dcc08e804907d1000e0008b09004a2c0c4d88df3000636540eb86ff0ab2164c10e40038002) (ReplayFast.packedGroup 6 0x8c402c407f987a45841f5808f04a2038203ac06f00da1ec403a83f502da01fc043c119073101fe0f4816d07ea1ec42f5864f03661cbc40984e11ff6116403f884480eb1ec403a8081002a020c1f184e11026021619488430e4e2112041c7b1002a01b403e822f0f62204c2a480a0810301bc03687b10bc60fac03e83e309c2204c14982eb00ff0bb4171407d82320c0a03ac5eb0c9e0ed402cca0b00b101be03784490a6101be45187b100de07c403a406f91461ec403780759026210442185e9169501be45183e308220fb425e406d8f620f946238c4100b205b4260847d07c620240f340598f62170404a402b80160b140058add0016000c015805900da2b5c38189a115562b3c56c84051662314c7bc8ef30c4223e42cc808b05aa24640c3818306ae176419f83410f460dc2036c00b15ae000c02c802b018e002c000860d0e062aac4d59231080a01b455e87a110f617ec3108327095501b61f2863710fa10ac5408f5b0256118c29d854703f2141c270810d04524dc202cc02b018e000c000880904ca40c400a8059156a314c34484c080b3000c00080c70056016400587d50e961c0c4d08aab00ae2b3a035c5eb03510166404854f07ca10941f181e68057002c56b800b018e0f3c2368001000600ac02c805f94d2193456c402b90120994085802a80b31f1c02c83e31026133a02dc7a30f42299a02cc3371146160c40981f107da1472024c80918f5011e34682e08007000c01fc00b0589000e023800b15ba00fc00580490006063400087b123fa1fe40cf8ad9134204b4555404980162b74005803f0a82031a001c003008f002c5694013988a03ca001c46d007e1ddc005800300262b72001c001007e000c024804f00161ec40238add00022b6456789a119561afc5e5817d1d0e06c46e54047988e310408580950132101c023404f8f62049c40482f30fde277c0fa877516461272024c0031b6e027a009c68d0d72082c43d81ab166e3b445c382ff06cd000e01f800b15ba000419b87b102c6000c14a8012808f311c085801502da0e6421283cb2469004e5c582f70025000e19b87b11012211400182f309121dd429c8c708027001453d80131545000e3d88002807f002c162800b15ba00fc00580010e960124569403f80162b740238db7001611b400089a115a62b5c54b8a690f4637cc32680ab15b200fc540936d04921dbc3588c8b04da07dc09d88f10d260a044358f730242077201fc46d06be003401f404780160b140058add00162b4c000800b008e1d2c024c9a115ae2aac27791fd1be602ac202812d0c423694349826d0ab2236488482df03b603a2023c00b00830a54063403f90121114015c54f26f61fc43f781e7086a0afc1ec84110171005e22290690545004e6f98f79002e016a006c6b90d1a0962005c8590001000e404825e80030004001800d000a05dc29640038016000c3cc800101fe003406f818b00260a14002852d0056204414587ab030201ac2f586430ca61e3c781929d08aa0974507913b1bca013c304804080572ee402c80fe8027003400080df0316228c0248811034e0014296802b01b200fc02380128093228c14580290f560602005c00101fe2ee4005804900b30a1417d82da80930004001831f001a037c3ce81810f3e008e4f9828a801700340c580010006037c18f879d03021e7c14589f305ce02b4173828501fe0a2c32180050a5a0c7c5dc805f00de05cc364908500a201d459840038016000414280ff1772012400187770002037c07f800b050a0014296800d0316008c0b98b3108be1fec0ea806e804718bc05480a7025604c4011801521a60a72001c00100160a1407f8bb90092000407f800b1772037c14282e7000a01b402c8173063e14b4006818b00de1b24598886f0d22000a03ac5eb00de1fe403a809b08b212fc13b860b09a6136c21490e502d2033203ac7cf0bd61fe48c5801500ea05d4001c00305dd01e60c5807908b2040c0f49159041a17f203cc137002a1fbc03a8f51038101d694e831280a317ac3e7805106920f4472b8ee680df0f7c037406d80020b9c036406f8982153c0b0843c80b300040058285000a14b4006818b0c5e01640958b310ff2032c22f406d88be21b202fc62f025604dc2d99267002a18942e58b6680b30a1407f8bb90093135c0d3404782e617bc3648cbd027d010e22281f302120ecc1e1403f831602a4085862f10220364021803f0c4e44ec50f8ffa80871eec19b8b2b0b6500fe5c687310e5a07c40f585e9002a45bc66e40398086111401785110161007e04e843280270004006818b07be0cdc3dd80050a5a130463d85a71092205c2f182e9021640fc00a400b803e000400980ff0faa000400580490eee07540b9402b91460cdc3dd85691092163c6f2400b801a00040c5802b000a14b401c800b0d1e21aa005c00101be0c7c015800b19c20a2a005c00102e6062c00680df0faa228c18f802b000a14b401c86c909be2ee419b80591bca05d40f88411001612941d881a680730f7c01f402b8002037c18f873902e600340c587f9100a200c02486c90bde00ac02c88530516087c5dc833b034e1114023803904ce0c041014047914644ec19a840f008d016600081730bde01640064039894e00e486481808073228c86b85eb00fe00e471b81f100a60eac93c40598542))) (q (q (ReplayFast.packedGroup 6 0x173c232800905760c6c1454009820e41a400c852c8007000c000802d0016141419b802b0f8e0e9452f816314a9000e0008385003a00ac0058505005a0cdc01b87c710b2000c02a814f18c611943128627021e4992001c001003a00b42828385066e00dc01a8003021e0434004841b076e005201bc24f0531000e00184650c5900d6283850b175e02c2005c001003a00b483481070006002c01583850a0a00d45698001005a11b400e835f000a00345534035814a0cdc3e3810708ca18b47498baf0a22171c422881302ca04e2015c0010316002c282802d003a0e141d28a5714be29643cd81ff088a00bc8b480b1046a328c52d801f8aee390420880168027043c21b400b800200b400e8385035d000e016801d146e1412000c001000605dc063400380060004062800b1556304c56940038006155c00040038026000400880c505b2000a009c03d000100262838b40800700145c58a9d15462a6435a823c8003002c56e800b058a000c000800b006d000e0058add08da031c1e78001001600d400f87770056126456783a70d922f140ea8c0f178606ac85e8dd9001215ac00982788003000400f800b006a00ac56e8777155610145678b310602305436482b303a9000600580350002007c3d8802b0006228c408803f009207ac227804f02b6031c02983cb086224442f485a90e6a096c0e38d7480a707ac4518fd5062a070c9d2404f8002000c00f80350016228c01f8049089e204402987b10bd608c4063804f03de05ba024c7b1232a3c0c743815b002a144c2e791910e5a1cd44208197102500fe40888a303e60ecc4e7803f0136068a01fc7b1002a1e3c74385e304ba144c42093ad1026035c0a140358002000c00f803510b2012401f805900ae0a7437187b1188201bc59780990f1e0fcc02d87f91b22050202dc7b107e60fdc3ba84e31a72050202cc0010006007c015803510b2012401f87b10dc62cbc02a805705ee083c113809900b220244098e0302be310487f80cd0332017202cc7b1188e3104693816921fe0334071819900e610a427187750fde034a02bc0010006007c01a8859009200fc3d886e3165e2a5c62080690ed6015c14e82350c0a2a04087825d06fa4a1c071807300e2138c116877480af1e3c5f482350cf2356c1b58a80809300043d88c47002a13cc3c68769195e3ddc62090d30a92420c70981fb0092015c02c881301260fba02cc7b1108a094c12d405780ae1fe481e809e80af356c00087b1108a094c3ba8213058a4c7432c40498f62310431d81010292189c06b8813014100d6001802b003e000401a86e303d6026442c88a30f62311c063810b092e0164620804f084e01240e2852907e210448b785e90b4621bc40985ae8093043c6ba84b8807f02643d88c47037100d645187b1188e0054279878d0ed232bc7bb8c410f1e180c19790d3062217a47098813032a36340e2863b0202051200fc03f006a007c01580030002216456e885915ae216455588590e061d2c56789a120ae206402b403580023d740058ad7001600d4024801f018e00ac001870300b600dc036837f00dd016e04c809b00021f1c01b8aab021e1164598837d07061fe412782870c2630143ba40358002216456b800300022164024801f018e00ac555805f00b60a7401a806f821e0e0202dc6e300b5017e31b88590f8a17ac03a405b820a2f62024c049000201f403d805f003e00ac001800100b61c0c03783011fba21649368a6900da2aac55e84ef080a18842a581fd0d1e453413c84f1083101ee000807b00fb216456b407b80be007c063802b00061c0c000874b00f6002c7ee926d149e2aac55e84ef039e101459886210f421a3c13680ef1256250c88482df0bba0d740928df680f7000422b8859006d017e0018637000221643e285eb003e031c015805f15ae01ec14e80530ab6142c283801500fa000442c8035806a2aaa03ec6f30de901ee2f587c510b218dc555807593420c046298b310c42052c344868f0ff207dc7d1918b039a16cc397405f8002216456b8001000600ac00f805f00df046c42c870300db2aac4d08a69080a21bc34786210a9603ac077405f90b211d401bcaab134200dc540401f803e01267ae8000803f00ac036801f0016121a00fc06d018e00ac001801f08921b8c02480590002125c0f588a308da0f3c3a5830124da2b5c02f87d5101201d40378cba80eb2af45348a4f0f4221bc435840b00f61562037c44903d6228c2f4916f041a127c9d281c480b31b8c0f588a30c7604148ed8731039617a40c8843080931b8c0f588a30c5e05c43988c950ee1007e03680c70006002c0378ad700020a544518059009201d440487ef0f32083400f856d274a0c7455e8a6915024db41ca8a4e80eb228c00a810b065e1614409804a80df228c31d81f304220cbc7c5812307e242147ea406d8006000442c80c700da2b5c0018001092e0f3c42c88a308da017c40484dc80db216456b87c50092216402cc46d079e0a5402f402b800200ac3d88003018e01b403a805907ea05b4043816d07ea026c000806f0bd613041f083e309c2204c1cc807d00a61154118857e80fb1ec42c8405980ea1ec402c807d07c613844098081010a005203ec059010601b43d883eb00f9016603787b10bd60164270829306520ccc6d48a0b0b8101662f5807f00a6) (ReplayFast.packedGroup 5 0xc00e881100ce0e8409f8f5706be0e140c580df1e6e087c031852d20d2068c8b4918702e609749d6804d0a2601143c6827f0f3234b2002c0030002007440885048007000400e80030022006c002808d09a90016000801d117e000e000801d070a001c004800b027e0e841ce828b050a0cdc451800302a21f1c42188a3032a0d6c5d74003800e0024000800b027e0e7414283a10516000c0b980ff01be003c0c0823b00020e14451801d066e00142968445001a202c025400f800204fc1ce82850742008a005c00908e60024000800f05760a2c001817301fe001c00e818b01be002c0c0823b0012000c000801d000e003c15d828b0316002c32382e7050a001429690851b1201e2007c00f001211ca007c00711460024000801d0316010c26a400b8c8e01ac3e783d10d4a0142004c00700020e94282808d001229640008505011a00244518337003a0e14005815103fe0036222800e801700041d28505011a002400e8a570e721e6c1d289890a0a0cdc38181ff08fe219c2228a5b0ff2012a004c8a3066e000400e8b21078207cc5d7835b0bc61f1c0c586470e6e019491d40078006002407f8f5702e6001c09f847300020c7c00e818b073a0a14002852d00160182003c007001211ca003c11b000600241a381731eae0c7c07f8bb9000200740c580df001a060427b845d0026001c15d828b0062001429681370002007443f916b083a0082003cf57000200741af846d075e09ac6db852d0066001a009c0271235003606f834702e63d5c07f8bb9001a00ec142400d81be1ce40c58f5701fe000400e829f00ce36dc3cf852d00162ff4433400b88da0d7c00385ef01c900260008505005a002442c80408013000428283a5000600b400e818b00120a7c5288a5514be29644c48a570d7e1ce43cd887f10ce10740ff8d47004a02fa004c19300122c245878b01159a2bac39c80050066219c55380071c6500260c983a50012489405f8d5310cd00263ea800500122a845728ac70af2001a004c46d06be0024003800d073e2b0a004ca9926622a5422883908007000400e800300160de42398001070a00742b8813f07420024145400b80020e14001808d003a15c400588590a1d002e0008003011a00741c285710a0a00260c5803903fd000e004800308e500260018f5701fe000400e83850316037c004813f07420e7414582850016005c0098181008e00bc8b48291003e09fa009c7cf006a18c40df8b710c4a1784009401781620014297400b800204fc1ce828507420a2c00e80050a5a1114017801701620f5c20d916f082e0c0a004c3851d4a338c2e780091ff210da004cea519c6)) (q (ReplayFast.packedGroup 2 0x7400180071022228c1c2803f03e6062c4e780290c8e0424709814d07ba037400a80770bc60cd47e7873700ca0ad2003c0030002001c0168452800f000400e88bf000a0004001801d1022019c1d0813f000e1ec4004852d0346461c0f783932759002600280010006007440880fb01fd001e00280ff0002) (ReplayFast.packedGroup 0 0x40018007000a114a003c003000200744088067000e0e8c23040078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h44 h58 h59 h61 h62 h64 h119 h120 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u62 Z2762 62),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3973,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1492 26),(R u122 Z2159 122)⟩,⟨⟨(R u7 Z293 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z976 u148 148),(R Z4066 u42 42),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1619,(R Z2324 u105 105)⟩,⟨⟨Z504,Z3495,Z504,Z504⟩,⟨(R u7 Z1120 7),Z4146,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2434⟩,⟨⟨(R u6 Z647 6),Z3898,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R Z1902 u69 69),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z863 26),(R Z3993 u42 42),(R u26 Z863 26),(R u26 Z863 26)⟩,Z1536,Z2205⟩,⟨⟨Z315,Z3309,Z315,Z315⟩,⟨Z1002,Z4084,Z1002,Z1002⟩,Z1637,Z2362⟩,⟨⟨Z532,Z3608,Z532,Z532⟩,Z1174,Z1799,Z2472⟩,⟨⟨Z686,(R Z3917 u42 42),Z686,Z686⟩,(R u26 Z1389 26),(R u70 Z1941 70),Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 (R Z2906 u119 119) 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z4013,Z913,Z913⟩,Z1558,Z2259⟩,⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,Z4104,Z1048,Z1048⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z570,Z3670,Z570,Z570⟩,(R u57 (R u26 Z1226 26) 57),Z1833,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,(R u7 Z1978 7),Z2683⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 Z3092 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z4033,Z945,Z945⟩,Z1578,Z2276⟩,⟨⟨(R Z472 u90 90),Z3422,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u6 Z1077 6),Z4124,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2414⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,Z1328,Z1863,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z763,Z3955,Z763,Z763⟩,Z1457,(R u120 Z2043 120),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2780 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z3979,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u62 Z1497 62),(R u122 Z2163 122)⟩,⟨⟨(R u7 Z297 7),(R (R Z3260 u123 123) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z4070,Z981,Z981⟩,Z1623,Z2329⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2450⟩,⟨⟨(R u6 Z653 6),Z3903,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1377 26),(R u6 Z1912 6),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2829 u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3997,Z878,Z878⟩,Z1540,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3318,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z4090,Z1022,Z1022⟩,(R u1 Z1644 1),Z2377⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3613,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u120 Z1193 120),Z1806,Z2476⟩,⟨⟨(R u7 Z695 7),Z3921,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1393,(R u70 Z1949 70),Z2662⟩⟩,⟨⟨⟨Z161,(R u120 (R Z2910 u119 119) 120),Z161,Z161⟩,⟨Z923,Z4018,Z923,Z923⟩,Z1563,Z2263⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z4108,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1699,Z2394⟩,⟨⟨Z577,Z3696,Z577,Z577⟩,(R u57 Z1234 57),Z1839,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z732 71),Z3941,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1424 u90 90),(R u71 Z1993 71),Z2689⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u62 Z3178 62),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,(R Z4037 u42 42),Z950,Z950⟩,Z1585,Z2283⟩,⟨⟨Z478,Z3441,Z478,Z478⟩,⟨(R u70 Z1093 70),Z4129,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,Z2419⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,Z1339,(R Z1876 u5 5),(R u122 Z2582 122)⟩,⟨⟨Z772,Z3959,Z772,Z772⟩,(R (R Z1477 u89 89) u125 125),(R u120 Z2051 120),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3985,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,Z2185⟩,⟨⟨(R u71 Z303 71),(R u120 Z3295 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z4076,Z986,Z986⟩,Z1627,(R u62 Z2339 62)⟩,⟨⟨Z521,Z3522,Z521,Z521⟩,⟨(R u71 Z1142 71),Z4159,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3909,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1381,(R u6 Z1920 6),(R (R Z2643 u113 113) u119 119)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2898 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z896 u90 90),Z4001,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1545,Z2251⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3323,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z4094,Z1032,Z1032⟩,(R u1 Z1653 1),(R Z2381 u126 126)⟩,⟨⟨Z555,Z3637,Z555,Z555⟩,Z1200,(R (R Z1821 u44 44) u164 164),Z2484⟩,⟨⟨(R u7 Z703 7),Z3925,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,Z1958,(R u120 Z2674 120)⟩⟩,⟨⟨⟨Z187,(R u57 Z2928 57),Z187,Z187⟩,⟨Z928,Z4022,Z928,Z928⟩,Z1567,Z2268⟩,⟨⟨(R u26 Z424 26),Z3385,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1063 6),(R Z4114 u42 42),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1719 u42 42),Z2399⟩,⟨⟨Z590,Z3706,Z590,Z590⟩,(R u26 Z1280 26),Z1844,Z2547⟩,⟨⟨Z746,Z3945,Z746,Z746⟩,Z1430,(R Z2005 u119 119),Z2693⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z4041,Z954,Z954⟩,Z1590,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z486,Z3469,Z486,Z486⟩,⟨(R u70 Z1100 70),Z4134,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2424⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1347 u59 59) u155 155),Z1884,Z2586⟩,⟨⟨Z781,Z3963,Z781,Z781⟩,Z1481,(R u57 Z2078 57),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z854 26),Z3989,(R u26 Z854 26),(R u26 Z854 26)⟩,(R (R Z1532 u90 90) u126 126),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),(R u120 Z3299 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z4080,Z998,Z998⟩,Z1633,Z2356⟩,⟨⟨Z526,Z3550,Z526,Z526⟩,(R u71 Z1153 71),Z1794,Z2467⟩,⟨⟨(R u70 Z676 70),Z3913,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1385,(R u6 Z1925 6),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2902 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z4005,Z902,Z902⟩,Z1550,Z2255⟩,⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z4099,Z1039,Z1039⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨Z561,Z3645,Z561,Z561⟩,Z1210,Z1826,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z717 71),Z3929,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1410,(R u7 Z1973 7),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 (R u121 Z2980 121) 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z4026,Z935,Z935⟩,Z1572,Z2272⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,⟨(R u6 Z1071 6),(R Z4118 u42 42),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2410⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1849,Z2560⟩,⟨⟨Z755,Z3951,Z755,Z755⟩,(R (R Z1452 u61 61) u157 157),Z2022,Z2703⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3231,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z972 u148 148),Z4047,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2306⟩,⟨⟨Z496,Z3473,Z496,Z496⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,Z1758,Z2430⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,Z1892,Z2598⟩,⟨⟨Z789,Z3967,Z789,Z789⟩,(R u26 Z1487 26),(R Z2086 u42 42),Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u62 Z2770 62),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3974,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1493 26),(R u122 Z2160 122)⟩,⟨⟨(R u7 Z294 7),Z3247,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z977 u148 148),Z4067,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1620,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z506,Z3498,Z506,Z506⟩,⟨(R u7 Z1122 7),Z4147,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1772,Z2435⟩,⟨⟨(R u6 Z648 6),Z3900,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),(R Z1903 u69 69),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨Z35,Z2823,Z35,Z35⟩,⟨Z868,(R Z3994 u42 42),Z868,Z868⟩,Z1537,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z3310 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z4085,Z1003,Z1003⟩,Z1638,Z2366⟩,⟨⟨Z535,Z3609,Z535,Z535⟩,(R Z1186 u56 56),Z1800,Z2473⟩,⟨⟨(R u7 Z688 7),(R Z3918 u42 42),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1390 26),(R u70 Z1944 70),Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 (R Z2907 u119 119) 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4014,Z916,Z916⟩,Z1560,Z2260⟩,⟨⟨(R u1 Z386 1),Z3373,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4105,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2390⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,(R u57 Z1229 57),Z1834,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z727 71),Z3938,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,(R Z1979 u167 167),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 Z3093 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z4034,Z947,Z947⟩,Z1579,Z2277⟩,⟨⟨(R Z473 u90 90),Z3424,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u70 Z1086 70),Z4125,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1741,Z2415⟩,⟨⟨Z612,Z3757,Z612,Z612⟩,Z1333,Z1866,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z768,Z3956,Z768,Z768⟩,Z1462,(R u120 Z2045 120),(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2782 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3980,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u62 (R u26 Z1499 26) 62),(R Z2165 u105 105)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3261 u119 119) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z982,Z4071,Z982,Z982⟩,Z1624,Z2331⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,⟨(R u7 Z1129 7),Z4153,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z661 70),Z3904,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1378 26),(R u6 Z1914 6),Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2830 u56 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3998,Z884,Z884⟩,Z1541,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3319,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),(R Z4091 u42 42),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),(R Z2378 u126 126)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3632,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1194,Z1811,Z2479⟩,⟨⟨(R u7 Z697 7),Z3922,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1394,(R u70 Z1950 70),Z2663⟩⟩,⟨⟨⟨Z162,(R u120 Z2911 120),Z162,Z162⟩,⟨Z924,Z4019,Z924,Z924⟩,Z1564,Z2264⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4110,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1705,Z2395⟩,⟨⟨Z578,Z3697,Z578,Z578⟩,(R u57 Z1235 57),Z1841,Z2541⟩,⟨⟨Z735,Z3942,Z735,Z735⟩,(R Z1425 u90 90),(R u71 Z1997 71),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z4038,Z951,Z951⟩,Z1586,Z2289⟩,⟨⟨Z480,Z3443,Z480,Z480⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1745,Z2420⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,(R (R Z1344 u59 59) u155 155),Z1880,Z2583⟩,⟨⟨Z775,Z3960,Z775,Z775⟩,(R Z1478 u125 125),(R u120 Z2054 120),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2791 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3986,Z845,Z845⟩,(R Z1528 u90 90),Z2188⟩,⟨⟨(R u71 Z308 71),Z3296,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z4077,Z988,Z988⟩,Z1628,(R u62 Z2343 62)⟩,⟨⟨Z522,Z3524,Z522,Z522⟩,⟨(R u71 Z1144 71),Z4161,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3910,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1382,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2899 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z897 u90 90),Z4002,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1546,Z2252⟩,⟨⟨Z368,Z3325,Z368,Z368⟩,⟨Z1034,Z4095,Z1034,Z1034⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,(R u120 Z1202 120),(R (R Z1823 u44 44) u164 164),Z2485⟩,⟨⟨(R u7 Z704 7),Z3926,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,(R u7 Z1965 7),Z2676⟩⟩,⟨⟨⟨Z188,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z188,Z188⟩,⟨Z929,Z4023,Z929,Z929⟩,Z1569,Z2269⟩,⟨⟨(R u26 Z433 26),Z3386,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u6 Z1065 6),(R Z4115 u42 42),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1721,Z2401⟩,⟨⟨Z596,Z3742,Z596,Z596⟩,(R u26 Z1286 26),Z1846,Z2548⟩,⟨⟨Z749,Z3946,Z749,Z749⟩,Z1434,Z2011,Z2697⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z4042,Z957,Z957⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z490,Z3470,Z490,Z490⟩,⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2425⟩,⟨⟨(R Z628 u69 69),Z3824,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1348 u59 59) u155 155),Z1886,(R u122 Z2587 122)⟩,⟨⟨Z784,Z3964,Z784,Z784⟩,(R u26 Z1482 26),(R u57 Z2080 57),(R (R Z2750 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z856 26),Z3990,(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R Z1533 u90 90) u126 126),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),Z3300,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z4081,Z999,Z999⟩,Z1634,Z2357⟩,⟨⟨Z527,Z3582,Z527,Z527⟩,(R Z1158 u119 119),Z1795,Z2469⟩,⟨⟨(R u70 Z677 70),Z3914,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1386 26),(R u70 Z1935 70),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2903 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z4006,Z903,Z903⟩,Z1552,Z2256⟩,⟨⟨(R u1 Z377 1),Z3352,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4101,Z1041,Z1041⟩,(R Z1661 u161 161),Z2386⟩,⟨⟨Z563,Z3651,Z563,Z563⟩,(R u57 (R u26 Z1220 26) 57),Z1828,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z720 71),Z3930,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1411,(R u7 Z1974 7),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u122 (R Z2998 u90 90) 122) u126 126),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z4027,Z937,Z937⟩,Z1573,Z2273⟩,⟨⟨Z454,Z3413,Z454,Z454⟩,⟨(R u6 Z1073 6),(R Z4120 u42 42),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2411⟩,⟨⟨(R Z604 u5 5),Z3750,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1850,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z758,Z3952,Z758,Z758⟩,(R (R Z1453 u61 61) u157 157),(R Z2034 u56 56),Z2704⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z973 u148 148),Z4063,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1615,Z2311⟩,⟨⟨Z500,Z3488,Z500,Z500⟩,⟨(R u7 Z1113 7),Z4141,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2431⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1370 u89 89) u123 123),Z1895,Z2607⟩,⟨⟨Z790,Z3968,Z790,Z790⟩,(R u62 (R u26 Z1488 26) 62),(R u122 Z2155 122),(R u62 Z2758 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u62 Z2771 62),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3977,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u62 (R u26 Z1494 26) 62),Z2161⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z4068,Z978,Z978⟩,Z1621,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,⟨(R u7 Z1124 7),Z4148,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2437⟩,⟨⟨(R u6 Z650 6),Z3901,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R Z1904 u69 69),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3995,Z872,Z872⟩,Z1538,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3313 u126 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,Z1639,Z2368⟩,⟨⟨Z538,Z3610,Z538,Z538⟩,(R Z1187 u56 56),Z1803,Z2474⟩,⟨⟨(R u7 Z691 7),Z3919,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1391 26),(R u70 Z1946 70),Z2657⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 (R Z2908 u119 119) 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z4015,Z919,Z919⟩,Z1561,Z2261⟩,⟨⟨(R Z391 u137 137),Z3375,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1053 u69 69),Z4106,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2392⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,(R u57 Z1231 57),Z1837,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z729 71),Z3939,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1422 u90 90),(R u71 Z1988 71),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 Z3094 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z4035,Z948,Z948⟩,Z1581,Z2278⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R u70 Z1089 70),Z4126,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1742,Z2416⟩,⟨⟨Z613,Z3793,Z613,Z613⟩,Z1334,(R Z1874 u5 5),(R u122 Z2578 122)⟩,⟨⟨Z769,(R Z3957 u42 42),Z769,Z769⟩,Z1468,Z2048,(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2783 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3981,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u62 (R u26 Z1500 26) 62),Z2170⟩,⟨⟨(R u71 Z301 71),(R (R Z3262 u119 119) u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z983,Z4072,Z983,Z983⟩,Z1625,(R u62 Z2332 62)⟩,⟨⟨Z516,Z3519,Z516,Z516⟩,⟨(R u7 Z1130 7),Z4155,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3905,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1379 26),(R u6 Z1915 6),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2896 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z892 u90 90),Z3999,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1543,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3320,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z4092,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1649 1),(R Z2379 u126 126)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3633,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u120 Z1196 120),Z1812,Z2482⟩,⟨⟨(R u7 Z700 7),Z3923,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,(R u70 Z1951 70),Z2667⟩⟩,⟨⟨⟨Z163,(R u57 Z2926 57),Z163,Z163⟩,⟨Z925,Z4020,Z925,Z925⟩,Z1565,Z2266⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3382,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,Z4112,Z1057,Z1057⟩,(R Z1715 u42 42),Z2396⟩,⟨⟨Z579,Z3701,Z579,Z579⟩,(R u26 Z1274 26),Z1842,Z2542⟩,⟨⟨Z739,Z3943,Z739,Z739⟩,(R Z1427 u90 90),(R u71 Z1999 71),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z4039,Z952,Z952⟩,Z1587,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,⟨(R u70 Z1097 70),Z4132,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2421⟩,⟨⟨Z622,Z3818,Z622,Z622⟩,(R (R Z1345 u59 59) u155 155),Z1881,(R u122 Z2584 122)⟩,⟨⟨Z777,Z3961,Z777,Z777⟩,(R (R Z1479 u89 89) u125 125),Z2059,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2792 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z847 26),Z3987,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R Z1529 u90 90) u126 126),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),Z3297,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z4078,Z992,Z992⟩,Z1629,(R u62 Z2345 62)⟩,⟨⟨Z524,Z3545,Z524,Z524⟩,⟨(R u71 Z1148 71),Z4166,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,Z2465⟩,⟨⟨(R u70 Z673 70),Z3911,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1383,(R u6 Z1923 6),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨Z88,(R u120 Z2900 120),Z88,Z88⟩,⟨Z898,Z4003,Z898,Z898⟩,Z1547,Z2253⟩,⟨⟨(R u1 Z370 1),Z3327,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z4096,Z1035,Z1035⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨Z559,Z3642,Z559,Z559⟩,(R u120 Z1204 120),(R (R Z1824 u44 44) u164 164),Z2486⟩,⟨⟨(R u7 Z706 7),Z3927,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1408,(R u7 Z1967 7),Z2677⟩⟩,⟨⟨⟨Z189,(R u122 (R u121 Z2974 121) 122),Z189,Z189⟩,⟨Z931,Z4024,Z931,Z931⟩,Z1570,Z2270⟩,⟨⟨(R Z443 u42 42),Z3388,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1067 6),(R Z4116 u42 42),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,Z2404⟩,⟨⟨Z599,Z3743,Z599,Z599⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1847,Z2551⟩,⟨⟨Z751,Z3949,Z751,Z751⟩,(R (R Z1450 u61 61) u157 157),Z2013,Z2700⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z4043,Z958,Z958⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z493,Z3471,Z493,Z493⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2427⟩,⟨⟨Z633,Z3825,Z633,Z633⟩,Z1353,Z1889,(R Z2590 u113 113)⟩,⟨⟨Z786,Z3965,Z786,Z786⟩,(R u62 Z1485 62),(R u57 Z2081 57),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2819,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3991,Z858,Z858⟩,Z1534,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 Z313 71),(R u120 Z3307 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z4082,Z1000,Z1000⟩,Z1635,Z2359⟩,⟨⟨Z528,Z3585,Z528,Z528⟩,Z1163,Z1797,Z2470⟩,⟨⟨(R u70 Z679 70),Z3915,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1387 26),(R u70 Z1938 70),Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2904 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z4009,Z905,Z905⟩,Z1553,Z2257⟩,⟨⟨(R u1 Z379 1),Z3353,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,(R Z4102 u42 42),Z1043,Z1043⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z564,Z3661,Z564,Z564⟩,(R u57 (R u26 Z1223 26) 57),Z1830,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z721 71),Z3933,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R u7 Z1976 7),Z2681⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3052,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z4029,Z939,Z939⟩,Z1575,Z2274⟩,⟨⟨Z460,Z3415,Z460,Z460⟩,⟨(R u6 Z1074 6),(R Z4122 u42 42),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2412⟩,⟨⟨Z607,Z3754,Z607,Z607⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1851,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z760,Z3953,Z760,Z760⟩,(R (R Z1454 u61 61) u157 157),(R Z2035 u56 56),Z2706⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z974 u148 148),Z4064,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1617,Z2317⟩,⟨⟨Z501,Z3489,Z501,Z501⟩,⟨(R u7 Z1116 7),Z4142,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2432⟩,⟨⟨(R u6 Z642 6),Z3896,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1371 u89 89) u123 123),(R Z1900 u69 69),Z2610⟩,⟨⟨Z792,Z3969,Z792,Z792⟩,(R u62 Z1490 62),Z2156,Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2776 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3978,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u62 Z1496 62),(R u122 Z2162 122)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3259 u119 119) u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z979,Z4069,Z979,Z979⟩,Z1622,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z510,Z3501,Z510,Z510⟩,⟨(R u7 Z1126 7),Z4150,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,Z2439⟩,⟨⟨(R u6 Z651 6),Z3902,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1376 26),Z1905,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2828 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3996,Z875,Z875⟩,Z1539,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3317,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z4089,Z1019,Z1019⟩,Z1640,(R Z2376 u126 126)⟩,⟨⟨Z544,Z3611,Z544,Z544⟩,Z1190,Z1805,Z2475⟩,⟨⟨(R u7 Z694 7),Z3920,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,(R u70 Z1947 70),Z2661⟩⟩,⟨⟨⟨Z141,(R u120 (R Z2909 u119 119) 120),Z141,Z141⟩,⟨Z921,Z4017,Z921,Z921⟩,Z1562,Z2262⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z4107,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,Z2393⟩,⟨⟨Z576,Z3694,Z576,Z576⟩,(R u57 Z1232 57),Z1838,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z730 71),Z3940,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1423 u90 90),(R u71 Z1991 71),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3103 u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z4036,Z949,Z949⟩,Z1584,Z2280⟩,⟨⟨Z477,Z3427,Z477,Z477⟩,⟨(R u70 Z1091 70),Z4127,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1743,Z2418⟩,⟨⟨Z616,Z3811,Z616,Z616⟩,Z1336,(R Z1875 u5 5),(R u122 Z2581 122)⟩,⟨⟨Z771,(R Z3958 u42 42),Z771,Z771⟩,(R (R Z1476 u89 89) u125 125),(R u120 Z2049 120),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2785,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3982,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2181⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3263 u119 119) u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z984,Z4074,Z984,Z984⟩,Z1626,(R u62 Z2337 62)⟩,⟨⟨Z519,Z3521,Z519,Z519⟩,⟨(R u71 Z1139 71),Z4157,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3906,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1380,(R u6 Z1918 6),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2897 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z895 u90 90),Z4000,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1544,Z2250⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3321,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1028 u5 5),Z4093,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1650 1),(R Z2380 u126 126)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3635,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u120 Z1198 120),(R (R Z1820 u44 44) u164 164),Z2483⟩,⟨⟨(R u7 Z701 7),Z3924,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1400,Z1952,(R Z2670 u56 56)⟩⟩,⟨⟨⟨Z164,(R u57 Z2927 57),Z164,Z164⟩,⟨Z926,(R Z4021 u42 42),Z926,Z926⟩,Z1566,Z2267⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u6 Z1060 6),(R Z4113 u42 42),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1718 u42 42),Z2398⟩,⟨⟨Z580,Z3703,Z580,Z580⟩,(R u26 Z1277 26),Z1843,Z2545⟩,⟨⟨Z745,Z3944,Z745,Z745⟩,Z1428,(R u71 Z2002 71),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,Z4040,Z953,Z953⟩,Z1589,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,⟨(R u70 Z1099 70),Z4133,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2422⟩,⟨⟨Z625,Z3820,Z625,Z625⟩,(R (R Z1346 u59 59) u155 155),Z1883,(R u122 Z2585 122)⟩,⟨⟨Z778,Z3962,Z778,Z778⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2076 57),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2804 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3988,Z849,Z849⟩,(R (R Z1530 u90 90) u126 126),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),(R u120 Z3298 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z994,(R Z4079 u42 42),Z994,Z994⟩,Z1631,(R Z2351 u42 42)⟩,⟨⟨Z525,Z3546,Z525,Z525⟩,(R u71 Z1150 71),Z1789,Z2466⟩,⟨⟨(R u70 Z674 70),Z3912,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1384,(R u6 Z1924 6),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2901 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z4004,Z900,Z900⟩,Z1549,Z2254⟩,⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4097,Z1037,Z1037⟩,(R u1 Z1658 1),Z2384⟩,⟨⟨Z560,Z3644,Z560,Z560⟩,(R u120 Z1207 120),(R (R Z1825 u44 44) u164 164),Z2487⟩,⟨⟨(R u71 Z714 71),Z3928,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,(R u7 Z1968 7),(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z190,(R u122 (R u121 Z2975 121) 122),Z190,Z190⟩,⟨Z933,Z4025,Z933,Z933⟩,Z1571,Z2271⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u6 Z1069 6),(R Z4117 u42 42),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2409⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1848,Z2554⟩,⟨⟨Z752,Z3950,Z752,Z752⟩,(R (R Z1451 u61 61) u157 157),Z2016,Z2701⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z963,Z4045,Z963,Z963⟩,(R (R Z1612 u64 64) u160 160),Z2304⟩,⟨⟨Z495,Z3472,Z495,Z495⟩,⟨Z1105,Z4139,Z1105,Z1105⟩,Z1754,Z2429⟩,⟨⟨(R u6 Z635 6),Z3854,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1356,Z1890,Z2594⟩,⟨⟨Z787,Z3966,Z787,Z787⟩,(R u26 Z1486 26),(R u57 Z2083 57),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z860 26),Z3992,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1535,Z2203⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z3308 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z4083,Z1001,Z1001⟩,Z1636,Z2360⟩,⟨⟨Z529,Z3606,Z529,Z529⟩,Z1168,Z1798,Z2471⟩,⟨⟨Z682,Z3916,Z682,Z682⟩,(R u26 Z1388 26),(R u70 Z1940 70),Z2651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2905 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z4010,Z907,Z907⟩,Z1555,Z2258⟩,⟨⟨(R u1 Z382 1),Z3355,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z4103,Z1045,Z1045⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨Z567,Z3663,Z567,Z567⟩,(R u57 (R u26 Z1225 26) 57),Z1832,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z723 71),Z3934,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,(R u7 Z1977 7),Z2682⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 Z3091 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z942,Z4031,Z942,Z942⟩,Z1576,Z2275⟩,⟨⟨(R Z468 u90 90),Z3417,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u6 Z1076 6),Z4123,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2413⟩,⟨⟨Z609,Z3755,Z609,Z609⟩,Z1322,Z1852,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z761,Z3954,Z761,Z761⟩,Z1456,Z2038,Z2707⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z975 u148 148),Z4065,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1618,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z503,Z3491,Z503,Z503⟩,⟨(R u7 Z1118 7),Z4144,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2433⟩,⟨⟨(R u6 Z644 6),Z3897,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),(R Z1901 u69 69),Z2613⟩,⟨⟨(R u1 Z795 1),Z3970,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 Z1491 62),(R u122 Z2157 122),(R u62 Z2761 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
