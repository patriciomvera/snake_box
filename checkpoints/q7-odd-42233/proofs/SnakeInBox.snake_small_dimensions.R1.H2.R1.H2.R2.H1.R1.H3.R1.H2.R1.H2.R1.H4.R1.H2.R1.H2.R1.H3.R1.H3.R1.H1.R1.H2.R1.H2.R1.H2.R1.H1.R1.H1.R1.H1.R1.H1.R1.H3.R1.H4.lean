import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12483436602) (lf 286739) (lf 286739)) (lf 11879702695) (lf 8389369947) (lf 3350935)) (node (node (lf 139273) (lf 136351925076026) (lf 139273) (lf 139273)) (lf 4094124085) (lf 61029808365639) (lf 3391797)) (node (lf 4093878299) (lf 56630151028807) (lf 132507057873069) (lf 3309923)) (node (lf 88253503491431971867082756) (lf 5302214727) (lf 141303419347177) (lf 327685))) (node (node (node (lf 188423) (lf 16644186232) (lf 188423) (lf 188423)) (lf 434227) (lf 8523604055) (lf 3293453)) (node (node (lf 29138736029715) (lf 16107044950) (lf 29138736029715) (lf 29138736029715)) (lf 1564735) (lf 136905372803303) (lf 3350935)) (node (lf 2214846487) (lf 44535120437257) (lf 9298240007367613317292) (lf 3342701)) (node (lf 126455515504774) (lf 5436465225) (lf 141303956185273) (lf 15704342533))) (node (node (node (lf 630801) (lf 138548666662936) (lf 630801) (lf 630801)) (lf 12349513876) (lf 6376005665) (lf 3424537)) (node (node (lf 5838659603) (lf 139653278580836) (lf 5838659603) (lf 5838659603)) (lf 140200551866543) (lf 13355938164705535279146) (lf 3375433)) (node (lf 14966579355) (lf 50033081294923) (lf 69826438291535) (lf 3539315)) (node (lf 129205167038635) (lf 120960776175764) (lf 140754468831452) (lf 1105960))) (node (node (node (lf 385041) (lf 12080300084) (lf 385041) (lf 385041)) (lf 1531963) (lf 7181459491) (lf 3309863)) (node (lf 7969822190145161576584) (lf 6644359235) (lf 59930565189709) (lf 3473751)) (node (lf 2885984291) (lf 6241755205) (lf 9372026984762365821102) (lf 3506557)) (node (lf 7315365933) (lf 5973286937) (lf 141304359002361) (lf 15704580202)))) (node (node (node (node (lf 1335431) (lf 1187926) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 8389369933) (lf 3514795)) (node (node (lf 1187977) (lf 13422510152) (lf 1187977) (lf 1187977)) (lf 33539064504365) (lf 1612349146651181094) (lf 3359031)) (node (lf 6241394717) (lf 56630687883331) (lf 139104127639757) (lf 3457381)) (node (lf 2751782947) (lf 7449731143) (lf 9445818464107209818288) (lf 12482723845))) (node (node (node (lf 1237127) (lf 17046839422) (lf 1237127) (lf 1237127)) (lf 483379) (lf 52232909938767) (lf 3244303)) (node (node (lf 10182836931263069331460) (lf 15301640282) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 8523341883) (lf 132506789388489) (lf 3473729)) (node (lf 4228112411) (lf 12101460473106039095304) (lf 62129856929871) (lf 3375473)) (node (lf 1333091880732508196) (lf 62127843418185) (lf 140754200363192) (lf 16643981317))) (node (node (node (lf 9887797121271134814212) (lf 13422362664) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228276247) (lf 1585318752055656480) (lf 3162395)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 4228358193) (lf 131407546245291) (lf 3539273)) (node (lf 1318945) (lf 58829979607107) (lf 132507192090855) (lf 3424633)) (node (lf 837765199746654370) (lf 1540282755513507862) (lf 140754468831452) (lf 12483354682))) (node (node (node (lf 9961593105864873607174) (lf 128654940913716) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638576115739) (lf 59930162274341) (lf 3457321)) (node (lf 50031738724379) (lf 55530236715075) (lf 68727060930661) (lf 3391835)) (node (lf 3422871587) (lf 13758980293) (lf 62129856946257) (lf 3408255)) (node (lf 3288719403) (lf 14564270233) (lf 141304291885304) (lf 16644104312)))) (node (node (node (node (lf 172037) (lf 15302008932) (lf 172037) (lf 172037)) (lf 62125695688745) (lf 16980353181) (lf 3211529)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 4094074925) (lf 130857454854310) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 98531217821735768159698950) (lf 132507057823917) (lf 3424615)) (node (lf 6912548903) (lf 14966989007) (lf 24831082546) (lf 704517))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 3959840787) (lf 69825364451359) (lf 3391763)) (node (node (lf 1237015) (lf 16643981402) (lf 1237015) (lf 1237015)) (lf 8523341871) (lf 1117024664621465800) (lf 3178821)) (node (lf 6375858207) (lf 128107668906183) (lf 62129856897071) (lf 3482023)) (node (lf 1400875) (lf 941365585509941392) (lf 68726792364093) (lf 17046683653))) (node (node (node (lf 1286277) (lf 15435874344) (lf 1286277) (lf 1286277)) (lf 170428463464486) (lf 6913040483) (lf 3391773)) (node (node (lf 10330573015638421454868) (lf 138554169589866) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 175926021685296) (lf 129758144315562) (lf 3342667)) (node (lf 270367) (lf 13826097355) (lf 140203907735759) (lf 3539321)) (node (lf 3288703019) (lf 1777753) (lf 210015244632126) (lf 1106006))) (node (node (node (lf 1302663) (lf 139650057355316) (lf 1302663) (lf 1302663)) (lf 11584834534455803985946) (lf 1603340847750348836) (lf 3195179)) (node (lf 10404368998033204142098) (lf 11953940561512599404548) (lf 68727060930605) (lf 3318163)) (node (lf 11409866915) (lf 15906513101) (lf 1657386792662171696) (lf 3539327)) (node (lf 3154468903) (lf 52232909840411) (lf 3162371) (lf 17046757502)))) (node (node (node (node (lf 1220741) (lf 15704662122) (lf 1220741) (lf 1220741)) (lf 7583703085) (lf 6376087631) (lf 3178765)) (node (node (lf 3422740499) (lf 737366) (lf 3422740499) (lf 3422740499)) (lf 8389107741) (lf 130857387475110) (lf 3440955)) (node (lf 10805813397) (lf 1646665) (lf 139104127590573) (lf 3359083)) (node (lf 88859811084653856798556166) (lf 14966972615) (lf 25233924184) (lf 15301640197))) (node (node (node (lf 684626317392527492) (lf 126454038577176) (lf 684626317392527492) (lf 684626317392527492)) (lf 1387141674136125460) (lf 6376104025) (lf 3277077)) (node (node (lf 47830836387863) (lf 128658162139236) (lf 47830836387863) (lf 47830836387863)) (lf 8523341883) (lf 59930565173323) (lf 3162439)) (node (lf 12819112095) (lf 8560262138234951729288) (lf 61030076833871) (lf 3391859)) (node (lf 10994520702001000833058) (lf 1810581) (lf 1711436585126035516) (lf 1187975))) (node (node (node (lf 1679517) (lf 16912449576) (lf 1679517) (lf 1679517)) (lf 136901614280857) (lf 7181492323) (lf 3227941)) (node (node (lf 101715094446217) (lf 139654083887216) (lf 101715094446217) (lf 101715094446217)) (lf 175925887369248) (lf 68727060930667) (lf 3342673)) (node (lf 270361) (lf 7315497035) (lf 140203773485231) (lf 3391869)) (node (lf 4094042157) (lf 66526426882121) (lf 140754603065566) (lf 15301927012))) (node (node (node (lf 1695903) (lf 125356808634426) (lf 1695903) (lf 1695903)) (lf 12752216234) (lf 15571132612) (lf 3506479)) (node (lf 12483543195) (lf 1630279) (lf 110016824868412175078228012) (lf 3473761)) (node (lf 29140078370853) (lf 5436465227) (lf 1657386792527724592) (lf 1089553)) (node (lf 7449468967) (lf 1558296054712582170) (lf 3227907) (lf 1187880))))) (node (node (node (node (node (lf 548883) (lf 13422362641) (lf 548883) (lf 548883)) (lf 16040468655) (lf 6241869853) (lf 3416479)) (node (node (lf 270353) (lf 138550948364346) (lf 270353) (lf 270353)) (lf 4094124077) (lf 61029808365607) (lf 3424565)) (node (lf 6241361947) (lf 56630687899719) (lf 139104127639781) (lf 3375461)) (node (lf 88255274378863047984037892) (lf 6375989323) (lf 9445818464107210014928) (lf 1089576))) (node (node (node (lf 319495) (lf 16912449553) (lf 319495) (lf 319495)) (lf 3959857203) (lf 6376054815) (lf 3326221)) (node (node (lf 29139004497941) (lf 16643981398) (lf 29139004497941) (lf 29139004497941)) (lf 516155) (lf 132506789404873) (lf 3375425)) (node (lf 4228128799) (lf 48933166948361) (lf 1957999) (lf 3285391)) (node (lf 26940786663461) (lf 62127843434569) (lf 141303956054201) (lf 15704563818))) (node (node (node (lf 368645) (lf 139648178307096) (lf 368645) (lf 368645)) (lf 12349513876) (lf 6241853473) (lf 3473689)) (node (node (lf 5838725143) (lf 128658296356966) (lf 5838725143) (lf 5838725143)) (lf 140200551866527) (lf 13355929156955920744490) (lf 3424585)) (node (lf 12819095703) (lf 50032947060803) (lf 69826438291503) (lf 3252619)) (node (lf 102816082649251) (lf 52232641372183) (lf 17181941996) (lf 12080021511))) (node (node (node (lf 647185) (lf 12080332852) (lf 647185) (lf 647185)) (lf 34638710399027) (lf 106993846205060452603936802) (lf 3375401)) (node (lf 7969822190145161560200) (lf 6644392003) (lf 59930565189677) (lf 3490135)) (node (lf 3422855203) (lf 7315628109) (lf 9372026984762097385646) (lf 3539325)) (node (lf 11879686315) (lf 8120901657) (lf 141304359002353) (lf 16107044871)))) (node (node (node (node (lf 10872733828) (lf 737297) (lf 10872733828) (lf 10872733828)) (lf 16040452263) (lf 8389369885) (lf 3547567)) (node (node (lf 1319057) (lf 125357748158536) (lf 1319057) (lf 1319057)) (lf 33539064504349) (lf 1612345298024710182) (lf 3408183)) (node (lf 4093878293) (lf 56630687948871) (lf 139104127639725) (lf 3539301)) (node (lf 56627600613411) (lf 7449862223) (lf 9445818464106941382832) (lf 12483338298))) (node (node (node (lf 1368199) (lf 10200875032) (lf 1368199) (lf 1368199)) (lf 417827) (lf 69825364451415) (lf 3260687)) (node (node (lf 10537345173) (lf 15435874394) (lf 10537345173) (lf 10537345173)) (lf 516143) (lf 136904835899593) (lf 3506497)) (node (lf 6375596059) (lf 12101460473106039078920) (lf 62129856929839) (lf 3408241)) (node (lf 1333088032240467976) (lf 7583965261) (lf 140754200232120) (lf 16644087928))) (node (node (node (lf 1286289) (lf 704552) (lf 1286289) (lf 1286289)) (lf 3422871575) (lf 1585318752055590944) (lf 3195163)) (node (node (lf 18143619768341) (lf 139653412798566) (lf 18143619768341) (lf 18143619768341)) (lf 4228358177) (lf 130857723322570) (lf 3162443)) (node (lf 2214846493) (lf 12175256455500821782594) (lf 140203907735787) (lf 3449251)) (node (lf 1053937981860438178) (lf 1540279456911376406) (lf 2089087) (lf 13422362631))) (node (node (node (lf 1302673) (lf 131953475846196) (lf 1302673) (lf 1302673)) (lf 32439015923739) (lf 1603340847750594628) (lf 3506473)) (node (lf 50031738740763) (lf 55530505150531) (lf 62129722662989) (lf 3440987)) (node (lf 6644097059) (lf 14832738507) (lf 62129856946225) (lf 3441023)) (node (lf 3288719399) (lf 16711884953) (lf 141304291885296) (lf 16912449543)))) (node (node (node (node (lf 303109) (lf 15435874321) (lf 303109) (lf 303109)) (lf 7583703087) (lf 138553297830044) (lf 3227913)) (node (node (lf 1812111379) (lf 136352864600136) (lf 1812111379) (lf 1812111379)) (lf 4094074909) (lf 1071984270166769830) (lf 3522871)) (node (lf 10805813403) (lf 127007486189767) (lf 139104396091597) (lf 3457383)) (node (lf 56628003266595) (lf 13893198023) (lf 2039929) (lf 1089622))) (node (node (node (lf 79790579942186610048679940) (lf 10201251864) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1482805) (lf 69825364418639) (lf 3424531)) (node (node (lf 1677910035) (lf 16912449626) (lf 1677910035) (lf 1677910035)) (lf 8523341855) (lf 1117024664621449416) (lf 3195205)) (node (lf 86441664369572614550798358) (lf 8560262142083443769540) (lf 69826572574799) (lf 3506545)) (node (lf 58827831877675) (lf 1080978823360118928) (lf 208915598770268) (lf 17046741118))) (node (node (node (lf 1417349) (lf 15704342568) (lf 1417349) (lf 1417349)) (lf 170428463464470) (lf 7181475939) (lf 3408159)) (node (node (lf 10330573011789929414664) (lf 139653681234026) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 175926021685280) (lf 130857655943338) (lf 3391821)) (node (lf 2214830105) (lf 5436448843) (lf 140203907735727) (lf 3187075)) (node (lf 3020251173) (lf 5973401673) (lf 210015244501054) (lf 737287))) (node (node (node (lf 1433735) (lf 109963645616186) (lf 1433735) (lf 1433735)) (lf 11584825526706189451290) (lf 130307766132933) (lf 3260715)) (node (lf 102815008792731) (lf 15369576645) (lf 68726792429645) (lf 3375457)) (node (lf 29139809902627) (lf 15906480325) (lf 13577312605488510795824) (lf 1105925)) (node (lf 4228243499) (lf 1558297154291458122) (lf 3187075) (lf 10200743953)))) (node (node (node (node (lf 1613957) (lf 16107044881) (lf 1613957) (lf 1613957)) (lf 7583703081) (lf 8523604059) (lf 3195149)) (node (node (lf 3422773267) (lf 15301640278) (lf 3422773267) (lf 3422773267)) (lf 68723570810925) (lf 132506789404901) (lf 3522875)) (node (lf 990879889489084564) (lf 44535120453701) (lf 8855504637150434525356) (lf 3391851)) (node (lf 127005338427555) (lf 16040714439) (lf 25233924184) (lf 15301910628))) (node (node (node (lf 900799099506311300) (lf 128653061865496) (lf 900799099506311300) (lf 900799099506311300)) (lf 1387137825643986964) (lf 6376104017) (lf 3162391)) (node (node (lf 5838675991) (lf 131956697071716) (lf 5838675991) (lf 5838675991)) (lf 69823216705583) (lf 61030076801099) (lf 3211591)) (node (lf 14966595743) (lf 8560262142083443769480) (lf 61030076833839) (lf 3424627)) (node (lf 10994736874783114616866) (lf 1613973) (lf 1711436585126035516) (lf 10200743943))) (node (node (node (lf 1679533) (lf 17046683688) (lf 1679533) (lf 1679533)) (lf 12416614552) (lf 6913024067) (lf 3309861)) (node (node (lf 6789122479188201341064) (lf 138555109113976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4765294659) (lf 62129722712141) (lf 3359063)) (node (lf 88521290514576) (lf 5436448837) (lf 140203773452495) (lf 3416479)) (node (lf 7315267629) (lf 48934106505241) (lf 140754603065534) (lf 15435874311))) (node (node (node (lf 1695919) (lf 126456320278586) (lf 1695919) (lf 1695919)) (lf 12752216218) (lf 15839568068) (lf 3211569)) (node (lf 1286173) (lf 47833655337027) (lf 132507057873125) (lf 3490145)) (node (lf 55528357437477) (lf 5436465223) (lf 132507192107241) (lf 1187973)) (node (lf 7449600047) (lf 1558297154224209946) (lf 3260675) (lf 12080021521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422960712) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 68725718605901) (lf 3449251)) (node (node (lf 401425) (lf 139650460008506) (lf 401425) (lf 401425)) (lf 4094124061) (lf 61029808136231) (lf 3473717)) (node (lf 2214830101) (lf 47834057990211) (lf 130307900350669) (lf 3391845)) (node (lf 88255274414894044026257412) (lf 7449731147) (lf 9445818464107210014896) (lf 12080021509))) (node (node (node (lf 581639) (lf 16912621692) (lf 581639) (lf 581639)) (lf 3557187619) (lf 8523604047) (lf 3162383)) (node (node (lf 10182728842672787832836) (lf 16912449622) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228341807) (lf 136904835915977) (lf 3408193)) (node (lf 6375612447) (lf 12101460473106039095364) (lf 62129856929895) (lf 3309935)) (node (lf 26940786663433) (lf 7583965263) (lf 136904835801273) (lf 16107044869))) (node (node (node (lf 368669) (lf 12080021544) (lf 368669) (lf 368669)) (lf 1482900) (lf 6241787937) (lf 3490073)) (node (node (lf 84023517438318590189256710) (lf 131956831289446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015844126878) (lf 13355938164155175485482) (lf 3457353)) (node (lf 14966579351) (lf 58829979623499) (lf 110620845065368920025317422) (lf 3375481)) (node (lf 129204361715875) (lf 1540282755513507910) (lf 17181941980) (lf 12080701492))) (node (node (node (lf 647199) (lf 125356405981236) (lf 647199) (lf 647199)) (lf 33539064487979) (lf 1876069) (lf 3408169)) (node (lf 1269787) (lf 1613893) (lf 68726792478797) (lf 3539287)) (node (lf 6644080675) (lf 100344827939109294114947140) (lf 9372022478413690945710) (lf 3359103)) (node (lf 15906218155) (lf 66526426767385) (lf 141304358969585) (lf 16107233392)))) (node (node (node (node (lf 1089541) (lf 1187930) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 12839492372788972978204) (lf 3383707)) (node (node (lf 1450129) (lf 126457259802696) (lf 1450129) (lf 1450129)) (lf 68723570860085) (lf 1612349146650951718) (lf 3424567)) (node (lf 6241361941) (lf 98530627489893313900199942) (lf 139104396091621) (lf 3359079)) (node (lf 3154452519) (lf 14027448523) (lf 9445818463007429755056) (lf 13422362629))) (node (node (node (lf 1630343) (lf 98966247473176) (lf 1630343) (lf 1630343)) (lf 417811) (lf 52232909938719) (lf 3293455)) (node (node (lf 12147957909) (lf 15704342618) (lf 12147957909) (lf 12147957909)) (lf 516127) (lf 136905372803273) (lf 3522881)) (node (lf 4228112407) (lf 128106595147973) (lf 69826572574823) (lf 3441009)) (node (lf 1333091880732508168) (lf 7583965257) (lf 136904768684216) (lf 16912449541))) (node (node (node (lf 1417361) (lf 737320) (lf 1417361) (lf 1417361)) (lf 4228177943) (lf 1585318751787155488) (lf 3244315)) (node (node (lf 48929945346069) (lf 131957099724906) (lf 48929945346069) (lf 48929945346069)) (lf 4228259873) (lf 130857723322538) (lf 3195211)) (node (lf 2214846489) (lf 12175328513094859710530) (lf 140203907735783) (lf 3473785)) (node (lf 1053944579064430763) (lf 12617996333166656798742) (lf 69826438225983) (lf 13422878792))) (node (node (node (lf 1433745) (lf 136351522422836) (lf 1433745) (lf 1433745)) (lf 11584834534455804051498) (lf 1603340847750594596) (lf 3522857)) (node (lf 50031738707987) (lf 55530505183301) (lf 62129722662957) (lf 3490139)) (node (lf 6644129827) (lf 15906480331) (lf 62129856716849) (lf 3473791)) (node (lf 4228259887) (lf 136903761928345) (lf 141304291852528) (lf 16912539772)))) (node (node (node (node (lf 565253) (lf 15436226662) (lf 565253) (lf 565253)) (lf 3288703017) (lf 1826911) (lf 3260681)) (node (node (lf 3422724115) (lf 138551887888456) (lf 3422724115) (lf 3422724115)) (lf 8389107765) (lf 127558852591782) (lf 3359035)) (node (lf 10537361557) (lf 113263121064070) (lf 139104396091565) (lf 3506535)) (node (lf 6912532515) (lf 14966972619) (lf 25233924184) (lf 737285))) (node (node (node (lf 79791760533807327459983364) (lf 10201284632) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538661720085) (lf 69825364418591) (lf 3178773)) (node (node (lf 47830433718291) (lf 17046683738) (lf 47830433718291) (lf 47830433718291)) (lf 4228341807) (lf 1925227) (lf 3227973)) (node (lf 10805829787) (lf 7969930299079227113608) (lf 69826572574767) (lf 3539313)) (node (lf 58827831894059) (lf 1777861) (lf 208915598770236) (lf 1187847))) (node (node (node (lf 1679493) (lf 16107044904) (lf 1679493) (lf 1679493)) (lf 170427658059798) (lf 6778806339) (lf 3178789)) (node (node (lf 10330573015638421454856) (lf 136355548954736) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1441185969645944864) (lf 1941613) (lf 3490125)) (node (lf 2214830105) (lf 5167996997) (lf 140203773485287) (lf 3219847)) (node (lf 7315234859) (lf 8120901719) (lf 1720444884026638398) (lf 1106010))) (node (node (node (lf 1695879) (lf 12482953274) (lf 1695879) (lf 1695879)) (lf 105015911211163) (lf 129757943210180) (lf 3309867)) (node (lf 10604478619) (lf 15369609413) (lf 68726792429613) (lf 3408225)) (node (lf 55528088969251) (lf 15906611405) (lf 13577312605488510795824) (lf 1089543)) (node (lf 7449468971) (lf 1558297154291458074) (lf 3195139) (lf 10201735192)))) (node (node (node (node (lf 1105927) (lf 16107315312) (lf 1105927) (lf 1105927)) (lf 91882494582086001678942224) (lf 6376087583) (lf 3244301)) (node (node (lf 10109040946669330530323) (lf 15435874390) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 68723570810909) (lf 136904835916005) (lf 3277117)) (node (lf 1302559) (lf 40136939708425) (lf 9298240007368015970476) (lf 3457387)) (node (lf 95668720124038) (lf 16040845519) (lf 25233924184) (lf 15435874309))) (node (node (node (lf 237585) (lf 131951596797976) (lf 237585) (lf 237585)) (lf 1387141674136010772) (lf 6376103969) (lf 3375385)) (node (node (lf 2080563219) (lf 136354743648356) (lf 2080563219) (lf 2080563219)) (lf 8523341871) (lf 13355938164705535475786) (lf 3227975)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 69826438324303) (lf 3473779)) (node (lf 102815948431523) (lf 14832836805) (lf 1711436585126035516) (lf 10201653272))) (node (node (node (lf 918828892453732484) (lf 102266661453876) (lf 918828892453732484) (lf 918828892453732484)) (lf 16644513972) (lf 6913024035) (lf 3162407)) (node (node (lf 7969714099905612644488) (lf 139654620758136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 5033730115) (lf 62129722712109) (lf 3408215)) (node (lf 1335331) (lf 6241787981) (lf 140203773452463) (lf 3441021)) (node (lf 4094009381) (lf 66526426882073) (lf 140754602934462) (lf 15436144742))) (node (node (node (lf 927837191354318982) (lf 128655343566906) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550750362) (lf 129757943210180) (lf 3309873)) (node (lf 2214830107) (lf 56629748359235) (lf 139104396091627) (lf 3514795)) (node (lf 55528894308389) (lf 6376005711) (lf 141303419363565) (lf 10200743941)) (node (lf 91277957943850287122169894) (lf 1810525) (lf 3293443) (lf 12080783412))))) (node (node (node (node (node (lf 1335429) (lf 704529) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 68725718605853) (lf 3482023)) (node (node (lf 663569) (lf 13422477384) (lf 663569) (lf 663569)) (lf 8389107771) (lf 1612349146651181126) (lf 3522869)) (node (lf 4093911069) (lf 56630151012419) (lf 130307900350637) (lf 3424613)) (node (lf 1368103) (lf 6375989319) (lf 8892402629997261095088) (lf 12080685108))) (node (node (node (lf 1122439) (lf 17046683665) (lf 1122439) (lf 1122439)) (lf 3557187603) (lf 8523603999) (lf 3211535)) (node (node (lf 10182836931262867980292) (lf 17046683734) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228341791) (lf 136905372803301) (lf 3440961)) (node (lf 2080595991) (lf 12101460469257547055112) (lf 69826572574827) (lf 3342703)) (node (lf 10920688686960707141640) (lf 5436448841) (lf 140754200363224) (lf 16107217008))) (node (node (node (lf 630829) (lf 12482723880) (lf 630829) (lf 630829)) (lf 4228276263) (lf 1585318752055656528) (lf 3522841)) (node (node (lf 10604437638) (lf 136354877866086) (lf 10604437638) (lf 10604437638)) (lf 139650795946142) (lf 131407546245323) (lf 3490121)) (node (lf 14966841503) (lf 58829979639883) (lf 110621361574202983892762670) (lf 3408249)) (node (lf 129205167022243) (lf 12617996333166656798742) (lf 16980476124) (lf 12482723847))) (node (node (node (lf 647215) (lf 126455917625396) (lf 647215) (lf 647215)) (lf 33539064487963) (lf 59930162520101) (lf 3424553)) (node (lf 50029859676187) (lf 42336097181763) (lf 68726792478765) (lf 3359067)) (node (lf 2886000675) (lf 14027432139) (lf 1974385) (lf 3383707)) (node (lf 15906250925) (lf 16711885001) (lf 141304224751857) (lf 16643981319)))) (node (node (node (node (lf 73733) (lf 15301640209) (lf 73733) (lf 73733)) (lf 3288719401) (lf 16980353229) (lf 3178761)) (node (node (lf 1712273) (lf 128656283091016) (lf 1712273) (lf 1712273)) (lf 68723570860061) (lf 130857454854342) (lf 3473719)) (node (lf 6241624093) (lf 98531217785703672605851654) (lf 132507057823949) (lf 3408231)) (node (lf 56628003282983) (lf 14027448519) (lf 811059) (lf 13422862408))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 3959840803) (lf 69825364451407) (lf 3326223)) (node (node (lf 12147990677) (lf 16107044954) (lf 12147990677) (lf 12147990677)) (lf 1040447) (lf 1080992019110461640) (lf 3547567)) (node (lf 6375596055) (lf 119311039013063) (lf 62129856897103) (lf 3457393)) (node (lf 1333091880732491784) (lf 101553901283135817486237712) (lf 2072701) (lf 16912523388))) (node (node (node (lf 1679505) (lf 15301640232) (lf 1679505) (lf 1679505)) (lf 1396149972701069334) (lf 1585317652275527712) (lf 3277083)) (node (node (lf 10330320810210796666888) (lf 136355146301546) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094042145) (lf 1071986469458493610) (lf 3244363)) (node (lf 2214846489) (lf 129206509478091) (lf 132507192058063) (lf 3506553)) (node (lf 1417261) (lf 1540282755446259734) (lf 210015244632158) (lf 704519))) (node (node (node (lf 1695889) (lf 138550545711156) (lf 1695889) (lf 1695889)) (lf 11584834534455804051482) (lf 1603336999258325028) (lf 3162411)) (node (lf 10404224882845128286226) (lf 11953832472922519257092) (lf 68727060930637) (lf 3178845)) (node (lf 11476983971) (lf 14027432133) (lf 1657386792662171728) (lf 3506559)) (node (lf 7449485359) (lf 52233044189259) (lf 141304157634800) (lf 17046683655)))) (node (node (node (node (lf 1122437) (lf 15704342545) (lf 1122437) (lf 1122437)) (lf 62125695672361) (lf 6376087639) (lf 3326217)) (node (node (lf 1812127763) (lf 139651399532616) (lf 1812127763) (lf 1812127763)) (lf 8389107757) (lf 1071984270166769830) (lf 3391803)) (node (lf 14832345243) (lf 126457663250566) (lf 139104127590605) (lf 3539303)) (node (lf 6912598055) (lf 16040714443) (lf 3080313) (lf 1089626))) (node (node (node (lf 79791760605864921497911300) (lf 125354526933016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1387141674136125476) (lf 14966964382) (lf 3227925)) (node (node (lf 2080579607) (lf 126459138850916) (lf 2080579607) (lf 2080579607)) (lf 4228341791) (lf 61030211084363) (lf 3342661)) (node (lf 10805829783) (lf 8560226109437932765320) (lf 69826438324327) (lf 3359091)) (node (lf 58827831861283) (lf 1810629) (lf 208915598639164) (lf 1105937))) (node (node (node (lf 1417373) (lf 16643981352) (lf 1417373) (lf 1417373)) (lf 170428463366166) (lf 6778806307) (lf 3195173)) (node (node (lf 10330573015638421438472) (lf 138554572243056) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 175926021586976) (lf 62129722712165) (lf 3211601)) (node (lf 270365) (lf 6241755211) (lf 140203773485263) (lf 3375485)) (node (lf 3288703013) (lf 5973401625) (lf 141304358887615) (lf 15301640199))) (node (node (node (lf 1433759) (lf 12482986042) (lf 1433759) (lf 1433759)) (lf 104466155389082) (lf 15839592677) (lf 3440943)) (node (lf 12483526811) (lf 1026932878649892996) (lf 110016382146554406048989228) (lf 3440993)) (node (lf 55528894275619) (lf 1695823) (lf 1657386792661942320) (lf 1187845)) (node (lf 4228243495) (lf 12765570287955624935450) (lf 3219847) (lf 327697)))) (node (node (node (node (lf 73735) (lf 16643981329) (lf 73735) (lf 73735)) (lf 97318457409680) (lf 6376054863) (lf 3260685)) (node (node (lf 1220629) (lf 15704342614) (lf 1220629) (lf 1220629)) (lf 95509714816837451367415836) (lf 128108608659657) (lf 3309885)) (node (lf 2214846491) (lf 48933703852101) (lf 9298226494919463764140) (lf 3309933)) (node (lf 126455045701766) (lf 1712209) (lf 141303956185305) (lf 15436128358))) (node (node (node (lf 368657) (lf 136349643374616) (lf 368657) (lf 368657)) (lf 1507509) (lf 6376071201) (lf 3408153)) (node (node (lf 47830836371475) (lf 138553766936676) (lf 47830836371475) (lf 47830836371475)) (lf 8523341855) (lf 13355938164705535475754) (lf 3342663)) (node (lf 12819095707) (lf 1663051) (lf 69826438324271) (lf 3506547)) (node (lf 129204227498147) (lf 14832672917) (lf 141304224653533) (lf 327687))) (node (node (node (lf 253969) (lf 109963242962996) (lf 253969) (lf 253969)) (lf 16644513944) (lf 7181459523) (lf 3227943)) (node (node (lf 7969822186296669536392) (lf 139654889193596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5033746499) (lf 68726792478821) (lf 3424599)) (node (lf 2617548835) (lf 7315529805) (lf 8855513644349823500462) (lf 3473789)) (node (lf 7315234853) (lf 8120901705) (lf 140203706269886) (lf 15704342535))) (node (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (lf 104466155389082) (lf 1892455) (lf 3375413)) (node (lf 1946378261) (lf 47834058006599) (lf 132507057873101) (lf 3539297)) (node (lf 55528894341157) (lf 7449747535) (lf 141303419363561) (lf 10201636888)) (node (lf 11879702699) (lf 6241869901) (lf 3326211) (lf 12482723857))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabc4e58a4b84a229263b5868d8e961a32523c76b148b1d2c3884a438a06132a304ca1d0c121cca520c6e30dfa1a4251fc6dd0eb61ce251ec1910ff128ee0ac85990892181630287489473086c0d64a37938a1d1251ac21b0ae128ce29385ce9463148c2ec4a2f937620524a6c94d08d928b648a846c945702ec1e449a588da26942e84a2982b226d2513c5990e8a183630687651395288e229846c94270aa44ae46ad8bc6170a344c5e30b81182e30586ac8c7f149c301c4210b9d147e3448a1b1042147c3018a230ffa09643fa863f101202ec5098a25813e0912511c17d0ff12886114825291c7238c3834a1f875a15ba50ec3ad0af1286e1e8851f0c0628663a3859c942f14dc2444a1584a2068c168451f8ff205f43fe851f0c8b279c3fa451f8ff205f43fe82450a3e20841e888090b361d3c3048645013e02ec509c3d102b203424fdc4d50b8d24be26f85b48e0b064424546898ff205f42d2c23f0ff9147e3fc817d0ffa1c1428f85a5047d180634487670c79169640c84530b461694235808f011a135426b89fa8a3f147c1f388048a3f202423487f902fa1ff40ba871b1032114c23283d10f6a1ddc047808d05da0ba41f587f50062284c40e823f0b4616942c5851f0a4602ec0ac80d50c7a183434486db125e08b425e83c9000a0e0c20b86010bfd24be12a825303220abc40a892f1051284e3fc83eb0fea00c4404846907a20eb40ac80bb043603542bc894992921902508c45309ae11aa2fac7550be9283e0ac82d8941b055c30dc61b00d11b4617c83ca8c030d2c30086d0941707740eb82d891e70c0c1d6856f0e521d9c4794a098442094a503c151055a0b5a502c0a30471280e14082d29403088c1408236925f023c04685e3125d186630c804891cb23943a449ff8e8e17ce301875911d517c62f985f093fb0c0c1e249fb8b1a20724fcc2950b6d1c9603485450c5a1bc439249f7836606dc1fa83f301d203b41a4834511f51b2e3a986ca93eb17142e184110a2527ce2288453118e15244674917922e0d4228fc04d009e023c28f858c93e300c406b49ef8626123a4dcc9b90d0126de25184908d0f1a1c4db859693db0efc19e49eb8ed627a64be85948d8b1cc436249578026004411089570b31273e4f48785034e004c0088597139e1d1a4f4c9ad0efa279e056824493cb0ae44cb49e38f42137c3cc49e1855e17424efc187092127761f585aa93b709642d549d984b216a24dfc5b312eb254c3ab41a78f52069c4d6877d137e1e1400980110f02088411d86810c0619944ba89d787d6169a4eac54b123525d6009800f12e9069e3d481a70f21274e3068765132d26e63ad8664834f26fc3c280130022088411d867f0d02183430187650cca1a944e887b10f02004c00785e50f4a086c0d3824d0bc226e416849d18842272a4e7c6030d02088411d49cd852a251a4e5c2af0ba5272649983c4938f1d2c36f49c58ece1b6a4e1c3eb0b5925d64ba81aa9383086c0d749bf935a09043be49bd88b226ee181848693730a543d6498f86fa263a4dbc60b0ea118be03486010c5d15b616b856d089926d61d6844c9367105c1fa49b18f3a267c3cc49af8a82173a4d6c0bb0f2126ae287805c93531d9430689a78e8a165a336c60b0cd9199e3a58666934b254c38149a3933a16da4d0c4250ba9267e00a80131289145617984748a27144c28a499d91c61a0a4cdc451090d2666228848a932f10842e94995931619922adc55b0bb12586009801112c1181630286f6932712842d34991931a1a924c7c37f0b9d26363ad868093171d6c38245158a2a01724c4c8f50cc5261e3a789858dfa19124c1c2f308f1260634487670d4525fe2cb897d8c0a1d22324c7530c9125ee3a4874b0d4d25e62e9838b0ba125de3aa864a92eb004c0078191035e1e7410d84a10f4925ce1e283890b9d25c630687650ba525be14385b68cd3181c334496d8b2219fc3b3873692d7146402e49698a9a176a4b3c74712cb1d6c3ac496392a619fa4b0c2230475257e301870e92bb106c2e94941928219a24adc52309212566305868692af1d1c3ad868104752556384868492a71d9c3b2495192561d124a7c46f129b24542cd494b8e9225263a5872c928f10042db43018602121a4a2c45108dd250e36289418e621d3232fc7430cbd24fe13686958c1a1a5249ec2f3067924ee363866a927312742d346c78c121b1a49bc5030b8524d61f385a692671b7c3a5876a8d7b1d0c35e493188520c2c1e2492f8a9a162a489c9130d0119ce3918672925b088c146823692571d9c386492988a211b2120c0ad04b2090248bc36b122d249e0f481b8924b11e423b83730a220172491c1c709a5248622984d7097d247e2a484d2923b1d5c38cc7670e31246e2f285d8923306a438687670cc5245e1b685c0922b1c14489c75b0e8d244606180c11215243e347890d8e621c4a485c195032e23a647480048e13181c38449098176094a483c19104a12416207805c92070b0c13d4901858609e247fc5e10b89186e31385f7809217dc30d48fd8a4a12222f8c5f1000923ee00280490be21d4c30c48f984a223de3a288f58ece1a22479c70d090d23c6285850900b923be15c85d091db13a4475c2950b6923a603485f50eaa189a473c62700d123962d988e38c0a1d72121c0ad048523861ea83df110d) (q (ReplayFast.packedGroup 6 0x86c2bc4aa188f2204253ac72914cb086c2bb49eb8e961b0c55e474989aa11ea383c1c704f915961f385648dbf15542ec46db8e961c1a320c74b0c811a4e3a586c28d031d7434682528c971abc34946278a4a2062025caa1101a023c045808907fa1b7c410804b103a202420b83d514e6165455a88050e8a1fd43b386db078a0f2417c80b114e915ee4d485ce8097202436f8821154e2a342bd8a5f10522034025881115421ed4045808900fe0ff420b83d50ff227ac2ca87470e921d143ad874b0ece1a0437486f70ed62ac436d83f307ea11242e987f507920e1404b812701fa07ec058806901ba189c05687550ffa192c0be8a0101dd297e2f1854d0bb115ee36f8821154e012c4088aa1101a2054228857b14be148c404841707aa299455c8804956724343704a65811e02243dc806f062e0cea2bdc57b0dbe2084553880d0bc61bec414457b8dbe208440a8aa7101a2a34532857b1051299620d89a70b9e1dac3a5874915b616524d3c08f011a148c29b858909fa206237dc41b134d15ee2bd85d88dbf2a9c0258aa1151a1b7c37d88290b4e1764532857b8af6170a532c5d914ca148c5358815103a169c52ac4af0ff229543a5872d146929563888a5494cb013402785550a36170a4f6caeb0d511bee553880d08361b7c025881115421bec40e89ed132620542288ae293db023c04685230b12297427e88150a6e206237dc80d0836170c26a82af0df6205429685d30eda1cc43978ab30ae11bee2d384a5100a1fe410d8a1d0c1a1ca236fc809154e20342f088290836179c40e8aa1011e022c04483fd0df627443b587650e961d9c36f86a3055e293c4028a6505f20f3c1e280b107ae1fd407080dd0b4227b2532c08f0116022419a833b077e1fe410d82d70b42038c5324a4f87a6293a37dc6fb0dfa1dbc4e84563811e023426a84df0b0e152440c404b8096013c2b1841294df1d6c3ac89f89487127424843e587ca167249ec97f12dd1596255893c8ac720342b185651042290c537881d14be12a42f1880510522aee1ef8aaf8836289a537ca6f100a15944108aa1101a023c04482f3066a0be4404841707aa29c655683c494df1594410880d151a0ff453783df158529be2b285670bda290e2b288210ac62a844068a8d07fa29c440e8a4314de24f60478089127929c6047808d155d290e5218815093e29be40283df14de20a420d8a70948729bc414852d148529be04780891012105c1ea859d0e8a2aec3b388050db60bcc19a82f90789290e04780890836173c3b587690eca1d2c3ad87670e221ba43798a6f100a0bcc19a82f9090e11641f98819067e290a2b2c563101a2a3456b881d0aca206457484ab093a201440a87f908b214941d68af10bb2127440a882908362b8e57185ce95e31784414841b0b9e2bbe10d8aed8eda15dc575c7310e5d2ba655085a70b7e0edc23a4ae38ed61d2c3888a3d947a122256ec3d306060eb4192456580de013c2818a968ac72a84036806f0aca2b744108ae315ca158c573c49d08ed2b962f085c295c701b403785bf0a0624e42af4add8aca20742918aa1011e0224036806f15ba1354281855f15ca2b8c402849f06792b96179880515c70f7c1d68ae18ade27a64f4872c95bf127c28a4ac39012105c5614add876e11ea56dc3d510111596291880d0a1a15942a5882915ae208456a83df100a2b66254851495af1434047808d0bce129c2c64ad5883627ae4f585ce8acb1434291880d011e02342b2849b0a9a11d42c688290bce208420d82f30b9e20143b583df13d11596036806f0aca2b4e28686ac95a3135c5114acf8a5a0c0c4e485ce959b02ec51582af1482094a50dc81909ae286c5114acb849a1232314c62900d128be291854d151e28ba472c8e50b292b265528ac792ce1652562c49b08e92ace10d87f895430f444068a8d0096013c1fe841315420fa41f58809100a208420b8ab310522b0e2ce8abb8e921d2c37b8a6f103a178c55d85d895670fac410880907a2105c5134aa187fa2acc4108809082e2a82560c6f7157f1d2c36f8a2a957b0ca401887f8954320241e88aa09577148c2a68a8f102a2ae61818713878a1b843988713090d2ace3fa8ab307a22ad44044ab782b2113a55ac7450ece1b6c20b8a2a95670f442ce4ab187fa1bdc52b4aaf8a1a1622556c6db0ece1d142cc4aab889e2aa637e86fa954f013c0258412954b13642d94aa389ae11b253ec08b011209641f58a7c9347268c11b4aa187d61fd454fc15914562a7654984489537135423b4a7594ea037254cc28d0b6d2a5e1a884ca952b0bcc23d4a93938a1bca548c8190a961622547c54d0a96205422c8818951b01bc03584369517165c27488e4934f18344d34a8988a21c12543c5b702fa2a163b18959046d2a0e2b78a818eca29fe3b3872894fb02b40714a7b91ca165a4bfc97f0eb929e622485b714ef259437a4a75877e0cd2539c3df14e329bc302c6050b2929be1d683df088d29b611082368c0f181c26a872f1439182630486fa94d713542e14a698542148c2ed4a6787c628ea12fc25d015a097a532c1590fe9298e0be892894c30b9419a4a5f811e02342c585bf0b0d2976047808d0bce296e250858a94b3068c2b84a5782b2112252ac4ab10221fe4529c45114a306442444a4f875a111a4afc1910b2212244af8738949b) (ReplayFast.packedGroup 6 0x2e161d68328970712942d34b81810e020c2264b7d8da60fd45be83f296ff226c20b88a8901b203400486e68ee7086c3b947198d5e1c644fb84be92ef25dc0774b7d878a0f245bc81270daa03bc11285f90c992dee090809701fa03ba5bcc45108ae2dca5bbc38116e60d34176835908e12dd636a876896e700941c0830f16e3001435f46cf8bf21b3a5b7c41710e92db6431841710c12dae44f85551139258e154879f12c6174a4bbc97711cd1e7e140879e96cf2d9c5b4c41b084222625b3c8a7082e22d25b2c22904a12d8e20088b096c30a8c14382d096bf0eac1d2861a96bb02ec1e64b5b828203d25acc40111692d5e288805d05ea11ea5aac207041605c20cdc19b09312d4e44087e911b92d460e384ff09992d3e0ac844a969320f4553882a942f116450b4a97880222b2544c8d309be23023f8c8d311b2232c3f6c52509791f663ec88cd09be22ea3f4c2b90ba51f961d6803106511f86460885b1512232a2bfc57f0b02132a3eec7dd07be0f8c41847dd907e0f844494145828a031a01dc08900751f6626c84e911711f561eb84488fa3100445447cd817620d23e4c1e309991f161ea87408f83100437347bd90c20f5443647b9805a00ac24c47b789961dec29047af82fa24b23d3c3e70f4712942d6479f84461e6e0be82368f2f0a8c168478b87ce1e0e25585ac8ef7132c0f284d28ee708a4151819104a21d9e4c082d08eb70bd454b4755880221da3a9c17b12511d2e225872f0af11d0e1108b4880171e9c00547418f261d0a39fc7af0e811cf63d5873e8e771ecc39e47398f461cea39bc78f0e711c8e3c387368e031dfc39146fd8f3e1c02378c79b0df91bb63c186f08dd31e2c37646e78f2e1ba2371c77b0dcd1a863bc86e2804f005c013401d8eea007203ec00d0d4100ee00b803a8073005c01c4035810200d2019c081006500de0408036806b007c01a4033803e00ca01bc01f006d0026004807c80171f9400547438fa2002a3a0c7ed00151cfe3f4800a8e7b1fc4005473b8fc2002a39cc7cd00151cde3e2800a8e471ef400547018fba002a37ec7d900151bc63e0800a8ddb1f2400546e98faa002a373c7b900151b8e3db800a80e701cc005407180e2002a016c02d001500ae015800a804f009c005401d803a002a350c773001501d603a800a805300a400540498d420122002c6a10009185e350861680d31bc403445fd8de217f230fc7230c3d17fe39185fe8bf71c8c2fd46158e4618522fcc7430bf119663a186588c6f1d0c31b46138e86184a366c7550d9919c63aa86708caf1d5432b466f8ea619ba32ec7530cb918ee3a9863a8ca31d2c32846238e96188a36ac75b0e710d963ad836482231d6c088409d8eb60272369c75b0dd11a5e3ad86968c671d9c31946af8ece1b9a34dc6af0d35191e35786468c5b1bf431646798dfa1bb233bc6fd0dc516463a085908ca71cfc2c846518e761642319c7370b2118c639e859088c71c0423143658da60d92316c6d506c907f633c81fc8c5719dc0fe41338ca604ca088c65102210276318809c8c4718cc04e40698c5a01a230fc62b00d1012631180488c3b187402445ff8c3e0122002c5ff000917f62fe80048bf717ec00245f98bf20012488c0211221242e011890a969b14944de4afd87aa1662062c02101890876042821c814b004405240a78022029a0c2c0130309060600981808307004c0c1419980460662186c02506190c460128310861f009418742ef802a0bba01ac00f006900ce00780328153004405443af810e0eba01bc00f006d249e0478afc862f00b418b4315805a0c5201dc02700750ec604783b08767023c1d9421f811a087a01cc02700711b460e88926834300ac0d0419d80560672063c029018d056e045815a833f00ac0cf42f780360bda24bc257030e1b4424b4b4b87ba28aa5a4c58f045606042364b4782b20b4a5a2ca810ba11cc618d856e8e3b1cc438e47598eb216625a1c18705f212525a0c2370d071d2c341471b8eb61c6a59fc50509960da423a47598eb21d1a59ec14104f513fe27f850100b918963128068967707940e542f186520cac16d82f09673102c59bc29d0b6d2cd60fd81f904a12cce15f84270ba5188602486f10c412cc621583c4965f13642da4b2d85ca0c92397c72f0e621be2595c2210176095452083cc9653259436e46c38e961b0c19445f58bea001235ac7430d692c9e0f681eb04a11ace3aa86b2964b072c13c4b23880216ca590c3fd08911d663ad87590b6906560ca845d09112c7e29b85ce963b071c13c4b1b8c7a03524c3c98701a92c66172839f066929fe2b7870d94fe1c3258bc5710b6a2c564b2872a962713542bc49ab8a061332288c51113551ae63a986b8962311b4238845505dd2c3e228852d09111c463a5871109112c3602c80570a352c2e1fe8449082e218a584c0bb07b60f2a583c7110e961dac2e84b05922608da482c41112092c0e1bd83c496030eb429284d90add2bfe143887c95fb0dc41d84afb84522be615182508e731ce42c84adb83222b6c2434af78aa60b042ed4af382fa2bcc5314af588a2114c46146258ea61892579c955046d2bc645883e7111128fe2c88a3f07892ba6111823695c72acc1e24adb921e094256bc5e10bb12b0e1108908957b17942d34ab589be16ca3b2c7670eca2742558c4d5154f))) (q (q (ReplayFast.packedGroup 6 0x24fe324861883ab0a240ea893f0cfd25ce219897297b70e241e249c9886627244d74bd988a621a25ebc86b0a5a219a5eac8690a4e21aa5e9c3fd0b892f4622b84550be907260b781c883d30fb40f44bcf8c661c0c2364bcd810202140d74bcb83de07e40d44a158e8a1d4447a860b14292f26172847a978f22ec29388b8978b114c44f4bc387da2e0a5e0c28102a20b4a5dfc0bb10550d9627583ab06c92ef611c80ff04dd2eee27d8ba6977300c41954bb789d60eac2b74bb582fa1a1c5744bb382fa11c207ec7710c161da434b876b0d06088c154828101f92ec62a4848e8513088c1444baf85b60c425d6c8130fb6186a5d5c15901a92ea62928a34970f165c5c38746974f126c23b4b9f89362e7a5d2c45f0da92e8e0c7818b11d12e861ff83a7874e111a5cfc50d08ed2e76286858285130a245cdc179046d2e6635c86b0972f086c5074aef875a2bba50bc191142d28fe46683ad111d27de28c85c28dd70044009823a85c3127425382e1075a2312134c6990dd627dc136421185ca11e208fca93149d03360668b670422047c452885911be09a41e883d3112a2e0c33988c884d309a43f4876b138e28ac2d383eb108127c6305877084d3129c24e84ab11ae23240fecacf1129047e5b3811f10b6229c45a887103fa0f441e981e9112d07f6111826903fa232c1de88d308b228fc1818935112d0ef6281847683fb088c1348281104e1fbc3d885a707d60f9c421889702b200c41de88d3172e190434189c70ca203544f88ae9078a117c23080b9016a028c0bc82f905fe17d42f8847908ee1864231849511ce0b9426a83ff068a0e9c2918187054a083c0da862d03f92e5e0ac82810d4e1bdc5a38a0f0892113415282a7042a100c1ff83a10c350ef62818475077a1702134c4a7093a12ac46c88cb112e0c0c1e28a3f138a116437988d3149e140c1fe85c0823f2d9c08f884510c6218413483d107a6217c5c188670ce706444e582a914922d92134c2a9132e1dac3b78771138e2aa430583c5079209a43394b8d83222d92339c7fb0f861e142d383eb07ce20b442f815901720bfc22482d705a6100c1ff81d9041e186a134c49d0956219c181885e82db129c23b411f84462d9c08f826907a20f4c1eb816d111207a625585a682db088c1548281132e1dac3b487710d06194434b860b04da09bc0b680e901da2e34168823903d2074405286390ce611640dd4b9584360b425c6c5a705c31274255888c823f088c5b3811f04d309a4425411f84460b841548281132e1dac3b487710d061a5c30580fd847209bc5a382d301fa024c08f80f1014a18dc3264b898572094a170c22317121e043df82a90502265c3b587690ee21a0c4e386510d2e182c1e2826d04de2d1c170816d17192e2611182a90502265c3b587690ee21a0c4e386510d2e182c5748239078a0f241378b47002605cc048802505c203a45c949d38c6a0292367c39b0629118e24e848e842303345b3821111b6229436788de842308441a9c87110da1ef443082a913a61662108c46516ce088c1a988dd0f621fbc42d88a7116a0f542cc87470e9a1d143a7898d0da61b5457589c515520f141e482e10502280411c8173012217f45c4821111a6118c281830308f60bcc44b4b8988ee11e426a850d05e623645a9c89715ab086c50e421188b2232c17088270fde1ec424d849f11b2225c17f8a4f075a100c1ff844d02422b542b7857709ba084430d4ad588c212ec2958ad486a72d9c1a988a313521fa21a9cb6706a61b3c42b49138ed625f457e435396ce244c3f4876b12fa0d4c57e88b086a71dac4be8afd0ee2182c1a98697131a088c3d487e705520a045a3823904de09b457482d101d203b40b08179041e029431a866f0be2117c0dd4ad587f618a407685f894331b5450c491384461b541a946cf87aa16643a289530fd10d4e13087470ed2165c5a940cd96ce0334427886511820aee11182698fd21dac3b886830d1a182c1548281142a2ba2066cb670d9e03344378b8910b103365b380cd16ce244c43887850f861fec43688630f7a0d4c2ca8ad50e8e1d1436986d5138a254c1178231078a0f242e98389025a0aec134862907f60b7c2fc491396ce2e5446e885b0f3e244c57e4b9592c6215c2cb82a913a7274c3a246cf96ce1b3c066c8a71096258c43040cb8196033422446cf8d9e22d4426896310c52e4e05285fb0c712e3e25085a88d9f1b3c1e88b8f07a6217c5c1886708a221c4585cb0b0fd12e3e1e8822307a62e3c1118963112e1e7c33f863308a22e0c46546cf8d9e21c443783530572265c585c76b045219421a9c7fb0f861ff43c2878708aa115c15489970ed21dbc3698aa90b8a0ff4585890507e6111c1fa8157039e0d4c5c8c0ed11f51b3e11186cf171f216c5c786d50ed21fa25c7c7bf0f02088c22a845705520a044cb876b0ed21dc434186970c1609bc5a38b8d81d203b42f88635014a08e2367c2230b2605f41518b8f171a237c4cb876b0d9e19425c6c223172205f42c98453171a104402586cf0ba61ecc4698b7791e2170a367c45308ae1154228876b0ed21b6c4e386d3078a0f241fa83f3004a069c07686cf16ed2e3e1118b8f172318cc33f879e971f0ff45c48b8d88a6258c469879f050226342e086a509fa0b4410d88d8971718dc30e4b8992c6237a5c3c98d0f3d) (ReplayFast.packedGroup 6 0xc6c2e7876b0eda1b6c575873108d50c6e18188070a5a13a462285710636267c381870912a61d7c2e882c90b693116012852d08a213a4396872b0e521b6c4b28953125211ac4cf85b30b6a17440ee82ed021e310c620c5f718810c6e012852d08a213a42b7857107520c6c23587030e12254c3af85d10b6616d46218c41021e07642fb4c438a5a13a40fb81ed161e1c342b84c41870e30fe09888e6987b094c0fb825498770bec1e540a18142089c11c40a3852a1a0c36d823d046e028c050858f044a11b423784f309ea0ba447d48fd88b223f2014c009005130e62a484908037006400d83c0958b0bd45624be5810e02045f24c3782ca060a61ac0d51867191c3724c3189d215e2617c7570d5e0fca34dc69b0ec530b607680e9014930ae1c9831495a305f45684c298e1218c2613c087010a15da4b5c51712d530965e6817d101d308e0128021079530863078034983f116436a4bf786c223ea066c2f3093e11e2065c0cb10e22fdc0664c19894216b25d7c3e1175d0a3e205828f0b6d085e10b857894b313c42da4353961e13a452c892883ab077c2da40cd819621c4066886f06a6179c43581d5183130761fe85c698330aa42e987710c161db4575884504361fec3e1878505a20b5c142828302a230641d68a1d0aee135429a852d0a66219c47385f709d62b9c4324c198552174c3b8860b108a086c16b815105a20a0c1428c1b0eda2bac3b5866710be306410d87fb0f861e142bb83ab16be17dc3088035031a06b260cc7fb0f861e1429a85331832239c33988650bee13ac2bc4c1b82b20b5a0c5c45d0316122260cc5270a5a21a4433850315bd305e1b482f686a7032c1a941d58836218a065c0fd01960752609c2a306852f8e5f58a98942b12ac4c141d581fa033446f8a1516ce216c2f388d904360a040ea88c118261e7a1acc6130c39075642d85e711b2086c1408c1303aa216c2f388d904360a041118239013e22d460b83fd0f2e1a9435186d31806209c3f787b105022ba40b982230472086c357863307ea0fcc07682e317c617ec1d583590c721d2c0ac80a4982f0f441e088a705e60f4c44b41d590b6179c46c821b05020754609c98d0d4a1e5a0eac5e711b2304c0ea4c158c161bfa0eac8a708ee11ec255849d05ca225c46583ad06060f140ea832498270a0442d85e711b2086c41487b309aa145c281851911a6017445380fb18261a8c3cb4c138502088c11c89c517d22ba40b9821b104e1fbc3d88633078a117c22c82f917c617ec46583ab0c72118c0528523141e27b42ba4a1581fa216c46e82230502165c3a3898d14020a8c50a4c1185f60f12607c157021a1122062c0910189302e0f681ac97e31a0c11c478387da1e0a4cec3ad1091059e4ce823881fb059c5b382a917e203f42e94bff87a622225fec9c7079d258e2008a9914ee111a3d1c401153119ce0438b5e83ab2714360416783aa059c20d884c82cf075415487bf0f02174c3b587690ee21a0c3058c0b109a088c14082a90d2e09bc07680e904da2934574823903e2059c0e9896285130fb43d141d5844607543f587ad1166106c15482810ba61dac3b487710d061a5c3058ae904720a24136826f18160b440b980e901da083c4b141d58ce603342f381d517fe1dac3b487710d06182c5fe82a918130a045ca4bfd8d2e088c3f187a505520a0416982d104722ba4137826d0512055c107809302e6258e05286350cde17c45d281ba8c3f2d9c2e941d5819a19cc0ea87710c16302a0a7c44d1742053c30d41d58bce0aa411185d30ba225e420d84270fa6202c457828118162ff429a86a70c3e1a0c32781d5047202840784673819a19cc2d785e88ce72ffc339841b01f919ce604885711b6258c33988c692c7215c6078963173e22f2607c5ed0199300e2018c02981b233c22988bc98170aa41408b46981326a45ff4c0787a60eb45278109089923de47b8596980b0ea426d856e980703a41fa4c01889a0d742244bff96ce1fa25fec22305022d1c13786970d492ebe0188329175e0caa5fdc28104dd2e16012801f170a1f2a5fcc5030b8d28161b185f68517140c23d41d584460a2c50240cd819a07544388bf790c610045fb87230ed12fde509886297eb25bc3b1860b17e51d4e27a8752971308a45c44bf385520d0a391c96512dd0d9e1b383b086870a1c5a342bb8ffa002439141d5819a0754065c85b051a2d6454c87570d2a088c15188b504de03a4076876115521abc3ae868d0d062ba4144823902e62d9c15d80cb04a50aee41387ef0f62029431a86390be217fc1a183f283eb0f5445341d5819a075442682b917e1075606682a917e207543ab8953132e22620eacbf110161f4c3ca81f503aa0aea5f8c40108362a644ba85d297df0e8417f832897db04c420f88e68d0f1a1c11c4bdd80121bb25dec6c506491a66004873c83eb088c14681f48a7f0f8c2cd41f596721d743ab86830d2a2ef20eac425084e088c1468a990b6a10240ea85f70c42239c38f81f50ba21dac3b486830d2e2f7413741f584460a3429f81f50a6a09b427b86990d061eba0eac22303a92fae3b08aa908910e9e20483a697d302441e44be7874211324d6c3eb1065034e008800f135a034a4c7c98f08952f96195880297c72ba41448be182e623ea5efc09707912f761118289047217fc049864f01e1)) (q (ReplayFast.packedGroup 6 0x25da21fc43f0b6e2b1e21e8439158d327e4bd8598887f1d743b1897d0c16166421f82d295f317444bc878703de239a390caf91105005600a801308e113de024872109ed32762cb89151421326e05780f48e031fd40048700993308841284c55867a315419c4c0f8a4a21a25fbcb8d04a2094c0c880bb10712fa6422886710d61dcc42e4b8d913a2e3443a4a3b8432186a30bc2db07890f0e036806b00de0f1401bc417101900a61f1859d0ea2182c0ac8a0b0e9e2aa43a289c50f6a01fc036806b0eee01bc16d80290dc620340ae841714762fa46078bf680530b6c1f1859d0e9e26140ac87b50eee034406b83c3016a0c7451d836105de1ac435b85f10c2e05d401b4007800e00a24b5c00712d5141e003850696ef001c5bb4b57800e2d5a5a8c00716a101ce003807280e3001c0384075800e01d2015c007005500b6003802c8f73001c3dc4905800e2412288c0070a2113fe00384fe93eb001c4fa4513800e144a492c00712490176003805c91e3001c4784c9786e60bda64ac42b0b9d0da61b48350992713a44944c8f800e323a648c11701e92c161108b050b2d30fe1be8c3e8e7b001c172839f005a009c1e8831f0e79323e291852d0f721bf2646c0af0489322e21084468b7b0a542de438787960e1c1e448fb82f605d447d4c8981760342643c5550bb532162158a3297df105c1e24b9b842a05ec0d44b2785d2115423747b3882e2fa23d5c42b07911e4e21585d28f1f105c1e44787824604942e9477f84360a5458b477985a21dd62da876592ca1a9239ec3350e6d125e0fb84968c2b05a40af8236892f07ac1684019812223ea00bc68d138e125a006c5e71325001e003878700320912003c0070f660abc00686150e7a1dc430580168e7b1e4c00389d10f6518563c980070f66104e34681458ed62742006c793001a1dfc0a28afd07d61eaa0a2c0070f661e4c3b2874481c7086c00dc3ad0aed001e003800d0efe0fac00d405187d6037200bc00d0efe08840288019002e094c05880e301b904ee1488b9a826f0a4411b813583ae0b42003c23304ba04ec1508135000e1e4c39e83d50b321d144e283c9082e1b9a09ac007026e1ba4006877f00a2006400b80b101b6056c09a827a82771e4c003873d07aa16643a8860b0e8a23d4006877f044208cc0288019002e094c058825d01b6038e0a4815b027204d407141378f2600343bf82210ef21dd400382a3050204dc1e883eb07d21cf43c78599158e1d1c3a687450ea2055c0a8898d0d8a23d43058ae904722d9412982d10122068c59380a50c6a18e4312861500662fba09bc0070f26006c39e83d5026d006e006877f00a2006400b801b0bc204ec06e80c7028a050c2ee413785020a8c006877f0032005c2cc8ac70e8a052447a813701b9038e003841301c50d661ac803299070e1c2434c8194de1a9261dc20d058d2f9e14a82af04421dac3b886830d1a182c11b825117c3068c5adc29505a12c8611082ad0186094a566c17917c12b1e2cc897b05a510ce21982ff0789280e0a480dc88270a8c50141cb8a4e174209bc221000e02c4063813d04a6050c15180e384f61ba202ac0df01c604dc0634053958e27e2006c007001a1cf41f1859b0e8a271400386e70f26105c5a5400d80aa0ab4155800700a61cfc14a801b07a20f9c3c9878f001a1d744fc80070f81028620f8be6801b02ec11087790eea0034341868d138e028411b82551876057c2fa8bed11ce0bfc5ae4055800e014c39f829502b2088416986a70d1a24243c94053800e1d040ac822100a6014400383d701761b9c20b8acd07921ecc37289c70bc2192c37b825305420a8c2ee85db0dd20e745ad843704fe01dc0e584c91642170200dc05100aa104c00d4b2b83220c0c5954c7f82ce16d215fc6b105dd04be15f8253025e174a63ec4f3176631ee1b085b294b30a6c52c4c79857e02dc1294c778836174c1fa82a101ca09ea34ec5ff0d3931d606183c895930f7c5644c738b2e18cc3a24c71882a177a5e0c2a71781268629989a098df0b5c08382d098db05dc2fc4c6b84262cd42b84c69882e293a633c17f052208da632c2af04a1316e0be8a2d945a165a09dc13b18b6056a631c45508ae17c2630c21b03511e5e10d879698bf13a40054c5d8c661d5a62dc1390bb904ee09d815a944705fc51145078a0e141402e4c598322116c12a80c10bf1315e1e58ab39566122a166c19101760c0c0188b090dc21b9433486470c9606b406a82cd04ad31561c7831698a70c2418588e898a313ec23b4c4f87ae107c5ae4c4d8176210a579c221052a2bca625c2870ee531262b7894b0b2d311e14a817d161d1a0615782210d0223aa622ca351887262c3954c2988a630a456841538532054c16c4c4184a630f41568624961f1b6c341899f88da1cc62c7823686ab0d5417746bf985211aa1a9c29b09ea16d2186c457044a1b52123c4e908a214b41a985d1048e121c3878a4512ca1cb42da82c90ae1091e29683530ba21144186872d148a2c3c123865086370094620430d8a5a0d4c2e78387063600942e88c43026211442748c270ade18bc35f830d08d61c243af843b0b650c361c382db08420c321a9c52d08a213a43b587690eda1b6c522896515d624a4235899f161e0d4c2d985b5184e07740af8361021e188432d88eb03010c6e296845109d2) (ReplayFast.packedGroup 6 0xbf4414810b103a00a4412851f062d23961508c710891147e036806b00de2024546880d082e27542008a6710410f0e16982d903da087218bc51f0052209440c84df05da2054228808f011201bc1e18805062e11aa1e1c029104a2064176881500da01ac03783e110122034181840107861b744b28ab4862f0b9418b833482170bb4037831705da2054014882509d21144235810b0ace17bc40482e500da01ac0378a5b0ff20f5c0478089047e168419b82cd1009042e0858821005220941f188e5074301b4035806f0741042e17e882905da20542288029104a13a423582e508ca023c04487f904360644085880507ce0cf419a8a5505f2148c24585db0e2e0a843058c1a805300a450d882094b732ec15d4a1b85fa20a402588fe80530bb440a83e30b2a1d144e2804b08a227ec494846b078600a440442ed85da20841f1806d00d601bc67b853f0e8a271450d88088ac7088412a43e582de0672176c2ed100a119417e882900da013402784a50ac60f9c2d385e10a420f942aa84cd0922337c0e443e585fa20a41768805094a0f9c2d385e1104a023c044833d05ca158c40e806d00d601bc40c8453196e0e86200880c85db0e841f2881d0ff2042e0ac83ad07c201fc3bb8031043633c40d6866b0cd2199c4c286c70d521cb406b8bb90652283c60d85790aee042c17681e103f60c6a1f2c3e50ff126de14b85b487cb26dc17e88290ac620841f2874f130a1d34334874712ca05642f188250a9a0f841d080311736035406b81ab012205f452d896f156a200466f881894b701fc3bb8409081617fc31c80a6936f0bf4414854d05fa20a4035806f086e17622b1c5e514b50e864db880507c2061c530849909220be42b184a10ff220840c4818d0062166c3a6874f0d8a2614194832707420ba45d587b500fe1ddc05b80b311d1158e0c38a61092226dc232856309652b9622b815f08d927ae3da807f0a8f328c2a34563903a27ac39689b7195e0bf441484d50ac62b944124caf8ff22b5440249eb936e20141d6818714c2126417c83e113d5298617e8829136e2014291854d0aaa207440c83ad09ae15bc530872c954717044124a6187c201b4035806f138e202405d8a1b8f1e20324dbc18719ee26dc348864b0cee1d4429f8821094a202424a83d719f126de17e8829030e26dc40e808f011232bc2c78aa310420f8c2ce87470e8a262c4e28cf90932155440c8a1b14c2327267cc2f907962022551c2fd105226dc40e808f011212944048491092a0f5c2aa82f910320f2c26b86dd13162a8c23582e5067932be0c382fd105226dc40e8253054232bc41083e30b3a1d144e28cf90b3a1d144e287471316023c044881914363274172833505f20f0e1e18808995f0bf441489b7103a023c04483e7094a169c19e84910bc20b942aa87f9104a206410d84e908a611ac6218cae99f315542ef8499082a0be45ae8808936f15344db4cf78176202267ac5430ba207dc52e42f785ee0f02678c03102b2086c1d6844d0dee1be4333869315d606bc5dc8469143933be1f58c1899c3076c0f082d8968b076410e4a5d88a2122251ec9a90ba1158e274881d0942158a4d3c40115690bf63fc89a70b1a205417e882119c2165a4d2c4ed0c311636157845103222c1c24442fd934e0bf4157858d147a20722c6c08f011a297425085e7001a15242c6851f1032135422989a4947b1fe44d382fd00960abc2e384d51689269e17e8a3d0ed625f42cb8821134e33bc40a49a78a5a20742f389a699df0bf43fc8a3d0ed625f42cb88210ee2182c3b68aeb0db6148c02582af0f6a01fc3bb8a5d103a086c299853513f631bc16b82d1154e28740a883ab0ce618940ee86b1162133b627e85c6947b01ac036806f19e90bf63fc82af0b96023c046806d00d601bc4128cf119de13a426f881d103233b42c385890bd2167c25085a1095a20544028451032228f42a0854305fa1dac67acce910190bf615787b50116022403f87770d1a29146328257091608ac11680b105fa03842fc87f5016e18a251ec4a1147a2052679c527168933be035806d00de33bc4124b45968a28d2678c82509aa01ac036806f19df26fc4064a8582fa088414a8a8511d533b629185490ba220543b58ceb88a21c460c88710937f10044df8ce98836272a673c10905a533963ad847a8ffb027c11c80ad0ff9338e14a8221047133863a2895313c1337e037804f06a2248c3714cdd86060f2a66dc5d319b304b41e44a3b842628ea66bc4f1043215c252dc08f011a153452d45a9893a16a215ec535057a17425edc38b17b525ce4e2895312e5270601889c091cb13a44724cd5850e16d2669c29705a10df61be838b0add334610d82d892ef11644bb4ccf8966123a666c1db05a1332e26f846c9993088415d4cc784421b52662c4e91039330e1f984b70b9d330636b83ae996f13a465b846a997f1c2465ec74d0b2d2a8e40c851f154532ee53187f899731d941694a3d960e28f2548c08f011a135426f8a90996f1c243af85b2996b0914320809f01ad295640a856714a932ce36a868b121132c65ba8792995f148c2aa857109b22062656c22b03123192655c3fd149d32a618b833a994f135c25e4ca5838e1342651c62f0e4d0e2621085cf078a0e241874ca1938a0f1255cc259007125de1ed8ab882070fec1f981290206)))) (q (q (q (ReplayFast.packedGroup 6 0x2412288c0290a2113fe01484fe93eb00a44fa45138052144a492c02912490176014805c91e300a44784b7384fa09e409f8c9091f3064447c859696bf22cc3c988de967b00a401b8009005a124a58bc41713f92bce1ee859c95d3088c6394ac588a6332a34cc0290d312ac615788d886671d9466a40398052129419b833307da00e2551c02911e21332550c02917b92a4658a856e951f051c59e4959832211440be846f0e061c2c47a866d12b209440d482c9046d2a361e989fc950717545238a5c94fb0abc2ea46e9805200243744a75805217142088b7694c30e4c1a84a5b8aba177a52ac4d910d128be24d8490944701e403d82c69443099c1fa474384321d0a506c3a50add197632e865493df0a5c10c82d08e87186430e86250cb21d0c63549eb88a628621c6c02900710d9e1c6836693532bac2b8497792ea272a4b1c24710d5078e0f1821e92b7026c07748fb82a219ca414c5370b191c964a986af0ba6173c1f981fb070a1c92412c22910b9208662e85b28ffb21fc43c88470ffa21ea40ec87902fa211a40cc85d050e2fa240ac87f09d221e2003c029000d2046228846a901321ac6078866900b08342af48018052002439f420b841600de01480368ffb13a457942cd87b60b3207ec23301f91fe62718a228feb172c065477789d22c5a37ec01311f51b8e0128c5281fb172c07e464580462e8a313c52512ed180e3ce8bac8be7114c65340a187a60282287c50f1589161e16f8b728a7f0b8c5bc43558a6e17420e4c087187d023e2aa8498811b0b741aa407f840a0722037c02900121bf2036c9ef009b00a400487b8806f00240154029806e2014014881100da12ac254849f10421fe440e88150436165c026874c80db00dc402802913062042035c98d15d101365758a9509aa14fc3138570806f00a4408804d0be600dc0b68820809f0a545364037806e2022025c40112dd00de0258593009a17cc047808d006e20a42f485890a4626a4301403787be165c3a68745121a2714027804d0052204404685f3011e161c24d881500da01ac037803713f9013e517804c809701342f9804a809b013403f8819103a0eb432288090dc60f4c036806b00de013c1db83bb101220341a885c7048a105c65288250576258c400407f809a207403f88250097012c2e346c382a22832026c81d09aa013441083df0d861fe2026c53f009a013c28e87f50bc2206426a881d075a1dda3fac04b009a013c29f85c50a391dde3bb880880ff136403f47b5883610042234777903a1ed441446458c8a1dda3dac527150618fa3bbc029154119163228821101200a440884a7103a1fe424e88150eee20a4025804d009e11ec29f88ff0a391dde18183ad07a610842968ca114e91916322802910221fe424d881d10120f4c23d84d50d8727a456a46458b260c6432284b08a7f00a440884d50a0614fa322c5f3005211ec40845f38052204426a850d0a7d15961ef859c8a7f01fc412451f850e1e5a1d0c28d0b690bb61578c98821707740ec81a880ff01fc41085970e8e2594085407f80fe0ed401488110ff20bb440a849d08f10bf60c3895a85db202401488110aca201417687f507c200c418182fd103a0eb4361851e85fb20240148811094e1594402830305da1fd4018808f011a05641d088290bca162c2918a8f090e1c544c282fc8743056418183e10842328437983a10891147e1d6872d154d01fe3fc82ed0fea00a44088565100a147c253881d075a0f84018807f0eee14fa28fc0291022159440287f905da1fd41f0803100fe1ddc28f881d075a14fe0ac821b154e1cb439987350cce1a4c554860b035a06bc5dc8329089e113416c82d702a607dc0ee83610635147e55e88290ff200a44088565100a1fd4018815905fa18f44a98b6713950bf601488110aca20141f08cf701a90bb6036806b00de29f41f582bb11d60a543ae8683144208843fe40898be61caa014c06d00d601bc17e882900521fd4044851f05da17844128a7d0a7d16965758aa68a3f012c26a85a50a3e2a8a2d2c08905fa20a42f085e5198a2092045c3d50f1d022632285a50ff2208432285970e8e263401487f501160224035822102fa08ec04f80c701b5191641082fd10520bb432285970e8a23d42f1881d009627ac4008229054609443fc87510c161d3457587b500fe1ddc3cb821b031a0a0c1428a070b8e2d7c55849eb84c2208417e882905da19142cb87510c161d343348aeb0bc62074232804b00521ed403f804d009e29543fc85c70436135428d85790ae2287425a837f0756281c52d89eb0c4a064430780350359296e17e882905da19142f1881d04361d44305874d0cd216bc03f8777055606341688c6f17361a7634e829e94ab08cc12e4a218116022403580c701b91916322882500da01ac03782bb052a20843fc8a1b82fa2c12384c1c709990bb617687090c8b00a43224709904a147c036806b00de14fe15d8a850ff10c5e1518a2085db012c2e2402985da0c5c412851f00521c243af810a8a3f0bf441484e91522207218bc04b0b8a0bb601487090e9a0bf441482ed0bc214fc41042ed80521c243af874d05fa20a4412853f1042179440e84e902170e842d9402985fa20a40148825062e0bb440a84510216207450d85e510420f8c4a684df0a3e206250dc82505fa20a4548846c862f) (ReplayFast.packedGroup 6 0x217269cc8b710a21e7c4334d3783222bea69ac5b7050e27e442e4d33850e0a5442e4d3181962212697c0bb1711250e4a18bb89a5b13642b84a5594aa21aa695c2a3110934a644e8a2b107109ce44f8a2b107509766688850837709cc13781f30375036e12e80da971b0c0c38247b990ea0a8c5c6419b96ae0602026c04d03361ee2693c1bf09a1349645288c913fa2252412c2211049348e1ef88729a3305f44374aff9a3216dc55a8afe9a43348429685271185348646285371199347e210889e978b2f1444d4d1d8a96133254cc4d90a4a1dfa34dc2870d362a6240cc81910dd346e43a80bb105d083610685d89a2f0a0468b469b8d3609b268cc96f10f1345e44188c911ae1dcc42c4c778932332a502c3d51149185630a8a048feb1fd44414bd597aa21c25c6cb8d1095034e069877c97f731dc44a4bf384462fea4b0c9610f11207640e885c865b0cb418a47e997e61fa268ac8d10a6e2322689c19111f9284646088d314222362688c7d90b69343e441886f0f3e2162686c29510c92cae4628855112220f459588a097e727c45f94d098fb2342445f4d0b85820b0c0044d0991a2135c46b4a47909e22dc45c8355148e285a683c5d30ba2337c2968cf69a0b182c4b648e191c2224c1e988a29a0701ec03c82c49a0311642444cff917214dc45b4cfd917e232442c886f12b308844ac4cfb91be33e621088a499ef108444e4cdf91b2108445046278c4e229a31fc8cb113a214446188390c7e27c44b64ccd918a0c0c4484627912e236446988cb0c4e210a665caf51172116445b41f583ea2372485c90b04a1331610482c6827b04f406341ab82fa06aa4a8ca5d056f25442cb42b5856a0adc473453b831e14ec244473b80121cea65dc58903fe078a657c41707aa0f12653c5550bbd329610d89e886b3055c0ac835891f723ec16b49e987be27a450e4b9187fa27ea074c0e91721328e104819c993f02ac08d4c9189b21dfa622cad109ae311263bc85910821f9446b4c738d3609ba629c64901dd30fe0ac829511da0f0a607c29505a52fa6188832896b70cfc1f941e78b16160c0f3821e96af196430e474180121d024d4c4d913510a16142867295f30f8c64f896c86870a1c1a18b570d4919760af81f103a61972502c295092e0b4411b8137034619760cc865d03050066157848308b600620edc2950d4e1d743b58b5b05a623ac4fc81db15f204245024bdd89a61dec03f4bb585a2264411b4bad87ce12b455e4019852a08842e8876b0ed21dc4341868d12ca182c128825313f223ac09b82390c2a04341b1801896f3281c33945058a0a1274231849114c205bc2694b5792ca251a5aac241106525b610d8c1a8d9f1e7c228896c839b1244367849480db0734452806d10ea0a1c44c897f128d2ba64bf85b68773071400441cd80da21d40e6889b15d221842cb8745191a09141dc85c711e2227c22982290c652ba61408bb5109528ce22c8c72839b01b443a80f310c20edc281889f039a070c44e41cd876e146403688750e8207340b881870b2e1d1447a8afa839b05bc0e6807b16aa175e24c8491093e0c520e1c45915d103ce646896b076d01b62cb87470e8a1b4c4a985d7113601b407981c2922f09f4218c13f01e9070e45388990862070c45244318a1a0eda0e1c40118ed03ce03685d71136165c3a386d30e822264218891700ba28cc13c827b0386039408b80f3175a002445285510bbe105420083f49467175c44d806d08621d0448b805d0b2e1d1415082c3058200242a888f50e8228cc0e3816f113e323443082210c661164517889c946709f40b88115030e28ca218c05900b62d5a036c5970e8e259444c806d114a2f742184a33848a3264430491780ae06f413c827d058603d2218c7410b2e1d1c4b285d711362284218806d114a11ec17a83bb122e227c26c88eb16f1245e0e384cd194a155c1a8406d886222842eb889b0b2e1d345758a33076e13542818be9122e227c1d685230a4a09f413c8887113a04fc160849f00d90ede23d83b70b8d2fa626a8ba3954e212a519c741038e06f40b7889f120a171c26a89170a46149444e8491093e212c56a8886922f15c410d884a886322842cb874512a6229c218889f16ce28ca480c3450c3510c645388991142175c44d85970e8a254c3a686690e8e25943a088070f9e1e440e38901054217444bc85d30a4614b429a84311246133444e862509aa141c281850501f6229453085b50b66126420281870c32042c4254901963a1d022ebc5d7114e2e8c2cb874512a609e4150861e8baf240445285d70e87178c4fa45d7920222945d1874111421d0c26a84d7113e13346528557122e175c13c4743974609e45d18901114a165c3a288f50e9a2bac3a386d313160b043a082c300120ddc45084651132201c3e7879116e609f42e385c501ca03d458685d701f6248c19f83f907f60ffc21d841d154e1d0c2bc49019746165c3a389650e822404450827d04f204fc07a811511da2de2480cbe90aa2154c480800897d322644d3889f099a2f7626a8b22975b178c2e24ba38e82071c44f84530b2e1d1431985930442218412fc23f04be09125bcc24510c12dde0f08ccc826b077409a4ab981ea017409f81bd04f100a60148ab892d700a44b545078052141a5abc02916ad2d460148b50801300a400449058052)) (q (ReplayFast.packedGroup 6 0x20f271ac151147524562ca8915102138ce46b8a3510b138c63cb884895c3135c5704e2f943a217a1acc359065138b646788bd09be236a715cca510a538a60ab82d29b4f0a8c6d3896c933b15bc51a899c9c4f17945c74e219c42235a712c54d1235388e4358de5852a37920b3c2950b7a08840b34dd18ebe2bac4628aa710a102861d686f50e560284226844f143a108c6e846e985461ba2710c83d114221fc70fcda718253876549844c9b3b0f4c18183ad1b39386e66a85bd10b9303e60b84d294ff23cc41e88cd14fe0b3442a470d8e1a038a4c0c2531302303a69ccd3910f5386614a8236926b12ac49a4e1786062c223f2c3d70fc92cf62508b3c992321fc423887d1106324442e4e1589aa11d46844b3d8a9a2cf2709c859112a33c4420428984b20a2252dc2c114b5384658a8aa694131a345044e0f87320e742474203840608042484207840a081c2484ac390ca226c56188369c1b229c4388ac3108537c66f888be9b47368c4504e0b9122149c4474e09978e230224ac1bd04f900ae015802d0929351e45f88d710b2351c4374e0784422192105c4950416123a702c3970726123a1cdc49107361252701c459097d380646488df10de21646cd82211bff06445254b7584422dd26fec1910a5a292a4bac5d312ea16d26f2c2211bc937ee45288c9112a2104166885892c7219c438886f12c62192290c05900ae14826fcc7a10fbe205c30d4df78f321f5c407861a9b1b29244e5458d911622346c6858d109137d626f886886df0cec19c836f07650d661ac844c9be721cc07188469be3234443788d7188a21626f7c8cd111e20ec67888529bdb23144288deb89ae28d26f4cda110d5379e3868d129497292c2e84de582ce16da6f1c765141d33466c48cd09bc3291c4604ddd8a4a377228ec05900ae14726efc05712493776689870d1469376e14886729bb30a545cb4dd78556084c16b4dd5875a28ec2bb4cdd8612337201ac60f0c3200d40bc81ae8fcb0c0c3f24da58182158a00cc221003236926e9c2210ca1374620584091475373e58a85bc82ab05542244b4d82a2113253fc525075a29fc5a64dcd842615c26e5c0250042008c62b4dc98ba60a8458e4da584420abc6d2460182b236143008c889b8f1c3c3824dc5906e370e5158a411b09370651a870d14a12ef637082e5177936fe460850311a5006600c8c6483fb237c0fe88d69b7b290456149278b16249c2c24b939456210a39bc0090e6d05de536823902ee2e4a6ddc3710765365e276817f1251316622e8c589a0f172c6834cf389ae33ca678c3e119e10d6604183589ae7159c6cb490b84a6030c060890a87130f541c4401980460062588c01516212e360138d729573163c5c6469b84461a6a07bcab901ed272618589c886b3003c1ac453b88b214ea6cbc47f1b2d2c5e1e98b169b730e6418a41938bee186447381930be136de0eb81df141611042bc4db58106021416c4db38846054422441938a62064c2444db18a62125c2444daf8a5e239a16ac21d05a936b604981ba9a6b317469a4dab921e12326d4c4d50add1e0e12c87829b4f26046c2c2291b09369632881da97e32fc40ed4991932234e26d1c89b10c2212c622889e9b43219426b88689b3f28d44224d9d99421ca42bb47678ece326268bcd171105366e46b852d11bd36661ba85209ae700b403a8d729b2f348429288d29b2b00240054d93952216ca6c8c9811a6d0156056825907d601526c7ca4904ad14de4538537113d36364478537112d33fe67f88c09b1702ec12a4c7384520a1c66a82a318e5146628c847a9213227c484883a9b13056441d4d87913a14944504d85854624226b2c3611ac9360e432845110cd360603c80770abd1fb622c87ec9aff11443194d7d8b6616dc143881498bf002462f86f08d5b13f43564d6d902635b44014d7b80121bc2125c48b049618ca6bbcd77113d35e64278d3710f135de41d8d7582b23222687cd0f117d1e6e14a82210f3507ae4868aeb0a6229740f5857088e30b942384d7387660cd26b8c1ff0b112556237895514d90f0e0438083089d042608483c29adb021c040880706060ca236bc6d71ad935be3c3844a890f150418584869adb239c1d781510895238e3a988e3136d27fe4ff85969ad700d40d74d698106021416b437b86f6121a0fbcbcb0ba207b40fb81a8936f13d44db4d67884a109c47385f708160a642db418f831e150c52e4d6586c611aa673c7510c161d1c4b2829919ce16da63dc965131613cc63d881099a70094011848a842b08546694d63881213cc2d94d6182fa2b126afca51109d35764668a3f0add337622d84868e9325943a483a095970f641818acb19b9356e146822304d9302e0c78c0a9a3f0abc46e4b29965227e25c6c22110be2e344224cf7912a0c0c4524a178322285c110890f18c90d564a9897119ee0d5468f4d5997ce27426abc29510d9036e01d80da9aab212c44e889f032234026a9c873109234dc4464d51854621e26a7c5e515ed35362f2854b0bb5352e69085ce9437233c45c88691436214a6a4c399073a126231fc8cb118a0abc31f4d199a3221626a3c2211851351614a8b2e99a3233466888529a87071c13f4a47855e291a6a0c89d109620a444f4d3f828a21d269ec52d0b1934ee5248c9896572244450886b107a0f6c59547fd8ffa) (ReplayFast.packedGroup 6 0x27d21d9c73b0faa137c34082ba81a31084068432381c21cec3a083230bce20044e8800901c21cec0138aa100aa2f9c15d432387d6264c037845107d61d044c9806f0606038439d82af13b62a8415d81910e0a243c64c40e18012179407089f50e7d038640680090e82001c0708d7b094e2af41f587c10e02046620b8a9e81c32cf4037800908a21bb459e806f00121d041818027059a1c14380870f00aa332436a400d832202ec70b8a410ac5001e07087010232365400483d107661d04003873b167a2eb42f28abd13b601bc39b84a715420aec0c883030de226640be84510e1e1c5c4c5866d08de0c8c0d5400780120f441d9874101c21c0408c8d95005a009c003825905762a841e98737095a0ce417282f30de2356408c8d9507660f44004873f12b20034037415b855e08845f8411982321cdc1e987408233159c1d983d1001200b40138007023216841b741198ace0ecc1e88009126a2e0c3788aa100de114408c880118be20343e08b23196e1d7c39e85a4823304641e883b3170601bc0048007126a1bc42288aa10e8210dc1eb8ad70e02148c12c82bb043605f448c411987a20ecc5c1806f1542002449a81190de1001e00380e10e01046669e873a81c30f5c3a0400787a20024013800701c2037c08c815a88fb10ac52643b38d3200243e2433785e60cdc254850d08f90cde17983370a2e11ea19bc07500e201cc1798741001600b4350802700fa0ecc5c6833707a20f9c1f4849f0d321c040378aa1101a16743a68745121a2714657878f12620c2405a80b90c8a23f414587388e43015c0e08aa28b17281c6eb8ddb05b1124e39082291105016e493805b03cd1216150896c842f137410b433386662d821d8c8751a361a343b58996865f0d1c29c84bc8407055c08082d88403398c3f2401b84360eb40188159089e1bdc37c86670d262bac51c8329090a006a059c421159d02a63ea823f04b202a420a8e25108608040ac83d7017602ca02dc3b100b6087a100c7d5114d02a63ea8201114e080444c84a10a1e02a411f825904020cbc2a685e5164613542c2849313aa321c7078203028e1d02249c5af12e2227a197cabd07a21d845548a5684031f5411f8259015212844bb88430bca2af42a683d1065e1d743b089c715520f1422382f9073e124c0f382010b150cbe11f82590faa210c41a854d09422af42f2850f106e02a455a8b23107613544ea8bb10b060cbc6dc497787ae02a428784a102b2112437a89650dee271c1eb85af16ba399417c85b3176239b23eac23f04b2143c5b487d51136034441b47d58b9608fc12c80a9094225dc55a89cb0ed61dbc320868d15521f542a48491030e2afc6958d1a957f08fc12c84a1157d1f566c4889f0faa20ea55fc245013e02bc55f8b5896e3399441b4b59913e20ec1eb8d7696a306d41364b1b94c2132a55fcbb10a922d44016497191362ad4452492996b2237a289c8a508022262054c3fd0942144c0548e27157a15345d6825907a208541e8859308022bc441a884d113200c40ac80bb01aa18f44e2891b082a28aa10ac84110b222cc44a88a502b2399401880bb186902a61fe85130152306412c8215034b21040d288588c47254c67441a591be05641578cfb114a25c41eb80bb132e1a8c31e876b05ae035434681a504ad08560548c1904b210045b388b5113220d4068c2af0ba60f5c55f876a81530ff428983d107d60f9c58d83eb07a202a4453884312520564059c0d1048902a623f840908160f9c1f583d104660abc05488070f9e1e4442589ad110e00c4311843b084a02cc353875d042a306c1078d66816700c40ac86410d1a1a4c06a8cad06522ee45d780b305b62dc2311c1590ba632d43b540a9855e2744210876b0ede1dc4320868d138e2aa430580d3170228ac41587bb106232b410a8c110c3a18dc2fc80a9045a03045ef86229637210442c88df19f6229444a82af02b200c405d89711635144e2f385c9191a144a737c27d04f204fc61d4d2b855e34aa68dcb651a36095a544ca8911bd39b645488b309be22b26efc7cd1131143e2508ddf0a1e39ae646805c94af295c419454f9cae153c7264e69850e16e2733c20707c928264e582af14121daa732c0bb07ae1e3a4d2c4eb1349398e36089c5162d31360be84e9161d24a61f58c4d114d0556201815483af24a42b88ae503ae068c0cd4e6188c21b525f8c29517e123be54088ee929b11444a64919832224645284c33916a2d9c2008a9e81a3027c45a80d118661e3a640c295043632041684be1852a0abc4fc81db0ec61a0c346860b046e2f846324e5f8d1a076a72ec0cd10bd1f2628087c90b09396e1cf8aa68e73002439c4e5987b216524efc9df04a115762ae85d8849f0a8c12749ed93da25b25f9c69717e51c363868a509caf126c2474e55911a394e071885094bb14c452e4c3d832206b21c3c61d0c3217e41c380c1187923ee63788fa9ca3086426e857094bb065c52e43878c4a17c4060838698eb108c63a4e4f980a3752185c309061624441e44d6b843635aa726c49d0415392e6218a1c9c6b0eb417f8a1d1c6a1132724c7fb184a1fda723c4e910d5391642c84e910a9390e507882e9a2322fc4cd88c8923b12f448e8d109c830d841ad84469c7f234422988be9c7b141c23b4e3b91e2171a71cc30319421b0271bc8a11b0a))) (q (q (ReplayFast.packedGroup 6 0x15662ab8559000d27d620d8b1e92030d1c48049f1914220cc678884a9393321c36f8977828e25c603e843692b30f84417494586062acc4fe45918cda164218ec68f121a19a4345898b08a20644382817d03560c744a2493f9116217c439884901662232493c8851b86210a48bc2a910ed24465ec886491fb176c0a385d88aa7001c21b8553123523be442822310e120360a385da900333a4456418b904a1a0c0c58d388fab086c7174115848a09f408a804c8f9b214c26f884e850b0a94153828305091f161548a1313e2306a304c60900391f06634872f01c51ed62f081e88f5720bc423801b10e51d060a384368e7f243c680473d8bc21cee2ee85db1b020e761ce84368e730a842ed4737948239920b6c4fb02d91c4620b8dc28e0323bc07146f191be22d44948b2314ee31a2376c465096a169c23b8dbf09f617aa374c5ad0b5612b42f546e787ae30ca367c0d501ae0244053437b8a5e0dec2b742eb8bea0bac2fb46a1899a0e5c268436d899a134c1b683508d332dd44e546818bb2176c57b8147000d18fe649899518c1189e1e283cb082e1f3206fc3eb01bd00b655384d50059047e08f8b1683af365c27681d6858f09f413c813f058d179e2968c948b4b0dac53045a3927e2dea2d0c6770f1d163658685c28ac30b0c16080068abf1cbc223401d875a00722a7c4010a2f30bc59144c788b61b521d9c8430a4e20ea1cdc007033a3522191c5550646023a03ac36d14c20eca039c49107361582038c07100ea01cc00343b3898e123a1b9c87b1b0a20e21b8c8a50a2620cc430884b13f21d946ec436f915e2284435883d11ae0f5c20b815908022fac4fc433b8e8a254c3a386d319850cde2c9825e864f1e4c49987aa864701fc26942c989720fca15dc0210046158a105c5cf03f6174a102c3d5089106f633486c514722d0c193418b8d1a19442288d7881eb226c6e2887880fb340c2ed839d0bb9015e41d83d7153d009e01385c700ae01be646896a80af015c01385c700fa03d40c581bd1cd601bc120837306e20e3411f85a1067906f603785c709aa179c2f08241037a2d9c11f85a1039a189c6f08ccb0c7e34846a08a7f0b1906f64788509015e0bda0c5c20502de2cec12280af11e103d603785a3047d01f603780270b8e179c2f08279047e09f409f80290b42168c73782c7198a01ec6dd84911952326c64b83c080af009c2e3805703ca0132013cb73120a06f4013406f8b8617145b981e51209009e03a807300e2009a026c91704f100de2748b22805b2f245dc401d82b20f8422740099116135c4474007801200b4550818b00de0c8c00580071af601341058523093e1cdc15d874d15d6038a003caa1001200b40c5806f006e0b2439d808f0e720c8c00584d708a6009c34c80070b361d1c4c5846d02f61d44305874d15d601f400e821b146a2a9c29588fb001200b40c5806f006e0b2439d808f054203d4374432385921cec00483230e861cfa191c0270d3200dc164873b001200b40c5806f000e153472b86f10b361d1c4b2808f101a269c39c42c9855e0aec3a28953132e1d0215dc0270d32001c2ce418b804e1a64003859b0e8e263400483230de2009c34c8aa1000e062c15d82210b3605f411b874d0e8a19a447a819119320b240d4418b804e097a096c74511ea06443a6890d0912163c12a8251025a116c246818b138a19a456580bb01821b8c2f88c2118150c8e1918801066e009c14a825f05750cde013869900121f0457443238012009c34c80070b3a1d144e283370e6e203458b874081eb002413d80f500ae2c9206fc259015a037a099c1910ba2292c3b5858f0e210386075814d054e10b405c8bf3026502ce11186ce80572b8c246402781c20024016802701661cdc015806f094a0cec1b7402b81661cdc0708009005a009c19180b30e6e0f9c00480b30e6e12ac3788451076611fc015843701c2145c39f85e115ae29d42af451780121bc4005802d004e1f0462f8d93163232da1d9c02b101a02cc39b843700120384005802d004e148c56b88010f820cec1b784ab0de2317c5508451164632dc3af82e515d6396c19a433b81660f9c39b402b81661cdc00480e100161cec015806f0a5a0024059873700560cec037402b894a00aa19dc7410e7610842e7876b148a1d0466e84210166002400386a100fa173c4e4876b138e0f2419d891109110cee39b80e1001200b401384511af612ac191c3e706dd02ce3a0800901c2002c003832300de0cec059873a86770024070800b064601bc1d684370e82001c4068417162e1b844e38aeb0dee111c1fe87c10e7e178456b85c10a4636a2191c0090dda0024070800b005a393437887410646203420b8cf086471c0419d83230e750cee19d83b305750c8e3a0842106450ece1108009005a393437880e1001600dc0478c290e710cee004802700a90c8e00480e10016323c2e7800901c22bbc00540e180121b9c00480e10e6e12b4013802d07ce2eb439d833b073e1d040038ce90ede2aa43da8c8b0e7e0ff42f385c481c3002437683b30e0200243a0802d064635ec2a7806f0606129c070873b055e064428b87050e2e192c64c82410575145e22c8c510e710ece004802d064635ec2a7806f0e820b34550432380121d04191870115420b3403784a1017603840168bb10e720ecc39f84a98bce) (ReplayFast.packedGroup 6 0x21dc43d887f081a21cc25788150bc2220c3fe840104821eaa40ac5a707d621d4100882e881b21fc43d887907ce20544178b7513b62e3442e8a7508192dd640a882f10fe21ec43c8847175e21dc2f08883006e1ff40c8875d0cce28e40178054902b21fc43d8879108e2ebc43b80c9176217844418037102a06445ba4bb190f621fc5c68847019221e443b819114ea220c01b881516eb18fc3af817b03d62dd25d7c879108e2ec443d819110ea221421087890ffe1a34522818f175e32b406180c10dc626625d8cd3f11092ebe43d8191110a34ac6c789ca971b21f4292887909ae2bcc4234b8384420abc6ff46ef88a22cf2206c87f110629dc423438b8c4a1bbc20641ef871607ba5bcc3ad143e15e41be81ef83de18925bac87704361e243e3882f006e1d7c3b1899f95d6182c553815316f1186e63d8cf50c3505fe276829102fe267a4b3c59712ce23b25b9c4270f0e1122330c661033115ae27684eb0ad6281c637861a96a3086c5038c6f11f618944d28aa6856b08a42fc85f50c520ad45a84b698bc2176a5b0c45112892d761d688d68327334c0c941d787a638e2050c3d30141011e02381d68f5712243d5491d896a24724c0c22113012d2e2c78c58956b0f5c55a437b88a20dea39ec4a90e792bce2288dc08dcf034437341078aaa041a197c459065d26d61ef89b4849f088c1274a0587ae35d2300c3d70c01141e2aa84ca89271a8408bc503114a046c46d811710822d4c5798745138a2d2a08bc5030236236c5028b531166229446488230f5a141c2ce874511ea27145f78d250616124c05583e905e60f0408b8b598e0e01c25a9c8b3082e22921b7c00b06dd2cae20b83ad18d21134200813c8fab002c41e46b9909a37f445541338266219a2dec2af11bd11ce2f5893485c3219c1708dd10b79050e58a8a1c827b0564420411b942a11cc28184fb09aa1f54005811b114a21844258513110e0eb46e78aa6823713ec281850708e61f54055803b09aa1ae402880b1027a050c595811b0eba20641fe8e1b1a2d050e09e8071018e050c6a14b2b938e1a346a983d30f1e21344558d3710ed1ae627d85030a0e11cc3ea800b09aa052408980710e0e206468b8d330b6a1d743af87630d1a271c575860b1aa6097458b86b88fab13543ea837111411f566fd87d51bf62d0c20b884d11560b3441a47d596562d0c1e98b190dba1b844b28aeb11d61f544224b43911220c45a0c40102330f5c08c40518156014258ccd29079227f405d883092b31ed4450434385460d0a3dac8a50ef7227443a8c4b10951d6e71888728d730eb4553884c8913256443941fd99f607f44524473991a141a191c417115d041e3bd832280731ae4187402b820e043c102400b915e002c120886b07d61ed44488039118a2d0436e89c712ca1dac67488d90b4e17844e688d68017002c120886b0f6a224401c88c510aa12bc2398489119a00ac3488677168100ae46281910442224440d87e30f4a326415682ab11420c0c1e98417128a00ac62c85230c520ddc3ad448990aa2314110889111420c0c22c8c1f1b8d002e1f58b4311ae090401c88c50912002c2858b190781142e20789050a16349c0df86a106a12d0e120886b0f6a224401c88c515be22bc4fc875d138e2d0658b88a096772ff43b54b25982e325c2654b1f832206aa56fc401115d1ed63da88af0802215450a88bb0f6a037c58f4ab19cbe326206ec22101b9274e52489068f6b1ed445049b9827626e45cd47b591ae2c7c1198039118a1ed453a84888f6b088401c88c50f6a22ec22885e111b22ac465888ae8f6b00e446287b510aa2ac446c8cdf032234ec2e9460d95be0bcc2df896b082702ac1e04039964a183445d803911b2088445089d3030e104c63249d3893a260c0e6460d8072337c42a817d11b2228406487e30f4a0884558860d052622bc6748cb114121dac22a845701821a0c2f889d304752c660558e3a8c1b05f4536860d0cfd29ae2298b3c81bb05f458c40398072037446b8a6b00722f0c01d8a871176215416088cd08a62cec59ec22102fa2f3a160c555190e1b7c4e488fd05820e6c21b839512452cee02a886a81bb00e406e8a8787d624e206ec8af080222ec06e825910aa037c43540dd93ba00e62f083eb115e235c20088a110aa03743ae87610d06271c554803907a62244144886b052a29b40be8a15117500e620088a1082e1e3c1e280b105f200e206ec9f9163d00e642a8449088e05241cf80dd007600e414482f310d622ec06fc29504422a1a06ec0dd01be027c7114b2590d60a2401d8054963f09044354b1983b60a545a04b0d8d621adc337862500921b4420e8c028dd30f9c3744aef82ae1132571c2af10e12b3e5a9885a839721f443f884710e6149c57781ca95970f9c5c14909913e20ec39b89088abb17742ad855d15830b0c0034ab595821132242c84d004e218c55f88a915a21c2c30585e1156a20d46228523090a176a55fc5e113ed2ad6426802710c62f0c4448a6913ee22a2534c21b09ae392c56849f78b8a27dc48241e983d220d2244c4a910d621544668221183e064450b84590d161c3c46c8907091217845344ab3911e038c42941a184120682550c4a7157904ce23f884510e22f5c1578132953f08845f04a7f84420abc5da4a7791da0a54626875c9483235c420801d1129)) (q (ReplayFast.packedGroup 6 0x332c65b82e5102e1e843ef819109160be4553821b16a206b41cf82a1005e176c2cf8334958312ac68484a51566149429588b710a222ac01b875d0ebe1d8c36d8aeb0c162b140bd88510fb61e7410d8aa7140e19cc0ab829904b92ace46488d70a4a2342556c49d08e90a6e29385f283ab0a6c0ea8730950303941fc4001814a00046d64a7d85e612ac1f3838e885f14cc217857a877f0914208896b077e11ea501c4ed08d91cfe39f8d3693c72714732463f90c616ac436882d10c202ec1ee8aad0f1d16ae12d85ab10c220b43d3885f0c7e389c431886b082e05644cfc3ad156918fe41680d110e116ae422886704b620b450189e307ce21940c887850f8616b42d584ad10d6086c69e88710bc2218c43780370c7e13a43af876302f607ac4cf49e3908a219c4f1882c9407219c416878b13c7217c1668860921f1c840e08e6e902b243c48341338b9604ca278c8530436223c5598a1d0a5e14c427784f11bf11f6646f88c111b229dc42d47cd8eca147a3e3c5bd1c011d566f38d2c8e7314c46d7437386e61ee2382c18714851b0e5408c94897710042a784bb1041168e2a88ac10bb9160e4458849150a217a0f0c5af0b4638b40f08a890b061c14361873909be205c3ef89e3055e1f1c3aa80dd0f991f1e2d785a31c5a1c1412086c283c316bc2d18e2d03c21f1c5d687d88e0b16bc2d18e2d0fb207843e38bad14fa2a2205cc42d01720f221e1c29908162ba20f0c1e11029099e65c85b683c316bc7368a030606160c66583d317de1b8448687050f99048620b84010e8e1d143a78965138a2aa42db81e10da60f541e4802b040a0f0c36a83f50242026430c826718a52a762038b369407160c5014a4787b228622c1c5af0fb2160c2a68a890a460abc2e88a470eaa2f9c3e64a478b5e1f642d180a91c59160e2d785831512291c3618a7d81a22052523c5af0b4638b43ec8583151212844e187cd04b21d545f38a4693270fac4c948ff84b62e3a2c1c7d90b5e168c71684a109aa17942c18a93001a23fc3aa89d914fa1b0a549c5e50aba0e443404a7d9c3e205210ec21d05ad291e4e888148b472a4c13085af14fa16743a78aa90e8a27143a386d312ca291c73684010b6e0f0c0f08299102a105c3c7844907ea273c2d14a938b5e29f42ce874712ca2bfc2008e6c94fb0f5440a4a4789e6139445c49af88022ca41e248ff8b5e39b44d7823311fd26be11989ae940722dc26f88c2935f10043aa822304c2332c69a48ff8fb2128447f83eb157a032a47fc0cb04b6389a39cc5930f9a22dc0c885af1c5a22dc45c873911fe096449cce07183d1ce62d78e2d11fe1c3c34588b719961f6412c8d5f0eaa148c67f8c990bca1ce247fc5af1c5a1f6467785af13ba17945238a88905f08ac730481d89ce137c6fb4435886a336a40ac89f09be226a3e3c88f09be222a3aacdf510c91b0e41d84df106d0d7e223844906be1b0a2a0c9af0a82320a3a0c2af03b50e2e1ca8740839700740de86f8801b1d54423881510ba0e2c0e5800d1106037c50a8878801b00340e58acb108e12a42f0887f110a34ac10d860d15262072306cacb07d618320e5c873001a211c40a885d07d60e2c3c487ff0f8e072c44180df153e27e443c88850ebe127455e847715d621fc26a8ad4839721cc006884707d6205442e84a910fe072c44285e1127221e453482c110f9072e254887f10e6003450182af0396207424e83bc903b0abc42384a910fe086c40a885d104a1e243ff87c710f2207453f829110ee33a420d876d0ee22934575860b031a2d4240ac2410eab20bc1c58875023221da1c5c38b10fe12a43aa88828717205444288ff07160ffc43b48ff880621da40ac3fd10ee100447f88828717172c2b3800d102a21cc25283e70b4e17ac1c5882f01a221d21c5c00d0b960a24423885d104a34ac10d8a7d07162a4e1d2853315da26821c5c847043616bc3c487ff0f8e0e2c16b82d1087a0a442fb88e7031a29321c5c6a70d461a344a98c6519d206341c54a7d940e1a9c3468b2110e920561d68a03152629f454e881507a621d254ec00d075a211c55384d50f121ffc3e3821115ce21e253eca7d0de52a4e3948a7d92a633a443b4a03863210942998df30e52254c53e4815884e2d32108c3ad147637542bc85350c4a26920dec031042206f2206c9070b1e29421d8c4ab0a290036206887b001a0ec440a83e70f160bcc2558029071f0cf419c838f1b76145240aca93108d0ec643d8847001a21fc42e83b1110a1d9e2968b828763211c42e800d10fe21ec0c8840d10ee0ec42f088831a66086c20089471bca1d743b1809f0d1a182c50a85631c860b6401d80b107d6280a1d8c847104a21ec006887f0322103449a887310ea0c0c1d8887d08b2149456d8c9105421cf21d8c87f043624d4439887710ba24dc4418d330ece0a842ed852308021f02006c847081a21ec25383b10bca2eb455e8a9d10e60fac43a885d001a20ba1d8c847102a2174695888510f6064412083b0953b103443d8847126a2a4e43a887304820b3441748158952220c43d8847032222143c487ff0f8e34ac55847fd88021eaa244ca93162d10364238baf10ee21e420684a90bca220c200848907d6276c06f885c89132ebc43b840d0952220c2008bad10e621ec417848902b221d43d5c417153a2c5a206c847175e) (ReplayFast.packedGroup 6 0x148c02a82170ad6028444a8b53108204f44cf40a196860c6c291805502a6085c21c856b1686028420b8401154a015a053c0bb0c3a186431b86251882053411680a7191102863b08aa9014218261e98b2a8143259440587950fa622b441a84d902b2028218dc835063621322d5c8ad09b222241d68241109a218c5538b150765167e44f8887114a144c1d684d9154a1d7c5758ba28ad72b5c5b484f1828e383c21b44af89b22c8a18dc15307c20eb410b80550a4600c4247849105f2061c18d443982a6050c44b885b114e0f4c1d688d3042e01542918439108609045ea8a6911822d9c23182f908f22ef41e2443982a6050c1d68159114e2d9c55a43239b16229a18dc329127628e2170c5e10b4d085e0a982170a4a227c0a9814315820b8455980550bc2169c1f38153042e149418d88ad10760c8c10088528637050c0a98ac105c2015455985e113ad085e0a1815315820b8455980550bc2169c1f5814302a62b041708ab30bc2148c56b88fd063620e40a18153158222ac29182e115662da41508809042e2272170c4af02a6149421c856b1012214c2788a7705c115ae0a9852500aa15ac293883a8ad7054c29288ad0872046444f44af82a610e445584af1072046444e44af895e0154404852784b2270a257c85102a6230c2958143158210e4291829513f232043ae87570ec60a8434186af0c1609740ab815110a21f6c409879d1156088409d85df120210541f944858a3e1d9473442e1942a0b8221cca970802149445543b393f2351454b415382862364291815311ae22bc20087d5023222820a9c5e115ae23f40a9831b804e25c20a9cb6905420ba20a1c1430faa034445041438a4e172c0a183b310020abc3b8860b12da214a0a1c1530b96348402a841b0a6614d42938523138609644298bd5063608845e387051499015602a8d210286149c3ea84a51c16172c0058153093a382420d80d113e1050e02a88cd0a6614d46908853094a172c24e8e09028609045ea831b82fa086c40b87a10fbe2004157876d0ee229fc575860b05222d420a9c8af0a4e22b20a1c8ad083637ba02ac1430a46054c2f08ad716d223f402a84370636340c01388090442009c40488c3118a27dc1708c2910a10c6e0a985230286178447e8ad7086e01545b482a11a06009c40483990a4a088418d890710a50c6e02a81430a46054c5b485e111fa2b5c21b8d03004e202415083990a4a227c40b87a10fbe14c41bb84150d221a3433b86a7151a223c18d88530ad61bba1ccc7d5115e085c45043238f56224202ac4a5093a050c291815316d20a842f088fd15ae10dc191800900aa0ba63ea88af114221ac10bcdbd1cc90026448888f1092222c0048a6b10bd015621c82410286054c29185e111fa2b5c21b8055115a121403e40558286054c2918b690bc223f456b8415093a129421b837700aa0e6415082e91172213c703852b042e09440c38498842f0eb41e9868f0d222bac33b8aa9042e31d46038ba11bed0ba60a181530a462da42f088fd15ae105424e84a5086e0ddc02a839905420ba4429886902fa08842578c77030e0944347866918c112be0a1852302a62b5c20a85e1167a374c26a86f719561702174c3d30a462b5c20a852b09ae114c25787810fee1efc42282210ca618cc35f86770e060ba463a83c908da18a40608c6c895f135c1d685e1154e1ccc5548bd3149d10e60a181530a46178447e8ad7082a1274252843700aa0c8c2918b69054212bc21c88a9106e1cdc56144af90d222b411089088873148c5b482a108a610e4422882b044232ca21cca690b550c8e2f0802700f9015601d8887113e226c4f8889b1096015453488608637129425582e1916e22e429288ba82a7234c46c8ac1093a382422984d7094a225c42d852b0a5222d441387b10fde0eb45b388a707a62cf45ea824110862e4c37089c715d61bdc10b814f87c2105c603814e82870b8424e8d090b3e050c46688d11172223c42984af1159050e170849d1a12167c18d815302862164426884908022c8c3b08aa918d2212a0a1c1430646160c20088a914d2218a0a1c21b02860c8e45f889514d221ba0a1c58302862a9218dc7d511ae2244457815907c22c8c2008761155211240bdc3231141054e170849d0b3e14ac0a98859109a21244278401006e1d841208aa9003a20aa0a9cd0902a61eb441188b3117e22541d68aa70e5a1ccc39a82410cce1a4c554860b1c2621044e08a4112da10e40bd840307fe0c6c5fd41538466054c200840b081209044058795111222a441a83ad154e056401883e10e5a1cac3208965136e2e2c3674153843609043a986090f9622243c6888b006e1d743af87630db62bac3058ac5154e25b40a9817b055a19ca3a9c837106a20c4257c037075a3842170c59f15661d4c3d584af15aa230c42888ab09b2100410d860905c2090441c4ad58a4a214c54b801b107613c4120886889e3214c10d89f9052a1d7c3b18aeb0c160b640ab815109e1006e1f0801a958335cc46544af8b3e12ba3d5c88d0a4a223a3a9c7d50b3e22441f08ab3115e100446281590f5622822cfc4a509562acc684859f115e10043ea85b30eba271c73288a08b3f12ac68484a5156634842918ac111a6230c298852f094a230c42984ab117222b401b875d0db61d4c3b1860b0ebe2bac5228667152e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9458641d9874a14a45704115822a34c20dac7510c1625f41098497054a14ac0da862a822b045446985ed14e904562f688dd022a27dc4604115896a11940ec88710b1a170c2e2837500ba079408a41d98442165c3a284530c6506ce0be819d140607646318034833b18743098d6a831f218c07e887682a7115407680e917a20d0447340a3831e150c1588b0680ab12ac23985030a2900a602a8a150051015601480a310e2054c1f38055095212b446f82951182232c228885b02fa013c4aa868505ca19a44868b1f0fc200bc17c833880ab23040a988cb08a2216c051887111b201540d9870b0e2e298c26a819d001a294429181d78e1201c20cec0a310e2216c0a988cb118205f43cf86850cd206720d9c85b1182028c4388153119623640be866d033b0644630415382a612a446f80a310e22304104885a82a701c401480550146129406581530019028e1208843114e2d9c373833d004e237a014c02910e206cc421889710b6028c101850f093a01546468e3c8147028c46f802910e206cc421889710b623040ce80a904fd067642d81b31086080c44b40a38366210c44b885b0952236405182171181028e01480f310e100a60d98843112e229c01480550952237c05181e10339028e0148055095206cc4218897114e028c26a819d91be216c01883d311d61d7432081d6814700a402a885b0366210c44b819d174e232a014c85b0366210c44b8031114e0f4c05182c711be12a428188d90052056436486470cda182c06b89c1046a2e5a163c0a310b606cc4218897058e13545738202805306cc4218897114e0f4c42d816d11b20eb43f28bb90052232a163c5af114e225c16386f111b10b1e0b680a3912e216c0d9884311820b1c05188de858f12a413fc8d9042f2d9c67840a38b5e216c460817d0366210c44b88270f621fbc051875d125227e20ebc0bb175506ce42d824110e206cc25488df03ae082649480de83af0904438885b036612a446f88971182129c0eb88d308ee088445383d3104e1ec43f784d50a2223ac07d875d0ec222d45b386830d1a271c6e98aa9182204ec590846117420e1a0ebc1b302da23020d9c85b112e229c1e988d900aa0eb40d988cb06060824460811b08f60b945b381d7064908260c8845116ce25120d9c05511b20904438885b07d6229c44b81b308ca1f64065800d116a082403881c71cde303c2098aa284130ff448287c10a461c82101c19d119506ce460849d0dd9067645383db114e02ec18181911612315c372858f0c960c8a0bccb1d08622d620a9c1c700f5053e26684d1072e0d420a6c4ab05e6046c23a4143909a13a43bf411d8a46050c58d848e81431b0c2bb407b84f239bc16382090921015646c885b00f61d7c57588d3002e015446f84d9146a236203dc8d311b2015446f84af1169015602a885b11a6232c22c8017114e2d9c03d889706060f4c389407b91a6005c46c807b142a230203dc4d715e5015646c8055094a225c1d6849d1182216c45a88270f621fbc469801701c629a4395873310e21c6c5548027048224842f9800d108606cc0da8347029e229a02ac8d3002e236442d88b5114e2d9c02a8871188a230403d87a70c1a096a03dc8710442229c42d821b104e1ec43f78897039a038c1e987c1030e1cb420183ff0cce1a344e381a9164230440b98179070d01560138241067900a61728aac802f050c02a80a1002e229c0148439114900a600b8143114e22642008153113e1364294852b0142085c02a85231096121400680770922123c189884b04362264200889f09b21f3c4038319033a001c0b7811d11ce1acc066889b178a12bc1998cb70eae003404686af1a162a0413f40178052028410b8153002e214c4268401082e136408c882b0512211411084ba802f005c01481530b5e028410b80cd0512342403d8a7710c62db43fd87c310d22444200854f0692086c2d9875d0ebe1d5c3b186db15d61abc3058aa707ea2b141d586510136080c37e407b91522dfc70384bb1171005e0a680290b5e028410b815300aa1e9c12d8233019a342403d8523152e14ac294821b0802102c204880b0f2a1f4c41a8ddf07ae11c42da82970c3218941568a07002e1a9a238c3d70eba1d8c320868d0c16029c14b8b9680f7054c10d8029042e0154291807b0fe620ec3be87bb106a14ac29484d9154a105c2a7876309760d24305822d0456281c474407b87ae02ec0ac8119115a2a943ae8761002e2aa4472407780f601dc21b8a5a829b00a42d780a1042e17ac565402980aa0284014814d08730f9c170414d829a028410b81530286234c5b38e0910b6114c26b8b3d10e20a24013833d90860f5c493414d8142033410b4029842e0284066815311a214a42958b531166015410b80a11a121e9c01483d7108209646a34029805208cc6a340298f4e0f9c45f88230fd61eb443782890052210409e88591cca046455a821b0dba1b9420183ff073e262c323864b0c16029c19e82d903ba11c2050c52300aa054c10b84390ad6167c291805502a6085c21c856b01420534468889516a62d741e985271a8e118c17c83c50dc20c6c3628b2d1c290c6e3708aeb154e21620a6c0a102a60534447888909b2105c25d82210482217a0a6c52302a6085c02a80a10b560f4c20b840118d21bdc4e383c505f2123a050c1530872) (ReplayFast.packedGroup 6 0x1a9c067c66700be018401f8063007a01040448603010a020461e4089807e018c0208061007a017c0448df9019e1fec0d68823022a035c407411582fa35844ca8bcc81af00fc031804100c200f402f80891bf2035c40f81ad1046045440d849b08f2035c40f8cbd05ca035c40f86c5043e0bcc401421f8102021c1ef832a822b021404384d9022906b606787fb01ae207c01f80630082018401e805f011237e40428081010e0934154881b043e127c40185970e9a2bac33486c5035a061c146832917ca0be4172847b09aa15cc2918498851b035c40f80cf0ff60934154881b007e018c0208061007a017c0448df9043e127c1468802849b093440d82a9807e018c0208061007a017c5cf8df702fa0aa2126c03f00c60104030803d00be02246fc82f5043f018c030805f008200f401f8df7184a265456840d7843e208c254881b0112202c06787fb007e018c0208061007a017c6fc80d70e5a1ca439986db12a62aa4568880f093a201c6428417104e2e041e882e0843f022406787fb007e018c0208061007a017c6fc821f052a1dd46da421f80c6018402f8041007a1354573881c819f091419b881f013e02b43f9821f0112208c054881b01ae1cd4305872d0cce190404280810106033c6b4824d0359087e19b881f011212a4013881b0ffe035c39a860b054635a206bc567002e309a044c0d70112207c10f880f05ea2eec40d42a98552165a17ac085010e165c3a6847715d62c4a10fc089103e087c4118085010e165c3a68aeb05ea30c440d41cb830e30e2044c21f0112208c042806300c2017c020803d010e00fc054881b039637dc27485790e56259401b880a8397087c411808901ae02a440d80cd10060b7412087f3039610044054089843e208c042806300c2017c020803d010e00fc17a881b011237dc2748579043e208c3fd82f5103600fc020805f00c2018c01e80891bee13a4623872c822b04542cb408985fa0bd440d821f10461fec06b8085010e0c8c23b852309aa02242ba432381ae11dc03a84d285fb035c10382fd07ca124217ec0d7099211da17ac2f501ae399c61c42f581ae152448f80750999087e06b821f077a203a154c9411799087e17a881f043e206c17e880b004e1ffc0428083010e0aa426a85790e6a182c15182d68553009c3ff8083010e171c2e183fd0bc200a420d82a9089630546b442fd81ae087c40d8465010a021c72486670e5a15e461384d50a46171c24785a509950bd610f881b01ae021404085970e9a2bac3348c2705fa06b210fc0d70952207c10f85e3104e0214041859705ea1d4210fc54909fa07fe26685850f9207fc10f42f58c160abc16b42dd87c209043f940d781ae0bd440f84a510060b1e1e9880681af0bd440f84a1103600fc020805f00c2018c01e82c71bee021404180d71c9219ac334866715521aa4396832305ba208a191c085010e30c206bc2f5103e128440d803f0082017c0308063007a0b1c6fb80850102021c06b8187035a19ac334866715521aa439683231862208a191c08501060b7653a85e105ae309c5c085cd0051035e17a881f094a200c250881b0102021c06b866b0cce1b1c396832905f212642918c2681af0bd440f84a50942206c01f804100be0184031803d058e37dc5e68245100602140408083010e027c16e8be5065211a417c84990482148c3f985731292035a16ec09f0102020c364864705b90bd62cb874d0cd20b1c7248245058e392419182f5100d0c8e04f80810106166c3a7898505bb035c16e42f587ba0b7605687f2858f127440f849f1006126c146881b103e021404080870b3a1d3457586c506560b94589847a851b0f64036426d88a2226a078c7e70f5223a2000c26d12ca0a3411183a10b6e13543e882dd000213644578ba7183e22aa000c26d12ca0a342db87d105ba2ce43ca80f116c60e841b183230d2e263411186d5125a08e43a481d5058e0b9417986210c3a13dc44486750c6e165c1d683df12860002136c0f106461a5c4c68965051a088c16e88b10f2a1ebc59c83a10b6e0d4c49783630bee188430e867b0cea18dc11c80010b2e25ec61f40f185ea03c434b8965074213540f0833d04da13a43d188a8858f077c5ab82c6867b17944ea854b0bb60a840a38d5b0362133c1ca855285eb03f401440f192ca27e417a80f10b5e0fac28983399c3e20d217ac40114dd09b63d188ae81e325940788a9b074103c61918697131a25941468223094e0e842db84d506c62b7c5978a59047216dc54b83fd0022027c08683c10c4217fc17a80710cea193c0a7815d037606c4049826d0252251c0784325920e06446d5432390160b764b287a2858f119c61b4203840627e213fc02911b908d60aa80b5032507d616e834c822b252c2bc406f80de04540fa88df11ba16643a38965164622d2101c3fd0781045608a806f11b2225c46f84e91182135454a411580de237446c892916ce29ca037c8dd0406225c46c85ed022a01bc2b2874d15d629d446984d7159d01be46083bf00de1722101c115040603cc46042038bda237453a8cbf03ea119450888d311ba236445a83190b2a07643a3874d0e8a1d3c369871b138a2aa4101847f114e2d9c6578e410c2e08261878b9905dd080e4868aeb11a6114c46c84d7104e1ec43f788cb15821fc468081eb176e24847288571011a)) (q (ReplayFast.packedGroup 6 0xe2c291854b115e24d444483d306060eb46ce8ca10436086437986c1074e0d621c5c5db0716132a315c4f1190d0ae611482b90d7118a670e8a8c8c4b23e442646218da61b7230ec4171069186e4188e1f110d186646487e9107117e62fc8b1907a620c2309c6bd058d12262448c6880b7179448d805b0722079a2ffc191120e31941508d4d005117f6433886910121d522fdc6cb035917e61eb8b1889f30a3438f84f88bef20546894397872e1ca206cc2f30f1612ac62a80d9078117d639e85e10952001c40288fc8827055c0a884128abf06442e6451b96021cbc00e4437875a157c50f4283906628a444340a19a5e346c3be88351056061c0c6879704361244141852308720282106cb711151079603d81c703ca146a08ac11510c1001e21b8007041a17721ccc86b05460e6228cc3c10a3224122f8c83d11422d0445745e790722d0445540d981b20e322e6cce9149231922e4c85b1426211a2d5c2f30515169639686f7136a28742cfc15107b502fe15d80bf05c10f7641c83dd1139162e67d858a8b1b25fc2c2458b8b7a229446f89130ba516160f085b282e3071c0b8457589ce13940d645739146105c458456b832a0d044cd43cb8b1e1d1447a812d06ea2cd4163424b8e8a27143a6890d04960f2a2a3c8ab13fa2222293c01d1065145606b88868a230a4c714426d84da227227bc92b11ea1032268c2e10359133e45d84a9117d09ee15d81ac81ab345406a425784f60032078c0bb04ad00f601e80f0846b00f427b41b3807a08d200fc03d003e06ca0cec03d0339054e00f803d02a5132600f803d0e810d7e00f803d06bd029e01e801f014d12ee00f803d0e7112be00f803d1619127e00f803d16f10ad600f803d0569123601e801f1201084600f803d042107be01e801f03dd121601e801f0c35037601e801f01b911d600f803d1561011e01e8046850b007c1424473807a2692175c03d003e0baa238c03d003e2b32096c01f007a04b2234c03d003e151a233c01f0b15056e00f803d02b5066e01e819a861700f41854387803e00f41c34439803e23ea210c03d003e38d2209c01f007a393a1f2c03d121505de00f8176832700f40c94035807a00d200cc01f007a00621edc01f007a28ea1e7c01f007a1b5a1e6c03d003e359a074c01f007a03a20edc03d003e076a1e3c01f18c50efe00f803d0e490e8601e869c8207007c01e8102872f007c01e87188393007c0e44375803e2d2a1a6c03d003e31021a0c03d0dc50cde00f86728657007c01e8bec864b007c2fe4005803e0012191c01f0bf50bf600f85f484d300f400f826885eb007c2fc42e1803e17c216ec01f007a239a163c01f007a18a215dc03d003e189215bc01f007a18ba034c01f007a01a2154c03d0bfd0a3601e8620809300f4024424d807a187210fc03d0bed06b601e86188357007c5be4145807a191208ac0d1105903e63878d5481af034441840d590b2232467b8324811300f400f879110c2212c54f88a4810f00f400f88651c0e1e644278be1117d021609f80f881031f5438888a0804b08a4440402389a60e541b64021831a065c428401f803e1f9c01082bb0f8602140434021803e23dc3f3401f803e27143e78021004a1f4c20b83ce803f18f43ab80890f961f3c04087db0046008400f87bb05121f0c11082550d1a1dac56580d513a21fba06ac5e10fa627343f5401f803e00840ac83d701a90226044831901ae1f3a044c7cf01021f6c00f8021004a1f8c1e980890fde17943e98993082e1eec1e386e50c8e2eaa044c7cf07a600840128421079a271c0a2408181021f3a042c01f00420f8c0ac89870b3102063e9847f0046008401280810fce02143f58417079e1b7437086d3121a2664245848d0fae116429187df0236132c2008b5a810b02043f380850046008401281ab022a1f7c22c8088835712a43f187d3004200942f087ef16ce2cec2f3411581021f9c04280230042009449b87d708a2022662b83d10b4d020604083d90f960adc0428023004a26644c187d6810b04543eb80890f86114404287e71b960f5c12087ba822b02143f384a709561f8c3e580d787a6035c36089c51845022601180250fae266438b866d0111035e3e583d3170902263eb8023003e06ac3df408793ce1eea042c3d50103166c51b8c2280c724142e34061915e12a4458405f94c21eda02ac0c90faa22945a9889516ba0c6c1e240419166210408c88a4807b00f43fb403f8a5a28f201ec05f00c200fc031803d008202243018085010230f402a881f010719a465e40559016015440182c700aa200c02f8061007e018c01e80410112180c4038e631ad90156041882300aa209c04384a9002e033e2f08a74810f020c4118055104e178402f8061007e018c01e80410112180c254881b184e1cb4522893514a637da02ac05f00c200fc031803d008202243018083104612a440d85cb0a5a309c3948953010e203c02a880b0836352a043c05f00c200fc031803d008202243018083104612a440d852d184e33ac396408381ae201c067881b1016021404180870802105c3a584d509d206b2067c807019e1fec02f8061007e018c01e80410112180c0418803022a1ff440541ad8762203a08ac2dd1005033e067875d139a202a06bc0d71b6a35a414382a10ffe0abc41385e50bba176c547839c81af) (ReplayFast.packedGroup 6 0xae406982c3048e001c0068287047e16bc19989d90ee63882199c5af06de2a645b642c384ae227215cc2571095034e12384b5002e001c00682b9015e0b0c11f85a707a202bc23f8247096a005c003800d057216bc5438e210546335463983330eba1d7c1f880ed0436084c320868d0e3a034c26084bd036e117c68d82f7864a1982161c28716fe114c63983f11239091e20a82cd048e1b7c5b3424784ae05ec3bd8007857208fc20a8b67146215742ee85d90586001c2ab82cd015e05ec12b8401113a091c17b85a6848f091c44e42f7926a26b428d8886859b095c44f42b989aa08fc0bd84e904ae11dc44d4257882e02ba11fcb67082a02bc20b8401047e003412b84a1094e275444e884b0b0a1d743468d3684af08fc00680af0802105c20a817b04ae221c1d68a31059a1364274889f16fe0e9c15c42cd952239a215cc5af12b1095e2d784a512b108fe0578417082a157444e85dd0bb20b0c29180070aa2155c0bd889f09b2116411f88870956091e44d8af3109508fe386884a842f17742ec82c30aa2001a101c55d16cd02fe2ca874f15521d3448a81eb1c820bbc05f86b083d30f5403640f7881e241407b849482f30a3433e4143852a08f4398809f08de0b94101411d8a4a1fb47018bb70ae212bc04640dd852e33843ac40af815e22cc0a188ad01ba22bc08e88a9109a005c6228863004e003426b821b0ae21cd430582a309ed050e03080af019e22ca057c84d023a22a406e88af14ee218c120884d023a22a406e88af14ee218c10d814309d220d40bc8287015e00320bccde30b6902be12280af02f201c20a1c0dd115e047445484e9109a005c0a18863146a1cb4320823f04b220d41228899013e28120a1c0dd002e22bc08e814311510376426811d115212a445980dd10c607a47368a8483d3213406e8863023a22a40be84a9116601842f2854b13aa07a40068af70d020e440f38221009e128433f88ab11ea17fa0f4c7af150a19fc26a8695067903760f484ad1112037445580610bca213444c82cd06b2276c41a41e981ba22ac03085e5109a164c2d3835915e1063e6c88c1281bb12a405488b2814713a410d877880c300a42c9818f00c222cc06e84f1005204744548593031e018445988af015222ac0f4800d109a1e543f488e301462fd421284270812102c13d41e98052164c0c78061116607a406ec863023a22a44268795055e03720f4c0290b26063c03081e90dd2096415c883483d300a42c9818f00c222cc45780a91156085c45681e909e1085e426811d105222a20f4c88907c2164c0c78061116622bc01480a916ce01c444c8dc91266151a0c7c029109a04744548567031e22cc12388ab0bd629dc56588631112090410b883483cb14cc16e418f8052213408e88a9055e33cc45681e5120a07a44b688350482243c0c741e98d46254c4e8889883cb00a412b82af03ca1a8c4a9861e83cb2134014811d115233cc456856712da20d41f585c71c76142405582f700e20a2425281e5031d06f65538c43176505ce10f84ba823b07a42c9811d005217940b98863037a22242558783071a2bc4179838e837b05cc4318241106a21340de88ab059a22620dec11d005205cc4318241106a0f840f485e5115e12744268031037a190c6ef8baa82e7226419c8173142a2ffa19cc1e9023a00a42f088b307661d84554875f15d617944578a15109a222464080e3149e0a842918c7082e70ecc3ae8683067208840f4811d0052178445987950812102c426813b02e50ece19c81e9023a00a42f088b3052a179445787950b6e0ecc52c88eb1672102426a83b1109a222410d83d302e61a9c28f82d1001a0a84287cb1d00e105ce154863904420a54341868d138e338c5368b21014a05cc0018386867307a408e80290bc222cc14a85e5115e1e5406481591132377c1eb898105560ab419c85b714b223ac59c8409066e135410f83b106560b74444844d05fe1bdc4e38c4e8673047401481e90bc222cc2f288af0ec6182c6ec884c823b1e5408e88b3109a18bc45782af0672143c4318be708ea17440c38523145d0ce64558339109a047445982410c5518be0f4811d0b96159c2f54339867220d2315c8630f2a1836157819108e90ce608e85cb0671168e0ac8a78823b047401389171132265c3b8860b0b26018442684f792da13c61208834823b12a427888ab093a13dc2918017167e140c08e44f789e222ac2e58b670952164c030884d0b9e1db457580e3111229f4306838c89e3218c2c980610ece213219cc8b30dce226212bc8ab055e14b42e8876b0d1a2914206884c83d3095c41a81e900520ae6068889884af095c54388aa84af21340f48029055e1e540c88257116611d4120886284af11fc426859300c212a415c8767001a009c09941e9913207a425488b304ae13dc278833889ef00346a785a30bb113c60f484a707d62af20f4c1e9150e095c2ae800d115e20d444c8da71099095e27b849d09e225a445784f7093a13c42ed839d11322a1c0a08835109a369c12b44f7915607a42538abd126a2224426835991320b341f5883483d30d6445688ab08b222bc00b873b0542213427b870d0d4622244b681e886b30d641d3c49d0c561b7a1acc937116622ac1ac89d50bb217744578557000e0b0c00682870ee621321acc11b1156226449b88b3082a))) (q (q (ReplayFast.packedGroup 6 0x182c369879d03fa2e5412e87970d0e0aac15681050552087c301864f06f201540e483fb115507f614a8bf9119102de3ce821b03c61aa457586a70d060ff40be80b7009e28d40cec9fb119102de2b4837f02fa0d74110821b0f3a1b6c33386830d1a2c3c2368bb3035e2f2c09d810f08aa0c8415f8337033a02dc1a641e3888a0b640878466804305f401082ab039731844c48c98805b23140e58839005a178449b8935002e22340f1801d0df22bac72941e38bc22f4a016c8ab1192100401641cb957e090443388c51156232420089f90ec22aa450a888d18d22272016c8c9005a0f5c44e402d82b200b400a8448805b231437b86f50df21a4c4b28aeb005a2a94461402d82360ec44468851075a00b20d4c8b713ba096442880df10cd069620b820483430eac1ff8ab6833f25ac0558518832b1d3c554874512a62dca09acb77026a25320c4c93316610616702831482e70244129416d899a078c2c4414d833e068458e407d8bca01f4406855281b30d0c41540d58956002c0a68017044227e43ae875f0ca22bac22c847710a6135451a4061841a226a02ecb230b6e27e47238d0c80ab024c07f80ee8083015406a80610482216446481910082237c02e88bf10de1f1c17684ad063a225206ac0610082237c02e8241094201c46a388d10fea071c7378b1d14460db2030c8a513860964437822100ba01042de885911be018446b88b30abe32c42e688c9039638fa030c86f0442017445f8d19008216f446f88590f5a159c10d87c714fe0a4c0308cf916be11f46588a090ed61db40c4845501821a344ef8aeb05c2148c2398a3480bb01040d2824102e6036402088df10de088406a88c9039a061c02e40d590de088402088df055e036423f818502da03520c2c8a5112a0f4c0fe4173914a036444a83d30082129c24e81fd1191036606688c90082237c02a878310b221bc0c8822100bb17344594055834a010602a805d0082260a02fc3e701b1017602a8bad00aa0f9c02e80410b5a05cc46488bf11ae017c057417380ba010402a83ed0b5a09640b9413d88a21b5431886530d7e1c3c395871d03d619e40ca837b1ca2047202ec05500820174053c5550922123c18981f906d9017602a813d0512029c2f280cd00b904f60578841027a061445283d71cca1b943238a251911061602a811784b61e9a053cacb00a9010602a8859094a23240c884ad11ae12ac45f80af0f5a2d4c4528117108204f40208e6501760f5c55a840306ba1b8437283a50cd22434323864b173629742b180a6822f015425284ad095605cc08b824282e7216446b821b1192064445f84510f5a21bc68c8221123231844dc852f0cca198c3348cfd1316263449588f50d52298c536823b0916158c50384eb05260b6c0488192822f015442c84ad094a23240c884ab117e114446b80af00be09644378d1904421644630405f914a2d4c42c81910f5a210412d813d008239941eb8233156a100c1ae86e10dca0e94334890d0c8e192c5cd8a5d014d017600b8df080ab225402a8b53114a0f4c42c805f094e128402e405f80aa17942d383eb114a22541e9821480bb22fc464819116c1015602a8185117e235c5a98e1280ab0154464805d11a2116400b889511ae1c3442c405d912a235c02a88c916ba02bc5a988a519ee0f4c3148b1702ae054436e86e1138e262c362890d0dee2b745d082e5048221bc02e811708f5017646487ad117e34446cb817280ab235c44a8b5d00aa0fac42c88bf048221bc68c8a6911a2155459281a9154e135428384cd00ba15541b5805f093207e60b7807080bb0f0403880ab02de06fc02e8499069e0c520d4c8d70e5a199c4e38c61030e126417c8b53114a0f4c1e2418590b2210402a889511ae02bc46482011149015642c889516ba127405788a507a611e4172805510822ee44f186c080ab12740c281cd030e225445283d3015e2d4c42c88d716ba21bc3d6821b08ee135450e805506361cb439982fb0f1e199c55480c10352301c5d08470830b2254120884107c20852078c13b070d00560578401002a1d7437b800716ce17940bd80af13f22db412b803701e22dfa00ac0af082e0052069c49d0aaa329c5218ca30a0a11da00ac2b9000e2d9c2f2817b043616bc289823f0a4600545b6829513f21d7c3b18aeb0c1615dc22082d8802b091c0038b670bca05ec069823f096a2dac29180af083210742d78513002a119452286670572086c11981f9052e06440ca82ab0352061432b82dc83f3086c0fc8a0f16a9091e0698b67047e12d45b58523148a1a3420682b8847f001c5b385e502f60ae42d78513082a177c1508c8116da00540fc896d16a907e63558aa901e328541208527110d00565b382b9000e17940bd821b082a2dfc27480150b661d7c3b18aeb0c1628d455385230bbe0a8422082d6802b0ae4057800716ce17940bd8b7f14ee2db427486db002a1a342d784150a261014203823f0a46177c15080a3015e10a42168297035a0aec12081f901e108fe05785af0a2610a42168407080a0ae40038b670bca05ec53b8b6d04361ddc14b81ad057609040c682ab01e303c430e40d3800e2d9c2f2817b015e100416682b90436001c5b385e5002e2a944d4875e800f105400380d3059a27545b340d3882a001c5b38217001a0ae471285d90586148c0c8873e800f) (ReplayFast.packedGroup 6 0x2b8a08ac5e10052008c254801713c21dac3468115044231943b8860b0ed21c6c4e38683010a0184093813f9cca1944229883a824f0884375889f114220cc490829b055e04dc2888c7903e2123208dc4150405034e543825b0b510296250854d0bca353c54981e68127135419f851680ab03fc049816505c60bd4170864d0c6a015405282ad168d025e11089cb14121a64526876b0ed2069c0b586830da60fd41f98097024e0b8c17a864d00aa07cc07740238a1e2d6413a843100b2053c09f82a906da008c51189d5019e1484069811a8553156461d42a59096221c07188a0851f2594591418983121e4a13cc15105660b4a008c011002608f2134c76d15d6267212ec00d1101091e1a4834509a109161fd843d07f1090e2cc874512a605f42e4423f8a563732107cc01089206b408681f3852608e20f7c44715de35940d641c5843e33020e0c52f141905ce27d84cd15b2132c1b38cba812b02540b941bf84360f8c0ac8af9172e0a142bc8b91089d068e72082ee810b0214038419d8b8e09e40e089048273089c17a40dd8e8a1164057c2210c6502b61ef83ad0aca27a43a782cf1555021605788b103d202b445985990e8e2594042813911d6218c0368745138a1e540ae88ad033a03741e4825d048904e63ca80af1162057404288ad00da07a405688b3033a03742cc8745138a135473684d9115e2b645d3854681bb16643a38965083e108c09c80dc833b02bc45881e9015a22cc2cc874712ca02142c285b313f213544318245077611ea06ec5990ea2182c3a3871b0816102421e80dd035a19bc15d819d0b62068c16b81ef0da209a20d1c1fb03e506760ce843e82730a3c143896f19aa10fc20484e7054a087c19540ad815e22c40f480ad116a2d9c51340ad847e1d3c4c280af116201b409c8863048a027c0568a05106904e63a1823f034621dc07b85c7115e1d345758085115a04e426a81bf11562ea442641bf815e22c40668889194a213209cc8af0e8e262c04288ad11522b4442640f7882203da042c0af11620b942cc874505d606fc2d78139010a22ac1218863034621dc0e38d0b092622a41108d7e837f0b9405788b10b3222cc05788b1010a22ac0e288a908a206fc50c822910ed07161758139041e071443b420f815e071c68585570d42008c2ec84fb0bdd071605788b102720a8404288ab045218920dfc0af0e8e25941758139038e342c2ab84cd09aa091a09cc085115602bc4588b1d10ee07a42cc874511ea0aa2042c2eb0aaa02146538c87004605bc0df808f0922352417683150bae0cb4283857f06620b241e085bf1b3102161758555059a0a841758555015e0b9436f82bf05da248c5ee84910afe17bc175855505420b9415f82ed09a6071449180850a0e0be405788b10a1623c4162820f0272327a176c2eb0aaa0e4c530836d062a0da41b5816f09220b2419883c0857f0bac05788b1011e061c2ce874511ea09445b2822110ee218c15f824485d702bc45881e905d60a8405788b1116a16643a28953132e01b2175c8b505ca02bc58e8877116216643a2895313ca2262172c0af03d222c2166c023028e05bc6a483b885930afc43b809f015e22c40d18863015a20d4300806c857f155405788b1163a248c0e382a11a16008c266855b1c0a160445785ef109a2be447880ab106905060a08902856b0e8c297856e855334dc4264297852a11d4110861483e707cc134c4bf0982117c1ab83830bf60d2a12ec0ad1bbd0966060834084a70ab416e424791d6097c4314243815e097a11fc0af0b2e22c20d1c0af11620a04151889915fa1d1c3a28751131a23d43058a0115f60b440d1884c84771d144e2874d15d62f6c1be8b03189108563ae87570d1a254c2e98e0c841f01b42cc8745138a189a106ca37195d08165ed82018a560b720fec401159104863a386d312ca100459182c9024107b62008a7283c707e426640ed8eba1d5c34a86af07ea0fcc07580ed06920d1c3288461056907263288268837b0d141f941af8a9a126c5ce4197832e0aac128412385a2048c16c419d83da0b62007c00f002606ba05bc2af016e2b1c4e540b78ed61dc44be860b0b32110c1694021816e008446340b7833a135445b83fd016e0d8c2cb87510c161d144e28747131a262c0be83fd0f3a0a5427a82370e6208f4112822708de027c08682e505d609341e0863705ea0f4405282db113a2d1c50783c5041e0caa010c0210952232420080ae833b00841fe88b702fa0674587875d039226343a385b50b2e06f20e4c17d0e62316c54281bd918e12a4464419d916e0a5446484a9118e316c6768cca816f171c4644021916e23140be83fd016e008435386a90d062bac027819d154d008646288b7016e086c1fe8a0700421a145758aa709d20672010c8c5039222dc05b8221043605f41fe813b14da013c08788c90b8e171426a85e10af206f4465872906c20abc01089531342180a0e4c3fd118a086c3ce88c70b2e1d343a88aeb0c16072445b8a771192078c10241c9918a231c2cb87510c161d3457583fd08ca08040fe8b95055e0aac156820d06ba0722106c4b5043615dc553852308d213541bb8ce4840323142cb87470e9a2bac4b283fd118635144648201040b27ec5534201918a165c3a8860b04361e740f141c9916e231c11088c50b2e1d1c4c6813b0ea2)) (q (ReplayFast.packedGroup 6 0x20da02dc59300b6069c04282570016003405d883b00ae020403c804101e603d402f882a80f308a414384d9080203b42dc405f80160034114856709ae005c51a813f0e59016e042878f0dca192c00583170019015e25480a9008100c62f08a750045001e042800b001a001c1618851113a2234433883907a6056400d88c5095201042008be28037159c678802d116d001e005800d0062212c430888710660a041f08159000e22841b8821b00362e5c2f083fd0d52181c2e040078016003425485e50082144c0038be28063021420b805700b60f4c18180310faa20b425489af008100c60428b170dc22434362830307a6002c006815900be010425485e110aa21ac0598031099e0ca449b8a3f002e26f202fc3d30ff9016e20b800b001a224442f883109520a041eb81590082100453c4057810a105c005800d00ae01041438401023e20c41eb85a280af159c042800b001a178402b88490f1a20c449f8937002e17d4447837710be11640ac83d7082e0a045cb80e10d4e1aa435589c7148a2bac5548cdd1ca21e3c60081b280af159c20b83d3162e0eb408f86e10c520ff457581590b8213545a440518a5a1c02026c343115500ee005800d04522fdc5c48bbf0f71006600c884a8047002c01140198016006401388a1019e1ed2013c00b13aa152c03e40198016006402080238e7a340c2fa40198016003400c88610482063c419401980160034000868b0f71002e00c84650016008c2c98027095201040f0801500763504425827f150a02145d688610a260a3c44382410dea20cc1f08a568077009c25480410046006423281e10076013401489bf010901362548041002a008c23281e1001602145d68583051e090436e85f88077009c254804100460064026808500b611940f340278046005c026800b00322bd423280511a12009c6f4822112be00ec42a4051801600640118017009a2bd402888a110aa1f5452883d7017602142d0871480a30134011800b00322bd457982b91096214c3c088f300a201044268037051e153c200813d0ebe1d5c3958347196e08ac38e81eb0d5e335c08e40518046002c00c8af5009a2bcc42588f30f02214c0138085108a088409e404d8032002c01188c300a2005c46284d7115621446f68c450e56219c147804c80a3008c00588c3003212a402084df113a0b0c0288029055e25d4068829510720904433405189520104005889d0032119404285e50bce10040d440198016164c00c827f00a222dc44e802d154212a41f585e7008101462c9801904fe0214011805109522eb4020805711360784445828f00b71b7458b405780a2164c00c827f0bca129c6a78217175a016c0a0839c80a3164c00c827f010a002c011801700a2010402b889f1142136414780f880af164c00c827f010a0144020805f002a100408c87d5023e01e403d8a1500ad01ee10d8593003209fc04280510082100402f800b004609042fe8a9901aa223a03cca151091017e01188b903c222ec147870f1a26213a028c00b0046009c39e85e1054227dc17488b91c0e17dc42740198032010403c800b055e12a4683876d15d6009c17485cb16ce02141308593012e0ff40288023002e002c45b805f1ca901462c9826100460064020808500160abc2548d070ed2172c5b38079012e0ff4110876d15d6005c0288c1f1172017c6ae4079804e12a4005813280a3009c254800b0266135404285cb16ce09842c98c1d012d006615780790ed61dc4341868d148a182c03d8051011208843758019052d022601181e109aa0abc005886710c2295456c88451572241a028c07b0046078450a82410a2a01e43b5800b00f6008c0f08241010a0144043c5e7113901465228023138e172c58b853700a101ee03c807b0ed101460058023048228546aa80d101ae01444de883880f70a3c0424079802a272a028c2411075013601380408017002c26a8ae7001613540b5802304c2164c0f080410952171c2e18de9010a0ff42f080290836025a01dc4d710a5002e005849d019a073423c83b50b4e07e423b803b004601ec2f0851d009900ee005849d02d6015404284a900820294066803b039a061c0fc8477124a15f4231831500f2288c063808700a2044c13b4087802a049c591400b8016021202ac99311fd002e08a800b0952010402a85b30eba0294014816b004618fc0438221027e022208ac00b0952010402a85b30eae254c25083eb157a33a40144055801612a42008040801705ac011801700aa002c2f08acb0236368c00483d303e22f4c21b4073844205da005c023010a005c0b582610b2600a45b385cf0eda2bac08a81170016367c0398096822b002450f81f080e7008c02a8b67002e00a42e7876d15d605ac5e981150016367c11082af04d200a40118017094a292c0c38073040e01ea02ac085008200540b58023002e09841b78b2308020a3c3ae87570d4a1cac2a786830d5e367c1fa82210dd6194414a816700aa013a0f8c86b119a22ec535885482d70214013816b008202a42f58acb0482015a0f3c1e1051d05ae120802700820214052816b00af10040118017002a17c40f384d900ae227a0f3c5f1051e1cac4ce416b804e02940118017010a010412080cd03c20a3c36e872b029e28d42f8414f90563994425413f938e04fa093c75d0d1a00a410a8c650442) (ReplayFast.packedGroup 6 0x1d3c57589c5155232bc17c8335073e299422388090b5600b2023c05107be0312021c0510f0a21845b68042808b030c1e540438e8e0484272828e806b01140218046801f003c01a40db882e26ba06cc3d30c51035e0618258819f033c69440d585b60822009c0130335034e2f181ae81a3255c03e40cf87ba0102063cd2304b9031656c885e800300042b9406f800201ba01ec001007902ee0008c0c8167000471640a98002036a052c0011a3d028e0008d568143000450d409780022382049c001199d022600087bc810f00043ee4081800227ca03fc00110ad01f600087a880f700042f640798002233a03bc00111a901d600085e880c3000446d405f800217ba02bc0011125015600088a280a30004436404d800220fa025c0010961010600088c68077000445e401b800212ca00cc3f307f204ac4ad40178002006435680170a96001c00d88db117a215c4368b6301bd006e0f485950e8e075c00d403188020212016c40110dd00961e4809917be194c33c83f48047000446d8883117e2e1c42c401b931a343c4b280851a66251a00cc501003600644e4858100ea30e403f891e8033006c26a86ad002e021401181e9005a006444140238002236c45e88c716c6009422888208037006c0f484ff01f613543568017010a008c01687ad117e22945a988c9122a11442ca824b129a28643a2874f0ea20c240b1822d138a2aa430582e10f1e39041248135035900b62ca828f0e8d008e2a58077004601d449180708047152c2c085d90d02176c0a3839512460e6a00dc001010a152c35688db16c615cc038892301261c2200cc8c9117e11441148a18802f152c27d81d7002e152c27d84cb00360d9c011833f003232ec2f1802d03d202142ca87470e8a1b4c4e283f3010a1004692402d83d202145a985950e8e2594200896f16dd008e2a584fb0996008c56c83668047152c27d84cb005a2b640008893067e228c2b9801b118e2a343108022805b006427d854b0bc632ea011c001010a15cc46d8b6307e5006e72b849b0309006627d8d1c802f13ec56c401594ba15aa006c0010bde321a005c2b70e4d002600088db114a07a467d8a70800f097c000c023000e0064005800d010a0e6400a801b00021194066849d01a617840208d33080211dc26a828f0d4a1bd43ad8c69009a2182000c01b000e0064005800d07320214000878516da2194422804b0082178416080170b8a24441fe803a8003001c00c800b001a0e641518085104a0a040008bc10f2e0b4415c884f0f0208641098009008239142008d3518e6145c22b8152801302143c0884f00320ae400d800b104a00342f082c10b8a214c1fe84530391000600d800b001a001c00c83990d4a1aac0008aa9008217841608acb002e368c2e2825707fa293c004401b802a001c00c800b001a0e6443382a310a230240168990802b001c00c800b001a0e64042847f0062010440c87b51a6600542008001023e1a94030801b01aa38c2018c47f00610136005800d05020a8c00c8825000e0004200834304ce1a2c3528de513461a6c3ea81510f2e27bc0b0865d0306093c32a863b0189012e005800d0546006469980a2803700640058d330036251a01dc86510d237a41cb8dea805304ec19b402781d20fea003c0070046179400c8054800f001c011c0190016032c0064007975a008c1f58019000d008e2548041010a100400c800b1a662a8401381e10b76006e0c5875c8033090402b801b0082021c02b803b00360104005800d005202142008015003217e439186dc8037006c02b80230053021402b80290836017a01dca150036015c005800d007622dc41c82a310a2012c254804d0081012e4618017118a27b46f5403b810a002c006822900ae006c18c803b0f02213c429804b002e215426b813c809712a45d680508077002c00682a300160034114801b00ae241c345868f12ca243401d804b008100ee66584a9002e294200dc0570036090450a80790482015c00584a914ea17840148d2b0076341a03cc00b008201e40428bad080201ec3ae8d7c80f7002c006868d138e0dcc69b814e80f3005402f4051801634ac0148041001a08a4042841b0c32272c4e980d88037002c006801b14ea178401484a90482015c02f8515057205ec02882c28037090403c802700820214200801500ae002c006801b0c36388408f80188037214444688c5003620e203cc041002a015c120805f8052002c695805e8077292401d405f9b1a00ea02dc1570b3d015e02b84a900b6002c00685931142212c02f827f0bc2272400b8241159620cc15287350546341202fc05b00ae212c5aa84a91142002c006821b0f8a021202bc05b00160034020805f110e00541208057050e20cc45083e105061bfc3058b971095018602084010016003471080d90f9a25ba02fc2890082016c005800d10660d0c042405b80160904006808500b6015c02f849d019a0ef40208e210c36182437b86ff138e182c28f814e80bf016c042800b0482095c006805f14ea17840148d2b13ca1dac3b4876d0ede1a344e386d315d62aa471b80611cca300c3be80790a2a0f4c5d0843318ea084203cc00b001a27943b587710c161a3412084a50141017e005800d010a09040208e21080235f43e680d880b70904042805b07ae0f4c41d882b1062015c06687d500be)))) (q (q (q (ReplayFast.packedGroup 6 0xf7c3c285990e8e1d343a7897d12ca2bac5548b2310de00745d080330e8621aa019c3df075a2bbc02d401d80a2021401784d507be16643a38965164621bc3a78aa90e9a1b14575801310d200145d2801908fe1e1420a841d0832105c52f886b075a27a4652823f093e017c163860f003a1af40198be8805f2db402883df0c0a00bc4358035010a004c434805107be111c1cf804910de010c2cc4049803200bc4358013000a01440698911148e218201ac08507fa1a24016402f802621a402883df003211fc3c28085075a16743a6874f12fa2bac3628aa9006a2e844da8aef02a2056402d84d709ba00bc10f80490a52184435b80e300660bc202dc5a50a52287a01ac05107be16743a78aa90e9a1b1457583ad0f0a107420c8417006a27a4652849f047e183c16386bd00be007402d8033068a18b419482e70621017e1ff80b4806b106420e805107be16743a78aa90e9a2bac0fe886f075a1e140178c1d089d00be26e84db02ae104c10f820080272db400b801300be0144435878510c2009e1ef859d0e9e2aa453983fd075a2bbc0428ba10e8a27143a68aeb195e27ec210401380a20f7c00b886b0b3a1d3c5548745138a1d3457580190aaa1e1404286df10c22db41c58c07195e2e8426a8420800b00640288085006a21ac002886f00be004c42f81ed03fa105436f88688027014401a886b010a0014016886f151621940668018800b004c00c8051018a1d1c0028745138a1b4c23f8785010a01b403881e916da1e3c657815d0132161c1fd882501ca1c1a009c0350026219402880c50ea2182c3a78aa90e8a27143a68aeb10d6009c3c2808507be0eb4036807116da1e3c0ae8083182202e404c82e1013a07ec2bb4013803203143a380050aaa140c4d584cb019a01c4615816f0931001601a886b004e006423f8085000a004c26a8b6d1cba014460e8a728027004c00c803510d60144066885f16da29ca009c019006a21ac01380510f0a02141ff8403019a217c5b6856512fa1692002c71b131621a4435858f00a21e144328da10b2e3274236874d0e8a1d3c3a88aeb138a2aa4305823f000a0ffc201801309860fbc05c80d5195e2182009c16303a6087c0d6801305ba19bc10d81b904ca048a002c0510b2e1d34575823f0ea2182c3a78aa91316163c2368163193a1c6c3698785000a00bc16382dd0d6a19c403283f3098636dc0dc4065868a023402dc3df075a016c4f4402f80a2165c3a8860b0e9e2aa42c7878502a21074505844b07ea02240948438800b165c3a8860b193a1b4c34b823100ca0d241a282f5000a0b1c35b802f015a0bba032c71b0da6163c261826b07f100d6062801710d202143a1804310dd009e0428419004e21ac00b8869068e03143a386d307e61d0c01640278032009c4328051010a0334036885f1cb20bfc1064027874a021420c858f00a2165c3a3874d13161b4c5758027145a15e4553856f02c608641c283f31aca03b2013c08500a2165c3a38745138a1b4c23285670832019400c878509aa37a427584ed0a0e0cfc1f983fb0806026c239864901de01b41178027060a32ba00cc0510f0a0214433801910ca00d400b886b0b2e1d1c3a686d315d6243405e8095038214bc20c84eb09da25444cd816901c20e04183802710b9025605e8035002e21ac00c886500a2165c3a8860b0e9a2bac3a386d3131612d44338d83010a03d404a81eb08d615e407c82d705b20a84131850f10b903e61ad8151088a110416e83f30d9a07d204ac0f5017a00d400b886b0032219402885970ea2182c3a6890d15d61d1c36980950b5e219c6c18785010a13ac27680f902ae087c146869f02a2055c16e84bb1b6215dc14f84450882288207cc03509aa02f402885970ea2182c04a82d705b20a84131819d10b903d601a801710d6086c42240898436084c10c80510b2e1d3c5548747131628b423581630302195415d8151083a0224720844901db100c009409d98de027205cc3ad07be26d40418aef02a202e2075c5310a5e12ec15d86b303462044276856903dd038601a801710d601442cb874d15d6025443383770382158426a819c817b006402885970e8e360c36a40b9857602762398a1c812b00644328035002e21ac4378051010a1004545403580a20064042803510de078405c4035810a00643a1886900a2219c4328d830f0a21ac4048de90b2e254451687470e9a1d140af898b0e362bac0f588f5006a17cc490832f146a06041a486550cde0aec17081b901d60a9c1168095017a0272062c59700a100be15380eb04e209bc16882d303a206dc118814b024a091c1fd4019805e006406240df88b214e418040c595a6014442e808510de00b449e401990ce00bc00b886900a21e1404282610e8621bc06284d509ce00b4023859d0e8e25942db82990aea1924369882f183e08b41238018818b01444378085017300b453d40b588060f6a02dc05b089d020e1d6844d1742016a017c085005e217c433805107be16743a289c5162e2182017c0b500a221ac422802f10ce06440418a38816b0314028886b07a216743a8860b0e9e2aa43a289c50e9a19a44338785010a211410d886116da32bc3c7893106120fa4416815915f2283c05c8a6702aa02d42268c01050a0514200810b07410316042805110d60bcc422886103d22db42ce874d0e8a) (ReplayFast.packedGroup 6 0x1c43c789cf195e1d3c55488f50e9a24343a3898b00b60c640ae8261000a007c0158067116e24e445c40679996105c11089eb118600561848014805732bc20b898b1176233446280990ff20c2460f822705c206ac1ff81ac803f07a42cc8745138a0214657878f139e105c3a78aa911ea1d1c18c8261000a11fc0698085000a07a4033847f0b321d144e28caf0f1e273c20b874f15521d343348aeb0e8e0c640ae80810192021c06080a110a632bc2c38417131a262c04c817f0056007c16d83ff06c902064e281e9044227ac1394067812a22ea02dc07100d61d0c0038005010a025c033809100fa00ec02a80770002015c02d80410aaa020461589228123019c04b806b0e86021403685970e8a27140498caf05f2020405385970e8a2714042878f139e32bc20b8027111a1144048830b12a1024e0428caf05f23334040c5550125019e04b806b0e86001c00280850102019c03e803b00aa01dc000805700b60102033c0811996025c0358743000e0014042806d0b2e1d1c3a2898b138a26c4053841700cd02060358743000e0014040803b00ee035402b408180d61d0c042806d01021e6444580d911750206003806b0e86165c3a78aa90e8a271447a8747131601b423f809700e200140428081082e1e3c65789cf004e223c043cc9d03b2021a040c09702ba02140bd80990101036620b802681ab01e4534807e812316643a289c5078a0c243a8860b0e9e2aa43a3898b01d602440a8856c81a722e404c86d31c0e2c84060882f174a161c17a83fb0c9a03ba04ac095119902fe1108bc51431016e1d68b170606114424480d90dba1c4c1ff898b0a6214bc6cb805a802b2c8406080eb0029019e2cb874f15521d144e28747010a32bc0458099061a1b546668227004e2234498830900ce02fa04cc15708060692040c08501a20204013888f012b08844f5408181a222444668c1117421fe41108b21070d01ae040806b000e34c2035c08100d60c6400380d516ce032c04c4081800e01c407b808110e209fc03788a715fa1d1c04a8ced11a502065b3826100d60c64003809900a200ec0698a75010201ea069c00700d60c641308b670132014405d869881330214038815d00da07a42cc87470e8a1b4c4a989c512e6082c2e985cf086a2cc41e482dd058e000c4e782fd0d7a026418784810da902564608453198d020627e86990102075a001c00305be040a035c007010a025c04a806b01a60356065825c81a71bec0424095812e2d9c038800701a621c413f806f112e229c57e8745012a27140e384fd13fa13342a488ca81a7034c02a800700a2015c038815d012e2d9c042807d014a265c1938189044203043b5876f0ee20bec3418aa90c160bd409b8ba10a220932069cb67012e289a062c5d305420672035c87104fe221446088a715fa0a043a3824300d5025604a88d28187021420b878910fe009c43940bd854621fa05ac8c510f621440df88388167106c2e740ad882e106c45340a79116226c58b88b6813b223c71588cc813711343978aa6812b2304229827f0b2e1d1c36a823311de259425a8071012a03dc42d89fb18b5025654488eb11bd02460988cd8811b106c2bd40898556094a043ce4101a9020e29a81e4807b030c060803c80cf0b84239404987aa3254105843507122f6c30940439466097201cc2e1007100be26a802f0076010c54a80568087019c020804300f201dc024872d148a149422c8a5100fd012603c804100ee1494071807e808701e4033804108b20214021802f0076135402a86530cee2c5c0244067805e00ec26a8ba7003a0184017803b09aa0eda032c9f7173e01ea02fc07b13ed012656c80568087010c017803b009a015402480f304420142024c08516820182021c22113ce014201cc4dd09b606b2017c08508ca02cc03c802f04fe138c27084d700fa135420d80390086019c15885d50ed21dbc3b886d31552182c60e804904fe01e4229804d13ce106c34c8050809305645a7844907c20714169810107e9010e01c84650166010c017827f00f2114c26a8049183a097403c83470836173c3b486d30e360fdc26280e5036209f2024c0390091016e0ab815104f5012623280b3005e09fc03c84e309c2135c22984d5183a0124052815704fe106c03e85d50ed61da43b787710db61b4c554860b06be112c02d8069056e19f436c83af06320c7c043846f13ce0144149817d05a9016e13f841b01ce0fd2024c4d5183a106c03e828d043e19f416e82b302a217543b5876f0ee21b6c554860b06be0f3c22583e1063e013423789e700a205f410e403980f212dc01784650166029413f841b09aa174c3b486d3083600e2021c02f04fe106c03c8453161500e660e83f2806b26343cf807e805f11940178743016500be03c807709ae00ea00ec07909b201da009c1f9011d001600c847f00a21e1404280050026217c00e8865005e128c2cb886b108a1d1c3a687450e9e262c5758669138a2aa45b6886103d232bc17c89eb10d215540478187173631840ba802b08aa185c23584d503c500ae657802b15de2a9c532847317b600e2015ccaf0f1e0e941d5830f0d760bf410f809117be055c201802b022100ce0fc84cd09a614241ca8350805f01440f4801d0032004c42f8005014e244450c401d80323974009c02f09aa0214009886900a2)) (q (ReplayFast.packedGroup 6 0x106c046828f010615a46b74003801e00cc45f8597011a10bc3a3874d0e8a1d3c29a8aeb12a62714554800f0da6106c3d680cb000602e444a4003801e11fc18c88a512ba106c0018cae807313bc2028a7a8067003c005803311be00e444b85650e8e262c4b2898d1672003c46f88c106a61ec442d817d18fa2c9c12680471c3100e618c800f00661ec446088d911be002c42d817d0b2e1d1c4c5896506a62ce463e824d0d6a00e45884033801e002c23f80330f3222fc45d804311d601363ae87630d06182c024c2af052d010e00788bf007301d401a4033801e002c01988d70f4a21542cb817d052a2a143a3874d0e8a2ba427a84f3131625944c6866912a6271401581430e6208dc0fb824d07a2253c02383cd0c2e2282019c00f001601d401989ff006b13540f08549099a132c0ff84a306ce35c40b64033801e162a011c00f0045000e0018048805b1d14215833b077d00ae086810f0479002e007887110ca21bc42285970e9a1d145758953001613a45458aa70876272a005c08510ca21c423f800f0b2e1d144a98b330e9e2aa43a3896510de00b420d808d12ba269c574820b00160b2c4c7402988a215042424027801e22fc0f088ea804b087c146808905ba196c128818d0305007e59a8468802b0b5c5a282d28017002c2a2400f802a003c00f8ad3004a0bcc14580cd008201dc01780791bba01fa012c00f002a007c5698077004a009c0208057010a015424483fd17f1009e2818012804b00541db8015003e003c0178ad300ee015c1d6800712d60154000809700fe2a9c04d872d029205644e3804d015602143c780b10151007e00a801f126e01ec007827f000e01440158041010a08842af807e803f003c13f8079002a27dc03d802b001e01040038051142e01fa007c015004e0bcc1458015000e007c0428005001e009c5698025019a0bcc0f4859b0e8e1d343a78751131a2bac4868aa90c1625840148223050208e404f851907d2334451980b4805321ec43e8875108e010c2928099175208941138cdd0071009606688cd10fe070c46240138aaa13342838c2b0025003e00a802705e60a2c0148015003e1d0c01380cd063209840038005010a11942d785c707fa24140e781e90b361d344868033001e227c6c38d54801f166c3a78aa90e8a27143a68aeb0e8e1b4c20b80991b6624c422380350756003c3d088531bf213e42988a34801f166c3a78aa9082e111c1d58745138a32bc18489311b6602643a6890d08b2003c0128781032500d63d288cd037a0712019c8c510a22274007c5970e9e2aa43a289c50e9a19a43a386d304360f5420b878f013206944d9844714ce2dec1d58649001d00a600a801f0e86009c0668007000a02140f4859b0e9a1d1448688f5138a01c4036815d082e1e3c65789cf00b600a4067814f1a2609ca014c2f307d2067a013c015006600541db801f002a1d0c003800509aa25ac07d807100da07a40ae8afd013a1d1c3a68745131a2bac47a80d1004e2244424823f154e08845908028804f034457e874f15521d144e288f50e8e26340428417004e2e84608885504422c8407840338a060eda00fc015003e143456c8033006a001c0428d310c461d142cc80fd018d00ce00a801f0a1a2b64042801f0066005428681e9015a166c3a28953138a016402f80630a1a031202fc05903d2166c3a28953015a0314465405983d2166c3a289c512a602b402c805f13ea018e44b8b17114d017e44f89fd111d01660f4859b0e9e2aa43a28953015a232c461888d113a2ccc059853d174202641058603039e018a023c225027100d600a801f000e14340238085155e21c2019c065002900ae5cf8014803f017c00ac06b0e86005403b8015000e01ac002801f04ba00ac35282810f2e01fa015c00700d6001400a801f04ba00d401d401580d6001c002801f002a00cc43c8223116e354447c884e802b007c0038825006601ac002808503d2166406887470e8a23d44e2802b002e01642cc8747131a03443a2898b0e9a24343a78aa9002e00541408239010a271403986d50f6609b200ac9c511ea021443a80c310f6105c657878f0632114400a40599142231405e8931098e0f92015c00700d6001400f882500560212019c067003e01ac0f485990e8a27142aa808500da32bc17c8107011e07e40198aa3194e0164681835080e716643a386d508aa0c344c68c670e9e2aa434b80d1096a02141e383250c6a19d40398281037608e407481a1185901ce2cc87470daa1154068830d0646193c1e3898d18ce1d3c5548745138a23d43698017010a21d40618417195e02645908319041e14fc077824480cf001c0358005003e07a42cc8747131a25843a8860b0e8a271447a847f010a2094033802b113621e46a888bb11720a043c78c09193206d44178ba501820bda033c5e312d225dc52f402b83d216643a3898d12c21d144e286d3005628644f58455082e1e3c43e8a2b0182300c1408072805707a405f401f800e01ac3a18071003e00ac01d807700ce00142aa8b1d12460a842b08393011e01fc0c3817d039500ae038801f00d601b40f485990e8e1b4c0158067829a05c202dc8c50f1e035c1108196805702142aa8923067e1c1c072841707f5007e035801f017600bc01d8007000a2cf403f401f83d2001c2cc8745138a01b403580850e86) (ReplayFast.packedGroup 5 0x1d1c4b2828f13f200b44304027804e008c03e805104fe00de020860d00fd009e01a8037119600543d8887110b60a542cb8ae90e8e1d343a2840b081225944c6890d138a23ac26a88a7004e234c29d857515b2225c06f82bb08462a32013c01511d613543d8802708ca159c25a8173046a2b6429181d51376225a01bc03503d216643a28953006e0abc1aa4037804e05cc29189e0806b000c01d8023006a01dc274803900a100d60018023000202142008051002e00bc05d82211041000600180510076008c000807714ee01fa000c0270006008c051827f00a200ec03e800100aa00dc02080430ed2259401a85b48087015413f80a5132d00de22889cb0ed61da43b88a4512ca182c243803704f20b741588543092e2a0a01cca8500fd00de1a98d631672087a007c00f0b7900ce0078e328063003c67d402b801e1eb2014c00f11a1009e00780748047003c0304021801e235a00dc00f1191005600788de801b003c44a400b801e2292004c00f10b1000e0078003117e002404285970e8e2594200805c8013000c004800f002e219445f81e113fd00260078003117e343400788bf118202dc5744003801e000c0048085001623242008a8b118a005c2c6400b8012114400580048013003c00180090b2e1d1c4b2800d1192231401b8084801b003c00180090b2e1d1c4c589b10e8a254c3a6890d12c601bc2288541166600346cd85bd0ba100364b2835316721212004c0030012219c00788c9052a2ba401088508013003c00185970e8e262c4b289b10012237c438803113f1002600785970e8a254c3a6890d0e8e25944c58451001221bc0068b33078600a2004c5970e8a254c3a6890d19ea27143a380090ace006c2cb8747131a0a74574801502fa00aa00dc5970e8e2594228898b001a1d144a9874d121a25f401482b303b5002622886d5061a089c00788df0f5a22940f48009086a0d0200ac5970e8a254c3a6890d19ea1d1c63d84511316259400687510c16006c3c382b319ce05e400a401b88a2150467a802900d20a6433e810915d1003627a85b503ba11b2001c00f003622fc00180231a1a003c00b88bb109e165c3a8860b172a0a8400640238036000c00285970e8e2594013401b8006001401989670066165c3a3898b0e9a19a4001800f0ace001442c8d1915a223442aa802318c2061c047849100360c4c2b0800c806700cc00180050b2e1d1c4b2898d11d6078400b879b10a900ce001800f000a235c00b8e3f0017165c05787448007003c00580330006237c4b388c080070214019800b0006165c3a38965153a29644b385970e9e2aa43a289530e8e00e43cc821f0802))) (q (q (ReplayFast.packedGroup 4 0x135411d801f0065003e2e5803113950026007801900120884020801700ee01f40118055002200ec00d875d0ebe1a0c346865115d6013c0cb8b2108b611740168057004e0ad4163803d0cb20dd42b181830906335a013c03b09aa009a016cb210442065c03e802305e611ec26a807f0efe0dd429782c68037002400780850046273400c401188a231744764009801e006400b80110056006c01085970442002c0168008804f012c23b4011801e00e400c400f802e01bc007802300fa00dc028400f802e01bc0088017001e009a008c01700de004400b886715c600fc435402f84422e9423082fd03323692016c1910e8e1d1409686d511ea14bc0228254804f006c01f8020802f009c0028085006a010c00b854d1cae0be402a8023005a036a00bc0430046028c0138017005e01e400282210082116431987570b69010e0138005010a00d4021854d1cae0be40f485990e8a271401c8caf001500e60f480390109010e0138005002e02140f48599007200a406e801a80731004029402d819a025a008c5970e8e25f44c6829500221322013c02d04fe0214011840100a201f401a802708fe119402689f8805b02140138035019a00b400a8871112e10041ef8052805b00d401380cd010a00b455d800c805b009c042847f0ace10040f48599032a) (ReplayFast.packedGroup 3 0x25944a988eb13f2296415e8979025e13bc086827a8007000c00288710b2e1d144a9886115c6265a001c017007200840158003001211fc066800d0b2e1d1c3a6874515d623d44e2822100162c841ec8a47001e00a45d2882f00220a44149838709b630141d4823b18d6081455382c70cbe00ba008c0390016000c00480cd002e008400685970e8a23d40428747001e00a44178221174a291c1ec8b21138a1d3457586d300562c143438011047631ac16e82fd0182022a008c4db03be12e41c3810d01fe0fe2007c0390016000c00480cd002e008400685970e8a254c47a800f002a0f6459082210e9a2bac23f84b50026)) (q (ReplayFast.packedGroup 2 0x1dc01180a300fa033402b805500fe086c00088eb18fe1dfc3ae875f0ec61a0c346865115d6182c027813b1642059455382d906fe0ea4082802480030024001800104fe00d40668023002e1354009801c8003172c00b800300ee014403e8023001211fc05280010442056c0ed84650d061a3402486a50d46) (ReplayFast.packedGroup 0 0x1c004803508ca000c0288221002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h28 h32 h48 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3988,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1142 71),(R u48 Z2332 48),Z3328⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4087,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1482 32),Z2606,Z3564⟩,⟨(R u6 Z641 6),Z1752,Z2783,Z3773⟩,⟨Z866,(R u7 Z1971 7),Z2896,(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 (R u27 Z1220 27) 57),(R u48 Z2388 48),Z3378⟩,⟨⟨Z424,(R Z4128 u107 107),Z424,Z424⟩,Z1534,Z2678,Z3613⟩,⟨(R u7 Z691 7),Z1812,Z2805,Z3817⟩,⟨(R (R Z949 u84 84) u91 91),(R u48 Z2016 48),Z3096,Z3929⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4030,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u48 Z2444 48),Z3434⟩,⟨⟨(R u27 Z490 27),Z4152,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1575,(R Z2724 u61 61),Z3652⟩,⟨(R u71 Z727 71),Z1854,Z2823,Z3841⟩,⟨Z1039,(R (R u106 Z2169 106) u122 122),(R (R Z3205 u122 122) u125 125),(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4053 u107 107),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1428,(R u57 Z2506 57),Z3505⟩,⟨Z578,(R u1 Z1656 1),Z2759,Z3721⟩,⟨(R u1 Z798 1),(R u6 Z1923 6),Z2856,Z3878⟩,⟨(R u6 Z1077 6),(R u48 Z2241 48),Z3291,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3996 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1153 71),(R u48 Z2343 48),Z3337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4104 u109 109),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1486,(R (R Z2616 u52 52) u59 59),Z3572⟩,⟨(R u6 Z648 6),Z1760,Z2787,Z3780⟩,⟨(R u27 Z900 27),(R u7 Z1977 7),Z2909,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 (R u27 Z1229 27) 57),Z2393,Z3385⟩,⟨⟨(R Z447 u42 42),(R Z4133 u109 109),(R Z447 u42 42),(R Z447 u42 42)⟩,(R u32 Z1538 32),Z2685,Z3617⟩,⟨(R u7 Z700 7),(R Z1824 u52 52),Z2809,Z3826⟩,⟨(R (R Z973 u28 28) u52 52),Z2023,(R (R Z3100 u122 122) u123 123),Z3933⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4036 u84 84),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u27 Z1334 27),(R (R u48 Z2458 48) u64 64),Z3441⟩,⟨⟨Z527,Z4156,Z527,Z527⟩,(R u32 Z1589 32),Z2730,Z3660⟩,⟨Z739,Z1869,Z2833,Z3860⟩,⟨(R Z1051 u69 69),(R (R Z2193 u41 41) u59 59),(R (R Z3210 u94 94) u122 122),Z3952⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4058,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1440,Z2560,Z3512⟩,⟨Z590,Z1696,Z2764,Z3735⟩,⟨(R u1 Z806 1),(R u70 Z1938 70),Z2862,Z3882⟩,⟨(R u7 Z1113 7),(R u106 Z2264 106),(R (R Z3313 u96 96) u112 112),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4002,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1170,(R u106 Z2374 106),Z3352⟩,⟨⟨(R u1 Z370 1),Z4109,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1492 32),(R (R Z2642 u113 113) u123 123),Z3578⟩,⟨Z656,Z1772,Z2792,Z3787⟩,⟨(R u27 Z907 27),(R u71 Z1993 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R Z3919 u107 107)⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,(R u57 Z1235 57),Z2398,Z3403⟩,⟨⟨Z474,(R Z4137 u109 109),Z474,Z474⟩,(R u32 Z1543 32),(R Z2698 u84 84),Z3632⟩,⟨(R u7 Z706 7),Z1833,Z2813,Z3830⟩,⟨Z1004,(R Z2059 u112 112),Z3178,Z3937⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4042 u84 84),(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2490 57),Z3452⟩,⟨⟨(R Z550 u28 28),Z4160,(R Z550 u28 28),(R Z550 u28 28)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2751 u113 113) u125 125),Z3670⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2840,Z3864⟩,⟨(R u6 Z1060 6),Z2223,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4062,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1452 u61 61),(R (R Z2567 u52 52) u58 58),Z3519⟩,⟨(R Z602 u5 5),(R Z1718 u42 42),Z2768,Z3756⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),(R u70 Z1947 70),(R (R Z2881 u52 52) u64 64),Z3886⟩,⟨(R u7 Z1122 7),Z2291,Z3317,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4006,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1178 32),(R u48 Z2384 48),Z3372⟩,⟨⟨(R u1 Z382 1),(R (R Z4123 u107 107) u109 109),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1497 32),(R (R Z2646 u113 113) u123 123),Z3593⟩,⟨(R u70 Z670 70),Z1799,Z2797,Z3801⟩,⟨Z921,(R u71 Z2002 71),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3925⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4026,(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R Z1292 u28 28) u58 58),(R u48 Z2436 48),Z3417⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,(R u27 Z1547 27),Z2706,Z3642⟩,⟨(R u71 Z720 71),Z1849,Z2818,Z3835⟩,⟨(R Z1025 u5 5),(R u106 (R u105 Z2150 105) 106),(R (R Z3182 u61 61) u64 64),Z3942⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4046 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1417,(R u57 Z2499 57),Z3491⟩,⟨⟨Z567,Z4164,Z567,Z567⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2755,Z3696⟩,⟨(R u48 (R u32 Z758 32) 48),(R u6 Z1915 6),Z2847,Z3874⟩,⟨(R u6 Z1071 6),Z2231,(R (R Z3258 u123 123) u125 125),Z3966⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4083,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3542⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z1746,Z2778,Z3761⟩,⟨Z856,(R u7 Z1962 7),(R (R Z2885 u52 52) u64 64),Z3901⟩,⟨(R u7 Z1129 7),(R (R Z2301 u41 41) u61 61),Z3321,(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3991,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),(R u48 Z2333 48),Z3331⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4088,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1483 32),Z2607,Z3566⟩,⟨(R u6 Z642 6),Z1754,Z2784,Z3775⟩,⟨Z868,(R u7 Z1973 7),Z2906,(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4011,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1223 57),(R u48 Z2389 48),Z3380⟩,⟨⟨Z433,(R Z4129 u107 107),Z433,Z433⟩,(R u32 (R u27 Z1535 27) 32),Z2679,Z3614⟩,⟨(R u7 Z694 7),Z1814,Z2806,Z3823⟩,⟨Z952,Z2017,Z3097,Z3930⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4031,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R u48 Z2448 48),Z3436⟩,⟨⟨(R u27 Z493 27),Z4153,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1576,(R Z2725 u61 61),Z3654⟩,⟨(R u71 Z729 71),Z1857,Z2824,Z3854⟩,⟨Z1041,Z2188,(R (R (R Z3206 u94 94) u122 122) u125 125),Z3947⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4054 u109 109),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1429,Z2511,Z3508⟩,⟨Z579,(R u1 Z1659 1),Z2760,Z3722⟩,⟨(R u1 Z800 1),(R u6 Z1925 6),Z2857,Z3879⟩,⟨(R u70 Z1086 70),(R u48 Z2242 48),Z3292,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z3997 u109 109),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u71 Z1155 71),(R u48 Z2345 48),Z3339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4106,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1487,(R (R Z2618 u52 52) u59 59),Z3574⟩,⟨(R u6 Z650 6),Z1763,Z2788,Z3783⟩,⟨Z902,(R u7 Z1978 7),Z2910,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4015 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 (R u27 Z1231 27) 57),Z2394,Z3386⟩,⟨⟨(R u106 Z460 106),(R Z4134 u109 109),(R u106 Z460 106),(R u106 Z460 106)⟩,(R u32 (R u27 Z1539 27) 32),Z2687,Z3618⟩,⟨(R u7 Z701 7),(R Z1825 u52 52),Z2810,Z3827⟩,⟨(R (R Z975 u28 28) u52 52),(R u48 Z2025 48),(R (R Z3101 u122 122) u123 123),Z3934⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z4038 u84 84) u107 107),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u27 Z1336 27),(R (R u48 Z2459 48) u64 64),Z3443⟩,⟨⟨Z528,Z4157,Z528,Z528⟩,(R u32 Z1590 32),(R (R Z2747 u113 113) u125 125),Z3661⟩,⟨(R u32 Z742 32),(R Z1874 u5 5),Z2834,Z3861⟩,⟨(R Z1053 u69 69),(R (R Z2194 u41 41) u59 59),Z3211,Z3955⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4059,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1445,(R (R Z2562 u52 52) u58 58),Z3514⟩,⟨Z596,Z1699,Z2765,Z3737⟩,⟨(R u1 Z808 1),(R u70 Z1940 70),Z2863,Z3883⟩,⟨(R u7 Z1116 7),(R u106 Z2265 106),(R (R Z3314 u96 96) u112 112),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4003,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u32 Z1172 32),(R (R Z2379 u109 109) u112 112),Z3353⟩,⟨⟨(R u1 Z373 1),Z4110,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1493 32),(R Z2643 u113 113),Z3579⟩,⟨(R u70 Z661 70),Z1778,Z2793,Z3789⟩,⟨Z911,(R u71 Z1997 71),Z3052,(R Z3920 u107 107)⟩⟩,⟨⟨⟨Z162,(R Z4022 u107 107),Z162,Z162⟩,Z1269,Z2399,Z3405⟩,⟨⟨(R u27 Z477 27),(R Z4138 u109 109),(R u27 Z477 27),(R u27 Z477 27)⟩,(R u32 Z1544 32),(R Z2699 u84 84),Z3633⟩,⟨Z709,Z1846,Z2814,Z3831⟩,⟨Z1013,(R Z2061 u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3938⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4043 u84 84),(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2493 57),Z3462⟩,⟨⟨(R Z551 u28 28),Z4161,(R Z551 u28 28),(R Z551 u28 28)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2752 u113 113) u125 125),Z3672⟩,⟨(R u32 Z751 32),(R u6 Z1909 6),Z2841,Z3866⟩,⟨(R u6 Z1063 6),(R u48 Z2228 48),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z3961 u109 109)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4078,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1453 u61 61),Z2579,Z3522⟩,⟨Z609,(R u106 Z1733 106),Z2770,Z3758⟩,⟨Z847,(R u70 Z1950 70),(R Z2882 u52 52),Z3896⟩,⟨(R u7 Z1124 7),(R (R Z2297 u41 41) u61 61),Z3318,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4007,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1181 32),(R u48 Z2385 48),Z3373⟩,⟨⟨(R u1 Z385 1),(R Z4125 u107 107),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1499,Z2674,Z3596⟩,⟨(R Z682 u94 94),Z1800,Z2802,Z3803⟩,⟨Z937,(R u71 Z2003 71),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z3926⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4027,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1293 u28 28) u58 58),(R u48 Z2437 48),Z3422⟩,⟨⟨(R u27 Z484 27),Z4149,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1549,Z2712,Z3644⟩,⟨(R u71 Z721 71),Z1850,Z2819,Z3837⟩,⟨(R Z1027 u5 5),(R u106 (R u105 Z2152 105) 106),(R (R Z3183 u58 58) u61 61),Z3943⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4047 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R u57 Z2502 57),Z3495⟩,⟨⟨Z574,Z4165,Z574,Z574⟩,(R u1 Z1644 1),Z2756,Z3716⟩,⟨(R (R Z789 u96 96) u112 112),(R u6 Z1918 6),Z2849,Z3875⟩,⟨(R u6 Z1073 6),Z2232,(R (R Z3259 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4084,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3546⟩,⟨Z633,Z1748,Z2780,Z3762⟩,⟨Z858,(R u7 Z1965 7),Z2886,Z3902⟩,⟨(R u7 Z1130 7),(R (R Z2302 u41 41) u61 61),Z3323,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1148 71),Z2337,Z3333⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4089,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1484 32),Z2613,Z3568⟩,⟨(R u6 Z644 6),Z1757,Z2785,Z3776⟩,⟨Z870,(R u7 Z1974 7),Z2907,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1225 57),(R u48 Z2390 48),Z3382⟩,⟨⟨(R Z443 u42 42),(R Z4130 u107 107),(R Z443 u42 42),(R Z443 u42 42)⟩,(R u32 Z1536 32),Z2681,Z3615⟩,⟨(R u7 Z695 7),(R Z1820 u52 52),Z2807,Z3824⟩,⟨Z957,(R u48 Z2019 48),Z3098,Z3931⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4032 u84 84),(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u48 Z2450 48),Z3437⟩,⟨⟨Z496,Z4154,Z496,Z496⟩,(R (R Z1581 u91 91) u96 96),(R Z2726 u61 61),Z3656⟩,⟨(R u71 Z730 71),Z1860,Z2829,Z3858⟩,⟨Z1043,(R (R Z2191 u41 41) u59 59),(R (R (R Z3207 u94 94) u122 122) u125 125),Z3948⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4056,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1433,Z2541,Z3509⟩,⟨Z580,Z1693,Z2761,Z3724⟩,⟨(R u1 Z802 1),Z1926,Z2858,Z3880⟩,⟨(R u70 Z1093 70),Z2243,Z3295,Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3998 u109 109),Z35,Z35⟩,(R u71 Z1156 71),(R Z2354 u42 42),Z3341⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4107,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1488,(R (R Z2619 u52 52) u59 59),Z3575⟩,⟨(R u6 Z651 6),Z1768,Z2790,Z3784⟩,⟨(R u27 Z903 27),(R u71 Z1988 71),Z2911,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 (R u27 Z1232 27) 57),Z2395,Z3388⟩,⟨⟨(R u106 Z463 106),(R Z4135 u109 109),(R u106 Z463 106),(R u106 Z463 106)⟩,(R u32 (R u27 Z1540 27) 32),Z2690,Z3619⟩,⟨(R u7 Z703 7),Z1828,Z2811,Z3828⟩,⟨(R (R Z976 u28 28) u52 52),(R u48 Z2028 48),(R (R Z3102 u122 122) u123 123),Z3935⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z4039 u84 84) u109 109),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u27 Z1339 27),(R (R u48 Z2460 48) u64 64),Z3445⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,(R u32 Z1595 32),(R (R Z2748 u113 113) u125 125),Z3663⟩,⟨(R u32 Z745 32),(R Z1875 u5 5),Z2837,Z3862⟩,⟨(R Z1054 u69 69),(R Z2195 u59 59),Z3231,Z3956⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4060,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1450 u61 61),(R (R Z2563 u52 52) u58 58),Z3515⟩,⟨Z599,Z1705,Z2766,Z3739⟩,⟨(R u1 Z811 1),(R u70 Z1941 70),Z2869,Z3884⟩,⟨(R u7 Z1118 7),Z2269,(R (R Z3315 u96 96) u112 112),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4004,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u32 Z1174 32),Z2382,Z3355⟩,⟨⟨(R u1 Z376 1),Z4111,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1494 32),(R (R Z2644 u113 113) u123 123),Z3589⟩,⟨(R u70 Z664 70),(R (R Z1794 u97 97) u107 107),Z2794,Z3791⟩,⟨(R u27 Z913 27),(R u71 Z1999 71),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R Z3921 u109 109)⟩⟩,⟨⟨⟨Z163,(R Z4023 u109 109),Z163,Z163⟩,Z1286,Z2401,Z3412⟩,⟨⟨Z478,(R Z4139 u109 109),Z478,Z478⟩,(R u27 Z1545 27),Z2700,Z3635⟩,⟨(R u71 Z714 71),Z1847,Z2815,Z3832⟩,⟨Z1019,(R u106 (R u105 Z2145 105) 106),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3940⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4044 u84 84),(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 Z2496 57),Z3488⟩,⟨⟨(R Z552 u28 28),Z4162,(R Z552 u28 28),(R Z552 u28 28)⟩,(R (R u32 Z1611 32) u64 64),Z2753,Z3677⟩,⟨(R u48 Z752 48),(R u6 Z1912 6),Z2843,Z3868⟩,⟨(R u6 Z1067 6),(R u48 Z2229 48),(R (R Z3236 u59 59) u64 64),(R Z3962 u109 109)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4080 u107 107),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1468,(R (R Z2588 u113 113) u122 122),Z3524⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R u106 Z1736 106),Z2771,Z3759⟩,⟨Z849,(R u70 Z1951 70),(R Z2883 u64 64),Z3897⟩,⟨(R u7 Z1126 7),(R (R Z2299 u41 41) u61 61),Z3319,Z3980⟩⟩⟩,⟨⟨⟨⟨Z88,Z4008,Z88,Z88⟩,Z1186,(R u48 Z2386 48),Z3375⟩,⟨⟨(R Z391 u41 41),(R Z4126 u107 107),(R Z391 u41 41),(R Z391 u41 41)⟩,Z1500,Z2675,Z3602⟩,⟨Z686,Z1803,Z2803,Z3806⟩,⟨(R (R Z945 u84 84) u91 91),(R u71 Z2004 71),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z3927⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4028,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1295 u28 28) u58 58),(R u48 Z2439 48),Z3432⟩,⟨⟨(R u27 Z486 27),Z4150,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u27 Z1552 27),(R Z2721 u61 61),Z3645⟩,⟨(R u71 Z723 71),Z1851,Z2820,Z3839⟩,⟨Z1035,(R u106 Z2154 106),(R (R Z3184 u58 58) u64 64),Z3944⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4049,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R u57 Z2503 57),Z3498⟩,⟨⟨Z575,Z4166,Z575,Z575⟩,(R u1 Z1647 1),Z2757,Z3718⟩,⟨Z792,(R u6 Z1920 6),Z2850,Z3876⟩,⟨(R u6 Z1074 6),Z2233,(R (R Z3260 u123 123) u125 125),Z3968⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4085,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R Z2593 u82 82) u122 122),Z3550⟩,⟨(R u6 Z635 6),Z1749,Z2781,Z3763⟩,⟨Z860,(R u7 Z1967 7),Z2887,Z3903⟩,⟨Z1132,Z2329,Z3325,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3995 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1152 71),Z2339,Z3335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4103 u107 107),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1485 32),(R (R Z2615 u52 52) u59 59),Z3570⟩,⟨(R u6 Z647 6),Z1758,Z2786,Z3778⟩,⟨Z898,(R u7 Z1976 7),Z2908,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4013,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1226 57),(R u48 Z2392 48),Z3384⟩,⟨⟨(R Z446 u42 42),(R Z4131 u107 107),(R Z446 u42 42),(R Z446 u42 42)⟩,(R u32 Z1537 32),Z2684,Z3616⟩,⟨(R u7 Z697 7),(R Z1823 u52 52),Z2808,Z3825⟩,⟨(R Z972 u28 28),(R u48 Z2022 48),(R (R Z3099 u122 122) u123 123),Z3932⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4034 u84 84),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u27 Z1333 27),(R (R u48 Z2456 48) u64 64),Z3439⟩,⟨⟨(R (R (R Z526 u73 73) u91 91) u107 107),Z4155,(R (R (R Z526 u73 73) u91 91) u107 107),(R (R (R Z526 u73 73) u91 91) u107 107)⟩,(R (R Z1585 u91 91) u96 96),Z2729,Z3658⟩,⟨(R u71 Z732 71),Z1866,Z2832,Z3859⟩,⟨Z1048,(R Z2192 u41 41),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3951⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4057,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1434,Z2548,Z3510⟩,⟨Z584,Z1694,Z2762,Z3733⟩,⟨(R u1 Z804 1),(R u70 Z1935 70),Z2859,Z3881⟩,⟨(R u70 Z1099 70),(R u106 Z2263 106),Z3301,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4001,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1168 32),(R u106 Z2372 106),Z3351⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4108,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1491,(R (R Z2641 u113 113) u123 123),Z3577⟩,⟨(R u6 Z653 6),Z1769,Z2791,Z3786⟩,⟨Z905,(R u71 Z1991 71),(R u57 Z2927 57),Z3916⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,(R u57 Z1234 57),Z2396,Z3390⟩,⟨⟨(R u106 Z466 106),(R Z4136 u109 109),(R u106 Z466 106),(R u106 Z466 106)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2696 u84 84),Z3620⟩,⟨(R u7 Z704 7),Z1830,Z2812,Z3829⟩,⟨(R (R Z977 u28 28) u52 52),Z2034,Z3158,Z3936⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4041 u84 84),(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R u27 Z1343 27) u28 28),(R (R u48 Z2461 48) u64 64),Z3446⟩,⟨⟨(R Z548 u28 28),Z4159,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u32 Z1601 32),(R Z2750 u125 125),Z3665⟩,⟨(R u48 Z746 48),Z1881,Z2838,Z3863⟩,⟨Z1057,(R (R Z2196 u41 41) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4061,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1451 u61 61),(R (R Z2565 u52 52) u58 58),Z3517⟩,⟨(R Z601 u5 5),(R Z1715 u42 42),Z2767,Z3742⟩,⟨(R u65 Z830 65),(R u70 Z1944 70),(R (R Z2880 u52 52) u64 64),Z3885⟩,⟨(R u7 Z1120 7),Z2278,(R (R Z3316 u96 96) u112 112),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4005,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1176,(R u48 Z2383 48),Z3359⟩,⟨⟨(R u1 Z379 1),Z4112,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1496 32),(R Z2645 u123 123),Z3591⟩,⟨(R u70 Z668 70),(R (R Z1798 u97 97) u107 107),Z2796,Z3792⟩,⟨(R u27 Z916 27),(R u71 Z2000 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3922 u109 109)⟩⟩,⟨⟨⟨Z164,Z4025,Z164,Z164⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2430 u107 107) u109 109) u112 112),Z3415⟩,⟨⟨(R u27 Z480 27),Z4147,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1546 27),Z2703,Z3641⟩,⟨(R u71 Z717 71),Z1848,Z2817,Z3833⟩,⟨Z1022,(R u106 (R u105 Z2148 105) 106),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3941⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4045 u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2497 57),Z3489⟩,⟨⟨(R Z553 u28 28),Z4163,(R Z553 u28 28),(R Z553 u28 28)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2754,Z3690⟩,⟨(R u48 (R u32 Z755 32) 48),(R u6 Z1914 6),Z2846,Z3873⟩,⟨(R u6 Z1069 6),(R u48 Z2230 48),Z3246,Z3965⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4081 u109 109),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1475 u89 89) u94 94),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3539⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),(R Z1742 u97 97),Z2776,Z3760⟩,⟨Z854,Z1958,(R (R Z2884 u52 52) u64 64),Z3900⟩,⟨(R u7 Z1127 7),(R Z2300 u61 61),Z3320,(R Z3981 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4009,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1210 u84 84) u96 96),(R u48 Z2387 48),Z3376⟩,⟨⟨Z421,(R Z4127 u107 107),Z421,Z421⟩,Z1506,Z2676,Z3603⟩,⟨(R u7 Z688 7),Z1810,Z2804,Z3816⟩,⟨(R (R Z948 u84 84) u91 91),Z2011,Z3095,Z3928⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4029,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R u48 Z2442 48),Z3433⟩,⟨⟨Z487,Z4151,Z487,Z487⟩,(R u27 Z1553 27),(R Z2722 u61 61),Z3651⟩,⟨(R u71 Z726 71),Z1852,Z2821,Z3840⟩,⟨Z1037,(R u106 Z2161 106),Z3198,(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4051,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),(R u57 Z2505 57),Z3501⟩,⟨⟨Z577,Z4167,Z577,Z577⟩,(R u1 Z1653 1),Z2758,Z3719⟩,⟨(R u1 Z795 1),(R u6 Z1921 6),Z2855,Z3877⟩,⟨(R u6 Z1076 6),(R u48 Z2240 48),(R (R Z3263 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨Z315,Z4086,Z315,Z315⟩,(R (R Z1480 u89 89) u125 125),Z2594,Z3563⟩,⟨(R u6 Z638 6),Z1751,Z2782,Z3764⟩,⟨Z863,(R u7 Z1968 7),Z2890,Z3904⟩,⟨(R u71 Z1139 71),(R u48 Z2331 48),Z3327,Z3987⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
