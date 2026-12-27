import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1842599 : Store4 := (node (node (node (node (node (lf 17314627618) (lf 4362543145) (lf 122610245099679) (lf 100066832859176)) (node (lf 7969822190145161576596) (lf 35738356211743) (lf 130307900334283) (lf 131955623329876)) (node (lf 125355869667493) (lf 119311039013061) (lf 132507192107241) (lf 125355869667493)) (node (lf 11879702699) (lf 121510599237781) (lf 1148553160883421374) (lf 11879702699))) (node (node (lf 1695919) (lf 4228341803) (lf 130307497681093) (lf 1474612)) (node (lf 6241394717) (lf 141300197744829) (lf 68727060930661) (lf 126459138850916)) (node (lf 22542605918217) (lf 119860593524939) (lf 1859763) (lf 22542605918217)) (node (lf 106114751783081) (lf 8191327264458147414166) (lf 3195149) (lf 106114751783081))) (node (node (lf 1243039678521868309) (lf 1548349) (lf 9076870068535266164902) (lf 138550679928886)) (node (lf 4228128799) (lf 125908377215173) (lf 139104396091597) (lf 4228128799)) (node (lf 8560118009301034107016) (lf 8707854109071898132676) (lf 1040443) (lf 8560118009301034107016)) (node (lf 33538661720085) (lf 119311374647448) (lf 3277083) (lf 33538661720085))) (node (node (lf 14429659287) (lf 139100906021021) (lf 132506789404873) (lf 125357211287616)) (node (lf 105563922088088) (lf 127008023060679) (lf 132507192090799) (lf 105563922088088)) (node (lf 3984766962290204688420) (lf 132505178579145) (lf 139104060407996) (lf 3984766962290204688420)) (node (lf 9076626847213796245654) (lf 999919527894007962) (lf 3187075) (lf 9076626847213796245654)))) (node (node (node (lf 110512261243017) (lf 101717107974313) (lf 140202699579551) (lf 117659019165736)) (node (lf 1270064574955225115) (lf 140200686117039) (lf 131407411962027) (lf 125358687682646)) (node (lf 56628540153895) (lf 128106595131529) (lf 132507057856689) (lf 56628540153895)) (node (lf 12819226795) (lf 990910679573217428) (lf 141304224686273) (lf 12819226795))) (node (node (lf 1466517) (lf 103916399648939) (lf 1062977070778040484) (lf 131953475846196)) (node (lf 12684861595) (lf 9445602264933595480224) (lf 132507057873125) (lf 139653278580836)) (node (lf 128104447402149) (lf 7315497029) (lf 17114783959) (lf 128104447402149)) (node (lf 132503030833321) (lf 9076798001593970114710) (lf 3326221) (lf 132503030833321))) (node (node (lf 14295474325) (lf 68723570860085) (lf 7047274597) (lf 116560715481146)) (node (lf 14966595743) (lf 125358554284229) (lf 9298240007368016167116) (lf 14966595743)) (node (lf 129204361732267) (lf 14027448523) (lf 13946306041454304903226) (lf 129204361732267)) (node (lf 846777897163571348) (lf 6376104027) (lf 3162411) (lf 846777897163571348))) (node (node (lf 118209782210711) (lf 139101174472861) (lf 132506789388457) (lf 138551351017536)) (node (lf 23092294615075) (lf 126458200129735) (lf 140203773485287) (lf 23092294615075)) (node (lf 15906218155) (lf 14430150867) (lf 141304358953151) (lf 15906218155)) (node (lf 35737953558581) (lf 139103053766869) (lf 98966247473176) (lf 35737953558581)))) (node (node (node (lf 147339658756124) (lf 106115288703145) (lf 15772475619) (lf 131952670539816)) (node (lf 14698127515) (lf 140200551866527) (lf 1071986469458690218) (lf 138552827412566)) (node (lf 100617059377319) (lf 8560226109437932765320) (lf 9445818464107210014896) (lf 100617059377319)) (node (lf 16040583343) (lf 52232641372183) (lf 3187075) (lf 16040583343))) (node (node (lf 1728663) (lf 105015911276699) (lf 60480119693382) (lf 105565330604086)) (node (lf 14832378013) (lf 55530236715075) (lf 139104127639781) (lf 139653412798566)) (node (lf 128105521160357) (lf 14832738507) (lf 16577650871) (lf 128105521160357)) (node (lf 1080969475564880044) (lf 5973401673) (lf 3260687) (lf 1080969475564880044))) (node (node (lf 117110136316053) (lf 106115557187765) (lf 7047274569) (lf 126456320278586)) (node (lf 14966579351) (lf 47834058006599) (lf 9298240007367613317292) (lf 14966579351)) (node (lf 128654538801323) (lf 14966972619) (lf 68726725247036) (lf 128654538801323)) (node (lf 1499191) (lf 122610379350171) (lf 3350935) (lf 1499191))) (node (node (lf 84122774184073) (lf 9298023808194401697964) (lf 1080992019110461608) (lf 125357748158536)) (node (lf 55528894308389) (lf 3837319124235667931144) (lf 140203773485231) (lf 55528894308389)) (node (lf 12684992677) (lf 1761491) (lf 140204310388959) (lf 12684992677)) (node (lf 35737953558553) (lf 139103053717709) (lf 116558433779736) (lf 35737953558553)))) (node (node (node (lf 13691617436) (lf 864792845495992472) (lf 59380608049188) (lf 102266661453876)) (node (lf 120409073901723) (lf 9371806279240076607646) (lf 1941613) (lf 1917034)) (node (lf 100067236446375) (lf 1663051) (lf 2023651) (lf 100067236446375)) (node (lf 62126769446953) (lf 423386749323493398) (lf 3350935) (lf 62126769446953))) (node (node (lf 1220629) (lf 855787295844221082) (lf 9076870068535266394310) (lf 125356540198966)) (node (lf 8117414157133615939732) (lf 55531042054213) (lf 139104127639725) (lf 138554572243056)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 1024091) (lf 8560118009301034123428)) (node (lf 1482931) (lf 119311441764553) (lf 3162391) (lf 1482931))) (node (node (lf 47832447049751) (lf 103916399665325) (lf 7047258153) (lf 139650460008506)) (node (lf 1297054836638056472) (lf 56630687948871) (lf 61030076833871) (lf 1297054836638056472)) (node (lf 3020251173) (lf 16040845519) (lf 140754468831452) (lf 3020251173)) (node (lf 105015777091751) (lf 999920078253867210) (lf 3342687) (lf 105015777091751))) (node (node (lf 119309428007061) (lf 1564735) (lf 1925227) (lf 117661971955796)) (node (lf 125905692598437) (lf 114912455614601) (lf 9372026984762097385646) (lf 125905692598437)) (node (lf 1433647) (lf 50583441154068) (lf 1153061708850118878) (lf 1433647)) (node (lf 35737953542185) (lf 1826911) (lf 128653061865496) (lf 35737953542185))))) (node (node (node (node (lf 1122313) (lf 4362543129) (lf 140202699612367) (lf 102265856147496)) (node (lf 7969822186296669536392) (lf 69823350956087) (lf 130307900334251) (lf 138552693194836)) (node (lf 125356406538405) (lf 128107132035269) (lf 141303419363561) (lf 125356406538405)) (node (lf 11879702695) (lf 121510330671253) (lf 141304359002353) (lf 11879702695))) (node (node (lf 13825851550) (lf 279256166205571098) (lf 130307766132933) (lf 125356405981236)) (node (lf 4093878293) (lf 141300197728441) (lf 62129722662989) (lf 128658162139236)) (node (lf 3837174995301750325284) (lf 128656686547147) (lf 1728691) (lf 3837174995301750325284)) (node (lf 132503030849705) (lf 9076798002144061571222) (lf 3244301) (lf 132503030849705))) (node (node (lf 12147957909) (lf 35738222026805) (lf 9076870067985174806694) (lf 139650191573046)) (node (lf 4228112407) (lf 125908377247941) (lf 139104396091565) (lf 4228112407)) (node (lf 1400875) (lf 1695823) (lf 876635) (lf 1400875)) (node (lf 32989107363876) (lf 119311374549144) (lf 3211553) (lf 32989107363876))) (node (node (lf 118208171548823) (lf 106115557138605) (lf 132506789404841) (lf 126456722931776)) (node (lf 105563922071704) (lf 127008023109831) (lf 140203907735783) (lf 105563922071704)) (node (lf 11879686315) (lf 114912791199944) (lf 2089087) (lf 11879686315)) (node (lf 9076653869361651826838) (lf 1810525) (lf 3195259) (lf 9076653869361651826838)))) (node (node (node (lf 11275534473) (lf 101717107974297) (lf 1144036915261587614) (lf 1376296)) (node (lf 102815008792731) (lf 140200686117023) (lf 131407411765419) (lf 126458199326806)) (node (lf 56628540137507) (lf 128107668971721) (lf 141303419314385) (lf 56628540137507)) (node (lf 16040452267) (lf 972894631594852500) (lf 141304291786944) (lf 16040452267))) (node (node (lf 1728661) (lf 103916399648923) (lf 1044961022799544484) (lf 138550545711156)) (node (lf 14832345243) (lf 9445602264933327044768) (lf 139104396091627) (lf 128658296356966)) (node (lf 101716168335497) (lf 7315628109) (lf 17114783927) (lf 101716168335497)) (node (lf 132504104607917) (lf 1777753) (lf 3162383) (lf 132504104607917))) (node (node (lf 14295670933) (lf 35738221977645) (lf 57731273498697) (lf 117660227125306)) (node (lf 12819095707) (lf 125358554316997) (lf 9298240007368016167084) (lf 12819095707)) (node (lf 129205167038635) (lf 14027448519) (lf 2072701) (lf 129205167038635)) (node (lf 828761849185206420) (lf 423388948615217178) (lf 3244331) (lf 828761849185206420))) (node (node (lf 963870386419859607) (lf 139100905971885) (lf 128108474212521) (lf 139650862661696)) (node (lf 1351717) (lf 126458200178887) (lf 131407411994831) (lf 1351717)) (node (lf 11879686309) (lf 14698586323) (lf 141304358887647) (lf 11879686309)) (node (lf 31339772813337) (lf 121510733455517) (lf 100065759117336) (lf 31339772813337)))) (node (node (node (lf 1417373) (lf 101716973658265) (lf 128658297356515) (lf 138549740404776)) (node (lf 120409073885339) (lf 140200551833775) (lf 1071986469458493610) (lf 1785946)) (node (lf 127005338443943) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 127005338443943)) (node (lf 8781505959783715651750) (lf 51682952798278) (lf 3195139) (lf 8781505959783715651750))) (node (node (lf 1466523) (lf 105015911211163) (lf 60480119693350) (lf 116560447045686)) (node (lf 12684861589) (lf 46734412128323) (lf 130307900350669) (lf 131957099724906)) (node (lf 128104447385737) (lf 15906480331) (lf 1144050110474928310) (lf 128104447385737)) (node (lf 1080969475564863656) (lf 5973401625) (lf 3326223) (lf 1080969475564863656))) (node (node (lf 117110136348821) (lf 106115557187757) (lf 7584161893) (lf 128655343566906)) (node (lf 14966841503) (lf 56630687899719) (lf 1957999) (lf 14966841503)) (node (lf 128655344107691) (lf 16040714443) (lf 141304224653533) (lf 128655344107691)) (node (lf 34088619008038) (lf 121510733439179) (lf 3227975) (lf 34088619008038))) (node (node (lf 119307280507017) (lf 9298023808194401697948) (lf 1049465172316979368) (lf 126457259802696)) (node (lf 55528894341157) (lf 119310502125765) (lf 140203773452495) (lf 55528894341157)) (node (lf 15906218149) (lf 1794259) (lf 140204310388927) (lf 15906218149)) (node (lf 4362543159) (lf 139103053717661) (lf 1245208) (lf 4362543159)))) (node (node (node (lf 148439304618014) (lf 864792845361676440) (lf 57181383196708) (lf 105565196386356)) (node (lf 14698373275) (lf 292768064666533936) (lf 62129722712165) (lf 1966192)) (node (lf 126455515512999) (lf 129206509478091) (lf 2023635) (lf 126455515512999)) (node (lf 11216124826914795126824) (lf 51682885550102) (lf 3178761) (lf 11216124826914795126824))) (node (node (lf 29139004497941) (lf 855787295844155546) (lf 9076870068535266394278) (lf 126456051843126)) (node (lf 1302559) (lf 55531042086981) (lf 139104396091621) (lf 139654083887216)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 1024059) (lf 8560081976655523119240)) (node (lf 12550856883) (lf 119311441666201) (lf 3277079) (lf 12550856883))) (node (node (lf 1252030385236410391) (lf 103916399665309) (lf 132506789404901) (lf 116561118134336)) (node (lf 106113677893785) (lf 12027664488512367419458) (lf 132507192090855) (lf 106113677893785)) (node (lf 3288703013) (lf 8781650092566125297862) (lf 140754468831420) (lf 3288703013)) (node (lf 7010591510958326464662) (lf 999920078253867162) (lf 3342701) (lf 7010591510958326464662))) (node (node (lf 101715631349897) (lf 35738356244535) (lf 495455339819909162) (lf 1736788)) (node (lf 125906229469349) (lf 128107668906183) (lf 1974385) (lf 125906229469349)) (node (lf 3288719403) (lf 48384216432660) (lf 1153061708850118846) (lf 3288719403)) (node (lf 4362543157) (lf 12913288357382577569822) (lf 131951596797976) (lf 4362543157))))) (node (node (node (node (lf 145140366901257) (lf 3825541145) (lf 140202699612319) (lf 105564391079976)) (node (lf 1269787) (lf 140200686117051) (lf 130307900137643) (lf 139652204838996)) (node (lf 125356406571173) (lf 128107668906181) (lf 141303419363537) (lf 125356406571173)) (node (lf 12819243183) (lf 990910679573217476) (lf 141304359002305) (lf 12819243183))) (node (node (lf 1237141) (lf 105016045559979) (lf 128108474179749) (lf 126455917625396)) (node (lf 6241624093) (lf 7121298999747529801888) (lf 62129722662957) (lf 131956697071716)) (node (lf 3837174991453258285064) (lf 1679437) (lf 135255098540210) (lf 3837174991453258285064)) (node (lf 132504104607919) (lf 9076770979996205891734) (lf 3260685) (lf 132504104607919))) (node (node (lf 14295441557) (lf 35738222026797) (lf 1908841) (lf 105565599039546)) (node (lf 6375596055) (lf 116561924391109) (lf 139104127590605) (lf 6375596055)) (node (lf 10994736874783114616866) (lf 7449731143) (lf 876603) (lf 10994736874783114616866)) (node (lf 32989107363860) (lf 119311240331416) (lf 3227941) (lf 32989107363860))) (node (node (lf 14429708439) (lf 106115557138589) (lf 128108608430249) (lf 128655746220096)) (node (lf 2617548835) (lf 117661570236615) (lf 140203907735759) (lf 2617548835)) (node (lf 11611234469) (lf 131955422773452) (lf 141304358953199) (lf 11611234469)) (node (lf 9076653868811560468630) (lf 12839492372788972978204) (lf 3219847) (lf 9076653868811560468630)))) (node (node (node (lf 13423018121) (lf 106115288719529) (lf 15504023779) (lf 126455112319016)) (node (lf 120407194837147) (lf 140200551866551) (lf 129207851638955) (lf 128657222615126)) (node (lf 56628540203047) (lf 8560262142083443769540) (lf 141303419314353) (lf 56628540203047)) (node (lf 12819226791) (lf 990909030104334484) (lf 141304157569216) (lf 12819226791))) (node (node (lf 1269911) (lf 103916399583387) (lf 1062975421309026468) (lf 139650057355316)) (node (lf 10805813397) (lf 40686628405315) (lf 132507057873101) (lf 131956831289446)) (node (lf 128105521160359) (lf 14027432139) (lf 16577781975) (lf 128105521160359)) (node (lf 132504104607913) (lf 48934106603593) (lf 3211535) (lf 132504104607913))) (node (node (lf 99516339658901) (lf 35738221977629) (lf 57731273498665) (lf 1523770)) (node (lf 14966579355) (lf 1630279) (lf 8855504637150434525356) (lf 14966579355)) (node (lf 129205167055019) (lf 14966989007) (lf 8389501021) (lf 129205167055019)) (node (lf 846776247694688404) (lf 122610379350227) (lf 3309867) (lf 846776247694688404))) (node (node (lf 1253401) (lf 139100905971869) (lf 132506789159081) (lf 117661166649416)) (node (lf 55528088969251) (lf 1646665) (lf 131407411994799) (lf 55528088969251)) (node (lf 12685025453) (lf 1745107) (lf 141304358887615) (lf 12685025453)) (node (lf 3825655861) (lf 139103053766861) (lf 102264782405656) (lf 3825655861)))) (node (node (node (lf 1679517) (lf 106115288604825) (lf 59930162274341) (lf 139649252048936)) (node (lf 12550660251) (lf 140200551833759) (lf 1062978719843958954) (lf 1867876)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 127005875314855)) (node (lf 1450033) (lf 51682952798230) (lf 3219847) (lf 1450033))) (node (node (lf 1728667) (lf 102816351084699) (lf 57181517430822) (lf 117659958689846)) (node (lf 14832345237) (lf 55530505150531) (lf 130307900350637) (lf 138554169589866)) (node (lf 128105521160329) (lf 14027432133) (lf 1040509) (lf 128105521160329)) (node (lf 12282405043) (lf 5973385289) (lf 3178773) (lf 12282405043))) (node (node (lf 1237015) (lf 106115557187741) (lf 62129454227529) (lf 131953878499386)) (node (lf 8191210140627843104918) (lf 47834057990211) (lf 62129856929895) (lf 8191210140627843104918)) (node (lf 128655344124075) (lf 14966972615) (lf 141304224653501) (lf 128655344124075)) (node (lf 34088619008022) (lf 121510733373595) (lf 3342685) (lf 34088619008022))) (node (node (lf 119309428007063) (lf 9298023808194401632412) (lf 1080992019110232232) (lf 128656283091016)) (node (lf 10773348923201055662114) (lf 128106595147973) (lf 140203773452463) (lf 10773348923201055662114)) (node (lf 15906349229) (lf 1744981) (lf 140204310257855) (lf 15906349229)) (node (lf 3825655849) (lf 995415378645057692) (lf 125354526933016) (lf 3825655849)))) (node (node (node (lf 1433759) (lf 1531963) (lf 59380406452260) (lf 116560312827956)) (node (lf 1286173) (lf 292768064666533920) (lf 68727060930667) (lf 2064508)) (node (lf 126456052433063) (lf 129207314784459) (lf 2023603) (lf 126456052433063)) (node (lf 97318524526761) (lf 119311441649815) (lf 3227913) (lf 97318524526761))) (node (node (lf 46732801155093) (lf 846779546229620890) (lf 8781695141208057757862) (lf 128655075131446)) (node (lf 2214846491) (lf 117111747322053) (lf 132507057823949) (lf 139654889193596)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 1040491) (lf 8560118005452542083208)) (node (lf 1499315) (lf 119311307448473) (lf 3162395) (lf 1499315))) (node (node (lf 10671562903) (lf 139100906021045) (lf 128108608659657) (lf 117660629778496)) (node (lf 88521290514584) (lf 118211393167559) (lf 140203907735787) (lf 88521290514584)) (node (lf 4094009381) (lf 1712209) (lf 140754468700348) (lf 4094009381)) (node (lf 9076653869361651925158) (lf 999920078253801626) (lf 3285391) (lf 9076653869361651925158))) (node (node (lf 6789122479188201341064) (lf 35738356244511) (lf 131407546245323) (lf 126458065109076)) (node (lf 125906229502117) (lf 119310502125705) (lf 62129856946257) (lf 125906229502117)) (node (lf 7449468967) (lf 414379549934518292) (lf 1153061708849987774) (lf 7449468967)) (node (lf 3825639465) (lf 122610245099727) (lf 138548666662936) (lf 3825639465))))) (node (node (node (node (lf 145140367032329) (lf 106115288719541) (lf 140202699579599) (lf 116559507521576)) (node (lf 1270046982769180699) (lf 140200686117047) (lf 131407411962059) (lf 1753174)) (node (lf 1368103) (lf 119310502109321) (lf 141303419347177) (lf 1368103)) (node (lf 11745452199) (lf 8117540287063797563540) (lf 141304358904001) (lf 11745452199))) (node (node (lf 1269909) (lf 105016045559963) (lf 1062977070778040516) (lf 128654940913716)) (node (lf 10805813403) (lf 9445602264933595545776) (lf 110016382146554406048989228) (lf 138553766936676)) (node (lf 101716168335525) (lf 6241755205) (lf 17114783975) (lf 101716168335525)) (node (lf 106114751766697) (lf 9076798002144061472918) (lf 3293453) (lf 106114751766697))) (node (node (lf 12147990677) (lf 33539064504349) (lf 62129454243941) (lf 109963645616186)) (node (lf 12819112095) (lf 125358017413317) (lf 139104127590573) (lf 12819112095)) (node (lf 102816082665643) (lf 7449862223) (lf 745531) (lf 102816082665643)) (node (lf 846777897163571364) (lf 1794139) (lf 3211559) (lf 846777897163571364))) (node (node (lf 14429905047) (lf 139101174472877) (lf 132506789388489) (lf 131954281152576)) (node (lf 2885984291) (lf 126457663258823) (lf 140203907735727) (lf 2885984291)) (node (lf 12684992683) (lf 131955422757064) (lf 141304358953183) (lf 12684992683)) (node (lf 1515577) (lf 121510733455565) (lf 92369177608216) (lf 1515577)))) (node (node (node (lf 13423149193) (lf 101717107875993) (lf 15772459235) (lf 128654135607336)) (node (lf 12550643867) (lf 140200551866543) (lf 1071986469458690250) (lf 131955757547606)) (node (lf 10846928735012546469922) (lf 7969930299079227113608) (lf 9445818464107210014928) (lf 10846928735012546469922)) (node (lf 16040452263) (lf 1761367) (lf 3162371) (lf 16040452263))) (node (node (lf 1466519) (lf 105015911276715) (lf 1062977070777794724) (lf 102266795671606)) (node (lf 12684894365) (lf 1613893) (lf 132507057873069) (lf 138553901154406)) (node (lf 128104984289445) (lf 13758980293) (lf 16577781943) (lf 128104984289445)) (node (lf 864788446912544936) (lf 5973401685) (lf 3244303) (lf 864788446912544936))) (node (node (lf 117108525703317) (lf 68723839311925) (lf 7584161895) (lf 125356808634426)) (node (lf 12819095703) (lf 47833655337027) (lf 9298226494919463764140) (lf 12819095703)) (node (lf 102266259734699) (lf 13893198023) (lf 8389500989) (lf 102266259734699)) (node (lf 846777897163456660) (lf 122610379350219) (lf 3178801) (lf 846777897163456660))) (node (node (lf 3246879176145877778440) (lf 7084401006900703232156) (lf 1080992019110461640) (lf 1638472)) (node (lf 55528894275619) (lf 3837319128084159971396) (lf 140203773485263) (lf 55528894275619)) (node (lf 15906250925) (lf 14698602707) (lf 141304358756543) (lf 15906250925)) (node (lf 35737953558569) (lf 139103053766813) (lf 105563317338136) (lf 35737953558569)))) (node (node (node (lf 1679533) (lf 864792845495992488) (lf 59380608049220) (lf 100067638165556)) (node (lf 14698143899) (lf 7084410014100092207262) (lf 1071985919098699946) (lf 1884262)) (node (lf 127005875364007) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 127005875364007)) (node (lf 62126769446957) (lf 48384350666774) (lf 3260675) (lf 62126769446957))) (node (node (lf 945853788618670228) (lf 855787295844221098) (lf 128108608643239) (lf 1490998)) (node (lf 14832607389) (lf 55531042021443) (lf 139104127639757) (lf 139653681234026)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 1024107) (lf 6789194545579406164104)) (node (lf 12550840499) (lf 5973385241) (lf 3227925) (lf 12550840499))) (node (node (lf 47832447000599) (lf 139101174472891) (lf 7047258185) (lf 138550948364346)) (node (lf 1318945) (lf 56630687883331) (lf 62129856897103) (lf 1318945)) (node (lf 1417261) (lf 16040714439) (lf 141304224522429) (lf 1417261)) (node (lf 30790016876566) (lf 122610245001371) (lf 3318163) (lf 30790016876566))) (node (node (lf 101715631349909) (lf 9298023808193998979228) (lf 1080992018976014504) (lf 138551887888456)) (node (lf 99517413531813) (lf 119311039013063) (lf 8855513644349823500462) (lf 99517413531813)) (node (lf 8707709976289488486564) (lf 50583441154116) (lf 140203773386943) (lf 8707709976289488486564)) (node (lf 3825655833) (lf 1135028616360984732) (lf 126454038577176) (lf 3825655833)))) (node (node (node (lf 1695903) (lf 4228358203) (lf 128108474425541) (lf 117659824472116)) (node (lf 2214830101) (lf 292766964886405152) (lf 68726792478821) (lf 2080894)) (node (lf 1384489) (lf 129207314800843) (lf 1859795) (lf 1384489)) (node (lf 132503030849709) (lf 9076798002144061571270) (lf 3178765) (lf 132503030849709))) (node (node (lf 46732801187861) (lf 855786745484361882) (lf 9076843046387410583718) (lf 131953610063926)) (node (lf 2214846487) (lf 125907840344261) (lf 132507057823917) (lf 2214846487)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 1040475) (lf 8560118009301034123400)) (node (lf 1532083) (lf 119311374647496) (lf 3244315) (lf 1532083))) (node (node (lf 12282175639) (lf 139100906021037) (lf 128108608659625) (lf 1572928)) (node (lf 105563922088092) (lf 127007486189767) (lf 132507192090831) (lf 105563922088092)) (node (lf 7315234853) (lf 132505178595529) (lf 1153060608667254972) (lf 7315234853)) (node (lf 9076653869361651925142) (lf 990912328639266970) (lf 3252619) (lf 9076653869361651925142))) (node (node (lf 7969714099905612644488) (lf 35738356211759) (lf 131407546245291) (lf 128657088397396)) (node (lf 98967590600869) (lf 128106595147913) (lf 508966138500743216) (lf 98967590600869)) (node (lf 7449600047) (lf 121510599237829) (lf 1153061708313116862) (lf 7449600047)) (node (lf 3825639449) (lf 140202699612375) (lf 98967321215016) (lf 3825639449))))))
set_option maxRecDepth 524288 in
private def p1842599 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a6c19b823905220a3414280230c6e197c015836d0cf6035c33782b908aa105a06bc67b068609e434a809d093214e434e853f0d3e1a1c06b83e30792157435f845301d21a5c16f859308fd035e33d86950932111c2a980b90d7e035c22981f306f2106414e80eb0382151a223c67b06861a542bc8355088e120c2c9c2b7082d151e0e6862089ff015c0ea44898212074a223c445088e10e434b44838d0e114c0f981d503a6106402c810701ca000422185930dd21a5a23fc2790ade0d6c1ae845303e6074c20b841909fe039415d81970dc90cde01a8094845f02541b986930a7e1a7c291839b0dde0a4401a8238812b08bc04a869f0a7e0ac204ac22f012a1a7429c82b181361a4a11ac33f091d0256117839b012a158404784b6812b0a041178235073602ac25b8095091204ae2ad85650a490256140814b015600641f8867b046612dc37c869b06760cdc11a814d091e146420784110b021a5434b802d012a111c0118355080e151c343863703ca077c083811b025a04ac21a831105a619ba117c48305020e6c15883e10d2614fc34f85390d3a11fc36984b70aa602d42bf8279045e0a3414286370cbe07cc0ea870180aa00da369c48305020e6c15883e10d2614fc34f85390d3a11fc1f1814b091e156c28c85210b0a160432f8279051a18dc0f981d500aa00dc01c80b500320fc433d86d306f1120e1cd82b107c21a4c29f869f0dde0a44383447f890608e428e856108fe1602241c22f0aba15a42b084830a490ac61cd8281029a052c15886930a7e14e434f869d0e061c1438087090ade1572384c39b0e0f06fc11c470588fe15ac2ad47038a42120c2ad856f04711c06247855307ea08bc2ba852487eb08e428e857a85630f7c37f869f0a6a1a7415883ef00310e6e140814d045a0fd434f839b0d3a14e4349837307c21bfe20286f58806008a1cdc3f50d3e0a04112822d045209040a6814b04c2095c12e86eb0032197c31086f50df21a6c37e839b0d2d1bf629384110a491be62c184dd0af61464247439b83f6090422781c3038a00e437e84d3091e146437c8581006e0fe402a80d10736008c20386868dfb00e4219843101ca1be428c85290a56123c34386370dde0b6416b810d01761b5a37dc5950b26000237cc525091216042bd803707f2155c02a80d100460d3420383410d0e0b4c1ca866f057a1afa37ac6210a3e123c26986ef09ba13a405d869b0dea1a5a37bc1e703d2077c31b46f586e21a1c28d844f03f610cc21881c3020e0b6416b80e5006200040f285930c6e1ba62ca810d0da91b8e00080f30dc50fd6140822d029614d429f869d0d26098400c82b187da0dcc1ef428185020ac428f8521047a0fd4374869f0a6a14fc34e869304c2097c1ef86f387da0062374c3f505020ac4290823d047e147c148828f0dde008c24986eb0d3a14e4349840307c10fd614082b10a4208f411f83910d3e0a44147802306360c7c37442b185020fd4158869f0dea1bbc24b849105021bac34e85390d260c7c011828f0de51bd6158869f05020a44379c1bf047d1bae13084b68dd31a4c29c869d0b5b098412f801885630a0429a853f0d3a1a4c158839107eb06fc11e43918a6a1a7413086f28563125425b826107de08f429183de8503026c14042ad8922125c0ba833300310a0615680a90d260a0429c86e8855b021404d802d037e00d40478027012a1a4c11b853f0a7209e437a869f0d3a0a341478285096e18dc011865f0dd612441a1831b069e0d4418c8519081e10441d485610d2a1a5c34383e307ea07cc0e981d50796042c086805900ae0e4400d85f30b5a16542c98001055a0ac4157866f077a0e2a37ac0cb0322008c27783530d3e1bac29a853f0d3a1a4c04984b685031a4c29c869d0dd6090411380a90456095c12f825d0cbe006431083310636025434985390d3a14fc34f802309e200d4248840f0822156434a85830d361b040fd81c3038a03c407982810c151bce29a853f0d3a1a4c12f86f1863a0062375c49301360254349853f0dde1a7a140c6930a721a742a18699096e14fc34f802d0dd60a0424986ef89e213bc011428180720c94198831b065e008c2788491032614640ca838d03ca0a6c14f867b0c6e0a0404f803d002203642d085e50b851bae01c8325020e1bac198831b065e008c0bc811302221a5c31b843303a60e3426b82810cf6006c01f85ad0ddb00442ca85a08dd71254249841109a610cc34b46e9896e1a72373c4d508651b9600086e38022163c2f0859e8dc3114c20c46df86660c8a36ec2d3086112de25c84b700311b6e18f840307b1151e1ba83430042123c20886970926050c20785210a320fe420384030d0e1afc34985390d3a03a42bd855b02ce08940a740e98d2a11242c2865f03e60e541c9805700b20b5c2f985470c9a03a436cc10b021a1b5e000801b0b2617942d640e983a610cc0bf801b0b5a16542c9800101d203ac077862104ba010c0e646d58b5a006a369c67b07561afc1da83b70cde17cc03083a507460b741ff84090d26008c0a686d18a8e1932367c31506260cd41b246cd80a20e2a365c6c50d8e1b2c07d863104021802365c6c703ea07cc07d86048d931a1c1d8866e8d8f079c0e386c58d8618c40fd86168d8707b40f9861a8d831b04350844f0d491b0622484530d591afe33d83af0d0d) (q (ReplayFast.packedGroup 6 0x1e6208848e80eb01e403a80368e230ebc1ca470f80ae0e5215cc2b906ed1c3619183e08e17160c2ad43378a520cda384c5830ab11c1e20985248e0b0c8c1ef470380ae1bda37cc10908691bde13d81d48de7126c22984168ddf015c0eb403b80760712374c03d06f51b7e0fd824303851b6607584990831115e24d84568b3f167c008445788ae174a369c2d307251b2e01e83788d8700f40e245d38572105a1e4c36f079109ce19782ca84e309cc00982708b870dac1ed43918b1216f41a184c1072116f62ae855b07e611521a1c26906850ce619c8335084d083610681dc8b730cec16245af86760b2a133c267098a131c2d745b384ce130c26085af8b420064134855c84cf15642ad82670b430fbc379451789ca0d7c28b4599850e15f22cac4610875164e08381d28b23113c36e458f881e14922a3c01b0b3216ca2a1c521092114fe04d83e084bb09742b044bd897a006229cc2c1084d11562608454868f14ac1438346894b101c241c4f30af111fe0c6802288ab130c00c4447836e08e2215c40700450f2e0dd852b03be0a8c11c43c987fa0c7c1f0439b898e00621c8c3f10ab10da60da8524868f06d410381de8687099c00c433787fe0ea2192c5850ab10c6e258855a85ab0b641c9834708610ac62d785df0ba50a0616982f084ff0da41dc83a484c709240e1424b86760062116c263003108ae198822c844b10ac214833d097e0062043c3570322008a015c02b0d32150c349809b00561a6411280870a860874349422580561a642a18693013600ac34c85430d260dcc01586990a6e1a7429e869f0a861a4c04382250dfe0a3c11585850cbe0ffc34383f907be092c2b0824104c2097412f8621003207ec19781c500720e3435f839500aa06fc01b424b80561a6429e869f0a861a4c20186de84570fd42bd855904c2097c28d801906660f7a112c08700561a6429e869f0a6e1a742a18693044a15ac2ae826104be00642ac83330496148c11583de849700ac34c853d0d3e08942a186930aee1bfc0c5822f813608fa116c3330ab108960158699010e150c3498131826208761b983da826300ac34c8543056103a6148808f851e008a043c1bf00561a6429b869d0a861a4c1f683ef0032097c043809b0471021e043802b0d3214dc34e85430d260fb41f7801904be14f434f828f0dfe023c071c09b0479035e27285830af1025602c86d8811f08cc045c37307c1021e01586990a6e1a742a1869307da0fbc00c825f07d219ec1f1853d0d3e0f4c1e783d5047a08e40b4814704f20a14148828d01d2197c0118637069e07cc0ea8055075200dc35f803180720de2015c2810296053401580950d3a035c34f803100460a44047851d010e0cc400c8261011608e2043c0d70d3e023c295863701c60a0401580950d3a087433d8687010e1a54246848502961584120825704c2097400c86210d860cbc098408f81ae1a7c140814d0062008c14880950d3a038c33d802b043a1a1c04386950916123424285810af61bfc06885850cbe023c2b08241045209741908621065e1bdc098c1c301d610b2047c0d70d3e0a040a6803100460a44015848b0b020fe407180950d3a08742bd86bf0d0e0e5406880c9019a19ec0438695091a12140a583e30aae0ddc1bc8239055e00e40dd81b7085a109c31b80ff00ae04c4099807d0be500c604a869d01c619ec06b869f050200ac10e8687010e1a54245848d090a052c18d834f0032098404781bf0ac2156c07482390a4a0f8c05880b50b0a09e414680310d7e18dc3658377055e10b421381d503a6015c08385f308861a5c084860b026204cc03e421d891612340a6852906e20584011834f06a20ea40cbc02f0a490586294829108121602071c0950d3a00ac140814b01c60cc41f9801881c7025434e80d70d3e0a04015848d090a05340a585610ab208a4116822504ae098400c836d06360cbc2928023071a159c012804501b3038c06a40d7812a1a740158281029a052c29f83910d260c7c18e83730046006404d81bf07de035a043c0950d3a0a04015814d0296021c1208229045a095c130825d0cbe0064310831b0046036428d81fb038a00e401e803700ba17ca06cc281029a00ac0a580950d3a021c13080190636008c05d832504ba188412b865f044a08a41208375071e122c2c083f901a21afc37b8395072607140e1803f007a03bc07980110b3e16842c885950b1e16ac2dc85c30002016c06c82d5053a09fc00d4087812a1a74140802b090a15841ba838f012a1a74140802b09161234242814d02960f8c1988019013a02ac074808704f20a14148828d0cbe008c31b8343069e0d442bc85830d7e1a6c0f98377056e0aec24184a50022074c2cf81070b22110c2c7869702160002043c2810056121404a869d02960cc400c80ab01d20fbc349809d07c60dd41c7848b063205340a1821d0af608e42c085850b0606dc1fc83510cbe1afc34d862100460ddc05d82bb0796021c2de85910b3e0044252824b01e6065c0b0409580560a040a6814b0a6a14e434f8693063e0c741b980230032025404d81bf052202dc11c40e98a3a156c2b4823881af08e406983da812b0a040a685350a721a7c34986ff01360f6a015c281029a050c1cd80950a36147c291837106e61a4c29f85390d3e1a74117848f093212dc25884ab0d2a) (ReplayFast.packedGroup 6 0x1fa619883228fcf193c07886028e431c8430047e5819e0a5a3f1c01307ed1f8632a84a10c9d11062be84410af10cb61a4832d06c91f7e08881dc8fbb0a4c278857a89ef064427b4441819e021a0c7c18f004501a603483a283d707ac27f443d888210f23b1c3590ec5129629484a48f8713a43e147db830e053a3ecc34f05cd1086210833c8faf011401b47bb83f61eea3eac3bd07110cde1b783368fa713742c382850af51e362c28296841b0a1c10645958a4e138c2ca45d9895615622a3c78d03890fee2a385d907f50a7e0cc829e8f7f079409681de8f6301141e146d781360f7a1cbc3af072d110628c84408b3701441c440ed8a4e1efa002c1d700ae074c061843305a605f436b801b01da166c00242b9876a0ae20f0c1e10f62077a12dc25904b600623e8c51d047208fc05b816700311f3e04b83da8bb70cfc05b80188a9b15742ac826108a909b625b826d0ab9129e2c284f5051215ea194c1fb049e1f0429b81c30a9a09340af86e3065200442ed84a6896b0dac25a85c28f9b17fc31286170c36172430c47cb89121a2a1bcc3050b7100fe01f8378867b0cf416347c9877a01fa114c16704511f1e0b2814e815b02b415440dd816203723e2c1ed03851f0e208852708851f0612785508dc70aec15b86e28f7f13a42bd47bd8b0615ea3ddc24f038515362a683768b3314ac2cc47b989be123a3dbc4ef080616023dac5810a0615f23d9c28d0b011ec60c6811a8f5f161c143857a81cb03940e1415b82b60a6a37bc1e90ded1dce0a6828f047d093612687728f5b0fa43d5c36b07191b0e28d8578814b07fc36140a3875e0de2050c0a3053a028404f83788147029405183788f530eec1d142298452053a3d3c14d0921048e084812283df06640f746e581960f8201fc0f301de00fc15d82b70dc912d61a883de8193032406f44b3896a12cc00c46d785ae0b6436b47a584d609b400c424b8ab61564135826d04951e8e28e8239047e059c13b47a18472059c11f46d180561b423cfc53b00561932371c0ef0dc51dbe208876e880f14a420384f30b011d8629087608d9707f4365445981e2116420c479d835614520acc0e702b205123cdc2f5058d0e6e262839a8f330cbc163479785a60bba34fc5410d3d1e5604283e08f270c743c8c495091e062c0a7473f8e7e1e2a167c2cf07251e3e2a286b68f1b00e41c6478b86d60fa41c44789891e1e1e2a983d883f3090c0fc478583aa19023bfc77f07b11e0e1b98781837a14923bfc0cd07bd1df608b8442848f12c42b0403b848e00ea3bdc32d06c5030606180c100dd1136226841a8ef30c741b1477785820e12115c3e90ab215741b5822a898f15742ad84c70b4104962078428800b00140924121824210d2159c2b306ed1dd61238773807e07123b6c40f096a10b2115c34304560cf41ef80270719078e2ae855903c60f6a134c26907da0fbc3b6477186a21d4a3b7c4db087116a607586de86730ce41b141f9833207e414d43f38b52168a1f8c26907e60fc43b6c4b70686156a134c5590aba09a425b42018eda08040fd85fe8edb18140fe861a8ed71dac0fa81fd0c2d1dae2ff81ed0c01177e12185de8ed30524249430186020c1428942058ed2180410285ea8ed307dc0fa85e6893f18f424f86388ecf12f400c82c308591d962eb848e8ec700841a88761892e17740a7475f88c210e23aec53b0a6e194a3adc0d100d50d561aa82ea8eb3127c20b449d893a1acc24f86a48eaf0d6427c801d08151d562818507091d1d4629d85350cb1127624e84a10d451d0e0c380228e4318e4131861687671a1c1d985f28bcb06e41b685248bc70f9c2f1426381e2098a2f1c3cf07d6177400c45e1839607240b881008bbf07e436541ef84f607bc14d45dd891e05a424b45d182ca03fa2e4c27b03de12221d6c3ad0da517160c087508023174400845978bba165a000c5dd000116de2ef85c48b53177c2db459d8bbe16722a4c5e50a9116962f085c88a93178c2a440118b5200422d1c5a30021165e2d280108003165c00045d383ee13fa1ccc3b10731112e22585d2806b00cc01a470d86e61c322d9c3730e4116262c485b28b23103c3a144d589aa16421e5c28d07951d4e19783228e1f0ecc387475182c606c23a7c0b707ee1d3600b82768e970c7c1ec4749863e123a2c9c59308751d1e18f841109d6123a1adc31f06b51d16293857a8e8712cc247832f084d175e25684af003116ae25b855a803716ac00d417f89a60fe42bf417d82fe05f40e945a78022175c2d3474180ae07ac0eb45438a8608da39fc03903891c1e2748580862b032406e4313862a0c4c19a82ca8743146c1d044cb87fe160225fc36f0a4912f625f84bc8993132400b84ca806b00d438341e387b205d4054822b0031076e0f1851d03b50e6616983988e7b0a8c15081dc8e77005400b826e8e7309ec0e9473789ce1cd6147857a8b5717842d545bb816611522d8c5810af20a142c6405b8036016c2d885dd0b751cce24683e08e63113438b472f829e1242386c02d0e191cb6246823e8e47160c27187228e5714a41cf47298a5215e2393c1d5012a074a392c2d3072d1c8e29385788e43026c386471f8a520e8a38ec571091d1c6e26a84308e33012c0e6471781e2106a38ac499082d0ac6158801a8e27042421946cb81e2070a1dbc3b70d95))) (q (q (ReplayFast.packedGroup 6 0xf3414c80cf074214cc41a81fd0d0a0ebc42e44f9879e123c1ac84f886f30dfc1bc44c783f2042443a841f0c2a089c43b83e3055e16e41bc82f5098e0a6406783a110f9131e1f183cd907e21f20fcc10910ea107c11381f9079e15dc247422d8a7619220fcc22710e60f340848875083e1094113833b0b7211ac233822d06e6185419d83e303f20a2c13383f7063702ac1f0831f004507e613c82af0d7e0ddc32486070d02196c0fc861c845b131c41a852307a608b4247849507ee00642b681670635131e28e8569045a1fec1fb43cd90ea107c113836f0a521494125837f005e0e8a125c5b906f20bd43954109844e218c084822710ea107c2dc830908ba11ac29e83cd07c609e4157856f0aea149443d83ef04ce131c12580c9048206f40178029042e1f3403e803c90f70ffc35f83dd90f614ec1ee46858c921504342422d816a02dc0e641cb8412072a0bec22d02f90426113886310ea107c11384450b720de417a845d08d6119c084853c90fb1afc34f887b86ee1922084c3e30e5621e435f82af06ee19fc340867d0c0e042431942678b0a099a43cc52b0f0521de1f487508ba71a7c325862f0ba617b2103c1b5040d21d611385af10e70fa4438c69d10df14ec326486d8b0e1e72435c6410d5e122430948698a76193a433c2610045072611681c890cb00b41f0486387d2208a42fc52b0f010f763418691075f0ebc1bb427f86a204c2113c22704fe107c30a83dd10be034c1a846d784b6073213fc6d70d620f7442f835110be1b5c358836b07ba089c0108191051e18543b185190f320c1417a8389004a09fc205485f82620f7236bc6d707b91d8e24784930a3e08cc1ef43dd844e0f7420f861510be034c3b1802290bf089c1ee841f0c2a210e37a874b86e61d2c01146f58196087229ac7cb05420b121eec6f5044e0f74358836b10a6008c25a8359004e210c29a48598db6008a29ac7990a6a0b1a429c36b07b20f6c3cc802710851bd611383dd0d620dac15780210c2a09843cc8519063a0c1417a8389004e00942e1827f081606140c48445051215bc2ac885f01d6106c32786b98a761a9a1eec27307ba0984011837307b20d641658535802e201a150c0170f2109860c88769100d089e35c82a10a6a1584113825f04c220dc00c82bf10a514d615086f50a690d4601183510d79214e3e586bc8deb216414786f502610a8642982a110451c660dc871880e701cc09b47cb865e0b12033c0670745182631a87cb0c11218611681cc90a7214c29e485f809601241388177003121762a0864a90a7214c2b785591045216e325870f0bd9216600f875307b9215e12180a490a7214c1b983db07b2032c3a9885580420a5a429c6b9083e14ac1b988518a4a213e01983da8d731ae4427809b106d213e35c836b104620dc2ac80270f160c143cc83d90ade14f20e5c1b5039521363f3861890971904315869103d617f2103c2070bc10ff61fe802290930bd417248478a7619523c7c6530c9e1bcc32a433586060cd41b146e78a1a11b42c3810304e205da35cc6b90daf09cc35ec3730dad042608486e68d77100c1b983d88d7309cc1b9882307b21ae429ec6bb0a8214f432946bb8f1e196235cc56f0ab11ade1d2840a8d6b19d41da867e8d63034c06585c2893b127435386b509361ae2354c6a90d6e1bcc35d45358a6a1af201ec201038a1a5c358803d108b18cc24486068d63179c24485ea8c5b192405285ec8c2b06440c4849083fb185431681fd0c2a1ac4244864287bb034c06583dc8ea31d4434f865690870c141c44841882e193a41fc36f0a620e7a411c75d0cae151435a42878a560a1c411472b86de1caa41ec3430ac120ee18282f5073d0a862b082a10ab11c5e31686150e2e1aa229ac5350a6e1ada35ec6bd0a7a1ad2352c6110d4a116431448398d121a3c379868c8ecb1fbc31544838a4e120a1a2c6b90d6a1bcc35342db8c52189c37986228563006418e876482fb03ec10881ce818709ac261855a800b04242198345000a075c0e9817d05b6030c158483786d612d43a983de835f1454287818102c611a40d7483583721492419c5210395117e20684390886117c08c437186e201941d448318a7618ba417c05f04351ef627387bc905b04440f2482b8222076a215c829081210aa16fc4f305bd10ae215882980ce20a2275c4ed09d6008a414c371075106c609f813d02d606c23efc1b504121f7a413c53b0c95209627a8022904716342bc40a780fa029c06f482189c2207e0d18512874f053c24943a187420e9a132c50d0a0e05da116c2650459080e10183da8de30dac2e1820387b2024c37841f783ee17bc0f985ea83ef080c0fb8630898313043d2454d89ea15ea129c25504a600620aec5830a99056e0ae815a903b08cc3fe44df89be1384011481b808a1f5216fc2df087920662248416902f12ac249472587d60f9c00c43b187621c9240ac1710209204e0b981cc902315ec0c781e4901f12dc248480d86a6202e1b783e1005a0cda404c3e707bd201e3fe84928ae714642b9848e900b0b54401c27b100307cc39347ff89ba124c2bd87fd8312053a3fdc3ed07de1e942d5426d84da1562190c34f06411fe627a85808feb034c3fa47f783ee185a3fac0cb07b51fce14a829300451fc629d862a8fdf14dc31347ed89ca15e23f5c0570bd1) (ReplayFast.packedGroup 6 0x1d61b586db0b1a008c27886590eae12442bf87db071217141eb8073878601d40398036800706bc068836b10461b6c03c82c1084a107c06982af088a1494165858d04260ffc2b586c91092124426384750052008c3a1838903020f0c10a8137000621bc3578691050219da109c0330b8506be068836b10461b6c19a8079084a107c26e849104260bd42e185670a2a06bc0d581a5029d0bd6048872b0ecd084e4118079083e1374068836b08d2116c069857b0b0e1e0437341b38c9618d432e827b0c1103461b98079083e034c0d9821310461b6c29a846b057e034428e852b05920bd42b3857107ae124401186590302006437380ad006e1afc1a140ad816602b21a1c3f900aa0e5434342f5883e1b6c29a82bf07b60a86048872b0031034603c841f10461b6c29a82bf06120c1415081b30d7e0abc29282f50b1a06f41a183f90ad6123c1eb8029004606e4017865900320e94068866a874b036c03f40d1874a02e406d80d0874b02bc03f80d18a7603421a1c41f10a10bd636d80d3059715ec278802285931c741ec42a1883e119c29a42738ea6098c201857e8427107c22e85270f96149401983de83670ffc29483d910761f2a0a9c66704f618fa066c1b30c6501e61b9852d0dae01e4066801f0efe1d4c18e8561068615642c5852d0dae03343bf82730f320c143c58405004e0f6a068c85b0c5d0336068852d0dae01e406980cd08de11c4182830905ea054c2b082bd0f1615644298241107a1e9401c80270166162c13784b507fe159c2b5816d02ce203c29080250f7e206c0118193020e07dc31b81c503ae1fac30f41538dae0b2c1398015002e0f641ef8303006600b41fc83a5010a100c1ff80230f2213c428c84931106158419281430482037c03f863702a6216a0d9c27b0cb5054e111827b025f197438785ee819b034429686d700f2034c3a382a1019a11dc429830505ea1004263840a81a314b436b887300f20344237830503b609cc1ef853d0ab2159c01a40d180f20abc09780d10d5104be29686d710e601e4069840307fe149c3a983df060606cc2b0878b0ab20c9418283c30ad600cc01182c708ee149408980170e76054c1098193025e20ca0d9c52705960b24011801708ca129c27a80330366054c0c984370a491d5e397831d09220524226472f891e062c24a45af83da07fc2f543a58b5e0b2c139801707be1dfc01687910a320e943ab840b092600840a7472b8cb2008a390c7250e2f0f3c01186e989e21da235bc4a1103119ae341862b0dd217f2041c7c90106085406f452d80f20abc222852c89db13b42a8452d8a5a1a7232cc4f102921242321c0970045174e21986a08a8314ec328452d89d613b629d87e089d714ec42040cd88ca1d1c20882a10f320b1c42e848f101213b40668022898f131c26fc5270e0d131e208874701da10142b587c30e861242200c4110e8e14b42638401004613ac248844302921f6a150c4110541136e01183a7822222021d0c4f50226110a1c8c58104c60f62141c837004e0e22131c3530ea504a60b381cc81a315043c7407981a61cac13186d70e12034403c83a108da0cbc16483df06061dfc2b08391010a00b401982410e76137c094849302860a0c2a0864c850719643358643023709ec11140d18a3e0dac2ec82730ea901e6395807908c20bd418280d304c61b5c38482af088a17642c485610a060e9c15e878b0f4a0c0c42980b304de0c7c0b3880f0a32148426d840b003a0344022811b03ca1c5c34f85d30c8a0a0c31743a78dae0b2c139801707b20f7c3bf848f074e00b428c80210d6d098e39582630a3e0dac150c2cb04e60a82131c2630ea1136e01283a4891b079441781dc889b012400c4303804e0f7a03cc79908e6136c03c42638e561374226833b0b5e1c94163830310da1cac226833b0f360b1c181822701a621d426e85af0e4a0e843908681091a1cac19d80d310ea13742d7872507420e0c15787b50afe146428e875509220f540b28167039a098c01b472189ba14ac3da848d880a0f3c3b48022889b1cac26e80d310fa0c0c24685870af61e7428a8519034a1cba131c0550ed6098c3278603109a113432842638e42075413d86610c0a098c30d448d81a61cac43e846d10ea1234373c79f0d0112360de80d30e5614ac3da840509ba15ec43e83050db6149443f8883057a0e2400c802707be012c24686e6910709cc011849307be061c440c02d03c921fe00a82cb00920e2243ec0d30e5621d442e887b87f20ffc43bc6c90f3e1a4435786d30ced21d6230841101da1e643aa472b8e5614f20edc837004e1e2a094c87508e608240e5812903b521d62978525086e0792439c3d910a609ca435c6770d5e1b74348449f8c72127c20b485d8f320b1c19d83d8907f03c4315472b90461c2436bc3e90b5d1a160d285148d03195c30986410cd207d413d886a8a67160c411452384f6198227cc189030a05da263c52d073d0ff631c81ed0c450f360a5849481a700ac06943a188d211b4163435b837e14921acc521006d0a6601184df063e124a125c1b704b607e40b280e2844f100c277835a83fb0ffc39541f9836e1b5a084c3ff0495034e1b9822703f2042443a841f0c2a07f426380d30bc60d641fe840a83fb089c1bc81f9021221d420f861507c609e415785b905ea1174235846709f2)) (q (ReplayFast.packedGroup 6 0x146428e841f091e03a4198858a84cb04dc26e87a704ca160c23a84c70af215ec2028867079e1c2223ac01309ba146440781670e15099609b87a709ba040c13883dd04ca1d8c26385790af6101423a476389ba146420f84910cb21b843b1802284cb04dc1ee87a704e2040c13281490f721bfc3eac8430f691ee628c851b0ace107c321c64307b51e9e09b82f589ba052c2488493063e03a428c82f50f69014e00980528f0b1e1429d81d50c5d1e7e3a882a88f2f15ec26387508f2721bc2254791812202e23c0c7fd092d1dfe1ff87288efb0a5401145b58d02150443488190a761924301862f056e16d2378c17d0de200623b3c28b0ec710142bf47578af61d4614480228e8f01541ca8743904e1a4238ec1370e3a1cc63cf869c8deb101437a46e18a3615d429586e107b51cb600184dd02fa006428c831d0a7a1d8c285857a8e3b160c13647158e6e15ec383c4c70df30a44011460d8c1a19da378c519063a1ffa187c3c1061d1bae2b7881d07c11b8604b8233052d013e02785d48daf12dc1f786eb0ab91ad635a84188d9b1b8435ac6e3082d07fe30c81ff0bd9156e1f685ad0ab517561b587d484db1fec13643e58bba181a008c0110baa0f92355c5ed0a7617f22cdc3bd0b351aa62ae85070ac11a8618f83730a7d1a7e0c482388b7b051c11b45bb87d216f42ec855908aa16ec05488370f551a16209835a8ce707ec2a3466d8b420f3c1e8866c8abf16b42af466d84be052c1e68521047919ae32382b90c910a6e12181fb0535194e25580030c6b0fa42e1c52f0b8518b61b583848c1b14ec323444b8d4e1abc33b844b0d05182604c87a109c111760df845c8c0f1c9437844598c321164301434189560c741b083ed068117ae3d285608b6b001437c43a58bae0e922c5c239046e024c2c5432b8656105a2c5c14b003115c62a6814b04be038a2a6c5a1040514f618e83408a6b11141578715000514be01387aa8a5b012c3d545238a4614b209bc02b026d14b607e85a1048d148e0b884b1081e1e4c3d2404d83ce013410241cf877a148a026c04d039d148e1b586cc88d70ea417d83a2815702ac1f0405386d6014c23544fd81220f6a211c42300051216242823c89c31c942e144d586461af2263c4030fd912d611c83d10f69122618e86bc88ef103c23485030ba2124223ac4f90045038e0df80e288d71c941c6445d813604c43d0823907c21c9405b833107ed111e20f8022886f13843d344258fb20ea220fc31f0f7101461c2838d00a20f0a205c531105110063d0872487bb005c3f1432f865e19ea1dac447047a06240a843a58f3a00621d0c3e106fb026401143798cfa0ebc34543298cf219b430f865d076a0ca2001c02b00050da6129823a86cf0f4439281bf0f410d46293854c869b148c32743438a5e1df2096c1a1054a04b40c9433b88ee0cd629383a0865f0ed433743098cea1aac34686b50da50bd629083d70e590bc620281bf01361dcc1a842d18dde17d2165c4e70b0e1a12164c7710d790ac635186270c1e18f407887c4853f097c2b0426b907e184a124c6a70c2608a622c862a841314dc355417d89ba0ac20aac64f0c061cc43284109804e20da069c5c90c2d01e6332863d0d56172430740738d42183433185df0c49000e09b8079000601cc1f485b908d61174212841f055e042435f82670b420fa41f1812102aa034c100837310be06cc1d7867d0c0e18cc066848882a7151433f40d384d6054c114803906fa19f430385c90c6501ce3a880d3000601cc03c841f08ba16e441185270e0e13a42f1407380e61d420aac649075e192a090c65b075e1972039c0d300060de403c8209058205f4392838306d6109420f82af088a01cc23481210492134c0aa829f10d505560d5815502ed09262c3879d0afe0d3419a415589ce13740aa41218242217c34041218d920a7c114853b0c8e180c32886190c8a192c16987bb02420bc2114c1b9039901ce069800306f201e410482c102fa0e0c19d841f055e1114039847482fb14a40fe84cb06ae0b9a039c36707c61b24114817d0d3a211c039862104921932039c0730aa213f429d86470ca21e5c325429f82ce01cc26984910eb908a62c682e91046089c34e8229080a178c2b882ca845315fc269807284130abc08486bf07c60f720a9c52b06e60da2001c003026f1a7c326406d80da194a057c1b50412071a001c003042501b632386510c96135432a403d8caa1514359400d87b60f7c201875280070dcc03c80030ac209042ac870904ce109420f80d30db604dc1fc83ff0ace15ac4248525091e1244263832f0b8a059c11487a500321f6c0bc809d016602bc0de802f007a0b1423a8375001a01b436486c50c6e1a1c31083950726071402c80410b6a006c16c82d10ce500f61828309058211ac01e413786e61b6c03c80030ac2107c1ed83d901520cbc00c86590c8500360068219026d00f63e6807f0c5a00f40668153014a17ac2f381ef0bdd0a062a2864a842719340d7c5450d31046e326865f023618da068c60b0d360a7c32f400386e6000a046c08d0031000e00184050f9d01d632b86910cd219042fe81f70e0501ce29d86470ca21b74325400380f2034416082c306d6109420f80d310461b6c0d780030a3a149c29482c908ea01d401184f10cb21d5c0d0849100320e243a1809100e5) (ReplayFast.packedGroup 6 0x1de29484ca800b022c05880050d46162406d400581621624058813701720a1403b84450b0e02dc05a808b0d3209540a6847305da02b41fc8403080a14dc35786130046139c1c9809505ae19040fa8004815b161c22285370d5e02b4309414d84aa0a142c3844508da1a5c33786d302fe1b7205cc0b10b1202e203bc1370162161c2dd822d00ee036a04ac52b0f5d01de058813704be0a1404a8473045a161c2dd836b088a14d429b86af0c2602b4201840500461cdc28e824f029a01dc24c8251045102b62cc857f0c82134c3894077826e161c2738289034a02b415382a9062a01dc3d54095845a04dc05885870b7602d4222846d0d92097c14285370d5e19dc34886dd05a6134c26c84350af615fc29583f90c820e64167809484bf022c09b80b10b0e16ec41142558a6e1a42116c08b0d3102c609b80b1045a05742d084c304be1c2a127c3d1080108b604580c2842b199412782b0840714ac3d940c381861a6206dc5370d4d030e29b869c816304dc05880b90116036c23680c3042a080a061c5a10186080e32685450c4e199430785df0d4507f606b852b03f9036e09b80b1017216ec05b808b016a036c1fc82030611085638484c10d51080e2a286510c961b4c32341c189ce008a06dc137016202e42dd808b03820f8c06d41fd803e008427282970afd07060e0851b03c507062bc85010e11036e06d85450d4619fc15c867481b719ac32740b586de02d205cc08b104502de1d586bf03fa0dbc1ff852908820e8a05ac3ff0a521dfc26387b509ce008c047c3ff019e032c04783e08163022c2998136811f14a42358424811704dc26e871d0116141c28484ab0bae12b404780b1050a1f4c129851d0b1502c609b8767013a126422280b5080602c40118289015a21bc35386830d6a18aa056c36b026e1dfc05687ab07120c141e1847301b6085415540b1816202dc3cf40b58ece1b0c2bf828906362162047c1370116141c05a85d70126137425784ab0e3a02e40e082f1080a100c3a7808f07e90706361857904060f8428e874f090902e604585d7016a04dc25783eb05e2181a05ac0b5011604dc26e85070efe12ac24c871d0382131c2bc83f9080a21dc23681330a7602e434041c18a56193429d868108da112a05ac0b5011604dc26e85070efe12ac24c871d06d61b6c08183f9080a21dc23681330a761a0401181ad8a561f72099c4590c9d040e42985c2816b04dc26e808b0a0e1dfc2eb84ab09321c7422283e307d602d42638579080a1e4c176846d040216d405cc7dd004502d627d84450a5602d42368340816b112c306813310d2154417a82b903821872045c0b504aa04dc26e80b50b0e1d9c045836b00060a6405c86db0206008c0a6c2cb06160e12081c1370b0e1374239822d035a145205cc1370b0e0a6426e876707d61c941d2822d06be1c5c3b387510afd02d604583290b7602d409b871d01160ca4197814d080a100c14c84dd00060e1c2368023020609c41b583b101721bc21d8c27109ba1d8c27c857a870f11cc1b185150346008a197c13706520a6426e808b0e3a194c2bc857f0a3214ac30a84910dc21c940b18515045a11b425a4329826e160c34e80b510dd0bd643484190a76153c30c87c50c5d02e60488049070e02e41de80e0829b10142018720816b022c1b581370f4e1c941788202811704dc26e808b08da053405a8587035a145414c822d845a100c1b14299802a005c378422d89ba15e42bf85190ae6107c3bc40b5811611b409b84dd016a08b413f84c70e1216841f681a906c6145213fc4750dcd08b60a6887082670ca4051822c816b0534045846d026e160c197860d026602d41fc83ff0e8621bc36986ae816b13743da85190a361474294841f091e1d0c18e80b507b6025c15040b5863a0f541fb80b50e0209941d886ae84cb0ec42a04133826e15bc38e808b08da05342c1850d0ad209fc28580030a7a09e413886f50faa00841b9818905260b9c1ed86c5004e0244016801901be0cdc0bb8743077e04cc03f86ab09fe099213fc27909ba0f7440387fd06e60c741ea84910032148405a803700aa033c14c82930d8a1e12132c8310c810536045846d026e13740a68587035a0a143e985150afe14642018779091d053609b84dd029a160c132857f0cda1c22132c583051e1c1c28d84750aea15320a6c71d026e13740a682650af615fc28c8403080a10dc0114265851e0a443838519088d053617a8265029a0bc43da851b0405053626e874f0a86053437f87b50a361172132c28f052215a42b7827f0e9e0dcc0df8525029f147c04d873301c5022e09b8473011609542c484dd0b0e1d9c13287970b0e1bc426e877f0a32146c28e84910ffa053c048857f034a0fe405680370d7e1d1a132c4dd0b0e1d9c3ce835f0eae14643954255826e137414287d30f4e146428e848f02fa0c7412a858a81171c7409b826501161b9e2d0870881171c74045855e896b12d4340455f8d3a12d629d884d0c321eec32243418a561b9a045c71d04ca11cc00181370116160c1a085a10abd022e38e8265026e12d439680930dd604dc178808a8dd7146c17883da896b04dc26e874f0f721c5409b87b909ba1d5400a831d02fa124c28f85210dd612d23aac1370f720064049808b0ade0f3c2c585210ea9022e09b87b501d20c7c04547b989ba)))) (q (q (q (ReplayFast.packedGroup 6 0x25c12641db87d2076a033c53100cd097e274877f082203b425285290af210240118189092e1854199847f0642110a12ac2830709020e1de8082849b09d4150422d8a562042110c3e90a5d087e0db83b483b7076c0cb406786e6019a10ec40f04a902ae20180aa809b01343b5410987060422106c51f06b107f61ff880a809f0fac02741f185e204c20f6c5290855071e1b6881a838314ac10641af86da1f5a0cdc5270ff106662c381c0832f0fa431641958a4e129a0bdc1750bb504962588124808f12a4023412b881e12c4213812b0851056e20784b10a4610a20abc6790cb617c408d8632828b0dbc1d1840f032d04d6193801082571f2c39781238f8e1252090c0a90b01046e0f8870281a7034c32a40e586e603941f0410b867e134207dc36f07460e7c3ec886481eb0dac1f481e281cf14a4394857d04e213da042c199010901b60d7806c81cb0d4c19140d38d5a199c31f85c90c2103361cd8561085a05c413740bb8d1a13fc2fc40018002084a05bc5450c9902a600f8854814f14ac04fc2930b01021614d8620800321c4002800108e212c42078423085a148c2e88495010a0f4c123817101fd02164388005000211c4258840f084610b429185d1092a0c74042808f848e0f6c0b880a9003102164388005000211c409b8267081e12c4211842d01d6148c2e88491088a134c10085a102e204ac0de8085011e198c30287130c61023e36f80d30c49021632886550c0619140cc8122800321c409b8001084612c4207825f04ce10b42d080fb048e09bc054821c800321c409b808906e604dc04288710002078c1ed83d90aca121c13f4001826e0214438800104da159409b84ef09e2008c41a803f890e08b2000c87107de0fa41f18137010a13c427784d3023e111405380b7011e16ac12080e70c9a1b1423c83c7004602ec31081ed0dbe039400080cd04f60ddc01f86388003071414e817b013e0002072c0e501de174a073c52b0fe615f2053c8710aae168425c83e907c6021422283c7014e1afc32680e70d8a07b407a827d021503d607a862081cf21c42ab81370aca15b42d084b901ce06f409540f58536090c36f819501d605dc0a1848b0f2a088a073c521090e21943df40a7810a04dc2b284f109de00140fe846e810b21c409b808501131614134408586e60212000c2ab0c42056c04485bf0b8216dc2cb80f5014e000433e86e306f1029e193832a810b04dc4388287000a11bc08f80a7010a039c08d83db07b20c742f58091096d046e13681370b420fb42a9855701ee000c08d801f06ca0bac0dc81cd038e010c09a830e823703dc08d85810a3219641288022823713e414b40e784da14a423584cb0fca06e401684bf07b60f8424085a10aae03dc27c4085826e21c4143800508de111432686c5054e1afc0a2851902ae1e2418f812107b6025c04284790236186c011861702f209ec073411b810a11e40cd821f0442046a0cdc65f02f7090c14d80e702f6088a090c6bf0d8a0f1c1f185a10aa6155c32c80230176042e090861b0c2e09ec08541218242042c36f80cd04f609341bb86e30c71048633086630c62048432d415783c616841f785ab02ce203a0a2c6bf0d8a0f1c23c864d0af2160413c8145052e02ec3fa83e30b42154c2ab81ed02170aac075862102ae0a6c1218195053a07140bb809f0286088c04485c10b2e1a5c000c67b06ee0acc15d80010c72042c0e9414584f205e415683db010a197c073c2ab0c42056c14d8243053a0714111809f01ce05142e685cb0b4a169c2db85cf01ea066c251841705760ad433e8679100a18ca156c27907c616842a9855709f203ac15581ed8cc2198c318865b0c36048632e812105aa07b2155c6df0c46189430e861f0c2e106c16a82b710010a9e294846b0996015414cc279015f075431b40a7826e21c4143800508de14ac2bc858105260a54053874b0b42155c07b80ae814f14ac2c08295052619343a5852b0b020a5413c857907c6154c3f9831f07c2124c0168027010a050c11182990cb6186c1db85ef0012083c053429984861882143c3e9020509fe019852484eb13bc3a4427186ae2032132c02d0e1a0f8419883da83fb07f423541238c06048c317425f81f21db212ac3eb0e4a12cc3b681650921094618f85dc832314ac1438580811f14a42be819106de023c043880d00450846156816704e9072610881c883db0adc01f81ed0386087c3934235863a08d20eec1bd03b908b604b83e084530a2c01141fd80ca008a0fac5410d5d070627382890afd00160158004834b0a440bfc37308b905f60b08022808f103c20f4005800a119c09b8047080610140be84bb0b061c2438585a107da05b41b181c10a2905f6002813708ce21ec023c00508ce108c09b80470976160c04a82670e121c2c0fe85a107da05b40b88363085a145428c851f09ce1ed401183230dc9011e09b817f008e15fc26e8822808f011c41140d381a617fa023c005084604dc0bf87b50a32141c21685030b0e14a4295851d0a36119c234849108ee05940be8091008e00dc34080550c1a09943a1417f800a108c09b80db1045031606283fa829b0cc41f040db89ba12a405cc40f0c2a12443e3842c81570c7c04580ab0db502d618f83e4816312ac13f40ad8312205c1e785d8812b160c26e84ab04fe15e2045c5d7083d) (ReplayFast.packedGroup 6 0x21c4115c36b07d218d442e82c3011e0492114c58507e1085624981e982c6144a0ddc27d0045069e00683f907fe1b2433786970da61a1a0c7c3e905e105f6146817c81cb0a140bf40e38136053407283e10692144c0b1816d01c505f60dd82030f42139c272837c80db01b4061c3e90185059622484510ce101b6109806d026103d62c280f480db01b4006800502ca003c37f88230806139c147823a82cb01b400781651045024e20180930e0901b603683e91046100c0368405058d01b61ff8165001a01b20b2c2c90f560ffc1b5838c828b161411540db848619ca045c53704910036293800d07fe022c26f816502fa069c0c780db06fe05120d3c00d0116097c0be858708220dac05583ff012a0594274852710ba170c1f5872507ce175c1b1849102c6144c2f284630abd065634e807d80fa188429d854f0fce070a0bec00d01160ffc0be8177031f137c208852706d61b6c1ed85c30196108c043417d811600341ff836b10ba063a0b2c4e908220ffc19480b502f9022e006808b02ca149c1ff8863081a0dac42841658a4e0e920b0c3ff0a4e0b8c20581208117022c007882301160034271877f0b0e01dc13c800f07fe149c1b583290762058401182e307520154016802507b613841f3816902ca118c10a86690c5607a43204143812e0ad2064c36b07b21e642e1408b81160fa4411808b07d200341ff8195093a0f9c293836b0b62134c279802305360a4404c858d07c20da418c814308f61a62045c00d07fe0dac1ec879907fe170a006c00d09d2104429380c9034e09641f5821d02ee022c1144259801a069c27484110a4e0dac36d85c304530b942118438834f00341b586fd09d210442f1832b084600a43d540c9801a13a4208852706d6032426f885d031e02ac17287c3087211fc0c68463052a04620c7c5c302ef13a4293857909be104439283e904a20654114858c8193003420885270806101437f80c904b2049e274841105ca1f0c23f818701da141c24840c98806101400684110dfe0b94293833b031d01460d382a5024e05da006c05110c60324293836b081a1494006884e84ab1a44334811b0c8107e61b583d900421d4c2e141db801e208a064c05110c603220cac52709ea066c099c57905121632064c05110460dac00683d90f3208841ed400d801a003c028882280fb14ec099400f8b0616ea006c05103f20cac43180510dfe208c02881db0786100c17281f909ea065421e8045020e044c08b87ad001a003c01682af0122032403e81e70f1e08f631b87390cbd07e6028886303f20cc412a87b10f5504b62bd812d0b1907e6293836b0a4a00a4019800c80a3014420884e904fa1bfc05a86f909bd0146293836b03f208f422d846300a20ec43da8723050a04c439283e70a7e0f5419e804b02c90cf634e8215842a1fba028c403080a0144163c02302bb0a3c1b340518a4e101420181f9047a008c0ae836b0e6e161c28381bf01361af400182f506460144190423d847a149c1b5833d07d20b1a19ec131047b149c1b5835b03f208f419e8002847b1014201802306d60a3c1a8823d01360e34006423d8e4a0f9c1f483d1028e0da42c641f98a4e0dac0fc835b10ba07e42938403080a1dc4172818f081a08f435e41f98a4e07e419483b10736138c2c082910262008c1b581690e49085629b821482d3026c1f08349069e10f408c81a90a2605d40b443b18652080c14681bb09e6182401143a586d60d6e206835a873707e41cd83e902610e6e1b581f90a4e0b1e2d884f3029907e62938403080a0b1c27181f9004615bc11d839a847f0d8c289423b8e4a0f9c1e88147033e0d8c11f823a8657149c2068258858f0b1c195839b86d61eac1c6c7b107090cae1428366858f0b1c0cb83c3058e0fa41b5804507190b1e2938403080a163441281f884b3100c202832a847b0f9c16341f98e6a008a0b2c1b703f209640b2823c824313cc09041a586d606fc04d81a500d604c41ccc381006d0e1e17586ce83bb100c202856f004604440ee437986d6100c18f853e86af0dac1ab436d829206740c94359808a0e2a1abc30307110d4e1b583d10bc60e041ac4341867e14ec322433f8a761f0430c407380e61942198c421000500361b5800d0f550cbe201848286570b940c74329851e066a11fc17b0a2505460a8823e864f188c0f5c6890c7207ac2fa414b829612bc248414d813605340984321802a1d320a6c14d0b65021e0c7847f010e10ea155c3ed0b5a16841f784b702960aaa0c7c43f031e10e218dc3530a7d0c3e1a7830c82d305a4071422f837e08ba185c51b0fa20f6a13bc16904ee08f2118c36f0b1e1edc11883c88613193432f86370b92182a17ac69f04790b3e1f7845485770dbc1cf83a305ba099215bc64d0cf6197c2f988570c410ad61f087e907b507a60f481d4856718e431e849b0c7d03e61f785a10b720e6c07c842e84ef05d413b42b18dae0a0a156c557091216b2155c2ab0799010e021805d006d089600980fd0449087e12d80190126087a155c3d504750a9e119802282a31e840a8429d85ae10c214dc405052215f2143c4130f050a0e2ad855884fb06fc04d8772846710140d241838466124a09ec141027a060c08e420f841e20aa056c0ad0f7909b625881250f8e1242134c40f0952185212ac36b04a9020e0048082849b)) (q (ReplayFast.packedGroup 6 0x13c41b280010322014c03885190a3a14a42ee806b05d60f541cc830c80e304cc2c04053800200341b583bd07160c3418b80710e3e0baa023c5c3004b00542018405010a00941e78053008e008c00a83cf0e4a1ba40bd807982e61c62029c72507d6103c10e84b30eda13c40914047808e014c201802507ce0d941e7872507c6021420283ff002a003406e86ff09e2052437485e3093205ec28c852108220bac04580350eb601e4186812d05120d0434e407989e20d4a023c00d06d60ef41ac40258a5a009201ac111035a07042c64025880a100c011836b0f560c0c00a831d004a146401a8049008e006201ac0250aea14ac2b38519002a0ffc01a808506d61eac1818355065a0c740068385077a0fe404580790092068418a8019055205d432c4025802a0dac3d58025081e00a429240518fe21862012c01509e20ffc01a808506d61eac1818355065a0c740068385077a0fe404580490052009418a80190a4a0524240805101270a4c4164051833a01e4144819300a2090404985af0fee17a2049c5470bd2051430f4035802a0dac01a87aa810b101420181bb0029014e202840307fe0054006836b07d2065c3d683bd031e0c0c18e8035010a014c25b85ea810b08a4042840f019a02cc123408586aa0cb411483f9011601e429582290052149424384810ac21564059826f0ade008c088836c80f3193431080db025e18c201ac0290df900560068147058200540498035057a208c084836b07d2044c1ed4035829600340a382c101260424157801506d60fa41ed80f50f1607e42ea83b9060e0c1404280350a56086416d811d0f1e03240d880d30de601e2042c14706d600541f483d90ea6098c006809302121e2c18282f301ea0b041578527087a0e440908279022a1e3c2a286b30cca021430741478126218c0a3414b8126208a0a3c09306d600541ed82211045030e14785bc815700341dc83bd0349024e0618131002b024c4318014812700542028403058d005600a8093001a0b0429640938156208c00a836b001a0b043d58777077a009c37f80ab00721014201828f028e06fc01282f50482024c1e5822c828f163400682c10f56009c147822f031615ec1fa80b30f4502ae1b58015001a0b043d5802707be100c0158323098a02aa0a2c70f0c2d044e2f584cd0066051200ac40508060054011406d836e093a00ac015031600342b5857700da08bc411406d87d215642ae806d02ea1332082c52b05261f7c2bd82070b19005600a83e90806101401180b582ba208a00ac4050806008c00a840508060ffc006836b016a166c0dc852d00960abc15e88370712024401682f3060a00640a28105093a044c36084eb0689044e24e843d020e11fc0898351040a163443080eb083a20e41688638828b17ac3d28812820b0a4c1a3858d045902d600a800d06d6071c05a82af057a042441b83890066024418282f3060e006441183ff005a0514082852b0526077c1d3821a820b07dc10c82db107203240828499056615842ac824102da05c40b3856f0d96064c0a081070dde179a082c4170d82114c21e81130d49032631c834d03d502d6201836b0f560c0c1918333104602ae0a2873b0ac1022e238800b06210056202840300460a3c00a81b70116096c11b8147043d022e00682bd0a590056055828f002a022c2b3852b016a094c04d83f4816b003415e87ab0136071c01c83f50482024e04987648117022c1b58684812716bc0e2401581560a3c1b5858d0af6005404d80930f45005600a809b0f45022e055828f08060034293874509aa163424e836b002e0af408281bf013608bc17a818703020904151873d016a0324045862681931dac2a340ab81560a3c0068325050609742b08567048216b415e87ad037e071c1178039004a061c0f281f7038a188205ac465027102ae2648403001a1354036c36b057a0ccc11083de808f12cc32c400d834e01b400680b509ba0014055814b0192103c2548047044a164415084e082970dac00f87cf07d61c941f385d706c6144c0b6816b0e31032605580b5029601b426e81a701920fac39285d7049204a6010831f09261d8402587c7025102ae05a814b001a001403684dd02ca02ac03b81a305ce06540678336834713741b586db063e0fac39281fd0bae0d2c10a419580da069c26e8077047e008a055c06d016a13740068005029605940d3836b0156007c0ca85810a321f3c1f5872507ce175c1b181e90921065603680b509ba0034002814b02ca02ac00f81a7012a0a2c065829503521b140ca4165881e12a402383390852124428987c703461742055c22b0d9201b40d380b5012a052c006836b0476059412486db01560f8c28c82e9098e089c2c3835d0c1a21a429d86190c96191416987bb067e10541774249816a0034002806d034e03241f587250bae008c03684dd034e08fc2c085190cb108fe1b5818510ba170c1f583e70bae08fa11dc22b016a052c006854083530dac1f084e10ef612bc0d48512845701b40d380b5012a1a720a5c06d034e039626e860706f2052c28c80e90b0102d605a8871001a069c000822b00d902d60d3806d0c0e0924072806d034e181c124823b0b1a01b40d38607049202d427782a6816b01b40d38607049216c42bf8519052202d4011424987d212e414f423b801a069c036827d0002) (ReplayFast.packedGroup 6 0xc0198019006a137439283eb0bae008c1af831f042900ee0728002806b0dac00386db0032006c321401d803a008429384df0822021a014c1ab0a21006e202840300460066003827d0006003c43840178a761a7200ac003000e003c00d40078006003c006836b0066005c00381990b0e010416082bd00760f6439281ab0a2e013a003c007002a1c941f380190706092c4314019802a1c941f58007001a000c0198019097a00d200cc00d000e073c00a8725002e000c019836b003214ac01484e309ce139401182950afa1414021804905d5010e18683110702002c07b81ca805306d4295800d014e160414a8023050e012c16f804700850066001800f0032003400381cf0051010e0ec85e0802b000c00780531045001e00b8003001e01040038015104500ee2c382630ea60d7c28b850f0356133a00ac0030b0e06641b582850afe09cc27283a0801300243e44007800e005c001836b002a13940a64015801a010415e82c1055e000c00780170066080c02983eb0e4a0e0c021805f002a00ec0348279051e0144101800306d605a401140698006003c0bf405f8006003c1b5802d037e09dc0714053802e04c2028c6c5064e212c1048449093e1d6405d404f8286008a024c3b900d1011e08a82de8053005c01d80288083000c0ed8019802e0034001803300321c940be8003001e00341b580ab029a026c02083e08087026414887d10b0101061af830e8077003429483b90575005606f83bd002900a6355875d00a500662e18017801a000c20184050046005c27387710082006401481da80330af441b8357012200640cf803b060100ce2308004802f000c006803308ce005c0dc852d00961c940238034802f00cc0018403080a008c00780b50006003423384e706d61eac0248303097a0c8c217801706c2207c07f40338006100c202802309ce0ffc006836b008206e4296804b039e1c941e8838b006e011c0cf875b0a560a1c2308117008600ca020c00308061014011804102ba076a020c403080a008c020800680870bdc28940418006003c006809b0d7a06fc147823906460d8419982cb064100d607e842e8067138c230843c80530a3c036402581021f240048216802b020c10b8080800f076c001c015001a0dac01282c1057a000c01a80070372012c019801b00020104014804f003e025c04683db008600dc1f1837f00ca0e1c03a800a809f008c3a584ef02521c92014c00d004a0b0415e8003002a00d4019804109e200a428c8070808300ec268403386d60fa43e78032806b000c0068025057a0b0400a836b07fe100c20281b90096008c2788033020a00d40e3875b006e0f5c04880190ed200ee0ba8078806b1c941e780470ed100ce025800d07d208a42f587a5038e03843c884b68007000c00a801b10e100a6126865909c1006e13e8084800f003415e82c1002a0dac293817709be104427486db0d62001a001c003001a009415e82c1055e00541b583e907b603d43e781f1038e040c019802701221d2c37e878b096e13c41dc8307049a032428c809e800f11fc043879b0885000e00a8403080a008c13e800d004a0b04157800300361b040fa803b000e06f401a86b91032106c020826b01e212843144007804a0abc00682c1002a100c202802304fa000c1ff800700361b040fa803b09e200a414486b91032013c24c8725079e1ba2027c2af058200a40fa836b0a6a0abc40c841b01d601440788041034201ac15e836d0276113406640418c261284308403b8caa195c35b864e80531a6c059808b09421a7200dc403080a008c278800d06d6149c20886fd0bc600a40698388800f003401282c1000600542018405004613c415e82af009e071c00c83d1079e178c0a486e90a321484208849902f605bc0b981af0d82015402f80070512064c083801b082e0ff200dc41703ae18e2003c58d0d8e15ec13c841703aa18e2001c0150806101401184f104fa0ffc012800d07d208a40e380db000e0b041f482af0d8a02cc24c8561000609040648621060e1cfa003c879080610140118293037a14ac1ff8015004a13c406d800d05821b041f481c7076608a413e8179055e11e4176836b0036080410d848d03be041c02a802d07be12042b0824100e610cc32686950836001c31080f10076179a003c2011032106c31080f10bce001c308401b801a009416080150806101401184f101b61b041ff83e9038e0ecc43c81ad052606f429581d104fa05e415e82af08f20bb41b58375023e024c26d81dd022201541ef81e706da120400c8561013a090434b864d0d2a206420d815f0c4203bc00d8433021e171c37686fb09460a74347401b82be0714020869b000f057c25184d70b3e168c2d2801b0b3a0564003806f018202f411140418bf6010425183f28193086436280b3093215841208815027a032206dc00d06d6149c20886fd00521e2c069c2f3060a10e2066c3070711023604684e081931f340aa81c3011606cc07886010bce046c30240b38116206434585f70c4a18ec331865100ae1bda045c0c90c4501d602581b901ee072438c81cb048213b403a405384aa195a023c17b1025009600a8025008e0fa40298871010b0de4153406b820e01ac29d864b0bda18bc0ff86ee80d71a442fe862b0e821902029c01502ee0fa41f38725001a0dac010801d04fa))) (q (q (ReplayFast.packedGroup 6 0xc26f84e904be033c3fa833707c60fb42a982e1058a02e4009c67b0d2a0ae43374011800a0024003836f009d003e1b78570801b0c7c27780030db60f841ee80910bae201a004c73100120034007840f096209d2007c0070012002c00680950006004c360867b0d0e0224326865f000e00140078089012a152c1e3869b0d2a005431080f303f61dd436684a3082a00441d7400f89de022418f8035015214ac2bc81bd10f2147c00786db07c2124c2ab80270f8e0732009c009001a13bc003800b063e00d420882510f0100363438009002600340038005004621e428f803e801b001c002852b0019004e00480070016000c35f801b09d20004009840f096204940958427055e0afc33d837707c60dcc0474013801202240048007012a006c27486c100061afc00580210ac60f1c00986368043000c27484d30c9218cc33e843105b200ec044865a8037002c0048005000e006400d80010042103c13640218c6e000c35f8009000e0254360800b0112158c1e3801380261a5a00dc00900320084044800500160a5c06387e504f2000c35f86370112197c208852703e6164c0f980a10822149c0038089012a152c1e381f30c9a1a6c00d811b020e17cc22182e505f60bfc232807f0c1600e40f780a306f6091409a40218012001c04480950016000c00284df0b0215fc28c851b0a3a008401140138cbe00ac01981f300250086000811d0f9e025c1f183ef0aae203c3e385c50d8e00840518039006e073402e82b68043196c33e86490c6609ec0ab884500ba04e409d807b01a9002e00480070d42002c14880050045007611a83f68017002c003817e80170024003800b09de03a41588131055a053c155400b800a001c005801d0046146428d831f0f120ac200ec007000a002c2c0857900460c7c1b986bb07c2154c0c140158c9a197c36f8620802704340e9400d8efa1602005c0990522160428d830b07da0f6a002c041001613c40128029000a1d0c03b8269000e00a4002804109e2002c012874300ee1ca400681f50c9a14ec27880770e5200340008185031a09e4294836f0332029c01086410d4e19a4340844903e6075402a833707460b9c17e82f702761b64410400d8822007428386148017001c02084f1000a00a401280710a521d0a002c007004200a4002800d011213c40538013002a01dc13c818d030a1ca4294836f0016003c130831d000e00f434b404380c20cda01ec52906de000431b865f061207cc0ea8055066e0e8c17383bb05fa04fc09d821901ee16842f54015804a1a1a007c4810f0d002e27885810af206240058614800b1c8c002400d805200f434c8029002a0034021844f001d010e003854506de0084328871b059a099419b402b8c9a18dc13d865e801b0054294836f00520084003800304ca0ad419b82e1008600f4006802b0d31010e206827e8057151432384570c9d00560148015004b1cc40098025000e001402182130112197a012c00700260014021865f051e161412b857d0a3a00aa002c4e7000a0092021c0130052010c00380010c9a084c0ad81250b521882021c01900260e3c00180290d7e05e40038563078e1b0402084f1014e00ce34b864d00660e4c1cb82d5018901061098029851e001c014828f04fa00842c0851b029900962c180250d86061428882cf03c500ee14e8802806b15fc2c085190a361e22015c13101861682014c18b045d009627385830afd004e003819b031213d4293857906520dcc05b869908221244005c80f0aa613f2003c4050806008c00480070112002a003c009000e002e13e8870800f002400380b10051001e32f83ff0d0e002400183ff0d7e004c00c803b081e09f42908025052600ac1fc840305d614643888055012611c429085190e2201540ef80070c9a002c01a403b87fe000c00986bf10f2009201ac71100aa07440bc86970c420b640fd8243056e029410780d1017e016a012c65f00560ffc34383c70ac60fe41ff8179001211e413e854b004a00ce34b863705b20b5c401402b87f20ffc01540258ca2192c3178393072a0b6402c85490da9002e10583c100160c4a009c00307fe1afc009800900660b34293802904fa0ffc1fc80248067104429384f1080a100c1ff876f0ebe049a014c4f10b0602b2009c00900060ffc35f827d07f2004c2c680ed031a00a43e140138012000c1ff86bf07f2004c0c687c3059a00ae1c986868027002400183ff0d7e03b43438009082213c413e83f907260b343e18343066a041c0c3880f0922004c25885550202013400d4029859a00961c98742803708f43264019800619ea00ac2810d19003e2a28650801b054c32440098056084a003c6970cf619bc1d686868007000c00384dd001a00cc01a83eb0e4a175c00485870051002601a8003000e13741f585d70032006c007836b0012005402080970372012c01b80cf0b02146410884910f8e1c62004c0350e4a000c00384dd07d6175c00c801b001a00cc007836b0076010404b8009004a14a41dc806507450096021858104f2031c14a87e50d8a009434e87850d561a1c02b8830804b0ef402280248087146428e852b0a72124408e86c50f8e058c0218219027201f4340404380ba06ba004c4dd0a4e137c208876f018e0a543f28595092204643e381630a260be40a08219008a0022020c007001a) (ReplayFast.packedGroup 4 0xf740858806800b002c41180018012005c00281ed000e00240078013002e006c1338161000209c4394836f00ce14a400182dd069e0e7400883d9037a03e42a985b903c210bc10580eb0029006e1b7831b0405005e0098267001e00242948007003208c400b401984e202a403b40178026099c00780090a52001c1b7800500320cdc1cf8055002e0eec0fb802d005e0a640a840178012001c007801300320cdc002801700c2004200cc36f069e14fa00bc52905c613cc22f4013801e00241b78003002e0c7c36d81fd07c60b740094017801214a400b8287002e003c0048529000e035c00f8005003209c4073878d00ed006600b80090a520dbc3424017801e002400282e303da002400782e3066e01541978585080e09e400b81f7015d005e1718042802314a400183c501f5003e0078005004608cc3268017001f001c002800906de14a40118021003600443fa80190516003c067833705ce009c1d183ab07c6032c00182b7106a00c41064021800e00140048011001e006c000836f0a52008c00180770afa02240108025081e04940958427004e0afc047809707de019406c4025800e0024294800500460dc400d8011000e0254360800900ee134c1668024804f018c3d4402588621a5a010c47d0f0d006e003800500120044007836f0046)) (q (ReplayFast.packedGroup 1 0x208a001c007001e0024138800106de000c008800507921b6c2078091003900460038009001e002c13887290032161c03b800106de000c002831f0db6) (ReplayFast.packedGroup 0 0x43688692800304dc00580070012003c1388077000600041b78191001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1842599 : (runProg 6 (evenMask 217) (s1842599,get4 s1842599 0) p1842599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h48 h58 h59 h60 h61 h64 h81 h97 h112 h122 h125 h188
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1842599 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R u60 Z1393 60),Z2421,Z4033⟩,⟨Z576,Z1540,Z2732,Z4119⟩,⟨(R (R Z894 u66 66) u81 81),Z1836,Z2886,(R (R Z894 u66 66) u81 81)⟩,⟨(R u71 Z1139 71),Z2156,(R Z3263 u125 125),(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z313 71),(R u61 Z1443 61),Z2573,(R (R Z4055 u48 48) u112 112)⟩,⟨(R u6 Z648 6),Z1617,Z2764,Z4147⟩,⟨Z954,(R (R Z1900 u69 69) u97 97),(R u121 Z2943 121),Z954⟩,⟨Z1194,Z2218,Z3373,Z1194⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z1481,Z2645,Z4075⟩,⟨(R u7 Z694 7),Z1733,Z2793,(R u7 Z694 7)⟩,⟨Z1003,Z1952,(R u61 (R u57 Z3118 57) 61),Z1003⟩,⟨Z1286,(R (R Z2272 u112 112) u124 124),Z3446,Z1286⟩⟩,⟨⟨(R u73 Z504 73),Z1517,Z2679,Z4095⟩,⟨(R (R Z790 u72 72) u112 112),Z1780,Z2836,(R (R Z790 u72 72) u112 112)⟩,⟨(R Z1079 u150 150),Z2049,(R (R Z3209 u122 122) u125 125),(R Z1079 u150 150)⟩,⟨Z1372,(R Z2328 u125 125),Z3866,Z1372⟩⟩⟩,⟨⟨⟨Z187,Z1403,Z2427,Z4038⟩,⟨(R (R Z602 u5 5) u9 9),Z1569,Z2739,Z4125⟩,⟨Z907,Z1841,Z2898,Z907⟩,⟨(R u71 Z1150 71),(R Z2166 u122 122),Z3305,(R u71 Z1150 71)⟩⟩,⟨⟨(R u73 (R u65 Z402 65) 73),Z1459,(R Z2589 u122 122),Z4059⟩,⟨(R u70 Z667 70),Z1637,Z2780,Z4152⟩,⟨Z981,(R u6 Z1924 6),(R u121 Z3037 121),Z981⟩,⟨Z1202,Z2222,Z3380,Z1202⟩⟩,⟨⟨(R u73 Z454 73),Z1488,(R u60 Z2649 60),Z4079⟩,⟨(R u71 Z721 71),(R (R Z1743 u66 66) u97 97),Z2800,(R u71 Z721 71)⟩,⟨Z1034,(R u71 Z1988 71),(R u61 Z3129 61),Z1034⟩,⟨(R Z1318 u122 122),(R u61 Z2279 61),Z3517,(R Z1318 u122 122)⟩⟩,⟨⟨Z519,Z1523,Z2686,Z4100⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R (R Z1796 u67 67) u97 97),Z2843,(R (R (R Z814 u25 25) u49 49) u145 145)⟩,⟨(R u70 Z1093 70),(R u121 Z2093 121),Z3244,(R u70 Z1093 70)⟩,⟨Z1376,Z2361,Z4016,Z1376⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1412,(R u121 Z2525 121),Z4044⟩,⟨(R u73 Z613 73),Z1576,(R Z2748 u125 125),Z4130⟩,⟨Z929,Z1848,Z2907,Z929⟩,⟨(R u71 Z1156 71),Z2188,Z3318,(R u71 Z1156 71)⟩⟩,⟨⟨(R u73 (R u65 Z409 65) 73),Z1466,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4064⟩,⟨(R u70 Z674 70),Z1696,Z2784,Z4157⟩,⟨Z992,(R u70 Z1940 70),(R u121 Z3041 121),Z992⟩,⟨(R Z1213 u72 72),(R u60 Z2231 60),Z3386,(R Z1213 u72 72)⟩⟩,⟨⟨Z463,Z1508,(R u60 Z2655 60),Z4084⟩,⟨(R u71 Z730 71),Z1751,Z2805,(R u71 Z730 71)⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z1999 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z1053 u69 69) u81 81)⟩,⟨Z1322,Z2306,Z3613,Z1322⟩⟩,⟨⟨Z555,Z1529,(R Z2695 u124 124),Z4106⟩,⟨Z860,(R Z1823 u164 164),Z2847,Z860⟩,⟨(R u70 Z1100 70),(R u121 (R u73 Z2106 73) 121),Z3254,(R u70 Z1100 70)⟩,⟨Z1381,Z2372,Z4021,Z1381⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1424 u124 124),(R (R (R Z2563 u49 49) u58 58) u178 178),Z4049⟩,⟨Z622,Z1586,Z2753,(R (R Z4142 u48 48) u112 112)⟩,⟨(R (R Z945 u67 67) u81 81),Z1852,(R u121 Z2936 121),(R (R Z945 u67 67) u81 81)⟩,⟨Z1181,(R (R Z2195 u59 59) u171 171),Z3328,Z1181⟩⟩,⟨⟨Z421,(R Z1477 u125 125),Z2641,Z4070⟩,⟨Z682,Z1707,Z2788,Z4163⟩,⟨Z999,(R u70 Z1947 70),(R u61 (R u57 Z3111 57) 61),Z999⟩,⟨(R u121 (R u73 Z1252 73) 121),Z2251,Z3422,(R u121 (R u73 Z1252 73) 121)⟩⟩,⟨⟨Z493,Z1512,(R u60 Z2662 60),Z4089⟩,⟨(R (R Z761 u8 8) u48 48),Z1763,Z2818,(R (R Z761 u8 8) u48 48)⟩,⟨(R u6 Z1063 6),(R u71 Z2004 71),(R (R Z3205 u122 122) u125 125),(R u6 Z1063 6)⟩,⟨Z1353,(R Z2323 u125 125),Z3757,Z1353⟩⟩,⟨⟨Z569,Z1534,Z2700,Z4113⟩,⟨Z884,Z1832,Z2857,Z884⟩,⟨Z1110,(R (R (R Z2140 u41 41) u58 58) u170 170),(R Z3258 u125 125),Z1110⟩,⟨Z1386,Z2382,Z4027,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u60 Z1394 60),Z2422,Z4034⟩,⟨Z577,Z1541,Z2733,Z4121⟩,⟨(R (R Z895 u66 66) u81 81),Z1837,Z2890,(R (R Z895 u66 66) u81 81)⟩,⟨(R u71 Z1142 71),Z2161,Z3292,(R u71 Z1142 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1449 u25 25) u157 157),Z2579,Z4056⟩,⟨(R u6 Z650 6),Z1626,Z2765,Z4148⟩,⟨(R Z973 u148 148),(R (R Z1901 u69 69) u97 97),(R u121 Z2944 121),(R Z973 u148 148)⟩,⟨Z1196,Z2219,Z3375,Z1196⟩⟩,⟨⟨(R u73 Z450 73),Z1482,Z2646,Z4076⟩,⟨(R u7 Z703 7),Z1736,Z2794,(R u7 Z703 7)⟩,⟨Z1004,Z1958,(R u61 (R u57 Z3122 57) 61),Z1004⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R Z2274 u112 112) u124 124),Z3470,(R (R (R Z1291 u25 25) u58 58) u154 154)⟩⟩,⟨⟨Z507,Z1518,Z2680,Z4096⟩,⟨(R (R Z791 u72 72) u112 112),Z1789,Z2837,(R (R Z791 u72 72) u112 112)⟩,⟨(R u70 Z1086 70),(R (R Z2059 u72 72) u112 112),Z3211,(R u70 Z1086 70)⟩,⟨Z1373,Z2329,Z3867,Z1373⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1404,(R Z2433 u112 112),(R (R Z4040 u48 48) u112 112)⟩,⟨Z609,Z1570,Z2742,Z4126⟩,⟨Z913,Z1842,Z2902,Z913⟩,⟨(R u71 Z1152 71),(R Z2167 u122 122),(R (R Z3315 u112 112) u124 124),(R u71 Z1152 71)⟩⟩,⟨⟨(R u73 (R u65 Z403 65) 73),Z1460,(R Z2591 u122 122),Z4061⟩,⟨(R u70 Z668 70),Z1638,Z2781,Z4153⟩,⟨Z985,(R u6 Z1925 6),(R u121 Z3038 121),Z985⟩,⟨Z1204,Z2223,Z3382,Z1204⟩⟩,⟨⟨(R u73 Z457 73),Z1492,Z2650,Z4080⟩,⟨(R u71 Z726 71),(R (R Z1744 u66 66) u97 97),Z2801,(R u71 Z726 71)⟩,⟨Z1039,(R u71 Z1991 71),Z3158,Z1039⟩,⟨(R Z1319 u122 122),(R (R Z2298 u41 41) u173 173),Z3521,(R Z1319 u122 122)⟩⟩,⟨⟨(R Z525 u67 67),Z1525,Z2689,Z4101⟩,⟨Z845,(R (R Z1798 u67 67) u97 97),Z2844,Z845⟩,⟨(R u70 Z1095 70),(R u121 Z2096 121),Z3245,(R u70 Z1095 70)⟩,⟨Z1378,Z2362,Z4017,Z1378⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1415,(R (R Z2537 u81 81) u97 97),Z4046⟩,⟨Z616,Z1578,(R Z2750 u125 125),(R (R Z4132 u48 48) u112 112)⟩,⟨Z931,Z1849,Z2908,Z931⟩,⟨Z1158,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3319,Z1158⟩⟩,⟨⟨(R u73 (R u65 Z411 65) 73),Z1468,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4066⟩,⟨(R u70 Z676 70),Z1698,Z2785,Z4158⟩,⟨Z993,(R u70 Z1941 70),(R Z3050 u124 124),Z993⟩,⟨(R Z1215 u72 72),(R u60 Z2233 60),Z3390,(R Z1215 u72 72)⟩⟩,⟨⟨Z466,Z1509,(R u60 Z2658 60),Z4085⟩,⟨(R u71 Z732 71),Z1754,Z2806,(R u71 Z732 71)⟩,⟨(R (R Z1055 u69 69) u81 81),(R u71 Z2000 71),Z3198,(R (R Z1055 u69 69) u81 81)⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z2307,Z3645,(R (R (R Z1344 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z562,Z1530,(R Z2697 u124 124),Z4107⟩,⟨Z863,Z1827,Z2849,Z863⟩,⟨(R u70 Z1102 70),(R u121 (R u73 Z2109 73) 121),Z3255,(R u70 Z1102 70)⟩,⟨(R u60 Z1382 60),Z2374,(R (R Z4024 u48 48) u112 112),(R u60 Z1382 60)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1427 u124 124),(R (R (R Z2565 u49 49) u58 58) u178 178),Z4050⟩,⟨(R u73 Z625 73),(R (R Z1609 u64 64) u160 160),Z2754,(R (R Z4143 u48 48) u112 112)⟩,⟨(R (R Z947 u67 67) u81 81),Z1881,(R u121 Z2937 121),(R (R Z947 u67 67) u81 81)⟩,⟨(R Z1186 u8 8),(R (R (R Z2196 u41 41) u59 59) u171 171),Z3351,(R Z1186 u8 8)⟩⟩,⟨⟨Z433,(R Z1478 u125 125),Z2642,Z4071⟩,⟨Z686,Z1710,Z2790,Z4164⟩,⟨Z1000,(R u70 Z1949 70),(R u61 (R u57 Z3112 57) 61),Z1000⟩,⟨(R u121 Z1255 121),Z2258,Z3427,(R u121 Z1255 121)⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z1513,Z2674,Z4091⟩,⟨Z777,(R Z1768 u3 3),Z2833,Z777⟩,⟨(R u6 Z1069 6),Z2005,(R (R Z3206 u122 122) u125 125),(R u6 Z1069 6)⟩,⟨Z1369,(R Z2325 u125 125),Z3817,Z1369⟩⟩,⟨⟨Z570,Z1535,(R (R Z2723 u49 49) u181 181),(R (R Z4115 u48 48) u112 112)⟩,⟨Z886,Z1833,Z2859,Z886⟩,⟨(R u7 Z1113 7),(R (R (R Z2141 u41 41) u58 58) u170 170),(R Z3259 u125 125),(R u7 Z1113 7)⟩,⟨(R u60 Z1388 60),(R Z2406 u48 48),Z4028,(R u60 Z1388 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u60 Z1395 60),Z2424,Z4035⟩,⟨Z580,Z1564,Z2736,Z4122⟩,⟨(R (R Z896 u66 66) u81 81),Z1839,Z2893,(R (R Z896 u66 66) u81 81)⟩,⟨(R u71 Z1144 71),(R Z2164 u122 122),Z3294,(R u71 Z1144 71)⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),Z1456,Z2583,Z4057⟩,⟨(R u6 Z653 6),Z1634,Z2766,Z4149⟩,⟨(R Z975 u148 148),Z1905,(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z975 u148 148)⟩,⟨Z1198,Z2220,Z3376,Z1198⟩⟩,⟨⟨(R u73 Z451 73),Z1483,Z2647,Z4077⟩,⟨(R u7 Z704 7),(R (R Z1741 u66 66) u97 97),Z2796,(R u7 Z704 7)⟩,⟨(R Z1027 u5 5),(R u7 Z1977 7),(R u61 (R u57 Z3123 57) 61),(R Z1027 u5 5)⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R Z2275 u112 112) u124 124),Z3491,(R (R (R Z1292 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R u73 Z513 73),Z1519,Z2683,Z4097⟩,⟨(R u1 Z795 1),(R (R Z1794 u67 67) u97 97),Z2840,(R u1 Z795 1)⟩,⟨(R u70 Z1089 70),(R (R Z2061 u72 72) u112 112),Z3242,(R u70 Z1089 70)⟩,⟨Z1374,(R Z2353 u48 48),Z3868,Z1374⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1406,(R u121 Z2516 121),Z4042⟩,⟨Z610,Z1573,Z2745,Z4127⟩,⟨Z916,Z1846,Z2903,Z916⟩,⟨(R u71 Z1153 71),(R Z2168 u122 122),(R (R Z3316 u112 112) u124 124),(R u71 Z1153 71)⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),Z1462,(R Z2592 u122 122),Z4062⟩,⟨(R u70 Z670 70),(R (R (R Z1661 u41 41) u49 49) u161 161),Z2782,Z4154⟩,⟨Z986,(R u70 Z1935 70),(R u121 Z3039 121),Z986⟩,⟨Z1207,Z2225,Z3384,Z1207⟩⟩,⟨⟨Z459,Z1493,Z2651,(R (R Z4082 u48 48) u112 112)⟩,⟨(R u71 Z727 71),Z1746,Z2802,(R u71 Z727 71)⟩,⟨Z1045,(R u71 Z1993 71),(R u61 Z3166 61),Z1045⟩,⟨(R Z1320 u122 122),Z2303,Z3524,(R Z1320 u122 122)⟩⟩,⟨⟨Z527,Z1526,Z2692,Z4103⟩,⟨Z849,Z1799,Z2845,Z849⟩,⟨(R u70 Z1097 70),(R u121 (R u73 Z2100 73) 121),Z3246,(R u70 Z1097 70)⟩,⟨(R u60 Z1379 60),Z2363,Z4018,(R u60 Z1379 60)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1418,Z2560,Z4047⟩,⟨(R u73 Z618 73),Z1579,(R Z2751 u125 125),(R (R Z4140 u48 48) u112 112)⟩,⟨Z933,Z1850,Z2909,Z933⟩,⟨Z1163,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3320,Z1163⟩⟩,⟨⟨(R u73 (R u65 Z412 65) 73),Z1471,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4067⟩,⟨(R u70 Z677 70),Z1699,Z2786,Z4160⟩,⟨Z997,(R u70 Z1944 70),(R u61 (R u57 Z3106 57) 61),Z997⟩,⟨(R u121 Z1246 121),(R u60 Z2237 60),Z3412,(R u121 Z1246 121)⟩⟩,⟨⟨Z474,Z1510,Z2659,Z4086⟩,⟨Z735,Z1757,Z2807,Z735⟩,⟨(R (R Z1056 u69 69) u81 81),(R u71 Z2002 71),Z3199,(R (R Z1056 u69 69) u81 81)⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z2311,Z3749,(R (R (R Z1345 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z563,Z1531,(R Z2698 u124 124),Z4108⟩,⟨(R Z868 u2 2),Z1828,Z2850,(R Z868 u2 2)⟩,⟨(R u70 Z1103 70),Z2117,Z3256,(R u70 Z1103 70)⟩,⟨(R u60 Z1384 60),(R Z2377 u112 112),Z4025,(R u60 Z1384 60)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1428,(R (R (R Z2566 u49 49) u58 58) u178 178),Z4052⟩,⟨Z633,(R (R Z1610 u64 64) u160 160),Z2755,(R (R Z4145 u48 48) u112 112)⟩,⟨(R (R Z950 u67 67) u81 81),Z1886,(R u121 Z2938 121),(R (R Z950 u67 67) u81 81)⟩,⟨Z1190,Z2205,Z3353,Z1190⟩⟩,⟨⟨Z437,(R Z1479 u125 125),Z2643,Z4072⟩,⟨(R u7 Z688 7),Z1730,Z2791,Z4167⟩,⟨Z1001,(R u70 Z1950 70),(R u61 (R u57 Z3116 57) 61),Z1001⟩,⟨(R u121 (R u73 Z1258 73) 121),Z2264,Z3441,(R u121 (R u73 Z1258 73) 121)⟩⟩,⟨⟨(R u73 Z501 73),Z1514,Z2676,Z4092⟩,⟨(R (R Z787 u72 72) u112 112),Z1777,Z2834,(R (R Z787 u72 72) u112 112)⟩,⟨(R u6 Z1074 6),Z2011,(R (R Z3207 u122 122) u125 125),(R u6 Z1074 6)⟩,⟨Z1370,(R Z2326 u125 125),Z3823,Z1370⟩⟩,⟨⟨Z574,Z1537,Z2729,Z4117⟩,⟨Z889,Z1834,Z2862,Z889⟩,⟨(R u7 Z1129 7),(R (R Z2143 u58 58) u170 170),(R Z3260 u125 125),(R u7 Z1129 7)⟩,⟨(R u60 Z1390 60),Z2419,Z4030,(R u60 Z1390 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1402,Z2425,Z4037⟩,⟨(R (R Z601 u5 5) u9 9),Z1567,Z2738,(R (R Z4124 u48 48) u112 112)⟩,⟨Z898,Z1840,Z2896,Z898⟩,⟨(R u71 Z1148 71),Z2165,Z3299,(R u71 Z1148 71)⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),Z1457,(R Z2588 u122 122),Z4058⟩,⟨(R u70 Z661 70),Z1635,Z2776,Z4151⟩,⟨Z979,(R u6 Z1923 6),(R u121 Z3036 121),Z979⟩,⟨Z1200,Z2221,Z3378,Z1200⟩⟩,⟨⟨(R u73 Z453 73),Z1487,Z2648,Z4078⟩,⟨(R u71 Z720 71),(R (R Z1742 u66 66) u97 97),Z2797,(R u71 Z720 71)⟩,⟨Z1032,(R u7 Z1978 7),(R u61 (R u57 Z3124 57) 61),Z1032⟩,⟨(R Z1317 u122 122),Z2276,Z3500,(R Z1317 u122 122)⟩⟩,⟨⟨(R u73 Z516 73),Z1522,Z2685,Z4098⟩,⟨(R u1 Z798 1),(R (R Z1795 u67 67) u97 97),Z2841,(R u1 Z798 1)⟩,⟨(R u70 Z1091 70),(R (R Z2063 u72 72) u112 112),Z3243,(R u70 Z1091 70)⟩,⟨Z1375,Z2360,Z4015,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1409,(R u121 Z2519 121),Z4043⟩,⟨(R u73 Z612 73),Z1575,(R Z2747 u125 125),Z4128⟩,⟨(R Z919 u3 3),Z1847,Z2906,(R Z919 u3 3)⟩,⟨(R u71 Z1155 71),Z2170,Z3317,(R u71 Z1155 71)⟩⟩,⟨⟨(R u73 (R u65 Z408 65) 73),Z1465,(R Z2593 u122 122),Z4063⟩,⟨(R u70 Z673 70),Z1693,Z2783,Z4156⟩,⟨Z990,(R u70 Z1938 70),(R u121 Z3040 121),Z990⟩,⟨(R Z1210 u72 72),(R u60 Z2226 60),Z3385,(R Z1210 u72 72)⟩⟩,⟨⟨Z460,Z1494,(R u60 Z2652 60),Z4083⟩,⟨(R u71 Z729 71),Z1748,Z2804,(R u71 Z729 71)⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z1997 71),(R u61 Z3167 61),(R (R Z1051 u69 69) u81 81)⟩,⟨(R Z1321 u122 122),Z2304,Z3545,(R Z1321 u122 122)⟩⟩,⟨⟨(R Z552 u140 140),Z1528,(R Z2694 u124 124),(R (R Z4105 u48 48) u112 112)⟩,⟨Z854,(R Z1820 u164 164),Z2846,Z854⟩,⟨(R u70 Z1099 70),(R u121 Z2102 121),Z3247,(R u70 Z1099 70)⟩,⟨Z1380,Z2365,Z4019,Z1380⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1423 u124 124),(R (R (R Z2562 u49 49) u58 58) u178 178),Z4048⟩,⟨(R u73 Z619 73),Z1581,(R Z2752 u125 125),(R (R Z4141 u48 48) u112 112)⟩,⟨Z942,Z1851,Z2910,Z942⟩,⟨Z1178,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3323,Z1178⟩⟩,⟨⟨(R u73 Z417 73),(R Z1476 u125 125),Z2624,(R (R Z4069 u48 48) u112 112)⟩,⟨(R u70 Z679 70),Z1701,Z2787,Z4161⟩,⟨Z998,(R u70 Z1946 70),(R u61 (R u57 Z3110 57) 61),Z998⟩,⟨(R u121 Z1249 121),(R u60 Z2239 60),Z3415,(R u121 Z1249 121)⟩⟩,⟨⟨Z484,Z1511,(R u60 Z2661 60),Z4088⟩,⟨Z739,Z1760,Z2812,Z739⟩,⟨Z1057,(R u71 Z2003 71),Z3200,Z1057⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z2317,Z3756,(R (R (R Z1346 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z565,Z1533,(R Z2699 u124 124),Z4111⟩,⟨Z882,Z1830,Z2855,Z882⟩,⟨Z1105,(R (R (R Z2138 u41 41) u58 58) u170 170),Z3257,Z1105⟩,⟨(R u60 Z1385 60),(R Z2381 u112 112),Z4026,(R u60 Z1385 60)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u61 Z1432 61),Z2570,Z4053⟩,⟨(R u6 Z644 6),(R (R Z1613 u64 64) u160 160),Z2758,(R (R Z4146 u48 48) u112 112)⟩,⟨Z951,Z1892,(R u121 Z2942 121),Z951⟩,⟨Z1193,Z2217,Z3372,Z1193⟩⟩,⟨⟨Z440,(R Z1480 u125 125),Z2644,Z4073⟩,⟨(R u7 Z691 7),Z1731,Z2792,(R u7 Z691 7)⟩,⟨Z1002,(R u70 Z1951 70),(R u61 (R u57 Z3117 57) 61),Z1002⟩,⟨(R u121 (R u73 Z1261 73) 121),(R (R Z2270 u112 112) u124 124),Z3445,(R u121 (R u73 Z1261 73) 121)⟩⟩,⟨⟨(R u73 Z503 73),Z1516,Z2677,(R (R Z4094 u48 48) u112 112)⟩,⟨(R (R Z789 u72 72) u112 112),Z1778,Z2835,(R (R Z789 u72 72) u112 112)⟩,⟨(R u6 Z1076 6),Z2043,(R Z3208 u125 125),(R u6 Z1076 6)⟩,⟨Z1371,(R Z2327 u125 125),Z3854,Z1371⟩⟩,⟨⟨Z575,Z1539,Z2730,Z4118⟩,⟨(R (R Z892 u66 66) u81 81),Z1835,(R (R Z2885 u64 64) u184 184),(R (R Z892 u66 66) u81 81)⟩,⟨(R u7 Z1130 7),Z2154,(R Z3261 u125 125),(R u7 Z1130 7)⟩,⟨(R u60 Z1391 60),Z2420,Z4032,(R u60 Z1391 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1842599 ok1842599)
