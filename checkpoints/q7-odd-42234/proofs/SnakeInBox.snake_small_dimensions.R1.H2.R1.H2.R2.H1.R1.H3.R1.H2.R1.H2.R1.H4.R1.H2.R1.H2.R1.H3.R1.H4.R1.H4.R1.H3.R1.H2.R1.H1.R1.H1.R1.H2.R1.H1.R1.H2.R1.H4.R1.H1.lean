import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2132160 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11274616849) (lf 286739) (lf 286739)) (lf 3984766962290204688420) (lf 120410416455883) (lf 62129722712109)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (lf 279253966913847318) (lf 51132995510293) (lf 16175145169)) (node (node (lf 102265185861787) (lf 119861129461846) (lf 102265185861787) (lf 102265185861787)) (lf 33539064504349) (lf 15101305051) (lf 3219847)) (node (lf 98967590600869) (lf 1728709) (lf 130307766132933) (lf 3162443))) (node (node (node (lf 109961364504713) (lf 14630469649) (lf 109961364504713) (lf 109961364504713)) (lf 7449468967) (lf 7315628109) (lf 16175177901)) (node (node (lf 30238650343447) (lf 125356540198966) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 6308945990) (lf 16577781943)) (node (node (lf 12684861589) (lf 15436873830) (lf 12684861589) (lf 12684861589)) (lf 12953559221) (lf 52232909938767) (lf 3244303)) (node (lf 100617059377319) (lf 14295867589) (lf 131407277777095) (lf 3162479))) (node (node (node (lf 112161730035856) (lf 92369177608216) (lf 112161730035856) (lf 112161730035856)) (lf 35737416605737) (lf 7449731143) (lf 69826438291535)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 119311441666201) (lf 15839494332)) (node (node (lf 10671579287) (lf 139653681234026) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 122610245099727) (lf 3277089)) (node (lf 101716168335525) (lf 14430052551) (lf 132506789404841) (lf 12885426181))) (node (node (node (lf 139273) (lf 102265856147496) (lf 139273) (lf 139273)) (lf 32989107363876) (lf 114912858317001) (lf 140203773452463)) (node (node (lf 6789122479188201341064) (lf 15034024008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399648923) (lf 122610379350171) (lf 2089185)) (node (lf 2617548835) (lf 9371810785588751483038) (lf 15101272225) (lf 3211569)) (node (lf 10994736874783114616866) (lf 43985364615176) (lf 495455339819909162) (lf 12214255623)))) (node (node (node (node (lf 303109) (lf 12214255633) (lf 303109) (lf 303109)) (lf 15906218155) (lf 129207314784459) (lf 13429734148749316948012)) (node (node (lf 83417800140907063963435012) (lf 126455917625396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015642742935) (lf 50583239688212) (lf 2023603)) (node (node (lf 2214830101) (lf 128657222615126) (lf 2214830101) (lf 2214830101)) (lf 11658617006051033448476) (lf 121510733455517) (lf 3350935)) (node (lf 1368103) (lf 1859783) (lf 1062977070778040516) (lf 3260753))) (node (node (node (lf 630801) (lf 15301640209) (lf 630801) (lf 630801)) (lf 12819243183) (lf 15906480331) (lf 1957999)) (node (node (lf 47830836371475) (lf 136351656640566) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136281) (lf 122609976533143) (lf 16712130793)) (node (node (lf 1302559) (lf 17047486590) (lf 1302559) (lf 1302559)) (lf 12685058205) (lf 69825364418591) (lf 3195157)) (node (lf 100067236446375) (lf 125907840344261) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 385055) (lf 105563317338136) (lf 385055) (lf 385055)) (lf 91880723694654925561987088) (lf 16040730831) (lf 140203907735787)) (node (node (lf 18143619751945) (lf 117660629778496) (lf 18143619751945) (lf 18143619751945)) (lf 106115288703145) (lf 136903762026697) (lf 8523604031)) (node (lf 14966579351) (lf 106115691405487) (lf 140202699612319) (lf 3227941)) (node (lf 128105521160357) (lf 127008023060679) (lf 132506789388489) (lf 14630469637))) (node (node (node (lf 1187977) (lf 119858042454056) (lf 1187977) (lf 1187977)) (lf 270246767524872212) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 7969822190145161576584) (lf 131954818023496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911211163) (lf 122610245001371) (lf 17114603713)) (node (lf 55528088969251) (lf 35738356260897) (lf 1876195) (lf 3309887)) (node (lf 129205167055019) (lf 128107132035269) (lf 130307900137643) (lf 14227767303)))) (node (node (node (node (lf 319495) (lf 12885426193) (lf 319495) (lf 319495)) (lf 12684992677) (lf 15772377291) (lf 130307900350669)) (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (lf 9076626847213796245654) (lf 990910679573217476) (lf 135255098540210)) (node (node (lf 6241361941) (lf 15034171482) (lf 6241361941) (lf 6241361941)) (lf 12953559227) (lf 15101305045) (lf 3178765)) (node (lf 30239724216359) (lf 55530505183301) (lf 1062977070777794724) (lf 3342685))) (node (node (node (lf 630813) (lf 15704342545) (lf 630813) (lf 630813)) (lf 16040452267) (lf 15906611405) (lf 62129856929839)) (node (node (lf 84023517438318590189256710) (lf 116560715481146) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279119913) (lf 9076770979996205891734) (lf 1040443)) (node (node (lf 6375612447) (lf 136354743648356) (lf 6375612447) (lf 6375612447)) (lf 35738356244527) (lf 123710025195727) (lf 3227927)) (node (lf 1384489) (lf 1630279) (lf 9076870068535266164902) (lf 3219847))) (node (node (node (lf 1302673) (lf 125354526933016) (lf 1302673) (lf 1302673)) (lf 8855234388183685070992) (lf 14966972615) (lf 132507192058031)) (node (node (lf 252219172996677640) (lf 126456722931776) (lf 252219172996677640) (lf 252219172996677640)) (lf 9150449853405433594024) (lf 9150593986187843240136) (lf 17114783967)) (node (lf 35736342732825) (lf 140200686117047) (lf 9371954918370892693662) (lf 3211559)) (node (lf 6789194545579406164104) (lf 1035945575865450695) (lf 136904835670185) (lf 15704342533))) (node (node (node (lf 1543675923) (lf 131952670539816) (lf 1543675923) (lf 1543675923)) (lf 846777897163571348) (lf 8855446076609772716176) (lf 62129856946225)) (node (node (lf 50031738724379) (lf 119860995244116) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844155546) (lf 990912328639266970) (lf 1974497)) (node (lf 55528894308389) (lf 292768064398032928) (lf 1876069) (lf 3195205)) (node (lf 1417261) (lf 8560262142083443769540) (lf 1071986469458690250) (lf 15301640199)))) (node (node (node (node (lf 79790579942186610048679940) (lf 14227767313) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 6241787981) (lf 16175177957)) (node (node (lf 116560313417877) (lf 116560447045686) (lf 116560313417877) (lf 116560313417877)) (lf 35737953558581) (lf 990909030104334484) (lf 17114783975)) (node (node (lf 12684861595) (lf 131956025983066) (lf 12684861595) (lf 12684861595)) (lf 12685107373) (lf 14832804045) (lf 3293453)) (node (lf 56628540203047) (lf 11953940561512800755716) (lf 7382818854) (lf 3178861))) (node (node (node (lf 1679505) (lf 16643981329) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 6376005711) (lf 69826572574799)) (node (node (lf 118209782210711) (lf 125356808634426) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023577) (lf 119311441764553) (lf 1702429935492874298)) (node (node (lf 6375858207) (lf 136354877866086) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 140202833862871) (lf 3244315)) (node (lf 252227970163589156) (lf 56630687948871) (lf 128108608659657) (lf 11274616837))) (node (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (lf 12550856883) (lf 1712209) (lf 131407411994799)) (node (node (lf 119307817394325) (lf 139650862661696) (lf 119307817394325) (lf 119307817394325)) (lf 1531963) (lf 6241869851) (lf 17114587327)) (node (lf 106113677893785) (lf 140200551866543) (lf 15101321425) (lf 3162411)) (node (lf 8560118009301034123400) (lf 44535120437257) (lf 9150666052579047833768) (lf 1187847))) (node (node (node (lf 29138736029715) (lf 102266661453876) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 14698602707) (lf 62129789599792)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026805) (lf 51133398294557) (lf 1144050660901912768)) (node (lf 99517413531813) (lf 12953559201) (lf 6778552356) (lf 3211591)) (node (lf 7315267629) (lf 8560262142083443769480) (lf 1071985919098699946) (lf 16643981319))))) (node (node (node (node (node (lf 1161947396767268868) (lf 11275477032) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 11879686315) (lf 129206509478091) (lf 59930565189709)) (node (node (lf 46731190542357) (lf 119858847760436) (lf 46731190542357) (lf 46731190542357)) (lf 34088551759894) (lf 6174711876) (lf 16175145137)) (node (node (lf 119857371906203) (lf 15034138710) (lf 119857371906203) (lf 119857371906203)) (lf 35738221977645) (lf 123709890977949) (lf 3227907)) (node (lf 125355869667493) (lf 1859781) (lf 130307766132901) (lf 3178833))) (node (node (node (lf 109962438246537) (lf 14630920282) (lf 109962438246537) (lf 109962438246537)) (lf 7449600047) (lf 14027432139) (lf 15906676941)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 6308945942) (lf 16577650871)) (node (node (lf 14832345237) (lf 15705309290) (lf 14832345237) (lf 14832345237)) (lf 12953559213) (lf 69825364451415) (lf 3260687)) (node (lf 127005338443943) (lf 15369609413) (lf 131407277777063) (lf 3211631))) (node (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (lf 62125695672361) (lf 7449862223) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 139650460008506) (lf 18143619768341) (lf 18143619768341)) (lf 106115288719529) (lf 123709622493385) (lf 2089087)) (node (node (lf 12819095707) (lf 136355548954736) (lf 12819095707) (lf 12819095707)) (lf 69823216672815) (lf 140202699612375) (lf 3293473)) (node (lf 128104447402149) (lf 15503794375) (lf 136904835915977) (lf 13422362629))) (node (node (node (lf 270353) (lf 105564391079976) (lf 270353) (lf 270353)) (lf 32989107363860) (lf 123709085573321) (lf 9372026984762366017742)) (node (node (lf 7969714099905612644488) (lf 125357748158536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 121510733439131) (lf 2089153)) (node (lf 2885984291) (lf 9371810785588483047582) (lf 8302034753247350751392) (lf 3326257)) (node (lf 102816082665643) (lf 110514274869385) (lf 131407546245323) (lf 12482723847)))) (node (node (node (node (lf 565253) (lf 12215001142) (lf 565253) (lf 565253)) (lf 11879686309) (lf 14698537163) (lf 13429720636300764741676)) (node (node (lf 83418980732527781374738436) (lf 128654940913716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7010591510958326464662) (lf 50583239688212) (lf 1859795)) (node (node (lf 4093911069) (lf 131955757547606) (lf 4093911069) (lf 4093911069)) (lf 106115557187765) (lf 14832853197) (lf 3178761)) (node (lf 25841275035683) (lf 1017928978064261316) (lf 1062977070778040484) (lf 3342673))) (node (node (node (lf 237573) (lf 15302008932) (lf 237573) (lf 237573)) (lf 16040468655) (lf 14027432133) (lf 62129856929895)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 35737953542185) (lf 9076798002144061571270) (lf 16711884985)) (node (node (lf 2214846491) (lf 126459138850916) (lf 2214846491) (lf 2214846491)) (lf 7084401006900703232156) (lf 12913148743045081579550) (lf 3227925)) (node (lf 126455515512999) (lf 125908377215173) (lf 9076870068535266394278) (lf 3162491))) (node (node (node (lf 647199) (lf 109961363914776) (lf 647199) (lf 647199)) (lf 97318524526761) (lf 13893198023) (lf 132507192090831)) (node (node (lf 252219172996694036) (lf 119859653066816) (lf 252219172996694036) (lf 252219172996694036)) (lf 106115288703129) (lf 119311307448473) (lf 69826438225983)) (node (lf 14966841503) (lf 106115691405471) (lf 140202699579599) (lf 3309861)) (node (lf 128104447385737) (lf 15503843527) (lf 132506789388457) (lf 1835013))) (node (node (node (lf 1319057) (lf 15033761832) (lf 1319057) (lf 1319057)) (lf 101716973625493) (lf 8855378520966094717072) (lf 9372026984762097385646)) (node (node (lf 7969822190145161560200) (lf 136352864600136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 102816351084699) (lf 999920078253867210) (lf 2040049)) (node (lf 55528894275619) (lf 35738356162593) (lf 15772475619) (lf 3326271)) (node (lf 102266259734699) (lf 128107668906181) (lf 131407411962027) (lf 14362001415)))) (node (node (node (node (lf 581639) (lf 12886089792) (lf 581639) (lf 581639)) (lf 15906218149) (lf 1679437) (lf 130307900350637)) (node (node (lf 117110136348821) (lf 102266795671606) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651826838) (lf 8117540287063797563540) (lf 17114800375)) (node (node (lf 6241624093) (lf 125358956118106) (lf 6241624093) (lf 6241624093)) (lf 103916399665325) (lf 123709890928797) (lf 3195149)) (node (lf 56628003282983) (lf 55531042054213) (lf 1892455) (lf 3162463))) (node (node (node (lf 630829) (lf 15704662122) (lf 630829) (lf 630829)) (lf 12819226791) (lf 8707854109071898132676) (lf 69826572574823)) (node (node (lf 100615985504407) (lf 117660227125306) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119897) (lf 9076798002144061472918) (lf 876635)) (node (node (lf 6375596059) (lf 139653278580836) (lf 6375596059) (lf 6375596059)) (lf 35738356244511) (lf 140202833862875) (lf 3277079)) (node (lf 26940786663461) (lf 47834058006599) (lf 9076870067985174806694) (lf 3342715))) (node (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 8855301943827497320592) (lf 16040714439) (lf 140203907735759)) (node (node (lf 101715094462613) (lf 128655746220096) (lf 101715094462613) (lf 101715094462613)) (lf 9150449853405433594008) (lf 9150593986187843141784) (lf 17114783935)) (node (lf 10625473221738958618640) (lf 105015911309487) (lf 9371950412022486253726) (lf 3227943)) (node (lf 8560118009301034123428) (lf 1646665) (lf 9150666052579048063176) (lf 16107044869))) (node (node (node (lf 1812111379) (lf 136350717116456) (lf 1812111379) (lf 1812111379)) (lf 828761849185206420) (lf 14430150867) (lf 62129789829200)) (node (node (lf 50031738707987) (lf 15034122324) (lf 50031738707987) (lf 50031738707987)) (lf 846779546229620890) (lf 999919527894007962) (lf 1974465)) (node (lf 55528894341157) (lf 292766964886405152) (lf 59930162274341) (lf 3293509)) (node (lf 3020251173) (lf 7969930299079227113608) (lf 1071986469458690218) (lf 15435874311)))) (node (node (node (node (lf 79791760533807327459983364) (lf 14228267092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 7315529805) (lf 132507057823949)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 990910679573102740) (lf 17114783959)) (node (node (lf 14832345243) (lf 136354072559706) (lf 14832345243) (lf 14832345243)) (lf 12685107357) (lf 14832803997) (lf 3326221)) (node (lf 88858040197222780681601030) (lf 13758963909) (lf 6912786470) (lf 3195245))) (node (node (node (lf 1417373) (lf 16644186232) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 7449747535) (lf 69826572574767)) (node (node (lf 100066162573463) (lf 126456320278586) (lf 100066162573463) (lf 100066162573463)) (lf 66524279021593) (lf 119311441764505) (lf 1941725)) (node (node (lf 10805829787) (lf 139653412798566) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 123710025162911) (lf 3277083)) (node (lf 252224121671548936) (lf 12027664488512367419398) (lf 128108608659625) (lf 12080021509))) (node (node (node (lf 1695919) (lf 139648178307096) (lf 1695919) (lf 1695919)) (lf 102266796671155) (lf 62127843434569) (lf 140203773485263)) (node (node (lf 101715094446217) (lf 116561655005256) (lf 101715094446217) (lf 101715094446217)) (lf 279256166205571098) (lf 423388948615217178) (lf 1148553160883421374)) (node (lf 123705863938201) (lf 140200551866527) (lf 15101321377) (lf 3244331)) (node (lf 8560118009301034107016) (lf 43985364631620) (lf 9150666052578913616040) (lf 10200743943))) (node (node (node (lf 46730922074131) (lf 105565196386356) (lf 46730922074131) (lf 46730922074131)) (lf 34088619008038) (lf 1761491) (lf 62129655382064)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026797) (lf 1567303803656044572) (lf 3162371)) (node (lf 125905692598437) (lf 7121298999747529801888) (lf 59380406452260) (lf 3227975)) (node (lf 4094009381) (lf 8560262142083443753096) (lf 1941613) (lf 17046683655))))) (node (node (node (node (node (lf 73733) (lf 12080021521) (lf 73733) (lf 73733)) (lf 11611234469) (lf 14698520779) (lf 62129722662989)) (node (node (lf 46732801155093) (lf 15033860148) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091735) (lf 6174711828) (lf 2023651)) (node (node (lf 119859250970779) (lf 125358687682646) (lf 119859250970779) (lf 119859250970779)) (lf 35738221977629) (lf 121510733455565) (lf 3318163)) (node (lf 125356406538405) (lf 1663175) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 237585) (lf 1835025) (lf 237585) (lf 237585)) (lf 11879702699) (lf 13758980293) (lf 15906676909)) (node (node (lf 47832447000599) (lf 128655075131446) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 5839044630) (lf 9372063017957162926262)) (node (node (lf 14832607389) (lf 16107962480) (lf 14832607389) (lf 14832607389)) (lf 12953559197) (lf 52232909938719) (lf 3293455)) (node (lf 127005875314855) (lf 15369674949) (lf 135805726941351) (lf 3285391))) (node (node (node (lf 385041) (lf 100065759117336) (lf 385041) (lf 385041)) (lf 62126769446957) (lf 14027448523) (lf 110621361574202983892762670)) (node (node (lf 13745439023113) (lf 109964048269376) (lf 13745439023113) (lf 13745439023113)) (lf 106115288719513) (lf 136904298930389) (lf 8523735135)) (node (node (lf 14966579355) (lf 139654083887216) (lf 14966579355) (lf 14966579355)) (lf 96114251522628260181950494) (lf 122610245099679) (lf 3178789)) (node (lf 128105521160359) (lf 118211393167559) (lf 136904835915945) (lf 14227767301))) (node (node (node (lf 401425) (lf 116559507521576) (lf 401425) (lf 401425)) (lf 30789882642452) (lf 123709085556937) (lf 9372026984762366017710)) (node (node (lf 7969822190145161576596) (lf 126457259802696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911276715) (lf 121510733373595) (lf 17114734817)) (node (lf 1351717) (lf 1581121) (lf 15504023779) (lf 3277117)) (node (lf 129204361732267) (lf 128107668906183) (lf 131407546245291) (lf 12885426183)))) (node (node (node (node (lf 73735) (lf 12482723857) (lf 73735) (lf 73735)) (lf 12685025453) (lf 15772278987) (lf 16175177963)) (node (node (lf 99516339658901) (lf 131953475846196) (lf 99516339658901) (lf 99516339658901)) (lf 9076653869361651925158) (lf 119311307415701) (lf 1859763)) (node (node (lf 6241394717) (lf 136353804124246) (lf 6241394717) (lf 6241394717)) (lf 106115557187757) (lf 14832853149) (lf 3211529)) (node (lf 30239321546787) (lf 1613893) (lf 1044961022799544484) (lf 3195229))) (node (node (node (lf 368645) (lf 15435874321) (lf 368645) (lf 368645)) (lf 11745452199) (lf 14832738501) (lf 69826572574827)) (node (node (lf 47832447049751) (lf 105565599039546) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542169) (lf 8191327264458147414166) (lf 1040491)) (node (node (lf 2214846487) (lf 128658162139236) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 12913288357382577569822) (lf 3162391)) (node (lf 126456052383911) (lf 125908377247941) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 647215) (lf 119856968712216) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 14966972619) (lf 132507192090799)) (node (node (lf 252215324504653832) (lf 15033958464) (lf 252215324504653832) (lf 252215324504653832)) (lf 101716973658265) (lf 123709622395033) (lf 69826371108926)) (node (lf 1318945) (lf 140200686117051) (lf 140202699579551) (lf 3326245)) (node (lf 128105521225897) (lf 15503909063) (lf 128108474212521) (lf 15301640197))) (node (node (node (lf 1450129) (lf 125355600674856) (lf 1450129) (lf 1450129)) (lf 103915996881045) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 855787295844221098) (lf 999920078253867162) (lf 2040033)) (node (lf 29140078370853) (lf 292768064666533936) (lf 1892579) (lf 3350935)) (node (lf 128654538801323) (lf 128106595131529) (lf 131407411765419) (lf 14630469639)))) (node (node (node (node (lf 1122313) (lf 13422362641) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 5436448843) (lf 15906726093)) (node (node (lf 98966516727957) (lf 105565330604086) (lf 98966516727957) (lf 98966516727957)) (lf 9076653868811560468630) (lf 990910679573217428) (lf 16712130791)) (node (node (lf 10805813403) (lf 126458467762266) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 15101305037) (lf 3244301)) (node (lf 56628540153895) (lf 55531042086981) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 9887797121271134814212) (lf 16107044881) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 1695823) (lf 62129856897103)) (node (node (lf 118208171548823) (lf 119859250413626) (lf 118208171548823) (lf 118208171548823)) (lf 35737953443865) (lf 9076798001593970114710) (lf 876603)) (node (node (lf 4228112407) (lf 128658296356966) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 123710025195679) (lf 3162395)) (node (lf 22542605918217) (lf 56630151028807) (lf 132506789404901) (lf 1187845))) (node (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (lf 12282405043) (lf 16040845519) (lf 140203773485287)) (node (node (lf 119307280507029) (lf 131954281152576) (lf 119307280507029) (lf 119307280507029)) (lf 9150449853405433495704) (lf 9150593986187708924056) (lf 17114718431)) (node (lf 106113677910169) (lf 105015911309471) (lf 15101321437) (lf 3309863)) (node (lf 8560081976655523119240) (lf 44535120453701) (lf 9150666052579048063144) (lf 16643981317))) (node (node (node (lf 14295127719955) (lf 139649252048936) (lf 14295127719955) (lf 14295127719955)) (lf 846776247694688404) (lf 14698586323) (lf 62129789829168)) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855786745484361882) (lf 1810525) (lf 1843393)) (node (lf 88253503491431971867082756) (lf 12953575613) (lf 7248584772) (lf 3342661)) (node (lf 3288703013) (lf 8560226109437932765320) (lf 1071986469458493610) (lf 15704342535)))) (node (node (node (node (lf 79791760605864921497911300) (lf 14362001425) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 6241755205) (lf 132507057823917)) (node (node (lf 30238247673875) (lf 119858981978166) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 1761367) (lf 17114783927)) (node (node (lf 10805813397) (lf 139652607492186) (lf 10805813397) (lf 10805813397)) (lf 106115557138605) (lf 8265136760400524181660) (lf 3162383)) (node (lf 88859811084653856798556166) (lf 14295834821) (lf 131407277777123) (lf 3309933))) (node (node (node (lf 1679517) (lf 17046683665) (lf 1679517) (lf 1679517)) (lf 62125695688745) (lf 5302214727) (lf 69826438324327)) (node (node (lf 117658348617879) (lf 128655343566906) (lf 117658348617879) (lf 117658348617879)) (lf 106115288719541) (lf 123709622509769) (lf 1941693)) (node (node (lf 10805829783) (lf 131957099724906) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 140202833862863) (lf 3178785)) (node (lf 252227970163589128) (lf 12027736546106405347334) (lf 136905372803303) (lf 12214255621))) (node (node (node (lf 113261375897744) (lf 98967321215016) (lf 113261375897744) (lf 113261375897744)) (lf 1482805) (lf 62127843418185) (lf 140203773485231)) (node (node (lf 119307280490633) (lf 117661166649416) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559963) (lf 122610379350227) (lf 2089209)) (node (lf 8265006124671624773776) (lf 140200551833775) (lf 15101305049) (lf 3309867)) (node (lf 1400875) (lf 40136872591368) (lf 1925227) (lf 11274616839))) (node (node (node (lf 46731190509587) (lf 109963242962996) (lf 46731190509587) (lf 46731190509587)) (lf 34088619008022) (lf 1794259) (lf 16175194345)) (node (node (lf 120409073885339) (lf 136353669906516) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 123709890978005) (lf 3187075)) (node (lf 125906229469349) (lf 1630405) (lf 59380406452260) (lf 3293511)) (node (lf 7315234853) (lf 1663051) (lf 62129722712165) (lf 10200743953))))) (node (node (node (node (node (lf 172037) (lf 12080783412) (lf 172037) (lf 172037)) (lf 12684992683) (lf 15772262603) (lf 62129722662957)) (node (node (lf 46732801187861) (lf 125356405981236) (lf 46732801187861) (lf 46732801187861)) (lf 135802505339063) (lf 5704810516) (lf 2023635)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 11658630518499585654812) (lf 14832853205) (lf 3326211)) (node (lf 125356406571173) (lf 1728711) (lf 130307497435301) (lf 3244369))) (node (node (node (lf 368657) (lf 1835153) (lf 368657) (lf 368657)) (lf 11879702695) (lf 14832738507) (lf 8855504637150434525356)) (node (node (lf 30238650327059) (lf 131953610063926) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136297) (lf 51682885550102) (lf 2039929)) (node (node (lf 8117414157133615939732) (lf 16644833400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685058221) (lf 69825364418639) (lf 3326223)) (node (lf 127005875364007) (lf 117111747322053) (lf 131407143297191) (lf 3342703))) (node (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (lf 62126769446953) (lf 14966989007) (lf 132507192090855)) (node (node (lf 18143619768329) (lf 116561118134336) (lf 18143619768329) (lf 18143619768329)) (lf 101717107875993) (lf 123709622493337) (lf 8523735103)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 140202699612367) (lf 3195173)) (node (lf 101716705222821) (lf 127007486189767) (lf 128108608430249) (lf 14362001413))) (node (node (node (lf 663569) (lf 117659019165736) (lf 663569) (lf 663569)) (lf 32988905898004) (lf 132505178579145) (lf 8855513644349823500462)) (node (node (lf 7969822186296669536392) (lf 128656283091016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911276699) (lf 122610245066907) (lf 17114734785)) (node (lf 29139809902627) (lf 35738356260913) (lf 15772459235) (lf 3309885)) (node (lf 129205167038635) (lf 128106595147913) (lf 130307900334251) (lf 13422362631)))) (node (node (node (node (lf 188423) (lf 12483436602) (lf 188423) (lf 188423)) (lf 15906250925) (lf 129207314800843) (lf 15906726117)) (node (node (lf 117108525703317) (lf 136351522422836) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651925142) (lf 121510330671253) (lf 1728691)) (node (node (lf 4093878293) (lf 139652339056726) (lf 4093878293) (lf 4093878293)) (lf 106115557187741) (lf 123709890928845) (lf 3227913)) (node (lf 56627600613411) (lf 46734412161093) (lf 1062975421309026468) (lf 3277149))) (node (node (node (lf 368669) (lf 15436226662) (lf 368669) (lf 368669)) (lf 12819226795) (lf 15906480325) (lf 62129856929871)) (node (node (lf 84022336846697872777953286) (lf 109963645616186) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023605) (lf 9076798002144061571222) (lf 1040475)) (node (node (lf 4228128799) (lf 131956697071716) (lf 4228128799) (lf 4228128799)) (lf 35738356244535) (lf 123710025195735) (lf 3211543)) (node (lf 126456052433063) (lf 1026937276964864197) (lf 9076843046387410583718) (lf 3195259))) (node (node (node (lf 9961593105864873607174) (lf 15033630744) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 16040714443) (lf 132507192058063)) (node (node (lf 252219172996694024) (lf 125357211287616) (lf 252219172996694024) (lf 252219172996694024)) (lf 106115288604825) (lf 136903761928345) (lf 17114783983)) (node (lf 35736342749209) (lf 106115691372703) (lf 8265145767599913156766) (lf 3162407)) (node (lf 128104984289417) (lf 127008023109831) (lf 132506789159081) (lf 15435874309))) (node (node (node (lf 1712273) (lf 128654135607336) (lf 1712273) (lf 1712273)) (lf 846777897163571364) (lf 8855446076609906933904) (lf 62129856946257)) (node (node (lf 50029725442067) (lf 117661971955796) (lf 50029725442067) (lf 50029725442067)) (lf 855787295844221082) (lf 999920078253801626) (lf 2040001)) (node (lf 55528357437477) (lf 292768064666533920) (lf 1925347) (lf 3178821)) (node (lf 128655344107691) (lf 128107668971721) (lf 129207851638955) (lf 1835015)))) (node (node (node (node (lf 40134926082057) (lf 13422960712) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 5436448837) (lf 15906726061)) (node (node (lf 116558702772373) (lf 109963377180726) (lf 116558702772373) (lf 116558702772373)) (lf 1515577) (lf 972894631594852500) (lf 16712130743)) (node (node (lf 10537361557) (lf 128657491050586) (lf 10537361557) (lf 10537361557)) (lf 12685107381) (lf 15101304989) (lf 3260685)) (node (lf 56628540137507) (lf 11953868503918762827780) (lf 7382818886) (lf 3342687))) (node (node (node (lf 1286289) (lf 16107315312) (lf 1286289) (lf 1286289)) (lf 16040583343) (lf 5436465223) (lf 62129856897071)) (node (node (lf 118209782161559) (lf 15033909306) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023593) (lf 123709622509781) (lf 745531)) (node (node (lf 6375596055) (lf 131956831289446) (lf 6375596055) (lf 6375596055)) (lf 35738356211759) (lf 123710025162959) (lf 3195163)) (node (lf 26940786647049) (lf 56630687899719) (lf 136904835916005) (lf 10200743941))) (node (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 12550840499) (lf 8781650092566125297862) (lf 131407411994831)) (node (node (lf 101715631349909) (lf 136352327729216) (lf 101715631349909) (lf 101715631349909)) (lf 9150449853405299277976) (lf 1794139) (lf 17114718399)) (node (lf 123705863954585) (lf 140200551866551) (lf 15101321433) (lf 3326247)) (node (lf 8560118005452542083208) (lf 40136939708425) (lf 9150634525732254580904) (lf 17046683653))) (node (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 1745107) (lf 508967238280806448)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 51133398294605) (lf 16175079617)) (node (lf 88255274378863047984037892) (lf 12953575585) (lf 7248584740) (lf 3162439)) (node (lf 4094042157) (lf 8560262138234951729288) (lf 1062978719843958954) (lf 16107044871)))) (node (node (node (node (lf 110512261243017) (lf 14362484822) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 7315497029) (lf 16175177933)) (node (node (lf 47830433718291) (lf 15033876534) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 52232641372183) (lf 16577781975)) (node (node (lf 14832378013) (lf 15302656100) (lf 14832378013) (lf 14832378013)) (lf 106115557138589) (lf 1826911) (lf 3211535)) (node (lf 88859811120685952352403462) (lf 15369576645) (lf 135805726957799) (lf 3342701))) (node (node (node (lf 1679533) (lf 17046839422) (lf 1679533) (lf 1679533)) (lf 62126769446959) (lf 6375989319) (lf 61030076833839)) (node (node (lf 117659959279767) (lf 131953878499386) (lf 117659959279767) (lf 117659959279767)) (lf 101717107974313) (lf 123709622509721) (lf 1810621)) (node (node (lf 14966595743) (lf 136355146301546) (lf 14966595743) (lf 14966595743)) (lf 69823350956063) (lf 140202833862815) (lf 3211553)) (node (lf 252227970163572744) (lf 13893181639) (lf 132506789404873) (lf 12482723845))) (node (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 12396576851988690042896) (lf 140203773452495)) (node (node (lf 119309428007061) (lf 119860189937736) (lf 119309428007061) (lf 119309428007061)) (lf 103916399648939) (lf 122610379350219) (lf 2089201)) (node (lf 8265006124671624741008) (lf 140200551833759) (lf 15101304993) (lf 3326251)) (node (lf 10994520702001000833058) (lf 43985364631560) (lf 7449976939) (lf 12080021511))) (node (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 30790016876566) (lf 1744981) (lf 16175177961)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504365) (lf 123709890977997) (lf 3195139)) (node (lf 125906229502117) (lf 1663173) (lf 125909316706469) (lf 3342663)) (node (lf 7315365933) (lf 1486237360290627659) (lf 62129722712141) (lf 10201735192))))))
set_option maxRecDepth 524288 in
private def p2132160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f23b7c39309051b3e0ca827a8c930cb441287ef0f961b6436e8457124e1164152827d04f615d42bb867b015605841ca824512e917ae20182e508fa244434585e70be21834492860f123e209c4b781070bf61abc494847b12061a3c34382df03d220943f787cb05d203e408b86db00ba147c23b843511e6128425185750aee0e4c1ca816504ea22140b58173006a1c4438986fd0e021bec38e87770f0a000c1de845f015219cc31b804e8bcf100c172847d12221abc494847b12061a3c34382df03ce209c41287ef0f9618a42f289850c921954360812906b6249449084f505de03e40a0804108ee104c4798483090a16642cb8189076e0ee414a889f032e0664027871d0e3e1bf438087110ede1e0c37f839908be000c339807d0c0e00d2172c40303d2079c41382e50bce24a4357891101fe03f402e856f12de01042f8850b08aa13aa2f3c40305ca0b7c0f488270bd61b042fd896f0bce183c08b80f9123e01742ba838d071612641df896911e517ae20182e505d6261c2f586cf0d21261e413811b12de267a172c40305be261c27989110d5e24a417286bb133a267e2b785f0933b209c20182df130e13cc48886af12520b9427a81e70c5217ac32a89210b2e0ec41c5838d085a010428d898d890623ca172c2e505de1a2436085e50db50b9617286d30d82179c34849878806079c0f4898712220b7c3578929131a1b542f8860f123e17ec28f88270aea0e341c583b108a201742a6899b8942240a4c6c68d0db20bba4c3c82709e2261c2868040931315242a3805c85bf2624494840305be0bdc0f3882706360c4418b8995008223344c689970d0a1b3c2f849998dfe000a4cbc56f0d21263620988850d1617c4314865512421b7449382af0b320984131816102ca1a2c41287ef0f9611dc1c088f30b1e021c03f891f12e3000c0b989709313100c17181e7104e1abc488831b0082261e285847d09e1100e4138987131a1a2c34682f30806262449486af12220c6c18c84f11323142c02049898806261c4c6868d05e60bd4413835b130a26542fa4403930e263434682f305ea209c4c4892906b60d6402e8403132126364c38827131a24a44cc89850bf2265c4c782f0932f209c4cb4999931a24a44c3882706b60bc44cbc9930bee265618d896e9327209c203899186360c64020498d930e209c3578911082226324c4c31b131126362fb896f06361434179868f09e1262e2f985f9042a10a40204987930e0464413896f1315261e4c889870206046c08b81070ade03b44c982ed131a263c2fc4993904a1fbc3e586890d1e096412b86c1113e22142fd860f123e15dc2ba816b02e60e3424c88f3072a0e4c01a88e10e221bf437d800300fe01d404d80ab013a240c42783c1098212c24c3c9110d5e24a42b780ed104e20943f787cb025203e41ad8145028225bc17689870be61a24347825904ae0ff431486550d82227c442892109ea109c1bf83850a3a12d448184db0b32165c290849f032e06641db804f11c21c7c38086ff000601d403c8077109e132c24b4991904e03f44b7897a931f209c208840d122201743578359125126360a18827046e017432d844f1252261c357891101fa25ba4c5c987104e046418c84070081262641386af12220c642048040930f15bc2fb49858cba196c02e49838e3e260601a87010e2525de171811905ba03fc4bb82f7104e25ec49186ad0bfa24a41888319062e233402088850a16101415784eb0a8e0174130857502e20e34435843308b219cc33d86290c5608ec49081a3047125fe315859892fb1bec001497b8ade10442fb49778232209c10a8041085e10c420982f7104a1fbc3e58311062e233444282af04c2098c0b5817300ee1264479807f010e25d60018971806a1bec3afc7ad0e21077e356892901fe209c0ef805d0a8e102c27541df92e223cc356892901fa0b642fd8827104a08641ac897507fa10a4274804103e20824312862105da247c49286890db618a433089210b32165c2f085770aea19cc0b081df072a0e4c21b875e92eb1ab4494835901fa135c41384eb0a3e150c481897505da1a3412b88850daa12844bb83b1008210bc1c549758bf6209c0ee81e30082104c217861f124a240c2508903104a0ec41c5856d124218ac4be49718d5a24a407e80ff0bf6135c413882508ea25c402e83590dbe24944ba84eb0a3e150c36886d5120625ec0ee81e305d6010434884130ada248431584a112fb178433983b9076e0ffc3c0c45f0f021eb43c1497b904e0bb43468257110a25dc02083a1071625e61d884a092ef17ec312820f123e08e42bb8575031205c41c6886b0716068c1d8859b124125d641380ff00ba0d6423a80fd085213a4020820906fe0bb424884990d12095c36d80950c52198425d84cb1242240c4708973876e165a4b8c40b12e11d7e3af845f0e121e2a4b8c475104e13c4275854708aa24a435886ad116e248c07e896f0d820b8c2fa496f8c2e1854020496d8d1a1a244ab496b879212aa4b4c39311c1259e1df840b071525960cb819912c7000c02786ff0f621c7a4b0c71f009d257e1c1837f0be125760d0805d00d201ac3ff895b858e03a24acc0b70961255e0d285ae92ab0abc44a4953912a254615b885e929f0a5c137894d92962254157887692970a7c152887a9293045c08080510081) (q (ReplayFast.packedGroup 6 0x143c049db801200144e3499d933a1f524ebc22d035d271e12381be934b026c3da80c1133a1f544d280a50f7a277414b82b305721eec3e0825513ae1f5c4e386b10d5e1ab43df87c90fa20c5c07e827112de276c04b49dd8af61f5c37087ca8af7002400386b10d5e1ab43df87c90fa226a40058009062e26c43e285070d8217ec307857b0f99264e4c987ba938b159c34849a5933a1f5404d87c7134a0a5c15482b90f7a1f0435189bf1389269604d87c70016002400389a50d361f5c4d086b10d5e1ab43e687bf0f921f443078265090e1eec3e2831713b7141c36049a58016001c24387c5134a1f2a3c9c7ad0f250c2e12b830b04dd1c9e3cb8709809e1c2439349d988fa265a30dc61b0081188630f862093af1a741a889ae93ab18cc2cb49d393621f124e8c6330b3126fe1a389be939f06942d549cd879216a2310c6210081272e1d384908e6b1eb439a49c982960d8a39bc7b10e6d271e4e38351068e1f5c35887be938f270c4e2c7bf0d621b8c3eb49c384b20c4417749c1862e0bba4dfc259051d26f6136858e9377150420784f2937314bc27649b7874212424dac625008126b634d89ac93670f3425a41ab846606aa4d8c00b000e121a4d7c255057a0a3a4d6c473096e14e425749ab8a8a12d24d4c2650f750c8e1918040934f1ac43eb49a588e612dc25785390a5e1f5c35787c893471f344d0c00b001215e24cfc54309690ed61da8596933b1bb43e547538f521d4a4c9c009000e09924c7c3ab07f5261e1dc84a10886165a4bbc3c90b5d1dee3d4877a8f030edc1ee46d38a420ee425044e78762165a271c5b90b5d10561c98578869b114c1a6440380ee10060b28274869b08dc02e41df8852082402041cb8396248c3598911069a100420181df0396248c359847d1221100e0e5892309ce0d3435986d3122110062738403069a072c49186ad12521acc488882706360c64020841509da13bc343840109c61b6a20ac1cb12460c6c41383190082139c201834d0d5a24a4359891105ba1b6c343841489cf1e0427382e1130d139e0e58923130e1acc488878109ce1ab449486dd0dbe1b4449389250d2225dc2b4891e930f072c49186b312221e04273834d03bf077c36047818396248c359891108fa072c49188270d6624441a684f10f021b0418d8319080a01023c0c3fd0396248c35689290dbe249436886b31222209c4c48359080617ec35e82f105de0774116868d070a17842d9862b1241100e0e589230d5a24a436a84028c9306542cc44038396248c35689290dae0d340e589230d662444201844f0bdf11f42754403880617bc413831b0c920102369c47d09d919260e589230d66244423e81cb12461acc488834d082b101427544038396248c3598911104e100c17682ef046210522f7c1cb12461acc48888270632100c17682ef03c6105607f805c88070d340e589230d66244434786c103be13b21a6c1cb12461ab449486b31222209c285850d00820c641a686890806138c2f784150db517be4c484e10bd7078c17844e386b60d6402e44158396248c3598911069a1ab4494868f0dbe249435d868d0a16209c2868041063218a436b86d5082a0bc427981dd040a0ff41bf85e10b1e17f448f44158c52072c49186b312220d3435689290d1e096444f86bb08061a3428588270a1a010418c82eb09ca03fc02e822b0cc2085c49081650b2e16641d88195071621ac1c6817b0af2247a201c34d0d1e1a3434481cb12461acc488850711e613d435689290a8e102c27982e70db6114c1c583ff871a120a1a6c1cb12461acc488850b104e143402083190a0e23cc27a86ad125220941a6840305da0bbc0ee81e309c603fc270805d086a1b7c49285eb0db61a443148569123e17f42f085750ce610541ff83930f0117ae49288f30d0a1a64490862b0b2e120c1d8838d0715100e1a681cb12461acc488850b104e143402083190d5a24a41ad835900ba262420182f309c61b4c35685eb125117b605680ab12c917ae36b86df124a1a441c485690ada115c48f892108b217f42f3c62b0ce5100e174847d09e50d360e589230d66244428588270a1a010418c86ad1252139417982ef03c60d6c205805c85bf01dc24241cb904e100c0f381e905be0d34494898f00ba0d6c0e586890bd6109c020831b01f20bba0e5c40305be17a40e585e6840305942c741cb869a24a4413840303d2263c02e835b05be17b436d851f0c92261c48184a3029204fc0a288f30402247c2f785e903ce13d435f8483090a0bbc1c6807704b2095c2c78589113e060405281c903960384427498f881a0b7a4c3c5ed03d2209c4c2840d00b9261634d835b0a9a1b6a324c2df0806079c41385eb084e146c02045eb88060b7c2f485e793261b021a6c2df0d5e0d32100c2df1326100c16f85e904021b02172c07704c9080616f820106b6263a100c40305be079c41384270082046c172850d1222041c27a85ed07fa07a40ee82d9104a1f2c17786db0dc61b7c12b851f089a2334492888500ba1214241812900fe0e5426d80f50e6a1bf438880350c0e0c0c0b9824504010d36208891085cb1a2436982ee85bf100c0f4882705be0b94345868f08f611f448886af1252179c2f885fb12de183c306891f124a17ac177835b06ae0d3402e889f119a041c4818477070e19244794969814a) (ReplayFast.packedGroup 6 0xbd41768119131518762fd867a8c37187430d4a4f8dc6231a3bbc7ad0eed29360d2828c852700f401d862685170a4c344828a939f1a844e74a4b8a3614640204a498a2a145c0204a47886e1282522c14b06c1290e139826f1483048404b434f869e02cc147471d8f5a1c723d0c7ad0f4128fe0b68a3d86060982399c04f015e1c8c3d2873293b3095434e89d8947702fc0744a3987260f6a51bc2470cf52836037806907620edc50644c58ade131251ac24706e128ce2b28a3184aa1a42517c2590d2128b631485f294571a7c1e684aa945300e4507c501104d00e601b80391046289c28e86e1141d289e2888826944b05c41324a2380de01a41ce83fa9443096c3484a1f81c61ffa50ec01707b9263e0378069131d1aa6354869094370f640df4a1988e612aa04ec09d1065285e2dd8588942b09f42f6827a8e431c840274a13814a28461db84a4941f1abc41f44c9857613244014a0d87e6205a505c38d0ae9027604e8a098bfa15da503c4110be128160b285769407095c1774a018c56165a4ffc2d101220b524fec1710aed27ee358880e93f317ec2ba49f7810a09924f0c1970b31277e07487fe934f1554413499f82e215e24ccc247037926461d883f28e2702942514711848e19d237ec393090d1bee17b86c08c0725cc41744c980da01a414b82a913210f5e1eb809d0aed13164d3883287af20cc2fe89e0836b1a6c4cf40cf8c7a165a04ec833013a200c067809d10060f5c0b8880702ca20cc0da87ff012226620dac09d100605c4403816510662664389809d100606d414b83d702e2201c0b4816f10661f643da805f00ee1324052809f10160af440984c501a2054441384c3102e000c37d86fd0e2200d430183910ae9131604e8803098a0f5a264c297019a131600b88170986209a0dac3d7098a20ec389849d013a200c0b8880702ca13243ff82bb13be09bc13b825500ee202c052827f036a0332355c0a50e3d1326035806900a2024413980e104aa02fa1ebc09d100605c44038165106600dc40d83d7104e1aac26482730726205c26680968d5720cc04e880302e2201c1eb8165006e1aac4ef89f5812e09d24efc833013a200c067c171019e201a355c0df0d55277627a86c08e271c4c40f499987ae09d24c1c5fb0d811de60ca859a8ee701dc243471f865e09f2389c8330e26206c38f8827106e12f44ee4771872a15d238fc6f1104d171601b84cf812e09da262c4c5106615d42fe85c489930f5c243807704e5131604e880302e2201c0b28833006e131440b84c9099e025c1eb86ab819e09d22e2c6eb106d13161c9881b098a209a067c317019d0f5e12b80cf8d6a203a04ec16500da01a404e882f019e20ec2e286ab03b5033e067883313c20b0e2fe8574819f027441781650fb21ed4036806900be15cc4ef8837019e202c0d281d503a2171c14b82c3057e0b1c40b8813100e1ffc4ae839102d605cc40d8713103e1c7c3af80350e221bf437d800300f212941eb80cc8ebf054404080ca8e3f1f643da805f013e000c37d86fd0e2200d4040830504c51c4e25b8826819f033c41347018e022662382c983009d1bfe154827e819f15cc41781b10dfe171c40b895d0722206c26384b70ffe207c15480a504fe02943ec87b500be058425283d507ae19ec33980cd019e07d410e8109033a00d43af874e8dff0e340b2806f00da01a40ea81db03121bfc1c98817099a12f41fa87ff103e0ec405284a48dff206c14b84c7096e1ffc40f80a504fd027641989df106e17f431581b102ca1f643da806d00d2017c2ba85990b2e19cc33a818902c2105c1ea843703ea074437f8297100e05d416682bf0e8a1d1c3a587ff10161bf43808705013a1bec3868773000600741cb807b01991bfe0d887d90f6a01b4034805f0b32165c33986750312105c1ea843703a20a5c38f87010dfe1c4c3b88003006a0e5c03e876184c6044c242471f84361f6402f871f0ea21d843bc804f033609241dd89f3867202b413e49df93be20ca4f8c08104c527be042848693db0be41b7409d8fb21ed402f809d014225924f5c1890b3127a615789e785f209824f2c1650bf615da4f1c6ad1065278641b89df8dbe269a4eec81713b717f44ae49bb834a0a524d4c7110069269e356883e932307640d2880a92fb0214242495d872615d23e5c6fd12f91ee61db84a08f030214131457b88f226ea2afc47509d90f1e0d281d886470c9419143bf8aca16321bcc4f309d6143408043778a1a26421bac32104e105561e385a881cb274c2af8297133a26943db809b06ea26943db857b133a1ee43e3855f052e026c07287bb055e0a7c3e087bd137e1efc0aa87c30f021f3c0d2829306a2269a0aac55f133a03943dd829f0f7a0abc3e08297134a1edc04d801f01d205541bb828f05261a34347895d073a0efc1f984450715039614b899d134a1edc04d87b5012211dc0728497092a047c216804102f209dc139837904aa1f0415287bc8f73026c4d287b7097611cc25883b1001600141e083dd0f850dd63dc82a705620adc3de87bb0f8209544d7809106ea09c22afc009000e26a44d287b70016001c2af84870f8a15ee26387ca8abf26943db809b0016001c24387c5012215ec3eb89db01ca11dc2af849493b7276c36f87d293b726943db82cb059a1f044ed87b88abf157c3e547818016))) (q (ReplayFast.packedGroup 6 0x44c1b78b83821a042424241138226043c2424b81847e29f433a4b7f930204dc4b04b7d8bd20bc251ec17314792dee0f485f296f30cec13d4b77890209925bac14b028a0bc25b9c24703712dc60438b6f872a25d25b6c44d09e104fe09f815c966312dc5984b6b82e615da309c6130c2201025b4c09104e12d9e1dc896296cb0c9c194804086d30da40654b6382e221d25b0c2ef040e0bd25afca0305e608bc53f4b5d82fa162a5adc2470cf12d660e586b7116d2d5e0e588b692e305ac4b84b5585960c2a2a5c69b0a96197c36d4b53828202ea5a8c27d043e09fa5a7c07904c52d362e6801f07ed2d2e2c1858508652d2632385aa83e70e3424841e180ce01841f0881482c7058c0f981e0968f02140664b2780fe2c9a5a2c23f06d92d0e15687808e4f1c9c2954b41870a17c23a1c171141105de0bb81530e861d2a59fc78308bd2cf629d853700b92cee00680110fe205c40dd4b3980ce019433c49b58c4626d259bcad702e220a259ac38f07b52cce2888b3188e61252597c013001e1292596c45f006a1e2a595c3950c0a2b224e6c56513992ca615882ab11ad25ae25e896a843b087411081bc964f02bc251418f831e1662592c37f09212c8e3588928964305040804b1f8e1e1c5258ec409163717dc2f8823103d52c6635a8940962f0eac25c4b15874a126225cc47309721242589c4750a0e1252583cb0702a52c462f886bb09d52ace17c8ab2961f0bdc1314b09961213aa586c5b50aca18642c54b0b88ba17fc3394b09828a13c2583c7170e812c160d385b29607045c04a4b0186fe13aa4e6c5b913992bfe30786c095fb0e1425a4afb87620f7a0b3c16704c927c6307858e86030c044f84af9900e017257bcabf0b312bd605b86a3051d2bce03884a2934b001c00289a501992b0e3518ac295e30eac2484aef82ce25d2576c3a509212bae22084a095d31a542d94ae7911a18cc4444ae5911618b4446408381060342571c39307b92b862b3858a95bf1c3c0c7801b03752b7646c832f11552b66351847915b212d42a0805c95b713041e484b095b30f3c02e4ad780c201940df4ad5843a08840dc4ad380fe1212560c6a315812b461808acf810e098a566c5670c26163a565c01707c12b260b8857c958f13dc55542ff85620bfa304c609006a1e7a4acc6a312b12b1641687f30e092b0e23984bb158302dc2574abf8326063c4b14abd85f2098a55dc58d0b12084c0c04ab9848e0db255bc0b7051d0bfe17f816d04c1067e0df81bd02c2067a55ac48704ca0e340b283be9567091c155836c95630d0413e482388ee0e941c540f381e625d21ccc82300b9000e1cc80030ee92abe35b891c955b1cc43904aab872a120a554caa9056e0abc42e4aa990c60ac443d4aa7954e0a9c1588876954f217414f885e8f570be43d54aa58d621abc45a4aa383ca17d22a6c54b0a9a0172550c37f09e12a7e15d8017037d186e30d8041075a163a3d2c05b089a17e43d281ea953b1144226838a888f111c2374a9b866a0d0444a4a99828a040254bc575126525262b387af12912a5633e867f0be1265e23b89969527052405e49c38ada16a24d3c18304ed008e0348022929311d42b383a5082212642f887a509e218444a447b3909a029444e47b1892e048c24847af934e141426f85090f4a01023d6c27304e208440c147ab855605c413047a988220e2a3d2c5f1041217e23cdc20503011e5619782a10d9d1db61a389c280db0894036401b80c2006a00cc06100310076030801c8037003400d4019801a006200ec00d003900d63b6803480071db4001476b8eda1daa3b1c76d0ec51d363b6874c8eaf1db43ab404f8f2a013a3bec7950ef91d0e3ca87428e2f1e9438b47078f4a1c1a3c4c7a50f111c0e3d487028e931ea43a447318f521cc2395c7a90e551c3e3d4870e8d731ec435c478d8f621e6a3acc7b10f191d1e3d887468e531ec439447238f5a1c8a3a7c7ad0eb11cb63d6874e8e4b1eb439646b98f5e1ae2391c7ab0d711c6e3d986b8809f1c9402747178e46013a01ac71b00691c5638a80348e0f1c5c01a40038e0e000a381c703000517b600785ec92cb00444b2475f855a1d7a548c62b12e52a3e3508a8e949b1a84526434f858a0d3a4e0c257138128ce3508a328163003c058415380c6054a045c00701150926032824882eb00240ba4177801205da057c00f015d0676008819c833700440cd419f8022067a1ddc01307750ef600983bc8733002c1cc439780160e5a22fc06708bd006e002801a8033001400c401d800a0072044c007011101b60368a9094c30b24530446f80de11ba238c06f08e111b6037846c88d701bc235425180da09420afc06b02bd094e036825282bb01ac0ae4a918406094a547c25914992a361e785b29517007c1fc43f1879212f41f84a89803e03aa4e6c69f13992a1e2f484f0950b1a7c3484a83828a0bba540c1e705d91c7638e804e94ff08240f64a7d8446088413d4a7b879a16ca38cc0350f2a1c6253cc523094129de0f482ec94eb0bdc1764a7380ee098a538c5fd11f129be00f80e094db11ec2554a6b8d5a23e2534c205030d299e34384ac94cb095c1764a6385ee05941304a6182fa0c2a52fc38d0af1297620884ea94b70f042554a598a861b6a52bc4790d21295637a88f294a719d40b2823b03a129461d485889317) (q (ReplayFast.packedGroup 6 0x38c3ff80a3002e2e6c04f8753058a1c0c57c818b0102021438e819f1036090c513849b13520e3422e8aca82cf09644cb409f931e205c2e4882f05ca13242da8837141e026c2dd880313be00dc6018b9b00d201ac03b80e30ffe005c05180710fb2017c390818b0e5d00de50f82e5141e026c2e4882f099216ec40189df031a16d441b898f102e1f64035806900a6014401b87b500aa1ab4419823d058a2be40b38703013e098c3ff86af05ee038c1cc80990a0e2bfa162c753105e202c350809b0fb21ed44b187ff013e005c381818b033e091c40989af068e27ea11ec98f102e172441782e5099216d441b8b9b141e026c2dd880313be063440587d900be0b143978167100e258c3ff80a3002e1c840c5c23d031606f24b1c06b00d20b0407442c581361f64035806900be027c05487ff0e4203a431d82c50d9a0cf4409472f941e026c2e4882f05ca13242dd880313be1f643da87010e5e258a4efc06b00d2277a4b1c98f102e172441782e5099216d441b8b9b031a16ec4018a0f0fb2017c4b180a3002e1c8431d823d0d9a087c0de49639016026c03580690ffe02bc0748135025a0b1451a8812831b172441782e5099216d441b85bb1006283c04d898f102e1f64035806900be1ed405280ad01561ffc07480e300ee06345118b9b0686258a511ca0f013601a403580a50ffe038c03b8a1f944613d4513848510350636153818c86870d0c31d86cc831b014c0288055031a2de440982cb02ce2be2264c4c9141e263c40b882b14522ff404d806b00d20e4c2438a1f00ee201c07187ff014a202c12a86b1082a203c0b28baa89931724264882e85cb172441782e5099315ac4f142e5931e205c2e4882f141e026c26482e5105628a45118bf917fb206c415805300a2015435786b10d5a0e64407883308ea12441c6857506fe17ec27885f705c61b025fcc09b0fb201ac034805f0f6a0e4c2508483090e0ec403b811115e6038c3ff80a5018a202c1f086a1083216bc0c481a510061e040dd42e585ca2c4e30789e285cb263c2e4882f141e026c264805300a201542c4858b071a05945fc8af9143e206c172805300a201545898c00943f01ac034848700ee021450f4bf98b1605942c4838d0136132440b806b00d22d7440183a51036121c1be807701c61ffc0528017101606ec35081890b5d13260358069099116c634285b0941f014c028805509462ef45118a0f07312bde3508690931f28a451184a30b92263c5fc8af693bf0a5c15d89de97f3026c41785c7100628a4511882b00de01ac0348bf90ffe038c5fe838d12f20fca5fec07700a6014402a8487103602444cf8af897f320bc2df88370b8e200c5148a2310561f64037806900be1ed404f897907e60e341ce881b0906121c08885750af218143c04af780de01a45fe4a2380de01ac28f8563104d263e2e4882f00de01a42dc898f07f20fec40d83b1071a01bc03584a10a3e209c2b18a0d89ea120a264c29701d213243ff45c98fb201bc034805f0f6a300c5fc87b9102e288c40d84a309420ec41dc8a0d07f20e342e685c9090e200c41b8af30c661b3409a8af69447288c2e483ab106e28344ea4c03904e014402980550a460e64035851f00de14042b14bf990562fe44134c018d5e0e625ffc09109292fe63538bf897fb0fe45fdc37d07f52d061c48b4097f31bd4409806f00d601a451486f10ac620dc28f863313a2275436683b1076e283419d8817071a0fe42bc81610b2615c43ec806f00d6017c51486f10ac620dc2ea851f0c6627444ea81b10d9a25c41dc833d009e1d540cd4bf7864a25ba532c31714c92fce139826f02422fca5fac25704de0c56189831500812fce10a80408f4f1c243d34bf18d120bbc17a8125040e01025f7c431024a01025f6c25716d12fae08a81028b0f12642c3827497d317045f3c1a30b552f960a480ba97c7002c004857c96db11d45b6855e97c30a6413d43f7870e0fda5efc12101292f76122870497b709544cb44e38d121a342714bd9899602525ebc20d04a52f5608c810097a718a42d94bd1840a07aa5e7c29f04c12f362b586a10b652f2e2b586990b6525d634f85b292e314a419f86cc836f0e544b8416f894a10fc251410d8aee05bc0b48bcb0cf606dc06880cd021a027c4ba4bcb9796043406580d1013e06dc38186750f0e2f125e5c0350e2a1e2c381845f013e10dc252478182de05a44ba44d985661e02089c2b3010a2f2424383950f02099408981730e0e1c543c7870309f6027c26c8074979305ac1324bc7814a032a5bdc56b0cb22dea253c51f094d2f1621d845e817b050405e4bc3860605cc1344bc1814614942514241848205bc0dc4bbf81720a525dec52309452eee0d28a4d176e07425dcc4eb08aa17c25dbc22904a526fe16280b7137d2ed61ab86da9767062414a4bb18ea2066a5d6c21f17592ebe0b08260975b086c1b649f18ace27c25d5c31704e92ea62108482974f0d641764ba5860609845d1c1f506d92e8603f8074973f07a417a4b9d846e0d8a577c1ed05e527ce14c89f282db05b45774acf860a2b3a5cdc527076612824f6c299065e27b25ccc39108320f6a5cbc507172b11d424c4b93860e1d96383876497231dec1de4b8f8772165a5c6c0ad09452e2e27a8484971318e429386cc82170dc4085836c970f105c20c8482970b) (ReplayFast.packedGroup 6 0x10428180fb09d925de2e389769323198436d498f8d5a22424c1c6af1121258e2dc85aa92af03f4179483f855221da41dc6ad111520de0ca819702e911164d48b810e390d06358887885070d041414423888a108c236483383420a32417c01f01cd0d360a3834c905708d402e4665817212ba2a6c0370a9901462398050853b0a744b445b1806e045c02045ad8b6216b2331c66300b619923c0c0090f0106de00481b6904f004c5b3482380222afa40fc7cf1589206e1558a3e8f4b11543d248178ca22fa2409c69f15b5203e32a8bca901712dc59948078ad2208a0aac15500bb00dc02e48038d3a1a423ffc38d090d1f6623d89c48f6b0a6413047a785ee2f3a3cbc69b08e61a423b2c69d04b20d5c146472f84aa1a8c05b82c105211b2e0c0858e8c07024416682728b930cec5f045c583f607dc0dc452d93221292291c3170d810c263b2830889cf139c1f941b588f206d2264c1610aed13163d38644888717f4339436b86fa16ca140c41f172505de23c86a30d21044e30389a8806f00dc413410d8c7619e2051c33b054625a204fc6a3145d0276152828080df08fc5ee406b8112054c0988af280d31c243cb852c80bf110c5754017802e0ad44e34055806a1e5a028c68f13e900e621c84430ce500de037806b00721bb437886e1107600dc41f851f0ac6014440f84bf096e1ffc40d805f10562c4c02a86c080bf1bc4376883b0dc220fc035803900de00dc28f856300a2207c25f87ff097a205c25b881b00a605dc02ac2f709b2201c18b89fa80a717ec4ae405180d600e403786ed10761b8437880370a3e158c41f883700a6014402a8523073201a4415809d00be206c23a8a5c80bf1bb441d86e10de200dc028805300aa20fc41b85270a521bd4409805f02ee0bdc358880f062e2be415780a301821b2404f40a38dda20ec02a805300a21b8441f805f02ee1ac4407831715f20bdc26c87fe80bf028c376883b00d600e403786e10de200dc28f8563106e20fc028805300aa148c1cc8069105617ec35e84c5099a1ffc23f809d0fb2017c3da857702ca0dac2e281130909028e376883b0dc21bc401b883f00a2014c02a8523073201a441585fb0aee1bb441d86f5102601ac01c806f0dc21bc401b851f0ac620dc41f805100a60154291839900d220ac2fd86bd098a13343ff82b907a602743ec805f0f6a05941b58487090a0e5408688030146202c15f811382262be21b5c077010a0daa262c95d102d0dae40382750d1e2972172c5bb12ad090e1238372831716cc2d481c50bb505de01c86c080d300e401b851f107e01a440d847509d610444f140a3867625a2034c0370dea20fc41b89e30072204c41f8aff05ee01a440582a506760db41b78245048e04c415282f70ae2014c02880550d62203c18b8b7915f22ebc26c8261159e05da034c813107e27ec01c8aff05ee17742b8806b00de147c2b187d900be014c0288055062e2be415784d90ffe12fc266881f102e14a42938069013e0cb419e89610e3a1e3439e80a306e6091c40182c7151e180a051c36b02a619d401780310c15027e3ec805f06da0dbc5c2823f160d01a629385290fb2017c365863b06de2e1458340378dea204c41f803900a6014402a80a3105601a419e833b066a0cfc405880f0d5a20cc57f82f7062e2be4157818b013e206c06087d900be014c02880550d5e098c1cc8037097e133440f8817164e2e6c556403780de01ac01b8562813f01bc035805300a20154263809e83171ab4419805300a201543ff84d910361abc131839900ee11d424a8b31103e059c41784c30f72205a01cc501007101a641f80a3105601a4029805100aa1ab436688330d5e18a43078a07073100de2978037103d028e37a8813106e014c02880550146155c0c5880b054a0cec1a186cd0d5e18cc31c827d16f20e64417809b04861ffc052881f097a12dc23c869f102e206c25a839312ba0ec433783da84871f6402f87b5097e1334263881f102e206c05680ab082a25840b08700831720dc05185570ae21bd440987d900be09e40c5881f04860cf419f82e501821334263881710362e6c25183930e42121c3988af3015d0b96172881e87af0edc4ea41678d42059a172c6ad1066128c04d8813066a203c1968a2900a6014402a86af0d8e0e64172868714b90b96409825914521a9c14a828f0312166441781a510060b5c38882c5862e260a121c6a7106e01a436686290c661284251882f07621a842d485b30312069440185db056e091c2668371037a031c3ff418b81461bd44098a29097e12f425b87ff102e206c15c818b0d9a067c4ae418b8d4601a4029805100aa0cd440782590d5e295c1cc40a3945201bc035805300a2015404fc563006e207c2978c0080d301a42b6882e80d301a42b480a3105501a6034809f104e14e4262409f80d21a2c342809e80d315a4415818b10361f6402f87b5103e261c0348817082a25741c983b70f7207f424184870b2e166c2528b99022208845bf4069871215a4415838300de01a405183f2847b07e41b6419f8bf619c436082f706d9062e1c1818a831b0a540e2828e831715a4514882b0d161244051c56f07ad027e1c484aa810306bc0ea403785ca283c04d85c9105e13242dd880313be06342da8837131e205c3ec806b00d2017c02980510f6a015401b807700e2)))) (q (q (ReplayFast.packedGroup 6 0x11c612c86970d210fa612b8184850b277c3d2842d09ea0e3423e837f06fa194c63783e90b0a0e7c1d283770a020c64114805d050a11c46148c730dad0a164ef847d0ca631bc1f485850f4a0ddc18c822900ba143428083a5073e0e0c1bf84f5071a172c2da86f30dbe19fc011836302ba150463684d101320a144d28c7e845308bc11482168cff11f427982e905ba19fa577c35304b22bba1f4c7a50a0e0fa2329c38306fe11f42fb8c4b12be0ba4279814b18a90fa63d283e90ca60df41bf847d13be13d41c68c6f0a02322c37c848314a9323628086f899170d6402e85470dad322624188f511f6321e16188f8990b1a7c2554c7386b231ca173c4f305ce1a42329c7a50a0e194a641c25915ed194e1c1837f13be1e941bb86531903079c2fb465393be1e941f4837d06fe13d41c68653185131fe24188fe8ca70d641ad805d0a8e194c22b4c6f829631ba63ec93510de1b3c45249a58d5a2692629c25718a530a62418c2898f7052c02e411b88fa046a63cc2a70d9d31de34e8a308237104408d4c758a060102092c123024a09d2638c2bf04e53116622888c857b095415e4c5d858209ca36bc6d708ad277e3d28c5d18e2052c26f89df18aa257a639c54700b931c63d2837f08fa046e08d84f298df050c1bf84f298bb1e941bf847d02363174279411b8236050c0804c53862a09d23d2cc530f49315622a805c989311d458047a58f4a3152551c26311211e961bf8c4913be017423e84eb07061e924efc2371546277a636c25908fa0e8c3488287159531ae4a088ed128a24ec548890e934b239c43789351212269442a4ae595ca224250ec6b1116526961db8a1c8f6f26943db4c6991661c4c4234c67919223144688a9111a90a16071828501d5319659188c298c71ab4469427384aa09ca630c8b90d6224ca62fc2cd04e1315662f8c5386fe11f46294c3b8d5a239c61d8934987307844948c550d9a1ab461c88f911a615d40b98acf0c1125564aa88a90532235a4aac94b12a917be2a385ee98bf0dfc23e84eb18bb1b6458c4b2182322c8258ccb1918b71ac435688bc96332c64461442b8d3e300a1f4c3e908560eba62cc247119d315e48688a90e26216262ac57918721b32629c6c105ba13c2628c93312820b0c4a24c4f8d5a24f2626c8c1116213644234c4b846e08bc2f94c498296050c2774c47822e0402622c8891102222c548887c988711e435184aa9883230435a893e987f18ac3244c3d91f622344f78856863b0c8c36042bd863a0af41374c3b8f72242261cc92d0c7a24aa61bc6ad127d267e4488875133e24ca61ac6ad126930ce49b83b711d130c6356892c90e321c449789fd111930be49f86ad128d30b636083110df130ae1378275059a025a614ca6b11fd309e446888b0586221a612c31b0081308e34f84b092cb259413d4957862a255a05fc141017d297623e8a5c9757095c5d54aa188ea2a82326ca730931192e325864d00b9308632a86da983f11dc25d8bfe981b05e413b47698ed20d12079c5b30b5a15942ed40f181e203ca55cc2b715712fbe1e48bee967b159459e454d8daa15340d38c0d0d1a29ea606c1a7181930760d0829498370d741afc35f00b9306624b87b10129305e0d0828a81ab126406a84909827155c6094c158b8e0f0c4b64c138aaa1242608c35f181f02cc1454bdd81722f72606cbbf17ba15b453d4bbf86be2efa605c3cf18130d4c1aa805c85cb15941724c07868e0bba602c14b08aa08dc02e408382a2020a601c56d0b65300632c865700b91d263a487148b4f02e402b85a717952ff62088b1a97f3095415f8a4c97ef095415f868297eb07640eb820b04a52fce02083ad092111ae01e811d08d6158a5f8c55709292fbe2e385ac97d3131c287849497bb197c330805c979715345d1c47b09692e661e284b2935f14d44d74b3583d617d2533cb8716691a0e0d286a1052112ce53384b28cff1a0c33f8216863b0c7c18e8040950313b427580fd0812010244ac31915010aa61548849054a2112154c2b9055222525c9c8550572234a5bfc6b50d6622d25b3c6a106ba26425b2c9b50d812d76179814302050c3e347809304e90c36187830d00812cf62dc815496671b04593c31b16270c640204af984de27fc13a423d83fe08f20fdc1fb1745263e4c7888a806f00dc5fb4aeb806e2fba56dc03717e12b6601b8bf2959700dc5fa4ac5806e2d9255fc037167926d601b89b48c2700dc3094ab7806e2b6230dc0370c35292601b8a48931700dc4c54621806e1882191c03706450dde01b837683bf00dc0ef4021806e0082020c037008125be01b896e932b00dc4ca4aad82e615dc0ff8260940f18342fa4509806e14242828040935b11cc12c869b135a14e425b80b90db612ac229805d140e08c417a811902052a0e1638ab694970ab45a74a3f842609d24c4c037131128d601b8a4a945f00dc0be8b5d0b1a10bc5f94a29928a0cec46a4315806e0c524d3c08d0596269a513c7290e7d288e01b896f0be50d3601b86a1052216bc1a685aa943f11e427981b509d6283e08d8b20940f0d6417682310db527ee0a58a828a2716bc4e182350351143e01b850f0a2601024fac33b0d99277e4ef85f493c70cbc1528a1493bf08bc0f549c7806e0eac57885890b1a1ec42188213008127162c883fb003e06024d7c0370812) (q (ReplayFast.packedGroup 6 0x1ac44304c7d8de22d5e3588b5698af026c06547a98ade1ea261dc4210ae9301e37b881096bf079c0204b4b802600442cd4a8186ee2a0258ec40908652c6e23a84c3187527e61c689f9027d2a761028182908310bc09f4453972a132c58141ad856e0ae442040cf88a6033c37a8928819f114c4a3858111b206b42b3860f019e163c4618165137227a444841ad88a62a742e681ad18d62c6423c8453019e26d428680fd09da14bc4944a9d88a623640d6894510ea091c49d89410c5619d42fd8a9c93732c6c58e44538b0226e43078567035a114a58ec17f06ee2bfa58dc2110c1e159c58e8ac4937326e458c498d8d62263256cc25716bd26e606789b50a1a03f40d6860f15b2173461a83e90d5a239c0e58973121211e44dc4ad9819e26d407e81ad0c1e17ec1f48ad90eda1ab4631893d0e2221ba56cc3e90d5a21bc4528649126906b62c08619019e06b456c85670b1e05fc1bb8b1b15fe10245624ad98c322a760678b18835b18640678581163218642b381ad0b1d12b623c852f097a12b2308c5690b1d160e2c1861115b11a0623a8093194916062c0813e8cfb2a04277868f0bd20bca331c259180d172e650894689cb017422bc40b0bdd033e09f80cf0ace163c2728453035b159c2e5867d0f3617ca067c569027e163c06781ad02f60ddc61686c10636115c02044dd8d5a242222bc47d18ae10142ac8b4a835b04fc06785d90b1e1394331818104221b0428086f908fa259c0d6834986960d2402e40cf8ad2033c3788928819f30dc2e5813f0b1e13943798aa90f36060410886c1019e2dd426e84e1153a01745828353065a115a272c52302fe0dda067c13f0b1e1bc437985cb0302084436086810cfa06041088aa90f36033c0d6832d18fa1394179825908ad31f61968aa915360d4c22bc6ad18f906b60c0821104161e6c1768b0504b203fc0d640cf8816115c1d88921019e248a229c47d08220e2c2f8845319313296284849898eb0f041c54c6788fa315e27684eb01fa10140204c4b88ea142424c8bd9092106b60d6823900b92c163cd8b05030129de6258a76987b13fc63a4c3b89fa124261cc491093202442694c2f96c21422589c40b00b9280e50182f3045e07b2582c21105e12a6e23e805d01fe13ca4d2cc311265267e54d8adc931b22f435688c285c30dfc640413f827e140417084f5071a2632354c0ff00b9194e0f3897a8bd7314c12b820519590c3618682f08b831ab461e4545863217aa170c507027f11f41bf8383027e1b042788b090d520b845ea42858a82151402e424b8a6214d402e422984ae1a420e7cc6711a504fe1bf847d09d60dfc23e813f09e22c245ea86c0830b1a84582413f86fe11f427880fd0a46175c04c8cb507060934584851f06fa08a41c681cf0a8e150c299805d0dbe092c34c86610dc6194c2d9813f0bb606141168227034e0fac1f6839b134a32bc020424b8dbe174c2ea839b00820c6412586d518ad073e1428c2d04520e0c1bf824d194a11f427880fd196a0e6c14286c105c60b8417b838d0bae148c04c8b090a6214bc02e851f0ba6176c0d185230d22320c2ab855b0b3e08e40e789a4850b0dfc23e84f101fa32d42918383049a0e3414285c10d820bdc4cf847d19061ab465345d78d820e8458942858cda0dfc23e84f101fa32d42918383049a2c24114838d194a104c1cd83a10bae1b0417b82e1062230ec3788551185e0a143518a83196e32aa142c51f12520a14356888b0fa2234c452833b187130ee28f85410a6230ec4944cb78d5a248a652c37f08fa13c407e8ca4996b0e8c6524cb38bb632c634c8652995f0bdc10b4cad862a0bb2650c8a90676235a62bc1e31942085a4a9c953054a0a9c431424d88fa2c24126884500b930f649a894111ce24241f48972934b02fc61380e318ae30f44d284d910aa0b0c4284cab912223fc26c885a9953229419d88d2994b32940204ca7927e24b4445886f114a05c45e74ca586321b02651c74310bd32860e18238945328a44534c9f91a20cec4514c9d92121ab44874c9b8c561c4264cc5f1108a19aa64bc6330c910a360d3828c992b230c49d887511b21e544554c938d1e32462788b090201323e23c852f09d5322e35888b6987f25144a0893b10ea30fc4554add95ba230a4d5c4791355321e19d88ac98ff050425a4bb98d6222c2126c40f177107960f2824d042d31be44882af11b131b612a82bf04dd2c86297847909da2c842594c69916e316635a892298ab2bcc0444c21916e2334610889e848721ac4928243119907e633c81f90ce51de61db877898531b443484c21865e0b6a3a4c74902e9044624381110905307662c886c93bf277c358890f143322ac389885a93bf31a444947ad85aa1eb24d2cc8711e924de35688a4908b17c411885f68f4b0a7c15988448ddf1ac445c46d78d6222fa34bc6b111751a4e02b866a8cff1a6461046538cc2068c2d9463d82f209ba2e8c52f14311616456833b1125134627584f108e3051462343af8d622302173c6a318390a164a5895510ed08a63d289df050a11f41bf838318de0ebc2c2847105ce0ddc11486ef06c50fa61f486330c5a24d21f4c9370c7a24f2114c31904510ebe3d2850713be11f4637838306fe0a143d2842d075e174423e82e706ee11c4377831906c608a41f486a885cf11f4639869305cd) (ReplayFast.packedGroup 6 0xae0678c7d0baa174c1e980d9057a17ec167883b189e0fa40d8830b005e009401580310aee19d43398b4b13aa27440b5821b086e117c3c1878b0e5a1ddc38e876303360eec12482a506722852167c0cf18fa174c1e980d9057a17ec4b78107063a0c2c1928c7d019e174c06c80eb057a17ec4b78107063a0b3c4fc857507d611d45ca84b9160604842af8b6d09e215442f48b750dad0fae2fd88570aee05cc15987f70fa620d44b7810711f61b5c1ca81b705b21c645a787670df20d94183432598fa033c2e980d9057a17ec4b78107063a0f4c192830b8c6626842bb8575167219cc4ea8173082e0c2a192c4d7106a1f4c3fb89f90aee15d458d817311f60c8e1ca81b7006a3344569431d911a2b9c44287bb100a0f4c18e887f09862c6c1f684ce863b15dc2ba86750ce627541ca81f5061710dc59642cf89ea141c1bb8617059d0af607580d9019e31f42e9813f02ee0c2c15e8c2d16310af658d883b0d820bdc15e84d914d50c2e0bb80eb01b213d428382cf90760af44be8a6a857b1ab442a424f90a613d4283897d11ed05de09f80cf18fa174c0bb824f007a10246478b1d08c232643458c2d1921093e0678c7d0ba60364075813f02ee0c741278c8f0df1093e37c8b1b0d820bdc59383410d6231320bbc0eb01b231f427a850706ee323452a86530d6221e44be884681d703ac0bb86f5124105de1278177019e31f42ea85d301d61bd4167801f13a2062418585fd1245093e0bb80cf18fa17542e980eb059e007c06c82bd07de0fac4e88189061617ec12783230a162c72127c9d10312093c360430b8c66294c2bb424f859e0ddc30b824f03a229a44bd42bd819e31f42e980eb057a0c441918325006e142c204813f0866118464c868b19210af60bb80cf18fa17542e9801f057a17ec26742bd8d8205dc0678c7d0baa174c07586f5059e007c06c850b06ee185c12789d106160624211846d03a2112453485f482ef31f407586f5124903ae63e86f901d630d40678c7d0ba613340bb85d501d6313c00f84e70bfa0c2c3588465164e22f20bbcc7d0df203ac0bb8c350bf631f407584e7189d03ae0678c7d0ba603ac15e86f90d7a140409f8c8f041b2c9c1d741778a021b02075cc7d0df2255c15e80eb0bf626542ac40eb819e31f42e984cd12ae0af40bb85d5003e036409f8c8f164e1a5c106832b02b6048407580e3058e026c4c6c6b1115a21e42008892841b18cc106821113422ce44e889d503120ec40e88b21058e1ac445688791166224c5c7833b0bda333a4abc2bd02ee033c63e85d313f21be435e8c8f164e1b5a15ecc7d057a1be2200c33b199d0af60bb80d9019e31f42e985d5057a09dc36085fb0802156634b84e7819e31f42e984cd0baa007c267c6330ce6116418544018bf6056c01d8107007a133400f80fd0cfa049c28f852f0a6214d403b808f0ab20b2414b82c70616228c468888911ee327c483834304ca05cc5c4848513e615d420e881e861718cc4fc84e6859328ec02e825906a62d7a15ec88d04ee1b042fd85770aea05cc36b815b020e1f4c41a84d701fa049c03b808f11f60e54669848484ef25bc36041e591a20abc44441778a0210020acc6f919aa335a06cc0cf18fa174c2ea817706420b240ac80d903ca1b044f2830b1631036619086f50592007c15e86c1052627945aa8c6d04de09dc649842306fe10a41c2862707e6093c65e80d9035e08cc1bd42bd8642142c1bb8179049e32f415e81af045a1aec10b415982ee0c840678c7d0baa0b242e9815903ca1b042fd857702ca09bc347832104ee0c84360861512de185c267884188221342267c0fd150e255a0f2c2c90642141c1bb850d02f2133a0acc2c90642007c0f286c1095a25bc12a808d02b2049c0758a6f098202fa0f2c3210a160ddc35d8179049e32f40f282bd035d05de63e86f9019e31f42e9817713f22c6a0bbc501019e31f42ea817710820c5c58c48418d8217ec149857702ca263412b8c2a82ef033c0bb8c7d0baa174c420850119ae00f465285fb04962814194c32918da277c28f8a5c8497140401e8ca5065200ec12b80fd184a255c33e822f049521061668cd519ae33645628841158a119428084050d7a10ca66cc5010d8217ec502826f04ae263266bc50112de04fc665cccb0d81335626682cd011a056c5444ccb8a022b1435e8c8f88ca2c72256c4ad0d81310e18b8523095b317c046896e82ef033c63e85d30baa05dc37c440198fa1be20bbc479097a14bc665850109da323c1bf8cd50802331c0bb8b53095a1ab41d889d5126905de0bb8389188510066278409158a32942fd86170aee16c42004cd588f212f42978ccb0a0213b464782cd198e2c6418b852301fa09bc21481790081334e01a8cd18f2213ea667c29f04f93336157884299971a2452d4cc98d62211a663c47918e92ffe2658bfe98fb1bc463e8928998b14044944cc3845e0bba660c10109dd32fe0f182ec997b0b240bc81d099770abc3264cb988ea1242386c70d195932de2838a5c8883019c030881d076e0f7a21dc441087628e265ac31302f2095c1374caf975e066a5fec56f17f932b600c83e092af095c4ab8040971f19045c74c758ade104463a401b803606fa655c06300ca0dc2653c4370b2d119e2338432984b2d7c44a8c24994b2b143604b5f85de0bb407e8b5e9943))) (q (q (ReplayFast.packedGroup 6 0x22b2612c5971241305e0c486ad07d2166449a483384b20d4c4194c1185320a8442e48a790ee229465188a697fb1b042198b2693bf277c4464beb853209f25e5c6ad19512efe1f4893713ea318a5dac405164d08ae11581d896fb091c43a4b759036182a5b6c337047e0dc25b5c6a716bf072c52946b98d7225825aac33b053225925a1cb4100b92a6e2088a9a968319740f4856f165b10442fc42e985d217d2590c0d904c12c760be822783b6075c11381ae951725bc1264a03858e305a4d3c63313ea224a4b3c4cd08d22a2a3c8c60716d51afe3c886be863f0c7c4b3483b8cda20ea4b2c27d015a02ac4b2444597c611122e0c6c30b81038e28380e288d7095c5014123824611aa4b3c03b134d17ae23e89668b4f00fc2f545a58b4a169a50fc543143d26b61ab89ac956f069c55b483b8b2620ea146c6a10519174625b85d095fb052c6394aeb8d362f2a4b5c69f12d5258e2b2896295c31a6c5df4a838d462a0a4c8c699132125de34f8976933f0b644cf4aad8a0e32e24aac25d12a90b9635082e4827704ec5f54215842a2baa551c06300ca0dca543c60f15c1294e529892694e718dc5d6859894df18d44b04643867a190c366463f8c7e29660cc859894ab1ab446c4a538dda294a4f2c5670c1e16244f2858a94a7322c36e8c64942b0dfc2fb4a0f8852189a3cac89f0f2a21aa502c17d18d927e617c8b4293cb0dfc4abc84517a217da355c2a30d55025e08b80968133026436e895690cf241444088670e8624224efc8870bfa222a4dec85d0e2221ea4d0c6b1115d255e04c86ed164622da429c5fd0e212106608805c8d270164349483b87d218ac4a047d5872623b2236c03d007e102427f846d198115ee0b2827380ee09ca224c26f02ca105209fc479095e12ac1c284eb141e13ca04cc099188202642bd893914ba0ddc30b813f0c5211222bdc0990af631023ddc6b511811ea624280d9810e03622bdc47d0ade15ea3c8c3770d7605fc2c747638d6a234a38dcc5909cd1afe5ca82c9136a26f43604681936a1b042c78211065517a6452890912d221522eac17d18e1026601586e10131157e283830a8ab30c9c2ac450d91aa28244674099813231a2229c6b511490c9614986c0849f1a741ae86da81330c9404c85d50ace183c2c0858f13721e6c4bd409981321604307846117f9026601586e100561b8c23e809914b9038e2298cb8813317a41bb86170132157c45b802b0cba06bc0bc83250ba6038c14b82a9003e0744036897a81c70c942e9802b0cba04fc63a81af02f218a4067897b07620f9c036859703a2241c45182cd10a61aac46840998bd2141c01583770c2e04fc286865d0cb618a419285d301321a0402e83770c2e04fc20880cf09e60ec41f283e7028204ec2cb80e3049d1a0622488888cfb329420485f08cc7107461d45e994ba1aec09f8b41019d15ee2088b108abf0ddc35f855982f231b208dca5d0d3a046c36d44e7917622fc45788b3152222f2267c73f02a511b661e89af09d511860bd8acc8893165c1d880ce888331241854423826e01a21f7c55f172a050c623430b8616157a1f6c69b14b10fae416844110290ebe2708c2e86931a745da43298bda284218ec14702860c7427943258dbe00aa191c4810af10c7634d8afc8617311c5ca424d8ade104412642cf82362972164c03b0d010af623a88410931092e2b787ae819f11f43d4402b8056033c494421b8c6e166410d8674849309940acc573090d036603f81b6819f1bd4067802b126624ec63e89450ff620f42e983d30baa06c446c80d9128217f43158159049622442bb82c30b3219cc0b584170491092e4a089451266092c58d838d0585092e58c8293126625144a085fd062e095c2bb8165185505664a0862b0bfa23643fd883d07a604fc58d88ff02b222442bb82c30b3219cc0b58395049319d4500823f086e117c3c1872d0eee1c740cd89f30775056628085231631036601588d9019e24cc63e89470ff61f5c41e85d309ae177406c85fb12de041c0ac889118de15dc0b989f90aea2c6c47f820d072a01fc01a826305f21c6a0acc0cf18fa174c015894701b225bc2fd8501126617540ac824b0aee059419489f9198d03664a288d90a0204fc6478ca5112231bc58d88ff12661fec3eb883d09ae036446182f913d22b445568aa300fe08340db8605006a1e4427d848282ef04b40a9403789a22e52015c02b019e31f42ea85d31262247c01b8c3081d711941f94037806e221c07581770dea233a0bbc85105661404495892f0c661ac445c80d90bf625bc30b89950cea03f433e851f0ab61b34093836714e503ae497892b0a0218cc00f84cd0dea233c35888b901b218544b78617132a03f40ad867d0a3e14bc298853513ea0b2416388a081b3140409f8c8f166500de66b824b0ddd00ae0158c37005631f4075885901b205dc4b786170a1a1be401b83af01fa19f4331851f11520924389890c849311e42bd84f106922df2106c577036e15d206cc02b18fa036444780eb019e174c106824912de041c2fd885910721f5426b88fd057a1bd446b42bd8aea0e54156808512fa2f0c669420d8a0200ac63e80cf0ba604fc647820d0d8100ae0158c3501b200ac63e80cf0ba60af4490896f020e22243e787f3105a17ec26b803111ee09261ce8b1a806315dc2ba81730645) (ReplayFast.packedGroup 6 0x15a42f540e3817a008c23a850709da2c0407140d586b603fc5b040bd8dba035449f87bb017a11d40e3898906b2008c05e83ab08ea03ec284850509c205740f1830d0346047460c40fb81aa02f423a802315e2132c1d58b95160613c41fe86dd13120d64168822d03ba250c49f80fb17be04541c284e3127218ac36085fb0bc1035628380d48347137c2848023075615a461783e5100d05761ab815c823b008c1d584750996125c26f85490a861b742b489c7100e17341f389ff0239035605e81a301a9071e12b85691851068e01183ab0ad21afa06ac475017a008c1d585430a921b7437186d90daa1b440e581a30ad21a440e681ef01aa26240e3862b13d5035644588bd01aa234a0f7c88d11aa035445f41cd9112234406a88ba838f11d41d58af109961a343408a930076096c0f7828b04720b5c0e681c70b19068e2dc856512c6068c59e42e38dba249a168c47509222e542658b0318c902f628380bc823f15b408f422b994a2b1451f40bd817a31a208fc3c3071502f605e898881f711d42488bd9172902f605e80230a461b04593831906360e9c62540bd86b2150c01183d308ea11fc2fd829301f609745ff825714ca270405e81e3045a1b4402082950d22104c2b68923123e24842ba8577072e1dd43a6889f124a18ac4bf867503ea20da07dc35900460e7462580e30a8903860bf8acc806f0ca42cd4023804632dc01b40238046147c2a1853311c224843dc8902806f1b8401b40bf9256238c4b98904806f141c36f80bf08ea00dc275838509da038434d84b502821392070c6e30dba11d401b84eb004603ec0704101936a010436082110b1503861bf80e081f700dc05f847516cd037617181df0d8102fe37186df00b611bc23a803709d60dfc02b84ed00461b745cb8aad061601dc08b83591882299404a84bb01be03745da835900ae016c2e98921017e18a4415822b0b2e1d9408f810110ce21b407d85fd186502fe36d83490d1229d405f40378dbe00da0e7c3830d21045607e8121114d03ee49a890911ce1de443740378046150c2a383d1006e03ec26f880681f7150c29980fb00461c6a07dc0370a66111c2a186dd074a11d45fe40378a0e00dc2a480fb15422f541928a9881f700dc299854300461b7423a86e301c330e407084e7188a073c06ac2f9197500de28386d1006d02fe070894d04c6311201bc0370706008c01b86dd15fa14cc2a18475172a124403b84d301be037424884d301aa1a3414786e301c230e42e9894d188a098c13282f702ca1b042fd822710d500de57e86d5006e2a8407e838d004611d434885d705d626241d085fb0c4e083c11c8189017d0386475890d127e250c5488938817f15d4495892f12fe24b201bc0230a86151c1e885330dba11d45cb8aad09a6023c4c4838b09d210142a280408047141c34c80230a8611d4276803709d60dfc1858141079a26aa01bc023006e150c23a80bf0cbe15b42838699189902fe2a18c75130a01742838456806f141c01185430d3211d427584ed06fe00dc05f85a118fe110205fc54301c100de23a85430d51008e01b802309fa14cc52e4023804600dc60e8a3b006e195460e8948804700dc60e8a3b006e19542b58c1d0d321b742a489890f5e02fc3738817004610442b58a94817f151c2a480370ad619543d78989183a1b7464386991966312201bc6e1017e159401b8c1d0dba11d428386e309d60dfc07d40bf8dc2141c60e8037017e1b7423a84eb06fe30e423a84eb06fe1a6436e86df0dc62e5c2af8077108218a42b683850d22096c4b681010bf6277c36082f7022a24fc4a185fd12610456554826282031d0c43840fb88ea13b461c830b01f61a0205fc5070dc202fa070c69907de1b6a05fc6dd08ea00dc275837f1872307434c8aad172e0fbc26980df0db616741d78a20806f1b7c01b4023804611d42b6844b138616ac26884f106fa069c2498101017e30e416884d3022a038201bc5070ada19842a48547183a1a6423a8c4908960df401b46618a0e151c2a4805d0ada198434c8533183a1b7423a8691190e32c40c285db074a30e412d4c8788ea0df41c280368d5331d427684570d5130766438c1c97fb2e5424884d3011e2ed64da86c1176a2ff2643c5330395307663a84750a0e2d9e27684eb01fe2c4a435c91f110a27f44354a3b859e19fa4dec56d0d21229e558898890831b6c0a184f3070a270a08ec11d14751d0e4918675137a30743a1886a875f2d9c32f85a31081057612c83ae823f229c450411d82ba047408f849484570174415822a98fb0dfc1c185f898cb2f7c1784be78cb22f9a225c44b18c90de623e841106f12aee32c85f88347068c55d4c7586b22642639c45108aa16a2485c90f112222ac14e885a90cf219c4854c5998b223ea334c2370cd131961c28c4898c7196402e4c598c5a23e2626c4eb09da0e1407f8c498b5e20ac2d4444b889e112c2d44c4787522c9a5fac1af17e921b648288e3125622843bc886c830f084c0c34adb8d0e2b6c2764c4183c6319a61dc2571561184e2b381e70c2617da61bcc2f0b1210a40204b6b8dda2daa617c58d042616223fac7d10fea20c43824c2d8f9a1fc441487048f2b22dc3ca88cc9563330c17949f9817201724d3c27d1562321a427c8b711e6233442789f911091a5e61586970dae1ac44d34c2b8d62)) (q (ReplayFast.packedGroup 6 0x95c17946018cae2a322fac353173d17be4b6868283671e4430381b28bdb2bbc177414385e60bb40a183628bd71abc46c45e19402245a09ec13d024d125e2b683cd190a14dc6118497190916ae2878bf28b4b31cc624459d97c61f321a5c34b05d916362d481c30b65161e4898917141224622c2c49b093211cc2694581870a2aea2bdc4070be1157e328864f00b90ef62b58b488097128c25080af00960ef22a8c2c115e90fe6266801f07f1153e0488549898e137a2a3c2bf196a28d429145458d621adc46c802311950efe166801f0b9a05f458e839f077d150e1c285f88a67003c008827f0fc1147633883728a1710bc248450980b60d8a257c47b095d141636686af0c66246227ec213030513ce1ff891d09d31acc4a044e78922125421785b089cb095c18b8b5d14c90e1e1c385ae850329c447a41ff84c215dc2bc8265021e07fc14044e38b7615942d74253841e094a270c31714090fe623485cf07f100de36983b7006d137e288849489ab00ec0f38a2289a30cec13e86cd0136147c2cb83b1096512ee25e83c909650746534806d03a112a612a8a2e892f1a7c254814918910b961e682e489271a2434380930b0d10b62168275024a123c28e446f9042008c41e423985fa08e222bcb571251114e17982ed02862e72225cadd133e1612223c7b31201110644e833b1195108e23984b117ca12aa1ffc6ad0d5e245a1fecaa5155e230a1f6c63d0081044e3028112878305fc0204269834a25da0fac16504d106ce2bb8675099207d40d98748871314dc5cc435f874e126a1adc6af12890cbe2bd8486863b121c47f430d8a9e008c2a8402b804600aa174c5650b72162212dc25704e22b2c04982130081093e2b28a84849704bc096827c83c727f443741d38046074c62d80230d6a230a0e9cc5b128106d647f87d5126506be627894483230a8c42c415d82fe162a09fc65d049d046e43182bb1091035601c8a470ce500c65678030819f091c0c88b0706e1008e37086dd004502662d28ae08047249c01181e302ba0d6c08d402385d2078c067824b059e0354067830d07da18a402e8023017206d41d88c2480470ba40f180cf0496008c2088a1e8047033c1e0830d05d2008c06781e30dc61a6c06a824b013204fc1c48a5d09aa0ddc35d81af12f6295c5e8820304b6074c3ca892083a70b340e9430d83c6033c174824b14750ba60f180cf01aa0174174847906390ba606a80cf07da1b7c33382e917ba0f340da42e981aa033c1f6869b0dbe199c37181cb00ba0f344d5809b016a0aa445b84530e3e1d8a125c4791502185c32940cf85d2033c52942059642120a0d1c63714b1033e0ae82e9019e078c08dc65b081e0b3c18640cf85d205740f182cf0236078c0ae82e9004628ec48388ef08220c3431480ce823705740f182e901aa081408d824b0132279208dc15d03c60814174811b0c52068c1d5832f019f165c1d880ce865f078c06a824b117624ac37188d1105a11f452e856f09ea120c63b88890f5227a208dc1e30235092e1af867e840b1b8c0ae824b0caa0ba419786290d86135c10288a30b2e0ec40f1815d019f297406784f507fd0cbe01186550c521f1440c87e91162226447b85970772278c527424b85d205740f182cf049508161028920862706540de424b82ba078c1894205919a0cbc12582a504090d6e32d835a85d30ba40ae435b881e11f42f78a810d76079c2fa42e981aa078c174865b15350ba606a81e306b60ba402e86850d0e103c58842e983c603541ad86db00ba103c23e85ef09e61aec17443af8e2a26a438183af01562d42102c19904f507b610281ec87df066419b827a87cf0eec3be874a87cb0914300867487a32ce44d886750ce62e1c037435b81fe0d6c36d868715b6142c27643af8e3a1f2c055816e8757004c00784a50fd50de639f897d02a50d761c7848286b307ec2bb4357872610542438165069301dc5d540d583c6072c06a815c865f22dc44f832f11990ca61528950864b1d1c0ba431388220c32125cb2f1362248441288b704961284252898708450c3636d86850d0e2c42175c3b90bda128a168ccab00de260417d836c8487181c2bb423985f6260200dc2470035078e0f1898883df003c39941e38dc61b7c0d181e3047223340ae81ef13b2147c5a0854314a6266c481835d00462d04251809b002609e44128219124222141dc82af05f2213c13184d914062bcc121812d0e650af63078a870b02163a11cc15d168222da0f7c8cd0472150c48184d70d86147c2a1821902ba17745a08a53104a07bc4d8824b8026248444f83b913c508e628f8543133507be3f188bb1166224c25084a3077202b435c41e38a86240c0ae856b0cba147c25083b1101e08b459641cd854a09ea0e3c56d1905068e01188f282bb072c634411d8eee0eea08ac8e912ba24ba05ec805166e2002011c6df00460e7405e40d580ae0de205ec50701aa297405e40d581aa02f44c4865d049503ee4aa894d111d035605e80d50579038e3d2883f108503562a48547168602f623a80bd09fa14cc275837f00462c6c05ecc6901c6045405e82570a120c4c06a811d01f6017208ec359197d02f605e80e304ae11d427584ed01fe319c1898b1318822e9a08ac0bd01c611d412b850709da0c5c29184eb01fe283c10482ed06b22c4a07dc0230756) (ReplayFast.packedGroup 6 0x160c40282b1037a06245e98b388b0716e440a85b50ece16dc41c82bb0b061ff23b3c8350ad60194030806715ae0f840b2838d0c3a163a2c1c70d0b6e20e414b82b7054e204440482550b060d3c39987618ad630042d947338ad6168c0d3805d081a17c2386c5b9102a0ec4030806707bd1b2e35787ec8a1f010428789ca8d77077450a4697855e301a33ec023198919965b58946860f024c4da424388ea13ca00dc1710562090c38c87150ece1c3c00d830688db1a8405b8295034e017425f847b08d9175e23b84950922023c4b785d68cc71bb4494465398120bb2320c05b00ae154a30bc9190c5a245a197c32f0af115fe41d893a878f171c1e3451b8a42149439044938b8e273a247c3b711890e9651a83270a3628d44da817f091e09d434683a50b1d123e51a817f0a3626d42478610885b095c2498a350a0e1aec0bf842d0c21124e12b84770a4626d431180930926314c2bf86908bdf00fc31186ca8afb15f42f788828afb15f44448b6b111e217401186bf18f221da2f7c5ef130515f62be85ef8dc222122bec983110615f443b884300462244051887a8afb220c5b5888f10ba21dc43d8c11004622442be88831102008c4c7862910f6008c448856b16f206242d2c3cd12e915f643b86c30d7e31e444488430d5e220c13e86cd12d2026c28f88810d3e11e44d9455b8c6e29ba29dc84d010a23c2234c01f08d213345fd896688db1a8c29d86648833166c110859681cb0b045b44055826e039402a852a880704b41b742898d420a246014351858e0d4205ac69f08f6308c25580b50ada16921a8c0b7079a17ba0a0c14102050b264d4811302e615f215ec42108321d94564870c84a312fc4ac41d38c820ed20dbc48509062b4c5b8404b8ad212a2018c0310073074c1a84031836e1bd455286ed1182093401c8879006222e42b389b9057900c6552850100621bd437688c1049a00e443c8ca5081222c41648483071a0e4c2198465115d00e645888ad0d5e0abc02540318dea00c437688c0806322b401c86e111862a9430788b90c2a17ec12688b1059200c443c8ac504aa15dc201848480630abc018403992de041c30788b90c1a17ec44986ed11821df437088bf115a15d42bb8893101a1f8c461844b049a09444d381fb116204dc01c839508890b2633187bf101a11b408885790aea07f41648cd288db0e341c9855b10f211b415787788ab722bc27a87bf101a1bc437a86e1117e22b44618aa50d5e156c083896f1995156e66984fb0c0e09143c7867b0cea1e245e2446d80960b2635781b78dc2230a025c30b0f7e203445a80230a022c6416488b909a200c4669817316ee15e2018c0231632140416488b911860c2c40687e315a6120c0db85770bf611f4025846d006113463318aaa8617021c3b042498c661342018caa50a021ac437688c1194a21e43618b190dea22b4157830b11721bc445f8acf0f221efc40687e30d5e00c4302824919a61bec102404b8d621bd445682af0de222fc56787910f7e20343f186af154a147c2ad852f0aae09444598893094600c404d86050492334c57980850ede211c02588af0e662182185c5010593159c15e8a6315fd093635886c316322a9445b82c90a0e0932164c50708ea17ec30786171172194c2ba838d155a155c1854251916e1bc419d86cd06ca0b2443c88b7154a14043618b190efa09e445f8697068615ac3ca88b9131a18e419d87bf0fc619f43a8875504a2067c05387648f2b0af457f81650f4d19f6319833b16f2067c26489fd03390b2645b8aa50a021b0c58c877d04f21efc40687e30de21bd445f88ad08961a5c4fa856b0c5218e433e85fb0c1e25bc45c81070aee15d44d38b7903f60e3426482c911622dbc1ca80a708891df615287798dea22b23bbc1a50d42305414a476d88f61cbc3a581a1157d05ee0bd8a488ca314ec05a84ba80972cac158817113fa10542bc860702261944392877700951d962bb816b0e011d8e35888928e9b0524600474b897e2b02067c2a1019d06ce01981b28a7f095429f449788f6125a3a4c023135917d612c85f48aa309542a8474788ee2bb23a1c2b516e513de23d822886bb13dc1ae4733803e256a38dc52517191b9e35888b48d7f1afc43b415597ce0552329cc3d0ca507d6360859105ee07d20aac05d0cae05521c4c4bd07111b460488c5c8d7f21ec19d88908cbb00f41498ca48cb70484108826d0655160652a88d28a8b332442d44e58cb6197402e4225911a089444340f981f227ec177814709650dee2a288ac830b15ac117858103090dde465833511690d465bf88bd0d6e245a188c257062e2eac179811709c9094640687e3009d089643e89db10fd080e34f82550e5e02dc1a78ab682772aa4379822515522a9c14b83510276008c591886104b21db407e8203112a0ddc5454203804621d4356886e82770d443718b2310c20c443b6813b0405089637a8aa8840709641bd822504060bb2112c25904a20894176435186a20d1c65088748d7315ac57b405180a2027a354c47b013d19fe307895f13e114fe04682c104e110b621686c082bb18940ae453d8a7a14fa333c45506190f061e0826e8a7f14fc02e46618292017232ac2c7181d15fe2bf84988ca726bc58446518e2a2b7c5b742ab85562892127c47b049d193e31a8ca70ce5142602c85088c7b))))) (q (q (q (ReplayFast.packedGroup 6 0xb941d540b581e61f740c287fb0fd204943fc8b4b0fe6004400783ab016a1f9c00987f10b7606f41a887e50fc2027619d809c837b1fa45a587f301e61f741d580b50fce004c3f882e50375004e006801315c506ee3f0853301e61f740c287fb024a1fe4008800f05060a7c3f18a610fbd03ce1d581850ff604943fc8b4b0fe603cc15382bb05620adc3f087db0fbe1f9410186ca81e71fa45a587f3002200340dd8165037a1f8407987df167607843ed82150fca266458687f6842b2d2c3f9869f137e1f8c0c286b10ff50786006800f168d03ce0c287fb01e606f43f0800d002206ec0b281850ff6003c0f085510fb60d2406641e196961fcc34f8011001a0d1c1a983550fca01744cc83cf0fee157c144847b096a150436541bd8022003c13f419588f625aa05ac5c70792130405a41858dc21fba092c6ed0fdd03ce35887e2817b0d8411b8184808b09540d28bf9057e0112033c6e10395019637082e280b3015c02c8653028500160128005163e0072025c025000a00343824025824a012c41e80250641018e0498c5280c31a2c1c34027874a2c52012c0271012009419d8caa80971b844124027877a20d4412802703c1011e10484e6808b15b41a64043878a29b2015c477017900960128824804f00ac59c4025804a202415286f5102100960328067004a1ff415c8811004e1bdc33c8834804f010c10a4025852e009440282af1022009c41a8b39008700ac374883c805718a4031880100c2019c3168633106220b40d286a10ad616cc4e783b10b8e0f7c40a4027852e009434b8804804b018c400876d0d4e00943458477004e133402185c70056208435781e08087007c1c083f680531734254402780c620040ca8829004e12a2012c06310021db412a80bd004a0654414804b004f018c40085bb07d50096031880104aa02f407980771032011c0228043005200940138487071a121427a81bd0b9e171c41a881f167218cc0f0c6e1107906f60318801099a007c032806708d20fec41a84650cf617ec65240f380c620043b6881d008e01140218029004a009c2ea8c2d032a03cc62e419590320c7c40a40f382f2133400f8cd501ce010404d8465073614b205ec0910c0605e45f44063877a018c0218045004e011c0128029017a078440f4063907a018c36f883480c720f4165829b1072010c0228027008e009401480bd103e019403082b701e606f40ca8805053620e415b8ad702ca095414d8839056e01840318aa305ee09d413780770582160a079c29b10720adc0218045004e011c0128029017a207c032806300ce2b5c0b88679146e03cc55183710c560be430583450ed61e7a14dc375008601140138047004a00a405e881f0dd6078641a8633167106560ca880881e7010c0228027008e009401480bd103e0194030829b062502f605e880503c203cc344868d00ca018403383bd106a2cdc56b81650cf619e40de85fb0c5206241b5858e877b1bc4412434f873a124205ec0f3017a095c01c41e181e6049415882a7100a095440440f3824a03cc0b28ad703c220f415b82cb8dc620420f0c027008e00a40228025008602f435687f481e70b2c4028b6b10720ac40138047005201140128043017a1fd40d8806500c2019c1de846f106a2cdc2b285b9102a06f40c483df03c20ec41c6858f0bf619dc314862d069e03ca1dec3bd106a11be1588027008e00a4022802500862c34616817115ad0ef61588b370aca0ef21bac6dd10790b2e092848b06ea01dc0138047005201140128043017a1fd4030806301a21ff428e826f05960b04408880919560cec359846e89170a5c15b848b04dd0dd61ba87fd057616da1bac59f06ea20422cfc2b704ea0bdc551437585960dd22c1c0d10ff90ef6032806715ae059430e858a869f1a6441e40bd824a02f4190c8110dea209205ec321106a02f42b5806500c2019c15b867b167206f42fd8629031217c41c285ac86431bac41c86df0de620f440882b7017a01940308063037a0dc40c4833b077a1a84404431f8726078205ec0bd024b20e43768824817b02f414b81250b0615ac0d882b705760a9c15888110ffa20244028321063e0954137896f069e2a7439987610b42288a10ac6f7106902f60328061017a06240de40bd817a20e42e185bd106a009c0148043008a011c0128583185a2b5c40a856b00ca018403381e107be15cc1d88ae90c5219da05ec5830d4e04940d8806500c202f40de8ad70312059410a859f0bb616d42dbc2750a3b0bdc28e45b584ae20341e1880f0d6220f22cfc56b00c2019c32385bf0b662bec40a451d9546122e1908810884f15ac1e685b309561d34258421580ee2b5c0308583036202f40138029008601140238025185a018c06887fd012220640ac806500ce257440a85bf0cf620d2092c0270052010c0228047004a160c616856b0362019403386870d121a54350859f0d3e20e4404881d054e049440a85bf106a2ce433d80bd15ae17ec2b98165042a09d436084f500ee16d42458818842b018c17b83210a3a2042092c2a7004e00a40218045008e009461681b100c2019c05e8ad707c205941c68393103216d413a8499042a04942f885f3084e081c02045b580c601dc0488bc70ff9160e2db85b50b7220e440a85830d42202415387668b071c342da88350b6e20e42b5806500c2) (q (ReplayFast.packedGroup 6 0x19c42bb8912834f1bd435888b501ee15ac26a8a49028224046418557113a11044b485d7109905063788539123a1b9c48c8539123a2afc092822d113a1a8c12c81a7052a05040f48010834f06240d389d1122908b616c86f5119614e448e8abf024a0cec1198189045a2f841fd42338a72247437a88cb067603dc28f8364824b03dc28f86f511960cb40a5812500b608cc37886d9123a154c17a889d06cb27d42828617122a15ac2d242f586a61b9a092c14b065a1bd429e8399148a0d8c2268451024a05263788918824b096437a88cb05b203dc28f866d024a04ae37a88cb0a36246c14b82b7055e0ae44348883109a0c5c137816502fa05e452484ad0b0d0496336851b123624743e486ad0a0a245c48a8bcd0ad606240d285f110d217ec4b7860f146e2ae408389130b8a15d44fe8417061103de22a82f50dea232c28d891b0daa155448e83fd07fe03dc15282b7055e0ae444e88691106213412c8c4281ef1b543788919123a0ffc1fe84550c52147c37a88cb13ea227412c8125025603dc335805d10d215ac0a2814913f62704582829505ee1af444185a304c2162c0b88912824b1a8c350869302490bd611b8c7a85cf11dc4db402b8a36246c15b82a5057221a444e884d04aa00aa16dcabf0e9509ee2e6856909520efa11ac0ab05c908c619c82a683c3132413d41638b32165c0b082e505c627cc5d8407984b209e4434853b058e2a0c5478901122a18cc2cc8b8f00f1050617682f506360502095c259046208d42fa82ed0a660a5207bc66d04b2115427980f70cd6190411885f505ce14cc17640f788aa069432c8661052901e60b084c480e70b641b2807306ee2474370891080e7146c48d89e902ca0abc17c826309760b645d2836f06da2acc434823f0d6a00e403c89130ace2a1c30789f10b76173448a88df00e61aec16d4073821204ac03980f70e761cdc10a83bd076901e60a6810905f21f240b5807902c60b6c095807301ee0b2c39c40798a36246c03b82af0f921d743ad874f03c2044c2ba8395072223c416588df00e201e438f884d113a132c29644bb85b212ec1fe45a18cf219d40fe841b037512ee36f8918850b0a9409c832081ab017c06a4139815a09f4071c139094500361e9800d01c619f42dc85650d3e27341e484790b5e08d414284b516a613b2071c8ab10b6243c0528663128e038c2c9890b16a228640b784a502722e4414d400d90b6198c4a388ab01c6164c1e9891d0976243c0528a1916a205bc2528b91001912ee2dc85650d3e27341e485af031208d413f809b12522afc25d448d88ee009c24686108b3f013c3b441ad8ad608a208dc1ad0235160e19c824b06dd04be1b6812f06e5133e0dd84ce82f72c9c57f817b150d055e11e835881d301c413e40b382ae02cc0744225844a222a2afc86f0bf61c422adc2690f1515062b58c828a6f042c01ac45f006a1e2a0d4c22d035114ce08c814087a301fc04383d085c328e4337895c85870b84230412d825a128a158c2b11449082e161892483b3075c10581d88a5b0b1c54440559202247419d851b12360adc3788919048e0dc409886cf122a1a7c02a863b0c720d1202ac2b7048e0cec085871116b609f411e841b087201520d5c4bf016e154439784b3181606aa28ec639054d146e3768910861b016c02b830c898b0a6c3a9819a898307843ce860a896317f4467448b84aa0392237c2cd1819119e28c861f074e119a22bc283167d111632d858e87f7220c53288b487ef0afc2b4802887d7166449d43df93c20b942cb43d1857606121e2c2830309009641b85788037009400d400d801a009428d42bd801a0af2164c025059101560128054836f009400681b6877b0034012855a875f00343b241b3804a06ca11cc0250471044e012811282db0094006816c806f009401b41ff804a07fa1d5c025001a13121c3c00d004a2dba175c02505d50dd60068025075d0b4600682d080d300340128068819f009400680ce840b0094006820486d700341e84361804a25920f7c02503dd000e006800286a30094304434d804a2d52037c00d004a01ba06cc025001a03621a3c02519a50836012800d04190d16012800d0e4d03c6006802501e10c86012800d08890c260128308863f003401287808627009400687a885cb009441342e3801a1c02165c00d0e050aee00687ca854f0034012896085370034012872085070094006871c84d300340128708842b00340128716809f0034012804e8407009438341e1804a1c6201ac025006906f60128714837700944c04185804a26a20aac0251045049622a855281e7171c2b58154816b1a7c3008c62813b050425840138dc61bd422b40118d5a245a007c6b7118500363f7800d0dea1f92006c1250ff200343f082a50a6500361d587ef001e1fec01187ed001a1d2435b87e2801f2d2c3f986a1001a003c59787eb0fde1744365400f96961fcc1e683aa801b04943fc8b4b0fe6003400787e9030a03cc3ee80b50fb606ec3f282b90fde0eac06681e10d3e01dc3ef80110fc206942ea8bf717f21fc405c80130fce0f240ca8bef0ec214dc2af8668802304943fc81850ff606ec3f28011001e02720ddc1bd03761fc20dec7e9024a1fe405a87db01e61f745a587f30022003c1d580130fce06f437f87e0837b15b413441bb81e61f745a587f30376) (ReplayFast.packedGroup 6 0x1b840c7c52307f9060627a8a49090a0c9c03b846e82571bd4465851b1236039c44181490cda0a9444e8255025604d645a86e10d622472086c0e71106146c48d802b0dea232c08682a5056e0ae444e8869109a17540be856900ee02344da87ff0b1d043607388830dc22474001802b12021bd446581490f922e243568b85122e183c2b3810d00de0db417b80e195fe13d45248483071a0382086c97107fa18a429184d51491039e001851b123600ac48086f5119605243e482af170a06040738913026a145431186e10d82247417b8b8906de0db403785290259039e0c0810d113a1bd4465851b12360abc0158003029224045c2807308fe1f243c88185068e120c242897d06260e4c03b853b04c2282446f801b0e4613344348b89058e14b400f80e7029a026c1b884a30a5201ba0c0c02b082604d42688912826b1bd44658073116a2c9c086889d04b21b8448e86ad122e2bfc28b8a4903ce184c2068652821b1bd4465851b12360abc0158003029224045c28beb13e60a7409a8b87030205dc39e86e1123a2e24141823f0219060628d891b0dea232c0a48073116a04d42098b2712020abc0018beb015627cc1b88b6d048e21a4370891d17121ab4153891703022bfc3078567058629220c0c7c9122618141d741358056146c48d86f51196052448082af00062e9414e89f3170a1f240dd873f02a60dc40378b89019d038e4b4884c80f304d407140038dea0cb4370891d08820ddc12c8003149222542794003840a220c37a86e1123a0ddc465833f067a1104015814904021f2411982f70d7a0c6459384130006244c03c8791014601861a381c48007104c01589010006159464180610b7616e42f788df071a2e6c2418111054e1d6427d40038ae2104c44186f51196052405689150c660604123818f16b60dcc22c814d0ac625cc01586f511961f2446f84cd109a27bc52580028303220c015814908fe21a41eb88df075211942e681f50a7613344e240618aca1a842c58181034a0182119c6e10d8217ec03c8aff09e501e610288830dea1b8448e837711960cfc19e844104020cb403c8912845b2e1c33d42058dea1b8448e837711960cfc19e844100560524196866d062e270410286c10bf608b448a8bf910d21c4430b860f04ee13f408b8baa845b17ec0158149120218cc06a867305062e1c3c1897308bd081627a8a49090a01dc2d342018a36246c37a88cb029219b415282af113a220c3708255123a04ac1bb41c5840a1212051c111010e15cc132407980561bd44658149120211fc3e480d50aee0a0c0b88079014505ce23d874a82cf2b3c268812302aa121418982050aee0c0c1a8415589022f0c1a34123890615e40b98346814712145e18487083a2b3c0c2406387621782015c8f10056018c067402b8dea232c28d891b055e00aa031c8f100c6244c36183fd07fe14442b3860f15fe148c17b8b270402220a031c6b1116a028c44e86c311e2018c48a816709e5018e35888b502460c6c0aa88df00c623c437889190a22028c44e80ad0c6625cc4808ac3012a2cc2091c8f10a221b042fd85750d6222d4478851102aa237c37889190146227412c838d07fe09dc23b87b10d7212dc48a83d7120103961238ac902e2286c51b40638d6222d447886f112321444051889d04b2055446f851b123615c437a88cb062e148c07285fb109a048c43482470e222a7c30b816504ee18540314123862e0afc636825b02ca18542c340a391e2144435689170246220c051896f0389028e55286f5119623c409188830126202c48086ad122e144411980a31099048e37a88cb0a36246c19d8149054a08b448986ad122e23c4288866d04f2055405687c900e61e445f588b50136030c13b8233088e12dc1248b31096624541e781228467131c2eb40c397d60bdc593836f04c6160c20980c30212133a116c51b12361bd446582a511e208b44418073116a1ab428889170ace183c57f82f7164e080613083ad040108b647885110d5a245c30781c58a462a920d4c51b1236232c44e82a5088218cc4fa859704fa092424f8900831b1444092415591e2050628884c3024b11dc1a740ad8de202b4067c6e1123902b648c851f0dea232c05689150c6627d444e8279019e02b448a81411202147c48c863312e6237c36186f51196049407b88f10b2e128c1fe83b901361664321897104b209a40c4812b0f160a2c0aa800115e61314242848716b6107422f4155877209e43e481ef05ca05540b0886913ee0afc44140f78a22130c1a7402b8056220a067c0ad122a0504480851f0dea0494343868f123218cc251809b0a0a16645d98440815b1bd446589190282240409280f70a3e02b434586870d1e033c250818d0762220c2d485b30b1a071413783171549063625084a30762026c2d485b3031a06242e4889c819f1a3c343868b0dea232c09280cf0282240407b851f10d2091c35886ad116a245c4c584770942128c1d8809b0b6606240d481b9051e05940d3888302e219fc48941a78582270404b8baa815b1bd44658125019e02b448c40cf8a36246c15282b7055e22744348bf9110502b62c986f51196050448080f70a3e1ac435688b5122e069c47884a109460ec42a0889d08820d0c4fa8969015a2e245c2829b042a2de43a987410312033c0a985ad10d206741b885bb02c2))) (q (ReplayFast.packedGroup 6 0xd2e2048002868711f4001432588f2000a0d9c475000500b601681b2863f00242d042a38986143a035c2a300d5001e00383d0862b11ec2134059869601620b6c00902d9002e005838680a30b040284029857e00a205ac56b01690c4612c865284f70b3413d41e583ca066217acc6f0cc90b3e34c854c846f2e4c11a413b827609a20d2c39f1699052e05b81e51402234a05ec47b04a102de07d8aa9052221ec15988490dc231bc0d280b70caa052c1aa86ad0d5e234c1678002816f03ec554829110f61b846378581052e0acc42480b70dc2069435080bd115a20cc3b083cb00b902f646481a505b202f4145809b18022ef45e68003076214042538a5c816f02dc23d823683b3007c2e381d885db13ac00142e589de000a148c885055e233211bc6a3034a1a0c145868d079a29ec60284b483b3069460a83c703b22edc526422f816e11ec3a58251157e06845018291045e08dc346854285231a8c05b82c705210b5e356823485ab02dc50140fb96d603ea169cb6b0b090b165b587ac85872dac2e542bd96d630e2158cb6b12a90aa65b58af883172dac0c5429596d62ca2142cb6b05a909ce5b582d684d32dac439425b96d6235a127cb6b0df108d65b5893e84672dac169420596d622a2100cb6b128507ee5b588ea83eb2dac26941e796d624320f0cb6b11f9074e5b5888e835b2dac42c41ab96d61a920d4cb6b0bb106665b5893883232dac2e9418f96d624c20c0c69b17b503be5b582a91152064446b407d88ca0fd2012c199032e060411a83b904d20a0c3ba878b0e8a117c33981f902260094077839700fa01d20c0c1a307bd05362fd88d9127621d44a08621193625120a4c3170859008e01180028287199401186b7000504d62f28452813b079c17682f10d1a32044bd8385013904ae218850a824b13945ce410f862a096a086c06f05320dcc5b683030789038e5b588c0819f28d409240cb94ee17dc2f98143089e194a056c2af147901560b889fd05620984087811280a30954562853f07d900ae1608255158a14fc1e040118d46265a001c9110dc2146c48d86f5119600ac0288883055e000c23f80ad0022227402a80e3122a032c0b980cf029a213429d8c5681c7015400180ad0329032e065800300aa12f448e8011113a05240158051110602b43e4863302e621344be89ef09ea10742b1834708b207e2067c4bd0d4612ba065c51b12361bd44658051110601cc015405580a2220c01586f51196146c48d805500e70abc56740558056237c37a88cb029201444418073116a004444e825900061a8c3e480531226032c0718295019e0152071c32d00a9014e3c88052819f146c48d86f5119600ac0288883055e000c23f809b016e213429d836909b1032e37a88cb029201444418073116a004444e8259123a000c33681890196185c2cc824f1229032e35187d880ab237c28d891b0dea232c028888300e622d4008889d04b2000c351891d00560abc3e486ad174a245c02980e28023247428d891b0dea232c0a4802b00a2220c1578003093a19b413c85c906762e94567827d031200444348055122a06a41f78505097a04dc46f81d30689015601580511106000c05687c9032a1a7c46f805312260f342714053872627bc243848300fe0af41a3401180061bd44658051110624740a48c97122a00442b5869f0b92062424e805513ea18a453d40518a36246c37a88cb00a621a415b8051113a033c06589150dc2247422086ce81c71f6448940cf8dc20ff2065c0cb0022033a065c00300c71a7c07140518dea232c02988690292000c05686e1123a0ff418b81ab0196244c08689150c661c442fd85230a2e29242ae817f00c60142086c6e100060ff448e80e70021032e02988690dc20ff448e86f511960524001866d0196245407389170c2e214a073c6a301c711ec0d640cb80a621a437083fd062e247412a86f51196052431987110bf6032c291863d00b2145c0814053800600ac23f80ad01c605f402985d502e6290463640538292014c48a80e30dc2247437a81a90d5a245c1fe860f0aba148a071c913026a014c48a81b104ba146c48d86f511960524015847f04ae0c5c03d8bab062231b41378077113a253c16681a3109a025c03589c1065a055c06585770c9e078419282a6819705242fd85fd0a46245c050c1e7149101ee0b281790aee292416240638006052405686850d16159c03184aa80d7053c05080ca80a700ac00180ad032a237c035891307262834370818f00a600aa035c17d0b761b8454384f28007039c441806b12261b8448e800308262b1401586ad01c2245a035c0030056052430287708007146c48d80e711061bd4465810d00060adc43482a5113a01ac2fd89130aee059435e8c6c800701ac2fd851b123600ac48086f511960524086891301ce220c00187c9170a0354071886900f615dc0b281fb068e0a1424282731139038e01589010dea232c0a4810d00d617ec06a8003170a244c3e48a37019315dc4ae81fb006901ee480800301ce220c15f82cd01c62272035c12b0056240437a88cb0292043448980e700061f245c281f509ea292424281f1037606f439f872b030221a4123837100d601ec064831f037d0606015890109ea121403b80e71106292419385150dea232c0c0817918da314c44e87b30e3e22d20fac0e71106) (q (ReplayFast.packedGroup 6 0x33656c810300ae29fc02c4027807206cc36080270de2197456c806b0622037410482ed0aae139a035c3b9079901960a1812b0b02019436086f10bf6009c0488235115624cc42d87d711da25146288941121e02941c88a090e3e05944618bab00ee2f1c066806b02a20f64339867b0c5e01ba048c091098e153c1c0849a846b2f2c1e84027860e009a0a1c1430d8217ec11a89330aea15dc1c6816505a908d623b812b0d82093c31082bd06fe0d7a107c1f5046904ae239837b096e1bc4248838d074a314460f83a508e612dc24886f100421b0409582f106fa084c10784230d121a7c1548191182e07521d2c80b01262d921bdc14308e61b0412785fb04da18841c6837f152e0d7e01c86af078d0c3e2ba891e8287050c12742d584da093c15e830f0c4109b623984990922024c25b835e846f0c5c01c423585a60e0424a4211896e0b9a09ec55706fe0bb205dcb53027a02ea0a4c3a50dc2009c2b48149012626d465286c1075a11120a1c619074a329401385690d8200f401f826d0c3501960a1825504220194011869d132e1acc11b406580ca0b520d0c64b140d01960328211023608d40d0803d0286151c1afc621049d0b5603282110a8a0ae41bd42b58d5e216a151c8d9056e21d20d0c1a108ee153a0ebc6af18d5068615a83170a22019408d84770342059432d817d05aa126415c838d0af2233a0d0c235007a00fc14b814300ca046c23b82a300420ad4378825517760684311848d0b550686010819103b6075c0d08bd685ab019408d8477056a0c5c28881650cb605f424c8a5f10a10ad63788511046a00f4032814304aa0a5c245826f04ee059411b811b02fa143415c88571412214211ac0650286095414b8ac5091609c41378093008205e408d422b81261882108c0910286122c3688211146a2b1423b840e83b700840c881da80cb096c0a1822b00ca09a415a81ad0da2024424584cb04222b1451a835e80cb0a5c0a1822b00ca19942ac8a3504aa11dc11a80930546010435783af08ce093a11ac27109320e9c562422b828608ac34e802304aa265c16a422b845608d40f34411875e07ba11ac1430d46199412a86ad132e08d2207c3a1093108ae33286af0cca127412d8297076a06cc1158093012206b415a8269081e10440f786ad046a09dc1a58ac48823024c0d983b5196a0ca402084290742304c176440f812206cc1da81f5057a0dfc0f78003196a139c291422b83660ed424e86650286095414b82710456125424c8317158a0dfc217800305da05142ab8667061a2cd416b4143882203bc14b840f01c610640a1441181de0a5c207837b01de11dc2a78410883303bc14b840f08320a5c077840f054110666158417854a1d8a208c2a5113d103e18b8bec881b016c4a9825a88171acc0d9440990ea1e6c5168b5a880b19b42ee862f18d6110c3398b5b126617ec1f6887487ff054403743fd83660fec5818003077e109460943fb8366125424c8557084a0bb21fcc5110bf62c3c360408b81d2022a118c3370461082e491820b123d0bc63138041146a125409086c083bf000c0ef82f0822f0ed40d98277022e0dfc24c43f584061e3a1e8c6ad0bd103ee14f83d101f50fb62b28a168783211402e834307320bb21b4c36507820da21efc63b0a390f2e2f8834b00810a7e1e5829f01f61bd444243d18dea2d7a1e7c0fd06860d44001436986d20d0c1b283cd872e0bb21e5c89f0dea03ea1e3c0fd00050f162bf8944859f0ddc167428d8d460a344fc828e870b1abc0d9436986d20e14020438b85de1a3c1df432986ee148a142c27104ea05f414242d58d6608d20c6c23505ae199435980228133063404c42cf86860bb2150c6b101c50a4623d8a5a83db18f455881ec8513015c0f6805885030c5c53289c1012e09c413a82bf1539056604282ad02b227da0f7c2ed08e2000a0e8c2d70cc9069646a84b111a5063660d865f0d3a0b3c1e78289174505ce23b89bc82970a0447d40998d3a0b3c2a586db1322026402e413f88f6204a05bc5890b1e17343cd405b865208141508268808719d420d8678805f12f455f804300b9000643d829101f62aa4159884900022324117817311a61acc1c3400185222aa443d82b3109200bc00088c50b9e11a2000c29101f62aa405b88d110f60acc424802f00b60a544a586e511b21ee45088b9b026e166c20c84c5000207ba02dc3b1017a0fe424788c8805f21ec1598849016e234407d8291005e231402d83b1076e02f4464405b805e231405b88d110f60acc4248aa901f60a440c6805b027e232416a822f1836160209fc87b052203ec15980b711a200bc462818d11aa052c3dc851f027e0f5c46c418d91aa21240e888c912e618cc0d2402f816e0a44017818c83a32afc0b9418d831a069637088d8831b23444ea88d48247133400f83f3169a119423181d1164e0c42017c291155221ec1598849099a0ec40d288cf031a231c3e084d10dc223642c086af0ade0d0c1a8838b071a0444091402d805e00b2115c03f0455009e23b8026862b1a7c18a43c18076184a081c4d70205041626b8104800713c400143bf89da000a1dcc40b000503f607e800281ff03fc00143b58a0e000a1d7c40500050e6629a8002872f14c400143878a5e000a1c2c50300050dde280800286d313fc0014365881e000a1a8c4110005) (ReplayFast.packedGroup 6 0xfc008851100760bdc02b8499012618a412688910fae236417a894511da24cc42d88c304c202b4525816b06020b2c15d811302a206f2049c6bd12bd015e0088bdf007700fc02c80930a2209dc3608107007617ec2ce80bb00ee126424a8561024e041402b812903d631f4314824d11b2251447681350ce619d422e806e81770164008824d014b224446c82f50291024e2888011014a024c195896f040e009c24c8c130175024e090811901261262052c51100d60dfc08b813c80d707bc5f882ec80b311dc008803f00d60b6401082790a22150405286c105ee2c9c20986af00b10256288809480b3268c46c82f5128a243c42d893b026a2f04539859f00b10256360831b0129029601f8021002201ac28885fb132a02945818499071a0372052c5fb0a82260c12c85f505de094c0c3856f0d220ad41ad82870566076c35788d911da0394499406b8a2204ac0a08276807f00e40088511048600fc360812b01320e34035849881170abc000406b8d820c6c0088094807f0a4c010851100221af401f405986b6050c15a403f84b2016401f842f09322c0c2f6405984b2010410482f306220164081806a80431b843788020804f0dfc1c185f68043009c01080c1002203ec23f810f1122236445580a50896230c5f582f913da098c0848177144e022a087c0270042029412640cf83662c9417640a5898e14442eb40278042131c28887470042131c28880271282314420581f2804f004401084c701f6144435781b30a92124403b838d184e1ab449683f90ae9008637880210986004407d8511004e202c0768077014a033c357889102922362052cb1709720e3404c4027804e00842618511014a033c08740a58d5e0292067c1450632033a0a2c2770076033a052c021098614440d9834e804f0084261801100ce14440d9849109be2c0c04940218de2004401082c30cca009c35780ec804f00440e98205035a0a740f340218a22009c052880b096e1d1c0088bdf002211cc2488021046603ec36085fb06fa061c211869f0322089c2be86af11b224cc476894501cb039443a40a5828a009c00880fb0a221edc0af8aff05ee1abc44888d910b622ac487890b169e029409a827f04622ebc171415f802203ec3db802702be1abc44888d91266216c4a288ab121e043c4858791178204d40528337164e0a0c3af84130309057e00881450bba009c28882770d82041c2fd86af01f6224446c893310b623b44a288ab121e242c3c88a13178204d419b83210756054622e867282932af4461414580ce009e00880ed004e04ac0a24027804e0044076851104ee05040a2c24d021d05060d983c701fa0dfc09ecc13077d009e0088027025600e2013c027002203b428886c1136a020407e8c5b021d02060d983bf0126304a013c01101da009c040812b8a220ff45934027802203b428886c1004e0206225810f0d5a020448440ed83661444405838701772c0c1df40278b023274013887d112e212c47680a50801009e04883fd0c4e07c414985fb036603ec0138081065a1afc0ef8b030c9a04f424a4081810202464458855114a25040528ca9199d009e2ce802701031ab448540278d7e28a41b383050cea19ec363862f08ba22ac0dd8230802302440138ac50a32004460f80bb064e0c5c095824f0102185428c81b306960bb4001830d028a192c59a40bb804e2b1428c8011098e0b9a04cc6af18a10046013801101da1a7412a8317132e00e2008c01101760262008c027158a00441d38519062e06cc20884988023009c18b80ed04aa050400880388283050405dc027062e020405d8026828717ac1b6836f029e0ffa09ac6af11da243c1d98521094102ee18b80bb007103b60768135004505060138ac50a3207d417341358dc203b609a8099026a04ac1278027158a0c5c28c82f703660d2c1768003028a03b40d081dd184104d6013812b01762b1428c831704221abc087c8d910b6043c45540bb958a146418b81b3069607bc05d412b846e009a087c8c30d56243a05dc51907f5009e01380918dc2008e5ac8022804f02441da802702820262048c027012202ea06ec6af152d02ee23b839d0931024e1bf80028123024404983b501331abc49440938126024412786210d8102460a0802681031abc0074027804e14445ac83b480cf1abc274403d84ea05e41624027804e09dc049803d0dc20204107818100cd020601e86e1183e020423b82bc8103009c57f86c10bf600f4370838d061d019e370802304ee024c033820f05a60df405d8aeb00ae057c0828126807b009c57f86c104ee024c01e825504ea019613882bf09f900f60138aff0d821834127809104ee024c40585fb007a11dc24c838306fa02041148065035502061c6857518c1019612b810f18a60b140e081c9026a16b2013c0270dbe052437086c10bf6019412a80dd0132020206ec47704aa200c1c182bc80cb019401c408181ba082a032c02702921b7c32e86c10dc2095c0328c1f0f2e00842b6838303220b4c095808109fa0aa2040c08104d62fd2095c02300ae040c558408184a6020206ec92311c224944908a0107aa179a032c0270d82052437085fb123e11dc50582bc804f019412a86c1004e1a8c23981cf04d9009e36080650916009c107822b049d009e03282550de2009c63586a102e5009e03286af004d)))) (q (q (ReplayFast.packedGroup 6 0xf841d8847b04a2216c15c810b06e2053c025412b800623fc46c86fd01ce224417a812b082a097c1b64141800606d449988ff11da243c0a888ed1266000c47f876f09ea06d418e80770222243c08a843b0c5223643eb85dd0b26014c5638141009208fc032889105ea1e444f784cf06e1019612c83170a4601945d541418c8a0eac3d187a11782149439482c918a9045600188ff126610ec16c88d90fae22ac1528141022a24ec54b81570c0a19c4170836d021616545f08308822b236445582a50c52000c47f87d70bba164c2b5869f09aa13dc08a8891158e01cc1648a7d0f4219120a0c93311fe243c088814102a324ec54b83b70cde28e20a0c2a5087618a42ee859300a6045e38d8a7d0755014e2b584d50fae0434029811707320e5c448831b01fa30ec02e40bf810202fc46281410006231c46a8181119d02fe05f80308293095415f817d148504261a88092817f020407680be820b025429140bf820a0cd40848081000602fc45888b9030222ba05fc0dd017d04565248387064a024c1df834b01fa010205cc6a30cb2195c146805d08da09cc05c89ba817f0cec19e8335067e0cb43638149017e22e445987bf02f222ba05fc003022a02fc3e188e311ba225c357837701fe23944c3815110fa022c0bfcacf02bf13440a2415184b20c5c140853f04ed02fe08a817f04b2225452481810d5e02fc07fc6590cae057c07f411582a2225c357856f022905460bf8181120a2e6c3578283022a0f5c0a841818d5e00220bfc8a111361ef40bcc393173604440b9c28302260daa0a4c00311b623bc4b986af029223dc08686590cae057e1cc805c82a315ac4d1892b11ca0e4c4ae81110225052647788b1113223dc35082590ad6045453c8bbd0762026c0c5828e820b0204082814181da00c2082c081020a05020a2c36b00de181c0a1c0350cf1002626883930ede257420a811109f6181c00483f482831b34357851f021903fe32c865700ba03fc172834b0bc62cca082c081020a04f606e8030825719c44ae41218226043e22f806f0cf5041600180810212043c319862902420414495856b0d5e0454377410581020424001810f024218cc314810500631ac401841058d5e041408a856b11c904860018121025604f4377412b8ec604ac50e413d87be268420b83930eb2120c3578b8509a213ea090c6330c520484495856b0d5e13541bb83cf022d0486090810511ba04ac44b41058d5e0e4c4e9848309a21054082895c825714a45c641218c7618e41ef828302561f0c44b82a5170a1344090412b82560a5c07d831704ae1122095c28313a62e14089895c8243044c1ac81ba822f25bc1e5411584b204341cc839700ba07a41a9898a821f18cc47b86290d5e2ee41bb856b021a0e641cb805d03d20f3c511410d86a20b3a084c6d70006020407688e911f61f4c49783930d5e1dbc2688415022a041608881fd068d03de0288515095903b635780e58ace183c1b4837701820f041a58b2681bb1abc067c38706ee0c9404983bf069603f459382768103020401c40c186ee1b0205dc525025902b61a18a30810302040e84093870e0ddc19282ec810302040498941017624b435780ac8177000c04988f9035e239c46989410fa202ec44580730d5e014a05dc003012623e41ab88e68127020404986b3015b0e1c1bb8325015a0efc16e80fd16c902b61bb8325015a1b0417683af164d024e00186ad012502962a88280810307440528081000602ec44888d905ea25043598941128a23b40608c6b121e23fc3eb80cf008e22aa067c0730272033c58583e5021a06ec1a38378819f18c42ef8215053601a43a0870f0e26054c086838f170e28dc65640c1921e23b41d9845b07b60e3420240bb8d5e17040408565000602941bb898f0d5a160404587d111ce24f447c890900e602ec36082f7164e098420981650b1e162c1c685bb090621bc40d83468177000c47c80731736022c1bb85fb136a1af402380fd195222940488ba502722e040ad87f5024e0e3c3b940ad936a1af407e838a808f0d0c02340a5810202944a086b301330c5c04c4027804e0ca2052c31701021abc04cc3290c4a26d407e846a812b29245c5817f06910206001808103a2089404580930d5e1ab42c08993125a239c49e88f9159e014a049c1b518a10206001808109ea0ddc64486af0369023e04b8ad88103000c4d283170d8217ec2ba81b50d5a239c4ae88f880d718a44b9405786622d12010c3050225000e0018023000624a41268003039500462b7857a80071b8437880210a22000c23984b7092200441be89588023004401080031016015c076807700221abc052405980020ae466640578a2212dc23984910706027a001c477000500fe16381d8800703dc0018665070a000c33280210542079c100866503f6071c01dc3d70331000e23b8003007e00ec288800306a201aa01dc0390007000c288803b098e1d1a01dc0210006011c28880110076075c3078aff164e0eb404a8498808f1594641403b8a2204ac3608081004f03f44da400388ee00ec263851100221524248808f071a0dfc00181ef013225bc13b832b040e009a001c5110076131c0108003038e175c0eb40038a2200ec263849100420dfc0678003072e011c1d08b26808f1b0402383108077016401d81b3007f0934007403b80b2) (q (ReplayFast.packedGroup 6 0x19c194403d807a0c5c12b80030526014c4a08945126605345048165175609bc166808e80a700f400480030b020f4c62784dd07d20a4c2fd8053065a0cfc19e8a6504120104209867300cb035422b405387d229ac339867512e22e245c3823f08ad00f601e8523065213d400186af128223fc4a289331412059416f8baa807b0744001829300ca17ec18b8257001200f446c8941128a24cc4878a0902ca2eac1378575011e035c06f80db071a0b3443a8a3708b2158c1f9851f12f100f62c080030bf60c5c12b8009007a014c196833b14ca2a7413781a7145232a442f862d0e21019618b8257019a0dda029c5fb0012000c627803d09ba274c02986ad171224b443782b7146e2e145c380c880a731643888864808b1e0c090403d85260c5c12b80030b8e0114029808f007a010450786af085e0d0c08f40538b8e095c1668c5f003e09bc0f682130b620f0c1cd807c8077095c18b85230142032a004c03b0012199404086af0d62033c071403b801207ec0f382010cca00ec0048665010200640184037800e0d1c24240198d5e005e2b58377021a03fc1cc839700ba07a41a885f88013020400180bf11b223fc0048019006e005c032805300d6279422581a9045e216c0a4812a80d70bdc2b3860f11fe0c5c593889113de216c1d189f10b1205940d487b5045e22aa029c00311fe23b403288d900a62794461844b00e216ec1ae8875090e0444035889113d201fc0b6406b88f628ca029c00311fe01943078b7b062e2afc44889ef10b612fc23d8a2a802f006404080090ace183c05f894511da23641c689f10b12059402981650ace0e342c488d90b760a8c43a8247002e06e442d8189097e0c5201bc0190102002400180bf11fe2514476803700ca01ac46186b700e3159c3078377064a024c1c3804b077e0dfc08c868080d7236400188ff00ca0bdc55c88750fae0394088831706ba224417a89ef06da0dbc42d8245045e080c455874102ee2faa032ca0d15fd00de00c80810012159c30780bf128a23b446c838d13e216240b2803700a706a40be84611122292423d89e915fe230c17b809f179e22aa01bc38d13e2059400188ff071e183c2b888d90fae177403283ed11860a8c43a8247157206fc08582fb07b2130433d40198012000c05f88ff128a23b446c87d70102243c04a893b0f7228441db813714ce014c01b831d090604441ed83dd00e2031427a845b15fe01bc17b806b0e161cf400c8153056e0dca035c72505060cdc057403780a60cb405f890f11da25140408009012a24ec508809b0ace183c3eb838d13e216240d481c903860a2c22588ab006e0392029c0bf121e251447680810012025449d85670c1e014c1bf806b0be1014e05f890f000623fc4a288ed0102002404a893b076e299c50887b9026e159c30788d90fae27c42c48165035205f4230889105ea292403989e915fe230c17b80e500a60db204ac90f000623fc47688d90bba164c04a807901722794461844b0b760cc41518875048e02c4241811109ea2bfc17b837301c202b409a8283054e0eac39e831f002e054a056c9e50b7621d446187d7015a0d1c17f889081c31174210867a815b1a842b380ac816302e446180950ace183c46c838d016227c41bb816512ae27a41a58ca5112102e6487800311fe23b404a80790c1e23643eb80e506ba02c4241811109ea2bfc29182f711220bd44f7813500de0dcc0a9873d0e7e0a0c111831f04c102c648788ed00f2164c30788d90bba0e344f883ed02ca0a8c43a8135048e06e40df821f07b20eac33c4095800623fc46c809513ca230c2dd887515722acc17b80e11121025648780030c1e23fc47688d90fae03941ae80650906044427a8aff0a460bdc17a836f06da04d405d806e80cb159c307800311fe23641c689f107da05941518875048e2ae40df82f707b22bfc04a840880970ddc049834b1949002605f804b1186000c49988ff128a00244764053826a01ba004c6b70011012e00180bf036a24cc47f894511da020402581510b2615ac074832d00a61a7c0678ac700ca096407380b91122262c4f781e908f60b6c42d4065800623fc08886fd093a23643eb88ab09ee0a9419b833911220b244f7807f0e4a1cb4058841504fe05840b8819c80a703a40258003036a24cc47f88ed11b21f5c487831d0ede044403c807709ea014c56381411156019444882f50f2227bc09a820300de1d0420a815304be0dca0a0c337026a05ca074c003036a24cc47680e902810546499894511da24ec54b85990c0e181420a816502c21bf403b800717562242074c00311fe15ac34f80cf158e03a4073889113de216c20a822f16c503a600188ff02221bf424e88d90fae22ac15280e909ee22445f582c913de1c94058841504be160a0a0c04b05b2000c0da893311fe23b446c87d7121e0c743b7811112e601dc27a893b00a62b1c0a088ab00ca224417a879113de080c3a0841504be0dbc05d815282832b1c15281350e3601bc1b5836d0c0e0c2412f841480a703fc029404b800606d449988ff11da23643eb843b00960cb408a847b152e181c30282e1076204440dd823111560964128885b050204ae4f78890822b088c47f87d7121e044403c8283022615d2025c8ed000623fc499843b036a236408a8141025624ec54b86370c0e1814338866f05c2) (ReplayFast.packedGroup 6 0x1adc268806080330afc19783950d6e0ddc1a3819f090a15dc03b816518e100460d8803d127618dc48788ff00be18a43eb83d3077a0a6c141870f0032007408a8395008a041c568808312de224442d801100a100f648788ff00be18a43eb85dd0b2615ac2498875048e00f41d58645066604bc3d187a1170a08e4089822c807b23fc3d5889104aa091c3eb83310442087402b8ad5170a0dc412082f702ca05a41378275058201dc42d831d090a031c1ca800b068e03c403a402591b21f5c22588ab170a04e453e81570041005e00088d90cca005400b82f505460ae41528257062e216c07b88aa802f0b6400080031266251448788ff11b21f5c00a85dd00120f4c01e80251156005c49d83eb130e00b40388875048e064c02a806500a501c648788ff005a261c45582d90fae0f4c0d88073112201c402984d1061606ec0c287510e46066c2928bc11792128c42d807701361334163882e80e308fc5d6830500a9014e2cf8b850041005e001894511fe23643eb800907a6005c3508053158e01c40a284350a4203540b784a10bf6026c21b8b7b16b6017443a83550eed01c6094805b01e62df2012c0030012005400088d9128a24cc01e890f11fe1f5c1e9807112760fac2cb81a313c2261c175802d09a204e41ba806906160092038c2d90006251447f88d90fae00241e9856b002e1c6c5638053028a148406a816f094217ec08980ab087a00ec39a82bb112203d40b58bc90646136a029c0170ad6000c47f810709f225bc242803b010e224201ec2d9121e23fc3eb85dd07a6017c02988ab00e224ec31b807f112200f40398ac710ea091c02d82830b3e2e14022407f8c6e243c47f805f0fae1e4418584d100420614391852500b6128c33880a9041901ce18b807b18d901c631482d90cca1f5c2ee85930ad6005c2498ac710ea091c02d83ab0446088456a8b85157209040b8830880b701e405d837080a71f5c029893b0c6e134409c8283008a041c1858b8512de2244196852304ae225452440538bba164c08b801680030004018404f81de335402d4019970a044c3b882d0800300040f3801900a6013a02cc60700a9013e0e9800303c2063c100825b133a005400486af002e066402c82ad052a06b41348b8f0012005435782970562133400f80b300e20a544b8804e80e30864321805d0a3e0d94167404f8f220a6402780210eaa0c14043826702d6066c4e840598d5e005c0cc8b8f133a0f4c4b8817e80ab010c0a14021854e0a0c0dd81130ee100660008201002a18cc00c819880030b6400a800300421f0446388d5119e1abc01e800110f61e440ff830b09a205ac1a381b6804300542ee807100e6015402980210f9a2414443808b0d5e25c400b892b06162e3c1b5804109820c0c026c1fd04c1010620f8ba88043014c02a807300e2005400483d300821f1c440808b0d5e2b3c00b89070b2e1664010804d0c9e10fc21b811313ea1b345ad86790e5a0d9c65740218b2e008419f86cd026604dc5d0820d023a044a010c5990042190c10d852b0f26044a010c021068a27d2020c00907a6000c4e986af12e2005c2688041052e01640f280fb1552165c5c789d1076205140c48111071a048a020c01706ee000c4e9800907a601fc4448b8f028a041c5c2811112de0cb435f838d04b22254020808f88ca02061a5843280ff1e4456781bd028a0d1c398852702de25f456989f5015d01560398071002a00241e980030f8a23d4477805310fe022c3c886af12e2005c47b8599171e0d34010833d047e19e4021853680430a0c02a84c5099200845d7407380e20054004863300a601cc03f8019125501fe31c863307a61abc36286c7002e241c3e78ae703ca2e143c884a109a22e440de40738006006447b4071802a177400187d311f624bc029888d01161abc0b34053802a1abc01ec31704ae0ddc13b80fd021a2ac44fd839700b9005601c800907a6000c01e849d002a250447f8945126617f4029889113fa314443a839500fa15fc49d86730b2e193c0384053802a236401e849d00120f4c001825d00a624ec4a2857f128224cc2fe857707d6058401688530b2e193c1f38174802b002401e84bd000601cc00a807f031a06940a589df0116313c356892d126a275412483b1114a056405e885480ff002401e8073002a12f41e98c4f05ae01fc0d883e9093a1ab4469892d126a222c04585770b3205ac10d89d50c9e09241dd819b0eae1dfa00ac4bd079201f403f818d034a277c5548c4f0d5a24b4437824702e22dcc0df8189002a10ac3148b5b08b2297c1f9407f8d5a24b40f1888a80fb12f42e3849680e701cc2fd86af065101ce0018009007a014c1f48c4f093a0f4c00186ad11f224b449a85750ce62754327839500e30eec22f877b0f0d014e18b825700a601c45d5826f011e034c09f407180a60a4c109804108ca10bc1f885c7030501ae12b80a480a7148c2aa8194807b0024001803d00a601ac4a089450bfa24ca035c03d00060024029818d13be022c0a58c4f186226c42fd86070c0a028c3578377068e1bec0e2405383a2014c3eb88d9128223fc499889105ea31442bb839501b212143598acf02a9019603c8b8480a713742c08c4f07a630c40298a6b0cea19cc4b8823f170e0192029c9d318b22b9404587910d5e134418585770aea0d1c189403d807a))) (q (q (ReplayFast.packedGroup 6 0x92449b400b8012001400580008007095c18b80030b9a09ec0be8285012e270431e8ab10a12272403689d700ba07540a384b307c62b642c8400b8b720f242b2869f00fa144a002c011000a00c43324005801200040028011001600e400c860f07ee046c015851508ca0ea400b401985ea022c1a040118016000400480110c1e159c012803b02762aa414a81d280230744005800500020044045898e8023096414b831709c209c4137811b011a07b41448103004d002e00580110cc9002e002800100120f4c00180110fae236447f8945121e006c461801d001624ec00c86d3005221d4123801f0042016c3888b5b0086015411e845f0662156a014c5670b9a00a4543889102ca279a00fc6370da6091c010805b05061cf43c1801f00660bec087837303fa054c0df8743018e1654252401f830a007c0208a368033183c46187d706ee030400c82f7158a2244567826102ca2a1c4f885cd071a21d424182ff068e01045c38a36803b00e400dc003002223fc487894511b20014000857100120f4c00d801d0bba183c00681051276005444886d30c52009443a82470e222d6c021845f0f0a1e345ba40258ace183c2e68a5102f5007647f890f09d2006e4a287d707a603940238941078a24ec500897f130e0f9400d823f048e21d427088910616007c2f385fb0bfe030403782f700f2007420184a2803f2e1c01a401d90ea1f5c24f8069026604c45d0836f02c60bdc13289f7018201dc42d89b5099a056c296401b808619e402a845f170a1e0c03c821f0505004600880308017183c0054011800203b401885810d5e00040028011189e15c402383e90d5a1f44484893512e22e3c00d898f159e0dac2fd80410182130417b804c80370c5c0828a050abd00460018a6a800b0004004800501f603bc13d840c800b001433280110061006623283a901010046332800101da0742002c00100120014008801913ca16e42e68c94803300c4008c001000a159c30785dd0ae200241e9800301ca00ec00680111276236447f8945121e22ac4488acf02720fbc36982830f061e6400a862906d60104305845f03f100562b3860f09aa17cc52480b7188e2bfa008c00501da0002006c0010c1e0024005c39f05d100162c08039000200143eb8941128a243c455800b0afe24ec5008599130e18fc17586b31156026403489f31121002e00289410d66000400485b9000623fc1bb800b013226d435e8891001a03f40ad812700ee2ad2002c003000a30d426e8bbf13a6149c35686c906c22292002c6af0002159400485b900060ddc002800b136a1af408380fd0d5a263c3e888f9121232a45d2809102b6049c03b8485090e10741a3400b8182311c1744005862e0574013846a8003000400e8664800300540008005027a2362002c0050002005415c800b027a0a8c117885a80170014152801500020024455829f009e25bc357804a800b001446c801500021ac406e88ac800f0c941c384aa800b001c00a8001000a230c35b8108800f00c4002c009002a0004001801f019e00443eb88ff126600bc49d8007000a165c1d88025112202f442d815912fa002c563864f0ce619d427c8a4b06ce0322002c93b126623fc3eb80cf05b20f4c31a8637004a22443c88acf0032001443a824705562cac0978085003500160d8822f10b6053c04280d1158e0012005c15912fa13e41064007802224cc017893b002a000400188ff0fae002400f84bd07a622ac0d1803707d6165c32489e1005a0ec443a803d11222b3c0038055003208ec094833904fa030c04d80a70712002c106805d0af217ec0f48165042e2924360400793c2193c2fd8605000e0994131857305ee2774244403d800623fc12b831700f62eac1378077059a025c4e08ab117160d8c07c8276806f00444998009002a0004001801f005e24ec45581a311fe1f5c1e98635006e006419c824b0b06073413e837103ee065c0538671001615d201bc00311fe12f40838acf12de224401d85230d0a1554148402f802224cc00188ff00120054000801f079215ac031807d112221d40b88b73031225d431480b50e2219440ac885a804b1a8c035835506a600ba00fc945003b00c4008c00101ba0052000c0150012000c000866511b223fc4998011052e0bd415182b9054a216c45580510a2a119430a832f071a005e20384328023005c00080031266251448788ff11b200540048011003a03540b786070c0a026c00f803716b621d40128987127500de21b84390941009646c803f17ee216c0ac8890803f230c46c87d7089622ac5c286ab015606ec0de873f0e561adc0bb834713da0224242401d802a000449980170022230c0018945121e23fc46c87d700120f4c012801d025201241998b85003e21d401e83eb02ae011444882f90d6e2ebc2688036808b09e415f832f071a0e540dd875103361adc26483770bf6023c652403d8d4203ca00fc711048e016200ec7d707a6057c5688111170a0084448838d065a0cc4123829b10ea1c3c5fc801d1276020c2cb885b07621334028801f01d5009646c87d7089622ac5c2813902bd00464618003128a243c47f88d90fae00241e9805f004a00f449d8637002221d4123802100320ccc1b881310259008617e8b8306e50066141802100660112008c8c311fe1f5c0088333170a055c00c889105f2) (ReplayFast.packedGroup 2 0x2254344809c800f159c59383a90bdd000e00080050006019c1928569013d000e0048005097a0004005800701f6000c20640078016001c0088c3e800f002c002800100121734008894112760f142cb83b10d6612f41bb8325070e024c00383bf0d0a03f461b83a9020100462c08c4f0016002400284bd186a)) (q (ReplayFast.packedGroup 1 0x1bc4002800100060424018800e800700e4000c00500020024001860f0ace003401d80150d26001c3548124800f009430784bd000e2bfc524851708f6) (ReplayFast.packedGroup 0 0x9800300460002001c6e1000300044948b570003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2132160 : (runProg 6 (evenMask 217) (s2132160,get4 s2132160 0) p2132160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  intro h44 h48 h52 h58 h59 h61 h81 h97 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2132160 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3981,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1079 u150 150),Z1880,Z2757⟩,⟨⟨Z433,Z4053,Z433,Z433⟩,(R (R Z1347 u59 59) u155 155),Z2135,(R u128 Z2902 128)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4123,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1487,(R u126 Z2358 126),Z3320⟩,⟨(R (R Z892 u66 66) u81 81),(R u97 (R u65 Z1675 65) 97),Z2579,Z3661⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3997,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u7 Z1129 7),(R u6 Z1925 6),(R u126 Z2794 126)⟩,⟨⟨Z480,Z4070,Z480,Z480⟩,Z1380,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨⟨(R u70 Z676 70),(R Z4141 u48 48),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u126 Z1520 126),Z2393,Z3385⟩,⟨Z929,(R u97 Z1724 97),Z2626,Z3818⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4015,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1174,(R u7 Z1977 7),Z2823⟩,⟨⟨Z527,Z4087,Z527,Z527⟩,Z1404,Z2258,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z723 71),Z4161,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,Z2419,Z3472⟩,⟨Z979,(R u97 Z1774 97),Z2680,Z3913⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4034,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2038,Z2850⟩,⟨⟨Z574,(R Z4105 u48 48),Z574,Z574⟩,Z1460,Z2306,(R u128 (R u126 Z3293 126) 128)⟩,⟨(R u1 Z795 1),Z1584,(R u128 Z2480 128),Z3546⟩,⟨(R Z1027 u5 5),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2723 u49 49) u181 181),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3985,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1093 70),Z1886,(R Z2777 u62 62)⟩,⟨⟨Z442,Z4057,Z442,Z442⟩,Z1365,(R (R (R Z2142 u41 41) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨(R u6 Z644 6),Z4127,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1506 u62 62),Z2362,Z3328⟩,⟨Z898,(R u97 (R u65 Z1682 65) 97),(R Z2588 u122 122),Z3692⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4001,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R u70 Z1941 70),Z2806⟩,⟨⟨Z487,Z4074,Z487,Z487⟩,Z1385,Z2214,(R u128 Z3083 128)⟩,⟨⟨Z686,(R Z4146 u48 48),Z686,Z686⟩,(R u126 Z1526 126),Z2401,Z3413⟩,⟨(R (R Z945 u67 67) u81 81),Z1731,Z2641,Z3854⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4019,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1184,(R u71 Z1994 71),Z2834⟩,⟨⟨Z538,Z4092,Z538,Z538⟩,Z1412,Z2263,(R u61 Z3227 61)⟩,⟨(R u71 Z730 71),Z1562,Z2424,Z3491⟩,⟨Z992,Z1780,Z2685,Z3921⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4039,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1295 u58 58) u154 154),Z2054,Z2856⟩,⟨⟨Z578,Z4109,Z578,Z578⟩,Z1468,Z2317,(R u128 Z3300 128)⟩,⟨Z849,Z1590,(R u121 (R u97 Z2522 97) 121),Z3611⟩,⟨Z1045,Z1837,Z2736,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3989,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u97 Z1895 97),Z2785⟩,⟨⟨Z463,Z4062,Z463,Z463⟩,Z1372,(R Z2164 u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u6 Z651 6),(R Z4132 u48 48),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u126 Z1511 126),(R u126 Z2367 126),Z3372⟩,⟨Z903,Z1705,(R Z2593 u122 122),Z3749⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4005,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z2810⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,Z1390,Z2220,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z695 7),Z4150,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1536,Z2410,Z3425⟩,⟨Z951,Z1746,Z2645,Z3868⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4025,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1212,(R u71 Z2002 71),Z2839⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4096,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1423,Z2270,(R u128 Z3243 128)⟩,⟨Z751,Z1567,Z2433,Z3500⟩,⟨Z998,(R Z1797 u67 67),Z2693,Z3929⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4044,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1318 u122 122),Z2063,Z2863⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,(R Z1478 u125 125),(R Z2327 u125 125),(R u128 (R u126 Z3304 126) 128)⟩,⟨Z860,(R (R Z1612 u64 64) u160 160),Z2541,Z3633⟩,⟨Z1057,Z1846,(R Z2747 u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨Z162,Z3993,Z162,Z162⟩,Z1110,(R u6 Z1920 6),(R u126 Z2790 126)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4066,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1376,(R Z2168 u122 122),(R u121 Z3036 121)⟩,⟨⟨(R u70 Z667 70),Z4136,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u126 Z1516 126),(R u126 Z2372 126),Z3378⟩,⟨Z916,(R Z1716 u33 33),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4009,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,(R u7 Z1967 7),Z2814⟩,⟨⟨Z519,Z4083,Z519,Z519⟩,Z1394,Z2251,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u7 Z706 7),Z4155,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1540,Z2414,Z3445⟩,⟨(R (R Z973 u52 52) u148 148),Z1763,Z2676,Z3905⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4029,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1255 121),Z2011,Z2845⟩,⟨⟨Z566,Z4101,Z566,Z566⟩,Z1428,(R u61 Z2286 61),(R u128 Z3247 128)⟩,⟨Z777,Z1575,(R u128 Z2469 128),Z3517⟩,⟨Z1002,Z1812,Z2698,Z3940⟩⟩,⟨⟨⟨Z424,Z4049,Z424,Z424⟩,Z1322,(R u121 Z2102 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,Z1482,Z2336,(R u128 Z3315 128)⟩,⟨Z882,(R u128 Z1629 128),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3644⟩,⟨(R u6 Z1073 6),Z1850,(R Z2752 u125 125),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3982,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u70 Z1086 70),Z1881,Z2759⟩,⟨⟨Z434,Z4054,Z434,Z434⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u128 Z2903 128)⟩,⟨⟨(R (R Z628 u69 69) u73 73),(R Z4124 u48 48),(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1492,Z2359,Z3321⟩,⟨(R (R Z894 u66 66) u81 81),(R u97 (R u65 Z1676 65) 97),Z2580,Z3689⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3998,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u7 Z1130 7),(R u70 Z1935 70),(R u126 Z2796 126)⟩,⟨⟨Z481,Z4071,Z481,Z481⟩,Z1381,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨(R u70 Z677 70),(R Z4142 u48 48),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u126 Z1522 126),Z2394,Z3386⟩,⟨Z931,(R u97 Z1725 97),Z2627,Z3820⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4016,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1176,(R u7 Z1978 7),Z2824⟩,⟨⟨Z528,Z4089,Z528,Z528⟩,Z1406,Z2260,Z3211⟩,⟨⟨(R u71 Z726 71),Z4162,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1552,Z2420,Z3473⟩,⟨Z981,(R u97 Z1775 97),Z2681,Z3915⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4035,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2042,Z2853⟩,⟨⟨Z575,Z4106,Z575,Z575⟩,Z1462,Z2309,(R u128 (R u126 Z3294 126) 128)⟩,⟨(R u1 Z798 1),Z1585,Z2483,Z3551⟩,⟨Z1032,Z1829,Z2729,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3986,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1095 70),(R u97 Z1889 97),(R Z2778 u62 62)⟩,⟨⟨Z443,Z4058,Z443,Z443⟩,Z1369,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z647 6),Z4128,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1508,(R u126 Z2363 126),Z3351⟩,⟨Z899,(R u97 Z1687 97),(R Z2589 u122 122),Z3696⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4002,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1146 71),(R u70 Z1944 70),Z2807⟩,⟨⟨Z490,Z4076,Z490,Z490⟩,Z1386,Z2217,(R u128 Z3097 128)⟩,⟨⟨(R u7 Z688 7),Z4147,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1528,(R Z2404 u48 48),Z3415⟩,⟨(R (R Z947 u67 67) u81 81),Z1733,Z2642,Z3865⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4020,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1190,(R u71 Z1997 71),Z2835⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4093,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1413,Z2264,Z3231⟩,⟨(R u71 Z732 71),Z1563,Z2425,Z3495⟩,⟨Z993,(R u97 Z1784 97),Z2686,(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4040 u48 48),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1309,Z2060,Z2857⟩,⟨⟨Z579,Z4110,Z579,Z579⟩,Z1471,(R Z2323 u125 125),(R u128 (R u126 Z3301 126) 128)⟩,⟨Z854,Z1595,(R u121 Z2525 121),Z3612⟩,⟨(R (R Z1051 u69 69) u81 81),Z1839,Z2739,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3990,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),Z1905,Z2786⟩,⟨⟨Z466,Z4063,Z466,Z466⟩,Z1373,Z2165,(R u121 Z3026 121)⟩,⟨⟨(R u6 Z653 6),Z4133,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1512,Z2368,Z3373⟩,⟨Z905,Z1707,Z2594,Z3750⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4006,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1153 71),Z1952,Z2811⟩,⟨⟨Z506,Z4080,Z506,Z506⟩,Z1391,Z2221,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u7 Z701 7),Z4152,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1537,Z2411,Z3427⟩,⟨Z952,Z1751,Z2646,Z3872⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4026,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1213,(R u71 Z2003 71),Z2840⟩,⟨⟨Z556,Z4097,Z556,Z556⟩,Z1424,Z2274,(R u128 Z3244 128)⟩,⟨(R Z761 u48 48),Z1571,Z2434,Z3501⟩,⟨Z999,Z1799,Z2694,Z3931⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4045,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1319 u122 122),(R u121 Z2093 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z599,(R Z4115 u48 48),Z599,Z599⟩,(R Z1479 u125 125),(R Z2328 u125 125),(R u128 (R u126 Z3305 126) 128)⟩,⟨Z863,(R (R Z1613 u64 64) u160 160),Z2560,Z3639⟩,⟨(R u6 Z1063 6),Z1847,(R Z2748 u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨Z163,Z3994,Z163,Z163⟩,(R u7 Z1116 7),(R u6 Z1921 6),Z2791⟩,⟨⟨Z474,Z4067,Z474,Z474⟩,Z1377,(R Z2169 u122 122),(R u121 Z3037 121)⟩,⟨⟨(R u70 Z668 70),Z4137,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u126 Z1517 126),(R u126 Z2374 126),Z3380⟩,⟨Z919,(R u97 Z1720 97),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4010,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R u7 Z1968 7),Z2815⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4084,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1395,Z2253,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u71 Z714 71),Z4157,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1541,Z2415,Z3446⟩,⟨(R (R Z975 u52 52) u148 148),(R Z1768 u33 33),Z2677,Z3907⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4031,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1263 u73 73) u81 81),Z2017,Z2846⟩,⟨⟨Z567,Z4102,Z567,Z567⟩,(R (R Z1449 u25 25) u157 157),(R (R Z2298 u41 41) u173 173),(R Z3263 u125 125)⟩,⟨Z778,Z1576,(R u128 Z2471 128),Z3521⟩,⟨Z1003,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2699,Z3943⟩⟩,⟨⟨⟨Z425,Z4050,Z425,Z425⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u121 (R u97 Z2104 97) 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z610,Z4119,Z610,Z610⟩,Z1483,(R (R Z2353 u48 48) u62 62),Z3317⟩,⟨Z884,Z1634,(R (R (R Z2566 u49 49) u58 58) u178 178),Z3645⟩,⟨(R u6 Z1074 6),Z1851,Z2753,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3983,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R u97 Z1883 97),Z2765⟩,⟨⟨Z437,(R Z4055 u48 48),Z437,Z437⟩,Z1354,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z4125,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1493,Z2360,Z3326⟩,⟨(R (R Z895 u66 66) u81 81),(R u97 (R u65 Z1679 65) 97),Z2583,Z3690⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3999 u48 48),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R u126 Z2797 126)⟩,⟨⟨Z484,Z4072,Z484,Z484⟩,Z1382,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3050⟩,⟨⟨(R u70 Z679 70),(R Z4143 u48 48),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u126 Z1523 126),Z2395,Z3388⟩,⟨Z933,(R u97 Z1727 97),Z2638,Z3823⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4017,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1178,(R u71 Z1988 71),Z2832⟩,⟨⟨Z529,Z4090,Z529,Z529⟩,Z1407,Z2261,(R u61 Z3225 61)⟩,⟨⟨(R u71 Z727 71),Z4164,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1560,Z2421,Z3488⟩,⟨Z986,Z1777,Z2682,Z3917⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4037,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2048,Z2854⟩,⟨⟨Z576,Z4107,Z576,Z576⟩,Z1465,Z2311,(R u128 Z3298 128)⟩,⟨Z845,Z1587,(R u121 Z2516 121),Z3602⟩,⟨Z1034,Z1833,Z2730,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3987,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R u97 Z1890 97),(R u126 Z2781 126)⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,Z1370,Z2158,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z648 6),Z4129,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1509,(R u126 Z2365 126),Z3352⟩,⟨Z900,Z1693,(R Z2591 u122 122),Z3743⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4003,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2808⟩,⟨⟨Z493,Z4077,Z493,Z493⟩,Z1387,Z2218,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u7 Z691 7),Z4148,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1534,(R Z2406 u48 48),Z3422⟩,⟨(R (R Z948 u67 67) u81 81),Z1736,Z2643,Z3866⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4023,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1191,(R u71 Z1999 71),Z2836⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4094 u48 48),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1415,Z2267,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z739,Z1564,Z2427,Z3496⟩,⟨Z995,(R u97 Z1786 97),Z2689,Z3925⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4041,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1312,Z2061,Z2859⟩,⟨⟨Z580,Z4112,Z580,Z580⟩,(R Z1476 u125 125),(R Z2325 u125 125),(R u128 (R u126 Z3302 126) 128)⟩,⟨Z856,(R (R Z1609 u64 64) u160 160),(R u121 (R u97 Z2528 97) 121),Z3613⟩,⟨(R (R Z1053 u69 69) u81 81),Z1841,Z2742,Z3961⟩⟩⟩,⟨⟨⟨⟨Z141,Z3991,Z141,Z141⟩,(R u70 Z1103 70),(R u6 Z1909 6),(R u126 Z2787 126)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4064,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1374,(R Z2166 u122 122),(R u121 Z3027 121)⟩,⟨⟨(R u70 Z661 70),Z4134,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,(R u126 Z2369 126),Z3375⟩,⟨Z907,Z1710,Z2613,Z3756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4007,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),Z1958,Z2812⟩,⟨⟨Z507,Z4081,Z507,Z507⟩,Z1392,Z2222,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u7 Z703 7),Z4153,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1538,Z2412,Z3441⟩,⟨Z954,Z1752,Z2674,Z3900⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4027,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1246 121),(R u71 Z2004 71),Z2843⟩,⟨⟨Z557,Z4098,Z557,Z557⟩,Z1426,Z2275,(R u128 Z3245 128)⟩,⟨Z771,Z1572,(R u128 Z2464 128),Z3505⟩,⟨Z1000,Z1800,Z2695,Z3933⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4047,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R Z1320 u122 122),(R u121 Z2096 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z601 u5 5),Z4116,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1480 u125 125),Z2329,(R u128 (R u126 Z3306 126) 128)⟩,⟨Z866,(R u128 Z1617 128),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3641⟩,⟨(R u6 Z1069 6),Z1848,(R Z2750 u125 125),Z3969⟩⟩⟩,⟨⟨⟨⟨Z164,Z3995,Z164,Z164⟩,(R u7 Z1120 7),(R u6 Z1923 6),Z2792⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,Z1378,Z2170,(R u121 Z3038 121)⟩,⟨⟨(R u70 Z670 70),Z4139,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1518,Z2377,Z3382⟩,⟨Z921,(R u97 Z1721 97),Z2621,Z3816⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4013,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1170,(R u7 Z1971 7),Z2817⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4085,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1402,Z2254,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R u71 Z717 71),Z4158,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1543,Z2416,Z3469⟩,⟨(R (R Z976 u52 52) u148 148),(R Z1769 u33 33),Z2678,Z3909⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4032,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1269,Z2023,Z2847⟩,⟨⟨Z568,Z4103,Z568,Z568⟩,Z1457,Z2303,(R u128 (R u126 Z3291 126) 128)⟩,⟨Z789,Z1578,(R u128 Z2473 128),Z3524⟩,⟨Z1004,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2700,Z3945⟩⟩,⟨⟨⟨Z428,Z4051,Z428,Z428⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u121 (R u97 Z2107 97) 121),(R u128 Z2890 128)⟩,⟨⟨Z616,Z4120,Z616,Z616⟩,Z1484,Z2356,Z3318⟩,⟨Z886,(R u97 (R u65 Z1670 65) 97),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3649⟩,⟨(R u6 Z1076 6),Z1852,Z2754,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3984,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),(R u97 Z1884 97),Z2766⟩,⟨⟨Z440,Z4056,Z440,Z440⟩,Z1355,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z633,Z4126,Z633,Z633⟩,(R Z1505 u62 62),(R u126 Z2361 126),Z3327⟩,⟨(R (R Z896 u66 66) u81 81),(R u97 (R u65 Z1681 65) 97),Z2586,Z3691⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4000 u48 48),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),(R u70 Z1940 70),Z2802⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,Z1384,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨Z682,(R Z4144 u48 48),Z682,Z682⟩,(R u126 Z1525 126),Z2399,Z3390⟩,⟨Z942,Z1730,Z2639,Z3825⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4018,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1181,(R u71 Z1993 71),Z2833⟩,⟨⟨Z532,Z4091,Z532,Z532⟩,Z1409,Z2262,(R u61 Z3226 61)⟩,⟨⟨(R u71 Z729 71),Z4166,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1561,Z2422,Z3489⟩,⟨Z988,Z1778,Z2683,Z3919⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4038,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z2049,Z2855⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,Z1466,Z2315,(R u128 Z3299 128)⟩,⟨Z847,Z1589,(R u121 Z2519 121),Z3603⟩,⟨Z1039,Z1835,Z2733,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3988,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),Z1892,(R u126 Z2784 126)⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,Z1371,Z2161,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z650 6),Z4131,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1510,Z2366,Z3353⟩,⟨Z902,Z1704,(R Z2592 u122 122),Z3746⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4004,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2809⟩,⟨⟨Z495,Z4078,Z495,Z495⟩,Z1388,Z2219,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u7 Z694 7),Z4149,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1535,Z2409,Z3424⟩,⟨(R (R Z950 u67 67) u81 81),(R Z1745 u66 66),Z2644,Z3867⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4024 u48 48),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1200,(R u71 Z2000 71),Z2838⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4095,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1418,Z2269,(R u128 Z3242 128)⟩,⟨Z745,Z1566,Z2430,Z3498⟩,⟨Z996,Z1789,Z2692,Z3927⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4043,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1317 u122 122),Z2062,Z2862⟩,⟨⟨Z587,Z4113,Z587,Z587⟩,(R Z1477 u125 125),(R Z2326 u125 125),(R u128 (R u126 Z3303 126) 128)⟩,⟨Z858,(R (R Z1610 u64 64) u160 160),(R u121 (R u97 Z2531 97) 121),Z3632⟩,⟨(R (R Z1055 u69 69) u81 81),Z1842,Z2745,(R Z3963 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3992,Z161,Z161⟩,Z1105,(R u6 Z1918 6),(R u126 Z2788 126)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4065,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1375,(R Z2167 u122 122),(R u121 Z3029 121)⟩,⟨⟨(R u70 Z664 70),Z4135,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 Z1514 126),(R u126 Z2371 126),Z3376⟩,⟨Z913,(R Z1715 u33 33),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4008,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1156 71),(R u7 Z1965 7),Z2813⟩,⟨⟨Z510,(R Z4082 u48 48),Z510,Z510⟩,Z1393,Z2250,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 Z704 7),Z4154,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1539,Z2413,Z3443⟩,⟨Z963,Z1754,Z2675,Z3903⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4028,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1249 121),Z2005,Z2844⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,Z1427,Z2276,(R u128 Z3246 128)⟩,⟨Z772,Z1573,(R u128 Z2467 128),Z3506⟩,⟨Z1001,Z1803,Z2697,Z3937⟩⟩,⟨⟨⟨Z421,Z4048,Z421,Z421⟩,(R Z1321 u122 122),(R u121 (R u97 Z2098 97) 121),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R Z602 u5 5),Z4117,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2334,(R u128 Z3310 128)⟩,⟨Z868,(R u128 Z1623 128),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3642⟩,⟨(R u6 Z1071 6),Z1849,(R Z2751 u125 125),Z3971⟩⟩⟩,⟨⟨⟨⟨Z187,Z3996,Z187,Z187⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R u126 Z2793 126)⟩,⟨⟨Z478,(R Z4069 u48 48),Z478,Z478⟩,Z1379,Z2188,(R u121 Z3039 121)⟩,⟨⟨(R u70 Z674 70),(R Z4140 u48 48),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1519,Z2382,Z3384⟩,⟨Z924,(R u97 Z1722 97),Z2625,Z3817⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4014,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1172,(R u7 Z1976 7),Z2819⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4086,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1403,Z2256,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨(R u71 Z721 71),Z4159,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1544,Z2418,Z3470⟩,⟨(R (R Z977 u52 52) u148 148),(R u97 Z1773 97),Z2679,Z3911⟩⟩,⟨⟨⟨Z315,Z4033,Z315,Z315⟩,Z1286,(R Z2033 u48 48),Z2849⟩,⟨⟨Z569,Z4104,Z569,Z569⟩,Z1459,Z2304,(R u128 (R u126 Z3292 126) 128)⟩,⟨Z790,Z1579,(R u128 Z2477 128),Z3525⟩,⟨(R Z1025 u5 5),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u61 Z2702 61),Z3947⟩⟩,⟨⟨⟨Z431,Z4052,Z431,Z431⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2117,(R u128 Z2896 128)⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,Z1486,Z2357,Z3319⟩,⟨Z889,(R u97 (R u65 Z1673 65) 97),Z2577,Z3651⟩,⟨(R u6 Z1077 6),(R (R Z1874 u5 5) u33 33),Z2756,Z3980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2132160 ok2132160)
