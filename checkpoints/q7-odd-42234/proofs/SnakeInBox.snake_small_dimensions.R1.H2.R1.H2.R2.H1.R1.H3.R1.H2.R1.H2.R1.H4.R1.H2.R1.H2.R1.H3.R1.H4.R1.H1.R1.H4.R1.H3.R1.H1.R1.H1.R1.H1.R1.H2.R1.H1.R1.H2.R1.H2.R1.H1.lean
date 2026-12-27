import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 25233924152) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1089543) (lf 55528357437477) (lf 55528357437477)) (lf 1482925) (lf 9224371956933029675162)) (node (node (lf 1187857) (lf 3211529) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 17046757502) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15235326147) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3424565) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849705) (lf 139650057355316) (lf 132503030849705) (lf 132503030849705)) (lf 6241755211) (lf 136905372803301)) (node (node (lf 14832345243) (lf 3539297) (lf 14832345243) (lf 14832345243)) (lf 828762948696850582) (lf 1531274456545771588) (lf 69826572574799))) (node (node (node (lf 73733) (lf 16846250203) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 14228168788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575607) (lf 6241820749)) (node (node (lf 5570224147) (lf 3195157) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 97926681115943859833552900) (lf 13134568226422339960868)) (node (node (lf 13745439023113) (lf 3408193) (lf 13745439023113) (lf 13745439023113)) (node (lf 11289650596080848748562) (lf 128655746220096) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 6375989319) (lf 131407546245347)) (node (node (lf 6375858207) (lf 3457387) (lf 6375858207) (lf 6375858207)) (lf 66524816023605) (lf 52232641470487) (lf 140203907735727))) (node (node (node (lf 1630343) (lf 141304358887647) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 17046741118) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588483047582) (lf 69825364451415)) (node (node (lf 46732801122323) (lf 3277083) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 105563317338136) (lf 7449485359) (lf 7449485359)) (lf 963883583311200390) (lf 57731273482279)) (node (node (lf 119309428072601) (lf 3162443) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363446580124630417428) (lf 131955757547606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7583965263) (lf 1941613)) (node (node (lf 35736342732825) (lf 3539313) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184567) (lf 972895731106496662) (lf 13577312605488510992432))) (node (node (node (lf 1417373) (lf 3162371) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 14228185172) (lf 101716168335525) (lf 101716168335525)) (lf 17248559289) (lf 6376103969)) (node (node (lf 6641530511650192507012) (lf 3408169) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477237857751433224) (lf 66528037642343)) (node (node (lf 120407060603027) (lf 3408215) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680295) (lf 16643981414) (lf 34638307680295) (lf 34638307680295)) (lf 6107586627) (lf 132507057873125)) (node (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9150449853405299277976) (lf 12765570287955625001034) (lf 9445818464106941382832)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956185273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 1187973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105565197271196) (lf 1810525)) (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 11275477032) (lf 129204227498147) (lf 129204227498147)) (lf 15235375299) (lf 15369789603)) (node (node (lf 118209782161559) (lf 3359031) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607917) (lf 119858981978166) (lf 132504104607917) (lf 132504104607917)) (lf 6241755205) (lf 136355549880548)) (node (node (lf 1286293) (lf 3457381) (lf 1286293) (lf 1286293)) (lf 35737953558581) (lf 1531274456545656852) (lf 61030076833839))) (node (node (node (lf 1122437) (lf 3113068) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 14630821978) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 14832795804)) (node (node (lf 12013707411) (lf 3211543) (lf 12013707411) (lf 12013707411)) (node (lf 1417387) (lf 1187942) (lf 1417387) (lf 1417387)) (lf 1026937276495052932) (lf 130307497681093)) (node (node (lf 31338296188949) (lf 3522881) (lf 31338296188949) (lf 31338296188949)) (node (lf 12148170899) (lf 117661971955796) (lf 12148170899) (lf 12148170899)) (lf 14966989007) (lf 130307900334251)) (node (node (lf 10671579287) (lf 3162479) (lf 10671579287) (lf 10671579287)) (lf 35737953443865) (lf 1540278906820018198) (lf 1144046262788374702))) (node (node (node (lf 6198790635083801870468) (lf 1153061709118554334) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819750800901554310) (lf 1187975) (lf 819750800901554310) (lf 819750800901554310)) (lf 35737953509409) (lf 69825364418591)) (node (node (lf 46732801187861) (lf 3244321) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 125354526933016) (lf 7449468967) (lf 7449468967)) (lf 5436399685) (lf 61029808136231)) (node (node (lf 7969822186296669536392) (lf 3342667) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 14630568026) (lf 99517816152213) (lf 99517816152213)) (lf 7583965261) (lf 7315742821)) (node (node (lf 87045020344130017658339344) (lf 3473779) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288703145) (lf 119311441764505) (lf 13577312604388730732592))) (node (node (node (lf 647185) (lf 3227907) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 14630838362) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933327044768) (lf 193520355475488)) (node (node (lf 1237015) (lf 3522857) (lf 1237015) (lf 1237015)) (node (lf 62126769446959) (lf 136350717116456) (lf 62126769446959) (lf 62126769446959)) (lf 58829979607107) (lf 66527500754985)) (node (node (lf 14698143899) (lf 3539287) (lf 14698143899) (lf 14698143899)) (node (lf 93694038668630720082395158) (lf 139653681234026) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14698586323) (lf 131957302051044)) (node (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 2056383) (lf 12765570287405265141786) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 140754200363192) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 11275378728) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 6241869909)) (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (node (lf 15772016811) (lf 12215001142) (lf 15772016811) (lf 15772016811)) (lf 6778560579) (lf 1876069)) (node (node (lf 118209782210711) (lf 3506487) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497320592) (lf 131953610063926) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1695823) (lf 1925227)) (node (node (lf 2214846491) (lf 3408231) (lf 2214846491) (lf 2214846491)) (lf 35737953558569) (lf 119311307415701) (lf 69826438291503))) (node (node (node (lf 1105927) (lf 2089087) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 1089638) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117023) (lf 8523604059)) (node (node (lf 14161207443) (lf 3375385) (lf 14161207443) (lf 14161207443)) (node (lf 15906250925) (lf 16107315312) (lf 15906250925) (lf 15906250925)) (lf 6912794691) (lf 130307766132901)) (node (node (lf 10330428896601853558792) (lf 3162439) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466531) (lf 128657088397396) (lf 1466531) (lf 1466531)) (lf 16040714443) (lf 131407411765419)) (node (node (lf 14966579351) (lf 3309935) (lf 14966579351) (lf 14966579351)) (lf 94300641436780481776877592) (lf 119311441748119) (lf 1974385))) (node (node (node (lf 368657) (lf 1148555359906676926) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 11275395112) (lf 26940786647049) (lf 26940786647049)) (lf 1441187619047604256) (lf 140202699612367)) (node (node (lf 86321931657363) (lf 3178789) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 136349643374616) (lf 12819243183) (lf 12819243183)) (lf 5436399625) (lf 13208337187768711561254)) (node (node (lf 17044376608787) (lf 3342675) (lf 17044376608787) (lf 17044376608787)) (node (lf 12148056213) (lf 139652607492186) (lf 12148056213) (lf 12148056213)) (lf 1728595) (lf 7584194661)) (node (node (lf 864779649745649808) (lf 3408249) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614280857) (lf 119311374647448) (lf 141303419363561))) (node (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 1106022) (lf 128104984289417) (lf 128104984289417)) (lf 5570601027) (lf 1859683)) (node (node (lf 47830836387863) (lf 3309867) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446953) (lf 116560312827956) (lf 62126769446953) (lf 62126769446953)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 2214830107) (lf 3490139) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835849238) (lf 14430134467) (lf 1957999)) (node (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 12819259563) (lf 122610379350171) (lf 2056371)))) (node (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 12214902838) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 761941)) (node (node (lf 3422724115) (lf 3260687) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 14228267092) (lf 3288703019) (lf 3288703019)) (lf 5704884293) (lf 59930162274341)) (node (node (lf 7896026205551489900678) (lf 3277119) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187619) (lf 117660629778496) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 4228112411) (lf 3539303) (lf 4228112411) (lf 4228112411)) (lf 66524279136297) (lf 972894631594852500) (lf 140203907735787))) (node (node (node (lf 581639) (lf 210015244501054) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 16107217008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17114325167) (lf 6376054815)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 17046839422) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 1044961022799544484)) (node (node (lf 119307280507029) (lf 3424585) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 119861129461846) (lf 29140480991253) (lf 29140480991253)) (lf 8781650092566125297862) (lf 8781713157805590528170)) (node (node (lf 2214846493) (lf 3441009) (lf 2214846493) (lf 2214846493)) (lf 101717107974297) (lf 122609976631447) (lf 62129856913489))) (node (node (node (lf 1286289) (lf 141303956250817) (lf 1286289) (lf 1286289)) (node (lf 89464347790445215167578120) (lf 12214919222) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 17248559295) (lf 1004422578034032798)) (node (node (lf 117110136283283) (lf 3211559) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 105564391079976) (lf 16040452267) (lf 16040452267)) (lf 1477224662940811272) (lf 62129454243941)) (node (node (lf 87421711769747) (lf 3473749) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772796951) (lf 136354743648356) (lf 31339772796951) (lf 31339772796951)) (lf 5704933395) (lf 7584194605)) (node (node (lf 2885984291) (lf 3506553) (lf 2885984291) (lf 2885984291)) (lf 136901614182553) (lf 1794139) (lf 9445818464107210014928))) (node (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 16107233392) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97322144410151951708749891) (lf 6778806307)) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645356941328) (lf 12080431156) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 119860593516738) (lf 8121098345)) (node (node (lf 6241361941) (lf 3440993) (lf 6241361941) (lf 6241361941)) (lf 100617327796375) (lf 8043744303020015894674) (lf 62129856929839)) (node (node (lf 29139809902627) (lf 3506559) (lf 29139809902627) (lf 29139809902627)) (lf 1126004372394033306) (lf 122610245001371) (lf 137454121795762))))) (node (node (node (node (node (lf 286739) (lf 206716307046456) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1106053) (lf 55528894308389) (lf 55528894308389)) (lf 1482909) (lf 9224371956933029609626)) (node (node (lf 139273) (lf 3227913) (lf 139273) (lf 139273)) (node (lf 1342130966160048171) (lf 10200743953) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 13624729795) (lf 7181459491)) (node (node (lf 118207768879251) (lf 3473717) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607919) (lf 105565330604086) (lf 132504104607919) (lf 132504104607919)) (lf 7315497035) (lf 132506789388457)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 855785096552431766) (lf 1531274456545771540) (lf 69826572574767))) (node (node (node (lf 172037) (lf 2056427) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 14362001413) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575599) (lf 6241820701)) (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 15301640209) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 130307766132963)) (node (node (lf 18143619768329) (lf 3440961) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 131954281152576) (lf 12282405043) (lf 12282405043)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 10805829783) (lf 3195245) (lf 10805829783) (lf 10805829783)) (lf 31339638497305) (lf 52232641372183) (lf 140203773485263))) (node (node (node (lf 1122313) (lf 141304358887615) (lf 1122313) (lf 1122313)) (node (lf 783718705347707014) (lf 139271) (lf 783718705347707014) (lf 783718705347707014)) (lf 1581121) (lf 69825364451407)) (node (node (lf 29139004497941) (lf 3490077) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (lf 113263053914246) (lf 61029942616135)) (node (node (lf 6789122479188201341064) (lf 3195211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387137825643986964) (lf 136353804124246) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7583965263) (lf 62129722712165)) (node (node (lf 2214830105) (lf 3359091) (lf 2214830105) (lf 2214830105)) (lf 101717107875993) (lf 999917878962077846) (lf 111225344864161882050265136))) (node (node (node (lf 94568470151300) (lf 3187075) (lf 94568470151300) (lf 94568470151300)) (node (lf 128104447402149) (lf 14362001415) (lf 128104447402149) (lf 128104447402149)) (lf 17248559281) (lf 6376005665)) (node (node (lf 7822122132367603810436) (lf 3424553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 11275124776) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 7584161895)) (node (node (lf 14698127515) (lf 3424599) (lf 14698127515) (lf 14698127515)) (node (lf 34638307680279) (lf 17046683750) (lf 34638307680279) (lf 34638307680279)) (lf 6107586579) (lf 132507057873069)) (node (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 1564851) (lf 12765570287955625000986) (lf 9445818463007429755056)))) (node (node (node (node (lf 1204357) (lf 141303956054201) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 10200743941) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1564735) (lf 6241869909)) (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (node (lf 15772000427) (lf 12080021521) (lf 15772000427) (lf 15772000427)) (lf 8338874188302428700867) (lf 15772442819)) (node (node (lf 100615985488019) (lf 3408183) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607913) (lf 125356540198966) (lf 132504104607913) (lf 132504104607913)) (lf 7315497029) (lf 131957033566376)) (node (node (lf 14832345237) (lf 3506533) (lf 14832345237) (lf 14832345237)) (lf 31339772813353) (lf 119311307530437) (lf 69826438324303))) (node (node (node (lf 1220741) (lf 3113052) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 15301640197) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 1826911)) (node (node (lf 14161191059) (lf 3227927) (lf 14161191059) (lf 14161191059)) (node (lf 15906218155) (lf 15704342545) (lf 15906218155) (lf 15906218155)) (lf 125358554259588) (lf 130307497681061)) (node (node (lf 84626873552489231146975240) (lf 3547567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1499315) (lf 119860995244116) (lf 1499315) (lf 1499315)) (lf 16040730831) (lf 130307900137643)) (node (node (lf 12819095707) (lf 3211631) (lf 12819095707) (lf 12819095707)) (lf 66524816023593) (lf 1540282755446259734) (lf 1080995317913600174))) (node (node (node (lf 684626317392527492) (lf 1153061709118554302) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1384489) (lf 10200743943) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 122610245099727)) (node (node (lf 83417800140907063963435012) (lf 3277089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 10201382936) (lf 7449600047) (lf 7449600047)) (lf 7047012421) (lf 13208364209916567371846)) (node (node (lf 7969822190145161576584) (lf 3490125) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622757) (lf 128657491050586) (lf 12416622757) (lf 12416622757)) (lf 925777) (lf 59930565189677)) (node (node (lf 106113677910169) (lf 3506547) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184565) (lf 136903762043033) (lf 132507192107241))) (node (node (node (lf 9961593105864873607174) (lf 3260675) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 15301640199) (lf 128104447402121) (lf 128104447402121)) (lf 1597507) (lf 1585318752055590944)) (node (node (lf 30238247673875) (lf 3162411) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416605737) (lf 139649252048936) (lf 35737416605737) (lf 35737416605737)) (lf 12175256455500821782594) (lf 7047274537)) (node (node (lf 14698111123) (lf 3359067) (lf 14698111123) (lf 14698111123)) (node (lf 11437260579666835947558) (lf 136355548954736) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14295916739) (lf 131957302050988)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 1466539) (lf 122610379350227) (lf 203416228479026)))) (node (node (node (node (lf 1335431) (lf 140754200232120) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 12080021509) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 51133398294557)) (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 15771984035) (lf 12885426193) (lf 15771984035) (lf 15771984035)) (lf 46734412128323) (lf 59930162520101)) (node (node (lf 6715326495144419672198) (lf 3522871) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827363070096) (lf 136351656640566) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5436465227) (lf 61030211084363)) (node (node (lf 2214846487) (lf 3424615) (lf 2214846487) (lf 2214846487)) (lf 35737953558553) (lf 121510330671253) (lf 110620845065368920025317422))) (node (node (node (lf 73735) (lf 69826438225983) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 15704342533) (lf 56628540137507) (lf 56628540137507)) (lf 12819292335) (lf 6376087583)) (node (node (lf 12013756563) (lf 3408153) (lf 12013756563) (lf 12013756563)) (node (lf 1417381) (lf 16643981329) (lf 1417381) (lf 1417381)) (lf 5839118407) (lf 128108474179749)) (node (node (lf 10330428900450345598984) (lf 3342663) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466515) (lf 131955623329876) (lf 1466515) (lf 1466515)) (lf 14966972615) (lf 129207851638955)) (node (node (lf 14966841503) (lf 3342703) (lf 14966841503) (lf 14966841503)) (lf 94300641405253634983526424) (lf 122610110881991) (lf 62129856946281))) (node (node (node (lf 630801) (lf 141304358969585) (lf 630801) (lf 630801)) (node (lf 57727649128457) (lf 12080021511) (lf 57727649128457) (lf 57727649128457)) (lf 11806208975238511067168) (lf 140202699612319)) (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 139648178307096) (lf 16040468655) (lf 16040468655)) (lf 7047094341) (lf 13208364209916567142438)) (node (node (lf 50029859676187) (lf 3375445) (lf 50029859676187) (lf 50029859676187)) (node (lf 828761849185206420) (lf 15301656676) (lf 828761849185206420) (lf 828761849185206420)) (lf 5839167571) (lf 62129722662989)) (node (node (lf 864779649611399312) (lf 3424633) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115288604825) (lf 1117012018962530456) (lf 132507192074417))) (node (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 15704342535) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 6913040483)) (node (node (lf 47832447000599) (lf 3178801) (lf 47832447000599) (lf 47832447000599)) (node (lf 91880723694654925561987088) (lf 117659824472116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509461699) (lf 8121032805)) (node (node (lf 1946378261) (lf 3318163) (lf 1946378261) (lf 1946378261)) (lf 11437260579116744491030) (lf 14430134419) (lf 62129856929895)) (node (node (lf 15235113123) (lf 3408255) (lf 15235113123) (lf 15235113123)) (lf 12819259547) (lf 121510733439131) (lf 1859795)))) (node (node (node (node (lf 1597603) (lf 17114816747) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 12885426181) (lf 125906229469349) (lf 125906229469349)) (lf 11732417495893667069982) (lf 6241820701)) (node (node (lf 5570207763) (lf 3293455) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 14362001425) (lf 3020251173) (lf 3020251173)) (lf 6778626117) (lf 13134568226422340206660)) (node (node (lf 7896026205551422750854) (lf 3309887) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 119859653066816) (lf 3557187603) (lf 3557187603)) (lf 5302214727) (lf 13355938164705535279146)) (node (node (lf 6375596059) (lf 3359083) (lf 6375596059) (lf 6375596059)) (lf 66524279136281) (lf 990909030104334484) (lf 132507192090831))) (node (node (node (lf 1122439) (lf 1720444884026638398) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 16643981317) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 8523604047)) (node (node (lf 29138736029715) (lf 3522841) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 92369177608216) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 1062975421309026468)) (node (node (lf 119309428007063) (lf 3457353) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339638464533) (lf 125358687682646) (lf 31339638464533) (lf 31339638464533)) (lf 1712209) (lf 9224444023324234301610)) (node (node (lf 35736342749209) (lf 3457393) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297269) (lf 122609976533143) (lf 62129856716849))) (node (node (node (lf 1417361) (lf 141304291852480) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 12885426183) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744825) (lf 1144036915530023070)) (node (node (lf 117108525703317) (lf 3227943) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 116559507521576) (lf 12819226791) (lf 12819226791)) (lf 12101532530699875680264) (lf 66527500755045)) (node (node (lf 10671595675) (lf 3490133) (lf 10671595675) (lf 10671595675)) (node (lf 34638441930791) (lf 139653278580836) (lf 34638441930791) (lf 34638441930791)) (lf 6107619411) (lf 7315693645)) (node (node (lf 6644080675) (lf 3539321) (lf 6644080675) (lf 6644080675)) (lf 7084382990303170461848) (lf 52233044189259) (lf 9445818464107210014896))) (node (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 16643981319) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 7181492323)) (node (node (lf 84023517438318590189256710) (lf 3277107) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 128654940913716) (lf 97318524526761) (lf 97318524526761)) (lf 128656686538946) (lf 66528037642281)) (node (node (lf 10478164982626875818004) (lf 3473761) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105015642742935) (lf 1744981) (lf 69826572574823)) (node (node (lf 55528088969251) (lf 3539327) (lf 55528088969251) (lf 55528088969251)) (lf 1581237) (lf 120410684874907) (lf 2039929))))) (node (node (node (node (node (lf 548883) (lf 206716307046456) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1187845) (lf 55528894341157) (lf 55528894341157)) (lf 12953493677) (lf 9224362949183415074970)) (node (node (lf 270353) (lf 3293449) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 10201735192) (lf 129204361732267) (lf 129204361732267)) (lf 15235342531) (lf 15772459235)) (node (node (lf 100615985504407) (lf 3506485) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766697) (lf 116560447045686) (lf 106114751766697) (lf 106114751766697)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 1319069) (lf 3391845) (lf 1319069) (lf 1319069)) (lf 855784546461073558) (lf 1531270608053633044) (lf 69826438324327))) (node (node (node (lf 303109) (lf 2056411) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 14362386518) (lf 1368103) (lf 1368103)) (lf 12953575583) (lf 121510733455517)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 116561454579844) (lf 128108474425541)) (node (node (lf 31338296188951) (lf 3473729) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482931) (lf 136352327729216) (lf 1482931) (lf 1482931)) (lf 7449862223) (lf 131407546245291)) (node (node (lf 12819112095) (lf 3309933) (lf 12819112095) (lf 12819112095)) (lf 66524279119913) (lf 1540282755446358086) (lf 140203773485231))) (node (node (node (lf 2751668233) (lf 141304358756543) (lf 2751668233) (lf 2751668233)) (node (lf 819747502366670982) (lf 1187847) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356228129) (lf 69825364451359)) (node (node (lf 46731190542357) (lf 3178785) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 117657945423896) (lf 4228243499) (lf 4228243499)) (lf 117661100425350) (lf 61029808365639)) (node (node (lf 7969714099905612644488) (lf 3244363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387139475112755220) (lf 139652339056726) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 663629) (lf 7584194667)) (node (node (lf 4362346525) (lf 3391859) (lf 4362346525) (lf 4362346525)) (lf 136901614297257) (lf 999917328870719638) (lf 13577312605488510795824))) (node (node (node (lf 253969) (lf 3195139) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 14362402902) (lf 101716705222823) (lf 101716705222823)) (lf 17248559265) (lf 6241787937)) (node (node (lf 7822230220957683957892) (lf 3457321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 128654135607336) (lf 35737416622121) (lf 35737416622121)) (lf 58829979623499) (lf 62129454243881)) (node (node (lf 10671579283) (lf 3473751) (lf 10671579283) (lf 10671579283)) (node (lf 30239992635415) (lf 131957099724906) (lf 30239992635415) (lf 30239992635415)) (lf 102157552558725185994768402) (lf 130307900350637)) (node (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 1564843) (lf 12765570287955624935450) (lf 811091)))) (node (node (node (node (lf 1335429) (lf 136904835801273) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 10201636888) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 6241869901)) (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (node (lf 11745452195) (lf 12080783412) (lf 11745452195) (lf 11745452195)) (lf 1613893) (lf 15772442787)) (node (node (lf 118208171532435) (lf 3424567) (lf 118208171532435) (lf 118208171532435)) (node (lf 7084346957107568115856) (lf 12214648886) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315628109) (lf 136355080077480)) (node (node (lf 1810589) (lf 3539301) (lf 1810589) (lf 1810589)) (lf 31339772813337) (lf 121510599237829) (lf 69826438324271))) (node (node (node (lf 1351813) (lf 25502253148) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 15301910628) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 6376087639)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 125909316706469)) (node (node (lf 10330320810210796666888) (lf 3391811) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12282388643) (lf 125358553464916) (lf 12282388643) (lf 12282388643)) (lf 13893198023) (lf 131407411962059)) (node (node (lf 14966579355) (lf 3244399) (lf 14966579355) (lf 14966579355)) (lf 66524816023577) (lf 12617996332616565440534) (lf 1144046262788145326))) (node (node (node (lf 756683911430455428) (lf 1153061709118423230) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663461) (lf 10201653272) (lf 26940786663461) (lf 26940786663461)) (lf 1441187619047669808) (lf 140202699612375)) (node (node (lf 83418980732527781374738436) (lf 3359011) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 128653061865496) (lf 11879702699) (lf 11879702699)) (lf 4765294601) (lf 13208364209916567371814)) (node (node (lf 7969822190145161560200) (lf 3162451) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622741) (lf 131956025983066) (lf 12416622741) (lf 12416622741)) (lf 14027440272) (lf 7315742797)) (node (node (lf 106113677893785) (lf 3252619) (lf 106113677893785) (lf 106113677893785)) (lf 101716973658265) (lf 136903762026649) (lf 141303419363565))) (node (node (node (lf 1302673) (lf 3293443) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 15301927012) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 193520355377184)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695672361) (lf 100067638165556) (lf 62125695672361) (lf 62125695672361)) (lf 12175328513094859710530) (lf 66528037642341)) (node (node (lf 981871590655615122) (lf 3391835) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 139654083887216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14295916691) (lf 130307833233580)) (node (node (lf 12013854883) (lf 3539325) (lf 12013854883) (lf 12013854883)) (lf 1466523) (lf 122610379350219) (lf 2056419)))) (node (node (node (node (lf 1597575) (lf 136904768684216) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 12080685108) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 6241869853)) (node (node (lf 1543675923) (lf 3211535) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 12886089792) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 59930430971941)) (node (node (lf 7895918115861830975622) (lf 3178809) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (lf 5436465223) (lf 59930565173323)) (node (node (lf 4228128799) (lf 3457383) (lf 4228128799) (lf 4228128799)) (lf 66524816023607) (lf 990910679573217476) (lf 110621361578709332567638062))) (node (node (node (lf 188423) (lf 210015244632158) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 15704563818) (lf 56628540203047) (lf 56628540203047)) (lf 12819292319) (lf 6376054863)) (node (node (lf 14161240211) (lf 3424537) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 16644186232) (lf 15906218149) (lf 15906218149)) (lf 6912860231) (lf 1062977070778040516)) (node (node (lf 10330428900450345582600) (lf 3375433) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (lf 16040714439) (lf 9224444023324234498250)) (node (node (lf 8191210140627843104918) (lf 3375473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719541) (lf 122610110881943) (lf 62129856946257))) (node (node (node (lf 630829) (lf 141304358969537) (lf 630829) (lf 630829)) (node (lf 89462576903014139050622984) (lf 12080701492) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1441187618644951072) (lf 140202699579599)) (node (node (lf 117108257235091) (lf 3309861) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 98967321215016) (lf 11745452199) (lf 11745452199)) (lf 5436383241) (lf 13208364209366475784230)) (node (node (lf 50029725442067) (lf 3391829) (lf 50029725442067) (lf 50029725442067)) (node (lf 1499191) (lf 128658162139236) (lf 1499191) (lf 1499191)) (lf 6107603027) (lf 62129722662957)) (node (node (lf 1335331) (lf 3449251) (lf 1335331) (lf 1335331)) (lf 136902151184553) (lf 136354006220952) (lf 141303419347177))) (node (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 15704580202) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 7181475939)) (node (node (lf 47832446984211) (lf 3211569) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494582086001678942224) (lf 119858847760436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 66527500738601)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 14698569923) (lf 69826572574827)) (node (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819194011) (lf 121510733373595) (lf 1859763)))) (node (node (node (node (lf 873787397950718084) (lf 17114816731) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 12885991488) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719620923834398) (lf 761933)) (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 14362484822) (lf 7315234859) (lf 7315234859)) (lf 6778691653) (lf 13134568226422340206628)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 125357211287616) (lf 3691405347) (lf 3691405347)) (lf 6375989323) (lf 13355929156955920744490)) (node (node (lf 4228112407) (lf 3391851) (lf 4228112407) (lf 4228112407)) (lf 35737953542185) (lf 990910679573102740) (lf 132507192090799))) (node (node (node (lf 1237127) (lf 141304358985951) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 16644087928) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 8523603999)) (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 98966247473176) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 1062977070777794724)) (node (node (lf 119307280490633) (lf 3490121) (lf 119307280490633) (lf 119307280490633)) (node (lf 1387139475112869924) (lf 14362132566) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 5436465229) (lf 9224435015574619766954)) (node (node (lf 2214846489) (lf 3482023) (lf 2214846489) (lf 2214846489)) (lf 106115288719529) (lf 999917878962176198) (lf 62129454063665))) (node (node (node (lf 1286277) (lf 141304291786944) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582280) (lf 12886007872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197744801) (lf 1144036915261587614)) (node (node (lf 117110136316053) (lf 3309863) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 117659019165736) (lf 16040452263) (lf 16040452263)) (lf 1477237857080344584) (lf 7047274597)) (node (node (lf 120407194837147) (lf 3539285) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638441930775) (lf 15704342630) (lf 34638441930775) (lf 34638441930775)) (lf 5839151171) (lf 7315693613)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (lf 9150449853405433594024) (lf 51133398278219) (lf 8892402629997261095088))) (node (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 16644104312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 6913024067)) (node (node (lf 84023517546404981246148614) (lf 3375413) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 128657491869899) (lf 7584161833)) (node (node (lf 10537361557) (lf 3490145) (lf 10537361557) (lf 10537361557)) (lf 855785096552530086) (lf 51132995624981) (lf 62129856897103)) (node (node (lf 55528894275619) (lf 57349) (lf 55528894275619) (lf 55528894275619)) (lf 1581229) (lf 9224371956933029675210) (lf 25233924200))))) (node (node (node (node (node (lf 548899) (lf 141303956185305) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 1089553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953493661) (lf 9224371956382669815962)) (node (node (lf 401425) (lf 3178765) (lf 401425) (lf 401425)) (node (lf 11611234467) (lf 11274616849) (lf 11611234467) (lf 11611234467)) (lf 14161633475) (lf 15369789635)) (node (node (lf 118208171548823) (lf 3522869) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 117659958689846) (lf 132503030833321) (lf 132503030833321)) (lf 7315529805) (lf 136905372803241)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 12544200348022960848916) (lf 61030076833871))) (node (node (node (lf 565253) (lf 25502253148) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 14630469637) (lf 30239321546787) (lf 30239321546787)) (lf 17114341567) (lf 14832844956)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 835601) (lf 11611234469) (lf 11611234469)) (lf 125357547602052) (lf 128108474425509)) (node (node (lf 18143619751945) (lf 3506497) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170915) (lf 139650862661696) (lf 12148170915) (lf 12148170915)) (lf 14027448523) (lf 130307900334283)) (node (node (lf 14966595743) (lf 3342701) (lf 14966595743) (lf 14966595743)) (lf 66524279119897) (lf 1540282755446358038) (lf 1144046262788374734))) (node (node (node (lf 79790579942186610048679940) (lf 140204578693311) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 819750800968704134) (lf 1105937) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356162593) (lf 69825364418639)) (node (node (lf 46732801155093) (lf 3211553) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 119856968712216) (lf 4228243495) (lf 4228243495)) (lf 117661570228358) (lf 61029808365607)) (node (node (lf 7969822190145161576596) (lf 3293515) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740197) (lf 125358956118106) (lf 101716973740197) (lf 101716973740197)) (lf 7583965261) (lf 62129722712109)) (node (node (lf 4362346521) (lf 3424627) (lf 4362346521) (lf 4362346521)) (lf 136901614297241) (lf 136903762043093) (lf 13577312605488242360368))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 14630469639) (lf 128104984289447) (lf 128104984289447)) (lf 141300197630113) (lf 193520355475536)) (node (node (lf 7822230220957885309060) (lf 3506473) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 131952670539816) (lf 62125695688745) (lf 62125695688745)) (lf 58829979639883) (lf 8121032807)) (node (node (lf 120407194820755) (lf 3490135) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (lf 14430150867) (lf 132507057823917)) (node (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 1564827) (lf 12765561280206010400794) (lf 811059)))) (node (node (node (node (lf 1597573) (lf 140754200363224) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 11274616837) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211743) (lf 761947)) (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 5704818755) (lf 1053967672365564066)) (node (node (lf 118209782145171) (lf 3473719) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 128655075131446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 100344827939109294114947140) (lf 136355549880488)) (node (node (lf 1302559) (lf 3359079) (lf 1302559) (lf 1302559)) (lf 66524279136309) (lf 121510599237781) (lf 69826438291535))) (node (node (node (lf 1613957) (lf 25502253148) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 835589) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 6376087631)) (node (node (lf 12013723795) (lf 3293463) (lf 12013723795) (lf 12013723795)) (node (lf 1450157) (lf 16107044881) (lf 1450157) (lf 1450157)) (lf 5839052867) (lf 130307766132933)) (node (node (lf 10330428900450345598996) (lf 3178821) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12282388627) (lf 14227914836) (lf 12282388627) (lf 12282388627)) (lf 14966972619) (lf 131407411962027)) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (lf 66524279021593) (lf 122610110882003) (lf 1144045712696787118))) (node (node (node (lf 237585) (lf 1153061708313116862) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 11274616839) (lf 26940786663433) (lf 26940786663433)) (lf 1441187619047669792) (lf 122610245099679)) (node (node (lf 83418980840616371454885892) (lf 3522851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 131951596797976) (lf 11879702695) (lf 11879702695)) (lf 7047094343) (lf 108202919607636519910162470)) (node (node (lf 1269787) (lf 3227987) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 136354072559706) (lf 101716973625493) (lf 101716973625493)) (lf 16107839632) (lf 7315742765)) (node (node (lf 725166411895472272) (lf 3375481) (lf 725166411895472272) (lf 725166411895472272)) (lf 136901614280873) (lf 136354006221012) (lf 132507192107185))) (node (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 835591) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 193520221159456)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446957) (lf 105565196386356) (lf 62126769446957) (lf 62126769446957)) (lf 12175328519692063703115) (lf 7584161893)) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (node (lf 11437233557518980268054) (lf 139654620758136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14698602707) (lf 131957302001836)) (node (node (lf 15235080355) (lf 3359103) (lf 15235080355) (lf 15235080355)) (lf 1400987) (lf 138003676373211) (lf 2056403)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 12214255621) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 6241820749)) (node (node (lf 1812111379) (lf 3244303) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 57731139018789)) (node (node (lf 7896026202252887867526) (lf 3162431) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (lf 6376005711) (lf 13355938164705535475786)) (node (node (lf 6375612447) (lf 3506535) (lf 6375612447) (lf 6375612447)) (lf 31339772715033) (lf 990910679573217428) (lf 110621361574202983892762670))) (node (node (node (lf 319495) (lf 210015244632126) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 16107044869) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17114325175) (lf 8523604055)) (node (node (lf 7748434236364146507923) (lf 3473689) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1941677) (lf 17046683665) (lf 1941677) (lf 1941677)) (lf 6912925767) (lf 1062977070778040484)) (node (node (lf 101715094462613) (lf 3408201) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579221) (lf 139652204838996) (lf 31339638579221) (lf 31339638579221)) (lf 16040845519) (lf 9224444023324234498218)) (node (node (lf 1318945) (lf 3408241) (lf 1318945) (lf 1318945)) (lf 101717107974313) (lf 119311441649815) (lf 62129856946225))) (node (node (node (lf 9887797121271134814212) (lf 141304358904001) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 12214255623) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12953575609) (lf 140202699579551)) (node (node (lf 117108525670547) (lf 3162407) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 100066832859176) (lf 12819226795) (lf 12819226795)) (lf 1477237857751449668) (lf 1908841)) (node (node (lf 1270031589472165906) (lf 3424597) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 34638441930803) (lf 131956697071716) (lf 34638441930803) (lf 34638441930803)) (lf 5704933443) (lf 7584194637)) (node (node (lf 2617548835) (lf 3473785) (lf 2617548835) (lf 2617548835)) (lf 136902151184537) (lf 136354006204568) (lf 141303419347121))) (node (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 16107044871) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 6778806339)) (node (node (lf 47832447049751) (lf 3244337) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494649641645491191824) (lf 125356405981236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129207314768067) (lf 7047258153)) (node (node (lf 6241394717) (lf 3408225) (lf 6241394717) (lf 6241394717)) (lf 105015642841255) (lf 14698569875) (lf 62129856929871)) (node (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 12013887643) (lf 122610245066955) (lf 1728691)))) (node (node (node (node (lf 1089541) (lf 2089211) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 14227767301) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732696719070564040734) (lf 761885)) (node (node (lf 3422740499) (lf 3178773) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 14630469649) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 13134550210374361710628)) (node (node (lf 18143619768341) (lf 3375425) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 12885737536) (lf 3691405331) (lf 3691405331)) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 6375596055) (lf 3441003) (lf 6375596055) (lf 6375596055)) (lf 35737953542169) (lf 1761367) (lf 140203907735759))) (node (node (node (lf 1368199) (lf 141304358985919) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 17046683653) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 52232909938767)) (node (node (lf 29139004465171) (lf 3244315) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 100065759117336) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 61029942616163)) (node (node (lf 119309428007061) (lf 3539273) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387139475112869908) (lf 128657222615126) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 663631) (lf 9224444022773874507946)) (node (node (lf 4362346527) (lf 3506545) (lf 4362346527) (lf 4362346527)) (lf 106115288719513) (lf 999917878962176150) (lf 13577312605488510992464))) (node (node (node (lf 1417349) (lf 141303889133760) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678565896) (lf 14227767303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12953526449) (lf 6376104017)) (node (node (lf 117110136348821) (lf 3375401) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 119858042454056) (lf 16040583343) (lf 16040583343)) (lf 1477237857751449608) (lf 57731273498665)) (node (node (lf 10537361555) (lf 3359063) (lf 10537361555) (lf 10537361555)) (node (lf 31339772698647) (lf 16107044966) (lf 31339772698647) (lf 31339772698647)) (lf 5839151123) (lf 110016382146554406048989228)) (node (node (lf 3422871587) (lf 3219847) (lf 3422871587) (lf 3422871587)) (lf 9150449853405433594008) (lf 52232909905995) (lf 9445818464107209818288))) (node (node (node (lf 927837191354318982) (lf 3178761) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 6913024035)) (node (node (lf 84023517546408279781031942) (lf 3391797) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 5167996997) (lf 8121032745)) (node (node (lf 1286299) (lf 3514795) (lf 1286299) (lf 1286299)) (lf 855785096552530070) (lf 46734814781461) (lf 62129856897071)) (node (node (lf 29140078370853) (lf 1105925) (lf 29140078370853) (lf 29140078370853)) (lf 1581213) (lf 8191345281055680184474) (lf 206716307046456))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ac3188d4f0b8935ce01380230042152c6b98a1f0c3216244aa8873126e25dc26c8667095a18ac2e14d738a96009c0108567181a170431584ad09b2335449a4d7190421fe26b7c317068135b66b38a1e99c3008c01081c719c204d26b5c54b09c135a601380230042359e0e38135116621cc4aa8c989acb0eec40a4d63838e04d2697cd2f189935860b583f89abf1a145194d5d84b623a643d88e89ab71e3c41a4d5993aa238a6abcd4f0b7d35561a28d539a7e20aa673cce71991354631d883a9a9f15bc5134c339866284a626c027004a3132647c42d191d353622c8c8e9a97286c6a4c3c11a6934fe5cc8900986334fc25b8c31132d351e30c8d1d199535165cc89569a8734d450d4d418ef619cc3654d3f8dae08943828a2f145634f625b8d3b8ce61b4269ccccb143d34de2a5866c9a6b10846684ccf804e00841dd88110dae333a699cd27142534c631b88389a5f340c4704d2d8cd234ae41a8d2998b625d2693c0250046008409a83451a4b34344594d2385b601fa690c9570cde347e43a89789a3b256c415887913d5346e5e389ee9a330eec4094d179a1a248268ac63b0cda344e28c88349a230ffc1fe80629a1f0f2c4094d0d93ca23fa61fc025004630fa685c02700421b5c67584e11a13152c51b4c3d804a008c61e88129a0f00940118c0d0c56204c1e58a130682335447e4d05926e340e4f289849a032ea446f4cff93b233f64bf88b899f72e3c3bd8c5e985330a441b4cf9983225d267bc7850da933d66288a2699e724244f8891e99e321d44e94cef889e33b64e989d5124533ae3838a2f045e283a674c9ef10fa247c2274ce78816113a672c8390a4a20da671c7ef0b7d338645a887519bf248c22748bd93be22f266ec22f145d336e3838a3699b31694291883499af1e0441a4cd590fa27bc41c4cd3861611a2668c32b06fd0d461a886ba9997009c0118cca999f137425b8a2e999b275c5f086cc9997154c2c24cc986460eec1bf4cc79206096c472c87711c933163258cc389ea181a660c3d5102132fe64c8a1e997b21f44f7883499770ef41c14cb9900232de4158cb593a232ce4f289e299632744657c60f195b21cc4f1882a9957171c40a4ca9878227fc00f8323183e323c16d8243002e078c1a9840708b2038c653c5c71025308e0138023184532962e3880e99472154650c3cb1021327e2b385c0993b0094011831706820dac5d488fc9937198441c4c998c32162264bc9850d9a32564398990992718c441c4c918c5616fa647c323076a0dfa617cc2f04b5312662488e4991b193c2e24c8b93de21f4644c9cf1001311e1e28c46920f21ec4834c8787aa3216185827a99070d0447f8c8190e631fe4e8880098fb274463dc9e511fe0d0263cc323076e0e0263bc87912b531d6013802500421a7c4c1898510fa21cc4e189370fd613742a88c73895a1702638c58518df26244de895898db0d04635c95b12fe2412634c93718cf27944aa4c65879e2052631cbd1120531861e4821b04e9317e41b8c5d939e316e4f889ee98b330644e74c5793a631564ea89b898a719342e24c518c1e20aa627c4b50d953136339869e989724ec624c9bd13ad311e1958380988b27fc00f8c43865e0cb400e48db939a236a620c3c1102130fe4088c3d87960d045094c3b90e623fc1a24c2f985e239261cca0513fe10d4219807e986f0f044094c3589ba24f44734c3387f6286a618c4dd127b21e449e4c2f90ee275c4024c2d8976169429286ca9857258c614c9d513e9309e1e58c2590b22042611c5550b092f9e5f388fe9843155450f4c1f86460eec1c04c1d862e0e2c11783410da2306e47e8c1993e2263a60bc597031a018a60ac49d0d3d304e339869c982306343134c0f8aaa1faa606c5670b8e16fa605c31713de27d443e887511fa247c486833f089e047c1b64c0985760a02603c94113ba24ba602c6b718071d9c0314c01894a1ae25fac53517e92ffe149873e97fb19d43a1871897f719d43a4871697f319d43a488290e2e2fde4f089f113352fd616f807e97e7214c4244bed8d0e2fb25f8c98f13e2237a5f7c7f707da18025f6c68900392fae34487f897d326145f3c9e513a12f9607b80f517bd2f8e1b586cd121e2f864de899497bf08cc11a8b9f973e00225eec33d17b707dc35d4bd98876195c4284bd781720d025eac16b0c012f4e256853897a321dc4c44bcf81e60db25e6c22f06d52f2e5e3895e979321cc4aa8582978f21f44a94bc58d761ad4382821e97871b5c4074bad801208145d64bc186620ccc00e4bbf8e6e0adc0314bbd912a2eee02b886790ce22225dcc7730d992ede4308008976b1a2c27b873c97671a2c346801c976303245d7c009175b015c43089dd110d2eae1b589cf175327c44844ba790fa12dc5d2c98f0d952e8e27a86510bf92e863a88828973f01ac43289df11292e7644a806a9737209c5ccc87513cd2e5e4e189f1139d2e56240847d0e692e4e2b8857300392e4608485c0971f1b843ff4b8d86561fe25c5c6ed0ffd2e2606c8598970f08541948349003a128c2cc4b85841e0d4a5c1c0dd0b312e061ca880096ff1b843fe4b7d95f21b8457e4b7b87422c0a5bcc3ab15ad2dde59786e116652dd65b98b0307422bb25b9c38f072a2bba5b8cb7116b22d8436c8b6a96e32dc45a986e116ad2dc636d86ed16bd) (ReplayFast.packedGroup 6 0xc5c1a088fd1202241443e887510f227bc4f3895b004e008c67a8c0d0b7e287c2a8856f0b0e182c5134cf58c5635ec51f864d19e935ee20888389a3712dc31b8d31172730ac2d248e393aa258a2d1c8e30b46286c68d8d0f024a282c1e88b93102135e65e585a49a9b27c44af4d1b8b46286c471812514160f440748a0513fe007c42a8859147e28dc31b8d75102a353450b8d1b193701340a58149036e037464d8a1e9aeb173450f8ccb0c3234be2a589571a3e199a2d1c8e3024a282c1e885a31022204c5c9c5cd143e332c4aa895910e621dc61e8b93142d168e22188e3024a282c1e880e9140a27fc00f84d9100e168c51f8853146e34bc50b8cc9183e10fc618804d029605240c181d09a5f1b5c0928a0b07a203a450289ff004a008400f8d1b141e0bc412f8ceb91c221cc4aa8ccb19d6287a68dc6d70e0a28ac5178c4d1a0630f22d1c8e309b2110c0748d2f106234c44f7887d130635e226cc12514160f4401380211a3628fc4298a37102a173450f8ccb0c32152c4aa8873126e25dc26c85a30ccd346e0928a0b07a203a469788150b9a287c6658d1b1a6135ce1e888129ad7337412d4d2f881610446648a1691c7288c0928a0b07a2172c409881501d2238c50d885510b228fc51b8d73081635d46648a1f142e30fc4aa88731879238e511812514160f442e588150dae204c0748a05004a008422188e3147e214c6b58a37143e186461f895512ae21cc43a88e113ce209c3a88a2b0e0a283c4c2c2f104bd238e511812514160f442e58813102a03a44718a17183e08944c24ceb81ba34ba64bc6d70e0a33ac5158a2f06ce19cc3bd8c97189935a660c8982930b20c422186d7004a00846b48a0f04b6238443989851af321746b6c6d70e02357e6af8a2e9ad70f442e580dd0ace30340a385970cae061c0e84d2f809a0522675c6d70e0a28ac5178c4d0ef6262441b887713ed238e20884430dae049450585cb01d228144ff80250042007c6b48a0f19d628dc178825f11c621d44918453009a06dc0a54ceb8dae00940108ceb0e02096c5178d2f145535a64188d678e0e21726afcc4d1455355e035841b1a9f22644d789189a9708943694d438cf61b84699c4b70d95348634287f89a27036444ec16b016d04960928a3b113a0e9c01280231907200461d89d098670094011831719052276619812514760eb444e4ce78a2e344a669c3c919a5333e40e884c9173009c01086f91ad5227601180211002276443c88b91ac521c6035887111392e4e49d8cce824b2e4c0798a1701d2339c09283871a42284c1cf8d429a43332460f8225145e0c8c2058027004210dc51f86371a6227bc4fa887d10ea24d44a989751326332c3348a1f0c1e289c2b48825096e1fe426e86710dba33dc6af8a2a98631b5c0138021186228ba685c98f13e224d2673cb9301e603a46734d05943e35ec6654ce7942e339c0e38d4a99cf285c6a58021004604d445a88751246285c6738d32995305ac3034bc39a6a285a5c9ca2301d22f0c0928b93070e009c01088110dae32a450983a3141e1c1c3828d05145d32a61c388110dae342c50d8d070b8e287c08e80270046008430c858912aa21cc49b84e10a9628dc3838a0f19520e5c50b4d0b870e009c01083a9141e204451786d70e0e1c14682ca371456152c6268d0509c1341e1c388129937009c01188591a0d2e4e5c985c71936287a683ca370c32152c66dcd210b1132fe4aa89e512ed326e01380231af12e4e01380231726286c42a8859147e28dc64d8a1f0c3216244aa887312ee19a431586311aad326e1c380270042159c60685c10c56205425686d70a9613743368c359a3e24e25c9ca0513fe007c1c9839f0752285c5098a0f1992307c11f823d172617042df8533036601fa5e1ca2301d2009c0118021197e2f0c2e38a1f186a359c50d4c35987e25544ad887310f2241461a8d49142d30fe0138023193130d661e8811187e0f2c61a4c3d926e2384013802500421b5c685825b09c2283c2a58cda986b0c5c5094bc3997e288c0748027004a008c0108d691436343c61b8a13142e0c5c61e8a3f19360d9c61a8a1f068223fc482887310f222cc49b895b026a16243328bc309c130d601380250042159c2e08813101e12b41ea86d7141e30d412d4c3d9a1e284c61b8a17062e009c0128023187a287c1a0890510f2256c6118585144e154432685be987b343c5098c37142e0c5c6a78877120630f264dcd0f142630dc50b8317004e008c0108d07187a287c47e88ff120a21f4439887913de22cc4ad8135193616226b4ccbf144603a40138023004235a46b64d7b92b621e448283449ad3008c0108d4f10ee22dc6b14d4f901e1b5c2b385c1095a009c010893b09b932fe51180e9004e008c0108cbf0b8e287c6b48a1b10aa216451f8d4f146d32fe51180e9004e008c65f8a1b1aea287c6bcc6191a3a16226bbc9e7105535d642c8a3713fe009c0108567181a170431584ad0a66152c26c893910ea25e433386090b2a338623d84c2997f288c0748027004600846708a3f038e04d445988b510e621d44aa89791aea303465f4d758c561934334860f144d3386670840b01d2104450b8cc91426071c6934ce1944603a401380230042338450d885510b228fc51b8d730b8e287c6a7c6190a9616244aa8873126e25dc26c8667095a)) (q (ReplayFast.packedGroup 6 0x2a14112831706de0dac079840b08222a7455c85c71bce207c54c884d018e19345508555181e16145e389c29c2b36e455a8e1507aa0f2c5448203151938566dc8ab51b9621cc4c881f7155a19d47088a890406384e1fd8a8c9c23023c045827304fa089436b870715622ee45544b999732261a707c1c707521152706c54b0f7d382e2a587c89c13023c04583c504f936e66e5887313a236e2703c6db0ff9381625b86d09c071e143664db983ee023c0458e0315121ff436b8db89c071bd43fe4e01849a11326ffc49b0d3537f624884af09b937ee2ae88629bf30234045806d149203741a9814306520c8c08d4df78c1212342cd4df5845e1b426f9c5570ab22eba6f8c327065200726f7c90913e222c26cdc091011e1d043a18d9a9bdb29145028081017a03145d74deb87f62a526f4c4371571315662a88b49bcf171c24e8a989bcb10446f1c36b185224326f0c1c1018604ba6efc00911b221964ef88649bbb07145decbbd00d5376e3048dd98c5619a26ebc0dd067e2a326eac29f08a9374e079836e9ba3342c26b4ba5896e152c3df89b513e22e926e7c31706d9140e38f87190a0613aa6e5cdcb155937363c2835e9b97278c6d44dc9879e09f26e3c55315393656047808d07420e3c6ca8a949b8b030c19f4dc3931e21f46e0c9cf0ff936fe21b884a90ef265418b80f310ee243c1b74887910e015a6dec203182936ae31586311b5536ee37987fc9b7309f46dbc387100136d62a98db3818e160a6d8c6f31b5f127434d4dad874e20026d5c5fd154136a63a488289b4f27445dbc87313c620a2431c863176d369625b85a49b4727446d0c87313c620b26cacd951521367e5cd89569b3336644ec4d9d8e821d146cdc7e31561366663b85829b2f20b464dcc9b13c5365621684689b27031c19f4d91893a363e34d8b9b130d36363a2882713c621cc4e88d8b8df21ff26c4c49d0d3631bc2c04cc5904215bc6624d8780d61e4c44d8973136125064ee89409b0b11f42544d838ad218026c0c0af022535fe1de837c9ad735ac37e86ef15c135f602d80910eda1f8a6bac6f716b535ae6848b569aab1bac5184d478746011409a4d39968a171c59b4d098dee2b9a4cdc6dd0dee2b8a2efc82d13c221f44cd89c30e2e177c3f54d07885e1e844274c9f8b92327a682c22504b533d61d0880099d72fa43fe4cdd90e625dc3344c9b90e6325e4e887fc98eb08f41c04c3d8fee0dfa61cc9f5186333c43fe493b937a24ea5e1c7410d69283e4c4880493fb28cc3a48a2a9313319c4e849158c1220aa1afc411106d09561e88810800328ec12a800106bd168e112838086bf0d7c0928a0b1a0e1b5c01380210b9a172c50f8a231312332a1afc3871021000612a8a3b00020e1c074835f0b46286c42a8859147e28dc5e1838b192e283a2d1c6d7073a283c3828707145628bc51b8c4d09b3261c43a89e717410ece1d8882686bf0e1c0928a0b06be288c40a85cd1a8e287a1d8cc5b13c10d7e0928a0b06b3172c40a4001942609541c38a3b024a282c0748a0513fe007c26c880700020d6450d83b3142e332460f8c3108ba01340a54359870e136440386d7024a282c0748a0513fe0094010801f08860d6450b8cc9183e08941af8a371862283c1788ceb04b10d7e38385a286b31b5c1af8391141e1c145158a2f0ce612dc62680fd9ad21b42000ca3b04aa0e1c50984d9024a00044fe835914360ecc07e83b1114e277448a43b390b228dc42a8a3f100e0e1c0928a0b01d228144ff801f192e326a1acca23147609541c38a1309b2201c09280e9000227f42218359142e03f466488a710c624541d9824b0b47201c0928a0b01d228144ff801f009a052c0a48183034a07421acc6d701d20d641c88a0f0e0a28ac517867318e913660928a0b102a172c51184d91436215442c8a3f146e18dc6ba4255947609542d148ff90fa263c36845a3824a282c2d18a13187a288c47f80270042204436b881319ba26264aa895910e621dc49b89891a12138247fc02500460f1c1ec8a17141e0c5c1a088ff120a21cc43c88e112b630e44078cdd8b9a34e264ec79917e530f60928a0b0b96204c0928a0b0b96168c509802500460f1c1ec8a17141e0c5c1a088ff10e623844078c39804a008436b8d6a84ab28ec61c8c9d0b46284c0928a0b01d2095450d885510b228fc51b86371aea205461e8bc2988b279c41342558b46284c0928a0b004a008c12a85cd1a0909562d18a131afa095450b8c9d0b46284c40a8025004635fc42983451aaa28dc48086090c1e21d451389e70ad220745d085951456128c3528c450ff1095664e85a3142600940118317068223f447f890110fa21cc43a89ef11c224844f38c7b147e214c12a8a37102a283c5d08705145532762d18a13024a282c0128023078e0f5c1ec8a171436283c18b834111fe21cc470892104aa28fc2088cdd19390956012802110a628dc178825506ce113263dc6371af530e651d85a31426049450580e91446172c67a8c391af930f60128023062e31ec61e4c39804e009401180210ace30342e08815095a14cc36b84dd126e21cc47f834118720c5c50b4d099ada342261cc02500460d0418a8c3906fd35fe2218025004621746b68c63068935f650f86191aab00940118d5499eb049450585cb0b46284c074802500460f1c1eb8a171436) (ReplayFast.packedGroup 6 0x274478bc6e70ff93c4e048808f1e2d3b9e3048e731d4e2a747588909152a18ac048808f1dce2ad47898f178fc23c5665b8f009e271dc47658aa91e262e9e36b8f01174e273a789c3950122023c3f187411e1f32044134ee79e1e1dc43cc8ecb15522ab47738a890e0e203c2e68a8501e6071c25b86690b563c466a689749dcf08bc773880f0b9a2a140e384b70dd619a467c86d09dcf1b5c38086cd154a263c3a48ee69e1f024404787e10fbe1b5c38087070e822aa45528a89045e19cc25b8f0d8da23c2e4c78ee790fa27844134909811e02344848ee7178d3c0636b87fc9dcf0f2c55a8f01105524262138ee715222a3418b808f011a11a41c3882b13c23c0443e8ab512120f541eb8a89150a03cc784caa91e0f08bc1b74f05955a1e643ef4f01870e320664089e29dcf023c046842d08d20e1c1e08cb915693b2e3cc8aa90cf62ab2758cea71d5301c4036865c9d4f39cc7658ea71dce329c55a4ea79d963aa47538ab91ce618ac30483871d622ad478089d315613c0e3bd88349e0302440478edb0dae1ffc4e789d110fa21cc4f789e3106a209c3b887410fbd3b6e048808f1db53bf65c587511b453ac654885670b8e203c36b8eb10b8212b47758aa50e021c145588aa915121dec11788351df33a2c3694eeb9dd635ec77c8a9507962a32775c6d713de27d443e887513c2264c413875115621c1c5448aa91beb19cc6fa4eb18b8e203c1c38a910ace03a477e8eb107ae3baa77fcc1913c13bf636b87010e0a2ac45548a890ef608bc41a89f510ea24344c9836f0fce1b3277dc06d149204dc05281129df30c5c1c38d7b152a0f545448ef79056080c77ac9ed120e0cf2765cea91d4e18ac304807100da196c2f685ef1dce3b2c55a4ef38f7e3bc64f78eed93e226d2765ceed10b22ac455c8ef1104e278443e89ef1d953bc6558807100de1d043a88745154a2ab43428eef8f5a1cd2776ca9115723bae54a8ee99d9e35ea773ce731d522a4476f8ee58c1232e276fc08d01160e1c1c7839b151a2a142e48ec781ba0532754cea7157239cc31586091d8e2ad476f8ea910560d54522808113c2278c43e887313de25dc41a88390cce19a41658ce7032a355a771c08f011a11a42058ee19d9e20e276fced51d8e3b764008ab49db71f8c3f087410ee23b664138ed7876220d276ac609196d3b4e6d187fe9da332dc3ff4ec79d4e2ae4739862b0c12171c75d8a851d8e204c7628ab11d963b3e4f78ecd90fa3972765ce7b10693b261f587f89d8f016c02c83c107761022762c859152a3b0e0e38ec18cd23afe4158ebd996625da75dc08d0116042475cc3c702953ade3b98eb58cf61b2a4e9c6f913a63a4a759c317067d3ac60368a491412044c00c80a5094e1662757c0e918e538e62568e389d4702e47514ead862e0cf2755c40b0f821dc44254ea9811a022c1c38395075a2a4454281090b92052a753c0590c9a189a752c109193d3a8e24685989d43080c6094e9f84061a7a74ec72f07f13a6e2e58d729d331d0434d49d393a61ff274bc0c706813a5611786cc9d27152c3334e91878e2a1264ac22f0fd61b3464a89c49d1f27d4746c9d512193a2e4fa8e8993aa264a743c2930e793a165468d1915213a0e101833d18c63052740c9f918ee160273fc109077e052a73ec0c71b32200a73cc08d01160e1c1d38e789cf71dec5544e79950a39de084814a9ceb01645048109021e038a739c0590c5139c602d8a0903ce087a737c325151939b64b3897f122139ae09f813b016d39a6047808d178d399e00b80190d1d3996213884a9cc725844f289c499bb08bc544495599ba255243cc66912fa21e449384549cc3154c25b849d0b4a2f2c2c04e5f811a022c1c383ad02962a1268fc3ad038e200433489d39a3e274a72ec9e1105535e66bc8e2c9cb7080c1a24e598dae1c045548ab1045e395e178825c9cab03cc0e385a71ca7257c43e89750cd1256e4ad8879120a0cfa728ca951c9f071c3344e4d9a9a273a37fc6ff1005392e0368059016a05b2724c0f30b4d391e02c8a0901560392722c48909f1390e19287f89c830bc43e04e3f893a1602714c7491c5138f62a985809c7718b43334e2b955a1d247154e398ee21b2a71bc775106938d61f687f89c671dc44244e318de633ac60a4e2f879e2042716c5530b0538ae5568675089638a6607869c9c4f016c348876d155a19d4048808f0fbe1dc4712cd331551388e675869c972f1fac5cb88029c2b1b5c70a8aa89c43071c69b4e1f89f6181a70cc08f01161b5c37a827d151124a634787f890f721ec4944e1789f6181270ac4b71c231e143654dcb88962ab433a87491b52279c43a89870d3a36e636e8aa89b3718dc41a4bc7884e11a234bc5530c32367c2c1444b955a19d40fb8dcb10e622cc49089911b722ad470a8a950d2e38445448203151a0c941a980b9178e2a743a48d9b150a0ea470c80e901e62a441bf840b038e112a6cdc5cd1532154c24e86191b3e1612225c3a9026a09442254bc78b962a140e38045075204d234bcdb9156a2ab46e588731216385454a8bc7151a0f3c544880d1016366c4db8691011e385c6be8697156238761788e0a9c37207c4254e19808a04c270bcaad1b3619d4348808f1afa2ac4378869b181f2e646d44bc7901a202c1c381f70cea023c045820315120f141ec82771522))) (q (q (ReplayFast.packedGroup 6 0x278c4ea89f113ca258c4c989ef12ee16ac3688c7b1a6219a407482251522102c0e38e910705261e3b88bf315721e145568637154a15a45048a490e0e2a245d98f8b0e821f5441389e713c227544f8898713de3a8463d8e84976715a4048808f141229245d9868b094e166406a80a7150a181c3938ec50fbd048e4848aa9107a048c3bd8f551f853d3e11286d0970f0bc43e44123978239cc7c78f89121215a45548a09149218242a584b71f922a940918991131e27944f889e3136a24d443987bf1e9e2ab43a088210d0a1ad435d8705170e1fe2091caa9178212dc3048f8f1f1232b40914b87970e39c2091c96102453f2655486731f121b2c7e3ce2713213e263718aa8824725dc522808d0116020450286d30d961f9433e854b1d26048c2d48635150a03a45f28f8902953ec636c869a9f1f24247398bc1155220f4304858d0b9a2a142a584b70dc63f1c3f28f8f1f861b2c65689909f1f1b8c047808b1016201c7c789e713aa24e44c984df0da201141128fb09f1f209c43987410ea23e3c5564fc7955239cc3718bc1096e152c2e68a850c1232b4091c93712c225dc26f85a9024619ba7e2c40b07053f0e3b887730ef62ab455c882110913f064ea848d130e1a6a7dfc32b070937c65048a491be13eee3a88fba9f7b35142c0495793aa255a7ddc49d1f73367c2c04fb78f7e3ed66d089b69f6720945c64fb184f62a227d7c6ef104e3eb65cc869c9f5727544c34edb8c6e3b6a7d2c8e30b493e261e38a90916b275445a4ed59f1227da5e0cbc11daa2ad454e80590b8e18a25e0cbc11f493ea642a88129783242441e8a9d0ade20942de8a0914922f0424183ed0c0d3e9e2088f9e9f4b242441e8a9d0ade20942de8a4900e21fe424284c29f4721646874fa1889e33cc1b64f9f862e20ac1c48f909d3f19cc36f8e9e9f3b310c7cdc8250ff13e664ea89389dab3b547cbcf2f0ff93e563048f938dce3b427c8c9e71d1a0db2489c92b12253e3e5528f8d8d0a1ad27c5c7f90e6a13dc5e04f8997c21b2a7c3c48909f53e16542810915211cce39983f89f07086c1394f819896135a621ca091492310a7bfc3230ff13df633987511b5d3dee0228a889ef312742c44f77941229246f887f89eeb182479b4f73893a2a927b8c4b71edf16943658f6d97c225927b5c7fd1ed3317441a4f679ea624927a8c6d70e0e3d427b2caa90f0a2ab27b1ce8b10693d860a28a849ebf011412d4f5d8ee21cd276fc823155939e676f8e791521116622c837c9eb70c947acc6851eaf208c3fc4f558e5e2ae27a9c9bd13753d4666e86cc9e9f12343718f4d896e152c26b4f4b80de01c434287aa93131ff44c485809e933c442d24f4789f21cf27a2c7010fc53d0e2b385bc9e831d0c79e4f3f8ef612dc5c988348af3005c00d85789e7b19d434e436786ce1b4a79dc36d17ca0daa44bc89700d538963b88ecb1c493ce625b85a89e6f32dc3fe4f35993621ca799c17302ad3cc607481429e5f1b9c5544f2d886e2132795c42710993ca60798a9c9e4f1c0c5444f259a5219a24bec97f12f93c8e0368a4901ba0364089472f80b21cbc3134bed996e1be43ff487d90e62ab43428aa510eb1d4441748738e8a209a397c72f086e2a442138a950816207c41e86091492016450486290ad221f43fc831517820c941f98a8d0c0e0e2423e882b13c6279c439887512422744480844f067e071c05c8a850b32173476e487d8e5e10dc5488427152a210c205881f107a2fb45f9887c97db01643148a950c12016c558885f17da1a145528751081220bc78989e3150a21cc1c981c71242113a5f6c569107a18240388bed1e4300640b58e1e97db29245048aa91e422fb45524f21955a1dcc3a286d9104e278c4398f1f936e383278ec7430d393c6e5fb87189b6f1fdc27b8bb507ee181a397c81f107a01c40378a4900b60164504872f0fee2f0419283ed10a2102442b86270c0e13dc3d5472f903e20f4038805b00b21cbc20488570c52189c2b48db69dcb1d4434d472f903e20f403880590c52189c2b4872f10a636de42887f91b6e00640b5860707f21cc427d4db780e201bc5248a0917661eaa397c72f15220fec54a887d956a0e54772472f80b218a4313856907f6207c41e860910a21fe43b8872f156a217c3e8882b13c2278c43e8873131e27446db8aa90ce2023c045806f14920df411281ef0d9a090c36d827d04362a92397c81f00e201bc5248a0910a633243d5872f176602b41fc483d907a2ac431586091e333afc7494f13811a022c1e885cd1d8d3b9e6a9833c9d9b16944afcecd12bd3ac61f5873c9d4f2154047808d085a0f042344e2790e6278c48a4df98c12274a484c0590c4d20f675886091212214c42b8ab5152a20f45488cf9872a32e25d3c05b00b2102241ec62b1d6224244298ab510ae2a543048ea71a3e2a1403680710cb239cc2b4883d108221145d3805b00b20ee42044ba7952a347c5428cb70122023c524805b14123c044008cf50fba0eac5468a89064637e41bf87f9043604045d9876c92133ac47538a9d1ce618ac3048909152a3b9c5488ba7156a33e436b8701154a20ac4f0887d131e389c40d87991b7d33e6048808f101e20443f085cd078a1dc47658a8515122aa40e384b70dd619a467c86ca974f02440478f130ee23b2c5548ba70fc61d0441389e310e6) (ReplayFast.packedGroup 6 0x1ae44d806a911b226403540579122015a445c88b00ad21be4468056801321bc004486d90da0022435c86b001121a6434800897ff1a344118bfe98170e346054ff590463ff2741c6f71d053ebe3a88fae9ad319cc6b44d898dba362272cc3911cb12f9601a8be497bf00dc5ef4f7d8dc63df273ec3a71cf93c862bb8f2090c300944304fdd8ce63f726dbc8211b6d37861cf8de09afb023c6be4d438ee6350a67bc67b19ed3f6636c8ff499831c146604ebb877e3f62750c6df1d41341e42b8d069b2b0e1c6ca4c33871e30ca07dc03501f50bde04382f685eb021c17a42f9810e0be20e4c0850391033601180cc819f008c06742f3810e0bca103c025040d082e012820a8413009410440ff806a03fa07cc03501f108e601b8238846f00dc11b44bd807212f2250c02709412e8e4108ba2808f008402340cb8046032a5f7c7f117dd36062e58eba993b206c64e4ce180823382604c03d1b01130602084c0898b010426244c78082131a261c0410985013601d804c97b3207c5ec454f8122153a2a6c0910a99038601580e081c700ac07140e580560392187c08f061d0c36047830c8627023c1894049807601220e9c08d03a5012e01d804a85330a6460441cf811a073a5fac04117e9044e01e8112822b00f408a4119807a046208bc03d022d091e01f8246823700f408d44a5805e1292073c02b01cd0c46047831083a302340e84245807e0912124c03f0491090e01f8242976b20845da44a9805e12a2253c02f094d12ae01784aa844700b41114221805a088210fc02d043d409e01590269faf20947eb4d85805e3612835c70510292186339867d0cfe0024104886113ba2342834c7e7063a081c34e5067838e0e7c2275065831a18a2778cef1106d418e27a8734a0c314dc29487e08a571f6c29587e2a0bf1cfc39a828b0edd26f627a8538934326f44d0505d9b4e200282dc21904f9416619e890193aa24024cec641165522564f2899c91133fac3c5806b112a277c44488290e9e1d3402b50578ec6018a82ac1791055224e449806a9d6b12dc75a505385460cf2828c4df09c211b4250504f85960b241b5504d883218f441c504b8c6a1072824c9e313a1223e02b8973111d411e3a28828a08b183c5955043891a135a779c54b1de6366a820cbb7121526ee4dd89bd12f540fe18b80f3071a0dbc73685aaa07b32cc4b0493993aa24e426f503b9c6e40e61d88872a06f03a41b75035a0021efa432c865001140ce25688350c561712818c2f310cf015c43388f4a05f0afc15e836aa05b02e419f502b8fd239224b1c9d512c6169a814c7431661409e053817d01c940963078826a047369c3fe5021976e27ca80fc77110a1407616a83f893c727944f18ba09a9f08cc33f86cc883b01ac6a7841ca0371e1441a50198c623daa80bc1f70679405631585bca027193442850118d9a0b8c1128272a01f05a40da500d99fe04ca805c60910e5401680286caa0131c144084eed8f7e263e776898e932b26f43b889950da5401e2ad8b2aa00b1f942d450038f8240064148fff996626da688ca99144234427fec3f902fe2efa7fdc81b0e6d3fe6035889311e524c64ee89309fef208439b4ff58ce61dec366499393aa264c3664ff38de239027f8c1af036630327f7c6e7096e1ff472685aa9fdb279c7f5c61f10553fa620c864910713f9e07985a89fcb1b4c614cc2913253f8e16c82949fc32f9c19e445988c211627efc54b0ee61b8c3a287be9fbb1b6c3ff8c590da13f6e1a9818901c53f66215810506fd3f5e40f8b50980330047eac02f0d7136263398d889fa71c1c71749c5938a1faa5f1c22f0cf62f8a7e8c2110d6d348e01f8d229f9f1e847e6c43910953f2e015802f0b3138fe2aa8e3e9f931c0435e4fc38ace171c2cb4f8f887e195c4264f0b84063c2c7504f8b94fa01fa7c4c6010c06121c27d4f618ce619d45ae489393ba224a785cc6306793b8e23e84fa9ad31b2c6b4869a9cc71fac73185a49db700ac017859a9d8b2144424842710bd26a64ee89a89d0b1bcc55a4e7380d603e444c89af115931be2c08c6f0d3d394621b838498d3181c1f987f897373db42d2498798d21602486c0e902862a12091c123156224247398bc1155220f430489870b9a2a1425b890d0dae20344038701154a19cc71588211736327455c86371dc639425cdc97912ee27544f2899313c61b2c3b88e84921b243455c86371d8a3b6a486c091011e20744298bf3109a20443f1840b0e822e6c1c3890d132638943758a89078a0f3c5488a8d13df0c5c5e7498782462ac44848e73178220f430489870e0227bc55c8e1590a6203a4f7c1231562182441e8909178239cc4c38701155212dc048808f011a022c0378071106218dc70a87e30fba21643b887af152a366c34289f513de1ad44ea89f10b26258c4ba85ab0cd203a40e38f609c2b1d043b08aad0f0a0ecc6cd498795520244047806f00b601c45528673130e20744108ab9155a1db43d787490fba3c2c70a4987954a36e45548673096e261c3658991132627944ea89e313ea366c55c8bf30f323d565568eeb8e92209a742c091011e1f7c5d9c741104d261e5528db9155202440478771130e2fcc54a8ab910b218dc3f08ee307822a4425b8eea930f1dc45f98ab90c6e2a9455486730122023c4c387dd0e8212dc41389e713c2)) (q (ReplayFast.packedGroup 6 0x45ce44b88ab01f2030424e8584a2e3020c043825ea2df127437b85810fca30528b6c2c10592095a8b5c893173a221c89f849f0b11124e2ab84930b01433e1b6904f219e03ea8b4c48d0d75339e6738666a2cf2a445428d81153945963bd8b1ea2c72c7458f87010ef62c8a8b0c2251c0545061eb9140a2bf1c04408515d8aae1a04467515b9a2e0cfa144c68d05123fda8acc5530b4d455e2a988cea2ab032419f5153802a004401f515191da2e728a7c6850eca1aea8a6c04509c144ae10186731d421e44895514b84061a828a4c0cd1146225a8a3c52f1dc54516159821e9b33366440051438cfa19fc5cf51418b96204a89fc61b0c2e2eea2bfc7e50afe1a7a89ec1311176266289dc1f903fe37ca89ccc6b0b1131b60638c6d1b6544de2ab855910c544d630b9116a2673a4c5675131857a224a897c62b01d23032896c56310d144ae34f8b9d0a162eea894c54b0eea1efa893caa714de2ef2892c045038e04ca891c4c90ccd44866818d0d0d3e3a8c1a0511f8ace172488ec1090b7d446e1168229173d24be0de8893125d44667b487fe8c1b183488bc5450ccd445635c86b5056a087a889c2f108994446084837ea21f0bc4707510d845e380a885c54b16c9442629884f8a20f008c0128340a20b1c042a58b5ea1af154c4fa89f912ae238c86b5103997e1602880c77b1a563a4a87fc86b115943f67888e92a1f730ac41a50f99a62419c87bc87b13f543d638086b690330f5c40c50f3914622fa878c67b0f0a2534877c9f3106943b62b584a3091543ae17387c6a1d3033443588a4a1cf204c1e083c71581439636b869ca1c71734870c3c71025437e43288a901f105c62e68170a1bb152c26f50db8112021433650d9967618b45a34aa195420054008801312d5435e4be85a50cce43562648580a1a7244c1b5417187ae204a04ec193013a05c40ab50d1878e2042867c8ab112d43361968242a19725344f950c9839221bc46550c78ce62532862caf50c5a2bca861cb2b0c5a2ca2462c8c50391430645e8b9ca17f156c2d350bda17a0eac1d08ad4a17b2b641d28aeea17742ec1cc83a515d942ee56a838f15ad42e685c86310c6e2ce285ccb450c5a2d42142c2850e7542de2cc847b0b8142d63078b4ea167195432b8014a163425c24285c0a15f0a4c7fa50ad8a92150c5de50ab996a36a2854c0f30b55429e5878749161542963078b50a14701c4036865aa143069c0e7509f85b20b740fa509d8526415c39b509ba0ae1cd284cc05d0c4e3b6a84bc041007a170284acacf1fbe2b2a849c1c70cd542465678b871575380e33d8e02a11f183c5a55089a11242365b4874916b5422e3b98716a1132da48428b5a9b97372c55250879ec21d2434d50858cea1a6a836d06d16ca1d245ab4fd5805a3f52841c54b008a137a6facb5b15d62d8c6fa8b14a10314dc32d907f80f21eb283ec0790cb941ee016802b06a541e634683270ff141de03b80730cb941d62b5868b0ff141ce0d88114a0e306c408d404d81160132837d06f15ae0e4c55d506f87520e4455f506d8e8a1d445aa5069958e03cc584505f803607c47fec4f90e7d3c86345868d00393c2e6a086270b2935062cc818b0b292a061948a7d8ada1fe253cc07100da196252cc83d14b129d6087837e94e3183c4b54a6d88fa417a52ac01706522952534c6bb145307945144a658df61ffa530c6d915c5297658583c7159129662f686250556018a52ac0d914a30d4c1598220949b129c2ca4a4984060cf2523c4f709150aae39a82ab0e7d28a6153821e941333cc2264a03972a1a144ffc4f90e6908061008c1293e319ac4dd87c893cb0c5c83449df8dbe3c2a4eec8251e41275636c8d40803b28e400e49cd944a27324e5ca211395272650e89c8938f28644e349c5947a27124e1ca41138526be51a89ae934728544d1497f941a25fa4b9ca3112e525c6516897092db28444b6496b945225aa03fca0900fd259e504896692a3281c4a8403b805200ea018ca010061247600f891c809b00a4026404980520122025c0290095011e0418033008d01fe501807e802b005403f4013802601fa008c01100fd007653c801c939b299400e49cb94c200724e4ca5d0039271e52c801c938b29f400e49c3950200724d7ca750039268e52a801c92ff293400e497394e200724b8ca6d003925b6528801c92d729a400e4967949200724a8ca47003901d603a801c80e701cc00e40418082007201fc03f003900ee01d801c806300c400e491d93fe007203bc077003900f601e801c80af247402b4009923a0022035c97300d521b64b9886c928f25cc4a348af92e622ba442c973110922364d7888c90df26bc437486b935e21aa44cc9cd113121a64e6886891a7273446948ab939a22aa451c9cd1145220e4e68882929f277c4d1494393be250a476c9df11d922864ef88a08acb27742b2491793ba245a475c9dd11d5235e4ee88d6914f277445348cf93aa233a4a6c9e5138911e64f28478929727944b648cd93e22332448c9f1112124ae4f8896a83c324ac0f048bb925622ea287c97f0a1d05ee4bf817a925b25fc4b848fb92fe259a3f5c9cb0fd5233e4e387ea919b270c3f548c393921faa2b2c94d0ac9226e4a885649133253c2b2450f9296143a23cc92d08f10c8647d832083c3233c0f04891919a07820bdc8c302f5) (q (ReplayFast.packedGroup 6 0x1d0436b87051c160bc44b64e1794321fdc76d8a21001600340078619144a1fd4500802f005a110c70b885510b2290400e92f9104e4bee3a087510d7628b297cc6370c32154c4f389e113d6255c4718c5b12fa38b47248fe91b361e0c4624e179c2e4bba903c8cd13c1385e3fb8edb1442002c006800f1432186451287f107da0f8c9038a41109a385c31583d7179625fa903c6190c6e20ac5e589e7141a238c90392f89c2f28643fb8edb144228943f8802b0052003c005884d109618ac8388537179628340a181cb00fe19643d28e169797154c7248bcb1b654be631b8619005600a41eb8143036e3b0297bc67b1edd4bd62978604a5e70c543fa802b0052003c006800b028a050c40683d91faa25b451682031aaa127419e8c630d414bc61c988bb025e031c977c32514294bb63fb85c71f954bae918844ea5d3069c0e852e78eba20ba79ec2051e794b963b28062a5c708bc33e836f01ea21a2970c0610ed94b7e2d492dd9eda1b42685c4b70dd601143688d0b09bd4b6e11780f3096e1bac0228fe712ca25a447288bb12260974099844706e1482e25b80451fce482c26f52d9897212ec5cf52d782c6181296ac8cf25a7279c41452d18ec21f62967c63521514b360798ad2a597264436652c985520fe2963c31713bd4b163df8c570ffd0b0e16181dd05014b0e10d86b6a5830bc437d87c6a57f0e7410192b89f23104418b8f9110514af668189b6a5770db494e840f11254ae67d589010d3a4ade3f3833c9187230c34d4bad83fa2eb295ac43f02294ace3ae8828a56319e418c894ca54f1d4433986d90ef64a9c957c6cb255b2edc4c852ab87760df2954c03925514a9e953875120014aa65dd92a0a54f1dec36c86730ea21efc26491b50d354a9642a9140a54706a408952a18a424a7e0d08b9ca53b0db4163836ea537157425785a8a53302ec18d833ea52f0e7c4808fab068a0cf406180bb0fce0c6434e869f0eb61d742488baea52b21648d8529396d22d8c5dcc67b17714a4637a87fea51f004c00a803ca51b00ac017859ca5171704944c53319c14a1e2468594a50b022404184e0a507123491352818c822cea93fc5550bc52f9e5f3833ea4fb076c104519f9c9a2002000c02300420004883919f141549ee33e88cea4f3278449585e09893312412e527798ee1faa6c9c39f1b2549d623d84a69e831bc47a05273a3062332938ce8911c649527a0c2031e8149be6358584a4db20d471b877b16b9230e5e888c2a4d700cc01b8a6b24d3080c12d5267818e351a932c089010e1f1a931c783106d49868b882031545497e01c80350b51497612f825b057a0bda92dc67b1299496624f87532295495e1d2839d1649495625b92538d961f942d251e5865a47928ffc54b1d26445c336861f23fd494617687c8a49f25e47f69117110d49363ac8828a497123471e52499d7a209a923c2a3105149163a78828a4870ea40e384529a9712b46a552418cfe08a4366523f88fa129a91ed1e30b3548ee75e866aa4732eec8e35237896e135a91ac883111548ce0e380cca46321ec4c0522fa416135a916c667032e19ba915c5490a161efa8b4c1f722d1483e257920ea45307140bc8668a44f02e42cd52258ce62d8a5ebc1f717ad488e2e48596a4430afc12e521f92020cfa90ec7570f7d486e659890aa433129435d52178746364a90acd3f067d484e2b38569217148463c784b51daa356a907c55d0b4948366598c90a15b0224856520b9a9a24d2904d0db119619b2903c0e922b148162a985a4a407152c3bd87bea40301149004eb98212172c75c5201a29a137c24784bca3ff06f45de51fda3c63f0a8f3d1e70bf947ee3b086b4a3f3228c06651f78ce21b328fac577065e1fe28f9cb670cea2d628f8c5330cb547be2a58e9302ee19b28f6c32d23d71a343fc51e9808a13728f3c1ad0c09232e0e4888d11954796120837ca3c705f405380e0a1bb00e401990dc987b042461e911ca3c314345dd51df895a137a8eec8b512f1476e12786d2a3b31e0c87551d78a7e12cc26f42018eba08028eac54d0fb1474e0e3844ea2df2a3400880150026268a0fdd16f093a1d6c0fd8df30b01411630c9044918b436c6738669112605d446251d1877e44428e7c3b110714736597877b1665290e276894900ae290c00451cb808a04ca8e4c19d032a04ca8e3c1a10c6a2e728e2c6730dbe1a7a8e1c01312d94706481893b09ad46fe00989c4a3532c4c8d48ad0a37b30cc50b51bb93d646e64be8668a22f187488b51b78b56169405080f8a36b2e6441451b3812a157c2d351b18e0231028d7c78516c146b64638b9d039246ae29f866ca35318ac31b911f1685469e05c8fc2a34b171c2e68ac4824b008c01081250261468e52d8a5f02e2292a8d0c1090291467e4828cfd026146760fc8baea337128c2ca5199832a19a28cbc56f0b9644728cac5590182160a8c9cbe1118546463398e8299b3191c66c518f8a4616925c9c6471726356a673c63b19cd461644991851739463657e877b15f1462e0628134a313071c55e5187893a13728c2c887092621928c1c6790cee21928c0c63722b145fe2ab855910c945f64828cfd18ee240c49d8bd1018e011424e916f1a8e1994270517b891a1ae2648c90b13e60db441c80e9192145e64708256a2ef154c5a2495b92b638b28bac5cb21c1) (ReplayFast.packedGroup 6 0x13ec9aa8551005e00ac007800d001618ac99b89cb1bf2166a9acc551001e00340058855198221344b69337045e272c7e581710b8e25fc512854b1a154d3e46689ce8f8728649b687a105ba003c3d28a35001a207c347936f26b21dc4516800f001600344b9801d14324d3c3e18a3ca6df385c2a887f8a66f003c006800b0aaa154c99b4ccd845e0e646668a64a6db2864007800d001601fc3cf85370a621e8c4b9935526cb003c006800b26ca25ca9b5ce17070e0e3c9b4d07b14294d9e1e58352a6cb28d433d800f001a002c00e9359119e4d8e4dc8fdea6ab28d4007800d001600742a8935526ae21cc9b0c9e926bf3d4c7ef535d92d6156c512535b90aa230e40f8f2a8f871d0c36c867b005200b49a688cf129a230c50889b913220f54365827305c613243e15359862e4d4a9abc00f001a002c30485fd14e14d562a8800f001a002c84cc81d12d6155484c89caa6a70fec50a53518b92044a9a7c7430db219ec014802d119e23349a689b9139e28443e08b8f05c60e1c139534d8ee619ec64a534b88164d2631588509aa31e046a8534790f611329a2c44f02ee05d4716534390f64d060e2844ea67f0bbc226533d93b225f44eb8f530f8e111c337533b8ce628c299cc14314194cde4e6864d12d54c9e174904f0f81385e005800f001a0cac50c83251346385c4e2838f264d4cc63168e92a64f4cc499352fb805e00b497d5335840a0cf2999c417209e20da998c9d1196620ac3fb932f801e003400586090c323b6c4e5532d88220daa994c74120b94c9e007800d0016385c40089c4a6130e8465c5301a6461aea977c029005a0c2c13e52ed8f421e7c03f4e179c2e4bba92cc203140e280400f925926523052937c6770cf2218a8bec20322fa0d0290cc05f005200b413c827d059e0c427eac49d182a0d043f2926e9d3f003c006800b0e0e25cc74f896c9f6b172c741c3d91025385e7da8fd51d06385c9768a21062a01740158029001e00340059219145a4c0440486192612031c506814d029206dc0d181d110b200743a8854b261d4c067da88131c2e4bb45109219145a3f5474183152602003c006800b003a385c9768a21243228b424e8e8312e61c2c7be83d9131625fc63b80c726594c86604807b09854c0e17892f18ef6400a90cc00f001a002c7418701003a25cc3fa802d1c2e4bb490c87410dae152c98192f10f7e4c844e4877b10aa2902981c00f1c2e4bb451086190fea00b498192189f6b3f5474186d71c2e4bb451083150fea003c006800b005a201c2e5897f018e18649848a2d24321c043a08973003a152c7da93218fea003c0168e1725da48643a087f1001a002c97887bf13921dc43bd8a411092212c32b8655085e01fa984c00f001a002c24e858912b225745e889070682080c5088707003a3df44b94fd59faa0e1c7418e17001e00340058813261228348d08a1907120e2c4e48a11254a21643828a41263f4c8400e530987464c24508870514594686015802923414c26007800d00160e7c4e4885510b2290498f801c9fab385c007800d00163f52741ce17001e00340058e83070e20547eac5cb261225fa741c7f51faa28b470b92ed14421274993890518ee3a0c64c532d9c2e4bb464c8a20a6571f942c24e83a64e24044f3890317a21fd47ea8a2d1c2e4bb4510849d062a281c500800f001a007c00580c70182032450685cb102a0f644b6882b1aaa452c74186210eba4ca633b8679175d4c9e3fa8fd5145a385c9768a21062a003c006800b264e031c50685cb102a0f64524896ca64f0c5419f5325867e240496953238e8220a2990ca2d263f4a9c4b95309871a4c2298ec4b71d6d4c6e10186f105e24ae4491844ca6330f445065317829a052498ac1a303a14c2e2a992fda1fa369297cc1c712aa36d270bce170c1228943f887f700ba003c006800b0c4e18a47e585cd12fe4be4516930b0c5618dc52092fd003a1d442a586ef104e27a44f58f5312fa1efc3378771038e2124989c85513914bf642992fca623071c987d2490cdd4c36213885510994c2e5128e170c1201743fb86291f96003c005800d0b9a25fc4b984b71056003c006800b13ce238c85493098656271a983d2491d254c1636880f122354bf63f887f7001e2fcc64e884d0f421e7c27d807f0356181a97cc7f10fea00bc007800d001600b435c86bb0e0a1b5c38088070e8225cc4b6801d096e01142a584df12763e644bd89b91d261efc31586370ee221245204e178656385a979c75100394bc63fa802f005a1ae497c87011471385e3fb8edb1442002c006800f0c3228942a987f5005e00b450c8e17143a4bf49788a0d064a268c1c492f314724c1451687010d714c1618a800f001a002c980881107b225b4101849d067a31ae6358580a603003c006800b0e0e25cc8c8896ca5e728849788a0d0c324c14516875126021b5c9795305944218643fa800f005a486497c93038e823ed2980c7510aa6281c500801f071220bc4f38957257238b42c09195040a07f4064849f25ff125c5d752f3801e00340058811101e0e1c12a813b02824bcc4d152f18c32154c07981c725e225746d992eea5fb002c006800f1c2e28745128a190fee3b6c51086190aa620ac4f389e913c2255c7a98c5b0b0231ec5208853003a4be424e8a2ca5f31fd4017800f001a002c01692190d72))))) (q (q (q (ReplayFast.packedGroup 6 0x20aa9d4c29107f148d691a8046a74f234c10453a58a421b2a1b4c3170712279c4f689011d1a21ec19e8e0106d14e8e6568920a7430a4439f539f85be11029cec29108720fe29cdc411062e0e244fa89fb12023a3443d833d1c020daa770c6110c823b829ccc3170712103c07b836ca72f07fc8ce4cef99de20029cac647096616929c9c1b702894e4633b8868a71f18ac424538d829205349c5c1a302354e2665a8b80a70f19ec3f55385981635ea9c1d20d10554e0602f805d08114c7e06386191aa7354c19f502f801e0034005902ea60318d48d54fcb8b8e3f2a8bec1cb00be017419a84089aab1c1c1ed441d9026203c38283da844f031c8be41cb801a002c0079301147a286420e8a410396272c9ae85c70b9a28944bf80f30c6e089c76d85510ad2169c538895e844f0034005800f07f6268c9ae85cd12fe0e342e38a250c6e03cc18b8609263e4e044b68d551aee011431b80f3140e280400f88b51d1a3e64471813126d60dbc94e91d70b4e4a6c04d8227173d4e06014800f001a002c01683d526ea09e400e822527023a4a98fc637001e0034005880d270628443829375263d4e0e007800d0016117c4b9535d80ba00bc0158599251a15a43134def826237bc1b748c5845e4b2a22fc22f096e40fa0e5c00d0016003c9808a3d07f6268c0e5897f018e28641c6935d145a15ec20e8a4100ba186431488c5139a117c20e8a411c2e003c006800b0c5618c44b588250ade17f47ac860109f64a8c29685c488bf1864006800b001e0fec4d183171c2e281c500801f2706316c5d4904d106a413c3b8845f12f225dc4ab8cb30b0622242a88f59135d117e7498667147214ec42c87010fc2117c40853838c3200bc01689e112ea209c74987411f9228e2462c6371795072e9ae8a2d260228f420e8a411432110c500811d0c32072c2e58a250aa618dc86b904d1a62105c9c1895312ea23142c153839a9a369451841cba60228f41eb8a19001a002c00783fb13460c5c0158029029205340e580e9036e216400e906b12da25cc2a5838b045e19bc9c0c36f175225d29aec00d0016003c9808a3d07f6268c50c831726ba26345e8890713d24e044b6838b14914e06007800d00160f549ba801d0ea24dfe30c8826a6fb18647dd535d801a002c0079301147a0fec4d1841d14824d745184fd584061bdc7ea535da54e28e49ae8a1107aa4dd638392eea6bb19cc10186df18294c069a98a19083a2904007800d00164d744b69375260228b29bdc7ff13a232cc99153798f16224a980ca31071e4ddc3ff89d717c22744659802f001e0034005802d045e380c4d7868526014dde3748a30a6eb080c37a8fe1871e0c5c7f087fea6e710641b6819f10714dc63ad914b26df1424413536d812e055a9aec00f001a002c9ae902fa05e29c29b5c41901de0db22a3c54717794d9e40093659c9a16a29aec41d148228649b2830b26b94d961c7800f001a002c5f6801ca6bb00a4007800d001600b49ae8a2d0e064d5c13b87410ec225cc1128827146a1b9c77f8e02a6bb0e3c9acc6f31da14d5e017802d0e061af29aac5690b353f2e2b38fcaa67319cc73141cb805600a400583d7228205340a481cb02354cde3108826a05f003c006800b0c324cbc2b489ca883b109c20e446588de13aa20ec00b001a003c20e8a19266e27149b5935510ae00746fc87ff13a232cc84c902f001600340078a19083a4cdc4e2936b26aa215c00e8df90ffe4d5c2a889cf1a9a18ac01580290c9a28948388e4908ca118499c53579bf21ffc4e88cb31c2e003c006800b265e21cc4d78f5910ea28b29aac41d1c354cee489836ea66f215470d502f883a109c666c81f10a11f0e31c91988e6303dc2d3441d883a4d4a231cba906dd107650c800f001a002c3e18463103e33344e2843100f60e3c20e89cd0cae213442b801d0df21ffc4e88cb3205e1cc484cca7110551cc670b856f02d21cc4303504b89861712817c00f001a002c51a84fb10e629c42b79356883b28643e18463103e10726fcc6e114613486329884c8e631cc41fc441d801e00340058ccd138a0e3c20e891313b6200220ec00f001a002c66689c5071e10c46908a0d083a2134329800b001e00345388cb8883b072c1c784311062003c006800b108220044e889cf1296353420e85a701d206d40a7816912d629c42f1441d83960e3c18b818f0886003c006800b0c5a18d44b5841d01d2403a20eca0714024a7420e836c9a43003c006800b199a27141c78317031e20c42218a07140203cc94e836d1002273c6a6904b1c913336218800f001a002c42a884d0c56195c0d881a7144a34844bf8e4912ca25a45f0891301e621543b88029001e0034005802d199a268c18b838d06de08946fc8a1119820f5413c8973145a1b5c99d8d329bf308bc5184d21805600a41eb8142999b385c015802d26cd118e007800d0016154484c8a190ee21f0c0c78ccd0aa210c403c807b1c2e003c006800b109a215c00e897304921eac2318d2114593336007800d0016194c32b935c88c71b643f487e51402003c006801f001621544e28751199a284423189a3071e2e2c77e92c513a2275c4e7861f19663d4c5d492b30f8240bc8564463805200b41e4846304e51f0e50c936d00fa1e8421787a5103e1f0c9b2800f001600344b9801d143228d433d9359138a) (ReplayFast.packedGroup 6 0x19a431586370c5a29044b5842d199d4f7e007800d0016271451a8a2d0ce61b6c014802d0b921c2451284b71e9e09e29e9c387001e0034005907b13460dec4bf83a3073e28444e4902fa6ea25cc00e935d1f96289451a8a2d03964a9c817875114824c1c21693d2a6bb28d45168855254e29021bdc5cd26b9099e9d589e719e24f7c51e826706f60e1c007800d00164fa44b9437ba0c20dea976d2ed0395099e006800b001e0e1c9d589e719e24f7c51e907b1346072c7448a35145a385c4bf83a3073e28444e4937504ce25cc00e8a411fb208949f5c42106f94bb62e591a086f70034005800f070e41ec4d181cb00ba00ac0148a1d073a28441bd805f005200b413982790e0e4bb29f4ca35145a1b7433981cb1c2e0dfc1be80e902120894512855327b312dc96f426783960e1c70b842d06fa0dfc42a800d0016003c83d89a300ba25fc1d18a1127b2099c23481a3039d4f9e24e93e58c3238f21bdc37b028606940e853e3a54e00729ecc3871022214c9ec53d3801e0034005862b0c5a213440e896aa0f7385c83d5219805200b413c8225146a28b40e5800f001a002c00e92191fb24f4a9efca35145a381c51853dd8aa616a29edc5fd26f714dc39a5377888610229b4c7a30ca221429b3c195032e20e29abc4b726cd4bb61688310a55b4f3c40051b9886e46c642887d11099418621081ca9bf30efc9ea4a3985b6090a51ac00d0016003c6fc8a3d0396385c02f802f005a28d45208a39003a4f748dc86d70e0a25b44b9877b27c227241e0842106fa0894121807d05ba0b5483086bb0ed64ddc7ac873f07f217ec27c50618ce24ab43664a399bf228f49ef81cb00be017494a8408946b072c6fc8a3d00be00bc0168a351472214c8d8870110221ae41e287ed26d210f421f830d00fe4bb48308bf2946b4d5c007800b001a37e451e87b127ba25cc36b93db12da46e40e58e17005e00b49bd86bb0fda1a1451a877327c227241e0885506fa212c16e8242a7c30bc480153df8396385c015802d07760d4a9bdd3dd27b6072c70b805f00161a8c3b5881b0ff24dec1be8385078e202442685b920e54dee40d800f001a090c03e82dd05aa21449bd873ea7bb017c017802d0d7a1ae4342876aa7b7072c1e290090e0a4f6642a9218a7af20a49e8ccb312414dee2fb84f8a6ef017c411876aa65f03a469a4edb911a246648c841e9bf3003c006800b1bf225b476d9377005e00b4997937b0d754f366d387fea65f003c006800b1bf225b476d9377100a274465987f3265d4da63f681cb1c2e0034425884d25da1e840d8824307094cbe997882aa6af10dc0e5501190ae4f5a76dce17070e0e949b44df9839600bc007800d001600b44b9935713920ef49ec801d1bf21ff44e889d719662f849e68edb144a350c4d786850d761d0481788269db7003c005800d12e600bc01685671db618242a5901117661aea9e6c1cb001a003c005935713920ef43fd8a21279a173c9e893d5821234d29e8c7fb1442175c9e64f319e6216a29e6c00d0016003c4b9935713924f6400e8df90ffa273c6a681cb077a00ac01493cd141a46840a48a2501d2154c79c53cd801e003400593cd134636b44e88c6727a228948178db4a7a3072c006800f00164d5c4e483bd279a268c4b98dad13ae3d4c9ec801d1bf24f445f089d118ce0e9c0638e17005e00b42a590110d761d049ea87710ee61dec4d78a41103610b43fc88510b720dfa808cbe11ea600a401686710d0a28d43b990110f8d4f660e583bd0e064bba9eac1cb077a00a401693d504e6089436692c50da61f942648584a7af10b442553d58396385c17182670f8235fc3bd93d3885a29029e8c00f001600344b9802f005200b435e86b904fa1d0434282e3146a1dcc3e05357801a002c00793cd13460e849ab53cd8396385c015802d076e0d4a46cc8d9046d4d5e007800b001a41743a09357237200729e5c2c727954ed60ef93b4a7970af422653c5863e15644a6532b812a2eba8bec48f175d286624e932b1b61072e005800f001a28640e58a1d22fa27145c093c3a786274298cd3cf17014bee65993aaa373003c006800b25f545f698c93cb22fa28540e58a1d1432385c015800f001a002c0168353079e0f44405896d12fe4f1400e82f1279a102c2088a41103e071c4268455205e18ac8dc8926a78b4f4452081cb143a2864208800f001600348be8a151c2e00ac016835307a225fc9e593c4a7a34c6470b802b005a45f450a83531016017c00693cd0816207c70d8fcf109a4bb43cc8295035a0fe29e6c00f001600348be8a151c2e00ac016835307a225fc9e581cb143a4f160e393c5089d4c668be8a1514324f2c0e58a1d1c2e00ac01693cd148210441a9902f1056279c4f68cf110f620042278a3d038e4c629e7c619196d4f369e68609251a186451053cd8016003c006881f279645f450a81cb143a385c015802d1056279c4f589ed19e225f443d8801147a0d4c1e783d112da25fc70781c705e2113c3348a39081618ac429884ca5f71d143a892fb135e1a1451653cba2fa285470b838720f54f2625b8a24a78f184441553c592424f0e659902f10554f062aa86110b054efe25b822f0ef63f929dec2f12777152c3e353b981d24e4a9dbc1ff06794ed60eb833ca7670cf49d8c29f08994ebe0e28ceea75b1e6442f53ab8c32)) (q (ReplayFast.packedGroup 6 0x233c2c18337100150de1c08a3906fd3a1e4118e86a86350c41a954358802100c0315433864e1a241a986b72863062415b80629b0f0b2c31b91810aa606742d285231b0d50be43889b2a85b183c31885e4a8570cc419989c6a85310e43d28850a4c70afc93153059832353492985a50b561e3c3f2855d0abe4c12929cc191a9a494a4d3c3cf07a2012219cc2a30672015c443894d134e1a4c0ed875f0d02218aa13c567284d059e2bb864f02ce1802a13c5c70b2950962bb8575138d508e0c68062a25b158489654219f562404a0fd2b70d3d50763ad8dfea837504ca0cc657282f10c44265415885e212aa09ca910026004400a89c6a8231a1c34489c6a81f3204415940d8cc233baa05c83719ca4d9c1608b9c8d43009c01286a0a8134f1418e8868a80f015c4d3875ea80b1a4c95b540381b2037c0b652f58ad24bd46c1540181924fcc65f8e2ca7ff02c483953fd950a004c00a801112fd4ce618b9338a7f70c5c1c4836a8c2f152430b8a20a7e7071430d8668a7d31fdc1be8381278706bc08a5381831203829bbc77315f54dd6426907307094d76383805b0e0a1dba9a9ce8913723832977c08f011609dc4068272a5db0bbc5de52e580de01b403885510ad216943168aa0a51f1edc22a400b80164a3a963c00b25c9305e0058c16a2a7002c8a9509d80164272857c00b215d01d60058074a0ef002c83b509b8016426a52cc00b14b101ce0058072807b002c01e4077801601da01fc00b007d425e00590968083002c02050b1801642c2601c00b18053fd60058ff4a0af002c82b4fdb80163f6a602c00b18092f160058bc480c7002c0314bbf80162efa94fc7f10fee181441e8606a4b31fdc2cd817101c148661c592c6a297190441a4f8380161fdc7c1507b90f611527c1c5c7212d31c63a88c1287930f247c14bad8a2e4a7a14cc06b11e20a6251ac77b12e528b632484151075288631b8666942b127c24b8bac941b16a429085a6940f08b48b686cc84cf002c01f803d062a0c5c72889c6839707f418c834080bb03cc0974029818e00b200fc707102d003e678800d8de61ffa005c1cb0052002c50683b9077e4e02005ca35145a099c007800d001600a40e5801f142a0eec4e283b712da1bd49e18804803f007c02e89e7144101760148267146a28b40e5800f001a002c678805d13920f041de89c5252225b200fc05d003d28060d4811480bf1bc495f405d80be017419a9376803f002c007800d146a28b40e5802904ce281c00f89c907820ef44e2896d0dea080c40289d11a0634341a2833d01861f9c34e869f0a16221c9fb8a00805b1bdc24e8c710059418625b902f8ab618b42d24fd58c9e16fa7e5d29713cd29061018a409e9f1b7c25b849d23d13a7e02293e89c2f18544154a41818e0d1251ec1110709288651a92b314590dee06183448057191c6ad40298056288401486d7001e0034005837b138a099c9f7402b84ce00a436b800f001a002c1bd89c5100a2744659800f001a002c4158609005629c2508c82b0c12166a017c55b27e500ae017802b26a90dee0148f4f04ce072c007800d001628444e58fcb06f628f45208d35001a002c08a8079048529060e58e1700160df41c0842b022928f6007800d001640ba508ca35145a0034005800f20f6268c36b849d147a25b45088a41131631dc612c6190b01290651a8a2d093a1b5c007800d00163a7c016914b003a0324060875524b128f651a8a2d001a002c007937512e600742a58f7d146a28b424e800d0016003c83d89a31316263463b893d120e135c25b89cd25da25fc063858514631fa419f402d84063f543f38c14805300a451e8f4f184a00b2508ca35145a1bdc006800b001e41ec4d187e90aa6089c4e692ed141900b6005800d001e00b47a7407f834611a2016c973003a4d7440840299e9e099c51a8a2d0396385c014800f001a002c01686f3100a275c5f08a31142209e411f92ef044a25cc00e8fd91fba19cc90c8a41096e1b341bf89cd0ee21dcc08889af00fe206c32a885094633d3c9a98267146a28b4379880513ae23944e88d031e9e28c451a8a2d040641829fcc785106d4186005800f001a28d451686f30396385c4b9906106fa08947ee84cd04b528c651a8a2d0406471451853f7892219dc34f4a019402007c18d831910c5168e07485a2a7eb089413c53f38c82169a9f8c1c7025d4fbe9e78804a7db1d6c99b53e9896213729e4c61927914f7e4919066a7a7102c83353c9a63e1fa46d9528d882a2ef28d0c64110713d3e83d9380944b19346c14a1d8ab618b42d34467a76a21a2133c00f001a002c1c3826713964f4c4e2907b1346119c1d08a1c88cf003c006800b04ce272c9e989c5070e41ec4d183a7141a0e945088a35145a00a401689730db619cc7038a2513ae2f842338273044a1b447a785c927913d3e51a8a2d001e0034005826713964f4c4e289730db6381c4eb8be1070e41ec4d183a5142219cc014802d074e2834512846704e6089436881cb23424f22233c02b00520c2c23393df02992896007800d0016099c4e593d3138a0e1c83d89a3074e28341d28a11146a28b4014802d0db619cc70389d713b22f844be928d0b924f7c512830b096e3d3c139528d8016003c006826713964f4c4e2838720f6268c1d38a0d039600ac014814d23424a340db8a250c12) (q (ReplayFast.packedGroup 6 0x23c0fd8d2d0fbd07ee64c8ab10e421c1c5448457093a2aa46dc81230ce229140408a050ee21e643968ab928ce36ac30c875d0eb620d4730946913ea2a744ab85cb0b1207ec0628a84a90f154c7b84721955236e464c8ab108ae19c43908a9d1c56154c25b94870ee21e647b786371571521e048808f0fba1d0430c8d888e4336e464c8ab108ae19c4048808f0b962a14a4387210fba34b63a094668e43326455881230122023c3b887990e421cb455c87e31b56216454a8619038e34b2a43cdb90ce22ab43a494669e3b36ac41a4c998dde1a4422b81230fe632645468f871e3a2a642cd8dcb01b25216346868b12cd3c763a8867128cd3c363a894669933115c3388c991e3a3c3455485c71efa2a62a41c80b100e09f278ecaad08963c72786ca9d1552326419a869108ae19c4522808100b62814346868b0446259c04984b70ea25074638869b1d4208140fe8491151221a4977888b044a187c786535d95521a3402d83350d22088c22b806f0e823a8454492ef04924d747044dc78ea23a8264cc12308ae1a446e3947d1532262c63b849d19322a142e593e51539326609186911b8e51f454c849d131631dc0638c98a8fb1fcca304dc7931624f463b898318320cd434884570ce2016c6e5868d1552088c6e385c70b9a2a7454284b70a961b4426f8225008a3c969778a889b8f016419a80b91532039c24e85cb1b8e161222bc1230fe63c9454c85950902115c253547b8ea2136434d445788ae2ac43f981231e4a2a642ca84810b2e1fb4338806f00da01c434286891552130c55684fb12ce1b8c3b980a7014a18142e08aa1153a156c3168f7088af1fcc0918f251532165422b8091011e01bc038885328fa2a9434286a50d5251eaa3ec7f302463c9454c859509021a44253547b8f5e1f7280ad3d1089d3c9622b81230fe619c40389015154a51ec558885910a62a5455c861928fa2aa436e8e611b222a743a48aad0d1a1a2c4b384c30b82043c0818a91150a35ec0e38f24a9031864439547ba02a2a94a3d86710dde519aa3fc9e9105151f63f987ed00de01b4038862b0c6e2a742de85bf0c6236ac2428aa109f6180434680ad12cd51ee80a8751154951e60b587330c0951de3718e0c9b571fcc3f68daaa8e717f455050158d0a2ab4554868708ae1fcc048808f00de01c4a398ab110a61c0455c87af0fba1e143a08619104e130c4f08c5b1b3620d480a8a9ca8eb05ac30254738d0a2ab4a388aa888af048c3f9880f08ae1a1438086a515522ab45588595153251c67ef861928df26dca36ccb310e5396e72d8a88a8d7152c24e87bf257a1a6a22bc457157251ac5588aa5254e2aa2a35caa508ae2ae440786d71026048c3f986710122023c3838aa915123e1c2ca8a99093a519c3a0875d0eb61f7c3b894690d3e080c54683cb07762a5454884111ea330a47a854698c321c1c54486d71306262c62d8c1918ee366c7a892410d9616248b384b11bd9115e40786d702461fcc22b8ab10e022a947c38595153219c478294678c323642782c091011e1d043a48f04a8cb1e645564f4b9f0e165222bc7b11026203c3f6806f00da016c02c807108ae212c7a58aa9154a1d44a32916f08123a9c1ea8a9124322a22a32c7b1079e1c2a22bc81302461fcc02d80590816115c54a8409079e0f441a68a89150a165c1788a99248618644908cb310f951862cd8f878902129a5e3ce131552023c0468f87153a2f1c9528a851d4e2a44a318317071a048c3f6867107aa2a24375842710961dc436689911a1a485c19f91a715313e1e5548ea71522518c09187f30fda01bc036807128c2154c2ad8a99154205c454284b7207e18ac64e8f870bf9518e047808b044a08bc54483d50e0e09eaa30cea715220c5c3f6808f011a109c234884d10960f5c3cc8a85155a496c31589611c91517e18b84211521432e2ad90cb2341517665993ab153136662cf945b070e0234045806f00da01c42a986191b3202e40a280e90236169c50e80b1015a18ac3008aa0a8b70234045806d28a54a1e9438aa8a8b3023404583b9029549ce5228a0501ea0d8c939432190d60c82a2bc60507de1cf2a29c14d0296029408d544fa6461f72a24c8fb13b21ff2943c6e70c6e3c5c4eb89cf17c24a1c793cd4d18b62914048808f0102281425b8da50b56494c3f2855f0aba1dc43bd87850f1e20e43688ab1155a06743b0911b1e4e1f72943caa5250e1824a2452878c6e2a9470389cf1a9a275c5f089d11a1a01c403686db0ce60234045806f250e2a14a2794550b2e02e406e916f28ae03a40a583870396514aa2bce07139e353425b85aaa8ab12dc9725453896e353462d8a45010228142d285ab0da2494c2af855d05921e3c69888692897067444b5287954a381c4e78d4d289e512c9438e07139e316c4e88d0319e21b6c3398a450102281434d869f0546366c7f6875b005634c43c88bbb173a51460ce8feea89f2a64a26c5531b49512e70389cf1a9a316c36d8a45010201bc0368a0500e215442b685690ad64b942d38967154203c407681d52342406416592d8a89329140408a051c0e27444e789d919e232cc62d897d1fda209c6cd802b1a621d743ad87910f862ef2a23c0dd0b2d51165d08ab0a8870cd45d35441a54e2ac2a1fc4b71fb950f638383c5102150ee5ca84a6a87320ac4f3895719e2) (ReplayFast.packedGroup 6 0x36620e5c6ab03f62ad43f987ed00de01b403881cb0d0a1a1c34484fb12ce17f45508339153a174c5428497153203542cd83c9140e31644004497950a156c343868912ce07ec55a8f65092e0f26047808d011601bc1c3814302022a441248399072a0e3c5448a9507922a327b2c61103f62ad4338806f00da01c4069943922dd174e19c81cb0d0e1a244b381fb156a1fd408e8f65070e0e9c1d78a8d1512086c1a980d90ba53d96036806f00e21fb43f986ab03961a1434384fb0bfa2a8419c8a9d0ab607ec55a8aa90d12259c02d8295155a1fd402c88010c2a27444eb8a9924b62f84503859b014e03648b7831715220fe42108408940f07ec55a8aa90d0a2ab433886e7096e350c3658ab10ee23ee219cc06d00de01c43f687f30d56072c342868709f617f455081fb156a1a244b38339150a281c6f4ccb11001281e343868912ce07ec55a87f300e20e6c548810f209518560fd8ab5092f2004225c9d103c332cc9e341cb8d5607ec55a806f00da01c45528f6508961a343458aa912ce381c04989d118ce32cc0f08387092e45bc6f48a9927da072c54e8339150a031c9e08a0686731fcc081904a839707ec55a8e0713a2319c6868cb32566072c0648553148a02045028339142a185219cc0c91a0619c45228081140a1a6c34f87510671072e2a98a45010228140e58e2d0b0a188c31092fe9bd301c4037806d092e45bc225868d1f0e07ec55a8aa51552381c4e88f65139e35344eb8be10d16259c35587f30fda166c05380a51b062a84a348de9153951a634587f3209537a63fa86710ab6253418b8a91096e1b442d282250c8237a41c24497954a07ec55a844b1552381c4e88c670d161a344b387f3092e5184714c68b0d1a259c55281fb156a2aa470389d119661aac037806d00e238a454c4a07940e2a829aec751156138a650393c71541281e3f987ed17a918560fd8ab51c0e274468186711829078655281fb156a2aa470389d118ce340c345868d12ce1fd43f9867103c2125c1a981f70d3e12342cd8c151531125e35587f30fda01bc03680710172029c06c860115324f0455041e1954a07ec55a8aa91c0e275c5f088e513a2340c4ed868b0d1a259c04987110d561fd43f9867100de01b402d807122de088c30a875b0eba38a45448243074a080c34f8a07091a428c0f0846d092e1b4454c822f0b362a44052838083c32814040888b148a07848e5c22910d1428e6868cb320aa0d120f0ca4501022814445888710d223ac18c828303c138a655489670fe619c4047808b00de01c413982250492130c36884b7153a043c2e2461583f62ad45548e0713ae2f844e88cb31a061a2c346896701261aac3f987ed0ce22914047808b010201bc0368a0500e220bc711869b1d4208140fe848d0a122a2413982250da211b443188870c46185454c8aa10b36029c300444b9eca2a943388aad089638a27b2caa503f63a12355c1fb156a1aac55c8f65154a18ac3fa87f30fda2aa470389cf18b620d441c878508162ab4346868b12ce51e48514f6583f62ad455c862b1eca2aa441a89f519e23c5a7b2c6851ec93ee6048808f1f0e1a9435487dc9e4b18646d14f1d8f0a34b676788348d571aac3a081fb19332ad443ecaa90dce408a355c6ab10fa2ac46968c990dae07ec79b8ab49a5b1aac43e8ab119321b5c31587f31daa186454c85950b3607ec55a8a9d0ffa273c6a689d717c2274468680b90fea19c4048808f00de01b403885d5027e037409c916f155212dc6d292550da21fa43b882250fbe0e0442b8a9116e60cfa43ec7f31a5a165454c861910f934b643e8ed503f62ad437c8d2d13721fcc2e785d50b3603545548fdf290a2ab276ac06f00da01c4326860f154134b60fd8c31156921f60fd8ab50df2326c43e46ab8c5601bc03680710d561934550860f1a5a2ac40fd89d3156936ae3a88d8e9a5b120464c86a5094d1aae24084a7090201c434286891dc6259c3f987ed00da01c43554c998122023c3ee88410fc51aaea3a865888af1d147dc41fb80e207ec55286850d0e13ec5568aa902461fcc3f6806f00da1aac55884570c5617f45508bc79fbe183ca3744578d562ac40fd8aa515521a1455684570a961b8c7ef89b9137e3a244be931d0cce2a7430c85c715311c9e30888268d5707ec55286850e021c9c3a0868700e2130c22b87f30d562a742e385cb15322a1430c882713ce27844f58957116a316c4be8c991572214c5e38811152a0e1c0e393c90cd22a343158fd30b8a2a2407491ca993301c40fd8aa50d0a1a1c27d8aad1552048c3c28f1c8d5707ec55286850e021c9c3558aad1552115c3388091011e022c25b8c990fc2202c429827d15722a243c28d9b0dd63b5264cc1fb154a2aa425b86850e021c9c355874108ae19c43b8882913ce3a2436586d50dd6089479247278122023c03780710fba1f8c42987ae83f7115c09187f50ce201bc03680710d2232645588db9155207ec2e3947d153a02e46e584b70d1a1a2c4b380d9014a45bc3938d2d101a1c1c544943704063074548472780e201bc03681fb0246115c348947d1b961a34345896701b245bc0538aa90b8e2a7425b87f30fda1c9c9ae860513062a846a6902e9a5b024404787dd0ee21e643658ab90e432f844fb8d9a83f72a646dc84571c563264558872108ae201c6dc86710122)))) (q (q (ReplayFast.packedGroup 6 0x1b4038876d13261d443a48ab1155a11d43ee87df0dae216c403812310122aa4339822f1ea21e3c3c891d313ea2f5c63d8d7b15422a7431588210ade17f449885bca3a71044522808d011602045028e8d1d124cb41b886d1063a0c7c07484b1029621a454280ef112d3d467a88aa893272a442088993155a474ca42d021106d474e3c28aa89de31dd4778499395220034544841113262ac473d8ef19de23fca4c9c06d00de01c45488f23154220840068a8923a62a343b684110396024404784750fba1cd436b84f71be22aa43fc867328ce15a454c476d8d22016c4c9876ca3bf0b94449499395220034544874123a6264c54651d38722080c18b8ef51051264e036806f00e21d047918aa1104220a44f08c5b18f62a742b792fe88eb1dc441b8aa913ea19cc36f8449845e264a007c3f70ff10036548869103960244047806f00da016c03884491562003c3b8800d156a1c1c3ee87410eda11d454683cf1aa20c947918aa110421fe489fc5770aea259a791c60f07662f5a23ac41108ea4b4a6a8c08f011609f40f1827a801b2a441ca800d139e316c208940f1af5337e149935697af18c46bd49318906130a25ec5730ff1003e54884bd156a0e54498800f13e924c61af8a90897b2a44208883708922ac43838a910822023c045806f13ea11d454683cf04fa09ec107824888eb3a344808123011e022c1c4831727f611d425e822515322a7413b8bd71f8519de41292fe897b023c0458389062e4fec5e78225150a0f6413d44759d1a2404047808b07120c5c9fd822504ee09ec0fb83d91d2e2a12224ca910822112455a83951716276c43d91d3156a0e545c589cf18b6275c49d86ed082211d454c84bd106d185e2e485be897b2a142088d5104962914040878318f62a742b385c9209a35ec2a588930c5621fc2de804723bd11d655a857b08ea2a742e7928688eb092c2cf8b8b139e316c6a889d7127627446338d030dda152c24e84e109ae011c43f8881126211d467d84bc88eb12740408a050cee11d49fb8db10b020a8c89f44498f62110c41886911e46112430b8a8507b2172ca50885d1ae5185e22486911e462a64548841100de01b403881c70726185c31586311542337c2b7811d024601b47cc854b0dde127426b84ad0b8a044c05694848c2f0e4c0e3841119d235ea224c6911e462a645488a9d0c6e154c2248a851c92238c4fa8c7a88931a447918a99153a154c31b824b152210440408a05023a152c377849d2986254c4ba89b5126a185c2c0866d09c211240238755227e2202a61c6371a9a527e6d28aa88c2f152c31b8a450102254c4ba89b5123e24d49a2866d0c2e138426b81bf008e12cc43f949f1126516e3c187c69e472a442a58f23153a530c54285cd07b2516aa61c6370822071c66a89750cd93c8e091808f011601bc02d94270ace171c7e184a7003611ec2e08efb1e46088c12482729baf02e46eb54c190ce0bd2a5fcf13150952f637c9022a977156c3208da4a97305ac6c154b780e215a42b6856b09f22ffc4b354b583961fe2536c4a314d952ce25b9004a96329140408d56a95f1eb47fb54ad907206742d354ab8e8252a66d08960a94f188c41546218c4212642c054a58c223b3aa51d39b1af55286046808b00b205340a580a501c9527e5228081140a4bb617492eca93b1d6417787c0a937102c22650cd86fe43341c14cd1886e3342a4cc7410e69525e216884ca92b255ca49c9e7278d3d3e7a784b7260a24d2a48c1eb07f1523e2ba87f8a91b1d6482e548ba49a2eea8c7c525231d33666a68c5b19b152262bb816b290b2094300547d948a02042098415173951e62098791106d261637e804507522612a39c48d0d6951a64fa89f312ae32cc2c09439904e2f0e2468bc2a7db20ac6a293c0a6af05ac4b352ff8396390a939c1f704b502ce059919f8662259a8b9c5170a4a1efa7dcc411179d3e1627b85fc9ee71e0c5ce4f658aa635342d38c5b148a0204502883510721e0c3c0819d173a460c93980ed22e53aae755844c9eab0bc422a4e5f88fe1fe2714c3951cbe0eb47c244498892382a6ccc353014a3f6a6a1c1bd0cd131fe3058aa0940f121426149098f6e1142260c485098120f6150844c8d570e14134837e87931ff45f4869e8673370c6a141fb8376113a0e5c1fb0d121a1c4b381cb107a2424038868513b907ee0fd8ab5039618245548aa5196e381a0e5c1cb0d561fcc19c8a990b2a0f247c3449793ae1ff21e4c7f30b2a12040fd8ab500e22aa426186e71e861ff454e89d717c2281a19cc33901721aac0fd8ab50fe61fb4037806d00e20f243428687155213ec2fe8aa10dce4f046338c96879307ec55a86190af62a943798c3113ce0f24413433983f62ad419c8a85092e0e9c1d686159bd62a322e9c7490d39125e35581cb0fe6165c54c861903f62ad43f6806f00da01c424b8a9d0aa620044e88c670b02174c63f86850c2a13eca394c7f9ee62a622e9c6871ee5125e0fd8ab518fe1aac0e587f30b7a12142df8597153218643f6806f00da01c4659849712ce02b4300861515410f263a48e2915590ce6355808d03961fcc2cb8a990c3207ec55a808b029a05141c380e906722aa440089d119660f2454e85bd090a259c24bc6890d1a3d5455243c983f62ad42a993568673072c0fd8ab50fda040c0808a9d233e) (ReplayFast.packedGroup 6 0x39fc0ea8679044609cc55482251c09405e6a6855f293d39fe73c85c9153a18dc70c89cf1a9a483c5228a0510c638644e88cb319e2020450292b3249d11d6038806f00da36e48b78e19139e39e42e48a9d0c6e3534907901708ea39fa80bc6371a9a316c5228081140a1fa418d83191a6220d466c85a710d20b2ca254e7f9c322744686807100de01b46dc916f202e39fc5248a88a02f01c4037806d202e45ba73fc0fd156a023c045827315520894a1f447581fa2ad4038806f00da36e48b7800d152a0f4c1df8a8908ea2a4273cce1913a23434038806f00da36e48b780fd156a003454a808d01164a1c54e8e7f1cf22a4418b94cb07a611d454454cb811a022c6eb814c9c3301c4037806d1b7245bc07e8ab51b5a2a143fe8db901fa2ad40068a950d22016c36b86f515120f4ca658e18a85b053c037806d00e2138ca1694d31541518e2ce85971c5715ac2534db9801a37aa680c8fd067933761b78d0104b503f607e8a990246003454a869103962aa433986dd1b7253947158cdd003215b4253859b01523d5a66ecaa928c62a7431b84b700e20fec66e85510ad215ac7b7896709f21dc45ff4cdd8b9a518c036811515522a7431b84b7150a01c4091806f00b601648b780e10b36129c00d82231a922aa40378a91049240fc9778cdca9cb1a440068a9501fa2a646dc812300b25324a7284a70ad6538c2cb54e58b3a538e0b88d0f01c1532600c856d1499518e09180591f86171ca1391411a1e129ca20c01901c136e60068a9510b2510207ec0fd1551306e1d1916681fb03f40068a9500de01b403892a70c322ac442c8a41070e0f2c1e083d507ae45bc5488a89150a0c5c10194630dbe3a5c60d94ce9483023c04684691433102c4ffcecf106d03f6339800d152a024404787710ef62ac442c87df0fc21d0436b9466801b0244047800d14821dc450c80fd153a36e44ff83c515521dec3398ab10e0e1f74704874103ee1a7440a8bd10b8e27a47a7d37f153127fe50c800d01fa2a746c0812314821a440e58059151227fc2b38fc31e9e038419187f915521e1476f4f4f8246509c61dc019094d27fe54c8a1914822aa430c8785155a1dec5588673001a0d5407e9167153a0cac6dc87711062072c048808f00e2011424e8d9118761d0426e87df0fba12b44038f4f0fde15bc2b889fe9e9f072c03680710ff216f4410865a987700341aa8a1901fa24dc49d8cb312f6532207ecc3b150a03f454494e315322aa437b8637148a02045028f4e81fb28645208771001a0244047808b078a2aa43bd86730dba12dc55887071c121f7413d81f70e82089407e869ca9c7286461d8a85038e18dc52081230ee229140408a0515120ea402286f715521e1425b8aad260a22c449a813509ba02e424694b70b355386405837ea9bf1bdc02283a9038e0bc42a5866d12f225ec6ac8f991ea6097c8a686991c1553769248668987730ec554537d8aa64df2a6dc85d21c552a631b85530c3252a42d24c3b801a28641e3863714821dec5588c3b153251f630c8e6098770234045806f00da01c42e68f13102a05340a5916f0e0e02e407484b7151216ac1ce82031876258250ccab514322a74943947d29b304742ea547d94322a7431b8ab515521b6c3fe800d06aa29043c78791139e353462d8e5b28b310546984e5b948a020444b88ab096e46da718c06f00da01c431586311542534c3004e29854211526d8c50d0a0e19ba50ccab51552286454283ad14821dec5588771088620c49948091011e216c3ef4a1995522ad40068109143238a472d4a19801a042455a8aa90db61ff44ec897d13a2340c52087910f1e19cc0408a050b922a647188db114320a8c419947d27e644d45dd4e5b8db61ff44e88d0d011a022c037806d00e205140a5945901720f0c72d916ea2d7043c05b4a19893a1ff44e78c5b13a2319c6818a4501022814a6c8a190b12161430d87e51072339460a863d054645aaa6cc49d0ffa273c62d89d11a060034522808d01160204037806d140a01c405c814307720f0c8b78a89040603041e493f70cf220e467288690c7a225a8d5c63b2355535e31e94d5882a20e2520cdb91481532e6a88222a9935314a644a41801a290455a87fd13a232cc4e78c5b29965322a69c4f719bd533e33986cca99701bc036807129a630a631b8f6a9483532c614800d0656102c1aa81cb00de01b403894cf15321fe4a6a89f513f22404471897d298a46040748cc906fe45bc1c383c7078a2a145208a88a9ab0cac0e587f900de01b40388d9b29a72a742b794d2a98b2a748b381c729894f261cf93c8985301bc0368071104a2a8461486311dad533e006832b039601bc0368071299e159ca6487f913c2209462d94d3954253463188834a99f003419581cb153a18dc41a89f31966392c61487f89c970cac03687ef0ad215b42b58e4b12ce0fe40f5837d070a0f1c08a54cd8ad22a82a65caa929962a7431b883b24e227d2a65d1d3156a00341aa859f22ce071c41b89f313f232cc4be94c52993072c6148b8ca98f0c8c95554c580de01b4038856f0ace2a8454c86310c1619a2a61c56f1719474e61c88369ea3460454e4c2980de01b40388823104a2ab4550860f1dd5264e3aa88868edb104433986df045e30a4366447584063f82006ca91001a2a241c88411088620c4048808f00de)) (q (ReplayFast.packedGroup 6 0x2a5453c8e428d2b003455c8f0521ca21d2059c0ab15622aa4339800d15722914040806f00da281403880b3152a215c78288750dae1a6c34a916f040608140fe8a890e0e2ad43fe83a7283a12444e88cb31a1a4cca34acdeb0167003455c80ab156209a46be8a79038e1e6440d81cb010201bc0368a0500e21a543fc832522de080c10281fd073e460c79286090c3a187c5dd88f51b96248c490890119664d4c23580b30c023b5431588e3241e2a72792c79910363c928c1c06f00da01c4550860f1e4b20a473cc9eb13da25f443d844f08164d243344a7980de01b403885670ad22a7453c8aa10c5a32743078d1f15691a560558ab1001a2ae46be8799103609a40e580710e821cd434a8a8d1cf213e419290749cf3072c2b484f71eed1a560558ab1001a2ae47828853156a1a543fe89db10f6274465983ad0eb61d740e38081140a080c7f58dae9cdf071c6e5c44f08aa0afc17a4daf889e11545dd82bf11ea0bd26cbc7991036215c7324d7d955a35f43a48aa90c12048c55a86db1b2d35f655687490d2209a4554867300de01b403886dd0d3612346e585670ad22a7455084b70c1e39e44b08cb31dd509a654c80ab15622aa4339800d157209a44298f0510ea1b5c6d74875801a2ae43488091011e1f843cc8d7c84d32a6430c80ab15622aa408e800d1572072c0388ab51c0e27446338cb31dd62ab440d879904d21d04782873510ae2a5468f862b093a24c42eb85811c7a15442de8a9c84d32aa47928e068157003455c881f155219cc3a886d90d36123463881f70f62072c134887510be048c05587f91cde2a248c185951bcd460e047808b290539be1018e6e81572aa436c875118e219cc34d82690f6221d442f9183153a048c54a81f7023a01bc0368071015645bc7508a8925de089433984b70da212744cb92c5153102ae3fb811d011e022c92c8a89079e09cc1a98225015612dc3688fdb132e4b1647d8e78a4b315440e3811d05e20ea492c83bb25b62a4292cc7f706a602ac22a8fdb1246238ca2a5183824612345548673284e379ea338a9890eb09a455487510db2003455c8855156a1ff44e88cb3105e2aa433987510db21a6c246811d00de01b403886090c32183c54c8aa10ad2166c0e580590ff24bfc05480e084d32aa436c806f00da01c41348ab50ffa27446598de710ea18643078a99154215a497f4de795521b643fe89d11a1a32cc33987510d3631c4037806d00e245bc95981fd1bce20bc30e849126a5379e038806f00da45bc55486d90ffa274465983a71fd61d4475092b313ae3d4c3a886d90ce60204502941d0a96382c5dd92c511ea1dfc1794269955219cc3a886d90d36123463881f7023a072c037806d00b201c4091918322de3a8410281fd15124bbc11282691026379c2e88a9d283a124425b86d11322265c6598d0d11f639e49a987f90b362a540549258a6a729140408a05073e4cce94c8feb175d460e55486730ea21b6434d8c7103ee0fec54a81c726662a249a983bb152208bc8c153538f621a443858810a667003455c86d90ce6023c04583cf04e6204c1128de7153a152c25b86d1132e4d4c4be8771271e19b2134c3c504d14bbe348805925de127454c946329920382134ca91155219cc0e5806f044a092413481ed101e1fe46f38551153a03cc9ec52b1802e078c7ed52878ae615c44b351d1862e0dba6e5cdcb0b29460e1d4804505e2097447289251c1d41ee3b88e64a02f31fc54c4f65903a212273fccdf1b0503ae5228081140a03bc0758b9e9cf3159c9728a9c9c3319e40eb869c8f2f50bc3cb4ddf81724d526dccddf046d134621b837c87a71f041b1d07b138103f64a68960801b003407e8e84801b38644e88d0d00e201bc0368db922de03f455a800d150a0e9c1b18a8904060f4c038806f00da36e48b783631512080c70c89d11966340c5228081140a3fac95993712562222c268831b27ee21a2268ca05010203f455a807100de01b46dc916f001a2a141d38e1913a232cc9598feb1a060d8c544937111164ac41018d0d148a0d044a680bb27210f4e3f4833c86c738644e78c5b06c618ec6ad8aa886c703f455a807100de01b46dc916f001a2a141d38e1913a232cc9598feb049627644be8cfd139e2ea462d89d717c234345228081140a0f4c3ad888f177623741b18aa9280a15fc5ce81bd0c7a19b441c91c909aa13441e486d103fa08da2bfc79108eb20dc16394ce86c70e9c522808106c50f4e1d3905c86c70c5c9b59333173900360068a9500e201bc0368db922de11d41b18a9d1b0e2a6408e8e1913b225f44e78ba918b627446868d0301fa2ad45228081140a39e4548838f209a39fc1e98a8904060d0406480c10afe25348c188a9118e03ec0e4929d1a2a2e7273fc0fd156a01c4037806d1b7245bc1c7800d152a11d41b18a9d1b0e38644e78ba913a23434047808d01163f840fb8203151209cc112836f01d240b40a14e7986c62a740068df91529361e18a945f062e47445484363953238644e78d4d18b6003431b855322b234c441a8cd91b0e0d8c0ce82cb2961361e2a986371c32273c6a68c5b13a2319c038806f00da36e48b78a45010234c441a894d0ce619d47b28d8688eb38644e789d717c201c4037806d1b7245bc07e8ab50d22023c045805b1cf2172454e863708ea0e1c1d28a89202e) (q (ReplayFast.packedGroup 6 0xc54047808d011609f413d81f706860cf40638389150a2a441bcc379028529e642a83d51cd121f602c8dc901ca0234045806d07b207b6a5092c50285017e0068aa510fa2ad402f9391150a1c140918aa9270a3f0c54e84b727b2166c25181ed15723aa431b8a791e0e35444b3936b01d216ac6eb896083db0034552887d156a048c9c2805f1f862a7455484b727b2166c25187050396207c3fc81ed285f0ccc4b341ed801a2a94047808b042207b413b53d98166257c972538590fa2ad402f93911b92072c02c80e1270a15b40548d86a7230034552938f8e0a3bca9c2cab900be21f455a8dc900b22a140708019014a29e4783936a94f301c4037806d1b9245bc0068aa50e0a0f541e28a95152229e49bec41127094dae00b8ab900de017c43e8ab5001a2a94382808f011641ac13d85c704922a74754837f081634c44f98dd79966375c4134dc9801a2a94382808f011637229aec83915714d4e31d8d5a97cf2f9c40052af81ba4a0e1e68352a33f03742ea4f078666467a6e4c21b1b913bce2e68e4b87b220526ebc06f00da01c4304860f15422094a5c4d87903e1fe202fca8900be35be3758aa894f3048c3158637153a3f0c2e388151df6303249cc41127f5017e02f9023156921d60068aa50396016c1998331064a259c10f84a30d761ae43b0870e8ddb2094550436386563d6202fca8906c62aa42e38a9d00be2a1402284b70dda2ac42a589390ced1bb60068aa50b8e2a7425b805f150a0244047806f00da01c438086ed152a216494a88110fc22a441c383cb0ee208bc079916f0da60c5c40cd33b13311bb60068aa50e0212dc02f8a850246024404786ed1572214c3f087711d964aba376c3a9038e12dc0228a450102281431b930512ea22c449a8669026a1374059928286c700345528a8906c62aa43768ab10e022052376c05f150a0114091854b0cee3e648a684df091a12dca138a9c8cef152c4bc89b9170e382c3df8a9505ce0bb43b88a45010228147ef877b0efa2ab455c91ff103621549c743639512017c542800d154a2914040806f00da281403883870cee1c044048ab11552152c1b18a9507960f048b78a9101d625e44dc8e0b0f7e3f7c17382ed0ee21dec3be8aad23fe2ae440d938e81d708bc18b854b008a35647468f9904ba096c1b7914d09be0b9c0fc846d096a03aa1b1c54b06c519de1c38a8900be2a1433b8ab10a961bb454a8363838e0bc41b18b868ddb1bb442a880e8ddb2a2402f867715622ae42308ca515522a743bd8ef28cef00345528091011e01bc0388e150cee2a5442c87e30fc21d843d7467795720e1c5448a85008a01bc0368071038e1bb454683bb152220644588c5b17ae35ec55092130ced20660918135026602e40798fc315391bb654281c708860e1c544804502460cd441483db13ce27b445a887b026a113c05c840b0b2e3f0c725405f82460034552806f00da01c478985cd22de017c558870104d22a54414839d13ce240440a83c715221bb418b8dd684d3216440c405f80e201bc0368f1322de173408e808d0116152c02f8a9501560f5c55c814b01d22aa43bd87bf1de626e454e91671d1a361c1c58f06815721540b8405fa0022e1a006c06f00da01c40068ab901562a141348a7910ea214c42a8ab1152a35bc789916f26a6279c02f935313d23d4c4f38fab04d235bc0068ab910ea214c558935d14f2048c0558a8507b2205436b8aa90a9619cc34d8fdf0f7e12345568771296e16529a9ca79105135be0068ab904d221d44298ab126ba29e40558a85153235bc1e888150dae2aa46f3c67328cd35be0068ab904d221d454c861910a62ac49ae8855152a29e40558a8500de01b4038916f294220bc1ec89e700bf017c544487594f209a40558a8500de01b4038935322de4dac43a870715522a24750898b18ee35bc2e685cb15324f9c54e4d6f84d24dac554867310ea1c1c4cd8a791bce29e4038806f00da4d4c8b7936b10ea09a43838a8915523a844c689070406048c0558a850d22438ca318813152202e41c38d6ea6d701c4037806d26a645bc53c8269024602ac5428ab126ba4dac871881315221bb41c3831701724c929b5cab104d24d74038806f00da4d4c8b78a7901562a1454c94a10c320e1c1ec8a89105e080c37892b913cd4d7613480ab150a17342e58a9926fa2a729a9ca7904d202ac5428f131ae62a642e58619153a154c6c48aa894f329e4134800d1572214c9ae52c58b96046a872c43706fd3a160f28220974f3f848b746ed811a022c036859721ca0512134c2690ea21bb2134ce85156a325c65980ab150a2e9c134800d15722ac43768749155a206c96287d10faa1a44a1d882b0c1218640598a9901ba166a5d3c2691562003455c8857174d4cce1498736a58b1bb40068ab90122023c3a0874928ca1f72376cab51d0a408a134cab5258a1b5c3768268a58b4b1455a52ef8ade314a962ca792045496695f92d2a3073f8454850e58ada159c08d4f25847a0df2782cbe70ffd37ae00b80e49afb103c227426990ea2ac2055c26914f246d40554a79801a2ae43a88f0515611a563a8921884d302ac5e889e913ae2aa40068ab91c0e2ad44299444816701bc03680710c32183ca668a98815709a40068ab901662aa433980ab15621a5442b8853156a1b6c7118749155a206c0e59443151a) (ReplayFast.packedGroup 6 0xd2440d867681d7167c5e08a79156a509c54c800d154a2aa43828a890dae023404589571d1203ac2c283871bda08bc1c88397152a2a1495285cb1572053430c877b01721b343f285829bdb0e1c54c8aa915120034552859f00de2a448b383231b020ea46cc8a95042a3a9c1218a41957218643bd84591481161636b8a79156a003455287050b3e2f04a1380eb1d123e647468d59116a255c54c8aa91512152c2c28a9122ce0c8c1dd8d81008a453424c848f1b3207dc10a825f04b650dc176822901d237b40984d9986463f6c6cc8017286d16162cf8bc1284e2a640068aa515521c1454486d7039608bc2c28a85008a096c0fb8dd68b0b0034552870515122aa411786d7011a022c1e885cb029a052c05c80e906de1f9c3f486d10b0a13341fd8e59152903ae74688b515322aa4544859f011a022c037806d00b201c48b78c1b1c120c5c11780eb06de2a1407485cb028a391c07285c10032130a704ca8900e201bc036916f18362a448b380c71a8e01140e38131152a03a46a44c1b8716306a53cc6d7186229e26ebc6bb1aa31d0402f4a7980be152c037806d00e21d143ab8759155a29e440d882115722a84318890c94f3017c3a087b114f132661f58f5894f3072c0068aa50d7607dc3fd86d700de01b4038870f043608448b792871fc228865c68a90921b27d43768979148a02045028fed0cda20d45dd93671ee51bb631d8cd68cef4a1c3fc43e9a8d2366a1b4c701184d0bae37e912880bf19dc1fd8a791442279c6788edd144227b443d89eb12fa27844958c5b13ce238c45a895714f22a5433b833506d2017c54c8619001a2a940e5806f00da01c417582150dda2a444868a9d0aa6160c1f487f9227e2a8431693f30cd249fc0e381bf012e032c879815687d30fa440f8cc91bae2ae2486ca911b922a2454a81cb0b3e4a1c8b387f9038e011409980e907d23322376c00d154a19dc02f8a990c320da454a8a791442279c4ab88e313c2316c4f5897d13da21ec1758215039601bc0368071121a2a7494387f9103e2ae45eb86ec921b19dc02f8a990c320da454a8a791442279c4ab88e313c2316c4f5897d13da21ec17585530b0602e463d8ab9001a2a9410a81cb011a022c037806d00e20d2c40f87f9227e2a843168a1d1c922432175cdc915122a5454c81cb148a02045028c990ff215446a8835307a22a140e38e0f0b0616043378669089e0b9417580c50a0a2eec5d64d518aa22a6405c858299332a64037806d00e20fa440f882515722a845eb8a91077633241a980e91cea3d4253cc67706d2017c54c8619105e0e1c54a800d154a023c04589e719e229e455a83ab1512086c780827c94f3279c4718957070e2a540068aa5011a022c0378dc915120ea41c88a8522ce2a4471680b902860d4c074821523022ae421b824306f919de02f8a990c320234045806f00da01c48b78677070e326453c8a95071220bc1cf89e7150a459c4ab88e30aa638b455480b9096e3cc253cc05f1532186441389eb12fa279c4ab8c99070e01c4037806d22de017c54c86191aa22a441c6838b150a2a24a5085cb14f22a7455c8e3d0c6e448ca544d5193ce238c1c3807100de01b48b783551d4e2ae46a88a890746459c69a8dd781d246026a8cea715720034552929515620d544f08c5b13ce24044ab86190e0a382455481f70ef6366c8b380c71b661fa41a14a2180be3d3a33bc67700be2a6430c8d9e8cef017c54c8619188a417455a807100de01b48b7836900be2a6430c81cb1202238c33b8a9d1b6a38b471e8a85017212345108d510ff22a74038806f00da45bc54c808d0116016c02c85771bae07b40a180e923022ae475384089baf003455281cb011a022c03683c71522046c18b8145067a20340fb86b89aa32a740068aa503960234045806f00da01c45508a1d01d2050c0a283d9101a44542bc87f89443017c54c8619153a154c40f8ab9104e52a44f5897d21aa288233bc07100de01b48b7836900be2a6430c81cb0cee031c6d993c10aa221f67cd8aa08cef167c746890120ba2ad4038806f00da45bc02f808d01162a148b385cb062e52841ec8a89067e02e40a280e91e110da602f8a990c3201bc036807106d22ad4192916f06562a441c78f0e86d30ccc1b44379818e0e3419f4369864a0de4544805f153218640068aa5039601bc036807122de39c41b48a85018e21f433b86b9091a44e41bc8a8906d22a1402f8a9900e201bc036916f062a485a33bc00d154a1b5c3808ab10cee2aa243ec3a3018e0c5430c8a45010228144ab89011b6616246eb8dc5093244ea1b4c05f1532186441789e712ae240402f805901ca0de4738807100de01b48b78a89062a2a6430c8629001a2a940e5808d01160cac548838b03da0f5c54a882f276e455419e833f03f203041b481450b96203454e924b0d710da64f5897d15222914040806d140a03a409d811b06d21034207833112ce11ac4328863173a221c29e86670fe21fdc037806d00e218ac31785bd1542120c2fe41ed80b20394046808b00da07b21bcc05f1532186402c800d154a023c046808b00de01b403887051b9245bc0728d51152a0f5413e827b03ee209c4f389011bae2a141bc887c9baf0c5406383429aa301c4037806d1b9245bc0068aa50e0a0c5402f8a991052279c4808d51070e0f6498f8a849aa3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae47cb89d113ae273c6788cb31ea6316c7f583511562152c3ab87590df21bb448688870c7a224c33bd26328b50d4655a8ab91f2e27444e78c5b1296017c3a0805b001a2a940e58091011e01bc03680711e5e19dc1a88771107e366c41a9019196e1f8c5e0862b1542186405986b30f5e20943008a99171a2fbc2fe942d02d6128c12381f512cd0d4655a8ab915120e9402f874100b6003455281cb15520d4454e8bc1108e1e1455688230e6e2e5414984a5250e21d47ac484780be1d040e5806f00da01c441a90190c562a842b788250bfa3b8c7188736907f017c3a0800d154a072c037806d00e21dc43e88d9b20322a74550856f104a1adc5c681f7230519de55c8f97139e316c02f874100b6003455281cb0122023c037806d00e21c0c3ee87711b3620d480c8a9d178218ac550856f0f5e20842fe860108fa1adc10893568a17072c037807115721eb439b8e310e690d2e19987f88693172c1e88814811b01141d4825e80b7016c0068aa503960232075c54b0dc61dcc776931c811b354435a405b801a2a940e5806f00da01c436b80eb153a0d2c55a81230e021c145588a89155212dc2858ab900b6354435d8215011a19dc2d285510aa6156c54c8aa10b3620741a487f88cef0034552850b1572023425b854b00de01b4038896511c624ec5f0897909be4c747498045155a2a141928f591e2644fc80b408d80de01b4038862d1542207489f92fe811726e45c3405b86962ad40758a9d001a2a940e58dd70dae0034552870115621c145448aa90a162ae425b81cb148a020402d8a050d6239c4514821f03c619dc0458c191a9a4c742d285a9155a18d431c80e910361cdc3b886cb0da619f4117911b152203b47488380811700345528aa9096e1b5c3808ab10e0a2a242858ab900e201bc0368e710cee1ac402d821f002e28a42a581cb011a022c02c893509be0114542883f132e23ec2d285a90c5a03a4550881d0ff215a40728143101a051241fc4b70a9624d426f89b50a162ae40e5931d155a206c39b877123b61f1a33bc1cb0aa2361a285c4b70a9629140408a050c6e1dec9298975136a24d48f7866d0f8e1efc26f84d705ce0bc4176850b008a093c5dd86d3235a2f840ca89f7107518563a2805e89fb18dc71b434b801a2a940e58dd706961fec3878aa901d62a7436b800d154a086c131826f0ffa275c4e78be109fa185455c86371e4d1856038806f00da45bc1c7861489fb03ac54e86d715520d2c0068aa50ff61c3c10d826f04c607dc1a88ab909fa185654884d18656134227ec07100de01b45d3434b81d62a7455484b70dae003455281cb0f621c0c6a88a8906962a441cc83510d7607dc402822f148a28144eb89cf11ca2f845d48d4d0da21b4c3f287e70cf619fc8c7916d0f2a4b8c4d6434b9aa20034552870301d62a7455486d703960d2c1a88ab909fa200c4e88cb30d7639c40e5881f0ff202cc41544fd8dae03ac54e8aa9001a2a943818d5106960d4455c81cb00de01b403886bb042a090c30a8aa10c5a13f464446158396207489f8f7e89fb35341918d51096e072c048808f24a636942d587710aa203a43ef8f7f107e0e121a8c00d154a18dc40289d7139e2f84793434b95120e941d5861481d7003455281cb01d62ac43808703156a2a246a8834b070e0e941d78399151a2a1454883230212306c35d81e3286d0d2e0758ab11aa200345528701156a2aa43818a890dae072c0378677151a1aec10a8243108e306c548822f001a2a940e58d510d7608549438071069603a408189671006275c4e78be117520dbc18a87e70ff21b442568f59104a13f4245434b801a2a940e58d510d76023404583510696050a1a8c00d154a072c1a84c1b864604241dc8380908f003455281cb1aa21aec10a928703ee2ad45428045185e08bc5488a85008a2ad42cf8bc103960c8c7bf8c1b152a071c3fe89cf13b2316c67e8133026a03a405c83850b36102c2eb88470b7d306e1918045076a0e041be80e9081610b455c880513ae273c4ec88e51276316c67e825b106e20e409986c90cc6137a33bc0eb156235440068aa50e022ad438186d7066a200c4e8867728b929e608483bf2199211e315884726b919de2cf8bc1001a2a940e5805b00b2159c35d85950b36087c2e48585802e03820f6c7711d961b32075c59f17821b5c0068aa5039601bc036805b00e2152c53c8ab50e0a509c5448aa9153203ac4918979137227d42c2916f183619dc0f68a9505e22e1c3e387410ee21dcc3bd8bc50d762ab455c81e51ff507b6554822f00e201bc036916f062e0d546a8807100de01b48b78a99001a2a940e5805b178a1aec00b81f714822a141eb81ec948301146638e968cef167c544807100de01b48b78c1b0a962a448b38e09008a22dc472893b09be12d433b8a951d4e2ae43bd8835106e1f1c0d082bf296119de17887c70d9209722c2c59f1782509c54c8aa915120034552806f0b0a2a446f68323077636046cc821504860df4205867722262a5233bc3bb06463a9c52045858b3e2f04a138a99001a2a942a581cb148a0204502822f0b0a2a141cb804500be1d5c3ac86190e823a4c33786bb032e070c0fb8bbb04b6239c49e84df096a2e743bf90ea8b0b003455281cb011a022c1e885cb029a0fec54a82f1170e1f1c3a087730ef61aec5568ab9042a) (ReplayFast.packedGroup 6 0x1dc47658799155233843668ee3129a1cbc3e888410d6e17142fe81e7015e2a844b3855509462a62397c05f153a020440f805b108e048c6a8800d154a072c048808f0fc61c0c544822f1441020602f8a9d00b22a543fe89cf18b6016c42387fb024635440e58091011e01bc03680711572216c3ef87710f5e406441b8aa108222084510405f8ff601640918d510122023c02f8ab910b61f7c3f187710dae30a202fcf2f0ffa275c4e78be11a9a21d455484b700be1cbc04086d080bf3cbc02c8a950ffa275c5f089cf1a9a276c43d800d154a048c0478d51012221d43ee870315122aa41d5893b00b6123425b84d700be1374022853f059208bc127949b11023fbc72d81bf033a114a440c06f00da01c4315862d10a2207455040819aa22aa402d81cb00de01b403887e50cf63694556862b0c5a206c4408737154239fc252405f8a7e017c28384b700b22a5409187b1001a291404094b324aa1b2c369819f0cc619ec1168e290ebe253c5ce48759c4a048a397c1231aa2024404787fd13ae2f843978e250fbd211e23f85670949185638192c282472ac409186151dbd142e19887f882472ac430a8aad108e0034552805b1aa201bc03881230f5a280a091cab1108e21d455c85691cf6211c55c887515621854556805910ba354454a854b121a2ad4091806f00da01c441a89f912fa19b40e38a851e264e44871916f15124e6c54841238246142a486cab100be1d643ab88471572016454a854b00b612340408a050df2362c8e989d719e2104c99e893b121a187c95484d690eb211c55c8ab10a96016c54c8a79091a01bc03680710c2a2ab44108875154129e602d84a508fa11fc54c884715722ac42a5848d039601bc036807110ea2a843fc83ed253d21d631885550c16440c33348479aa2016c24681cb00de01b40388847155a206c43a8ab5024629e454c84a50c3211fc23e87f90e7a0fdc3028aa1174f15547de93c694f335440068aa5108e2ab402d81cb00e2128c53c85690ada13e4743896694f30034552805b0946354443a8ab51562211c5568aa90dc601c4670881b0a9612340e5806f00da1fe47bb8315188645bc5488a79174e48dc54e4ba78396206c3fc8c43024601c42e38fc30b823d0c0548efb0c9a259c409884120bd29e602c8a95071200345528123039624dc49f8d0d11d20cf419f81f701721adc2cb87050b9a2a2454280451cb121d65548059152a2ac42a5805b091a003455286f9174e128c43a8a9d096e135c49a893b1a9a275c9728cf514f237c45464875974e211c556881b03960d442b3833110e92e9e6a88847155a206c02d81cb094a11fc23e8ec90e7929e64238aad103652d243ac847155a206c02d800d154a072c251942f0ff1211e30a8ab083db06fc6ee40599aa207b40068aa50122023c02c870110b21f8a02ccab100b21854556405990ea01640e5806f00e21eb442387f10e6e07c4a17484780b6016443a84a500e201bc3d68ab915522ac43bd854b00da211c4108aa1144b18c441a89f912fa0942423c00d154a072c03888470ff121d60f6805b039611f46a88875144a21643f88ab100be1d147588aac944b0034552805b09462a6423f8059157207b424681cb00de01b4038887510b22ac42a5805f0c321d1455687f910422a842aa910304a121d602c81ed00b601bc038859110ea1eb4440c823172921d60f685911562152c0068aa500b6123455488750dc6135c27084b7153a45046608f7b150921d65568ab11f324d8a2c8c00d154a02440478f4480b3003455281ed00b6072c048808f10aa016423f847d10ea1fe440d8aad00be1d042c848758fe20fac6a88855001a2a940e58091011e1cf4556805f0b231d147a28ab080b307b40068aa510aa3304091805b00b212942c888750fee39c44408e69101a165c05494e29103003455281cb1aa21ada43ac05b094a07b442a81cb0122023c43a880f0b161fe440d8aad1b3a017a43ac1ed1d4e2a44038806f00da016c252859122de0c5c0068aa510aa330454480ab150a0e5c24681cb0dae1c045588aa90a9608bc02f914d0e8a24d45568ba910360dbc1a88f288b2321540068aa50796343c6f888110b221acc1a948478ad2280a1a8c5670ff107b60f68e1284a318c4307866683db2ad40068aa5148a0244047808100de281402f874106a2094455888571e5e36543ef87e3100a1dc476587990e062aa44e889d7155a2a246598d0d17c21d3c3a692410d9607b47f584b1096e08bc4438863153a2a442168a7925322a12128c05f0e82016c24681cb00e2152c3a286f9155a206c7cb89d71276135c12887710e6e1cd45ca84a509f2337c55484b7153a2f0451242518df2152c02d848d00be3e5c4eb893b09ae13845f08f5313a2343467887590eae110c0408a0510ea274c30f8619249e223c4378bbb0f8e235447c88a51102211c17983a5229a09444d6c33d068a0c6c066487580be1be43ac87570a96110c7cb89d113ae273c6598d0d1ea624ec5f08ba90f8e3fac37c854b00b6123426b8521095a1384522808100de01b45028071111e221c5dd88d511f22204423889325420bcc3198639033e0e948a6824f15422a741b88a850ade2a440848c52908f1be417382bd008e0e9c554800d148a281425886cd0fce19fc1048863107f02ec1a04351956a017c5228081140a)) (q (ReplayFast.packedGroup 6 0x154c9a7880097571ba41178bab0ffd4b9633986db0d3539de1e18e7680c700343128062a5b7159c2e48598a5b31fdc2b5856d06a6083c01e52c587422e3a2e9c6750ba54a8e1598222a5430fe40bf816ca53f0f0c8885287873e4a62925c6870d1227128dfc00d002a46fa924c8210e693e2e00686510ca63e2a8edc00d23b6195c32a8010a46f18ac426522f90ca2eec18c8a44a42f1d2455a51db801a195c32a8013216627128e9c84b19be0e128e1c00d043650c496151ad96da1044591518398322ea480c91678fce0dba8aac00d286939f63fe89d912fa273c62d89d1196618dc2a986191b363fac3348e7d19ce20e49b382cb1195454e30c8eeaa27f06fc31c91baa27700340315139801a00548e151299096337c7df51278c563a4a88dc21b06a543ce3a288731ffe1efa876d0510b7e159c2b980e2a0a30294089492fa0a224bc33650eb896a14fc26f50d5a45e16a285bc83b1d16533a858c3951e75421e45088a89f3b0f5457c8fa91602007c57e906b1f39417e5f089f70ef6366a80cc22f0dd61b4200fc3d510b2007a80bc4b712ce3db42d54ffb821e0e127e7c211213d3ef6199833113453ee600c81149f671bcc24e84d69f631e1457d4f9da54e2bda7cdcf2f106d3e5e659902491af235c4684f91845e08cc1034f7b910e222c44988d313ca4c9a7bbc6191e6d3dce55c894c9ea3179c2f0819b26d93d3e3cf88489e8b0894a67410d821a01ca79ec1af016d3cc630c86371cc13cbe30c8ece9e531f843ed853b0e8249243334f278a4e1532789c1a9035e0fe2787c5531f753c3621d884c9e1312346d54f07a54e2bf277dc65322dd382611f8d7e97fb382430342bb9dae3baa14cc6191dd627a44d08bfd1ea6279c7d587490cea1a743df87c103b2150c15d82989dbf12dc6b4c7851ad13b764f98ed5996636a2765d3230e6d3b263c2876c9d5341b44144ea79d1234ca748c2b704453a1e25b86dd1ad139fe90388269cf70e241ce8ad69ceb01843144e718a5a120c27c4e6995fa2bc47be8af89cb70034008800a9cb3080c3d74e479c622cba71bc6731f6138c657c8b1f27922b2a712cafd26ee2be25d8c55703fa2ec2709c639152936166c28e118c0e17f4704c1810c5125560e389551b6537c60c281d09bdb08fc1be4de7818e0e7c9f84ddd831210226ebc1fd067937261e283f903d6090a6cec1b119bd365621e8d869b2319543d188489b0f1e944254d8185be1eaa6b7d47116a9354652c8aba9a472cec58c8b4115ba1d441ce89de99bf0b740384cc79606296455f4071801a01c2644d045104d31c6495927f029e0fe2629cacb14b22c7a55ac6dd1569310e372934c98531b746f342278746089a5e0c3931f712a263f88a88975b1c4484349ef871a27ba53ac6d918e11d2e3a58f3c8f530cbc53a47a78f4e01f43d44ab98fce502255ac6731b212ac6377946a955b0e7498d4aa98ea2400a552c6ef1e19089e37b8226942b009450a4a9d87224b6a54cc03925b12a5601b911a95231b9c7b843398dce0ce2546c3891f21232e04288ca94db12045364a898fea417a542c56b216d29e6517912694b30e7c98f4a45873a4eda510c67b1c2128162f78a5894031fcc85842018dbe08024b3c6e32639253e41093689263208c9ce490d81122eb2440c039254121f640f8fce90eb1a34743472f8d0e43b2354c52d126116463548f8683cf02b495141cb801a004c008801512e5048e0068013002200544e440b3815a2802048c0d5016d023e0068d2280e3004c8a9406f91762572036c9010f5d017e24686bc80b70ed4216837c80b3005c10a8fda801b003455281cb0122023c037806d00e2016454a81231aa2017c55a87010b221adc3ee885303ee1dc455c805b0e5e2a440598a8d1b920eec1918a89102a079c0e383a9008a211c4bc89f51b362a74a628b8d0b8e209455090450c6219a2423c8b51ab204cc2d1825a83cf0034552805f156a1cbc091870101662a346a8859110a62ae404780910fba1dc40e58a8522ce3c4c0f340b380be2ad439781231aa216444298ab9011e02440068aa50e021f743b88059152a072c0598387073e205454291670b9a079e6cd8a990c32154ca3440b383ce017c55a81231aa2072c0068aa50e021adc0fb806f00da01c44fa89f3120232cc19e882b062a183c059887c8e5f017c55a81231aa2072c0068aa50e021adc0fb8059152a01bc036807103ce27d4480872f0f5e45ba397c72f00b22a5402f8ab51b922a241c881231aa216444298ab903ce27ec43d84110c32113c54c81c7297d016e0918d5103960034552805f156a1c0435b81f700b22a540f389f51202016c54887af151a37246b78a888f5f0e24756405b801a2a9402d872f0c322a64251806d00de01c43078aa10166072c7ce472f9d9e079e02f8ab5024635442c888531572023c048800d154a1c043ee877100b22a5402d81cb00de01b40388d9b106a20dc54e86310822211c5508fb3152102063078ec080bf3cbc02f8a9d00b22a543fe89d11966020440f89cf1752016c42381231aa2003455281cb0122023c3fc831503ce1f743818a8915520eac3978a91045e0dac20588511daa20aa397c05f153a02040e5805b108e207c5c641e780be2a7404081cb00b6211c3fe89d1103e1fe418a89d717c22f040918d51001a2a94037806d00e2) (q (ReplayFast.packedGroup 6 0x2d0c5b087491dbd56ae58a838f160156a63a4905cab4f216461b55a58c9600540089096ab4702b408a55a196162d545a98b3b2b0e2b22acfd09720ed5676008801cab3708bc5dc4b7b96f62c4c1c48b2496f72dcc5bd55999d1a33c43ff8dcf1625565e32885fd2b2b15d42bb8076ab272d6c59b8b6916da19d455255918aea15dc03a558f96b62cdc5b1908d185156369538b6aab17408441c521996b62c0458a8aeb16c6423490c558996be2b9c5888acf08be2d02ac3c0f3202d56161788b1cab070a340fa5581887210ec009557f95c22d4c5aa8b0b27f255f6745910caaf720e441b90f70ef6551216bc2df05ae1cdaabcd0bb0ffd180e5758b6f16020e945758b6316de2eac58a45ff8bfe1fbc3015577887e10f4009557595f22bcc5808afd20be55ba702cb451c0a2d8aab9c9672ae3263c7ef556f95f22bcc4b38afaaadb05240a5818301c955ae33d86ccaad32cc433d8b2eaacf15bc2de553faa7e2d12ab2c6191659558e40e86510c0555865758b6916b62d145b18b1515a612dc5d6822f01e60e5c8c18982aabf3eac744955b2abb54dcaab555b96aa2cec5a99559896e2882aabc69f175a2bec1018ae4a35f46bc5b3555596aa1e145a9498996de262459b55538ffa2d82aa8cb6f164e42f4677542394de2d845978af9167a39f6a118e7caa9f08bc9c2554daa6e41b46b4954b24da27d47d58e890d362d5459d896716a5552e5b48b6321124af47ef4d69a0da2db45af8b6516ae2d04a9c8d68aa93551495395478c6e2ceaaa2c6371679550e5758b5b16c62c0434a8b14a1ef2db431b8b4089fb2d8c58f8b3d15c62d7456584fd21ee4ddaaa0cb4116da2d7c5b2953925ef1e1497b553f966e2d8ca9ec619261554ee5b68b5f270a2d92a9cc4b716bd54de7b08b550cf62d4aa9acb4527ca2cda4c4c619131154ce31b8b42aa6330e441c44578c32115aa97c3e725e954b65888b0f1fbe2c32a95caff15fa2bec57886191b1954a618b8baaaa4f0e1c1c78381282554965ef836aa7c74f8c4b85523835202b408d473b8c222d2239cc73b0fda1ce2a90c14d20d6013284ec8232139547e101839d04b5547636d94cf18b21ffa7c2c8210aea3e125eac57717a9546e1d395198dce200aa8bc7f30b8216fc2998a06aa2b06f4334819f0265544e11687890d99526e009949aaa2330545d8d1950b122ec42c0550f8ad24bd4771860497cf166c05c8be6859b1f7c3ec82cd054a1c0c186550d9c7a16042aa8b38aa1705a46c150f38a9643caa84c7f506a5541e6599046aa0b08446004bc39ea624ec3df8bc309ad540e96c85c9288d48d60e281c7246954061fd8aeca9ff037496d54f98cae53e2a7ec103016d53ee1f38850a9f3195403854f782020f82a7ac1ad065653ce1fc82a9052953c601f8384a9d353a41fc54ef8c1636caa76c10929d70efc1c154e985aa0e12a73c1cf08d1539611f84d0a9c7071c5d08dcaa9a708fc1c240e18b32350407054cd8212447c1e194cba166532611f8382a98b166c09c8594a86b005425f9434a97f13dc9244a3d887e28f2a5cc32b06f952de1e1804d028952d62198012a96304442158384a953062407254a18312039aa4fc2d10fbd526e00880151385462e0e0918aa907043c2b985c4a8d71f843ec82b10619519e469888aa8cb4d1c4f65463802a004400989cca8bf025407f545d880e073a809c81d2025516e42f884ca8ab33343d0879f00150ab613d8279055a0c42a25c81b0f4621427edcfdb01c601841105445875e01144028cff026130be1d78045185d510e10a8352a87f06342cd543b843a4c7435d5435a16615c42e25433809a173c0a44ccd886e3332a18c5531cc50c3e167830ea6f31e349bc542f8862212a548c7850cf62a429b2c55326ca1ff2a16c87d10961e7c72d54238c3220ac30c863713ce27844f58cf118b625f44008d31088a19a2a05c407080a44eaa04cfc327e7062489d53f191ae18029f5cd8311af058c89d4239a796113419e93b3049a08e446b8208a6571044363867d2655478649189e713ea1134227882910560a84a05817723c14fa62ba857712e54f663858254a76f171c7a1539da73a2b041ca8abea73b0eb41cd8b02a7234fa411e803ea207182c24e91031c754cae1c48317106e27d44f989fb12023a34659887b06d60db4415882927660cfc9da81790a1a4caa9c2c7851ec6380a9bbc2f124850a3e1478012a6db08f438752d98ace4b644e88cb30ad24dae6288b38a6d30ffc9b1c3fd22754d762728bbca6af20dc3b88ecaa69f10dc2688851070a0f0c839534d8cea36a43a48f1aa5b34b642b386e716794b663ff856725b22c1c1c7934d15e54b661c385670ada15ac4e687f725b22bcc1d283a115ba2c6411e93eaa5b30e1c2b3856d0ad627343fb934f07020df49f4842101ba2c6496c83ab15b94d3e11e83fb15ba0eac58c534d872a0fec58c533d9096213416c853700214c9e3cd879d00214c7e98f8ae10dd22d4a98fc6db0dea2b8a006c00d2845269e00689a6a63b0034a18531b801a50ca005c00d00154b1e00692c6982f003460b509d801a4272857c00d215d426e006909a802700340094011801a004200ac00d002942ce00690b2980700346014ff5801a3fd282bc00d20ad30160068c0480930034024404b801a012a5fac00d17e92efe0068bbea5ff) (ReplayFast.packedGroup 6 0x55365b38c0f16b1472e41296ab0d4a142c8e5536d904a4fc2949c3310dae5994112936d07fa55349c596b30ffe54ec4eb89cf17c2316c9369292aa9b553458956b3a7161ffc4e889d7139e33c46598be118b65accb1288372d5e55acb5ecb0f08222c82b59cab7147e29fc5b18b692d6655aab2ed0bd223155365b3954d16d5472eb55882522aa583436b95d10c56451ca3a8605138a268c4b989af02c65aecb2e870312da472c4e187852231472e4e2867b12a22474018862b0c9a099c4e68801096e275c4ec8cf11cc644ec5f0897d1fda157c2ae82970da2445c8e5888aacbb5aacae8914728ea2714b06915513465aec4d789730c561b5cb2e801d13861dcc88c56bb807a00fc1c3838f0706271ab2ed6ab2ba25974326816b139a271400e8973067226bab5cc16907f15ade1d2911889fb13f45b14dd1845e374227ecb5f2d5e13f278dc7451e36411ab59d6b32d6b411c5b656b38eea20cc8f08b22ad6346b458856af963e104458656ad8c322ccab55c569094908ee3fb87f304754d8e0b193629eab2d945908f5515c95aa614983f8aaff2c2c58e84112afd5686ad08b56ad4f2c743a48b20ad4b1dc488c423b802608ecac156a38c322cc2607cc0f17595a4e5ac8ae1163a5554b4956a18afe2ef2764cb3d15ba2c6459f8ec9160d5a7e5978adb162e2cc47648b0488af2d7c597845716b95a767448bb8ad3727d44f98e891966380cb4cd04716bd3f965908b5d167e2c3c25b8fe4ad2f2d8c5b68aeb164e2da4adc95f8ad2b10444e35583ab06004a548ca9113895a4e1d59118ad23209443a80772d1f4924b27d3e30f59553682389e71d1233c45dc8b612bb22c7aaa5d64f162541f603e907c9ad3552c6b495492a995a3603a807700e64892b45d633286d5a2677f8872ad0f1dec3695685a7360d7a7f2c4111fc95a0eac48afcad032b5474a8aec9ddf20849f193db1ddd59fe19183bb2b5a1fe40f48a50acfb1864597567b878e0dfab3cd567202614d42615677952a1b42b3acb6f16d22d8c5758b15168a19ecb23c399096e591c40154878f0a19eca435673967e4f94598567180e2396c1c1566f8a66130ab36c7450f8159ae056803c937f24f44df566996de2da45b187fd0cf6275c5f08e04991b15bc6465667a2ee2622b32c2a903e954cea998b6ea2ef45dc59b56639132225a9edc82109ea4f6aaf4c28f2bd14dee41084f526f5598658083a1164d45968b28b22abd33fdc66f95e90f59597e66f8382acbb207430086050ca23b8ab2dc4b117bd596602583df04e5595e59e8e49159558f63fb838500e258f401f42a18f8e0a843df565595862b6c8878b16aca72c7c7aa8ae29ba337443695651896e1b4ab27cb11161a2c3c19c8b069f031ff42a584b71f0159368838a12ac9748bc5ce5649896e591e4eb964597c24062b21c3dd0285590625b9018ac7f3694586563d8fee09041c2563b965e36945944e4d9c9a4562b1cc61916515616ac28ae0ac67029401e55a3ac662cb29f1c73505b21cf2912c01127c53b965ad92251dc94f8e0e5801327c6526a106c20d03e9002e005823f06fa0e141e195a2ac6f2c2c9538b10ac6b4a9c591563396664a9c59756318d1a0a3c7fb54f7870a0df4a7b803c97d32fa48e2562f846658b6431924eac571fdc1c2837d07724ffab14c20315ad002e008800b00e20e129c5cb7316f62bb2675cb6f19d6422252ac14d14aa4e2c0a4562796b62da48448b991dd5578e32886532bc55896b12877b0eea2d72b12cb5f0f0a2d92634c575104a588463456158ad24edcb0a85c0ac4754dc4f389e91f56268434d8b5516ae422c5a9560f8e02129ab06d60f104a15d4240960cac4310e43288014ac3f0a2c39e561d87ce181a772cb5b1dca2db2b0dc703094d586631b8b3eac2f0ff403156158c96396aaf0c1b32bc1584e35287f8ac232d745729529161d180e58a8b01062e180ab07c4a5094e1a942b4960eaabb2744681955cac1f2094b06c3e30ff1582e5b38b6116d62d0c4398eff12cd5826326956717ea2122b03c6510f4626f2ab3c64d2acd581641282d705163fdc39e84f50f59580e65b9578ac0342f476855ff87ea181aafecb0f0e8a2c42afdc7452bf31dcc9f055f78bda492429b87acabeb163425255f38e7a0aa489d55f1967e2cf4a388b40abdb2cc4af68b36abdf2bf44398afaabdb4fe459755eb876e56b2ab7d56f15f957a60fa8074941f283c71e55e7877256b2af2d0bd20de2c92a4fc2df293d578e7c58015002600444d789710e9233ac84255e180f606ac7718606abbf45548b755ddaa862db2aedc3e71b0557661ca87feabab0044aea55a58ade5692aebc1ab00e615dc300558d96b22dbcac68b60abab270c31595311389574e74593f8aba320945ea95af0bf9573e008852f28eb20942bb94749523270c4e589cd135e2a444b954c3904a530a11cd3b5047157365b795cbab561ffaae4c82b0c322cc48238b32ab8f2da459b8b6d28e22d8aae2c5c50b7a172c0f355bf966a56fc5b34a918aa62a42ae1c47d094957065a095390b5956fe5b095bda8e22daaaddcb6f16ce2d0c5b093f9096e3a2c5104125824a282aadccb690e8a2db2adbcafd15f22becadad47115e156ce59093f9163d56c642d87df0e1156be771847d00ed552eaa58b6cab5b0c8c1a94fb19f622be276fcb5916ce)))) (q (q (ReplayFast.packedGroup 6 0x54ee3d384c50a72526c00981cb28c6589400e89af0cf65a6aa57c8250bd612a464c870124ea4edc3838f87247e164c312858d0ad2123436b8607295e01345c681692a464da40e8814522aa5584abf8ec90c6e557aa57c5eb0e0248fc64c8f872c3e018aa2dc6731a654c4e40e91b08bd717ac254960d262620749b4945aa62758342f5881d095246c2949d18313c13cd633d86d08bd717ac79a8708a43320940318a0f0fea1a34964816b2d193cd62f58c9900c616342b484a90c12583436b86a50d66128c8aa8825141e4a4c6c7816b003a26bc76f8f352c15283e412961f0bea13d414394af259117ae64c858d0ad212a450785eb24ea16f283bc749163941c6b6f96228bd7283c64c80630b1a15a425486a50e06128c4128be92c3e17aa76fc041007a170a5f4c6a90b79283e4128c99141e018c304848d0dae2fa476f848108fa587a5f4d3691932283c304960d091a1b5c8aa961b17d2589caa696932d8a5574aa34d8f8c0e0a1c96483332b5d2fa6031828b1b1e1fd434692c902d62fa2507cc990c12583436b86a50e06128c8aa8a0f26d2363c41589e71d1233c4b628b6116de2d0caac8b669b1f2094031873d0bea0a1c96483332d4a273431b89c2941f2094251870300c616342b4828b0bd7283c1999612895312a4af144ab95ce2d7c588822f2a7512a664c84a91b1e193425585ed091a17ac93a8f872df65bac36b862b2d8117ae64c80630c9612a42f885ef0bd65834b0984a319c25bec143833300e9363e64c9065095641dc90c8c9900c6164c312858d095258342f885ed0bde182496487f52c3e4b24199832b20e218ac24686d70e164da49748d8f07b2051a6c7d06d2a6e363cad052199932018c328960d095217c42f785eb0c56584c2518287066600744e689732da64c4a83bcc9920ca3264255806320ee5bcc64c80632c8e41de64c85f10bde583414392c9066641da255c4a9193217b42f785eb0c12583424686d70e021c1cb0792751f0e12ac2c696f12dfe193cb0a87f92dd62e341929369243255fc4158c0f2d56279c5728b0f0716080ca1056f190a65bc2b7fcc9909521c0425580630e0e3e1c2f885ef0bd6583424686d72dfe18ac3048b8d25920c94b1393692abd5bfe64c84a90e0212ac031960f2c8f0a2c5da44a98952578e8328c988953326425484a32bc6182424686d71e6e5532afad2bf13cd3b7e6758f371dbd578e2548c99176a567e145800c9f030a2c03144a99932583425484a50be257d42f785eb0c12018c14392c9066626bc4e28d8d003a586c24686d7141e3e02143c331050e0fe27c0c0752bc6567a507c6d72c260cc4195942b12e626bc4e2909712da19ecb2389cc89533264b0695f522aa17b42f785eb0c12123436b8f8109521fd4199832b1f7a50ac39e89c5212e0e3c14589cd00c6283c4e544a98be217bc2f583f92c260a2c03184a8adfb192c3278014adf7193cb7cc5c72c295bde4f996f599665722b79c48d0dae128c6b456f1903a1944329884b0f420052b77c82127b55bb6328947b0029557eabf955f13ea303cb1156eb90424f8ab74cae5185e2b32b73cb6716c22cd4a438b429ba72c146e98ac2adcb2bc41018adaadc72bec5988b211bce2b32b6fc7ff139e316c88c88390f0a5aba64ccc990aea209423e96df0c095b8685587fcadbf120471a56dd9626104459256db963a35ec58556d9847e0b82b6bd4492dab2cc45ae944d167d5aae57b8c0f15f559762a687deac472c846bd8b0eabd3597441a8b6716c22d0c753c9f50cf63a9a9edc57523ce4f6c9f18014a3972bf45a08b332d5a2c445e58ace99333264b558825091a1b5c8e595e90bfa2fbc271960f2c2641b4b118ea8ad37417c69955e9904a5aac8e591470c0a0fb4b0984a6a8f7214c43e526daa765a5cb12926d2d363f92989c9af003a1d1403a86d70e0a25cc3d5896d0ee6386c9f09312a3973264b5588252c1a472c5ea85fd0c024fc45f7816907de0acca3d88510e5a1fe2a3dd60f09ea51ec34695e8a8f7583c27a80750f5a3fdc352968ca39758347c091cb0c563264b558825091a1b5cb6a864d2d9e25cc4e6801d2da625c4339947aadab58347c096d52dae51d4b4656d7a47e5b56b068f812d561a949ed94af1eb15b4e24686d70d4a1c147ac8b8d12da50ac2a584b7045e135c49a8c192d97353436887e51b49003e007873ca8af214c3cc8e1aa397583c64ccc990e12586c64c870c9f03209443a85f92d511cce3fa88250bf21cca64cd6cb23965aac8aa960d091a1b5c3528c990e062094a2b85f92d523e04b68c82528ae17e4b5493db0c5652bc1fc828b052244ec0c496d32da2573ab69c9c5134625cc00e89c32d761dec88c54af86660fac03a94ae9f031934b6789cd138a25cc7c0801c99331a94b6591cb2d5620948aa960d0dae1c3c64c94570bf25aa43158f592d4b0ccc19583eb138a270c85d96a51fed515e412945699335aac352879919323fdab54c3312d515b460d880b6ad9f194c199816b1262573ab65d6cb094d2fa64e289a312e225cc4b696c504062fa2b66c79910a15b2e8e596ab17de3d62b64ca6f163e0e8420a889314f223cc0e28dcaad8f2b8c3c28ae4a397472c2535693ad8a274468195372aae5a4ab62d0bd0ffd5b0e2a990f0ad833aa44f389e11f56316c84496bfac4a20d2b59cba923a1) (ReplayFast.packedGroup 6 0x28bc5718b5d15f2072c1d282b9100644644e889cf1966316c4448839122a06742ca859b0b9202e4a228acaa26b32a4348857b0ade1ff44e889d7139e2764659893b18b633f44be88351072356c86d82cb1f621e145398a3315ca445c48a85950b36172405c8acd008a351c4978665105532a644c8a3b14f62acc5b08b3515d22d9c57f86190f0a4e1441a822913ea27cc4fc89571d1232cc4be919519324dfc7f5913509621d3c5d748998ffa27444e789d91966316c4be88351072436c16588990f0a29bc5178b2f111218648cc4899a7562cc204fc70309521b5c04f889916de1ff44e88cb3195259d4b348225290d554e8aa8b00a90f0cac2b489150b2a166c2ea813f298a0e02654cb6315d62da433d8b6f0ffa275c5f09513139e2ea44e885690af617642cf8ca9162a406425a84b122aa3dd65b18aeb162a08bc5b7839914fe2adc5808603062e474492d819d0142598a44cc09f0e0612a444c91551ee9467e2ca919f0b353dd636b8f7516c22d9c5a18ea78f0a3a9c6cd4f758dae15a43fe89d1139e27646598c5b1a9a25f47ba8aa714de28bc5718b5d15f2551459e83a519aa20d43c68889033a1f0c2d386090fd22f9a7bac7fd139e353462d89d717c215a4a4385fd09c63dd45558a33167e2b946988637096e00ac7f78da5241e55460ce87e50abe59da7bac7fd13a2225433d87850e2e1d3c7ba54878ffa27644be89cf18b627446598cf10c12018c41382971eea2aac5398a33167e34c431b8d9b0f8600ac927879111253dd63fe89cf18b6275c5f089d119661e145108e0327f21d346cd8835058e2a6c5118feb255122668aa809f0ad232a42cf857b0e061b5c2ec8f7514f62acc5b08ae916ce2bfc589867b07160c5c117910d270a26444cb89990c7618f44a6893d122647441b580a1082e225c455889901f611c474f4f75813e15a465487030f6212a436b90bb2af227446868f7515f22c3418b95531b062f54aa89486aaa71824b015551a5b6172405c834103ee1aec6b485bea90f1b5cabc89d1196615a425491e314213dd62b48f751953530c34386891952520ea41886c9eeb1ff44e78c5b0ad2521c9fc8f7508160ccc0b58bd52a774b2403154878ffa275c85d89cf1752316c49d88e515ca2c3c57d9611062e08bc8268411082e0dbc074861715ca29cc5558acd2dd201140ff90eb04ba508e44988f305ed3dd64eb8be10ad22884256886d0d764bfc7ba85c91e854bfe6c182b300c53dd60f385c4900b0ebc4024a91a8462a443fe89cf1a9a3dd459f86372da93dd63fe89cf18b6275c5f089d118ce1e145108e031b3620d429096391536288c56e8b2915e618f48ca84b1152922460fc83190452224204fd369013d1bfe278807686430acc89d429d89e2005204fc7030dae0a7483883350dfe28fc53f8b63166e2da45b7967515d659a45a28b272cce19ec1aa83ab045212dc97f848f26ca027c19046ff853a1b5c37f8b6115232cd45b38b432a66521a37fc6d70e060a74838832509523dd45ea86ff2a763dfc35d8575042a2a42a9dc6870d122a46548863713993dd636b8f74a0e341c4a57cb371eee2dba838d4af284641c45b395330f0a57a2838d423217a5b144e78c5b09fa366c41987852dad13f6b1c84fc853b1c0c25486d70ade41945ea85fd0c02138c3548163053a3b7c35d886d9ad2171214ec5c50b7a175c084829d166e4f3cae6429d853a2d845748b67164a2bfc589871f8f0a5a1214ed0bd2d8a3f944e889d7139e5abc633889517c2316c838883303425af433d8a211c061c7c38b8039096a12c429c82c703ba0a741408c3f11e201aca9d886c9fcb42f4b6289cf19e2316c7f2553ba78a2a3aa94cb61166a2ba457f8b1315a229061c58317045e2902a7bcae5161e08bcb744c9ba4961fe435d8575042a27125d5c74f20b91bfea7b8c9b0dfe2b8c5ae8b2f163e2cf4aa983ab0aa6529c4e889cf13b65b7c6338c5b19b221ec3248621106e1e3453c883d20b91bfea948b3f15ca2c3c59084b707561bfc5d589d70fce5912a94cc3927f153dea7b87f90d7615d410a9695139153de3438689282210444e454afab76326c85e96c513a2275c4e789db19e2319c5f08c5b1a9a21ec7f295ed156e28fc53f8b6316d22bacb348b4522ee2c9caa894a70cf630b411688290c4236940cb8893107a221a936ccd914f148663438689007e53da7f2d5b31fca4fe45538a6f145e47827f2caab14e628cc8f04edf843a44ea75dcb6115d22d9c5928aff16264e6c9fc4e35856610226e8c9a3138e25cc4e2896d1b1f0e64a944ca98d5232a40204d698d0e1a2401e4c9996c228845b34a0f8aea00540b486068f4f0134b2145f59d7659c22f5cadd167a2cfc583822f2ad512a625495e28a732b6c1178b0489fb3b445a144a9895214e427e881d0ad248fc7c38e350c0d14e625484fd103a58342f588510ee246c464c858d0ad2123436b87050946584cb3c833106560ccca15801d139a25cc4b6854b096e374227ec5eb0952326427e9275276e52bcb06848d0dae35a40319647243113f62f58c99295e018c2c986250b1a15a425486092c1a1b5c35286b30e0a128c026854f141e20945c687a71b1e05ac2fa81691dbe1314a91953b0a7201d49b483312b060744112814509fa5a5c936882b2c4a43dc4f3969d1fc93b7e76f83312c25)) (q (ReplayFast.packedGroup 6 0x4b24204818d192f13eca3a47a78d121a1c3fa807524321e9a27ed5e50ffa325c4e88c671c8e273c6a6853909fa32dc9029638992f1ff4b6b89d113ae319c5f08e470cf61b4427ec4b709f9317eae78bd4843f455410f47a7802a504c0e591bf2272396c09189af008219ec97795d92c92273210fc4a90d7607dc3d38703013e1b5c51482b3043e005c1988c5f10ae38d40b1818907f2211421b843b0ff2360c1ee85510ade046ca1995e52a52325c3fe84fd13a2275c6338be11c8e19ec92d924916064dee5828aed27922afa924c3172c822b5262fc21f002e28a462f8439086e109c1f38d8f061a558c3cf85270fbd317e0f1833107f2058c0b48e352492004c3288c5ea4931e8418182e09b1f102c21c843b1b1d1bfe37f95969b1f504c0e591bf2272363c8b74ffb845e279c74693fa99ab19447a74c97a9ee2d7262fc79f109d1e9e25486bb05661e9a2fcc435296917de62d8cd52a8a4fe4b0c409f89521b5c04f85f90d0a325c9248ffb284a270c2bb8c5f26f617dc16b81b3293550962ba9038a49349249bd94250bef45542fb542585ae06cc8b54c978d0a0cc443a8293192e13d47fb821322761eb40b182d72d51492692485750aee2712924d03918be27127fdd1550bf21a1404f86d71ff64decb4784f70bee102c16b81b3002657522fbd37b2d1e13dc2fb85ed2da13fee78085f90d0a027c25489cf18b649247fd85750aee5a4427a85fb284a0a4cb548ff705ae1eb2a12c5750aee5a4427a87f703ee1b5c4d18075007a25cc00e87ad0ef63fdc41b8a2908161aac7f094249ff712a404f85f924921a1462f942b04263fea62fc33302d640745ea86072c0a0b5c27a913b18be0042a15c4a9207201dc03a87ad1fee0a2c7fd52498d0a1aea81cc4f70916492429a968e992f21d414981f509ea3fdc16e87ac8bf317e404f8b6f16d22db4a8386d7192d0ece1d9883691af018c2cd45f9813e1b5c2fc88d720714bfea8b96330b3140e63fa962525fe2dac5b3924b203a2f542058609207220da97fc7f52c4a4bfc80e8bd5081618244ff52ff8d121a1c3f98d6900ee25cc4d7804100e601d400e85c525fd17e604f96250dae235c2fc840b106e27d44f98cf1196622543fe8b6116d62d9cadd867b0e8a21cc2b791350e2d235e31596bf13ea27dc6788f530ffa2d845b58fdf16cd17e62fc84a911ae1aec10c87f707da003430051998aea4fc246bc5f9233250ac108944511ae0fe2a22c2952b221fe2a15c4a90d754bfe19c9462a33317e425482190d7544d630484e30bf940760b58bd525921e9e03190648bf31c3c04fc4a90e06027c2fc868505ee33bca4d91350d0a0bdc677949b02d21e9cb54901c8f4f102c21a86028bf3027c3428cef05ee1c0c25487a70bf245ac0b481b32d52455480ed1450d7530be30c8553105640f46d245f98f4e027c342870309521b5c80e868519de0bdc534862b176a3fdc39e87710bf230bc0d996a92d4a0fe2617c62b002600448b796b712d91e9e04f868519de0bdc38184a90dae30bc8b587a7226b0c9435d82152269317e0d78c5e8f4f1a1417b8cef22d61aec0b481f714520acc10f913b23320cc4b54818927d63c4c21a8425034a1e9ca945199856600328b5c011237d30be04f8685095230bc80ec6bb043a407289acf590aea15dc039501d880644ea7fdc00d27e1317e0c580b6985f027c3428cef05ee1c0c25486d70d0a1ff435d8a291fee1dc462f840b185e3fec0b487f707f13fee61781690c024bfc8324f75865650aa677c79d05223fda654c4171125326e0b490650c0130be0099144925f1aa42e24899802a396c82542f789ea1e6c924409f91321c0c5758b6f16d22d8c51f8ab7013e18ac25486d719360bdcb3a8b452cd212dc7f782250ffa03a44e78d4d24a6483c6d287870abe2a540c980f1033a2b4c4978b27075633ba497c42129d50bde2bd8b630cf62bac5b78a7f147e2adc31587b10d2217642cf864b0c9e526c15c87fd13a2275c4e789d919e2239449d8be1175225f47f6911719522c541cc822f203255ac29184b10ee23dd4a7f8ad3008a30bc497825d0a760b8c14f87df1776216c47a844305ed32a619594c308661a1c34489c302d640747fd4c9b8dae52ba44cc899013e18ac38186d719362d845b38b430f0a3d8c75a4c9b8dae18ac3fe8c9b13a2273c5538a6f145e2d746598c5b106a20e41658889082a4da458f4c9b8ffa275c4e78be118b6353441a88391ab61e145558a33167e2b9490784b71fde55446d24623adce1ff44e889cf18ce32cc62d8d4d193620d441c96d5165e2cf4165878b0aa64564310819d1056188c9228a789937316c6a688350f0a5b5244cc09f0c561c0c25486d70ade192c3278ca9064a226489a8b6115d22d9c9c2822f1626326c0b580d922d544d6a7f857b0ade18ac34887fd13a2275c4e789d919e232cc49d8c5b19fa25f441a883921b60b2c89a878b0f0a29bc5178ae315963fb488b83af008a24548e4892f0b3629e405c874f026a199441351358ade24542cd80d90ff21a1c34489ae91331b5c2548703013e18ac325864f19520c9444c8b61166a2ba45b386190f0a4e1441a8225045e27e4589897d07f6199c64d885b0a763feca4f8010995332a45b08ae916ce4e14112822f16260caca61924b1ff610cc0084ca9995215bc89a8aa714de) (q (ReplayFast.packedGroup 6 0x455457f847912c227cc41a88390ee2102c59a8c29289a1d045a19627297d11e624e86731a0632cc60a849f2566529c0fe88871116250489b84ef129a0c6c43484b108f11686388820d013e1ec436b85a1154e28bc5a98b2f0ffa27444eb89cf1a06319c659893b18b64acca53883510720b2c946888713521e4c29185191f654a36a0e87e50c41168641086d70b422cb43fe89d1139e32cc62d8d4d106a20e43b8840b2c36513459d962712e21a2c27b93230e69168633986d70ffa27444eb89cf13b233c46818cb325ca2f8462d897d189a15fcaaf8d5b1072436c97d85a099334da457745a19a222c5c7f692b32519083604f86d7041a2d642d093eb166a527c57f8b670e962d843c28ab314f63b544c889f31932380c41b8521058e068403588f129d51d2eaf6874aa9d70b0c9a6549f8ad218ac200806326d94fae5b08b6716b22eae3a48c288b43083404f8b5916c219ccaf48bab27d6168230bc0d529f9168657f8569156629ec51d862b0dae3d143b183072c862c4c1fe82b3062e2c947f28b7b23c2566474688cf01d216849fd8b43044a185cb2c53eb8c562eac6f9c4011e892eae1068b35013e2d645b08ab314f628ec36b915515fe11d624e86730c7618f4b018619185211d43ae89e71f56255ca8844758ce64acca53888711261e44476899113e611d2476c49d1a06319ca8848818b1216040648df286b75814303420d813e57a412586d70bb20834a9b93eb154629ac5a9955516aa1ff44e889d7139e22545f08c5b1c0628849fc82c70a42220425881a1112e23b44a188db0a06077411b835b17560b0a9f5d49f041a3c0436b862b104a4fac4e88ed5052e273c62d89d717c227446598aab14e628cc5ae92e50afe56caa4fc09f0dae17ec1068f0113a24bec8558b30a64f1a3417b9648a37f2724091879d2c61426e410868b09ee122c71c909aa03b1a2c27b82aa841b1b5c8df88210c56027c36b9667041a4c9c2b487fd13a232cc415860917aa360c2fe901d12e14c9e04f820d0dae17ee3fe89d1196653aa106c62b2cce2084af486d70bf615a410687fd13a232cc415860917aa360c2fe8973203b05a427a9648841b18ac7a28401051640743468331051208349b4951ca03b18ac7a28401060e0a5c2b496671042598c0b58333203a181c1fe82b309ea216c2a687df293e4c9c79e843501aa0924b2c5663806224744a8863b0c7a1ff44e889d7139e32cc9728be118b63facb504f4590424faa2fdc6d72bd218ac3fe89d11966275c5f08f45139e316cb33882120ca2f549f885fb0526598ab34c619139517ee3fb87f310423fdc39e87710bf620dc20583f89e7b0ccc80e8f3d0021599e410868b09ee0bdc6778a0e9e8b208473a8f8517aa3d149d58b2e9e8b0a2cb31868d06620a2410687711e89598e9d589caaa3b1dc4112823d27165472b24c68d19de004ab23cb6116ce549e3c29526ac870cac2b488212c865864a5f879b0f3a45ac0b49645a5923aeaa5fd61b138a1a2ca5f5643904210d4219916b09ea1e6caff8738ac4f20840b58333203a33141fc864f05220042b0dc68d066242bab0cc333203958565cc882aaaa3104caa856118f1e12ec365560184021d74b00560d884610948b5560b886a10cc8b5560590ea05ac4e256038eb6127cb00cb9926fd57b65cc92b2abd3027c38653eb80c64faaaf2c085010e114a89cc0112271145628a86caabc70abc18655cda6d22c5aaddd15515dd291e3458a46ab6718ec31e8b9d1fd62eeaad7c22d0f22533aabcc50d0d35558ea058a92aac30a2c89d536f810e021422a52e59966340c3ad936f25c9557e01c80370da1557630e875b104d3a6636b848d1d3212a2742c2a71d095546a53928c893f127c3ad869aaa53071433744658a3a1192a93cedd1069541e85587fea9ef02140438455152544ae3c7912aa9d7559441554b58406174a89acae11d2a2c2a5fdc89519663bac89a8bfaa95f36a45a9409f904a027aa43c0d926a9511654c86caa86738345af542b96ca442c3df53cd934227da91ec1010079488633e86ca970715a45c1489b8012226a90cc1810c0d2f6e3a08bda86cf12dc1b394b2a0e33aec031923c91af15a406f88d68c47067c3114a2d874a0ebc55e46a3845a4882311c1970265180e35784a88a8f0e8c098409f8dae027c35186030c464b1c8aa907126d2530c0b78741237e28ec53d8ab316c22dac5b78b43164a1dec41492f113d2278417782e91ea6316c3df8a2d0056151a8dfc741204541c604f86030e8241c45b08b6b16de1dec9b48b6f1fca5212838c6d726d21d049c593cc952320e441a96b10ef65aba311c09f0c060adc3b54603813e1abc35187610e061d9c60193690dae2a448aa862b0e82180ca618741001a06249aa862316de598482e46038c063f9485e93cc9fcb5b745b74a91a2aa2a4275dc0631b05180e3018fe51d752a460b186d71522530c0068d8320e12a460b186d7031a18046c1856f152259d23d3d1550f4d3fee25b8da50da2154c29c47a78d121a1c38186d70f4e102c21b8427237e19447fd51bf887610dc21c80111b1d3fee03b8bd50c1258045b08ae9164a2bfc5898ffb10551e9e34486870fea1c0c36b91b10ca2194c32687a710ae21f4425942d22de090c7c581cb0022518c3b89527100626bc62c8eb48f4f1a1c3fa87a702d6) (ReplayFast.packedGroup 6 0x2264a318011275e27444eb89cf13b630cc4a889711a062f845d4887b1a6650749fd844d059253026e8cc5f0ad24554048881d0dae5b1485e8dd113a2018c9f88d0d2d9e4f6c3299327134625c4a43896ca93f527c328854ca93f1e647b253db8d1613dc9ed4c5f81221e6436b8c5f0ffa273c6a68e1b0f3210e421d93272721317e3cc881d0dae1ff44e894bf18be586c832913b02c64fac14893130ca2194cb678015293d317e40e843908762114993966720ca317ca4f54bf8f320a241458bb51fee1ce427a8c39087210ec008949facd232b2a43c26714914fae7fb87f507f13746048879905120a2c5da8ff70e7213d461c840b087210dc21d80111ba130e640e87332361235e61c806111ad4e4621d92fb103a212466a862b2c424c8e0089463039651344e552fb903a19344244a478aea291a946c43b2b02005400889caa45b040c01e509b903a2114aff4fb3803213ea15ecbe11ea61dfca6782bd0f813dae3bf87b5245a2e7250ac0c114293d8e67493f89e4b05ac03b4e23963e0e8457c4d1f8ade347a155c2ab1e89185e2b4816b0666185a6bfc2b700c5347e2ba857727211c261c78dce813f0a4c0fa40918122027c3844ceb8eae32ee30e88269873100489d4c31a54e2cca4c4d2a7168102464c4809f01222d6c5b1867316de1b5caf487fd13a2340c74c8c3116de2d6c5b186730ffa274465993ab166e273c6a689d717c233c43158a7f147e2adc1fd8b0118722d147028da51fde483c2af822501d24acc927886304662c541de8421070530e65ad867316de1ff44e88d03283a275c5f08895196633c43158a3f156e1764325864f29360ae42118cbb211a2da467592b31c46124492781fd11d6250461c4cbb9f661e74b13961b1385318e04d80cc98631b5c048809f16b6262431595e916de1ff44e88b630ce6340c42d8e99139e35344eb8be11a1a32cc6788a7f147e2adc6188b012cc24acc6318b451c0a369490793b50abe58b2631cda916d2192c327949b06021e74991965c98631b5c5b787fd13a22c9c618856918c6467c639c40100c5318e5ad862b16de1ff44e889d912fa19cc61888250ad233f44eb8be129fe2b4c1d68d1f038e18243369355290e02e409a84d519d63ecc83c89c298634bec59b49898122027c5ad8c3113ce36a45b4882113123d143b19667122a2f546c1949f13852fbe198966493132cdc48a89890e824dfa4c4cda916d23e144108bd513860a4c5f78b3716de1b5c99381690c020fe48aa8551086a2c0458a8fe11312186434c882e98730a0438c871d0f0e13aa618c09116de1b5c6184bd3831618a2291c69f18c61eba277d50f26a9127e0848c7288f3399c1a5420d811202143374091813e083404884792c8e2d6223cc6d7013e1ec4af4820d012211e424f95551ec6556a24fc49f2a6e092c90884ef096e3fbc3fe80e9006a27444eb89cf13b6340c65992e512762f8462d8d4d10f6313495985a10afe288469d8839241e2f94112840b033a2c3c1c18cbb00d62e741c38b2111f22eec41581771b9513bea938b3e88f3024410695e9013e1b5c23c95551ed511e636b8479093f5b845ae44798dae30e441a88391ab61dc43c2879108162aac5398a330ffa27444eb89d919e232cc5f0897d2566493c449818f08324d9c20a8b0f0cda2c8419583bd0f5214ec6bf8167044a08fc01f8d3b00e20a74b7e8bd282cf0cb479240918a461b5c1068b61013e2d643399211156629ec51d8479104202444fa89f31f56238c7448cb31d3250747d9891502ce2d0c92a8da5241e1e442af8feb2566222c4438869112607540c789c518be41f45ea41678dae11e42918b61013e2d64339809113ea3a247d58e991f6620840b39627138a53ac829416788f2148c04889f31966245441081670f361e748b581b32a15059e20595e9013e11e4291809113e632cc36b8b6116b219cc4fa8e891f563a647d989151042426c4e2816b17aa059c66295d50a9a583418093232b61024629184790ad22084106809f106a20e43b8840b20a605ac19996192c4e4b2483e806318be13bc0d880910baa127a829d61b0ad22084a5f89c50ec6415c27b806325ad148e04f8523041a1b5c3fe89cf18b620e42058b53106a1e443b889d1196629ac5518a2b122a356c6a68d0d19e2455457b928d16764da46d28b1d27d61fa41d0905310514a36b0d88212c4e4a344b845238dae30e429154ebad521f2ca4fc169264d426e346829317fe0cc484e8ff709ea01843a08f451826193c0fb808f2b053ece2b4882109ee426c0b186250c09148e8aa84790ad2083404f95e904961ec436b883510720b2c3fe89d113ae273c4ec89db19e232cc5f08d4d12fa21ec86d891509de3ecc9b4949f145e2be459e96af163e4acc88b8fed249e0d541d084151776229cb6488f50a46538c8db549f906a20e465990db1a060b2c3398c4d2abe356c95993eba49e224c20a819d1fde2c627d9c8350ee220e42058cb3122a586c41096271f6625cc946c68b09ee3e149d096fc9f6720e42059627106a1dc4659891521b6340cb0d82cb0dae19cc626955f1ab64acc24f93690816493c4498419082a2c0c4e4832b0d5616d47c245a18112020c54d84b709bd13be41084a9247e4b5c82b449f8ad2165223cc711041a027c36b85d90b4228ec53d8ab316c22d6459a86732422))))) (q (q (q (ReplayFast.packedGroup 6 0x414c7808a69043e300c65b915526d206140c484fd07ba0532829c7611872592400a9322a09f024432687030c0620742b4828914d2087c3b38c0300c635049aa80db0ba928160058a05012220748dc87030dae413c8298f011b1f29a410f87cb13ba213c8aa8d8e94d329a404850538dae02440058703103a46e4502904f19aa3c06048881d0faa3c02827c81d0d0a1e643b094292cce1cdc17b829320a644a4a3180110396504c3fe8951006225b448e89cb096e08bc1cc89d7139e154c9b28be1175235346d2819f20321b4c3f3867f25c6413c2928896a253207421d961900e5414e2b78bd911312816048881d1bbe2814780c7a7043d377e3b38c0302c63aea534c81d0f4d281640e86850f321d8439b828b1e890bde34282f6851315a4326881d0d0a1e643b08737140a467c534400b81220a240058f8b1bbe215c43e4ddf801602441448f8b18720ae4326862b22aa2c945ac8b670e922d8436b8aff105255344f38fab11c63a2495f8f0115d130e661c87d510f930e614887a1087233bc61c873891af3e2c3d08439103a414cb67833313510a260488289012220748d8800b0122207421c843b22d6235c66a4bd5903a13d4894921917452eae2468dde855713d415548d78122002c21c843b22d620745b08b590faa235c59a835b17562d9a497d15515fd0d6e17b87f306b5235e3ea84a90122002c21c843b22d61e7c205881d23722c4c5ac8b610ad20d6c5b3892f16862f5418b88d715fd2f5640e8439087645ac3ea856906b62d9c288840b2372576c3a486730c123bac73f89e713da15744808e8d10f645545ea492f8a222c4c5b080910dae24bc3048eeb13ce27b47d589011d1a21ec5d6849122aa2bfc18b8bd5964a2c4c5598a3b15fe2dec7cf93fb089e0cfc04a819317bd24be2b4881d17aa17f4354892e86b713d4b33835aa453157c31c8bdea253415c17b4f0196862acc53d8a3b0dae092c25b8eb50922369469d85ab0f0e157c70c8db997ca36e2144c4272625002e048800b10ae46fc1449537103a1b5c780922916a62cec2139128996f0cac65b51298ffa273c6a689d717c22a8c51588571d6a12dc3b887870da2213c808862b22522c2a914cf010dae5b82894cfef241e2f92780c0910016215c1448b550dae46fc59f87fd13ae2f845ae945b0ee2109c70d4e338b422a9a65bc437285a474a005d155001507b6009801512e1002e36b8091001632dc0f687fd139e35344eb8be10ca619448df933510fa386c00993908bf71dc466641ed8dae1ff4048800b237e0a240f68cb70dae17ea65bc091001648a440e82892a6e1b5c719862b0ca2194c65b87fd13b225f431590db139e35344eb8be113a234346598cf1295e557cb708a2b163a2cec57b920f096e36941d088290da2157c3a793b52c5932de3fe8b5d167e3fbc0748cb7086e44a2719c6d70122002c91487fd051207b44eb8be113a232cc048800b24520a24a9b881d0dae52bc8558b3b1c6634ca0f6c7fd13b621ec4e78ba913ae2f844e88cb31a062d545ae8afb16422cfca2d83a10ee24acc4278ccd081632dc31a81ec8017455400549a98be254ea005c2890dae002c3fe89d113521ff42fdc9d1196636a42fd49a9ad4632b2005c0911352211432686530ca218ac3e882891e0227644be89cf1a9a275c5f089d1196654dc04886d70e1a436c0058cb7295e4d445158b3b161634cc25b920f1fde1e1c5f286d0a6a31b5c9c595069f672f7c3684cb793b225f486d89cf1a9a275c5f089d1196633c4a9b8b5516ba29cc5198b0f167e12dc959920f1b4a1b442af962e801715a440e832b00161aac96483f91cb6018c16a86051f664d3a4d4d15513510d963688365119926a604887d1199a0a2436b938b0ffe27444d48cad2d46541cab249a981221b5c3e88ccd27161ffc4e78ba913ae2f844e88cb3103a521c5ea82892a6e15a46c185fd02d21aa449789a92a0e28ac5518a6b16a62c7459d8af7161634cc9cc882b10523fac3c48787112618743a7888693531c3412595370f6220c436b8b5516ba2bec5558a3316420e843fe89d113ae276c6818cb312762f8443d941d256632dc59f861f28b612dc4438bbb0da226a447a82c91b961e5491a90ea925f24bc2de8ccd26a1527e3c48892a90f1f443048091199a455436b938b1da107b6a9b8b5516ba2bec5558a7314662c84587844f283a4fec11a81eca75f2d4c596944d16754cd63b887a10396004c008801528c6516c4b851bf903a15bc8df52298ad220748dfc64d25f633548d887a11132193440e81af035624bc3034dd1814a0452144c2890e821b5c8114c5f8872586c03a4289a6d2317c2b4915501221e6440e86d705124bec6e893af27b62e8c7b2862b0ca65b3c99387fd237e25444d18973006225c448e89cd13a2273c4ec83a104ce19cc6818d0d1a9a25f419e8f05266a507490781fd245246cc5d753af8f32018ca4f83070fbd0a260488c5f22aa1e6440e86d71ba2092c144862b0ca2194c3268845264e1ff44e889d7139e27646788cb31a1a2f846a6897d21b64ebcb6793db237e268c4b9803112e224744e684b71b4a0e8413392b30ce6483c368855f067a075cb1653af80c617c414593ea851315a43cc87b1103a3d14a149667052e0a241458ff70e725b3433884f5081610dc21d812327161ff4a09916f0396) (ReplayFast.packedGroup 6 0x5c864c89018ae3f2b64acd8b02ae3b3af4749571b887a5c32b8cc6d91fe6263c74a54c987865322b8bcc2b28994cae995932cae2b1c1c8bd57138e021f862a687e09b0f10bc6c3571195a6392458a570f885e5c32b82c011002a5c12b86c8532e171e844255709873e2afab83c3d920115c1600989caa1d30e243d7833f03fa43a2b81c77316615c0615787deadff157425c8e62adf71f2435f87c4ade7149428b87c4ade3221c445886311a6030419f8343073a0822b77c0c90c36160a3aac755040a304a3d3c7e50f4d44ae36f912a91131e3444452e38cfe4b8a1b3c6e706cd3cf64128f3caaf720c4abd534f903e4d3a778c7431de1590e00b9642ab4b193cad25235810a48d2a7ac1b329e9516e36e945aa33320948cc56eb904a5862acdc6e52b3557563d895d4aa4b13dcb755409801a50226cac81b1b293dee1b680f701ea5492350c6a11ef5538e1cf94e28ed71a1c3b54f3d82d63cf2995c0372655440e2a9910294130e2450452498fce4922007c823001d5a3e410968e98d310ec6344ec5903e3b125c9c4bb1725279635089e4ac870cbcb214aa98db22aa215ec6d90579508e0439422a44b00549125235804248d2a16c81f285953d603c94f4a30708bc8c154018db615fa905c61b28013a7e3758e9e996f1bac905421f802a087a5eac81f196d0a9e34282a6935319445ea45ef8bde26a2ad7c6df2b5d283e4128a0eabaf06ccaeb5609903a5822a89c67b2a254fc641193f0a96f52dc0a34e3b8c1638ea62fc7a518bd46e640f91b8ad9f5b3ca4456eb8d165bbab0fc8232c3d1bfe40e86fe912319fc44854838fe6520a436c7f310d9565e40e9596ab9f573ca44562183665882a04c2b728115ba62aa94eeaa07167ca814fcf8d123f3a6c8c81b1b214276346909ca1ff110c87f446589fe1192b54c8232d512dee19a8b7aa8870c9ca214fbd864a3ef29ffc5b927fd5b9e23e84f8801b0adc00642319776221c5ce823110c55b86064861b12b55b7e31c81bf0cd108c63bf82310d995b763bf93cb0d995b5e3be8b9cada7104c3c8883aada318dc80d56cd85ea114217bc76105ed2ac65af8ab116b95b263fb85770aea5b24a858211007a0e02b64c7f30aea3002b2bd65716195b165588b20ac5f58bc5ad4ab18e862ac2295c7e30a5615323b5c76b0d695b0637586e315cd5ade66f827aad572c8c52c8acead4b130c9774dfb8abe37ea98dc215263556663bd86e32b315a8642a8810ad3b0e34636569b84360f3c98d827d04f20c04124569783ee1eba8bdc3d9102d43feb4883931579437e4ab90df22f638f279dc9571d1a38f42478f3aa1bf12dc2a9890111c6233c1a1944d0b5219f433f80c1033e437a07cc0f90cfe43fab4ac215180145ee0fb917aad270eec4084029874600a29face89252e34ec0fb93f4ad230e241c68ac09cd318647d589571cd259649e48f7d159d226e238889aa40f481c5d05685954a1f947dd4c3198622cb2b3fc8cf23c159de1cf80c7243f487c8f056758dba303ab31cb272cc62c02b33d2171641038e053817d01c5599636f85d2acc72964569565d9a8a4f22b2ccac1018e3de2b24c673093a58b2b23c6eb15c1486600c85772432181ab21c10f286d58c692989b50f8d58be5808aeb044e2b4ab16d2770b015836597967d1e1d581657e956f2ae22bea504ca0927f5580672d80112ad94a4e1179292937f26fc26f5193a32634ca44dc1fd113557160088970a6bf4d7cae396ad254e5592abcc56f0c0217f435495c4a6bf41b4413957913d22d5c9af8b54abff0b6c12455ed96ae1dec5ad507f80f641fa734ce6915ed57a615b86baabb70f2c7d455d5ac4a1dcc5b452ab864601e42158243255556c6ad88b30ab3b004cace55b1aae62ca202cc32700b1566674488e31652560e31b9254aaf3571c6148c3083db00440f6553b90aa525aa93c1f7017256b252ac0dd07a2173452a551d9d1e0dc2a88d12113213db67b690a8aa17078c01f55078776541a476d6010ce6580c24e847511da3054637921112ee26444f98fab0fd219a4ad788391fda089c0ca88caaa0f41e4191967f0ff250dc3459632a9fb3b544c854eb86463b544c889f31c064fe4112840b255542168a98b992109530600c8112a97f2d143c28b3ea95f3ec458054abaaaa2d6aa43cb310f0a2cdaa14c38b15fd4e468c99018a71703cc1cb836ea6a33a2436953239832247a50ac58301922852989c42f086245aa8abd15716852aa6174877f15514bce56d8ad515b2379c55d52198a6213ea8a7c1c71599422e10d95eaa0c72ccc5918afd1bce2b3a829cb21072a2c3a827cb3d0ee62d02780cb0515da36cc55f4d8f8a1255e266acaf70ce62be261cc07b00f21eaa534c757175d281640e87a320c51e9e33e867f10ca2a648e385a489fb5ab4b1c967d12ce5a8a1eec67b21150a9e3128063258e453c1538ff686b706940d7814a843f004400992f312e1002e048881d00160f745b0835b0c5619347c5904f168630e459a944d0c321e9ca55821e86b7024400583dd0e0620748dc835b140a363c40e86850f321d8427e4a0580160f74048835b0b9f207466a435b812220743ea87d106b63c0434284fda852599c39b916b052644a21adc7d5012220741ad8f0087bb002c381804d0122207436b8a050c561944329864d209e173c3fe89cf1a9a)) (q (ReplayFast.packedGroup 6 0x123c0cf86710fce18d45ef90de93831c144ab85530c324f249f28acf091a214c8fd943d159a3c0433d875f862e233a1e9c299165e2c5c3af83d312f226e44f389f513821df43bd8b37140a20bc371861d0c3e297c54b8a1f0a96382c97681bf0c7219b24e0c75f1b362cdc3718a051c190f4e14c8b2f0ebe2bc47468f9911c63a241e986e3165e1dec59b8a050ee62cc434288251ba62c5c56d82f1073a382c4db89c11ff632cc43d882f0cc211527fdcb2f2c7615443f28b8d1ff5374e3828b2f0ef62cdc3b98b3112621a143d88b17104a374c1ec854b096e137c26b8043091a0ab435c81e304925b245c64dd38ee22094561839f1a3e2c146e9831726962f3a68fc8251a3d374e5618b05062e42a43648dd287a70a64597875f07a6566459b43d3962e1d7c5788a05227e1b8c1e9547d8c3e18749764da188aa24844928cb31ea620bc32f87c487a751f456d839d05e239041e989b70cc23682a3ec7052b62152c34284b7178651fa89fc6e324e1347e5c683c51a3d28163a0874516621a144988a051a7a4a34b8249a58eae152430e8fb68ebf2bc458b8825166644fc59b86370ebe279c4fa882b105231ec6cd86090e822c14a4393db0d0a5cb48fa96688ebf2ccc89f8701104a24043af8771290e1a143b082f719de1adc39a87372e0a07dcb9987af0aee2e34582475f966644fc59b875f15b61baca3e475f966644fc59b8d9b13e632cc415861d0c123fac41489010e021a44412875f0e820a8c3a787af16622c1434293db23ea1adc10889ca8ebf3a24471863714be2a5c50f888f110e26943af84b71b4a33dc2d58dfb044a03a41198c47160951f674488e32b0544fe412947b10a6173c69e8d212e09186e30d81c30cd12ec619583c707012856a948bba93130ba43e042999762262457c8af315e22bbc57b8afd254e2c0414c89311dba3c3c8b7429995f22bf436c861914a62a2c57d95ef1c4a44fc14c4989976228544c443b190560ec46cd4f0f88764a3250acbb1142a3c3c76e8f309e1f2d5c5aa904713d23d4c7874f319efa4a340f689319e620ccc0b58930a51b05a4b5495349efb10e4ac0843b002a5712787d47d16a528565d88a151efa2cf4b3e8f0f16bd3df694687511efa4b4aa9ac0790ca6283c89453eb887210ec0914f7d9f563df2946c82516821864b9789e722a620bc5b287411dba4a34a9a821f0f4a0a44798816b27d554d641280790ca605a4b0c96a9003a283e27b8a0ea51b10e421d821e942b2cbc58b8b2d142a2cca798c8250f4a0a4462f868b1dcb13dc39f4edd904a19444a784f50f462ffcaca95970c0e39d43b783f50e7134f621c928c942b1b643a886731652297c54b8a1f17422aa44f38fab1d124afc53a8adb03fa3b7458283c509a2089469e4989942a568c30c898916a6551caf68d2c9313262459e960d16bd26267988988942b2d8c59b8a7f156e45dc5ad8b6d0c321d4436c882f13ce3eac4ab8ee5142a29d2a3ecb571fbe2d523d3c40d0f4d41f673a876e9dbb3a2474683172732233c2ae855f153221a4365877d112d2ec6b76907d17622bcc5788aef16023cbc63d8d9b15da3ec419584f528fa5ae25d8cedd14462a6c531963917622ca276ed6ed2a6a5d0c76e56b9904a13d43cd948f17fe01dab3dc6192e7d3b76b76953520fa20945978b2d0ce63b74b9884f50f360cac5ff948f00ee51f68329474a0fb5bb441296b90cba41f40d681b103663724a3e8aed15e62bc45779735160151f6b7696b920fa19740d681b1036618aca3e4dc986560dfc6e48384a8fb54d4a3e963916522c6441589e713c2255c62d93c91af62b14583832b2cf551f6b9c974528fa5d02b9ccb2f165a19ccb9c96a92e620cac1bf8385078a090ab98cb1714be2a5c50f8b052e620c5c63d84112cfe302c30f89f50aba157c48090e8ad735bb441296b915e62bc45778b011e5e31ec6988d9b15da102c3b88fb106565bacba3d61b291e268ab5cd6b92e8e288c54d8a632c722ec659e8b3b105619cc4f38fab12ae127436e8c29283a1a7c3ae8bb0ae930c5c20883892cfe41341b6883719ca02848675747ad725bb4a9a9743ae86551cba2d5651056279c47193aeae873cc4ba0d67d2e7f20ac4f3972f92ae4f9ab96c839106a102c3b8961aacff0c5c20883892cfd5ae6b769535104a2ca45978b2d0ce63b74b96832b291e5cbc4f98cb3105220ac3a08609291259a49938293086a5ae2b97cd311b36102c3b896eb2c36272aa47c68b291d5cb65948637162e2c14b98831718f6104430489f52b1652247c288cf0e8259a42a88c9b264d54d65ad8b370c3220ac4f38957093a54d2b76c82528f6214c2e7972d0c56194cb76801103965cbcb82572d90a651ec426843b2e5a45bab9cd73928fa3b76a438b311dba366ab9ec6092d4617f43c284e317f15cee18b8e7eae73551cab28f1d16a95cde4668e5cae6b3cbc63d4c9b904a326ab99c4f7052601cab98cb29162e2c1459b8ecf18f55cbe009946312e259a4730572d90a651ec4268c9d2b0210eca9b80112e0a0054a31826712e226bcb3485530e9239fab95c989167530c66188b36ae5303dc07a8b9eae4f58d458e54398c32319c659943927c95c2e485836ea627215c40e97270b9e3e2c989970aae4f207442b884d0b9e4c4ab92c21b26365c8e13e8279059e09228fdc68523f5) (q (ReplayFast.packedGroup 6 0x27a47a989010aa60fa43a28b0d062e1ebc46781f70ce21ae436b91050f7d115e412868512620ec421d81cb0ca21e8c27a88490e7e2ffc9f4909a87d31ec458f8af92cfa2a9c5378a2f0aa610dc1d88b5d08ae411c3a289e913d61a5c7a9897d01925b7c749854b093218d497687c4876324c44a7928d0395067e58f855316c6067cb3e882b13c2316c66c8d31059638b20cfcb632cfa0ec207cc29901f20f4c0cf8aef07d234847098b230ee62c821f4ca9314361dc42a98691104a2c9c31b87910f0a45948b18b210d0a1d8417b913f19de1cd439b9439024612344b0818f2e664f942d2809312a61b1454c83191199067e14c80f90ee20f4c2a98825033e20c430c83e913821ecc18b8c2d130218ac31a863917e62abc53b887113661e5433d9736985b0b0416582c91411260618b86190aa635dc47185a50d8a233a3d9c6190aa620943d9862b0ca2194c4ad947b105654e47d289e692b701c400a8e5b28263dd472847b397e6333458843e98ee220943b983e90f662bec34289311212194477d4909926220944288849087645bc27a8c2c8f671df43bf86190ee20e246bb89571d1a238c3d98089010a4dbc918866e8f67154c92f9399062e18641c4895b0182008cb70953d0c56214420593fb046646143ac933f27a220ba1f4c7730ee220941f48afb15da1a14195843723ea5d1a1f4c6190aa635dc4ab8f99279246541f48089010a4c3c3d98e3287d335dc471925f0efa1dfc79c8e73037e5b7c0ce8977130232cc43d8909105d067e1e9829901f2154c1f48e6b16022db43808fbd062e4eac4f3895712024f943d7848d033d3ef655b8a7f0c32154c9d589e713d6255c471897d27ca4f248ca918f2dbe123489f8b69096e1e2473985a89cd71dc4412878f0f2238b47d8918d0d0a1d8417b913f19de1cd439b916f172a5ccc7de85771eb138b631b86190aa620ac97c89e713c227ac4ab88e318b625f48ca925f230235ecb6f90db1ce50fa63d8877f0efa1dec42e8b0107d2255c48093c915a618648ca93e50aa65bbc55b8a7f147e4c2c310848f2e0e18e4b258aea9a432094a3d88530b9e4fac69081229c27209434289a527d6347e32887a309ea2124616cbff0e7e565484d49a59262253c946812285d31034174845281f30f4c07c83e993ce4eaa07cc3d30532255c4718e8901f20fa44d28bb18dd62b624d2c6d70dc651345918637164e385442997070ba10fa62a983e928fe2c9a1f4c47315de2a4c50d86191b6a465456083e915b212dca2686d30c6a384a1f4c4731526286c1ec84b7289a52cc3698635044a2f942688b0281f3238c1e9855301f254a41f486e31d1211cc1e980f911c63e644ab8ccb21be12dca2694b30b421b4c31a863701d208945f28bb1162911ce25c922081f30fa41e9829901f21b8c4ab93e50c3238b45098a8b1d12238c23989a515aa12dca2694b30da618d431c80951529281625b9082934b255c9f2848d0c321ec438296050a961a1435a889d8e823eda07cc3e9053203e41e947a7891a137207cc6e301f1067e0fb86b90ce2233a07cc9570c3246542a988e324be4f949e48c3f2dde3a247cc87a7134a11cc44e84b70b42067c36980f9044a0f1c268489d9d1211cc4808abb1506490443188871a661f9c5224473897211cc36547a7891a255c8ca8f990aa62094382889d07b238cc3d380f9065610dcb64837f171a04046b440f98aa6238c92f8e892c7e18e469994b3091e03e244ec7051d12255c54187a71e020f142688d1f044a47da3d3ce8911c63a3448093990f5e07dc35c86710d961b3461684b917bd0fa6471895707a6154c14c8a050dae1e9c1f48b01230203a430c8d9b1c5a51a405c87f30fea1a1c344889d13450fa63d38a0507a60fa430c882b13c2316c6cd86eb15d50fa63d38a0507a60a6436b89570aa618649f2848d1cd61a1489f83e89cd7255c9f286191d12238c2a9882b13c2316c6cd8ab716d212dc247867b0b52067c36a80e9162a089462347a7940a0f4c14c89c10f4e255c4e0855327924f942468f3b2d821b5c70a88530b9e2044ac186710fe61fd43438689119e39ac1334f3b904a2b3ca3d88530b9e374c9fe49c1904a3fea3d3c8e312ae154c4e083d92e0e214c55786192a724f942d4848f01d2067c6688b10833f238c2a985a50c6a16a40cf8957232a497c6658e89062e0e245ef8f3b0f4e1b52502c3d3140a0a644ab861927ca1234802913f07622db289fc70123f54016744913e940b20947fd8299140a0f4ca228957187e3a2447189570c324f948ca848d2b322abc57395a316220cac21b83c706fe54e40749004ab473a249208e8d045e4e6436993fb081a2a62accc70110a6173cac186711a6539ae0b58e6aab07209435c86b5222a28a460195810662058c1fc5445853228144ab83d319963a244ab861927924f948ca8acf15062aec246870128f6214c92091fb0b9e2b349fe867b2a26063ca225529960251fe31b8da4940b281414c947f07a54cae18b8389265659faa3fc7051d12255c2a9861927ca123489f868523f60fa61f48b6ca27f20ac4f08c5b1b363ad45b450df92ae18649e483b115a528161e98299104a28147fdcafd28f6214c2e7916f1ba7194c7864a058e0a3a244718f9912ae154c4e0811d2e0e38cc4298ccb24be1864a9c93e5232a401436586d30b4a) (ReplayFast.packedGroup 6 0x2cc4a438ac315e21b743a48bfb038e0e7cb9e930f116604cc26a8c0eaccf5aac58e86192ccd5aae30c937b1056279c4ab88b527925b8c90b8af6a6f72b3490b8ac89f370f141958c751f352f4e2dd870701f22f4cae2937b166e2c546b7804b2d3535be6b78b00ad1f5774b578838ad1b031c09a56779586302c578537b81f216ec38395c517a6012cb4d937b2cc728bc5378aa7165e2c7cb578b0d159658fc57c537b81f216ec38395c517a6012cb4d927713ea27cc4fd887b19664deab25c56f2c9549de2dd80f9001e49dab25c5bd0b7e1aa4679400f904a15bc342913f0ec2570c677800f0c0e5bf4252563f862e59da9bdc82b26f6583630c8b16a6f7255c9bd84110c322b0c8338af0a4ef49dcaee55f7862e2962aeed01b2c4549de3159276aba7300c35a55c587b20d625e9c56f06560f14a618ded0d0e1a2444e816b021e1ea405b843517a6573aad8cb1715860e4c58255a58e0a0f3cb925445962e373c5785235a46a19b29f4c07105594f46b608b5f0dfa2b8a558cb1f10772c8ca388b208b7716ec558883b2b8e4f4431596f715214f4607c85bb15624f4441dc32b01f220ec2e5885d0b7615bca6186870d124fa40b5810f016e564ca1b83bb288a062c0735593878a40226b7c3172cc520ee6b785bb2b8e564c31596f71075564e07c88250ade16f49dd935f8d522ff26b7c5bb01f25694558cc312a6e564c6b7935f2c4a2ac2ad2c56f29861a1c3449517021e425aad1c40b27f156668a7910b0cd9560e325864f0b6a01c462345b78b6e281c2428c47047a01daa9ec1ef0709537e5b28acd29be2b926f6c32b086637b2a94d5d314413fce5af8ae30e863fcaa50c38907222b52a3fcb232d8a2c726e7c3891b9d5116a4494750c9613ea9f4c9af003a270c4e4897300ee01d4039897f1132071c2a5862b1a5319b4694901a9bdf031c6f752f982d615bc777810f25f148965768b031bce2afa41dc83b2d5e20ec80d96bc9cd32c7c56c954f164133ce0f386068b7745542dd8c310b7603e430c8e6919e61a2c346968d2c4e05ac66292252bba4fa49a15225886610d491253e98c5641f29e8c82524614eee2b785bd0d5217f29a1d065291139a642e85bb01f215bc67987f50d161a346a8968d02d633145038e690b9649dc2da92f9a94202da93bc82501f248c683295789cd3354430c856f1d0616f4315907d16c62d6c9d58e6913cd41f67678a9099e716ec41280f90ade33cc285907ca4430b4c13d507d904a15bc1a5968c99e720942b784f719e641f4302816322530adc2044c75821231d27cdc5cb232e444421995a49ddf0cac8cb8109078e444432585f9286d3546412832b29860f14a47868d113a1ea40b5810f086a3314629c08f0701227601e803f070116ee07c856f0d0a3d64a61831510ba16ec5978b1715e22ccc59b8b050ef610441c48de3106e14e46059707158516ee42e80f90ade3d641998331062a1a14a6188251f3616ec1ed88110dae180cb31861918a62be45778ad515fa2bb487f889c98a71864b558cc72d223544629889d8ef608bc6f18411139250942a5889c9aa3354456c45bb8ade3d6419983310d0a20942e5804d101e425c30184f70916509477792c7030e058c0c586070b7605127cdc85d01f215bc7ac833306620c54b8396631f362c7c57c8a5915953e6e30c868529863e6c5778afd231a2bb455e84110a96071c41b8d290cdd3e6e30c8685298615bcb55877b198e3e6c20889c909ee1b8c2a58eef1f6e18a43a08163198a5a3a7cdc77b1f353bbe34288251dde44a430251f788d2073e0c281cea3eb49dc6d9518f89ea5654302516387ae174207cd36901f144a60b192c6a1bf51ec42985cf1ba6518a84dc411209a35ec5ce95b317764d0c4f65083872603ea81cc411106e33948268d7b0f2256cc5ce806b13da2eec47c887b038a5b326e9c8251ba5403e36f94eaa00b214c7e94ffb9572222a7dec2f11f4b4f447074efb96a62c745708b551cd71b94afc4e51886e059a6b7cd6f16ad38c618f88689adf35bc5a947958f2a2d8a6c2cb5316ae2d6c57086e52afd20eeb12883a9af3154c6bc4d1f9262004cac0928c986330c45974cf38aea13dc777903927c657dc6c24c2d8ca644a202fc74100bd2fce37293e08d2f1a243439411003a26bc4b689c912e61dcc3a2869693672cbcad88b3293031a141928215013d1f162a986191ca91ece030821d18091e565938b6d16d22c5457595b92baa1a5e372959b131e390207cd15501f10a666798370833f1aec25486b681f3209414c80f91652067c1f495f128f6214c2e78dd328c50fa6412868512620f4c21d8d1f28c50f4e498894f251a518a0cfc0f915e62c6459e8299104a2d140cf8771297e1dec5a0913f0ec22e54252419f965258e441589e712ae4f2456289e118b6298c54d8a23104a20d441b862b0c7a18ec205841108265bac5ce8b0706560f1c8ca837f1ad22e342a885750b02273424781d510c9050637193ba81f30a641e9855301f228bc5378aa7163e2be40cf967d08ae2d7441589e713d6255c480897d1c624654b6f814116be0fa43b887790eee2e7434b8b0d062e1ebc467915d03b6219234bd127199905063808e1528f6214c40885cf027605040e586530876403a1f4c0f905320f4c57c819f2cfa2c7c22b8b5d1056279c4ab93e5091a)))) (q (q (ReplayFast.packedGroup 6 0x129488a4fdb9fb62942ba0c1690ca601ecba0575192fa3a4a2dbc5b716395d3eb2a8b32ae9b2164620574b801a1f7264bd065192d5d2603c8073066653caba3cb4516022c544f78ad2ae8b2d5c567802915cd5cc6b988b32ae870a2c3b18736ae8320947c4d0651f114d0e9a18076a2272c9c8898aeaa79b1c5c9e68836ae7f084c89d573d802a004c6a8573995ee0c5c5855735966e2c045758ad300522d6ab98c775166151fe58e8b210cea51fab97d15507b55876298961cae5710ec21c958127d6256c00a81ed0022072c89c801d0ce61d44b8c4fada0da54dc4178fad19355c2687f970887e7181c0b583f32d561fe2b76c43b0872102c8b7958127d6256c00a8011039644e4b76801cac0358d472d9600ac6b0f146f64d61904a35821afc35f2c695c9e33d87189c831b9472056fda4ee2bf2b7bcb6316da2c9c58a8b0115d65bb6178822f14115b8676794f0ab230cc403a423b80f201f4ac8821104755b3600a80130022007482389aeac6b58d458f56c98d0e1a2403a56c58aa63922b4cd69916b95aae343868900ed35861998d60ac8f266cb23567784fe0b82b33cb3b16a62c2cb208ae0ac8f591c5a9566397f6264283bd0a72d7a104483b52e1a5c244a2b2ec07900fa209416c8cdf07f209dc0b18e3499df1d843428ceeacb320945c6937b0d0e325a97bd70529360054008801328c6072c89c89af0aa612dc37592f6ac4f1a1414592c70e79580e5d08b5eac030cac1e28c47011e0dfaafbc04b04f9563eb958b3c86f30c5c1bc557d95962b3c9538ac8aacf4d7c89d554fae4e2c7aa78d625106d528e8aa9128a6f713541958b8d0d0e35a4a78535f8d720ad435a435fac4a0d7a97ccb152c6e2c3293bc3170712354a507ca0f02d25bacb548072941f01e403d8a0ea4630f648354c9ba0da3bec5ab40f98c0e0f9c809400f81f2003c326881d193648c290dc07b17b210ec9468c38993703e4007864d103a15bc6668b8d1936486c708c5311c21486e326881d086e21346668cdf140e134440595669e0f2be45808f0715ed47de181842923ed485e030876ea3d7118440a5191a90e2cba7e5c9c312da26bc4b989c70dd6553a777ca3314e62aac5de4e97945629ac5518bbc9aa3010401e85c499cb272c4b68971138e25fcabc89a298a70074a3889ae97a70e3474b48ed87aa21643838810801f4da4007471f82120f1c62991108b770c0411f827a8a171c1cae244d58d12142a23ac7e30fb20b4c186400fa2aa16ec23a80f909aa2cdc5938aeb160218640078eef27922b4a007cb630dd60e7455b8a7f147e2cdc58a822f062e46445ad800f16d219ec4158d5313ce0304064895712023a3474487af148a4feca898e9503f2103c3c3918489ab11d44768ce509aa1c7c59794a3162d1c7e23a871f163e2c0c56c8b212b061bacabe92768e3f2f4c208871f15f22b54a578afb045e1bac41b8e8b1c051c7e30c8f9b15962aec38f8acc89ab3394476847501f20caca618d51165e2c5c5618adb15e21bac26a92f923d5135652f8a97143e2cb426a82031f9547ae34386891395354623a80f91aa22c7c5908619242e2c74343868926bd354623a80f91aa22be457d8619242e2bdc34386892435354607c861927922b2c9bd86870d1247aa672c8ed08ea03e42b785cb1dde35446728b2f29472cc456d8b050e3e2bc26a8cb1f16062b645908aef0f0a19ec18b86eb071608bc74a8e69133218ac48990370b7d339623a88ed01f23bbc30c8ce50c563b3cb474ce588ea03e47778ce491db11d42dd80f9001e3544a5188ed165e287c54b8a5f162e2cb45618b0515e25b94ad886dd08224a5c8f048ed81f2003ca5188252b0641bc476862b2461560e5818ac115b22c745779579862e089aa51c0f90ade209481c832b291e528c5978a1f152e297c58b8b2d15862b6c57896e513961b741d492972c4e102c8f054a3904a03e4195948f0ade40e48f5921b26be4f2630c8f9aa6bf0cac97c89c8a4370cac97c89a2a3d70cac97c897e9bcf1fa40144d518b7603e40078475009a3bbc6a8862b0c96193c6f3838711da2c5c56d8b0529462bc26f3c5cb0ade209481c8815102658043ea829119de2ed4503909702061702476c6191bce2c7c50d8a5b15262b6458e8aef0dba080c4764de78c323ba430c8b0b15ae2bb4415899b093a080ca1089e69aa303e4672c5cb104a15bcabc935f0b7932a63a48afa97a718645768f9b157d11d68aa85bb0e0e11d459b8bd32b1e03e4ae28d511ade2c5223ad15508e9135641588292d461d24ab2447589aa2f4c2dd870701f25714b31870701f2571423a8a1f152e297c58b8b2d15862c1457895b10ce6104436e967723c2339441b92971f561e44102941d213511d607c87072b8a092c3d8859f0c323b3c6f38a1b14b62a4c5818b1d15de413436e8ab52cb211d43ae89571072356c654924ea0730cc48f54de78b6e19cc6f386dd156a580c3ae8f9b1516294c509903915d93e6eb2e882a9bcf2af45058a8314962afc415921b2e9116de5858ac92bee2bda26ad15501f2530c2dd8707078a20546a88bd31cce16dc2b795830b8a03a47cd84d5165e2c7c5658af9279201bc6f344d581f216ec38383c5102a1354ac1c3c51bda560a26ac0f9298616ec38383c5102a35445e98e670b6e3e6c412856f0b8a03a4b338b17165a) (ReplayFast.packedGroup 6 0x3db44e050d3959a2c3c59f8d6115c93db6850862b2b42537c3b98f6ca1432d7c5678b1116822d5c5738f7d8ce635826e9c6d91b5532de3f28cb69aff4fa466f9220970703542cc49ef8b9a15a4a238d7f0b9a0f445c184a9102921de58895fd01d62c3a2e7d23f0c090b7e5918b210e8a21da14cc2991e76173c16f82ff0ad220746e98931207227bc426884b129e26941d8862b0c9a1dc400893fd002a071ca31801d0dc6152c93889790cd927be40e82df0ad240e44988dd305323cec2e782ff08163df44248f450ee21e8c200895b039600449fe8015113245bc4e6801d01e61b8c4f7890f12222f8447d94b29efb18ac32686512c424fac4ad81cb00224ff4a31801d038e12dc2a590a91e833c44336429985be0a641aa8d951ba610dc4a7895a8533173c16f82ff0ad220746e9893120720a647a086d71efa2134425894f134a0ec4315864d0ee2004489c801507a60074178907b896e152cb184f7d85320b7c2e782ff103a3df442487a32dd93df632896ec8533207416f8569207224c46e985cf05fe0c943fc90751eb219c49ec82991096253c4d283b10ee2256c00891391e62087cb8c801c853324c46e9881d1efa0a644244f7d8ee21e8cb9542998816193432893eb12b64ff4a3181cb002244e483781c701e60074178822f0532114a7a0c80f102234862e683da8b2348fc2c887388b9f0b7c17f881d0b9e3d043cc8c9d1096194c2058d21200a1c1ca1e8e1510221f842e6838706024ff4a318123002a0044009916f2826071c07982671f41348640e82df0f32212c2058c9d0ca63d042e782ff0ad20134a3d8bd521be34844ad81cb227212dc11786eb20f645bc9fd8a09121e0b8c5f097131a763df283dd139064a1fe47ac867114aa3f366b093fc8b2348fc2c8873e85bf15a440e82df0ca22134b0e88489e77173474149c1a7a254dc4e08f3a90ef2c8c43b8b209e7717ac59d9663167d27065d28acf16ca03ac5888d6115cd263e4c793bc85bf0bfc40e82df13821eac424884b25f618ac32980150022004ca3189af1e7617347418d732dd93cee4ad81cb002a0044009801d2b0e4ff24e0c2df0ad220743d88f411e7617347418d731c2a204c38083871ba6270423c81cb002a004c89c81ed04ce26bc3a489de9e8346fc6524f3b8f620b7c17f881d1ba6256c86f8f3b1a42072c00a8011002603cc1c989af123a25440e384b70cf6358489c90051382099c7d0840b081e213431585ab207e5bfc73188e30abe25e49808bde9ac320643f48a9c85bf21f416f4ca1963e2b0458c8ad910322c0a3b5c59109510b7e40e8fcd103a0b7c426864d0ed6173465080d5101e3a0c2b48d610ff215a4263870b0c0616542f6872f2b213586b64870a9943203c2b4859919424c323b5c81d0ad242843fc80790ee20b7c66f82d305b23584426864d098e0cac025881d0ad21fe4426864d1e820c9419880750ed61da483d84a901c220349518272a0f7012c95182768ed71c14251935f0ed53d063158569064a0cc47a080750e5e128c2f6907aa143207403c877105be337c16c8d612d921da417f884d0c9a1fd49ba8f6d009617bc8aa82d305be59749c084a926a941ee9c0859a9edb18ac34b91551e813c7eb028af8994315a440786030b3121de58f80eb163113066818f1e85ff207483d82ff2eaa215440e8011085e4cf46b0434b8696152c81a434b8e8a57f459f8ae510322b3217fc81d20f63db41a588770156215440e90a12d0610bc17f884d109618ac3268771098201d4344870b194113061a58855103a02acbaa88771eda4284b41842f109a1934260884b05a61dc431582ff0d0e434c650cca11e815a0e42a87ab1cc93db61a58855103a1a3434589731cca21dc790868b0d1a1a144b886d910aa1d4403b881d1b0e19c43b8975500825be45d29462869715a440e87f9066215a47b6881d06954c363b484a8998719446614f6d903a3db483dc65126193db640e85690ff221dcbaa80ab10aa42847b68d87002a072c7c1801d139a5a0c4b683d519825a840f6821f0dae19cc2a5907b1ddb3bb46995683a82602ac9fe80151f0627340798315072e08bc1b7891111f6597e40c84b70fca3f9a502c6e514094286baa8855103a54ec21683c10c9a212c839965e9edb21dcbaa80ab10aa20747b683d51f52171c17f801527fa072c3d5941328c600744d7884901e618ac80b42ff87aa215421782ff109a11a40c290a09edb20742b487f9062a21dcbaa80ab10aa3db42178075109a212c315864d0ee20b4c26390d319423d0425191149e835a0c9e895372b4241b47a08ae329cf2b940758adc9e833d04b0294e71d424af4a9654e79d2a58144c88d031d413d065ae8af90a963d0495e87bea1a715a4385872f0c0617b42cd859503122034a734f6da27200549fe81cb0f56504c00e89af2b36212c11783971332102c8694877aeaa02ac42a8569103a173cb8788ed002644e472d801500224ff402096f9139a072c25b88770ff20c547b6870112e250443398819138d504621683c12199206625b822f072e03cc40c90189edb21546208c27138e268c117930d0c5640fa43bd70f1eda19c400880150026072c34784b706d24a54a089019134608bc1cb88769edb19c4b878011002a004c3cc8c9d0396404431584b7138e3db480c575590aa20743299416aea7)) (q (ReplayFast.packedGroup 6 0x1b8c1f484b705fe384c19289a312b60e2486f811b062a1a1489c82f11df625fc2e68f6d28a6051440480b9222a0cfc24691c0869715a440e808b09aa0a6442982ff05be1a5c78f887716be2d7458696990e8a152c1c4831713ce27a499289011ea602e419e81f712121c149c7804b15965c8c0e3880b06964c3a484cb5f27a22e1c57148778532214c04586971e3e0bfc16f881d10ee0e2418b8909271e2e8c55687450eb21d5c59f8acd229e12dc0798f7d1f4218d431c840d1dde37846928dc4955b0e245568b3f0cf6407a556c0eb14662aac56684b715592e8e18b8389155e29dc51b8b412a722d9456781c701e63e84206840f155a1d343a78ba31216244465988fb1fd648e48544ba381e60c5c8e88233174622cc4b0805d017628225d1ccb324b63fac6fd8886941303cc5044aad81e60e2418b81c71f42103c414932513ce02ec74688e314134a6c07992cf17be4742484c29910a6022c34b8f1f10ee0c5c17f82df071220749e8804d12122ab42e68ba30e8a1d645198a7315562cfc57284b705e208bc504840b081a103c61690192ca21dc43be8851112e224c31592e31d1a493a616c31713222664686891310f60cfc1b78f5501724ee25d1d4e705e240047054aad90ee2ab43a28b3f2216434c5668cb715c92ab643b94e72bf22cfc88590d3196e2b324d2c317071215a440a86031a4d242618b8389155e29dc51b8b412a722d94573867b203226446598d0d24b620ac7f58a45067a157c2ae861d23391a5e2b4881d09aa0a6442982ff064a27bc3fc804b0d0e569461686970232344a1d8c569103a0ec21e9c0b9069718242cb42ab9f5629d2045c29910a60bfc2b4881d01160b7c81c89a5108a210c15593ea81170a6442982ff0ad220741a585cd07a624c481c8ea31eda022c1ec945321be0ec632887a3055713d415586070d163c92045c299069627bc17f885307a620742b49039134646fc2e6811d0e164f4440a808b070e24245a983b115c61d442058aac92130c5c40e856920723a8c498885305fe348c4848f312b0a2b844a7822f08162822484c54b096e15a4339875118aa2e945278a8722721df43bf8ba31212182498749a39d4624c42b4881d134645bc34586510f460aaa8dfc56905fe0a642e6881d20723a8c7b6893113de214c5af8b11168254e45ab8afd07121b7462a8ae707b2514c86f86510f4613d4155860702d63c8286fc011002a00ea7b6c1d10306061c2cb4ea380f654d262ac673062e4064101951087a727bc2e6856920da3c7c4e08c5516ba2c345a986ef07120c5c1e94c558ad2173483689ef1e3e270443b8389062e1da483685cd0ad231541ec88150952349e2ca85990c1202e4661d215105d31568368d231936277c0758ae493832d7c5888b5716ca0e2418b86dd07a7303c751932486970a6442982ff0ad22074025834b0496270449890390492437c8df83d315f22b2c59e8b0d07625c247b643d3a4e243fc49886e30a960f4c5418a4b157a2b1456484b70ce61d44776877d0efe24249878609174654d49fe49098ea219cc2a586e3037e071444b8883008e137c49b89351f32340c5d489b90eaa507435043d38a9624c40e3890907a62cec21d8751261e518c3048ba29213071c07989090ea23cc4b9c8c55129d242607981c70a961b8c4988909062e4c3c6938fa10c12187c30e840b081a103c5d196cf251a3cc400a8673006225447768fcd0efa340c5ce8755177524260e3854b0dc6335457b8a5314262a2c7768fcd0ee2340c34d848d13461a2c27b848b121214cc26349a39262207461689a322de05ac661527192622afc58581c70a961d44987860917464886a9a895aa37f24c45678b1116822bf40e3839301e60c5c7d0840b129e4a3400880150039437e2b4832508020f3c3fc8063055a201c3b5859493830a64429906d138228bc5378aa715962d7c5ae8b3d16a6071c3778ed51f9b152c4bb89b7260219b43378e0b0c7251f24e0c29910a641b4a9b881d10ee270487f8f1f062e3f3480fc6e30a964284566901f167d42863b99034a03f071c3718317096e03ac5d280f31efa1dc49a58fa09f9b54dc5578a77146e2b3c5a08b5716ca1b743a58c0f1b524c9424d89e701864ae4467888703fa37ea4e0c29910a621dca9b89c110a641b480f80eb1f9a2b3280fcb3f1fbe26dc76a8b3a9f9b1b8c2008853103a12dc0758ba50ee23df431594fb1d753df6acc8f11215121de43b8b0693832abc51b8acf16222d04a9c8b5716ca03cc36e8ed512c226442d485ab25364b3c9148d3a86970a64429906f27a242848aa834b011627045658b3d15f20ec47b6c1c701e60c5c62ac40b1f41270614c885327a215a42a789c1103a315455d8add15c22b540e380f30ce61d4418b8fa1174a102c80f4c55903a40e41788c550ff20c5477d8abd0d2a2b2277dc22f008a097446f88e7175224f41b58a0508160f4a62ac9310ce21a2c61684c52c0e3f34a31408b95da2c2c56b854b0ea24afc04549c1926219443298f3112b6518c9fe8f7d22710d2e14c915510a642849e882ff0ad2207478f953720da270477d87f9062a0d2c57195f52d310d2e9e890d30ee60d2a4e0c29910a642849e8906f05fe15a440e906d08f227045658ae3167a2c340e382f1008a03cc7058c55026527068368671214215a440e90d30ee6) (q (ReplayFast.packedGroup 6 0x4c0f6899117f626ba5f5c81d027a214219cc309103a15a409e85fd0d52180419c93bb0b8a17240d48e5b03ce14c466643398ad2207409e860126c600fc42f8309103a15a409e85fd0c0252240b4829d0672004c29883e7109d25ceaa5880113ae273c5f08ba927f655ba22cc32b08b10c2609e8309103a15a49b18600861320742b4813d0bfa1aa430083090f4225cc9dd85c50b92404c21e81e692e70c2401f800b103a15a409e85fd00fa3b8c300919f027f1e8403e8163027d0c2601f885f103a04f4139c439109904f6328813d04e600fc329800b061225cc8b5430984e600fc0058651027a153403186250c9a194c3158beb10ae0c2418187e10fc6185c0e594630022004c3b88c0312e21b9c25b9253139e381a5f5c273007e002c09e8063052e18244b986530ca2193431586170396518c008801302461b9c25b89af123a00c44a887fd139e2764678925312fa493c3c387892dbe224a4b9c6510f422faa09ec2730ca61944326862b007e15a4005813d22d60ae421c830312e6194c01f8651027a45ac139800b0c9a15a440e84d51392451c251947500e927262b493550b2a175406d80d51806492c35a497396ce2d0c5ac8c2d139225ca181c7a110ae0c0c3f049c996c21b745a184b70cf62acc51d8325233e3b54246896113223a1c90785ab0da21e1c074822517ca0e145894973964a2d845ac86dd185a12dc5b3867b156629ec51d8aff105255344f389e109223eac4718e89257e494c2e98da50b561b443c381d70abe36e217ed0ab1c0d04f6139864d0ca61944315881d027a215c213887d1096072ca318771096e1b9c9298dc0827b193432986510c5615a440e813d228e543ca3a816305fa128c26a8951227601d44d789cd123a00c44b989c9052e256c37384b71fde2e0407b89cf19e2494c9278787293d0bf62b4881d05fa0c947c387f885fb058c139803f0016194c32882fd06aa2f544ad8841027f153409f913a85fb09cc01f800b0c9a194c3288b75100227444eb8cb317c233442a6913b094e185c17e944e827b09cc01f800b0c9a15a48cf813d26aa16542ea80db1c27300c71a86bc827f0bf409f4cd18f424cd40f686db039504fe89487dc827b193401f8569233e09cc00586530ca24d542ca85d5298a036c09f813d19a22dd440089d11966384c5878da91615384e2a6913b1c264c7c18396b71471384e2a68b751002275c5f089d12a6e4cd451c96671daa17c251cc30704fa0ad43ee45f196ba2cfcb208ae484e709cc2f880630ca2207451c9581050d28e63268651098e384c13985ed0e5e194c19c8a3900213a8e1e691c29b8b10f4a6442739c26193440e82730c06451c251950f28ea058c89d833904261a241fe94a30d6d0ce64d7801d139a55cc4b942fb96ce2dac3a28dc484e7384c9aa864d007e15a42ca85d501aa207426a827306723e2a139c56926aa193401f85950baa035409e80db027e194432984392d924da4ab3885f22761c3c70d821905f6337c13943398ca61944326861703960ce4a314e13807e2dc4326906d2046371219cc9af067200726e2cb4316ce2dac0758b609a4f00fc7624d25a73a2002691c6ef16b128e621c8a3900e9344e6fd924e9987382c57e4cb7a46a137a64dd36910bd31ce5fd89d098d315343ee4c2d96ce1d245ac4beb80c60bf42a6974a9747274c5b34aad84062bfa51cc3330bdd27060e38ac8934b0c5c661408b9f0e2e3201fc03f0c9a4edc2e3808b0ad2207421b8b8d090a59e214cc32b0bdd00fe0458569053200fa4bfc43d10a10a661aa881d086e24c481c894f244100fe14c803e90ef0e7455d43e98ad241c21a5c54b12110bfe1968bea8533022c2b4881d086e0cac14c96eb0ca217bcb2c4299886e4dea01fc29910a6022c2b4906d0ed200fc2e683c7102a1b5c38584a90b2a166430480d5105e279c4f48e891ea60bfc66684d10ee20894a1594332ca23f7c5a042ff8ca2194c42285ed098e59c40b3823f00ea0df43fa848a807f0bfc14c885305be022c2b4881d007e3c7c1a583c507d2333421b832b08f230e408a837e87d3194432988452ce208fc1c1837d065e41ca1a5d06d193620a49e889e713d24afc7a98ae715c63f7c572403f811615a440e832307761fe4733834b03de00fc24483e9047e185c63985fc8c2f1944329801487d3090c16e8a39286e41cc428434b87760c8c60f92b506f9022e045864d181a0a64429921b07d24edc25680e90b8e0bfc2b4881d2c964eec35489ef0c2e18241a584d5246235a484b93d10ff2128c634831525b6404c05c81370ee221dc59190f3164121de22b887716ba2c3457c8745134921de43b8e7b1aa521de5768ad52bde52849494457adfa2c421a5d3b7181a171c93a92db017204dc1a586d706b10fa62b4881d126240e41d88e5a869741b41a58b1f16462c842a587731f6d0d2e2b4834b07d22c3493b8af887d30fa422b8697905e0c5c1c4921488af2bdc7128afb17f626dc7ef43e9961e152c850434b93822bf2045c569103a022c26a829910a60bfc1a589311eb2384c22b83e91d460ec4124831506660c944ad90df002a254448e89a3071212dc00e86e30a961a5c382938f055a4ff440581c701e603847d0848d081e135c86a89350abe2ea46a68a088d2f15a440e84d51d4624c41d888531eb20ccc00a801d0a96) (ReplayFast.packedGroup 6 0x18ac3268439279e33ca68fc32b047e4d3a679cb35143e2a5c5948b312ad22c5c5978af10dce3fbc25b8cf501d2275c4e78be11752353492986d11b4a483c3c382251a3e33ca6b1cb35166256a45964c97803200fc64b4d51966a2cc458b8b2d15e20e84ad442df807e003c8aa82de9a4f58e44394d1f8abe1fa41ca813f1ef533ce7df8b049367152c59942df8ca61944326862b007e10e46798cdf2a5626cc17d82df1a3e0e8419583852be220040748e4c9a3f54ac4d982fb05be552c18b8b812be227444e7855319663534b4c925b2da9344e37386f916bd33ce21c8cd190be386a63ed31f0ffd30ce40e88509347268c3034bf7a17a2002120c43d04820cb41c24bf5951649845434beb8e922d725f2c3012db12eb65ab8ac915c256147078b1c96f72dec5ba8afe939310f4a6949a38a5a120c70f41ab987206ac42848d798fa1ffa284c71717ee3aa2282cb610cf61dcc78d436781d23efa09ec5090a0a199a056cabf1ac62c0a01fc13d015a00fc4988367054b3c3c8b5413d854a00fc00580ad027a1e647a283670ec615346dc489b9d2a2b9a28cc4bb259d0ec6342935e854b0a9409e8df301590d9e3d184f517fe0ec2181c5690c02478c9aa42a5827a02b47a283fd015a235c15286e706061dc43d18d1f1e1e268c72d801512b60044091826700625a943fe89d7139e24ec5f08ba91a9a38cca318c3324aa11cc1b3863521610c0e01f813d10be3d92152c0ad054a1e8c78781ca854b04f4693429d8a12135a09ec03f027a146405642898cfa5bfa09ec0ad027a00fc32686530ca218ac40e82a50f32002c42b901106061f84a0986170022004c0e594630616254448e86e7096e1ff489c829d13ae08bc2468be11a760a240f642a5827a193432986510c560a9437387fd13ae273c49d8be11a9a226c71988d70c2e00440098e5b28c6495448e801d191e12dc7f78da5241e1df4a0987e50abe03dc7d948d7926202b244dc2a5027a02b422186530ca219343158931084e185c008801328c645bc4ad80312d761b9c00e84b71fde200c079854b01ee273c4ec925312fa1df43bf91ef24110a963298651015a24c40e5413d807e02b409e88d7015a194409e8799007e002c152889b091a194c328864d0c5624c468f95cf0c2e072ca318951123a0a744ad489b815a194409e8799007e002c152864d098e194c3158569148e467c44d42a58c4a018c2f690570a9a1ce415287dc913724c468f80110396518c091916f04ce254448e80310dce12dc67a83a113a2275c4e78cf11a1a2f846a6833d1b4a1f9482e86d10546075c689413d807e02b409e851992623e2a19cc54b0dc612dc49a893b18323534929897b1b4a483c2d5877d0cda1f942af8193038e1b445f28e72827b04f401f864d0ca6194431580ad0ad224c468f86170022072ca31801d0dce12dc2a58b7f13a6275c304893b2086467a09ec0ad0ca61944326862b1262347c30b80110396518c091916f12a22474018801d0dce12dc7f783a119ea099c782854b13a6275c4e789d9012a05e430e8be11a9a494c4be85a5241e1df433687e5037e04f214ec6e70ffa273c6a689d717c224ec25b8fef241e369426b9253014203dc3f285191f6508c625b80f31fce4a6ca5987e50fd2157c3be86d1179e04fe2078bde827b523411840ad827a00fc2b4881d015a2d9c5b0813f26262dac2a587730dc61d147ef89b7112a0f7427185fd0c123eda09fc13f0b3e00fc0568b6116ce04f42bd881d0bb22fd4005829d0c12018c19c8cf316b230b436e915516262c945b0867b14f628ec57f882b13ce2dec7d58901062e49dc19e8e7f175a026c44d429d8ad220742fe860129124eec35481690b9233442e2413f807e02b417d813f007e4c4a09fc0ad007e0bec0058b4316c204f440e813f0c1218940318339162645545928b670cf62acc51d856915fe20ac18b927713ce233c04d89011d1a3a242ae87af273207dc14e8b591bbe30146e0924a853b12dc36e945b1a761e1c5ef413f815a00fc59282fb00162d0c5b38b610cf62acc53d813d0ad220742fe86012912138c0b1816917d627248cf8b59185a2bfc09f86dd105245ac3a589e713d214443cf86ff1d1a3a244d08ccd03aa34cc38e8b130f120a049cc9150815b45540564175860a416a056c1752c2e02b20bac0ad02ea018c304813d17ea0ce414e4cf38ad2377c26a8dc11aa21a1c251935e867310dc19c4bf5807e15a440e885f1d8a486c42684371b022fd4b0485310b8a17246794e13860e085c13e4175815a018c1fe81749b8305ac4ee92190c0e149c6dcc2af0fb905d605680630c1205d46dc843712e536e609e833912e7455414e4339903a0d541958ccd25921e843cf816912b50a765ba8cb882eb00fc2bd885f053a102c21c843b086e455416f8b7512e6552c400803713a2275c4e789db196634345f08ba910f655bcaf29699089e0c5c6e796cd046a0cfc8338175037e02542889148853b04f466740ad827a15a440e85fd0c021aa419c829d277617142e480ad03523346a2a81e6853b00fc19c800b0ad2207409e86010bfa058c5f5829d10ae3caa5f5c569247e57449b68c0306131a2410986b6853b20742b4813d0c02058c01f83390016467c70983390ad2207409e85fd061218040b4829d291233441f38bea99a320743b8879f19a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c2088bc113bb3a348f049c58b7a170432a8657015e00f472d87a5151126be3d184c2931f002c0488603284e003a4bfc19503260db238ec2810e39253e1fd8b0091332cdc24e8b5a903b0e4c56846ff802a5672296ce5b00e231e2249c7a512fd0fd610c8c0485fb1b9c36842a58e9a1d3c445423b802a004400989ae83d31d5c99b413983ee023201fc317125d002e01f800f001501b603689e681f323ec2d4400b81f208ec005813903d20bf415241e98272124c1fa89dd0f3e07a480943f581f200fcadf413981f2124c11d803f0a5a0a943d184f5198a253c76e8bff02c605ac1fa8139138914b607c8b59007e2cd430c8c2d156a2d8223cc98f1d2911660b48e1e87e71d9c3ee40f9807e2264249856f0016207407c8e1119990bf63d182f71d8903e601f8899092615bc005881d01f2109c708901281f3124c00580f9113220740f49013109a1e7c42f41e98ade002c40e83f309aa13c45d140f99132124c01f80f90f4613d4662894f1dba2ffc0b1816b07ea01dc09cd057176903e644c8493007e03e4213901305fa1dc43cf845881f3124c005856f01f216f4977889900f6207423c8113027204ec01f852d06621fe40f483531aa22dd4956452d807e207403b86ff09e22ff207cc899092615bc005881d0a6a14b407c4ba3801600fc9a14ab9963e4ef45714a69a88a2c1244cc4930ade08ec00588991e1e277222cd06d08b22d945ab849d0de6421222cd06d08b21ff44e889d719663d4ca40942a93bb124c2b7823b001600fc4ee97412e79283642893ad109926a63bf8ba292e708bc12e4493892608ec005803f103a25cc50682a492e7124c11d800b135225ca506c7a309ea2ffcaca8bfd2b2d26a61aa8437129e283c4ad49738926002c40e89730f4613d47628bff2b2a26a430387f502d65ae24b9c973087608eca09803f1a7a109c98c93ea92e72074005849310a221343cc8c9a9263078c1244493a6d2124a398c88b110e21a450680f52539124e11d800b007e207424989311626333421b884d10be1e7c398916a926300fc2498b3516c22d9c33d8619125e20ac18b915713cd124e2498355007e08ec005881d199a10dc426885f0f3e5d044ad473182d23e22249c03f0e6200fc249893114d218644b94a69807e002c58b8b05072a29a455c840b16ee2c5c19a940f185d2dde8aa8af095731e7c6194a69807e08ecba0970492632ccc59193191621185e8aa8aec892700fc24987b10dc22ddc58f8b0d2712377a249c03f0ffa274465984931a4e2cfa249c03f0ffa276c43d89d912fa273c6a68ba913ae2f847a989d11966319c3d8885f0c2e377c4988ccb1a3e2aacb518b21161e414cb398a692dbe31cc2059345267e333c3bf88971dde124c55c90b0999f11cc9158ffb216131ce0058cce98c308942684a69897629a25d1c235299d2de601c803527ba298a506c89310c603d45064a698c6a4812498c039006a4d9453144fd89322ef222cc6f91a4508ee01f800f001600fc40e84fd0476002c01f881d087211643d08d0712fe404c398cb19160e58e467c44598e6210e4498823b00f201f4005803f103a2de4809884d19be217c22c8439007e08ec498873116f2404c3b8856f103a002cb0c8a69166618645b28b1117465b247218afd071e32e25d1c81d16e22d5c63987fc94d3002c21c881d007e08ec498873116f2213442f90130ee215bcb0c86e11a222dfc4e889d7139e319c6598f5317c22ea49328cf32d923184b518e43161e57bc3708d4f007e5a8c5398a33071e0c5c8ca8ba30cfa529c413924d14d12e8e519803f0d961b3425692ef01d22e8c1b685210342596a630c03f1a2231845bf4cf396fe275c7a986e120da38325bccb3f16822dfc65a8d268e6310e401f893104762cf4b3e8b5d20261e846c68b5e8477002c01f881d047613f65b0893108721cc4679423b8016207421c873116f224c42cf803f1be613f437086e90c322b9c11d8b23195a0fec4e88afd10020e3c1c394e5162108ee40e803f001624c421c961916f236046f9859f2d9213f437086e915ce08ec30c86d708864c2442f8afd109e0c94961821b1f9e0034ae886b889fb2d7c27e8b5c9be73ddc5bc4ddf96be52045ae4d81a0da2dc43fe89d119663604b51882e9b031ff44e88cb31a3e454c5ab4d1f8ffa31864e88cb329012de640e800b087224c401f86170e631e844284653980a194610c913a8c9b18e43984617965e2ccc5bf96f513a10b7e1ca8b78801700fc00786530ca20b7c009861700221934a31803f0c563e2cb34895b039600fcb828013002201c46c0812313a600740058e6103da347c3fe88010dd20e3c89c916f061631826e0c79925a136e61fd916e9b03072c5c08d1f939e3534a264c79a2de31e489c42df92620b7a67ac0351ce533ce5b395bd16690b7e9b482de89fb362c4e889d719662f8427e887297472d94b518ba285bf00fc00782de992f0b443f042fd96622cbc17e8b2c985f287c54b8a5f166255a458b8b2f15e20e8467a905d13a2273c4ed8cf10e9e1d346868d4d10f63fb4437888f110e229447c8c2f119a169418d83190972218a617c7e90abe37ec19e833f03f239bc06642dfa2aa0b7a5fbc6e70de62d4a16fc64d0c5600fc21c8cf305be2d0c6178b6085bf194464b82df0c9a1e846c08bf71002347c5ba4d81807e) (ReplayFast.packedGroup 6 0x155489c8e5b00e2307c8b78041005a07b48eec7012ea6196c43651d5a38647049fe8e5b00e2307c8b7949b0026005400889cb0396003c550864123aa031c25b8d78a3ab003c5508013002a004430889caa387214c5ea51c1878e46fe00a801300222276195889ca33b10441c48317243d32162b390968a5b2004642852d024532163fe86d7070e00540098011007601c40e58b7f0dd21bfc642896c8a5b0054009801110022e041d583a10a5a271a8bbc06327e1359e6b388129c971c1c72549d5896e417c4ea515b87b23a0c6b3cd67102924c6498827ca2af186459b51538646470a8a8c54d28d51d1e3a39250834b0f441918eb9222206946f8514996564114b424f698ef63da45bf510b878a41aa879c4e70f0e1c5a86fc00d031a1a2c23e95f2a1ab15ac251859b001a1aea62ac8590b9a0f5c8a08817003e2d145b186d70e022bac25b8c5516b5434e54f800b156d42c631b862d162a002c58450ab8c4e3f0a6eec5c70ade509c2cb8edd1bba41443278f42900b1b8c55f854b15ae41bc40286c9229a1824305848d284e2c12402cabf008a092c58686e30a962a3c50b8a57126a24fc49d8f9918b622ec474887b12f6275c4dc8805162642c48558b0305e241bc0e38e5724864ef43e486c9015a38a411691c90efa36c40bc8bbca1632c3458a877b29a142ae7cc89b90f6242aca964e119c222812855c8551036361c6c8941a8d930bc4371854b008a071c337897912f635647cc8f531cae137c3648140a1431dec37187210c6e42163f28f3ea0e357f47db47218e4234ca82dc5670b9a33cc4f78627288d414e95c92d2a08742340058fb2a0570184313502383d60c9422083f9080605b27edd14f1641211e022866912f222d44239527026930ce2ad8c3294a3183c59c40a594a202947ed49cd8c12183c59c919929122732809d01318f5407e4588c5b17ad404e4fa8e8d11c62f068158bc0a00f1044ac550019f3245327fdc9f513e627e44fd8957196625f443d8c3f294e209c334866f041a114c2838e290c6218ec31e888714ce477c56f4fcf8c8248127dfd17700163dee7bd8d2716513ece5a3874916953e2e8348b389f132c242088b1a9efb32946004f7b9a4e401a7bbcac51c9e2c627b2c611162d3cc603e830c9e5701bc09a4f25801e42e278fc70718c9377676e8ce100f64142542c22f096a1df436948a7a5923772433c8251b0504be3188b0881ff171c2b380ff0b32129c00c847b150a044c0d885bc81ff171c2b380ff0c564edc60680a524ea038207fc0ff1202279c482897d11fa316c2e38815070e0f5478f812f147e29fc55b8b2716b62b4c5808b15038e419c88b866d0cd2103c206853f0c3e224c9598886825f478c2e3881507aa0e1c1258f252db604bc9598d7b105220ac50b8a8f157e1d6c30f886729c504be097882a81ff171c40a838707aa3c7c05c8f1b1e4a03fc7598b02825f159c304860f284e2c6c91f88250c0903fe2e38815070e0f5465280b91e3e3c6c792885d0f62092c2cf936f067e0d1418b97390636081452b8abf038e419c6e58415082623cc453889301fe46ac8ee812e9e4b2bbc55e8aed038e10442274f1f8172248c48f890118b63c6c78f8aef1af62bb278fc0b91246240478d892712fa247c62d892119663c7c18b97391072295c50b8a8f157e2c0c41592b3082a104c0e38feb0c3a46ac5de4f1f8172456a78dcb011d662c5261dc5670b8216f40d88c3a9e1f3b148284efb8c12509a76ec5c70ace4a2c6064ec580f606c472ccce1276d30ee61d81129c73159c2cc80e1014a00645c1cc0d2cde1702523c0f3143905461aa833516b633c40a88b6f0de6572a0a8c31716b6240472c815107120cf41018aeb13371c1c40a415186aa30942e68b5b1d122c9c0a88b6d003e21645b1899b1bea450425b8b4482a330942e68b5b1f561d440a88a47091a38dc5b14a478b2a509c2b48b51217206e6307971d204905465ad8751062e30942e689011f5618240a88b630ce638dc24681b9205a166219dca471c7240720dcc5511cfd05ee2e6856d170505463048b5b0ea21bbc7448fab07162d8c3398a750eaa38dc4d4941d03fa0cec2488ab714fe28fc41789e913d6152c7a987bf0f921df4179903111e6218c4498151037205ea72ccb5b12020f641eb83c71cb13aa62e6814d029216740c39314984b2d6c6128ea916dd264e3a989929d5333c46dd4c2592ae2cdc44c8c250aaa003c5a84e59962a2c9c72c8aea84633a244718e8d046139ce8308b509cdf0424ab64e4d98060c2489d4e11926a35348304e0184061bc43a892b89be715ec2e692cd1a71363625884b5173d048618b8983131a2ea4474890723a2096c09083409b032114a654d518362196232ecd452049196632c800b0cb92ee65b58b6117722d9a048c00b012134f669390450b05349e2aa85531671348eac78b44907f0e9c18d883e938715ac2b689c29a3f4e3c0268cf381be0f442e6818502990b4e295807d05a64752667cb4521724c2a665c55516a1326e00783cf16022cdc1e28b1507b22b4c06383d5164e2d44308927698f31fa418f831d0b52193454c42318dc608c2639cb37168a34e4a138603102930ce2cf8b512172183c72a4c2f96025d1c5698e8d27bd2ff617893a308992e8e208882b23c227b44808e8d10f60cf4700932c96eb)) (q (ReplayFast.packedGroup 6 0x25dc6ac8cb304ba1edc8124041802a08ec0098011237e272c01681cb003a152c1339413001e2a84020949b0b964ff41cb860b0d92048c01d88070c56230a0f6c54b0c163edc3ac875728e201142aa8e9312f225dc4ab8f991d12252c9e0858121d6490493f85e102e602f42478a42808328d4512403b8082099ca09823b0b964ff40098015002246fc4e5802d003a072c0078aa10aaa182c01d9139072e1b240918fbb18a607b434294692d42526c51a94d0807708ec0098015002246fc4e5800f1542182c2aa804104ce504c2e593fd005a007401d972303ee3eec0f695a522de0c5cb4e40418476004c0088015005a00742a585cb27fa46fc4e5880d1016010409181c7001e0de4550896d0c1638bc337916f12f2255cb7443798082048c1c3823b0b964ff40098015002246fc4e5802d003a072c0078c7f0d91010611d880d04ce172c0088013002a46fc016804107aa0f2c6729753001e1fb4342886d2d06196a133c013002a004444e823b0b964ff40098015002246fc4e58e5b00e2307c8b780c7005a00741e083c5024644e40e382f11a8e22d44918e0e847708ec133837912b5099e00980150022010472d85c304ce048c84b856f154246fc4e5860b0c5600ec22f8669036e071c0a593fc88bf07844bb43798026005400880411cb6170c11d802d003a425c2b78aa1237e272c305862b0fde28041bc884103963a4c6298977196613e4a4c902486f3004c00a80110082396c2e182670246425c2b78aa1237e272c305862b0aa20de474183cf27fa25548b74379870e0d5400980150022396c13391bf007644e41bc83db295237c40a2437984ce048c0098011002a00b400e82f10082396c2e190970ade2a848df89cb0c1618ac74d93fd038e21e2133c0150022004c84b856f154246fc4e5823b10aa45046878c3727fa45bca0996e912ba241c1bc423b802a004400990970ade010472d865b0b8500b600a80130022129452a81ed190a4ff4016938f12d900b62528011002600548df946314aa07b40e584b70e0200b4a09845f0246099ca4d8411045e08ec80c899912264fecaef423b845e1bac1c884b7002a004c0088951123a00c433887e50fce19fc33d867d265a08ec48789110ec223945f088fb0d6e1b4c2d4939503ee45b4b944c858026005400884a5237e3214a314d619ac21f9454e4a558022004c00a84a5237e518c52a93fd190b099ca4d845f024600b4635941296eb0c5c5ba4c6b8c6e404a52ac69104ce526c252845f024600b4a098015002600442e68c8528c631ec72580110026005425285cd190a099ca4d845f024600b4a09803b227229549cd916e84cf002c55080110026005425291bf28c6156c22f8123005a504c13381ed0e0238542e68a7127fa25ae3168e5484cf002c55081cb0022004c00a84a5237e518c25b855b005a214ca0986910ce6099c4b68f3b200a4ff48b78fe7062e03f2133c1cb0022004c00a84a5237e518c25b800b1542156c016845f0246504c01d824b1ac240649fe899114aa2534133916e894b004c00a8011139612944b8849d08be048c016941318d6214ca4d966912d63a062aa8e8117ad31ae00980150022272c2528971093a00b4a098c6b001e2a842aa81cb0ce63f2ca4d900522de0c5c308962c9f9731ac7e58fd322dd3f2e0078aa1002a004c00884a512e2272c0e58673005a504c2aa845f0246254448e80312cfd31ae00a8013002231ac4b5c00f12d531ae00980150022272c2aa84a512e244e437b845f024600b4a098391093a18442c0895912ba2f44483915522de080ca0f44a58026005400889cb08be00b4a09803b0e02072c0078aa10aaa31ac8b7969b0c22129489f823b1f9619ec89c86eb002a004c0088951123a00c48a887711d2a26446338cb3278a25342c094a7104e0c74247886905493f2e016801500260044429949b0c623f2a252c015094931ae00980150022003c55089cb0c22004c00a80111396003c5508555005a504c0e5870108be048c8e086710cf6300411d81f7227e1ebc2468c6aa38300b4a098db9862e5cda22fc02d2826004c00a8011007601c442c8c8708be002c55081cb1b72309c8b783172382518c65289cb0aaa1844b2481ed2ea6450433891f527f947066dc8c2722de00b4a0981cb00e2005400980110076321c89c885919d24ff41eb88109b7301c400a8013002200ec6439139005a504c22f81cb045e002c55086d70e0225c46dc9463096e39b669d899711f641826dcc45f0396005400980110e0225c4339800b154246fc4e585550c221274b1682671b71117e03880150026004401d8c8708be577a643c707190d117e19a949b0026005422f800f154239b4a318641238207b438092f70d0a5d4a8e0d4630026005400889cb0c1639840e54e6d80260054008949b08be272c0078aa10aaa44e419a803b1cb639b44b8802927fa0f5c2e5956c9cdb004c00a801100824772674c22f07160c5c079965f1cda474222fc85902e24ff40088013002a46fca319139005a504c31b845f039500b672d8d49238647049fe8123038e00440098015005a46fca318e5b00e2307c8b7839f19d2526a8dfc5c7190933a61aa8f75070a102c6748d30805b004c00a80111396470c8df83c51cb601c460f916f23824ff40638123073e4754a31800f0026005400889cb1542) (q (ReplayFast.packedGroup 6 0xb4caf1530d8af2135297dc6fd27794bde5998b2f1662215459b8fdf0c6226d462d96bea5d721344258c3925cf14dc32c50f58816386a800d16d038e176c3364dafa4e2390a4e1c6850ec243d23ebd2eb22d916ee800897886670ccc039427b8362004207cc0f90fd509e638392ef0f620474125857b156e29fc51f943d078a21640258815164e34e40e3827916b62d8c25b86dd04f615dc491897913ce419c22a93012dbe4b9c15f889311e6372a2bbc6dd27e909e6a1e8859164e071c2bd8707078a205469c85c7023a012c2dd92ef0aee09f413c8b6305c61f5c183823d08aa3f2435b89230b1a128c3f6868511c644ec039906116a20584a874577838e086410885771056279c4f5890112fa19a485c806325f515de4e18609214a4bec686892120ce102c412832b26f658647ac94f52b9d09eea1e861f0c3a42943048859164e071c2bd8707078a205469c85c725de1ec46d792f725f6240c47e8d0d17c23534490845505c609ec1128b631c0a12dc3f2867b0b4a1b4c5b4862b0ee215da97dc1f70ad20d1441280b9171a1ab42cd52f7a87a216459383c50e0e09f413c82e30fae089422a86b7124619c47448e049b5f071c1e28ab714fe28fc5ad8daf04fa09e45b182e3044a12dc22a93231a7536be0e3824b066a07dc94b892320ce102c0b38223052e36ba977c3a7071a0e7c5b78b15164e4b5e42c943ca5a72d44852902525a33af49984ce596b6339419a9113a57e15a44e192cd070e4da488952cd85261a1435a928b2dce21d2889c7410ec24b1c5b6882913da21ec889840b208305fcb544ce590460cd41c38b5b0d0a15ec9c783c507aa2b4c58a8b27208240e47ac833300e6128c67286b51a724b1c619862509ee4b5a820cb150d0a1fdc2b389c3168a0a4c10880f30d6e07d43a082252082474295fc8230d0a40e47ac911506664ad62518072986730cc5a840cf826604d404a80cea5571e6c3ce80108a2b1b643be85150f7d4a8e5d08b46944b01ec5125293a0d22c6c5468b08892b219424a8bbaa51b0f640258276a5171fbc3f987370a621cf293cc7f30ae215bc7fe52718ae615c40395261877a34d2928c82308664ea2925c0db031a165a921c5cd07a203740a4524180c6509a639c60918e6429291fd3c716a148e69de8b26a46b0bc437e8b870e820232667cccf2457182c5a85221a1fa418290fd10116ad12f619984bc9f1b2bd48b7855512f225dc4ab8cb30b023224af7848d0e823e3290dc45f1d254866a4a8f48a42b20c4318910322922d32904cb4d22922d1a48ecb5f123a2d4a7a4ce3f16ad38ee58c8b2326162c7a28dc4ff08de221c4a084ed0a86146c7a48e3aa40b2c645778b0317962b028fac8fb143934be6978db2a3bf2bd458d8955158d477621d8439002147565958b291ef64cc47888da4a38726ec33351c1963e2c0c59091bf8cf60c5c8fa517d96222d7c5b28317270d45be57e8abd15de45b62a58520a2d718c476c51698c4a003a06bc0d700e52f4e18b8bd29f0b3e14a4480729a7b238c4ab8f7b1a7a58ea8a8cb37165626cc128446986460eeca1b8079035e090ca63430f89461ae20e7c5cb101a171c02c88071b324aac10e81cf0842531c1878468a273217468c4f3d848e027a677c5552782160431080c5017a45f22bbc8250d0a0bdc3b08cef2e861cd439b801122765ccc2bb948903163cf2890d27920493fde7fb8e710e710ab615680791afd2e262538b8900e53b7e76f86b6856b0ad43b7510396b618c45a345759366199a03bc57700eb15d4039c07300ee01d400850fb8b3a166c2b385d4a1333c9c39a415d90420574302508587ae172c40b49318e0e1734a1e804b126209ea500c6891ad2280282fc00b167140a642a8c40a02729445628add1f7b3ef44154081969a2d04567862d038e02027e5c3b92221038600c80e09eeb03a4b854f71905632d46dd444b88961ff272fd1a1185600ba72dcb2700162c6a725c6570caa0042672c7f709460382642c035006e474452b4c7f906a0b2c41c4c538e0a5a825cdc54b0c1e3eda550c5550c823dc2538cae5078a2c3a52ac81b1095290e21f8010946b5c0c5994a2580fa11024e5c5710b7d271e72f86b492db152c881495b9e062cf24a8c60b123b3a4c65f8e3e8a5b1d44812408d811a45a48a64521838e19ba188d02916590ac63a688268247356c3c785210da500c63f38319063621a454a88970f221b3200ac7731c81004e1588310802300b48b5852d13a232cc018949b001600540098011213100c69b48123002a004c0088e5b00e225b44ad8cf1005a45ac9b48123002600540088951123a00c4aef8971874247824b6c40b0822271c7ba838492b700b4296916a913b339c43cc8cb0cd121b63078ed0894b182c2aa8c6c889308bc41b8de306f327d43f3844884cf20dc9a389fa8477206c424421f97361b4a0f6c02f0c8243ea0e5c1e112c101061019120805b00eca31801300220054016801d03961b8c020949b0c6e1dec82f90851a6501060098011002a00b400e81cb0a9600eca31800b154218b483088e312f229c4333403b8076004c0088015005a46fc4e581cb001e2a842aa860b008225b43828971043e3622020c1cb04ce504c117823b0b964ff41cb80450026005400891bf1396003c550860b00761b5c016801d123a010474981ed12f2) (ReplayFast.packedGroup 6 0x19a40df81569987411468e45b1a08a2af457a8b010c623afc661411f8ade159c822801324e215443f9811f0e0216c457a8af116022be4318946920365cb457d4877862e31b22d8c56f0ace004c08f929510b215c43f987011efa07dc4088387094a23b482292710aa221dca3485b1158e2b2c318901b2e5a2b3243bcb2f27d214e456d86eb270a2cc43b092cc8b6351a46368317161a04bc80d972d161d129659b8b5115a6129458a411f823e16c46a4856711da15bc822938110ee2bc457b8bc99a3a38fa43bc8ed0ace15445e4856f11da159c9c09045002649c42a896472e6a18c443b89f512ae35647808d55158614e4596838d1ebd047e47688590ade159c822801324e2154461b880f10261b5c38083872e6a4e045e4811f0c6221dc4fa89571ab2355456185391ebe2cb26aacdb30b024d0c564487797925cd4b9688771069047e9c09045157a2bc45768ad515ee18c471f822f18ce117c08f4bc9a7d62cba43bd73529561e14a43938715ca55e45664423851a108c9504805aafa2b4a309d18b0c262f2445947d78eb24bc222bc457158221dc55e445788ae0e8c1cf8ad888af2bbc1d48ad4885f201458840138aa21fbc938856f0ace10bc00987d708ae1eacac04bc3901e355440947ab8caa3d3a22bc42f002610dc2b3856f289a102c2a887ab08ad1f5e22b8853289a102c21b87ab92ae411478090ff06ea2bbc57e87d715790dd6746890112ae411415683171b9e32145e687af067e20ac04a88cf13da218443d93b0855b2c5c6d98ac0802710bc2b3856f0fde15441ba80130caa2134a258853208a115c4ab82ad1e01115e8228d76855b51344ab94130cf609be3af95b680270dd421785670ade15cc2b892710fee1fbc2a887f3098609bc426885110a6004c2e1811303ce5aa461c401390a6012c405880708ae1eac5e182ad2a1607ac13e80131e8d2f0e822824717862c5c5608aef15b22c0cac183a3062e30040fb8c6c97875134822906f1afe2f0c0fb809e9aff2bf456a86c915792f0e41589e712ae24043d78f0088af201c405877110a6012c03c87a5213e35fc0fb93d1100e513482295b718e228f406391c1073e115c5e18fac98e32ccc58b8adb158656c4364426f86ea10bc93887f70fde1fcc2d7865700225c34638884b101e204c84f826f07b531c62b3842f0ade513432b862b0aa22104822828f2b6e31c45998b31165628d437190638e8a2e6a638ca3d12aa470251ecacf28e22b32147d2710fde0a3c93c43758ae615c41ba86570caa4ffcb1e4375885e159c2b787f70fde21344288853208a0dd41c2837d147a03a41e28c7114831e8c3d2801086eb1fbc42688530ace10bc2b7904510a249c43fb823d14821e8c29a837506fe03a4638d3d1289a418c6388b16a0c720ec638c82b13ce22d4b7190632bf64bca1bac80b06ea170a520c5710fee130c66f811129c2170a217d45310aa159c2b792710fee1fbc2a887f326b618ac2d786570caa203c7d480110dae0e1c1ea8d87085e5c3c425877105b2427c0fb8a4118e22cc45668afb161e129618b84a494832b1c5a48b2b15ea2c245208ade98e331c457c95b515f931c66388b05062e4202638c60b18e24d74780867b062e5152638cc7112a5504ea098b30a8ab2534466899112a63a54b408abb2dd22b7aa29c8550fde30dc2d7953aa45748ac59b544f969a18c4255508196662b6c5988b2f18862c12046c54b05e24bec4dc8d591f32023266dc5bd0b8206c4840865b0a5e1cd25e1c1c70a9645b466d897912f622d45e184cd0269513658f8acb16922d7c59793df26ba182c65f54458e0a56941e79152a8671a24a8251bf962a2cdc5a88ad319962da4580860b237d50b605c908a997f32fc8b650ffa1fe5a44577541f8e0a571402595a4a83718c480d5413959a2d2cb748afaa6bb2b2c5a494ef15f1139e273935ca5bb12dc96e8da4a7fb206457953eba7d62d4a839c37f06fa41cc00b8242a19b0044082842b21994fd60d8942ca7d72be4571802915954fa63188b2aa7bf2d242aa8b2ea7bb2d1c2aa8b2ca7b32b7c2aa8adaa79f2b0c2aa8ac6a78b03c454a4c3b8b8230ec0d890510b314f0e3f487e50ab62b7c5638b0910322d229decb070ab62c229dccb450ab62d429d6cadd1b4a2b8a9d4c49d1d014e264878be111ca242c6818673045e4064101951f099a47129c3caed15ae2c140148abea7034dec5844e818c163a029bdcb4715be2bd4563957916554dd657a855515e14d96572955915b902de05b807282172d246c48b2a807b042c01e5363ac5e2cda665cccb166d4a0659e8641169139969408b4694932bb45858a4915ad0b4e169852a823f2b541cb860b0cd206f4333853f0aaa284c5298a8b121627cc63f8b9d1aee255c2c18581017a047c247836f063a2192661ce4f15dd251e17887b10dfa330a232c81f10aa3992140c51d050223c44a3806b0c8a11929a7c2f128ca4f1a6b8c56f1ae147de03c91f6a68f2b943a48ae0a68b4da485e4f5f95b65b947af5343893a2b0a99fd4c72786307a3ebc1c707261f5a941c0d325054cf61178de29b2b36446ca8f8f9f1e0042862caf3218a18dc99bc00b16014cd63429152a64718b4985531980361a24b4a4805900a2c224e3c1011ad2271c039531583661962717c7051c5d0c3618687dca6270c9c194807285a7)))) (q (q (ReplayFast.packedGroup 6 0x3b5446247958016003c4f78ad30af62d8c58a8b272b4a2bac3ca8d610e0234e440a4789801e27bc025800b15a615ec5b18b15164e57545b687890e02569440a8aeb1ac234e23c4c00b001e27bc5698b15164e071c2bd8b6316d252ac09f8aeb1ac2209469c8b451daa592c6ee89771bb504fe00594ab2a6e003c3b884050fc21e242e385cd297e1b747338b6915a62c9c4cd813f162a3b544c88a811c0904fe0058b690bb2434ca559537027d266e0078771080a1f8400587890b8e52fca5586dd1cce2c9c2e68ad3147e176486984b7295e380413c92ef13ce2c5473789011d1a238c207929914111e26005800f0ee210143f0824b295657542ec899b070e0f641e783c5295e29c48698b6914fe42347008ad3162a2c9c3c4878713da071c18b887b18da419c22a8205081e3fe417a4a71a95e0e1c3c28a73155628cc5388acd1fb65af4590919d18d6113c05c8b3f1242389c7e1499b9336101209fcda9072603cc5b487870f1228fc4f38e8d11c631e44678bcf06de4a6c2af813e8fc31c1c1ea801f10b20c2c498807d0fc1399e00594ab080a1c1ca9b800f0f0a1e3c3c88fc51de62b32540c225267e399c4128a809f8b12dc31b824b1f8a3fac9598fd513ea3eac471941d0b5603c47774fd594662aac53986371a623f5492788931fd2105458792d716413f567d588e3283a16ac0ce8eee9f8b18dc4f389e111c63a2462d85ab21521b4469880e9161e29c41128fc49f77171c2858f5f1c713df65ae8721167d3d7e2e38f1e9bcb406c7af8a208ed3478c6f2440580161da400784051efa171c7ce84a91c72509c79d806307fa21727cec5c7194a20541ea885c9efb41b47be440580161da4836800f080a3df6691882913ce27847448c5b1efa2da45b6896716c53df631b96be9ebf18ac25693b6880b0f3c00585c718ca359c254840524813a46748852a9ebb43fc55f8aed073e2c0a7a3caef08222c0277acabd18d62bca737cc2f164d39268588b069c0342344144459904a11626f2c8252a1d36268f188a69a5715bc2e581071fa931b641497091de92e165938e1d15d5264e1e78b8492a310ec008491d8cda3c44724457593723d4c74690370ae91d1e97d8ae48aeb25644bd85830cde02e49c94423832200242e585670ade15cc93883d7254a0d643a3891d009a55b408390450fee1fbc5a48b2f16be2d8c38586311d26108c4bb8247002232cc2ba8dde923b15bc2b390450ae249c46978c3116922d8c318891c8e8f15bc00492a50ace41140c885cb0ae249c42a887471a5e4be461889511f3a0c5c499495196da3eec5ad4933a08a4854b24921e8e8f0024952819107ae0d6436b856f0ace41142e5857324e21fdc3f7804d0e1655b40838423048e00442ba95c70e8e4bdc5954747a89e44043189471169515d614985138fee1fcc0fa86b1251513f63808e148323002493887f7078e064463a804c88931dec6f242e795de2b54580918d082211220f4c31706aa39ec2088de30a7208bc4ff861115bd06462e585670ae60f1c737410b862e02761ce8ba280530e745d08e0113cd0026009856700122cdc2a892710ae215bc08f895116a22b4cb748c6712ee2db42a5922b0cce19bc317863300522d8c0e18b372dd2256449d8f5316da152c55b8a7f147e1b8c0a087bf054202745758d2f0ea22d6a04ec2e709fa4532014c01300122b4c2b7856724562cdc2a892710ae2047c4a88b512dd2319c4bb8b6d0a9619bc0e186670c6618bc4ab89e7156e29fc51f8b630efe2e740f4948a801349c42b78567023e002401487712e62411459593e90aa215d44bb894b0bc2138c5ff4029a7d2411469585748013154493885710ade159c009811f12a2002456390450ade2d342a58a9f14ce289c2b3857124e215443f9859f1b66254c4ac8c6718323d4c4bb86670cde18f431d81c300522b7c69791031692042c36e877b1fb2264c89887c68053152c6d98c6712ee19bc0e186670c7618f44ac893b1ea6254c60c8a9f14ce289c37e83a30052011426f914d168e11b42468499013a24cc900877b00621efc5ed8c6c813b015c4388783054100262a892710ae215bc2b38013023e25446c486310c16075404e8a4b1506282c5678abb1d26152c4bc897712f6255c4a58f532dde16048ca85e1091e1264004886312921d1c443409d8c62182c06396e912a625746338c5b125622ec4bb85e10bc6083433386691d26144c0c88a7715ce0e8c022813118fe430404e4d898c62182c2b3857124e21fbc2a887f31a5e35544a98c5b1256178427186310c16247490f86310c1624746c488352d7e1d047ae495183aa2a2c5298a1315fa2af457a8af11602152c30586311d2625444bc897712f62bdc4ab894b1ea616042c185e1091e126406280bd0012218c4a488870e8e2b54697c70528651d1e37e874705421e0427645b18026159c2b785b10aa215bc2b38013023e41146978d49166d34be8228f4712aa18c458d8f9b158d25564aa8ac11a5e2c8a4aac9551e9f20acb8e8ace9e8f41149f48ebf0ae930fe82293ec823f004c2b392710ade154408f9045187e2c5c5618b3727d23b0a61fc5b1208a30fc6a4cad3275635146d94c3f8b6230fc3188b1b19874f245634c3f83aa16c482291df19860ab4b7491950b025bbc61f882b1496123c4f089eb10d224ac4be88bf0bc6) (ReplayFast.packedGroup 6 0x29dc5918b6d003a2ccc0078b4d0aaa2d7c308882b13ce3a349958b1113c2316c19a8ee110722d043158191223900765af8aaf14ee28dc0808b11042e2bf400e936916460e241948b4d00162db4b5886ff0c062d5c3398e991f56478237fc5cd02022c445af821715fa4da45918329169a002cb588b6d07122abc53b8a3710ba277440b822f07b22b9a194c329042e2bf40808b1126d22c8c1c4801d16be16748308b411dba0d64ae2813715ce3f0c1178609140235da2ceccaf12c10ca600e848d16be1b5c194870516ae183c607882b16ca279c37f90c086530ca45b686d70bb24da4591801d042e2bf40808b110b9a2d7c573870b09461abc352859d16ca206c501891111f641845a0856723ca425c1a889c503e226bc7fb4a0396be08bc2ec8389062e2abc53b8a3727f64744207840d01d23b745a084b70ab618b496e821f25c61dc444b8511140528065af8e8d11c6474483080e91dba2d022cecae716462c445af822f07120c5c307859d10562d044f38edd1d1a1eb607491d08b3b12dc2ad867b24b65c82194d369042e04042e68b23162210444188afd07120c5c5af83291682156c32091a11d1e27cc5738705218e2d5a194cb1108222bf41c48317155e29dc51b8567192232cc6ee417b81b618942cb401d865201345af96c102f6085c57e81011622173450487ad01724b6c2cc859d21022d043f985510ad618241eb84b7003a2c8c50089e111fa20b45ed87ae94032c8c5888b5f15ce08bc18b8c191752233436993fb0cf61dc4205961b16c91eb6194821715fa0404588804d02f61734500859d210218241eb87ac9403280410b8afd02022c441948ae707162d7c11796c1062e173471580ab10262c8c09b833f120623f45f08ba927f6207c205884b0ee21b4c2569539193e2d02715ca0114ee0404588821715fa28dc5578b6d233a05c45914a018652282410b804d16be5b040bd81010b9a38ac4048ea9210202e406d8b6d21be159ca138a011336513a500ca0110464b1c81c8627284a01ca86fcb5f16222b9c1178afd168243dc25b84ab1e42208c96386bb03ee28a460e87370fca1dc410f5081a5b64e32754ce2b1012085c57e8329009a040458880ab21023aa459180b924ed38ae10b8afd02022c445af8e2b001602ac8408b4d164649dc41580b913ce4b6c860c8e31d8f41845a04e2b86522b9c10b8afd02022c442e68aaf14ee28dc5b68e2b0c12042c59183d7102938ae10b8afd02022c442e68aaf14ee28dc2ce80b9102a46741eb8b229413085c57e810116222d7c573822f2d822d5c9b48b2327123bdc9fd908123590ca62e683290b2a166405c860914112e260058b4c9413085c57e810116224da43d6d27716450ca61ec81011622085c57e8b5f0b9a2abc53b8a370aa241ac5ab867306524da48408b232cfe2db2194c21715fa2d5c5af8673020228246bb42178202173406e83210652085c2cc87f70ad6264c00e421782020c8419483d10b9a2d7c24682170fee1fc4193944700e6437c5b2967520d62d5a10bc0dd0b9a4abc4c9821700e611fc925913a8653173400b8019065215b4941821b17110c8606e83d10b9a01346798ec72486068c82d811b06520c841a941018202438c1e385cd0f5a2d042b38109223a2e446a08533098638ac7d48d8125d2013475c4e2ba1c621743d690c116811eb69b494db24022d7a080c5cd078e20545af91f1168238ac3018b4d0202420474341018b9a0f1c40a8e2b23e22d043018b4d0ab61abc38286d716da190419581010f5a550290ac0dd2bcd38ae8f88b4116be38ac900c00b21022d34743c95f20c138ae5ab91f1168212345af8b6d1c5641b4b128e869c5738ac7c38e82a3e3042476e4e8390462e3237fc56726d22c8c2e686ff29fe509c2cc8afd0c1202e493b8b11078e438c88e8b91102a217442286550e16533426146ff96ae3b74084810716221bfc41191de8dff1dc474187a30f4a1bfa741cb230b9a2d7c5b6885d0eda3a0c57351e582063b740bd516b8c1e45aa8efca6d094d4706066834280830c5c339838b0dbe0102091c6df045e2384485899113e6095c9b995af0246508a8d3c555119e524a8c5c22f07161b7c934513187ae3ea287fce6f12c143061eb93d4a16323dc6e550818016183c5a64ef787223bda82cd6ad105527764ee93fa9ff3455457e4e2787220c5c71347ad90460cac1e390750f593fa62f185e102e611bc5d74e8f96da2d7c58896b115223a3c5e64fd982120f1c195804d06b5040600b8101286d1eb61958f2100e61fe4149928b0e6e1eb42fc91e486b70dfc0a5814906b6036c0e84fd58c3234749f248798c6e254c633895718b633644bb8fed1fd231fc43c4fc58b9a204a77bc3171ded39be59981e11699389e101905923c13776415919d1bb718248d34c7983ee3b9a636c81f2a0d2f3e40d8d948cbb2ccc305865d1e912a065408b33001e2d342aa860b0b9648c45ab83351e92254c5af8673119a0c5418b8b11253e06445c8911d086a47c2540cb33159e29c40078b4c94e35254b744a098ebe2c424cdc8150016204c380885d001e15a430185952c2e003a462c4050e151e5606e93168f13002c5b48b630cf6003c2bd89ef00961e545ad86dd118a101478f8d390f1253f469948c580162d8c00789ef00961e545ad86dd16d219ec58a8aeb0f12)) (q (ReplayFast.packedGroup 6 0x2054407885507b6007403a80af208a1d0434287f706620ccc88a847b091a0b841898a89128e1d948614a898eca2cba4a3d04523aa1d966cf950c862742cc2de4245823601d40579045103645543b0868527a2251c2e580130ff22e24a268a81048a201c170833306263024a1a43138d0a206c00987f905c2392c5c48075208a1d04198833317b2445423d8771091a1714074882f13ce255c45a8e890b024bcc91287e51d290b8640d80750d0a01f43d28a892ea6445423e93a0848b1d848aa89470b962e2408d876506261a1440d80130ff236441988245193e10e43d2829105c1327e7258f0d00592e2640d88551b0e10c46c886570059251e057881b22aa01d43b087410d0a4da498689468863206c42a8d87109221343d184310059046e8aa8685023607960c88e828237046c057881b22aa01d43b087410d0a07949b489478ba200749e88ce30ba200749e89045170e411464f88311f7e18b481289e713d227b44ab88e31ea621ec9d6963b128e0bc41ce950d1d5612344039114823701d405787610e822a7408d8b89078e2f6e9e8801d17b6338e59c8add163240941788c0e97b74f4400e9045170e01348228bdb193f2b7c1788c71905e303e7ff8e0a97b718b481289e711c634f450e80b901d205225c3cb1b170e2c5a5c4c0af02361d8454e8075208a45543a0872f07e30204a2683f116362b047088ad887e3115c6bf882f13ce27ac4f6895712fa21ecba78db526622b1a0f2c57905fd046e963836324e210dc82040af815e206c9638b8917b615b42b5858b00e60fc408d88071b7d046e03980750d0a1ae40f2811a97b70d8c0574b89815e206c963868517121fe48f68d41065e4ad25c4c0af258e1a143fb856d0ad601cc1f88437215d2a7642a8c368e4b279c6ac8e5687e31e943d19577005a056e0ad96a881030204591411b90361cfc27c852f199902be40d8075258e1a1408d83510ace171c6a08edd094602bc7c189c503e239c44d7873e82371d84963807522aa0fc442a87250b9a036c0268a9d028a05344049523257e15b42b58073023606bcb544a9d830a4b1a392c7410e4a1cbe5a0901316311c9639787251c924f0c3168adf16922a74563472fa78629f45db89608e4b2c7c5778ac115b233a45814723928e2b521f8c81b258e28041f8884d10961e8c392872325ce131c0d6872f06660fe20a2c0db0b9a05121f8c42707e129f66d2965687e3206c8aa87610d0a5bb43d188490a5e14cc5ff873f0e5e01cc1f88a7c970f18b471d4b7fa0de2b0456c839716052a066388b2e94071b945c34a018b8e159c65286af1a81272e3188ac6926742e4a9f473b8e762cba488c77b250117e630c8db282c30584039407580ea24440074075801617e431592c70e8224444998b6f166a4dfc4f08c5b139618ac0b188212e5a01d40c6918e9397002c5b7883926d23f92499c76122aa17e4315800b122224cc3a0882913ce27844f58cf118b625f45008afd160218643fe89cb106928063b085f90c56002c3a08a0116da2dfc5b14a019052278462d883520ba0e849b4916493971ee433349338e822bc49b48b1707424172488d2c702c620843b2856900c6181427b872b86663d6203ac16310420cac9288011086a06341fc872b02ba51d403a45f9a2aa4b1c0b1882100161d943a08ebb001e2444b54840b26d2063430085ff0ade13d42fc893316de56ac40091571b4524ceac595331c922dcc82e4911801a3e12199c3310665205e3f485828dff167c3168b8921ed085e3fa838103de50da080c77108c9007600e81010b96085a080c01d001e2d345af881712c23b1c080834915fa0d64ae283c707ae2c4418b86fe902f00740078e6e82030074080821796822d7c0078b4d21fe4182080c01d1666085c5888b5f001e2d34308855502021c145ab9649062e3fe2080c101042e2c449528b23003a2ccc5af800f169a2abc53b8a3715ce0a3c7fc46ff946e29dc5578b5f003a2ccc0078b4d16222c8c573828f15fa0f441c8822f009a1bfca4a93c08dff00740078b4d166602e40f08f7502910a3e1c886110aaa0c5c4158c3f1dce279c06480c112ae233c310867d272d085e0809131003a003c5a68b330c22040c8859218820704241e3804d2c860694ab64101803a003c5a68b3316be04041eb8103042e4f545a0410382021b5c00e800f169a2ccc5af821716820fec081421796da12dc0e58fce82072c4457e831707ae2db400e800f169a2ccc2aa8b5f150224cc573804d289e1a14117838b104612f4ab680e923a20784485410196da1b5c00e800f169a2ccc30886ff20fa0074599800f169a184436b82170dfe24445af8b6d06522d040808afd0c560a3c2df81031e42144e1928f56851f1fcc3fb857124e2144c26185c3020e0044147909f041e08543854513a4e2205c2894911adc22db2289c2930fee1fcc28981f5041e1c2a40bc07d00f615cc93887ef001e408a37fcb5f003a2ccc0078b4d16da085c1948b4102022bf40848c1b0dfe18ac88e89cb0b86338c3f99271095a1aa4261853503d654a439f8b648dff0074599800f169a2db4a52883886531904b8b91a0842f040457e91392d6104065918b6d003a003c5a68b330c2215545af8aaf14ee28dc41589e71d1a238c9958b11078e0404205832b06fe44440748b410c825702080ca37155e) (q (ReplayFast.packedGroup 6 0x1deca3b402d804e1c148aa80750ec21a14016811b2b8a171c71c910b09463b747ce881b06a24c844e2411b804e4e3c08d41b983722db45af8b4d168252ec81e9024837342e40dc81f48237046c01683628237455403a92c702de1d843a0811b1eba020426482e1144e2a7c57a8b4914ce2c247c58b1b158e0c5c2a581c704624c3c7d0892312f21874207845526024bb2264ca51158a2c642a5931085c3156c3168a7d11c625e4307933082371d8403a802707aa314c85c874103ea183c81289e713c227ac4718c5b12fa199c08d8b4527725c4208dc0750ec21d04342957b106a208cb96811b16be52ec5a0411b8f72046a0facb4d16a22d248508b38815f128c395402d804e1c148aa8075258e1d843a086850ace15b42b5938f00e6084435c858b221641ac1ea80af0aa200b457a8aed15e62bbc55e860f12d500b604087f70aa200b414987a31fea07d45ff840b044a138c170882913ce27ac746897d27f62c2455f860f22d90b8658d860f05c102be01387050d0a15b42b5807304221ae42c5906b07aa442c9c7856722aa01d43b087410d2202bc6728b00815f13245798b0716822c6420880ae89931324320929315e913268108a90804f4da43b092c7004e056c0e6824500ea1d04342885d140242e4411832b171a41d42b68073097b4084b9641cd848a01d48aa87610e82073457e8af515f2463456a8af10e4e27a47a98e411931073612287610e824f440e68b33165e2b6c3bd93e12b9907363b093d1009a09140ad8075004e4b1c3a081cc885f0074567441da6d22c6a0e6d045104e279c4f489571ea6073406393c1083a2d320e6d045104e27ac4be89e91ea60fc400e81cd083b480c5a443f1939644ca0e6c9e712ae41140b783c707e2438442e81cd029a02e49e043f1803a27ac4be89e118b6279c47185cb2af642e45bc88350596256c8dd8ce71c5a1f0c465424582b601d401391550ec21d045b68b0116a2091459b861107e2209c4f389572782031c56985cb12650fc65a8861116022d8c5b6882713ce27ac4ab897d199e3a4cb7481910c56447456942458ec201d4963874107e21abc1228d4103222d143a0876100ea4b4c5b642458af609145b643f18af61d845b680750e82444c40a8245a5a634e20f4d35d165d056e9b4806c8237046c304860f1692428459c84bd0ace171c3fc919b1f05046e2a588271f6e27ac419975080db01d401391550ec21d049e8806d02365ac40ad882913d23d4c5c2415b804e1d043b0807522aa4f44036811b2d625abc7c4877b02b62b64581822f28122c648a584b71df1046eb7b811b22ca2c7c5778ad916060c5c1c5933c82375bdc08d8a3714ee2abc5af801d15fa2b9c5888457045e277208dd6f702362b5c9818b0c8237528405782e715f102be4148a8d13c203a4ac58c5b0c5620dc606891080db4f44036811b015e09140f48b0915da2b5c5828e7b269d07a612294a103d246343bd831714de2a9c5178ae30e762e8a0f4c24529420ecc39d81e905cd09168b28b1b1eca0eca08dc24502365abc7c4877b02b62c5c56c8b031eca1c9c1178fb713ce13249a84245851e046c12296ae851f3d1c57642458ef63e240ad8b1714b6286c56c8b03083a3d9439386e5082e0c5c117838b1db239fc7db89e70cfe19f448689571d1a21942c3809523a1056e3bd841117e62b5a08dca7f147e2adc5b18b0116a22bac58a8b2719962cdc30886e5062e49dc20793e1081a39fc060877d228502be5a88aeb162a2c9c59b861129422ff2036ca3714ee2abc5b6801d15fa2b3c58891ad164658fc5994027848a046c03a80af208a206c8aa92c702de1d843a0868500da1b5c35880270b3e2e240ad8315051e4f649ef9375083a0e741f8842f279e2a0406389a487e3047400e904507e1107658d8555162d0a3e2cf86d7208a0a3c00e86d7083a146a0adc81b0ff215c40ad451b963e44144178fff1211107608e804d07e22c6c5778b1714b62a4c50d8ad9160640941c5822f0a96279c73f85752df6255c33f867d05da18848ca8bae87e320bc4f389e913d6255c7468f991ea625f486e8ce3294208342a58e0d1c16280c333866f0efa111c56a8adf15b618cc8ca90ce851f004c3fc8315289a411454083f1146e29dc5578afd15ce2c44591828f16990fc622b854b07e22c6c57790251a8a0ab21f8cd7f105e29644f48f532121009e0368245023602bc418915500ea4b1c0b787610e821c447df9369208a009c404841d17b60fc220ecbdb0e5d009e82285c30dae204c20e8387003a009c59c8b3d160e2bcc5948add14462a6c531828e804f41142e1804d004e2b7c57a8b2b16922c2411782f1062e34f2013d0450b8618b436280270eca2a9c57c8ae3165e1c8c28d91208ecb18b4822930b23a9146e0ff851a8d8b41144a38a888b872e1c58c42e1963218b4890415b90361fe425e927118be3cf2016c0170036317c016958102b501b6342881b05c21fe42a8876122aa046c1228815101e21541ed801d070e01d405790450e824f443b2801700364c346008c5f03ee01b42e18e71135e2ffa036caf516122c6c036882e8b871c8c58f8aef15b22c0c7259025062e2e6c2e189e11cfe1b1407491829a7b152c2ba8e0a8e4740944f389e912023d4c67187af0e45338e70e8ad68ecb5d4c23f911485c31d848aa811b048a) (ReplayFast.packedGroup 6 0x41b4770800f27ba496c3f5831516763aac5508f1f2e713aae77081df20da0424285804d2c8e50dc75c8149030637ac7d18eab1d353af66168ebd13e6264461681df16a62d548368ee1001e3bb4b8a8853211a440c80d4eed96a630b45aa96471542380c630908c9d7b26444858b532a6e047483683d707b20f1c52e83d1163a591c89a8ca90ee252ac9fd885321e91fae0ef8b532a6e2d5483684b70fd6264467b86d1211a1b5cb23885322f51faea9b87eb18463b841e383d11df11fae2bd800f03c23eca0efcb532a6e2d543a6874f154629ac2e585cd2aca36f4611800f1d8e154c25b8fb31d7a1fac6bc896112ca0264633894b17c24f942f089550e26077c36a4c61ac8e318483688531dc2003c9ee8b532a6e204c2e590d925ba36f2550cc2d1dc2003c9ee8b532a6e4d1c83690a7045e2a8484688531026172c86c8dbd2c8e4b72550cb53214e30b4770800f27ba3ecca9b9347184641b4aaa8eed10b2591c5508e951676264474d8ef9ae722532776d555185a3b84611800f1f66184483b89fe9dc341b45a995370b9a3f145d1885310b21b5c383908d295655fc3908fd916753b1e31b90d900164232747ce6f16aa1d747774e6f8e9e1d2474b4e538c9252b26decb3f0e922cea5e8ce8f17a11fae7bd962d0fd6127447d8ebc97a3394c737906d268e32a41d28c2d10b20e1c7e28c232282591c0078fb31ef618445e84c6f840612746374c2396621d245964bd1aa6e308c4a989591a9a2f446de8ebda1b24eba611d3c10b0246546118621019212742478b5514d62a8c59d90d90e9e222c434868316a608a496e442b885210ac0084e8fa81639be9a38e8f1cde2c72755cb532a6e41b4429908d29560694754c72116753a3e9a38749164239be1ce9155195133ce06e85cd19e64c5a729d3471c820ea4b5393471c820e8c1fd8ca999522bda720cacd0e922b2262ecc5d192506a672081a9002d3906b3581a902d928563be87b5142a3daa71dc09b246538ae6ad878f274938761c7831726e536fe3c78c4e9b6f1914a6a4db3833a20e26d1c0c7187d35fe297931488a7103c0dd845292d7156c4b54c35986a3a4a6b4c1af0229350e83c807299af1734a2046478c8e335a69ec6e51a5f2f343f38e948207172c08141858b0602e40c24d158c164c8a0c2c3d12a42061498b4ce3821e3b7266fd14d01d25acc49a4cd38b9a09a22d1d01b13ea238c74485ab0b4633da667d15321164c6c64cc68700e531d63078bfe98bf14b4619cebd22d9300676e859897ff18b47299060975f1b7c3398d03283a4fdc6818d0d04020dec94c8bae97fb123471c40a191c63a242d285ab1a7602849e24bf393ce4acc5edc63713ea493ca2c8892805718dc4f389f51fd600aca2c8c7f17792e961e28d669747173440a4b8793de003a5c2c54b1c1a1f248b982c11125068e42b842d191e334c0d1945c96f302e405b4a8da5ca50045de47838f06104c41b4a8987422a068248b8a94fb071c68a4a018c7a4d9c33449dd8c7a350a0acc0e9143900f601e8159016d27163a28775173526be5a98aa5165d26a607287f8934b19cc96e49939e56160a4adc555008a279c4f58957116a35644be93c10b02545405c80bd091e0d4c54a927292ab008c7f4494787122772284c7110a11184e06286129267002c4e24121872e0482118c3930461244618b8fa0921320c454848c58fce4b8a3e1c59f14f9145633985148f731b8c5d247a98dc63bb23b2c6732e311d5600594248e7731ac619472f873a2ff20d5c1ad03550c4e2b883128e4f23140484723803634ba364c67b21e51b161968c7482cb0594ba446b18db21d5232bc0772ba105ee2b4817a864f0c9c4c945c38db226a22c3cdb7066515ce19592508adb0c8c7e5432f8ad6466a072c56b065d036619680e480e70364039415f82be01ca0acc15900e505960b28072821f043c03940d181a201ca06ac0d500e5034e069807282d705ac03940a9815201ca05ac0b500e50cbe2b68072814f029c03940e5865e01ca058c0b100e5024e049807280330064072416d803205b208bc019022d005e00b816c8227005c0894115802e045221fc32308c610fc32b8655011e0dfc3d48d690b0d10fe1918573087e0dfc0888cdf199916c61d486c8887f10fc047457388c615cc08796ab0b0f207c7bf457595be184456d457386464392264c323086e3f2a231c7f721ca49c42b987f70fde002c088843709a207ac95043f1971e1ffc3748ae686eb0c5c117846283731d043b092c702de01d4013802d023606e4040904506ea2cbc5958b290c5a47521bac1b9010241147bd8375104e279c4f489eb12ae3d4c4be85c30b06008c264820d0c7218b431a8b4914ce0fc2264cb39167a2a6c53186330c5e0fc6371862125da382a1bad045104e06e404090452e39020600e808083730f5462981b88237455434281e502350b861f88ad2823701d401680270e0a57148aa87610e821a1408d881b171241143fd944d0b621fe418a82e115862c5c4d9931085c33d748228f8d00020b8458d8a59158d0b868228f5d198e15548128e7f13ce27ac4aa867f0cfa255c746837512fa18cc3179195055a32141068869081a225a08dd0450e0a571441389e713d227ac4ab8f5312fa454408d8b0116a25ba4569411b87e2046c9e080c7231a45aa08dcb4d1692))))) (q (q (q (ReplayFast.packedGroup 6 0x22c6168bf726d25a9c3fe89cf18b6535c5f593692d4e022c616811f211a273c62d947917ee54dc4eb8be11b7e27446598eab1fd63a3a08fc00b1f66022c6168bf70c1e3cda077c6d105921b2a045d3692d4e41b409f8dbd01163ecc0a490a7029639041c980ef1952047c18b81830aaa308c2e3860f17860704429908c8307429c65483172a6e233c4f38c5081df0524853808b1f6604fc6de93692d4e41b407785c7030641148028cad211a27cc5eb40efa0da3c7c07741c1a14e4da483b938281df04fc6de808b1f6605240a5860f214e4da4b538e41072641b407781c10336423483b81dfa02a20aa077c149214e2fac9a3822f26d25a9c0a58e410726022c7d9813f1b7a3aac83681df16aa1d740cd908d0eda41dc3c8878f1dde1914077951d1af5077eb238149027e36f49b4906d0e9255fc846819b90a651ec40f87ab193d060e0a58e41268e01140a490a726d25a9c1c98beb01163ecca9b89fd1d56308c2aa86110c26077c5aa8a6b15461d3c15288870306123c0cd8f731321066e0458fb3184618445f58149214e27f42aa814b1c823aac9a3804526d25a9c1c9861303be2a8ca9b8a6b16aa1d3c3f5896f2c8e406474a9513096a1c4c74785e10336179a0c1c1832c59077e3a4875d093a59245398aab110e060e2c0831d063e2564431893b1d3d052e0a490a701163ecc09f8dbd26d25a9c83681df0b96052c6548f1f1ae60c844298c23275242320a5cbeb03be1b7409f8dbd0b96052485393692d4e54dc836814b091a127434c8c230f5e159c7dd859912064d1c05c88e5183a13348c5414ba6d25a9c5f581df0dba04fc6de8149214e54dc83685230406142c9a34149827e36f40a5822d029206440c1911d25122e420c1ce410296022c7d993692d4e41b430781c7105627ac4be86690c5618c484691b91c29052e0458fb3027e36f49b496a720da171c2e58c231c8241140e38da31952117c334862b0c62423442991b92d25052609f8dbd26d241b41168191108e142c88e83c7021201340a58149034e060c0e84847845a32a40458fb3027e36f47208e3914e2308a116c08b1f6604fc6de93692d4e41b419183bb1a323c7c429934717a20134b23908d034a18c43078e41038e211a045c13f1b7a003c045942700c608b4200906d1f76171c9b48fd91c7120f62e383c7077638e228bc5c7102a35941e38e38845b003c09f8dbd0116509c03182970a2e4da4005908d17d627f47559077045a57749fc883713ce29cc55587912b65022e3a0813f1b7a003c005908d26d25a9c5f5851726a6171c4fe8eab095220541c3808b214e41dc11693f9106e248c5398aab0f2220f484d408b8ade2094045451793ea08b445a813f1b7a003c2e3800b26d25a9c5d2934717a2145c7328edc8a2f04fc6de800f13e632cc48a9426845b003c005813f1b7a41b407f93690016423483b90a71d123a345f5813f1b7a003c2e3856f2a6e4d1c5e8822f20323abc1b840ff8e0e3d7c28580fe827f4da4b538beb2a6e12dc11690a70a2e3ecc005908d13de27d47449019268e31ac09f8e4128b6077a4f7d3692d4e002c63d908c8a2f2fac25b851719dd08b65f584b7045a3ecc311c59d205d08b628b93692d4e08b465483bb06462fac25b953713fa002c00789ef211a39042d18a7315562d543ae86dd0e4248443c8813f17b64d1c7cc80a1008a37f228bc6370c5a410a116cbeb0a2e1b745aa822d078a12dc2cf86231d8e423419585a28a2f08b45f584b70b3e54dc28b87490c4642347be86371cce33bc7d9462397d612dc836800b10a6207c21b8fb3246e33ba28bc1df175e3902116cbeb268e2f44b238517006e08a41168e410c462ebe9b496a717d654dc0e38c751f66002c84694ab0e41188e02293692d4e2fac25b953713fa3aac83687410e921d741018aab252e2ebc47089371322097c26f8d3305c614ec3b887df10a600ac846422da68e2fac28b822d006e591c5e893692d4e167ca9b89fd20da077c3a482031556188c87188531e1a42349088bf31a172404471833d18df1fa46d24623ac8e4d1ca9b8c23001e3dec63786111f65145eb23833517d612dca9b86d11322340c77c8f0d0a2e390487181df18461274aab4517ac8e2f449a38beb096e54dc368899911d2265c67e899119664da4b538eab008a342ca8f862304ba145c5aa82e51fd639ba786d06d10a618dc8464ef9ac8e2f449a38beb096e54dc368899911d249ac19a8bf5132e23ec4c88d0d196627f475592dd241e1fa42af833d067e41549cb4eed8b8e3e8a770c74f20364fe49548a20972f156c5cb403bae1e1eaca0c803a9d9b05ac05b4ebd8c3e3b42755c75b0e9a2d52732c0e9021244947204e1f9916366a677c55b0c1e3b32630c00f104a15a470f4c3d8c9e192c0084beb97d62d4a550d2751c7129764608f508fd7255c467831d19dd077e3fd906d03be297485387eb003e0f64b8a8b1d1dc2214c611800f211a3ecca528bd694bb077c1e38ee11846003c7d9861114ba0f1c0ef906d10a65c546304a5da11a52ac69689ff0c5639942058c3c8fd74d1c5a990a7045e30b40ef8b53023a2a8c5158a6b16aa3af468687eb070e0f5c1ec83c714ba0f4458e93472c8e32a4b9c87af067e55fc92d81f9017242342a8800b1f664f7489682a50b2e05bc31347eb9d7a30b40ef8b5316aa) (ReplayFast.packedGroup 6 0xb8658f8a6f154e28bc58696af1c4d04a62b488211d0647b47c2816b0ae6181497a80112bae1cca02cc78d02522d34175887305c22d2c4bc805885d704a45a88b4d15be27a44f58f5312fa01645a5874505d50b860948b4d15be1bf42a585cb158e01147cc84e1091a35642e3920914ce2a7c5a883550f1a209c439874116961a1402c86bb12f625d40fb8f5318b626145a491d90ef64d4c88088370c7a355a094c78d0b9604a456989cb1e9d04a62e385cb0f1a07941708b6d15ce2ccc31880451aee255c6ac93c117d602e41dd95ad03ee4f1c4f089eb18b625f441c86690cce102c09484d31a0a531a170c5c70b961e340f2848d05c2226478c862b1aee2bac37e80450b8e2cdc2a589571ab23e64b7493c109be2c0405c84ad06460eeca41835303ee261459381cf080e559a170c54b1d7e09420f2cba7158626cc5998adb22a21bf42dd40598f1a172c1708b4d22da2c6c2e392090d0a07941e086850b8e172c02c4c07980e13b202cc05924e23a0a3c6c5c7001e4112172d247256d099e1ce82e508261e3413341fb882a07ea650c5c70ace3284608832f2c66165a650cedd172f159c2e38f0a96e7171c71c46a79d7e45b21efc6e310e63bfc75b437596062bbc18b8375164a1a2434387f30ce216542cc80d52c660f7c00686bd0e0a545c65043df86ea2c9434386890fe6166406a8d410d4e20541ed821908110dd658f86e70ff6393434486870fe62e5c97f8b030ff639345b98aef163e1a2434386ad0d4a545c074922d15820f7c025951b2e46273c1ba8ad89c9b1fcc64c8c170b2e0e1c7264b9796321a145908b1f0ce22c0c5778b73062e12dc40189d717c22884593800b172e2c6a60bce41043a305a720ce4106a50b063df87c9053e0b048184e5b8c5a18dc72d4e6780162c9a5c2c54b13d227ac7a9897d0f7e1f2414f82c120620bcc8f788f30c722e12732c4b7215139365928f95163d39063fa90d5262532663448c989b7f128c35d4ca995ae4bec5814c23903e0fe260ec82507f12f5e65990451055114e72680d48873212442584391c950a3e55e8aef15aa2be4576845315e230740078af507b652840e3860b0b622bf4380881110a62c041478ffb17ad3076229800f15ea2bc456a8aed15f22af45778af71ac21274579860b1d0216c458088df83362bf2229caed15aa2bbca5083db08a62be41178abd1ac22bcc2e38e391dba205440980e90e161f5442984a916020a3c57a951d17ad114e57c822f157a2a2c5098a530dd601146b08af30b8e38e46558edd0e0203a457e82f11cae237c4728ba9230624941b8836f08a6103418f831d1b190b9e57c8ad510622bf437282e697d72d3421796e915f915d62ba8bdba6c2411a2bac7b1166215d4572872f073a110c5a593c713da21ec7aa819513d23d4c0e2874795ca1b9417887471c161df43bf87570eb23bba2bac5750c222d344a88b4a97a31a1c08749fd964e2d6c4fe8b6c86bf0d7c28589f2975f2ebc5818ad7161a2c3cafe946f00292ebe5d796af08225af4b44971e975f5894a7883b313ea1d147468e8916422d7457283911a7927f60148aea93df0c5c208920d10510b9e5778af915da528417345dd912a17741ee49518e8a39aa494c77f2dad23ae05a8928908f2c649f08adc905b2bb455e93fd15a91f4e2ed882c893f2b1c0638b2a8293279c4fa904d111101fe11681832e9a569c47686d70b8e54dc03f87d3093e2b8c5728add02922baa3e9d53716a652ac7548b5a893f060c116974d11da569c2e3807f0dae022c24f8a73155628cc5ae8b69159a2cfc31b84b7260a1e264f0882880ff21641e091f7085a50443c487f106fa41cc121884f022a1f4c03f4789aa76404429b8d50893f08b4ba695372b4e171c36b83c10306127c5b18b45096e0fec58094b513063064368876d844a1c7621094b8893f1b5c24f8acb008a0fec1e08af9040652d41d18421131a52e44748d04893f54dc1e0814929d62bcca5a8983084230648b094b8845b022c5858b0f045a2c3436e8b0d10b219d424f8ad70e0e0f543f08ca52d421dc458387211629127e586849f12c21db438e8b148edb002c584906103362c1a24fcb0d1a063a84a80422d8306127c116972e8e3b27cc4c88de52da22c1a30bc79f0aef2544426450b9a0632cc34d8827091a3bea116c49f070e08b45818183157e295c50b8b0f16161ec4045824b079e2bb425ac675038e1d2c41489e713d227b47d589012572268443d869b250e07f48338dcb08aa23cc15f88eb10c611bc38e449f845a2c0c5858b0f0cea060c55f8a57142e2a3c04584b50e0e2c3440a85c7160e012c24f84b715da20a42bb89e6896b2c0c56b92590c2d127e5868b03161e071c63a8b0902921e22116cb0b0dba2c320e0c6f724b1060e09f8b0b161e19d40458b0d0dba052c58181c110a62c543c28721160e142c0c141c1827e2c2c58686dd02962c0c2e6808b2e2a060e1908ad724b22bb20a5c85902e105263c28720827f17341e390e32b4e205442995370dae1c1c0268cf3029204fc58f8b21164e1e143908fd9163105262e683c7102a1b5ca578af916021c847ec8af2827f17341e388150dae022c41489e71d1204fc5aa8b5316b6556c5108191093d04fe41489e71d1217341e388150dae49645718aeb1fb24d9208fc45505c61f7a045c11f211a)) (q (ReplayFast.packedGroup 6 0x1145df88b3026a031caa94bbf966e32cc007923e95432bac5698045156e28fc53f85c70ace2a845df85c1276e03a43158bff164e071c1d48beb116622dc45a8d031a1a24ec4bc8c0f222e19a45b18609214a187c37594271f86123405c8e9f18661c046b28b01068a4a1c9cb4c33891a04a48444c0f9a6e2db25ffc5670b8e0f04ad38cab12de0d8c3854bbf9542159c2e38aeb15a601142568bbf091a11ec5b18edd0dd603a426e893f11762fac59383c12b4e32ac4b7872b0e152fae0e383a902652efe2b385c70b3202e45508aeb15a6011428b8e39177e2d6c3858ba7164e071c1d4813511663b545b488232a0d2efe2e3883d0646145c2b38d410b7650ec89d4aa18ace171c5698aeb162a0e5c5508beb095a2d8c1178bbf0b32350471c8c99048a1c04ae9424595d62d8c375804516da25bc2a5824509be1aec49f81f71ab92efe55084a30b8e2efc25185670e5625ba5f5c5670b8e2b4c57593b70b8218ac0d890511f861664304848d17d62db437e854b186a45325f5c5670b8e17049db81b120a21664a608bbfac1e203c40a88592e5d2e9e2e38eed1c712a865508b858ace171c61d93b6954345542e38aa09327264c58a4aa581aa165a40cc8231d060cac83a80e5052628d2203cb15168a101c3f287e9103129760578e38880f2d1458a80f3096e08bc7f392df12d21f9c4898406946f0a4c5df4a358e6e442439e49cb8e8a26ce208948493270c5c466496f96d22db44b789e91ea63f7c5b149858ebe2c524b7d6b516d1256e81b8edc923b0f3c83540ed81e203b45cf47eba6d22c9a3cacac71c422c6a269c74509a51dde3a290248d4b0ea402286fd038e152c67e893d12fa04d48a6916d017237da32ec3c71745184e5a293b921722472203cb4527162c521a5c5670b8e3e1c2cc42eb92de58941758771080e11941a5440792de1dccb1282eb001626cc0c2877108ca207c3f591551c4a264c566840717460f6435244078ee258944b782eb08ca1fac00591551c4a15d43ca8773103e26cc4c98acd0cba5a142e592310c250d2e3f5896f2c4a0bac00589b316ba2d243a2834b1596101c0e38b3d0c5a53721a5c96f2c4a0bac00589b310560d2c4f583d912fa58944b782eb030a002c5a48b5d13664cc41ac904e869725bc5ae87450fd65894175800b136620ac4f48f530695101e3f5962512de0bac005877313662b2c2038fbd15c5101e4b7877315961ddcb1282eb00162d243a2898512de5894175800b0096511420347778fd625bc3a287732c4a0bac00589b3030a1ddcae28acb12b60f3c6558c331911256e0c295c5159658944b782eb001626145a447778fe61fb43f5896f0ee629bc5538a2f2c4a0bac0058b490eee1de44d9818515c60bc44e5834906b20f1c7128387161a20ac014872f062e27844f68613081e3b9c495887b09aa1a1c44b81f903fe1154049912d038a256a4e5c96f0ee62b8c3f5962505d6002c4d98fbd159526ce847860f0ee62d224d7c82b208e423a4c2c60f103e25bc08e8993130a45bca368976930b25bc40f860f13261dcc43989eb13da25f443d8b1f073e26124c9cafb164220ac1cf89eb13da25f443d89858ee2071c227845508161eec428862b0cd525beb1281850ee210bc5b6800b169a183c4b790291646071c41589eb12fa3764666496fac4a2db48aa877115fa002c5a6860f085e2c441c684651646071c415881f1cf1256e44684e71182055c2f34899871a354a176c6fd05da1d6470547eb96462c843b98b1e8f2b28d459747478c163d2232ec773146a2d2c68a8b3e8c272d4c5aa877316ad146e3078b1a89a7303c439426f87a233ca0c2d62504de134c38282eb0016184c0c28b5d16921d14307851a830b01343b98ae516962c8484785b1159a1a9457d865d1662155468a8b3f0b9606144ab89e72b911a9657282f110560e744f489ed1ea621ec22a81c5037e1d1a32ec5cd07a2347c3ca461384de58943b8861308ca2d8a309c77108ca5752269c26f2c4a1b5c83695370e161c9c12584d308860f5430987732baa29cc5198aab16aa2d2c8478aa50a5a36ac7d78a3509362e1459f85c71f51184e221953716c62d4c5178aa714de2d244d7860f0a5a36ac7d78fa909362e142e38b3c89a754dc83684070c261dccaea8b5516962c8456683d9211e40945528dab13ce28d424688e31f8a418459f92db29fe02e4712927709a62c3a309d62520da101ca9b8b6316a62d2458f8acb07b226bc812860f1f8a27a44f58dab1ea625f42469331167a4b6ca7f80b91c4a49dca9684d38d8a042488f8d8101a9101e2038b49163e40943078c32880f1dcc5aa908f1696317c590426fac4a1dc45b6826f085e002c5a6860f199a11943158ec3164509be217962516da002c5a6860f16ca2d7c33d8787155e28dc53b86d70ee22c442038b23038e0e4c5ff8b4109a6092c022870b103e10e4404865d146a09bc2aa86130e9a1d3c38989930fd621bc4b78a5c84df183c51a88270aaa279c73f826f062a256a32ec56709aa32822e9c81f1c8516ee64c86a50b31134e2178b1116460e4c0e3800b169a183c5b2801d146e29dc36b8ae70e0a41b45ab84b5104e2bf432e89e713d62f6419283cf0ace171c7d5897d0ba61a6c33481f7091a18ac1a98d4121d9101eb12810116d90baeaea8b6282532084195948f0251) (q (ReplayFast.packedGroup 6 0x21a42378f50924b4294415415d80ee06340c4815d09ee02da483c0d50b311a0e00d868d146917e63a68ee08aeb0acc9f9452381b21fe2233d10308ce18c426ed2a716911336599903b1661119e3188b4c880f2c6c2ba8b4887ff2674594434dac9e1cd20a8c1510a590aae41183330ff107961a68fc282b72b4c5a28b150e762c9a0a8c2ab13cd052e95880a48273554c0a58ad302b604e47df8b37168a28242fc413995d6052c56983a302b62d140f2896f16d204e45ad8d750116080ca5a898d120e0544756807e827307944b7814b15a6056c5a2840702721d0460183ff02a32bac1d18045156e29fc59381c71052279c4f589ed116a25f443d9301089e383c15f8150880f07944b78b6915d6052c56983a3008a056c5a28ab7147e29fc47088e711ca32cc67e897d124a133494a8b27038e20a45f58feb2602113c707874d0e9e03c415f8bbc82730794575814b15a6056c2338999127e2d8c4b7870116d201145a286eb096e3ad420384df09ba1dc494a853b091a2c9c3ee8fc905c604e2233c1e512de2bac0a58ad3074601140ad8b45156e29fc45d887b099a4a5459381c708ce113c70782bf16c61bac8eb8150899b2bac0a58ad302b62d1458a8ce916c5119e49a8c1903ca21ec45d896f16d22bac0a58ad3008a056c5a28ab714fe2d8c37584071d6a544c94a878702a22c9a0f2c1e50d0a2bac0a58ad302b62d1426689351a9a119c5b686fd16c64184203852316a113360a58ad302b62d1457584cd15d6052c569804502b62d14306913f091a13743758b62899b13345b6446783ca1a14575814b15a60cd40ad8761138644fc51484a3104628d42b48b631d061bac20341e595d6052c56983a3008a2adc51f8a7f16b635d410181e51316239c48293f704b60dec1f48ea116c50fa63ad875d11164a6423341e582b62d14575814b15a635d430681e507460cd40228cfd127a23ec26f84dd091a1a0c3a0895b0c56484c85c8663104204d409983e9017203a46f9828b0b0e2c545da91ed1d99256e0ad8b450c1a056c5a2814b15a642a458a8b6320c236942d58b511fae154481c8e83065604a4074868b0b1e3b32341c8fb02b62d14306868321724ee42d2468395d635d40a58ad3008a056c5a28b5b127a37f48eb897d19fa18341d18ab7147e15a44108b631d42101c4c1812923da3a0c60c86090d1634eca8a80931529183625b8b62899b28145b141e595d62d6c1018d7502962b4c0ad8b45156e28fc53f81e5164e27f40e3929724b2248c4bc89e70e821d6c3ae8e0f20ce4c047f5882b110e2eec17182bf0c12429444991c70ad2063c3368595255614ec25487dc83cb2bac0ad814b15a635d419a81e516da550c38583c110290796ad3840716c505465f5906701e203cc76d414b95d6079458a895b0b9a0c8458084cd0c1a1a440a889e702962c9c6d48b6910521d0477b8609214a15a4a928a4c8c1b079458a895b06422c04575838b02b6133418b85cd16b61c046698b27132a2da4306868315421adc41281f7214a3b9a341c6710fe61a1c3448b6301aa1bac11785971f8e3812306cb15062e0e2c5a28ab7147e29fc3a08c03105205bc0bd89e713d62d4485c93b912023a34471898512fa483c52293990d0618343984aa18d6e1ad40fb84a31dce1824852950f02f65cfc0b5499592b613345ad870119a62c9c0f28b1506422c04575815b168a208c342876113862d8c0fb8a290dd608bc25b89950f5d13360f28b1512b60c845808aeb071617340ad8b45156e28fc53f8b6d12de1bf42a59369164e0bc45b1822f096e208c2668b5b0d0a01b455096f70d76067c206848d21720ce426b4aa195d62c9c17886fd03ee28a412b87371ab21dc44dc9238899b08bc26686730aa2484c96e49958e6e26544814a0992a635345b1800f1ce507960f2895b82b60d6e59b8b4516c6003c5a881cb839641820f2c3c7009a1734871865d03ca256c38087d5027e208c195907506b648f4082868d264e20624adc1e529b5148e2b48e8283cb438c42c8b6d0cba056c5a28b630e1607942a885692426429497e41e5a1c621641b1896e839b037460b415b809a056c2e581cd166e159c0f291f1078e3ae4084911d1a8234d497444cd845e0e2c101804122f10796026815b039a2cdc82d8b0115d62c541c585670b962d8c37581e516b6550c50482030ce6010462a88e113222c9c8c58df5099a148a0f2c04d02b6073459b905b15d62d8c1178b010716167c9b48b2703ca182463994271f8604dc76e41e5862e49dc41580b913ce4b6c746895a839b056c5758ab7147e29fc2bd915703ca1a440e68b2702062c540078ccb16c609145808e9b06921c0442e4245872249dc41583171dce03244f381f903fe255c48088cf0c4219f4b7841cda2aa07940ad85cb0af6450442c896f039a1a14007842310461cac81c8cdb0d5211ecb0f8bc483cb2d6c2bd9157001e2f245a8415b9542554c19a8bbf162a0c5c9b18ad315d60e5c007815b094a07dc4e191bf16c5056e5509553066a2efc58a831726c600248ab8ad3001e2d440f2848d12de1a145758b6d0dfa2c541cb804516c6056c11786bb048a07dc256825b19ba239c074897d224e1712113cde7044d2efe5509157177e2cdc5758ad3008a32b4459955307820e8c063932f02612efe5508ad3164e2bac1d481c7166e) (ReplayFast.packedGroup 6 0x67c2e6804b02720cec1ea812710b20c2c64387e105ba24c2093c33b033e17342528127129d14663828cce894b067c4b78139094a2d6c382802d0d0a1ad42c58e82894b067c4b78b6d0af634e43a884a525a50cee5b1819f0b9a2b4c2bd8d390b8e04e459381c722aa2c04093827912de0cec252c16102510cee5a890b920c23c44607429d87aa21641858707190e3f4c13e81e31d21067eaa987a90272067c612412796c62b4c58a8a3f156e15ec2e38df31a720d6c4ba891f11fa22c449a84a5096e2c54569838d066a04e41258a3f14fe2adc0fb8127164e071c6f08dd5260230bc22a840d081e01ac5ce88f917760bd42a286e3053a45b2093c4b715a60e3418b81390676049c19f44d796a2429499844a5962a12942bd84d71a71129658a8ad3071a003c25244d796c62b4c1c68317147e2adc1ad8d00824f02e45b6854b0dc6135c26f848d024e184c0b0935486b712dc079838d175235348e88fe72536399428c9228833f1ecc1ad8b1522ae2cdc19a87052b8a2b4c6b780c7071a23b44b7819f0d0a2d4425293c103ee255c35b89e717651ece8ab8b370e0a0f141ad8359001e332c6a447a9801e279c49247679b1a34ea350c10f016d1a5e9e38a5e8d2719cc59d465194f628ec5cf461590361a143cc87368beb0efc2168d07292e213c3f8879f0be9159605c857b0aa22f9c04d848d0b2e033408e8dad0baa275c2cf893b0aca001c74f820885670a8ca3382b28a47128c2c585228a9f212ca0887a31aa113161ea906a896b12dc2d1445d96364a5458443f5902a165c1c3902c8677007c38383d506161734afb42b38d2649f20b0c019001604e41598405001e05842e6856916da2d6c5b1875107ea3eac71b848d1d121b64339806310420cec81c890687eb002c00c8b5b05662db43a8860918890a5e2c8890682c3002c1598b6d00322d6c007875100c60a5c09c81610496182453f85d921a62d8c33986d907ea110c22e8b450a961ea43bf877d260e18e444988f305e631c222ec00b0272182400c81610566003c0318b5b16da2d8c36c8673080a20842e3964b170a152c315864b24ea199c26189791d120cea1facb5b16da2d8c36c8ad30af62c5409c8b2707ea34e45a28b851ace49d41e78e3887eb071c1c98751052e04e41258a7f01e61004580882f0d2e4c3c48889e713d2030c2a18549081e3eac7468f530d410ace159800e87e7209403185ef2592079c60642b3801600645ad8b630dba002c0b08139003203fc5a280630ad21ec458a824b0bb223b459382b3070e0f641e78ad3160203cc0e389111fae102c1fa876320720a2c5da833307e50fd65ad8a3f14fe2da484684b48567002c09c83070e0e2e8c02582b304f905860058139078a0584383800f00c61974569804b04f2384c58041618656002c5b6801916b604e400787510a9e1014410856923da018c2bd8b630ce6182483a87f9094e05842cc834b1a7213143dc93070ee218ac4de828b02d6580478980b682c3002c09c83c5001e163c9b48d668033058413a8019001604e41e2800f065615a432e8ccf1eb22b4c580827912dd058613a816087e705ac96442758016024413a813882c3002c0b086890d0a006409c800f12de018c9c78219060e012c13b824900fa0b742a683f28033002c5b180191f2a2dba0b0c3f50016117430a800f12de0584031461580160b2222ec00b02720b221fac00b16c60064304845d16de0fd458087b300c62cdc40089d119662ecc30a8aeb0dd24fba22ec00b02720c1400743f580160064304845d001e0fd222ec00b16c62c543128305180a04e457581f716de1bac7f043f599722dba182c0630c4a0fd20cfc00b001e0b220b0c2191339006600591551602006458a83890fd5039e2bd800e8033455400580e7001e2dbcb30838702c2062c6f584210031039e005915516020c1413a81610316018c2c98219033e300c35e401981ce006491e80d906fd09d63828090833f05840c5800b22aa2c0418286290592163c8854161801a002c8aa8b01060a05840cf821900c6003c5b7809104ea1ad20b0c00b22aa2c0418283870d0a05845b7906b001e25bc2e692ef15a5058634486870fea1fcc3f6800b22aa2c043fd95ab074e024456989c7016e058422e82750d791176005915516021944182c13915d60e945b742758c061fec1c3800b066a0e9c1d296612b562b4c57589d3166e018c25185930b1a189410c830501b20b2413a8767180a07bc295923d06fe1174a5b49d38af6419232bc077104a195c8a38604932b150c31786668c1b32cca53452598ae1f22164d369043b2c9c5b78b6d0df21ff44e88cb3132a2d6c4fe87410eae1d64adc8685149a2c0450486850eb21d143ab86f90ffa27644be89d7127623947a9854b164e2adc51f8a7f03ee086c10e8aeb07560bc491c923504ae0b245698aa10c1a455c4e9866f142a065c292879695431d643a287570df21ff44ec897d156e28fc53f8b51214a274c50a86330c5e1e5a306c0dd00c64d54a81848d168a183426b4a4d96de1ff44e88d0d19662adc51f83a1124a29340fb8345067a1ebc851882b01720c6c58a888b0c12455c30c88a30ad203342cb94c329b129365b787fd13a232cc504c19f124927f65b794bd16d9267603a819e932b2dbc5b68751297926163fa831517b9256e437888b1182)))) (q (q (ReplayFast.packedGroup 6 0x9741178a8f1536446431589cf18b620dc205822513b233f4042911f15060d9c099419f80b60194033805100d2013c0298a7900de2acc374824b155e1dec93289b919e20fc2095c9d912fa083202dc06f15660194033805100d2013c0298a790dd2016c0b087fe80b704ac5578ab700ca019c0288069009e014c53c806f15661ba4043808313ae273c4728d4d033e2a2c0d3839907560ebc5478a931506323c42b805b021217d40748225153618ac12c915903ee485454b41a7833e2a2c4ed887b13ae239455b806500ce0144034804f00a629e40378ab30dd2021c041825d044a08bc54794f700b70c8c02d419f93b621ec4eb88e502562abc55b806500ce0144034804f00a629e40378ab30dd2021c04183a5098209745478225086e0cac1c2936f1526215c9fa88c282572adc032806700a201a4027805314f201bc55986e9010e02240cf8a8b074a04ac179830b171e2a8c112822f1556275c3428a8f103e10dc1958f530f8e1f241c287710e821cdc39a8ccd052214bc13d419faac601bc559806500ce0144034804f00a629e41d5815b171d052e2b385cd223e3ae40d38f6c80df067c0378aaf00ca019c0288069009e014c53c86e5010e02240a589b913ce1f1c3bd8c5121a5052e125804d00de2abc19a806500ce0144034804f00a629e43728d591f321304547814b04f2074400785a10322447475c8b910a66040c0d38a9d0cb507460378aaf00ca019c0288069009e014c53c86e51f321684032806700a201a4027805314f201bc55786e51ab213045478279078e052c125804d066a021c042808903223a948f8911d1d72042435485951a8218ac29981a7042e18240e889f10e3e433426987410fe24f8c555427980ca019c0288069009e014c53c806f155e1b940a58f99116a0cd40428a8324ce2a5c9428bfd1c65052e7cc88b50106021471985cb0b8e2a0c54b83a32d1904ae032806700a201a4027805314f21b94043808904061d4453a92bd0f9101be0958a9310b20194033805100d2013c0298a79010a052c54586eb04f24a14719848d22822e9c5418a97001e031c54f8d4700de4f0213cc06500ce0144034804f00a629e40958a9302962a2c375893f11d2130454783c1252a1084a5c8e97044a09e2260c06500ce0144034804f00a629e40438083071625ca0a5c12b15260da4032806700a201a4027805314f23a5c33986df02962a3c117812b1526216426084d71a1d052e0958a930842052a26bceed0f1a2a5c007820d08be2a7a0a5c06500ce0144034804f00a629e494a8e970ce6216462086d706460f2c12594c719920894260856d1dda052a260ca9b0b4212dc47f893482570194033805100d2013c0298a790496021c042844309822a2c095838707520e445418a8f009a1bac6798a97001e2a7c9e389e713da3e6443d8451081615b42d0412ba6de1304032806700a201a4027805314f2248c3758f991ab222d4545806500ce0144034804f00a629e40438083010a45c412e81f7044a08bc54783230776307c1a980e9017204ac5418c1b0b411306032806700a201a4027805314f2092c19a839d26de248c6ac84c11d2e1b7c5fa44c189822aac1ce936f12463564032806700a201a4027805314f2270c0fb86eb22e113061ce936f12463e646ac806500ce0144034804f00a629e426087411cde1bac8b881f71f921234942430b810e022437d8745061513061ce93d726dd12961d784a519fe200a252c083010a0ebc09a433b956e436c10686370f1a2a6a185c52514c90bce0438083074a1bec6248a6484f3080c04380830dee09620cfd155151505861d583a51526502c545415b99da4dba09cd26305e5049e91e80b68033067c0ad896f16da049c09c8b6304f22d140b08b5b0e0a00b434286b70d6a084410c848d09461b8c072913b1e9a035c49d859712f6006426b416182b62db413c8b450ea24b4c0ad8b6d0ea22d8c36c867304f22d140cf812702c215a42ca848d0d36262c49e8f4c84f32d8c0cf815b12de2db409381391f3a159c36b870516b61d44339827902c220842ca91df1d321dc4260427982b62db409c819f1f3a152c3828b5b0ce61d4436b896f0e22049c1258a3f14fe2adc5a890a50a5a05445cd8dab0a1627843bf877d093612444bb89b71256382c0a9844322da0cea0a9c29f05820bcc4798941112613b40a986330bc9056e0ad812702721c1c64d881482b704e4093801f22b604e40938f1f024e056c580827902c215a42ca87690b2d09e609c8ad304f22c5418b8127003e2c9c1cf81c702b62da43d8824b147e29fc55b8b51214a162c25289250e76077c77380c313d627b45a2840d081e21ec2b384551baa166417a84e7091a23cc47a8893177614f43a6850e82b704e4093801f164e1c1c3d8824b147e29fc1858b51214a184c569815b094a071c58080bb073e09e441581df162a27844f6840d0e760c5c43d8b451dce11546558dd505ea339447988f703fa49bc89689928c2704e4093801f22b5162e09c8127003e02e48ad84a5a14a04e4093801f164e2b4c0ad8b0104f249dc58a415b82721c1c093801f1ebe35940ad430b824e04e400f830b0677456c569430b82c204a409385690b2e2c5409c8127003e2c9c1c9811d017220840b08f1f20722c048f18f850c0a3c6c27b8d0d055624849e98732824f) (ReplayFast.packedGroup 6 0x4ae26a8ce2811300dc01980390ef61b943698bf11cad021e044812b14fe182402d8a630c1e18645338a5f0ade263c043412b8016183c5334089810a293c0448a7f10a6215453b8a5b025616c4525412b810a293c4298a770dca215452d805b14c600d401c804d034a295c1c89183126a4372044c05b14c60224533856f001e171c04388091335021e02d8a630b8e00dc01a8039195635941c383cb14ae296c2088371121e2f8467b8086811318c40448701220229da044c631010a293c02d8a63006600d41a48a4b01120f2c1dd8a5b14ae407c5f5408980b6298c0428a4f006e4c6c93886eb270a021e7ad8a72810b016c5318705010a29fc0438a53283e0f3c48e91530a321e34342800f14e6299c3188f1c810f016c531808514fe021c52f800f14ce18440448a5b10b229dc31891008113021c52f87052b8a4f2452540878e0a00d42e38cab0ace442c262838714ae321452d83171f4e242c3048d0d07e9021602d8a630e0a5714525800b10a621545338a7714b6183c35340698dba29aa02dc05b14ce156c01a80390c5a16742d640678dce29ea02dc05b14f600dc01a80390dce1ff44eb89cf17c2353436887e51e71016e007800b14fe016c01b80390c6e019c4b288e317c225e44fa8cf714e63c0c53b80691496021452b974d14b6071c33486090251021601b8039207e020e8aa8a5280d3173432e8a5704d231ec52d4067801629fc31b8035007216aa02dc037006a00e436b805b14d634ec4cb88fb00ce299c0058a7f0c6e16aa033c039006e1b5c02d8e6d14d5016e02d8a7b0dae00dc01c870114ee437449a8c191a9a1b443f2925e80cb019453b8a6b1b8e293a032ca6b0ce61b5c01b80330e0e293ca8f926b0746080c52d8c1510b2468a02dc7fb0122299c2ad86d72892497a029c6890d0e241a028c31d1c61013e8aa8af48043007c01080331779007e0418ab3033e2a7c00790d30ad2007c0438a9b00ca019c0288069009e014c53c805b150e0214044812b21b634a44bc897515563e6462d8d9b0ee21dec55787e1152631ac547832b1c663d6436e8e96803f2a0c106808715360194033805100d2013c0298a79010a31d486980831566173402d8a87010e2a6c032806700a201a4027805314f2074400f90a1155d07460418ab300b62a1c54f8b87151615a400590d30b9a2a4c0e88ba5151d07460428389082207441e981de83a30e249b78d171d65021e02d8a8701062acc04383cf15160f14547831707b22a0c1c381d115264dbc4918921120232cc19f8d9301722a5c48a8fc2810f07440418ab300b62a1c043806900ce0194029804f00a2083465585c70dae1c143838d671d2e2abc418875121a6382c7ff9024841b020c5598a97001e2a7c305845f04190746032806700a201a4027805314f2020c559805b150e0f540e88ab721a6314c42a8e970dba329c54b849d0c1615544c3928483a3016c543808315660f540e88aaf0e0e21648428cc100960a720e8c83101062acc032806700a201a4027805314f2016c5438087254e1dec551906b067626ec0a041a7871224420cfc60f010a022475f866e82c31fcc93881e30d6d056e64c86b881074da4549808302b62002095c62d0c6e434a041caa701062a4c1ca8a8f02562adc1d08a8b075a2a0c0b084c91535058609590d3010a0224316866d12f2238c830412b80d2019c0328053010a013c044805102562a6c31b866d12f233c453c87fd0dae020c5498085011204ac54d86370cda25d462d897919e20e845458395151e0e1c02d8a872da2381c5559335154504ae034806700ca014c027805114f21b9c032806700a201a4027805300b62a1c0418a93072a2a3c1d68a8307422a2c60d8a79070e1b14112856d08160214044849717c2380c55587fd139e276462d897d192619b41068a9f0c5618247c2408382c22abc37c812b0ffa434c4eb8f53010649920b0d40b15160e3c54783a715060e1c0b08ab7033e18dc0e8419fa8162a2c1d38a83071e2a3c0b08ab7010a0224336838f151e0e9c5418443070e01a4033806500a6013c028897912ea238c6788c5b107220d49ea841b14f22a6c48d88af0ffa1b0c8db4161810a022441888570bea434c315860f247620aa095c60f02561ff2041c77b154d01be957820f01c9016e0378ab302c20194033805100d2013c0298a7900de2acc37487ff13b621eca7b805b00ca019c0288069009e014c53c806f15661ba43ff89d7127638ca02dc05b00ca019c0288069009e014c53c81a70f0a2aac3b88087010601bc55986e9033e1ffc4eb88e504ba08bc5478225049609641da8bf50ec21a14411832b0842586c7fa873529620e14087829109e6004212cc06500ce0144034804f00a629e4043808300de2acc37487ff13ae239412e822f0eda2a3a0e8d3d51535069e032806700a201a4027805314f201bc55986e90ffe275c49d81a70b3e38ca0d3c05b00ca019c0288069009e014c53c806f15661ba43ff89cf18b620dc20580870106275c472825d045e2a3c11289db10f62a6c0d38a9704b207445414259a9da53da0e8c06500ce0144034804f00a629e4043808300de2acc37487ff13ae239412e822f151e08944ec8cfd010a129409980c701d22a2c1918384834f0194033805100d2013c0298a79010e020c0378ab30dd2016c3ff89d711ca)) (q (ReplayFast.packedGroup 6 0x67c53f877b14ee1c044e187db102209b416983690109067e40d884b10920b5c7254085994a1ad435b95c314521ce2032c06700be016c53180370066557c4c889991a0623a40418a6b010a067c527806524d6547c1d18a5b210a292a0cfc0852abe020c53589991226265c49e806700be016c53180330072067c1c383c519090216aaf808314d6265c49e805b14c6019c02f80330072294c04283cf033f329c8c38a5e810b019c529955f010629ac4c88d031332017c02d8a63149e021452b83bb033e329c0fb8c1514bd021602f805b14c6019c74d8a4b122623a401b8033006a0e5c0d140839332244c474805b14c6019c02f8037006600d40418a531c5e293c042825b03ee067c52b81a386e20fec52d8e57082229dc0cd8a7e833f3a6c1dd8ca71b31021602f805b14c6019c74d8a4b1c5e293c1c383a9072e20444098a5b14ae1c040e740839332244c4cb8cfd00ce017c0418a5f010a295c642838707164024527408580ce017c02d8a63006600d48ba95931496293c06385468107244c474806700be016c53180370066329465387010e0a0e1c53b8a4f190a395c1e08a5a80cf4da40cf8a4b14f6019c53f805b14c6296c04183950742295c2648a52810729ec041805b14c6019c53f805f006e00e47ee8a6b1002275c49d8be1010a295c0d18a4f0dd2557c33d8bcf14e5068e02f803300721c0c373955f09be19ec29d8dc114e502163738084833f29ec041806714fe067c9b48a5b006600d40e3900d1001067e08e839b074e0eb41d78a5714a6296c0d18a4e810729dc3708082810b00dc01a81a48107362c62590dc80cf019c52b8085006e019c52b8035033e0dc48e884110105067e48989db2a3102161c783950107020c529406780ce016c531819f04b2102c106832d03a244445278387010908360cf805b14c6019c12c840b00fa0834527827987860976195911084b31b9c01b80390ffa54a44eb89cf14e624ec5f08c5b21ba34ec6498a7714d60bdc533420d80ce016c531824b010a090c1d28c1b14a5067e1068a4f010a067c1d2832314a50836373805f006e00cc01c87fd13ae24ec5f084df21ba33dc69d86d30a7629dc5398a6b0ee21d8438187d883a30f0c362419f80ce016c5318085070e0eac888842b14b5019e5258067149e0ebc042c6e900be00dc01980391006275c472893b17c209740e88cf71a761b4c1718a7714e629ac3b887610fbe14ec26f40679496019c0428a528263043c21994d2810b0e9c01b803300723f746d68a6b13ae24ec5f081d119ee29dc539870323f61b9c3d3406780ce0214400406793b233f40338085875a020ea058a5a80cf00dc019803500723f74098942d14d5017e02f80852816294a02fc08314f600dc01c805f0ce61b6c6e186d080bf296c0428a53010629ec02d8a6300be0eb41ca8a4b14ae132442d405f94d6067c52f808314f6019c005805f14ce18447684067810a294c1068a570646016c531819f14be020c53d8037007229fc03387ff13a2275c6598be12abe33dc3388a731ae24f1c533420d810629ec373808314f600dc01a87ff034b275c4e78be11752459caaf405f8016299c3088555010629ec0428a530dae1ba4527821b100227446338cb30b02017c413419f810629ec0428a5300b6298c01b8035007206940cf89d7139e2f845d4820d14ae0dbc3f382fc841b020c53d8039006e3f74535819f13b233f44eb8be100b64b640428a53041a293c374955f0ce219ec7bf882314e508361918033006a086c84592af017204c452541a594b629ec1d683951496295c2b6911f108a216a042c08314f6021453f800b14ce06943708a7710ae296c30783a11056279c678819e834b021453f800b14ce016c531808314f6069452d83a10ffe27444eb89cf19662f845d4955f190a19c433d8a7310360cac1a88696834b06940428a7f001632c453341a5810a29fc42b8a770106362c53d40678106019a042c08314f6016c531808514b606941c383a7071e292c9ea8a5683a300dc01c86e12d0d06960418a7b00b6298c01b80391fba29ac0cf89d7139e2f8462d8ba919ee32141958a73034a3d62042c08314f600dc01c83a1010a07445398cf717c2275ca8c41d1807200dc0418a7b07423f74535868500b6298c0cf89d11966208ca618b8d14ce159c34b419f8106546453d4085807200dc0418a7b07423f745358a57190a242c48789131a1a2f844ed8cf72bb24b1453986d714ee1a143b096970d6d020e0428a6b033e29fc04192a714ed020e041819f010a29ac42c8a5b14fe016c5318037006600e436e8d3b1322266465988e9122620aca8f89390f1a293c5d28a56834b49c42b7972d0c62299a0cfc08514d600dc01c800b10a6299c53b86d90a5a279c044ce891a75021e2998d810985021601b8033010a293c0438a53011229fc005885310aa299c53b8a5b0c1e1b941ce8725105502260438085149e016c53180370072022442c8a770ef61b943698be113ee20d4315863114ce003c41285c71e864eec35486090c4a018c1ef962714e502265298a4f00b6298c01b803914b60e740448a770e02067c67b8a73023647ec4e1882314521a1439b873d0f3611f4b73856f0e55067e02d8a630e02293c5298a5b073a26444cc8cb3122620ac64286090f1a183c30c8a6714be064428b8825065e) (q (ReplayFast.packedGroup 6 0x4de0d7809100f615a42f68ee30b3624740309440813b209403c8169035e04ec10e800b00324da4153809100f615a443386070c1218947718489171a02740ae89e1026e17340e981b5081617da09bc00b02ba278462d80190ad2166405c8153022f002cb478018813b006408b85cd026e359c04e421d8ad230f44d193b6827706bc09d82a726d205a42b4882500f230f44d188670c1202443038489171a002c64680e9020e087469289d11966057210ecb13164a2bfc7f28f9e835f02442b4882509ee1a2c8f38063056e587a09dc091003605a403c882502760cac21a94f28277002c1539369011604ec5bd905c82772dbc47b8c2d1fca562a09bc13b026e16620aec08b104d02460b4815d10ce20941998ebb2592109400584fb10b61164157800d086a06bc2b48607054e40e43fc80b70e5a163c06a80910fb616fc10e825925f113ee0b4815d10ce209475d800b06664b242128459080210d40d7840b0c1215a400c8ff1207202dc05c882b13c2316c41c81539c92083463d815282bb116419981b30362057222cc569104a0ccc03d8459036617bc27d91e6924b36a45ac4593862e58a2153c16900f615a441282a70b26249419992c900c63aec8f381b109f60576412816925925aa40ae913a924b20944928075176a3e049ed492589461a1c00d82a70b2605a403c882529e60c9448e809126bd24762b480630b3606249b48408854f05a42b482a700c6243c9f9859a923713543958164921f15a441284a30e56543a153c1690ad2209415384a306661cacaf092c8854f15a441284d502d20a9c96487f5064a4d7c38291452bd10a9e005801902d215a420581b31fe2219c48786090e0241fc15389118bee39722c9c82502d206cc75d85690b262444412816903663aec0d785690c065784251807506660c2405b459382d206cc43388251d7615a42c989118122243e03d935f07621a1c22c490d821237148ed48ff8efe262203bc82500ee05ac302410d821a02da47dc74f0e9a0bca47bcb432a6618b40058b4e8b5342ec574942916250d961b285a891cb2f5c4f9473b8e762c6a1aec5cd14160d72020c041121519362ce8a4686bb183c4af83170c1e23142ad920f272a2874326835d119732bc4f9435d81ea34c463f803906ba0e6c48083d303b64ada01cc979007123162ad90cb129a233c20c896112ee27cc5238038918336945a4441b88ee106c46048af95e6156c57a46938d262cf244ecaf308922af244bcc19175234ba449c3890d2e3a343b4488b876a0bca224c6eb11150de61cc82f286531dec1948add045e0e442248379106d0ca69df8adf06522b6a041c08316a5223e57994bb15e922369e184b7111a33a49c8867b1599223625b8abb15ca03cc33d80f8911712dc11780f3072e3f9c96f89690fce4cea0a9ca230fc22bca028c2031a0632cc686937106820bf405d83d2806700cc028401f8066007c0a9435b803e0d6a3b3c033003e1d9a328c01f0ca10ace00f82b29113007ca034887803e4322440c033003e256a076c033003e03b2160c01f058117e600f85f890f3007c0198a1487d300cc00f83e8848b00cc00f824490e300cc00f8928829300cc00f8148824700cc09140a1803e0282437c01f00662fca435c033003e355a434c01f00662a32432c033003e2552015c01f006600aa431c01f0066389a430c033003e251a085c033003e042a427c03310f1200e019801f1bb90a06019801f0501125600f803309291fc600f8033272d00c600f803300611e5e00f80330f2d1fae00f803312e11f86019801f23391f7e00f803316e908c600f82308e6300cc00f8730854b007c15243398066007c19c47b3803e00cc7e647a9803e33d23d3c0331bf51db601990e88ed300cc00f932a8e6700cc00f92ec8e4b00cca11471f8066007caa846fb803e00ccad946c5803e00cc4404697803e00cc8f046138066007c9bc45f5803e00cc91745a1806639f22c5c0332259151e00f8033260914f6019890c8a4b00cc00f92968a3300cc4624517803e00cc95d450f803e493a279c01f1531139e00f92a889af00cc00f91fe899300cc8bf44c5806644da260c01f006644aa252c0331195125e019801f2309117e01990ac885700cc00f91c6883700cc43543df806621921e9c03310d10ed60198862875f00cc00f8b9c873700cc00f88968733007c0198892871f00cc00f887086cf00cc00f888c80d700cc00f806a8677007c437430b803e223a02bc01f00ad0bf600f888a85ef007c5dd42f3803e221a16bc01f15290a76019886084f7007c019888884db007c5ef4259aa9e348c6358804813b022c413809d13c2316c31b968e841b396c58c41cfa8561b8c5ae41a59d16516a0d1c5e1125a27ac41541478e02300c76f411b8dd634ca04ec01f0066288c5798add1632042c5834085803e00cc57b8b0b2e7228ac58e809d15c1020e57c82e115c501a65748b5916c259945b34067870235a41be4065963e2c7456c96651641017e39f852f1ff900de42b87ab006d016e069922d028d00e60198c7f1fda227201bcd07002100d68ef9426806729bc01c806900b6298c033805f00721b5c6528a5f006e00cc01a8811101e0e1c2e586eb1496293cac98e2f14ae294c18b8dee8073016c531806700be00dc01c80650ce219ec3398a7314d6046c04186d30ee2) (ReplayFast.packedGroup 6 0x12d45a44059a71e012c02c95a515e901665638b090726110c7c48a27066a0c5c3ef8b390012171c906880280772d2407c8ac700b203ac00c803b16360ca45a68701102217d457a83cf15be19546b08b388cab0ca45a68701102200ec58d80eb0032016407c85f515ea0f3c4078b49158e0e4c2088ca50f1a2cac98c9271038e3fec1928617a7f23d645a545f5958e289c3ef87e11672329424f432981d6006401d8b1b1692016407c8ac7072610443bd883713ea3a347448d3d15be38bc6058af484ab4f2402740f996925c1c56f803b163603ac00c805908220d5451386eb045e218457a82551d360c84380832916990166584959315be03ac01d8b1b01f22d342fa917500b234645a4800912a20d8c5a545f5961203e407581f48bdf02c4395454f83fe0bca07cd5930e024344b498ac715ea1c04408838715be03ac00c803b1636289c9e48b2b194a2ce485c80f910521d0416940f9838e3b0430f861d13ce27844f5890111c6316c4be9299241e31fca6b93010bea0eba075c0f901d611e64188fd728f6185c42440eb88ba03ac1758b4d01f200ec58d884d08162d2423c8ac70caa153c584959315be17bc9bb465580762c6c23c8ac7038e03e442680eb1692102c5a682eb0caa2c247c5888d15be38bc0d38af4911b0e4c9bb86e5112e247a32ac0f91e5911e60758b4b169219ec1758b4d00762c6cb838adf27a24bec49889b916123a248ba8967167111764188fd681f320c47eb8b490c56117423c870101f2392c32a87a1192e5c3207cc03b16361c0470a8b0901d62d2c33d8a27167212dc4468adf200a5c1c57a8ac71f160c5c1ad903f038e03e414489e112ea08cc41489410abe0ed447d488d967208bc6b086eb25ba2b1c2e68f7a88f32c240758b4b169219ec01d8b1b169a0bac4468adf0dca11e2446cb090a9e2ce45a680eb16965c1c7c590168a9f03ac1758b4d169619ec01d8b1b0dc611e456f8705194a51c4595445d969203ac5a5803b1636564c56f819f12a22d320cfc4371c3614dcb8d8bd5036206b46e440eb83721a1440d80eb033e36441e5c7a5193d03ae40d80eb043f212442687a3087609ca075c1b916922ce401d8b1b0d0a18ac07587710f322d3437184b70a9641ec92982f105de25d449a9117196d03ae40d884b1afe1cd201dccc115be0f2c5a486eb08ba03ac40d8685004e2e2459c84b7085a2c2401d822f15ea087ca1787350a5e196210fc62b009a1dc43d1821f1aa24f0c9218f7a885b2e2440d8d87085a153a075cb49088603aa22ecb490796110c21880eb96962234584845d186e2d34a388745165603ac2e38b38911b2d2c6608adf16921bac1e5803b045e2bd46518369030a2d34ab8956a82032d2c5a682eb0dfa1d14706403b8796330456f8b49045e1bac01d8431171218ac59c8ce9096e2b1c0558f7b0202087a01dc3cb10623f5c5a58b49066a0c5c1aa83cb198200ec0b8888d1672004c2e38ca5123a38e201dc3cb165651c45a687011c2a00ec8b196a087970f2c5a6870110220f5c5638c2715ea110c22e8b4919822b7c3fd899319d2329459c43cb969200646608adf0ff6289c372899302e22b1c4ce83cb194e2ce485c84b7140a151c49a499d8ff6264c0b887b1198226745848c3700b207d24cec7fb19821ec457a8adf158e0e8c5a486e5045e07d44c98b731dba152c2468cde93272d245a7899d07f6264a4cec01907ae45044088f7b16721c0485c8f3f1699264e57a8b4f19822b7c375801908862b1c24f83a3008a264c59c84b719d22c2422e83c1169a1dec38e8d35044a03a489e86d293272d3c6609045131e4a5402c8c36931f2b7c5848af507160c5c4c7434d897e0d324c7c49f1aa5262e7a08da4930f01f403c865892e70e6c46d823686cb1fa460c8d4d06c925c6ab59651167d0aa689d82a9146925be0e383a917d6517c09a454d87aa314a237cb5f16922d74307862d0e8a15320d7c46f09fe301c0d7495f9e1e3b72128d14d127625ec128432d937226d47448c5b1bc9019e196806692b703942e388672216255434384a31efe38e24aac0d9021e50da4a7cec51db9251e93a8b849283187c334493f845e2f34996840b28ae006249ccc110b2d24c600e82eb08f107362e683d1039924b64a082f282372b9c5a0811b16bd24a632d8e58923b584c76e8ec51811219e43384a31079219e2b3812b10791f6e6548b108e5b152c80046ff8ace488a378c687247a085a186c07d0f3e0c3232bcfdf137645b22f7cf6725f5083e10795ea839b03740e6944301c9163e37f8b408a9b152c8e18e0c8943128457744fb89460cca250cef515d909ce32c82730021122e68486f114c10f3606e83cd0436390223ac4750a563cc42a6448998d63954580860f00162bd222cc6fd168110965678b41169a1094588443595962d2458684258c1e25aa153c56701ba0ee42e48c1684b31c0c0e9c3b7199d06d621e8a42835f13fc250415382d6195a069c6870d12034a09dc1ff1fc104de51f8a2f0f0a28ca08bc08b105102761f3837e8123209403c81690122006c0d7809d064a53cc0d984011d7502760d793690122006c15381690ad2209409d809d0c5653d409b811713e632cc0a986570b29054e304815c826f2094048801b035e05a403c809d036653cc3fa813b043a01ec2b485cd026e479c2c684c70915)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5168aa8af500762cac0a2870710b2214c58d8019105627ac4f6897d10f63bcc56381c720ce3e241e28cab217219a20a2cb49169a00145a3875122aa2bd401d8b2b254e006442a8b1b105e279c6598fab1d121ac471b848d169a00145a38a27028a2e5c59c41458db219cc3a887b3283a516c0df81c505ee21c2080c005168e2d344ea80190ce61d4498387b90c561dc411d82ea807700145a3803b158e040424e857b24125c542e581d282032d240808b4d10a61c1c01d8ac7000a2d1c5138673156a1b743ae875b028a2bd41a48b39217239820a2c49d1056279c7d58957182a07f43624101800a5a145a3403b8076013a04dc0c716360e7c6bb8957120228c42c1403b800a2d1c0638d1d1ef100160028b1b02020fec57a8705007601b482288590136108cae28ac7093e05143428e831eb22c2418a8898828b01b40028b1b007621645a68b2b169651c45a4410180da2cac01d8005163621645a68855169251c45a588230d0a2b7c37e854b208a00643bd8fb70e82040404d91550846263c39581450b96336a0a2c4830699040601d800516362164036809b16562d345a4947116961a1474183fb0845026e01d80051636215442c81f480db00ec0028b1b10aa2164036880703ea026c054c6850ace144c395832f0946189c0c592db16e5026e01d80051636216442a806d03ea2d243828adf0dae00645a5832d020101b601d80051636216442a806d0b8e07d2036c03b000a47ac58d4005800a013a02cc6850e0a00b435b86b50422128c19989a8804f4afc072802d2599001601d80590032214c5a6802716120e240f88ac7000a2ce42e5923115be0bc404d80a913ce27a44f689011ea621ec0808eb308aa206c05c81b700d9026e01d80590032214c5a681f1158e001459c85cb24622b7c178802716120c5c1c48a27165641144158ee724ee1cbc4f389e913d627b40fb81f903fe02e406480c1081a103c4ab8f5312fa21ec24b845f08aa199c0db96f32a421d043a288090d6e1a145a5406d8b9648c42b392db2156135402684a3245a0512002c0050076016400c80271612026c4f389010f5e07dc4ab859f062e214c5a6844304ce2cac7bd8e3d119e123433886b90d761c14036840684cf00ec02c8019013627ac4be89e91ea607c45638853169a4e3c56f872f02024bec749840b10361dc49a440058136279c48081f1158e009c5848317144e187482286190c3e4e3c56f8a450009026e0f88ac7004e2c241c4803b00b200644298b4d144e20ac4d7924d1fd6182430e90450c324e3c2e68adf065e0bc400289231372113497d840b0ee21cacb0d80e4800b0cec45283170712240474688e31d661ebc9cc80cd03f2001404d873083e3009c584803b00b200644298b4d144e04740e381f116723e2c0d3840d081e099c415924d1fd6187422f82f708560ebc33684b312f2238c967426780b200640e38317071200ec4298b4d13ce27b445a89011d1a21ec09987af06de443c22a804303ee089456f82e30e0a09da0f8c059003200ec0138b09062e2964595838910a62d342b385c704ce25f405489e712023acc05c85970c1245b2054c5c7105626bc414860910361a143a08fc3065e0d4451a81f10151099e1c489eb120a20ac6ed8eb2804f110c0138b39011a2b1c1338b2b208a3e6a133c44300b200640468ac70076214c5a685670b8e442c56f910f0d4a249a046c5cb221601340a58102804f099c5958027091a00ec02c801910a62d345a486e31e9a24dc6598309135d009e1338b2b0076016400c88531692009c563830f0076016400c8853169a1b8c046430f85d60c26342802d1031023601d80590032214c5a6854b206a1d043a28b4b0d0a1ad4046870515bd009e5a4803b00b200644298b4d271e2b7c4a880271695099e2cf803b00b200644298b4d144e1864693882b13ce27a44f589571ea625f4b7796df0c423a4c31a873316921b8c0a08e0b0eb221e20e9cfd5167101661338b4d0e02074c02c8adf16920ca4184834906b22bd41e3830e8653099c5a6870103a6016456f81cd0cba0c3c57a4309888601640e98267169a1c041848b3911ca34c2184c40b1f120f1c32e832b06b22cac1bf8b3901d246044b094390d121bc2133c831088600ec3d8885c84ab0bdc29e41d383a62b1c02c8adf1692095457a830f004e2d2c3c2867b04ce1fb4344895b0dd61c8459c426780b209545a48adf15ea0c3c0138b4b04ce1d0441489e713c23a2462d96d116721bac6f24267969200ec0e3825515ea016456f83a9088620c4187802716963d8c20a867b0f0a099c42e8701144e1ad425180450dd61c8459c8ce3129e3b74184892901d244ec2888beb02de0e6445988fb176d009e342802710310c3e2218a2716123e24117886084ab2d24221803b1062217438081c700b22b7c1d4825516123e2439d8b390ace171c65583290fea4c4c1a3830e8653016456f822f07520ca47468e8906e203a47ac85c1169612b467b432993ea185a12acb4915be20c451383bb064632ac98d9437167242e407480450dd612dc09985471161074e5638255165503e6a8985f880b3013c02c8b2b0e0a20c407c95c516723dec82290b91056278462d8cd918fe38b207cc05919862caa02cc70510624e3c5638059078a074c6558af5167242e487c840b02ce0cac0728f591696) (ReplayFast.packedGroup 6 0x89e10f800b0032003c4078811070e43dc3ba81d3234a071c1138e49078a2b741788da0844f1dd44e5421f8c5642e440f884d109210ec13987a303ea00142c781d30c1e2cf4407821f28e22ca210fc657234907d60e98b3e83871d042c787450ea2070c0e9c6370c5a00640058004838718ac59f8b3b104607c410f90b8834f18ac0d390b9003218dc0e1858f03a61d043a28751167e551c0f8c00f0ad2161c7ac41d38b1e006431b8b3d1a461dec2c780190c6e1b5c38288468387069c00c863721721b5c106862b0e0e1c0459e800f15ba2cec0a28b3f1b7a3b2492c900f2189069e00580050c5a18ac40f884d109210ec3b882730f3e1e8c2c78b3f0e8a062e36b8b9a8293207c426884908761e7c139414581223d14955876305161ce47939700826739c426185350e69014e3f9805280ff0e9403f412196762d04691852d20bd026e455839a80ff1bd410188d680a338a482e402187560e940288b1a800b026c01d81210862215403f8b4d00422b7c0028b4707f62bd45a4842d0d2a2c22090c07f169a00145a381212291048e3468a368243008456f8005168e2c6c03f8b4d00522bd4090804d04dd04860108adf000a2d1c03f8b4d05e21d445638fa5105101fe03f802115be00145a3915515ea048c58d81211f664962090c02115be455457a812316360e740908005168e080c01d88530f32212c21b8b09062e1ebc47e8b49175224fa091c03b0246365c5a54123a2aa2bd40108adf024200145a3803b10a601fc33a94b51306306423c8465033e2d243b88e951611048622e803a821705fc2b940ed84060c5c1c5833d13be34343ae812281770fec58d409b809e00147d98b4b00422b7c5a3807f236a52d203fc02115be001437b8b468077026c01d805187f62bd201dc035165600ec5a6802115be21640b88ac7008a00145a386f7144e080c1d180511f56356448093f704b60dec1f48ea11691014600c8035165600ec03f8711169a21640b88ac700422b7c1d18005168e080c02286f70886289c4f389f525663facaae82f711ea26ac92e88e111ce340c67e893d27ee014434f848d174e2ce485c8d311b36475c63f91c909821e4a028c3a30fce19e4028407f969a21640b88ac700422b7c1d18005168e080c02286f70886289c5a5807f0e9652d44c1898d1f56048462d88e9029208ac826825f106a18ec392409b803200145a3802115be2c6c8aa8af50176026c7d981c081772c6c0028b4700422b7c5138b091f12218a04dd155003200d45958823065641d40108adf16362bd41ce8005168e080c51386f724b21d043ae875b10322d2434680891672171c7ec8ce31c71022631b8d0b005500ee00c800509ba2d1a01ac03b167242e42bd8f7b208a006401a8b09000a2d1c0108adf144e455457a810b1796213c9f3403b803215ec82280351612008456f8a2700762c6c085804e807715ec8228005168e00ecb428b4c807700d42bd8b090042001442c914107f64dea01ac57b006a00ec5639045000a2d1c0108adf01120f045a4849d044e2bd46cc81f72c2a4712044c57b006a00ec56390450136013a01dc019004200145a385cb21c22d249538b4d10b2040a01acb39000a59ec5a340218042411401d402180422b1c7798707169a2d240028b47006a4a9c00c403580422b1c7798707169a00145a38b490ce61b5c01d86090ea200d43dc8e0d167226e47e09426806b00845638ef30e0e2d340028b471e761d4401d861f0c3a215458d854b0dae2d242e686090496289c3b882eb0efe1df440d8089006a2ce425b80bb0c720e64399887f1c16011c4df40bb8a9612dc336833909be06fc0238883073502260028b470ea219cc513897912f63eac4718f530d36382c2468733284e165459c85510c723692010c005168e289c08e808916921b7401083cf1fa6329c5a68b390a9612dc0a28019017604cc3b882eb0efe1df402e881b109218ac0c58d3b084e2c6c3ca81c712f2262c7d588e30aba386407685aa83171b744c889971d12340c4be89b91826135c14f8e0a82672d340028b470ce61ee2010c005168e2d24339808900420f14a1e8ca7169a2ce40a28019086e01743dc80bb800a1d445a3405d8ee229541754021800a2bd45a38b490dba19cc08e803b0c12092c5138b0903162d342a5810116720d6c0108983136a23f445889350d62363c7a6848d0922017405c80bb0186166c17980e503aa0ed202ec38d062e01741a081c30d320b02010c1c70a962c241c686dd0ce60474513906906b6260c4ba891f11621ac46c793010cda0ba46f081330c7200820c5cb4916120e340028b470112047401d8a270e0e23b46528b1b0c3a187c59c8f8b038e0d6c0d389e112ea22c4206840f25664c0401081328203509c4af8fc28113013c5a48101167200145a38a2701122d3436c81450032215458d8751038e278c3d94145800a27545a3408982022ce40028b470ce6289c42c88531636006485c87df161243e41e2840b082652e436e84b724220894044886e820300ec3048a270b8e509c7e1848d01722d240808b4d10b2214c58d8019174a1f845844101800a2d1c3a884d91c6d00ee01d8b2b028a2d240c59155000a074c0808b3883a73cec2e38ca71c720f144a3418b80762cac0a28f3b158e1c1c476943d194a2c6c5848b390e76071c23c862b1d81)) (q (ReplayFast.packedGroup 6 0x1a140dc88230d6a1aec39b870507f628a21acc0971e650d4e30c8d1c8347006430c80e7000a155431881a3142e2c2c586834d0ce62ad436e895312ae3fb4908875b0eba316c49582f7107231fc2f18199075d068e30c8ecf0c32347430c80190c6220d41a98711209a31fc2aa8e3f16a618849a98581075e123c4a184ed03450d4e71f9554869b38fc585434985d63b5c0ae4035801e00d21a3c397040621da1a0c85922bd0ce62328855078209bc38e8d350a6e3672194c57b187e0012187c3bb087e1342181cafd157a2bc457b860b197e38fa174cdb718fe0eba171c947174d0b0682b828b02d61ce42b984f500210ad671c907519c5023e0d9808e853f025c2f14041862e01045e6425182be02da054c48d0d5e12a4128803a80eb159c3fc83330946171c05480750ea9052640f819f0291016e938805b0d16144a14dc00b06460a6c1a98189086e1344664824303525aa214dcc6d0fe6206c742829b298e210c15a87368537078c1214273886e586a133c04517d5097e40d821f23be253c520421f80162e5a0fac81f09a907c65b3850516d507064c3885082eb1a1c2b885d281c3038479280670c564d6a070c0e107f6019a070c0670c5603849ad90b881c3019c07083d5028a23b42028705271e012c0ba80630ad218ac9b640e1843e431400581c11c920e2c18b8067028a15a4412801903ea18acaa28785045e378c20581f12a8e135412d89a90666128c88a825f07ae2034070425f80160064315814503ea15a410f88252a8a1e140e08e49045e07c4aa390c5062e0e2c6f1840b09aa096c4d4833309464454380858f0cf6266c2e686eb0d9a2644659900b0605096e41287f505c507c633d8bfb0dbe4b2a0e0c8250ad2019c31583c108422e34195871d03de090c16a83f902d60ff40319198828b019c3158431217200640a2807503e10516aa388312172019c315800f2a8a4a9c87b88590289019e0e080670c5a001211dc367123107060d380672172214c2c781c104761dc4528820d043e4bec7ff882a8477069c03390b910a6163c10681c1043e294411d881b0c56214420582f1274611341c88ccd1c9108ee0d380672172214c2c78067000a183c0fa820d0382087c17881a700ce42e442982eb10e627a47a9966d03a611620e0c067000a18b40e0420b8e8a267c4f387d307b9081e0bf81a88383019c0e090d90e0a42e41068a51040e082c40d868503724b0c35a90c5091a20ac4f3895712021ebc724910b0a465434594420b80ce00140d390b910a62d041138bc703e9081e0d380672172214c5a081c121b21c140fb81c303ea1d1403390b90382436438281f7038607d40d3885314a22d041139361104d070e34281b90d6d0706113824b00ce00140d390b910a6083433981c1010243143a886d91742279c4f489e115523eac7448f531c6e29d4626917303fa18cc1cd83af0b16070c3af82270c5639244b985fb0d9d070e23683df063623320e0c067000a18b419a822700ce00140d390b910a618ac5a087510db207047248ccd0ee22e6a0e0c067000a18bc31981a72172214c5a08751044e083436c8691024227a47a988ff0736234c45589ed10f6279c7448e8d1f560544339824b0c5607040fa881b03861dc4428840b040e0a7c3e4866308a1081e10389e51f22000c1b9908306d5070e366949d1f2107068278d4f040e082c14d934c813b0304064888a80cf002c00c81a710ba08343158825001e02442b481c303ea08ec1958b8d00ce1f4432e809d0382311c1e2960103de0dfc298840b0c0e17f42fb816b0c1227843438eeb2a8d0706315820d034e002c42e800f0386019c11d87d10cba02742b48825171a070410b409d801e15a4048882501663ee4303853118c1019e0078569104a08ec5c6820d034e002c42e81c301220274033880710121f5425487010b32085c09f8dd080cf069c005885d041a003c0e1823b013a197403381c1870e0eec862821f03ea002c00c81c105d2074c0e38ac480cf003c11d865d034e002c42e820d0032070c04e8569104a2e3412d81ef00cd096e19588250c56096c6c18ebb0c124b24205891084b70cac0599436813b003c412832b012218ac38383c51de65804025825b0166027212dc5690c0e3aec2938a388477002c00c9545001600641068e490822069c42e800f038607d42b48091104a18ac3c293f913e62fecaa3870109aa08ec0e683251c8604643438c991d9908ee724820d218a097c9cd8ba307b2087a0e1c569012220943158f45255640e43b1828b203a3e142c3873922aa05ac30484f5218a4b2441580110816279c2b98e8d1c92373c93b80e916f1069e31581c3034e07d464e90b9028a003a0d3c1c30c5608ec0d391552189069e0d38e49041a002c00c841104b6087c9cd8266834f096c10f8711034e0834b4982c121c6203c22b90c504e6002c00c81c103a646940e382e98ad218acaa28f630816209419587f909aa0b8e343816b2c890706aa3808b038109ce3158272858318ac0078273a17209be40f8f2c84b7096c005801903863f4c106800f1e7650f4724841104be099e9fc954484bf3924106841103a643146058ac484b7070c315823b829242e2113c1d31679087e0e98adc8387070c0d3820d0c56087c0058825001e006487b8569101e089c0fa8f4520723e142c683b12a91) (q (ReplayFast.packedGroup 6 0x15ec24695c30b021cd44ac87711ea60502060c001032202f40098035001600142aa86190af656dc0dc8b890d0a45bc14789790e0a255c1074001817a004c01a800b000a155430c8263000221549528b89048a28f4b748c6718ee207c213897722fa48dc7494001817a00d40cd8263032202f40098035001600142aa8619000204742e5801d2462030450b81ff10562b5c18d831913ce27a44f089571ea624acb7783290b0218841768880818303041c4838b15b103062cf8c51062e155430c89e713d2255c4808e8d119e3d4cb26867d0cfe030456c862105da02742c140c1862e186493b80c107be0c0c0cf400184c606440098035001600142aa86190af61fec7ae829b062e00049d589e712ae240446781c32dd20ab42c096ef232a1ebc33e870509321fc455d41c3862e00d400580050aaa18642bd89571202233cb7482ad0f5e19ec0fb81c315990a6e4158d451e01098e0c880bd002600d40058005106218645868263062e2c7c415838914b227a44f589ed15963d4c4be887b0b9613f4918801d15c6594c39781bf081a2c7c57182f10c324f4455c84d3132a1e5a131c0bd006a002c0028555254a2e249ae895713ce066c6ef41ff8026285c0c880bd006a002c00285550c32331c4158b030b96279c4f489eb09fa48c44ab89011ea625f45888e7b15ae0cf437282f103fe32a431088791c15064601a800b000a004c05e859f0322091414d885506f6186413180350016001400980bd0b3e0644122829b10aa0d341bdc5550c322d4c5158b0b2e722c74415838924ee29644f389e113da030474688cf125621ec33e867f07be0f4c45f83030bc60d641b9c97f1af90c0e454862f0c660ebc07d929c853709140c880bd002600d4005800505360c0c1a68b5728e22d545c48fb50b6d0d362aa86190ce60d344f3852d16220c5cb24434d8aaa255c467831706990d1e495927e86070a6c05e8191048a004c01a800b000a15541818b0b2e722b845ab8c4316aa206c6c883cb08710c0e0098035001600142aa861906062c4400e8ae7068e2b3a181c6730ea205442c98e7e8537091430c8b5304c75a145af4245806a066c05e41e1903e072e43e87ab1c9615da0c8c0bd006a2bdc46f80c58c325a1205ec0bd002600d400580050aaa186406280e1006a002c0028619105633bc4f389eb12ae25f489193e4818b2c1c57986931b7102f605e8013006a002c00285550c321a440628b07167a288c57981cb003a214c380970703222b741228b188397038401a800b033e0012062c0bd01c200d40058005018a072c0cf8013161a0c5c51780350016001430c857b003a214c3809707032220445718b1f070e30fc677920b03c203042578ee712ee445c3f841cb806a002c0e58004818b00d4005800503962be205ec01301c200d400580050aaa1864131829b15da2be457987c5240a02f42a6844915a902f601a800b000a1864070855504c6004c14d8aed15e65b144b0894b0bc215ec633858109fe160c06280bd1966340c3e2920514262be466a8af7129a14b418e91cb110223b41008ad4853700d4005800514e2098e5628acb01c200d40058005036b12dc677419187ae5a82009c57b002606440da85d0841f51cc2c041b58026038401a800b000a067c073801c833f186490d4191833e00d40098a9d01c2002c0028619278e27ac4be8e93085e393c5914013806a039c009408796462c740a88b1e802700d414d8a9d010e004c00580050aaa18642bd838d032206d418194951aa906d61e28815006a002c00285550c324f1c4f389570b0602e4af5820f04c6307ca63810f036a10f425f8312832300d414d8a9d010e004c3858d6503210a6e0438013006a18642bd837310a62154405832b06f635ac0c88d9903ee3eb440d8c6d053616bc249438d8c322c8cb428b1c832300d400580050af606441818aee832300d400580050aaa18642bd8d5503225d144ae875110f62eb21bdc035086e0dcc405803510aa214c04380130016001430c837f06fa04442da823f0022512ca9b808b02ba0bac6cf89e913d651fc3a38f5312fa073c284872d21290dce01a881f006a0dccb8d87ab1f1d0dce00980351b2a022c043800b000a18642bd82eb0322367c3a3815d2b6e27a4b498f53061f1b5c7064191806a002c00285550c3215ec6cf8d54810f00d42e5913102120f1c2bd9175020607449388b91010e4472009c03500264a940464013806a06441958f5900260eec23141918322067c01a830f0a9a2ac2187c19f05d600d4005800527a20c3c5af906316b90c3e0c8819f006a0ce441d419183220c3c01a41918656110c0cf8035001600142bd944d03223d64adb8da314790d4e21b832b103e0f14391846306fe2f445c6419f806a039e429881f033e09ba058c32b107220d420587711f62586c3b0913f0d0a3d644118737172a02d414880b11b9100d600c803501ce0d4c00240358af600d400c86310aaa068c1aa861906d339740f4cc5b125620e40f4883486a718c42aa86190af620ac4f08d2d18b624ac63f8db70bc2178c28f83af117a0d6461f43418c62316c495883918fe4d4c2f1819910d507a663f85e10bc6066428f886a834715ec01a8f2f003218c42aa85d9034615ec30c83530b0212341b9913f2d1e0da41a083d703d2406ca094373803220d43b88a912d7e) (ReplayFast.packedGroup 6 0x197c332828716c60a243da9653197a247a144c66504060e7412584432ca64ae449142878016183c5a4426396be0bc45a9824b0916080c1ce87510f924ae44dc421f8f4a392a105c20b041f0004597420b963e083c565800b1692183c105420f963e2d7c0058b49106207349c78af915c60bc4307882b0e5e4f444f489eb09a6152c7a9897d0cce4bec4ca863305961e5a105c6a716bd079e5a98001165e3f1479d818307a22b8c77b8af8837b01ac47c40db8122209406d9057264e4aac89d901d01a904de4ec897d139e316c500412b9072110cb47832b2d7e102c6bd833502561824307803b001e15a44128157171a36247e1859b0902543c0a980b32a7904ae09b812b000904de221968f2d7e35ec09b8157801e060c2e683c7133504de41a81370f0a3b0c5654137a29e3b02036c02d003220ac4f389011af60cd4032806d08ae001409588390816115c4118087062a0cac52480a9121104ae00c8835000204dc095814902970714760414985d2228441589eb12fa279c480808500060c6419f8e4f019904ae9a9878b16b9021641589e1125620e420a8c7f05d20e6c45e858b0bc60d6404240879b1224e2036c33508ae006401685510fde15a4072800500da20e441a8db70816183c41589e1125617842f1851f029e0ba414388bd08120d640b780859aa60c6c0ab406d8ad2232c0024065803200b40008ba500ca1fcc3f787f700b226a42b49213000a232cb96968e80cb006401683350002359c5d2838700b2019431580e11e8616fc71c810108f603a43048fa7094e04bc38280851f390196000802d0032016403289f513e624044718cb310561824080859701723acc19f8b0d18de2c1a032c001005a006402c83351af65a3c55f8823038e3b04304860f0b2e165401d91e3121e173a02cc00f15862c149f4937c809b196c2df90511271010630e82b0805b013402c803b00322c7c0008b170082171c58c84b701c21734560802d00ca39946d28b030fca03fc1958b210f0a168c39083c5176101965608b1f14360cd44b488e3122627d46ad901b106a2c8407f8b031eba0c5c9b9903f05121b1c136855f1cc50166026801900022c5c02085c7163203842e68ac1163e156c8308c750c9a346c5c988e3037a27d463f886a809b000458b80410b8e2c6407085cd005a2c7c19a800b10a600142ad9061010e258458e87011022207c0a48b0307b60c5c02c925b164101060168001162e2c7c0368ad9009a002c27e8005163a080c020806513063534830819b163101064298813070e13f458e8b1f103632743cc862b1096102c04385671b2a01045814087963e002c0028b190ab612dc99c80e71605013658f812b000a146c0268e87163101360368b1f0032013409580050a36079c4118ad90dd6000458b83350ace021c81c8b030656052c15a41e78c622c7c78e8b20825701b458f801915b21bac026802d00022c5c19a8569104a021c5818b8d0ce203fc59087850e422c64099814b1a0638e4a5a848102562c72099c99113e6379207fc32b012220942b49039255604a483a91690582018a043cb1f00322b6401687b100022c5c19a8087041602a638092be810f2b6458f822f071600645908e69221a18ac07089990b7e244c3d6406d805a000458b8b1f14361c1c70a8ef3174a2b04581831700da00ec2b480870c12040458c835b11fa0fd2043c001162e00b43838e1500da00ec2b48ba5163e0cd404380a906ea0c142ca40879606000458b87071de62b0450d80ff010d02a60008b17160600b43838ef315822c7c50d8085010f2c641ad8e5c810b128c2b487071de6012c0808edd104a0ccc395830500c6079c1f986ad060e087416d827680db000458b802d0e0e38545d28b0300323bcc56083350c1e18c43268ecf16325a3c07f856714b900b658f8a1b164601b4593800b000a146c0168b1d010e14b433987510db236ac10189e913c23d4c495854b1736382c24d84911fbe1dfc3be801e805b2c7c591806d164e002c002851b005a000458b85c7010900b60368b270016146c0028b23163e00b4042c0e124422c62016c06d164e0214005800516462c7c0008b170dc600b459082eb20c500b62518567001600b440d86850ff204cc49940858002087c58b406d9646000458b8b1f066a20c4aa7885d0a9642843718b190ace171c652870515b202a4581831700da16541ba8609175e01d6411807480db553c0008b170946180c395808500d902a66538ca50b8e20c487380a91079082e0768b1c817b208c1074085964245945918b1f143602f43208085163102f63a296bf21e23b642ee89f2810b19ec31586450c86082c7a18e89119e12b436a85610ac609b2018c335105602144f38cb31f5602f46b68ad7040600c20ddc1bb082a3d8a122c8232c4d083e149868283ff10443f08893017215442cb41c388222182018c39d0ce6279c4f08fab12023a2462d93f7067a38ac6db8030833f0f4c4a2419185de1f5a060c09506d902f618b841107123242024c81f283e06e43428daf0526260439b82dd048d00d602489a7223500068aa800080270f9439c4001806a02f40cd800115f2004c5768191017a00d400580050aaa18642bd8afd0182172c952923115de2b54a50822f05e21b9440f95b703721a140cf86bb03ee28a412b87371ab21dc44dc8140833f)))) (q (q (ReplayFast.packedGroup 6 0x8b203ac05d162a00c4585802704be2c4442991551785017601880a9161a58dc1168b0b00562b5c0138abf142e017458385c705c6208c03a862b2c9604ba03ac027157e2c0c0e380a902021824760405d808a1b7c33984b703a61c842a392110ee21e444c18975116224d41008dfd23d2028424689f50a1e34c41cc840b13ba4d9c0ce961b0c1204b4072922680632c340158ad7004e2afc50b805d162a1bac0188b07096e01d45768e49214256242a3893523d2123489f8ea7161d01d6013802b0152017455f8031160e2c3425b8ad70dd6011458a8a1700ea2c443808c271c922c0c5bf81c70a8e31d44ba88b1126a001433480ad23d218245d5407580ba00c45838b1521422c32018c0a90b8e159c01880750b76144c02e8b15161a00c4380802b15ae02a43758b0f065a54b203ac0310e022c4405480270056017408086090ace171c56b8b0d0dd62c5471c84a30e562c3ca368132806302a4013802b00ba040430485c7162a2c344078cab00ea3b744a78c0922aa0f6c42c845b16220fcc01840759956159c2e38e390b320d3c0ad405d80162c243078691015215ec586802b15ae009c55f80450dd600ec3808853194a2c1c9de8e49096e41844b08965129624ec2f091d723d206bc37584b720c22584659867b1ede1c4c812403b80562b5c58686eb00162c243078027157e2c442a58e110b622c1c5818b8905d641c2018c12f220100ae586803b005623b40188b11160e183c8508075000900ae02e8b07161a12dc013804b157e3924581803b0c1202a450b860f0c3a187c002800b0ad22c548508b110e0e00ac1e79725161608b433986dd104241e490887212e461e440fb886f1f56238c34e85ab0eba03c41bc402b961a002c58a90a11622009c55f8b03038e285c5768f5d01122c2c055892313ce00ac7148828815715a441284d51202238c3e187e9067a0cfc0fb80b913864d542518152811343e420a84130ce61b7490883af10de0bdc102852480bb00ec30480a9004e040201dc0a9004e00ec02e802711da00c45888e49160e43f43e1405d961a01744768b11006239249de910100eb002c58a403187aa02a42e38031195501760548027007700ec07085c700ba01946b383cf15d90176054803b01c2171c5818027157e20ac04489eb1c2a25f48b68b108077009c55f8ec3160500c6383870507aa3ea497c40278152036c57680311606017442c8b1101562c5458692f921422c1c013868500e9009e02e8027101202a406d8aed00622c0c05588590b9a4be45888b150dae2c3c4cd89c50075036e05483210152073458580dd004e1b5c2e68707064e2c4458680e50ce6511c2cc86091e1100c6013803101131c143838b0b04be2c42018c05d004e00c43808b0d1622152c73d8ad70886285c42e800b1612183c41589e913da3d4c43d87db05da280c94782c10eae071417b40319cf62b5c22180270dae017405485cd142e2c2c101925900521d043ae875b214e2c444298b1500622c32013c0a90b9a009c40a405d815217346b98aed1e762b5c0b88b03101e2c34044870116222544587868500ba428403a8b0680bb1c045888ad716062c5413a80eb0c1e20ac39789e908163d4c02e87da81132c3405485cd101e3cec385818301122c540058c9d10362c2431581cb036a2c1a044cb0b0152173440786d71ae62bb40b88b031e762b5c92c875b0eba1d04385818304062c344098387142e00c60448b070ace208c81c8031000a12a41a68bb5120d00c636b860f006102a60008b04804f0f5c2e6880f004e002c42e80db0c1202a414b8b0a81530f5c1e8882b13c2316c659800b162a15a41ec8ad701522c3c586968f0dd604cc070402787b22b5c1e88aed07ae2c0c1348b1100522c2c584860f105627a47a98b111952009c17540db8b9a203c1eb800b0ad205ec2cb885d01b60cbc22940db81b6060a042c82b1a7e0212134c001160a0ca456b85cd1612285c1348ba31c2a2c0c1c383d1162a2bb4097860f1056279c4f0890118b624ac042835b04062c2a1adc1f713865a3a042cee7068a1fa418c85e30bc234b40b9851f01090a5e0008b050b9a2e8c1e88aed1c2a2c541c3832915ae080c37b90530eba1d6c14b8b09025e183c4158ee713ce27843f4831906362404a10892b10ca0d1214bc001160a173470a8b1517460e1c1348b0307a22bb41948ad70dee080c829875b0eba1d04348822d142e15a44108b0d01122c1c695903925560d345da8296869b15a4148828b187a45da194c7071de5097e3488001160a1ec43a886ef161a4be40058b090a5a2e6c4f382eb11c6418412f8b06860b53d4a488384860730842c54235846a10341b542e193b621ec4e78ba906e50b6e5c789db10f6275c5f089d11a1a1b847f0833d256e0c64b6e82370d990b063db887105370a6c22642b5a93a1b3417e81d7274d0ac615f8454855b1ba43ff429b832a1152147caf10ada2ca2069c0d32a110a261ca831713a2343419f89db10f6273c5d493b30e12419c17e809523f10a1e1ca8411191650346bd4263850e098c5b0428784964c7c1438b530a1a0e7494889d11a1a340c1018a2f0eba0cf495b834506320c6c34f817905fa12441e9426396a6098c221860f000a002c5b182e10c322cbc12580ff0116591c143d25916a5098e5a9826316be092c245839d0886) (ReplayFast.packedGroup 6 0x20e4334840b038e0dfc56180e9005e0a3a133c82b1a5a3b044f0878f038a316c0a48445107105660008159165a2ccc3a8800f208a209c4f38e8918620004007904502b22cb459786730db20f1459784d1044a58d400786cd0ee233343158e4b23a90566000800f000a0f1419587fb208a20ac4f388e304ce08e421b835306fe056459442678002003c9f488312b2600046888705001e411442e8d2d0ee24644411868523f606e41334297837e10542274275803615ac4d484810b2a335c2cd424d8e660e2422a423980322dba0adc4e909ca222a055c779131100861918381256250da002c005169e4da458d915515ea4c240028b4f26d22c6c8aa8af5074209345a58239168e0084513861f0c3a056c05589d1139e33c46598c5b0d2e4acca6b841305e61bec1cc91190f1e2d22126d15515ea4da458d8005169e0084513822d87424c24400905d0c3e18744e78cf10e9e316c34b82f729ae104c1164239a2aa2bd411c809f26d22c6c0028b4f0042208c342824d171a2c247c4828713fd0936342882322aa2bd411c809f004220c4002936910b62d3c58d83a1144e1dc41348b4d049a2e346788f890d2d09a63b086850e6e1cd479382cc846f1a3499941dd8a8e46da003c23703ba001c2814267ab861cd212bc41329ae19a467384470732153c12b40c18df602666d88cba809f026406040218042013a04fc09f01c909360028d8b169d06d63438dbe80434da458d8005169e3f5c1d08b51144e0084400930920ba27444eb89db0c3e18746598f5317c221ec5a486e7036a4934540854b05fa0bdc46d82c125820b6c15982b4836b00145a7936916360e8440089cf1a9a275c5f089d11a1a41743a093090c3a187c5a58b4d0f3209340da825f80fa0a4439c8e450e6d09365a58b4d0f3200145a7936916360e8440093090c3a187c11c857b144e33345848289081628320dac005169e1b9c9b48b1b0742289c3158e4b1672230490784b70fca1fa42af86d1067a4ed4151888a833b0c6c1e94021836a2d240028b4f0dce4da458d8005169e2744659882b0c3a289c7f588290e9e0c2c47c82a511a6228c47d891704722d240108609208e276c43d89d919fa275c5f08d0d139e19ec2bd83a104be093419e8345063603340e390671b96544c20f819d04cd09365138005169e4da458d89d119663fac41482a511a6228c415861d0e9e0bdc47d860913b621ec4eb8be1139e008433d83a104d20c6418d8209076a544c25886cb1e6a1e1c126829b075d09a611c9369163600145a783a1119a1594782425f84724da458d8005169e0e8418b8fe11d6615944664021800a2d3c36d8da9196a008211cc005169e4da458d9045261108b6116863b075d08b64e889cf1966316c13d88348403207c01b41d38a9248720e5c7a711a100de42b80371c961e84a0a403790ae505c01b40ad8c1216548224021800a2d3c01087fe813f289c0028b4f25b2008404f8b1b039602b440089cf1a9a154446040ad8c6a18e405641cb800a2d3c0108cb8815b20044ed887b0c3e1874330805105e602b41cc406f859601ba056c2b1281d027e04f8b4b039602b43158005169e00844618857169a1d1482e40ad800a2d3c2b380211002273c6a692d90aa202b42d241cb800a2d3c0108801139e353462d89d1196633c404f92d90aa22d2c5138b511c3e394c7f6861311f620a204fc005169e008440089d11966072c04f88230d1a0a4cac087a31d95072e04f840b10461a345a88293036a27444e78cb318b64d5a0dac02102b5027e0028b4f036a2d1c5a486db00421ffc4eb8be113a2340c0d788230d1a072c42887710f32533c5a6822514ea07dc04f41cb836a2d1c5a48b51000a2d3c36d80210ffe273c62d935313ae2f844e88cb3144e4acc7f588690c7a5cb20dac8230d1a006cb54817f258e0aa20d7d6a9035a067e0bf801682b700144008b4e826f118442f412f8a821df43df412d939e316c4eb8be10ef6191c25b8d330da619fc4b9407381aa01cc1f040dd8656034e10383f88177218418b823880df0b1438c871b0d02140428e892d09d500860028b4f00de008456f406f800a04b45a780bb025a03745a3821b000a2d3c0379045070e0c8c1fd8b1b075a2b1c0698f151d4503760028b4f0de600145a7806f208a3cda037c005025a2d3c03780bb96120e5405d406f800a2d3c0378b4d1b16274465980dd026e2b1a06ec12d079a4a8a037c12d064600145a78259168e36ec37989d119662d24339812f16360eb456380dd255e01bc0fb83c9091a284209bc12d000a2d3c1d680ba825f0fec096caf5000a2d3c1d0841c81e3103c1d740eb88e60a7436686cb03ae13cc1ef939911b102b60568b3881b7207c21b832b0f3e4b9c6a881ad060902b625b8b48815700145a786db169102a65a3800b16b5027e198809e81432cd49848b168113279c4f08e8d18b620e4ba3407593b225f409b8ce710d500e66788137007101763738eb480770a8417b403189f62612015c6731a7603bc4b94027942e009c55f802b15ae2c340548031161619cc36f805d162a002c584860f00ea171c5838e49277a12dc83089a5008a00ec731896112ca08a41168d03129624ec388941d0bc2178c6fe91d709da028c0cf40758062017458a800b16122c3458580a900562b5c03a95db15da080c0a88b111b2e)) (q (ReplayFast.packedGroup 6 0x3842e38be880130cac004802f001620942b480910032019c83a812923da3d6403180ff02d64da442e954f259215cc871840b002245544028cc51e0e43e46914067805e2094004832b01ce0eec1e083c7027e362403392c900c613ba033c02f0656209400485690ff2046c07383c1078e0eec09f8d890696038400580670032058c059838503de05ac24082750486166430482cf05ba202c4068f29069104fe07383bb005e046c1e3832b104a00242b487f900160064048840b0866004409f816323c60d2c070815504ea129c9aa413f8016006410e92f50c12038409f411b81ce00bc1958825001215a43fc886702361a1c344816b104a53cc4c3825a823700bc0058009065620942b487f901ce219c343868902d60064048840b086617dc00889e1122a4bd2073c067065600bc41280090ad21fe407385c719561daca1385991a82018c08d8485140e14cc4aa91970802161208dc009005e0244b7c93b708660a62073c009005e0cac41285690ff2019c07386890d0e085c4cd9633023620440ab858d02a5055e01780090ad2002c2cd862526d2455442e8c031c6a3f2208dc6870d12085cb19800b01c219c400c85690dae1c0430181852d7e166c7be89f50c1240ec744811a82ab182409fd1cf02b9039e033802f0656209400485690ff2024410b80e7081652e40f7868f1f72197409f872681cf00bc00580e101160296ac5801880cf00bc005801900120f14033840b014a32ac2fb89e1122a019c004802f104a0244a979600814b1c14383872680cf58d41e2802f0656209400485690ff202441aa816706fe53cc0b58687090a1014b7c8157016500be195802f103e10dc07383c52c6a39441bf806700db081ca794067800a00bc40f8339086e0cac07383c506fe03a40048e5120ea01b491e80670c1e20ac4f380a513d5039e0aa80e7005e10dc19c832b205606340ac94c7199206a461182d504850556073802f067240ac0aa8159831a10220aac02f086e0caca6381331991039e01784370672207c19580e702aa09ccb548293148205fc7898cc9017b44a405e4155801200bc40f832b01ce41d421b833901ca26a40958f592a0e3624a3040e7805e207c21b80090656039c4d4815502b2043c240942682b303940ac966b01661204a624159903e308c96494f31fc607020aac02f103e002419589a901ca10dc19c8cc906fe0f1c6c480871f86166c40584811e5a212c0b292e681cf00bc40f80e7086e05541208dc902fe06ac00b4155805e207c073843706720024195813309a2531c1e38d8902aa3f0c08a4155987206c4666413383d6081c611412b81ca173455240b1ae5a5afa017d369005d02360be81811f8501b62b3832b104641d481c810e805f001400c8009005e01b4233954f10ba183c8718ec32af901b60178019000a00241aa806d030618c4002801901163e5c4f989770c1e20d4a55808d1fb619a2046c0050c1e006477589e113d6316c4be901b163e393c56540158dbe0052036c00900da206434687f3011a3c2c05885cd009604ac608859a82570024411832b20ea035cb19913b286e0c1c383857504f902c60048f0b078a203440582d2811b0024411832b20ea00bc253406d805e0024411832b20ea1d0482b882913c2316c03684a7172d01b60048823065641d400c80672e5a20e44d4815f08161ca41fc402f80120c240178019000a18c446596be805f006400286310c1e1c04004806d04b20f14655802f005a20ac4f08ec118b617dc222812a80db00143078009011a171c76787011aca006400286310c1e002432e806d016102368aa808c820727d44fc80a591c625f450e8f76811b006400286310c1e0024380865d08ae00bc0168ecf025500be57c80b11856223a010c0190c1e18c41a440158a1604ca004c00f0002040c00c8009011a00540ac8af0802b055400780151046002414e802f06560eec23480211f7217bc052415980022cbc1ff8a1f000a41141334155878e040c046800f002a208c004829d00022ca40178adb000a0caca1b80e9020a48f434587f9090e11fc0aa92ab2e8644fc39a8b2d2c8e08843a09259263a2bc20aac001165e0064599877b03d90236000800f0012040c00c83ff1ef600141aa904506d1002600a8823000200bc0468b17078237e41fd800902b23a0a046c4430206006400a802f00022b6c50f800f000a41149f4915515e20e7441589e113da316c495887b010a02340fb96e51666270c59641038002003c0178339086e41140738b33105627b443d81030b3e0234147974e811b000458b8adb00522cb404696548207003c822882b00022ca400780e7166641149688004802b00bc0008adb02060ce458b801501ce2cca00ac00f00022cc400287450eee27a47a98015165d040e017800f02aa07a400c8001208a4fa4000844302063b0c56141e980320004598800f162e0f0438e904527d2089481d8b332e9a1b5c9c28b2e82ab003c017800100320ffc7bd8b3115b6287c0029045099a05540a48b7682ab00041aa81e9162e278494a815c829320ac1ce89e11a5a316c495878b0292178c2f0808505d2055427481f907bd0a762bc91ec85372c5c56d8b330b622b0a0acd0390d162552017c0011a2205640079045143e2c5c00283c50656039c597801927d2099c41589e713c227ac4718c5b12fa) (q (ReplayFast.packedGroup 6 0x166400b833300060024412860313360fcc10e89a922aa3294aff845b05a21ab413b83da80c7171c2b38b82802f171c2b38017014e59ac6004017811a159c26a88250352005c0d68c0c80bf45ac00c40218006008202dcabb148e2b72026cb1d16461bbc5cd40498b8e159c4a38598805f32cc08b4003805e00046888003005e0004026805f03362ccc00790451046002441589e91ea601245978b2d0ea21b6403183872b62172c2018e0d0ee22f640918df100b5018e000802f00060134004805f00922cb45978027001e0014822882b13d23d4c0cd8b3313ce3a243a885151f5638dc0a886d90b862c5c50f8063063a0c7c033840f06c20e6c69d846d0065019e41589ed10f6077c9d881bf038a12541d74063805e003c0028001208a20ac4f5897d13d23d4c4f38e891d1a000c026805f03362ccc2cf8b17143e002401382350092018c59686730ea2233c28a85610ac60e6c13688ab06de45b407d4003805e0004026805f03362ccc2cf8b17143e003c0029045104600240138af1062e20ac1c4927713ce27a44f089eb13da3b9c7468e891ea624ac4be887b165e08d40318067081601dc315862f10a20e6c1d7877111a622f41ac800301120c0c3718d4e8113233c2f381db08ee0f4a001ce8d07120c5c0018563012a233c8e886730d8208bca4e820880ef01dc2b1829e80ef0e2404480772126071c2a48543049901de03b80cc811307140b9866b08aa178c2a187bb0f7a1f942b0826d0d9901de44f88a1073221c42a1866b088e0502033cb1715e20e245349341009e419c066908701f5018e4bf840f03bd017e000802f162e287c0078005208a00240138f7b028a2ca48aa8af1062e20ac1c4927713ce27847738e8d119e24ac9cc81db0bc6178404b841b06b10136000802f162e003c8228009004e00649f48ee8805f00bc03180e52d5215a40a781af013e154402f804d028a455403384310032022403b887481131d0425e4077803205143b884e30bd2252c8774067ad5205fc05e4063904640e4031806702be05ac31388232072018c03380a70e56129c2cd406780c6208c1f6907480c7208c81c804d005e00240409075064a018c15b800d00ce128c89d93690ede088c0c4879d0f9a1f3c3e58597049220449468d2080cf019c2cd4063904600bc026808120ea40e4044809300ee018c2cd407780ee44ea031c0630c4d024e4119039005e01340408063011241d419294410b9a558434588230e7a304423e859480c7018c5da4089831200bc0268081011211f4a1f4089904600bc026808120ea1a2c758405f809a00bc41180090ace40e4a04805f0112057c04040898ace171c6a0868b094611f423d8b8527c617042de817b0626041c29b865a8103208c040405f80be44ea040c3331d3a0aaa02fd4091046159c81c85c7005e0a2c02f85951f86020403bc7f5066611f4b0f405f805e5024145882300be4b241998bb50c4d017e01785670516208c81c83ed00be189a026c04d07d600bcb0d80e5104626a47ac80e71e96171c0a2802f2c3601340318005104626a4004907501ce04ac03b867101ca3d640138093016e350c453844308ca006404480a515e6563c59e8b3b0f6223b405740a581e60d7455e40898b8e022400240938b8e0514017961b009a018c00288231352002483a80e7025619c404980e51eb20a2c07481190362063c42880a50113183c04440a58032002401380ed0ab6169c0528e5f12ca25a418e836106ae104420b96af17c222ec0928b1d0dba1d9a076cb19139a040c6bd40e7ab3e0132044c019028a0024002802708860fec04487b111da039c57988af12c635da073c317014a2cf459d80af81da2b72052c55b01fa169a044cd231e0e0c5c462407787de0132031c2910516208c0488f4500c6004429792f500ee0fdca47404d805e586c411804d00be1fd4772833280bf208c83a816b18390136017961b1046013402f8081a0ea029c1fc405f80be0134017961b01ca208c3fa832506661cfc23e80678b2a17340c4944080bf0134017818d22760adcb0d88230e6e45549b487f50d16029c453404d80be0634026405f805e586c07288230b3602bc2c8404d805e586c072882322760134155974314da189c2cd404d805e208cb0d80e50d0a189c2c8859a805f0f9c411802f009a0a4c3419369009a1d0441190390ace0a4c346801b22aa00bc205912900ce56043d1805f193a06e490b4067828a0292026c823009a0f8c83a404da6d203948aa802f000a102c00483330e560aac033804d087613e42978c9d0101019e07282ab0e560ccc9b49155005e00142058009009a10ec0338853108a02063078027010202e4b1980d5016630345778af3218a22bc2448abc810319c40728027016e03a41a5808102321734483848d01122be46e98af681133e7c0164067809a019c4118439011102ce93b802c8113013421d806706664da4072915500120f9439c9129001a035c0958119016d01369b48009144a03948aa802f081602cc04485c71fe20132044c005028a022462840b3825640ac0ac4067a6d200bc20580090ee2019c21d8019000a183c4ff406794824e7a017d369104615a481c80910016102c0048a2508824e7c0178d830c0a13dc09580910012040432c402f8016006441185690c12018c006882b050a27842f68c5b1072) (ReplayFast.packedGroup 6 0x1a4402c8405003a1b6402d800505d62e6a00ec01500120074212405b802e1a44001906c80b3000c00b869120da005c245800305d600d47b08009002a009c02c8b410b1e2b9c21784ab1d2a03cc005800523ea265a02cc0350006005c7b08009002a009c3b287b915b900d602c87fb0472005c01a8b5f0dde002c00a800305d611bc59e4059802a089c00b800316ba00d45af874305d62cf4004802708225afc6358ef113ee2b2c5718f53061e3bca01ac00316ba005c3a480150012009c1138021200e0062010c015167a005c34880030012002c0028853086a183c0f340178886005400487fb002e08e40058021006a2d4c59e820b09fa173421a40358ff6005c11c800b000a00540018035167601360458f97009725848304035806a005422187fb002e08e442981a70042002c002800909fa1734024855b0b3a1f0a024c0150886214c0d3800b14a23afc7bb40358ff6005c11c800b000a00540018035167e2f1c5a040358ff6005c11c800b000a00540708009004e183c4b59221085d008600080210ff6005c11c820f1666005400590c3208a4752010c4430ff6005c11c820f002a002c7bd8005000600240138853208a069c0008b2d165255a44b58ac32e0e2b6c29c86eb25b9005e00480270822110c02689f513e627ec4808e8d11c63a24659887b0092017c00b8021062e20ac1c4939b27f6441c3d793b30176182460582330ed208240ff81cb23490086001808b0012009c2088443002a2be457984a1271e2b54a5092491799005e2218009004e01344fa88e30092017c001808b039a3a2400a804b2b4a2dfc01082eb27a217ac07080168043002400180490116110c02689f511c6017c0e6804b2b4a0c9400a802100b2110c004804d13ea238c024805f0006022c0e68015000a00d421a8b3c806b3a240048003039a238c4188015004e016c83094bf0069016e47186eb00b5017e0008015001e3dec1ff963a8093110c810804c806b002400a8003004e0c940e68021006a56942f58c6b00923ad45654059904a15a404887f909aa04643438ecc809b002400a800301c25a3a024cb55039a2b32010c0df1932051a00bc8e31d1a10443e18bc10fd22aec5e68aca802b000c0048027002e0084024819b0032022c02c85670b8e013400a8b1d295655fc570841107221b5c1d989ef195618240f28af6802b0084024819b003200240268015002e455404140158042000c024819b00320054b63804d00b2005c04580092a6e009c3c2822f0dbe2c84b5e850b0722242c4f98371225e588a00ac04d00b2000c00b80490116066c00c80212a6e017c0328b21002a2b62032c0490006005c0458009033600644d9802680bf012402680590b8e159c0018017011600240cd80190042020cb5783b30c12511c080404d80b2012442c8049002e00248a082e28093000c01080170012009c02f800b000a01245aa8b5715c201dc5a940498006005ca9b80490042122c045850b136e264402f800b000a4da41758009004e122c0459537009a3834a15889b1fe5017e0018017011601249b480212a6e002401380191b0a122c1af4049a6d2000c1758021002e0024013800116662cbc56d8b2d162e0c443b24021802e000c02c85c700ca1014002804907aa3ea40104049802e01940018405000a0bac04580492b8a062c00e404980ca005c0018405000a017c045902513d23d4c0248afb15f23f7c57e404993da21ec4f489a11ea6005c02c8065000610140028021103e0bac04585c72a6e0024013832518ca013402486d728561c6484a827f0726071c227840b184606aca01406580be005c02c80030116171c2b395370012009c47683291e3e066c7ae8afb295e00647a3806707664f34002860909c620948fe860480bf01642e3805f11da0ca40cd806480bf016400b80030116171c1758405000a02241ea8fa900bd022600b8003080a001417580590012009c18b83350116171c2b39537005a20a41c489e900ce4c947a989a1017216642cb8627030e012425395c51e760f6400e847b029a073c7a1831304d609c438c8841108a59da02cc0011a222c5c00b800f000a0164031c00316660c441758b2d165e003c00286dd1735016600b80030012009c0cd801901163c8a00bc00100b2005c688405980b2018c00b800f00060024044819b0032068c9f48b31165e2b6c29c808d8dd64e12044c00f208a000414d8b2e80b3018c00b800f000600243fd941f00022cc45978af1162e411402c882b047227a40cd8f531fbe2cca03bc7771dfe566a031c5cb246200040048017165e14e456d8d1100022cbc37580032ad22cc40078009004e2c5c498819b00324fa49c240178ace171c00b801b0d0e128c1978d410b3202e403181cd271e4454380938f039a1824313800b0032266c1eb808880c7005c25186870ace171c6a085992882390c4128627065d005e004801700ee507c1908063022601ec0d884c3276d01de00b85c7001201dc71c8edd129e044a03bc0170d1201dc1098bef0ace135441281f50b8e00249c7824700fa01e4261865b1e8501de03b913a8113002401380b305cd01de2b380170012171c6a08edd129e492c0894067801200642e385670006009c03389ef0059019ea57916a802f171c2b380632c66165c0c680632c6642ac031922d0ace58cc02585c70b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x71c0ef403fa0ae1d0402f804b0f3200fc034806500d901a601f874100be012c034806d9b4e2e045858e07161901a601f874100961e6400580050656333421b862b1052279c4718cf110020e1c1bf80e9217e2cec7038b3c807f00040258b590f621e6402f9057001642d40028741204a279c48089ed10f601a401f867316c101a6000816f001600142ad8b4300ca01a2033c001162615842b185550fd228ec221806680d3000458985610ac615543f48a3b08864554033caff16f63bdc3d7876d03fa0814031c1c70b1642c201fc00100161d0485a90570f3239fc031803f00cb33340858e4a80c700043a0800b000a40944f388e3168623dc6d28b60807f00fc589405f8002017c6cb8b2480bf002c6cb851b00963dc458e405b80024e74589881d1649012e02583e50f321d8440d82370d0a016c8fd86bb0e0645548a2405b90361e643b086850e6a002cb73852f289501360ef934b1d81012e3b08614806f00040058cb3216a20aa01ac60f1da500be01789d0805b00047448cf10ffe2ee2013c021086e0cac40f800b004e01e4016838504820b5401b83f8805b009c0108437103e002c06e82d505b20a342688ccd070e00b40879271171a16d42408035015a0126640815c806b000401080270016207c21b80dd005a54dc16c8ccd021218ac13f800516ce30b45b08ad1216a40947cb89e912ee268438c877316d640447278b24805b009c005881f086e037416c804a804f0004195881f086e009c005806d005a07cc3fc804d04fe04cc010804916b230b4574803510521dc44f38ccd1f56392c034962b15590126195800b086e009c40f806d026613441c3802100910166000954c809b10dc0b383c327fe33343b883870656002c40f802d04fe008401a80498116417201ac00116ce4d345ac4027804210dc195881f00160e1401a823d29e6009c0d5803791d605fc0b64027903e0cac21b802106fe0edc9308385047a4b8413286ab006e53d472580db004e196201bd261065610dc1bf83c3070e00841aa8ccd0ee21e7c008818f011620a44f38cf110020004005800510622d9c5ac8c2d16c22c9485a8ad110524d340e389e903be268416286c9047500d6000832b086e0dfc1c380210016001401a8b6716b22d8457489250dbe279c7d594b5125d00d663e805f13a1009e29487dc80430cac21b8027070a207c01081eb05aa0fbca794021806a0cac21b881f07f205fc013837f070e0e14112800b00422724930823d035600640b680110ee214dc29a80b50b8a000417d880113a2275c6598be1006e2d945af805d168100de82386f912e22d72010c035004e0cac21b881f07f20e140058049004200dc03e82428093207c0d5403780020cac21b837f103e04dc8e94035865610dc40f83f902fe009c1c2800b180600d402480370486392c00d8021236201ec0b0904a806f207c01b8027006a05fc601814f065610dc1bf8385001601f403c82dd059e05b4666862b18d21b5c26191550002002c00283e11d4a41144158f3713c20d1c59a4049865610dc1c2804904860b74025c987199901261958437103e0fe41c2800b0d12078c01081ad23621ada01ac00102fe300c0a7832b086e0dfc1c2881f001627241db86ab0786498411e82610d7a123401a804901ca175404340498016001441890451f7e20ac4f389e112ae24ac2c090c30bc500d67259271199a17143cf8ce0804f10dc195881f0016034c01384370656207c005803505b233344c3810f0b721a1c5c64035a9e60a5403081a8804f10dc195881f001600b41468026805b3c4c010402780020cac0058437026613440138ccd04de00b408880110f3e04da016c32b001610dc09984d1070e0754074802d100227444e78cb31a9a4dac074800b143a0012016c0010016001451d8b67168642d447b855b217e2584471894b1f2e178c2f0874f0e2a25347f680a302b5009e000832b001610dc09984d1070e03a4002862b0362392c08a83bf0772009c5a190b51056279c47190be804f002c0028801139e353485f8b1915e629449844021833e0fe200ec0d1016d00660008cd0802f0a442198be4802b35c4002400f80160012004c9c11639000e31d921080034da4000800f0059000600b8001001200540018027003223b442c83fb15f62be45788ad50cf605c444e87e91059006600795ba802f003cadd801707f600540019574802f0054001881f10aa109c975400f8002005401a8b29003a000c00b8691011600d45988021001e00547b08049003246441ff90450575012600a800f1ef600240139005208a5cec5784021806a005c22180030012008400c80012d3d008601a8049006a003c00280170d22000c00e804d0041007601a800f000a005c348801d12da018a024c01500022ca201ac0170d22110c00a800300121fec01a808b01c2012c0248ec915ba08e436f9259001600145798a511f2e0c844bb8f768093012c00a80590652000c00b8691011600240138049003210442fb87888097000c00b869100b2022c01a8f610012009c02583290dba12dc02d8019082254a46358acc80b700540708009004e002c002855b105227841b28e628097000c00b803500b6002c002804b0d22017e0458f9680b700d425b80170dba000c7b080150012009c00c841118f654a44fa8e890be101660018017006a) (ReplayFast.packedGroup 6 0x5ee04f80872da201b2069c69101a501760e281bf06f100d60e38ace8043027c3a28094802b01ec9b4801500422bdc01a801315fa1d4403d8da7171500d603d8af900422bdc36d800f00ba022c01a405da6d2017403d40438cf61e1c62740218086004c9b48aef00f6003c0108aed0c1e33e2021c04326d201ec005817390da003a0b8c2df012e0e44053416d8f82141c3e3401f803e1f2209cc13905f105ae18c8dd68297187c0a5406180c209120b4c5d90c4d05962ec865a82c7176427c40058c0a00120b0c5fd0009056e300800482af05ac002415589e200120a9c625000905460b18004829f05a4002414d8be600120a3c64f0009051627a80048287192c002413f89ee001209ec56f000904de2b480048267209400240259042001200fc025003d04be208889282570e7c0fd40db9036036a00ed271003904a63818652813b1b8c09740238046027201ec0d90079048e3728a84823710a4704411587123aca077c823046d023e8de80a480e3207c21c405f91720292021cb7d00f500e69a280a6801700541d08b1f002a0e84081803900162c64195805e8017010c00a83a10dce1ff44e78d4d13ae2f848309255001600143c78e6680bf00541d083a7158242f4081929f022a102c095400b8086005437387fd139e353462d89d717c20e9c0818355096e3fbc8308da5000a1f942af800b01de59846d987a880774a7c0478114807300541d083a7158242f40818387007214cc263832b1bda4a7c03881148073010c01d801507421b9c3fe89cf18b60e9c081805f2cc200e480d86090a362c84b968f8480bf017c0134043802a0e8437383a71582040c315820d223e583479b403b802a0e8437387fd13b225f44eb893b13a20e9c56090bd0496040c591854b023204240e89271007618ac88f85c5162e12b426f804711062324b06866f032e18340e4403b820600541d083a715822c8c08c81090a961b9c3fe89d912fa275c49d90bd070e34dc74981b70c1200ec25686a909be010c73b81430b9216cc8138f650bfe001201dc01507422c8c37387fd13b225f469b90bd04960e9c50d89d71ea624ec74981770076065408c8ac1020604ac091403b8a96072446388c91106011c87584e1094a04f43bf803a82331b9c3fe89d912fa273c6a689d717c22c641068fef24aa47bc69b877f0efa064c2524015802a2bcc08c811a802b040c85e8aef075a2af409482790206089457783ad157a388c373840b06ee04ac2568f1713ae273c5f08c5b0da219c400a843716010056a948afb19260052038c1b30a6601c2095d0bd020608fc08481d124e2388c2e294f9187a3c5cb308c5d000904a608190bd15de0eb455e81238656045208dc103070e167c8628af90b3e3c5c7f789cf01d2316c6a683831b4a102c4578d31266d04662cf90c5044a388c37384b70ffa275c4e78be12d95045e303800481371b9c78b84b7139e353492991b70f1e1e4404d405d8206045c02e80050c1e040c01396610c6234b208bc027295d017657d8aef075a2af471190bd0206002cb3094af022e2bcc02e8c591e2d045e08481d124e21b9c3fe89d7139e2f8462d90331441045608483c30701044e04a814100d9042e3438689021d041e37086cc803b48b400e4001800246ba039c00100e5028600080a0820700045bd4101800216a207fc00111ed03f600090fa81e700040f840ed80022432073c0010ca1038600082c881bf00048f940dd8002358a06dc0011419034e0008c2c81a30004b0540bd80023f9205dc001233d02d6000958c8167000492b40af800246a2056c00107c1029e0008ae8814b000451d40a380022c9204fc00116cd025e0008b12812b00045b540938002216a048c00110bd022600085d4810f00045a140838002175a03ec001166901ee0008afe80f30004568407780021c3a036c00116c101560008b58809700045b8400d8002012c59a8619002608e402a862b0c620014006877125562864507400d8026110c0258055047218c4002862b0ade455403688210d1a08dcba1800d27e101b67c28e7502b101560008b350c32004c11c87110f6201b46bd94d7106a20e463f8b1308160cac03b806b075e23c44d8879300f2015414180010c3228ec4158ec113ce27844f581c712ae25f4568813d253e15b42c08ae915fe22442644079800235ec589832b1072102c0a58a3b10563b044f389eb038e11146ac897d15a2042494f856d070a2ba457f86eb044a095a03bcebf19cd01b60008f2f1669012e0008b35002608e45a188f7006d00fea6b8c7f073100de2a9861910563b044f389e1038e06fc4ab88e318b633642c185a7236635ec63f87a88027000400580050096004c01b803f168642d4743403fa2aa002c002804b00be00dc03489cf1a9a183c01f40699002381c1d08af6807f455400580050096017c00980372612418457940378c1e00045b08bf71e6d004e8aa800100be110c009803f006e27445bd8800806f002c657800480270004009824b00be012c00580050f622d6485a9155006e248401f80678002110c41589e712022bfc5b0867314762c4c5bd83170f5e233c0fe820500ce162c0e290b0807f004c3cc8ccd002e392a009c03f0f32206c005825f10361e647258851007e01a48ee8013007e017c22187990a4e1f74157830c80d3012c000870c80cb)) (q (ReplayFast.packedGroup 6 0x3c019860f009a021c2ad9736809b019411c80d3010600cc3a0800f00aa183c013804d0b92159c40f84d500b60ccc916951706a1016e0ba81b500f6040c63c404d801e183c02d804d02ea06d463c807a809b003c0518079103e159c0f081c700b6183c026881f0f421e7c421891b00210236752966f223d020e04f80650472003c019807d00da19ec8d34065815e01f4418803301a6015404f80a50e82000404180c70146024c010874f0e9a1864381806505720c043f1853b1a5a20ac31d89eb00ba0522032c07d1062000404f806d01f2015404680d50c3204cc4ff840b017a0cac94f94f300f2038c845806481ab015438180ce818f00cc0578083011a027c03e806d01f204f41fd807b088604cc00080c7012e0cac21083bd06fe37b40b38111021e051ca79801102aa03260a8862902c1031e33d80a5018e27cc9fc9353209a105c1c78399075e252447d94a70192279c4f4890122ba233c4d083430992076428140c78c321d343a780a518ce32cc92d94a711f60bdc26280c727f24d4c8268417075d031e11980a513ea27e4744897d1a9e33dc26784cb0b12199c33780c70c7a221a046c09f00da03a403e4083800201b4057807d013e00cc0698055010603e404680d501d3155431890f081ab04f4099832b171a1354343810b02ae41940ad8143028e0344a74408d814e20c404b80bd045e0352041c443014e027c03680af00fa00cc069805501d20d5407c8df900f203ec041901b13f225f430d808d014a08a426288fa810701f42ab855906aa110c052863d0c760b5c041886b27f227d474486eb1c05020e03e8559014a18ec2ab863d05ae18ac2aa81330aa203e46fc80790656108437580450106380c2df85bd1332042c25688e91c8654a403d81830d4503ee33d90f1119e253431e863b13ea26449fc886b0dd6544a07cc08701fe5b0a074c0a7013e01b433d8001015e01f40198097045e03a420c841701f232549c28e030aaa15642ab85530c7626444cc83af0736039c68688951226250c455850303b20fec03d810123a22f4c07d40f980da1bac05340e9814e01b404b822f0002378c1fd810081ab025c05181711bc502be9b480ae819f1a247e840cb8d0e128c35a40af8146034c02a857b106200cc04f80a50e8200843a2874f0e9a03e4304860f0c3e0bf4179830b1146234c47c80af038e032c03d80e900da3d8c05e8259019e029a065c11d0146071c09b88310126027c19a839f01aa02e42cd84a302560cf40fb806d1ec6102c05e80d90266061c0659613259211d2095c1c7120a34344be8921235604ac833841307310356051839f038e027c19f8903120a34345f08cfd124204d46e58455049e094c701806c815f04dc051857b013e0154052807902de01ec036867b015e27d448088cf18c61f841a1833f012e07dc059832b036a08240ea80d502ae049a07cc09f014603e441589e118b601b4057d3f920361044057416f9062028c04f83cd014e01b400086eb0cf61c8404382a7012e02f40b88be281f3027c3a6874f0066455403240cf8e9e1d3417e88a3008a1bac06788b711622f8462d80f881d30474051805b0752096405340658146071c052807b073e3b040ef8d530c7a18ec20980c306f100ce04f9369006601e40cb823901d2029c0b780a3014a01942088413082a1d343a78ebf038e05ec3348ce70c6e1bec1cd804513ce22ac45a896e82f727cc4fc8cb312fa1bec334406581460ea4032416f8066143403c9369014603a405383a9032e027c052874f0c3e0bcc03682390146071c7b181bb08260e6431d853f1a5105264be866e81d3065c11c803300f24da405187e901a6015404f80a50e8200843a7874d0e0603a403e93c90c3201ec10d806d0d7a12342c0895318ce255c62d897713ce339c38f93f881d34554069805500424da40cb8093049608e4051803300f2071c3f48315013e1d0403d831706320c6c1cf80970196084410c840901ca1d343a7874500f2071c052816f11f60c2c1da88f908d6372c06b815f124602dc47180e9021e021c07f85a681971c0c04f81b50d6e01b43f686890a563d8c1838301081644ec0af94f28177055c05b4033830a009c0c2835501a60154019807d023a4da405187e9062a027c0528239015e02ec2b385c91d4a0a9c88f81090a6601eca8b803b0ff2029c099860f029102ee043811d030a0d54019807d047202bc069805526d2028c3f4809f014a1d0404980210e9e1d340a582f30196278405d807b06320c6c0c588e313ea05ea05dc3cd242a085441580e505a6182435980ba830b025c18b81948067065c11c803326d2028c3f4809f014a1d3c30c819b06320c6c41589e713c227ac4ab8c5b12fa5bbca6b818519ce104c24b419b8c3208e404f807b00da00040cd80bd13fd066e2b68ecf2b45065e0c98195a2aa01ea0c9c317004e025a065cc5b19b200fa019c0ff010e4da4051809f014a1d3c3a6814b11f60cec17e88a500660c5c04b8037004e08e2019c619029604740528193012e0c7c01980cb095e35e20c9c619013e009c11c8ecf1b361e2c01f418b810e027c0528feb11f6483c1da4189800234b20c3c13723c6166c25182ff02ad05360ab814d0d0e1fe20c2d3f900d9051e0a381430021060e1c383a3222201e20c0c07b012e040c759417d813e01b400081a52da1) (q (ReplayFast.packedGroup 6 0xcc03d81931cfe156c0438fab0f6202940368ea1014e00bc05180671dce016c10281fd00c601e2017c04d001d00ae00480b5005600240178054807b0394411832b01f2229c964913b031a03ec002813f028a00f2017c6dd00d900ae9b480930012028c11c807b00aa029402480ff010e01b4339802b13ea27cc4fd8e89196621ecb08802f052e0ebc2098791279642da015c6730f624d4ca6b8d7b18fe011401f839b24b220a482988f313ce27b410281fd05ea3a2443d802b08aa12e4279805d02aa157c30e8e7e80934da40498009047201ec02a800300da0124019809f0002016441490530e962fe49a689e713c207f47448c5b0afe0a0480d4049814601ec052857b104601244fa89f313f624047468cb310f64accaae8feb10560cec304860f114a061c07c8573012e02f40c09067009d01262b387b1014608e49a994d7009249644149053014e279c4f682051d1221ec2bf839911e60bd46e5844d038e102c05e827900f1012641180a3047202943ae875b008a18ac31880f902b6045c3048153027e20ac89d833313ce27b49648e8910f6102c2bf817a808b1d6c3ae874129ae4d4cb698835007e01741d7877105e600bc07189ed0a7621ec08f402fa56655747f582f68023413413d8835106e18ec04140098012012c0b9801116a600245ab804b16b657b467d8b8f139e316c41a81a113a232cc92689d71ea64d4c7f581d31d2e00969318140801300445a980090026022c41489e719e25462004c01116a600243078f92801300449b48b1d16b61ec45a98af71456000c09b80252a8e2cec034822d261241740a58e1f13a2276c022861d050e1d0444482a30ee2343443d8b0b1c520d1407780f701f20ccc00480b9024d009658e8b530dce2d6c768802f0c120a1c012816b161501165ad8b53139e316c9a989d119663fac44a8a2b29562d540ae808b106a20dc02092450c7a01bc74b40118022003c022860f1dfa2d7c0098048808b004400786db10d90046008804b0ffe274465996030022012c3ff89d11a06357c4e78c5b13ae2f8407086731c560114aa794d719664acc7f58868808b004478380e100961ffc4e78c5b13ae2f844e88d031abe2ea465992b31fd64a9c0c58e1d25f201140ca8120808b012c3ff89cf18b618f4b5f8823065620e44ec897d19fa37e4abe89dd2392182430780450236061a008d36900222be45b180c517ee2c7c51787ff03463b444e889cf13b233c4131861f050e32cc62d897d0fd62b8c58692b329ae102c209832b253e29e453e8aca80234da4001857b0db61ffc4e88d031966357c02b8b01164e3fac0d1882b1c021824307882301f204dc002815b027e0514199807f028e00446a881b32d5202da03fc8230ae60a4458a83f908160a2202bc6db0ffe273c62d89d717c22744659805715de4acca6b8ebd0315015e36d87ff139e316c4eb8be113a232cc959807f0316015ca6b81951631015e03f857b0ace015a03fc6db1d79015e36d87ff13a232cc3398d0325664b9402b8949061623c417e88a3139e2ea462d89d717c2062c70e82f30afe38ac4a58d0d0c7a535c88c883920362c8458187710816066414188232e5a0cac0cf807f033a2b6407c8017259205640c3419f96060cac411894d033e055407c846b114e1a820d1c75b0c3a3b4a0cec5610c1e13b42f2407f8fd201fc0ce8c62833f183c1a0419d840622448e2883f08e20ed20b5c18701f215ca062ca2f2a8a2cf440089d1139e33c46598d0d18b63fb4aae92b318fe0bcc0b58d4d18b6394c936402f805e1ffa054d0990fb1000e054805500060254062807c8337037c0c988cc832f081495c40a9800602a45788b2d16662a24ae640dd8c222fb2001d3690006028c03e800d00660154614806c806f08e407f8037010d000e05480031a22002a001c0a915e22cb46dd89d119663fac95989cf18b6343467886f3143e03740098b372aba0bdc6888b171052535c3f5940508260ebc0018b2e8153067400580d3033e559457b8197074e2b245a98bf7089602a46fc819a833f18647b8419d833a559465c419d8c324d620cdcb3b2a8e168486b88350d861afca1841978c320cdc68e881680e701e41cf8072832b1924a28953082d705ac3d341799da205e478240f982a2415c07c418b8ce638ac43440d58a9603520c3c13d028e03ea0a7c13f022d03ee07d815b029e004201cca2d0071046e08d8ae6830b0bdc18580f1075e23541b5822b041104463178110807b00f432c417b8c7605ea0c1cb192da22c7a0bdc05d089d05d63c0803e811f023c5094171817a20da0b7c3ab0559059e125807682ab0c640ce4149838a38ea0a1c7531bfd04e64fa8cf11a4904d68c48aee81f303e40a792aa825700148a3815a811302242cb40cd8c624462027c04f0199044631983ae81e3103407841018742276c43d9341051103ee0a2816081f3054407b909d02ad03de012813f0d161cd2076d55d17325072074c58b24f60f4a071cfeb0c3e48ea057c1370196033c05740d981ee03d407340bf814a0e6407380bf05e5035631e863b10661f1c1509263037a04e2069d3690205031e37286e1014d02de45380b6815f04cc0ab815a8107105c1cc4073a6d2028a032c0d900e65a2a019c0330041016e076911e80674da4019404d8ab608040434033813e01b433d80650472) (ReplayFast.packedGroup 6 0x7619585671eb1005e1b180268027000c67d400d8072000406383f10ef633ec4eb89cf22323d4c62d863d0c76009443540039002273c62d89d71ea61b84001400580c244ea001c0d51ed1000600280d3003e004c01b80010026021c036823900f6001400193690166028c053802b0021000e08e8001002603fc043806d047201ec052800501a6000c02a857b0ce61b7425b80ed02fa1c843b893690166028c05386230296005c00689f513e624044718e8919664acc6d28d3b06760bcc3f4855f0f4e075c45291c0801b001406988392e5a102c01e4007832a026a000c013006e00c4009823900f6001406980011bf202cc0518093014e0074003800c800308e41c3802f00fa18646fc80a3001a00cc00083b308160972018c01300f600140698003006200de03d8073000900c61c3911f1d4a14cc017816503660972017d11f070e051c6fc80b31bda029a009c00526d2002a002c02f000a004c019809f002a064c007806d0cf600c4043855b25a900c60028013005e4da401980150326003c01880790146029441493250c1e071c4f589ed01863b9c0ef897d10f611546ea82bf0a4219a42a2825480630014009802f013e01b433d8033002a064c00791a7264a01f405c85670b921bfc9258168805f00146f4800e803f004c013401d80da029404f8033000219ec41489e913c2268462d97270d921c5c6db901b27f20b1427485db073605542ef4011806e01f2002c005002208e4036807d0c324da4051800d1056027c019800113d219ec8b58d2d134204cc31580ff0e2e04f427180c9022d0046002801122ae32e2008c7b1003e00149b48691255a20044ed887b139e316c4e88d0d19662bc450f8b2f162e02844148feb26a608b4a3c94d70c3a0e64444889f00a20a8c0e389ac800b007c00280a500f608e40368011014e4da40518093005e025c0188087003a021c41182690f361e7425b80d10c4603e4b54803c80630cac2b3804b1eb218c43078188805f08bc0e1401180da08e49b48011010e00ae015801d813e00cc81096d08023024c03682390ace001c04f8033000219ec414916b13d2278409989a118b61c5c80d817109c618ac195811702c213540a640078e061d84065802e800b007c3d8800526d2001c5b18a3f16022c9c575816f0dd23b444e889d7139e187c307861d196634345f08d4d1fae20a40088b45003a2da4a8988fb096e010c79a8399045218e43d38da4803b20a451f80930d221ec4388826911121dc41728d3280232c9c4e88cb31052273c5d489d717c234345b18aeb0dd228fc348804b162a0c5c3d7813b05c207e444480430309001e9b48005003e001c40089cf18b600c400e94d7009a00449a994790dd20d9c45685f7082201046a68a33167e12dc31b81dc809b28bc57c822d16b90106b688af3144608b2018c09300620394909972c800f00149b4801f1002159c04989cf18b600c44e78c5b13a232cc6788cb100965a3c047804d000e27446598041139e316c4eb8be10cf61e149fc86e70d9655ac7f59245058e139a026cafb2d7a1fac590404b8656159c0998b8d09aa1a1c0858065017500c641182690ee220d441b862b0c62102c07c814f0101004657296d115b9001e7f58b5d161a4914020801105e5001600f93690126001c0028b0115e6387c3b88fb1104609a2002c007100227446868cb326d2007c381882b105218243078741026602bc09b80cf019600c40ab80050a5e19646a881b3016d00ae3818761009a032c199401d83062c82003d3690126007c381802b16022be45778f170dce27444eb89cf112a2f8462d935328f2535c035838f11ba25240038aed003a37348fd8afa800f2be49a9824b06aa0cac0268afb1f6219eca0d80071c0500ae00f93690af61a443d8804f00562d8c51f8b15164e1b9c78b83171fc205e498489d720ba0a8c30e8be105ee0404444804301e100ae00f93690126013c015801d894600bc2b3801d0e82300c02586311f2e27ccb47401d894600bc19985670e06033c29583072276012c0af8631003a04e4b47402f8666159c38186850ec2208c0548129019e4aac0af80d7021900ae2b3870323f600ac69289cf18b65a3c3158631026600bc601815102a6056a017c6bd03ee0864017404f803e4da4381880113a232cc0278b2706564c2441486090c1e1d0405780cf019604c40a3404f803e4da4049880113a232cc2b3832b009a013c25180530e82300c812804a80a70cac2b38703019e14ac08783072276035c128404f8e0600ac1aa93291002276467e8125139e316c4e8894b0d7a07dc10c802f192618c43078c7f010a01d2026c7030ec23d6406780e4809705440998153025500be0178153227500be07e80b9190500ae2b385c900a63504ae9401f805e012c00480550056003c01780950a5a27ac4be89e91ea6279c4f087510c1e01ec05280030af6007c05192b903fa013404f8193033602ac99285630ac20ed41ef889f022205242a5866a809b024404a800f0a5a27ac4be860f009203fc74940499b2201c48ee821f01b5007e004805500f600ac017809500da007c022cbdb013d007e007860f0ea214b44f38fab13d23d4c4f0892b088619cc15e8a751c6e3a8474485150e22152c0a18491003d00be004802b001e183c02a80030026037c0ae89e713da21ec007860f0026)))) (q (q (ReplayFast.packedGroup 5 0x29403d80a3012a01b43bd8007012e02f409787e1106e27fc2a880b90afa302c304807d00f2488c006400780020384001809500da1dec05a9369014601ec003807d00224f2430c8079105627fc19589e908163d4c94f811305e2029a003c06d0002001c006c001012a42840434007812a00740224003800203849b4800b0006344c3ff89d113ae273c6788cb31ea6316c0478a91000e18f42a586770049001e9b480012d621a5c5914003a6d2002c00080e1000620044e78c5b001a00ac00080e100064da40058801139e316c003800d800200da003c00100060384003801f26d2002c0008801139e316cabd840b1b3618dcb1291650162208c984832b01ca362430480888007001c00080e10006004c12593690016000440089d1139e316c19589d919fa04944be8cb318ce391c374800d15de2bf4578813501324d4c0c8871f19f500369b480ad001620044ec8cfd024a273c62d89d717c227446598355007220a4926877b19f63da43ab840b06fa089408386d30fce05e427387830019004e00080e126d2002c40089d118ce391c9b4800b1002276467e812513a232cc01c8cfb1ed2068440089d11966273c62d80130f060092001c00101c2000c000936900160024689801b223218c4025400380024da400580071002273c62d8d130496038400d8837223206849b4800b1002276467e8125139e316c4e88cb3005e00943c18003163d00be9b4800b000220044ec8cfd024a276c43d897d139e316c4e88cb316be2c8c01a947900a2030200dd36900160024000801d2c49001e1aa801b000d00ae0008d1326d2002c40089cf18b600ec00f4007a6d2002c0008801139e316c4eb893b13a232cc678811d01c2007c003924d00024da46cd863700be45940ba850e803700bc9b4800b0002038400d810926d2002c0008d130ffe27441958cb3007200049b48d130ffe273c62d89d717c23d4c4e88cb300562ae40668837223204f4205862b070a352c2e2402b800200c200dc009223e3a9429985c902120234a8b8ce1003600aa017c11d06aa092c01780328077366c2d091cc8073000482c401f8002007c5a04033800200cc0704037a31a366c5794033800e00046899369001620044e78c5b13a232cc678924d003e191c0198a2f163e551401f850e80674da40058801139e316c0ca81190f0604b200fd369001620044e88cb3249a273c62d8a2316323fac3c194d7003d001e0008d1316be163c0038b40805f4da4005800101c2344c3ff89d1139e32cc62d802f06564a7c205883700634eac8e6402fa23e3a94299832b007500ae0008077222900969268feb003f1bb41d78ceb05ed) (ReplayFast.packedGroup 4 0xf4c07a80110f5e23f45d48d4d0a2e18fc2d6401183ee08240b386b6800f233c8c98923000d003633992068013000c00a80050016025c18b806d000202549b480a3014a040c00780090042027c07988290cf61dcc4f388cf20063a24016856305de353c16180e911dd002e0008d13000600149b4810302e500269b4800101220122002c003002a4da400480a3001a00141c3839f00f24da4000843706560dfc00c810514810016004806d00020254371800d0012002c043806d000202549b480a300060054007800500fa4f1c30889e713d227b44ab8e891ea621ec6da8079086e0cac0088771148211cca4e818f020a004c1bf91a71aa60f0c33f8023014e0bc40b6401388e61f9c18c831b2dba1b2c25d80e680234da40008018801b009c00140058006003c004800b010e156c0368001012a4da405180a5002a10dc00280550ce61d440148ba115522edc4f3890b1322233c95c819700320c6c3b880ea801700240368001012a4da40018091179e0112004c00300124da4005800f001a004406e8b2e8023003400193690016003c370886c801b000c00493690016003c0008b330c22344c7684009a6d2000c0058009000b0cac013881f086e003c83a801701ca09ccb5487a302fe058c0024007a51e0b040bb82f6800700049b480e10006)) (q (ReplayFast.packedGroup 2 0x8c4008809d07360364469851923a20824363949c802307dc02a806d012a1d043ab87590d76004405f848d11aa048c2a08885008e136a003c00b0006005400293690146000404a806d012e0c5c0078009010e156c0068055014a040c92688291056385c3a080210eae1a1417e82f311a612dc003867d0cfe) (q (ReplayFast.packedGroup 1 0x2c04b831700da000404a936901460294081800f0012021c2ad800d000e279c4f489011d1a3e6474488cf1ea61ebc08a8235273219c433e867f096e) (ReplayFast.packedGroup 0 0x22aa002c0368001012a1b8c0018015000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h36 h44 h48 h58 h59 h61 h62 h64 h93 h94 h100 h102 h112 h115 h122 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3897,Z858,Z858⟩,(R u94 (R u93 Z1512 93) 94),Z2325⟩,⟨⟨Z315,Z3352,Z315,Z315⟩,⟨(R (R Z1025 u5 5) u29 29),Z3978,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u65 Z1676 65),(R u57 Z2505 57)⟩,⟨⟨Z503,Z3566,Z503,Z503⟩,⟨Z1196,Z4062,Z1196,Z1196⟩,(R u6 Z1914 6),Z2684⟩,⟨⟨(R u70 Z668 70),Z3764,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1372 u123 123),(R (R Z2138 u44 44) u58 58),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3148 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3918,Z894,Z894⟩,(R u93 Z1561 93),(R u62 Z2346 62)⟩,⟨⟨(R u1 Z383 1),Z3413,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1718,(R Z2567 u58 58)⟩,⟨⟨Z529,Z3615,Z529,Z529⟩,⟨(R Z1237 u29 29),Z4097,(R Z1237 u29 29),(R Z1237 u29 29)⟩,(R u7 Z1976 7),Z2727⟩,⟨⟨(R u7 Z706 7),Z3806,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1388,Z2183,Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3245,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z3938,Z935,Z935⟩,Z1585,Z2394⟩,⟨⟨Z431,Z3446,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4019,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1794 u100 100),Z2598⟩,⟨⟨Z572,Z3661,Z572,Z572⟩,⟨(R Z1293 u58 58),Z4128,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u36 Z2017 36),Z2753⟩,⟨⟨Z751,Z3832,Z751,Z751⟩,Z1408,(R Z2220 u123 123),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3317,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3958,Z979,Z979⟩,(R u94 Z1626 94),(R u48 Z2439 48)⟩,⟨⟨Z468,Z3509,Z468,Z468⟩,⟨Z1158,Z4041,Z1158,Z1158⟩,(R (R u36 Z1825 36) u44 44),Z2652⟩,⟨⟨Z613,Z3718,Z613,Z613⟩,⟨Z1333,(R Z4155 u115 115),Z1333,Z1333⟩,(R u57 Z2081 57),Z2780⟩,⟨⟨Z814,Z3873,Z814,Z814⟩,Z1427,(R Z2297 u61 61),Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3902,Z868,Z868⟩,(R (R u94 Z1533 94) u126 126),Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3982,Z1037,Z1037⟩,(R u65 Z1685 65),(R u121 Z2523 121)⟩,⟨⟨Z510,Z3572,Z510,Z510⟩,⟨Z1204,Z4068,Z1204,Z1204⟩,(R u6 Z1923 6),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3780,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1376,(R (R Z2143 u44 44) u58 58),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3922,Z902,Z902⟩,Z1565,(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,⟨⟨(R u65 Z402 65),Z3424,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u94 (R u70 Z1091 70) 94),(R Z4004 u115 115),(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R Z1744 u102 102),Z2573⟩,⟨⟨Z539,Z3619,Z539,Z539⟩,⟨(R u121 Z1252 121),Z4113,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1993 71),Z2733⟩,⟨⟨(R u71 Z723 71),Z3818,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1392,(R (R Z2194 u44 44) u59 59),(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z188,(R Z3258 u123 123),Z188,Z188⟩,⟨(R Z950 u115 115),Z3942,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1604,Z2401⟩,⟨⟨Z440,Z3471,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4025,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u36 Z1800 36),Z2613⟩,⟨⟨Z577,Z3670,Z577,Z577⟩,⟨Z1303,(R Z4134 u115 115),Z1303,Z1303⟩,(R u48 Z2025 48),(R u62 Z2758 62)⟩,⟨⟨Z760,Z3839,Z760,Z760⟩,Z1412,Z2253,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3321,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z3962,Z986,Z986⟩,Z1638,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z474,Z3515,Z474,Z474⟩,⟨Z1172,Z4045,Z1172,Z1172⟩,Z1869,Z2656⟩,⟨⟨(R u93 Z622 93),Z3724,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1343,Z4161,Z1343,Z1343⟩,(R u121 Z2096 121),(R (R Z2800 u102 102) u126 126)⟩,⟨⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u94 (R u93 Z1458 93) 94),(R Z2302 u61 61),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3100 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3906,Z875,Z875⟩,Z1541,(R u62 Z2335 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u93 Z1045 93),Z3986,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u36 Z1696 36),Z2541⟩,⟨⟨Z519,Z3578,Z519,Z519⟩,⟨Z1213,Z4073,Z1213,Z1213⟩,Z1958,Z2700⟩,⟨⟨(R u7 Z688 7),Z3786,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1380,Z2158,Z2824⟩⟩,⟨⟨⟨Z88,Z3211,Z88,Z88⟩,⟨Z911,(R Z3928 u115 115),Z911,Z911⟩,Z1570,(R u48 Z2385 48)⟩,⟨⟨(R u65 Z409 65),Z3432,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1099 70),Z4008,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u36 Z1749 36),Z2580⟩,⟨⟨(R Z551 u44 44),Z3642,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4118,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u71 Z2000 71),Z2742⟩,⟨⟨(R u71 Z730 71),Z3824,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1398,Z2200,Z2859⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3263 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3946,Z963,Z963⟩,(R (R Z1611 u30 30) u64 64),Z2422⟩,⟨⟨Z448,Z3488,Z448,Z448⟩,⟨(R u71 Z1144 71),Z4029,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1806 36),(R Z2618 u59 59)⟩,⟨⟨Z581,Z3706,Z581,Z581⟩,⟨(R u94 Z1312 94),Z4139,(R u94 Z1312 94),(R u94 Z1312 94)⟩,Z2064,(R u62 Z2764 62)⟩,⟨⟨(R Z789 u112 112),Z3859,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1417,(R (R Z2271 u100 100) u112 112),Z2890⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z996,(R Z3968 u115 115),Z996,Z996⟩,(R u1 Z1649 1),Z2488⟩,⟨⟨Z481,Z3524,Z481,Z481⟩,⟨Z1181,Z4052,Z1181,Z1181⟩,Z1889,Z2660⟩,⟨⟨(R u6 Z635 6),Z3739,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1347 u59 59),(R u121 Z2104 121),Z2806⟩,⟨⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u93 Z1465 93),Z2306,(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3104 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3910,Z884,Z884⟩,Z1553,(R u62 (R u48 Z2341 48) 62)⟩,⟨⟨(R u1 Z376 1),Z3386,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z3994,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u36 Z1704 36),Z2560⟩,⟨⟨Z525,Z3610,Z525,Z525⟩,⟨(R u57 Z1225 57),Z4092,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3792,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1384,(R Z2167 u122 122),Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z3932,Z921,Z921⟩,(R u93 Z1575 93),(R u48 Z2389 48)⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨Z1110,Z4014,Z1110,Z1110⟩,Z1760,(R Z2591 u122 122)⟩,⟨⟨Z557,Z3654,Z557,Z557⟩,⟨Z1277,Z4123,Z1277,Z1277⟩,Z2005,Z2749⟩,⟨⟨(R u48 Z743 48),Z3828,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1404,Z2209,Z2865⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3308,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z974,Z3950,Z974,Z974⟩,(R u94 Z1617 94),(R Z2430 u112 112)⟩,⟨⟨Z457,Z3500,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4035,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R u36 Z1821 36) u44 44),Z2648⟩,⟨⟨Z607,Z3712,Z607,Z607⟩,⟨Z1325,Z4150,Z1325,Z1325⟩,(R u57 Z2074 57),(R u62 Z2768 62)⟩,⟨⟨(R u1 Z798 1),Z3863,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1421,Z2276,Z2906⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3337,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z3972,Z1001,Z1001⟩,Z1661,(R u57 Z2497 57)⟩,⟨⟨Z495,Z3550,Z495,Z495⟩,⟨Z1189,(R Z4057 u115 115),Z1189,Z1189⟩,(R (R Z1900 u69 69) u102 102),(R u36 Z2664 36)⟩,⟨⟨(R u6 Z651 6),Z3760,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1362,Z2112,Z2810⟩,⟨⟨Z847,Z3885,Z847,Z847⟩,(R u93 Z1480 93),Z2317,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3898,Z860,Z860⟩,(R u94 (R u93 Z1513 93) 94),Z2326⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3353,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3979,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨Z504,Z3568,Z504,Z504⟩,⟨Z1198,Z4064,Z1198,Z1198⟩,(R u6 Z1915 6),Z2686⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1373 u123 123),(R (R Z2140 u44 44) u58 58),Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 (R u93 Z3149 93) 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3919,Z896,Z896⟩,(R u93 Z1562 93),(R u62 Z2348 62)⟩,⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4001,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2568⟩,⟨⟨Z532,Z3616,Z532,Z532⟩,⟨(R u121 Z1246 121),Z4098,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨(R u71 Z717 71),Z3811,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1389,Z2188,Z2846⟩⟩,⟨⟨⟨Z141,Z3246,Z141,Z141⟩,⟨(R Z947 u115 115),Z3939,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1587,Z2396⟩,⟨⟨Z433,Z3456,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4021,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1795 u100 100) u115 115),Z2600⟩,⟨⟨Z574,Z3663,Z574,Z574⟩,⟨(R (R Z1294 u30 30) u58 58),Z4129,(R (R Z1294 u30 30) u58 58),(R (R Z1294 u30 30) u58 58)⟩,(R u48 Z2019 48),Z2754⟩,⟨⟨(R u48 Z752 48),Z3833,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1409,(R Z2221 u123 123),Z2882⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3318,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z981,Z3959,Z981,Z981⟩,(R u94 Z1628 94),(R u48 Z2444 48)⟩,⟨⟨Z469,Z3510,Z469,Z469⟩,⟨Z1163,(R Z4042 u115 115),Z1163,Z1163⟩,Z1852,(R u36 Z2653 36)⟩,⟨⟨(R u93 Z616 93),Z3719,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1334,(R Z4157 u115 115),Z1334,Z1334⟩,(R u57 Z2083 57),Z2783⟩,⟨⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u94 (R u93 Z1455 93) 94),(R Z2299 u61 61),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3097,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z869,Z3903,Z869,Z869⟩,Z1534,(R u48 Z2330 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u93 Z1039 93),Z3983,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1687,(R u121 Z2531 121)⟩,⟨⟨Z512,Z3574,Z512,Z512⟩,⟨Z1207,Z4070,Z1207,Z1207⟩,(R u6 Z1924 6),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨(R u70 Z677 70),Z3782,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1377,Z2145,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z3925,Z903,Z903⟩,Z1566,Z2382⟩,⟨⟨(R u65 Z403 65),Z3425,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1093 70),Z4005,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1745 u100 100) u102 102),Z2574⟩,⟨⟨Z548,Z3620,Z548,Z548⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4114,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u71 Z1994 71),Z2736⟩,⟨⟨(R u71 Z726 71),Z3820,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1393,(R (R Z2195 u44 44) u59 59),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3259 u123 123),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z951,Z3943,Z951,Z951⟩,(R Z1608 u30 30),Z2419⟩,⟨⟨Z442,Z3472,Z442,Z442⟩,⟨(R u7 Z1130 7),(R Z4026 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u36 Z1802 36),(R Z2615 u59 59)⟩,⟨⟨Z578,Z3677,Z578,Z578⟩,⟨(R u94 Z1306 94),Z4135,(R u94 Z1306 94),(R u94 Z1306 94)⟩,(R u48 (R u36 Z2028 36) 48),Z2760⟩,⟨⟨Z771,Z3840,Z771,Z771⟩,Z1414,Z2259,Z2886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3323,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z3965,Z987,Z987⟩,Z1640,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z477,Z3517,Z477,Z477⟩,⟨Z1174,Z4047,Z1174,Z1174⟩,(R Z1874 u5 5),(R u36 Z2657 36)⟩,⟨⟨(R u93 Z625 93),Z3733,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨(R Z1344 u59 59),Z4162,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u121 Z2098 121),(R (R Z2803 u102 102) u126 126)⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u94 (R u93 Z1459 93) 94),Z2303,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3101 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3907,Z878,Z878⟩,Z1543,Z2336⟩,⟨⟨Z368,Z3382,Z368,Z368⟩,⟨(R u93 Z1048 93),Z3989,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1698,Z2548⟩,⟨⟨Z521,Z3579,Z521,Z521⟩,⟨Z1215,Z4074,Z1215,Z1215⟩,(R u7 Z1962 7),Z2703⟩,⟨⟨(R u7 Z691 7),Z3787,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1381,Z2161,Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3231,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3929,Z913,Z913⟩,(R u93 Z1571 93),(R u48 Z2386 48)⟩,⟨⟨(R u65 Z411 65),Z3433,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4009,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u36 Z1751 36),Z2583⟩,⟨⟨(R Z552 u44 44),Z3651,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4119,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R u71 Z2002 71),Z2745⟩,⟨⟨(R u71 Z732 71),Z3825,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1399,Z2201,Z2860⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3295,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z970,Z3947,Z970,Z970⟩,(R Z1612 u64 64),Z2424⟩,⟨⟨Z450,Z3491,Z450,Z450⟩,⟨(R u71 Z1146 71),Z4031,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1811 36),(R Z2619 u59 59)⟩,⟨⟨Z584,Z3707,Z584,Z584⟩,⟨(R Z1319 u122 122),(R Z4147 u115 115),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2067 57),Z2765⟩,⟨⟨(R Z791 u112 112),Z3860,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1418,(R Z2273 u100 100),Z2892⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3331,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3969,Z998,Z998⟩,(R u1 Z1650 1),(R u57 Z2490 57)⟩,⟨⟨Z484,Z3545,Z484,Z484⟩,⟨Z1184,Z4053,Z1184,Z1184⟩,Z1890,(R u36 Z2661 36)⟩,⟨⟨(R u6 Z638 6),Z3756,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1348 u59 59),(R u121 Z2106 121),Z2807⟩,⟨⟨(R u65 Z837 65),Z3882,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u93 Z1466 93),Z2309,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3142 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3913,Z886,Z886⟩,(R Z1555 u29 29),(R u48 Z2342 48)⟩,⟨⟨(R u1 Z377 1),Z3388,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z3995,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u36 Z1705 36),(R Z2562 u58 58)⟩,⟨⟨Z526,Z3611,Z526,Z526⟩,⟨(R u57 Z1226 57),Z4093,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1971 7),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3801,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1385,(R Z2168 u122 122),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3933,Z925,Z925⟩,(R u93 Z1576 93),(R u48 Z2390 48)⟩,⟨⟨Z424,Z3439,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4015,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,(R Z2592 u122 122)⟩,⟨⟨Z563,Z3656,Z563,Z563⟩,⟨Z1283,Z4125,Z1283,Z1283⟩,Z2011,Z2750⟩,⟨⟨Z745,Z3829,Z745,Z745⟩,Z1405,Z2214,Z2869⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3313 u112 112) u126 126),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3953,Z975,Z975⟩,Z1620,(R Z2432 u112 112)⟩,⟨⟨Z460,Z3501,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4037,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1822 36),Z2649⟩,⟨⟨(R u93 Z609 93),Z3713,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1327,Z4152,Z1327,Z1327⟩,(R u57 Z2076 57),(R u62 Z2770 62)⟩,⟨⟨(R u1 Z802 1),Z3864,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1422,Z2278,Z2907⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3339,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z3973,Z1002,Z1002⟩,(R u65 Z1670 65),(R u57 Z2499 57)⟩,⟨⟨Z496,Z3559,Z496,Z496⟩,⟨Z1190,Z4058,Z1190,Z1190⟩,(R (R Z1901 u69 69) u102 102),Z2665⟩,⟨⟨(R Z656 u30 30),Z3761,(R Z656 u30 30),(R Z656 u30 30)⟩,Z1365,Z2117,Z2811⟩,⟨⟨Z849,Z3886,Z849,Z849⟩,(R u94 (R u93 Z1508 93) 94),Z2320,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3900,Z863,Z863⟩,(R u94 Z1518 94),Z2327⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3357,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3980,Z1034,Z1034⟩,(R u65 Z1682 65),(R u121 Z2519 121)⟩,⟨⟨Z506,Z3569,Z506,Z506⟩,⟨Z1200,Z4066,Z1200,Z1200⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3776,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R Z1374 u123 123),(R (R Z2141 u44 44) u58 58),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 (R u93 Z3150 93) 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3920,Z898,Z898⟩,(R u93 Z1563 93),Z2362⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1741 u100 100) u102 102),Z2570⟩,⟨⟨Z533,Z3617,Z533,Z533⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4099,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u7 Z1978 7),Z2730⟩,⟨⟨(R u71 Z720 71),Z3816,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1390,(R (R Z2191 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3247,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z948 u115 115),Z3940,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1593,Z2398⟩,⟨⟨Z434,Z3469,Z434,Z434⟩,⟨(R u7 Z1124 7),Z4022,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1796 u100 100) u115 115),Z2606⟩,⟨⟨Z575,Z3665,Z575,Z575⟩,⟨(R (R Z1295 u30 30) u58 58),Z4131,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,(R u48 (R u36 Z2022 36) 48),(R u62 Z2755 62)⟩,⟨⟨(R u48 Z755 48),Z3835,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1410,(R Z2222 u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3319,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z3960,Z982,Z982⟩,(R u94 Z1629 94),(R u48 Z2450 48)⟩,⟨⟨Z472,Z3512,Z472,Z472⟩,⟨Z1168,Z4043,Z1168,Z1168⟩,Z1860,Z2654⟩,⟨⟨(R u93 Z618 93),Z3721,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1336,Z4158,Z1336,Z1336⟩,Z2086,Z2786⟩,⟨⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u94 (R u93 Z1456 93) 94),(R Z2300 u61 61),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3904,Z872,Z872⟩,Z1539,(R u48 Z2331 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u93 Z1041 93),Z3984,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1693,(R u121 Z2532 121)⟩,⟨⟨Z513,Z3575,Z513,Z513⟩,⟨Z1210,(R Z4071 u115 115),Z1210,Z1210⟩,(R u6 Z1925 6),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3783,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1378,Z2154,Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3926,Z905,Z905⟩,Z1567,(R u48 Z2383 48)⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2577⟩,⟨⟨(R Z549 u44 44),Z3623,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1257 121),Z4116,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z1997 71),Z2738⟩,⟨⟨(R u71 Z727 71),Z3821,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1394,(R Z2196 u59 59),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3260 u123 123),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z952,Z3944,Z952,Z952⟩,(R (R Z1609 u30 30) u64 64),Z2420⟩,⟨⟨Z443,Z3477,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4027,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u36 Z1803 36),(R Z2616 u59 59)⟩,⟨⟨Z579,Z3697,Z579,Z579⟩,⟨(R u94 Z1307 94),Z4136,(R u94 Z1307 94),(R u94 Z1307 94)⟩,(R (R (R Z2059 u100 100) u102 102) u112 112),(R u62 Z2761 62)⟩,⟨⟨Z777,Z3854,Z777,Z777⟩,Z1415,Z2265,Z2887⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3325,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z3966,Z988,Z988⟩,(R u1 Z1644 1),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,⟨Z1176,Z4048,Z1176,Z1176⟩,(R Z1875 u5 5),Z2658⟩,⟨⟨(R Z628 u69 69),Z3735,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),Z4164,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u121 Z2100 121),(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u65 Z832 65),Z3879,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u94 (R u93 Z1460 93) 94),Z2304,(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3102 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3908,Z880,Z880⟩,Z1544,(R u62 Z2339 62)⟩,⟨⟨(R u1 Z370 1),Z3384,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3990,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,Z2554⟩,⟨⟨Z522,Z3581,Z522,Z522⟩,⟨Z1216,Z4076,Z1216,Z1216⟩,(R u7 Z1965 7),Z2706⟩,⟨⟨(R u7 Z694 7),Z3789,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1382,(R Z2164 u122 122),Z2830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3930,Z916,Z916⟩,(R u93 Z1572 93),(R u48 Z2387 48)⟩,⟨⟨(R u65 Z412 65),Z3434,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1102 70),Z4010,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u36 Z1752 36),(R Z2588 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3652,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,Z4120,Z1269,Z1269⟩,(R u71 Z2003 71),Z2747⟩,⟨⟨Z735,Z3826,Z735,Z735⟩,Z1402,Z2203,Z2862⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3297,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z972,Z3948,Z972,Z972⟩,(R (R Z1613 u30 30) u64 64),Z2425⟩,⟨⟨Z451,Z3495,Z451,Z451⟩,⟨(R u71 Z1148 71),Z4032,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u36 Z1812 36),(R Z2620 u59 59)⟩,⟨⟨Z587,Z3708,Z587,Z587⟩,⟨Z1322,Z4148,Z1322,Z1322⟩,(R u57 Z2070 57),Z2766⟩,⟨⟨Z792,Z3861,Z792,Z792⟩,Z1419,(R (R Z2274 u100 100) u112 112),Z2896⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3333,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3970,Z999,Z999⟩,(R u1 Z1655 1),(R u57 Z2493 57)⟩,⟨⟨Z490,Z3546,Z490,Z490⟩,⟨Z1186,Z4054,Z1186,Z1186⟩,Z1892,Z2662⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,(R u121 Z2107 121),Z2808⟩,⟨⟨Z840,Z3883,Z840,Z840⟩,(R u93 Z1468 93),Z2311,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3143 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3914,Z889,Z889⟩,(R Z1558 u29 29),(R u62 (R u48 Z2343 48) 62)⟩,⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3996,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u36 Z1707 36),(R Z2563 u58 58)⟩,⟨⟨Z527,Z3613,Z527,Z527⟩,⟨(R u57 Z1231 57),Z4095,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1973 7),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3803,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1386,(R Z2169 u122 122),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3240,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z3934,Z926,Z926⟩,Z1578,(R u48 Z2392 48)⟩,⟨⟨Z425,Z3443,Z425,Z425⟩,⟨(R u7 Z1116 7),Z4016,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,(R Z2593 u122 122)⟩,⟨⟨Z568,Z3658,Z568,Z568⟩,⟨(R (R Z1291 u30 30) u58 58),(R Z4126 u115 115),(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,(R u48 Z2013 48),Z2751⟩,⟨⟨(R u48 Z746 48),Z3830,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1406,(R Z2217 u123 123),Z2878⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3314 u112 112) u126 126),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z976,Z3954,Z976,Z976⟩,Z1623,(R Z2433 u112 112)⟩,⟨⟨Z463,Z3505,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4038,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R u36 Z1823 36) u44 44),(R u36 Z2650 36)⟩,⟨⟨Z610,Z3715,Z610,Z610⟩,⟨Z1328,(R Z4153 u115 115),Z1328,Z1328⟩,(R u57 Z2078 57),(R u62 Z2771 62)⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1423,Z2281,Z2908⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3341,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z3974,Z1003,Z1003⟩,(R u65 Z1673 65),(R u57 Z2502 57)⟩,⟨⟨Z498,Z3563,Z498,Z498⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,(R (R Z1902 u69 69) u102 102),(R u36 Z2666 36)⟩,⟨⟨(R u70 Z664 70),Z3762,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1370 u123 123),Z2124,Z2812⟩,⟨⟨Z854,Z3895,Z854,Z854⟩,(R u94 (R u93 Z1509 93) 94),Z2323,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3095,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3901,Z866,Z866⟩,(R u94 Z1519 94),Z2328⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3372,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u93 Z1035 93),Z3981,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R u65 Z1684 65),(R u121 Z2522 121)⟩,⟨⟨Z507,Z3570,Z507,Z507⟩,⟨Z1202,Z4067,Z1202,Z1202⟩,(R u6 Z1921 6),Z2691⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,(R Z2142 u58 58),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z3921,Z900,Z900⟩,(R u93 Z1564 93),(R (R (R Z2379 u102 102) u112 112) u126 126)⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),(R Z4003 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1742 u100 100) u102 102),Z2571⟩,⟨⟨Z538,Z3618,Z538,Z538⟩,⟨(R u121 Z1251 121),Z4101,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1988 71),Z2732⟩,⟨⟨(R u71 Z721 71),Z3817,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1391,(R (R Z2193 u44 44) u59 59),(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z162,Z3253,Z162,Z162⟩,⟨(R Z949 u115 115),Z3941,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1595,Z2399⟩,⟨⟨Z437,Z3470,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4023,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1797 u100 100) u115 115),Z2607⟩,⟨⟨Z576,Z3668,Z576,Z576⟩,⟨Z1297,Z4133,Z1297,Z1297⟩,(R u36 Z2023 36),Z2757⟩,⟨⟨(R u48 Z758 48),Z3837,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1411,Z2252,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3320,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z3961,Z984,Z984⟩,Z1633,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z473,Z3514,Z473,Z473⟩,⟨Z1170,Z4044,Z1170,Z1170⟩,Z1866,(R u36 Z2655 36)⟩,⟨⟨Z619,Z3722,Z619,Z619⟩,⟨Z1339,Z4159,Z1339,Z1339⟩,(R u121 Z2093 121),Z2792⟩,⟨⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u94 (R u93 Z1457 93) 94),(R Z2301 u61 61),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3099 u122 122) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3905,Z873,Z873⟩,Z1540,(R u62 (R u48 Z2332 48) 62)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,(R u36 Z1695 36),(R Z2537 u115 115)⟩,⟨⟨Z516,Z3577,Z516,Z516⟩,⟨Z1212,Z4072,Z1212,Z1212⟩,Z1926,(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z686,Z3784,Z686,Z686⟩,Z1379,Z2156,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,(R Z3927 u115 115),Z907,Z907⟩,Z1569,(R u48 Z2384 48)⟩,⟨⟨(R u65 Z408 65),Z3428,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4007,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u36 Z1748 36),Z2579⟩,⟨⟨(R Z550 u44 44),Z3632,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1258 121),(R Z4117 u115 115),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1999 71),Z2739⟩,⟨⟨(R u71 Z729 71),Z3823,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1395,Z2197,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3262 u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z3945,Z957,Z957⟩,(R (R Z1610 u30 30) u64 64),Z2421⟩,⟨⟨Z446,Z3486,Z446,Z446⟩,⟨(R u71 Z1142 71),Z4028,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u36 Z1805 36),Z2617⟩,⟨⟨Z580,Z3701,Z580,Z580⟩,⟨Z1309,Z4137,Z1309,Z1309⟩,(R (R (R Z2063 u100 100) u102 102) u112 112),(R u62 Z2762 62)⟩,⟨⟨(R Z787 u112 112),Z3858,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1416,(R (R Z2270 u100 100) u112 112),Z2889⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,(R Z3967 u115 115),Z992,Z992⟩,(R u1 Z1647 1),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z480,Z3521,Z480,Z480⟩,⟨Z1178,Z4050,Z1178,Z1178⟩,(R Z1876 u5 5),(R u36 Z2659 36)⟩,⟨⟨Z633,Z3737,Z633,Z633⟩,⟨(R Z1346 u59 59),Z4166,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u121 Z2102 121),(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u65 Z834 65),Z3880,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u94 (R u93 Z1462 93) 94),Z2305,(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3103 u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3909,Z882,Z882⟩,Z1552,(R u48 Z2340 48)⟩,⟨⟨(R u1 Z373 1),Z3385,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,Z1701,Z2557⟩,⟨⟨Z524,Z3606,Z524,Z524⟩,⟨(R u57 Z1220 57),Z4091,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1967 7),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3791,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1383,(R Z2166 u122 122),Z2832⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z3931,Z919,Z919⟩,(R u93 Z1573 93),(R u48 Z2388 48)⟩,⟨⟨Z417,Z3436,Z417,Z417⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4013,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R u36 Z1754 36),(R Z2589 u122 122)⟩,⟨⟨Z556,Z3653,Z556,Z556⟩,⟨Z1272,Z4122,Z1272,Z1272⟩,(R u71 Z2004 71),Z2748⟩,⟨⟨Z739,Z3827,Z739,Z739⟩,Z1403,Z2205,Z2863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3299,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3949,Z973,Z973⟩,(R u94 Z1614 94),Z2427⟩,⟨⟨Z454,Z3498,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4033,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R u36 Z1820 36) u44 44),Z2647⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3710,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1323,Z4149,Z1323,Z1323⟩,(R u57 Z2072 57),(R u62 Z2767 62)⟩,⟨⟨(R u1 Z795 1),Z3862,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1420,(R (R Z2275 u100 100) u112 112),Z2900⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3335,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z3971,Z1000,Z1000⟩,(R u1 Z1659 1),(R u57 Z2496 57)⟩,⟨⟨Z493,Z3547,Z493,Z493⟩,⟨Z1187,Z4056,Z1187,Z1187⟩,Z1895,(R u36 Z2663 36)⟩,⟨⟨(R u6 Z648 6),Z3759,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1359,(R u121 Z2109 121),Z2809⟩,⟨⟨Z845,Z3884,Z845,Z845⟩,(R u93 Z1471 93),Z2313,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 (R u93 Z3144 93) 121),Z35,Z35⟩,⟨Z892,Z3917,Z892,Z892⟩,(R Z1560 u29 29),(R u62 (R u48 Z2345 48) 62)⟩,⟨⟨(R u1 Z382 1),Z3412,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z3997,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,(R Z2565 u58 58)⟩,⟨⟨Z528,Z3614,Z528,Z528⟩,⟨(R u57 Z1232 57),(R Z4096 u115 115),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3805,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1387,Z2170,Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3241,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z3937,Z929,Z929⟩,Z1579,Z2393⟩,⟨⟨Z427,Z3445,Z427,Z427⟩,⟨(R u7 Z1118 7),Z4017,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2595⟩,⟨⟨Z569,Z3660,Z569,Z569⟩,⟨(R (R Z1292 u30 30) u58 58),Z4127,(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,(R u48 (R u36 Z2016 36) 48),Z2752⟩,⟨⟨(R u48 Z749 48),Z3831,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1407,(R Z2219 u123 123),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3316 u112 112) u126 126),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z977,Z3957,Z977,Z977⟩,(R u94 Z1624 94),(R u48 Z2437 48)⟩,⟨⟨Z466,Z3508,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4039,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R u36 Z1824 36) u44 44),Z2651⟩,⟨⟨(R u93 Z612 93),Z3716,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1330,(R Z4154 u115 115),Z1330,Z1330⟩,(R u57 Z2080 57),Z2776⟩,⟨⟨(R u1 Z806 1),Z3868,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1424,Z2287,Z2909⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3351,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3977,Z1004,Z1004⟩,(R u65 Z1675 65),(R u57 Z2503 57)⟩,⟨⟨Z500,Z3564,Z500,Z500⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,(R u6 Z1912 6),(R u36 Z2667 36)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3763,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,(R Z1371 u123 123),Z2126,Z2813⟩,⟨⟨Z856,Z3896,Z856,Z856⟩,(R u94 (R u93 Z1510 93) 94),Z2324,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
