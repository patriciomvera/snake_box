import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2470952 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523833403) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 1089553) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823216705567) (lf 1024085)) (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172896167501956) (lf 13134568224772871192612)) (node (node (lf 84023517546408279781031942) (lf 3359035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7583703087) (lf 119859250413626) (lf 7583703087) (lf 7583703087)) (lf 14698520779) (lf 9150666052578913616040)) (node (node (lf 237589) (lf 3391845) (lf 237589) (lf 237589)) (lf 16711622839) (lf 5704818709) (lf 16040911055))) (node (node (node (lf 1089541) (lf 69826438225983) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 14630469637) (lf 30239724216359) (lf 30239724216359)) (lf 4228358193) (lf 8523603999)) (node (node (lf 1319057) (lf 3326229) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 15436226662) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 1892455)) (node (node (lf 18143619768341) (lf 3490115) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 117661971955796) (lf 3691405331) (lf 3691405331)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550600218) (lf 1540278906820018198) (lf 1657386792527724592))) (node (node (node (lf 1368199) (lf 141304359002353) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 1187975) (lf 100617059360931) (lf 100617059360931)) (lf 97322144410151951708749891) (lf 1144036915530088654)) (node (node (lf 801725406134829203) (lf 3178789) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 125354526933016) (lf 11879686309) (lf 11879686309)) (lf 12101424440460528091144) (lf 127008828350631)) (node (node (lf 7969822190145161576584) (lf 3195211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685041813) (lf 126458467762266) (lf 12685041813) (lf 12685041813)) (lf 14966972619) (lf 15906676909)) (node (node (lf 2214846489) (lf 3252619) (lf 2214846489) (lf 2214846489)) (lf 855786745484361882) (lf 136903762043081) (lf 9445818464107209818288))) (node (node (node (lf 9887797121271134814212) (lf 3326211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1333091880732508168) (lf 14630838362) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 97926090784102505085681668) (lf 15504023779)) (node (node (lf 14295441557) (lf 3195179) (lf 14295441557) (lf 14295441557)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (lf 119310502109321) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 3473751) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973036711958) (lf 139654083887216) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 941365585509941392) (lf 69826572574767)) (node (node (lf 3422904355) (lf 3473789) (lf 3422904355) (lf 3422904355)) (lf 16980091037) (lf 122610245001371) (lf 3080313)))) (node (node (node (node (lf 548899) (lf 8389615725) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 11274616837) (lf 11611185315) (lf 11611185315)) (lf 105015911309487) (lf 8389304397)) (node (node (lf 1433735) (lf 3211535) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 12483436602) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 128108474425509)) (node (node (lf 100615985504407) (lf 3195197) (lf 100615985504407) (lf 100615985504407)) (node (lf 7583703081) (lf 136351925076026) (lf 7583703081) (lf 7583703081)) (lf 14698504387) (lf 15906660523)) (node (node (lf 12684861595) (lf 3539301) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 14497259668) (lf 140203773452495))) (node (node (node (lf 565253) (lf 14093884496544365527102) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 15435874309) (lf 56628003266595) (lf 56628003266595)) (lf 175926021685296) (lf 69825364451407)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 16644186232) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 1612349146651181126)) (node (node (lf 10330320810210796666888) (lf 3342661) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1532083) (lf 131955623329876) (lf 1532083) (lf 1532083)) (lf 1695823) (lf 68727060930605)) (node (node (lf 10805829787) (lf 3408241) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 122610110881943) (lf 132507192074449))) (node (node (node (lf 79790579942186610048679940) (lf 141304291885296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 11275395112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 1144036915261587614)) (node (node (lf 46731190542357) (lf 3326245) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 138548666662936) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 1044962122311188646)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684927125) (lf 139652607492186) (lf 12684927125) (lf 12684927125)) (lf 16040845519) (lf 132507057823949)) (node (node (lf 270365) (lf 3449251) (lf 270365) (lf 270365)) (lf 8389107771) (lf 119311307448473) (lf 1007699))) (node (node (node (lf 1286277) (lf 3482023) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 15436144742) (lf 92919941079177) (lf 92919941079177)) (lf 125907571876035) (lf 1892579)) (node (node (lf 30238247673875) (lf 3391789) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107957927) (lf 6107603027) (lf 13503584177088541343790)) (node (node (lf 12013838499) (lf 3383707) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 14698496154) (lf 141303956054201)))) (node (node (node (node (lf 1597573) (lf 141304224653501) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 12482723845) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 6376087639)) (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 14228267092) (lf 102815948431523) (lf 102815948431523)) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 118208171532435) (lf 3375425) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 117661166649416) (lf 132503030833321) (lf 132503030833321)) (lf 5436448837) (lf 16040681643)) (node (node (lf 846764701413228692) (lf 3457383) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116994424628641944) (lf 1761367) (lf 62129856946257))) (node (node (node (lf 1613957) (lf 141304358887615) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 16643981317) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 175925887369248) (lf 105785658223678075989245982)) (node (node (lf 5570224147) (lf 3473689) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 17046839422) (lf 4094009381) (lf 4094009381)) (lf 8486466154191170060422) (lf 13208364209366475784230)) (node (node (lf 1261025489527668744) (lf 3342663) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (lf 6375989319) (lf 13429788193594314162220)) (node (node (lf 10671579287) (lf 3506545) (lf 10671579287) (lf 10671579287)) (lf 105015911276715) (lf 999917878962077846) (lf 132507057856721))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 12483354682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734143692867) (lf 663585)) (node (node (lf 86321931657363) (lf 3326247) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 109962437656616) (lf 3288719403) (lf 3288719403)) (lf 119311039013063) (lf 136904835916005)) (node (node (lf 10404224882845128286226) (lf 3375445) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366039732372) (lf 138553766936676) (lf 103366039732372) (lf 103366039732372)) (lf 7583965263) (lf 139104127590605)) (node (node (lf 88521290481808) (lf 3187075) (lf 88521290481808) (lf 88521290481808)) (lf 8389107741) (lf 977398781112287384) (lf 679987))) (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 16644104312) (lf 128105521160359) (lf 128105521160359)) (lf 117111747322053) (lf 1859747)) (node (node (lf 47832447000599) (lf 3244337) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 126456051843126) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 136905372803241)) (node (node (lf 981886983952621714) (lf 3375457) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642742935) (lf 5839151171) (lf 16175194319)) (node (node (lf 15235080355) (lf 3506559) (lf 15235080355) (lf 15235080355)) (lf 4228309023) (lf 1024091) (lf 140754200232120)))) (node (node (node (node (lf 1335443) (lf 16980476092) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 1144019321196298414) (lf 6376054863)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 11745452195) (lf 14630920282) (lf 11745452195) (lf 11745452195)) (lf 98531217821735768159698950) (lf 1062977070778040484)) (node (node (lf 7895918115861830975622) (lf 3506497) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961228892078224) (lf 131954818023496) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 893005) (lf 130857723052202)) (node (node (lf 4228128799) (lf 3309933) (lf 4228128799) (lf 4228128799)) (lf 67624193450027) (lf 52232641372183) (lf 1657386792662171728))) (node (node (node (lf 319495) (lf 140754603065534) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 17046683653) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 140202699612367)) (node (node (lf 12013707411) (lf 3195163) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 109961363914776) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 3457353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685090995) (lf 136353804124246) (lf 12685090995) (lf 12685090995)) (lf 14027448519) (lf 16175177933)) (node (node (lf 14966579351) (lf 3424627) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 122060220711062) (lf 141303419117745))) (node (node (node (lf 368657) (lf 3252619) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 14228185172) (lf 26940786663433) (lf 26940786663433)) (lf 46734412161093) (lf 6778806339)) (node (node (lf 117108525670547) (lf 3457321) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 125355600674856) (lf 3154468903) (lf 3154468903)) (lf 128106595147913) (lf 132506789404873)) (node (node (lf 120407194837147) (lf 3490133) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680279) (lf 138553901154406) (lf 34638307680279) (lf 34638307680279)) (lf 7583965257) (lf 69826572574823)) (node (node (lf 2885984291) (lf 3375485) (lf 2885984291) (lf 2885984291)) (lf 16980091067) (lf 1794139) (lf 2039929))) (node (node (node (lf 385041) (lf 3326217) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 17046757502) (lf 128105521160357) (lf 128105521160357)) (lf 7822338331541218279556) (lf 59930162274341)) (node (node (lf 47832447049751) (lf 3424567) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 9150666052579048063144)) (node (node (lf 237595) (lf 3490145) (lf 237595) (lf 237595)) (lf 855785096552431766) (lf 102157552558725185994768402) (lf 132507192058031)) (node (node (lf 1351717) (lf 1089543) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 6107602973) (lf 8523849851))))) (node (node (node (node (node (lf 286725) (lf 8255135803) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 1187973) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 696349)) (node (node (lf 1433745) (lf 3293453) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 12214255633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 1603340847750348836)) (node (node (lf 87421443301523) (lf 3391803) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288703017) (lf 125356808634426) (lf 3288703017) (lf 3288703017)) (lf 120410416439491) (lf 16040960227)) (node (node (lf 499741) (lf 3424613) (lf 499741) (lf 499741)) (lf 101717107875993) (lf 1531270608053633044) (lf 16040911023))) (node (node (node (lf 73733) (lf 1720444884832075870) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 14630821978) (lf 56628003282983) (lf 56628003282983)) (lf 4228259873) (lf 52232909938767)) (node (node (lf 1450129) (lf 3162391) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 16107044881) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 61029808365639)) (node (node (lf 13745439023113) (lf 3178821) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 119860995244116) (lf 3959840803) (lf 3959840803)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 4228112407) (lf 3309935) (lf 4228112407) (lf 4228112407)) (lf 94905178115550791936065562) (lf 1540282755446259734) (lf 132507192107241))) (node (node (node (lf 1630343) (lf 141304358969585) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 10200743943) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 1004422578034032798)) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 126454038577176) (lf 12685025453) (lf 12685025453)) (lf 1477220814650114056) (lf 1071984270166999238)) (node (node (lf 7969822190145161560200) (lf 3342667) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12013838485) (lf 131956025983066) (lf 12013838485) (lf 12013838485)) (lf 16040714443) (lf 16980484301)) (node (node (lf 2214846489) (lf 3375481) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 119311441666201) (lf 9445818464106941382832))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 1333091880732491784) (lf 15301640199) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 97926681115943859833552900) (lf 1876195)) (node (node (lf 14295474325) (lf 3244331) (lf 14295474325) (lf 14295474325)) (node (lf 91277957943850287122169894) (lf 139649252048936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128106595131529) (lf 136905372803301)) (node (node (lf 120407194820755) (lf 3490135) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396146124410372118) (lf 138555109113976) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1080978823360118928) (lf 69826438291535)) (node (node (lf 87650737709102135901454371) (lf 3506557) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429847708) (lf 14899962058) (lf 3080313)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615677) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 11275378728) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 8389304349)) (node (node (lf 1695879) (lf 3244303) (lf 1695879) (lf 1695879)) (node (lf 32438747504683) (lf 13422362641) (lf 32438747504683) (lf 32438747504683)) (lf 56630151028807) (lf 130307497681093)) (node (node (lf 118208171548823) (lf 3277117) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 138550948364346) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 981897982156300482) (lf 15906463915)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (lf 16711622825) (lf 118761551593620) (lf 140203773452463))) (node (node (node (lf 1122437) (lf 1720444884026638398) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 15436128358) (lf 56628540137507) (lf 56628540137507)) (lf 175926021685280) (lf 69825364451359)) (node (node (lf 3422724115) (lf 3375385) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 16912449553) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 1612349146651181094)) (node (node (lf 1261025489527685140) (lf 3162439) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1466531) (lf 136353669906516) (lf 1466531) (lf 1466531)) (lf 5436465223) (lf 68726792429645)) (node (node (lf 10805829783) (lf 3441009) (lf 10805829783) (lf 10805829783)) (lf 103916399648939) (lf 119311441649815) (lf 132507192074417))) (node (node (node (lf 79791760533807327459983364) (lf 141304291852528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 12214255623) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15235342531) (lf 778321)) (node (node (lf 10182728842672787832836) (lf 3211559) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15906349229) (lf 139648178307096) (lf 15906349229) (lf 15906349229)) (lf 119310502125765) (lf 1071984270166769830)) (node (node (lf 50029859659795) (lf 3195219) (lf 50029859659795) (lf 50029859659795)) (node (lf 103366442500260) (lf 126459138850916) (lf 103366442500260) (lf 103366442500260)) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 270361) (lf 3473785) (lf 270361) (lf 270361)) (lf 68723570860077) (lf 136903762026649) (lf 1007667))) (node (node (node (lf 1417349) (lf 3514795) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 16107044871) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289283) (lf 15504007363)) (node (node (lf 47830433718291) (lf 3457327) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 117659958689846) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 5704933443) (lf 13503584176538181550126)) (node (node (lf 15235063971) (lf 3408255) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 122060489179290) (lf 136904835801273)))) (node (node (node (node (lf 1204359) (lf 17181941996) (lf 1204359) (lf 1204359)) (node (lf 15369314469) (lf 12483338298) (lf 15369314469) (lf 15369314469)) (lf 140200551833775) (lf 6376087631)) (node (node (lf 927837191354318982) (lf 3358995) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234467) (lf 14362001425) (lf 11611234467) (lf 11611234467)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 118209782145171) (lf 3408193) (lf 118209782145171) (lf 118209782145171)) (node (lf 797232803100295312) (lf 119860189937736) (lf 797232803100295312) (lf 797232803100295312)) (lf 663629) (lf 15235375275)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 52232641470535) (lf 62129856946225))) (node (node (node (lf 1105927) (lf 141304358756543) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 16644087928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1597507) (lf 122610245099727)) (node (node (lf 82814444134824463330082835) (lf 3490073) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 92369177608216) (lf 7315234853) (lf 7315234853)) (lf 8486466157489772093574) (lf 131407277777123)) (node (node (lf 119307280507029) (lf 3375433) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (lf 7449731143) (lf 13429788191944442740780)) (node (node (lf 12819095707) (lf 3539313) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 122060287959190) (lf 141303419347121))) (node (node (node (lf 7379382255801213173892) (lf 3195139) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 13422362631) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 193520355377184)) (node (node (lf 10268876947) (lf 3375401) (lf 10268876947) (lf 10268876947)) (node (lf 3288719399) (lf 116559507521576) (lf 3288719399) (lf 3288719399)) (lf 128107132035271) (lf 128108608659657)) (node (node (lf 10404368998033204142098) (lf 3391829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442385556) (lf 139653278580836) (lf 103366442385556) (lf 103366442385556)) (lf 5436448841) (lf 139104127590573)) (node (node (lf 88521156264080) (lf 3195259) (lf 88521156264080) (lf 88521156264080)) (lf 11658900734477227884572) (lf 1117012018962530456) (lf 1666398938913718322))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 16912449543) (lf 128104447402121) (lf 128104447402121)) (lf 125907840344261) (lf 1876069)) (node (node (lf 30238650327059) (lf 3309873) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226791) (lf 131953610063926) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 132506789159081)) (node (node (lf 1286173) (lf 3408225) (lf 1286173) (lf 1286173)) (lf 855785096552530086) (lf 5839151123) (lf 16175194287)) (node (node (lf 12013887651) (lf 3539327) (lf 12013887651) (lf 12013887651)) (lf 8523341879) (lf 745501) (lf 136904768684216)))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 25841275035683) (lf 14228168788) (lf 25841275035683) (lf 25841275035683)) (lf 1144019321196298398) (lf 8523604055)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 12550791339) (lf 15301640209) (lf 12550791339) (lf 12550791339)) (lf 118210990497987) (lf 1044961022799544484)) (node (node (lf 7896026205551489900678) (lf 3522881) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (lf 14027432139) (lf 129757540335786)) (node (node (lf 6375612447) (lf 3342701) (lf 6375612447) (lf 6375612447)) (lf 94902964506261946789871642) (lf 1540282755446358086) (lf 1657386792662171696))) (node (node (node (lf 581639) (lf 140754602934462) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 17046741118) (lf 100617059377319) (lf 100617059377319)) (lf 5033746499) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 116558433779736) (lf 11611234469) (lf 11611234469)) (lf 40136939708425) (lf 131407277777063)) (node (node (lf 7969714099905612644488) (lf 3490121) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416606373) (lf 138552827412566) (lf 12416606373) (lf 12416606373)) (lf 14966989007) (lf 16175177901)) (node (node (lf 14966841503) (lf 3473779) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 119311441764553) (lf 9445818464107210014928))) (node (node (node (lf 630801) (lf 3260675) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 14362001415) (lf 26940786647049) (lf 26940786647049)) (lf 55530505183301) (lf 6778806307)) (node (node (lf 14295408787) (lf 3506473) (lf 14295408787) (lf 14295408787)) (node (lf 7449468971) (lf 126455112319016) (lf 7449468971) (lf 7449468971)) (lf 119311039013061) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 3359063) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 139653412798566) (lf 30239992635415) (lf 30239992635415)) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 3422855203) (lf 3391869) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 6376087579) (lf 3080313))) (node (node (node (lf 647185) (lf 3178765) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 10200743953) (lf 128104447385737) (lf 128104447385737)) (lf 8412634141899923931268) (lf 1603340847750594628)) (node (node (lf 84022336846697872777953286) (lf 3473719) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 13893214411) (lf 8855486620552901755048)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (lf 855784546461073558) (lf 1744981) (lf 140203907735759)) (node (node (lf 55528088969251) (lf 1106053) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148511) (lf 8389353549) (lf 8389615707))))) (node (node (node (node (node (lf 286739) (lf 13946306041455445753914) (lf 286739) (lf 286739)) (node (lf 11342749859) (lf 10200743941) (lf 11342749859) (lf 11342749859)) (lf 69823216672799) (lf 1024077)) (node (node (lf 1695889) (lf 3326221) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 12215001142) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47833655337027) (lf 130307766132963)) (node (node (lf 100615582834835) (lf 3522875) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 126456320278586) (lf 62125695672361) (lf 62125695672361)) (lf 13893198019) (lf 16040960203)) (node (node (lf 10805813403) (lf 3457381) (lf 10805813403) (lf 10805813403)) (lf 136901614297257) (lf 119311307415701) (lf 17114718415))) (node (node (node (lf 172037) (lf 1720444884832075838) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 15301640197) (lf 56628540153895) (lf 56628540153895)) (lf 4094042145) (lf 69825364451415)) (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 16107315312) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 56631493189671)) (node (node (lf 18143619768329) (lf 3195205) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 125358553464916) (lf 3959840787) (lf 3959840787)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 6375596055) (lf 3342703) (lf 6375596055) (lf 6375596055)) (lf 94905178124557991190806554) (lf 12617996332616565440534) (lf 141303419363565))) (node (node (node (lf 1122313) (lf 141304224751857) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 10201653272) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 1144036915530088606)) (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 131951596797976) (lf 15906250925) (lf 15906250925)) (lf 1477224663142154248) (lf 1071984270166999206)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (node (lf 12685090981) (lf 136354072559706) (lf 12685090981) (lf 12685090981)) (lf 14966972615) (lf 16980484269)) (node (node (lf 270367) (lf 3408249) (lf 270367) (lf 270367)) (lf 4094124077) (lf 136903762043033) (lf 9445818463007429755056))) (node (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 15301927012) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 15369789635)) (node (node (lf 7822122132367603810436) (lf 3260715) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (lf 128107668971721) (lf 132506789388489)) (node (node (lf 120409073901723) (lf 3539287) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973036613654) (lf 139654620758136) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1080978823360086160) (lf 69826438291503)) (node (node (lf 11208532131) (lf 3539325) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 14899962010) (lf 141303956185305)))) (node (node (node (node (lf 1204357) (lf 8389500989) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 12214255621) (lf 15369281699) (lf 15369281699)) (lf 140200551866551) (lf 12839492371139302883356)) (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 13422960712) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687899719) (lf 125909316706469)) (node (node (lf 118209782161559) (lf 3309887) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 139650460008506) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 16040878283)) (node (node (lf 12684894365) (lf 3408231) (lf 12684894365) (lf 12684894365)) (lf 16711622809) (lf 14295793812) (lf 9372026984762097385646))) (node (node (node (lf 1220741) (lf 14093884496544365527102) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 16107044869) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969645944864) (lf 69825364418639)) (node (node (lf 1812127763) (lf 3408153) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 16912621692) (lf 4094042157) (lf 4094042157)) (lf 7896134315035445444742) (lf 1612345298024710182)) (node (node (lf 1261021641035644936) (lf 3211591) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1466515) (lf 138552693194836) (lf 1466515) (lf 1466515)) (lf 6376005711) (lf 68726792429613)) (node (node (lf 12819112095) (lf 3457393) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 122609976533143) (lf 141303419363505))) (node (node (node (lf 79791760605864921497911300) (lf 141304157634800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 12214919222) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1017924579749298371) (lf 778273)) (node (node (lf 10182981046450943836164) (lf 3227943) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 1071983720075411622)) (node (node (lf 50031738740763) (lf 3277139) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442500244) (lf 131956697071716) (lf 103366442500244) (lf 103366442500244)) (lf 1712209) (lf 139104396091597)) (node (node (lf 88521357631641) (lf 3506553) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860061) (lf 136903761928345) (lf 811091))) (node (node (node (lf 1679493) (lf 3547567) (lf 1679493) (lf 1679493)) (node (lf 101716705222823) (lf 16107233392) (lf 101716705222823) (lf 101716705222823)) (lf 125907840311491) (lf 15504007331)) (node (node (lf 30238650343447) (lf 3178801) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 981886983952629915) (lf 3211615) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107859607) (lf 5704933395) (lf 16175194343)) (node (node (lf 11476983971) (lf 3441023) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 745557) (lf 140754200363224)))) (node (node (node (node (lf 1335431) (lf 140754468831420) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 13422362629) (lf 15369347237) (lf 15369347237)) (lf 140200551833759) (lf 8523604059)) (node (node (lf 1187857) (lf 3424531) (lf 1187857) (lf 1187857)) (node (lf 12550774955) (lf 14362484822) (lf 12550774955) (lf 12550774955)) (lf 98530627489893313900199942) (lf 130307497435301)) (node (node (lf 118209782210711) (lf 3440961) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 125357748158536) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 630853) (lf 130857723248842)) (node (node (lf 2214846491) (lf 3539303) (lf 2214846491) (lf 2214846491)) (lf 34638710399027) (lf 52232641470487) (lf 62129856716849))) (node (node (node (lf 73735) (lf 140203773386943) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 16912449541) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 140202699612375)) (node (node (lf 10134659219) (lf 3522841) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 100065759117336) (lf 7315365933) (lf 7315365933)) (lf 8486466157489704943750) (lf 128108608643271)) (node (node (lf 119307817394325) (lf 3408201) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (lf 7449862223) (lf 16175177957)) (node (node (lf 14966579355) (lf 3359091) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 118761685827734) (lf 141303419314385))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 13422878792) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 1859683)) (node (node (lf 117108257235091) (lf 3408169) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 117659019165736) (lf 4228259887) (lf 4228259887)) (lf 128107668906183) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 3424597) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 131956831289446) (lf 1499191) (lf 1499191)) (lf 62127843418185) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 12685107373) (lf 1117012018962432152) (lf 1859763))) (node (node (node (lf 918828892453732484) (lf 3227913) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 16912539772) (lf 101716705222821) (lf 101716705222821)) (lf 125908377215173) (lf 59930162520133)) (node (node (lf 47830836371475) (lf 3359031) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (lf 1486230763086635074) (lf 136904835670185)) (node (node (lf 2214830107) (lf 3440993) (lf 2214830107) (lf 2214830107)) (lf 855785096552530070) (lf 6107586627) (lf 140203907735783)) (node (node (lf 15235113123) (lf 57349) (lf 15235113123) (lf 15235113123)) (lf 8523341871) (lf 6107603021) (lf 1153058409375531192)))) (node (node (node (node (lf 1597603) (lf 69827243663455) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 14362001413) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196232862) (lf 6376054815)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 12550758563) (lf 15302008932) (lf 12550758563) (lf 12550758563)) (lf 127007083520195) (lf 1062975421309026468)) (node (node (lf 7896026205551422750854) (lf 3547567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 138551887888456) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 130857051963562)) (node (node (lf 2080595991) (lf 3211631) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 12617996332616565440534) (lf 13577312605488510795824))) (node (node (node (lf 1122439) (lf 140203706269886) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 1187847) (lf 127005338443943) (lf 127005338443943)) (lf 5570617411) (lf 140202699579599)) (node (node (lf 12013723795) (lf 3277083) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 117657945423896) (lf 12684992683) (lf 12684992683)) (lf 44535120437257) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 3539273) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416606357) (lf 139652339056726) (lf 12416606357) (lf 12416606357)) (lf 16040730831) (lf 16980484325)) (node (node (lf 8191210140627843104918) (lf 3506547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 136903762043093) (lf 9445818464107210014896))) (node (node (node (lf 368669) (lf 3285391) (lf 368669) (lf 368669)) (node (lf 1333091880732508196) (lf 14362402902) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 55531042054213) (lf 6913024067)) (node (node (lf 10537345173) (lf 3522857) (lf 10537345173) (lf 10537345173)) (node (lf 4228243495) (lf 131952670539816) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 3408215) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 136355548954736) (lf 34638307581975) (lf 34638307581975)) (lf 132505178595533) (lf 62129856897071)) (node (node (lf 2886000675) (lf 3416479) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 52232909905947) (lf 3080313))) (node (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670170696942895236) (lf 1603340847750594596)) (node (node (lf 84023517438318590189256710) (lf 3506487) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719401) (lf 116560715481146) (lf 3288719401) (lf 3288719401)) (lf 120410282221763) (lf 9150634525732254580904)) (node (node (lf 270365) (lf 3539297) (lf 270365) (lf 270365)) (lf 12416639145) (lf 5704933445) (lf 140203907735727)) (node (node (lf 55528357404707) (lf 139269) (lf 55528357404707) (lf 55528357404707)) (lf 69823216705591) (lf 8389353501) (lf 8389615675))))) (node (node (node (node (node (lf 548883) (lf 2072701) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 10201636888) (lf 125905424130211) (lf 125905424130211)) (lf 96114251522628260181950494) (lf 1024029)) (node (node (lf 1302663) (lf 3162383) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 12482723857) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 128108474425541)) (node (node (lf 118207768879251) (lf 3178813) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703085) (lf 131953878499386) (lf 7583703085) (lf 7583703085)) (lf 14698537163) (lf 15906660555)) (node (node (lf 10537361557) (lf 3506533) (lf 10537361557) (lf 10537361557)) (lf 136901614297241) (lf 14497259716) (lf 17114718383))) (node (node (node (lf 303109) (lf 1720444884831944766) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 15301910628) (lf 30239724199971) (lf 30239724199971)) (lf 1441185969645944864) (lf 52232909938719)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 16643981329) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 61029808136231)) (node (node (lf 10330320810210796666888) (lf 3227973) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1499315) (lf 126458065109076) (lf 1499315) (lf 1499315)) (lf 1062963875027697860) (lf 68727060930637)) (node (node (lf 6375858207) (lf 3375473) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 122610110881991) (lf 141303419363561))) (node (node (node (lf 40134926082057) (lf 141304291885304) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 11274616839) (lf 127005875364007) (lf 127005875364007)) (lf 15235326147) (lf 1144036915530023070)) (node (node (lf 46731190509587) (lf 3309861) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 1477224663142137864) (lf 8781695141208057757862)) (node (node (lf 32437539397651) (lf 3211601) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685090965) (lf 138553095848026) (lf 12685090965) (lf 12685090965)) (lf 16040714439) (lf 139104396091621)) (node (node (lf 2214830105) (lf 3424633) (lf 2214830105) (lf 2214830105)) (lf 4094124061) (lf 136903762026697) (lf 1007715))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 15435874311) (lf 101716168335525) (lf 101716168335525)) (lf 117111478853827) (lf 15369789603)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769540) (lf 132506789388457)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579116744491030) (lf 139654889193596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5839167571) (lf 13503521126143398363182)) (node (node (lf 11476967587) (lf 3359103) (lf 11476967587) (lf 11476967587)) (lf 4228341815) (lf 122060489179290) (lf 141303956185273)))) (node (node (node (node (lf 1335429) (lf 1711436586065690684) (lf 1335429) (lf 1335429)) (node (lf 11611218085) (lf 12214902838) (lf 11611218085) (lf 11611218085)) (lf 140200551866543) (lf 1826911)) (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 11745468587) (lf 14227767313) (lf 11745468587) (lf 11745468587)) (lf 47834057990211) (lf 130307766132933)) (node (node (lf 100615985488019) (lf 3350935) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 116561655005256) (lf 132503030849705) (lf 132503030849705)) (lf 7315497035) (lf 16040878251)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 118761551593620) (lf 1974385))) (node (node (node (lf 1351813) (lf 141304358887647) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 16107217008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 175926021586976) (lf 69825364418591)) (node (node (lf 3422740499) (lf 3424537) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 17046683665) (lf 7315267629) (lf 7315267629)) (lf 8486430125394151096454) (lf 1612349146650951718)) (node (node (lf 1261025489527685128) (lf 3227975) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12550856883) (lf 139652204838996) (lf 12550856883) (lf 12550856883)) (lf 7449747535) (lf 13429734148748914294828)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 122060287959238) (lf 141303419347177))) (node (node (node (lf 110512261243017) (lf 3162371) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447494) (lf 12482723847) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1613893) (lf 6376005665)) (node (node (lf 10182981046451145187332) (lf 3309863) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 110514274869385) (lf 132506789404901)) (node (node (lf 50031738707987) (lf 3342675) (lf 50031738707987) (lf 50031738707987)) (node (lf 101167016476820) (lf 136354743648356) (lf 101167016476820) (lf 101167016476820)) (lf 5436465225) (lf 139104396091565)) (node (node (lf 88521290514576) (lf 3539321) (lf 88521290514576) (lf 88521290514576)) (lf 8389107757) (lf 1117012018962530504) (lf 811059))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 16643981319) (lf 101716168335497) (lf 101716168335497)) (lf 125908377182403) (lf 1859779)) (node (node (lf 47830836387863) (lf 3211569) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769480) (lf 136905372803273)) (node (node (lf 981886983818403986) (lf 3318163) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642841239) (lf 6107619411) (lf 17114734831)) (node (node (lf 12013854883) (lf 3473791) (lf 12013854883) (lf 12013854883)) (lf 4228309039) (lf 745549) (lf 140754200363192)))) (node (node (node (node (lf 1597575) (lf 17181941948) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 13422862408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 860289795624386718) (lf 6376087583)) (node (node (lf 139273) (lf 3522835) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 98531217785703672605851654) (lf 1062977070778040516)) (node (node (lf 6715326495144419672198) (lf 3473729) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026295952) (lf 126457259802696) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7315497029) (lf 130857723248810)) (node (node (lf 2214846487) (lf 3195245) (lf 2214846487) (lf 2214846487)) (lf 67624059232299) (lf 47834326425623) (lf 62129722499121))) (node (node (node (lf 188423) (lf 140754603065566) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 16912523388) (lf 100616656707747) (lf 100616656707747)) (lf 5570601027) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3162395) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 102264782405656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1646665) (lf 128108608643239)) (node (node (lf 119307280490633) (lf 3424585) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 131955757547606) (lf 12550824083) (lf 12550824083)) (lf 14027448523) (lf 16980517101)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 999917878962077846) (lf 141303419314353))) (node (node (node (lf 237585) (lf 3227907) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 14227767303) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021443) (lf 6913040483)) (node (node (lf 10537312403) (lf 3424553) (lf 10537312403) (lf 10537312403)) (node (lf 7449485359) (lf 119858042454056) (lf 7449485359) (lf 7449485359)) (lf 119310502125705) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 3473749) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680295) (lf 136354877866086) (lf 34638307680295) (lf 34638307680295)) (lf 7583965261) (lf 1957999)) (node (node (lf 2617548835) (lf 3309947) (lf 2617548835) (lf 2617548835)) (lf 12685107357) (lf 1117012018828214424) (lf 1851570))) (node (node (node (lf 253969) (lf 3293449) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 17046683655) (lf 101716168319113) (lf 101716168319113)) (lf 125908377247941) (lf 55531981545509)) (node (node (lf 47832446984211) (lf 3408183) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 138550679928886) (lf 16040583343) (lf 16040583343)) (lf 1486237360290627659) (lf 9150666052579048063176)) (node (node (lf 4093878299) (lf 3473761) (lf 4093878299) (lf 4093878299)) (lf 828762948696850582) (lf 6107586579) (lf 132507192058063)) (node (node (lf 8338730055520019054755) (lf 1105925) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341855) (lf 8389353557) (lf 1153058409375531192)))) (node (node (node (node (lf 873787397950718084) (lf 69827243663423) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 14362386518) (lf 56627600613411) (lf 56627600613411)) (lf 1144019320927797406) (lf 8523604047)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 15435874321) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 1062977070777794724)) (node (node (lf 1253401) (lf 3391811) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 139651399532616) (lf 3691405347) (lf 3691405347)) (lf 15906480331) (lf 1941613)) (node (node (lf 4228112411) (lf 3244399) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665754) (lf 1540282755446358038) (lf 1657386792661942320))) (node (node (node (lf 1237127) (lf 141304359002361) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 1105937) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 140202699579551)) (node (node (lf 12013756563) (lf 3391779) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 119856968712216) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154308) (lf 131407143526567)) (node (node (lf 7969822186296669536392) (lf 3162443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685041829) (lf 125358956118106) (lf 12685041829) (lf 12685041829)) (lf 13893198023) (lf 15906676941)) (node (node (lf 1318945) (lf 3539315) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 119311441764505) (lf 8892402629997261095088))) (node (node (node (lf 630829) (lf 3293443) (lf 630829) (lf 630829)) (node (lf 1333088032240467976) (lf 14630469639) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3162411) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3424599) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973036711974) (lf 138554572243056) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 3422871587) (lf 3441021) (lf 3422871587) (lf 3422871587)) (lf 16980091053) (lf 104576584825607806998102042) (lf 3080313))) (node (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172895966150788) (lf 1603336999258325028)) (node (node (lf 84023517546404981246148614) (lf 3522871) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62125695688745) (lf 117660227125306) (lf 62125695688745) (lf 62125695688745)) (lf 13758980291) (lf 9150666052579047833768)) (node (node (lf 4093878293) (lf 3375461) (lf 4093878293) (lf 4093878293)) (lf 12416639129) (lf 46734814781461) (lf 17114718439)) (node (node (lf 55528357437477) (lf 1187845) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 696397) (lf 8523833435))))))
set_option maxRecDepth 524288 in
private def p2470952 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28e42f68c59144132ae0738a1d1a1a32aa671ca19004a008c0e58131115e219c48a842b0c020f0c6744cab804a008c65588691162342a655c7ed0b6a120c014802311b224e42618a1519c632246558a0c9a2f110c2574d0d943a039c6868a39107e28d468b8bdf1a33180450c4d178c6a17c45104d0d9a1a0f940738d1587e631ec5064d0d943a039c0148025004634342de85c1143228540e58131115e22c4433886912ea24e43008a35108a28b42ac86530982183c24185b89a1b00a401280231a1a28e44218a2d039604c445788b110ce21a448a8939085e0c245048ca5142a344e2ac84c69a1b28740738d0c9a23183c3294d0f87021fca686c0250046072c09888ab10de279c63585b29a17072c0984d0987b22062670cce119f1341e0b383c08e931d2403a48dd90da2372682c7631045340e4e488d69a0330e44bf4cff83760bcc20e4cfd94521af42da4c4998922f9267dc61f105533e60148027184533ce23a86968e9f1d343a74c0999e61234604899299ef1d6467ac6570d5133ce10c823f0dea1bac5148a15144a33c62468cef8cae1ab2676c6570eb21aaa675c23f0d89321e014802700462fb41c082190fde322412f8c87142933a640b8a3499cf0cbc20683ba99cb186c4134ce38052009c01187f10fda0e1437786dd0dd228245168a29144a0c2432b82630cfe338666088d499bf18f43c4883699bb128c3614cdb847e313266ccc3912e1315e41c8c571075335e1798092974b2e944f34cd58dae1fb2669c4830d5133461c087f0999f22cc666c86b139a1f7a665c61f0ca6332629788229913009c01186f51911331e6278822998b00a40118ca9098e330e2ac8a2c995717046554cc193ba26023a7c74f00e932fe5c888d2997b273465dc97b116530f63ed8759187932e665687dc996f1bbc3f64cb591ea32ce4f4891099571fb45f48caa9963219c4e348b793a222da657c3c3085532b64e389c9122932a636b86f1195228a2655ca290dea32a61128a08994f08945144ca58dea310a651c1bb083d328641385351049327e31a85e491730ca41dd488993aa22e242ac07f1112215445c861502a532763908be299371bc45164c998c36325264bc5090bd132563ef8c3b104d324e2cd8533104532463af8822991f21bc4f38826991b1ff43fc8a11081a28e2645c3d90775322612f8a0898fb00a40128c7c990f130c504848d047e28a2642c2130dda1a62641c785106d32064e58c7f97761aaa63ec5670b0531ee193838106e931e643488d898ef18cc28385ea98eb11ac2c347538ea601d2639c775107131c64ee89da98df16f43f94c6d8b7a1fc25f8c029004a2fc2635c60f104d31a64c086ab10ca2632633c615104d319630785b298c7009c0118c61980a097a60fcc1f11b1317e60b88f498bb1d5c3624c5b8ede20da62cc6351075315e31f877d012531562c18c5392a6314643289c50fbd313e61d87de989b0c9c1be837692b321ac4ac4c4b890616d2624c583130a26bc4ab4c4793ba254a622c759098e209461c893298870e2c3f94c41980e130a61fc7e3187b209461dc9c3187327a44f34c378cae30ba61ac02900462fac50a87e1139621a449c84c309061b2432a8661185e2892619c6a918632f9c4e14c2f8052009c616c67f18572f043f04c29938e27244d54c278c6a16e242ec85d02a5309624586a89847195c33f4c219272307e4d789ca983b214446f828c98370ccc198801e800727f400189f500fe08cc44588cd9382233260cc76d0d8924064378900982f21bc60ac9c30fc1304e2518bee9823098c602cc0511b1303e23a84f0981b24ec46d4c0b8da21fb2604c4c3127721ac49d4c07927230164348c0393961f825f9c73d10292fae0148027004a2fcc25189c517de219450c89531302160c3e6867f17d530062e387ec97ff124c2cd85350d512ff64af89c913d92fee25186c897f3222c497c9c1125d2fce5f48bf297ef12342614bf58ade188c249859a97e71f845184bf18ad2160a5f7c5bb0b692fae51286610da61b22472c02900462faa42ec8bd10ba23941464bed864e0e041bb4beb898614ac2634be9894617042da4be793d2262a5f2c45d0cfd2f8e32b867c97c3036c2c44bdf8b7a16ca5eec69b0d3214943a5807497b71a6c34c852508f12f4e2a38bd297b30a7438e4bd78eda1c725eac1f906a12f4e17b809297a3210c41b4bcf8cda007a5e6c51f0bd12f2e28f881297930eb42f24bc78cce1f5a5e2c77b1787210441b4bc1930227744e24bbf81f203dc5c04bbd91f62eee4d789909773104431f883c976f0eec0dd85e4976b059c2f24bb3939619ec5d8c86913092ebe0788360975b08941af4bab87621f5a5d4c6690fad2e9e3b78838974b21bc4a84ba387ba2e325d0c7170e3a0b2c28f8074973f0bcc0fb4b9d911221f6030885510f9213e427800a973719bc284871a973319bc338801e972f002c030884f13a221ea5cac35f1727270c5c8c9e911e92e3e4c586a8971b1d143a180749717141c5c4c6390bc52dc63ea8b70970f0ff44124b85894616ba5c1c50308992e06115822d16ff002c03f885313aa22225bec88900fd2dee43389de96f326d44f489c296ef111c222871496eb120c3564b73821a16d25b8c23f0d912dbe070858a96db03841a74b6b84261a6a5b4c02d016e061c0b4808100e9) (ReplayFast.packedGroup 6 0x195461ac4830d9927f66298c3504e6224450280010fbe270c4e289cb10de219443488f513ce254c49c8c7d1432172450a8c59145a03fc5148bf713fa28325fbc27301ce0c9c1bb8219047e318c50449fd97520c6c3ea83291422216451c877513eb1b141f3821906bd21661fe8ce481ff00a40118bf68003224450280e7000227d450e85c30b7e285450c84c1141a03fc1938375114e0f9442c888b04e627f44fa87df1386271c4e5886f10ce21a44f389151272180462c8a35145a210451c8825104e14d40d2864d00fe34d616b842e898309cc073802900461f7c4e189cb10de21a44f389390c02316451a8a2d108228e4644860f0c9613042dc4d258fbe31f462389c498a730d41398891140a039c6928a0d064e0dd41f284cf143a1f7c4e289c710ca219c4a9891518fa2864070813d069a06fc65744cf81ce0c9c1bb837505e609cc2678a1918a634b64ff89f717e228842da85b30c6e151404944cf9122281407380e1099e04fc134834e9a4b09cc4488a050fbe270c4e2886f10ca279c4a98cc518fa33f66948a18998b039c50e8ca914322fc451085b30c6a183c6448a38995322446948a04899f224450280e713fe27dc01080e1027e162c2da84cf00a930d61398891140a00a4011837f071228345048c11145a331445987df1452270c4e289cb10de219443489e712a624e464d8c35143a31f450c85c9195133161398891140a0e24504837f141a30445168029004622cc3ef8a29138627144e5886f10ca21a44f38953130224e461a8a1d18fa28640708c9b188a32a650a84c318c6120c10c86ca99371d5c3ba8a3907e62092622c029004e3114512867f18c631a632a82190d89311623a858a986b09cc0738c63043230d2608c02700460c24608427394622244502827311ae326c4c2c38d0fe1235e1c687ee84e728c446b87c7198a26143f387e50f92224450280e713fe27dc0148025004232a42c18a1901c204fc02a8d2504e631a24c2c029004e254c4ab886510d223544c28d2d0cfe28b451286eb188a2822662cd351462235c3e48891140a039c01480250fe6172c2e685c51432285450e858312a221bc4ad89e719fa28e4662861b0b3620ac241848d0eae28a469bc6690d8533f64488a05146220fc67e8a349a6b28c4448838d140934ce10c8376993700a401185cb0b9a171450c8a15143a326c63e4d3198722762695c5c50fe5349e37486dd1955326e4a9895710ca21a449a89851936131a68cc76f17a11e7638f879c998721bc4f38ce4994f186c64448d791ae28c264dcd2d198532261f98826990f186c6728c0997fa166a4afc9c912bd2e964f4895a91af235c4488a05071a039c5d287ef0fe2172c2e68a19142a31f44a9895710ca21a464d8c8714192e9646b8891140a0e3407389ff13ee00845d287e51a3228e44218a2d194e283463d8bed082a08646048c8900aa050409f818b039d329e4488a05071a039c4ff89f7004e008c0108d2514120c2413188d510ca254c63e8a1901c204fc02a86dd194e3222692c6eb0dbe32945128a29142a33e46608c9a9a33235c5d280e7198a1f944488a05071a039c4ff89f7004233944f3886f12a225fc63e8d2d143228b40708d27027e163c2718054974b2244502838d174a28e441f8a350fe633f62e58d18974b2244502838d01ce33143f985cb143231f45d28ce49953329436e8c89141228a410c822518d32fb45064c45804e008c62248d7943a2244502838d0b8a1fc446b8a39107e34ac68c8a34988b0c2413148d7943a2244502838d0b8a1fc43f980e711ae283463d8bed07ca08646448a151a4a21145168c4519f9235e013802319520fcc4228a2d18d22824184826311a6235c437886713ce24544138d2f8c9a10ba634c6eb0dbe349c5128a2906ba195c3ac8c6919f133865f3897e99131ba436e8ce11911349640d802700463494504825f11aa21944c088491a5b1b5c3718caa9a571714694c0e10b11349e37586df144a28a467c8759130a209443489ee9953206c6928a091092009c0118ca90dae1b8c12f8ce1945233845124d2590361bc442446818f8e20043fc8a11146a00a401383d90fbe2714432898110321c7c39e8681144924264ea89089a471cdc4094c8d93fe008440b881307c20f7c6464d21891a1aa268fc6630fad344e06d8167018133a610986e70cc6338e39a86988983120c2604cc98a5a3322646c74d00e9316601480231a2522ce1128c6291233164518802500461f7c4e6886b1166342a431c07f10c6224262cc0e718b203c46718a0d19d231ec6468a35108a20fc5168a3918f60f9401280230396186c09888ab115e21bc43389e7122a25d468ec82b1a3710bc3ca86529a2b15643294c098052008c65286df142a30245144d0d931627a44994ce381ce31640788a0d19c633a60e58025004604c44588869190f236449c8c8699c728340e58023004a04c44578867122a22ac43789e718f60f942158ce5147220fc2068a350792284262cc0e7143a31643e489f7005200940118021039604c4456886512a626042c18a190b7a16d42c385890886036c00f832b0fae19b43338cab945233e45124c458052008c2ac8c4498b328740738d0d195616f450c8ce307ca3164662c3e51a29326e49a88d50052009c0118cc504be131c50485591935338e2de8ce298b3)) (q (ReplayFast.packedGroup 6 0x36ce4b1897b11f936c64ae89dd136d36be1128a80979f2904501866b179d36b61938dab8cc21f5a6d4c3e5104d369e36886e315422a941128da5861209826d1c5671b3d36863bf88389b3f1f842cf8d9d974a270a435c96301e20f9c18e886b11fa0d826cdc38115093666078859e999b33344b1486f90de256c2cf4d97814a028c3b78d958e6e1f026c9c3090f3536463ab86a89b1f028c04f838512a536361e188189b170e2c3f74d898386194a6c3cc2b0cf92de63e98b790fc1361612286cc9b07072c68a4d81908220526bfc3ed1afb072c2154d7b9082204a48dc9f3085621b6436891a9af3186c41148658b8217145468a7d039621926bbc1cb025535d618e836096f72dec4c14d7387020c9c1a54d718ab21e626b7c5590f4135b624686ac9ad7028c04f823f04f935a622d867a9acf114c24284c29acb15c44274d6381e235861f383609abf028404f8081148203841a78139065a0c9c08e4d5d889e16326adc71f1031356611286ac9aaf15ac2b68b969aab2e4c1b04d5386560cb400f4d518dae21143f74d4f825e23d647a89e91155353651e89ff012a03140648b969a9717042de8a8d08ba2a426a4c3f306c9351e1f2837a90a727544294d45839610c26a1c1c9173b2e7403f4d418906168269fc0f10b4134f615882ab086134ee0788362971f12342ac8799134e27a45c74d39838a0fc42174d2587160a1a67eca3d13fe025407480ed1701326e37086c290f721ec0304c5385022a02428c45d0cf5213e428884e988b12342cd4bf780fe1d9c447896f134520a61f68828927f274449f4bf1888a147423f436d83ca0db41a74981817a045a4a9c23f050924e629185210d2d239612186c491b32f2c28548b38956314a434c01d09521b0c36487790491219e330869a90cb011c0984681967a16f459744cf8b6613442dc400389421b0a000cbf7141209cc01180270fc2272c43488d904be0864073800100062834193837680072244502802113ee27fc5fb88b300aa039c1398a09142a000c50e8d25143203840008139037e009c01187e1139621a446c8263061228b401489390986120c07f8a2904be08644e38867122a270c43789e706ba1a0421586cd07861f541a6400184e600045fb8a09116628540018a1d004e008c3f089cb10d223641318309145a00a449c84c30906131c2a680ff14520bec12f8219138a21944c089c310de279c4488a0506fe283434086cb0f82133c67e400384e62fdc50488b3142a224450280e70052009c01280230fc6270c4e289cb10de219443489e712a6236449c825f04c6239426182d3090630dc50c858317e21f2451085b90c1e18d451c8827104632240d186a7000530de2df85b497d71db436148b397ee28241398891140a039c4ff89f7004e008c5f588b3143a30dc5148d2514321724070813d0fc2270c4e289cb10de219443489e7130223641318309145a1b6462287790eee1a040498a0d035a0c9c1ba4c3784e622445028c371a4a289450c8c8d88ea31462e48b6e91672fac4488a0501ce170c4598a291883128c2da4c078db21b12459cbf7141209cc0738027004622cc3ee8a0d13960c9c4348c0706ed2fae1398bf714122244502802700460dfc5068beb143a349450c85c901c21f844e189c5139621bc432886913ce260446c825f04c608941848a29145a1b6462286818eea326c3408a3897d709cc4488a0506fe28345fb8a0901ce009c01187e11166272c514886917d6301e46c821904bd22ce1398bf7116628225fbc891140a0e246208a1d18a22854000827317ee28346928a1901c2349450c8029004e008c3ef8c07138627144e58a2910de219443489e7130224e462c8a2d0db63234512867f0d06131c3e3871f0a9a326c3dd4c8d93ee00843308213069e1a6c196832b08de007a5fbc891140a0e246288a1504e6310450e8bf7180e28a2620c891140a31042df8a1918a228540008d39139621a449c860118b228d46468a2c9a731f7c1394c4184e631440738c410b6934b63ff8c8899fb1c7c3418a2498a322445028cfd0b92314267ec891140a039c0278389027e0384628ca1918a22874692827298a3224450280e70b8616d44488a0501ce013c1c485c3027e038450c827301a631442518a2912a626046968cf9011a289437689ff13ee008424f849b0126007c1028cc5846a0a0a620ca1509063102654ccb10fb5310601480231881318e4d78938980f301c07f4c538eee1b0a617c71f0d2d30462218586800309cc4488a050052009400087c9185e1f7c4e289cb10ca21a44a989390b0628642df85c9143a28543408c5901fe28e46088a2c985f00043e482731122281401480250fbe271443289530b0633f2608c841145228d43fe8a1113fb0ca45d444cf804e008c1bf8389141a2824131825f0612089451686cf145100064fe8273112228140148023099e1f8c4e289cb10ca21a44a98939000231f450c85c9142a03fc2618c591452120c51686cf0f4e1b6c5128a09185e318c32a84c184321b32000c4cf1122281450e85c30b7e285450c84c1141a0dfc00044cf84e632a450c8d2513fa287413987e3138a21944a98c11138621bc4f384cf198a2832608c2730fba272c434893911222814014802306fe0e245068a09182222cc6318a2d145208643d386cf0db2289450a8c2f0986) (ReplayFast.packedGroup 6 0x141c2a54cd999b2194a4edc9db0fbd3d7602781429eb7086424186c89eb31c2c2f44f578e7e1c5428e869693b7276c4e24f55836a0eea7a9c56f16413d4639c873b00e920565c688149e9f0a541dc4887910e01fa7a6c4fb0e29271e24689c688c71314263843508c53d2e17082df06bd3d262028f478c42209a7a2cd990fa20d8a7a1cd5b0f41220e030896f11053d063128f3f8ade166a79ec5f116453cee22784be9bff15646ff8d789e730bec14349ad8ca626b44d789769e6f31c44ae4f3586ba04aa77bcef70f313cce3fc880e9e63195c5924f2f89461b8469b485390a6002a796c29b05f1249e4e089269e570b54169835e9e530a6c1dc4f278fa23662492c9d512493c9637a87ee8feb1bd42e687f49e47013c09c4f218efe1b1278fc1ef03da0ee278ec7571e37120c3614f19809e17340a04f1797fa36624edc9dd13b6203a78ac5cd0fe53c4e3bf883c9e231d5c41e4f0f8456197c3554f0d8dea17043fa4e6b8c2a39aa785c29d07713c26227867e9e0f126c2d74f058c6a20f2781c2fb043209f2780c8ab025d3bfe2418efe938f271c3544eff8a9a13a26fec6eb0fdd262e6fe898a9dfb1bd46e44efb8dea1fca707c56f1645271e3e685a092b7270c4f4895b138e27244f68e0f10453be63cd8ef7901e3bd663889a89de70f041dc818917413bc603f888710e13bbe38f87a08e971c7c38b47498e961d22495c9d112553bb63bf8b269dd719f4341865908c13ba611f8372931f27244c786aa9dcf0c741fe839e9dcb09141bd4ee3902e3b862f285e3059606245e58074883706dc0dd8bde8833106c04684189967072c6cc842b1966256a76fc48d1dbb1f6c6ce85a29db718bc4134ed99bfe2e1a703c6af1323263c4c889c9135e27b447d8e0710493b5e18483ed08513b5625685390a8e1efa769c6190ca614ac2cd4ed1828213642da4ecf83761072766c7dd18621ab2765c34f0696063c0724bdb97b63b26018869a9d83148c2b04bc5978a00fc020808701122fb47608e631d8f1cdc6c04ec190862e9a75ec31d1b2f0f9c1af4d9586361f5a62bc6f11b152f165e28d971086315c76382e90efa210c6cb8bc5196e3b0475e8d94936f26dc3e94ec79b2e2f14049863f1a31335e0208cd69d8b1df42078838978b18f45e24ec3805a00c42c54cb78b8232da760c7bd0f861d342b04ebf8b7a162275ec7b11025365e4218d969d77105431f883a9d7329c40494eb7836e16e275ac1890bd1221e4e888869d672d142e38b1299c31aa4670867a9b631f4c6d8859a9d6300b4018858c9d5f213441b4ead80fe03ec44689a111513aae1f2883c9d531c9418387a09d4f10341bd4ea5907e20da751c8430fd935e63fc8d789d431c7c74fc3090f41387e052809f0906123470f4e9d86121e7a74dc3e506f1260e4e4844f130619ea6a9ca031482354a729c5c71ca525564e489549d330edc3eb4e979392260a74ac9ed115f27244574e8b9d1627ba749c42b196a0d82748c7130bd53a3e184842e926f272449b4e8d8b762e1247fc91d11fd3a2e5dd86a89d131c4c1e04e878eb2374a742c3f315613a0e04080631d0302fc0b44e7f98361f5a610cc21097d306e5018a41183539f619387d69cf7195c39088509cf30cbc3eb4e77940629046a987d69ceb0c6c5d44e7386c21f2c4124e7187e62a12737c3e5085d39b64208775106d39ae3ff8cc69cd3166c3548e6797762582732c0a5013e290404284ef09e2119c25a4c17982e262a61dcc3b1045398e1ec84169cc3393c48b4daf8de236ba716c0a5014638b272fccf71b7e209a72ec0a501461c7c3b687be9b771d5c6dd4e5b84721b1272cc3e506e5395e1948d1e9cab0cbc68f4e538dd2303e052809f181d39464f7879f1c9f26bc4d64daf9b5e1aaa726c48d1c97156425f4e4986521f5a723c32d0fad39163728cf29c871d1c05280a3108a1b8c3e24e418cc2084c36a869a9c7f0fb44124e3d8eb2123471dcc09104538e60788d9907e636cc1b04bf387b22fca71bc35d0d5d38d63e7835e9c670d845df835e9117222c03f4e31891a1682619cc330fb538be3bf88369c5b1d5c6ca4e2b8eda3762714c84118b5389e3738a80887710ec27a4e258eae1f02711cc5f06c125e64bd89789c43020452080e101b6045a70fc4e91519387610983909c3714245cd83b70bd5386614e83c09c2f1c8433d4b999482280c5cc4e158ede21326fdc0a1013e0e342e58dfa9c27039c2d14e118ade3662707c7c90b3d3836073859e9c17103441c4e09974a25c2703c7cb06bd381638f876f0f81380e6df86ae9c03195c6ac4dff8f32279e4f38dfd93d2269a6fdc0e1028537e63ef8aa89bef211c3e04df597522a826f9cc7112e537c642487ec9bdf028404f810d070e05026f6c6df15012f663388bd89b23120c6c84ddf8186377a6f5c3e50f361d5c41c4de981b60d426f3c391069d37964208d969bc7043461b4de181c20e426efc44f0b15377638783c09bb717144c24dd9814a028c4228dd78dae1f0a6eac2550f35374e3348aa09ba31b443c64dcf8e3e19ea6e6c49517f32fe403f4dcb814a027c25186dd0b8213ba6e4c5c10fe5371e37486f5153a2a0432b8dc5844a1aaa6e1c35f1b8327b447cc9c911f136fe4f68dbd9392263a6ddc759154236e633487149b6f04340a04db580c6280c086811301c9))) (q (q (ReplayFast.packedGroup 6 0x3fce57e85ed16013fc65978fef8bda2d227f6c88916f93fae2b7859e9fd31f7c4e18c391f493f9e7d08fe590021ffc5804fe390023e827efcfdf1fc3185430d8b309fbf2cf43088b489fbb0c741af4fdb851e1c627ecc58b088616d27ebc5f116893f5631e863f002d3f4e29d854509dd3f461f38fcf879210a27e6c29d1de53f2e2ab855117393f2626d84df0f7d3f1e07885a29f8b011c1314fc38be22d227e0c74900ea11dc34e4fbf85e20bd40fb4fbd84861b327ddc29d1ea21c5a7dccf510e293ede04885411f6b1c7415f829e9f671b643614fb18a8a15042264faf808600fc2da4fad8372046a7d5c53b0ac93ea65628e9f15653e9e2a284b49f433e847d2c3ed104d3e8e0da81689f4332245724ec9805e3b227cfc3fd104d3e762ac8047098938065a98ae316b6380457c4f9b8a921e347ccc08d0c913e5e017802d069d3e56338864586561f5a320c645011e19027c9c08b010e19227c8c7a70f5e1c527c7c7fd0ff22c327c6c66f0fad3e2e0dc81189f131f243e5859f1b660d8a7c3c46709d13e160dc811c9f0719ac3614f81869a0d4c195821680ab027c02a4f7f8cc611bc284858d0e2a0afc2f4873f16d13df62f88b3e9ef72afc0788aec9ef319bc338801e9edf044c1ba4a798ff61ff45804a7585721c5a538c5f112cd29b6222846b14a9294600c832d14a129a636286cd09aa1c02532c07102d12986017802d06a5297602180410d99296632b822512961ab42cbc59706c5295638a82bf0ea9294606d8a4d869e0d34163821694931424280847b0b0d29162e38a418dba1fca51fc3e7085128de5738331066626d2511c66308de27ee284844c93ef171c4f4c6e90fe50afe38a82bf0e39277618e83e7044a0d7c4ebccb5085127562f88b0093a708941308d99009527460ff8be290d319ac434401f945e007a4e0ca1f138126fe50d89be937b283c4de49bb946e26ea4dcca33137126de51d89b6936b285c4da49af940e26ba4d0ca2b1341265e513899692f7282c4bd496f942625ba4b3ca2312cd024e501809292c7280c4b1494f9402253a01ec02b007900ce4fc8032921f008448749c985ca3dba02ac02b00a90146015805080a700ac029404b812e012a024c0970091013604b804c809700d40254049806a0122026c0350099024e4fd8092802f005c0494015802a024a009c0130125007e536801e9383297400f49bf94b2007a4deca4d003d26ee53a801e937329c400f49b794f2007a4daca55003d26be522801e934329a400f499794ca007a4bdca49003d25be528801e92cf298400f49639482007a4a7ca3f003d0226044801e810f021c00f40438086007a020c041003d00f601e801e806700cc00f490f93ee007a045c08b003d00fe01f801e80c3243c030400b921e002a464c90f1191234648788d090f3243c43c48a1921e228203fc96f00fd217e4b7885e90ef25bc43b488193422202430c9a110c1216e4d0885a90af270442b48c593822312453c9c1114d22764e0889c90eb270443a480593aa201244ac9d5112925364ea8996928327544a048e193aa2382461c9d51185226e4ea889a91bf274446f48a393a2228a474c9c911d102ce4e480b2929727744db444193ba110215bc9dd056d078e4ee81e2923b27744b3490393ba240a45fc9e9117d22164f48884911b24744464905923a241245ac91d1169223e4bd888e924325ec4b142e3935e0b8a402c9d31009247e4eb88048fa726fc3e948eb937a1f4a474c9b90fa522fe4da87d2912f26ec3e94579929a15e244ac94b0af1224e4a785788883247c220488f92421102171c8eb05c50ade47482b683c722fc0f140b3912a02ca446c8970165221644980b280ff223c03f4881911a01fa030c88500c121fe43f806090c32204030400b90c2002a42fc85f0015216e42d800a90af215c0054ce18cae3382434c01710d12efe01b8bbe970300e45c04ed580863b52766c6571d993d5e3318f5686db0cc41b64829900220a27bbc83f1025216640088588feb0e3c3fa4ee586623b9278cc38f1e31322e1948c8a81fb00dc07e4bd78cd22f5a185c09b0615033601280cc970f20045c34201804e0802080c037020103ee01b80fa846300e4118422f807208ba119c0390465125601d8494893300ec24c44978076125a230c02908c1012e011804a8093008c02440cf804a033a2adc09d0ab50136011804c819700940654f758ff220926e4c6e91b913dbe0518f6e9d8302947604def8b8a37ba68bc0431a2d363e36f8d8e930300fc4c04565814a159225ac043096912b602184ac8963010c25844b3808612ca257c043095d11f6018847c80ab00f402a4561814a15822b1c0a50ac5039601680e48627028c189431781460c5a18cc0a30631074605081d080a300f402841d38142074a029c03d00a52f4e0218bd2822f00fc08b4119807e046208dc03f0235093e020824e84930104124411d807e047223cc03108f10c560518314839f02840e7424d80820932128c04104a1092e020824a88ff00c423f447b806211ea240c0310901085e017821697e300c45f84f738dd61fca6a0c36506c208643e88d410d953dc63e7831f040219f27b7c2b906293db61978ee89ed7141c2f14f698c66178a7b3c9e7104914f63de853d0f893d9625c87989ec7141c33487810e293d8633486cc9ebf) (ReplayFast.packedGroup 6 0x47462b884850b41473e11f83850505473602784ec9f6b1f547da51cb88e245ca8e4c015002e00fa883c4850912441a8e3c6291a0947162da85451a2d435604e809721a9470e22791749c771d7c2448e3aa38304bc8dfc8b512c946f639087a08e5f220c39751bb8bf617f48104905920a27928dcc301085146de2b38ad2a36b1334221847aa3672df485b88bea363112429f84aca35f36f44af919ea35b123458751ab813a026c3cf51a990020ffc3b088248ea71d443a951a58cc646928d3c9a90f314696017803120e1468e01d80370b414686438804aa33f12348cec6a90f9a166a8cdc6d70fe542168428b7ca33346548cb511b8662446a8a1c5590c0a194c3039142a32f181c302887aa32b0f2c394880e9bab33b43908dd517c5464e43e87230f4146460e5842ea31f170c829518d844a3f728c5c65f043e1aaa8c4c445230f147423d50f58da643d28c2c601165d460e24684bea30321d443f517f889e161a8bed153097d145e2ab85170f3142560fc9094a2f7030c2c45179890a45628bbc47522e545d6061858ca2e716ec2c35171815203f28b7c6610dfd45b632b8b5aa2d716fc2c4516985aa09828b3d0b70cf927a62e689e8a2cb14643cc51638c022b4a8b0c07522bf14742f4515d8d321a743748478a2b718045474e8b8ec6122c7458d04a2b315c42cd5157860a1ca43cd45538aa612fa2d2c95f0b49455604e8fca8e5f26643975153974a24ca8a8c6d10fe5453e10c8ceca29b159c2cd5145808e45128a5c6dd19b9452659491478bda2d0a520c5cd1481451683d84c508a212625c2c5c11709450e0e18b9ca28313c434b84ed0a4644fe29c8562a27b3e8c2f4513b8c1e179289cc5c721a544de89285e2a26b1cd434b510790a6441a899d0ed073d44c619987d6a05b11d4816512f8ab244b60be8652a2570ff45d74bc786622f1a894c3c31ab530d610c8c34a24f011c2615125836a17a2891c331224319c43eb511f8a26194a88ec2470d99446e1208372a233240c489505f808e131482f84c6a02b00ec01a901514a5445e11287dd17263f7288ac73d1031444e24184c4a223120c887c4c5151544362d985b90936175a885c2590d5d442602484c49f4b20047d242a98796203c154839ca0471d84811510788020ffc5be51058e5a2742818c31d2061440e1f690f8a20303640c850ff873a0e841928152a1fb08945cacb950fb943ee28d8560a1f30f246be50f7a09e1aaa87ac66119e543ce2f890f18c022c8a877cb270eb22ca2876c19d015a054a875c54f09121312874c1a70c322df24b4c86112d1439e2e587f0a1cb00544bd50e3802a26e286ccaf521b22b1a870c7df14dd0a960ec82a50519437e2d1859b016203ea86ec0a90ae6167a86dc54f0ca54366307861b20aa2ce286bc5bd0b962af2012c0250046224409650d5898e2a2a869c4750b0d43462b980ad0b3d433e2378586a19b22f40a94579800a00242bc50cb8b8a414a649c62d19254326299859aa18f18b46048d04a18b1d1c40950c3890612fa860c3c5212d42fe22e84c2a17b1b6466e50bb83fe425a85cc4a30b7142de32d865910a542d630d9086a157198c85550b38ad615b442950b18ca2131a857c1ed053d31960738c64a15b012c12f50ab8e7a1a62846c5cd211942a62b38b3ca14f043462050a5a14609142dc863320fd31062e18c40a1470914255907ea143025c04d8262a13f0e7c0a285e4a13b0a2438b509b85ae0b7c12e44398872252a84cc3c3028a0e7a84bd06f16f93ff61b08f4b1ffa03f284ac44f0d39424e5428a7d1bde2a52848c6690e2d423e22e8682a01f1704807508d8dd21fb2845c5cd201d422633882930e2d421e2b3859ea10b0714215508381e22aca840c56711d141fe00b8013008141de330873520ed41f633187410d3941ee02384c6a0f3198483bc6cf0d313b8e39185570f313b8640b8ee110252f2e409873d17953ad6839839e9797205c40982cb1d623b8c75a818f00ea2f2c2f480b71f453ad61658eb10b1216342e3852508f601d42228eb4a0eb197c5bf5073920a27ca838c73d0d3941be30185ff10f941b63ac8b86a0d7156474e50698ad615b442750678c1e039c5ef50658e3e35ba831c57710ad418639880611335417e21a8498a0bb16f43f6505b953e299c5ce5059808e415e0e5812ea0ab16fc829c10d0b6541462ba894aa09f088c10f8b7ea09b16fc2c3493992721582825c10d06e908ce131826103ae08ca824c3091a89411e2ac89ef1c9e3a720a6c5770aea05345bf5045927e21ea821cb2d208317b45a3503f889e07e4433503d8ace38f281dc86d13e540d67cf83fd044a40d281cce3d163940de39e8812a06b37047ee5033861210a2818c3fd06c140be2a384aca05b1cf434b502b8cc21b443615029963e409e1848d6ea04b198434b502385fe1e7a810c40107fe2e7280fc7d506e9330e3ef83ed1986270a80ec6d70fdd3fe618e8ff8a0370e1c3f85019829e2e5a80bc51910f540562ac84c4a0270f9c57c50118b8e403e36e87eca01b027404c8652a0172ccc3088b3e95332a6400b8013002a259a804c30913b93ffe7ff8b249ddb195c77650078cae1dfc5a050058fbe2d127f6cfed02a1400e1c387eea00320044018b489fff17b459f4ffd914e222a7fdcf9f1ff3252c4f54ff7801624c27fac5ff10f5)) (q (ReplayFast.packedGroup 6 0x1df43bd80929d930044007800d196e26e418d80f11c453a4e1938a0f0652284c1f283fd174e28ea65bd21506520c9c5098a0f1d922984749913f196e0f941fe8a3b107220ec3be877b0c7e024a89fc06b00d221141f14cb79d263b241938a0f0652284c90a921d14360044007800d0fde1fc465b8c570dc61b5c2e28a1712f6289c4d0922d135d3a4e1938a0f1d922984194806900d60f8c7498a3b14262004008800f001a007c90a921d14360c6c4fc8021227e282c92586df0dd61bd44d08a27142e195c3ac925788ba15645c38ed913da1c9474b8dbd11d219fc7879253a0d245164608200a27f0c9c5078ec914c20ca4034806b07c63a4c51d8a1310020f9c1e19215243a286c2c8831b140227e4184842913ba24544898911145623e449b890318720d841cf8b8719423d248d480e7015a3ff44458be9125e285c2ac91449d930c9c50783291426485490e8a1b0faa0044007800d071a0e2c4d7897b07ce44fc2e087eb142e3b24513845d24a6007c1848559232241ec92ac93b1231494e90a913f0b82285c90e8a1b0faa1fac7648a2708ba0044007800d071625ec1c689af008e1fa41938a0f0652284c1f3806b00da389451588b30ac2494c24184c3126630e492a87c30d8a0b9c18952558eae1dd45c38a3aa4a71f54928c6c324371b243bc8248a27f0c9c507832914260f9c008800f001a0e2c4bd838d135e485490e8a1b227e1f9c90d8a2f196e1b8c36b8a17144e2684916c04708ba389632b82251fba23dc47d8cc118f2318c5dd867b04c2131c355871f05f61534712521b80220034007838d135e485490e8a1b039644fc3f38327141e0ca450983e7071625ec184921b085e28ac48a8c0b0dba24dc5138a170ab2117483d521b8022003c006838b12f60c2489f87e7064e283c1948a1307ce0e344d79215063608941af88fb18f22eec1308047136a1ba4513865719da1aac51d8757243620da89fd215243a286c3ea8ec9144e1fb41938a0f0652284c1f38011001e00341c5897b071a26bc89f8845245944fe008800f001a007c89f8309142e46442ac804708ba245449b84c6a49f01a4016802b028604fc08581cea49b196432d884ea49701ac015802f24930a0c14382e70629491e1c787f0a48b0c2412e52438f9a160a920ce4f1add48fe1848a3ea47b1b0c3648783049148ee32b848d11d6248469f5239828604fc0d581cea46f1cdc38a513f806200ac03684ed227e13c291ac6dd095948ce35680ef209d48c6390801ea45f180450d52159d62286c006800f00224854916c601137548ae22f8457172d485619392151476287c7588a1b141e159c30d831b1c72281c034802d00560044007800d06520e345098fe313da257c84380e7027248a42f68966a453073c0d492170bc9489e3c08fb4a44b15042f45215864e20fc40b83291d2701a4008800f001a0ce490a8e93135d488e2f281b3082d4886194896ea4370044007800d0c6a259c90e921aa43f1e1c41c521d8b7a3b0a749c83f1426283c18d8011001e00343f883e71d26183c501921d1381280e5018011001e0034078836111fa24846cc90870ade26fc5e58966a43b0044007800d0c6a16f44b3921b8bda286a749ca0f14c2284c1f383c3107e1fbc3f8831b0022003c0068ea510760bdc20b808f036e3a4c4e085c10b721ae42574e93839603c47495215907e1fc4016802b001a48542e28f85243304e490bc1af039d4856752883b05ee105c0db81ad0271484e30d8fe2a4231d0439f8074a41f089432e836301ee215a906c38d241703841a6520987860d42903c5a11ccf399c3565205891a011c3568d0d9a1a1312901c22501e212340238d3f12c2259463c88b511fe0984097842306c94806248849316fd47fe1ef83e100e947f647f87d2a3f7057c2f451f9888612d28fbc6191f8d47d60788acaa3e70eec15e83c0a3e30f2480451ef8f3247b661487dca3d7084c34c51e98caa479e8bf867aa3cb1f5c05c83350085478e66089a8a3bf0f440e38430a3b70d848e983f1110d375641489e71b252fae20683b88b27084c3a0873f06960d3c0c780748aab19a45f543578ff21c8432b87591baa20941ab86a9131a36f463889ab101e10843cd43578eb21fe46ea882523b60f9441186570e4200ec2aa853123be26ac4d48e971b7a32c46388be30cf633e4676880f086a086428a8183056247548f1892d092a164c1ab51e38a2a08640eb8cb107ca249442984610ada0d5e3ed88e9154e0c6c1ab8a8323c30e041b951d5807647528efc7f90eb2375441187210c961e626eac7590cae1fe439089ed13d627bc74b8dbd18e2393c5f1867b19f233b46ea880f23560ac40eb851503063d9644188c7040115563ac86570ff21c842aa882313da27bc74b8e4f1eca19ea2aac48d09061d64307855523562a4c4d58e97196239ec54787db154e47762de85ae8aab1d643fc872123ba1e6c2aa8cf912fe2ec461c89e1104a108440751dd80761d6432b87f90e4226ac4d489a71d2e31c461c8be30cf633e440788250562116c0c191db23ab21f48ea455580761d6432b87f90e421e643cd8555097219ec4bf8bb118722784412880f23b647540c182ad10f9476e3ac872105ba0b54676898b0f3547665c888bf06c20d7c32e80e901da2e028ebc1b1022d475629881a716f9474e1b082dd06c5) (ReplayFast.packedGroup 6 0x101407683608aa7116c2a9522d8fbe36742d052298e6a00c401786e70d3d242e430890a9407284c1fe831d0c36280a910c8ff06c5466607c859ea25336746cc4eb197220d8a749c63b0bc533ee3fe9198996f0894640cc810fb917d6307883c8803200420040698022003c006806924bd10062008f4682f71d7c67d4175885e05ec214406d830601ae0be842a80d348b418d8011001e003474989c3172249941b080e706be01b40ba801f13f200840348559136a01ac2fa915501f203b44e08a070b8616ca2fad2650022003c0068e93139e21b40e4842b078e4882035c21900d600ac01782cf044208b418a8a0b14561b841404069a4ca0044007800d1d26273c43689cb1c9e49b40ba801f00d21e84894842880d301a40068011001e49bc4b39229196e3a4c4e689791d62286c5008021245a41bc45289c317220c6c932835f04320d840738ba5249e05d400f89f9005a00ac01782fb1e560c24505828124e6194c0e281cb16fa281c07e813b0b2217d42cd85cf09261b8451552738022003c0068cb713723a4c7588a1b14020084916906f0636270c5c8926506c2273c436926d02ea007c4fc81a50c9a2df421585350786356c8f7522da4ca0044007800d1d26273c4368175003e0c1c93984288f5b1c9483740938ebe187c411406d812601b43d640938022003c006860f02ea007c74989c3187201b451d89cf10da2e444e58e4f138a3304936924f063628044fc802101261c7c39e8a271d62205c50d83c319120fcc93887c706c20d7c415842b0cfa19ec3af819703ae115c5bf4093902649b2036d26d01261c7c036881287570eac14f406da4ee0f0c1aa8011001a1f54034802d005601b441792170e2e1c541d585410a16284c31d863507ce0ce408e922d0272281a93bc81924d9024e008800f001a024c301836881270044007800d02ea007c74989cb1c9e273c4368093060e1e8493992758ca210c2939c011001e00341e2922081270044007800d24de3ac44b38a1b0c6a024c2b38a1ea4e30c047a5879aa4df0044007800d0bda0da2049c011001e003465b89b91d26270c5d2860f02ea007c50089f9004218ec31c86350126287c167859f0b3603e47e591ef0a662df4758906f143549b6008800f001a496271dc62d1c7549a61e4880ea49f0044007800d24be0044007800d24d203dc07489c1140e493c4df926b8b7e3b0a927d26901d2281c073924f0022003c0068069005a00ac2f6860112ce26ec40b9229067204e2927c011001e003493480e9140e03dc4e080a90162039c3ea8031005e493c7498a3b138a311c2c185ed0c02259c4dd86350b66170c50b845d20e2289a932c011001e0034932526986360044007800d1d26270c5c8836124cb0f9c910526190fa06945be524f90361eb60ba8cb7109505d6008800f001a32dc4dc831b00d200b4015926114761f7c4e289c3188e2e447588a1b249e289c1938a0f07e60d84073926902ea49942b680f7015203a44e08583140e11742f689b512ce170c914813a82eb498451d8175001a003c0088327141e0fcc65b89b90fbe270c5c8831b06be08643ea802b005e08741158a0b14561b6c14087ad0d8949a69278a271d62286c008800f001a32dc4dc87df13860c6c2b5865924d222fa932d261147600340078011064e283c1f98cb713721f7c4e18b9118720c6c50089f90042214c9348f49104a32847a58b7ca49f0034007801124ca26ec3ea8031005e493a934c011001e00349308a3b10024882933c2df05662e72932c80724c205d465b8846a4c7100c7a58824a4c305d4008800f001a210492cd1d91375492e14d8716a3b30044007800d0c020da675889be82eb0da451d800d001e00440ba89bb24b220e441b81bb196e26e43ea91d90c72024c76282ef14260f243fe874b13b54766006800f002229c44dd417582ea0ce440b45f5806200b4008800f001a159c2fa436982ea0044007800d1d26270c5c88c39063628044fc8031005a0da41938a0f07e60d841948a1310023f8c5c38ca1034a3d2c5be8863134a17d45c88f4b06be1e3c008800f001a4764925897aa3b328044fc8011001e008400686db071226844d7822b216647621b4c011001e00341b4925f864e26f21b4c011001a003c92c87d502ea3a4c4e18b9106d21b144d089cf10da0c6c015802f07e60d7c1128a0b05020bec21783890022003c006925d839626ba1b4c31b04320da4507925b87e60d7a92cce930022003c006876f14761d5c4e589c3177630e471f896f065e283c1f99259104a1f1c3ab8011001e00343b686a9134138fe4008e3ea4b3120c5c88c390022003c006831b07e60d8441580e70c1e16642dc89c0a49f1d1c34e524b844a1d9a764c76d21793a4e008800f001a32dc530c7df137117d62c689be877b06ec0da83bc85b7039c0df813882eb0ca41938a611426283c1e18e931d9228ec9258eb114360044007800d196e26e4400831b140227e401087df138a270c4e7890318722e444368ee7073a20946508361085610a40d082db02ea0a8c5be887d111217d4876524b8022003c0068cb71372284c6278fe29d933a4c53083c300d200b40158ec918b6485c9168a07027216a4927522d8022003c0068cb7137248660e59215997210aa764cc5b143e3a4c1938a0f00d200b4015800d1f0a3b2490c8a06a27f)))) (q (q (q (ReplayFast.packedGroup 6 0x3e5a8e7c6df239d48a62b385a0a43b178c2a48714a3b31e1431c883ca34b06640cd8826a1631dfc366507185d20c5280bc24b05ea4a3a6f3c83d0f4e20ea530c2f3049528ce17a824a943710a44078a1798e2244a507c7e31396393c6c94a0b853e1c72503c21906f5275e125837a90ab0b74169842884b70df41b9417d8022003400791d9234a26ea017c66320e100b650b8a2f04b6289c0169229141500b6008800d001e281c4d08069005a00bc1a883c313ae283c42a89b9140227e401087e31396270c4e78bbb172221b4214842b06060bf4112835f0f9e0d9435686ab032e42c4299817d202d281e12d8a27142e28bc018802f0d9e219a12dc011001e003442a89b9142e28bc4eb8a0f005600bc3ef89c3139e2e444368d41085210ac17d825b136a28cc50f8a070de64874143821907122982503c9d70022003c006885513721f7c4e7886d1a8210ac214922f055e280401081c9140e146443f4a078022003c00688551372283c3ef89c5188e270c5c88ba513ae273c4368d41085648bc21482af04b626d45038a33143e25ec17e8de71436072492c8567139631e44fc802110ea227402580cb0b0619e422b825f043a215a92cc567141e28044fc802101e207046cc85a10a62405e4439016946728cc008800f001a170c92e4a0793ae283c008800f001a28cc190836101d203dc50385c31381490e190856d129548be008800d001e096c4da89d7141e21544dc8a330fbe273c4368d4108520bec4e28cc1142e28bc8588219243a25ec12a82250cfa28ac3e386550db21db44ed86c71376134439b87be9bcf21545198069005a00bc2e48de6a43b00ac01786f30501096e4eb8011001e003442a89b90fbe273c4368d41085227146608a1704b642c4169922f243a116c341867b03ae095432b823106162334478522f8022003c00688551372350412d90b10432275c3ef89cf10da10a417d89c51982285c517802b005e0aac1818be3141628ac36d8280a43b275c008800f001a21544dc87df139e21b46a0842904b642c4169842b1396318c4e28cc1142e2804010817d10fa23bc90e830b1436095484750b1941e0044007800d10aa26e43ef89c31722275c1af8fdd0f9625bc4ed922e84b70044007800d10aa26e44eb8a0f0fbe273c4368d41085610a44e18b911396318c4e28cc1140227e401082af02fa146443f887b118a42c41b2835f032e1f3c190831f10ae114c33f820104b60bf426384c30a56221a858ca010a3200844eb8011001e003442a89b90fbe273c4368d4108520abc215817d10fa23bc4e58c63142e0b4c90e830b1436096422e90b0a45f4a844dd521d83920b4c0e28069005a00bc1a78a1710aa28044fc802110f621f444388ef0616094c12c839124d643ac50f4d4180d200b40179208974f11749218850942f0044007800d10aa26e44eb8a0f005a00ac01787df1386273c5c8886d25460f0c214842b05f60c240df81cb1416281c1c4813904fa039c10c836493af0044007800d13ae283a501c797086121565078011001e003442a89d787ce48ba42ac011001e003442a801f00d200b4017834f071a26bc1c5897b06a20f0c51989d7138248742e08a1b142e072c02385590856245445789370262160426349d78022003c0068069005a00bc1a7838b12f6215400f8309071a26bc1a883c3141e03c495289d706c12156008800d001e01a4016802f069e0e344d78a330fd20d445078ba7147647644dd83d910aa280c50f485580d200b40178351001a003c00891d913760f645098801141e0c741f9834f071a26bc1c5897b078628cc50089f9243a170450d8a170396011c6bf89151226244445788f9120630e409781311fba10141cf8ca1104e03a4064822110a92e9e5198069005a00bc1a787e91a820f945d34d41802200340078d4124b227026a0c011001a003c6a089a1141e01a4016802f069e0e2c4bd8225071a26bc078836511f24ab2952c011001a003c9528a0e9a83283c5198069005a00bc1a787eb0eea4a9c50f8011001a003c1c689af01e21fa49548d41255b24541a892ab878635f26a0c8f912be3502954c3e518e54a9e008800d001e49665e29258a54b0c74917c96f1d874a8492c4a33801a003c0088a0f14660c744b792a113763b0c91752a380d200b40178350a54301a4016802f253b0f641a84a61935e03c41b24a33941e01a40168011001e00340178a3307ce25bc1a883d924b128ce034802d0022003c006802f14c223e447f8915139e1f7c5194a618022003c006929d122a32c4530929d141e0d7c1b080e700d200b4008800f001a00bc1a7838b071a25ec4d7822501e228ac4e08be91d86285c50d8047122a24dc4578011001e00340e5813123b226ec94f801f0ab2160483d529f908a3352519ca33069e0d441c683c31afa26ba94eca0f06c2039c034802d00560044007800d005e0d441e1842b037e04ec92e46cb8eae1b2a94dc6690d8d4a662ac879ea52f0aac2144caf90da32ba94ac6db0d894a4e8c08048a52314c4354528f85da1c5a946c8cd04614a2e17b841ea5130a6c20783c0a50f32b421552858c5a12242cd52839b3a3112940c75724ff183c41b527d8356047293dc6df0fe549e614d83c0a4ef18446cc52738c32436a936c83f102d49965c88970a4bf09243664405880a0d840d28826a49f) (ReplayFast.packedGroup 6 0x166c76991590a2a17cc2308923125224ac43c8497144e0132968c44f0b0e16340e587df139a32ec061812b01e22a1407585910fb2047c2ea84b713862e942bd8a3d13fe4b44307851522b21184491884f03aa036c1938f8d12c5456621a9158a5a317942f1858d016e14247ca8962a59f113c2bd9175086a1f8c4e68cbb039628f44ff812b026203ac25d851508c2248c494884f10f207ec02652cd889e1634061813122e612ec54652cb8e3e1e4c8ffc819078610c2006c00d23fd472600691c88ea700343a95211801a484240ac00d1029164e0068592a3cb00348f24ee1801a3b82851c00d214541fe006907ea14b00348524fc1801a3f027ddc00d1f753f360068fcc811300340444f93801a3e4a7dcc00d1f71021e0068086807f003401f408b801a022a020c00d00813ebe0068fae808700340214a5d801a29723a4c00d0e913bce0068ef29ea300347a84ecb801a3b2a3a7c00d0e9d2f760068bdc80eb003403a4ba1801a2e825c6c00d17192e8e0068ba2a5931b8455052c78faa42c2962c52508f54b0e0718588a5831ffc3128822875b3bfc1d652bf8b9204ea95ec00d257d0eb6006808910320eac1d687d501160d042c6871b22c3147428543ab857a0eaa89ec2c306290eb6006808710324af44b183410b1a0eb48ff83e10a3a44f21d6c00d07b60eb41ee9160a57f16f47d752bd8bca2f2495cc18902d149063ff8615192948ee15d829ea27f003491d4eff9dfe26e489f87dca2cf19a4858513f801a273c43689c31722272c72789c51982459c39e89970e6e007c77f89b912c62e340b9871f0066253c48792b9137a49048f7879b1b263b8c2a88301060e21ec441913f118e3dc48ed52b9801a010401f8c4d06f60ddc4bd83e506fe49be184926da32226ba920c00d22ce3bfc4dc8737003e1cf44cb8963171a1c7c00687dd139e21b44e68cbb138a33043ab83e10082010c019894f121e3d844d08be30eb607e41a880c301ba038c4d789bf039634f43ae812b01da425a8b3c00d1dfe26e44b18b8d0e6e007c39e89970e861c7c3ea8329064e25bc4de9167136e20041fe87dd138630e4412923b8eae1d6452e89a0a2cf003419389bd065225bc18d87d5010e02240458033129e243c20b83e70fba27144e589c31982393c5c88ba524e20d7c1b0913f0eae3ed452e883d0a16268430786350cae1d6c35389c10cf6166c21b8e32a27f00343ee89cb1c9e05cc01f803d0066243c8f7879b1b261564183897b136a455407680f9135e27041c480dd0b8604fa77fc00d12c62e341f0926d1dfd3e5e1a683510716085a77fc00d007e01045f689bd12c62e341f08737003e1d0c3a2873d0e3e021c044803d136e107c18a83f31dfe3e5c1a6834b030e085c645828512de1b7c37a8801134226d43ac85591db13e5e00683e1003e010c01e808b071a0e2c4d7897b042e0c241a880e308fe205c3f4856309d246444da9241122d3bfe0068963171a26dc01f804117da26f41f0831b1dfe0cf41c689af102e00343f48faf0b1227044df861b0ace38e277fc00d136e0ca44b78801063600fc0208bed137a0fcc39b801f0e8a022418a8963171a0f8439e89970e3e00f4019894f121e3b0c77f80c301ba0d0c4d7827d039625ec1849191122a245c4888e97115e23e47278c39025604c4938924f06be32840748b7d04ae459a77fc00d007e01045f689bd132e00f47c082850fca1b7c37a8faf0b1204fc4d089b5138226fc4d7856724753b0e1f088169a831bd42e84a2b83ba08c2363c6690eda1b1a513c657142628045138a2a94771684298859e94032f8c4e88a009457413c5be825d055e21f2513c22321361aaa50fc0ef0b3e066c0954a1383fe28060fd8b9693f303c409547a9822a0dd21b4c6690f06492a034c80f0f8e19f2006c069001a2ea4515417d83620462016c71f0cf900367cb802d06fa0032018c48d005715bc308859a804318dc2d94011895e16e2007c21901ce0dea006ca13143e0044007800d12f605f4513803100560da42bd8567140226e43ed89cb138627346318ba512f227e44d785d3039630ec4da80210b363bfc329402180220034007817d144e25ec5098a1f06d228044dc87db1396318c4fc89af187626d42bd85d30d4200c4015860f0c36184451d8021090613a427686f90f6a1ea441b4a019f2e0e040164369801a0044007836893f33e5c1bf802c8a1f0c0c0ff825c8043284c50f856702fa289c008800f001a25ec32b87db13962eec4e18ba517fe271466089cd140227e401085a11d9a03bc0758223209e2df422b888f128219ec28784f69877123422e91269427284c008800f001a3b0a517c7db0ff230ea509c02d0022003c0068f9714260e041bf89b9135e1f6c4e7886d1a8228bc51d4d419a8235fa517cd410022003c0068f97005a49bc1c089b906fe26bc3ed89cf10da1a8431a8011001e00344bd81cb1a8a10ac18483e5145e4ae489f883ca4df0044007800d24de259a95dc3e510754ae60168069001e023408a89d6a56f04541bd52b58c5a3412959c357003d4ac64af90b4a55315bc95452af8a9a0bec3df52ad88a6196433f4d3381ce34ca954c6250b3d4a9e4388048a54b0c0484b526b81ce49aa951cd2313754a861fb8b9ca51f1ffc3128826a4d70f941ba525d908220ea92cc56f245f18442cf4f9780d2)) (q (ReplayFast.packedGroup 6 0x16440428e65153a186c2428a9121ee208c3ab86c3182212b287bca9d0106020404280670f8e1ffc3fc880115322ab45448587089e11ec33d84450e3e17a438d8f1b875e2062242c0e7147a028404f809513fe159c22e859b0b06120c24280c30302437409d8a7d01e2048c54284c70a261b2410c823f1502284c12f4e65979e2a345b48aa10d961f7c4e18c39174a28f404a89ff1cca2ab43fc861b104e208c0d1875705c23c6c38f89db030643dc54885670c124a145be83cf10f943de8678591010a43da78dc61b0b22021478d869708de43de25686c29e372a442b38f1b0b35399639e8bcf16d22a8436587df139631e44e28c470d3207e434b844f01ce2a34050809f00ce47ac1068a811cca2a4423c85670b06110c061813b14fa011c12f82190d9139962378be112c51b2e36590f7152136a60a18141016a04724adc71f0f7d1b2e7328bcf16d22a8430d8ccd0b3e168c3e487cd0ae6120c3ef89c312b62e443ab86cb0432165c542823f0d862a043308da8a20f1cf455650f78fb6270c5d290b49ccb399430d8d9e9ccb2da455087db139a32ec732856715221b545e78a8d0b122a0406180e114fa011c0964e65979e019c54e861b0fb6256c4e289c30eae33045d2859f210e1f345488587089e11ec6e78b769b531f6c4e18c390c36209c4e28cc10b0e2a3454e8a3d012a27fc033844f08f619fc22381fb220e303e7248a88979f2da45508a3d014a027c4ff84b7181e2a7430d8bcf0dc21b643ed8a81154a27144e18cc1174a36a42d1859f12b6120c3e685730ae21d7c2748497089e24b433f81fb10a536a65b48c0f179e1f6c4e18ba51872272c63c89c5188e33040738aa10db22a943708a810c362a7405280a1013e36a453e813b1ce22a1407c80f71cca113c27484830b36159c87b4e65818639942c190f781c22a42738c09f01420dfc0a04da981ce2a8436c8aa50dc22a0430d8a9d096e28f4052809f012a27fc03380f101de03ac5428da909d2113c7388e65152211fc2cd85830866060487b87c70cf619fc3918a12a1ef2a843348a3d012a27fc41188270eae1d7c3668219263536a624186bd093a166c60d87c91b520dea738c66908ce133487b882b07ca3b9473850f78cd21d5c36682451ce3391c4b14e65947a02544ff87c90f9a15c4411867f0ec21d7c0fd8b7e979f2da4607861b153a2a8451e80a50146027c04a89ff00ce13bc27884830886113c23f87df138a270c6608c39174a166c2d187c90f9a15cc2b880e71046209c3ab83e505c2068c5e78a7d1f8e2a1460d837b047e2a0433d867f0e3e07ec3df8853154a1d7c5be4bcf8142027c09d80d5179e4b8c7384c0f96d22a84052809f0da6303c2778a91090633342b3861b0b352da651e80a5013e02544ff861b0fb627144e589c3188e2eec61c8ba516d2389c5468e651522159c843859b090612442498e1f09de113c37686e50b062a0455290dd0eb2208c41587c7034643da713cba5187228f405280a3012a27fc2468c450b4646743e487cd0ae615c43ab87590ec6209c3568aa503461cd48278e270f7d399635085911cca1b9423a8aa51c3e1d648ce4b698c361f6c4e18ba50b22206c04280810c922da453e8d29264d2da654e87db13862e9440d85910102021432493270b1245fc3ed89cd12f2270c61c89c51982195c51e8095010602044ff80850cf619fc38f82b31cd62a645b48aad0ff235e41ab86070e564ad4672876500c221f44a48b7d0346469476f93298ab6194a5b4c06500ce20642f283d916d139ae3ed89c3174a30e44e28657147a02544ff87ff0ade4a3c9548e6b1296166c17080ef01d6076c9005327810602040428a910ace166c70f8bf10bda178c54c532589de47e427853238e7e11b438a854708994c861e48ae4a5cb1b54972531f870a1fba98ec3d906520ee22cbc7d10b2d42b64e18b910f960d8c07b80f106be068c3e389cb177631e4355848d1e96480444381fb10e242b298dc497125a24c4429886303f60b5412e518796ee461a88cc37714c20dd251fc3e7063a28fc88c839ca6330a7438d5311869e0d2c0c79310a62f0ca41a5931587aa0f5c03a53138656199c1a7834b0d321a6c0c7852526230b2c03a530f90c626925cfc6710e0a0b245cf8ef2a61b0cd419b89bca617103c984c78710794c1e36f8c42a4672f9c5d2919d0b36168c3b187cd0ae215cc919519d97ce2e948ce530587160e3402853038cce1a72980c63725ff058c2f252fd8b7a161a831c57520c54bee194920a9fdb177c0cf81791fd94be640b881307ba1d3a761cec317194bde36d92f5847a1b12979c72b1ad14bc654280150026005c4de52ef8372045a976c64d24294bae4128ca1234a0b5c5be52e99616365c57b52e7865a19a41958a5d064e0ca47da851f088a112436186cd04923904972c6db0ea900a601480270d054b8e36286c3093a091402152e1a4860c7c42b44c187fa2e1c1af875709814b7e06d80e302d5489691285e4a5bb29f400a8017002626ba96dd18d06be0d8411280f11585463659a918d15fd4b666de89ab1ae14b5e0e587dd139e21b496acd8d08554b4e1838b9ca5a3113c3ef89cd12f232ec4e18ba513962eec63c89c5198216440e5811f0af61f6451e8095010602044ff80850b1a161c06185d5025604c425b80ef01d64b4454c856f0c22) (ReplayFast.packedGroup 6 0x2040328063010a4d340fc934386a20f8c5da9342a69b219455487db13962eec4e28cc10caa0294051809f193a361c5f28aa50e3e2a3437984eb1b221efa9a4cb990106020404280b701b6179454893438bee2a625ccc66910ca2aa45cc8ab10ff2198c54e860f100e02940518aa106ae1f6c55289c5138633046388c391046209c68287571bee0f943fc87d50caa28f404a89ff0e3e1c24407867b0cfa0f0c0c182b10a2a0ee48108a8897332e644038669269a4d2454693530cde19c44b1886515522a7438f86550fb62714660867b089e4d0a9a9c0a5013e1994372868b09d613c42d38fa6a69b019403386630ea94a0e94187daa693198c43284b700ce4cbc30086710cde2a444b1934d0b0e163406a85d497332e649a45351928e156a9a7c587179d4d360418081010a18d49a5c5f115314d26338866f12c64d0e3008a91264f036c2c64b99888e019c3318a9d266e11ec9938aa51732137c9a0532790ca2aa422786550e4230ac33d4b99814a028c3df882f0f8921964329326923721b482448659236019c339886517324d0a99dcbbb13de35e2432ca9110ca2a9499d891b0fca0294051934b26921f029a5c865154a4cec48d87e50f46204c5b4533b90ca2a9405280a326761efc9a4c73716d14cee4328aa5014a028c38193350f893a563f4828490cb19cc0338865155a3a54997933b15224d1e2c68b9981b62e6299dc86516d13a5648d8e878b8e2f3a6a0c70d0bc5219633488650ce6246c3ea80a1013e020c040808500ce3a5440988170e0e1c0c1ec86710cde3bfc7438ab11d4a20e420b83810c861fbc2f480bb016e04e488c93431a813a1e74a881707b22a24409871f10ca2a543348aa10146027c7438e3f13da27bc6de8e4f19ee33b46c9848d04322a0454686f507160a1274ac865152a19a455086731236029404f80670fca20fc5588e870c36387c4f6895f1b7a33dc8cf8483151a171c99b84ea90cb374c48d85c1151a15642de8a910b8a29f432a886512fe261c61c89791d2a4cec8f187570eb22ac441b81cb1a213a5638f8721155a204c40c883f07b22ac45448e871c7d219648d85bd152217045468d4b0faa1954051809f0cf619fc73d871f03f22ab440988190fd21f9441f83d9069e0a1c5588a8901862a047438e3f1d2a21929a2c7e90fca0a1a9a1c5c7265e163248dc91b1522161c22393418b124cfe06d933d8ce2258a747ca170855246e747891b154a4cd64228b689237198c54e8e8f12364cd45468dd32677195430091e3155a1d6441f8ab0a66b019c2bd8663266e2a74747933515624ce641f8b68a66b4ccc99a8bbb13de387a99bc44708fd4cd6052809f09e213a435a848319ee2a8270fce871046200470f8a88a667020c04080850c1e186c54a85af0b6618542258a990bca19c405d89629237198c54e857b1d1e020c040808500ce1c7c3908aad107e206433486710cde2ac41e18aa112c611fc743891b19ee2eec4f78e3f1512387c3078615176a2a6270fc6710cde258c3ea808301020214411882b0ffe0f9454c81671d1217a248dc4831c3e2a542d785b50c1e044c0838a8514fa0fcc0e5891b10554cc60b385e89d1f198c7478ab10fe21fb49988aa51d0e4ccc55688130e3e19a46e351e38ab211743cc91e30cf54cce7478ab126622a9454e83571ba54cc63f680670dde4cbc2c38a911a462da26d7cdaf265b36fc4124e05814a028c7024e8f8cc64cb47478aad0faa0194338866f12c63e5c06d8bcea65f111c23d532d9d1e4cb26e3caa10f1e0e2c1c08a810df62a146c9898b1b8d4cb655687f1068e4cae2c48bcea64f198c54e4e8f8fe2020c040881710261c0c41c83811cc539c622392c49823252c47b8bae979f18045484b698c022ab2365c0a1013e02046d444858906155210dcbcf151a1f8c4e689210436186c8bc421b8fc6270c30d84850d962da45508c110daa2a043f189cb18f24c9c3678aa5179e2a3474788cd150a039c51e89ff1ce229f4075804710ae086c18482329d1f2f3c5468b691542121460886cf154a4ad461c86cb01ce1b5454087e3139631e49938a85147a02549958e8f1ce229f407780471116086e17f821b04c14cae51e809501ea222c3b083f510553a3e51e89ff10a622945e78a8d16d22a842428c110d9e2a9495a8c39264e1b5454086cb147a02543f189cb139e31e44368e8f01de011c445876105fe20ac16e82609d1f03ec0d181971d1d4c9e5b48aa1090a30443678aa50daa2a043658bcf151a28f404a89ff01f203dc3f189c318722e445d2931b0c3645e495a8b7f08061d84415531b863e087492d52b5974a30e4942875f1ccb1f244114c1198221b2c5e78a8d16d22a8454e861b0fb627144e589c31982311c63c8c6318722e947328a9121ee32245428b6915422a743ed89c31872186c5e789c51982304454686cb188e272c63c8c63174a399454890f7104e0f944e68cbb01ce0c9c1bd8375043208fc1bf8a8114fa162402382610186108c0984e6581ce028404f856708ba4a142c180c3030204ec53e80f101de048c54284c7064e144c73287c70ff220045f28aad151207e494e4e65864e28f404a89ff104e208c1f282e106f62df410c823f10fa143c5404c1196d2374a242cb69154219a45e78a8d16d22a8436587df138630e45d289cb18c631e44e28c471982))) (q (q (ReplayFast.packedGroup 6 0x2d4765522f90ca2aa46a086630fb6273c43689cb177633f41388067266e2e645568655014a027c27484830b5a1ab410c922f1032498453e83c317322ab40e5842b26924cce1ec8a88a4c3028404f8141068e04ea917c6550cc621945548d410fb6272c5dd8067266e029404f84e909061ab43548cfd04e216b422584f1014248bc53e813b0ce2034c4b1522f896e19c43318a9d10ca2aa46a08a910fb62714660871f17c6075c32a867b08ae0b7c4e68cbb0d422e645568a3d012a27fc4b18737014e2a9437c88530eb6094c43988cb16fa013411780ed038604ba67ec2710b5e16cc225933d1a822a440418081010a02ec2f287ad8bda2a62318c60f04e21a840428631125a1eb42d7492d889612ba3d6c2710d42350443280850bae19c4337934312c518c667e8663153a21945548d4115221f6c4e18b9113962eec4e28cc10c1e09c432a93330c6219ec22b87ad0ce219bc0eb81db12c61ab424185b902260d8c54247ad93962eec25b87ad0a6a273c436860f04e2164432a8a3d012a020c04089ff010a19c43378963014e214c42b892d092a1ab416f888b0c2e498454c896d8e0e178a3d6c2710b22195451e89ff0d521aac298849503ae24b442986710cde029c4b14631a66621945548d4115221f6c4e7886d13962eec30782710caa28f404a89ff0e3e0acc31886a90d56120c29885b90ce219bc930896302262a1411690968c6314d438f88651552350454887db139e21b44e58bbb0c1e09c42c88655147a025491786ad090616bc3d6896d24c22df43b285ed0c614cce25b8663153a21945548d4115221f6c4e7886d13962eec30782710b2219546168d8708ae4ccc35686ab090614c424a85af0f5a24b2999c6630caa21945548a9d1b0e1c7c6a08a91185a115c25b8cfd0fb6273c43689cd1976272c5dd860f04e2164451e809513fe48bc35484830a6212542d78931125e170c43c8a7d24c2222c11482230016013406281cb025149865cc8aad10320f0c0d3819b085548be16f922f034e066c9308621156149865cc8aad0e3e20641e18d7b154a1e4c216522f8a6a1d5c5cc8aad0e3e20641e1860f147a02545be87ad26662ac46bd883d154a0f943c984288f5b2e64556871f10320f0c2e18a7d0f5a2a946bd8ab1104235f23d6cd411522198c54e809513fe1eb267ec663153a21945548d4115221f6c4e58bbb0c1e09c42c886a10caa28f404a808501ce06942d985b90906112c25784d50d521ab42e1853505be29f444588a7245e30b422b8cfd0202029c99e522f843235045488663153a28f4051809f012a27fc0fc828121762a02138c663153a21945548d411522195451e809513fe2a542b387db138a272c4e18cc1188e318c5dd8ba517fe09c45468be510a211742468c450566160c35486ad0b42154c0c082df24c109c604286a11d0a198c4328aa91a822a4454a87db13862e942b38067266e029404f8083010213ac274827101ce167c3078671245e19bc4b18a99268f02ec2f2522f9a822a442b3922e9d0b112c25a42718cc62a744328aa9152a1f6c4e7886d13962eec5cc8aad0caa02544ff82711d0a1c7c40c83c307b22a249a4806d08520abc9a38c2d0a3221fc03088c513361cc499f83090d56075c10053479d0a2e6455686630e3e20641e18a9d10ca2aa46a08a91152a1f6c4e7886d07b22a249a48429055e271403688130caa272c5dd856713862e945ff8b910faa28f404a80830102018c4ff808508ae4d1c053832502d2252c719880110062a145588a9906f620cc2f253498faa0f941f3837b15094d1e6a08a910cc62a7422b845f173221943508a3d0142027c04a89ff10fe018442b899b03aa1cc4337878f12c61be42e9838901a604e29a0c2af08513a163318a9d10ca2aa46a08a910fb6273c43689c519821f5432a867b17c6117c22b934706f62a143318a9d0ce219bc4b180a703f2219455487db139e21b43508b99155a28f404a89ff26822a0437c8a131bca3a1403653478cc62a74338866f12c6029c0fc8d411522115c22f8a3d012a27fc1f29341150201b450953418146027c13e8d4110ca0e242e942718caa21945548d4115221f6c4e58bbb0ace270c5d28bff139e21b44e68cbb138a311c35087d5010608640f886ab04960944379826b04e22a941ba875d07ca19bc4b1834f1a822a4403685670faa28f404a89ff0186160c28a80d3069629f41e18a1f25a610a299fc71f0f2620641e184289a834d1c2238d41268139ae1bd827106e935064328aa900ce198c9a3932f0b762a542e48a7d09be113c54e8655014a028c0418081010a19a455087db138a270c6608c390cf619fc38f933f1562192430d8e1f1cd62a9454c8d410f7d4cfe5cc8aad0cc62a744328aa90cd22a849a3844f0caa1f6c4e28cc10cf61c7c40c83c30cfe07e44e7886d13962eec033932f0b9229f426f80a3013e379455281cb259610c435583090432314a995c167077d2e665cc86011522161c223933f26562e663318b98a687170c083801097332a744328aa90fb6270c61c89c5198219bc33889630caa0294051806726922e642c6844f265e19ec26f85bb0e3e1c8454a8aa50f7e1d5c3b78d7915612e66337867112c62a743348aa126922e6440387d5010602040328063010a019c5489337269a085c9a1534da6922e6440387d50106) (ReplayFast.packedGroup 6 0x1d5c6ca8aa90de21f0c3df884507160a14739825125ce1f5a739c0a3013e0a1c0f282849b2b2a143658aa50f2e1d5c3ef89c318722e444e28cc10fb20fcc40d8a3d012a27fc6ca8aa10cae1d8c3b28e730de62a348898aad0ff24bcc7a48c89110e4bb41e783d110f5444e0408083010a2a146968a991036107c13887370e2a1c5c28490f70bca183c644880119162a2287bc08100c643dc00c829d02d143de041806512c6059c14f4d2d8c2a34b27b8c449095d39ce05280a30f861efc39b88469b2b09c436d86c50432365492d47978f2e34765548c4f150a0fcc041881b0102107c04288251eea20ac71f87ff155a183c5448a990bc61794284816712c60a7498e47978d962a9454283f30f2e20943fc8aad1937211469147978d962a943788a8507e6028c04f808313da23e44af8e7307160a1c142820504a21e5c54a8d1d19362a42739c0830102021430786151c434d3454c4d1d9bf629f47938bae9937257c3788567186b12142cd47978ce6372c7108a91266a315a365c78f04a62a141f9881b147a02544ff86cb1552212c3ee89c5138627344e78cc118722e444bc886d02f61e5c0e58d1d085610bc1e182ad0602221c4458b7d1182233461a87590f263dc41b0925b01d208c485b81d71b0d30d654283f31eea205c556479795521f744e18ba5172230e44e58c63138a33041f9867314fa1e5c5488c351ce620ac073860f0c362a542df85b2986b29f41f9817b04a609c451e80950eae1d843ac8aa1186a2a542df92a521ee2a347a48c890ab2221c30788710b5e01248894c3584e2186c65387c90f96166c61a925a8f2f2aa43ee89c3174a30e4138857b0f2e2a5430d85670436166c41585cf09061d5c3ac8c9b15411e5e53e87dd13862e4461c82530b221e5c54685c3254a39cc632882aa54b09c43ab875915421b8466e4d1d87e618840e28d1c8f2f1f744e18c3902f6272c6318e4f138a330404a89ff0ab2117426384bf009221c4439892b0f2e12643ac91ef1dc61c94301887c8f2f02544ff8659255a2144159906e8d971e3c40d867304e2028c050809f01060194042937915221b2c3cb8a7d071e17140a189851886329442486df151a2a843c687590cae478c38f871710320d241ec90af04f91e5e365867326f22a4454283f3147a0254041808113fe02140e587970c1e187c310861515324e0448a842b085e0ab49525381823e020449b93810ab2117425f84830b724d1c08b5381951a4dfe37a93638b82310a3cbc1cb04a60fcc04a89ff26fe27b44f889f31d2e23e44bc886d0c06194c215842f0aae1544156879726c621fc92788c51ee14dfe1f98271191220ac40087570eb22a2455086df0d8a1f5c3618239066e12a44b1537d87e625944af886d12ea27b468e46cb8ce64de45488a85152a186c2b386cb14fa38e46cc87cb26f7257c4f68ca68d9719cc9bc8a91152a159c1298a8507e6047c1c786cb0b9a2a3422e937b0c3609c461c8ba5105631142cd87571542120c36f86c2a6f7156430d8a3d012a25c44d38911126601b432985ff098e12fc0e28049091221c49b188870ec21e7a9bcca8526e22a342ac8e21152a4de453e85cb071e1b2a9bcc61b07e64dde0e5886526eb25c43294e2180ce4bf42de8ebf08f6110c71085b4a6e71b7c128827ca6e3171c6524db38c362ebc6d98fc6a6df15bc3128c44a6db09c43eb536b8bfa17ec43e4a6d88de29b29b4c78d0e2d4d9e41393658346167a706c5670142027c1c68e0d02814d8e51e809513fe4b4e18092d2a6c31ca4183879aa6bf1cd454e4dd7814a028c3ba8dd6a6bb1b443f7535b97da107a9acc76108063dd29abc3cf0e52276a9aac0ef0c5e167a864c5352191324e5d28c3919254d4e1068350985f113c617534d84e202fa9a4c5091ced02fe2f285e30a121f5c05f8e83066a258a934c7fd24d14d0e1848fc4a67b0f3c214533386520d42296c52d0a6a1e6270fc1f917c537ae1f98bae9ba714242f14d419bd610a25ccc0830102363c731486598722e4441387cb175d18c61ec8d5a84e309c46e9458188ba30b2138cb99155a219455486310fb627344e7897910da387c55885810e3e20646bd83c3154a09c453e8cfd8396280a138ccfd1a822a4470f8ab10ce219bc4b182710d42020c0408085267a4d0a501ca030ca516063318a9d10ca2aa46a08a9119fa1f6c4e7886d139a32ec4e28cc104e2195451e809513fe19ec4288be308be115c54685c30ce219bc53e8963014e180c0e58a011a7a160443f813110ea013270fc663153a21945548d41152233f43ed89c3187218c470f89cf10da273465d89c5198209c432a8a3d012a27fc3019349151a170c53e81cb0bfe4ccc33d8be308ae160469e81310ce219bc43f896310ea029c500804ca66721945548cfd04e22e645568d4115221f6c4e18c390c62387c3019349151a170c53e89cf10da1c7c40c83c31afe4cca9a4c663153a21945548d4115221f6c4e28cc11732195404a89ff17ca21442ff922f8566418267eccfd04e2198c54e886515521a846a08a9117322ab432a80850fb627144e18cc1172248bc546892d10a216d438f80e710324d240868a8517322ab41ec8a891ac30c746b05349878621945548d4115221f6c4e7886d04e22e6455680830102021453e83d9151235fc558933d8bda18d454c5261869e)) (q (ReplayFast.packedGroup 6 0x1c5c36290af23ca162244fcd1d0ce61b2c558806500ce12dc44f8aa512122aa47b38a810dbe2e643aa82710106019404280670efe1c5c38a86c50d86112411c90af095a258c2858167193d2e664848aa91a3a227c5528f6715021b2c558883f102e2e646d04f678396156404a89ff008e0c249bc826111b631e46818cbb1276245c4d5813120f613146a291910f421e7c0bf845b056a0b848ea49098d962ac487b889f154a15640e587e3139a273c4bc886d0ca6183c484871f0efe20f41f292d49213227c552855903961f8c4e689790ca6183c4e7886d13862e444e58e4f0d962ac487b88071a3a28f404a87990f4214b43ab8301060e20f41f2842b03063d9c5428fdd06ca0f4c07689089ecf227c55285590fc627344bc86cb1396393c3cc87570f420c0474f8a81139e21b46318271047e1b342418f66a1ef227c55287d90ab21b2c5588aad0e4221340e587e31396273472789790f32375e9408652913f1b2c55880a50146020c03287751bae210444f8a810db61efc9738ba880d30f3c69e8068913f375c3658ab11b1e2aa43f189cd1976272c63c81cb10822ab468e80470a1e04bc09880a90c0202544ff86050c0e218444f80cc9baf1b2c5588d8f15521dd413880a50146020c3e186db1502375c3668f21049207bc5d44dd79bae2a14790c3271751375e24180470fc2272c4e189cd18c62e9465d84c521ee2a542548d531751363e4218dd69a3b363c5428f21151a086413893890d9a1b142418d1d0db61b5c5408aa9043a088402387e1139627346318cbb098a130c2a7845320ae28f404a89ff01da03a45bf50f781e23f1c327812e9a3b3c8410c82710d962ac49c486cd010a019c68e871f0e2a1c5c22484ad0a1618d487b85e4a61f196c0eb867c9bdb28f404a90269a3b1b2c7908a8d154a15646f6897513563474554821904e24e2436684830fba272c63191ef05be24547b3c4bf08b63d9a813d30f0ed53d9e3d08ab10d4202544ff81cb060e194c307852d107a1dac1f2899d1ece10aa68ecaa51bda26ac7909389204e1b2c558871f1a3a3ddc5565027843209c436286df1502409c5464ded9e422a342ac821904e24e2436684830d8a24dc65884c50fba011c6f68aa8a7131b2c3bf8ab09b1f1b2c558877f1e422a349c48aa91b1e2a0402386cb1562086413886cd0d8a120c36b8aa50ab24de4262860f126e3a944d58aad0e423a7a9c4cf21151a4e2402386cb156208640e587e3139a273c65d886d025e039c193837b07ca1034215842f15120f0c1e48309155a3b1c5525389864e2a0410c8c4d06fa039c1b983e50fba072c4e689cf197621b4095842b01860f0c1a64f2184323c845428e7f9cfe42c613886cb21622ac273fc271093a39fa790c2710d962ac410c93891e4223fc4e787dd27154e263658ab104e20864078938c9e431b2c558827104324e243e88f2115521f744e18ba521624e3e24184a30b422a529c4c21927114e3654a84a321614e261b083e527113c8613886cb1e422ac29c4c2710d962ac49c4938b95523c8636e8f20a71309c43658ab10fba270c5d2877f107a1b34307848309463f1c54a4c078eea301a9c3c0e701e2304c54a53858eca3dd416e8e2aa707330433d53819b7e20aa9bcc04703960c242ac865312ea25dc68189371c9e098c83d86791add4d362e5919aa5e70abc15a8430a54b0ab4185513b86fe0dd286dc61f21b53d9e0c1887c8d971b2c72ec32726d938b610b834a9c57195c3554e0d8c2a208a6ecc32723c136566278f749a3b1c8455286d71cb9303e0f282168d972a143658a81181e26445508d951a3936be392887a93230fcc32b822513221aaa6cacd951c562a9460786cb15022a141f983091b5e245c4888e4f18721e7c41585590c362a346e58a949b5f1b2c5408309181e36544038a8507e628f404a8175085e10a40e283c310321c7c3cd8f671356269c3e387cb10023a5c47c8c390cfa496c0bd81ff04420f4c484c90916f9303e6ca8c0f13da32c43ee8aa91bb236bc5504dd98eb22a944228e2c9b5f365454286cb1502303c4f68cb10fba2aa44f9886d13de393c4af8e970eae0fcc51e809513fe376455283090ebe1d8499f919102ea10bc2148e9f1ade29f40e285570c9e455454688870562372c2e689231dd6383454a4c0f950a09c46d78801181d444e1ec8dbb8e6e20626d7c0810106021469692a51531365654286cb15020fcc40d80a50146020c0408085155a1fe46ca8dbb0e422a9488987bf0f82211c3f286d70fce1bbc5508a8d0cae08946d787630eca44ec4f68d2d194e322454c8a950c1e178c7b885aea2770fcc51e80a1013e02544ff88f91b7a496c1b286ad063e0c8407384870282215c53e80ed111536be36b8daf154136ee0408083010a2a1455685f1153236543fc86cb15020fcc13892f3154a3d9c3ab8dbb0e2e142487b934d227632229a6c30913de27cc727886d1d3e4cd6328842e9ecf3d9c6c952f38102020c0428a85155a17c454c86cb150236543fc83f304e2444c9a487149b2b2ab4339806500ce1d5454286cb15020fcc3fc91130102020c04285f1153209c46ca8e76a54b3224307934ca2271d5c3b68825154227b432b8e73844a263a6cac27100c6006c28485e30e3a17a474c8fa28f2f09c473b46cb84e20294051809f010601943658aa50f2e) (q (ReplayFast.packedGroup 6 0x2a325e7caa90d962ac412b89090fb6270c5c88841154a018c53e8bcf1512357c542831d07ce0d7c6b58389150135ae54289cf10da272c7278a3d012a27fc91f830904420f0c1e283c71a7220647e58ea09abf018c1bf8a7c979f018c53e8bcf06fe2a125e7c39315521b2c558825712121f6c4e7886d139631e47278841154a018c53e8a3d012a0e241ec8a8110320c2438f87a10f3635bc29785571a722f3c6f68887044a21c40258260979f1b2c5588257121221045528309139e21b44e58c79100e02544ff83ef044210a40ba850f1217242c1e9490984ae24243c7884c92132a94556825700c629f413889091f221e9c3d78673179e18046af8a911a82461a5e7c063179e29f26afc6011a3a2a426a5c29d0e2d242648486cb15620294051871f0ede1efa484caa912121f6a12bcaa904ae2ab43f1889f12132714638926912122a22629c0e106a12f3e0708bce84af2aa46298257151935062e4858892c708dc1b9425784ae2a9440988170e3e0f0c1ec8d41150202840318a7d1a962a441c48a8904e2028c04f80830102019404287dd1396270c5dd8b91174a357c0698349050e09f43708219215e2a8471587570e3a17b454c850912c608dc75e8a849abf02840318a7d1a962a441c4809f010602040428f230286039c2e18a95210e49643078e209a970e242e480e11eb935063658ab10fb60c244e589cf1c9e21b46a04c539552095c552855910261c7c6298a8123da3a7a629cc5315513476070858c98a7314c54886cb1562204c38f806314fa028404f838901c2050c09c85bf01ce2a546af81f90fb6361c4e187cd0cae2e942cf8aa10efe49fa629cc2b00c629f43658ab110261c7c1c4881701060204428908f0cae07e45508da11ad6398a031cd1d00c62ab4629889f8d962ac43908e051549018e3658ab11a3a018c5d889cb131221b43ed8aa91026205c1e181cb08560f9441c889f07b22a9454487a307ce366c3f74d1d80c62ec44e586cb1562347441f8df89a3b018c5d889cb0d962ac455687db1552210c552872118a709c4629490984e23922031c909155a09c40318c538fae072c194832715122a143fe83c907ce3a3c407406380c62a943658ab10ede09c40418065010a019c38f87170e2a2e64285801d1f1a0ca414f4b9984e24d22501c42b08620b54185490980c62a9412bc6cb1bca2ac2031c0631542195c12b8aad0e4219ec2278c9d03f21e3c1388909109a1f5c5018a81269e028c04f934494070c241938329150a2a241e489dc9213018c5508a031552095c55686570e4219ec0e58b99151a113c300890915212e663ed89cd12f21c843658ab10ab2375c8f74a038d962ac40318aa10cae095c55687210cf6113c64e81f90ce6029404f81cb14062a041848b9907022a141128f67151a314c27884e91b8e120c3ab86ad107226541f28c9f90da4642629c44f00c62a8432b80a5013e352c3f585c7152a13ac54880f10906159c9034b998f1e018c33987ef0fe23a1c37d4a038d962ac432b80a3013e0e2c13e87ef0fe2086437a8d4b151a2a542ac848d0d5a264c96c89791bad095e12b889f155124ae0f787d6913f072c3658ab1107e204c40b83c30e3e020c04083d9151239745428e63063a0f9c41c842b0eae245448b88f91c9e2ebc6c98799152a2a042ac838b1e1a2a3212bc06315421f6c4e7886d139a32ec4e58bbb0cae227c0e582571c561aa410c892b0e3e20641e183d9086210ac544830907ca0f9c5408a85064e096a495c0631542195c5f1892b0cf5095e44f806315421f6c4e7886d139a32ec4e58bbb0fb219cc3c786570146027c0e592cb17c619ec0fc844f12561ab410c858d0b0e4b440618a95026216ec12b86f718a524ae0e592cf259a2a52484d17325a22a5244fc06315421f6c4e58e4f113e1d5c7718bbb0cae1aa47158a91139e21b44e68979012a27fc484871f0e4a20641e181cb1406215496b860323a924260318aa10fb6272c5dd86570d52120c7158a911c9e1f6408f80a5013e2f8c428867b0f321e6c9878a8d089e115c2a882ab04aa080427488c10ba624ac2c88494913f2a441388083010202147ca87d71aa60ca47da85090f591aee138808300ca206438b83d91f2a0a7a031c11f113e2a34484806315522e6437087dd13862e9435d8c9f09461af468e8a951cfe1f4454280f1271d34760318aa9113e2a345cc87dd13862e4468e84a30d7a2a5473f8d3b1509327e13886cd01063c841c88249003207bc0f28eca8d771aec35c90b09733018c484889f151a1b2c558811f0ce61dfc5cc40638d962ac43bf8909113e2a3436e8d1d0d962ac43398271014a027c03386c3093a11fc2788c9f1b1e1b743658ab104e21b0c24e8d530d8a19cc0328063048a0e0410b8a4d0fde0d2c8f2883f07c5363e36e82710d8612746a986c51522372c54a8567023e020c542824901e200640f2938f1d9625943f488ff10720f941b24c9f8d962ac44848a91113e2a3436e838b26721fba60dc98911ba49125ccc271014a027c03386c319ba12742e9847f09e124263658ab10efe227c54682710106242400e849d1f1a1b0c7b086e1064e0922484c9091552227c5468d1d17520c6c60d8a85270e317c1b14909913e2a3433986cb156209c4052809f0106019403386dd1b1e171c3f684f109de20fc23387550efe) (ReplayFast.packedGroup 6 0x159c6d887d30926124447f8e329c0b104c90f4c838c7a320a6fdc567091a11742ac917d188937e60318015002e004c4dd4df589da13bc290847e9bdf0ba41424ded836e2f4a6a1c04f050934ce17a80be99af04542d940bf80c602fa5f5c0630c7e3f5400a801325e2010401f837a89830c7426044f98cde13e25b4c3331edd2ac6031818700e92ab63e792e09427009c5094aa980764802154c7fd05512a9601c904e89f313e49914a6d888e29b2550ca2920b52a761c98fe2952b1ff48ca4a918a923eda546c77925ed2a263ff91c6950b19b47de4a8190023e7a53ec8011dcd28f6338931893ff0cbc5f5499f85da42ba4abc53f1ee11a2e3458e70875707cc1d541e783ce48ea3cbc0bb23ad1aee2a0871c8d23018c00a8013002e2682001c00308b105f605d817c88b3018c0098017002a2972138c0d50181086e0318cd6817f005483f40a5965a2d9c85a8b3a813f0e1c4f440858f8e208a040c4750b1901961fe8fdc80c7255c556808100c62a74138808500c62a7403280bf1519020e10c8fdc810302045548e5d150a018c54e8065151a1bb437287e315022a944e7886d0d7620641e183d9247e2a22040ce5d00c62a740328a8d1ca62a4404f8a95010627a40408a7c81072a541c68a7d00c62a740328a8d1ca62a44040cb6900c62a740328a8d1ca62a442b38a85010602047218aa5014a2ac441f881707860f647318a8910760f9c3078cb2814b03c40e5861b26fa42d204fc063153a019454686e9014a027c2e084f1017f11a43cb4067915e340c0978d3304bd01960318a9d00ca02fc35d821b00ca12dc138808300ce11e400e84450e360eac3eb421b8d76086c548881916d1086e0328063153a02fe138846f1ced02560e28d4280cb01940318a9d04e2021635d869680cb018c54e8271012a2a5405f8aa90dc61bac3688aa515022a8424686bb0d3a083404280650b36159c54884590b1901960318a9d010601944b08ba5177627fc10d408581060204042860f0c22388210dc48d0ab224cc26289a704e21c5c3ab910b0f3d02fe04a8a95096e018c54e87d9017e267c3488a3d1562086c2e78db59a3a175251ec063153a09c404180650efe1c5c0f389ff9cae0a7a4cfc063153a09c44cf40bf80c62a7413880bf133f1a7435dc0630d762a7205fc0bf00c62a743ec84b704261bfa228c32f081a0dca05fc095152a2a842468063153a09c43c786e7017e2a0472e8a8508a21a740fc87e3044a28f44ff89cb138631e45dd8b91174a1ab435787cd0f9e197c864909b0ed2483c4cf445180c62a7430d87e31396270c5dd8e268687168c050cbfd19c9025604a8aa5017e018c54e86e315521b3c55086e7150209c4041869d041a092c2288909150a08940318a9d0142039c3f089c317220d8c18d8d1e8143018c54e8271017e1a74050809f0fae0d0c19d813892130c9c086837f06ed11460318a9d04e202fc34e81f9155229f40238c61044a242205fc06326bd02560318a9d017e2aa437586d108a224544d580948d77255c8834095a5fa2a845408063153a020c04a8a85064e0e046f78da7041a092c88c83731b6a0f941a683c32065025697e8a910ab21aec53e8a3d012a27fc18481cb1d3e1e7c69c92f30eb635363ae90968d77018c54e82710142027c1c685c502863a7c38f869d08b30d0c3eb4451817e2aa40318a9d0dd61b442c892fd1b7a24dc47c8d03115e25545488aa11502156435d8a8521260c9c1c08def008e41ec22c84511b4e07e4106826304be4464182821f01ce35340964da7864e3b2c930801922311aee97e8a9100c62a743758a810d7629f40238da68d77018c54e86eb15021b4455082250142027c1c685c50286050406180e706c61f3c3e886ad0b0612ec6d340bf99521aec38f8063153a09c405f88190d3a09c419f87d6817f15644ba8aad017e194c30081cb1522413453e40bf84e2020c04080850c1e17c405f8a988d7726ac2ac89570f322ab40318a9d0eae1cf435d4de58ff2329a6ebc3c9247d372e237858c9b8f1bac6a94d9b8c3e34126c7c0e11abf0e241a74d25842634926a9c5cb18bb0e3c3f94bcf866e1f5a4abc083010202142f88a9904e21f5c1948956973307bc12449579d062e642f4489f84323172365c3810fdd095e0618cbb0261028e910899480c74db412b86cb15622f3c1a080630e3e20645568721113e210c5524063864e0cac5e7834301462a041948a89150a1b2c558825700c629f44ab8985107e210c5568aa5079249a450b923e92af0cac0418327179e0d0c05182490186018c53e82571bf62a446a983290d962ac42e285cd152a2a342b3845d0b06255c5d8867b0cae2a843bf92c708923ed25e7c06314fa095c1c6832d064e028404f80810272050c2e2811c8147095c0318a7d0146027c041838f26e60a1a12bc257121339745424257979e242433980651abe095c1f283e715120f6498e8329069635ae0f3821684af1b2c558825712122aa43ed89cf10da21045528d5f15020c2421483c3085e272c72788190e3e194474f4d5f9abe2a245e7890907b20ca41a581f9155224243ed89c519820f6419488190e3e2f8c6fa4d5f92122aa45e787db13862e444e28c471982018c53e80a30142027c1f3831d06be0d8410c80e7050a09f409c81f9018603841a4881915221c7c5d38be32592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b543624149829240629fec4a327f9515e0c4816ca8ab2fc4275499b8c7e266aa29ce8d182618fc31e8e82a8a319b433589bca89f2104691499b8c7a02fa399c06113361ccaa26c33306620eb2a25cb110ab21f8c6148e9ca89301041bd4905920a0e7aa23c331010d51160b28690a88723cc501544184760deaa1fc413082a005aa1ec6e1093a2dc2252c017094a3f5294ac775252950ee2848714a87312a40215437a80a50d401f52b7882a4adaa17d429285d50d625486cca867044ca02543185d21f02a17c1bb0a920bdca16c013002e26daa15c1b9284150a62a481bb05ee0052a13d2970606098aa12c1130b71508e1bb86cd28431e0c3c08e82a83f1ddc3bc8e82a83b1f0c3dd82c50625506e28492d0a8330c9c1be8ee8a82f0c2477c5415895212ac0098042a827005c0098015138150469ce84590d6a16e2851c247214616e2080c0a90201503e1e39154a81b213441d4cb999724f2aa05c28505060b0418a54098f0a20f2a03c32706fa394aa02c66d0cd600faa01cecb01ca01bc10b4c61808e3182a00c6c5048e000a9ffd2c50b194ff6370929aa7f7091c2098372a7f301540a053f7842a4c4434e4fd59faa16e29fac40d10794fce3b9830f0f7d4fc6196832b136d4fbe2b38db0a7db1c6438a81f5053d48b62b3922ca7d73b1441c877b1d051d3e1ec8d09069a03743a753e9847e0dda3dbc7b70f5e0b329f3cebf25fa063c2928074a7cb17942f1815f0a0201d29f1c8f911d2197471953e191ae26142e686faa7bf0e1c1c28050a7bb0f6c7a753db8dea171c9ecc3850fe54f5e1be832726214f562e386ef1d454f4e6b78ef524d14f4669c9154a79f081c34d53cd8a3a1c6a9e5c30923214dae102834aa05f1b1481786c8a377200c4e289c318e230e49b591bb0ebe18a441151bb952a46ea9b5c9c3187246a44e28c71152a200c4138ca10c564dac5be53c987ce0e7214cc29900294f1e36686c50da612b29e2c78b10714f0e3a98818a7830efc0d9816aa77f4edc59d53bd90324eee1ee93b987b601d29dbc5f116614ed642092f8a7671034228883d06f60e0c7c553b186964ebe6f08350a75b0a740fb53ab891a18945894bf7904a32845fb5341856a4d0294bc2b1252d0a4614883b8a7532e3440c53a7907220ec178854900254e961da8ec2a7471dc43b98012a60b4c14337867112f54c1638a871b05e21dc48724d4181aa3502031c06326094c460319310a62f018c98b52f980c64be2989c06326250036031800c8ea7018c3a9521180c6484240ac0631029164e03185929dc3018c7704bcb80c62f2a851c0632145429603190a49f83018c7e04fbb80c63eea7e6c0631f993ee60318fb8802b018c00a401380c6004a00bc063002d3f560318fd48e93018c3a44ef380c63bca7a8c0631ea11d3e031874e97bb018c5ee405180c60142029c06300a52f4e0318bd280eb018c03a4ba180c62e825c6c06317192e8e0318ba2a743159c5bc539f8ad615b45c0539d80c602fc0098017002a010c94d4db7870636da9cdc7370e314e661648350a1c7018c00b90e29d73018c31c863b1d714e5e41c8d3306f54e56031821323d61a6c2929310a7270fcc5b053918b5a3eb29c7cbe7172235649c6c7cf06c54e2e18482611a0624546eb4c1d983a1f729c4cc4f251d4c560319314a70f440c9c0ca1724d14df63ef83e718394dce0318b8d0e2d4db603183dd07b60ea403a85010bcd4396031801721c937b603183770d9237b4362535f8a86178a9a7c5b3269302d408b5193881e0ee4178883c9eab06ec7aa454f8916153c262517d8faa1b247c182f5049123568be85a091a70c248c88ac9071a10a41e18175155629cc51a8657044a464c585832925f60d2c59681f904ba23544698cc117ce2e445f1867f0d5a0d7c3918725086a21fc556c7cb1559464e32b8d39085205d47ee83c511f6393c5dd86ad0d5614cc3ae915523262df29a2c82b267336fc71553238eb24e04676531987e620aa97bc7cb0f92186c71c52e7a5c22d9c3fd8b48a5c31fe43ff8b46a5b32d7c3fc8b60a5af018c00980171dfd4b4638d871505e20a7a967c063002a004c00b896ea5931c549648718a59b0f9c71952cb80c61dbc7dc871910724b263388ec385de0a7a732c0631d86204a446cbbb13de264c49087590c36399462241478a7e112428540c790fa214c063814711192fee3708bfaa58f12b4940c01b023149fe3c5883c9dcf06c4773523b8cae214290fc2f705de1c5a900c1bb2329475e36786c4a3931b4c36251c782be0efa8cac1b30bc9442e027827ca20f08941158200983b273c43689c3172227144818c710ffa0f2418e9269152a3f741cf839d0a3205e443d885503ba307287bc4e709d642c602785d2a15f1dec41b50938906459a618cc311c5541fe10c8e2aa0b70444043504f8a6e43ea1b3c3fd063a0d9a7f1c2b906253f2e0e291549f7b38fc69892689f6f08e41414f9f848e1b127b8c94b13d620b25cfc0630a1214040af816700ea2e7c0444f6fa4d234c47d24f6798e249a27aec50909593c36583872116053b9e05d81689d1f018c41d8ded106d3a1e1f390f89c9711747254e8380c6004c8e44e7f8c022c9a73bc6570cf539c62f18e638a6e146c2b14e5d97e2178a729c23b06e5390e0e781d10316013c09f4e27870a0f040f6824a9c43) (ReplayFast.packedGroup 6 0x2704871897b0ace43f462a831b018636a698a83508f6f0b643db881907b60f741d4915f00e91ede8c394b124020b643db8da929ee529c1f2926d08ce265c04589b7137649bc37786dd003e0d5c348526f936e26ec3fc808b0c1e536a936d20129ee183c1f291892a0217a43ab8549285e0ed400b8df90ff21c6c4da950f0caa19a4348882d13da36f469092bd2825461ea58920105b21edc6d494f7294e113c41988350c6a18e45bb950129ae086ca65918922ce137c3488813132e195c1f28df9230e26e437786f5003e25ec390867b131234a4436926ea30f37e44cb83e524d936a63db94b124020b64a53809105ee103c20491872a02462426f84cd1a8216249a48bef0c911edea58920105b2529c1f2844f1ba62ed49f285e50bc602244cb808b052a0ea48c4881909be13746fc8da9136e53e438b86550cd21a441ab801f0dde438c9368c2b0f6d53e64db8089011637e41f287572a1236548714da9a94e0b645da8dd30112022c90085e5075220646fc8043007e137c2db83b327ca0a540378041007a178c1f2844f081a459c34886570fae1c3441b87b713122ec443689cb0fba26e468c86f50fce3de44bd81cf1b5249ba3dbd1e90cfe1c840fc87b7003d52c616c94a707ca2fc4a5593310bc6461ca808835285e152400b94b10c1e11f404589bb0ff253e4a84c6ef0dba1e32a80c719076a17a28c3c2f716ee022216cd4a7089e461c343921f2a1211bc900847505b254048c3950908de529c23a92010d0e487c22782d91522004c4dd950d0839543e00994faaa1b542490091870d0e487ca53844f08de11d416c8a91259e1ff400989b5008600cc4a7890f0436183c1f28833106a18d48b3871713821f5ca65869105120a7c246831b05420ae43e0801f0ab212fc49a893318c6240c5d2919d12ee0e942d1875b0eba1814897819d17390b6690f85e529fe05140b4896f02e601bc0c48ec310321c5c4dd82d9083937463718dd085b31ff43ab94ff136a00fc02080430066253c48785e30a0e0f9461391670ede2704348801f0fae123418d8559097e24d4499893712062f9c8ce89ab074a0e7c35786190c3a1e6416c82a7110e1c9c43d5509a30e1a1c90f94a72a1206ec548950d1bf25406a808812aa1b06eca85c013002e53a2a84d1870d0e487ca5383e51ba64cdc37686e90dca4654a7f897b1372007ca7591150786540e3f18cad206553fe7b58012a66f53c4a7f8478a30f529c99b92012a06461c40995072a0320cc20e5187aa0648048c3841ca9b732548715187aa0648045c58df9294e4cdc90095031716005c00989970436010c8b386910cae3a0c61383e5089e541c41a88332996461c26f926d1372536c20b526d802e004c3ed89c5139e3304436867b0e42007c3e082fb1a5249b28c3d1872a0211eaa83c5e30bca4624a63950589be1622a81d4a7266e0bdca7e8b77230e022426f8be0a97f2d3c5b28b63297e2d5a99bcbf1295653f453285e31522152499b950180e64b22532cbf114ca17a2a7fc07325a153f617b8fdb259153ee4db860f192a26e2a7cc9b9192a26daa7bc0130a824cc2a7ac7dd16c937a61968de8a9e716e42d785c50f2d53c628e844508f153be5828759160d4636575918d15a900960128a04a9db527c57f8d99156d53ae4dd94e98c0226faa73c091082d539642387c10ded538e69485892692036ca70d4390b69537e193834ea9bb18cc00b80131f5d536e2c48bed1a52036c08c54d981b60222a6bc4cd29a553565818b53158252d6a5a8fa4a9a7110c25654d1930e2ec449d89cb0fc22c6c59c918316ad533ea6587c10fca211aa66c3890699532e26e85210ac1497e36f925ea993004c00f4a65802e004c532847ea98f02dca5254c593c249a2a61c5b50c9153065bd9268a97f0d5c5ae54bd80e201cc1f154b984120b32a53d4a7240252e400a54bb8b4e12b2a5cc671243d52de42487f0a96b40ec8814297852e07daa59c40f08220052a58c819075217a2a57cf8f10022c2aa56c827104a521c3ac9488a95706ec0d985e6a95310542098014a94f19c428387152852178aa52c18702d1528e10281f69adb2cf45ad8d6d163d24ae49586cca9432ca42b38b36a93f2bfc2b38afca93b137c26685aea937180459254998fb6525e3008b2aa92b46145b354939cfe2d626fbc3131bed52461c5936aa91f0e2c1a5548d96ce186c59d548b8c362ccaa44c61b1669521e5b0861b166d521681d93caa9072d542468b18a903186c59c547f8cda1f5aa3ec84b102551ee28e8a3ca8f30f7403a513fa27e1d6433489a0a8ef2e041af52b3a566265aa3ac0750a023ee2a39c3290e2e1ce47a891c7a62a471aa38c2f3083d04760d880bb023951be10c824516b630c661887dc87f70fe41fd8b7ca85b0054a16529d8e42361a856c32925392fe611289cb177638ac29989c317221f2c856836306be3d2c24a81a317f151b69f88350a8d71f043dd82e505721b9c1894fb7840a3edaa34c1650bc9519e19288bea8cb18f431f92f0a8c71f5c195832d008551863ea834ea8bf19a43bf8cdca8bb081c5ed51ed861247b2617ce4f18c61e6461784bea60312ac25492f12602514432289bca8b716fc6945293841e0d4a486c1c903964a4a203c90d080d3f2e7e5842ea3db47b46b754598d9a4a6c3308700a1231c7c84850198cc2)) (q (ReplayFast.packedGroup 6 0x4ace5828a8115e1385eaac84df099a55c4238844f0b1218cc8b695752ae6385a8b6c0132565385e307828f0e2e1d5c3ee89c5198255e45a9916d1c2d55e6a578cc6a56737e43488015256650b2abbc28f2ada0222abac0e300e955ce3389542aae311fc5f8807100e617a489b8ee71f4600642da8f9b0c9255be38c8091053d559e615955aa74f113c35b95552ab21bdc26f8e5d099a13747af82d9274e55bc238863b2acd55be31d8eb90f0e51bc2c480db137155b611a81f6aad71c848f4555b8026556aab4d46f0111559e2c480db01c601d43ed89c51982556c3c390890111556e6fc8691002a265c00f87211ced4e9e31d847f17e201c42f48fa32a3a1e1c38c884d274d397635b95552ab2556c37b8e5d08e2137ca975565840607daab1cb0b1c7e2d9aa97c5e30a0e1624a83952f2ac302343c6555f8f0e0a3c38b555d82c6021aa23c333288d556e35b82d9281955663708f630cd2462423d95210e2a17a40388783036a5472aabd5571e25555635b87010df2137c266955328420b64aaa95571ec6192433493ccaaaf19a47b18da10c7620bc8b3871705da1162aaac5e50d6e1c0437c84df2aa61624a8380b7175550863348f630b5e304c31b8e8328421c5c366828f133d554e3348f6308fe2fc4039871b226e0a6496855518f1608f4366550f841e0d2aa61caef06ae2bca13cc34d04f20d42943c32b28fd3a4e15e83508d6f0b647498d7b2986543c379807100e6147423e95210bd2551c89b88190c1e05147d180bb1d0216241e193a30d6e4fb438c8091051219242df955120e62c2455b8ae50fb6072c1f99286a0e70fb454e880120e60e82aa8cb0d16ca2be43ed831d07ce2714481839aa987551426684df1d2635ec69188190f4e530caa7c471001955361f98ae4a98711fc5f8807100e6178c2f4913727da3e8c05d80912985552e839839caa8716d405a8faea99f0ff487e546f8ce20a6438b4e939d2651bca8786f300e201cc28e847d2a4217a4aa391371f4600649d18719053e1624048830f299d51260ac8163289201d2a9dc1b102c60dec0f68086a8df51bca9d91370e1a4f32a9dd46f2a8a137426f8e932a7611c4aa78588aa77023423f80731bed51bea3795450db254ec3ab877327461dc400a90e50d22438c9788997044a30c2a9dd5451d26137ca9d84710b12552ca83553b88fe2fc403885e90e2a3a04338953aa8df3a4caa286d9099a137c16c954308e2162419395472a925534aa787570e221c34aa880db1f26038ca378074aaa30c9c23885e5156202dc043946f841207dc10c946f16122d3c5ab8b651c5636fc71f546f84321f6c4e589c3177630e4a378b031c562c12a37ce3f28de2d4aaa7d52f2a97183caa5554daa8a137c2668e93064e552416c95430b12551c28386492a0d552e07180db00ea42244db896f137252bc7f455498b6a1f5c0898671007d551e2f195290bd155168c486fd0eda36e2aa1c47f17e201c403985e30bd206d47d18e811dce4e8c38c9541933e0deaa9fc2d91bcd54be2f29507156202dca24d089010d3a4e74984df28921bcc16c952f0ede20e4a9f87d506363e4438b8bf103e6162405c9534aa7f0b646f3863b1d261bcca97944909be546c3eb86712a76162469480db135e25bc4dc89bd2a7b072c1e483e7242954ee23f8bf100e652f42f482172a73531c1a85535934225ec4b789b9137a0f9c87e5449864e0b646f3863b0ede3a4c26f84cd29ae2e2c3eb86712a6a54dc2c48d2901b63e2ca24553797e2299438c85e905da3b9c1bd553580e24b0c23f4e9385b254bc3b7918908f611f4a9086fd0e2a17a474986350faa531c2c485d5297a5332a99cb3b16b2311458e553187ce2bdaa97c6d90cd236848c48f90aa5b0dd41b9803f04823a0aa95c3fd15d154a60da94c68d6f1adc37e837d22be09ac1bc46b78fae1adc1bd482d9b7e20b2a93c24706f5549658583fd15ed49f60a18a5124fa04faa91c3ed160554868c485e2aa3f0fb4585551d802605a2a8dcb0b15ee0f9c3db551996a22c745ac8b6316761234766550da3ba54342da55178dc61bbc23d551585de0ba41665513881e18e400b5511852a1c6a70bcb5316c2385c5b3550f8dce1bcc23d550d8c663a0aa7dc7d7066e0cd47d754f98d0e1f5a7afc6390f0a3d7aa6dc76f0e2d535e31a85ae9b530ca46d454b1836e3a0aa53cd7915fd50c665a93caa85f105c9e6c7d71f2a0cb4043526f965a159c59d526d86560cb47d7515f86fa537a88bcaff01e22ada6e8c2f7106d36561bf94de97573e5404347b796162bdc5ac8b63222e2b821eec2f728610b661f294a705b21edc343921f07ba3654237920117563744a7b808b137626dc3fc950f0dc61b443c6926c9757374441a8bab0e2d37462f283b31a3d0f7688a83db07ba0e9c9e680749b2b1edc343921f05b2529c1f2915f1b2a06eca7b8dd10dd211a44db89bb0ff253ea6e8cd9503760b643db8687243e457ca5383e529e254042a4942f002e37e43fc8dd12a1d36568af87b70d0e487c34982d9294e0f946e98bb50bc6465404589b713761404a78915d0da61b948718691003e1d646ca515f8f6e1a1c16c915f106a49b638b91878762347a8afc2d9082210343db8687243e1a4ca5383e5089e374c5da85e3137e022c020803f008626f428094f122ce309c8ae86ed0d22) (ReplayFast.packedGroup 6 0x204c3f3847d0dea1f5caa395d128c113768ae84792b8e137436e918908f601c4add86df2aea16143f5947f14993e8eabc811889bb11e4ae3915d09ba54bc3779517231201c403995750b7a178c2f491371f46192400c80910ee20a7a7ccc0911f3154be23c95c722ba1374a97918908f601c403995750b7a178c2f491371f363e8c32480192add0a7e14f8718abc70224045808722d957865ac8b5116be2b8457b95df8eb22642aeec357160554beae3847109be1624071807501b613348ae84dd2a5e57747ca9542abbb3e4c7cd90888d671acc5b355db99664462a8ec9ed1f414576a8e915d103211dc00655cfa9062cdaae6cb0d16b62d84571900915f157263ac86aeaa3b11e434386e30da25722359cb0d16b62d8457191f115f1137623c82d92b9a137436886dd231211ec23e80712b76551c3eb85890d665472ae6cf7708f154763f2883889bb573416c84792b8e137437795171086379c8c480710bd220e431d86390efa547226ec4dd231211ec37d8071297a0e2cadd95470699137626f84dd2b9d576657b958d2baf0f9c47c891511a5573e2c48f9501b626ea26ec6f5089e1374ae755d595b247c457755d3864e0e04a6f87d72ba307ac52655cf96062b3c5828b071e1a195c33d8cc11352364c3ab88390fce3e54528896e89bb1bd426e84cd09be16247af8f9501b632cc4bd8089010e268400f8c7b23e24bc2ae6c4790d0e1b8cae4c6eb2b921f5aae5c3e715e1572673e8e47065625ec4b7801f137a26848f889baab8f11e48ae847f17e252f403895bb00e61f5caa3835103d63e5aae1c3c92b85457623c86e90d0e53c4349915d00e256ec3eb55c5aaf62ceaae1d00915d157063008b5eab7f18045ac55bd86a20d2c1c680e4ab7717a489b8e80ab732c9cadbcad32b1a2ba2adac84d1b4156ce3ac8e3eaac71d5cab1558d844a3af2a9ad4d71e0a151c257533796b22cec5af8e4d16391ade043953488f3563435b86cf266e51f423c544da89a1f5aac6c6b7266e11e4409958d0dce212aad8c7571c7d563640988192b621a1c37f958d1f2156c6372884aab5f0fb457d55ad817e3a0c1bc55ab81860d42ad4caaf14722c345b0957716cd569e05d803eab4b24ec4d85013a0262c32ad1c3ed160955e60dc9578ab43318c83d559fa9022d92abcc1b10bcd42a68548b2ea99755cc4114479a9961adc343921d266e568423c54cbab3e1adc343921d266e11e434994cb0dce1b3c046824f226e1b94423959d0eae1c44ad185e50c1e18dcabc55a382c6021c19581f6ab3f1adc343921d266e11e4acf95a1a9965684423959cab431d5c3b993a3259e50b48718c4f1c7d567e35b8687288e1f5aaced46b0e2d55e6abc94a713da257c6de8cb10fb62c6c5ab919f167155e65b287db2af2270aa53ce3f294e2c2aacdc19100e94da671f954d104911e623c9368830b0614740554981be162290ec5072439533e18e94ce9ed3141c7b44479aa9211e2accc29903ed55266d686b688f3552423c86b70d26564437f55978c362bfaacad2cf1f4a50b2ac8c32706fa0d2aaa4d3370d6e137c26684750da60c9caa45579aaf22d6c59e8b1f091a467223cc47926d31adc34387d706560cb49e6808b26d155de9be8af8a6d30224a9a44798d6e36b419394bd266e1adc34986872b2211e437f915f2a8e063c06d850707c60af4abb9368ab230c9c26f84cd08ea5526aa495932b225252ac9d49716c55646a5787e3138630e4a5683ed2b1f2c2c3008afca66f1adc99b881910261a1cac7882f2b1a1c520cfc3a3073a067c0a9558fa66e20642f1958d8a3a0032ac5cb351b322b0aa9fc79f055e1e62a06c7c71a414cde99b863b05b2503431d953eab13004c0ae955f00e930862ac848d184154d68718015259e37e4978801f121e253c9be5337aa6a4cdc5c586b708ea0b644269588a3072b9c5758559230556266d0883b1072183c31a87570f0e004c75c801528261a444da87db091a46744e155358d6e1a1c3b78b8b28de1b9c36787d7063639f41969534ab0f2bfc57583e7231956165738c4515e1460e573918315e1560ea748df8ab032c9c5908c45161d55fe037815d01120a7a99bc6b717164cdc4268b8b05b220e43c3950b802a542c6fc557d96122b7c5ab8b5d23e22bd2abdc60116414cde34386e50ede51bc99b5571985a19ec3928f64aab30f9c579555787ce2ba2aa9c18118a9553e18e8af49c2f11645428a5c8d6f385c35b91372a6f1404a76c00d103150863eb8e6b1ec719c46594e398ace33f618e8e3894cb53b457246b79c2e1adc16c8f630dee137c27184cd14ca553c40c4cb3816a00fa532c44f08fe2fc403885e30bd2551c7408ee70c1e55c40a286390c6a29943c387192a6e206414483c3039e04ec67e8b0916722cac57a8ac70ace0f9c6594cfd8fb627344e7886d12f2270c5d289c51206330467e94ed063a0f9c1cd4cfd95e62bc45778ab519fa39da7b1c6b705b23d8caa995590e02541c26f84cd28425556aab8648a74f0e4452652c38e2a0bc438d4e5d96062e1c5774e178d6e5554aac86f709be133472e93a72ae2385c047808d0c6e1e349618be11f254b0e2389089258601d270bc6b72aaa556437b84df099a39749d395711c2e19242839575aa8e162270bc6b72aaa556437b8e5d274e385ca5f5573a5661d645798a81160d))) (q (q (ReplayFast.packedGroup 6 0x10a9fbc07327ed51f6b1b9114879b0f34a67873d28f958de163873d0cc60834006850125a158d671f8afcab532bcc8198acc9daf1a7410a820d25a24454280800c879b58a4a6783cd1cae56a45b24cb78c16182443d43cd8d1e32dc1e683272c690f3672b83cd16122d8ca678b5d15be58dc4f9886d07923b5ab1bc3cd299e395c5848b572b662d72a0bc3c9282d32de1e68b57299e2d743ac8e5716122d8c3478af5170e27ac63896370426198c65b869cac6f0f34a678e572afa2d8ab1ac37d0b27084c33185930d39576e082803ea2af0c9c34e834f0cca199caed4cb78e3e49a21e6d6291cae52bca67868f2c6a12dc3768cb70fb652bc4e18c39079a2d645af906d15ed0f364e18c39079a55cc29a882122ae2bcc3ac8af0a2af1d5c4e18b91187227144818c71063a0aa48ab921102e658b4b1b87590ec22c9c3048405154158de56e90fd16a9455e18e89c31722271448186632c261a7438b8715042a083414481e70a020e940448075028a0cb406b80c101ce40c21e6c9c31872272c5dd8e4f138a31c45c3882510462b345258a0d15062bcc57883ff22ae462cb1b8f330f3214b41e68513204158de5788af31506283452586630e3e1c9cb09869d042a083496889bd0a02029c03a817310fe475442b8dcd8cba1aa265bcb0b160a2c1c5678ae50eb232dc3ee87cf1396270c5dd8c3917223732b1ace57295e533c34786ff0426198c34e92112c5a563cb1a8b5916be549461e56358426198c34e87db0e3e58ce7b389c4a6b316e426ac4d50b6537365278a87160a2b3c5728759196e08949ac8405104619741b186af0b3214c46e6510990ea442271bc48d1c6e271aa67ce570d1e198c39a94cf0d3a085410692d10a124fc43eb54cf8e6a198c72b868f0d3a085410692d10a12533c72389b8a99f1a3c39a86630d3a085472b820d0dce533cb14c6631cf9533e96885092c5258bcb1894cf1c8e25eab18ce47134158be72389bcac5b038c2c6562b82ba1792b14ce4712dd589e0d29626a41f197c9075169844645a2b13c19b025d1a3e3478290ac4b1cfc908815f2c470ca498a8f59077d5886b0f92d90ff22d6457b87592631587e41388230d261d6426e552daa5a2d92b0ecb1d2c0b180458754f7a9ee2ed25c4d6051711586e31c90aeac332c742468b3aac2f102c2048014a6570cdc99556158e2e0a549f256138a12113438a85472a2d584624d844cac1f17942f1815f09fa01d2871c01321c538c62b38e30a61b0cbc986524b8ee6492ab06d21f1e51582e4ab85b88023005c7418010ac13141c3b887149b6b36d42c356078eca221ab02c5030115580e3328667007d580600b95ff82ca17aaafece9712e957ee1f69012abf3156458755f795a6089457455f58cae3482af9d531161557c63b78b76abdf08d4ab255ed808600fc2db55eb8da21b7424055e9977a5632af3cafb15a22c5cac68ae6ab8f0bc417686cca7df2c2c58e8b5916762bdc596848d0c360c749f7556b8c6618dc00b550d8b7a5432a9cc60115d14ae695c953885230a44223844529c555565748d3b157555161f38b02a773206423593b8aa6b5544380552d87e62bd2a84c23b05f153e62b38c44a9c744dc90e92c3002d51ee4218ec4a7671e34a8486d123114e4e1db871a9d333a6438d4e898faa17847444f0b866a3c2a517c759145d45768ae85e89c330cd470c53058c760cdc0b3928929ed3f060e48a029e9f178c2f2851d02be01d26f0c3ad0fad36b61ed881899c315142a486cc8d274e4c57944dd87e62bc223cd5c116510b66ac28aea8523137423c832905b2113c68482910d2636b426f85850b7a1f943f5918908f654841a787d7266244dc03981eb042e26d404489971376022c4e08f930dbe1bc43488839003e12343ab872119c136b623c8329175213742c480db1a5211e4148869306520b64af591892a4217a46d68de128f63e4a6f0c633095e54b43cb85b49b5b183c89b858901b634a468483292a6a18e43eb952d0caa28f44da8997137626844d789c1137a12347e3895d12c233045dd956b1ab2007c37893048d270ca4a7c429188f2342426e8329089e0a4426f85850d264624a9085e926622ea430786fd065228f44dc8043007e265c4dd89a10cae1f6c61689c503f233041a88d5f1cee0ebc2ea8719184e1d5c4048cc7136d1a4e34984771b510a4623c84dd05b2162407182911b5a57a46f086db2a89378626e858901c60b6423c82911b5a036caf49521231244dc3809419147a010c04594e32aa936b634984770daa36b46f09316852313742c480db01c634a423c8d0906520b641488f4f1f82147423891370bc61bf4307947b137226bc9d9952f9f5e3e4a9d9c9a1011602244da80412a6a1dbca098edf01e24ecc4de547b88f2137416c858901c651ec7e0c3292a5d3d3e14883290d0e1a4c23b8fc1262a3d3a148c329089e579c37b84712b8e4c541488074abd7038caf4c32908e254baaf3c32908ee54be98a8f4f00e9137623c8d0905b21374a9755e5a9362d42ae3c9b90112022c0439566aadf4e145ce552fa66228f4a75552d98f60e04abc952c852f0a5c00a54758ede51d2a8bc71525861e328aec3af0e351376194851d17e24c5434983b9117236a414a8ab088f311e426e88130fca2064006851d2aea13748ae847910320f84006851d2b76) (ReplayFast.packedGroup 6 0x564a26ac3cd0dfa590426a543b9f9a26e4337943aaa0b059c19b8bb518ee0f0431b829b00253f3633883351f9913561578b63079a0a445a78b5715be1bf4a828c51158e1354584963b29693626030887d12922df42ad8d88acaf40ec7d2563b8c1e567c2dd96110b16036c7ca95ec89ab334c3fc86572c6e0f9426a882713da27c44f98e9712be25e4436910518a22b1c2bd8aa7146212dc0e5842b07a245cc59c911f101a0184b1d867a89ab334cb1b84d50eae1dc43b9899121c6102c57a5505855e564a5bdca3d02ce26e2504d10516f659a2157c3cd0dfa0abca8283cd0dfa0abc66994ed1411584633785092c2128261e68a09055e0a4437e8c510fb6273c43689c318722b045a887f919a6440c581963707ca595c4134a09879a1bf41578cd32cd60f3437e82af141254167a88df7ac5a038ca824a0994120f3437e82af19a659d4157829114120f3437e8cd30f1e37dab2ed62d00e9591602582629fd30fdcb3496449bef37dc25b87db0cae27144e589c319822eec61c8cf92c9e209c1f2965d2c6e3fa454396469bef1fe457087dd13962eecb2f8ae10fba273c43689cd12f22aac5398a352cba314456481cb223e10ac0c18df6ac8f1f6c4e289c3139a331c303860518e230e44bc87630eca59a4b235637865259c2504c3cd0dfa0abc669860f141252242dd96370e7617945588588ac6f0f3437e82af19a628245ac9637160a568cb1cc3c925d958de1e686fd055e334c5048b590fb6270c61c87f92ce6595a669c7390a02157c238852694130abc3078a090e7617945588c2b0cae373c2c64a09879a1bf41578a090ff2207432b87dd139658dc5dd8cd2941358e45708a7f148e28243ed9385938a272c4e18c712ca22eec61c9669270a5982b1ccc4f0fb6272c5dd82910cae0f3437e82af2cda59ec4109639294d59ee41287570c1e59dab3cc099013610bab3bc5e51ba65296993858d28925292b36c9cf10da59b404c809b085e4c5419483e5129959b64e58bbb2cbe195cb2789c5198233e41e686fd055e595c41086a9090658dc88296512cc158de30796372919595e14883cd0dfa0abc412875709ab183c5da93e522e6186cb2b42af879a1bf415784d52cda59d439c85010abe0a44293567596b21fe43ee8fe913862c1461c88272ce70f9426e832f2ce34c544a644d5879a1bf4b3684d4acdf004c872566d8e6e59061489640acd71cdca7656658a561aa2b20c73722b653b2a3cc94d27ba51e226ac3cd2bca0abc26a8ae115a629fc5238a090ff21f7466389c513861d8c3b28c71187259a41ed8826a043181c8105445928a156a950c0b706a1135632b82af079a1bf43ee89c51396270c4e68cc118e22eec61c897919f2373cb27965f201a135459687f92cd25944682882707ee591226ac7dd13962eecb2f86572c9e27146608cf909aa1fe430185ff1bee597439c915b8a0242162af85269bef270c61c8fa5139e21b441596410ec6421226ac8470fba331c26a875700e61ce4280855f1bee1f04697c2e50e3113564e28cc1138630e441384d5220a59724a6c3bb0772057cb2c44d593962eecb2f86572c9e27146608cf9138630e468288272cba0f6eb2892a0855f0f3437e878f0c1e13548ad82af15b61f6c4e189cf187221b41ed8b051002299c54f860f1a5e25321edc73727ca0a541ed8b9b2656268433883352c125834a2283be9a5f0f94ad1966509b925363108bf705fa34ba157c60f055e28245238a7f15a61f6c4e18c392cd62b3c4a68e3f0eca1f6c4e7886d138a330432b9663252e4d0433e566b8e6e4f9414a83db17364cac4bd8671066a5824b0683bf02ca43924a6c3e507da0fcc567966515990abe3ee82af151e1cdc403860f096e1e3cb35964123fe2532b35c3e507da0fcc57e8ae92ccb0cbc9ee93e4a3ff1434a76494d8c42272c5dd965f0cae593c30f8b7d129a24944e28cc119f2273c436873110fa39dc5f181c908c210d435486ad1042095421742af939e21b439b82af0132026c8ff42af896e59944e28cc113a2195c4e58bbb2c9e33e44e7886d18f20abc9a0515ba926456c569860115c159a639683cf1e65456e3ed84d5079a456c37e566781ce04aa4fdc66f13f559964e58bbb2cbe195cb2789c5198233e4b31c61f2c7d456e4e58bbb2cbe195cb2789c5198233e44e7886d18f212dc8ad8aab165a187c15796412c7d456e8ad89c519824414b2889cb1776597c32b964f19f2598630f86212c8b59145be565f84461d94715565d87ca547c194931507723c2c1dd8295042e2ac41a85641939e21b44e28cc12c81596e28c867aacb30a5403a5657852a42245cd89c0acab0a548448b9b1379594e4e7886d07a201aab28ccc10e56145473b564f807600e435644d58c1e0f3437e8b4b15b21f6c4e18b912bca522cb278b032b1a2bbc19387d71f2a19bc4cb811309aa5092b27c73727ca0a541ed8b9b2656265c33883351e16582492583bf03660052b26c7652c970fd441256498a02149a99ec3032679591e030887d12922df42ad91a50ca5373e2278dcf05215916303887ca10b21f44859084ac870aec6b552a18c164a82b20d34113a10abe310861f07ea58fc44589d103fe0abc15a887504c63514025563f8c42425ab1ec45f0e5619eab1dd15912521182b1cccc70d52120c30796378b7616baa67c1130936)) (q (ReplayFast.packedGroup 6 0x2cb2101cb3706ae2cea0eccfe9040650ec37983cd16a62d9c5ad865716ca1f6c4e28cc11b9e272c5dd8c7103b25254b038b0d24d21c7c6da858d264e18dc0719622ac0f080c1e68b5316ca1f6c4e28b5b0cae33046e79606ac831f0487d8718ac0f2d4c5b287db0cae52544e58bbb264e581c7ca89b6ac473644a7289b6a8770f3437e84b704062b8c5b381d90c1e2d4c5ad865716ca28e4557878f28761f744ba89c5139633045dd8dcf220a4614ad88c51159556c60e586050c0e194c43e89470ab614bcb3254678b9234a2834d06928ce213aa5cc9f915f151a62418cee8f571ce4b3841d99fd2080c1e68b5316ca2d6c5b3943b13be1eac1e194691f1e52f40ec880f0e3e374c2f1829127e259dc2c693270eae1c443868349136e59040fb5469a7ca1cecb358bb50bca588c4db47aba876277c1018b6728d22c34934871f03b2178c28085e51ba60a44b3b87ab0e2216349938ab1297226da0ecc2032929067e002832303b2067aa34c203176a374c4db829d066a3c2c1df81b302be3d44a72543b840632a45b25421866a0efa917c2e50f8141fe17783baa043159c574420384063fa639b829110261ed44b1d64929d91cc6301922e855f186c5884297aa6e178a149c72d1b0e0ac47994203a8420a5c58482af04062d5c1e68b4f0cae1cc47d289ed1d2e36f46e7858d264e038caa38d910a0201d47a889b9052619c4195907e8f470cc44b14297a8420abc3798b57079a2d3c32b8731204227b474b8dcf1b6a50845ab83cd169e195c81089ed1b7a3a5c6e79607052e54144dc87a323f50a5ea1082970ee21dcc87181bb28d10a5e15783cd0e6250848108b57169e195c4f68dbd1d2e373cb03829713724cc42808fe8a04350845b187f90e62080c15786f3079a208c413875707ca47ec0b38337176a54147cc94f7204206e413885d50b0d47ee7e6943b13723d4428491faa843080c1e6942116a21fe43ed89c31872209cad89522a843313cad894af04061cc415787db138a330441383e52b463e8432b8dcf064e16347c694208f4738643d1962382ca539214bc671053a2f6419a8fbb0e2e141c037871f27ca2f8c31b81f904360a5ab03c50923f63642ad8c73104060abc37983cd065256c47f487390a0240846da8a3d266244dc2c386331f1a1f6c2d489bb011201044e187f9189a30e464492f0a747027404b8a93091a1312866c48d1f8d4086148918923f63d427f4c4d52c6e471c03a83b52c5a588c14847318e62564a4ccc23b017d1cc61e682af0de63fa458e8b2d16a243345ac86570b020acc5558a350f1e17fc39889990c06220a7f4c3cd2936524c3fc82030cae408474587db138a272c4e189cd198231c4b288c3912f2209c5dd882305c2403467c964f1fd1408615786f32c39080e9d1860f055e1bcc1e682030bc65484280965c8407080c157860f274656c45848b63079a2d3c5ab86f305421cec188820f0522567c82680530c0a181c310861f154e29bc518902110f627b44438dbd0eca38ac10c822d04fa0df457a55b189aa4f92ab2ce2b05ba20929d1c2032b25135639d84d4a0431fe430f86210c0e408443d960710492dee5bd85eaa4770f54107832906950f2e39683cb1e654336615923a8407183c15786f3079a4e8c7a882032aca5792101d3a31ea21c7c10194af0c1e0f3415786f304a64334ab2c5e50bc6061cab1d1890b1943360b987db138a330401489c31872272c5dd8c71219a558c79983cb0c3e18843008605164e295c547956ea747080c30783cd2746506cab285e50bc6140403a815902ba53944cb5565a7460a4410194af0c1e0abc37982532b625594866cb2d163a2d6432b85810fb62714660923b0566272c5dd890308ba2c2c5558a73146a1e3c2ec861f0c4243342ff955320c143363e8856d24a6075c0ec8e2b10421d941d2839d110205dc86655b18bca178c2808ab10b1955963ed8601164e295c5478a1927095396338960929ca0052a0dc01d0cde506aab1ca11149e2a1c9c28b04a9cb1dcca3753a38522080c30783cd29ca2d4430f87db138630e49d18b0314c62a6c512807305421814b3b90212ac94e8e1e693a316a15396037829104060abca7295b116b2523432b87db1396270c4e78bbb187221b46c8820f209a2b24ab189bb065a036c1a8951f255536463378509089a36447dc5563aac64222ad8c60f0406539414882af0de6178c18880732cee083c6da87570e22163482687db059a0d1c02989cb138609f45dd8c392ce9539603782030c1e0abc37994e5291a17942f18ee72c1553963ed89c318724e8e6e982af062201cc1e686f32b6217942f181630a0e4e8ca7255b1ab1e53a4ad89088aceb08647ba8e2b2b4559ce3378509057d4a8619692a08407183c101873b27c959b65a8923b96b22c7491d8b2c8407183c1e6966b04062ed42f285e32cda265ab38c5011479080e307966b055e080c5da85e50bc62684b36c1650a0e58ea101c60f27ca0a54101860f27ca0a84b358bb50066243c4a789bb0c3e18843ed89c51396270cb288bbb1872181cab7566b8cde1424b04924b2c0155963ab8f74a9cb1584a7251c78652471c03a507fa11255943ab907e840719c41018335211207dc3ab9641843230c2b1dc6712496005226ac3d506220a5410782cc855f135439b82af09aa0f3437e8f511bee) (q (ReplayFast.packedGroup 6 0x26844e089af01e208944e18b9106c912c600980171ad511fe0ec944f0ede1edc3d78ecb0fb6270c5d289c518e2330439c873b1ea21ec438f847f0de6173c8e3961d2cda46b41e192a1003a0cac102867109623d7c41c88370c76086cacc52a1a74e3b2cae28839106e3b0c307863b2a02039c95081d1032217840ae871d0cde53aa950c389254204faa80cedf210e2c9a9d3c0d72d12551a965c38902864a8613d8352a38f1bcc3b7832902be58dc8e39289053a104476588372c36183ca8980131ad7504c34889bf29f226d223fc1d9289e1dbc3db87af0e721cec7a887b10e3e1bf46b58f9508fd46b640787fd2b1d3646934958e88ff3b2c3ed8d9100a2174c8d6847f09d22e2c25a4d919b2246b633785090e3a456e76188389d9718d441b4d9181ba27144e18c71174a53ac196815d018217940738107020a183cae2951b0b3e49a4a4f4d6b8e721cec7a8832907ae057c8e38ce71ad64c441a880dd07212996b3e80748f6f0764a27876f2a021edc038806f2836299438b8d910de61f6c4e18ba51c62539431d94490bc938c6a7580d72afe53ac19685e50182183c31a80e72b8a421c2d191ad164d36460ec876f14ca1c5cb0495010f6e01bca0d82911ad6364471880190656539431d8ecb1bce52a41c84e3180a21bf40378ec32cf536463db806f03b21dbc53287171ad65404a2780dd1b2a1f744e18b912d0a2c9cadb8afc94cb54043db806f28360a440ec944f0ede1f543388b8b14ca1bcca7580d702ba17942f480c10c7618d43898013061e590441982f9280e09ac8ad811a94cb076437e8a6500a259ec95094eb0026035c20993a694cb01bc10b86fd03b20374af683511b2a53ac0c487db0bca03044e289cb1386183c0738bbb17222e94ac390870b3e2c945938ad315d21f243e88a588f6f540414881d90f6e01d428096490f6a4b2a3dbc1d9289e36443ed89c3174a2e44a80876f211256e432a866f0f6e2e2ca7586f3041e0c4449685d729ae38c46f3860f0c76004c14782f9280e086453295192b8a54e4300831d2aa938c6a7582a107ca4a8400982cf2a2a0f0c7189219157538c63ed89cd197600944e18ba513962eec63195bf2c3a57149d1964f1c623484a7c81a52d1714d484b55b98ede4224a27968c8f6f1bf402881d90ede4224a27950105221f543378b8b2cf64a841f294eb0026104c3ee8391138629345c88ba5016e1794307863514ca1edcadc567b83b2379c41c8f051f4e1ed4b3d52a18c7646526c8d50103b2513c6c892a128ea01d41f187d50a02551ca6652a1a89e1dbc844820f22b6582438b87152abe0af4950515b871219bca3080d329d53646a80829103b21dbc37e915b00ea4224b458b25164e2bf456986570fba272c4e18bbb17225634574832706fe44640828d91137d5a2e0ec876f05221bf48ad807521125404a27968b2d1b582438b87152abe0af415d92a18a1253ac95080130c761792b45c1d9289e1f5433794eb01a629341bf96858c02546a3dbc6010f6d54060ec944f0ede0ca4b42807100de057cb1b91c725121044a80829d29ee5a2628494eaad0b0764b4384d52d095a1e148876f00ea1404b2495010f6a20e2b42c2910dfa456c03a81d9289e1dbc844829507aa52e45cd94eaad071044a598017002626fab40cb3b21f22bfab3fc107007d59f628092caacf7174c27453a590664e942f555ed8c6a170caf6810726b159d65dd8e4f0eba38ac169879aacbb205c40983d9001a149428f9647aa8e16325d1cba3102d52e614a932aa70b059c0454f598a12022274dc2c7058609f2517c6571b0d096e0af8f59238d076612d81d90799287e40c94cd0b6303745c643cd90963992149c2bf27c9096e12d81d916c20f345a98b6716b6195ca5f86f7096e1be41498acb03961f6c94e89c51396270c4e689cf03f233045dd8ba5197621b46e785b1167a18045978a2f0f922ffc8ba8a77155e094c09889f9143e013457c88712b22221c1e18301086128be39089db07861634ac880c3297116c63009173165d0a4e12d83cd16a62d6c32b8b6703b252fc37b87db138a33046e78c512309096e0ec83cd297e1bdc37c829304b62d345a58b510eb21fe4663875916a2298c54d8a250fb6272c4e18e4f18724d847ba83f50c0a598212dc25b16aa2d642d887db0ff227144e18c71187259a44118093104e1814303876107ee2a822d8cb591452299c54f87db0e4227144e58c711c9e59a432586050f321d84b30425b8fb628bc5af87590cae27144e589c319822eec61c8dcf19ee33b4b118c510906086419485b10c1e096c41545b186524f94039923b07aa0a54b1b837d077e4cac0d981172c4252342dd85b0945f1f6c1ab8a6b145a2a8c3fc84b7270a591a149c3cd03b21be437b94bf29263a6c3078293169a28bc5a842939fd20a4c5af87db0eb2272c4e18bbb187233b4b11882b04320ca412d4e9babca195c7f4829316be1f6c3ac89c51396270c6608bbb18722e946e78ced2c460864b2e80a5291a039cb10882b06fa3a6ab2ec329043258445da93e52bc6083c14a83db8ce207da12dc3e507e6096c57b429386ae1fe45518a2d14d61f6c4e289c3270a30e46828cc119f231c432b8823104e1d643b28aa316be0a4c1ed562396be56cc5855607831606341a64f079e0e49b2a1dcab72b662b127f4cb2906ae) (ReplayFast.packedGroup 6 0x25741b9831b129554aea958afcad1f16bcb46c9570bc52ef65858b1d15c22ef457b4ed7961e2ba45de8ad29bcf2efc6774235ad1a1a3c33182350e7a3b5a11ad68d0d1e08d40ec8de70f0a1e1c8718dd30bca178c0b181590a0226e403a820b20f95a3611a968d03b21e1c3c290e31f2a582e6e9960aad1b07642f185011bce17945c58dd307ba1be411a8ee12d1a5a3c5c6881102ba26e40c3832b040a0d42b47d449274e438ab46cde70a021c1ca764905863a1ff41e4926907ce2412840d08116715a2610a869cad0f2c1c6c98acead0b2d54b3ecaf32b1a2b72b3dc21322bd35561f38d54a9cf023ca735677882620f2281c08f0036140c0b485eaacdb44542f284b1858e062403a423589620f7411a86f90cc61cf43478ed690bb14042f142d18a021c14a764111a6b259b40888e82832b10a421582d1032a2172b36d611007e4d62b35d4ed2cb7140438a56558a2a596a11ac1d9046a12c2b24c3e725e11e9e5818b0515fa2bfc32b93a0846b17946e98b8b0bc61404a768b8d0e0e1c2c0ac815d1dfe005411a87a6ac77480420b54e9841e56425cdc92d0b7112c6a7484b11bce07643c387850cc61a3ca8595890d3a079c5cd87d703d2582aa74c1d909621a3c1ee94e91d21585615d8b9aac174bfc0435589a4221c140ac85e6a9d321348ca883a88ff198c23f53a7a8de56240444df7802653a260ec507057d12c625883dd0dee076460e8b5f146a29cc5558b5916a22c2c32b960b165a1f6c4e589c3139e393c5dd8ba5106e1d5c7718e2b0d521e149d38af7063a3c3c116935f1676159c2498491177e421c30e8df716f94d7e9af883aac17307458583dd09621bdc0ec8de70eae1e149d38af70fb62d645a88657155629cc51a89cb13862eec5c886a90906582c59d849309224b329d3c83b05ee4e9ab05c5bb29ad379e1ee8eaf03b1307625883dd03b220ec41b83e505ee582c3ed87851bce2714a498cc1261633e430084792b1e54e45478c1c9bcf50fc20a8de6ac170764258883b232a4222b04c49329d712445df535f85ee471c9ac935f1d054b3618e92cca9472e8415e83e2a617289454d8b4d16064df45775305835a06dc0a052318e4249a28add2cf16f649a26fbc0c70e4a361c155879a9bcf004c8ad4b7b8026005491889968f4f0caca514747a942566457944b1909a0f760ec84b10e8e4c140ec83dd0e8e12c43d386630ede1cd46f347a787ba12c40ec87472c3607643d787a716f6198c6f3d30b2cd61c5c871829d2b391d1e1ee81d90e8e0f7425881d91bce1a3c5b194970dca51d23dac7b516ad2ef624687b1ab1a2ef46ac44b187ba07646fb94eb0c1e18e431d86352c121f6c4e18ba50dca1cd43d8963b096158260ec86e50d1e51d23a3c7471af553ae1ee94eb1bed56765da8086a9d70764331876f0e6a5852718c6632c1137de1ee86e503b237dc4208a649bef07641ee86e51c622996331876f0e6a29946fb959ca8eb18d46da4e3183b2379c1ee86e50d1e1ebc3d386350c7618e433187170e2a51bc2848db50fb653ac4e18013174a0a3c71894749bcf07646f383dd0d1e56dc0ec55ed83120f8aa52cb0515e20f24a5255b995fa57dc7ee8ae8ab6f1dbc39a8c5aab6317942c681b3298d316e331921f08ff1c5c0f3869c87bb0f7423f81d918b64c1675c87b18f621ebc76247b185361df4207924b0f621c628fdceb90efa103c98291fa98b707646f3847f03b20f74207841121c6316cb0d42938a0e0a4a62dc1d908fe0f74207841121c62dee3d785072cd62dea1eec1d9289e11fc5b183dd292d1ed6ac68af487bb11fc58481d90ede1ed462d83dd107113961e487fd18e2240c934839d0e3e42721eec47f03b23ae431c860f29c62ce43b78b63169e2d5c5538a6f1462104c17482ef15ea0f7447b891312ba2634ac68adf0de62c6cb20848d188a45e438f8f510c0a33bc2b994c502e608ac5d8884f1fa22f8c155887a87bb11fc0ec8eb905de0ba431c876f16c62d5c5a78657198231c46e792690e3e0f7427296408f6b076423f87b49ebf4c9c04447b58f5e0a443da8d6b2c923d7c31d94e5264e26e27afcd6b05221dbc7af5599863a252a9cbc32f272d55fe18e894b0ae215cc5df8b810c3a3b7a9f5ca9f27474e8c5455397881a4fac9cb5507802a005c4cb54e38c6a541ca71555597021ab2a8cc6ad06b622faa8acaf716764a8456455079d964d64b0d8de70efa52c2a80cb27164257d458754e38c6a3b2cb0d8de70efa471c00854a5863a0e7a9d3c4151bf1471e31a81b70366471c2f552a1839627e28e3d3592c15456e00a94e8a1cb103c7e68088a113541c74844e589ca161a748ce910bc93d7ea5285e49d23531c2c64df798b618e42b04a6580e201cc5324d6b8cde1424a714b8982ce3a4499549a1802653aa3d8ce891bcd11fe0ec876f08fe1ec43d78f510e761ce4b168df704b61a2c8c4847b0e3a00748ad47b188fe0a443d8962d0de60a440ec89a100e61404b43964693431dbc03a84d51b6a18d4b3b47b7867a3e323d8c47f0dfa334c3d88df700e91ec60ec847f0dfa0a443f089cd12f2272c5dd8cd30ede0a8484487b118a2334c25b944f0ede1e3c2c693272cee551c3078509201a26bc4dd890f1342265c32b95b08f6342246289637262a0a54a5c83e5081e10342088b9b1712595487291730fba))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc4f68e971b7a1aac10c8bed23c206dc20e80910aca258c38f87431c3e4f5a7fcc88d2be9312610f8fa3046a0e2c37a8319193631245a64fa3846a1bd418c968f0fca3992624c657046a0c6464d8b2916320c9ca50885d9892140e42e800c843f08d418c8c9b0222140cb4a821f161a2c0c56795df15c9087e56e8689043e37543ac8d8d13222baa6eac309147229dc57c95cd2b1a0f141e388fb11f2393cb3a891527a23a7a6c6c7590c36375256ecae315b246dc56688010eb238fc32b8ff8843f1a2410f8b3d2bbe2baa344cb5329162bbc4009034843f1c7c3928723043e3634804421f8cae2be45748a0d1506292c400875907da38fc30d8567268a39a44f6821f0922257c47490b5015e180c5cb4503960e2d845a688010cae5a5456e43198a060c648ab8dd30cc658c2281cdb32d321a2411a8319160a2d642818b5516961c843fe86fb15b6505c934875713ca20f443683e52796519c56146898d121a3c83296988d135a643448fa32d330c64a4955a5ab4a1312aeacdcf0b0d5586246888d19ed535600989969e073c0c57e54259ba6178c3eb89570ce216e4a12803ea38f2d7c3ac8b669d632d343ac8b5289c7023cab04319846a0c64271868f1d62471a83ec21520f9471e18c84e30d1e4196b168db320c9455e3338644a0cb1a3c908847e9d63161cad887e51075138e18c84e31d6208d4281c6f52a4208d47ca91c70dea58b49938503010e3a42758c4e306321a2611a86f52a4208d437a96a11b6658b4281932720c9140e4fd85030965138e3448319046a36cc37d9157238e3e549fb844f052211c423384e30e3e1d5416582c924fa37a44e0899712f626bc4b789bd0cae19ec078831d044a3ac44bf53f78b8e161a8cfd5d51605455e18c8fa39b661bec7d1829108e2119c3aa82cb059237a4832cf952bc53e8e6d982350df6171c2c580db1f2a578c7c6833d296d1a2618c823507020c9c832868f0dd658b434293f700ea4bf499385870b960f8c1a5820d223200fc27e8fa28d0b1a243429156a0cb08d418c8db320ca0c9c7ca96951f1a1bd4a90919f0fca162c06d8cb300822fb28cfc83b106e38143c294d4a0cb0c9c7ca96951f1a1bd4a9093272bc50c6611a8db30632467c5858b5f0dd62b843748b1d0d1e198c184962915ee0894ac688fb1c9e31e412e81f920ca1a728cfcdb30632467c11a86eb0c0258f2a17c089285d58f6ae18afca4af0054a64519fac520c62686cd0d0d5111fe331869d2c26085410692d10a0e11fc723808888ff1e3423f4d279b7a257c590861b233d0c66693963d165a5a6411a86f5163a094c5a886571b662d7c8e38b670eb252bc5398a3516160c6457b831d24ad5a666d996991a4d58f669391c72c7a526ab4cc111238f08d4b4c86f52d1e1f9441d8837238e320c17b8010ad3308d46d986fb0b824d642d78f0709363a3c3eb87e70ce25a466598a4cac7b36cc23c83572929527622e8b1e863308d47ca86f51b660c9c3eb866f2bc650940898957095e2fb42f5808f04d6531c8af41118df608d42e085af0936127c7839359293a5a547ca87d70bc604441268cb30e1a1c4c20c82f9063257a616082c306a15766af48dc4a9ab10546998e8317d939ee3908357165e39ec58f54c198f6039cb48498b9316371299bd4d51619349e6d982351a4e2d445968d4d0dea53026a6cb3b0cae2d7c5558a73146a2c7422e8dfb266e186430e8935126633045f38be50cf657d41598d4ca983349c5a88db316be2c2c11a8ae12d2a5762693cdb3046a349c37a958f2982526aa83c0132a0d53061c5957b0c023c0a73dd4c11cf53c0e5948b0f0ab21c84246926913be278474b89371b7a393c64e84c519de35bc0fc80451e05349eac7949b0ffa36cc37d82350cae5a5cae18add0e4249a44ef8e9711f2349cb1e95870cae3a5c33d84571b7a593c2b388e9063a0c945418acd0c06280256ecadd15e61d1c47b958cab872ca4ae18ad2ad2f5a5411a55dd83f2030ca6f54d5abba2c1a910d49b0c023fa26d9c2350dde1b8c37880551a3236cc5828adb16b64884b5094892d2a2bc493e92b307fa0c744f688f925b54886a498db3846a346437786f100aa1b8c6d98b1f161a5354b508b3d091a2cf4571969515f249f4700831d044a2b2c4ca80f12441535611a8d191b6652529f7c60116cd36ce11a86f10dc61bbc6d98b0b163a4fbcb508b3b091a2d4432b8ae12d2a5a7c57b53ef9b6608d43718b510cae1bbc68c94af0de25a54b4c93ee9b6708d468c86ef0de2015437196972d4236cca4594d52d2a49f26d9d4af0de21b8c37786571b662bfc5678afb091a186cb4a8ae52d3a3e826d9c0552d2a49f4b538db3055e52d455c56a795aa2bac55e91032d3732d4ac64db387da1234b4d8acd15660c746d9569b891a195cb4d96a58c3652d293ec0e1071a172c93e56a39b820d92b50c5bd2d1d5a6e3d88ab4989311741a6834b018607e462456058dde1b8ca5786f10cae5814ac75697846a1bbcb4b969b2b1e195c3718d19295e1bc4b02d6052d2a5a84abd85671dad5a861f6957b190f1234643569f90b25a766df8d58a36f46dc56a569b846a1b8c37886ef2d335a54b46d68d29e55a561c09694a9e753cc2f25697846a1b8ca4d56959f2a0c9cae987d7223219bc659533ba6763482b49c01b022d5a4690385a10432) (ReplayFast.packedGroup 6 0x2cbc59e9699064e1f5c2f18e6317e21c1c4b1569983962abc51c8b0d20262be46b180f111fa23e465d89150bfe04bc036842b27965a62b67cb0729422cdc58c83ed190d5b361c68d2713d22c3ab65d58b15e15b266bf8abcad8f2c8455d8d6315d153ae5618ab5158253ac71554cf8b8216cca6785ae8d131a2456c56b999362f6a862c84521895ade3e2853d0ac156467d18bdaa0cb22dc0a94bdbab222f6c83296b70fd25a3c7838d1ead6f2f6c11a87ed0b8256441c0968d17b55a96565901315f22b8cb4d90f8ab2356445ed9065046a1fbc6e496c510913ce679c842cab232f6c83282350fe6171433196292d4a374c3eb898128c6309a989c2132b2135962b98d649d6b08349894d278eb2349a71ac2251c6a37125edceb516162d645968b3b0ace2f6c5b3948d2a3e3e944f688f912be166c24884932d725adc57b56bd90921fd2b5cceb517b62d6459d8b67165a159ca57951f190e2c74b5c9064ad6f2aac5398a35063a38cab1ec71f0f312f6e11a90651d6a3464b1e8b5f16b22f6cb148af697b72c2c3318dd32d7a2f6c57081f90612563411288fb18f20972b1ecb5f16762c2cb148af72c7a34961f381cb01e2358c47e88f91976245409793cb085e011457082fb1a4958f6b598ac89d6b524cac782352c7a5adc42486cb1d695adeb5b9065046a5b1633187352d871a5c34c94f1042a08349684eb58c023ad2b5ec2130cc65af2b60c75d16f958f630096b720ca58a4b1e56bf841a2f6ab1ec2351a32198cb1e82132d7b374c5ed56bb8d2e53c481ad2c320695ae61c08327013e5ad2b5bc2350c025adc8f0c5cd23c15ade57e969f07020c9cb5ac4b10bc93ad675a8b20ad670e344f456b1866626fab57c4ef09e247e42a396ada9ce20f2b55c191035a0742b54c3e715695a9e1e487fd213d5a7eaab969ead4b198c6e993ccad3f2c845748abb2d3b43e4b18ccb51ac547861c687f29ac70c746b15065a3c258c45858b5916be41941c0838b071a2bdc5708ac907ce4f5eb4d93caa0cb58c45a88b2d1616478411a87f32d2e2b249eb8d4d20ca2bda6a6c3e7063a2d640e58b5f155628d459d8d4d175e03c425b88fd11f232ec48a85ff025e234c215806d2d3301341e29180ad2f2d642e285cd1a9958c68f0963107020e2c300963d164d58c6a4d96310c0208d43f985cd0b8a47845938b211e065a54b1e56318c02478457e8b2915761ff41e48721101e279443690652c13555c87c55ed863a47f4ac655df863a43e455a51e19a324782770c38107160e347704fe99fd22c928f0d5df23c20e041c6968d0bca17043cb85b2abbf4784a4995df16162cb45a88b671676523432b94af0ace3e944f688e9063a0e0457b55df87020e2c1c6958f1dc3180477051339f1e2bf45928b210792186c30386051ede1cb489951e1a9264f5c8f04d019a022f92258c0e5069a0d3ca5e84b0a7af08d43f985c50b824194b4651e18bb247845858a3514e62aac5968b5116ce2ceca46951f0cae52bc2b38fa513da27ac4af88e9120617fc052859b063a0c8c192860301ce12442498af718f62fb442d885705e622f443f841d21da0f140c983a10516222a8f0c2350bb23e3cac795c5293618043038605165e186c1e48f6f0e5a44cc3f94eb58bca051475a513394322a3c43d88b7165e571430d8fa513d6240c4f6895f07da44cc2e68318a2675714b0e9581091a1f4489985a2a0cb0c9c2f287d701ca51841a695d3041e57b275acf8f0c0254e45979557063a37941e48eb481cb02dc0c380e4a07b171462e503583ce1c6a770cb2d165e555c55d95b9196a440a71cce3915910c665968b2f16425a9455d4235846a0c640888bcb0fca16242f28587030e2e341484111822208d418c883f1dc13e8e41f8e6482230c6411a82db0221312608991188acb46744d3879e85b71b8c131c68f0e7a11fa091c955126e257c4bc858304c6131a088c319046a048c2b281110dea0e2c81a821f160a2c9c5ad8b4b15e22c5c59a880129120ff422e85590ace33944f689f112aa24dc4af89790b06131cac58263a16a194c061804505b5087e1298ff88223159409182350632326c37d821f096e2c145938b5b16962bc456d8801063a0ff40888b5b153e299c5148b35291252b42b389ed1a06257c47485ff216a366432c865b01ee214c43983090c06012c50982628acb048c11a831919362c1c5aa8b4d043e195c37a903518922c62091c2350632326c1c08565160a2d545938b5b169620041f696970dea3e8c58b8b35291252b422e85590ace27b44f88955126e257c4bc8583098e42d432980c3008a039c09181bf02722b0a7fcd0651ff22c0c58a8b5329162c94599880120793fe632b8ff9167a2c7c597901308ba12347258935126624f46608be710da19ec99f86a89ff31d6467c8aff1ff22bea67cc7590cae200471f89ed1d2e24dc4af8dbd27d6593ca8086a90d5633e48f082af16222b9cb049086a3c324dc74b845d17ca460c33d82b303ae0c7492988e8a0cb326c5838b4d1632195c6245035846a1bd4b464c4999362d844008b290e8e2cdc4ae948729f11596624821f1f4608d437a8dd308fa15945818b1516a6548c5928b3310bb20042b38c868acb0c6411a838b0dea21742b28aff15fa2bec70fc61b1bf5217632b8327163e42a442e8b2e8acb195c1938c9b0eb2)) (q (ReplayFast.packedGroup 6 0x29cc6fc8b5f15ee159c167831915c20994a998b1d12c225944af848d0ab2318c47f89751cd213143298d630eb601240e28ef086330c24ac688fb11fa23e463c8bbb124224545ff89d31a723bc2132cb3b16be1bd465285cd159234946a68b508143048c18c8c9b1f323b3c3078ed718f6039c0dc8e830a7615241328b3b16ce547c05288010141099663d8dd9064e0e043fe957b0ace0994b0e848d298109962b380e70dde1fcc2e6859f24c225740f28c71049649a4132895a9daf183c710885d071a38e63778f1490bb52ec71c8b3b16ce217458e4e398ffa55ecb72831d2a7138863008b3b16ce38e457b43199086348c42181230c7618e43078c570632349e4f28bbd9d0602fc5f649e588265b7a18cc3190c022ef459d431990865ae4377876f10720f9420b82e90f7a1c7c18c8b3b146a2aac5398ae115ee2b2418e822501e23e247104319a4d2277c18c88f90ace561a18cc7fd13be2794474886d2bbd027e091860f1dae3e645978fa513da04f464d8b291a4e2c3c7678319164a0b6c7818381064e027c6ec8c7b1d6a092c10992609e0723e4b6696c686333e647678b29165e0fb4307932306323b8610c8dd886332cbc1f68b290c1e4c8c3398fa513da349c58794eb1e3257da09ecb2f0246183c7d289ed165a04f44248b291fd2349c58786e90d965b34b4f413d82463b8459286e30cc65b1439a8d570d2e1a64324847308d2083410a8319037206bc0438075071a1734068813c9dc32cb459785d90ce644cc77096050fe53b5e76b8fa31659262e4c58d929daf048c31d86392dae3b5c7818b252b871e1cb14866316522c84aab8ae92b865bcc18e86eb04262c3cafc84e50d36123449a8f3a9e07048c31d86392dae19cc78184132de93c0e590969f2b865bcc1c48f02adeb501cb4a56f3ad3e570cb78c5cd19493b5e59088432dbe315c209969f2d723b5ab77c2910d395bb6a789516add72ff4a7c56e982ba0642b73c6f50fd95b962b388eb129624844f594f91f4a2c7a81cc7cd0f8e2d9c81c8b5eadc71cf485581e70e2d5b8637593509d8318045a847c38f863b043de56cfad9e5b7ab6bc013002e5b5ab6fc8430efa20e278cc5cd009e1bd47e98649037206bc78c56dd95ce402456856db8026005c00a89b4adb30e3c6fe56d7802a26fab6ac6f5263d5b4633196cf8e6a487ab64c8431a455b0e16187c0ad731bbc2e68ea28a47148c2b14df38ca637cc934568d8ace5712a9dc571092236c2a56c8bd21d9312640d94ac8d0f006462446858d0e1a12a6ed4472a7551de31b94dc921b02644864ecb8efe3b2c3348da119be20dc31f821b0d9a1164177871d243e147c0a350b386c203e407b94769b1340346c440c7a166031a500c0291401274e62289d280d31cb4034555b802e556a12dc25b00e94bae04d92ea9dd700a477551ad900e46b2a0bc7fd282d4ad631692b4a18f124c8634ed990023b62624c33318911a163308684a4a7009c92953b38a864ecaa9dc1b32a7545b600b916c921b008c486492b8cda24aaa08ce8328211d3e194874e973f1c2c5cf4beb8c7a2faa9c7c225271d2dee00b8b7a98cf1ffc633517d803a45f296bc01525ad57ee31a85e2a4270e4c90950a5848e4292872c78721c9544e0dd9512a9230caca4853e785964f9a6c2c66d1b09472633091c89f7719c47dd54bb872657eaa57c545297506a640d94ae830b06a40c25161888a4582114c87d10f62df4114884e8c9f193c217559185560acc69e864f0f41562e1f581c52429509604c809b086108a63ae82290d55499e34b84732cd93fe63ae88550d553c5e3ad8b7c911f2484447859b0c3213da718c3f50eca20aa70fc65716f1355e39a8e3097b718045644123846a2f6cb5c81232da6355cb4683272849355e2e087f30bc6018c7318bf109e133e63cb85e4824756445ed96b9046a499c78b93512b1633e45828b27166a568ca448b17169620046ab85590ace52b422e838d13da048c4f84cf9ad722f6cac892671e2e562c11a93511c3e355c67c83272d2a140c50f4cf9ab16387c3ac8e3f13da24dc6de8cf91a4e087c7fc86890cae11746e2918299f31d645738b15132233e26abd6b917b656449338f172b1608d49a887d91aae53aa70fcafd15fe2bec70f8b02ab172c1c5aa88012d9d4d46331873d2d853c5e11a91e1046a2f6cb6984b724ce5644b5c87d926a2355ca758b0515fe527c55b8ae50eb2186c78b9318a9d72004afd8273295a2c9c59a948915e227b42b3895f2b15355e5ed8381064e17942f180e50a0200341a642738eb2200471f95fb13da27bc4f988f91b7a393c43696c704e628745498a5b15d62cccb64831d1e1e3b8c32b83c5078e355c47442738eb238fc4f9886d13e225e44f689ef12be159c8d18dbd11f21d64400861b216a17fc301900d0b3609cc249849129d6072c6b1935501d62bbc32b88e906462aa442b83012cea21fc15a842ca6a32c1c5168a6b16aa2ca4a508b37158a521c5a688010cae072c7d289ed13e2257c47489790bfe166c19183250ca63b4c248885326a1499eac896b917b608d459e8b2f16b628e453b8aaf16c25b4c5a986572da22c7c30185ff091a37ec22e8e4b0c32187449a893319822f9c5f2867b1ada499cafa56d1846a2f6cb6984b723c25b42b69c6630e7a51f434c56d1ab222b2c5ed96b916c2) (ReplayFast.packedGroup 6 0xf1487683a105460a2c21681c51551088e18e90b2830b084c75a811c818b027c5ab80c50caa195c5a79593027b1cf4a3e96ef2da5031604f813d16c6031481b8185105e198c39e966a830b027c09e8b63018a044608896d2823b0a1c14182e704a1031604f8b2b027a2d8ca278b5d16ae29bc5538a3116722d3c08e860f0c3218740628265030a140c58d8adf06fe156422e8ac7240a534411190bb17c903165ae8b0916ae29bc5538a3115ea031456f87b5201223ec1e383c5177617fc6e2887d2d8103165848af507ce2d742b38b5714de2a9c518829707122b1c0e58d6301e20c6447d88fd11f203140648bbb124224542ff85a1085e12441838228852f2bd458482db01860c6414b8ac68633072c6b188f513f1047604f813d16c639945a78b2b289e2d745ab8b391bf62c6c08e832710ba099604f81850a060dfc2e980511ba623aa0c2c37d06d9047604f8b2b169e2ce4584813d16c6513c5ae8b571bf62c6c1328e650ace2bd44358ac706322b7c1cb86390c7620bc08e80d301ba2e34a378d6b137104760278389030a287c1f0800d242e1404791811d0bd10616196832b1f0a26e409c8509030a17a21cbcb091656159c4358ac70712164a18ccaf507ce2d5c5378aa706121ed48048319044a23ec1cb875d05c5164e584856710d62b1c16d829781ba2e3414b4265813e2cac09e8b63289e2d3c5ae8b571672099430781110b261f4c1bf837d158e174c0288adf0c96374c4758b1b091a117461d804729a224f4686867b10da1d5c755933e91d704446fa84b5112f14fc2f147d3813e2cac59c8b4f0c1e044428185938c1e159c5848af5063a0f9c47587d312b223fc43687b51ac62b7c563838905b6030c06e8583171a193422e881916360f0c1a4804f1e710b6e16d832d0656374c4dc4265813e2cac584813d16c6513c5a78b5d16ae29bc5538a31167237ec58d826515ea0c9c732859310bb20cc31c8eb9280e1be4344837f0ba601443eb87f78cde3a146fa4689a80e0c9c1ba911b1f1a5a422c9c09f16ae2c24595813d16c6513c59c8a31154e29bc5ae8b4f04ca2bd46fd8b1b0ace04442c9837f06fa2b1c2e9805115be0c246e98df5090612d42cd854712ca3aac64f459395ea140e193836d0a0620641a58745087f3e5410b436d864e0b6c1b694c70bc90db6b0584150f450b6e281834c84cb159c18e88eb112e54ec6d8892117622eec24985ff210e180c07c80f7177e08a471587250eba2f8c0fe8aa8827b027ca4b40a18cc644d204fc1230c1e176404f87cd0142299c5938a29153e2cd4582813d16aa09947cc8b5b29263b3c7d289ed13d627cc47c895f120621b485a859b0bfe180c073843f18f62bc407b82db16963c0c56d931b247e215c1e2887e85b7196c926885710f622ec1e2821fa1da29f209ecb27193656fa050c09f0f9a1f1c091860f0cae04f457f8b0301422c1c10f8b0d1c7a2bec37496d32b1d04f604f86570f9a1f1c091836d0b2604f416d8f991d9e183c5928b33169a2d4ca918fa5190e27b458a895f216a039c63d8e210d1104f632b813d2b8a3b04b1494bb0f9e1f343e38601146a2aac5398b6715ee1fdcb11459386da3e8c091863b0c72183cae2865510ba2b7473e87cd0c0237e45af8af710d62b241c696b32a662c74259896112ca12342ac8c6311fe12fcac6844f15c2164c4fd832d0656022256ed6d72b862cb242ec6572bc90db632b86550246183c1b68f991d9e326c09e8ec10dc6571442e8381064e376475a9395049521763e787cd0f8e52ec3008a35155629cc5b38af71f4a1fde86393e313d90db6091860f0c7218ecb648d271086315c32a836d0fee5b3ca0947f790861b8c46b87cd0caa5b3c978886b25b90db632b87cf0caa2d445778ad92a8a1dbcac684e511ed027e091860f013e2c9c59a8b050ace0db47cc8b5b1d9e20047d289ed13d6257c85a80e718f65664578436d964e09963008fa316b1027e091809f15fe2bf413280a1160e0db47cc8b0d1d9e1d646ec8c7b0432039c85a8c7f12c10db609186390c763534967426595fe2bf45438a11293e048c3078ae501422c1c10f8b0d0eb20fcc41589ed12be36f485a859b092612445df86aa843f3e8cac740a19936563a04fc1230c1e027c05082651f323b3c10f836d167a2cdc6ec8fa50eb208644c789ec86db048c1328f991d9e02847cd87f71bb231ec125801903e207b41b68f8b01ba04cc668937310911fde13281231f323b3c6ec8c7b0432039c2b3860f0b3e25844af8bbb13da3e946b681b91f323a0c2a08f1902fa17a2139c0e7256227b210fc09f01420994091860f0fee09cc59e8b3715d62004b0f89ed11f2563456a8f0329d63c6410f4273813e09943fb827305b70b6cb6942739de2048c04f80a104ca1fdc7cd860f0d1221746fd8add04e60e346c6871f2cd61f54338866f149a034c7c94d8d9b1a3752778c09f014209943fb8ef11e070e2c0918f9905b6084c75a825104fe44f418a834b058a1f548f54ef18246027c05082650fee183c42e821f1c4312dc78c827384e65a64565485d96c22004b0f874713d51fde05082650246183c4248e2110ba0e3478c85cd0d661fdc37492212bc109967d182649daf0e2c792486b90d63662132c1230c7618e4050860f04ca18046fc8d4d8826501c4add6292d2909963008b3b1556))) (q (q (ReplayFast.packedGroup 6 0x96c091860f11ea37ec02993450c6618dc8b6836d109258844f68e971b7a587472e8f9507161fc43f785a72926195c5f28dcf03f227ec044832d06960d3ca5e818f00ea3a6c8a795c09bf721246ed4d01961a2d6c5b08b671cf62d4a398c25b0246183c47a873125965b840298fab04a63e54732838b0fca04740fc8d0116b62cbc5b08acb163e2d4c32b81cb0ab22f94afe86529a0339746808b272a562ca455d95f90eb220ac0e58cd89a0337ec5838b5516322a7432b8d009bf737eca1d92b31ee62c5aa1dceb112fe30e454e96009d63195c5f1867f0e3e113c4b14dfb9bf62b0a72ecb4b1d622d3472e8ac0a68b1bac1c58184a597096cb70873102463eac12988f5134218dc3078c4325962c348098b5b165e28e453b8aaf16c22be45658b1f16a6072c18e845d0ab2195c329897512fa3a5c47c893710da19ec1b08e4b085610bc39180ed09160f1c96952cba5962ca455d8ae92bf22bf40e58cd915014b2e96592b316aa2c5c7b98ac2a597201c9658b07169a55645518a2d16322b1454e8657039611744f689f113e63a5c4bc886d17ca19ec301911f252e4182965cdfb0eb23974b00880107da397c24185b50f2e26042f487d70e0e494a72ecb151cba3dce0e5855919b137ee3ac8ab72876290c55a8ac115725aa46fd473184b6048c7d588f50c1e26842e2838f1a56491c7b9880704a63e543988b5b165e2d8458f8b530cae4b2c4ba8e97126e373c72584830b6a27ec08389b6a597156432981bf24a62e3440880dd2595494e14889629bf711742ac93451db2195c4f6822b0e4a031474b92530cfd1cc63988b2716964acc5aa8b1713da27bc4f8845d0ab224dc72789790ca6131c2ff8dfb12191cc6398952b164a2ca457495f915fa1d6476c88010e3e397c14884830b6a27ec08389be8e6358145838b4d154628b458c8a9d0cae11744f68e9717ca19ec2ff8730ac0b1d64b008801153a0fb44f689ef1d2e393cb0286571cbe583624185b5020e00fc6e789faac0b46ac5128aef162a15642ff86031db254fc39956018eb22bec5818ae508ba156432b93190846478c4f889370e461c944bc84c72bcb243432955e387ee4552729ce5317d9578657d906b159d577e6268e53843631ea4ccc0bf281523d6b1496951342096c09186370c660e1472985a913320ddc1bc87d506620ccc20e82ef05ee23d40444e53870a268412d81231ca608ec7ca8327189a3e3408994c0ab870e146fe547789da111c6fa4e538c6618dc00a9476979b0cbc2048e5284b726841948f951a3e1f5c7c6825b2bc654140b38b8918ee18dcae1801325160a6c995931507aa14045e68718ab871024205916cab3b0bac14244818a4a1202accc2c72c1954ee19790cb021a0e1c82586332c2e4462a75c5c12dcd53569dd8501266153461978e79070a3e3433894c116d2059c089840b18ee530e10d8376a98300fc0208376a92f0fcc6e153bd8e7a4ef26e1cdc310494e96b2183b8a4432d4c7588d78a42f51ec421961b1e06504a899c84318ad285e50b8d449bef0d241df49a18fb2027c1948df719361eac8998959108634647c6961b0c7626823d5c3290ce20a749d294730ee200540b283bf0f564c52899cdf719361f6404f8329244244cc5c48f991bee1f6404f83291936488489994f7171206ec74493309713059c5c492170bd53c9641187f91e494f8e5ac8b5116ce2b844c88af6a74b1dcc14d9472a6b7072c5654f259e4a2bda899cf8d0fa60224043950a9bef1f6404f8329226625647c68fa31ada2e2c6938c7f1bed349e4ac80152966349a899d1330fb2027c910866f0ce2096c424836d26b65a5430092b0a6b70db41c58ed70fe24e942e8425b86520f6412d94b927ba01040448087007e4d6a1b6c36d164d4e96300969716a14ac6af08b66a4431f64724809ea42f140498a4bcd979a1d5212dcd090e86096a902c63b2b3944d63318329041a4eb25eec06f042a2f72899c7d91cae027a88dccb506c944261c690e586524c5498b834d042a037403a50bb8e7a34227fdc69d05221a627f4c95923b2349c348479d885210bc1e186510f3a2062753c0bf002e3a0c978930d1d4d3e76631910911153e269d2871c9f0b0fbc180842e9e731564969879e9e4b2d9ca4693189b9b12446e64f19891a3e7278ac6e301413c0e31d8ef1882220ea760c61d0ca53aae07a88569c4f26ac3cf83012cc6108e4f689ab12ea108c3294e21838a194a6fdc3070e4a35ba211c82b08461e7a6eac48d1c9536260e5911f1b1136c60e58045025d2e8e5d188129b1b0c043cd4d6d971625646fc8d4d8822349a64fcc9f1a4e541c4acc959066e059c9444d2782ca386463f4c9f881e52cc208801729a931fe046863b15ba567261dc6f518b92b76284960092b31e1c14d90e50cde23d6284871c91d7103cb41485d908a4be23e9c5070ee23e345ec808a8b270cbc1ba8e2706f5140e413882307ca1d5c7e643a18a120a74043420384062cca1cbd4c315ed0db67f48b2e85b703e407b8b7e852f1bac8f5428b8dd6310a132c7fd10022d9a062c801063a3fea04fc09f16122d5c59580c503b2099432b8601169e5b4c5b1426596722d94acf8b571656159c40083ed1f4a27ac4f6895f0b3642d430189f310da176424889031656159c5378aa7146217fc4a583250646213c42b887b1176) (ReplayFast.packedGroup 6 0x538ca9095b0a9c73e5431d8835082e0bbc7af9217a3125bcc38c4f5f93f63d7a532d1331a3218eca7193d52c360154532947b272e485c75396db0d225906b3783290fae347c32a927d01464b72532d3d514ca5a549ea8a650ede20e4b0d96ef05de0ba4b208f512de658b2b7acaff15ca2b3c57d80a3156d5bce8c4868b0e39491e2e59246a4770e2c91d54e3a9c64172051c0a30fa2480a65acbaf196a43e2b77cbd1107218ec20b56ed8d160a42b73c5c72dcd5a9600b8013017e0054b5251a7998215648d34c018dd23002051c48d044a03c40518d58a5eb1e0c97a56e5895a5342b70c23f070a37b477456cfa8ee1124a6855eb824657ac1485403a8062932b66c7830e395b265838fdd15e55b165708b1d26f22b22542c01d002a12b43c58a84ad832b4c5878b2526f22aeab5cc0bf2d4b010c8b35699871a2902a6bc38b29ad5a5e00b96858cd254aab41c78b011212747c15607ac0e073ab31c40f24fd58864fe8122ac3b0fcc57b561195d640842cd560d8a8a15243615609966e52842cd55eb8a4a57aab02c509226d580617582e70d890bc617682f10d8957f614a873b0e2d57de19a947eabbf141c3c08bd8ab83150c29f8d84aae7534410d8bd30d89550e5908ca715d154eea468b3b15ee4dec2cd552b8082010c3644b83894e2e0aa82c017002a1f4a8bec49d22f9535e3f984d705092f263eb93e517921d1440c54d18d9234cc36140038f02000aa61c49d08d227eaa3bc5430a7e1b0aa36c6c50a8e1b22a1dc7850822103ca598ea7002e541c00986911bf259bc00f86570e42262a6a1c6f5071e350a9b1d3631591341e19b8d06a7c708943ac8dc29a631fe44138d311e654f5e16183bea7232c0c5828b0d160e0d5c585537f8cc60a54908871aa0434084575420384062cd29b1cac3158a0d5c560532ba34a10aa1cbcaf9072e2bc2965cb3b16b22c745648ae124062bda8b6c9a102ca2ed470c8086934302340478adc8247268412d8635024645b42e094d70b66127c89089591d0545b612d8b8b22d94ac60728350a2db268412d8635024644844ac8010a243023c6a6507f811e31fa7b9cb610e422d4a6fdc07100de1d526fbca2514c62a6c5ce47d3808600fc2dc447f821a0e1ca61904a84b711fc091860f04b6326c6fb87d31bf53a6e5b38e5d1d3337047d04dfba92a524c0d48fa113da23e472e86011bf5397eb528b0c9cbb2c2c570958d15ed1f4e6fb825b1936268423f81230c1e1bc462187d307161704a4a81a91f4227cc4368e5d15762cb4b048afc9cbb014c0c281a91f4258744f68e971f2a04740fc860116b22d4432b8be49bef268412d847f024618cc31b895b0de2310c2d495de8fa71bc481e447f84b611fc37789a10b821fcc3e9832900c60e343eb866328ee127c24d8d0186521f5c398804302ce2e2431b9391002603041a38cafa0fe0efa3e9c9a108fe170412d86b38dde343a343c7c50f760bac189447f9a02268435986870652096c42e847f0e623e343e9860f0c6618dc6fb91850ff2180455d8ae92dae26fc0e583f319120a6c4f98caf265537de9f189bb1bf21d5c14d932b262a1ce428087189a032684359825b0b8a0e343f986e306521cc47c687d3149a034ca97468786521f5ca9d83810d0e369c0f594c10cca574cb2180e51bed31de08385b491eb045474146b39342096c378936304b61bc442e89a10d66310c1c5903d00a60ca43eb8f951f1a047447a87d30c6618dc2d48601137e5b5c0b380c1053637da3e9c3291f1a3e543eb8b890fa60224043801091eb26eca828167171231dc31b821b1bf20c3c1424731866a4482359d4d1134111fe3318f150e6a53c474c85e884c754e457b425b84b623d4398826308fe2c348098b5b16c22be457193d7159511fe39888f508fe098c02889a104b6048c31b86330c1e34044f689ef13e227cc74b88f9126e393c4bc886d1ee645b43ac914f132220041f68e9b06ae4c8c72f92b109061accaf385c10b6a3b4408b93491302006452687e71cc91ace77186570ab24a6422e8be52a7e131c3298255121911fe39888f504b611fc73d86b288ff1cc447a89a104b6048c3078d0113da23e47b9847f0b821ba472e4ed189de13b4290856288ff23d412d81230c1e34044f688f90e62579c13189ef1c9e27cc436916d0eb23b4472e868f1ae21c7c23f4ed184b61cc413181230c1e23d468089f310da45b43ac89ed11f2579c4d089ef1c9e18cc2d38d710e3e3e5433196ed1da1397672e87eca2db568c56d93cb15853b4633189fb08fe1f5cb17871f065a5a1cac6897a9cbb5b4c42442638e6223d412d89a10b8a39741318b0d16b62d8457c8ae32b9a0e34b59958d061208941e18f950fe62d4c47b88fb0cae330463c8bbb1b9e1ab412e9611090607e4aa1946c84c739744d085c50e6223d412d81230c1e34044f688f904c60e343f98ed11ee75a145834ed19a0227cc43689ed1b7a23e474b8ed11f2a3dca8a7d52b164a57dc9914ed1ab462b6c5788b05061240c421780e7037e3b427b9c75913223a6c67b86572c193a6e577958d15b126465678b0313222b9273dc6630279397639889a104c61bec695c38d1a55098e12d89a10b8a26141c6884904c61fca6fdd52b2b711cc64d0937f0e613406ab98a9d2a9a20aa398c8f504b626843988dfb00a64d1468087311342)) (q (ReplayFast.packedGroup 6 0x12b48b3821b05da36843d78716a33f19a4b668f9105de368280ec6390c7619a43bf8fe915ba07bc80e953529a140762568443203a161a8cac66b0cda021a890cb5f1b262b8288dc78b1d5d42267c184431b6928ce3308a3308de3ed283fc84d10714076a5784430892591a7f4c6390c7611627bcd5e5098928ce0f78db484a308f480c41ef9466171c12886dd0cd21dfc5d486c30d8a12740f78041017216227accaf716762b845858f7915913c46b548ab694670944519863523ba12ac7f486691e26106cab986d1211128ce1288a330cd21dfc7f48f110c7218ec7ac845929a6571c81596f30e2d3c463bf86691e263c446e984ad22ce1b0c49582f324bd3d667f4825117521dfc33486390c762a1422c858d2a8e02e47ac4fe984a22b765d4877f0cd21cc44ac83371be629744508adc9f6b18e431d96e485770ca46d483d505760efa7d4c1cb15813de6b1893ca9e231e24b564f0d9086407277bcfe916bd39c6b628b509adb1dd45e84b898cd6022a519c251146619a43bf8ba9226239e452e85091f6a38144f2883f14da591a532c4132a4d28ce198947e92bb08fca05425184a2257431a8a332246533a519c95d0c6a5a824aec25114ca210c4ae85c714661f9c9ef8b89171631fa64fc42b03962ada63fd1f91da12e269fb895c94672994128895d27b6448c5c485c70fe628cc31c863b106656b42c384670522022489887072ae92dee6a28ac0949305f41bd4a33846a4fd473c845103e228ca4aec2512c5209445328b8914921fa44ae4a49949209445328c7f16f65a5263fc2512a42448c19393271f1a5302524c25114922e261aa840d12b21cc48ec8c7e96f718e431d88332b5a08ec1bc837306663e2a450c6390c76005a128ca65107e22846b688a104a218d45ef912112b21cc46f98e8284a3228472b8a651142210c128873120fe25642e3832913924dc43eb8f8d0caa2e2464f8ea70d22004c5bd941325ba59bc7bc894f121e03c4112898b1ce20d943ae836307e21f4418f83211552481a738c8f7198247a26f9c6390f0a141c14985eb0cde4e12128c9c904a137be0098017007933e60e7818b0b1109464508a651086014c67c89590e6209446f74c7f98fe3a9a6f7c32907161f5ca0587e52dda161a692c3e51e2133e602988a106521f5c4ac87311f1a48145c48cf90d212e2631c8b89011533e675394132c825b6a450c9c91142349467c8bde9a4b228411a8a65108620fc6f98b0b16b22d7c57b8ac916760f9c0e58d6301e223f447c8d25197624545a8812f11a601146f78ae09be737cc9b88e709daf59249674e718b8e228411a8a651086014473896ae9be737cc53288431fd2014c9a291571dae198c7238e9523b212cc511962f12f647c44b74e958cc6391c8ab94e70966288ca174df394ca210c02988a11f5237be6f78235071637cc046940b1f2a09426f9c83d046a47644ccc9991a6656726f7c23507164654694d4e7082e086c6f748a193922282524c5cb12b927262e58d2892bb2924aba48a194ca20fc421860f0c6a18e431d882f114244e44ae8b0b16be2bdc5648b3b163a072c6b1855924ca194a4aeca65108618d47f4883f0c1e18e431d882f114244e49c08a65108618d47f4883f0c1e18e431d882f1142198c89c80530fae0c6c7bf87fd0792257438f946f0e2e0a244e4962f07ce0e7448089111d0e48fc96e89af15660bb405c85890dd63a524aec3c90ffa014c3318df315862ad455e8a7b140a2ae4b548559091a139477b88f7126a25743ad90b322b212fa6f9cdf31d0e245447c8d63268a561a450c57b0bb23c345858af715922cec0e58d6310d60c6447e857312f2447c0c0860d019a22844b54f0d9fd23c348cf911b259e171c7ca94d8a237171c1e4911b15862ad480493711565446e88d8af115de195c93489df23cf3a5c8f34f0d9fd23c343908ac116663c0c577519f9f2a12cc8cf938195fe2c145728afb29c62ada8cfd19f156a4b7448281451ebe46242f4519f9be6446e9c08e869be7072c57385591be53ea67f48ed7233e195c39096f524d20f244ef89e12dba23e472785592b0e3a7c7d48d6315993fa65628af3166e2c1c781d6311d0d3b5e5618adb166a2c1457896311bad299688d8a651dae38141c287ef046a18e431d8bbc94cb446c92396e714ca3c0c4ac87312a2620ec41c91d91fd2183c31a875700264b74b6d80170396504c00f8559235e25d432955138e622564781911b248e5b9c532951324764f92a89c60f0c6a18e4a898ea70d22004c96e94132db6007ca71c1cb091a15647e3935f9c12194a76bd35f1796446c5328f951dae0e2c6c58dfd046a18e431d84b329c620e43ab87871bf21a44009801728265b6ca838b7b003e50ee32b8b8ea237256c88d4565891a15642b2511bac361cc44ac8ba31e06299419487d71f1a347c32a93e1223620e48ec8fe90eae3a9c6fc80132cde2dec4c5801ea2372564781943b223620daa1dc7572875446e1f286350c723a9c96e94130d22004cb3781cb01e2007c1848225223610bab0dcbcb14ca4d7c7ca961b2ddd4d7e82e8635106e16f49af968eaddf20ec41c91d90c761e1c6fc8691002659bc00b92cf25e247c400f561b9f2a2f2c532961b0b8e1fb411a863b106a105ca6cc5870b1229b4a6c561ba9ce3e54259961b0cc6288c723942eac37) (q (ReplayFast.packedGroup 6 0x47e474a8b8b23f64a642a781930fb6272c63193eb185e041450a8b1915f64df45734105820a198c79d87db1396318c9f5918307f22cdc516948323a2192c25f43f98fb6272c63193eb13862e4472789c518e247dc80a8c590ab233ec25f848d0916221c3ae83f90f32463438f91eaa3ef393457f454f812a07bc757832722463e349e680870e1a12ce0b185ea820b1f6c4e58c6327d6270c5d28bbb138a041459b8a6b145a2c1ca418b4d15e61ff46778657063a55fc112822b1296153c8fb8d65254d04163ed89cb18c6393c4e28c710966405462c855919f6041459987210f3259d43ad888689671f6c4e58c63096523164629106985f07bc14987db1396393c4e28c71012a3a541ea8b8b23f64a640c9823523f22c5c5aa8b05166a15643038a9512d63abc33195890eae47ac3cc879f185e2b6c393848905fe2a8294cd4132db6004c00a8691002e123400f85590fb6272c63184bf089e3a428fdc1ef012a0f54149823523f22d643ed89cb23f61d5c75751f9ada625aea908db487ab3a5404a829327ca0ca403983d5129a52e420891f91be6349c00b801f002202549f283d500e60ca44a684111be65b6c2ac81ef0fb6272c6319413091a25aa6f9c7850a0e2f646f952659ba6179425781b1184d497e2ac953f2532195c6188ee30d520b4c43d848b110d47ee5dd8b1d16762d7c2468d212bea156432a8c2f16a128ce5aa8b0514662bc28fcc29323f21e146a68690a3f302549f28dad03de3aba6d6c7451b5945964438cfa9d2b07bc149809512b208d43c3808d1a5f3abc511ce912a4211dcb3690aa89672bfc5838105891a15644b5409583de02543b7829307ba041475c8b5723f62c24a278b630c6a18ec6da844f096635aca7289b9136a198c72349b5a31211ec38c852122c912ce38f8735298a2d3c5d88e76820b0a4c0f78635012a513c31c876f07ba47e4227925f0c76183c2598a2324ca1f6c4e289cb020a31c463192cf00265b6c05f80151d06504c9f59269121e12348e8871f097e4bc42a6832706f620cc3dd41059a5e270c5c889c518e2183c31a86390c7607bc1498095289e47e42278a2324ca12cc92f8afb24d21c7ca7289b5065a036c2c485d51d2a0414af34d2f83de18d430789cd12f240344e18b911396318c4e28c71198218e431d8293012a513c8fc844f14464994259876f07ba497c9c0871f29ca022419680db0b12175474a8d2f020a561a697c60f091a3b7c25f80e70a9a03043df85e11a5d4e069348e7714222bfc58191d10cc639f45725265946a2aac58e8b3b1bf2123476f91d10fb6039c57b89cb2c520c9c2098bbb16a20dec10c8cee94471f7c04a944f05262d640f786350c7247e4227925f160a18ec34884b30bb227144e189cf18e2240c5c8886d0c0e49a438f94e50112029c19680db0b12175474a8adb14462bc4082c413020a44ea511cb0507921ff41aa83e7063a3f7410e94a5055206541ce44b3852618d404a944f0c7247e4227925f096614246b58a230bd21c7c0a28f8d064e49943ed89c5198239dc5a88b03120a2bba932cb59160a2414578525f8c7618e431a860f12b2349ca7b88a12db61a44a09894f121e4744753520585f610c28fcc1ef28e9459617287be812b07bc31a82930c1e02545188a6f154e2c6c75c8b5716722d74167848d0ab21adc4b54f3b889e36d235bc559091a24cc6318be7174a46744bb8c4522f2168c3ad86530f9a15cc0cb81cb0d5a2efc75640958c6a07bc6da80951e761f6c4e28cc10d6d3a5607094cd1abe52f4109847a8d6f113c14986390c7607bc31a884d1f2a3a5445080132ab658a435b4e9585261e1c7028a6d10723a541779189258a1c6279dc1ef0c6a18ec31c829312b2349c45080132db61a44a09801f091a15643ed89cb18c625ae79d8db481ff2d545828691146638145784095812a40dc4098817171a06240c795630bd102564038fab03de18d4149863b0c72183c2bd881b0bb220cc4178f1b1b6a113c8b2918912d6551caba85d50fb627144e18cc11722025458a8e771d621c7c0fc87151b2a1f546af95e6812b1f6c4e58c6327d627344bc89c5198203fc50e8a5b28262cdc59982cf0ab2195c73b8eb12caa12fc32982b30916025207fc7db1396318c9f580ff1dbe47440739183064e44ea4b5ca67153e2c5c59a8b550d220b3c4b551658d1e5b4a4b5c5590fb6272c4e68e4f18c625e425f912f0ca612240e2886312d62694306876b22c947463ed89c3174a272c5dd8c63091a3b7c8bc8c45097e467405880f90f9a14bcaaa5183a3062bca78dc82f106618ec4ac94f70e6222841d687d728f23a243a187191e3617a24e3c48d01e234fc8e889c70f9a1f442b9875b0d5a2ebc8f8c3f1170147a635384bea03b103480e50898622083c143501d86aa0cbc9fa91f30efa1dec0b28ea69f6b015409c420b8cce082c34c4f7f838a4b4a5e0c7db178239da56ec389272928ce5148a9f26fa2d62149ca33052618d456e8f130cd22e2c2f295b103661a3cab94add946618d480e82938efe19a431a966305262ee4a084a339f6a2b745198f131ba61dfc3348b8b2b6212b434786c294672ea43bf866915ba18e431d8a331efe12b470b868f017216327dacadd1f6a4076a9095b11e253ed63bf866903de18e431d8fe9203a467c8448fb4a33f1dfc334919f0a12) (ReplayFast.packedGroup 6 0x459c176871d0a121f5c1968e1684e30044594801112b22bf43ed89c3172225a4241827092d319a43c39167223a086457495571fb909c630789c3174a004431a8b210b46039c3c3895904e2270c5c8801115fa18d45908a57151e286440386690c72183c2ec8ae92aae3f7410c916704162c940f7860d8e3e59aa105c73d239235ac25641ef93862e942cd85710f9a168c4e689791722272c72789c5198219ec1058515125207bc23044df95fa5a7c596449793862e948a695c4888f0e0419393fa87f3159c3ed89c3174a167c07b80f91b32468c8a68b7d1116226c49780cb092e456462a430d8ae61f448f890b28597124407c80f704522aa439281fd1b0d0aee2ac84891ade3dfc3294271864e2992105c31d07ce03dc1af930f001507be8978d6f0c1a0c1c4b4419fabf22ca20b4c44708f9040e08182708023067c0b4876f07f20c345c5801128ce4b74a7f80151ba607bc8718e830086309ca09944f1bf2253c019890f0596137c0e587df138a273c638886d04164b3c934860721f21814979887d07d243a2105c01128ce067c0b4876f07f20c34a7f8b8b002a374c7418043184e179466993e502be082c06182ba861b067c0b4876f12b202340088cd31ba61794a638e910b120c340ae893f9f2a0222472c08d01223c4c3349572833f18ec31c86350c1e07bc008816905961dbca27819f1d7222849ce8e831bf200546f78fa709be4b7407085c919f204ea26fc0151bde4e7434881cb0fbe27144e689cf198225e443686530a9a13ac992844f08ea541c73b871f101a48147e4419f8c760044a3381d103de18d44ac82cf0c1e05a41658cd30ede513c3c784b70bb23e544b5844f08ea119c04480a7065a036c72384df0b12195426d830d02e62eac0ae83c30bd2030438380e727e63f2417d819f146229bc5a78b6316722b1c5ab8adf1a8a245448c8e9712be25e488285a3092636220cfc7df138a272c4e689cf198231c44818bbb12f221b48068a5d11ca593c66b8cf116f61ff465d8025185a0acc395887b10fe22dc49f8cbb004a10c40cf81cb10ae2af42b88c5899e335145644cd79cee49a45a8430d9ea201d41868fc892d73e544ac8635002216349938f5f2a8e5a0c4b54c818f660b9438b4c598922223a5d5c15d22011336140821919010aee0b4801103de0ca498a901d1b520aec678834d041e08240b381cf072200f401f92be887b16ec66b43dd8b924732165c6d907b90906209824106620dea147c30f2a1105a614782cb02d24bfca7f4169802205a423882cb051e10f400c960b09990b2e0b4828f0596004423384711a9a3dac6938475089e07bc5d590e31856556a165c01108ce11c46a68f6b08ea02344ac8787011251bc195875505924ae42f2428f802205a423881ef0c6a18e431d828f065a036c0098787099a31646a08fad018217840ae80751fb60b2c1648de8899b036c00894ed001a35040e896e917190a3e31d8639002205a4238846708ea113c0f784cd1a9a0a3cab38eb8851f00440b4846708e2353431d863908ea07bc3c3808928de0cac891875505960b24988828f275d3536a768f951dfd349e008847108ea3c4c334877f1716480410d9573236a1b3226fc6390c76004c3c384de94bb351455b48e59a8a2b0a26fc0110cd22ea405c85890996137c36144cd8c7618e4334877f1c2e3fa452e84cd11c932f65a88cf516b110f60f781c38f0e3aba0b4c1c300222e2c6e985e528ce58b499391730b1a030c0b4820b17563a42105c1ef02ca32f48714169811a25640b441c38386353431a8011087a519cb1693270b1a551c28485011cc625ac03a907d0c7618e400881ef04160a3c75c8df90fb62714638915a851f02241478671065657ba52ac07100de29543aa85092ad130be37693ce8b2f104ca20443d802219a43bf8fe9087a4c9c7ca8a5c887b006c2848c2e838718ec31c86350c1e07bc4ac8d271d72228405f80132826010c4a7890f22ce256434887db139a32ec4e18ba517223a9c00885870b1a172406192dd1b323f1c4fc8573087a165c24981c3170135362c68d4d2a8e1404b168b8d29d937ce18c8ac69aaf02e41d64d4d9e362e8a697c20d260533c6208816523e532f6a0992dd1d4e072c3ef8cbd13f13166209907e91cb058c4724c2f82c60a4a511d4ed001a4e620fac1f50fad25ae2248fa685871b8411e96830cda1b12149c49d0899082e37c805109d5058e335866d011102566858ab4802300443b78293012a288c11a81630cc61cd46ab89390e2e1a643df82e503cd058e04a80110ede0fe404a8a23058500460f7801114460a4c04a8235185e25ac6e985e30bca14040ac816300ea484410589b892d70a4c0f78c2f011e0254932896a985f2e2c14981ef0022288c04a823521c61e1c6974a23802207bc4ac8a159be6353487143d5963a2cec6788b50820b2bec58195f515fd004604a829303de00443b783dd020a0fe41ea86630e6a355c0508f570d321c5caf885e5274e079a2a7c1e71d250fe66e985e30bca14040ac8f5128910f560088105012a0b0ea908e90820b0a4c0f783dd012a1dbc9f28df327ea01cc39d95fd0ac21efc3ea82c305820c449d84011812a0a4c74a83d5020a285404a8293046a3e541fc81ef0a9e004250ac08f24c9153e4268c8287f3582c511410583de02541ea8293046a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c49fd850914aa56ea105c2230c02082a120c0371d59088e105800f0022048c07f80831b4220fcb6f86690f0e256431a860f16be2cec5858af715c20c741f383091eb2088c241914d12ca23fc436835f06c210bc10c80e7037e1b14b4c838d0fca4fe2111c011024619a43c3863b0c725344af58e4713f6385a105c00f0022048c2238011001e048c0418da12dbe2ca407f8ad312b22bf441f8b2d079219a43c38ae92aae0c7491f813d89ca244a07fc6690dbe4bd2041c011024619a43c3863b0c7218d417982ef2ae6459c38e86dd1eb9003e0088635027a571400886350106256404f87df0022183c31a89590106027c09e86390c7603fc2ec83f9001e524c3c789c51396270c4e684971982311c63c8ba512f200ec2418491210e039c120900d18fa104c11186030c02039ca0383272c522b841bd8b51043217fc28790611401003e2ec80110c1e18d44ac809f07f2104c31d8a19151e295c5908b27165a2bf41e487db001e27144e58493092233046388c791776181c93486050e3e35aca7289bf014e501cb148ad3164a562c513400f8022256431a8b21082618ec30787db1396270c1058bbb174a1c7c2cd94e50f9a35acb58800e87f3165cae2958f2926297401d849309221f7c4e289c3139a311c5c8897918fa40341fc459796422cb457e8ae907921ff4aab87df063a594c4e289c3139e31c44818b91174a21b4154839d073e3f740ee90d1032903fe167884d1c0a03fc0b487db138a270c4e68497188e2e444bc803b2b8a124c2488c7d201a563c1fcd2cd04c505a65908b2912d22bf209ed44f002218d4041896b027a19543ea86630ce219bc04483f90826183c31c8169166e2ccca03868915aa1be41bf85d3157a01449bc87f7162105a60088635010625ac09e86630ce219bc0448959013e1f6c4e18ba50caa1f541fc84131c0a183c31c863b210e039c1ba85970df20dfc2e981d100a21fdc7d5816912c62e34408815d01ae06421fcc5d9103600443078635059e256404f88070fb6270c5d289cd12f2403453289cf10da2e444e58e4f138a240c6238cc1014e2eac01d83f9166a287459b8aeb1666180c1f3831d2b1a365c11586a71dc655c45bd84350e4a2e5a1fcc03b0bb2206c008860f0c6a0b3c4ac809f100e403453280a70f0e159c63e908701ce180c62c849309224b3457983f9038a0facac580ef085e0f0c55a8309143e2b3262cc60f15e25b2c1f3831d01a603040a285e102ba2e3440c871907860a241cd4bab8bb2206c008860f0c6a0b3c4ac809f100e1f6c4e18ba5139a25e48068a65139e21b45c889cb177627146609609229a584459a8a1d16660f9c18e958d1b2e1aa4301822b17550fe65be8ead039617fc83792d3078a10c2111c5670fb6270c5d280a721ba022462a844f13f504f6041896b1cfa31642ec881b0022183c31a82cf12b2027c40387db13862e944e68979201a29945c8813d145a2cdc5aa8af32ab2124c2488222827b176440d80110c1e18d41678959013e201c3ed89c3174a27344bc900d14ca273c4368b91138a33043c383f9166a2874575860307ce56347ee822b027a2cccb35871f16f50fe6241803b0bb2206c008860f0c6a0b3c4ac809f100e1f6c4e18ba5139a25e48068a65172227146238cc10f0e31f41fc849309224b3409e8aef2cd6195c38f867b089e27ec7ca962e87f31f6c4e689790c1e180c4e28c4718fa00ec4e58e4f0f0e0b3c578966b0bfe1c7c15d83f90aa2334e29991ee98b3176440d80110c1e18d41678959013e201c3ed89c3174a27344bc900d14ca273c4368b9113962eec4e28cc12c124534b088b35143a0f9cac68fdd0c0608ac09e8b330cae1aa45d5d33f16f72f8c73b92970a2a3d92532d49f1422293c5828aff15ca166c2cf849301ee03e45548b7d0cbe0c7c40293a092d7256431a80110106027c16786390c1e2c845948b2715fa25a4209896b0caa1f54331866f1d0a1f6c4e589c317762e94007848d161e501c34486f906fe174c0288df4801f168c00786ac92d7004430782cf0c6a2c844ac8afd1cfa25a652b8a8f14322ba4aab831d0fc6270c5c88ba51fba0d8411580f701f22aa48ce859b0eb615c496640838022020ca27959312d6120ca2786350c1e00444b48a5d892e1f7a4b5c6690f0e18ec31c86350aaa3ecc8cf4969a89e19a43c389590c7218d40088b2d15fa0f243fe87df13b6270c38f8b912abe1c5c4b4941b05da301c25640838cd2004431a89590c1e020c4268da105e6487c8b3871f0906082c3ed8b3916562c245b185670b360f2479b91ac8417271424b8c71165a49a457e408384162d743348e7d00222cac31a8b390ace256458486690f0e183c57a8083134e2444499860312d62b7caa8848309a525ae4ac8b090f0e0b3c13844d38cd24bd411e90190dc22d3c7258b1a84e329bc5188309247e34e41e2966b22aa3a82041cba517222ce457a859b07ce120c041916684171f7c1388669002218d43c389590c1e270c5c88ba504162c1cb04848322ce447410c95592d91082e33486350f0e2564167896b15fe180c1058e7d15d5082e31a8a5b143a273c43689c31722272c6318e4f0cd218e41f38fdd0432459c362820b09062ccc7258b110dc2134c56a9253061240cc38f87a11a720f148aa496b93862e9433487870c7618e4307914d0906) (ReplayFast.packedGroup 6 0x2d44a8d831d0cae0d840738c270b6612bc26b84d105024fcc0fc802c8efb0044ac7420b9206082a167c66911ca1ebc90f42c3801e1e1c0b48eae84170f2484f41c38cc2475a0b4c00f12b21e1c0b48f051f2a18d424b896d2a6e53f20b4c00f12b20b0c00087870022070c11a816916422cdc57f967715d62ccc59a87db138a33044e589cf10da0f9c18e89c317220d7c1678635041643f456a8c630cae4c24174849712da53f431c8b110ab2392c22e84c70b021a9c02281f9099918e65f88e6303de42c427344978f0e20f417784968c6b374c04442cf87ce195c5498a1d011a0244338829928de4dcc38f81731cee361c22f9297118a21fa105c091041612d20e1c00f0f0e49fc1778dd30c6a24fa000c0110b2218e40008959013d000631c80110002003c2ec89590fee070c3be9677292618042b38591059e2aac51a8a7316162bdc18e83e70fbe27144e189cf12062e445d2886d1b2e0d8437c806d045603dc5548a5d0c32223e44388810bfe22f443d90ed07351fde2c88b2d15fa1fdc3be96772aae0f2497685968fef2a3c50c8b290f0e59dc9be8ae88387000400781c2856b1f6c4e28c4718fa060c43d82b50562361a37cc61d233118e60008591001e446c93f82f3011a024433488e5180e467a000c00f058600020b1c8c304010006000800f12b208d40b18169811a02443c386630e7a3d5caaf941b274e17920b1c169000216440088959013e159c167800f0bb21f6c4e289c3188e2e445d28c7d23461e1cb3b863915462d545838af3063a365c00381630b3518e600885910002256404f800f0f0e59dc3ed89cf10da272c7278639013a026c8d58a83150e1e841f3933e8c73176416780110b2200040b48959001e08d404f87872cee206c40384470ace1f6c4e18ba52346271462389cf10da273437c861d0c3201fc431888b12861e9c2ff883d07ca0c32003c61907ce4b3400386388f4f311c63e85670b222c0c572891f0cae17fc3d39243063e2ab45548457111d1be62ec881b059e00442c8800102d2027c00787872cee159c3ed89c3174a468c4e28c4718fa27344bc8b911396393c6608235100e167c2cd860314ca120c2488493259a2bbcac286570bfe1be45be92d310fa1c9433d89d10f42113c566854d21ed1be60e280ef01ea194c55a854d1d6207e45098acd0712013c662811c888f159c3ed89c3174a468c4e7886d1722272c72789c5188e2a7c5828af10bfe0f9c18e8d631b2e0d84561821901f203dc31c859b061a154424485331d3a1e7c58b8adb05f6013c1c48284861b31f437c8b7c85871df45e1416992b2000400782352da605a2138c7e31396270c5dd8b911b9a4b320b4c011165600044ac8afd001e08d40b48619151e0b3c52b861d111621d45938a190b22023459287db1396270c3c38c63172259dc57496c72aae56346b192cd2b7201246b38b0f009e20f41c48d2883df398ca2a416992b200040088b2716561644167800f03de05a43c3967683df003c71441638922124c1868bbf0b3d00063c5800f24fe0bccb3184d303de0bbc736827100022c245ae86350c3218741678a6f154e222c43a8b7d012216443c582f308262bd417783e5011a058c0448a85096e0b0c56f830914de28c42ff86f9122a0cac68188f903ee358c0fc96448003186430e80910b221e2c179844708260f9416785d90002029c31c8af315ca292c5068a8316fa1f6c4e7886d0bfe1be603686888c73186430e85670fbe27144e189cf188e240c5d2886d18fa468c036967911022df444388bd02a618e418e8ff507370f1421482a307351a26b3c92d310fa0f1421446398fbe273c43689cb1c9e2c1c58185ff216e21f4ac887251b0d000604885910f160bcc20983e50d420b3c046816301121b340ea8a85090612dc161922d0fb600dc00089cf10da18e45728a83218256a231dc183078a21f231cc7db139e21b44e18b91139631e401b80f100da59e403f8b7d1116233c43a804b0c723f74118942720dd18e6b3c8acf0bfe509c43e44d38cd6082c366427183de003c93f82f30c72424c93f841315ea598c584878b1cda2d742b382cf0b3625844b28e4f18c621b4301866909a609c456f46398fbe270c5d29093229918d63348497ac564dca105c4490bc507be2c8800f24fe104c17782f307ca39b43c596630d42201c00882cf0122206c2ec8b2b151e295c57e8b2915d2082c00d8447164a1f7c84881ef138a270c30e861919822e44445807f1fba23344d1930f04621dac50744478cc24f1a0f7ca57151e28643ee9091212607ba105c78b24fe0bcc0b186cd0022178c2248645137d003e00886390c76003c45080bf00260054021820b22ce048a165c6d10cc25342105c63b0c72003c00a88a100260044ac1800f1d72082c31c863b0d2218e431d82cb1d0602fc732832710660dea1fccc4d2cdd0b2e31c863b002a228400992f10596513c00f42cb914218ec31c8013002a0044b6b87db129e243c31a94130c1e270c5d29087229a124c2488b910066180c96692cf0596541c331873d17e620649dd882f2cb50b2e07b8493092203e45c087db13962eec32b85ff0596088e3ae8e2a8417003c31c863b002a228400996b8810702fc8b3400f801e082c00881230106368441f96df0cd21e1c4ac863b0c7218d4123911d0d8a1b4436e87e7095a)) (q (ReplayFast.packedGroup 6 0x31a41af40078cc2518a000c011000e5884000800f02463c4c9118f6b02a5111e00b96e488831b7c6c5430d961654c47ac42b5889212b213fc6610d9e1b0a003cb8b001e0004003809f2402003c0038f050002027cafd8509279a3e5438684b30fa5089e1c4827e813f004ca82400797161c3c0078011000e027c7898dd307ca1dfc41b8669161200040a98af5063a0ad45b1884d09ca089c47b89f4856b19a40a98af51e26438c0d981ad0efe2c2459c94ab0a020034b358b8d0322030c06e8df2800f003c7b5800684e32a5465b4007801e00041388011000e1df420a950a84e30044003870f0bb209c415a42d38eba1d5215ad5c5056a524a168c31d1c3d0ad615a958f0ace1f7c4e289c3139e311c4818b91174a21b463e826309a6125c37c831d07ce365cb3c806d06c208b444742b5965a165c57e95572c7109c600880070e1e00040078f130efe19a441b83e51ba6213411386c50432563c3ef89c317223f7413142278cd21dfc36c86db0f5e12b438b9167022307b4124400797161c3c73d8011000e003c7148b37000204440a98b350fb6272c5dd9413082a20f43ab870f046a2ccc32b8e2b0d52086424181ef288e0dec1b981092af2174c7318bf109ce512c1be8ad483df19bc73e41118e1e39ec0038b33001e1c3c000941315d600447148b370fb6272c72789c31722273c4368111166a08d45dd8c6315fe0c740c98b2114b62a4c50e83e71b2e46346e984b503de2c4431c913683df392c22e848b0d4e4e7caa9925e822338a459b8aff063a296c50e8f130efe19a41f28dd31b2e086436686c5095a1b8456a923f061208841e288c50c1a1e82003c00f0e1e000400381ef0022054c08841ef8e1e001c11381ef106239920f7c00f1c52000400381530fb609c44e58c630e1e089c11a82d11ba612d415a83550002003c0088e83002602fc00a950706f637bc00f8dd50bc607bc51b42d1801e00040a986911ba60ad615a86712c150ad616885e702b253745c6871a84e300440078001000e054c3ed89cd1976272c5dd870f044e1d5c11a96d7164e2c9420a8e2b1dda540410c86a90906374ca23837b01ce04242e98abb1b6237d2113c00f0002054c11a8e29002220f46e986352952105425a86910fb6272c63185e3091e004cb6b8def132e07bc6ea96da82a73c4c3bf8669082a1162003c00f0e1e0044220877f046a001c331873d2156499c9a84007801e38a4220877f000200443878271059e1f6c4e18ba513962eec11a8757103617640038af115e62b949788aef092e57d4715865715ce1aa4241815307d20b4c4e7886d1396393c3ce4153801e374c3ed89c5188e2bbc2ff819315e62a0c63e82cf139e21b45be888b110e233415a815300222b34117863903aa12cc04341538612283c2188725039221f2003c8070fb627146238c7d061a0c742b389c3174a1be44e7886d1722272c72783e71b2e59e4036800716aa2d2c2ff844700fa089c27b8152888f111c5aa44f798fa1fdc27b872520890c362b387db13862e9437c8b9113962eec4e689c5150e2c1458184971b9a38ac1868b81064238ca138c0110fb6272c5dd877f0eae28645478a5715fa2ba45938b251dda1aa42498270891f198cb71444188820004387963a8883003c41e40078fb6270c5d28497138a311c63e8b91139a0c347ee8271045a1a9c003914c861b0f9c1f78b7d111601fc4a087a682a7311c63e8a9f160a2d5457895cb1696311c03689030ace17fc18681530cb2115c220879d091e4b4a0a9c31d06c203dc42d84af117a054c1cd470f800228545c588eb0822004438780012a1523ae387800f0efb20f470a883a8e1f000400788eb17161df4a09841123b220f4a0989a102ca38645e480870e1e341a475c355081a0cbc8ec94791d4e1404aff477d801e1df43318bc88efb1df43c2875711d6003c4038001123e0e4c40d85d90fb60b3c4e289cb13862eec5d28959082225ac3484959801e201c000891f0726206c2ec896912b225ae6e68c4718fa159c9788013002e0054a8384970df2253c32b8e2b045a2e045be8805248525a634889599342059470c808727ca5354a5c477d801e1df441e8b8b001e4db4000893fa5ae2062475c001001e004449f878511d645b4b6b493f801e0004008877d17165b5a48fcf130efe19a4208883708b2141caef8c1d1f1112be43f887b10ae12bc07b91d291cb19b452648c582ea3f2a450c21307120d2a24bc493092d1fde8d58c7d0f361e6428992d28efb104441e4755845a38aa31ac415295250fca6444d7864e042489d44d3807600dc9148a5a895f221c42780f71475125e30c914c861b0c741f385671e96432418642cf807600dc9168a5a85875514577416988ba3152016d2a11575000600780110002048cb10927f0f160bbc5e88ea5106e00b433488e5243e1c7436887e50a3e1d542d985e500de3b9a016c00f00220004091878b24fe0bcc269809111ca48d48b34001805a0044ac9800f005a000459c87871e0a374c1778f951372125c4b695370e3100b61618787002200040b495c51e0a5b443ef89c518e2003c4ac816900221e1c16180012b8a3c1441b82cf292608d4174808d01221df401692690e3e5394a7e87bf0c6a43ec9a384ce805b270c5c889c519821e1c7828837059e08d46e982e905e60f94b3b809115ee) (ReplayFast.packedGroup 6 0x33c325861f086a245499e919105fa598221ac047039622bc47c8937025e4c6c262907b20be03a421a8ff6819f072c3fc8827296a27b457f88af065256ac09840b387e61fe4653861b13da27c44f988af11f2257c4bc886d004a40343438ab314862ae498d933d22f221fc43d889d10ae3594067832101ee434405946879e4e37aa19fcac915c22bdc5b3948d16762c741f981cb008e03c44328f00867330d42de85c70dae073419c801d0cd6494410b84a700e60b242b0876d1a810ce6334902f181e079416082c91daa4942163cc350b8e16f40e686d706721fa43438349067e0b1c52688e5181e007481746878cd21b5c61a83390fd20734528868706821f5a343c34f28c20cac2c69251088654aa19ccc350b8e073436b87ef068e0ce46918687258a1a2c00e8def88864942343c68700e657a4b5b4d238b1a30d2343c6870a425adc9979601062530d626f80011086348c53244df8dae137c4348bdb8dae1554334946289bf137cb10885d14c9137e64d84de8c7317b457644df839a18e461a969909be2f6c26f8d892b8a4fbc0d4861b19ca27b44af8d9904c518e66c491b7193649bc4b685d9293e40846f987d10f925a345909543164a0f242b9861b13da27ac4f98f6f0c7223e4481886d0e5a181c98d8195073d30d636b8def071a3544a4a95c50352362430d8ce513da257c61a4def839a1b5c2e8929f090a137c3008dee9c1f186c6728bfd229937ce854800112d937be58e8ac915c22bdc5968b3b0e92011c69f9153098537569908af69b5f0efc1dc81b3251525b66f9896d1641362680994bb2a9935367ee911706c91e967bd8b308e932c7422e8b50888f0fcc576402da92a111c06180e50e9200b430785e71fc100b679289ed115e1804574802d16411d265648af707e6523459d951510ca22aa223c3511b520f0c26f936913e621b43008d88839b07341069076839b198436b8d4d003637bc3d28d0f07020c9cb70876d2056070c97184a90886129c12385d100aa1a5c22381cd0e911e966a68dd50cc21b5c13f87a51b5d37ce4b68e0e9bdf35342378f149bab110c78a4db1a9763f726d7c661243609fa6c4cac91afe2c2a6aac27f0eee0b2a6a6c6d70cc254ac3308e46839b04240e680dd02711e9662b87a523d5350636287bf2c020922694c6f11885349e39881a892534b9c5b391c7104501864918929110e0184299953e9a2f4c54238904c9a0f06e42d74bf18b6a2fc42d74cf9840e42aa60ed2fd08ea3072634cc690b7a310a678cb07160633dc5824cd78b7a2fc60dc8bf098b316f462c4c1d983a309a634d45b18d1331686191dc996f112c3eb4c69a5fa1b7c37a8c27183a16f4634883f0dd61bd43f386df184e044c08a8cb70b5e0c9c75f80e3198a0034a878074998b0c9c292846b05223424a6086470f4602447674cb7a36a110c68b80430a4a02443d18d090839309e2de8c2698d316f4b73905d0fe2491c36f838518b3161c60e8c27a38a2f7a60ec5bd17e2301e04781b91a2e47725f8d3490b112f263918dae9787048c7f74bab909241724e3cdbd12be23e44e34b9792662e940184b8b90d62be2556c57b0b9647d4340425597c61e6c98782ab04aa3d92532d0f3208529762f68b2c89b3136402a427b8dbe1fba0a0c14104d717c45af4143864e0e1c07085cb1b1e1fcc135827b06e629740a14141864e0e1c308867314ca29544c2883f16c21ffc55689ed12be050451d8b7ba41a038400684710b1d2ab64138fa510460f9458387571f9a4f741ec8e2c94cb29545324a858cd21b7cb704a65ade22c641c3856f130a49ec41f8b5529062d8453286570ffe25846438bbb07ca3b843564a65864e0e1cb788b1900622d5492c80e727d105061c0832700aa49640738c7b02822976982960694ab172c51dc5ed165128de22e8cc1188e423c50ad5dd0b0527d64f38e3e937306e432149b7965e42a42c144eb893a11a427546498faa1132321c643000219224d1c00103b126863ed8b6292db15a42b38b3092d743cc820420384062cf24b4c205046e0a0a4acc2fd07d2464249cc6610da61a5a48fc1f9206a195433f45db8bb60e7a475cb490be22d9a447cd1f01c6372c9f8482f8d1a16323e2c7cd0145136e29e869701220bac26d87ba8a7b1a5c29e87c509b7136c49c47f78ad22d223d3c107286d1d561c7927a8e1f17b4597468982463fc230cc7d106420c7c2d086f9155112ee57c8acb039603c45578a771472326c5b0870f0eaa2c346b1831910d623dc47e88f90186186430e8cc11976248448a812f0b423e149e5842b11162df457183c302fe21d41c58689009a0d4c28c84bb03f2084c3418b528eab326c5b08acb03960f64b10965d10321d543ce838b0fd22b8c2c493cb01862454457812a8f3b0ca41a6931701c60b2403a475587b21d0c40c470f87ca404c64583d902be4ea2386c0c30d7204ac8df92588d732d24b1080db1c9257dc33589b68c732004aa58a9c8a8f198c39e93510c72151c35c878d12ae4b0a31cc6630e2a18d622494628c1b16f497e91892ae9174e2b792768b2f20bc41881bc89ef5854a0d44e78002076434792fd0245065e0cc819706c11396597949d16a512ce33191ea895b1cec53a87bc892f085434c448f802e495a1fcce83017e0fe222cc31d1aa9054e36a91ea8023103441d400f9296))) (q (q (ReplayFast.packedGroup 6 0x426c16d4e1f802a005c0098845257a387ca0940a381461f3490144df8026005400b8845257a504c26f92dd1c3f005c00a80131c3e326c4dd4e29a552257c4f68d2c9c3f2f14a168bbd019e4bc226fc673108a172c26f8013002a005c42285cb1f5e2ef401e927c978b005c00a801310864a8c42ec0012695211600b8015002626fc70f86d702462a642fb8845002e00540098e29132e387c36b86910cae1bc4b378bbd25e226ec5e29413091a1ec442e896e908b005400b8013137e387c36b8123153215a471489970d22195c5de92f10de259bca1687ff0bee26ec42292f92bda25ba70fce2d1c3e2a62716c015002e004c02185550245387e00b80150026387a714c015002e004c0218d5502462a644df85f7218a26ea671c6e319c5387e2f689be9c2b23e448a842e9bdf1ffc31287591ca2208a6f4c6e501413796037829526e535de00b80150026209c672860f0fa71f4ca0944358c860004a1692f10026005400b894f121e00cc021860f137635dca868faf137e58842e085c52b2a5b6c96e89f113e6072c4bc886d086a326c2474d77802e00540098001285a4bc41f9860f21c61f7c4e18c392b2a20ac89f8015002e004c4dd8c5da226123a432c013002e00540218e830b69137e3788c5c886b436c1f9842b085e0ab47c285592c7e194a19ec33d14ca048c983833d14ca048c5648b2d01762d9c57084df16be21248078c0b163a2d443a48c40867b02ec57b8d7710ca10d48cd833d0b1110d63508ae10b222b245b383f314e628d45af88492796403c6058915163a39c42ac861f086935de1c58d279a5252da5f0cf1521a6309a432c0bb0b7a2f84693866310c9349e5ac8b511bca0ca47c68d7697c32d9c0d48d2706523e345f04de595c22bdc1128e9b1cba183c47d91dd177651a26bbc5bd0e622f865f089ba867b036c19e866b0cda26ea19ec33d0fad30ee2e58c3a817702ec59d4d5183722f8408c4d4181ee2efc35786ad0eba41d2691c3272729344e9748b0b063a2bda258c7c309625072683c5ad0372534265ac32706562604a1c8d06988315649bc907b127a24dc43689ab279620848354bdb8dbe0c9c66d94332dc12ac63ea93151b522ac438483be972f310485e810b283d2e2657f8ab71a9a4bdc47c89ed19c92ab657c8b3d159621ac5864a51952e000455748ad8ff622b24dcc61b0c2222b657c800115d921967239157219e3eba35ccb971e3116a63fc87592676186c2b0c7cd1c7902ce57c8b0d063a02ca258c56100e60c4a242c5d315810cfe5b38615168d082e2aa876d028e1c5205dcac9155a2bda059cd8915f22d9c59e8acb196a2c32020c1cd01660e0419380bb0416294402091950fad091e6bb8abe808302cc1c081cd0176082c52886d71a1e16f49a683270232394c1bb8777048a01042538f82841702cc36b83270cd25b8205dc0b30702354478683270dae343c0e68a65067e091cb7093e9041602eca02424794ca588419383811a1e574c099837718f6121412381b3083912165329621064e0e041bb8c7b048e3b3c2f2433f81660e046a88a652c423c3419386d71a1e0734258820b090a0cfc2d48637214a0dda242c0b307020c9c6a88a652c425ad219fc32707023e647678dd918f60914b48801b1f15082e9f485e50bd216a42a089b881671b5c059855509522f6a059c0b30716354436b8c432266082c2e58a652c42563c132833f16ce49bc242953a867f02cc899838b1aa21b5c621820b0b962994b10958f1b1257143008b2f0792186c4328d30841702cc899838b1aa207341058aeb15f22bdc30d95390be24dc4576833f115a2b9219fc3290fae514499391892661082e36b80b322660e2c6a8833f04161ae44d7d62114c91ae61c593712476014c7db89c10d722b242f88abf2c1e2ed44d749c1967617c4598960f176a270235ccaad0be21ae4067c61b019d1ae635c8b491e9e1632067c0cf1bc92ab65b3948d25ee2e22105c33f016644cc6c4838b1aa244cc1058b67167a2b2c7818b0c841706a45568abd15922adc65385f1063a27ac1058abe955b06a45568aff186b186c5c4c0cf194d2ab60d4831d0e1a2cecb4085f11226082c598470d994e37046b1433f9f5a1b5c05991330716354419f8b67167a2b2c3008b2f26e2014c7db870d1b125a74586433fa2661904307838b1aa20cfc64481a92c421eac386433fa2663e64320860f0dae0e2c6a8833f1592180455d937100a63edc3868ab7115b3dbc432c71f1ad62f6a386c64106521f5c3358d131f250cfe4f9886d13da257c47c83f30c1e072c343842b2d020f0c19494911eaa1f5c32194f7171102ce0e686d7186a326c05980011e1a210c751877527aa0e3482e833900021f6430386050be23acc52f8a2115da2cfc54b8abf15ae2cc402381cb01e204bc45688b1115622bc6608c7118c62e445d2891521d601a443d8bd123b6183c793433995922b8457b8b47163a2cec0e585d3008e03c48e042c7916a04ba067c9ed11f2257c34340b3986a02cc36b8587250e2f6c3358dee816730d464d85cb0b7a171c1638339067e171c2e5857b01662be4571868115962c7c55681cb008e04bc4558b911ac62c343869332816737a42de85cb0d4202cc5758ab528a2186ca5a8e4915c902ce30286070b8e16f42e5857b07e602cc5498a5b143a2b5486b8b11008e) (ReplayFast.packedGroup 6 0x121ca09809f0c1e20ac3ac8c5c890f005400b80130b22007c87183f9285a00f43f18033100225bc98687ff12ce1fe44dd89c3187226f474180bf0c86186c4158759091e0dec39b936d103100f600f90e307f250b43f189c3187235da019c01f21c600f4b3783f9285a1f8c4e7886d13862e4461c89cb1776005400b80130086253c48780331d0608941f9931b06ca496c3e587cf0642322429888250d5a183c2cc81a50eca504c5be88810b6e214c454848701fa5b6c2dd89bf23220c0c8374561844a0192298cd050ec614c435744b38fa21f346e2882121f90fe61fc92d7003e438c3ee89cf10da270c5c886a10ac20c9c00a803d1d0644641bf92dd017e0dec1f284b3091e4aac6c04561807a59bc0098017002a4bc4ac68d0912dd12ce01e966f003e438c7418015017e0c9c1bd911907ca0dfc65c92dc87f321746fc43ad93862e4411289cb17761aac3e7836306be068c32e86af23162e9463c8e3701e203dc554884f234245a20ecc6d50ac100f60ec942d00022a6401e85f11bf10c561628314807b007c87180150026005c3ed89cf10da1fac4df83ad007a3a0c49f83c307f24b741c480e12c0e04e21fccd7d07f237e40ec885d28590fe60ec942d0966504c00f90e3002a005c00980431d060fe43ef89cd12f21fac4df8c3717de027c96e96db0c1e072c68a93b5091d1fae0ec8b6e87f3094c1fc44b384a6005c00a8013096626ec3f583f987f23b5a3f5c017002a004c77f8d0889673a0c05f84b3189a3b5a259c1d9285a3a9c1f783f1003e438c0ec942d0fbe270c5d280011532005400b80130086253c4878033017e459c3488bf5110e12cc1e783d10bf621ea259c013002a005c00f90e303b250b40008a990ff6253c48789db0bfa17ec38f887b26ae1cb424795070dce12ca21dc56f0c4a3fb421d859a8fa70f941f687eb12dd1eb600b80150026010c3348e16886b084c85541d9803e438c3ef89c3172225ec3e58865103e07641af83550026005400b87ff12ce1f243dc87ad100e2e9402180bf227e123c26f86910d4e10d42cd87d283b325ec0098015002e1ffc4b38865103e270c61c801f10361ee4aca87ad139e21b44e689790eae010c05f89bd261a3d8434881d90eb2123c39b94c107064b740e5842f255e194a4bdc9c31872206c3dc897a8f5b005c00a80131bf21eb43fc89c31872206c4bdc017002a004c74180bf2b2a3224413930d1a8e26f2432c7b90fea27b465882da8feb206c7418017002a02fc009959510560f941f989bd0fd74c341bd47b9802e005400987ad8c1e186c3e946c7874a29f4153828c8ac3198436444df8db61b1a16dc01f0fbe438a165c9ed0f9e39ca00fc017002a004c00f800126963e8c4dd401f89be5b6c00a8013002e0b6c00f942d0ac21a443ac8013002a005c26f96db0ac20b2c34845618dba5a12165c2cb282650b430d84df2db6190c3d6882313da3a5c3dc8dbd0ac11ee6165941305b6005400b8013008600f43e685670ade26fc4b385c71da21ba4aea89968f5b005c00a80130ff21ffc40089bb12ce25bc6d693e48ac30b2ca098dcd0c36137c00a8013002e253c4878e83017e208c86389ed12be167c3d686ab177e15823d6d6db0596504c16d8015002e004c021803d1d0602fc32b95070dd23b442e692dd1b3215865f689bc89bf0b2ca0980150026005c16d801f09be1a443d6942d0c361d644468d210f8e15823d6c0150026005c16d801f09be1a442ac82cb0c86504c0008a99006225847278a71137620fc75288130eae58f226fc0150026005c26f897b0dbe5a1226fd6a5285a005400b801309be26fc165941305b6007c89f87ad1af219a46f089ba8f5b0054009801705b6411c00f44df802a004c00b82db003e0b2ca09857b0bda259c0009621285a25bc30d913f1002411c41142cb802a004c00b82db003e010c05f92bd137e21942e085c52db64b742ac8bbd25e21ee43d684df05961b7c4cb966f08ba500c83d83291266459c04f896f187250b43078a808f5b005400b8013257a1eb44df47b990ca00540098017257a26fc3f587ad8f5a004c00a969689bf005400b8013257a1eb44df42db802e005400982db257a2fa216dc015002e004c021803d05b65b6c3778bbd0c861ee42e393d509da107c23884df12ce17942c49637298d137e00b801500261ee416d96db0dde00f402185c709da11d49ea942d2826137c5de92f11a5a27b44af85d324fa4b723dccbbd25e2504c00a801700260b6cb6d89bf0f7217345e292dc8f73005400b8013137e010c01e82db2db61bbc6fa8d550f5b048c3d644df85b65b6c3778015002e004c021803d017e137c5f494131c3e4b742e687f51a861ee42774be985b65b6c3778015002e004c0218e8317d2170409185b71d46191a70fc015002e004c26f89bf177a4bc45e2c84516df50b400087ac908b03c497b937b2169137e00a80170026010c01e82db2db61bbc5de92f10b8e4f5495e84ef285a504c2a683f30c365bc49bb92dc85b7005c00a8013108a137ca838e1f25ba0b6c6e3897a85b7211470f92dd0b96004c00a8017257a504c02184df2a0e3554348848d0dc62ef49788bc5285a0b6c3d8896f16de11dc88442db844a123400b80150026253c48780330caa1f343e7865f0cba496c47d88fd0e6a31e45dd89210d321abc2d0928503f2)) (q (ReplayFast.packedGroup 6 0xcac19680869c8703741bf834c81af035c0434e378a92190a719c61b01ce0d0a716c329065a4b44222808699c7198c6714e1f8cc64ef481a49f593ea41aa19bc6df2079084619b8086840f0074336902e81b31a5c34c847708de08441038075010e03642c44e178fe61fc437788489bf304bc09880a901991dc63b88773002533fe19383872096242467f90ca9beb1d6cb3287989a03195c32d823090bb023c42e445590a6115443e4c9d86520efa3f4c31d23fa3f72243c3290fd22ea424347e98652024414d8caf0772102417b87970fd20d441a687310fae327410b82c90cde16f40398fdb2c42142a28fc7170e3a147c2854c9d81220ca439887d70b6a085c164866f1a0201cc2858fda8fd30ca4657829b077210243cb840f016e03942de8f8d17be1cc4a9744878652121c1a5834d2c860ee41df81b3193a004a243c329070237d4b21829d06a21f5c3378087196602dc1dd87e9002606ec24381548fd3023c3f4841e9beb0ee41df8d7703661e5c00987e98c7a320c3f485b2993b02dc0c380e502d616f43199695269d306e60d8c9c9bcb0d1c2c44de1881249e26dbc08f0122107201ec3091d3e1c7c01e4aad955a4dc45974aad87163bf459e83f90af6159c5568fdf04b629046d684ba955b0e2c77e8b3d0ace15ec5e18a411dfa0fe45568dad80825a6437a832719b6506411f9261036e083c20e907105ee535c94d4d9796e24fa212ac72504a935e658c8b1d162a0d5c58b4d77877e0ee40d9841e9aab1d649604d4399be350c6a3c411081e004a6a1ccdf10764f14670c63f002532de06c8086976b18848b249299ba62ed4043452592522d62099cb5b15f22b8cac68b0c816b3ad419394df0a4a446409980b519664984b01869b88de1a6a292c66110ce1a642929310985f0a74a1043ff8eca0ffc412465d8cba414217cc475185d06ae0d581908487004c12182990f060be265ac5b51a0e16ba658d211191f1a6434b821508ee01d2187c6611b56391c1874c658026092467042c98592085a62ed60d29a1022e36a808a861f32d41874c378cd21dfc40a9166941719a404887811415040e334851f028e040a014c029144921963c083a18f06004a188d4390d9a055410d430f86565382105cfe5104505560dd8eb6827b19a400996cf244d022e3309394811315bc4324087810e022c044801282071c14361404380861c7c39b8b6702062c34b1994f48207010c7a8873716ce17c45a4815f0bd219a43b6873716ce1c2ca398fc28087010c60486db0eda19a43dd87bd05f605545b3813d0206146c38a413d95f22c346c4831d027a3f42081c76d0db6010c3de831100ea05545b38b65061e0bec3dd86690e2e1c5429b904f0026055c3ef89cf10da30dc10583bb0786063c21881cb0c022b2c59785c90206163c1d09160841719a43b687150e2e0cdc1d0820a986f0f940db81ad085e072c565838901ba3c8a0aac76d0db6010c3de83110cd21c5c5de92f9133d010e36d876d0cd2211c39b87170e2a2ef436182390892010c0aa8073179e267a0aac6db108e1cdc334876d0e2e1c545de86c304722a34a3b801302aa08646048af916ca01d46f28b0d063a317c6cb41558892010c038806f02aa051c4cf94d50bca0cdc7aa415982b217a260cc5f7165d082e334820a981308fc36d8bbc8ef31de43bb801297d3128caa894528ecf2df4431887d134a1cacb288767178b144c74f4bbd8cd230625b7c80110062cf4558c001166129c65828af11ac62b0a511c6db049126fe3348fb8937b4b2441e49bb989e2a024cbd2fd1d7e1f5c8c4897b8652551a4b7caff063a2baa4b3c37f2095253e10c8dc2927f3194818490fa51e2ff495448658c4a30249474815933e1c723e9c389009e1bb41098add1d6a0614433832d08d254aa0d7c04f20a604346db81af1c85158e07683f106c100cea32863f0c7a00ca298c82305c2209a25ac6ed19e50c5e63c8c631b4a3d6c26142cd882a004a104d4e71072152441d41f581c64ea2031c1f50d42162407187d300e6036c9068563041214c4031950f00a232dc7c340638d42162406d80e30fa601cc2b182090a6232dc0314209a41a0074a488209096a01441a584ef0fce205a0fac58901c61f4c06d80911f1a14c4a488209062e1d140fa82cc8fa701d43e9881880c7119c03184ed0fce205242ec091083d0fe685d83f8890f16cc2e0892c87f30fe442e80d7090d21761fc801906520f647cb87f580e6288a3f5cc8f12e11ee61c0834c8f5b17b459043f9891e0ca41ec8d090f5a0fe41a680e5077e1c243eb43f9974642ec3d696211a1220fc19483d907160e041fc95bd00e201bc55887d687f30ca41ec82c92c86085c98e83bf1b5e0fe400e81eb036601c420f871d0122142a3d6cd090f5a1ee23e9c5250b0d1ee605f8d088f5b2e8c1ec87e905b51a465618b551b062c5a298c08b0112021c00f43f986520f641fc448f86520f641c6834d01ba121e5c68d0887f34f0498e42db8e861e7205fc58901c62e3204fc5bd09461b7474680839fa63b4201ecfc5212a41ea00ac6151f49004e04f942d002a005c0098043007a020c348409f85b6270c61c809f0eae1ee43fa409f807a1eb4348403d802e00540098e83017e0fe4a168033137a1f4c00b8013002a007c87183f9285a1f8c4e18c39007a1fe440089bb12de) (q (ReplayFast.packedGroup 6 0x17c45764f8990463e94a774f8795ae4f8c5a04ef1ac3a2d9a019c8491801007e0198ef1003d3dfe0e58ac89e9731145894f3d8be22c4a77fd6cb2b0a167c62280f115710cb668f832b065a021c9088eff01c6372a77fc73d005a29920fbc20d03ed391e2e38a6499fb3cf45964bb59c8e3e3404349bb9392299240ac3091d051cfe5b38b0b15ee2cec67e8ac884b72d6472e8dc11dfd00b60009625102a00b47c4825a805b589440a8f890cc6391c3688f8700021cf439a82650e7e212432287ed0d961744a6180870656083443384cb20561d5c382802c902b198c73e88151f5e000439e87352c4a198c7c48e4722ae021c6e9860f293209944e18c392996525240acfaf0002589438f8f87102a2d9458494811edd205600087352c4a176440a8b61161a294451c9576902b58943a092110cc626ec3008afd1efe58b423a8f870d1e4f3440a96e49377000439e87352c4a09943ef89c5138631c461c89bb15e62a0c5258a0d012646a420091649377000439e87352c4a09943ef89c518e2270c5c88c392422198c18e83fd13762e1c8188ca106be183c7a580370432374c5da962d1f0e1a3c23a902e976b11e43008a19151e2ed27d7c0010e7a1cd4b12826516ce2d8c585952515ee30fc5ac89bb1f0e523261fcb67238e30fa7c3c6631f0e14246e984a92ad63eb6ae396cc9f5744c489180869f4f212484548158a0e1e0440a946c9f27141c5054f8fa5ea000a446c759291a22327c5cb67291a2d648e3888d96762c7481c888d1a413e267bf8f878cc6391c8ab808682bb0574043426584ca3e3c5854f7f8a1211bcb234f4f9c3250a45ec4ee58422347a6acc5671925084619a82108007000c0094c378afa19ea5b9c5910c222dcca4342bf8cd20afc61b447fa23e4ca20f8c7d506ee07c488c43ad9396270c1d68bbb17222e949c78d5901f21f343e7920f21923d2c445426b84d6272423f4d338c4a5bac9474d1796be1fec96c8b7380022d0a5b4c0e11b2916962d289ec94ab462452a4b19852229b49624a5594da4b1438a49518652345c9054747a8ce048a247c5cd1c2d11fe0919148828316442e6826b16aa5acc247847f169a2c1c41f865716c2521c4008fa513da27ac47c895116f6048c3a38141168525461358b55064e5bc4b3e447f8b9a2612135c9c908fe09aca438a5512a230e45b08b291f4a2dcc5834a5596d209ac77287e514aa2d3442489c92d32123c9a84a5596d23b943f2847f13925284594826b290e5a6458c8b61166e047c5358a2d08ba29542c18b430c065884583866910020fb47d28e0f13da120c4af86c30d9242d486e8781019634cc44c81931146493406280fa9dcb11fc4e494a116525a6458c838d22a249ec5a6805508ba160c23c80c3247201bc63bc3e11f0131961e18bd38b96162406f93a896e758848a34b69871a2da47328b5e96d3439c3008b2884d709ac0008b4316d2295480d4b6988fe09ac79389fb8cd21dfc6d08e2f0412043c2078c650c8615045ec46458da2235a135c001168620fc13545ad907e1fb2083c107280911fe2e28d2b08fe272459485ed168619143eb95eb1c8e49b4a1c89fa88ff3d3c35a8c7686230e1c2e2905316e612ac2d681bb06221f5423f45ad96d216b2188c5c516e612ac82981bb08fe2f4c1988333062116b6a1c85ad1dc93da60dd95728043048c0108f6901fe004a5d5cc6917553dae2de8d289ebf1de494d49b993722baa66ec5cb0ea900862e2810b00412e165c28cdc9ebb1f54768c32b1da13d6e8148ae29eb32bf455b8ae5108a2bfa7a7c66b0cda021a79dcfab0bc53cde2548f829e4f0e3c13d4f258822004a78dc6531c12366278cc2f3049d3b5e3688ed69e1b1d64a4b4f05907e3b2a67cc6eb19f13c0664d8a649dff588c5ac4eeda6c62b2a773c63d215d387e3c287870025355e41f8a648a8f387c6ab866319360fe4732883f0fca151c68f8e7d0b5e16d4770c32d25dd387e6ab873d193640dc68f883f25fa1b44331846f184e02f495e833103e6045c38d8717011a4eca6abd0ab1c3e3b5c2de8d1f03d2355c2c44ed787f24d4213bc6eb04ee387e332873d21561a5c23684451c3d33e6333945c979f030cb3d42778dd62f3c63493511dae31a464d81230dd63bf42e086630e7a42ac34b8277206a11cc0a38082979f198c3758bcf19f2021a5fdc23917f53b5e1fc86610dd631a476b902b170a4d4276bc6eb094631a49a84ed58bda2bf2768c327065a50e491e4ecf8cd20bbc88e82b52d9908263348da10efe38bc0dd864304122a442a28d849ccf12347338c448fd30f9c3f44ebb8c2a2c8a75ccb410ad22c9a75bcb130ad22c3a758cb3f0ad22c92757c0ef15493ab6575856f15d93a8659e856f16913a6e5688ad5188a2b6a5c5cb0d17162b2a65ac3ed160103060608086821f20e40dd8836807f043c01f47f78fee2cba29ec38b0699136e29e84db0d312e162e086dd09462e142a48cb49d2b2c1c5818afb18822b3a749c6251f493a161f483eb078a503a741c3ed002a39ee81d91909c5b0cac7164e739906381475d80129b7f36fc6e242c58cc20e2c1098153050e0b1410992488107020c2d740078952001a738c01d0cce5afa736d03528ee4582731c1bb0c8510d637584348d0b1bac6c542678d0a39f20ecc26703b1136e26d82c10625394e18987be9ca3) (ReplayFast.packedGroup 6 0x2eac55b8aff03964ad49ba4423820a28445438a4f0af617b42ff86030c02563c5808c9b00022c1c5868bc715f6156463f8b03090225fc4c38cc11d2e25e44d4842315fe353c64890db0ebe072caf08021156d353e3108e20992315649698f390f421d846484423974a156430d92b5229a108c32982bb0ec20714648c887179131fe3689350978f0414b4c8001161a04143348b850dba15ec7ac86691f5612746e985091f06449471b4b858dba2e125c4c333150927de72887d6862f011c3308c79062e40fc9a1462d8c5a3242082cc7f020a0c9c74749d58b7a2f1c2c3846f04af044c613410593aa041458289f7160e44e45678ae5044a2bec4e48ab7008e028c0e58da515fe236c12b8ebe93ef2e2442189f6971304145c48be188ea3c525c4c9d5159e2b946c48b0d160a08940828afb13922adc5c48047039616f45f080e71a9e0d924fbc1050dc62c144ea8acf15ca41746008aff15f627240518ab693ab0e2c7558ae5020a1bac58289f715f637f46378aff13aa326c4218b0b20be2c346c480cf190e2adc2b7907d1601275608286eb18de2bfc5838dfd020a27dc7558ae50b222754000883f1602371c77f49d5961a27548204dfd9bfa0412820c20b156d3aae08286eb1d1e1f5406d846f065a1a5a747cd1f0209379e691967b1d6a33c633280869877382401849919d1e4772082c10500022c04822810500022c047329040820b26446788b03020a2c3463f8de715f630ec5679075160a2b941128aff161a186c64d905f14222a1c47c8dbd2cbe3aac98d80f901ee2aa467746198c320d8a61dcae515fe326c5858c3b019e2ada6f3ccf115fe2c3430d899115ca041464d905f160a2c0c32b8a11150e1234745907512be36f42d191791bcd41d65868105193633c457f905f0c362644a8e4eaf92be36f42cd85a319de02c4757499199e22bfc0828c9b20be2c2c5828b0d18fe2c0c32b8a11150e293c4c885c715f6186c246933b1d161d947f9895f1b7a168c67780e704322fb27f9c9df2cd227b48cb8edb110d3b561c28d269d572c145728225161a362476a4cf198fe2c0c0828c9b20be2c345828cf115ca3dac56782250b7a36247558cef090647742da860f01ce3b56b518fa09d5726545dd88ff13de0d948338fa099e331fc2de8991820a5a5437893d8820b2c3463f8b05160e4cdc3ac8b0b020a2c044c88cf115fe31a4b4a4cf1960a1d644c88c7f1606558457d8c35a7b65a524c8cc7f160a2b944c8907d18d21a1e55b84ed95fe082e97b8c34820b2c343ff8615160a2c1c3ac882313da36f44af88f9266e2c2c63f8b0309da2adc1058c6915fe041434393db15c913b65818b07160a4cdc5858b0d0c2a1ffc3ac882313da36f44f78e4f0be633c42418ee312be31fc5088a87149e13b456789912d0e0c24b2f918b1bc61c943cf8aff22aa21fc92c8dcd1d5531fe0918ff28fe7172c3f949d5a0fa2c041c789d509da20fc8738ed493ab41f44ea44ed961a41f45808b05193641d44f6895f09da09dc57f80312de22bea276cb05161a41f45808c9b20ea27b46de8b070eb22c0c6788ced090608642768c691da913b61c78b05020a013c2e686f509da31fc048940aa0fb272409146a58f9e1a941b150759fca18547c449d593aa2c2a82fcb0b04ca000453c50538f8e595279dc6d12d763fea505c53514153a562ac8d710f4214b4505c2d7110d12065808b0b0af61e3c240847d8e3e35ac23e896289032c2c5808afb160611742bd878f0cf639dc84787cd160a07e474a801d1ad63e342848dd30e8a120450591370c8612a43244e959ca215ec23e8e6500022c3457d8b0308ba258c5c6881106a2030c06e8c55156e2c24a478e9492c753b44b185011e7541467288350a08f1c940ff908ea08b20fc820c5f1161540e674f91df27a140be2e08ca500a21b74251808284172c1c3ac8acf0612284452785d9041627b44f789f31b7a393c436965f2d0e1e7c2f993cb0e4a578a815d6512add3b6e1fb8edaa0531d84b25501d8706170c0d7501b919e08c280cc7250e461e4c69c81751739404e1848d3902ea23144438bc91d3d401e043858c9fef16f43214ff5907e20e27f7c6571ccd35062ac8b5e8453593c114425581f2350202fc05f04a9133632b84cc9b23201c6c8488d911a2d9a6d6d3db1b5925ae2bd896a9beb206cb0f49b58cae37d209ec01d02790d0e30d83428ee71dcc4da498b8cae262a7f6c0012c253f0e0678fc29b630d546d84fe99ca25a4215fc77f057d33e600e8cf899030c7489543ff90020ffa386c8010e190bae1758c8083ef0cac0fb4e43864e390a4dfc76d137d386e70d82109bc30cbc6f04967864e259a6dcc77f1b710ccea1e80da82df000480340db866205ba043c0db010d056e0ad808682c3058404341138226021a068c0d1010d035606a808681a7034c043416782ce021a05cc0b9010d02f605e8086816f02dc043416f8666021a053c0a7010d006e00d816e82d7006c0b54171803605c200cc01902dd3f6e00c816a822f006408b41198032046215ec2bd0e3116de24f85c30b6d3f4e8e3875720fd3f2e4f38d709f8f189c07c90869f8b2cb43fd8b228a4b2d1c3088b3a867f0cfc2924f3d8be254ca77fc56f0c223bfc4af89751f723cf458e4fb98c22156432985f11efd3ede5a18b4916822c4c2d48b309f5f))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2c58f8ae30cc61cf4685888f191e440436888fd1cfa04ca685cc7f0d11335eb108c7f02452f0e58f8ae3222e3d6a51bd343136f440446d438793920e1a23ecb8d27710e1e59782dd070e2be408f8b1f167a2b8c5578a391a162d8434494951dae2d4c27285ed169258840308d890bfe180c23e8cc1188e411c4db887f113a032c0548d6111f623e472789151eb64cfc835447d963e2b8c5578a3914ee23dc4898935135236c47258f5b20d608842449018870f27245978bc3163e27246858b610ab20b746f9838715c646145b38ed71fe211f45a98b2f1d3e28dc4d442dd85ba335c4e48b2e99af15ec8718ff085bb335c57182dd1a17326ca4a42dd95962cbc58f8047155e28e453b8b610ab252542a38b5309ca4de483d8935127a24dc66088b511ba21b44d590472c4e36949e5906b05ba5a2a66bcae3163e2b2c02385bd19ae342c2da91dd01ce183c0e59057115e25d48a38c9b11d64bf48a486e31a1d45268c486bb2ae9451e68a8b608987130c49e88b520ad335e2de8d0b23ba335c2da4d0b95c62b2c58f804709062c7c56592fd1d7e113c06184c3127a22d468550bb8b7a47742da81b9217544fe06a85889a7711bc77247c595f22cf43e28b3d15f203c424682251a7e481c4b287cf11fe34ea89dc1b31fb544c619486711bca021c1a8512b86522ed414e8ba1185d150e38b871b0a86142a3c6cfbf0f19426e84d879ea24b0ee42058409002544766b88b60a23703bc0758b7ea22f44044d84ff587864122752cea51ed23fd2066c0f110fe21ec44e888723b6070419080cd13f144267598d83157d440602381cb0ab232ec49d8131238641ea606c6c30d8a120c10c8c0c8fe70e1c3f950fba39e429411f838512a61f541b982c120e115162a28ea49f27021c1a64d3b967a34ec57c4e898faa19b4335808711c9337e10887d6986b16b441f8ea51fea043c66f85a71f2530362628c0d1b491a361948c6f0b7a1f5c6f285bd105e162c346835097fb3b6c5fe9354978f19ac3368086942b0c143948d6e93c733046238a150cfd27864f089e31c9e25e46b7830522851c1e35d91230e0e3e343378dd30a122a4489b897b1d7e190a383c0db0fae2f1c38395752a8e171c9ff4bc7978e3a2461a829e9d13448c803429f978e448c000918908f6548412b80731f363e6414f46bb865e3e3435d4c6ba38e2d623d5cdcb0f560f9463589288d7739e4891892902ce37842f492250026480474445b7865e0434825911903e20a74b0b85b728521aea812c6d1204943de2de8a64a1bb16f486e90f321c7192409150dd900e43cc09190d78082212422046498cd21f5c7288ed10a1212a4af58648a19f1db438b50cb81ae03025dbcbb7195e17942f4854100252ede0b28bb6a1931b844a94cf199e20d3a313c6230c4e222a1d0ce191f9a577c0b283a08c531ffc3af8629198d372eb1b87ab0a021ce42f48d6b02cd1ee619387b899e3372c728482f8cce33c23a8c3291a121d4c3a880e31b5220bc3eb50c78e4a19f2862cacd20d62b9a861c7df15e9430641b8839081e3382859c21922cd1ad635a90b2a1774d24b49847b0b1542de11d940705d209f4107820500ea11ac08950b3895227da78bc75d1e2d42c657b8b5915c2195caec50af85ee52c2854c86b159130462b78c10a14b1b7c675509f8cd239e284dc9e7258142563bd8f259e4a20ea849c60f23b942462b7862701de167a7a3c3f71e8d422e35682df0d5141d61fb932aa08b0dfc905401f908651ec773801e99c318f467050418ade2de281fc30b085d225e2a288969b0b361408983710cd61b327fbc6db047e4a6a7d5c7791f27086c94d4f838c6e18cc0094d979b822162085c3831b2d041e2da85af0216041c62e4d97821a365c9f484a901b53d6631793669e2b3c540d88fda9e2b569c0d8816a9dff34143b192909d5737b41b94e8f8daa268a315c62b07ee209a731c3871481388641f82099d9608226fec02d178e13dc34c4bd390921b2a5e5c5411cc52f1e3348faa932f113c263468784322ef2276c381064e0dcc5f681b7250112061c08327048a0dcc5f68423836e0462082cf95010d0186082806100822c1a030c42315fa04142408b0d09da018430285ef16162c043348dfd0e8a1a1c5729123289a3e4c6e985092aea44dc7fb468789022c3427680610bde2c042118afd0c0a2c2c5e58dfd10222f4c55b802d020a19a43c7868704162b3c57f8bc7132d37f62408b0d09da018430291ff16151a1e58681050dbe33745d5868689db04140b986070be62c2c5808669171a1f5c6b58e50890304142118afd00022c042f88b0b107e204c40b93e70411018640d878f08462bf4082806115f61b742408ab7178e2b3c9ed8bab09da2b925e3cab70f1e0414522825300a2027c57f820b07022b92240d699020901865e38dfd08462bf424084b710361e3c0828ab700a6018436f8bab15fe082c572838508c703fc4ae40618ab212dc5088a87149e2b3caf08e9f008e1d84710897d127a353c2628c9100c2118a710c309039621b46a292f3101a242a6fec42315fa15644d589b1126e25e45e38ab70396194c307861b15fe4bf48ee844f21852f1e21189c915f9120625b875f090257844d389b112f21d7c30f8c3926322b9408292b521b62bfc0e58311156d120630f855910361e3c08286df19ba) (ReplayFast.packedGroup 6 0x171c2e580530b7a0e2c0208441109203fc33483f912ba1f5c4c584ba879b1bac6f3429f9346172c56581cb16b6171c58f857b0d0216f41e68c9b053e0c665a48fdf006238248a3429f93460f3464d8e650fca171c1fc85cb00a615ec34096d31f2a0c641938f8d010e1ee42c68811053d0c665ad83f92da62d4c32b8b0d00c60e2c5658af9023a0c646b181f9018623dc2c68cc11e110f364d185cb1596072c5ad85c7163e15ec340806314722abc5b385f116920f345b088490a7a2be478189c7161a25d491d93e50c1e451a29ec3270d96448c7c687d7010e5bb42c643cd9346171c2e58b670be22d24031838b00a61bc45308327079a25a435d8f8d0fae021c29e858d297a4cba530c0630de2268c2e385cb00a60e2c844857b0d022b2c2f88b490b7a2be47818b0d27ca372c7cc8ca293473fc403181232c421b7c33492f50fae262e72889638a1244dc09e494d98721002498c48d1a19232659487211649225e32b8b32911f29bc5188b7e8fef198ca6d47e9ac1a3da23a3c669219d1a3e2f88a508a5b186c54944398002297a21bc437087113de193890914c2412a107c20f064e0d3c22dcf8d010d0f361c281cd1bce048a140c167077d069689b86430bc501a63ed8c290f4100f61e6803d163e01a45a981a508ea52520d2cb5316ce17c45a482810cc600b434b406996c20f3401e81a516ca116c3ef89cf10da273465d89c3174a272c72789c518e233045b394950c0a181c300844f163e2abc51c8c51159645cc2c681cb167a030c034813110fe21d4493804d08c23a7c325915888b72d9c5b287df138a31c49348b0d198239dc1948ba916b5069601e83cd16c22d9c3908b530cc62c7c0d2949485031b4c4d141a596ce1c845a9871f21ea33cc4d188ea807b0f345b28b6108b62d4c0d2871f0cc60a04331871f0fb6272c6318c791c9e15640fc821315c60c24835803d04ba1d5c565821911d652540708663096e1c54283858d28b6534c227868f167a12fc94d848d16b50a067fd88ea834b116c5a98b65079a2d843ed89cb1c9e12dc7ad89c518e22d9c2f88b491d1e49a45868329042606941c48d5f15ba3ad433280d2834b116c5a98b65079a2d843ed89cb1c9e12dc7ad821316ce17c45a48e8f1ade0bec4e6897913862e445578a3914ee014c5658281050e072c10c837d228e181c3028af90a5a4b4c0d281a706c9116e5b283cd16c21f6c4e689791396393c4e28c710ab212dc5b386730be21c849188b491ade44747ad91ed161a0c0418384f709ca116c3a387c7253a07e45578a390652363c56581cb228e181c3078f6503aa24a23a3cb65079a2d843ed89c518e22d9c25b86730ab2272c7278721223a47b46b78301060e13dc272845b089e27344bc8cbb155e28e453b880f0306109443d91471b6a163474a904d018606940958aca89ef1c843ed89cb18c6271466084bf0cf639dc34185330cb61dac10088c91349085632d8323117d063e9dd85010e8645720acc18f02b2142406041e989523d8205cc6631ff613dc10a87d703d202e42c442158b7a198c7fd903509ee14043a38215041a01d43e2c15d0bc91d1e3318ffb206a141c27b93cd0c8504ce532813302451a26b2f876507ea4cb230cd2e72c4209921c3cac515e6358c59b425b8dd20e1c5e9825b0b9b02cc68f425b8cc60cb437486990d2e085410685cd08e601d4234885d04b64c540ad88b884b70e1c091806321e6096a2e6c12322c2545a2afc1e7012245821c3c6e907f25b4c16ec3f90dd2198c855873d206a1a5c8b0847308d202440f3854280c70b7403186e9070e198c24a855f0d3217341fc947d1fe1173603182dd070e1254a4a455f85ba018c1c384950e7a00b48798b66892b198c374902d00650e1e64d806305ba2f84a4a4141808240ba031c06305ba04ce36e8ba901670c9c8be8e5080c72d4c16e8ae3155e28e453b8b5b0cae018c193832915f204cc6c4822511f623e47278c791776245428786ad1b8a14cc1c38b3d02822b2c30c80b2828317341c68e171c7205041699012870f120c1938e51086612dc2c885c11e0e16d424a81b91262260443c811f071a012c71c8da516c1018e5a98b5b0cae0b74571969515f2089403183871596157c0998e5f1b1223e45b389150c33326c9e58b608abf1a2416e8b5316b6195cb4a8af915c6089403183870b820fe470b848f9bca121a1c3c5c1071a1d1c70b8b7b07f21fdc247406395c65a5457c8b5b044a2d4c32b82dd00c61d1c750838707f2123e03090010fd10e1e1c6848e80c72cf4571969515f22d6c1128b5305ba2abc51c8a7700a22b2c07884bb0246171c0318b6701660e1c5b086190abe4c544a683e506ca23f465d917b2541186637781230b8e4c9444b84ee870f03c411283090e420e1c60d898b134e24440ff875d2071018e16e85c72d2a2d6c64d83f900c60f0cae644bb95962cf457c8fdf1d423f0c5c583f916cd0e1e5f38b91174a0b4c30c42dd870e2b2c58f82dd15c612ec4b1888f16b658a43e2488f8cc21b44a4a888f1961258e25d8b67070e2b2c5a9949512c601045b087211785258e16e8ae3070e2b2c58f8b5b2d2a1f1225dc38715962c7c16e8b3d15c6326c5b08c8f16a64de47ef89631be61a2479084ba92c72c7c5718b6116a64de43078bc30bc61c7c8c48962991f326c5b083f9070e)) (q (ReplayFast.packedGroup 6 0xd320c7ce4f18c646ac3ab803314fe025c04e8759153e08fc33486cd19d6120c370910e80d319bc724403380ee01e402c807b00ae016c0348aa10136025c0198261031e2c62019c033180a2a9a0c7d0a103f20c9c0198aa7012e02643ee88eb139a0f0c65d83510696030c1bf8426806701a40198127951e048c2f68a9680672b7454580331556326c551807700f2016403d805700b601a455081f5152e29443ac812713ea2a6c54391150cc6063a0facadd151601dc03c805900f6015c02d8069154200cc5558c9b1546272453d86b91526440448c8ebf097607d256ec03315562b747d18aae96f717b45474add80662aac64d82531036049c54d8495892a096a093c07700f2016403d805700b601a455080331556326c55187592356269c61c89ab1b7a195c6768dc504322a0c1fc8dd9150e0f944008824806701a40938add1546201c03b807900b201ec02b805b154217c454b8a510002048c1ab803315352b7656e8a93024e2a8c03b807900b201ec02b805b00d22a8454585a90d1d2b7656e8d0316f624dc0938aa300ee01e402c807b00ae016c0348aa1012e02745bf8aaf0ff21d641ab91ab1536269c6e48c391516208c2f884c50c1e2a5c24191dd02452dfe40d868e96f701dc03c805900f6015c02d80691542026c04b838104c22c661128a8295bb049c551807700f2016403d805700b601a4550809b013a26ac3cf87590d1d049e03b807900b201ec02b805b00d22a841298127284a59e41e183c907ca2a1c1948add15060fcc557801f108620ec41c8f551c6d2b761948d731bb20794125809105da4492093c12712292ab60008a64816b0e0405a8d0e824f24dc68188af00ee01e402c807b00ae016c0348aa10136025c04c90a104c207e410c822515060c9c1c08bed069e039c061812714f638e448493a29347048c53248db9cc210ba343c4670b0d12ee1e19424884f04c453d406980d219a43438aa7084e2a6c25d8aa30e6a41e40fc88da8977026c04e88db0fba07e44e586991c9e3bba213c687154e109c555809b013a1f744e58e4f097646f455144bb81361a1c553809700d212ea343c427155619a404d807b00f201dc02d8057013a01640208aa30d0e37dc39087a1135231c49188e49150d1a1e2138aab00d20104551866913462a3c65880710d0e5094b3c85f107920f9454b9637150d268e21386011555262e39a874691b71f7460f90a0913f42ac39e8697206a1474a76452d8cd21cf434b90ab07f25b4c7364427913e2a9c2968aa30d0e50941e184268d0f01a4334809b012e245448b8d031c9e1a1a213c3f9150e026c04c809d10321c7c3d089ab1366340c43690a1085e07e41f38426913f14b455180690cd2026c04b87dd1396393c63c8687a356227c130452d99362a9c034809b012e12ee3ee89cb18f21a1c13044978e2e1ef425682e50625109e6b98a8280d301a455386d71546016402d807700f201ec02b84971bee026c04b809d084e086413088db18f2340c4bc8917135612ec8de8aaa8977026c04c8e65107e10bc8d5900d1042018a213c069154e1b7454586d7154619a404b809d084e236c681893b1356131424186cd0eae46aa213c069154e1b74545805900b601dc03c807b00ae125c6fb90a103f212ec541842717521b7436b8aa31ca2262c631893712ee26ac4d18aab102e20fc3f2900d00c614f429649a3813602748de498b86522a1c5458669012e027486a84c50cf2120c366916700c61d5c76c44278dba2a2c0fc84bb15062ea41948341150e109c86a844f08ba16345474427878624f4436809b01320f9c21344bb8136025c04c809d064e35cc6ec838117da0f0c1f281b708fa120c262893d10da109a034c05900b601dc03c807b00ae125c6fb87dd139631e4850806903f22a0c1938a6109760d42034c4970fb2094c04d809704c2428410c81f900d21f844e589c318c630e45c8898b0e02268c1a88a61878623aa4d1c66906523944543849d22ce1304557498b8cd2025c04e876d0db2444436648eb8fba32b4a12468188ce162a29ec6690a7901a6850849700b2016c03b807900f6015c6fb8ba900d2394229ec4a90d9a16bca1585b480d3030c04b80990fc227144e68cc1188e32ec0988a7b01c22a3c034871f0cf2160c2b48d6b152d01a604d809d174e2a2c36c8069154512ee25d80c3012e026404e87e1138a272c4e68cc1188e393c65d813114f603845478ba715161b6474f8aa289771c7c33c87e11396318c86a86d915461c8440c8aaa892f1b443698a8b0d9e2a8c55386690136025c04e87e11396393c63c8c632142131c0fc844f1dde1a7223ec66928450c665a18f41166d0a7e331849681b319a4764406380c60a7c98389a3053e018c18c8b530dd60cb433180d8863314f45ad89a309760a7c03182530ce6195c3408aad163e0c642c391890bc617a4aba8f9b02be2f6423e816686332cf42468b610ab229dc5578b491d423f7c18c80311cd207140e589610eba1d6c7ce468189762d845b3872116b6195c29e8b3d13460a7c0318587089e19ec4c38cbb1276393458f96bd00c6268c9ed8af9053e16240618b3d25422b2a29ecb5b134612ec5b0829f00c62eac63486eb0dea2d9c5a98b1f0e42195c29e85871632373c3ab91a68a7b018c4d18c6911d512ee0318d29053f018c14f86df1346) (ReplayFast.packedGroup 6 0x32fc1b142c786ce326c535808514ce19a45c28035006e290c0e59015058e24f21b3c36709b729ac042804114cd0d9e539878f09ea21220d7c1af010a299c3688661071609d676887d6835f021453386d1007200dc6e48c6f035e297c000962114ee293c0e68a6b04ea292c1b388fb0977318c80a4275810a299c3688c6f035e297cb1086611bf906be0428a670da231bc2f68a56810b021452d81af097600e401d84e70caa195c531832d0d521abc3ab85a514ee1d6453586e319c61ef43f787ed04ea136a2d2c839106e487c67044e7ac9e1aa453189931276021452d81af097600d401d84e729d60e2c5298c6d217e295a273c1af2c9e1aa4531898d1982265425d808514b61a8452385a514960e0466884e718da17040fc8a5717ca294a2d2c08514b606bc47f88dd007200d401b83550b491aa64ca88ff11ba021452d81af09761a8401c8035006e1a14523825f03f2139c52585a586c60d9418e80611b4a0fcc535801f14ed139e6ed838118da369a0d7ca6f010a296c0d78a7709761f7c2738e73149507d601a8037039607d2273c039006e16920d7c039035e292c01b86a8835f1eac0d78a53097600e401a803b0fb6272c6318bbb098a405467786af0a9a29ac53187570e6a1b9c3dd41af8d62021452d85c309ce291c1c181ae8d631ac43d5ca4709cf12ec01c803500761f844e58c7918c62eec13084e719de1abc17d8a6b14c61d5c39a87bd0f821b94529854d09891ac652187df139a32ec01c8035006e00ec766812d179e298a354c3f30d1f317c1b245a59396270c5dd8b91271a593a25dc039006e00ec25d89cb13862eec5c885a514960d8c3e786ac8b4b12ec4e58bbb2c9e195473e44e7807200ecae444bba1c212ec2738a63007200ec2d28a6b19de326c5398a77010a296c3508039006e26545dd88ff13de1a3c5278fa5002a0d9c3078a5f21ba292c6d98d0e8d1f0ca464d8a730ff2021452d87310fae19bc3d58a5f0c2a34b44138a4b07ca044c63d45a5897629dc2738a6300720d5c3ac8ced14e62eec1fc89ef1c7e293a2a2cdbd19dd14c65d0829d294512ee000883f0976297a273c0390076139c5398c9b107e0fe45358a77149e1d647018e3e89cf13d453b808514b61a842f8860114be295c4e484e71486021452d85bd007200dc6878a4b07e60d9447c89152206395c03044f5800217c452f4463a0ae290a042c08514be118c25dc5f114e5118e2318a6f0976326c535808514be15bc2c88037007620fc53b8fdf0b4a355225dc08514be15bc01c8037007640dc5318657240d118e2318085810a29bc0008a77007600dc30d8edc810b000453b861b097625844b2895f177623fc4f6808514d6326c53987f919ca0f9427a8a4b1f4a1aec03044f5800229dc01c803706ce372c0304085807200ec3ac80850d6112ee0008a770c3600dc01d85a288c7297c2b787e11b3a468a213c033174a421c07b8c391ab2209c29883592365063e6db841d05ee3b3a093ca7910062d1a067c7c70ff61aa45a0409d96662b0469f8aee813710441dd81572751026614e829502c2055c27f8074812f023404791251aed01ee5a18c9b168901e64a184f480ef1c74081871680b7016c36f877f0cd2337403b8aac80b71b7c334877f00ee03fc85286c50472016c0008079012e2cec5a3852515ee15bc435807a812f01e436f877f0cd2429436280ff0472016c00085f116622bb4781807b9c92018203cc6df0efe19a403b8001157e17c456440778d861514752405b8cd21dfc3618001186a3384a0a8f130836299202cc32f1509008e01980232302013202bc033004600d45ce4033812e2a9c04c805b152e048c02b8aab14a201642318a93006629fc25d900d12ea24dc0678a8327b64faa02dc0571535016653d8057155617c404c8097154e41f454b40578132025c5538057152e016483e8a7a80b3118c5498097154e015c25d8a5119362a8c105900d1506063c4bb4057824e118c549807700f2016403d805700b602645508097154e00cc53f809b155e20fcb738a8b1876109a04dc097154e326c5518463152601dc03c805900f6015c02d80991542026c04e8dee88c700cc53f8097154e0e2c04b8aa7006629fc0938c690b7a2aac5bf8d26824f026404b8127154d0266347881b006629fc04b8aa70dbe02646c5804110910266347803314fe025c553809b00f601e403b805b0132015c02c8c9b153e118c54783f9150e0fb44008add152609dc77e8df71516117486a9255085d2b7604c809d0976336467244638d1e206c0198a7f012e2a9c36f8cdd1756291453d8a9300a6082c2318a82953f00cc53f809707162a9a347c03314fe025c55386df013202745578a510d1e2aac41f8f270fde29ec1c28b7b1506417454984bb0ade3c6a54dc5f1155529862c6847708de003482840978fbe025c5288aaf1536026c04c89cd139e25e4436842f07ca40342f8860f24ba2aaa04bc09715060fcc5304a9b9546025c541809b013a29843ed83e507e6272c4e68aaf1c9e25e43cf8757107a183c8064a618fba32b4b3c48eb82b601d2213c6112019025e04b87df064e026c04c809d139a273c4bc886d0ca6509421783c307ca41144b38a8f152617b421344bb8c22109e30d8a5083eb333c097409794f60c9c0198a7f06fa025c04c87db139a32ec09880c314c2))) (q (q (ReplayFast.packedGroup 6 0x30d60438588861f27242de830e96e72dcc59b4b9981221f5c5cc946c983f2af46c18b1098372bbc5798ab5159a26e49bc8ae6980b32046a68a05157e2acc10c8221247e0c2436283c50eae231484d4485967e121457746c18cda19ac08987d5036606d41bd86c10b712fe632180131ba220ea5fbc66b05252f8631d886097b3183c30a85e316892f4e0708389042633c22d5c5ab01812f3e6968dc124b52e765ce934497933a8c19e4bc38472081a5dfc213260e0e2c720858519e12e8644e84f4973b1b9c5cbc37d1bcd0b3620982cc8d3f1a748b7869e9717038c417968900e92e161a4869c970310bc156890a96ff071452b40f58d8e03d4427458f8b92163a5bed50315b12dee338871a8d7f39f480f883d06f60df435f824a96334c745804add8cc23fea568c6650cce034a0acd60502ca179410881bb037244dc0b283bb23e6140470c815900e92abe2198086884f0ddc1ba8219084d2aae3ae8d8c87b70a741ed4aa982ce17a2553cb392b3e18440008b44954b177c50985f309e92a8e0e481c520ca136a550c9c3174a272c5dd8a9faa32168254dcf4b168129c65388b34895712ac5884a979e622c9a44bc8971669109e1f28426931f2f9c5c88e34856711745f2867b056629aa447c6c709b50b2e3ac888f16622b543ff82251e1a0b2c412488f911e1d641128e0727564c644f688f91b7a38d2447cad715a234cc569482d93da1f3c4c74427905a38aa01ac035084d00ce019888e8e5f00cc3974627806a00cc3134a93806a00cc88d40cd806600d406649e1806a00cc4f04a8f806a00cc78b4a8b806a00cc6484a0b806600d45054a87806600d48094a8580663aba541c033006a3fca53fc033006a40aa02fc03300bd18ee019863a94f700d47424a7780662f2222ac033006a11523b3c03500661d9a539c033006a409a21dc033006a10ea12ac033006a0952537c035006648aa4e3c033138d29ae0198f64895f00d401984ae918b00d446242bb806600d415d4271806609c235bc03500661ada120c0330481299e01a8d6494c700d40198f38845300cc1144a5f806600d47134a5b80664182399c0330e65295e01a803325a5294e01a906894a300cc01a9660949f00cc01a8bf6949700d40198bf887f700cc01a83fa829300d40198148948f00d49264a4380664df2513c033006a46ea063c0350066031a485c0331215284e01a9062940300cc01a923292ef00d49754943806a00cc509493d806600d451348fb806600d450048ad8066465a445c03319f5221e0198aa8910700cc8ea4881806a00cc8a1487f806641ba43ec033006a425a43dc03522a921a601a80331ff9218e01a803321d1217e01a885e801700d4005485b806a216a429c03510a5053601a80330299215e01a8856909f00d44274861806a00cc5be47ab806a00cc44546c7806600d444346b1806a00cc43146a9806a00cc440407f806a00cc03f4681806621822cec033110513d6019887e89cf00cc43e44db806621ea269c0331549130e0198bbe897700cc5c044398872080a05fc0bf29d912ae1058ab888c736f44af90cd2bea2b0221cc20b1dd9108e8588b50875b0ddc211837286cf00cc01a848d075a1f8208ccbed1bb2105408c42cfaa9e2c22163d2b316b507d637086691f1d06be335866d20b5049e093905e835b39441a541778b862e5c25188690b6a19b4b3f412d806600d4481831d170e2a041fe903124c6101429a8ffd00fe02b447386c682170a34042c39d074a05dc87640398ff222b201bce510b9203843404035835e29bc62f8035149602145338039006e39d41b1403b999a00aa01ac1af14de042c0968a47007606bc5378039006a1f744e58c7904be07e45b4412d810a299c66d81af14de042c0d78a6f021a296c3ed89c3174a0b1a085c1f5148500ee0d78a6f010a299c01a803714ae06b4523810b14861f7c4e589c3139a318c5d28cbb09a604b406182cf149608fcb3d837d064e336c53181150076294c251847c859f06bc537836714ee1f7c4e18b91007212ea085c2cf035a291c1b38a7714ae02145338039006e272c4e18c6317222e94269810714a600ec53186d5021610e201dc035007642fa167c1af21c106b652b81af14de0b3c0d78a6f0fba0d9c53b84ab149e20042618a4b139a32ec4e18c3907da209c307808514ce094c2318909021a259c1bf90a7048a16e485181ad00aa12a4069813888c700d401b84628957130c5258035139631e44e68cbb138630e41b38a77006e12ac4b38462895702145338039006a0f94204840b002636942558a6b0ef236142dc860f0c66209c3ff8a5e898700e44e18b9106ce29dc25dc0371a91041e37084a30b86041a1b3ca57000217b452f41af86ce2e940d782c714b510e66a48a4a858f00dc01d85a324b2186c163436791560214533836714a600d401b969908c50d9e1b38a77035e296c30d803b035e296c01b85a312c2318c26d84b720290d9e26d84b7035e296c01b803b0002297c2b786110b3a12ec4b042c7887229da0d7c08514ce00d401b803b035e298c163900f14a60d9c52184e714ae117426144e786ce290c2738a47010a299c163900f14a600e401a85bd19aa29ac4db8da489cf021453382c708810d9e6ed82c7810a299c01c8035006e0d9c64d8a6b0cd21f5c18d82c706220cdc5258a471b4a) (ReplayFast.packedGroup 6 0x2f9467681d705650986732811994ca012608c8abf1aa61bc45a18cdd16820e3c165812f167e0124031956106ae2cc46348b468093046455f8d530de22d0c0978b3f19ba2d0432b838f0596491c41f8b470e4201245c78d71166226ac4c192fc8093046455f8d530de22d0c0978b3f248e20fc5a387210c0e18141c782cb0ab233745a096f10b96094c51087570eba1d6c1308495166212341d6861d0d8e295c4388d6f0092569224ad2fd1d7e309c52a8a6d1ec50eb62ac848d0ca61adc26281c500920a2e43a87aa84c304bc59f87210cae479c4ba4119825e2cfc3ec8a21023e0464b738b1304c22d041c58c5718da1fc45a18b310ab212341458063075a12543ab875d0eb639945a388370c1e13b46779109039625d46788e9712be15c49878a930b4513b64c689931b7a33044bc89ab17c622041558d6e892b2d0c097943b167d0eb60978b3f0e3e1c844098b4684c3110408cc11f07164dc402982610232010436f941912a60ba44ae411984c20e2c165811f26e2014c0978b3f1682195c2a28b31091a04648af81f90b1a113c33f897f130e2f9c5d2893b19de12fc10c864b1c262fb208ccb41023e4dc4029838b059609842a28b31092a2d1c246812f167e195c51081190de2210c4b480631fbe4b9c043933b1d1613b43b283ac82332d0408f937100a609842a28b31092a2d1c1938fb71f1a021c11b81188a8b04bc59f838b05962d049b88c691ed64bf475f8c27168e2d0c22780e30ab21c841ab8e77216e018c4c38ce112763312130d371023e09842a28c59166115160978b3f07160b2c1308b4115da288424a8b470c0a181c7e191331686072c4e385590e4225d44d592731ade3b0452b44958fb201ec41f828b00c50986576811f07160b2c36f8c6f16621e941308b4707f220fc030870d00c509860978b3f00822d0c36f872100b6201c03192e71bfe1d5c3348e490d860984030428b825e2cfcab08b1327b60a2a1d6c2190a8a2a0a165c7d916263acc77d428b84162bb2143d3391049099e81189e7235109861fe8483068504be0978b1322720eb2097c4b7075a27240298287025e0e2c1e69344825f0b2c097806310862d0c1438b41075a272455f8ad705161f9c130826715d909860238309044a26dc130428b875a272455f8ad7008e0b2c097806310862d0c1438b41107e2d1c05a8aed01460894598938b0d1a018205ac0b503f228da143c12f00c60eb44e48abf096e014c16588431686156433086d1058a2b5c0238317181a22c44189057061e039c63d87a4826f33e41c5821305160a1c029813728c20cb414b44358cc61bac196869708de337a1d6c2cb025e355c031433b8eae17d2173c91922022c4a097c435139204ba13bcb410eb22b5c5768447044a3e1c4168824825f09dc40d82cb1092073421a8abf059609dc40d88490dc6072c1d68b47025e2bb47e18b3118de347c3ea8e5106761a6a097cb4115ae206c3ec8a210702343c1938c6f1d6a44647598b311fbe039c023848d025e2804455428784261bac1c58283050e0b9c162913d1ae604721d6c3ad086b2c8c13b8601168d0eb63758b97075a371c0298bbf26890eb613b937114c909de21a83f9196a3f9413b8b3119ca27cc43680610fb201ec56b93cb157e5acc4e48b13092a27d213bc3f900c21f6403d881b04ee2b5c1d68b1313ea12544e48546892b1f6403d87591dae2d021d6c27719361252165ce6505962afc4c883ad168e19147e18b308c8b19145a186e3075a2d1c86e87ec8c8b0eb403192e70c8a2d044c883f30eb220944f688f91b7a38d43428ad68c8b0b2c55f8991075a018c322820b16611916368852d0da2417453242cb859619145a042cba11a5b641d6806313220fcc46b8ddb13921b8c1658b4297970fe4030499193222d1c5e58b410da214b25e5c3ad00c62bb4ae18ad70fb226445a3807b193633ec5898759179627d40304bcb93222fcc5a3499195da0eb44c890dd19a1264657695c313220eb467d838126ba3eda4c8c6e30d95263e030947b212a20da41ad3cb131e24423f4cb31044a028c7338abf0b9625b22c9ceb31645159620688390a9227949cb81b9036a164a1d6c6630fd20cb42b28e73075a2f2c71b8835037231ea1d6c0111a320eb22b2c7e9065a40dc3318aed0aca16943c38ce1132229923f4c6630da21fa47174565966240dc5a38b410aca346441b883b16861e145fc841100c20f247819009157e5b6456b4565865a2d045989037168e198c3078bcb0eae1dbc5a18c01162612342ac8565233a0c241838971126618147bc4c01980243c25e5c83917961c523f4c7e91b4133ee600825a875b381441b83ad107533c69af8c4499d7198c7cb42e38122023432141e183be07841714ce38f5623341174a9f8fa21f2c5f38ba5153d333e50584da8eef42f47468c130db21ddc68341018396415c0808130997f2b9c55c8f03162132c654090672061138e7ca845a875b138c3c282cc86630cc41d64cad81b6044c88c4c07980e309a648cebf25fa030cb338c26822f16f485d801f0b6a01cca5e8117269226047cb44b190862f44258853b2839323e1128e669903326c63493712b9d0af615e92c889c7138c20e43bd877a191a4c8c99117bd2f3e1128bce8ef702443bd8e5298bf08148af4c51864e411261dc389252529262068a4919cd)) (q (ReplayFast.packedGroup 6 0x183c1c7c73112510c0e1738fdf0c1e1b5c377828104690b9e00085f1003d0a060ac93e50e621dc439d82952ce6386c38c8281209e5b0a165c83b106e10443c28bf881eb1f6c4e58bc12cea145423080f512450b068008fe516190a161c195db06ed0a0e2ce88f284ef17c45584273914e1eaa0bdc28305820a120b5c6150c1e3f845918abf20aa2bb2097c3cf25e6276a024d005003f016400f8b47107e205c00f8b470092019e3a1800c8093016400f8f77168d007e00f88071686012456b812f0612019c093816b157e05ec6a2919107860f9419483bb07723c2cb21835108b603920bdc80714ca007c5a1804915ae0c240978b3f0e42245c7278d6f16263a7c2a680670f8e245474b867b089e257c0b580510f921f6475984e90906192c2cd92fd166105ae0b5891500922b5c00f8b43025e2cfc390816b13563a7c184865100ce202c218416ba1e6201c03381270f8e007c5a1812f167e1c8474b867d03f20ca41c68b6c80cf201c0338a64814719c42984067939215ec0248ad7025e2cfc00f8b430612016439087d914422afc033875701463a7c6b785570aa23acc0bd83c307920f3c1e88061090e05ac598897f130e26245c88cbb10da46441f282e1107a03346a88c7b15d905ee50b880e82d70ca47c6857b07860f3c1e884f5124e3bac0fc834b06a244c40718087225644ec78540a386121c844d489b318e221b4918880f232201841e183e506523f341dc8f8d176a021c14a8cea80cf0c24a0b8d931df201844d983c3065221b47c6919107ca0eec1dc8f0b016e0a547cb401f80822d040978b3f19362d1c02c884300922b5c510801f0dde2c4c051806102d62bb46688327070205ec55f806721ee2cc2033c1cb079218143038067122a25d4215843112b249cc1f58303111d019e24680470396195c45789371b7a019c82b90eb1ace422c0fd8a9282f7326c4dd416b8146018400f86ef162604bc59f80411682195c64d8b4700b2210c0248ad702d61ec455f848d1bb62cc2051c01f0dde2c4c0978b3f00822d0432b80591086012456b83931d8a263c3078ce10aca2cc457680a30fd2261455f401f825e2cfc0208b410cae326c5a380591086012456b87d911ae1b2c3f68abf15da05ac030898f003e183c3f486010b2505aeb4d8e8682331c841848a1a80f70ca41a6834b2c86327404b80e5030e3f6c0b580d280b3018c02c811925cd016602c8b2304ee018c0978b3f0fb205ec03d8b47168601045a0827300c2012456b8a21296a282434482b38c3e18843028607111d09ce02c8b2304e609de4e48abe84e70ca4097817b1686018c0208059164601247c696951f2a2bb4043820b1d7e2cc20bdc0591646018c0978b3f0f1e05ec5a383571682212480889fd162615640248063025e2cfc0bd8b470e4201645918ad7144201841398b311fbe37fc133875f04ee272455f89e11102222c4b8894d0d8d09de50a8ef5079509ce2ac812f167e1c840248ad7144216f44e48abf008e09cc6388a950c0e181427382670b0e113c2638933126e30e44d584011ae21d7c4304273808e156449a8973135213146b88a152046120c2999093110105ee1fc8063196a01840bd8aed00922b5c184812f167e28841398b410eb21a2471f89ef13e6393c4368d930f3e1c94462427380c632d402c8b2300922b5c4e48381157e291417393ca82f70124031835504ee0fcc3348059164605ec48a891111f230e465388271662183c97e8ebf1962477422191e500c105ee0248ad70612016459193cb0852319455f405980c6012456b812f167e1f64510805915da25ac03d860302320fe403083fd02f64f2c91f8abf07860e3440c93a90e8a03747c0417b861209841fe89171222393c61c8a81205205ec325826f8d8e29dc74f42619e8e40ec69c411987f23f9202cc57b14ca016403183f919fe0fe40308c9b0fb201ec55f804915ae04bc59f83ed2796244461c805f162640bcad98b4080bf117462040599fbe2cc42bd80631e4229945a087d900f61d6464d812f167e0fe419383811fca3e2413984268093017c02c8b1317120984031811900b22c4cb788abf00be1b7c64d804916462bb44228b310b823bf425185b5010616bc0dc826f0c8e15249fe42618232017c36f82ca80b3017c02d805f00b22f6c02f86df0232016481e8abf0396018c3ec807b00922c8c2ff8603025e2cfc510844704c2187c3108a5711b62a2a130c063088e017c36f811900b240f455f81cb00922c8c3ec807b0ab204bc59f865312ea25c433489371872392c78e882a80b3018c0248b230fb2046403d8559025e2cfc2ff860300be1b7c5108b3112da3f7c3348059088e09844b889a707f2353c5458fe51c75016602f86690dbe012459196e100b22dc465a8fe50906383a130cc39174a20ac78e914c80bf0acc5a0811904c2017c165c83f1b15017e08c87d900f6018c3ac805f12fe30e471f8bca80bf1f6408c807b00c61d640248b2316265bc455f8603025e2cfc32b8a2107160fe477e8061196a3f94598896d1fbe38fc991820b1ee227ac4f78aed06460c9472789e300be29ba130c7d9023201ec0248b230bfe180c0978b3f1682195c1298a210ab20982159c7d9023201ec0978b3f1682195c0248b2304a6288437a8b130ab2180c2ff826184c220fc031875923c61c9452f8e971b7a) (q (ReplayFast.packedGroup 6 0x30e419f86631dca00b41488fec81e703cc0e68083227203cc09b825a81e703cc2e38123208503ce869812301e502d605d8083800202d404180f3a2722992066d67b2231020e05a800101064f545324083816a033414580b50002391c0668c4301e603341868ac916b22bdc5a88b5f016a000400f8ae100a210d41128083095a120c2438cef0786246c4ca430d819a478405a428b800229942e38d0e81e702d407980cd1cc65bc40a5c0010cd21dfc36286c30942127428f811185da0442079c0f310862d7c06680b50002007c5648f7f205e149459d8aad0ade4dc42e38ae100a202cc6878af7061a174c78d89650a9a22d443684f113f24f2c824847108ea030c1f283c3274a36a2079c0b50002404453240cd816a1bd457086dd16b20c3c57b82250dde2d7c3748b510002007c51a84230a4a2cec2b780cd0002007c2118b3b0ade149424a80b50dea2b841878af70dde2d7c18486dd16b208943748b510cae28d4256832909621d6c3ae828b0d5a124426589151222340c4af924513a607e40fd887110e60d3c42986c7018603cc190814b1109132e05a86dd16b21bbc5af86e916a21bd4570830f15ee000426584ad0652125446983e51f9a293407090428517264c4ca892111ba21b44e98d39051512c618486571b8a264c4ca8dbd1242237443689ab13a6234c69c84b08997000400f8423167615bc29280b50dea2b843778b5f06120c3c57b86dd16b21ba45a886570eae1e1c3c28dc50026264c4ca8dbd0326248446e886d1356274c46984b18f3e21c41f785510d8d108e24a80b50dea2b843778b5f061e1b745ac86e916a2000421184ad12a22992256caf7044a0184aeb8d12884702d42e084950dea2b841878af70dde2d7c18486dd16b208943748b510cae3dfc2118757095a2bdc0308d1307ce3852256c48706522ee41e183d70862028c48a8a4d1b7a4d2462586ac88472b245708af716b22d4432b8dc508462654585886d1fea121a24ac0b50dea2b841878af70dde2d7c18486dd16b2089437487e7092a4f845648f7f095a1d5c3c3883519c24aea256c83921820f9470a8d12892b02d437a830f0dde1b745ac86e916a22d7c000801f071a10d659d856f0a4a2b8457b8225146a03365648f7f0ba63c6c2f685f30a2625844b2855118f22eec45a88ff0a1e0b4c066433983ca092a187c0b50dba1bd43749694822f10347e640b5816a44cc18781171676000400f856f016a0ce421a92cb13ca1dbc2584435816a210c3f680010b96299219cc7751ada0b8c258430f963a045c59d8001003e15bc29280b510861bc437186d715c22d445ac95331fde259410c8225116a2bdc1c08bed01ce416456490e714c9045e05a876f016a0c3c5ac8843163a00045e88ee71072430431f8ce1059a0f94030812705d22bdc3e186f10dc62b8472e8b5111fa195c65d87b11bb6120c5648f7f022e011c09895ed165a15fc712430f90861b5c3ba8cd5061e2f44773863f0b4e3eaa187c84318e502d619c8b1d061e3504000801f1efe02d459d856f086902d6000830f016a299419c86a1092a1e143c38013180e4bf221ac52519e22cea19ccb59155a0c3c05a8b5116be0004334805b0efe5b1452a92fd0a490c3e00089ba816b10d45708ac91efe02d458e8b5f1a82000400f8b590d72299459d8c9125fa22c422795a0816b1b4421a8ae1163a00040e68b5f155a272456480b5061e0ce221ac00114ca016c000801f09962cec2b78525163a1bac6a9953312be25d425695c315ee42a421a44cb8dd6354c637838500b6316221ac435161512b6000801f10863ee45af445b8cca39221c7c665088a1a5a195c32b26a50b1623a85c7228107660ec801f0c2207649db42818d564d84883413784261b7c62182c510ce2efc2708136846b295c21841d983b2201c000884900820a040ec88070002212437881231aa608d422d860f26e2014c9a28f951ba61794a90955d1d210a0622d8061046a26e418e800100c60764403884905960104a44958d11ee240c1f6860f2d4d08d600081d9100e212411a804112b508d600081d9100e212411a8c09024508d61c281d9100e000442486f108b6183c6a993db00a6448c73e87d50cc619bca9090892c5a021c1f18f9683b3183c11a81d91a323f7c1c780612c421fb42e38280871f07643078d191fbe018c11a880707260fb436589b9071e0c743ab94a713d6240cb53438f83b20e3c62b82ca871f07643078d1913720f240318235095a52244ee958d05f623dc1c787bc895b0e4c3348bbd095a08644cf80650e8e23dc1c7c71f1ecd0b9e1818b3485970c0c56a427790be406a0ecc60f04ee07647178fde83b309dc1818b7305960184173800100c60764a4583ed07921ff49c38119157a3c9c56a427786060b2c40382771fbe080c05c812284ef0c0c13b41d9805a409456e8c0b03b24d7205cc02d01710b2e307838f0c1e0b2a0ecc66309d2000405c9035024653c412d84cb03b113a630784ec85cf1c7c11a860f16e61c841818b3305ce198c34c869709d213b67ef8837206a1e148b044e9817255ea181c61b0c22018c000801e85cf183c59984ed05970b2c7ef42358c1e0b9c7ef806306062dcc274871f0e42522c368823509db386c68f44e996e6018c30d8fdf0c1e13a403082350dbe1b7456a8b1106124f4a274cfdf08b7) (ReplayFast.packedGroup 6 0x4dcc38e8717093a0b8c3e28102858b01040c2c6d1023a14b457b411d81de00845798051159a2ad43008ae9023a1b4433082c515ce011c2ac8c0d0eae445c862411d8c022ba44038af315de121421a8849202103be077811d02430104579411d895a2b9c9b88021156a03bc0c28af70396047457589b90dbe2834574902108820fe441f8ae51b122be4400921317fa27b44f789f113e6257c4bc886d216a447c3018ed30c72295c21696d3078a18ec0908aee895b03bc220811d1372008455a8aeb0ab2061457b81cb0ca625c461c883f15f2484c5e541858f1e061457784850c022ba440384b12dcd06163008ae9177e03ba08ec0ef023a016c57c411d823a2bcc64d8af70c023dac574411d903603bc36f878f17562ba431c80ff1f064c04a7940ef895a4dc40108ab509c22bac4dc81cb15e22b9c0778c9b15e6156467884cb0ca61f24000897115f230e46fa40ef89c22bac5788ae7091a00840298ab51372283457b80390be21814303801f00022be42d48af30de20e2c0c28aef0cae3e54745933b023a1d940fc8a831d2e257c33e85a30e5a03bc44744e1895a008462c93710959132e4dc8aeb1d5a33c2259c5f115ed00864e48020896310d4424402180422ba43008e6515ed0086574849515d218e41c68ae90c0229045738af7107e12c45778c9b15e65884572802115f220045748559141a2bac81092131c7627bc4f885ff0c06393c4bc8d4f151512c61c68ae90c022bdc4f48cd70c7112b65748495824618e2243c1110e2d121633988070f1e121421a8396890b2b9c390878f0c022ba440385f1003e00044248485156a121c2208acc890f156488089b11d3d121630089c915d110d60008fae884714243348dd30b1a2a442218fad00250f6e23b8d1c821f000439b876f021e1694009866f11b253f21eac22d07de0d7a067c6a1151e21843cc852b019d065e4e7886d13862e441f8819708550666214819908610e164e18c3907e6328464489cb177659341c290fd09661eac3e78321114e54642cc80fc870b0894347434f8e4e2f1219fc7910a5e203c36383cf09b50cf65689460861f0fcc62792ed19110bd63c38ce0856b17c45ac427ba6824a5c51742678c562a24363424fa8ee0ad2126c66d0cd6034c47240a981520d820c5c7171fc61f02099c24d049e3c6417a8fcc81e73b147738ce11e4902ee2428b32805b048c330802c80430084324402dac4200b479d40b59d76336469640838316074a02cc08300820162041c0bb016a020c07989a31092403a079c0b5061e5884091808324de02eca4680f31f4e1cfa079c0f3026507860b083ba8243136c4aa8bfd01d6295c4308a470ec20fd447481e114de160c090842e84af08dc1ed40bb81760c3a079c123070a09ec6048848817702ec19380b51752048a05dc0f3016a2cb43a48b1d010618645a88b6715ee02ec12b8ae1067a171459d926f061e048cb1080610082099c5af433d816a095c05d85d121c60c3e05a8a6484af016404190d6817702ec02c82570eaa2b8212bc25300b22bdc05a8257168e0c3c324926e861f02d4b108061010601045af825316ce03cc5968749163a18645a886491676099e71d8b3b16be2d9c6a0948d10b2099c4f689f11d2e24dc4af8979208e17fc26386f9225e015a12bc0b5039b17645324059810602d40918a5d00b106a63b082211b8502ee041833c816b02d44e485bd010602ec19e40b58176272405a40bb81062d9c05d81a90d764b8205dc30f167607342de80ba839b0c3c59d85bd01063b5457089c915922c7402381cd0c1e47745ef80e720ae22c46318483163a2b842de89c9159245fc89341cd93922b241878b3b01063dfc0e68b67067e095c413433f93da22bc64842578b7a07340418b672a3e0cbc39885871f1a095a187c1cd16b20c3c2e3808316ce1644b0c834f04320cfa1a7cbed1bb20f94719433f839a2d640798b51061e171c58e808316ce186c2c8865707aa399c5dd856f13de2d1c67286bb2a3d0c3e4e48ac901063b5457081cd16b23dfc5b3861b0b2228d405d8b1d2c32011c50088ab126604c46ef912681771acc05d430d99920a463639444839b010405dc0bb0b7a2724041833d0b7a020c4248cd0817707341488ae10dbe27240418849263e02ea148c083291a07345af89c901e62d44129884920225b1212dcd9720610736079808316ce07346bc825b10925b9a12dc08316ce03cc0e68d790b8e27244ad833c839b12dc5ac80f301060a442de81cd04b61bec6f8425b8b7a3b520e6c083096e2d64148813793923162079c1370106073405d8e5501e604dc1878b592c320c3404181cd01762cec12d8b6704ca547c1a180e7172e0e041938eb522310c3e0e68f7f010604dc05d80f3163a52345b386611cf201847d289f112f2194c0208d40861b020c09b81cd0176096c07985d11a1d0736041825b039a2bdc80187f3109201044d141cd81062d9c1f9808304b604dc59d80f3163a2d9c46b89c9109249bc30c81cd190e2d62148c88d16bd096e09b80f301061b8c3688f8b16bd04de09b81cd04b50a2e3b681c284b704dc3718d2b026e1b8c079825b05162754091428b826e1b8c53285bd1a1d096e5e485bd134504de12d89a3026e096c3248a6484b716f45af80f3163a020c5b388490fda302c3758c6b15c227d48358b0b134e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393c4e28cc106aa1c8411a87cf063e19f4b2a824394d607e412993b121e508d639092710ed629cc4ce89a507e2139c468835f069e4c3c1184185a4e2158c539418193862e444e58e4f138a31c4390880f1e661f2c938819714e502fe5108181017d04a60e58abe824b04cc89a8bb482432cfc0008b52823b03e41b081a71b45043e2c19553019503be3ef89c30ff2324c304888e812b0cd49d64081812a1b4c3308cf30202020490840958da61984679873508ea0a4c38280ee8103025465b808081df0404369847510ce127407782692535040636985cc81df11d4369866119e613ac14985370a4502f61b88dec812b199c17c405f94c21614417869c807301fc203402180062bd401c8acd004217242df89b9199a2b9c0008aed00be25d42f789ab086a2bdc7568aeb141a00ac16c84830efe19a4aa886c30db62bcc89782bb17521c7c40c83ab0e2d017e0018ca915e900860008aed00062ad40108ae70baa12cc0018af50fc6273c43689cd12f2272c727800115da283402f8af30396360c2f785f30c1e184c30b8a5714c6349421740778fae20f438b83b10e2e1c5462d81f312ae11bc05e85b8804302545788ab500722b342dd8aeb137200840008aed00062bd450686630ce219bc57780a70fb627144e589c3139a273c6608bbb174a25e4436802b21222fd42f984910966072c88f80ee804326e40008aeb156a2bb45068021138a272c4e189cd139e33045dd8ba512f221b492c802b21222fd42f980eb092212cc0e5911f00ee2bbc077c0ef103235ec1e1823515e503be32b8a0d0e3e1cdc5f18af31a7a08a203bc0770969025601c8acd00022bb40018af50efe19a404a8be90dc22bac36184830075025655a800115da000c57a8a0d15ce1754765809515e615643f189cd139e25e443685ef0396194c2f9860f0c26185c7898a571cdd02560008aed108212ca01cc03915de03bc3b782530cc61cd438b811103862bc47228ae7000202545758ead1372311449089cd004102560778001012a2bb2077c03915de0004576807700022bb401c8aef15e603bc573800315ea198c1298559020216fc55a80470fc2272c631907b098a113c24186970d3e1bfc0fc877f28b20864630410180062bd412989b9199a00047568aeb15da000c01582d909061dfc243945881df000c57a8663141a172423a85bb156a2bac4dc87e31396270c4e68c79174a25e48489259005617cc075807721ea1a7457881f917ea1244269825d04be0bfc1828125017f21ec32940778e7a12ca01cc25300062bd4506803915e604843ee89cd139e25e443680770b9216ec55a8391137241240e593cb0786194c53d93a915ca2064038879c80ef000c57a803915e6094c3ee89c3174a2734339800115da2b9c380807715e200c457591010b7e2ad203bc0010efe19a4534811100ed0256259805f8ede21045d18c83021e20e201cc00115da513c2594021a186000e0018af900022bb425980031f462be2001c03915ee017c00185c70b0e11c405f400380722bdc64d8af3012a017c001802118b20bc201cc09500be000c5788aef007203bc5668021156a28340808ae70b8e2824344811d00c20ca47c681050b11047615994b48203025402f800315e22bbc01c80ef159a008455a8a0d096e04740238657091a0c0c99d8a011d161d944bf88ab126644146b39127150a113c4f688ad19ca1b1c8d281a322ea04a204ac02101de000c02f810122722b9c55a818515d62bc42468acd008e2be450689b9140222ac49980952386449a0c2c05f0006008460e41018202048621a8af68203017c0018af1004203bc5668ab519362bcc89c8ae70202000457686b9023b3164575410199362bcc0018af115f21d640778acd00be008455a8ae7008e156408e810118b21f344988aea823b326c5798ae70ab2008455a80ef159a011c0018af115f21d643e38d0d0a8e1234575410180422b9c64d8af315f2017c0018af118b22bac4dc8e3c80bf2ba424a800381de2b340108ab502420b14573804115e6017c3688aef00062ba4300824315ed000e02f86d115de0b1457380ef159a010457981210006008455a85bd083644049bc89190c1e2fc49e586691e2612a4a7d8d8880bf04840808ae90b7a017c1628ae701de2b340208af300422ad4880811d030a246457b93cb091e16b46c4410180822bcc0778acd00422ad41628ae7008e04842c88003032628343008af707f22b9418b88b1122e040482488a5078a21fa18bc2c515ce0104579855900422ad40778acd0612011c7278c7918c60c5c6b79343098e19e4577405f80822bcc1628ae7024203bc5668021156a31bc3f78ae90c022bdc41f83f915f2362402f93cb15de0c5c48b42c580820084817812181de04843c782c5023a2bdc41f89fa858b0b1457b8af9024226e40778acd00422ad41fc8ae510023624a428fa085e31e3c077802118350b16090878f0239027e4bd842280a32f1c3eb400380822bcc0778acd061200840288ab5023a2bdc0018ae9058a1b7404f85c70b5a2bac57c83f915ca362473d9212858b000c574804115e603bc56682c515de008455a8ae718364de42de860f0b6626045d44003858a2bbc020811d15ee2bcc0778acd00422ad40018ae71836090e02f8f0515f1000e36e8669000602443c1960105e255cca68914b0486) (ReplayFast.packedGroup 6 0x2d140588b4700122b5c3ee89c518e219cc5a48a21101e1c7c390946728b616345a18b13166246243b78db90e322d04b21836716d22bb212cc01f168a02c45a3800915ae1f744e7886d139a32ec4e18ba517223e542bd8b4914422afc0e5812f072a276c8248d450856181c302871f16860bec17e84f509ce1dbc44e8df9008e096458983050b763f24598858d10c6021c0f78270872b02c45a3801f168a1f744e7886d039604bc4e68979197627146608f950af628841e183c907a22c0419489fd1682195c302880d09ea28bc33d892703f2112c1a88aaf08c1070607094cc801302c45a3801f168a00245a081c116020ca402489cf10da27344bc8cbb04a63e543038605072a113c225858d0186038455f81cb026204bc0114395809227146608e770e421cb41ca444b803e12dc227858d1b6a030c0708247010e1f5c55f80e70896072c09885b9097a34421caca210c0e181427388ef03822c041948049139e21b44e28cc10cae094c73b867f101a07e45018d8f0251070602489cf10da272c63189c518e2094c51092310c0e49a41e486050e5a139c4778a03039624343288abf01c2519c2c689971625002612980b1168e007c5a28a211e422bb400487e3138a270c4e78c7112062e4443689fd16020f9c18e86071fa20aa4795830b0c0a0a0a058c01f168a2d2405886550f9e195c0b78e7d16822bb43eb89fd0fba394458089c307ce2e447ee8361043250d48b387a508863472058c01f168a19cc5a4944f16861f744e289cb139a273c6608e4f197621b40588aed064e39f40e08b01072a0df42298abf039612541a5915f0786091c935842a892b07e40f5867f089e3e34803445396d203840fc8d5d0cfd0e56193801f168a288456b8359157e2da4070837f2ba10d661848cb920920f0c53d8f4285b732e41ca904883830c9c1ec89ff19ce0704b2190ad01364b7a0e0c2db1a1102c600f8b450fba273465d80b106360c7c18e8321160207041ac8247215a07e43188d86848f030c070824683830f641aa801f168a1f744e7886d139a32ec4e28cc1144218c46c3867b03f24a5c85693b1018603841298abf0402072c09888c1118e213c43b8453009902c600f8b451692513c5a18a2103821c7c7ca80b11a122c02058c71f0fba27144a589cf10da270c5c8890319820f9c75e8d610162125433f843725aa1c8c39281c9154629dc1d281dd109d12563ee89c31722358405880e71d7a0f9c4e7886d139a25e44e289030af607e40eb84b10866213c2568a77092a07247c244b19ca2021c1a89099018112b60058892892b02c42b88a6701f216544298a7710c2154489641c1803e2d145a4944f16861f744e2894b139e21b44e18b911396393c660857b144249c46c3867b03f210dc0e08b0107ce358494b825f0162213c4608923040247b4247c51508c1070600f8b45289e2d0c3ee89cd1976272c5dd8e4f0af60ca485680c301c22afc0e581c1254204ac05887d7112a2f1c43089b51681121e35285a0890b28ac0424459820e2c4a21ac2191729108e5d28b91175e0d943e787d1063e0c8454f822d0df2221a210c0ed08b21f8a20dc9ff27ea0a6c6704407803e2d1464c8b3087571cf410694ed08ee00ba1b8c183121507060e080ed02550d5e0d181a7210d0cfe3ac89c31872272c5dd940d067d0d3e98a84770d3a0d242c6433f8eb218b42468d210d5e197c67142db87b20df416d4317940e30c2182c68718690bfe589801f168a45e45108b4115363b7c2468d050f9a15cc07386ad0432134c1bc837d15ad09565d29179091a46742d1875b04a90be61bf8c8b01ca42b217bd6590a8506ee17b81bb0a92004a178d031249e03a425d409985360a5404c801309f61414475428195421f82138cb3115da2afc3d28f4484871cac273423598ea30d20fed1a90d8e09c20c0c6571dfe29fa0b1c6ed04260cf469187d2819f03dc4434009803e2d1439081810486033c3ee8bb11776195c004822b063e270c73b8f0f19de2e441af83f1151e2494879965502c615ec25c846082c71c8400f81811c9e1e643ab816317622f8c0ed81fd261e195c0048005177626d41ab8b49100e1e3c5108049138a270c6388b9124622c0411a8aed06c60d7c0d18607045108d6206907e8303007c6018b4482c7007c5a2865718565952067c01f168a1c843ee82431396393c11a818105023a7c3d083070e421f744e28cc117c6272cb3a8bbb1c9e202c0cb8163019d0b161f8886085031c8400f8b450fba27146608243030208d45f189cb2cea195c4e7886d1776393c4058197019e230c140879524e9090e5a0801f168a288452189fd16010606510801f168a290c3ee89c519822c0419481812caa19543eb41819442007c5a28a4316021f744e28c710e420ca440783cf0786060c4e58e4f13862e4411a927119820d5427388cb04862f8c0c0823106be10841f8879b067e1e820c0c01f168a1f744e58e4f0e42364c74f852f030108d600f8b450fba27146388cc106aa1c8451087cb06361f3c407867d2caa060c1e183cf0485060600f8b450fba270c5c88c391396393c4e28cc11442290c58083550e4206041e883cf065208d43fc9029088e322412f82c50f9e0b66b2a8a50858b1fe41af84050ece0a4e94687aa84bf4c3c18f835e846b1f740c083cf07a20f0c4e18b911396)) (q (ReplayFast.packedGroup 6 0x516c203407b81622c041bf807b21ca0f6c0b790f1168d01ee0c2837f01622c041948009103605ac1ec904500f505ae0c2801f168a1f744e18c3906fe0d5408f80b116020ca40048a650af603840b58503149906161bf8355023e02c458083290012007c5a2816f0fbe272c4e18bbb18722e947a38a650af6519c0b5882707ca259c77482ff166105be1bf80b11602002440d801f07b2205c3a7884a825b0fb44bb84251112139c15190fe800b328418e812d000a21a2058c0b1168e007c5a2800907da325400f8b4502de0f1c1e283c307da206c510860f1fbe186c310861f0c9a1f7c4e289cb1386273c6608c63187221b471f842f05ae282c43087ab09b621fc49785190a2a2c8c88a8b3f1cee2d047468b132caa154c32c849882df0fb462792ed1f4902c600483ed003e2d141e492ed192900260588009021758a459f40b182162bb40588b47003e2d1451083c90fbe276c28c80fc82172c0472480090cc62cfa066c6670cc22b44aed837f019902c60048b3f0cc6002459f80b116024454006850d0786007c5a28a211cfa2bb43ef80fd863a0f9c4e289c3139e240c5c8886d1ac20e741cf842b08520a8c0568aa281932afc0e5801f168a2bb41f38a210fbe270c4e689cf172225e44368d61085e3e1421580e70f4a03b418383c710f6194c307910c817f007c5a287e3139e21b44e689791396393c0e5801f168a288465c904907ca29ec329833b1d3902c60048b3f1692007c5a2832907b22fcc3a88841168602c42068ce7047603943ed967b065642b44e58ad703f231e4922821906f6116cad340b19692002459f8bf310822d0c00f83d906522d1457687df139631e40588abf11422b5c18480bf07b20ca41a880dd278502fe0fc825d044a36ac5a040b1803e2d140048b3f07b21d4459187df139e21b41948b4917e621045a18393100e288408f81cb017e02c4156842f07ca22e407290ad1c3a0d3205fc1cb023e007c5a287df139e21b4194842b20920f9456b88b904264ac2058c6030bfe242a004c0b100122992058c01f168a02c455f87df139e21b40e58807017e0c9c1948aed16020f9c21583c5021502fe0048b23003e2d140588abf0fbe273c43689cd12f232ec4e58bbb03962d2451080fd07860f64006843108562c0428682d507ca0fac1f38aed1e422d0432b944f168641241838ad706fa0dd41b980e7043204ac35680bf0192220a07ecd5b00122c8c00f8b4501622afc3ef89cf10da273465d89c51982072c5a48a211d8e03f40fc8d3d06a2030c095816f0cf6117c22b857d1296076c0578603128629aa0b7c7cd0cee315207ecb4300122c8c00f8b4501622afc3ef89c31722272c72789c519822d24517908f1b0e2d0458987cd0f9e05bc7908aed01fa2b5c37081f5001e026c1f38b0081fb364c74f852f030902c600f8b4500122c8c5a480b101fa1f6c30089c51396273c5a38e4f10da07ac580832907b209c41c48ad7033207fea278b42833328841848d931d3e40cc218819905c20f940e48b1910f60a240ff82b684e30d3412cc0dd275108ee194837f081a390c6738f1506e907ae510801f168a002459180b101fa1f6c4e28cc11206270c5c889cf10da09645768601168e2d247908b411cee115c22f89cb1c9e513c5a18aab177626d432b837f04761f44191832503d6214c30184db10c20c1c0cc423b96923c845a0865706fe0c9c0048b23003e2d143ed89cb177627149d0894b166208ec08681f10fad096618e83e71ac210ac214839f073a097c0e480ad0546065210ed44f168d03f65a4821d0e3e02c400f8b4500121f6c4e2890301fa19543e7865702de2d045328f211a122bb438b8b0105124f2210ec71f0a1a1cac3918b47168600346c040fd9692002459180b1003e2d143ed89c5139e21b4138896d0c0615ac2b3856d0fa2270c5c88903023e288410e842b2682071455184f5073e229c58080fd06c22bb42068966843b270c5c8811f003e2d1451083e512ce2bb40cb83e71602096427a88a710ae03f41b1822b043a075c5a08ad70b021162138c009003e2d1459187db139e21b44e18ba513962eec4e28c470162047c5a48a210bfe252c18d806d15da0c74921831f16020964301810e84b31c7c3968725168e2d0c1ec8d80821f13d4537889d021d01b600f8b450bfe2884790837f168201b4598890912ce08641f282cd186210ac21493410a5207140e482d7111d01b67908b41003e2d142ff8a2117fe096403683e506ea0dcc0738219210e0cec618406d88524d0403684db0d8e215416b8c3084b307141ab842a847725b4484810d043208ec4cd8b750b7107ae4f1821504b102c600490f3168e0f0c00f8b4516462d2451087df138a330430185ff1032205c38f8841168607ac589810b078a16c4058410b803e2d145a48b470786205c4208b4310321c7c0048b230bfe180c3ef89c51982270c510890b09b6042c10a865b186d042e46f88b7003e2d143ef89c31722272c72789c512063304510810b0cf6096622b8a5282171f3c32b8b411e422bb41f38d6124e2042a0f5c851211e47b432d82b114d502c65808329054219cc85694cd2c86303c56b8217163227440f594b316821e2425086cc8013007c5a280b1168e1f744e28cc104b2038400483c307922c0419489fd06a22d040fc8d5d1845002612c80e1003e) (ReplayFast.packedGroup 6 0x12459180232cf62cfc3ed89cf10da270c5d289cb17760c9c1be834d0786457c0fc8a2f00121f243e3806d025210aa022c0c3003e2d140248b2302fe2d1c00487c914422bb43ef89c51386273c6238b9110da032402285830bfe180c05480e90786019c21584291af6072c5a180cb060e2e82074c009003e2d1457687df138a03240228cc102fe2d1c3e388190e3e1cf433d8b3e8193030c0bf8b4707ca0f9c1f783f116322c0419483d91602206c0bf8b470012026c14d8805153214a44304045803e2d140248b2315da1f7c4e7886d13862e444e58c630186008c0bf8b4700121f2c510836101ce03241e1800d032e10ac214850d037e072c0e48e65157e21041c48f2302722d0c5898045060e295c22e8559098a1ccc66940c980121f2c00f8b4515da012459187df13862e441b080e7139e21b44e68979174a030c011817f168e1f24510812b160244547328b3f108217fc22e8b43162603a472880c90712013c791813f037e170c2158f85166218ec769811d10c103a60248b23018605fc5a38aed02562c0488a8b3f08ba2c4c0048e6510822d0c3e5801f168a1f7c4e18b9106c20d7c4e7886d138a330401187c714420d4413c94cd03f22afc3d290c7039603a4a2f842b16820f1c1158a6e8257007c5a2804916461f7c4e7886d004605fc51083930652533455f81cb0bfe10ac21782ad06e1030e00f817f168e030c0044023803e05fc5a380090046030e1608e652226212a011c0c3003e2d140248b2302fe2d1c00487c90f8e17fc30187df138a27344e78cc1188e32ec4368583089e07c459f845d048e1c7c033867d03f204ac19481eb0696094c1c48abf039604c469e80228257091c38f80090f8e05fc5a380c3003e2d140248b230f9204ac57687df138a311c2c1844f03e22cfc66080670cfa273c43689c31722180c5108b011d7a35841f393a9261e4a5c06e8a6f01d22afa123c04916460024061801f168a1f240958aed0fbe2714623858302fe2d1c22781f1167e117458989cf10da270c5c88d0910322c041e1834706820d2475e83e703d60864215842903960bec8858abe83e31cf440c8349005d07ae00f8b4502562bb43ef89cf10da273465d89cb18f2030c0bf8b4715ae07ac0ff8817069607c442081f901ba2d0c55f93cb248a072c79a41ff803e2d143ef89cf10da05fc5a383c307b22c0491f81fe83e305fc9d48b4683d7007c095817f168e0d1c12c839082570c9c3eb80c3003e2d140f58abf03961f7c4e68cbb0256039c4e7886d064e05fc5a381f106fa31341ba823707ca10ac1e193a90cde035a0f8c0c3003e2d140f58abf039601243ef89cd197604ac07380e51e4205fc5a38ad703e20d1c40b8ce710822c0405f8b4283d73c845a0801f168a0124591817f168e00243e487c71442513c1bf8b430fb6272c4e18e4f17762e941238e7d15a207c459f80e7021a2cc45ff81eb210d091e19387d7003e2d140048f2116820124591817f168e513c5a187db13862e944e58bbb1c9e030c3e48c550f8e28845688b3f08ba2c4c80e8b3117fe07ac2cf80e7189a08dc33780d283d7180c2ff864b0c3a295c3d0879f0e4a21fc547404982fe2d1c00487c7003e2d140248b3128b62afc0e587df138a273c660886d048e16342c48199089e16ec59f81eb2312014c684881905820f0c33d891f289e36e42188b4316821bdc17d87930612133456b424781c605fc5a393a9020a0d047c64049803e2d1402480e10fbe273465d82471ef60c9c271404982fe2d1c004858d089e06640f58d0929da0b04238851d289e2c4c6dc8b43009230845a041eb967e00243e3871f176601220ccc58d14c211dc34a94ec830b3f341948ef30e6a0d3c38a8099117105fe0bf8b41001229e4194880714ca202402489c51f1a395c6608105167e357473b417f801219a47248a7882fb1cd433187171c8a02ae38a904f28d5025e3388d4a80f7595426d4009803e2d1460a807b157e072c00f8b450012288461c8f47012e0fd40558b470fbe27344e7897910da332c097816b8d8e0acc058c607223e136a055c0091872025c1f2807b01622c04645818510461d5c0b5817d07ca02c45808c8b16320f64004844700f60ca440d801f01560dec1be8f1f05da092c0bf80e5178e39e20bfcc8b215a590c5f98661013248dc425416b812e0f940588b0119162c641ec8009088e01ec19480ab06fa05ac0bf90ac82d70f6419480e525be023c7aa81151cf205ac2dc8bc71259061661c809707ca02c45808c8b16320f64004844700f60ca440d860f1fbe02ac1be817f05f242b407192df02d639e478a808f0d822e6a0bfcd1f2c8505ae072843d25bd02ae1a6837501ca06c496f409780123d1c03d8abf0162209c41280ab012e2d1a055c1cb003e2d140048a210fbe4bb44e783cf10da10bc16b82b2812f072c00f8b45100e1f7c4e7886d085e10ac50582ad120e060c1e9407b81622c0419480091036007c5a2811f00f62bb4223816b100e0f64055875103824ec4b218ad70fba2c646d7809713862174a388c39077a3d1c64483851fbe2d042df92870f4e16ca055c01f168a02c40048a2116461f7c4e189cf187221b464486030c9a17fc5c0830e80d7061444c80a9019605fc03540a9815602a20c2c8a30d8e45c416f836482df1f442b6886882d72994004807b088e))) (q (q (ReplayFast.packedGroup 6 0x17b430a96c0827f006c020810198d216f44e4809f85aa19a479087d717e21af4768401b8082042c3ec81011e42042c030801b07da010464d8b37013e2b541848b6f143a000c4b78261035204fc55e969913922c4459089f50ebe31fc4308b3303d624544d5923f078a2a1a0f5ce97208e21fa09fcc9b166e042c0308b6f00060fb44b781a90612098440d93cb1d06245448989111a0623e44818c391b6240c45c38ca10cd208643ab88610d8a222447086dd010a2c4415293428197072c7c28be11afd027e00d809f0dbe19a407f87ad00121f5c1508e50813f0104220883f00c61b7c64d801b13924dc45e1809f0c1e3f843348bb51ba6394204fc0530dbe2cdc0858061183e25c461c8a811052000c3ab90fa8083006c085806100b2180404f80cb164207644e4804107922af459b8c1f12e625f4638886d246241245998bbf15a9032e09f86df013e016406586490da2042c306414183e2016209fc04100b204fc0ff8440827f19a413a40bb80b2180467e409fad32050402c860100362c84808804103fd006e04f80bb14ca042c00d813d8da2198444f401b813e326c05d80091476164404f801b017625b400483030216018409e86dd027e2aec435800307021b2c41f80631b5a2054569413f817601ea09ec591013e006c05d80090606174498385ed2d810406710802281131f54126401b9cca5a6405d8009107e018c04f859102163c846c4890f01ce0c0c64d826b00c22a744f88979034a06fc044848312da000c06286550832190494387d7071a042c7288101260e1b7c07f86c9027a04fc09c81bd04d2006c1f08352834b194c2f695f8827f037409a801b03790406b4c838d00aa48f43f2813f01ba0d049d440bb9e42027c33485910fae394428480bb020203fc15041018b222e640d240bb8a1219a4af58b830349027e05d810b0cd24a1c3eb8e510a1244dc04f40bb821627242c8806100120bbc001804101762efc36881010a5a016477b8cbf1f7225d44be895f10da375c0f540bb85de000c004856f021627242c880610262399441f80631b1221644f689ef11f2257c72783870176174c2f98a0505fa12ac2f792850df22a2a17ec2ef0006042c030885913da27cc43688f90cd227242c893710dba3012177c66913921644193848117690b562de86690a7a27da15bcc9b026e170470b42b3843203fca0542ad98d216f469342a18216258a13cc75913e904de64d8059054204dc371827918dd04de64d8059026e0a8609190f2826f5a5409b4279870204da138c10b00c2000c18e92db2062420cac3425d87da4a3c4f58c7113da257c4038d7901124dbca419231169509661aa8abd021601841e481d91afe40ec54e421d8df631bc75f87b7020907ae55985d315a904ae334829b06d2040cb66412988aa2182085c3f9021626ba08dc7d7017f1f5405f410b82361cc4085806902c2387c031877119be19a477281eb0256000c09483f9087107fe42481f18002032a085c11b021601a412341eb8236042c095873103d607c40ad824683e316f42c3807108ce11bc2219549217507ae0f887310236042c0f580751d7e07fc10e82478422377466f421d83d601d423592fc83ff02dc7c6866f09fe4e4a0f5c1f10e6216f408582950b0e3afc0f587d504221114a8841f182361c0c724415996ee161a08dc32902163f347c68c3507f2042c7e68f8d03e2046c09dc1050181046e2de810b1f9a04ec0ac800902563e34094829501ce046c0dc883d00c604ac0018e29138107c60858fcd1f1a02dc09d82951a3e0ebc7cb415985360a540ac93e5002615049128aa9076e3e3209dc10b1f9a04ec19481eb9f1a02dc1e0413b8b1216342e38d3b242d042e095810b07660ed40d98f8d0e6202dc68f813b03c716242c685c7242d05fe8b0858c8263032c02c410b8262042a09dce1f251504c6095800102b2107c1778c9d262a14042f4412b8d76042a094c5cb227d047645b84da8217032c1fc8058812b19c404a40e9865e3e343988112819717c400440c9a62a1e72063c3a90181030e4f6895f0bda560205fc66f0e12056c1df40a98cde32b203dc5ed001101b64b6958080cf07141fb842a809301845844045905e0662011c06316c9007e896807a801305fc5a3801f168a008c0228ad70fbe272c63c806716860c240248aed00da0ca485681f904ba08945a08dab00922bb40228ad700ce2d0c184801f168a1f7c4e58c7902fe2d1c011806d215a07e412e82251682030c00487c7167e590c6c386690efe1d2a036c0c3008a2b5c0248aed03fe019c5a18309003e2d143ef89cf10da270c5c8802302fe2d1c58091151d7a35841f380bf2b1a0864073842f157e2d040df86690efe459c53486c509b204ea024c067168601240854067818605fc10e404980922afc339801f168a011456b87df139e21b4061802302fe2d1c05f904916020f0c856964313fd012600f8b4501863c845a0832700922c8c3ef89cf10da270c5d289cb1776008c00487c90f8e0dfc6ca834d03f20f0c0368a2e808b030c011801f168a0124591817f168e00243e587c7144201141938f2122be0df4b3d8b4103f20d3459f83d90fb630b422f8b01138a272c4e784571cca33045dd88411686431c03383e507320fac1ba837301ce086471581e3018e2a3a033c01f168a030c0228f211682) (ReplayFast.packedGroup 6 0x243fd8b6307ca1c7c3e587c716a21f744e289c319822e4433e835f03f2086404a4017800209940518165002e08440b3829d0ce200f438e8ef3012e2e7c2839617083d00f6001800104ca028c0b2877100f61fe401e407b81460004132801702ce08440b2815f00f6589405d407b8146000413281650ee201ec00b81670ce208440af85d9016a02ec38f87050bc650a42a483a10f1a2d640fc8a2e817719c4b38921d00ea004cacc8fbe80f7000c01187f916c5005e0018001002e0994051815f1ad63d4401e40178bb2000413280a300f602d4284866f003a05940af87c70ff224a46b5871f1ea2345c05c89c5139633045dd867b089e11347d88483002e33dc14d96cd16b102e600189a0816b2d443fc81208147325c000826504222edc05a800104ca4c541eb850101462aa205ac00104ca084405a8711078206ec2f240b58bce00041328f4f155101ee0b2815f0a1219bcb12937f258601d427c801280f30a6c204828e80c73dfc23f404d80062d8c129878f15922cec00080090ade3dfc29287df138627342f985ef0bda2e9465d89791da600ac329848300c62d64622855b128e252444d8879009a37e2031c7751fed018600185f116c50166001803c8037000403d400b80020022001c01b02160184005805902460024401806300060c7405d8c9b00f20b7405a8b2715762ca4aab8a9718222c842e08ca515a650c4adc40b580360164091807a80f3006c02c8123001217b402c800b0036048c03180bb1936000c00487d915762ca4afc81cb016a02e40114063803601640918f0100f2006c02c81230016018c05ccfa314c9018e0918009021601840318615100617b455d8b2907da072c3f581a480f3042c030801b00b2048c004880314ca326c03c82dd2d2a5b5441f80631fbe3e244f68dbd0172039c6268219001217b47ff8b2719da2ca205cc9ed12be4aa43d6407980360e0477e8dc92d2901b67288f0709363b845f7405980b2171c02dcf9506090166005801b00b2326c02d8c690a8e087202dc10b00c20164732883f00c6200464d800b0036016c1c5806d064e0f347c680b91f1227c44bc86910036016402d800b1936399441f806d02160184031880107160f341938f8d01723e244f6895f0186014c3ac80792b5e2c54991842704320cc46ec8c35041e021c01f8db71d861f944cc81e281870e2c1e68e65107e018c64d8c810e0e0c6205cc60f1fc2548404fc1050b1901e63ac8f8913da27c48d78979183d01b6085806100c62004029801b00064d146c484ab189227b44f789f113e623e4727897910da0e1c538875900da118c60f406d82160184181861f0c42522c50e8abd1dc6032a02dc10b00c20164732883f00c6200464d800b0036256c001805b09560b2c5b9827905cd01660a08059013e01b408580610016006c03180790d0a315c21c8203000609743838008813f01b4085801b18da41741c581370df602e4098406d80b2002c00d8141109201b404f82ad026d027e0a0806300b2002c04f82590186000a04fc10b00c201640a0806300360764424800b00a601e45ce809f13d6240c63889ed11f20fb40618003197e0c746f586050c0e0aa450284e714e2257c24684630b461d8c3b280f910c1030e085806100b20504031801b03b22124005805300f22e7403686f1211225a47b785f10e3e0024a0d80870b1a1ee4a5e847a813f042c7d2806080f301640ec801b021601843fe800b12b6016e031810b1b12016a036c063021601843fe801b07160e0409b8d8903b2016e74c82708083165c70f400b9392002c7d18aac805b07245bf400b80165acc4e4802d14ca002c331801b065a0a5c03189c92d66042c0308c9b04d60104593875901fd010600596b3139200b403d400b8216018403188010036010483e96f10012185402d80031f4227b44f589ef12be36f448e8e4f00da326c13589c9013e03142ba85770ad23adc7588eb91432067c3ac82d31e1e3a2ca9f8ee3029a002c03c8100813f17b454b406d80c6006c83e80090c2a5bc41c680591a4e18042e285cb00d9016e00d907d00125bc40858cff028625b478080630c2a042c030880101863e22020c01b2d2a006c02089c913450106085801b00b6018c64d89c904d6048c0048fdf0081016e0858063071a006c67f82b704d6272409180090c2a01062f6914f164d006e08580410036016c3ab8669027a1b7c04f86d1071a376c4e48311107e19246c4806300120b0430a8fe713d6240c09f937300de037463b413f82160184001831d05120444b21839d286a0f0c0d6409f8082006c02d813d0dbe1d5c334914b0a8e027c09f81ff107e010400d805b027a1d5c334914b0a8e027c36f813f0c9207ac004413d8eae19a479b89f680b70104085813d00b503fe07f8b28820317bc552405b80360104080805a813f16f4634809e80b7010464d805b04d6006c81780530216018409f838b08821b7c5ed883f00063624031831d10020acc6e1413f8082326c00d8b290c9201ea02dc01b0082042c030813f00b6376cb4c8337107e018c32480090bda03fe58789f515a5016e00d8041193640bc029810b00c219a4126838b0dbe2f6c02d80ff0fae000c6c4806328160c6c400894e849b006c0208c9b205e04fc324800903fe20fc0f541ff803619240048041193640bc76581eb80c6)) (q (ReplayFast.packedGroup 6 0x1ee5dc80970536004c670807a80ef1cd43b786630e2a01e400080d5107a5b4403b840d08220ed41d3801303a2141429f84fb0b720bdc9a4819080ef1dbc06a883d2da21cd4331871500f2079c34c869d20ee1b9403b94f081ab1cd43b786630b4a2104067871500f200040048ce10c7a0a6c17582ed22c2070c6f4904f0f7e1b9c3ed89c3172217c45ac8e7d1cb9033e331876f0e6a1c5400080cf0a3614dc827850b0dca0e3a068c6e50002034428d8537071e142a068c5c30f7e0b9415c8313009e13bc278849f22c1033e06180790e6a1dbc420946a8187000c05dc001007902d613f86cf049d01ee282853f2cfe16e203cc7350fed00f67eb8b6280730004004860f19c23fac59d4017802e00243fd92e7007a049c70f841100f200e472b8b5080f319c43378161048d01a622793828073000c00b80090ff64b9c01e877f16b22d8c0938e1f08221d5c3e3803900d20cbc03c8af680d3005c09392e7007a387c2088f0b016a01ec03440b584220782034c3b9052a1c440344039800600e400b92e7007a1dfc00487fb16b22d8c0938e1f08221d5c3e3807998661df400b80090ff64b9c01e877f16b20bd459d849100f100e600b80090ff6049c57b832f007101ee00b92e7007a00243fd877f0ce61d5c2418cbd1776272c05c40798006005c00487fb16764b9c01e877f16b22d8c3ab8a350f921f1c30787db1cd230c44e18493098621ba01cc01700121fec973803d0efe2d640938e1f08222bdc03c8003002e4b9c00487fb15ee0f0c01e877f16b22d8c3b78d171c3e064c3ab8a3510064b843e487c7021204545648b3b017630c44e289cb1386273c6608bbb174a21b45ff8ff90d8e01fc01c88cf242a40cc11781c714ee4c3a034c01725ce00f40938e1f08221e1c1dd81b102ae3f5403a801700121fec973803d0efe2d64034961908ca113203cc0030eae0c5c5b140698006005c00487fb0ce64b9c01e877f16c61d5c60b8cbc807b005c0938069000601e405a860f002e00243fd803d16c6049c97387c904224a246708b3b0fb6270c5d2859f00f6039c57b80c1081a339c1a3837480f700243fd8b3b024e08443e4859f1b32039c56480c101aa299203cc0b5002e01e401e812725ce030c33780b700f618f4670829b0e32032e0bf8a6480f7000c00b80090ff62d8c093803d00f2030c33780b5167601ec30787c91b3d030e38b80990e2901ee05a81b50c86000c01e80b7002e049c10880e700121fec59d80b50c1e01ec5a8807916c64b9c04885410a7636e438c8b59076a0ebc41c87db0196030c57b40cb80060dd41bd824b1cd609b43df884c818700243fd89c3174a00ac2488031146a1f246cc8a4b1592533457040b58006005c00487fb00f22d8c09392e727ea2bdc0618669107a2d641f2840f0822004c3ee89c317222e9406783b50e3214fc05a80cb1675033e001801700121fec973812727ea2bdc061883d07ca2d8c3e587dd13862e441b080e70cde1f5401e80c1002e0024061866f020a17b47e240c3802e4b9c061883c819700243fd8a350f960d7c1b0822b045a03e4067802a8187000c00b80790e2a049c38b829b25ce104400984fb0a0a0bdc00487fb27ea2bdc5b1853f07620f9401e80990f9602d459d80bb13862e441b08baf01ce2b2406880c08177000c00487fb134102d63e585b901ce388a03dc01700f2198c0938717230e005c973883d002e049c194801725ce049c03c86630e2e0a6c67087150a82190c208803d01320eec1a78a6480f30cb400b812725ce01e403d840d014d01ee00b80090ff61c7c03c8af700f64b9c053c00320fd028e00195b480f7000c00b80090ff62d8c68b8b51024e4b9c97087cb0f8e0f942078411002614a43ee8d87012a272c4e181d71c9e2e44938836101462cec07c807b00fe29cc4678a0f0461028e001812725ce2134860407b80061f2c5b187dd13862e441b087c71b0e273c43692971396393c938809501f21b1c460910680f3000c39c8f51002e00243fd803d16c6049c973807b06aa0cbc20693f510721ebc05380b500f22fac02687db0706270c1ba8ba501ce028a05ac32f262a339c4ff841b030e0a6c1a6824b06fe2922053c01725ce049c9fa832f06aa19a47cf960d1d4e4c547aa407b80061cec39c801700121fec01e8b6325ce2bdc03d8669014e2b8494a92e5151a15542418c150432005c00487fb25ce1f2c5c88ba506be00ac1f28b3b13363c4a053c003002e00243fd812725ce1ce45a8871f16c61f1c12987dd059227141949315276233047e2867b0e921b640a5407b802e00243fd8af716a22d6403d8003002e00243fd8b630f1e4b843ee83ef07e2270c5d280a71d9a30c429987690d622692053c017024e4b9c1f280090ff608641ae80b50147496459d407b8006005c00487fb16c62d6457b8f5102e61c7c01e8a35024e4b9c3e587c700f61f7404a89c51396270c4e7822d045633045dd8b91174a21b433e867b06c24a5c07380a3081e10440098529014e2cec07c80f70251029e0b98a35094a0844053815b018229bc65b8b2c8147005c09392e7014602d6079883d0f663cb467040a380121fec59d852522b228d43e487c716762ffc26140958f962e5203dc003002e00243fd8af716c61f2c21a403d802e00243fd812725ce045c57b8fcd012e0cb40018017024e) (q (ReplayFast.packedGroup 6 0x2004413416182260dea085c0e30215000e0018aa682b7000c5ec415980060b3a019c0030065055e0018fd28087000c021415580061df20a8c0030f69053600190808297000ca964147800636d20a1c003297d0506001951a827f000cabe413d8006436209bc0030b9d04c600183908257000c56f4129800628c2093c0031095048e0018af4823b000c5ae41178006211a084c00316c5040e001884c81ff000c58d40df8006175206ac0031671034600185d6819f000c59540c380062b1a05fc0030dfd02ee0018b56816f000c5a740a980061c0204bc0030df901de102956c809b19a4496403d8006564a01cc001289e299401c8097017e513c03b876f0002002401e866f2be21c5422480c30be200049df80090f1e28d45ac80cb0152013437983dc807b00040048077289e00e404b82b50f1e394401e8109016e0384a338d8f03f21f6c4e289c319822e9405d40cbac3200ea05dc00101aa1634805844f184502de0008009289e01dc04b80390f1e00f408493bf0be2013600080090ade14940268ac90fb644a457b403d8006000401e800100120ad43ed89c5198232ac9df85f1015102d624880b51b9902a63ed89c3174a2fd42b789cf10da272c5dd8c79138a330400b8b5115c217cc2f7802b24b2195c2488b79015e24f447d81a32682296a04bc097289e2ab204bc0a906521dbc05f8097177201dc7c68105016e30d42c6847b2312485c290829b19c2004c41e854b076a16aa05bc0970b760c12054c1f100ee513c01c80a901761e3c05b8001001203443ef89c519820ad46558657139e21b44e18b9104a6005c5858af72be60c741af894b07aa08ac2b48a13165a23c4a2d81171efe4d0481f40b7800229947ca800106fa0c9c7c68113020a03041ba834d0366515a054c0bf289e1dbc00080a901220234a3780cf05361c5c38c87d50cde4a2405b80ca819f0004004944f0072033c001944f000229940548091017e1dbc046946f007201dc1938f8d186a04142dd858d0dfa1dca067c0030be2546a054c003007201dc3b78ce1107a02a40678013036e037c9ac86fc81bf1dbc670883d0152033c00981b7017e000406f814700e6146c72940df8ede20f46a38039017e1c5438c92c9125a0ae426787be819f000c01c80bf00ee1dbc24f853f0a721bf438c87bf05721dea054c76f19c220f405f80cf0152025c5dc8d470b72037c33795a7196659fc0e880ff0e32152c1d382950aba566a07fc0df0faa02fc3b785370e261efc9eb877a81bf02fc3b787152bfa037a054c76f19c220f40548155082d02a63b7883d007216e41b5836f0fae19c405440df8a6e1dea067c039289e01dc00186fd19c200042d785bb14c900e605f876f0002033c04b836900722ee4670941501fe4fd451191668073000ca278001007a1dbc06780bf1b72040c8d8916706d2025c33480df0db609249fa8219072613cca27801700ee000400481f1146a2d4459d852515c21f6c2b789c51396270c48e8c79174a177c28780390bde17cc0ce90d1023a0542081c0bf019e1dbc04b86691f6612741088bb481bf093c36140cf817e36e43b786690e2e0004067899f05da07b403981470aaa1b6c12483271769033e05f8db90cd218d48b340bf80021cec05f80cf04121ebc0818bbd133e2f5a067c0bf1ea205cc38f944f00ee005c000800901be033c09181090be22c2c5a88b3b0a4a2d64026856f0cae1f6c5e08ae1145e2de44e185ef064a2e948ac89428247000c000800900ee513c38f80bf01be3d44091803c81f703ec248885b1151048e06785f102e6005c5858b51167614945ac87db178215bc32b89c3145e2de45d281f9064a49648ac95330a2a039c4a1837f01ba2b84791818d06a5033e08485f116162cec2b780ce8213000c01e40df800602fc7a8871f289e01dc0008109024600f4000800901be17c45a88b59024e2f04227904c824f2c2c5968569019d037e000810d0fae036c53285bf01be3f62091c109017e1c7ca2780771cfa045e0008009022e17c4af9411780c2005c3ef89c5138627344e78b91197621b42f8802516162d445ac8af71a2609ec32b822b063a0404517410b8b1216342dd92c482133d44a2780010ce219bc084876f0e1201dca27800114ca16342c485bb242d042665b8a6481ff19a407f40bf817e3922080c94b0cba2eb42bb884f228902fe7a887390ce24c5405f403b80762cea05dc003289e02ea07fc12b1166004a079cce110663ca2068cf7d16a1033e00b8b5915ee0b445a840b5a1161da2050c6590cb612ba04cc8df109e0a949564079891a0a0203bc0b500f20a6c3b787350cc61c5403b84110026141466f4077800602d406780790ede1cd404b86630e2a026403b80d101421a7437286e700aa22e41a283d7069248e40c285ce81a31dbc39a86630e2a00048b085412811033e001876f0e6a02d43318077019e39142ea81591dc9033e05a93b5155902d6331876f0e6a1c5403c8001016a1b9434c855f014102d63b786630e6a1c5403b80b5209e033c03c946b108203443ed89c3174a03560008009277e15bc79e40d1800200242f8852480ef198c3b787350e2a00042d2884100ee03440489161209a2ab2068c76f0e6a01e4331871500f60004670883d01a24584adb40d18ede20f439a80790cc61c5403d80d10a7e539c6f194f12b6d) (ReplayFast.packedGroup 6 0x3fbc67885f31cd225844af82df039607143ad8e4f12ea09bc1d641d3864e2ea400c415b8092008c1f6880102b6035467289f310da35fc0618b6901c201244008ce513da3a5c05b858d089e462448f415b80460c9ca2d8f8d020a163406191891afe056cb2b40918e3a5704136404580de01140e94019812200620e9c32710324ea43a280e306a20d341be843e835739946dd8126833320649d492c52c59052600e8e512752038c1a8834d040a04c2085c24703a501be0a48e65008a049c08580e1023a39948b580d500de00341ef881105d203fc2c681b1001616345d4844f017600c48a98e4c80df519c40c871f275201bc00580e122d603542b78003023a02dc091812901fe15640cc81ab1ca21634219844f2312110c15f80bb0cae2e3c2468e670eb6130c46a41ab81c207046298217003a4ffa0ccc0ff001603848b580d50ade02dc19480d1038202ec0958657191d046e7c6810506a1042e0a48e65024e002c02281230192012408d810b00b716ec02d410b818603542b7800310d500de08580371f19046e00580491006048c1f381590186072c08e80ff0ab2046c1e1842b122624644818979056d046e0ac812327522064071871f0b1a113c34592c52312110c15f85890176037c3eb811b0c1e16e40cac7970356260208dc11d01fe1564329819912ea23e449b91e906bd03261ec83291a124ea43a180c901c604c46d4820502350526a2787370046052c10380e102463424a76881922d6056402482e90786035400188012426096c4f689eb13e603dc47c895f120621b41af8a7d073a10ac21481dd03920a8c0a48194840f513c0a580230e6e030c0918d0929da20640ac8049078620046bf89131222240c61c839f1a5a0514123800881a3516c070944f065203440e087f5181e02a410382168333047407f8559135a35c202fc73d03320eac006834900be08d2022c199008a038c3a994ed103211dc5c24237864e081411b43178ee24e6a188c0df0b110ba6238858e84fb049c7324237846e1e8c1bb827d036e0ba420e43038cae1d6c61241a7834e4d9217fc61710c10b161f782c485fb119c5fb42f9819e2c9454b8d8685ef39449b5808685e71f54338866f1f250bbe123871a85d7002413581b51d010b9e0af82e51f76059a172c24d0cde1c52143c4030eca08b414342e18cda396a16ec2472a2d06b6167824725a2002413581b503590b3e3348781059d0a6614c871485ab1c54afe8299848e01d20d6c013053206b2128c78b04a10b463ee8c291ae10b3e12b8714859b091c13542cb909e29da160c15f00110af60b3826685730dfc87242b78bb6194a0f1c37f1d6a078a15ac66508de1a5a0a4c0ff025203548bc85ef02910ace0b38008855b3d1c650886081cb0f6498e8c8b01ca0d341a8837d2c8505de36c817684970964127801283db06d40b641d384d654a400441b3885604560e481c5111d03461ec832918a5010679080390e3e010406880918826501c0468091064e002c3c3946f0fae19bc0898cad06f60bb498e871904da01c40b68819068e0302020c0391e420104068c1031ce5010638f801999c20c9c0058e7300323e3489181050226030435f85b903660b3420688310a7e05b403789bc803339cc193800b01a21e1470f8831256e135c08a837506fa0ce412582f9003a19c40f6871b04da01c40e9801900810346670883d059a4fd419391230fae19bc08985b90b66127c29f80d1057a26f40f180d318750a8692c8abc811319b4335832706fe576c9f48088853f17bc14f42978fc627344bc8d15038a1564896800b0bde273c43689c3174a272c727881b0056122415d8a6314e60b8499f401f8eba1d6c54786c7124a123c73b87250f22007a080c7dd138a252c2bb865d139e21b44e18b9119820d7c115884f02022f8c2f98a7682030d7c115929702010a3e2ac87990f3e0a5c245828f0c2e146414fc5f314ad0a5e2ac879f060254fc74e84c5097e145c4868d150c2e184c2f98056851f156432985ef005902263308088850b1b64193828506ee0dcc05e86610cd630247f442858cda09147554281847a3d7a13fc90905e6259a13cc25704d502863e680a0841f0df410741a9802e06a2139c7cf153d00de2dd803682ef429c0bb40bd86d602f2066c665019900662ec801884e317647ed41718bb205c2136c5d90a1505b62ec816c801317a4004426b8bc60022133c5e500110996aae800882cf059c004415d82ba0022130c5e10011057e0af800882cb0594004425d89fa002212cc6370011095e2838008849f18cc004424d8a120022123c501001102863e780a084771ffc21d4231887201620d4cc3f0211032e0658108807700ec084406d880606a201bc03700d908763ff826682ef041c0bb41ff8fb6033a0fbca33017507ae962877283cf4c2c05b4001800208ea05ec36f0179036e06d828483c70dfc27b41e191222a4a0ecc7ff0c55009e0138a6a819b394406641c7866a095a0e1c663113d06ee3308e8883631f5471641ad8cd25b320bdc38302f5058e1c48162834b1d0414f419d8cce07da0c6c66d17f5010e01c804282a719840a9417b821a0632027c04f0dc205ea0c6c23f27d20de43ea80db095250d40dd85b8830f17ac00441858fc212344e18ba5233a437c3b1876504e505ee11f8333219205ec8388ee882ff))))) (q (q (q (ReplayFast.packedGroup 6 0x436484810d043251a42dc41cf8bda033a0e2cc7d143906fe5908cc315f906c636d818a8357128c7b041a7885e4a94215415b971a056c03994ec8333091c293419783be08ba0cac75705c906467288daa806b159c01a418f94ae29dc3cd4171a832336c0db818e82db200476d415b971a0a62007c35f1296003c68082530151042e1f491b88203195c147875d0ab20404181810a827317bc26d4127975219a43bf800b03e624ac9b9871d00e214fc136410b822a17cc32984e705fd007e3ef89c3174a166c24889cf10da27344bc89c51982007c0d381c51a3504063918d6881bf0ccc5d44099849a0bf2046cba3024e1cdc40c804f2775017e6278014809f091c004804d85ce05943b840458db608e494d402d8706013a014c58d23120022006c04500520f7c1f0805f005a0384a2d804d0fc62714660800d064e2da41bf81f9011a039c04c8b331cfa163432a8f0881331f8c4e18ba524b2002a046c37506ee105460781cf04d204e2006c0450052003401681d3009a513ca2d87e313962eec4e183d9013204040468aeb07ce2bfa046cba50016184404683e7141a2b9c01882968133011401483c307b2003402f802d009a513c0e9945b0fc6273c43689c3172227144818cc100161434214842b01be28745888b3315d62cdc57f896f03923f74795830710060e7c1ce84db029e026206fc02907860114006805f005a074c026944f0fc6273c436842b08520f643a189c3174a2e44005850d07be07240e2802b01be40cc1808307021637dc2448b148217002ca2d87e313862e9401584830c2215bc4e28cc101c2051c22791890362247c15f8d5f1d35037e24196c92166520a046c00b0c2228445838ae515f6095414b404d80520034022802d28b6074c07083df07b20f0c06f832706fe1f7c4e189cf18722e944368e65024e01340ad83e5011a0dd407392590215056e633842b163e2cf40df803124b22d6c0738c091f69042e59e8fa515fd037e014800d005a0114a2d805f0a1a0f7c1ec83c31b123994093804d0fbe27144e189cf120630e45c88ba510da319c2148a3916a62be45868b3d063a065c401839d0ade17cc5bc82a3014101363a1824704d6002417181b50ee24fb2016c029001a00b4085800b01be472c02640df805200b4193800d040e00a400680df1f2a08d2085c10b005200340b891cb096e14341ec83c3008a1f7c4e289c3139a064448e8c39174a25e40b68e6502b6049c5868b3d0f1e0fa4ac5856f011a072c76982910ca5042e014800d02e211c41ec810b0b1905c6016802902e20654026c32707c20f648918f8d020a1f5c089804d01810656016817104fa0c9c014800d07be0f643eb874d048e19c47c6826b02260964125831729fa5502096c9c5138627344e78903187232ec4368025085210ac9ad91a5039607240968ab682e300a4006850d07b20f0c02280df046a07540b887df13862e9461c89c5123a06440b6819502b71ffc70683ed02b614cc7a08afe832b2c3458f8b3d07d21844015925922f212240f041919386273c61c886d1afa05b20b8c10b0b1105b655e8ab71d262b2a0adc3f707ea0fb44308aff12824aa4075823a82932d841f68b0681a312243118f3e81232d849478b36805b00a4006805f0a1a0f641e1804501a2002ca27802d2396052478881010fbe072c4e189cd139e2e9465d897910da0094218809115d615bc8488ed3053d05260a487df138627344e78b91174a32ec4368025085210ac18381cb038a07247d48ab5157a0a8455b80a11a9a15bc1ad880316f100b601483d901a2513c02283c3001a017c01681011e221f8c4e68cbb004a273c43689790016072c2188f95046a00841f883e715f63454309829e805b14347ca8235004205243f189cd197600944e7886d13862e444e58bbb18c610a4215903306020c1c0e581c5039200b47d4890d15722adc43d8303098a3f745618483216502660ee809882934864562409187ce0242080d559160d034601483d91b120f0c022810101a2362492041019cca049c014800d07b236241e18045048e09ac004860f036a051418b82890fbe273c43680d120e6327a037cacb00de2be2068d219159501be5868d63167900a6014946700dd024655b85d315fd00de32b880307ce0402014c04510324ea488a871f0e861cdc07181ab006e0c9c1a8834d1f1a07e41be964305921f8c4ff89c51396273c6608e4f10da00a404880d1145e2b045a68ad906b22c0a068cb55160a2b6c1ac8ac2812319c4005877f01210326136871c806f06ac9d480e310321c7c88a806f008a03240a48037060a1634010844f08ce39441a88ba903f203443f18a2515822ccc1618b4b138603c421140d198561a0a047c5f3004e0aac69e865103961e84562404d83da05b42dc808f009902363088615167901be88a81ab011a06640f7806e811b516c0a3911510321c7c39b80450356516c3f189c5198200a44e18ba50016113c04680d11cee2c5c5aa8b350c220a5a068cb15166600c45a5408da22a206496284432312034415f406f80164ea4071911503320324188858d0cde110c3eb81951faa02340e881710321011603783271cca01141e183d9001a017c408815b040f11c47c6809e83a70384174415b816e04a407f815b0016513c08e855903a60354001856f1e4202ec32b848d0062) (ReplayFast.packedGroup 6 0x408b41ef80022bda084c0010211040e000810283db000456441e180022cb20efc00116bd07560008b5883a300045b341cf80022c720e1c001167506d600b83a48367005c1d141af802e0e720d1c00107c5067e0008b50831b005c407418b80022b820c0c001161505fe396824282cb181c06e404f8e72013a0b0c24b02bf095c0c3415b802e1f744e18c3913962eec06289c52ca2195c6608c71029e273c436815b234a0fdcb298283034d056e00b86571dfe031406e807f07a223cc7e0414f802e1cb440782b10cf905363ee89c3187208742fe84da824f2e4461c83fd127e05fa08ac6251c2103ce07987ba82171c7c334876d0e2e1c5424b86d9209e48bc0c540fb802e0ff40328ca104be0a4a07ac6db0eee3a342518c13035e0a0412540f3a09e1c52077c5f70015039600b907481bb005c0c040358002005c5b38c391e9228d4a4680351675031600b87652ac9026e00b862f192a068c76f409584ce01360af8f510099023e00b87df13862e9461c8f5901dd022e135824d0579005e0008016805f19a401786e10946096462e407b84fe0ce4484401984960062020c80120da0194818831d07fa1212017c18d217207d43cb905b049a061a00cc27904ce059400940158ad23d4a006c07b0e2d00060008015001600340e74001800258a400c401d864e0df40454019802a002c2f6800d002a000439e80190072198c0058a1915d22ca459387db1396270c4e68e4f18c62e444bc8e4903862bf4aab8ebd2b72084c376802f033e2c3c22784bf0d4e0a3a00cc6630efe36e40a987170222459c224819080030054005800d012a005400585ed1cca00741938015103600340008df30fae3c847ca8041003219bc5938a2f10222e3406b8bd48003003400a80390fb6273c43689cb1c9e270c4e2800b003a000457e88030bde17cc5948e65064e085404d8ba9008200645938a97145e20445c6894b1c862aec16d808e81370074000800d15fa005401c87db1386002c4018215174a272c5dd89c5165228645908611005649647908b27152e4a0c5ff8491129603d419282ca803b0054005800d012a007400a800b001a17b401c800b14322ca45748afd0fb60c744e1803717222e945938ebd0efe19a410c91670d8a120c01586b51641007600a800b001a007404ac5ed1649007600e801b002900760068ae9001a00543ed89c3174a206c04a8df300390256684871f07b239940068015001617bc2f980390fb6273c43689c31722272c5dd8e4f138a33045948a190652026c70f80f3232620f400983e50a52097c4fe8b2705f20b4c13d8a87004d007668487450e3e0f649d4800d002a0ca40058b210c22366455d8a1f01ba42b40fc821705f200740934001864e005400683d9081a00040724067863a042c91f839f029e09da00ac067001a073c033800d0e1e019c13e8737001a1f7c2f689c3187200546848afc811b1f7c4e18c390bda07b2033c06704fa023433187371cca070c0f78f9080cf025405b827d018a3c8405d86570046045402483ed06aa1cdc006824102fe27cc4368819078635fc03380c3045a077c0bf89ed12be02ec40080cf025203540a685671c1e167c192832301f5031604a802304fa444c0248801016e081c05d865702b2048c0a5800d019e04a412a8827018a27b44f589f30ad615b447c890310da36c481883d50c0608ac42b88bb11c60214876839b051902560d9800d04fa02540f981b507ca1cdca76822d048e058439b94ed048e01cc08a815b27da0bb49cd41b596a61f6c4e7886d138a33045ad8115161a072413d8b5314721cdc3c7880729da14341238a5b1cee113c84284e4836709f404a81150366548c1f681151e422c141f2873703a2075440f8c31043253b4116824702b605863b881b50011056ea76824700e601c419382e502b64fb4338816105c5075619381150e6e331c3ab82e529da08d40388073048e056c9f6939b0ce20b8c176816083a30c9c1f288212b2e30c410c8f950fae096c1bd41b383c2074413e8095022a1cdc40387df138630e40ea89cf10da270c61c89cb177627146608b03142209ec11d905304d238c441586030ec6242c0d94269864e183c40e959719ea120c7ca87d70b72096e33781128477273c436827b1422270c61c8ca11e8e593443e41e184fa025408a87371e420784582422d8e6e08d20f0c7df138630e40eac23b1f49074613e8095022a1cdc0068afd100208ec64a41158e6e01340278de1065e4eec1dd83bf08160a54009807504ae0b0204ac27d0f1e0034403809514722cbc5a98af90fbe270c4e78b9110da081c5ad91131b122c3413d8db12b1a08ac0e485ff022907260e483c7085504560138a5b145d025613e91131b1200343c7820703c2201c12d87c70f9620045728b0314222c143ef90fd138a270c4e78095198230e4436822d2caa09ec0e8882b0c061d8c08a81d483a3187c31081d084b709f488987df138630e47d0825584fa090639b823b8c1e08d616694ec83ff09ec43f41e195d22c9c0ff83f3138a270c4e78c39172221b457e963510022a04ac6885907fe100429a80050d8e0782103c27d03e71cdc3b68669246e07be12394ec83db34b457441e1839623b40d3410d821a077e13f824a83ab242c2ce944283a73d1c4a5830d015e194c0e5824083a301fc08a88f3034d)) (q (ReplayFast.packedGroup 6 0xa3c018875703860cb433185a4816b002c6468286816302ac0ea809703be081c002800b033e1f6c4e289cb139a33047278c63177625e405881cf06063aa408040b18016519c14340ab83e2001204bc039000b025c0ea81d1052a00141a2405f83a2017c0c04005812e0014b148ce90281025e05580590156025c0fb80ab012e36240028673042e2c1c51680b0815702d41718005016a045c04b87dd138a270c6388c391b220b7c38f875701ba198c055871681bb001405a8117012e1f744e18c3905be1d5c4e28c711b221c7c37280dd0cc6125a06ecce9000902d600280b516b62c34b148af91b120c74a9e90fd15962f4c57140b5812e362408b80050fba270c61c81b103e9025eb14800480f7071450c4061819a39f2002c00500c206040e887dd138630e41588fa480c3001403d8b5b14722cf45868b530cae1f744e289cb138633046388bbb174a59549189269029e01846f98b2f042a182c5ff817f09b6267405a82c080c301ec586800516a62d6c3ee89c51982195c638814f24d259544e7886d13862e944e58bbb12060f2459e8a390be203f4303958b02fe136c452806121f24bb456590df28ce123458f4061916e195c1f4886310c2124c5ff8cef0b461f4453390ed00c101ee03d8b4b2a46085c3ef9523144a025c58140b1842e1f7404bc9c5139e025c638886d24d24d0404fc5190e5d01ee03d8a29160a568c1e487df242a09b44e189cf012e05fc61c886d04fa10a203dc7dd138630e432b89cb177627146608c71029e32ac06e807a812f0fb4b29407b8fba270c61c865713962eec4e28cc118e2053c655800515fe0c640b2406183ba06ca02dc3c90fba27144e189cf2ca618246388c3910da0f2c7d28e3f01ca333c2144005800a016c10381d5030207440cf81e10fb6270c4e78c3910da0ffc200833110c20a540ff405b800a1f744e28cc1195639fca4d82e3138a31c46c8872d138630e44e58bbb01ba0a8a002c59100b6001403085f10fba27146608cab13862e444e58bbb00f6025c5ad8af902422b8c7008657063a181430391051b8a2eb4273853307f5025e3ee89c5198232ac4e18b911872272c5dd809716962b642b08aee812f31c41e5809715e20b1c302860708020c7419a861f111d025e63883cb01b901ee3ee89c5198232ac4e18c3913962eec5828ae5161a2b3c581910504860592002c20703aa06040e8819f03de0a8432b831d025a1f744e289c3120630e45c88c6703ea09a42008065206201fc354800505e2239c45e8337010a0a94616406184a60d042f883c900b636243ee89c518e2516c934851900c1016e02d820703aa06040e8819f0cae1f744e289cb1386273c6608bbb187221b419980c5080221840c4807b03da35fcb2a863a80b717c40c487dd138a272c5dd89c3187227344bc807b016231c4934851907920c9c02d809700c20f941f691231f1a0164089809f03d6275a058ccc1195631c45828b0d16062adc06296512cd20cc419581cb14a21b1c058407b80f62da20c4c37d064e3e343eb9123020a0bcc089820f018206240d1434186822c145088b0d16061e3c0ad420982060822083c60b011f0c5c047402f820e00ba1a4c10301e50d1e0818e728457002c0ef81d5040e2a3c2f784e681db08ac787836301da2a3a1a2c21703bd061615881c303aa073c04d818481bb181c20080dc85eb1de4a0042b588161ea2143c5ed03c1074e3b6849680cf1c7c03340a58662070c15882e9014a08d48a694f903f217fc35181d284231b9c39a8d1f056a08420d8c75702f9055600984a708f903ee13b80fa8003000400540f3990643046a382f502a9019e3b6866906d21c54079904f0361005e00b806683a7005c0e941bf802e06fa096c017050d018600b812c801f005c007400180020182156c01705590d0e00b8c94868300049c8403d800200f2065c00101950cee00095f28077000401d4079802e01e2053c001014d028e00080a280c700040314005802e001207ec01701f90c3e00b830e839b00040e6406d802e01b219cc0011bf504be00b812e8233005c08c4215802e085219bc017086d021600b8084846300041184335802e498a199c0171dfd0cc600b8d9a865f005c344432b802e3d1a192c0172c990c8e00b9040863700046354319802e3b6a18bc01720510c4600b8d58861b005c786430580023bb20abc00102ad06a600081a8860700046a042ff80023dfa17ec0011de10be600b834285db00043a442e9800249ba173c0011ba90b8e00094948407000410142638002098a16fc01726d10556000815483ef00040fb42db80024482166c0171b850b2e0008396859300048e342c380020db2160c01714a50afe00b8c86856f005c6fa42b180025232155c00108f102e600080b8828700040a142a38002563a0a0c00102810a860009524853f0004adf4299802e312214bc001294d0a56000951e8527005c5274093802e024a052c00101490a4600b8a3e8507005c9ab42818002344a13fc017192509f600b897684f3005c9214277802e1012137c01716f109b600b89da84d3005c650425f800229b212dc01714b1096600b88be84af005c4a54255802e3e82121c0171e91090600b8ce48477005c6444235802e329a116c0171995085e00b8c3c840f000451a41f9802e208a0fac017104907ce00b839e822f) (ReplayFast.packedGroup 6 0x13c98a4025965e2c940ad8b26802f14840a3400f864e1b6c055823f2832336c6db8ded036e3eac04492c6800f02aca0c8cdb00a636dc8574005804a06041038005000e002c00b805b038601740e7800f03be1f8c4e189cf17222e944368f2103de0344140833b1ac6358410c81ed01f2017c0c58309247e08840ba83c50d8e04e202fc6d502a6084c1288315044d017600280170102001a00bc007001600940c08207000a1a840cf8f2103de0c7400781df0fba27144e589c3139e240c7278b91174a21b402d81c30ade0c8c10a865905020cec6b08219002e03dc8b383c7148e215c2418a7724e2189c79f405b801e00140758006801f00e4003c025030200140e8805b03be017c0e7800f00e60a84003924103a1001e0f781d1000e070c3f189c51386240c61c8b91256a46a40b6806520621aa403f88bd11ce0172003cc4f03de19840e880070fc62e4c2604073ac52003e012805b03be017c0e88181040e00140cf87dd138a270c4818c39172246a407e81ef05420c745408b8700ca40c413b82690eae1aa403f87ab117a233c473805d001e177450981dd0369017618e808503ba0a34153805d043d014e1be823f19b605ec0f48053046e044a02fc073004a017a039c025000a01cc0e8818101fa07bc6278115010d01ce01287dd13862e4461c81d10302001403981ef170e01943ab82190356021e42c81c280e7009402d81df033e1f740e889c3187206048d489cf10da272c7278207000a037c0c582951f4a0c248198269085e05d40cd88610d8e18ec53b8bc480b700940c087dd138630e400281d11f4a0ac430a806e80871ddc0bb80f5012d00960f8807300b61f7c01285f7008500960398091004a001438f805b0fbe270c61c80592c520b7c3ab82e5032101ee34094ac80e717c401280730e3e4844071858d08de1a5472880d880e70014012807300f611bc0c84083a13a06ba03dcb8b0b19016e01280050d9e02c44c5899f0515010e50c80e4804b17c40218025000a0ce433487d713ee093417540258086002c01287dd138a31c44e18c39188e00143348083011e021c03d805b161a2c1c57e8aff1606527cb34810680b71f744e28c7100b62d849188b5280b71f744e28c4700f631c493483c900b62d34a918b7c80b71c84594814900b5023e05482748107010c00580250fba271463889c318720014041817103ce0404043c00b00e6016414b81470eae097c23d4083859e020c005866900b227dc0ca82de810719a4a0c8cdb243e23d2021c043000a002c0378f210169010e002800b004a302436d8419008a010c36d876d0cd234dc79b8a8d05c25054728824b20b609942d981bd018204d404140458eda01147a8873b01c6163496292170886267c26f404580de1db433487150e2e0b948d88e51008a137c043823d0a9e267a037c76d0cd23c844fb81e91e6e093436d811117ad0096002806f004a020600586d30cc21dfc0d28f5723921b0c4cf84a1093a0322012c5f1000a01bc36981a50102009408a8f211b1204843ef80b3138a270c4e78c4718e230e45c8886d00f604b406b871f242205cc934808e81af001403786d30cc224e434c847308d2083403a80d702ba05cc060808f01ce35d2096c2e72b51023e002806f01020094586808f160d0486002806f0102054c38f8090822b1b4cb148dab005e3d72037c1f100dd03ae0818eca81231f7c4e28c711b2101be012809100de0452048c005094601bc33480fd004a016415187dd138630e45c884c104c501be090812d28ce03f46c480250fbe270c61c8b91012201bc9c48a1d01d504b600280fd1b1200947468c1301ce06e443281e70fba06ac4e289c3043231c45c883652d9248c45724121800a19a404c89f6811f2bf457f949f0506023a08ac0590c0206fa080cd910e420aaa07ecf210009039659780e515f903ae4e18ba5144e2adc572811515fd01ce3348073035903965138b2881bb093c8c740d9a41209b2058c66117b902ae11f837d0509009601c8024812f04c40dd4025800a1b640558025012e010e3ef89c518e2364438f89c3187202c44e7886d1b12045c002876d0f7a0bec7e74037878609b2012c0ab012e1f7c4e18c390162273465d80050102362405a9467008600941208036816b1f7c4e18c39016227146388117000a042c93440b1961a565c12a40ab822e001405587df138a31c46c8871f0db219a43b68c091f3e1ef453a83128157045c00286d90cd21db46048bbd0aaa3e7c122849d283a021c26884c90b15025e06c8004806f1f7c4e18b91187227146388b3d16662bac4b783cb0802181430383fd066a139c13488608063124444384d30445007e3f089c51386095c5c88ba5090d0016002800b01560a1c0558031000a025c0c081ed05fe07540ef87e3139e21b44e6897913862e944e58c631c9e081c005801f2c5207bc19d85d3084210ac0e481c3078a45dc115828f039d007e0558005012e06040ef81d5040e002c0cf801f03de0c7401b401f812e0014055810303aa002c00f8e730195007e0558005012e060401881ed03aa077c3f1800b033e17bc32b857b13862e944e58e4f040e12dc1a381c30ade4964308802b0be62fd42489091042a03ac00f884f031d00c604b8005001602ac10381d503be040c05880b5039e1f8c4e589c3139a393c6318ba512f2))) (q (q (ReplayFast.packedGroup 6 0x2e944e58bbb033e07bc0ef82070cae0b4c03c8259039e0c7c190946703c23f1c4438272801b00b400887dd00960184002871f033e01ac32a865703aa1dfc0068db880d7002401680110fba012ca2d81e10ad2077c0cf87250e46271462389c303de081c08f827904b20c7c2fc810e80c3270c61c801100ab07bc69681d08097004401687dd138630e40f7800b03a208ec1588009002200b43ee81df138630e400581d105fa085c0ea81f50eae273c43689cb1776067c797945b00d500b60088009000a00b402582b9019a01843ee89cb1c9e0b6c02a831b010a01c2030c011005a012c04481e10bda00b4008804b003a075400481df02c6073c3ee89cb1c9e2aac1298355001601840e881c301360cfa044c0090022077c5e98c8d031647b40e7404b80960234047404b8022067c01683550012077c08f800b03a201840e1808905d202e44e589c304fe393c63c8bbb18720c5c18c87ab10ea2334048818b05b60c24164823323da012a048c37f000a0ca41298087012208fc0428bcd02aa036a048c02d06aa0044004831b03aa38ac51781d7045d0186005837f001200440ef80050652427c484904b056a0c6c10d82d101ba073a016c061001200440ef8207000a067c04681e1005a01540e887dd0c52270c61c831703b21b1c2fc8a76811f0044143402d8022002404681e1033e077c103811f00160744016818b0fba0c244e589c318f230e418b808f03860ba418883190f561b1c43a8a772aa6117433c9644811f00443ee89cb1776002c1bf8005213e16dc047402d8022002c0e88009011a07840cf835503be081c129809103860ba405c89cb13862eec61c831106320c5c3d586c7119a29dcaa982ed0cea00b412c831b03aa065c715409180160dfc0088009000a0ca484f904b03aa0f940d4408d800a002402a801103a20d5408f800528b6519c00b818481130d540088009023e002c790946700b2516c0c2407180e248441b488651e9a004a02ac40d09ae387c053403787e6085a008c00513fa004200bc0891cf100462f88011002e0234004800b00b21f7c4e1826318720fcc14c40118be200140048103011a004401b809100b2005c8b1805500121f6c4e58e4f01610156004808d002e0dfc0028103002200dc15c809100aa313c055405580e211b42398055026e02fc91c8e7101a502c63008b2921de364a055c08d00120014081801100b20a641f2803701220ae438f8d2f019a0dfc80b82dd06f213e4aed4011881a004470584d71c6d024600293132cf6033415c8213078609b438f869d08da021c06940378012025400bc0050012023404880170fbe270c2f88c390016519c02c8299056e016c34984dd055e16a4101401781c202340028329006e5334a338d8f040a1c7c98a85f1002e091c0558198812302c40028c51262a0384a33858d08ee0242058c00518a24c540708c5f0be2163412380ab88d60aca046c0090206001404680f300b10236055945b011a02ca055c0b101560024002837f03c616dc05f40b3800a02ac0588061026644d4004800b00b21f744e18c39056e183c04540b1a8b602ac002832907122284109816321ca0f0c19e8d5f04da1c7c34e94f108da28f406940ab8be2516c004800b012b180416140098072002201bc005065200dc0e0405b8652198c0924009801200d672b8004801300240cf87dd1396270c4e78bbb10da016c01a806b83c2073c5c88c3903a2047c0e6832b011e0bf40f7824104d207d4035816f02d1023e002909f06aa074408f8094806b002402d81e1033e1f744e7886d1386074410380050726023c17e81ef006a05dc301830f0bfe0a7c13d890a811f002402d81e1033e1f744e6897913862e9461c89cb177627140e8878f000a023c0ea8287021a0c94052405b8012016c3ee89c31872074405582fd0482516c0e140ab81c21f744e18c3903a20014194837f16d229340f289090386396412040978bee17ec50c8ad3164a2c9c504832f029900262f8800881230384002832906fe2da46288a4d2c860f0c136871f0b1a46245bd400980120b8c03980090103017c1714009800a0204a2d81472312013400440818102519c17140818be20202047c6d90112023a040c05f0101023e17a80858816135a02dc08503a2016c1c4811f000a023c92083e505fa0fcc7b689670309023e04281d100b6023c17e9240810b17c402dc05b033e0744103811f000a0e4c04881cf0fc627144e189cf1982311c61c8b9110da0cac04282fd03de0d0c12081f504d20ac4035945b03c22e9c28c93410c06242c187408581221f8c4e58bbb03a2047c0028355010a02560c2810d03a902460e88005011e07bc3ef89c3187208ec3078094811f519c0f081d10f1e0014042901d03aa0ac43ed8343138a270c4e683f518722e944bc80a4810b0e2436d8f6d19b6022405e405b810a016c8c28073800a0174032c04d00c901763ed89c318720014026832900ba327465788b907ca328c20f8f75030e06dc3ab807280b70e24002832900b6482a042c005010a017c8c24087840a071a02fc005009a378402f408580b63142040c005009a0194002804d0652017464e8caf1172328c20f8187036e1c44039c713049a1c2c86582d480cb0a746178671262a1ce4177405f80ba001402688b907ca102c1a180130c1e057a02ec00500b7) (ReplayFast.packedGroup 6 0x27b438f8e9711f2519c2c681512312113c48f8b688057001400d801904a6012401183ed079202dc32b878f0056030c0e5802d0312035400182411ede181c4f889f30a321cb4273897910da23bc4a38653085a0c2c03e82d72676156a016c0050032006c061804907da048c0ac8e87270e245448885190e5a181c47c8c3909ce0f54156402b800a006400d8049004617c41f683c9016e519c07f860528b603540018241091a0afc7b7860713d60be43e8872d00f6240c0f940259b7e07e200dc005025100660028108802b0ca465788b91946099a009c6610d9e33a439a811703a5004612e826a80131cd4331924b0031001601a80150022078400d801503a200440f080090fbe270c61c801303be0c5c00289cf10da272c727819f040e0bfc19580930d8e0094015909f05f900ae18b809306562184217830710fd00960ef820706363b8c301818e80271e3c00280150022078400487df139e21b44e18c3903a20bfc2f6832b009a004c0ea802507ca22e498a83d7048e26fa012c1f51a6a0a4a009c01503a200440f080090fbe27344bc89c318720bfc116832b0bda273c4368ba513962eec4e28cc1033e081c00280c5014a1b1c47680130316180c2ff84db25e62742009c25300260bf40d34011804a00540cf80110062002c0ea865703be00240f687dd13862e944e58bbb18f227146608207000a17bc01d802d0386062c2b7802b0be649648488bf5092209bc057893c805b002c00481ed000a00ec0e1806b005900c60ea81df0fba270c61c89cb177600140e8831b042e33b40fc83e505fa0864158832901d20dea016c5d303dd004600283291752004400a803903a21e3c2bd819f0012075432b87dd1396270c4e68bbb187232ec4bc80c50666087444c8945005a062c0f682ff0c2a17cc03180471bf100b601c81d500221e3c0e88009000a1854633806305fa12dc01880ca804f19a4194820504724eb200ac015004b27f40024011800a004400f40218652392402892870cd6059c014401583e200543ed89c5138627344e78cc1187225e44368cab00120c1402c81cb065604bc116816b064a0c5c5aa4015802a008401280971831009601082e300be01ca010c005002a17c400fc329009e013498a8c9d2c86046a00ac021001617dc00f80210072002c1298009000a286455d8b2911922c9454b8b270fb617ec6c389c51396270c2fe8cc118e2393c5dd9675172206340a789b50786136c27380270d8e076c0c9825901da387c00a841b15d1008600f8095003e1f6c4e28cc11956094c002878f004a17dc0328021003e0202010c05d05c5004e194837d056a37840b08012803f00dc005802d003e094c0048005007200fc3ef89cb1386393c5d285fb0bfa00845608b4d16962ccc848828315562fd46fb402180121f7c4e28cc11956002c2fe85fb13862e945c889cb177631c40108657112e2b0c5aa8af121220a0c0504021801617f42fd8b91001219f40a7802709ce076c12c80610ade008455e8b3701da2cd201fc03906520df40438e7d081a19bc1ba80a7007e387a01bc02d003e00dc13683c30be20014004804b04620b2a025c32906fa021ca74834d05e6022c07182f71eaa01d42358fb10c8500de2f88010805b012c016800500620b2c02a8b4d169600dc5a94055800a007c01887dd138a3304655857b0be231c40c683c3000a1644129832900320154657829b0caa36bc38e807704c2022a030c7dd138a01a42c3405598e206340c18cc10cfa053cb2a80270d0215e40ed8256805b00142f8800c803f002401687270e521c845608a251696015459987db1396270c4e78bbb18722e445d2886d00c2002c2b7909117ea01ac577809d01e21a94248801f063e0c8411488870602477a035c78f000a0df473e8451081a195410c80a70eae1aaa030c72116961e3c9104055805a1c845a5878f000a00c402582cb006e3dca016c1f10059012e002803b80720d22016c5f1005900c6194837d010e39e4074866f05e60dd408280c6805b094c0088b55169a3dcc516815a80230014004832909aa013c026931500ea0eec07196aa801b0ca4027804d262a32bc00c4009806a002400881df001a062c01687dd139e21b40f789c31396393c02582db1d3e14bc61c83090eae01540e1806100624cd440d83ef07e229ca018c011005a00243ee89c51982270c61c89cf10da00340c5804b03be272c7278e9f05b61d5c297805503862e445dd819f03de081c1128be30076096c67781fb07e20c84018406183de08d40e84055802200240ef8309000a018402a8103218100ee4e88e770a2200ea030c1ef0016074417e864f0475012e008800d0316002401687dd139e21b44e58bbb033e07bc0ef87230e4a00ec1f282fd0146075432b81571b8900ee008800903be0c241038005072640cc0ba890a801b00440258287002201840e1800d00960e2400487dd139a25e44e58e4f03be081c00283292416519c98a803b039e143430885f305750186006804b04a60024008802d0fba273c43689cb1776393c4e189c5033e07bc0ef8207000a516c0f0856900c201ac0ea81031a8501ae6608657136a2f8c73b825904f2115c18f885f10a6231c1629297040101860258011005a1f744e18c3900a900360088005001a01844fe81d480c3012c00881c30ade002401687dd1386)) (q (ReplayFast.packedGroup 5 0xc00480050026037c013803d0012026400640038032001400480df005e004c02480031edd004e00780190012001438f872102a602da008c6a10013001400c8009019e03bc0078019000a004c00880bb00461d647de8e570091004e00c80050012033c0098019000a002406780ef000a006400480cf0bee001c004801500221c7c33182130d3a53c438a95170a92005400494f104d5005600280190012033c00a801381de001400780bb0026048c09582250046052c3ac830d105a07d200ac019000a00443318009019e1bb46428b6b0e3e11a4077800f0032001400886630176008c3ac8fbd19be0122004c007003200140098009027e016c00840098012004433180150032001407f81f1000a003c05d80130046052c3ac8fcb03e90056376847516d500260028019000e0044009800900b604fa004c00500221c7c33182130d3a113c64280ff17a6030c0048005001e00640e585590e4e1ca400981230176008c0a5875903ea27b44f889f3126e25e443684c71a9e436c7c2860700ad004eb148011800e006400281f10285003e00380050239001e002800700790026014800a800f00640f88009002600e4003400d800a052c011800d02ce0052006c01907864c54698860f00220af2003c0050032001c011800d018600240078123041603542f880430041003e7908008800f001400c8049004600340618009000e045c0859386800f00640028049001a030c004800702463c0c2f8806f01a9001e004837d000e003a006c039003217c400b800d003d005e00c8005001a005c091802300920fb41e481170012042c9348d3113b2000c2df8126802f001400c8049022e0034011811f00120d5409e810b1edd003600c80050712008c0049467022e003400b92fb28b6052c1e1800300ce34c2006c01928ce00242f88044801300e4002803d000a02ec015800d042204ac00480231caa048c0168615179e1d5c3e780248013003472b8005007a0014011804907da002406a800d017600c471f89ed13d636f46388903000a006400d83c90ce61e3c33187351c8a03fc69087cf24d20aa40f98179013d00c60068757005b045c0be4009801a0024015c019000a008c02483ed0792003405d86630e6a33a4b14812b024605640a88225059a23dc3ab89030105003600680298be20062006c00d000a00f2006c02b003e0014011802b001a035401480c30416048c0279315009500a60709467009a00a2006c0190be20034015c005003600640248023017602dc32b803d005604ac504832f005a030c88194b5122a3a5c16c402d8032001405b812b0092008c1f680e128b6035400182411ede) (q (ReplayFast.packedGroup 3 0x1284054400b8032003c0048005000e02dc00680030256004c1f28011081a04641e18411081e1dfc00586690222092438b8c9d067209c2009c0070012028c0064011801a001c1048008801b00244fe800f003200140248023016e000c09583ed07920462001c0050002000c72b80190be200240028019001e000c02483c9003a048c011801304a606347de89051ede277c4ec87610ebe068447c8c3912021aa403f88bd119e0102001c0190be200244fe80050046000c00c800f002200140ac8123009202dc009825324623ef44ef89d90ec23a5c47c8c3901f5000e004800319b650640db886500a605c2001c0050046) (ReplayFast.packedGroup 2 0x913fa0014000800f0032006c0028049000e000c09580230016048c0ac83fd07920c246eb806d052224544898911051223e4638890318724c6c6b0925b14fa09a413b80e70432051405681fd033a00cc06784331ca204ea005cf210011001e0048007000619a400680110026351c005916728da))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470952 : (runProg 6 (evenMask 217) (s2470952,get4 s2470952 0) p2470952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  intro h28 h32 h44 h46 h48 h52 h58 h59 h64 h90 h105 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470952 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3118 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z866 u26 26),Z3901,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1550,(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1745,(R Z2566 u58 58)⟩,⟨⟨Z500,Z3589,Z500,Z500⟩,⟨(R u32 Z1172 32),Z4081,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u117 Z1886 117),Z2699⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3776,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u90 Z1405 90),(R u46 Z2135 46),(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z35,Z3231,Z35,Z35⟩,⟨Z903,Z3921,Z903,Z903⟩,(R u32 Z1589 32),(R u48 Z2392 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3420,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4004,Z1057,Z1057⟩,Z1778,Z2594⟩,⟨⟨Z528,Z3629,Z528,Z528⟩,⟨(R u57 Z1232 57),Z4113,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1452,(R (R Z2194 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3292,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3942,Z935,Z935⟩,Z1661,(R Z2429 u112 112)⟩,⟨⟨(R Z417 u105 105),Z3488,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4025,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1821 u44 44),Z2636⟩,⟨⟨Z578,Z3663,Z578,Z578⟩,⟨(R u90 Z1301 90),Z4134,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u71 Z1999 71),(R u117 Z2786 117)⟩,⟨⟨(R u32 Z745 32),Z3854,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1480 u125 125),Z2257,Z2909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3327,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z3962,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1715,(R u121 Z2516 121)⟩,⟨⟨(R u90 Z463 90),Z3519,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u7 Z1130 7),Z4046,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1840,Z2683⟩,⟨⟨Z618,Z3721,Z618,Z618⟩,⟨(R (R Z1345 u28 28) u59 59),Z4164,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R Z2059 u112 112),Z2815⟩,⟨⟨(R u1 Z809 1),Z3877,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u90 Z1526 90),Z2317,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u46 Z3166 46),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z876 90),Z3905,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1571,(R u46 Z2346 46)⟩,⟨⟨(R u71 Z309 71),Z3384,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3988,Z1004,Z1004⟩,Z1751,Z2571⟩,⟨⟨Z506,Z3599,Z506,Z506⟩,⟨(R u32 Z1181 32),Z4087,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u117 Z1895 117),(R u117 Z2733 117)⟩,⟨⟨(R u70 Z667 70),Z3783,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1415 90),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3235 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3927,Z911,Z911⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2396⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4010,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z549 u44 44),Z3641,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4119,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1958,Z2768⟩,⟨⟨(R u71 Z714 71),Z3827,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,Z2203,Z2891⟩⟩,⟨⟨⟨Z162,(R (R Z3314 u96 96) u112 112),Z162,Z162⟩,⟨Z945,Z3946,Z945,Z945⟩,(R u65 Z1679 65),(R Z2433 u112 112)⟩,⟨⟨Z434,Z3496,Z434,Z434⟩,⟨(R u70 Z1102 70),Z4030,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,(R Z2644 u123 123)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,⟨(R u90 Z1312 90),Z4139,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u71 Z2004 71),Z2791⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3861,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1485 32),Z2264,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3335,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z3968,Z980,Z980⟩,Z1722,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z477,Z3528,Z477,Z477⟩,⟨(R u71 Z1144 71),Z4066,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,Z2687⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1350,(R u57 Z2070 57),(R Z2830 u53 53)⟩,⟨⟨(R u65 Z826 65),Z3881,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1536 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3199,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3911,Z884,Z884⟩,Z1576,(R u48 Z2383 48)⟩,⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3994,Z1035,Z1035⟩,Z1760,Z2580⟩,⟨⟨Z513,Z3614,Z513,Z513⟩,⟨Z1202,Z4103,Z1202,Z1202⟩,(R u6 Z1918 6),(R u117 Z2742 117)⟩,⟨⟨(R Z682 u110 110),Z3789,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1426 u96 96),Z2170,Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3246,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3933,Z921,Z921⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2408⟩,⟨⟨(R u1 Z383 1),Z3436,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4014,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1796,(R Z2620 u59 59)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3651,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u121 Z1257 121),Z4123,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1976 7),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3831,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1465,(R Z2218 u105 105),Z2897⟩⟩,⟨⟨⟨Z188,Z3318,Z188,Z188⟩,⟨Z950,Z3952,Z950,Z950⟩,Z1695,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z448,Z3506,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4036,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1830,Z2675⟩,⟨⟨(R Z601 u5 5),Z3707,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u90 Z1320 90) u122 122),Z4151,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u48 Z2019 48),Z2796⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3866,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1497 32),(R Z2271 u112 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3974,Z986,Z986⟩,Z1730,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z484,Z3547,Z484,Z484⟩,⟨(R u71 Z1152 71),Z4071,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,Z2691⟩,⟨⟨(R Z632 u69 69),Z3758,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1365,(R u57 Z2078 57),(R u117 Z2835 117)⟩,⟨⟨(R u65 Z834 65),Z3885,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1540 32),(R u48 (R u46 Z2332 46) 48),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3917,Z898,Z898⟩,(R Z1582 u96 96),(R u48 Z2387 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1043 117),Z3998,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1772,(R Z2589 u122 122)⟩,⟨⟨Z522,Z3618,Z522,Z522⟩,⟨(R Z1215 u96 96),Z4109,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u46 (R u6 Z1925 6) 46),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3816,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1443,Z2188,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3937,Z928,Z928⟩,(R u1 Z1650 1),Z2422⟩,⟨⟨(R u65 Z402 65),Z3443,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4020,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,Z2626⟩,⟨⟨Z574,Z3656,Z574,Z574⟩,⟨(R u90 Z1296 90),Z4129,(R u90 Z1296 90),(R u90 Z1296 90)⟩,(R u71 Z1991 71),(R u117 Z2782 117)⟩,⟨⟨(R u71 Z730 71),Z3837,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R (R Z2222 u105 105) u123 123),Z2905⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3322,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z3958,Z957,Z957⟩,Z1704,(R u57 Z2496 57)⟩,⟨⟨Z454,Z3512,Z454,Z454⟩,⟨(R u7 Z1122 7),Z4041,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1835,Z2679⟩,⟨⟨Z610,Z3713,Z610,Z610⟩,⟨Z1334,Z4156,Z1334,Z1334⟩,(R u48 Z2028 48),Z2811⟩,⟨⟨(R u1 Z798 1),Z3873,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u90 Z1514 90),Z2276,Z3052⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3359,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3978,Z992,Z992⟩,Z1741,Z2560⟩,⟨⟨Z493,Z3575,Z493,Z493⟩,⟨Z1158,Z4076,Z1158,Z1158⟩,Z1879,Z2695⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3762,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1373 u123 123),Z2086,Z2839⟩,⟨⟨Z845,Z3897,Z845,Z845⟩,Z1545,(R u46 Z2336 46),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3124 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3902,Z872,Z872⟩,Z1552,(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u71 Z302 71),Z3378,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z3985,Z1001,Z1001⟩,Z1746,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,⟨(R u32 Z1174 32),Z4083,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1889,(R u117 Z2727 117)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3778,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1409,(R (R Z2141 u44 44) u58 58),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3232 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3922,Z905,Z905⟩,(R u32 Z1595 32),Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3422,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4007,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,Z2606⟩,⟨⟨Z529,Z3632,Z529,Z529⟩,⟨(R u57 Z1234 57),Z4114,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨(R u7 Z703 7),Z3824,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1453,(R (R Z2195 u44 44) u59 59),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3295,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3943,Z937,Z937⟩,(R u65 Z1670 65),(R Z2430 u112 112)⟩,⟨⟨Z421,Z3489,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4026,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1823 u44 44) u52 52),(R Z2641 u123 123)⟩,⟨⟨Z579,Z3670,Z579,Z579⟩,⟨(R u90 Z1303 90),Z4136,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R u71 Z2000 71),(R u117 Z2787 117)⟩,⟨⟨(R u48 Z746 48),Z3858,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1481,Z2258,Z2910⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3965,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1718,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u90 Z466 90),Z3521,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨Z1132,Z4047,Z1132,Z1132⟩,Z1841,Z2684⟩,⟨⟨Z619,Z3722,Z619,Z619⟩,⟨(R (R Z1346 u28 28) u59 59),Z4165,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R Z2061 u112 112),Z2823⟩,⟨⟨Z814,Z3878,Z814,Z814⟩,(R Z1531 u96 96),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u46 Z3168 46),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3906,Z878,Z878⟩,Z1572,(R u46 Z2348 46)⟩,⟨⟨(R u71 Z310 71),Z3385,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1006,Z3991,Z1006,Z1006⟩,Z1752,Z2573⟩,⟨⟨Z507,Z3602,Z507,Z507⟩,⟨Z1186,Z4088,Z1186,Z1186⟩,(R Z1900 u69 69),(R u117 Z2736 117)⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1416 90),(R (R Z2167 u105 105) u122 122),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3928,Z913,Z913⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2398⟩,⟨⟨(R u1 Z376 1),Z3432,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4011,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1789,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3642,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4120,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u7 Z1965 7),Z2770⟩,⟨⟨(R u71 Z717 71),Z3828,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1459,Z2205,Z2892⟩⟩,⟨⟨⟨Z163,(R (R Z3315 u96 96) u112 112),Z163,Z163⟩,⟨Z947,Z3949,Z947,Z947⟩,(R u65 Z1682 65),(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R Z442 u26 26),Z3500,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u70 Z1103 70),Z4031,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1827,(R Z2645 u123 123)⟩,⟨⟨Z593,Z3699,Z593,Z593⟩,⟨(R (R u90 Z1317 90) u122 122),Z4147,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z2005,Z2792⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3862,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1490,Z2265,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3337,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z3971,Z981,Z981⟩,Z1724,(R u121 Z2528 121)⟩,⟨⟨Z478,Z3540,Z478,Z478⟩,⟨(R u71 Z1146 71),Z4067,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,Z2688⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,(R u57 Z2072 57),(R Z2832 u53 53)⟩,⟨⟨(R u65 Z828 65),Z3882,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1537 32),(R (R Z2328 u105 105) u125 125),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z886 90),Z3912,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1578,(R u48 Z2384 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3401,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1037 117),Z3995,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1763,Z2583⟩,⟨⟨Z516,Z3615,Z516,Z516⟩,⟨(R Z1210 u96 96),Z4104,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u46 (R u6 Z1920 6) 46),(R u117 Z2745 117)⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,Z1428,Z2181,Z2863⟩⟩,⟨⟨⟨Z88,Z3247,Z88,Z88⟩,⟨Z924,Z3934,Z924,Z924⟩,Z1640,Z2419⟩,⟨⟨Z391,Z3437,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4015,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1797,Z2621⟩,⟨⟨Z557,Z3652,Z557,Z557⟩,⟨(R u121 Z1258 121),Z4125,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1977 7),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z726 71),Z3832,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,(R (R Z2219 u105 105) u123 123),Z2900⟩⟩,⟨⟨⟨Z189,Z3319,Z189,Z189⟩,⟨Z951,Z3955,Z951,Z951⟩,Z1696,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u90 Z450 90),Z3508,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1116 7),Z4037,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1831,Z2676⟩,⟨⟨(R Z602 u5 5),Z3708,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u90 Z1321 90) u122 122),Z4152,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u48 Z2022 48),Z2797⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3867,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1506 u26 26),(R Z2272 u112 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z3975,Z987,Z987⟩,Z1731,Z2541⟩,⟨⟨Z486,Z3550,Z486,Z486⟩,⟨(R u71 Z1153 71),Z4073,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,Z2692⟩,⟨⟨Z633,Z3759,Z633,Z633⟩,(R Z1370 u123 123),(R u57 Z2080 57),(R u117 Z2836 117)⟩,⟨⟨(R u65 Z835 65),Z3886,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1541 32),(R u48 (R u46 Z2333 46) 48),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z3918,Z899,Z899⟩,(R Z1583 u96 96),(R u48 Z2388 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1045 117),Z4001,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1774,(R Z2591 u122 122)⟩,⟨⟨Z525,Z3619,Z525,Z525⟩,⟨Z1216,Z4110,Z1216,Z1216⟩,(R u70 Z1935 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3817,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1449,(R (R Z2191 u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3938,Z929,Z929⟩,(R u1 Z1653 1),Z2424⟩,⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4021,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1803,Z2627⟩,⟨⟨Z575,Z3658,Z575,Z575⟩,⟨(R u90 Z1297 90),Z4130,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R u71 Z1993 71),(R u117 Z2783 117)⟩,⟨⟨(R u71 Z732 71),Z3839,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2251,Z2906⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3323,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z3959,Z963,Z963⟩,Z1705,(R u57 Z2497 57)⟩,⟨⟨(R u90 Z457 90),Z3514,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u7 Z1126 7),Z4042,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1836,Z2680⟩,⟨⟨Z612,Z3716,Z612,Z612⟩,⟨Z1336,Z4157,Z1336,Z1336⟩,Z2034,Z2812⟩,⟨⟨(R u1 Z800 1),Z3874,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,(R u46 Z2280 46),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3372,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3979,Z993,Z993⟩,Z1742,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z495,Z3577,Z495,Z495⟩,⟨Z1163,Z4078,Z1163,Z1163⟩,(R u117 Z1881 117),Z2696⟩,⟨⟨(R u6 Z647 6),Z3763,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1374 u123 123),Z2117,Z2840⟩,⟨⟨Z849,Z3898,Z849,Z849⟩,Z1546,(R u46 Z2337 46),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3129 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z873 90),Z3903,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1553,(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨(R u71 Z303 71),Z3380,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z3986,Z1002,Z1002⟩,Z1748,Z2568⟩,⟨⟨Z503,Z3596,Z503,Z503⟩,⟨Z1176,Z4084,Z1176,Z1176⟩,(R u117 Z1890 117),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z661 70),Z3780,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1410,Z2158,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3925,Z907,Z907⟩,(R u32 Z1601 32),Z2394⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4008,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,Z2610⟩,⟨⟨Z532,Z3633,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4116,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1950 70),Z2766⟩,⟨⟨(R u7 Z704 7),Z3825,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1454,(R Z2196 u59 59),Z2887⟩⟩,⟨⟨⟨Z141,Z3301,Z141,Z141⟩,⟨Z939,Z3944,Z939,Z939⟩,(R u65 Z1673 65),(R Z2431 u112 112)⟩,⟨⟨Z425,Z3491,Z425,Z425⟩,⟨(R u70 Z1099 70),Z4028,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1824 u44 44) u52 52),(R Z2642 u123 123)⟩,⟨⟨Z580,Z3689,Z580,Z580⟩,⟨(R u90 Z1306 90),Z4137,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u71 Z2002 71),(R u117 Z2788 117)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3859,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1483 32),Z2259,Z2911⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3331,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3966,Z978,Z978⟩,Z1720,(R u121 Z2522 121)⟩,⟨⟨Z469,Z3522,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4063,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1842,Z2685⟩,⟨⟨Z622,Z3724,Z622,Z622⟩,⟨(R (R Z1347 u28 28) u59 59),Z4166,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R Z2062 u112 112),Z2824⟩,⟨⟨(R u65 Z821 65),Z3879,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u46 Z3178 46),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z880 90),Z3909,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1573,(R u46 Z2354 46)⟩,⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3992,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1754,Z2577⟩,⟨⟨Z510,Z3611,Z510,Z510⟩,⟨Z1193,Z4089,Z1193,Z1193⟩,Z1905,(R u117 Z2738 117)⟩,⟨⟨(R u70 Z673 70),Z3786,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1417 90),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3237 u59 59),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3931,Z916,Z916⟩,(R (R u32 Z1611 32) u64 64),Z2399⟩,⟨⟨(R u1 Z379 1),Z3433,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4012,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1794,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3644,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4121,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u7 Z1967 7),Z2771⟩,⟨⟨(R u71 Z720 71),Z3829,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,Z2214,Z2894⟩⟩,⟨⟨⟨Z164,(R (R Z3316 u96 96) u112 112),Z164,Z164⟩,⟨Z948,Z3950,Z948,Z948⟩,(R Z1687 u105 105),(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R Z446 u26 26),Z3501,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,Z1828,(R Z2646 u123 123)⟩,⟨⟨Z596,Z3703,Z596,Z596⟩,⟨(R (R u90 Z1318 90) u122 122),Z4149,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z2011,Z2793⟩,⟨⟨Z766,Z3863,Z766,Z766⟩,Z1491,Z2269,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3339,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z982,Z3972,Z982,Z982⟩,Z1725,(R u121 Z2529 121)⟩,⟨⟨Z480,Z3545,Z480,Z480⟩,⟨(R u71 Z1148 71),Z4068,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1849,Z2689⟩,⟨⟨(R Z630 u69 69),Z3752,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1356,(R u57 Z2074 57),(R u117 Z2833 117)⟩,⟨⟨(R u65 Z830 65),Z3883,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),(R u48 (R u46 Z2330 46) 48),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3206 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z889 90),Z3915,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1579,(R u48 Z2385 48)⟩,⟨⟨Z315,Z3405,Z315,Z315⟩,⟨(R u117 Z1039 117),Z3996,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1768,Z2586⟩,⟨⟨Z519,Z3616,Z519,Z519⟩,⟨(R Z1213 u96 96),Z4106,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u46 (R u6 Z1923 6) 46),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3792,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1429,Z2183,Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3257,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3935,Z925,Z925⟩,(R u1 Z1644 1),Z2420⟩,⟨⟨(R u65 Z396 65),Z3439,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4017,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1798,Z2623⟩,⟨⟨Z566,Z3653,Z566,Z566⟩,⟨(R u121 Z1260 121),Z4126,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1978 7),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z727 71),Z3833,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,(R (R Z2220 u105 105) u123 123),Z2902⟩⟩,⟨⟨⟨Z190,Z3320,Z190,Z190⟩,⟨Z952,Z3956,Z952,Z952⟩,Z1699,Z2488⟩,⟨⟨Z451,Z3509,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4038,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1833,Z2677⟩,⟨⟨Z607,Z3710,Z607,Z607⟩,⟨Z1322,Z4154,Z1322,Z1322⟩,Z2023,Z2805⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,(R u90 Z1512 90),(R Z2274 u112 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3353,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z3976,Z988,Z988⟩,Z1733,Z2547⟩,⟨⟨Z487,Z3572,Z487,Z487⟩,⟨(R u71 Z1155 71),Z4074,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1875 u5 5) u53 53),Z2693⟩,⟨⟨(R u6 Z635 6),Z3760,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2837⟩,⟨⟨(R u65 Z837 65),Z3895,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1543 32),(R u46 Z2334 46),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3225,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3919,Z900,Z900⟩,(R Z1584 u96 96),(R u48 Z2389 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1048 117),Z4002,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1775,(R Z2592 u122 122)⟩,⟨⟨Z526,Z3620,Z526,Z526⟩,⟨(R u57 Z1229 57),Z4111,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3820,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1450,(R Z2192 u44 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3940,Z931,Z931⟩,(R u1 Z1655 1),Z2425⟩,⟨⟨(R u65 Z408 65),Z3446,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4022,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1812,Z2630⟩,⟨⟨Z576,Z3660,Z576,Z576⟩,⟨(R u90 Z1298 90),Z4131,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R u71 Z1994 71),(R u117 Z2784 117)⟩,⟨⟨Z735,Z3840,Z735,Z735⟩,(R Z1478 u125 125),Z2252,Z2907⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3324,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z3960,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1707,(R u57 Z2502 57)⟩,⟨⟨(R u90 Z459 90),Z3515,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u7 Z1127 7),Z4044,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,Z2681⟩,⟨⟨Z613,Z3718,Z613,Z613⟩,⟨Z1339,Z4162,Z1339,Z1339⟩,Z2040,Z2813⟩,⟨⟨(R u1 Z804 1),Z3875,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2289,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3980,Z998,Z998⟩,Z1743,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z496,Z3578,Z496,Z496⟩,⟨(R u32 Z1168 32),Z4079,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1883,Z2697⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3764,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u90 Z1403 90),(R u46 Z2122 46),Z2841⟩,⟨⟨Z852,Z3899,Z852,Z852⟩,Z1547,(R u46 Z2339 46),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3158,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3904,Z875,Z875⟩,Z1560,(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨(R u71 Z308 71),Z3382,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3987,Z1003,Z1003⟩,Z1749,Z2570⟩,⟨⟨Z504,Z3598,Z504,Z504⟩,⟨(R u32 Z1178 32),Z4086,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u117 Z1892 117),(R u117 Z2732 117)⟩,⟨⟨(R u70 Z664 70),Z3782,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1411,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z3926,Z909,Z909⟩,(R u32 (R Z1608 u28 28) 32),Z2395⟩,⟨⟨Z368,Z3425,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4009,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,Z2613⟩,⟨⟨(R Z548 u28 28),Z3635,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4117,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R Z1952 u110 110),Z2767⟩,⟨⟨(R u7 Z706 7),Z3826,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,Z2201,Z2890⟩⟩,⟨⟨⟨Z161,(R (R Z3313 u96 96) u112 112),Z161,Z161⟩,⟨Z942,Z3945,Z942,Z942⟩,(R u65 Z1676 65),(R Z2432 u112 112)⟩,⟨⟨Z428,Z3495,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1825 u44 44) u52 52),Z2643⟩,⟨⟨Z586,Z3690,Z586,Z586⟩,⟨(R u90 Z1307 90),Z4138,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u71 Z2003 71),Z2790⟩,⟨⟨(R u32 Z751 32),Z3860,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1484 32),Z2263,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3333,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z3967,Z979,Z979⟩,Z1721,(R u121 Z2523 121)⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4065,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1846,Z2686⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,⟨(R Z1348 u59 59),Z4167,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2067 57),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z824 65),Z3880,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1535 32),(R (R Z2326 u110 110) u125 125),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3180 u58 58) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z882 90),Z3910,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1575,Z2382⟩,⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1034 117),Z3993,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1757,Z2579⟩,⟨⟨Z512,Z3613,Z512,Z512⟩,⟨Z1196,Z4102,Z1196,Z1196⟩,(R u6 Z1915 6),(R u117 Z2739 117)⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,(R (R Z2169 u110 110) u122 122),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3245,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3932,Z919,Z919⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2401⟩,⟨⟨(R u1 Z382 1),Z3434,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4013,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1795,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3645,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u121 Z1255 121),Z4122,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1968 7),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R (R Z2217 u105 105) u123 123),Z2896⟩⟩,⟨⟨⟨Z187,Z3317,Z187,Z187⟩,⟨Z949,Z3951,Z949,Z949⟩,Z1693,(R u48 Z2444 48)⟩,⟨⟨(R Z447 u26 26),Z3505,(R Z447 u26 26),(R Z447 u26 26)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1829,Z2674⟩,⟨⟨Z599,Z3706,Z599,Z599⟩,⟨(R (R u90 Z1319 90) u122 122),Z4150,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R u48 Z2016 48),Z2794⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3864,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1496 32),(R Z2270 u112 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z3973,Z985,Z985⟩,Z1727,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z481,Z3546,Z481,Z481⟩,⟨(R u71 Z1150 71),Z4070,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1850,Z2690⟩,⟨⟨(R Z631 u69 69),Z3756,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1360,(R u57 Z2076 57),(R u117 Z2834 117)⟩,⟨⟨(R u65 Z832 65),Z3884,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1539 32),(R u48 (R u46 Z2331 46) 48),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3916,Z894,Z894⟩,(R Z1581 u96 96),(R u48 Z2386 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3410,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,Z1769,(R Z2588 u122 122)⟩,⟨⟨Z521,Z3617,Z521,Z521⟩,⟨(R Z1214 u96 96),Z4107,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1924 6),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3811,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1437,Z2185,Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3936,Z926,Z926⟩,(R u1 Z1649 1),Z2421⟩,⟨⟨(R u65 Z399 65),Z3441,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z4018,Z1079,Z1079⟩,Z1799,Z2624⟩,⟨⟨Z568,Z3654,Z568,Z568⟩,⟨(R u121 Z1261 121),Z4128,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1988 71),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z729 71),Z3835,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,(R Z2221 u123 123),Z2903⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3321,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3957,Z954,Z954⟩,Z1701,(R u57 Z2490 57)⟩,⟨⟨(R u90 Z453 90),Z3510,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u7 Z1120 7),Z4039,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1834,Z2678⟩,⟨⟨Z609,Z3712,Z609,Z609⟩,⟨Z1333,Z4155,Z1333,Z1333⟩,(R u48 Z2025 48),Z2806⟩,⟨⟨(R u1 Z795 1),Z3871,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1513 90),(R Z2275 u112 112),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3357,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z3977,Z991,Z991⟩,Z1736,Z2551⟩,⟨⟨Z490,Z3574,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4075,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1876 u5 5) u53 53),Z2694⟩,⟨⟨(R u6 Z641 6),Z3761,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2838⟩,⟨⟨Z840,Z3896,Z840,Z840⟩,(R u32 Z1544 32),(R u46 Z2335 46),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3226,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3920,Z902,Z902⟩,(R Z1585 u96 96),(R u48 Z2390 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4003,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,(R Z2593 u122 122)⟩,⟨⟨Z527,Z3623,Z527,Z527⟩,⟨(R u57 Z1231 57),Z4112,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨(R u7 Z700 7),Z3821,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1451,(R (R Z2193 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3291,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3941,Z933,Z933⟩,(R u1 Z1656 1),Z2427⟩,⟨⟨(R u65 Z411 65),Z3479,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4023,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1820 u44 44) u52 52),Z2633⟩,⟨⟨Z577,Z3661,Z577,Z577⟩,⟨(R u90 Z1300 90),Z4133,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u71 Z1997 71),(R u117 Z2785 117)⟩,⟨⟨Z739,Z3841,Z739,Z739⟩,(R Z1479 u125 125),Z2253,Z2908⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3325,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z3961,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1710,(R u57 Z2503 57)⟩,⟨⟨Z460,Z3517,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4045,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,Z2682⟩,⟨⟨Z616,Z3719,Z616,Z616⟩,⟨(R (R Z1344 u28 28) u59 59),Z4163,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z2049,Z2814⟩,⟨⟨(R u1 Z806 1),Z3876,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u90 Z1525 90),Z2302,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3981,Z999,Z999⟩,Z1744,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z498,Z3579,Z498,Z498⟩,⟨Z1170,Z4080,Z1170,Z1170⟩,(R u117 Z1884 117),Z2698⟩,⟨⟨(R u6 Z650 6),Z3775,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1404 90),Z2126,(R u117 Z2843 117)⟩,⟨⟨Z858,Z3900,Z858,Z858⟩,Z1549,(R u48 (R u46 Z2340 46) 48),(R u57 Z3117 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470952 ok2470952)
