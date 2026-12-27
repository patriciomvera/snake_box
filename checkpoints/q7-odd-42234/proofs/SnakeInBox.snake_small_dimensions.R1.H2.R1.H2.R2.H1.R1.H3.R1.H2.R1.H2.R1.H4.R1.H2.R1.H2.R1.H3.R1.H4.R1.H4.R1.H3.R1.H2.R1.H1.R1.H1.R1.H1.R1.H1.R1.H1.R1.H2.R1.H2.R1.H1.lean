import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2429178 : Store4 := (node (node (node (node (node (lf 286739) (lf 1053944579064430763) (lf 1663051) (lf 131407411962059)) (node (lf 954862087519273109) (lf 12550824083) (lf 6107586579) (lf 3350935)) (node (lf 10537361557) (lf 105016045559963) (lf 51133398294605) (lf 100065759117336)) (node (lf 125906229502117) (lf 1613893) (lf 15772442787) (lf 128658296356966))) (node (node (lf 13423149193) (lf 15906250925) (lf 5436448837) (lf 130307900350669)) (node (lf 118209782161559) (lf 846776247694688404) (lf 120960776315028) (lf 3293455)) (node (lf 6375596055) (lf 4094074925) (lf 1826911) (lf 1376296)) (node (lf 96218610196643) (lf 125907840344261) (lf 130307497435301) (lf 96218610196643))) (node (node (lf 3422740499) (lf 11745452199) (lf 5436465223) (lf 131407411994799)) (node (lf 101715094462613) (lf 9076653869361651826838) (lf 999917878962077846) (lf 3227943)) (node (lf 1319065) (lf 4228309023) (lf 1004422578034032798) (lf 128655075131446)) (node (lf 252227970163589156) (lf 12027664488512367419458) (lf 131407277777063) (lf 252227970163589156))) (node (node (lf 46732801187861) (lf 3959857203) (lf 16040845519) (lf 135805122822326)) (node (lf 102815008776339) (lf 101717107974297) (lf 1794139) (lf 3211601)) (node (lf 55528088969251) (lf 1548465) (lf 7181475939) (lf 117661971955796)) (node (lf 8560118009301034123400) (lf 1646665) (lf 128108474212521) (lf 8560118009301034123400)))) (node (node (node (lf 1335443) (lf 4094009387) (lf 120410282221763) (lf 1071986469458690218)) (node (lf 30238650343447) (lf 33538661834773) (lf 46734814781461) (lf 3293449)) (node (lf 12684861589) (lf 105015911211163) (lf 6241869853) (lf 119856968712216)) (node (lf 1026919682631049378) (lf 55530505183301) (lf 59930162520101) (lf 1026919682631049378))) (node (node (lf 1679533) (lf 8707709976289488486564) (lf 7315628109) (lf 130307833036972)) (node (lf 118209782210711) (lf 34638307581975) (lf 52232641470535) (lf 3227927)) (node (lf 10671579287) (lf 12685107373) (lf 6376087631) (lf 116560312827956)) (node (lf 127005338443943) (lf 1026932878649893058) (lf 1062975421309026468) (lf 127005338443943))) (node (node (lf 12013707411) (lf 16040452263) (lf 6375989319) (lf 131407076245678)) (node (lf 6789122479188201341064) (lf 31339772813337) (lf 1108007568553853078) (lf 3178801)) (node (lf 2886000675) (lf 12819325087) (lf 1827033) (lf 117660227125306)) (node (lf 97318121824421) (lf 118211393167559) (lf 135805726941383) (lf 97318121824421))) (node (node (lf 99516071190675) (lf 3691405347) (lf 14027448525) (lf 753724)) (node (lf 837756402579759250) (lf 12416622761) (lf 423388948615217178) (lf 3342685)) (node (lf 55528894308389) (lf 855787295642878112) (lf 6913024067) (lf 128657088397396)) (node (lf 10994736874783114616866) (lf 43985364615176) (lf 128108407095464) (lf 10994736874783114616866)))) (node (node (node (lf 1122313) (lf 7315234853) (lf 129206509461699) (lf 1941613)) (node (lf 47832447049751) (lf 270246767524986900) (lf 46734747664404) (lf 3244301)) (node (lf 1302559) (lf 846779546229620890) (lf 14832853205) (lf 1245208)) (node (lf 56627600613411) (lf 11953940561512800755778) (lf 55531914428452) (lf 56627600613411))) (node (node (lf 1695903) (lf 3154468903) (lf 15906480331) (lf 7449960551)) (node (lf 963870386419851410) (lf 279253966913847318) (lf 47834259308566) (lf 3277083)) (node (lf 14966579351) (lf 12685058221) (lf 12913148743045081579550) (lf 1474612)) (node (lf 127005875298467) (lf 1630279) (lf 60480052543558) (lf 127005875298467))) (node (node (lf 801725406134829203) (lf 167129056133164) (lf 14027448519) (lf 6577340466)) (node (lf 7969822190145161576584) (lf 3825655833) (lf 14564384969) (lf 3277119)) (node (lf 11476967587) (lf 105015911309471) (lf 14832836817) (lf 128655343566906)) (node (lf 128105521160359) (lf 127007486173379) (lf 9076870068535266394278) (lf 128105521160359))) (node (node (lf 117110136283283) (lf 12282405043) (lf 5839167571) (lf 901182)) (node (lf 4093878299) (lf 833265998702641304) (lf 121510733373595) (lf 3342701)) (node (lf 99517145063587) (lf 6644342851) (lf 15504023779) (lf 126458199326806)) (node (lf 129204227498147) (lf 128107132035269) (lf 59930565173323) (lf 129204227498147)))) (node (node (node (lf 145140367032329) (lf 12684992683) (lf 1053955576194228418) (lf 7315742765)) (node (lf 100615582834835) (lf 99517816152213) (lf 119311307415701) (lf 3162383)) (node (lf 2080595991) (lf 33539064504349) (lf 121510733455517) (lf 116559507521576)) (node (lf 56628540203047) (lf 117111747289283) (lf 128108474425509) (lf 56628540203047))) (node (node (lf 1543675923) (lf 7449600047) (lf 15906480325) (lf 7449927759)) (node (lf 252219172996694024) (lf 7010591510958326464662) (lf 135804653084887) (lf 3326241)) (node (lf 1319071) (lf 4228341815) (lf 14967038159) (lf 117659958689846)) (node (lf 1035927981128999074) (lf 56630151028807) (lf 495452590436827174) (lf 1035927981128999074))) (node (node (lf 46732801122323) (lf 11879686313) (lf 14966972619) (lf 16510632114)) (node (lf 10404368998033204142098) (lf 3825541145) (lf 14564368537) (lf 3342661)) (node (lf 12013887651) (lf 12819308721) (lf 1777825) (lf 125357748158536)) (node (lf 128105521160357) (lf 1035941177416278210) (lf 9076870067985174806694) (lf 128105521160357))) (node (node (lf 117110136348821) (lf 12550856883) (lf 6107619411) (lf 3195139)) (node (lf 4093878293) (lf 279256166205636634) (lf 999920078253801626) (lf 3187075)) (node (lf 125906229436579) (lf 15235326147) (lf 15772475619) (lf 1785946)) (node (lf 129205167055019) (lf 7969930299079227113608) (lf 495454789460115498) (lf 129205167055019))))) (node (node (node (node (lf 548883) (lf 1053944578930204834) (lf 113813212455107) (lf 131407411765419)) (node (lf 1237015) (lf 6863008549520194945170) (lf 1744981) (lf 3178761)) (node (lf 12684861595) (lf 103916399648923) (lf 6241869909) (lf 102264782405656)) (node (lf 810742502202319010) (lf 46734143692867) (lf 8634112179769926238370) (lf 1884262))) (node (node (lf 147339658756124) (lf 12684992677) (lf 7315529805) (lf 130307900350637)) (node (lf 100615985488019) (lf 846777897163456660) (lf 118761551593620) (lf 3326223)) (node (lf 6375858207) (lf 4094074909) (lf 52232909938767) (lf 100067638165556)) (node (lf 100616656707747) (lf 125908377215173) (lf 1062977070778040516) (lf 100616656707747))) (node (node (lf 5570224147) (lf 12819226795) (lf 6376005711) (lf 131407344877774)) (node (lf 119307280507017) (lf 9076653868811560468630) (lf 1108007568621101206) (lf 3309863)) (node (lf 1335331) (lf 11732412989545260630046) (lf 14967087313) (lf 1490998)) (node (lf 252224121671548936) (lf 113812943986883) (lf 135805324288199) (lf 252224121671548936))) (node (node (lf 10182836931263069331474) (lf 3557187619) (lf 8781650092566125297862) (lf 7315628093)) (node (lf 120407194820755) (lf 12416639145) (lf 51133398278171) (lf 3342673)) (node (lf 55528894275619) (lf 1548449) (lf 6778806339) (lf 119860995244116)) (node (lf 8560118009301034107016) (lf 43985364631620) (lf 128108541542600) (lf 8560118009301034107016)))) (node (node (node (lf 1597587) (lf 7315234859) (lf 129206375243971) (lf 1071986469458493610)) (node (lf 47830836387863) (lf 29140480991253) (lf 51132995510293) (lf 3326217)) (node (lf 14832345237) (lf 855787295844221098) (lf 6241820749) (lf 125354526933016)) (node (lf 1026919682631073957) (lf 55531042054213) (lf 55531981545509) (lf 1026919682631073957))) (node (node (lf 13691617436) (lf 1433647) (lf 14027432139) (lf 1067481769849749676)) (node (lf 819742003801809042) (lf 279253966913945638) (lf 52232641470487) (lf 3277079)) (node (lf 12819095707) (lf 12685107357) (lf 6376087583) (lf 117659824472116)) (node (lf 127005875314855) (lf 1026937276696404162) (lf 1062977070777794724) (lf 127005875314855))) (node (node (lf 10403111059) (lf 16040583343) (lf 7449731143) (lf 811091)) (node (lf 7969714099905612644488) (lf 3825655861) (lf 14564384981) (lf 3309873)) (node (lf 3422871587) (lf 12819292335) (lf 14967054497) (lf 119859250413626)) (node (lf 92919941079177) (lf 127007486189767) (lf 131407143297191) (lf 92919941079177))) (node (node (lf 117108257235091) (lf 3691405331) (lf 14027448521) (lf 7248511036)) (node (lf 981871590655615122) (lf 12416622745) (lf 414381199000682522) (lf 3318163)) (node (lf 55528894341157) (lf 1597507) (lf 6913024035) (lf 1736788)) (node (lf 102816082665643) (lf 114912455614661) (lf 1925227) (lf 102816082665643)))) (node (node (node (lf 40134926082057) (lf 7315365933) (lf 129207314800843) (lf 7315742821)) (node (lf 10256632915856673923090) (lf 252230719546621972) (lf 414377900465750036) (lf 3260685)) (node (lf 2214846487) (lf 855786745484361882) (lf 14832853197) (lf 98967321215016)) (node (lf 56628003282983) (lf 112713432342723) (lf 59380406452260) (lf 56628003282983))) (node (node (lf 1695919) (lf 4228243499) (lf 14027432133) (lf 61030076833839)) (node (lf 1253401) (lf 279253416822489110) (lf 51682885550102) (lf 3178785)) (node (lf 14966841503) (lf 12685058205) (lf 14967070935) (lf 102266795671606)) (node (lf 127005875364007) (lf 47833655337027) (lf 60480052543526) (lf 127005875364007))) (node (node (lf 1220629) (lf 97318524526761) (lf 14966989007) (lf 2023651)) (node (lf 7969822190145161560200) (lf 31339638497305) (lf 14564384921) (lf 3309887)) (node (lf 15235063971) (lf 860289795624386718) (lf 1810649) (lf 1523770)) (node (lf 128104447402121) (lf 127008023044291) (lf 8781695141208057757862) (lf 128104447402121))) (node (node (lf 99516339658901) (lf 12550840499) (lf 6107603027) (lf 770110)) (node (lf 6241361947) (lf 1531963) (lf 122610245001371) (lf 3285391)) (node (lf 125905424130211) (lf 5033746499) (lf 15772459235) (lf 128657222615126)) (node (lf 129205167038635) (lf 128107668906181) (lf 61030076801067) (lf 129205167038635)))) (node (node (node (lf 110512261243017) (lf 15906218155) (lf 1053962173398221003) (lf 7315693645)) (node (lf 118207768879251) (lf 846777897163571364) (lf 121510330671253) (lf 3211535)) (node (lf 4228112411) (lf 4094124085) (lf 14832804045) (lf 125355600674856)) (node (lf 10846928735012546469922) (lf 125907840311491) (lf 130307766132933) (lf 10846928735012546469922))) (node (node (lf 1812111379) (lf 11879702699) (lf 15906611405) (lf 7449927727)) (node (lf 252219172996677640) (lf 9076653869361651925158) (lf 119311441649815) (lf 3178789)) (node (lf 10805813401) (lf 4228341807) (lf 14967038111) (lf 119858981978166)) (node (lf 1035927981531660455) (lf 56630687899719) (lf 128108608643239) (lf 1035927981531660455))) (node (node (lf 29139004497941) (lf 97318457409704) (lf 16040714443) (lf 16577781975)) (node (lf 120407194837147) (lf 11511025036863824265240) (lf 119311307448473) (lf 3227975)) (node (lf 8338730055520019054755) (lf 1564857) (lf 999920078052524192) (lf 126457259802696)) (node (lf 6789194545579406164104) (lf 1035945575462789314) (lf 128108608659657) (lf 6789194545579406164104))) (node (node (lf 810733705035423890) (lf 12282388643) (lf 5839151171) (lf 3219847)) (node (lf 6241361941) (lf 270248416591036442) (lf 120960977551514) (lf 3219847)) (node (lf 99517413531813) (lf 13624729795) (lf 15504007363) (lf 126459138850916)) (node (lf 129205167022243) (lf 8560262138234951729288) (lf 131407546245323) (lf 129205167022243))))) (node (node (node (node (lf 548899) (lf 1053944579064422562) (lf 120410416455883) (lf 129207851638955)) (node (lf 30238247673875) (lf 1482805) (lf 51132995625029) (lf 3211529)) (node (lf 14832345243) (lf 103916399583387) (lf 51133398294557) (lf 116558433779736)) (node (lf 1026915284316102818) (lf 55531042021443) (lf 1876069) (lf 1917034))) (node (node (lf 1417373) (lf 15906218149) (lf 6241755205) (lf 130307833233612)) (node (lf 118208171532435) (lf 1499191) (lf 120960574849172) (lf 3227925)) (node (lf 10805829787) (lf 11658617006051033448476) (lf 6376087639) (lf 102266661453876)) (node (lf 127004935774371) (lf 125908377247941) (lf 1062977070778040484) (lf 127004935774371))) (node (node (lf 10134659219) (lf 16040452267) (lf 7449747535) (lf 131407344877742)) (node (lf 88520954912905) (lf 1515577) (lf 1108004270018969750) (lf 3162411)) (node (lf 2885984291) (lf 12819325111) (lf 1827037) (lf 109963645616186)) (node (lf 252227970163589128) (lf 118210990497987) (lf 135805324288167) (lf 252227970163589128))) (node (node (lf 10182981046451145187346) (lf 3557187603) (lf 184723389923404) (lf 884828)) (node (lf 120409073901723) (lf 12416639129) (lf 423388948615282762) (lf 3178845)) (node (lf 29140078370853) (lf 1515681) (lf 6778806307) (lf 125358553464916)) (node (lf 1400875) (lf 40136872591368) (lf 128108541542568) (lf 1400875)))) (node (node (node (lf 1597603) (lf 4094042157) (lf 129207314784459) (lf 1062978719843958954)) (node (lf 47832447000599) (lf 31339638464533) (lf 50583239802948) (lf 3178765)) (node (lf 14832607389) (lf 855787295844221082) (lf 6241820701) (lf 126454038577176)) (node (lf 1368103) (lf 55531042086981) (lf 59380406698052) (lf 1368103))) (node (node (lf 148439304618014) (lf 4228259887) (lf 13758980293) (lf 130307430383788)) (node (lf 963857191877664914) (lf 279253966913945622) (lf 51682885648454) (lf 3162395)) (node (lf 14966579355) (lf 103916399665325) (lf 6376054863) (lf 126455917625396)) (node (lf 100617059360931) (lf 1026937276964839618) (lf 1892455) (lf 100617059360931))) (node (node (lf 12013723795) (lf 8781505959783715651750) (lf 7449862223) (lf 811059)) (node (lf 7969822190145161576596) (lf 31339772715033) (lf 119311441764553) (lf 3309881)) (node (lf 6644097059) (lf 12819292319) (lf 1827025) (lf 125356808634426)) (node (lf 128104447402149) (lf 127008023060679) (lf 135805189808295) (lf 128104447402149))) (node (node (lf 99516339626131) (lf 3959840803) (lf 14027432137) (lf 7449862207)) (node (lf 981886983952629915) (lf 101716973658265) (lf 423388398255423514) (lf 3342687)) (node (lf 10773132750418941878306) (lf 4765294659) (lf 7181459523) (lf 119861129461846)) (node (lf 129204361732267) (lf 128106595147973) (lf 61030211084387) (lf 129204361732267)))) (node (node (node (lf 145138219417609) (lf 11879686315) (lf 129207314768067) (lf 59930565189677)) (node (lf 10256777031044749778962) (lf 270245118056103956) (lf 50583239688212) (lf 3293453)) (node (lf 4228128799) (lf 1548349) (lf 14832853149) (lf 100066832859176)) (node (lf 56628540153895) (lf 117111478853827) (lf 130307766132963) (lf 56628540153895))) (node (node (lf 13825851550) (lf 4228243495) (lf 15906513101) (lf 7449960527)) (node (lf 252219172996694036) (lf 105015642742935) (lf 423386199232135190) (lf 3211553)) (node (lf 158331889238044) (lf 851282596235411612) (lf 14967070927) (lf 109963377180726)) (node (lf 819750800968704162) (lf 56629748359235) (lf 56631426072614) (lf 819750800968704162))) (node (node (lf 29138736029715) (lf 11879702701) (lf 16040730831) (lf 2023603)) (node (lf 1269787) (lf 3825639465) (lf 119311441666201) (lf 3350935)) (node (lf 11476983971) (lf 12819341497) (lf 1810641) (lf 117661166649416)) (node (lf 97318121808009) (lf 127008023109831) (lf 9076843046387410583718) (lf 97318121808009))) (node (node (lf 117108525703317) (lf 12148170915) (lf 5704933443) (lf 3162371)) (node (lf 2214830101) (lf 34638710399003) (lf 122060556427466) (lf 3309935)) (node (lf 99517413499043) (lf 13356277955) (lf 15369789635) (lf 1753174)) (node (lf 102816082649251) (lf 128106595131529) (lf 495455339820105802) (lf 102816082649251)))) (node (node (node (lf 11275534473) (lf 11879686309) (lf 1679437) (lf 7315693613)) (node (lf 100615985504407) (lf 846777897163571348) (lf 120960776315076) (lf 3244303)) (node (lf 6375596059) (lf 4094124077) (lf 14832803997) (lf 126455112319016)) (node (lf 10847144907794660253730) (lf 125908377182403) (lf 130307766132901) (lf 10847144907794660253730))) (node (node (lf 3422724115) (lf 11879702695) (lf 8707854109071898132676) (lf 13503516619794991923246)) (node (lf 88520954929301) (lf 9076653869361651925142) (lf 122609976533143) (lf 3227941)) (node (lf 10805813401) (lf 4228341791) (lf 122610245099727) (lf 125356540198966)) (node (lf 1035927981531652258) (lf 56630687883331) (lf 135805726957799) (lf 1035927981531652258))) (node (node (lf 46731190542357) (lf 1466419) (lf 14966972615) (lf 16577781943)) (node (lf 120407060603027) (lf 12416639157) (lf 14564270233) (lf 3342663)) (node (lf 1351717) (lf 1564833) (lf 1859683) (lf 128656283091016)) (node (lf 8560118009301034123428) (lf 1035945575865450695) (lf 128108608659625) (lf 8560118009301034123428))) (node (node (lf 954848893111279762) (lf 12282388627) (lf 5839151123) (lf 3227907)) (node (lf 6241624093) (lf 279255615845777434) (lf 122060489179290) (lf 92369177608216)) (node (lf 125905692598437) (lf 15235342531) (lf 15504007331) (lf 128658162139236)) (node (lf 837765199746654370) (lf 8560262142083443769480) (lf 131407546245291) (lf 837765199746654370))))) (node (node (node (node (lf 141841429446674) (lf 1417261) (lf 129206509478091) (lf 1071986469458690250)) (node (lf 47830433718291) (lf 33538661834789) (lf 51132995624981) (lf 3227913)) (node (lf 10805813397) (lf 105015911276699) (lf 6241869901) (lf 117657945423896)) (node (lf 1026919682362613922) (lf 46734412161093) (lf 59930162520133) (lf 1026919682362613922))) (node (node (lf 1679517) (lf 15906349229) (lf 7315497029) (lf 130307833233580)) (node (lf 118209782145171) (lf 34638307680279) (lf 1761367) (lf 3277077)) (node (lf 12819112095) (lf 12685107381) (lf 52232909938719) (lf 109963242962996)) (node (lf 100617059377319) (lf 954875284611965122) (lf 1044961022799544484) (lf 100617059377319))) (node (node (lf 10403094675) (lf 12819226791) (lf 7449731147) (lf 131407344681134)) (node (lf 119307280490633) (lf 31339772813353) (lf 9076798002144061472918) (lf 3309867)) (node (lf 6644080675) (lf 12819325103) (lf 14967054545) (lf 116560715481146)) (node (lf 252227970163572744) (lf 127007083520195) (lf 128108608413863) (lf 252227970163572744))) (node (node (lf 86321931657363) (lf 3959873587) (lf 114912858317001) (lf 884796)) (node (lf 120409073868947) (lf 101717107875993) (lf 423388948615282714) (lf 3277149)) (node (lf 55528357437477) (lf 1450145) (lf 7181492323) (lf 126458065109076)) (node (lf 10994520702001000833058) (lf 43985364631560) (lf 128108541313192) (lf 10994520702001000833058)))) (node (node (node (lf 13020446866) (lf 4094009381) (lf 120410416439491) (lf 1071985919098699946)) (node (lf 47832446984211) (lf 270246767524986916) (lf 50583239802900) (lf 3195149)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 12839352759550854397980) (lf 128653061865496)) (node (lf 30239321546787) (lf 11953868503918762827842) (lf 59380406698020) (lf 30239321546787))) (node (node (lf 1433759) (lf 7449485359) (lf 14832738507) (lf 1957999)) (node (lf 963870386419859607) (lf 252231819058266134) (lf 51682885648406) (lf 3195163)) (node (lf 12819095703) (lf 103916399665309) (lf 6376054815) (lf 128654940913716)) (node (lf 127005338427555) (lf 1026937276964864197) (lf 61029808365639) (lf 127005338427555))) (node (node (lf 12013756563) (lf 1450033) (lf 14027448523) (lf 679987)) (node (lf 7969822186296669536392) (lf 3825655849) (lf 119311441764505) (lf 3277117)) (node (lf 11208532131) (lf 105015911309487) (lf 1826977) (lf 126456320278586)) (node (lf 128104984289447) (lf 118211393151171) (lf 9076870068535266394310) (lf 128104984289447))) (node (node (lf 117108525670547) (lf 3959840787) (lf 114912791199944) (lf 901214)) (node (lf 1286173) (lf 12416524441) (lf 122610379350219) (lf 3309933)) (node (lf 10773348923201055662114) (lf 5570601027) (lf 7181459491) (lf 125358687682646)) (node (lf 102815948431523) (lf 114912455614601) (lf 61030211084331) (lf 102815948431523)))) (node (node (node (lf 145140366901257) (lf 11611234469) (lf 981897982156300482) (lf 7315742797)) (node (lf 87421443301523) (lf 270246767524872212) (lf 121510599237829) (lf 3326221)) (node (lf 6375612447) (lf 33539064504365) (lf 121510733455565) (lf 102265856147496)) (node (lf 56628540137507) (lf 125907571876035) (lf 128108474425541) (lf 56628540137507))) (node (node (lf 1204243) (lf 7449468967) (lf 14832738501) (lf 7449960495)) (node (lf 252215324504653832) (lf 135802505322663) (lf 122610110881991) (lf 3277089)) (node (lf 10805829785) (lf 1564735) (lf 14967070879) (lf 116560447045686)) (node (lf 1035923583082487970) (lf 47834058006599) (lf 60480052314150) (lf 1035923583082487970))) (node (node (lf 46730922074131) (lf 11879702697) (lf 13893198023) (lf 1859763)) (node (lf 10404224882845128286226) (lf 3825639449) (lf 14564368585) (lf 3227973)) (node (lf 12013854883) (lf 1564861) (lf 1777873) (lf 119860189937736)) (node (lf 128104984289445) (lf 963883583378350274) (lf 9076870068535266164902) (lf 128104984289445))) (node (node (lf 117110136316053) (lf 12148170899) (lf 5704933395) (lf 3187075)) (node (lf 6241394717) (lf 279256166205636650) (lf 122060556427418) (lf 3252619)) (node (lf 125905692565667) (lf 13624713411) (lf 15369789603) (lf 125358956118106)) (node (lf 129204361715875) (lf 8560262142083443769540) (lf 495455339820105770) (lf 129204361715875)))) (node (node (node (lf 13423018121) (lf 12685025453) (lf 7315497035) (lf 13429720636300764741676)) (node (lf 118208171548823) (lf 828761849185206420) (lf 990910679573102740) (lf 3260687)) (node (lf 4228112407) (lf 4094124061) (lf 995415378645057692) (lf 128654135607336)) (node (lf 10847144912193109418018) (lf 117111747322053) (lf 128108474179749) (lf 10847144912193109418018))) (node (node (lf 1812127763) (lf 12819243183) (lf 1695823) (lf 131407411994831)) (node (lf 84122774184073) (lf 9076626847213796245654) (lf 1108007568621101254) (lf 3309861)) (node (lf 1319069) (lf 4228309039) (lf 122610245099679) (lf 126456051843126)) (node (lf 1384489) (lf 56630687948871) (lf 131407277777095) (lf 1384489))) (node (node (lf 46732801155093) (lf 3691421747) (lf 16040714439) (lf 16577650871)) (node (lf 120409073885339) (lf 101717107974313) (lf 977398781112287384) (lf 3178833)) (node (lf 29139809902627) (lf 1548473) (lf 6913040483) (lf 1638472)) (node (lf 8560118005452542083208) (lf 1035945575865442498) (lf 128108608430249) (lf 8560118005452542083208))) (node (node (lf 954862087519248530) (lf 12550824099) (lf 6107586627) (lf 3293443)) (node (lf 10805813403) (lf 105016045559987) (lf 1810525) (lf 98966247473176)) (node (lf 125906229469349) (lf 1017924579749298371) (lf 15772442819) (lf 1867876)) (node (lf 1053937981860438178) (lf 8560262142083443753096) (lf 130307900137643) (lf 1053937981860438178))))))
set_option maxRecDepth 524288 in
private def p2429178 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4e38982cf05aa1c8a389c71305961c52491c267055524860f6860a923f114c22e83fc923b07ec313491b80f20ccc14e491992321c5416c870092330b4416786fc922f1d04309873c838f0b6400981c6922b0914124815a922706bc2ec491180661164487c60f0d7a07f2486c45d08b20dfa485c131015d242638188fd0e0120e62b38838920f04b407449058f02240e309858c920315842c648ff8f0a184c3bf48fd867219ca47dc58111f309d432c48f78afe196247ac39f07f123ce2bd85ce82a709d432c8153053523c614e82a304ea0612477c709011a1cea476c57f0df3160400746f78946042c24e46f3814e0af2375c3770732181c35e862c8d73054435c46d5853e0a7411181848d8b10541bf46bd8c0e086c30746b9842e060a160c65d0581008e36a80228d531b5435c468b8daa1a2a016c6eb0059001e37580068d131bac34446938de61a4a33fc6f30cfd19f637b867c8d4b1bdc35e46a18dee1aa234fc6f70d491a1e37b86868d2f1be4362402d8d4200b2349c69f0059008e34b80228d231a44011467f8d26008a003c67f000d19f633e80068f7716043dd4583809e160a160c27b058123ae32e88ea91471974451489585ca225243fc65d10fd22ae17488aa8fa3196c3e84419885a106235dc55f0ad215ac33ac00702de19d437c86ba91d709e445148e980360342473c4130c19239623383f891c70f542ec48e1882613d246fc4130af218fc30348dd80ce043a46dc5210ab5236619f867091af006c06947f58cb61fd246ac65b0cb1234e292876291a305f42d248cf83e60c2a466c0fb0cd11a6634c802c91970c8c33448c9847208dc15548c780b60c8c14848c584be0b2c461c3230cd2230607d82908d2b008c3758694917f09cc32c46798cf2001a36bc6f70dad22f6317866d09660ec42e948bb82ae055418548b9842e0c2a45bc18d055d22d62a783689167065c2b585b2916318c433748af83f60c2a456c273061522ae0bf86ec91530f1425f47a98f5216c2453c3150ccd229623c87628f53192c258462786260c2c08187a88c4b18940148626914706ac15d48a184ce0ce417c42c183620b0a15cc2c10caa0ae23fbc65d0fed227e1dd84b2913b0d0444dc52f0ce522661af83570575225e14f829b021201f244ac34d013a0af23abc38b0ead224e130825f0e65224609784c88f03157c2b087808d331be434c441986ee1062049c02d01261a7c37986aa911f098414747ad84be1eb2446c6130cc9222e1c5848c90eb133443a48898ace18c4429488780e20a72442c6050625220e02780e89103017c24a487f8ae221ca43ec65b00160f4c05584c890f709e432c487985de0da243bc3370ce121d632d879a8387004c0e1487384e21962438c2770cb121be2b8817f0bba169a436c2a90b6d1a7634e802c90d70eec258483d8016039c41e486989fe1992433c6110cc9219618d866890c70c5433448338abe20ca430c2730619217e03b80d290bb09e4185485b80e20a8240cc0a11031160e2c1865890b318bc33748578c22163242ac05f0525214e0ca85b290a30284427c2e501a1160e004800b0b0521360688083095d212e04684ae909311c42464847866e19ca422c471091d210e0d885d8908315842c7483f883213d241ec41909f920ee31885b0907318c42d943898712163241bc52109e920d63098666906706542da46fb80a60a7a33cc6fb0cf11a3e347802c9063097c15647e380be1f8a346c68d004520be238882d80be123a415c38b0b191e9e19b830a8cef19dc3d34829877612b237ac05f052118f6016863d0d421bac37a482786ee10b41d6404d809a02aa412c2e30575208e21b83a6904310dc1d6481f8ae2169a169c2d3103b004c05d481b85de05040684819899e131240bc3970b4d205612c81e2902706840ef48118c5e19c2263c5390792131a407c18d0bb120360c682be8da300b41a1869f0de61b42405c18d0b6d20262b38807877616c2222c5730cb1110e2218444900b095c1b446ed84e60c9c14d46a38dda1a0601686810d45200e18d82f890030dd41ec47ff8c7219ba3fec25f05251fee30886668ff3157c2da47e7868a1f9a3fbc1ab0ba11fd61e685ce8fe7091c01a4445888a19ba3f8c53309851fbe28d87ed873e1272356c6f90d591fae339844d0ce11abe37d86ae880715d41ce840306fd1fa6256844b0cdd1f9e13c82bc8fcb0e9401547e388e212423f0c53d082613f23efc39909391f76290866e8fb7148433947d984e20b7415e47d78a7e13223eac51109ed1f4e2af85908d831bdc36047d1879a1f2a3e7c3cd0ba91b6e37b86da8f9b0eec1f2452388f2148c1df84ac8f97133426247c984c20c6c14747c7871616423e2c3a509321f0e15087c186661efe198802a8f7b169c2d28439074d1ee622f87b88f7707ec30747b9849600d23dbc431043600aa3dac30309ed1ece0ae85a88f63039c27b47af86920c323d6c08d05591eae0ca82aa8f53182430782270d3710c4015468f8d3619ee011867b0d1d1e9e33a80068f4b15fc20a860c8f47001c01186750df21a323d0c273064e0c323cfc6570caa1e223cec3390ce11e6e1e684be8f330f0c3cbc40f06fd1e560cb81990f27001c01686790df61a6a3c8c69b00591e3e1bc83770c0d1e3617380d08f1702842624789835617523c3c17f0b4d) (ReplayFast.packedGroup 6 0x13ea0afc26302bd25a604782a712d12a0e06980d1008a02c22ebc6530bad02de16c8013016d2a0632e865894ff01dc25049d987fa27641ff4a7d805a1b0c0cd4a7b868a29e408087a094f30b7414e4a778bba18b253ac73311121d4250ac2bf142a0af2539c10b104629c6005807c94df07ec3064a67853e0a6c0848a6694db09cc14d8a6b865a0cbc0154a6984ea15dc14f829b0b4a169c084843914cf089c0154a6584fe298e140800e94c307e4185824b0c11297e32a830d0626043410c802a94bb092c1a980310c8d24962bb85a889db10ec086802a890311fc240411b89da139408d80f31249296e25285a1054129660d485d08713186c1c44a578aea15dc0074a558a222782529c2770af2195413a800f04e209cc487843106ee0dec2ec81b510de18b2528c0230de2187a407c3390f3a0aac317880e93130fcc411436d86da2622527c10d020a0c3a526c4390751292e26b896c949314943374a478ac21942522c10301d1290e10b81fc948315e446a4a3f8596097c1474a3d8af219742ec4a3b82ce05843d148eb85c60d144754a3982c6098c1494a3785c60ae251ac08d016927be2bc864113dd252e009894b08820f92519c129015928960098a24946314243344a2f8a5619ca02dc32300b60a5a503c1b70492281a515c479145528b63188670901b020c4064a2b8a4a12ba514c62f0c11289e3418014944b0ed41f24a238a4a19ca510c4710961287e27a8a1d88c2181a50dc1351433045408b8672942f0b9405087e68fe3028426987f0942b091c0db4a1385ca05041b44a118272156a135c26b08ee1942220c44108c9283e1c187a293d30e2c4f4882a941b140c3344a0b88e6140c2474a09889216c2503c2410c11281633987eb0a61280e31a86989403111c27649ff86820ab40908672928f186c4a389fd884a19924fdc03b01ad27e61a0808905591b3e2b985a886ab0a7c1aa82a0864b19fc367832493ef0c9c185484581fa03e442249f58636199a4f1c9e309ed27ce0d3834b057127c619f88c90ce127be0fc86088b0f161c332458b8b1612422c3c6510b0e12324f6c1690b1d27ae2b185650ced27a6325849093cf11c442549e5871a0e143d149e388b213ea4f0c4cb094121060b5884093bf188c310802a93bb06542b482af011e19f24edc077053918ae01380250c550efe1de83bf0f2527661ba83de93af0c3410c8312846304942ad41e7846205240f349d582fe16924d9c9b30b19274e326828e93a305fc4e7c6230c420a6c14f81090055273619089cb8c3a199a4e4c56504c619424dec67b1379271e32882ad055615a404280890f29271618d829093870bac37649c1825202aa4dfc57b0afa003a4dec44902461e424ddc2ad046a0aba1d9c47b076612c24dcc4a1094604343f247bf92361efa4dbc59d0b3e10f2487c657121d263e1cf898e936b14a43ff49b3870212724a4c5290cdd1bbe022807a8dd30c5c3904697828e05ba18bc9b30636098416a8949062e2194333831908521a54377861f0d2e17be17b85ef0ce11a5e432831b0cce10a416a8319067a0cec49585290d2e1ba24d9c31b05aa252418b88650cce19cc3378319085224ac34a86350dde187a49fc14105ca24fa4d8c3ed06ea0ea2351c511094114c63518530935f0dec22b83d6935b14ec4d5c539006926a60298490934f136425049a5822604d24b4c9690ca121460a084d310a1005e34180169347159c3284501870e1404246493b89a624ea4d0c05f0921267e26b851112d91e6e268879a933b0c7c334497984f625e24cdc2110ccd266630c8666832315ac0c885b2932f0ddc21683a8918313dc46084a4932b1a1c34849938cb613543cd49918746263e266849c812b00e404a498d845a07124c5c3a30945262623d84ac930f020c4aa498588e212b24c1c90709f525f64be84f4930309f432c48198cbe20624bfc27b0b0219624bec12d09f525ee0d985d892f306b415d48c18202011c03d431984c20c64460415f82be0a4a105c31d0cce082c17b4977867a0cec3c849758886112c1f3492f84ce24ba4b9c06f021d0466050865f0579036608c803f01b11b9e287867f0dcd1ba6214850f0dd20c5c011497182b600bc0dd469f8d3e01924b7c3a30b5524f632f893c92db0e8c24e4953873a12722f9c5f303d11fa629687e88d5b14b43ff469785aa098418d88650cce0c5c4478953052210a40af8059090e1a34348867d0ca21ab434b856d01b207a417d496b87160f924b4c5650ac619e24b3c47508ee19e24b2c15503f9258e32f895d0992258629e803492bf13541e684c492bb0f5401a422f845e08dc0e0437186e219424adc47700b2123a350c2ad11921a8404a493b8cbe24ea4acc38b0b25255e2c081f10c11255623884ae92a7098418c895180c20a424a7c013038917e62fb841f0bf125362b986230b51252e00983e8929305a4447494782d2164a4a2c4590831250e2b4856b0f250c5e16a8261062d1226149864b091216424a0c47508ee19da49fc0a101991206240867c8f17197c3c5493d899e24ee05084c2927315b449bc47f0ca124d60c981910f2524ce2d385a3044a060a498c0a105790c5e18b8165051d24be19c82ac925b0e741bf492b867a0cec34749298cae0af234fc69f0d21249649280d68d431a8434e4927871a1232492c6af0f21)) (q (ReplayFast.packedGroup 6 0x278c15b84a096b309ec5d6807902ea00aa15bc10101d108061ed8bb50b3e14d4470803100660d4c2bb8bb704f600244f1865901d2197c0128201056d030e13d85e7166e2d6417182bf003e02fc06184a096b309ec2f38b3705c6056c5ac81da976f09ec5404bb580620f6c00680090752009c07489e297670fcc250480384c2200a3e6c7830ebe1f343ba4ba7801a2e9c202844f08b20d741d341078cbe12fa067c0cf01a2041c03f4bb18ed611c43ba4baf8ed61cc43f18710974f0f6c29a8ba6975b1f045d5c2dd05352ea63a484710e8d2e8613d800d074e2cdc5d04ba78062003400484f9174b03a401380ff074e0fcc1f8855a97470fcc1f684be9743056c0148200973f1df43b7877b0eb20eec41d4b9d85d6276a5cdc77d0c621dea15bc65902b60adc3304b998542270c03e4b978f0620e43c24b938f060eec3af47818f021df42b3877a87b709fc5c985770b3e0f6c4f183a3074a0c2418080df0cb2056c01585c504522e5612c85e687b72e4c2cf857704fe0f6c29e8459172a19645cb84fa972b15dc13f865909f61714184815a87b72e4c2cf8577172a0f6c2ed827f0cb213dc5cbc66106120adc0ad43db972a167c2bb827f001a0e9c1ed842d14de13e432183090b82056a5cac59f0aee09fc019800d10f6196427a84f70cb6101418483a702b617840dd4b93801a278c5c8840509e6113c1d4835d87e60d742ad4b918a6a13d25c7c57d0cb10f6e2cf857704fe00341d3842d086613e4231830907b6171c0ad4b8d8cb613124e3c7dd09e9250e4e38651067e250a5c5c02700520cd25c4c17f05d20a8a319c1930c6616ca5c3c9e3083213ea5c2c02b0f822d1257bc17115ed2e0e21b87c096e7135c5b94b818cb22dfe13a8277001d2df632b829e96cf15c40d28b66836b15c42e785d90bba06d2267c4cf14fd2dee0bd82a2964f01dc5934b798bb2174c2b885e896ef15c42ee85d096eb091c0da4b738ae2176c37b4b7181420b9415c4b6f899a2be25b6c01f03b51e7e2ef83c70f3d2dae12b81da96d30f4c00747898ae21e225b3c5dd0ba92d961a6834b12b92d8e1e985d896c30b8c4984b5f868a0c325aec7d1014e26fa5adcae715492d6612c820096af0d341a5803496ab190431f80348d4b1a943484b53882a2c22451c27105be228a5a8c27105be24c2220c3e508820fa25a7c02b074a12725a6c027020e11bc2ad4897912e01f4012818483870b640e14b4b8a9212825a4c4d9161a1282533c18114ce16a2582c5371609280e11e825a8c6f18dc5014b4785ca1f9a5a2c073053924c60d5865d057d131e26e82710cbe2b5c0508931112a131c3f94b438a0613aa5a0c4f709ea037c206802a967f05cc2d34b3d82e20a6a59dc1f700692ce62ec85d10bb60f5a59bc1b10346179a59ac32b065200aa599c34505752cc633887eb0c792cbe1098324965b11c43284b2b88ea11dc3ca4b298a32145c0154b27899e128a592c29f164705c40074a8d8ac22a320c4c22303111f3e0ed87cf003d2c8611282a0963f10e421d84a4963b05fc4ea85a70872299a58dc6530ded2c661138225054523c603982eb11e12c5e25f84c909aa02aa573c65d057e175457385d0962b01140554b138caa195c2ea88f3162309240da4b0f8942129426b83a8961b146c28e802a9617145c27d4b098c1a181c12281fc960f181c305858112db090c0fe46f7874625b42d185a70dee10ec112802a960b1034015851501b613da3e7c5df0f9d2c0e05382c2922b05cc48a4b0184fe003a57fc00b01592bbe0948aee95fb04cc57dc12b09ed2be61e484be93f70b4439144e589d6139408e89fa814b029400742b38672099c1594825834e209257bc1a503bd12d62978673023e12d257ac5350069111e339866f09ca08e4223863c920715844814af38e4a099c3914af189fa13d408280e895df012c0744aed834e0aea575c3df15d30fec1fe843307592b9e09787b895cb006c0f14905849200d2420c0a90985203e133880e8deb0b5c37a47ad8bd62412379c2c90f59185630a88408c8b09f437945d7820200aa2e9c5d70ba5190e32180330c891bae1bc86ea92231184488483b8ace20ea4afc65b12bd244e2be89128de7197c3794a6f8b0229ba3f8c65f0fe127ce17189f2925b15d449649658482259255dc4571575290e0a88a429383012c4e04a33809628ca571c65f0cb12b8619c892295bf00240bc889695bb09fc32c4adb80aa0a4a56cc2990cb12b5e138865f01420b8415f4ad580ee0bb414f4ad382fe2b46174829a959f05440c24acd83f61822565c1a305752b2617684db00ee235a563c25f055d2b1631d8671046a2b024e5c31d13952b0e2af858c9583157c2d94abf8c26158441a858f062a057414d4abd829e061255dc37b07b12ae604687a890bf136442f487b8cbe21ea55bc4790a4a20a2375c39d0dd51ea61dd87a8956b00240744ab38ce62ac608f84ae955f14343344aad8a160e1c2464aab81a60344022807e9553017c14b4aa7811614bc2574aa585c6228a551c17905412a8631d8670953f105427a4a9d803202ea3c4c5dd0f112a6e32e887a953313441ec4a97809613da1bec37d07bd2a5613786509527039c1884a9180a6282a547c5070cc9233619188cd052d2a36309858e9517195c32982e305792a262818664950f0de41d64a8581ce) (q (ReplayFast.packedGroup 6 0x2fc63a788fd0e7d2f060d0815a972b1d0c39882cb05212c2e017864901c52bce2ef88df0af2160c4cb83a90612181c5858641025a00d22c1c57911be20841d68827005218344be8b3b16110fd60d382bb05860b9c5e5430780fe2bcc60083810b060c1c5c38b950a4204b41f983a90bc6009c1fa4baf82f60a6a2c1c3ad0756209c01385df09ea13ec4be890715de160c29a8533006a27cc3304af380fe17a41f98af304022e561838b870aa21282579c5e5070220841d68827004e13d427d897d0a420fd6577888307ea0d724abc31b05f51eae19c87aa9127160459d860881c7036c07188930055245e015806f001d240e27a855109f5224e4ab800e90132f0c15047db91262bca318c2bb001e06b401a45bb86721cda2a8c12d17850fd632e86590b760b0a1aec67306b20ce41ae874c86b30d6439e420b84ce0ce4450879d13fe082c3f5831f11921a3a1aec9030ea10d663a0891712010c264cb83a9086e13d2183c4f507b600c420c43018f061d7c3ba88090f090bfe3c186310f09080621b85110759033e13983f480ff0d74601839d072e167c03f8bf117820de41ba8377040210dc1c0851500560d145ca80cf0cc2196418382ff09fa08fc57a40cf801602c428a802b0bba0084180823f006a14d43ed84fd0aa20c24183822917320d640678bae8fb714d427e8463060e2ffa11fc243047e08a2180c33706021f6c27e4baf975e1dd25cac53309fa0c2418083070452196432d8b94980701fc1ae8c0317e30de41bb860d176a1e3c18484fd02662fc2601c201180313fc5ec4bff8b7a19625fdc65b097d1d9647f87750b1a1d925f9c1f30c190d76100851106b92f060998bc097ab196c5dcca650cb12ece4e084c087eb09fc0c3424b84e6092a1aec201131201fc21b83811042208c2cb859f07ea176c2f0851500560d74555cbb503e62446304860d082619221aec51509fe0cdc1ae83450e261cc43348bd506b624440a08aaa92231254144805f17721c321aec35b14d901fe1008bb30b2e01fc5da8bf3001a0d74488813300692fce10085110402262403f8bb30b2e2ed42cf843709fe0e0441183ed0bb617845f98bfb06a604bc260866117de1ca25fdc107175a1ca25f9c4ef0c0e11843244989892e26225f3c2cf0f550d76005841506b901fe03f854504012f8e28a802a80ff08045f1807e97ab2f543b4472981022f7437488490e512f56516876680ff0804288807e909f0b7c5ea472f8e92023438143558f822e2203fcbb30b3e0804411898907ea0fb42ed85e100fd02063a38ba9091901fe21b807f06aa042c5f3835b0e5e1f0414d804901010d5628a8be70e5e0d545f9808184ea003a03fc43717f6042c5d6807f010201140a0884e975b09c45d64bfd82b6003a5fdc4ff17c20d545fb4bf98e8e1ba43944bf78e6221943a9486390c608a25fac2e117a92fce13b835497e3118401a48e783e200d42c088e6979309c45e4412b825e04ac007827d00a12fbe4388bed91f6003a5d9c2010a222eca5f5c7c105392fa63e08a7897cf2f9408384c1083204bc019835297cb130457784fc97c7002c1bb835c97c309ec13e800e97b323fc3324bc1806204ac20c84fc8ecb21243b24bb38402151410088271042002c1aec4fd020a04ac074424b94d60a82100cbc704960d741008a9f15fb1ec4007424b84962bf41ae8597178e2ed4470c8e100692c1e5ef8bc1074d092e100835d04962bf45e383db89ea13dc4cb8bc31765092e41383db049600d427a891108c22a1c0148b06978300a4584424b84962484583435d84020d7419b87db0bdd278e01a8459150917be3d88bd709e90d7619b87db13c6167c1ae83a504020e745ec85ef06a6003c0198419047e090c27c80dd178200aa2f7c3370fb6167c1d287bf066e2f8439885ef0f092f862cb865d174d216e3e0827710b51efe13882dd0f7e0a6a5e0c357045117be516874f04c20c6c2f789f48e5f2f04397872a9783224c37487511752268c3a7472f8e4a1c8c397872917821cb253ac74f14ea1c5a1aec3370fb613d420c844f06ba2f7e2168377074d2f763a486e90e552f6e5d4874910961c0a5ecc03108320f6a5d3c65909ee13d40278bd693c7080419b8ba7170e039c4f18bd786ee003a5eac271053d2f3e2658bce97a713e45e184a097930b7436a4ba7974e0cdc3ed8bc897a32f0c5c34bcf8cbe130c25f8035014e0f3c00749c58ea627143984bcd86ea0f5a5e5c04b01592f265c3812b178613d4216837717660ea25d3c827174d2f1e2908846978b040c5774bc3808e0ada5e0c26708e2268a5dfc04b13820adc0694bbb91fe199a57dc3f108660eba4c1c3ed06ea0eaa100c98304022bf457d49838402260c57e80350486092c5dd85770c122f0420c854909e912de25b83d697772eec5df4bc180122f025dfc02f130600245df83f31783128415b8b86977f00bc00680090752009c0748b86977716045da4983840200344c18bbb0aee167c5df803501ca04cc27c8419081a07ec1d386090bb619225dfc27f048e2ef60fa815a9777260c100882709ea04cc57dc3470069260e006800915f6165c1d68827004e260c27a4afb84022e9c20c8bb5006a04cc5da8afb00692ee637e87ab0e012ed612582430c112e9e19b89e38fb613d21edc133025613e2100c3db174e08041f980310012) (ReplayFast.packedGroup 6 0xc9c5cc47cd809201fc2a58a850f9a224e45585e690b729bc007483f8c0e2bcc32447cd8b3e09cc1d08a6b04960c2c43087bf8bae16be0f7800e8a9709cc216882714d6167c18588610496039c2eb81ef17ad12e60d982ba84630f6c50a40c192062e1c20c80311785012602482310182144441140c1931210dc27f859f07020fb41d185e109722fdc29987c10a962e8c260810b0caa011414d80c100f9152e21b85330f8619545d144b98e5212e402984950ed512e65bf87c286cb027401a431989721962161c7710e7e1c34061c08d125d013e26c8a7e8093013c024823101860b0a183c53309e90b0e16183070b3e165c22c88e1074a216c18c87c50caa09d45d343198f822f4c41f844f17ae156c13a836505350c1e2ee8232858723841618bdf09e90b0e2ed85e105fe29d4129c79d0e85030e02780490462167c2cb807f04a6197c18382c30bce0c641718645001e25e406143198bce197c1718645001e25e45d042c38b2e01fc16180a7176e003a161c2c312c50c1e32f85331745094e02780490462094c18385dd0a960c645e884a109b22f2c5c34319846201fc2cf8049009e094c18385dd0a960e943df84e113e628dc5c3818d039e2cdc0078bc3040a0374250802b040e08a418a848309b21cc43348667085216bc18c82d70e2116be3a888390e9d152e5ef84df85fe271a183c23100fe167c0278253060e0e943df84598ea61ba439843358096003a183c3a70866009c5ef85e7060e2bbc27d43078052197416187d9006a096c5c58be10a6a284c15e84df06ca156a161c2c10cba06cc007827d0585094e02780490462167c1d185db0742190c17f866f0a420fc41f683f300fe094c27c855b08c62e9407f836506c60d9c01a804b00560ae4120822884a70fc41f98419006611642ad813f02820d941b18367005608a4102800902aa02b415c404f8092013a119c2ff04171d0c3ce8752809f00c420c897c809308c42cf8597041601242ed88df0b5e0e9402782530bba237c2ed8655060e18244498035048208cc48b8b7909ee12dc25043078c8200d2129c8df0cb216f4449823309ee00d460481ed122e152c087802a8467181401581ed0069038e42d800e809f08c42cb83350092177446f85db0b5e0e9429b84f701c618bc2de8bef0ea61ba41294049866a082c118859f0b2e08cc2f38307074a28745fe804f09ee14cc3308659009214cc33086590a4228745f687cc809f287424184e1178629541aa84a10cc2136432c804f11060a0c07788930c5e2f1455c831b04a71e743914049809200d4250854b04a528762098a1e83db07b43d5c25504511c4e13382cf0f5508ce1f883f3066a08cc38988e18a42300a3e6cc1105051c4e4c382310746165c27b8713174a198402786588e270e8458583ed07e6167c2cb84f71746130432a804b17b50cd6118859f0b2e0cd43898307074a179c4c38bfd16da003c13d8b370e4b2cec0ad47138462165c5c8460188262872129caf309e6043c01581ed04a608a21ecc27105be0a6a19ac20b046217841d0859f175a2f841d18bf907e20fcc2cb838104660cd429085330a6a2f74238849100a612bc04185210cde18bc303889309e60d7e028800e866b0fc41f982330742167c2ad813f06ce00ac11481ed11c1082e118859706be0f642ed85dd11be16bc24183a50f821c4c10584f70a420cd45a5420b862a19a433384290fb6138406a8bc501f60a44392820b0e4516be5ef897d0c010f661af82310b2e0e042d785e7060e0e941ec433582120cd410c88590c110f663e0898717fa0f6458386610cb2303c27b87cd00922d2a5e2c6670cd210a437382110e8628fc39847cd981e13dc2a480b10942042403d881b00221f3218cc3190dcd2c1e29984cb17890c1e5ef83a7160e181c3068af3004e002418380310c9116be1af823107e60fb41f883a30bc20e843e082330fb62fe46058bdd0cc211c45968c0d181e13dc29084ad17e216bc3374c1190b2224a607c103110530362cb8658981714cc5e2c4f7178a1302585c031161614fc27b435f8462165c1af8b918cba2f8432c435f8462167c2cb835f0bce2e445c5898717fa2db45f08bda96db0b8c01a81a713e6095c04c8b6c97fb261c29b8b0b09ed2e463e0884f085a240a1afc23107e60fb41d185e107421f045fc835f0a66041a1afc5e107421f045f0838117ba261c238849100a60d7a4c3c41317210d7e1f983f104660e843e085e10b3e165c5ed8009140e0d7c06e84f700a214844c3435f80fe0cd410c86090c5e2ff4577835f05712ff63ee84f697b70be459d800e85f318244828bfc846714dc50841e985f60be411981e895731d143a787490e662ae4381460581ba003a300cbdf0b072bcc01a416d8d4a05b21facbdb0e650f6e022800e860f03a459d846109f108c610083070a6e0c2427b83f307e208c2183c307040201fc1ed85210a6a14cc2c185e30bca00d41f98c0b0ca6195c2c0800f07ea0e7c250890300de1804302802b04a609340d38c0287eb148441384fb07ea300a605c03504022bcc41380350942216448bcaf3081a224c30481ed122d2bce30382450c19160e18383db0a6a08042c18af30bd20fcc1cf8035181315e432088930c1207b448b84a087b7080427a83db104d301e16582d70e0130163a6879d0e79300e3a188fd0ea5)))) (q (q (ReplayFast.packedGroup 6 0x190c1ae803506c209321aec04906b9087635c82ff0c8608741118177037321dc185828104f206e412683ed806a1e6400743ad809216a21d3c3291176287a1b1c3630ab50d762338405031610f203fc6b900fe060a182c2eb17090866097810b00a107be238886a8317144c5f141258a221272082c321133103a634c86c904a1033e12082b881032184188824303fd01fe111830e809304343d580cf086e13fc03f89b101020124005837709fa041457780e9075a14441c081ee8103171403f80cf086e0c1203fc0cf0a2204342ee85db0b3e165c3d580cf086e13fc03f838117be0e9c005800d06ea13f4082802b06ba2bbc0748031005e04941d6818b0f1e1e942de8219042a0da4162872910fe0204407873910921cda0c5c6470e5221fc0da865503150eb632d87d686bb13f454d80e503de2fec269887c821b033c21b85c5021a0eb43d58515104e13f400583af07e62a1c4d884ff07020d740748be5006220fc3c0876486bb033c21b85c5021a0c1654388270a2a00ac5f98c00840b041427e410d821a01241bb87ab09fa002c067810501d200bc018843700560e5c006859f0b2e13fc2f3883f040a096443141ef8ed62ec4246410d8f56033c21b807f03de00ac06f810d061a09fc1408bd709f907be2cb87ab019e01fc1ae83ed07e20e5c45a864303de118c278888483df01fc067859706ba0e5c45a80250b3e1eac21b883d060a00d407281ef001d0d7603f80cf0f56171421b8bdf074e165c5f98643110a03941ba802506ba00d42aa846283b3092c139821703b122d65f984f103de298c4eb488589fa07bc4eb828117ad202659a830e818b03141b447ab8a8a033a37cc65f10e5171628880ce83df09fc0f783128b0714f429f8034875714d429b803486bb167c1cd8305966a160c01543038caa0c2a0c5c7c103a20a8414d80db05d601f2067c18b06ee033c27a41d1948a2022067c18b06ee13ec067837905f2240c4be807f03a2002c48380ff004a2914290800d07020c0c0c2845918060b7415143038a4214d401a825706d20b8c1ae42038cba25ea0e8c00d00160ddc27d8907004a080c07f897d148a14841cb81d10bba116443f8c0283a3190c2f38535006a095c1b481d10499033e0c5837706f20be427d897d019e0eaa0ecca6b0615033e06f86f90a6a00d41bc807f019e0c0c1828b35072617a432c81a904ae16f412640cf81be1be43d58535006a08ac3b5807f019e00ac20e83930bd223ac12b87430a66076417488b483b323fc3ba866708e221143f4889d0b8a1cc2067c1d903d6160c067830a8f57037c37c88ff114e037c1cc802b0df20e542f4807f03b3096429a80350b06076445a46f98b3e0e6c0158af50bdf0ca42c1c1eb0f550eae0c5837706f20be4184c52111bd0be64be8a1d0b05062e1d5804900fe0be44b0818b061217ba0c5c07f00920eac17c896103160c2644283088317062c1d58a1d107e0eac03f804905f21be44b0ca6f09e616ba442c65709e62212457c27f115d17be2f7842d0a9717bc27985af14c60c4c0f981f900560424007854b13c51ed641f86f989e6298c18645ef89f60c1430645af84fe16ba2a5c13100a10be61d5804900fe1ec427a84f71682104c0f982f916020c2a17cc1f301ca1ec43da82230df20be21d5c54b009217bc03f83ab128a25f413f8bbb062a0c2c0fa8af4875709fc1d589c68a9701242f7818b00fe165c13f86590b3e152c2f088b9138e25144be89610a6a258a4b0cb370342258433049c789ea13dc21680df005522e613f83aa8a9709fc2f383a1117225142a584fa91bf0bfc33748b984fe13dc2a5c0df0a9517be02485ef128a0c26542800e8317012403f818b11be27bc184827f03f600d407283128613062c45c8579138e177c4cb83090c0e148442c49c7831622e4024857900fe17a41f98afd0a42295432a85bd138e1824216882709e607cc01584a102120c3252ac00f0502196245cc18b0af2012403f88b904fe24742de84449173062c024857900fe22e429089c7085a13cc52a8655061a0c4c10c832b005529565318444938f216430348b995fa01222e2c3210d1d062e2e2804900fe062c5c380e501ce003c52a85df061206942be827f0a6a00d445c81f503ae271a52ac27f170e037c2f4839f0a9700ac1d5c1ef06520c2a0c5c5c50092152c1d683ab104e00a42ef8a8512fa13d40c5800f0a6a09fc45cc57d12c606bc01a45c58092165c2cf88b9170e0e9407380df00562c0432c85c5001e287e0f7815a9173176c02485970b3e2f7c542897d09ea2c0429a86590b8a258c00745af83f60c4a2a5c04900fe09cc2a585af086e126c5948a6b1172092a3e6c273064e2e722d7c54b0b5e0fcc02484990f9a15241844a13811a227a3e6c59f074a092a3dfc08d016d16be03f80490a961f3425087bf00e216bc4cb85e9061225f429a800f04e615f40b881a512c516be250807100f209cc2d747cd89421efc038807904e6178c2d7c39f0b5d1efe038807904e60e942d7ca6b005616bc185454b809209cc03f854b086e2084535859f0616218415080e70f7d0c6618c84f48a971f341d68027009201fc2a58a85001e09cc193830b150a054448b49c797fe09324c4cac50d1d25e64b181a100691f362cf804900fe152c54287cd0bb60e9c013891692c72ef401a491784e6) (q (ReplayFast.packedGroup 6 0x157c31786390cda041c3ba86cf0759041e29084e1094e13443d583f10a6204440908a19022e0ac438882d1020e1d0a158c4d105d2050400d84c71036034c3a1809b07b623b40b882b10ea60adc15987e1031a1c92158c7bb082625e208bc12107c206fc1588711022e02d4367801900ba2652158c4d105d2050400d84c71036034c3a1809b07b624bc15888ed02e21d4c0c681fb02b51eae32a88a916fd1ea6171834505711e6626d8a7e8f1f250454a86768ecb09fc50f472d84fe0c42395c2430619041e2e281068e5311c439b448989121942393c00900f91c1e174817b03b51b8e32f82e30da71b14322800e8d9f18742c786c9841e199a362c27b15950e261c4864b15590a2e14584908d730cb40bd827305351a1634286e1002a1102189c00d0afe2d4a140c0e70502060c3f083130a7e07e401a46318b0209fc48e43f18afe10541f846018cbe285a117c50d133908b61178671045a08d40e045c585ba09c432f83c9078a2d5c32286308b7b15fc3624193832618ec56045af885216322ccc7c104e20d1453d830b03e600aa2cac61b13fa2b0a2c1c55f049a2b1433681230b621124254c3ad0a611086213866486870c8c5574125821a135c092410d8702215c08642a7842e2b3a020c955165a11c408f8041095a0a9c01683bf0da609b41a143ed8762020c26043ad8a5e1e4433d838d8a1a21143344253878216d2126c38d0c361632118ca8d0f5a223441a883b158a28b4107842501fa26f2110c71b10a61cf210ccb57057907360148a6682ab09ec571407b8a661344260404b809601ec138821902aa0b7c0e681e582fe15cc4e885a8839b05fc1ec8315109e086427883370cce18442d485750aee0f6c545415583ca012c0aa807a835b02640074155835a15cc138821902aa18bc0e683ad0b52181c0c08179081a00ac007806d17d107362ce862117590556338866f066e1484138821905ba08c42b983ad02aa16a415c818102f2062c54b800e835b13c446f833d06760bfc39087830f0a064441d82dd04421dd425483bf04de268a03dc07b035a17840e68752846316744e7420580e60a8a0e6c253180619b43a182670e422f9c3c141ad809601ec10c85e7046605fc4a685730b521884308866509fe300c290823106a9012e03d804b0bc211620aaca0702aa06b4488404b80f6012c3a98573039a09341308730839b086403d804b0bce16543a98205054a15cc19b83ed0e620b8c130831b13ea21942d7861109fe0b5c1d685a902ba05cc0e68295001e0ae402980990106129438389550e090fb60df85730a4219b42cc83ed13ea219430884ff0b5213d427b817302fa1034210800e87db1cb439383ed0e5508162b9865f0cb22f8420a83ad06fe277c2c1820509e9160e25e89f30b0516be4fa87c90c221eca2ccca9f075a165e27f88668b2b012c03d859503c90fb629683ec8b2b1f6c2b9824d0a970ce43a1442181ba00aa126c731063627d4308842083cb01ec3a940d5877621b43d4404b80f6190c22c82330ea60bfc33883370e62237c130831b10ca27d429084ff0c22086427a84f701aa0bec0f2824d0b52295c0258a8a849b05cc0e681d7146e0934094804b006a103c00744f385fe094a26fc2cd055d119603c859686bb1a04371835c88430bdc33881e51451045e090811687db0eec33888070b6e0cec19e856b14f905560aa8a0687cf15ac4ee43e58326263208bc11701710d761f283e70842119218cc511009d08c62eb84f6844309c432f88730aea15dc2cc823116f9087638b82cf0e6508662cd810c80ff10a4373407b80fe01ec0dcc9df0c46188406f818b168213ec2ff8bc7101101ee03f859d00f606e416e86ec837301ec03f859d0b36165411085e104e608643148027086210ec54281b9122d086619382730436087410c8349068e06ec50f83ec8443224c03d41b9893a196418c866080f701fc2cd807b0b2a17840dc421d8652086c18541b98c86087417f835d00520ca4110821b0616202413f80e5037101ee03f807b09e60d7631484310876137a03dc30900fe01ec3148431087613d203dc32900fe086c10c80250b360d7428884a5093a136403d435d80fe086c3b5832904320bfc3a18671066e22e417f867106820d72279c21b044e09e410e830a89e30bfc33844ef84f22d7a10cc281152501fe03f857304322f1c300883f082a13cc277840d0b5e152c3da4219809201fc3678573075a086442d84f1081a104c0fd81770c122d040158649176a293a10cc28101ce060c3d884fd15562ed420684130056086401a44f18092003c1d6c41506fe181c22f883e80ff01fc278830904e60eb2278c30900fe01242d482ff10ee13c22cbcb29094913c60bc8273030606040c584f709ea037c0158409001d0fc61e2837e80ff01fc1848657075b0bfc52b8877030501fe17f830910ee01fc02483ad0b5205f41f8818b09ed0fc6140827f09e10eb603f83f1075a05cc32c818309e213dc27e842f14bd13c606f802b001e10240c584f487e301fc024817d0b510d8627f866886bb1d7c3c18785001e1d0c2b3883910760dac13583b90f2901fe10e807f0cae295c184818381ce1ec44eb818a80ff0874024818301ca16a435c807f04fe0c4a10ec2ff10ed060e1d680490bce08740c1827f0d720c2c18981030056060c0a786b90bce) (ReplayFast.packedGroup 6 0x2f409d83c3006a27ec1c9800f02e2041a1e1c033078600341c981bd0e0e00aa1e1cb7f1649078615b804b013217844c1809f09ba0bbc00d88d700e628a41c983db02e2041c01a853903c10ade04b809900820bbc1e1809d04e20adc392805300e602f43b6845507021dac1b384908edb11ac2368035069628a222ac01b09ba0f0c13882b7010611541fc472589ba0bbc0a088d6856f137403b84a3056e10dc3cc43c389ba0f0c5648077026e128c3cc80b1086e28721e1c4dd05de006c1e1814115050f0e04c84dd01060bbc00d813711ae01cc1e1845587620ff63b583df94421dd21e1c12f14520f0c1ed839308da0fe21e1c12f145204c42f0800d03c10d9e23984710ed9078623683f91042156a04cc09709ba0bbc00d80990062027c04e81370f5a2b240f0800d15d5078626e82ef013204dc46b8073013e025c04e801b00622764392817b08da00aa04cc09709ba0bbc00d83fd11ae27f41ef803507920f0c4f18009013206f41b381e087bf13744fe809705de006c12b87b303c205c40d383df01360f1400743fd812e1374177801b00ee01a403980bd08aa0f6c1fe83fb07860f1401a80b104ae21aa22ac00d02e21554409803513c60f2457443fd87b60e4c3e0802b04b2286204bc4dd05de006c2ef8af7143e025c01a83cb13fa0ff41fd807700d20f6c22a839710ae1fdc3fa80b0812f177c177801b15ee137404b812f026e003c46b83c700e60ff41fd843314531f04158802a943f06a412b81e0943b09dc15b4a19942e07841b482b50379285e019802f04ae07843f9836893fb0bbc00d88d707fa0fec09d843313f71f045bd802a87bf06f4019802f07bd278e00780b113bb05c40d181de911b137446b43df87be002c058461585ae099456d4287951a058c30a8561111a20d423282870646194434884810dcd275e2b885db0b452746261809f00691c8e39989f50e45055e0ab86550cae117c2e886410bf60f864be803486270f8418941158ae22352089c11502260ab24e7c56d0ca1271e0c085a49363109c2148848933b17744ea499986f60f5a4abc38109290eb62098653075a183c4ab800903f926563a182cb0e61085e2be86d483ff085c0ff498d83562dda4bdc38b092125e612f8b2c92e7002c1e28b1692c715c459c432d8bbe0cb24b0c0dd12e50bc6178836892bb13b459049578062104c578493f8bc22cfa492cc0713f61bfa474c2ef11d1248e0bc8924923b08541b4469b8e620c6c3a9459b878e0dfa24fc4db093d10662b888a90832168c41e869a8093166c02447978af61e5c01a4255865209541b44917826e21e248ac1a916ed244659a830a865b06a42e9424b84e6092c19682170621241e2b986f6920b190452c48f987ae22d244bc8970da923c6320860e8e531d4c491874288c31ce439484ac848b117423085ce8483090412285d091732a3445c445788b6115c2a948ed87a20dfa45dc8b50fe61ee42e8479787a21e5a45cc9590eb9201e1e38806916b175448285ce9153116c22b85ce88bf174422f85d48bef159c2fb48938caa194c442c1f90c4d21f62b981f313be183234dc8770d36168a394c7290e7121de2d382250b4521ce2ba887290db009c012862c849309243074855887618a2164c2c910a921ae0d381e090cb15dc56e472b8e560c42431c4c3097e026c1e28a5715ba003a42dc0a90069215e1fd837915d10d3e13c834f15d9214e25f8abb09e9210e21c83ae907b009c01286288fc309cc5358a6d053a0604039802a830716a402485a4803300640c183908f9f0ec41fb46318ce619bc19b862f0c610a0e005800d05051f2612c817d0f65126e199849a8f7711cc5a145538cba1f8213ec27d0f910cbe19787ba874f196c3e741018aa60402040c273010109fe13f83a6906304a45df480982162d3224dc02511e10fc629b83f083b300a40ec40c189360302319c5670c65131e17084c6900f0034589410d89b20432383c2590e0d12e632e84b8900709844ab479b8cb61e6a3f0c57d10851f6e269893e8faf15dc48a47c98cbe2c0a0afc2d502bd1eee1388a7a836706cc4ae44b788ba12da3c4c65d0f111ed624d8a7289db089c27647b385de2b923d8c03b03d11eb62aa817f0e4b078c0ef825703790f660bf83d88aab05e4534420195e6290c30641018aaa0ffc1fe8375040101f6023810100f91b4e21d862c8d1715dc47c45bb84ea2b7a055c00b015516be2dd874689bf023426f4583830216a2254c17f109d119621285ae87e3277c2fd851501b613e21f0c2170f49079617481e4875b104c35e4127824e04bc06842f985d205c415142b785d22faa158c25906d10a062bf841505f108c601284648447195414e421f8136003a0d0c9030949060e34586d8824b15341fc41178446087c0ed410d80ea1a8a025cb2700960e545bf404b964e1e645c18b9c8083012c3bf80410f05041e0d08b6a8083012c2f180410abe0492020c04b0bc61794083855f021a2b1433788df0ce61ffc31783370082060c1f882e3022e300a020c76b0abe01043ba41838c5e0fc408b8c03023b197c36941178c620a0400741078a421dac2af804b0bc6179427082310b2a1e140868ac5022e18e433681070e62273425483ad023a04843ba88030ea60ac43a1887b04f20d140c188ec85630b2c41841178abe19c43678582820f))) (q (ReplayFast.packedGroup 6 0x8ec185451d8ad619440a585b4897715e4540441b8836173a21ac27508690816176820488bf01cc170829c88b709dc03682a0887701b4007443584e609dc5eb8b088857117409880348823182422d860c87bf18fc47143c385c61f9a164c25f05910cee2398a0b091a2ab402e8057141d07ee0fd872c853318ec19d8670848715a449b4225874624fa111c53b142107762bd83d317f614e45c6842b17f5076e5868b4e83af16942d181810fc9075603c851d0941031632d8571022a21c406241d38ae2176c09341cf844a0612093c2451169031e2ee843a818b0f0c2e3409985d207540348099001e09d459e4099813207540298139012e18ac4ef88430af20f4c1bd80c5044a0a6436980c70c1e049c4be890303f21e5a093c367024e1daa063c5790b921962062c09907a2075431589df05d2031431786410b7e172c01a81df03ba04dc06382590c5a1b4c21a88db0cdd031617482f9013207542bc81cf0ba20a6c1bd83d1001a15e417482730c1e1af4487824303b6095c06241cf81320dec00681a915a209cc48741278922282c1ef409983aa01a409c80970c56277c421857905d2049c31f822305f217640d2800f0822026414d412783aa01a40298139012e18ac4ef88430af20ba430881d704460be42e785d9035206940e9800f039e00d409385bd09a61dac1b384910cca140c1efc7570eed0be632a829a844708940b8862d001e10c41bf41d783aa01a409c80970c56277c421857905d217ec0eb865506fe2c8c14d41d78af20ba40eb829b01322fba0ebc57915b107560a082e90c5627ec21882a31632088c09c857905f2095c0eb81c903aa17442ea845f0192034c31785fd0762102c01a8083097604bc094830f0ce20f7c2d742f985d20da417c86430539090e4b682430c8f0d2401a4643866e15e4139896d1022183a315c027004a0ccc0398b890c59073e0d481cf122e00d22f8c271150117362e8845f0c8d171e32d827516d213122e0c74305a21c422cdc133112110ee2b88b1c827304e418a87fa88172d5c451413982720ee421c843105d20a7414d807102e2003c2bd837f0816170c32c440b82720ee421c886f05d2276c218857b0b3610ec14e8071053605c41bf8b69003e287c1e880350762196432e85cd12fa102a256c08d1455102e2e08775081629243bc440b8cda22f420584ac8b831fac3bf87790e8617c43ba43b985d2246c3e083b882730ba413a82770272003c34f85c1073a10e431589fb00ee0a6435c45c182721a7c4378624827304e42ef85dd08720ea43128a770dd6190c2e08077003e1c1a09cc5df04ee09d409c8029086210ec25280770532007c0ed8099001d076e2ee862505d2171c2df81db04ae294a09cc5dd0c4a1f042ef827704ea0ba4308864300f201dc015801f04b21c1c0c681a90b8e003c2de8099082200d4434849d099609c4139813906d20cdc3ba8a2311de1cec159874a8dab149447e469f8c860a6413a865500f201dc038857905d2003c35c869f005609640f1801f078e166c2fd85ce8d7310e41ca802b003e205234fc6550af22414014843114a60dfc2cd85cb003e077a321cb1f05d22c641aa862c81b7036c27d461f8282137447445f1913a11e42928a2314560f944b4879086f30de4006802908722c222dbc74904ce1ce22c3c079005512ae47e84ab125d15be0b1800114720a3c07c869e84fb196c4c6827d03561e243dc812f057e0f4c5f041a1965206821f2c66f047219ca157c50b0c2e199206ac50b1059023e3ff8639089216da00bc195059e16cc32682af0556047c2b485b703220354046808f077e19dc00b83e48a1f1b94214868d0a1e0844554456d88da23d2233c47b139d118e26883cd098111561388b1c8857196c25e813111690f0e1388275009a2da41e1441b9622175213ec78907a606ac2ee865b0ae2117c4c6827d001e09ec16087d710b50a2632a807914b508fe1ce84a509da16a20f0c2e90d71018e2398a0d0cca123410980f9084e1a3433f80230d4e1b64378841b0856018c14481e1047e1942215c003007a161c1c8441b88e61234213838b0706187c0f08063007a00ec32885f10f750786246842712b6078433b40458daa011444b436788360d9c3b0441b86ce2292205c47911dd0f0e09884be87732ebc01542b7830200aa124c3b507721e4a11fc9eb0ada187a0f0c9c904c6187c0dec56f0ca104ee4b28248820f15c43fb8789069a1ee205ec57b0b35026632b837e812f137404b801b1035025e05e8107056e027c04d80970132010426e813b01d60284177801b037a095c12381db0e0e05c4015800f0726102c1e281e106fd06f601a835307920c9c139831103e607ec015800f07262392083c0bd09ba026404b82b70bc2012c04f809b05de006c31281bd001e0f0c0b88afb1306209c08380350c8614e423141bd89ba04ec15b80a10096025c04c80410bc2006c00683c503c2106c1fc83930f8200ac0bd8707047e06f209dc2ef00e604ec46b441b95f60dfc215844f0835078615b83c5013e028426e801b0ca6195c1bc897307f2114c3f9870708da0c1205ec2b7013e026c26e82ef003607841e183c507f211b426e82ef017a235c09d89fa817b0bbc03980bd14510f0e5bf800f02e2041c01a83c907f2119c3e0829a83c30adc04f80a10136025c177801b03c2) (q (ReplayFast.packedGroup 6 0x22e04580870f251226007829c88df195c2be857b001e085a22ec57b0afa003a0d3c7e7146613ba065c06b01950466190899b13a5034617280d10eea2064050865f127a0ec422e8b57043204645b883d7097a09ec0c6878310022aec0d385e712661fe43bf41a7903224f422e8b5716e20634172811904f612f4050865f168e27cc324890f172d034606881a70ef21d7c17284d90632034c041881b002219bc1f2867312ea0cdc08f82b906ba06ac5c940d38ebe227c3c188eb0d36034c1d884b281a706ac3c4866f0c5e28f45dd40d1834e1de417287210042050426c831901a2034c22c87310106014c1a2821505aa12bc18a864f0521069e1728479034e00840a084d91099069e3af847910521e0c0d384d904e223ac23784ff17ed11be5f086570356197424e837510b21762230c4d908c21dd20d3c75f08f220a43c18aa5066e288a08bcb57006a0ac40d3811688c302841f5893d13e626aa22fc23f030226e4251829d073a2dfa11fc29f047e0a8a22dc06500021ec211fc657047e2dfa0e1c0b7101a070a118c5770461108e32b85c716fd10862bc8bd487ef1424348433b8a060cea1fac0a110a2257c01043f188f2149c04584ae87df14e45b743eb8cbe14ec42042378b6a08dc2d843e985c2276a1f3c619116228b44de883a869f0b8c32f834e8757142446542b588f21942134c65b075506f62a9865d014e0ad42bd85d880c7140c031412784d206f204dc65b171a12fc04f809b024d0f862978ab2843309c410c412987c204a400443e1866a04a400543d78ca624a21d6c543093a0fac5e643ab89960f5425f4313886e0ea2178c7ff0c722822144cae7057505ae1c5864b0b2220ac0b4816b02c62504341868d0852108c24a83e900be0052141c5dd008104be165825f13fd014608f86728093012402883130b4901462bc8050815b04bc056427791f6003a120c3cd0a662fea118c575001d07460ae86fa82af058c0ab89c883772b5c49d81a7135906e629d809f08c506be28681a180ba123a0adc50b084221220acc5951311018e0318a0a82af192c327848882ab15ec2be83da827b277c0eb413b961a1272086c4cd0ded040e0c083a1060903fe26c84a112a601aa077c46f08a214e425f40eb8c9a0f9a073c27108bd01c63cf8be0801f01c400740e181c2003a053c0a7001d019e033800e80d701ac007406980d2003a06ec0e7001d011e023800e806f00dc007400b801603aa004c00901d502b600480ac81b711ac1e483f6816311cc28040af80361e32037c87111ee003a028c65d130225fc00740498c46062c02489df037202bc308875313ea199c3988315027e0a244b0868b001d012602880490372277c07786110ed61e0c3a986670cca0c74285868d05321dd4321892b11361a62028c6230316277c183853300a213dc20a860480db155421d829c80a30124311818b0372277c3108573060e14cc4c38b050bfe13dc01a85d7020603fc028806d0caa01bc05880db02f2116206dc15b0f8606ec50182f0816305cc5e0406f860a134c2ad846f08b20bbc46b406d8a6613dc006868b00da27042698853097e156c1f7883105de1162036c4c315321322028c57302a9012631181b913be18842b98051009201b420985ff0bf601bc01a80b10cb61a2c48a8458816300d40d7800d0012062c30889630caa19740ad80b102f205cc2ce8bf90ba62f7423883b107ae1af4258852109ee175c07f8723011a036c26e855b07de032a06dc72f0dd21bfa037c06d0c462c12036c0510012188c0c581b90ae601b4037860f148625940ac83e1006214d427c83ad03a22ddc22c406f8c7e0fc401a406d83ee23c2024c0510c46062c4ef8573130e012406d864500690126311818b130e277c086899f00a200342b98b050bfe17ec01a81af0092127411888c1099612dc4b185d30caa16740ad40498ae601242d0815702b50146311818b0372277c2b9806d133e04344c380af001e037403784fb0faa1a8c25289e1160a17ec25b8049006a080c47c890b0caa0142057c415073a0682036c623031606e44ef857300da003c54f841507561484299890309f604ec320810301fe04f41d880af10fe19744c6869e827b16f402485d2815f06e43118573082a23c431083b1015e09dc120865508c20c1409e42778b3a0a8c23082eb027b23f41fa40af86ea0ec40dc86230ae61054478896d050602bc2e188f6815f08ec499846111fa21e41fa406d8c46062c4c389df01ba13dc29b80350a6613ec2fd800b03721884308857300da29dc2ce85db07ae080c299852101ba02bc453845a815f2fe435c872308e2199c4258315121204f446e406d81ba062c27b8537006a14cc29082770caa1974372806d00a202bc09e88a7021d1b9635e85d3035224cc5fc8bdd070211c44aa80831352014235ec3b10d7226142d786728d731ce447e874884ef00d432c88b5122a09dc1d8869f97f226145ee4645967623c2321c4710fd118360a084dd0ab518263258665090a16320dacb67036917f609c899c8bab01dc5fa45d1932e1bac52686068137026c4df44bd8c8a2da425e82c0826704cc45d45cb8cae221c4df45c98cae091e13a85c88377091c0dd45c984e209dc5b4841a84432e6c11040a38146003a2e3c39d0b5116fe26a878a842b09e41b485bf042a0c2a2dfc27904b6) (ReplayFast.packedGroup 6 0x4600884d5008206e4175804b0e86138c04b8043062a1f04193846d00f60d841b1407b8482196c1e681d3171a01ec32b849280f7196c40784608087004426a80410cb60f340dc874309c6264c2908539006a2e3404180430cae0974337862f116e1762021c041002213541e68b8d05d6025c0a0865b053a0554337862f0bb2244c5ba823c80830bac008814109aa012c0218533008216243d587c1049e033403d829d017e0fec0808827060d010e17580110282012c26a809700860c9c13980d909fe13942a2824f02a617943698bd914c2096c1b48337069219c401a862f01b6209c30340d98022010c19382730282135406c846d0316156a06cc01105d6010c17981410096025c3f0876b01b21c843bc87830efe064c17a40d984e60c9c1758673066e036448e830a8317148429d853911be19cc01a81f90f4d010e00884d5094e1d0c27180970166062c3e081f50a9a093c3a9804307da24ba127c4d50f560e4a0fac0110096062c3e084d505d6300c290860d0f56139406c418b8022050426a846d031623842ad418b89c61d0c008846d09aa129c04b80b309fe10dc33483150a8a1eac1c985e50f9e010a069cb7f01a504a609484c481b32d1401540cd80221354253874309c6025c17580b307620f341e2804116fe03342aa80430aa60362066c069043e0332021c04304ce1e7447e8339007e27fc226800180021a82021c74f0e9a20cc38b403f84ce1e7447e8339125e27c44ff844d0d4200b4021803f0d8e194445082fd041217ca06cc273064e0f141e48035068e1cac45681f501b9034e034829c80e7136c28040118e86138c04b814109ba0044069802908da03643068521095e096c2a382eb00e60c9c423836881b3034c20e801109ba05043a184e305d60a1427f851b00e60bcc1b386690cca036425e8763165e03c427340d98cd2168c3ba40d389ba1f04280801102820bac3ba876b0ef228ac0418a91019901ce3ba80730106033402980d30b5e288c3b140d381a6282c3a540d391fa14943bc4073925e28ac3a5401189ba050400885890e86138c0698073113a16dc4ff40d38282004426e80d909c61d0c2c4824f006a11ac2ad82eb0fc2062c27f80350cca184447f841311ce034c06e84fc849f1f04088807304e6154a039c75309c20bac133892f13e20ce457080730f390366008874309c6050426e858905d61f042de822b09c21d4c133892f15c20ce43ce89ff00e7020c3f58a05019a1a4c01684ab00e61ac436386510056053410385f305ee0bf407880d880230bac29a8537006a13740a08a830022148418c874309c6025c47e8673049e0c9c3a9424f866e16f41b487490e2e1d1c1278955055207122dec347047722b411d83688b47056c4228b2e8a0314045ce45478a02151a2c4c46d0a26156a1c9c4dd02820bac14d829d030205e403483050aea0e4c1e2846d06fe10bc2ad454780ee2e741988b4889c7138c28fc2cf0e850a065bf84db050114065bf828180ee0a020a9c6530536218c0a9818489c7025c390449382aa085a134c53904d101b65bf806c84fb0b8c13e42f58a5214ac5448a0d0426140c3c8849306860bd2249c6af08e6124a17ac21308e61234247842701f219ec19282f50a5614a43c842f589ce0bd4339448784e206ac45182df16a22b9c0aa829c88c31d1c506874a86eb169c1ba87bc88b7142c49344298bc205fc14d8657102e2dfa1fbc5e116350dc626c8b49063701d40ed410b82820b8c26e85e10c3e006c46b87c9013a140401581090216285c01a846b123e183218bc5e108a90b4e03b8ad502f62d2214ac27916650a4602f82d2851b0e5424e428381522d52140c395094509162bc8b550bb107a62b989c6830709c453c414596fe0ee2069c57f082a0a045f9818a81830ba4376407f89ae1fba024c02b161a1fb2003c9f5063619a4214807f00920984142831701a61de40038483068609140c1828d0ca22e543f88bb0800f1de4179828508b227d418d866908520124108861104c21dac37384d901f603cc5ca880308c20514003877f050603043514007842220d42c481e90ca21b1c23e847b000d01fe024831b04c21c4418b89f50cd2034c16b86f5118e084403f424584c2012418d866913ea10a40c1865104220a4424386e701a701244fa8211063619a421484e307ed032606480cd09ba0082024c26106360a5444789f50cd20b5c21480fb009223fc3bf82450bd619fc34a868d0d4e1b1c22d848700b20dc2024c31b111e0b5c38882cb0e86098414a866909fe0bcc142845900a60b144d3876b02821f6c2438775111a0c6c2a382f3050a116413086510aba27d430882830b461d7c5ef851f01a620a4041878313e619740d580490b99147e18d866909fe20da271c31b0cd214244fa842904c2138c28f45478ef228343b5451f830619421d6c5470759138e2718481028a200a1b8c9eb0ca109164e6877e8307084435283708267091409940c180a60a540ae81830b5615cc06043718b121a5a1b7c36f06e1139601480250a3d124e33d841f084e1394249455381ca1eba25dc2710975150e1388baa8a83168c43b86288a4f1594136c26d0ca10d9632e84b906ca0af21f3c61707cd140623683a107fd12f64698760896f09c44038b7e88bf01dc22f423d847a0da2035c06b094112be019802f0a81))))) (q (q (q (ReplayFast.packedGroup 6 0x1284323831a87ef15cc0a080e10a72098419482b084c305041668261081a2cd4033802a84c32bcc01a853709e9038620984e104c100f64f78579007a181c2098415081a14e401a8b3501c1072e2bc863f03950f564d689d082db16342c98565041e05b21dbc3b7096507ee01a8b3b0aed019e06f81fb021e019c20a84fa813f027c26a88e8813717741ea809a8617104c27a43098056037c27b4261859a08f620980758a6a13d2021c1db00ea010a113c3290656076a112c40d09e9072e209860683731444525417d85aa1c82086ca4b0bc2135c37b84d71316014c11286570aea011c0868b0d02fa086c1138311047a1cc413089c4821b0b14112857509ae262c1ed86570ca62dcc08685e1037213fc11e8309124a0afc0e5886712dd08f62f083a3047a1e1c32b8231094a257442a43098bc22dcc00d830a84c309843a9410d8bc204342de82250aea13341fb83db0612130a34fc65f0972216c15e469b81ba13da136c26d0f1d1a5e2bd83d306fd0b3628985150055071600982cd03891a2e072853709ed1a1629084f68567065c159406d87420e5c3e0806d049d19261fd8a8a89bf065426f46478ae2177446846458e4e02ba319c87f0cbe21cc17e4401880213d21bdc37b01b914f631b867088a714f422980348aa313d42a884fa8c4f15f45ea4605837a1322170c57d0af609c417081ad1262085a2ffc5e10b55085e2b88216851319742be81b1051117f626889ad15f200d2028c52f00a2227a2e4c511093915be131856e85030f4c1404215868a0852026c4cd0099151e32a85c8836b24540da44e1804a21f2004c4e10011002e270800a882f138420b40ed89c203b227dc4fb0ef113de27b877881bb03743bc453f8c0a1de2207c40f0ef1145e28b87788a3314643bc40df81be1de2072c0e50ef1102620487788a7b14fc3bc45378a6e1de229ac5350ef114ce29987788a2b14543bc45138a261de2288c5110ef1104e209877888a714f43bc4405880a1de220ac4150ef11036206877886c30b2c2a342818afe0d8210ac2e504290136140804c84eb0c7413a42458cba09121d6c4530759045e17181168093135c024430785b2207217ec65f060d06e65b982fc836b06e40da45f385d228a2125c029049517964d68bce86970d2c412455396ae154a2e9c5710bf901c62ef8070862f0b7c18b421985ba0862237c57108dd173e16f89dc886b195c21a4379885a0de22e6c2e913f515b626b856c820f17740834255868e09522bbc57911e107a631181e889fb15c44ce44f589ea1de227cc4f90ef1128e27e877887f715d42bb80a6862705c45e042a9801e0aa418984a286cf0d9c2e7437b8aea1962070ca6501c10176246848f00ba2792185c4db05f901365bf87ab078a01343e542c797f601345c642178cae085a0ffc2c704be2b1c4fc83fb031e1e4a0a8c15103fd04a60f9830b061e195c5328bf30f4a0dec09445c7935a12fa2e1c63111bd00fe2b88a9a807b16045664039807a00e2000c7eb04ce000401f45bd899a262a2c5c64b0b1516de1e480348b4f15d42e345a384ca19f22d0c16904590f7e13c81148153196c2bc81ab07be2d5c5528a3717c202a45aa8b628b1308d43684587867e2a820c2c32704e60a8414e82e90309160e30c86c885770b7413882ba8ad70eec2abc699144e0d720bec5e102f90a3614682a88aab07e42b986268aa70b9413c83648a9b24bc4fc80850f29151e12f89f08a8b18cc2b382f1111228b445881230da114e61a386468a03186c33d413580fa13ba089c11302690c36174830c89cf21d43e889e10a762c52272c07716920cc415b44e38fbe0aa2262c02110a112f633d8684895f157c1788158813b04dc04e4493935a24ea230c4c7002103e607c832488ab178448344518ad619f2226c7e902b61a3a0efc2e903bd08962bb822480df2dfc037427b8abe1fe411b8a7c8007000c13d442994660c3a1ffc9a5016d0dde16c894e84bb05041708327068a08520efc8ab02fe275422a8b1d0b4e184421c825d16fe0d541cb839d06ee01f400f87b503be13ec0c684290b5e1cdc1ff870488532a2439d87090e960ce41ffc2d10555074e0e98b7c87f7097c4dd43ed95c2063c01f417d82fa25ba1f4c9cd0d190e4e1f286d086fb1c2c061873c86cf22a44cc42178afa15ec0348216855b29243ba403980720ab213dc27b0721091e1238658861b10a443783a10f8109d618f892a81c3038418641b7871e16420a7c14f036d02be13a8aa280c3016403087a280e30b8c03881ab16b5027604e80ae85cf0b9c46b436186f60f3c41f434984e627da18cc557136d07960f283a5077109ee01186d880f709ec03d430797c2029c50a42fd87460fec1ff845106fa1bda09ec57302790bde13a8b8e85eb05c442742ed84e20fa215bc2ed16f50aa600784a0851f15e431f860e84b7130c40486ee849f0adc5d6424180f208c42c1802a847b05fc2f0896e809b04c4026422196fe1f120fac4390b422eb20e9c5750aee01a20dcc65d1319064e01982e316ae20120c5c165064228fa0aac1710181054e07e86e6820308843bd40eb8ede1d643df873c81b7301c14740d98c32185c34640cd82f2270a00bc64d059e005c07588c90d3902b61c587c70b1a08440b6407b857e02b415d404b961a161c5874043961a2782020c2e90851) (ReplayFast.packedGroup 6 0x16c3bf40938a22045c0728415081a07e404941178a2213d2088c795033219b4155405b800a006c08b87310f06120c14380070ea61e14052851100b614cc2a384f503f20d1c20a840d01272994488405b8abe1dd404988c30c9e016a049c595139a024a052c55f05e2001c3a989cd014a0eac3ba84af022214ac09785c30e860d3c2f2413b82760c7c518413b9396157c178859502b224ac517411b8996197c13c834b0b8d045e00d80050e621e0c39081690fa60e0408b87750996172400d84cb0e4205a43e983810abe27b430880070ea627341d584af022204bc29587430b86061c2f285ef0275045e0b48595139a120c46680938abe058c049805a814b157c23c865104ca046a04fc6a3144500f63a488eb0e7100163bf809f000a1cc400d85110906001c3a988eb0e86097c4f8812f139a001c3a980a50cca199c0a9841d062a16b414380590f0a2cc42ae803d066e21b4316868b115e122410d8b5501ba1054307409f813e1dfa052c611007a23fa04fc01b000a1444398848308b21c840b48287139a251c3c2803d0c22199404f86e6807b00f44f78b550a6e0392002c77f0e6200144e683ab000e006c24182870ea61e1447585790e860d84097810904d2132c052866509fe141c33d87910a5219bc317832d0ba21272052c65b0c22186c4f7867b006a26b43c884bf098614a41e98631014904262d68775007711e42928a490fd20f841f2863c800b1dfc398801b021216b424187210cca142428389cd0d221b5c34a86cb0d861a3433d816913da0014116864b13d604bc3fe8791007614a4500866e82131cc42d6801b090604242d087210c3a0eac30d86950d96094434886d70d8619ec3098169000a070451f812f031e198c3c884810a52111a084c2a50e6216b400d84830756187430d86950d221b0c36586d70e4200160b4822d04a207040cf80050ade15940e381b6813f03ec07e829680c30ce44ff858880b303f42c78465041e1b9a00dc76b0efe006c0ab873100b201844ca817d05ae0284388401b8e62006c030877e80371cc44ca817d05ae1c4426e8141013e027430f801b05ce1dd4041805308e20ff424883b107020fe4235846d006a045c01581090325055e3bf873102ae2654131c17d11d60936003875282af1cc4030c9cd02ae193432585650ac6116c03042378646254211ac83b107228b411a83be814302844f9849282c72b1417889cd0776016c23d847d0ff2193c02881590d320d7449a88c30d060b5c00a411b93922b144e68595000e14941d58a230d1a056408d867706e612d2049c47b08fa008c34686d90cee0e3c0b1405b958a0bc44e6865113920f8412f8265077e0564258827b012605a416a805a83df142c1c3888082d70b5c1a18aad105a2684328838304c6099426a86770d220c842878666811711c455681ef07760d0c16b89a1010e0e0c33b808b0d1a046411b405980b2157c1a1824d139211c40b5875480b31dc43ad847107160d0c445897b0a1601642a489eb07d1055e0ab824d939a0d0c126868d1282194413289e505161642369c3e1089916861b085a10e291a5e20a86968d9314cc3cd41018f02040235eca7105f914fe1ce853e8d73220c25145bf870e12522dbc4ff12ad0a3e147836596ae0d92147c579054e104414781ce813f02842df809f13e616da303c65b0c0d1abe000879c8a8f114c07243f38af2196c32c8b7f0a8e10541e985e90d2e0fcc16346a588ba2352351c3f10da11a8620a84a281cb0c2c27b80e50069194e20a828106fd191e27a84f715762eca210c65b0af2108432c844b87a60b1a156c7430f0a1e0c444872084731dd4292876b055a288c4c289550472112c08f863c885719740d58b61154a0d2c1228b5708560c2a313c8fd101e14844d784f48b171dd43af8ab70f05096e32d8269099621d412d44518efe24043c2429384861144328406180c2162c14946078af2091a040c9c107b6092c04045b384e20b7c063459393fe281214fcb7f00d20a7a2c4c9f11661118e3b587310dea1c421fdc65f0a6621ec1fd84c2833711b41d0819a8247048c2c442838a6612fa101c203050619044d6428384060a0c23142038af20f3410185928b631d4c3a1872904ce27fc59586508337103421e414b8296066a196c3cd0659168e3c786de865b0cb42c9c9ad0f351526328828b0f8d141629b8034812314bc0488954834314140d044e180aa021405a44d584c6168a0b1c1630b21087e32d8bfb09860f4c313821e896712944cb84fa873f0e7c252449f94461dd215ac77f0ea61e143a1877504ce158415a44578cb60bda147c457051d0e7e27d894509ed03be21980ee86bf103c03a42f580ee0e7a032c40d0aa2019213bc4e3005504ae47b8277054103b6013827105ea12941cc80a7023a0d7c09580ec873f0e7c24f407b834601ea1dbc52d076d10b60918ab0872b06c403d4065894212942a4842d09e900e601c8064817b0e5405e448989f61edc187441b8ae2176c1e6841a88ab2dfc59e800e8847195c2c0857f091108061008551054507960bf842303c904b627d84f5025a220a09bc327039627bc29c803501ca218204fc137013d043622a810c8623103441f42498cae15fc06e831083f7072c2068b0909f613d409681fa833322cc0cc85690cf9066645985b30b620664124431b89b2)) (q (ReplayFast.packedGroup 6 0x1c3a988eb0e86097c046812f0de60d8446380db158e063445e866f0a5a1a7401687910d821b1c33d819d03ce056c0a6876b0bf2061c3c240178e62002400185ad0eea001c3a988eb0e86005c005c03b020a002a00bc003000a001c3a988eb0e860d843ba80670f0a041400b876b17620e3436940178ae2136428880ff093a0c6c0d281730eca0e94314400980120b144ca801702fa1cc200bc0030cb609f405081ab0036132c13483eb16ae1a7c01a811d0d8a195c12b83d3074e12fc0c4854f0325002603580030e621d0c12f808f00121c4400b876b0996001c3a980db001610843c2400b87560942004c06b0e86023c00180050166025422c809d09a6050432d8b7304d2010c11380210a720f5401281eb005e0c3c004800b066a032a04ac4d301661d0c04787310006001432d82ef0136025404ec0630ed5025626981410086001c1ea82550ea5023e398825f0006001432d84a70d9214cc003875f0ea60254388808f0ed6118c1a7805f06860c8419f83410592027c33f867b0d6e1e440498a1b08861c8405a85dd010613241d8809c813f142c2df409d82ba16141f1838106de0e1c2d5816f0c22051c332848502d5025629984d3043d024e02f83ff0521023e299851104b62782045c27d07e901ae001800504fa0f7c22c405b8cbe1344132828280a314cc49d4039882a24b200bc47303fd000e3c18731000605f4390824d00b60bcc00b871100721dd419685450d5a1e1404f87750f061d0c356834504f20bcc39880510ed62ec44178aa709fe01ac044c68b047a00d2035c2f30456155436888108073005c38887830e62000c0be824d05e61c8402d80390ed6017c0af85450f0a15cc43d874304be06544fc8587158e023c3c8808512ce250a01cc4a7002e1c443c18731000605f4390805b049a006401c874304be06540c58243158e022404289b50b0e250c34e80e90c961b6c1bb825280730bcc13c865f088a15143c240198996144452583fb0421005e3c18731000605f412682f300b61c840a080190eea005c3b58bb1043615140db87850e8615cc10a832b0652277c0708260802f1dd43c1873102fa016c39080390a4611e4035874304be2f9c328842d002d01ae26c8141044e085201cc4d90282144411380ff042a1984432401981661e0c398800302fa1c8402d824d094e134c300874304be06540c58be7118a2b1c19b8083023e00643b5821b0a6613042c3808f07621a4c3c885b50d5619ec32580950a16123a00cc4d30086089c5cb802503e6188c181812880071cc43c18003132a0b2c16b87110032042c3af80070ea618043ba86ad156e048c033878480331cc400182d70e2226543c1801b0efe120c26c8287000e1e143a98279068a0294068809d012614840354003837e1cc43c1805b0b0a001c3a980390e22035c3b5805f04360d0c00181110eea2ec441786ad02b61f8c27f80d500320eec04540198722006436c80bb0d52286a06ac36b077a0db4258852101061a6c0d187a880071cc41a1871100b616143a1825f0b0e04bc06d800303de03543474003859204bc2c3825f0686017c08987ff0c721124001864b08ee11d42dc81970ce9000e1a1805f105a1244328850b00061aea06ac63905e222cc325856901aa05ba089c6930d3a1adc3438113153904461718345023a058c2ba840f06be0f3c2db837e821b135c08640d780721c44398800700b61e0c06b87750d5a0144256809f813e18ec52440518ea61e0c2888a4b0d161d7c5c9805110761e1411e8539006a024c115852114261b4433940d780721c4439880070ea6016c3c1811b09961d0c086825f0b0e04bc3af88c701b608444da82430d261a743c886b10d6e19ec089850709c2199408880d7083e13a2108c4cb0a220a2a01cc731000e1d4c02d878300721dac10d82110e86097c033878513462ec43c1805b0e62001c3a980390ed6086c03387850ace0bfc10887430b0e0d0c29983e70645019e177814107ee188c4ef82cd0656019a108c03901661cc4003875300b606fc3c1860102161dd45d8875f0d5a2e4c02884b10aae020c31d880b0f5100e60598731000e1d4c02d81bf0f061364086875f01a21d0c4628587025e00e43ba86ad1726155a01cc7310e8604bc2c384d909060bbc0a080b3037e08444da8043044e00b434982b10d7e1a9c19b803881a31d7c3a982a50c020d1406887750a4214b455b812301261e12035c51111be170c337823d00d618bc4428034852f14bc19e8672842314cc0a0851100861a2c2ad84f504aa113c01a416f8d2a1a4435f816f0c2a19f206dc3210cce084406d40398e86097c4ca805b0b0a00e41558b950ffa065c190816e84cb0f141e48b570dc50946132825083ff140c416416582ca0a5a05bc50302b6288c35682750cd101561db80b700aa07fa1a7c12f06c22812196c25f09bd0c8e33285f509fe1002045c51d01150b9e38c85450ed10b563ae80b70e1d0a2e299864684cb0d84097863712921a62128c0d9151e1a3210dc50308e620b403141c18a8a1bf20dbc3e10686161c4bc81190899067e28c85170055048e51688b1024620e2035c57f00d5046e08d834502c60f3c3714199868a21720c3c5790a221a2c11e8b55006a14e444981f90aee10545dc41698c6e236434c416384f2197c1e1834b10b5055e30e850080b7) (q (ReplayFast.packedGroup 6 0x15cc1cb8b80801b06e400680a08017000c3a9800105ba02140058027004a0ccc28a80e7030616ec2eb843b016202ee20a855081631a1446f40a780061054100400b800600043a98007049e144c00580a1014b15cc065840d014a277c41f40a5806214d455a84f881430bfc180400b8a260214005846d05fe028430884310fba000c27c860d00fa229c0c140a1800611b41d0800b0a26248c21e8409011e00dc17f84f1067a1dd43c187210f0a064411a408f800605fc2ff40858006120c0dc85110072093c20e83a5094a08c403c86110cca199c18e815280f3000c0eb85a902fe179a037c003074a0e742cf80e28073000c288813f066601e408784a5015e14fa006c0030a2215cc47d823d00de0f7401c4007894e1d4c052800d000e023c60185290e86099c19c879d13e224bc05d84f10ed61a7404285eb08e60a4c31e408f800600043a980a5001a0b7402885bb011e13c40488633066e1922047c00305ba01442dd85850bd6023c3af876b016208bc5068a89063a2942047c0030ae6014416e865f09a20c5c1f5801d05fa17141cb8125097d014600184c701421312006c0a5094e1d4c000805d0e86000c16e80510b76003419983d90c650036001805105ba16ec047865f04e214cc1278513001a13c419b82bd014e2bbc20484f8801b277c00640cb805215cc4ef840d161102ee19c86ae801b000c0148573081a2bcc5848453001a248c41184f4816b0b5438f40a58006000426581d503b600a4127806b000602942f3813d055901ae00183a3132201ac2de40a58466000c174817f047e01e44ef81e4813f084c04f842709190256548818281231be4001406b8b2e090202fc26709561942025c31d0cd500063bf804b0002017c05a809500bf01ac025800100be1d3c39f87710ece02441338339165a15842c4405f80d6012c000855f0d9e2b1417880a5010e0a5c0ac831f045e19a402f8736814b1d243998ba90e8e02441c6844c80d7012c000806b014a02d63a7873f0daa1dc2052c06b012b04ec3a9406b8006012c0008511009e01ac161874e80d7000c288804f0002012c330855f0b2a1b3c56282f10ea601ac47f88fb00b6021c14b81590d3a0c7c360866901f603cc07b88a10e021cd41dd83070b6a09ec0a5814905f5021e02e873880b7000c26b828c80971dfc3c1855f0d9e1d4c0008ac500961dac3ba8bb1045e1b4a025c003027616542af86cf00d623fc30882f1158a0b741388511009e08f402d87750e220a5c0ac831f0cd203ec07b80b50106021c15c83d7009620fc20683b880b70cdc5ab86730a420c2a025c18d140e1fe40a183be8003016c253804b0ef61d3439e800100bb0ce4133809511f9012e02d804b094e02943a787670176272c02e806281771d3c39f833904ce2fc404ac9f10fd60252052c05b0096129c2af8ac505e21d4c09d80a50a9616c2052c7370b5e099c2c9409f8046283407c8a0a812b27fc298405b80b61dfa049c3070916252a02dc05b0f05017623985031416149c02b805c80b7157c025859500b61d4c09d80510e421dac388808f0ebe004c1c587c7088228940b085a2811f000c32f84d107d61714141405b800616542af82dd0cbe09c402581bb069626b43a9813b00b6007c03588ff0ed6178c3af87c702ba078c12c82cd044a2eb2035c55f0d9e19943338ac3063e054c1c2868d0c1209b2025c06b011e129c0258753000e000438e873f17e20fb4133879d15c224bc29489f10c7a063c0428791127219e2025c0030996144429984a1093a0e043a98093022e08944cb841509ee012c14687ab178605d40f8858112e101ae03580950ea501ae265851100d6128204dc00302f605c45868276811f026c3a9808f094e1e0c000c007027626d439e8c0504ce0ce457080010486153204dc08f00060b7c26583eb0cbe09c41a583b9135a00d428d80ed097e11a41e7836308a902563c1813b0efd023e265851109421d4c03584cb0a2212741c0808f012723fc3c083590b1a2e6c3ce408f800614442998117044a10540a2406b8a660fac5e184f680cf145c4c7405f81e6228202ac00300ee133c28c85170b9900f6001827112fe23dc0078bc880470a14001401b8652233a005c5130c42066a004c533059a0894184400380061cc2002c53508d61832001c005132a098c0014007867a28ba002c731000a0024003800b0dd2005e3ba8711093e11e429283f1095a1fa41c940058012001c0058459002e000c00285850eea1c443908bb10ed6006c41687e300be056c0d7874309fe0d1401e86d30cf6008c1f286b50db2148450d80b501060b04049839100870dac34d403d8642059200bc00b000e000c002800916e6116401f81870eea1c44390875f0e861e1412f808d08ce0152005c731002e05040038003000a00242d6877508b2149401e800b0e8500f632e82e50fce154c10a829501062cd40d88955035a1dac1e88402802f1cc400b8141000e000c0028571001211643a1801b16e61364288802101fe1a2c541837102ee0d6c13f401b84be1dd45d8876b046e25e4048811913e2113200bc00700061164172865d02821f9c2a98215052a2cd40d8851306be06b2003c731002e000c00280090036001c017c7750e2212b43a14007854a06ac0838a370106001c515803c8037000c00285dd037e15c42d687750e22) (ReplayFast.packedGroup 6 0xc7410687450e2e071c381406f80061444027803d000200e42b881d700de000c25284a10b3e0e74110406f80de248c1d28b5900ef1d0c3a980c300b901be0018511001e01bc2d389530482102418c40618c2e1e12022c0230cd203e424a403d807a23fc332806101b600f403080051776024418e88ff0cca03f402280b680eb000c16e82710cba085c1b288a900e901160018001094e14cc02e874304e20b7402880770bd20a24022800305ba09c432d82bf0fb213241a681b280ef000c45183371022035a030c003000a00f447f866509fe2eec18a800100c201dc02780e10cba09c416e80a900f6060c4518b61001e0d3457f40e1807a0ad2043c5f1000501de01e800511fe199427f8bbb062a000404380a900ed0186241803d000a2eec048831d11fe0c54332800101c2054c20e842500c2000c47f866509fe0ba41dc85cb0caa09c4313835881c3120c01e80051776024418e88ff0cca13fc00080870996054c2f481dd093a10741d440d58906035206bc65b16ca181203bc00309fe00140008457099e132c4f082a908961a92030c005007a23fc24180010cce1994048831509fe02a403b803d11fe199400085ad00c2035c06a837c80ef000c03b849b173a12944cb812c8153000c32e82ed0151035e01e88ff000216b403080d500ba1cf206ac56100b1018603087408153000c13882dd0a86060c0ae805301522a343ac871b03861c2a054c00304e21d7438781c30e3d024647f8bd90cce03f43a8874d0ac21194048403d8152000401e80d18bd6042205ec00302721974138840b06960ee431f8029080e182c52181fd0baa02c2054c003000202a400285e90c0d02a600080a9014f17ac02a40878006132c0ea809b04d20ba432d84cf093a007c0778223006a06a45b54055800216b402a403d800a17ac00085ad007a021c30886670cca0c5427f80a70bd2015400185790cba09c416e8289039e0a8c2a885fb06cd029e04386110cca13fc2f580010b5a0154001827111460d3421540878bd600042d6807100ab1d4c0308742807b000c00280010af2196c02a86110cca13fc01e8086814701f42e6403d8006196c09c803d099e0fca02ac0030002196c002857900aa17a41234055800200142bc80550146000c2bc865b1701028e3298379075d015600182e900e2196c2bc805501c619643e0814507a6194c0538497058d021e421869717010186133806080e3000c16e82710146072c1b2404d925e1d0a00ec4bb00050016000804d16e60074002861101c1013600e80050c220384001804d0022007400286110002199427f84e7005d01360028625003a1844332850301aa1daa00ec003000a1844000801d009a189441e830d00e200443338315012a02f404340958c8a000a038c06d0c4901360018005000201342ed830d0c46188425b830500da0454043406d90fe000a026c003009a004404a404d8006001443680010af20074308865d05ba01c433284ff0cce0c5402686c901a2073c1518a710aa20f6c2098218809b000c16e8271051e0a6a00ec003000a00045b981390c4a12ec00883f3010d0016000801d009a00143b584730a062f64246838113ad0016002806d012902f632d841a812b021c364800080db000c00082dd00da000c000801d009a1b2416e827111fe2f645dd80fd012a0c7405bc77f0ed62ec43c28451148e149c13789e480ff177c05b404d803a00045b988ff00fe02f415a80030cb6133402686a510d2128205ec0030cba09c416e865908de172c1ab8aa48157000c138865d16ba196203fc01d00022dcc47f84d70a2212741c08450803b00042d685eb0af2035c073801d0472000432d83cd00021d4c4078742803b039c06b8005000201fc00e802f0006135c32d83cd10ea1f441f7856d135a14ec0ea80490156105c320892080ff000c00085df09ae01fc32a8b7f03aa01241e380bd11e6026c19882590c0608a203fc00300fe0ee2073c0050002035c36480878ea6021c061c71101861d0a071c5790052145c0fd40d78002001406a80d7014501b62ed806d13ad035e2f580010b5a080c11c40a380060b74138865d03962d5c10c82bb09721a7c51981b1006a028c09886a081ab00042bc80710cba2dcc01e40d18cba0e52002c00300020044175827105c20d9406880d501ae23fc00280e18cca036e281876a81af000c2ed89d702061692002c00300220004175827106ca23fc33284ff0009035600080b3013a072a068c00305d609c41b283cb0cba225404b8b7300e6175418a8331157a09145dd40cb80062c3417a802a8177059c19240b7890e000a058c00305be01ea052c00300ee136c4c5404b8a0611cc093833b0c32012a04ac0030e9a2afc3a8409180461d343678324801b15cc048400b812a000a003c0030996075409e800d00d6179a000c753000e002c00087430672127a000c00b000e1d4c00080a50f061dd405b876a814b000c16e82711236093c01480490b1500361d280290ae61884024807880171d4c000800b001a13cc042c513004e0292006c0030ea6002c00080b10f820214006851515a60d5405d8b7e81631e0c3a187130e4102160008007001602840018041055900360018001005606043e0800700161984006857313be07a44a68c030a4202142f38bdf15a620fc01886b8810b000c0158181129a)))) (q (q (ReplayFast.packedGroup 6 0xc9c14e80530f9a0014505876a800b000c175800104e60c9c002829d019a01a43f081410a261a2c1af8539047600d2002c00300021f34059809d0efe000c005800104ba00443e6876b0ebe008c1c4838b00020bcc002850d002a23fc5dd88b9017605b200ac00300460e2400082f30e421d0c00a8783026e184433380bb12b100561c581950abe1f4c3fc826b076a28ea005c00300021f34059809d0006008c04b80010f9a1dac179800b11fe2f645dd850d0a160c9410788b90efd002e001809700021f340a0876b037e02cc00585e30ebe00543ba84710fd20f843c183bb003a1d0c2c38556803b000c2cc851300060c9c0c98088802b000c175832709a614cc004817b04b20adc17c81e3017e130a005c003064e026409b40058cd21994109800105e6186c1c580448003000400a801f002a00040028743059e1c82002c003000a00940138271003a005400082c5005a19741b28895028200c400585130a6a101427c403197862bbc064402d800a009400e8051009a11b4059876b00c6021428982ff0fba1832012c00304e2093c0128304800b0054000801f0006005400e80010166001410e80110a3e00c2002c0b3003a0274001801d00a200b400082c504e20d9421f80330ed600743a9875f0efe2ec43ba822f0712272c1f0800500721e12019c03302821374235805d0ab613fc5ec86650c2201c2016c003003a00043a9876b005a1dd402884610e861d7c1678058805b012c3b540218996076a00ec0150002007400fc71105b21c8200ec01500020b1400e80210006050442f401d80060294039849b0662032a00ac001002a1704001802d002a007c0df80b3012e050401b8003012e15c401e85dd09fa21bc0bf83750caa00743158439036a29742f940378ea600c63af877f0ed60e2c1c489cb045e12f2016c031002b000c00a8001058a007c32e802d008216cc02a807b11460d341388b6115fe00dc3a980830ebe1dfc3b58bb10eea272c1c48527045e0ecc3d140558006228c19b827116c2204402f4041800609c432e81ab113201fa00ac003004600b400f88a3066e06ac2d9865d054a06fc00080b3012e0b8416d86cd0d120054338862f0bb20ec43af877f12d61daa016c003003e228c1a6840b04e22d842d9865d00020b14134802d017a01ec57f88ff07b6229c14e401f8002007c2e080b30002007c032806d008206fc02a87830ea60a643af820b17621dd431c83e10ad50156000801f00da0b14119800309a605fc0e9814100aa00a431085a9086610dc1cd84350ab60a7c4d681f706250156001817f0f822b4c10282f916fe277c01585f3050207b42cd83528083000c0bf82c50022178402085bb00aa077c3e0857516fa0e840238053011e10c42768a0b09f501b60018065003e06fc00087530e8617043b580970ebe012c02cc7830046016447e8339045e0a643bf8a050abe165409082b30159019600f803180021704016c4e50005007e0018031005a007c1ec87c1062a01341d087fb011d01360058085014100c6001802d003e0f6419984a900020b140dd8a7106ae0472016c003003e0f643e08333062a12a40868231074a1fec03c401f80021d4c016801f0ed600c43ba804b871a0a5c3c1804d0efd00c600182710cbe0d2c4d6804b006217f43b5843f0ebe016401d8bd909e22eec285827480b3140c239888b0efd00ee001823d0826145428980a30945007e00182710772146c00082c5123600a402485e30ea600b400f85cf09c6132c3ba84830ebe00ec17f878111fe2e7c5ec8bbb1492016201dc5eb00ca2adc01d4065800609c41dc851b00c900b6001802304e20a940df80b300a20b4c16d87750ed61b343218297005a0a643c1405f96ca06f202ec5350a09015639b82d10e0901364e584ae8097000c32f885b043100f600182e9018d00e6001827105ba01c4308895903a227a2002c68d125614f2000c039000a184433280db007a1d4c00286110cce0c7433280fd000200e4026403d800a0004053401d8006277c19985710bba02640ef40018006184401c8001007a15c432e827105ba16cc0fa81cd059a199c18a818300de0a6c03e85bb0b3a007441e841914e213e41ed81330fb1001601c800500da01743a980550bd61d0c025809c80bb01b401c805d0cce199407e80750ea60c74026c7850ed6082c02687431806142c31a812102d21a3202ec06d000216b43a9874318061e74133805d113a017c29688c90bda18f203ac0a700db000c002803d000213f401c865d04e20b74005807100da199c332831509fe060c14d805302ba01bc00182710ebe1c840e1871080df000c16e8271053605e40c0857106ca01d418280d30b3e1014476406d8006001401e8039000201843a9875f0f0a1dac390806f0c3208bc334867f01b219ec18a86b700da060c50d871100a60c1a037c0610ebe1e143b587210c3208bc346867b0d6a1b8450d806d01261c42036c00305ba09c404583650eea10fc14b89770a79002e3b58a0d062a002a025c75f0f0a012c3b5404f8ebe1c8438887750f7e1d0a01cc03d009e000401c806d005e000c26580c4809f000c17584d908bd00e6001803d0a22013c037803903ea01da01cc003000a00f400085d300de18443328667062a00e44ef8511009e120c048859d0a8601da048c571103e15040ae841d02a6) (q (ReplayFast.packedGroup 5 0x102421e837f075a13d2001c001000a196c02280a300da02ac3e880670af62cd40014069803600040168a4101a201a2043c005005d01a600081870035017632e80870122024c2bd80dd073d00ce27f8001004e00b40348053006612941538997011613d41a3805c80d3001403480d50e1603ac38d4069800a1c3c3b98741011a02d2022c65b005a01b405680a30af60374034403b80020bcc17387668037000400d803b013604043c088ff00020bcc33286670d9e119407e80228037006c022808980de1daa022c01b000a000401d809b005e006c01d80050002026c26584a70e861c443c180b3136a161c3bf86810dba1e442af80bd0d9e1c840748157032a14243fc81c50cd20f04078847f06e613aa00dc01b00121dd4000807f008a020627f80888037000401d8009005a009c04d866100da029c153808080130004016802700fe151c27f86650c22002400d81f30a720204208409b804e0664153807a808b1dac1c6800105e6199433489b100a100ee022876b00761e0447f800105e6199c5ec850d0a16026a01dc00100fe0014022876b005a01bc044805d059a00ec29c801a80df140c03786648137008c36782090ef61df45cd85f680ff0d1c0fc808a80df11cc281800105e6027c334404581361e04000801500fe0574016804500de02ec05280490b1e2e7a04dc001005a009c00a80970132028405d88f70cc200040168015008a01fc0138005068a13bc5198a3703920da42ac809a81770294000802d012e02ec03840bd8cca13fc4d940bb8cca13fc05bc4cb013902660378098814b001400082f3014a005c000802d002a01fc02284cb013502ce29583410ce5029647f8611000200b40138015012e01c40378099014a145c050831114c203941cc890c815f0004016811480d301a40cf84b28103160412440038102000a056c6a5000502a609b8002814f04ac00140a58846000a051c4570005028622a8002813b138c0014099830a000a04bc1550005024e22e800281230bdc001408f849e000a045c349000502160c18002810702bc001407f8182000a03dc543000501e61188002801f003c00140778b96000a03ac1d5000501ce0eb800280e30ee4001406f83c2000a036c8bf000501a612580028047008c192406583b2000a031c7c30005017e5a8800280b3228c00140558b76000a028c023165d01361978002809729b400140459236000a020c8ab000500e63768002806f0b7400140358f42000a019c2a1000500c614e8002805b09cc0014027864e000a012c1810005007e0ba8002803b05e4001401585d2000a008c2df0005002e29984f4800b000c175800104e6) (ReplayFast.packedGroup 4 0xc000802d000e198422240078012022400180010082001a006c00d090600ca006c00d00421dd43b580030002237c17f85211492009c026808500f6023c277801d008e145c20484f48043003400180010082007a006c003001a120c0028001004e010401b804d010a015435e400d800600340008041006e013401d80450041012e03688650aea1a6a024c4cb00ea0082022c029004a012a019c001004e001409a8084803f000403f8027000a01ec01b834509de053c51982b88037001400082f30e1a0704387401588e60682009c013076e02e40b480f50d66286a008c001004e001432e8037034d000e00d800300020bcc3b5806f001e2eec5ec80fd0a16008c107877f151a1e12007c00100fe02a430880810cc9000e00d8003001e0044043865d000a0004013803700f60d143f382a70851004603488ff00360004016866509fe02b44f0400f803601a447f8015001e021c001400f800a000401680110cba017c02c80b106a22bfc00788a70061005600d8001005a009c00a809700e201dc018800f07320f4c1bf842f016d000e034804500ba2eec47f8665003613fc00180010066135c02d80750afa012400f827f06b600e202ec00111fe006c434805c808b006c03480030c4a00040168027002a025c038809900ee145c04e80a10932))) (q (ReplayFast.packedGroup 3 0x148435986650b06286c27f822d146a1a7402980570106010c33e400b800e0004001802d022a004401e800916e600143c287750e861c843af804f0e22023444e80128013000c00380af000a0044017800e800f000c0028001005a003400384f111be002419b85210cc21dd40138525006a037c005809506f5002e288804a8013001c001800105e613c419b80410012006c005876b141a2a2400a806100a1002e0018001000e13c40208337001200b417984cb009201d41038029004a01ac03185e700f201cc30886650cce14242838022801300040028027006a037c00c807d012a019406e82cd005610240054007801a) (q (ReplayFast.packedGroup 2 0x140008041001200fc48c400980020b14002802d004e010401c8031123201e41a2887b09de066400f8a33019e0542003c003000e0004004800505e602bc00b4009800e0004001802d022a004401e80270012002c002800300021e143ba87430e421dac5d88711055e2274321838d13ce049c0b480d90d1a) (ReplayFast.packedGroup 0 0x4800700060014000804100662462004c0070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429178 : (runProg 6 (evenMask 217) (s2429178,get4 s2429178 0) p2429178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h44 h52 h56 h58 h59 h61 h105 h112 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u96 := (R (R (R Z4098 u32 32) u56 56) u120 120)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have u63 := (R (R (R Z4164 u56 56) u120 120) u127 127)
  have good : Claims4 f s2429178 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1054 u69 69),Z1852,Z2738⟩,⟨(R Z473 u66 66),(R u121 Z1261 121),(R u57 Z2083 57),Z3328⟩,⟨(R u70 Z664 70),Z1457,Z2334,Z4017⟩,⟨Z889,Z1693,(R u121 Z2532 121),Z4153⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u70 Z1099 70),(R u6 Z1918 6),Z2785⟩,⟨Z510,(R Z1320 u122 122),(R (R Z2166 u105 105) u122 122),Z3388⟩,⟨(R u7 Z704 7),(R u62 Z1499 62),Z2382,(R (R Z4044 u56 56) u120 120)⟩,⟨Z925,Z1731,Z2586,Z925⟩⟩,⟨⟨(R u1 Z382 1),(R u71 Z1148 71),(R u7 Z1965 7),Z2845⟩,⟨Z556,Z1373,(R Z2218 u105 105),Z3501⟩,⟨(R u112 (R u96 Z784 96) 112),(R u63 Z1553 63),(R Z2434 u127 127),Z4072⟩,⟨(R (R Z973 u52 52) u148 148),(R Z1768 u3 3),Z2627,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨Z440,(R u57 Z1223 57),(R u71 Z2004 71),(R (R Z3050 u124 124) u127 127)⟩,⟨Z618,Z1404,Z2276,Z3690⟩,⟨Z849,(R u128 (R u96 Z1628 96) 128),(R u57 Z2493 57),Z4113⟩,⟨Z1002,Z1799,Z2689,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u6 Z1065 6),Z1883,(R Z2748 u125 125)⟩,⟨Z480,Z1275,Z2126,Z3357⟩,⟨(R u70 Z676 70),Z1468,(R u62 Z2339 62),Z4023⟩,⟨(R Z896 u66 66),Z1705,Z2548,(R Z896 u66 66)⟩⟩,⟨⟨(R u70 Z279 70),Z1105,(R u6 Z1925 6),(R (R Z2803 u120 120) u126 126)⟩,⟨Z519,Z1339,Z2181,Z3425⟩,⟨(R u71 Z723 71),(R u96 Z1509 96),(R u63 Z2396 63),Z4052⟩,⟨Z931,(R Z1742 u66 66),(R Z2592 u122 122),Z931⟩⟩,⟨⟨(R u65 Z402 65),(R u71 Z1155 71),(R u7 Z1976 7),(R (R Z2857 u120 120) u127 127)⟩,⟨Z574,Z1378,(R Z2222 u105 105),Z3545⟩,⟨(R u1 Z804 1),(R u96 Z1563 96),(R u128 (R u112 Z2467 112) 128),Z4080⟩,⟨Z978,Z1777,Z2637,Z978⟩⟩,⟨⟨Z450,(R u57 Z1231 57),(R u112 Z2039 112),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R Z627 u69 69),(R u96 Z1412 96),(R (R Z2300 u61 61) u173 173),Z3749⟩,⟨Z860,(R u96 Z1634 96),(R u57 Z2502 57),Z4118⟩,⟨(R Z1027 u5 5),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2699 u120 120) u124 124),(R Z1027 u5 5)⟩⟩⟩,⟨⟨⟨Z141,(R u6 Z1076 6),Z1890,Z2753⟩,⟨Z493,(R (R Z1292 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3375⟩,⟨Z686,(R Z1479 u125 125),(R u112 Z2356 112),(R (R Z4028 u56 56) u120 120)⟩,⟨Z902,(R Z1716 u2 2),(R (R (R Z2565 u52 52) u58 58) u178 178),Z902⟩⟩,⟨⟨(R u71 Z312 71),(R u7 Z1122 7),(R u70 Z1941 70),(R u63 Z2817 63)⟩,⟨(R Z526 u67 67),(R (R Z1347 u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3446⟩,⟨(R u71 Z730 71),(R u96 Z1518 96),(R Z2404 u48 48),(R (R Z4059 u56 56) u120 120)⟩,⟨Z939,Z1746,(R (R (R Z2615 u52 52) u59 59) u179 179),Z939⟩⟩,⟨⟨(R Z417 u105 105),(R (R (R Z1187 u8 8) u32 32) u56 56),(R u71 Z1991 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z578,(R u60 Z1385 60),(R u112 Z2254 112),Z3610⟩,⟨(R u65 Z824 65),Z1572,(R u112 Z2472 112),Z4085⟩,⟨Z986,Z1784,Z2642,Z986⟩⟩,⟨⟨Z457,(R u121 Z1246 121),(R u57 Z2067 57),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u6 Z641 6),(R Z1425 u124 124),Z2311,Z3817⟩,⟨Z873,(R u1 Z1650 1),(R u121 Z2516 121),Z4126⟩,⟨Z1037,Z1837,Z2706,Z1037⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u70 Z1091 70),(R Z1901 u69 69),(R u62 Z2762 62)⟩,⟨Z503,Z1303,Z2158,Z3382⟩,⟨(R u7 Z697 7),Z1487,Z2362,Z4037⟩,⟨Z916,Z1724,Z2571,Z916⟩⟩,⟨⟨(R u1 Z370 1),(R u7 Z1130 7),(R u70 Z1950 70),(R u63 Z2823 63)⟩,⟨(R (R Z552 u44 44) u140 140),Z1369,Z2202,Z3475⟩,⟨(R u112 (R u96 Z775 96) 112),(R u63 Z1547 63),(R u112 Z2413 112),Z4067⟩,⟨(R Z948 u67 67),Z1752,(R (R Z2620 u59 59) u179 179),(R Z948 u67 67)⟩⟩,⟨⟨Z431,(R u96 Z1200 96),(R u71 Z1999 71),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨(R Z602 u5 5),(R u60 Z1395 60),(R u112 Z2262 112),Z3641⟩,⟨(R u65 Z835 65),(R u96 Z1618 96),(R u128 (R u112 Z2480 112) 128),Z4106⟩,⟨Z992,(R Z1795 u67 67),Z2646,Z992⟩⟩,⟨⟨Z466,(R u121 Z1255 121),(R u57 Z2076 57),Z3319⟩,⟨(R u6 Z650 6),(R (R Z1451 u61 61) u157 157),(R Z2326 u125 125),Z3866⟩,⟨Z880,(R u65 Z1676 65),(R u121 Z2525 121),(R (R Z4136 u56 56) u120 120)⟩,⟨Z1045,Z1847,(R (R Z2726 u61 61) u181 181),Z1045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1055 u69 69),Z1879,Z2742⟩,⟨Z474,Z1263,Z2117,Z3351⟩,⟨(R u70 Z667 70),Z1460,(R u62 Z2335 62),Z4018⟩,⟨(R Z892 u66 66),Z1695,Z2537,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1100 70),(R u6 Z1921 6),Z2786⟩,⟨Z512,(R Z1321 u122 122),(R (R Z2167 u105 105) u122 122),Z3390⟩,⟨(R u7 Z706 7),(R u62 Z1500 62),Z2393,Z4048⟩,⟨Z926,Z1733,(R Z2588 u122 122),Z926⟩⟩,⟨⟨(R u1 Z383 1),(R u71 Z1150 71),(R u7 Z1967 7),(R (R Z2853 u120 120) u127 127)⟩,⟨Z562,Z1374,(R Z2219 u105 105),Z3505⟩,⟨Z792,(R Z1555 u32 32),(R u112 Z2463 112),(R (R Z4073 u56 56) u120 120)⟩,⟨(R (R Z975 u52 52) u148 148),Z1773,Z2628,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R Z442 u2 2),(R u57 Z1225 57),Z2005,(R u62 Z3178 62)⟩,⟨Z619,(R u96 Z1406 96),Z2283,Z3696⟩,⟨Z854,(R u128 (R u96 Z1629 96) 128),(R u57 Z2496 57),Z4114⟩,⟨Z1003,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2694 u120 120) u124 124),Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u6 Z1067 6),Z1884,(R Z2750 u125 125)⟩,⟨Z481,Z1277,Z2135,Z3359⟩,⟨(R u70 Z677 70),(R Z1476 u125 125),(R u62 Z2346 62),Z4025⟩,⟨(R Z897 u66 66),Z1707,Z2551,(R Z897 u66 66)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1110,(R u70 Z1935 70),(R Z2804 u126 126)⟩,⟨(R Z521 u67 67),(R (R Z1344 u59 59) u155 155),Z2183,Z3427⟩,⟨(R u71 Z726 71),(R u96 Z1510 96),(R u63 Z2398 63),Z4053⟩,⟨Z933,(R Z1743 u66 66),(R Z2593 u122 122),Z933⟩⟩,⟨⟨(R u65 Z405 65),(R u71 Z1156 71),(R u7 Z1977 7),(R u57 Z2926 57)⟩,⟨Z575,(R u60 Z1379 60),(R u112 Z2250 112),Z3550⟩,⟨(R u1 Z806 1),(R u96 Z1565 96),(R u112 Z2468 112),Z4081⟩,⟨Z980,Z1778,Z2639,Z980⟩⟩,⟨⟨Z451,(R u57 Z1232 57),(R u112 Z2042 112),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R Z628 u69 69),(R u96 Z1413 96),(R (R Z2301 u61 61) u173 173),Z3756⟩,⟨Z863,Z1640,(R u57 Z2503 57),(R (R Z4119 u56 56) u120 120)⟩,⟨Z1032,Z1826,Z2700,Z1032⟩⟩⟩,⟨⟨⟨Z161,(R u6 Z1077 6),Z1892,(R u62 Z2758 62)⟩,⟨(R Z495 u3 3),(R (R Z1293 u58 58) u154 154),(R (R Z2142 u58 58) u170 170),Z3376⟩,⟨(R u7 Z691 7),(R Z1480 u125 125),(R u112 Z2357 112),Z4032⟩,⟨Z905,Z1720,(R (R (R Z2567 u52 52) u58 58) u178 178),Z905⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1124 7),(R u70 Z1944 70),Z2819⟩,⟨Z527,(R (R Z1348 u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3469⟩,⟨(R u71 Z732 71),(R u96 Z1519 96),(R u112 Z2409 112),Z4063⟩,⟨Z942,Z1748,(R (R (R Z2616 u52 52) u59 59) u179 179),Z942⟩⟩,⟨⟨Z421,Z1190,(R u71 Z1993 71),(R u121 Z2936 121)⟩,⟨Z579,Z1389,(R u112 Z2256 112),Z3611⟩,⟨(R u65 Z828 65),(R Z1586 u127 127),(R u128 (R u112 Z2473 112) 128),(R (R Z4086 u56 56) u120 120)⟩,⟨Z987,Z1786,Z2643,Z987⟩⟩,⟨⟨Z459,(R u121 Z1249 121),(R u57 Z2070 57),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u6 Z642 6),Z1428,Z2317,Z3823⟩,⟨Z875,(R u1 Z1653 1),(R u121 Z2519 121),Z4127⟩,⟨Z1039,Z1839,Z2713,Z1039⟩⟩⟩,⟨⟨⟨Z187,(R u70 Z1093 70),(R Z1902 u69 69),(R u62 Z2770 62)⟩,⟨Z504,(R Z1317 u122 122),Z2161,Z3384⟩,⟨(R u7 Z700 7),(R u62 Z1488 62),(R u112 Z2366 112),Z4041⟩,⟨(R Z919 u3 3),Z1725,Z2579,(R Z919 u3 3)⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1139 71),(R u70 Z1951 70),(R u63 Z2824 63)⟩,⟨(R (R Z553 u44 44) u140 140),Z1370,Z2205,Z3488⟩,⟨(R u96 Z777 96),(R u63 Z1549 63),(R u112 Z2415 112),Z4068⟩,⟨(R Z949 u67 67),Z1754,Z2624,(R Z949 u67 67)⟩⟩,⟨⟨Z433,(R (R Z1212 u72 72) u120 120),(R u71 Z2000 71),(R u121 Z3039 121)⟩,⟨Z610,(R Z1396 u32 32),Z2264,Z3645⟩,⟨Z840,(R u128 (R u96 Z1620 96) 128),(R u112 Z2483 112),Z4107⟩,⟨Z998,(R Z1796 u67 67),Z2676,Z998⟩⟩,⟨⟨(R Z468 u66 66),(R u121 Z1257 121),(R u57 Z2078 57),Z3320⟩,⟨(R u6 Z651 6),(R (R Z1453 u61 61) u157 157),(R (R Z2327 u105 105) u125 125),Z3868⟩,⟨Z882,(R u65 Z1679 65),(R u121 Z2528 121),Z4147⟩,⟨Z1048,Z1849,Z2729,Z1048⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1056 u69 69),Z1880,Z2745⟩,⟨Z477,Z1269,Z2122,Z3352⟩,⟨(R u70 Z668 70),Z1462,Z2336,Z4021⟩,⟨(R Z894 u66 66),Z1701,Z2541,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨(R u70 Z277 70),(R u70 Z1102 70),(R u6 Z1923 6),(R (R Z2800 u120 120) u126 126)⟩,⟨Z513,Z1322,(R (R Z2168 u105 105) u122 122),Z3415⟩,⟨(R u71 Z714 71),(R Z1502 u32 32),(R u63 Z2394 63),Z4049⟩,⟨Z928,Z1736,(R Z2589 u122 122),Z928⟩⟩,⟨⟨(R u65 Z396 65),(R u71 Z1152 71),(R u7 Z1968 7),(R (R Z2854 u120 120) u127 127)⟩,⟨Z564,Z1375,(R Z2220 u105 105),Z3517⟩,⟨(R u1 Z798 1),(R u96 Z1561 96),(R u128 (R u112 Z2464 112) 128),Z4078⟩,⟨(R (R Z976 u52 52) u148 148),Z1774,Z2629,(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1226 57),(R (R (R Z2035 u8 8) u48 48) u56 56),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z622,(R u96 Z1407 96),(R (R Z2297 u61 61) u173 173),Z3742⟩,⟨Z856,(R u128 (R u96 Z1632 96) 128),(R u57 Z2497 57),Z4116⟩,⟨Z1004,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2695 u120 120) u124 124),Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u6 Z1071 6),Z1886,(R Z2751 u125 125)⟩,⟨Z484,Z1283,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3372⟩,⟨(R u70 Z679 70),(R Z1477 u125 125),(R u62 Z2348 62),Z4026⟩,⟨Z898,Z1710,(R (R (R Z2562 u52 52) u58 58) u178 178),Z898⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1118 7),(R u70 Z1938 70),(R (R Z2805 u120 120) u126 126)⟩,⟨(R Z522 u67 67),(R (R Z1345 u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3441⟩,⟨(R u71 Z727 71),Z1512,(R u63 Z2399 63),Z4057⟩,⟨Z935,(R Z1744 u66 66),Z2594,Z935⟩⟩,⟨⟨(R u65 Z408 65),Z1158,(R u7 Z1978 7),(R u57 Z2927 57)⟩,⟨Z576,Z1383,Z2251,Z3586⟩,⟨(R u1 Z808 1),(R u96 Z1566 96),(R u128 (R u112 Z2469 112) 128),Z4083⟩,⟨Z981,Z1780,Z2640,Z981⟩⟩,⟨⟨Z453,(R u57 Z1234 57),(R u112 Z2048 112),(R u63 Z3231 63)⟩,⟨(R Z630 u69 69),Z1415,(R (R Z2302 u61 61) u173 173),Z3757⟩,⟨(R Z866 u2 2),(R u1 Z1644 1),(R u57 Z2505 57),Z4123⟩,⟨Z1034,Z1828,Z2701,Z1034⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1086 70),Z1895,Z2760⟩,⟨(R Z496 u3 3),(R (R Z1294 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3378⟩,⟨(R u7 Z694 7),Z1481,(R u112 Z2359 112),Z4033⟩,⟨Z907,Z1721,Z2568,Z907⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u7 Z1127 7),(R u70 Z1947 70),(R u63 Z2820 63)⟩,⟨(R (R Z550 u44 44) u140 140),Z1365,(R (R Z2196 u59 59) u171 171),Z3470⟩,⟨(R (R (R Z763 u8 8) u32 32) u48 48),(R Z1532 u126 126),(R u112 Z2410 112),Z4065⟩,⟨(R Z945 u67 67),Z1749,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z945 u67 67)⟩⟩,⟨⟨Z424,(R u96 Z1191 96),(R u71 Z1994 71),(R u121 Z2938 121)⟩,⟨Z580,(R u60 Z1390 60),Z2258,Z3613⟩,⟨(R u65 Z830 65),(R u96 Z1614 96),(R u128 (R u112 Z2475 112) 128),Z4103⟩,⟨Z989,Z1789,Z2644,Z989⟩⟩,⟨⟨Z460,(R u121 Z1251 121),(R u57 Z2072 57),Z3317⟩,⟨(R u6 Z644 6),Z1431,(R (R Z2323 u105 105) u125 125),Z3824⟩,⟨Z876,(R u65 Z1670 65),(R u121 Z2522 121),(R (R Z4128 u56 56) u120 120)⟩,⟨Z1041,Z1841,(R (R Z2721 u61 61) u181 181),Z1041⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u70 Z1095 70),Z1905,(R u62 Z2771 62)⟩,⟨Z506,(R Z1318 u122 122),(R (R Z2164 u105 105) u122 122),Z3385⟩,⟨(R u7 Z701 7),(R u62 Z1490 62),(R u112 Z2368 112),Z4042⟩,⟨(R Z921 u3 3),Z1727,Z2580,(R Z921 u3 3)⟩⟩,⟨⟨(R u1 Z376 1),(R u71 Z1142 71),Z1952,(R Z2829 u56 56)⟩,⟨Z554,Z1371,Z2214,Z3491⟩,⟨(R u112 Z778 112),(R u63 Z1550 63),Z2419,Z4070⟩,⟨(R Z950 u67 67),Z1760,Z2625,(R Z950 u67 67)⟩⟩,⟨⟨Z434,Z1216,(R u71 Z2002 71),(R u121 Z3040 121)⟩,⟨Z613,(R u96 Z1402 96),(R u112 Z2267 112),Z3651⟩,⟨Z845,(R u128 (R u96 Z1623 96) 128),Z2488,Z4108⟩,⟨Z999,(R Z1797 u67 67),Z2677,Z999⟩⟩,⟨⟨(R Z469 u66 66),(R u121 Z1258 121),(R u57 Z2080 57),Z3321⟩,⟨(R u6 Z653 6),(R (R Z1454 u61 61) u157 157),(R (R Z2328 u105 105) u125 125),Z4015⟩,⟨Z884,(R u65 Z1682 65),(R u121 Z2529 121),Z4148⟩,⟨(R Z1051 u69 69),Z1850,Z2730,(R Z1051 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1057,Z1881,(R Z2747 u125 125)⟩,⟨Z478,Z1274,Z2124,Z3353⟩,⟨(R u70 Z670 70),Z1466,(R u62 Z2337 62),Z4022⟩,⟨(R Z895 u66 66),Z1704,Z2547,(R Z895 u66 66)⟩⟩,⟨⟨(R u70 Z278 70),(R u70 Z1103 70),(R u6 Z1924 6),(R (R Z2801 u120 120) u126 126)⟩,⟨Z516,Z1334,Z2170,Z3417⟩,⟨(R u71 Z720 71),(R u96 Z1508 96),Z2395,Z4051⟩,⟨Z929,(R Z1741 u66 66),(R Z2591 u122 122),Z929⟩⟩,⟨⟨(R u65 Z399 65),(R u71 Z1153 71),(R u7 Z1974 7),(R (R Z2856 u120 120) u127 127)⟩,⟨Z568,Z1377,Z2221,Z3524⟩,⟨(R u1 Z802 1),(R u96 Z1562 96),(R u112 Z2466 112),Z4079⟩,⟨(R (R Z977 u52 52) u148 148),Z1775,Z2630,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨Z448,(R u57 Z1229 57),Z2038,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z625,Z1409,(R (R Z2299 u61 61) u173 173),Z3746⟩,⟨Z858,(R u128 (R u96 Z1633 96) 128),(R u57 Z2499 57),Z4117⟩,⟨(R Z1025 u5 5),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2698 u120 120) u124 124),(R Z1025 u5 5)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u6 Z1074 6),Z1889,(R Z2752 u125 125)⟩,⟨Z490,(R (R Z1291 u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3373⟩,⟨Z682,(R Z1478 u125 125),(R Z2351 u48 48),Z4027⟩,⟨Z900,(R Z1715 u2 2),(R (R (R Z2563 u52 52) u58 58) u178 178),Z900⟩⟩,⟨⟨(R u71 Z311 71),(R u7 Z1120 7),(R u70 Z1940 70),Z2806⟩,⟨(R Z525 u67 67),(R (R Z1346 u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3443⟩,⟨(R u71 Z729 71),Z1513,(R u63 Z2401 63),Z4058⟩,⟨Z937,(R Z1745 u66 66),Z2606,Z937⟩⟩,⟨⟨(R u65 Z411 65),Z1163,(R u71 Z1988 71),(R u57 Z2928 57)⟩,⟨Z577,(R u60 Z1384 60),Z2253,Z3602⟩,⟨(R u65 Z821 65),Z1571,(R u128 (R u112 Z2471 112) 128),Z4084⟩,⟨Z984,Z1783,Z2641,Z984⟩⟩,⟨⟨Z454,(R u57 Z1235 57),(R (R Z2060 u72 72) u120 120),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z633,(R u96 Z1418 96),Z2304,Z3816⟩,⟨(R Z868 u2 2),(R u1 Z1649 1),(R u57 Z2506 57),Z4125⟩,⟨Z1035,Z1832,Z2704,Z1035⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1089 70),(R Z1900 u69 69),(R u62 Z2761 62)⟩,⟨Z501,(R (R Z1295 u58 58) u154 154),Z2154,Z3380⟩,⟨(R u7 Z695 7),Z1486,Z2360,Z4034⟩,⟨Z913,Z1722,Z2570,Z913⟩⟩,⟨⟨Z368,(R u7 Z1129 7),(R u70 Z1949 70),(R u63 Z2821 63)⟩,⟨(R (R Z551 u44 44) u140 140),Z1366,Z2201,Z3472⟩,⟨(R u96 Z771 96),Z1534,(R u112 Z2412 112),Z4066⟩,⟨(R Z947 u67 67),Z1751,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z947 u67 67)⟩⟩,⟨⟨Z425,(R u96 Z1194 96),(R u71 Z1997 71),(R u121 Z2943 121)⟩,⟨(R Z601 u5 5),(R u60 Z1391 60),(R u112 Z2260 112),Z3635⟩,⟨(R u65 Z832 65),(R u128 (R u96 Z1617 96) 128),(R u128 (R u112 Z2478 112) 128),Z4104⟩,⟨Z990,(R Z1794 u67 67),Z2645,Z990⟩⟩,⟨⟨Z463,(R u121 Z1252 121),(R u57 Z2074 57),Z3318⟩,⟨(R u6 Z648 6),(R (R Z1450 u61 61) u157 157),(R (R Z2325 u105 105) u125 125),Z3854⟩,⟨Z878,(R u65 Z1673 65),(R u121 Z2523 121),Z4133⟩,⟨Z1043,Z1846,(R (R Z2722 u61 61) u181 181),Z1043⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u70 Z1097 70),(R u6 Z1915 6),(R Z2776 u56 56)⟩,⟨Z507,(R Z1319 u122 122),(R Z2165 u105 105),Z3386⟩,⟨(R u7 Z703 7),(R u62 Z1491 62),(R Z2380 u126 126),Z4043⟩,⟨(R Z924 u3 3),Z1730,Z2583,(R Z924 u3 3)⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z1144 71),Z1958,Z2844⟩,⟨Z555,Z1372,(R Z2217 u105 105),Z3495⟩,⟨(R u112 (R u96 Z781 96) 112),(R u63 Z1552 63),Z2421,Z4071⟩,⟨Z951,Z1763,Z2626,Z951⟩⟩,⟨⟨Z437,(R u57 Z1220 57),(R u71 Z2003 71),(R u121 Z3041 121)⟩,⟨Z616,Z1403,(R Z2273 u124 124),Z3689⟩,⟨Z847,(R u128 (R u96 Z1626 96) 128),(R u57 Z2490 57),(R (R Z4109 u56 56) u120 120)⟩,⟨Z1001,(R Z1798 u67 67),Z2683,Z1001⟩⟩,⟨⟨(R Z472 u66 66),(R u121 Z1260 121),(R u57 Z2081 57),Z3325⟩,⟨(R u70 Z661 70),Z1455,Z2329,Z4016⟩,⟨Z886,(R Z1687 u105 105),(R u121 Z2531 121),(R (R Z4149 u56 56) u120 120)⟩,⟨(R Z1053 u69 69),Z1851,Z2736,(R Z1053 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2429178 ok2429178)
