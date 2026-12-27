import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (lf 548883) (lf 12752191638) (lf 977398781112287384) (lf 3195139)) (node (lf 7969822190145161576584) (lf 17114325151) (lf 1892455) (lf 3178845)) (node (lf 55528088969251) (lf 114912455614661) (lf 68726792429613) (lf 116559507521576)) (node (lf 3288703013) (lf 16040730831) (lf 9445818464107210014896) (lf 139653412798566))) (node (node (lf 1679517) (lf 16711622809) (lf 1567303803253391388) (lf 3326221)) (node (lf 4093878293) (lf 13624729795) (lf 136904835915977) (lf 3441003)) (node (lf 96218610196643) (lf 8560262138234951729288) (lf 9298240007368016167116) (lf 128655343566906)) (node (lf 1433647) (lf 131955422773452) (lf 141303956054201) (lf 1433647))) (node (node (lf 10268876947) (lf 855787295844155546) (lf 14967038111) (lf 3457321)) (node (lf 6375596059) (lf 125907840344261) (lf 9150634525732254580904) (lf 3408249)) (node (lf 128104447402149) (lf 6241755211) (lf 69826438291503) (lf 125358553464916)) (node (lf 16040583343) (lf 121510599237781) (lf 14020088513050138345532) (lf 16040583343))) (node (node (lf 118208171532435) (lf 16980091053) (lf 1876069) (lf 3457353)) (node (lf 1297054836638056472) (lf 118210990497987) (lf 1071986469458493610) (lf 3408255)) (node (lf 10994520702001000833058) (lf 15906480325) (lf 9372026984762366017710) (lf 1884262)) (node (lf 3959840803) (lf 119311441649815) (lf 141304358756543) (lf 3959840803)))) (node (node (node (lf 1597587) (lf 1515577) (lf 14967087307) (lf 3326211)) (node (lf 10537361555) (lf 1441185969646010400) (lf 1612349146650951718) (lf 3318163)) (node (lf 11342749859) (lf 128107132035271) (lf 132507057873101) (lf 126455112319016)) (node (lf 7315234853) (lf 14966972615) (lf 9445818463007429755056) (lf 139653681234026))) (node (node (lf 1433759) (lf 34638576115755) (lf 14832803997) (lf 3260687)) (node (lf 12684861595) (lf 46734143692867) (lf 132506789388489) (lf 3244399)) (node (lf 15503532199) (lf 1486230763086635074) (lf 9298240007367613317292) (lf 139650460008506)) (node (lf 3154468903) (lf 5704933443) (lf 140754200232120) (lf 3154468903))) (node (node (lf 14295408787) (lf 4094124077) (lf 140202699579551) (lf 3195187)) (node (lf 10805829787) (lf 1026932878649893058) (lf 61030211084331) (lf 3506553)) (node (lf 97318121808009) (lf 7315529805) (lf 132507192090799) (lf 136353669906516)) (node (lf 3288703017) (lf 120960776315028) (lf 140754468831452) (lf 3288703017))) (node (node (lf 1253401) (lf 4228341791) (lf 1603340847750348836) (lf 3342667)) (node (lf 2617548835) (lf 118211393151171) (lf 62129722712109) (lf 92369177608216)) (node (lf 102815948431523) (lf 5436465227) (lf 9372022478413690945710) (lf 2064508)) (node (lf 12685090965) (lf 118761685827734) (lf 140754602934462) (lf 12685090965)))) (node (node (node (lf 110512261243017) (lf 1515689) (lf 14899970250) (lf 3482023)) (node (lf 12550660251) (lf 1597507) (lf 16040911015) (lf 3424613)) (node (lf 125905692598437) (lf 119311039013061) (lf 139104127639725) (lf 138549740404776)) (node (lf 12684992683) (lf 62127843418185) (lf 2039929) (lf 138555109113976))) (node (node (lf 1204243) (lf 94905178115550791936065562) (lf 139103053717661) (lf 3490073)) (node (lf 14832378013) (lf 55531042086981) (lf 128108474212521) (lf 3441009)) (node (lf 1035923583082487970) (lf 15772262603) (lf 69826572574823) (lf 126457259802696)) (node (lf 11879702699) (lf 1744981) (lf 8389615675) (lf 11879702699))) (node (node (lf 954848893111279762) (lf 68723570860061) (lf 1876163) (lf 3408193)) (node (lf 10671579287) (lf 1630279) (lf 13355992207901063725098) (lf 3375485)) (node (lf 128105521225897) (lf 14027432139) (lf 140203907735759) (lf 125358687682646)) (node (lf 11216124826914795126824) (lf 1761367) (lf 2089087) (lf 11216124826914795126824))) (node (node (lf 10330428900450345582600) (lf 69823216705583) (lf 15638241445) (lf 3391829)) (node (lf 3422871587) (lf 1035941177416278210) (lf 68726792478797) (lf 126454038577176)) (node (lf 129205167055019) (lf 5302214727) (lf 1657386792661942320) (lf 131956697071716)) (node (lf 12349374612) (lf 119311441764505) (lf 141304358969585) (lf 12349374612)))) (node (node (node (lf 368669) (lf 16711622825) (lf 14899822746) (lf 3178765)) (node (lf 6241361947) (lf 11880072519325024026691) (lf 136904835916005) (lf 3424615)) (node (lf 1368103) (lf 128107668971721) (lf 139104396091597) (lf 117660227125306)) (node (lf 12684992677) (lf 132505178595533) (lf 25233924152) (lf 12684992677))) (node (node (lf 10403111059) (lf 103916399583387) (lf 69825364418591) (lf 3211559)) (node (lf 8117414157133615939732) (lf 117111478853827) (lf 136904835670185) (lf 3391859)) (node (lf 10920724719606218145828) (lf 1053955576194228418) (lf 61030076833839) (lf 138551887888456)) (node (lf 12819226795) (lf 1531274456545771540) (lf 2072701) (lf 12819226795))) (node (node (lf 10268893331) (lf 12685107357) (lf 1892515) (lf 3457347)) (node (lf 14966579351) (lf 56630687899719) (lf 130307900137643) (lf 3473789)) (node (lf 8560118009301034123400) (lf 14027432133) (lf 140203773485231) (lf 136353804124246)) (node (lf 97318457409704) (lf 1540278906820018198) (lf 1720444884831944766) (lf 97318457409704))) (node (node (lf 119309428007061) (lf 17114325179) (lf 130307766132901) (lf 3359063)) (node (lf 11476983971) (lf 44535120453701) (lf 62129722662957) (lf 138548666662936)) (node (lf 1053944578930204834) (lf 7449862223) (lf 141303419363505) (lf 128658296356966)) (node (lf 12819308695) (lf 136903762026697) (lf 141304291852528) (lf 12819308695))))) (node (node (node (node (lf 548899) (lf 12349390998) (lf 1117012018962530456) (lf 3219847)) (node (lf 7969822190145161560200) (lf 1144019321196232862) (lf 196819964190790) (lf 3277149)) (node (lf 55528357437477) (lf 119310502125765) (lf 110016382146554406048989228) (lf 117659019165736)) (node (lf 4094042157) (lf 13893198023) (lf 8892402629997261095088) (lf 131957099724906))) (node (node (lf 1679533) (lf 136901614182553) (lf 1567320846287601692) (lf 3162383)) (node (lf 6241361941) (lf 1630403) (lf 136904835915945) (lf 3457387)) (node (lf 11342766243) (lf 8560262142083443769480) (lf 9298240007368016167084) (lf 131953878499386)) (node (lf 3288719399) (lf 131955422773448) (lf 136904835801273) (lf 3288719399))) (node (node (lf 117108257235091) (lf 103366643761306) (lf 17114587343) (lf 3195179)) (node (lf 4228112407) (lf 125908377215173) (lf 9150666052578913616040) (lf 3424633)) (node (lf 128104984289447) (lf 7315497035) (lf 110621361578709332567638062) (lf 126458065109076)) (node (lf 8781505959783715651750) (lf 119311307415701) (lf 141304224653533) (lf 8781505959783715651750))) (node (node (lf 14429642899) (lf 16980091037) (lf 195720318328900) (lf 3162443)) (node (lf 10805821596) (lf 118211393167559) (lf 1941613) (lf 3441023)) (node (lf 96218878664867) (lf 15906611405) (lf 8855513644349823500462) (lf 1917034)) (node (lf 3959840787) (lf 122609976533143) (lf 140203773386943) (lf 3959840787)))) (node (node (node (lf 1597603) (lf 3825541145) (lf 14967087259) (lf 3350935)) (node (lf 12550643867) (lf 1441185969645944864) (lf 16040927463) (lf 3514795)) (node (lf 11611185315) (lf 114912455614601) (lf 132507057873069) (lf 128654135607336)) (node (lf 7315365933) (lf 16040714439) (lf 1007699) (lf 136355548954736))) (node (node (lf 1695903) (lf 94905178124558541550665770) (lf 16980353229) (lf 3293455)) (node (lf 14832345243) (lf 55531042021443) (lf 132506789388457) (lf 3285391)) (node (lf 11745419427) (lf 1486246156383649867) (lf 1957999) (lf 116561655005256)) (node (lf 4228243499) (lf 5704933395) (lf 136904768684216) (lf 4228243499))) (node (node (lf 10537345173) (lf 4094124061) (lf 1144036915261587614) (lf 3359035)) (node (lf 10805829783) (lf 1026937276696404162) (lf 13355992209000642732106) (lf 3539321)) (node (lf 128104984289445) (lf 6241755205) (lf 140203907735783) (lf 138552693194836)) (node (lf 62125695672361) (lf 118761551593620) (lf 140754468831420) (lf 62125695672361))) (node (node (lf 18143619768329) (lf 8523341883) (lf 1603340847750348836) (lf 3178833)) (node (lf 2885984291) (lf 127008023044291) (lf 68726792478821) (lf 116558433779736)) (node (lf 129204227498147) (lf 5436465223) (lf 1974385) (lf 2080894)) (node (lf 12684927125) (lf 122060220711062) (lf 140203706269886) (lf 12684927125)))) (node (node (node (lf 11275534473) (lf 1515673) (lf 14899970202) (lf 3514795)) (node (lf 12550627475) (lf 5033730115) (lf 15503777959) (lf 3457381)) (node (lf 15369314469) (lf 128107132035269) (lf 139104396091621) (lf 139649252048936)) (node (lf 15906218155) (lf 1513254010252525640) (lf 3080313) (lf 139654620758136))) (node (node (lf 3422740499) (lf 94905178124557991190806554) (lf 1135028616360984732) (lf 3178785)) (node (lf 12684861589) (lf 11953868503918762827842) (lf 136905372803273) (lf 3457393)) (node (lf 1384489) (lf 13893198019) (lf 69826572574767) (lf 128656283091016)) (node (lf 11879702695) (lf 51132995625029) (lf 8523833451) (lf 11879702695))) (node (node (lf 1237015) (lf 8389107757) (lf 1876131) (lf 3440961)) (node (lf 12819095707) (lf 47833655337027) (lf 13355992209000575352874) (lf 3391869)) (node (lf 6789194545579406164104) (lf 13758980293) (lf 140203907735727) (lf 126458199326806)) (node (lf 132503030849709) (lf 52232641470535) (lf 69826438225983) (lf 132503030849709))) (node (node (lf 84122774184073) (lf 69823216705567) (lf 15906676933) (lf 3424597)) (node (lf 11208532131) (lf 1035945575462789314) (lf 68726792478765) (lf 128653061865496)) (node (lf 129205167022243) (lf 7449731147) (lf 141303419363565) (lf 136354743648356)) (node (lf 12617810068) (lf 136903762043081) (lf 141304224751857) (lf 12617810068)))) (node (node (node (lf 630829) (lf 16711622809) (lf 1810525) (lf 3195149)) (node (lf 2214830101) (lf 13356277955) (lf 136905372803303) (lf 3457383)) (node (lf 56627600613411) (lf 8560262142083443769540) (lf 139104396091565) (lf 1523770)) (node (lf 15906218149) (lf 132505178595529) (lf 25233924152) (lf 15906218149))) (node (node (lf 84672462880915) (lf 105015911211163) (lf 1576312102153994270) (lf 3227943)) (node (lf 4228128799) (lf 117111747289283) (lf 9150666052579048063176) (lf 3424627)) (node (lf 10920724719606218129416) (lf 1679437) (lf 69826438324303) (lf 139651399532616)) (node (lf 16040452267) (lf 1531270608053633044) (lf 1711436586065690716) (lf 16040452267))) (node (node (lf 10671562903) (lf 16980091067) (lf 1925315) (lf 3178821)) (node (lf 14966841503) (lf 56630687883331) (lf 16040943819) (lf 3539325)) (node (lf 8560118009301034107016) (lf 14832771277) (lf 140203773452495) (lf 138552827412566)) (node (lf 131953275027628) (lf 1540282755446259734) (lf 1720444884026638398) (lf 131953275027628))) (node (node (lf 6789122479188201341064) (lf 140200551866543) (lf 128108474179749) (lf 3408215)) (node (lf 1368227) (lf 1477224663142154308) (lf 68727060930637) (lf 139648178307096)) (node (lf 1053944579064422562) (lf 14027448523) (lf 141303419347177) (lf 131956831289446)) (node (lf 12416508055) (lf 119311307448473) (lf 141304157634800) (lf 12416508055))))) (node (node (node (node (lf 141841429446674) (lf 104465954029718) (lf 1117012018962432152) (lf 3227907)) (node (lf 1269787) (lf 4228358193) (lf 196819964190758) (lf 3342685)) (node (lf 1315075283132653602) (lf 128106595147973) (lf 110016824868412175078228012) (lf 1376296)) (node (lf 7315267629) (lf 14966972619) (lf 9445818464107209818288) (lf 136355146301546))) (node (node (lf 13691617436) (lf 1531963) (lf 14832804045) (lf 3211535)) (node (lf 6241624093) (lf 1663171) (lf 128108608430249) (lf 3309933)) (node (lf 11745435815) (lf 8560262142083443753096) (lf 8855504637150434525356) (lf 136351925076026)) (node (lf 4228259887) (lf 131955422757064) (lf 140754200363224) (lf 4228259887))) (node (node (lf 10537312403) (lf 104466155389082) (lf 17114587295) (lf 3309867)) (node (lf 6375596055) (lf 125908377247941) (lf 1925227) (lf 3449251)) (node (lf 128105521160359) (lf 5436448837) (lf 140203907735787) (lf 128657088397396)) (node (lf 1450033) (lf 121510330671253) (lf 141304224653501) (lf 1450033))) (node (node (lf 14429708439) (lf 1135011022429847708) (lf 195720318328868) (lf 3195211)) (node (lf 10805821592) (lf 127007486189767) (lf 62129722712165) (lf 3473791)) (node (lf 102816082665643) (lf 8707854109071898132676) (lf 9372026984762365821102) (lf 1966192)) (node (lf 1378133375235407890) (lf 122060287959238) (lf 140754603065566) (lf 1378133375235407890)))) (node (node (node (lf 13020446866) (lf 8120639529) (lf 14832722075) (lf 3416479)) (node (lf 102815008776339) (lf 1441185969377509408) (lf 15638257863) (lf 3375461)) (node (lf 15369281699) (lf 128107668906183) (lf 139104127639781) (lf 131952670539816)) (node (lf 11879686315) (lf 16040845519) (lf 679987) (lf 138554572243056))) (node (node (lf 1695919) (lf 94905178124558541550665754) (lf 16980353181) (lf 3326223)) (node (lf 10805813397) (lf 55530505183301) (lf 136904835899593) (lf 3375473)) (node (lf 15503515811) (lf 13893214411) (lf 62129856929895) (lf 1638472)) (node (lf 7449468971) (lf 5839151171) (lf 8523849851) (lf 7449468971))) (node (node (lf 14295441557) (lf 8389107771) (lf 1892581) (lf 3391803)) (node (lf 12819112095) (lf 1026937276964839618) (lf 13355992209000642732074) (lf 3187075)) (node (lf 128105521160357) (lf 7315497029) (lf 132507192058063) (lf 139652204838996)) (node (lf 7583703085) (lf 120960574849172) (lf 140754468700348) (lf 7583703085))) (node (node (lf 18143619751945) (lf 8523341871) (lf 15906709733) (lf 3342673)) (node (lf 3422855203) (lf 127008023109831) (lf 59930565189709) (lf 1245208)) (node (lf 129205167038635) (lf 6376005711) (lf 1657386792662171728) (lf 126459138850916)) (node (lf 12617973924) (lf 119311441764553) (lf 141304359002361) (lf 12617973924)))) (node (node (node (lf 13423018121) (lf 2039993) (lf 122060556288154) (lf 3547567)) (node (lf 837756402579759250) (lf 5033746499) (lf 131407143297191) (lf 3359079)) (node (lf 15369347237) (lf 128107668906181) (lf 132507057823949) (lf 109963645616186)) (node (lf 11879686309) (lf 1513271052884099148) (lf 25233924152) (lf 139654889193596))) (node (node (lf 10134659219) (lf 105016045559979) (lf 1826911) (lf 3178789)) (node (lf 14832345237) (lf 11953940561512800755778) (lf 136905372803241) (lf 3482023)) (node (lf 26940786663461) (lf 15772278987) (lf 69826438324327) (lf 131954818023496)) (node (lf 12819243183) (lf 46734814781461) (lf 8523833403) (lf 12819243183))) (node (node (lf 1252017190694215698) (lf 8389107741) (lf 1925351) (lf 3522881)) (node (lf 14966579355) (lf 56629748359235) (lf 15906726091) (lf 3416479)) (node (lf 8560118009301034123428) (lf 14832738507) (lf 140203773485287) (lf 128657222615126)) (node (lf 132503030849705) (lf 1540282755446358086) (lf 1720444884832075870) (lf 132503030849705))) (node (node (lf 101715094462613) (lf 12819325103) (lf 15369543845) (lf 3473749)) (node (lf 11476967587) (lf 1035945575865442498) (lf 68727060930661) (lf 131951596797976)) (node (lf 837765199746654370) (lf 6375989319) (lf 141303419363561) (lf 138553766936676)) (node (lf 103366442385556) (lf 119311441666201) (lf 141304291885304) (lf 103366442385556)))) (node (node (node (lf 147339658756124) (lf 12416524441) (lf 68725718556749) (lf 3260685)) (node (lf 4093911069) (lf 13624713411) (lf 132506789404873) (lf 3359083)) (node (lf 56628003282983) (lf 7969930299079227113608) (lf 139104127590605) (lf 125356808634426)) (node (lf 15906349229) (lf 132505178579145) (lf 141303956185305) (lf 15906349229))) (node (node (lf 1220629) (lf 104466222637226) (lf 14967038159) (lf 3375401)) (node (lf 6375612447) (lf 125908377182403) (lf 9150666052579048063144) (lf 3252619)) (node (lf 97318121824421) (lf 5436448843) (lf 69826438324271) (lf 117661971955796)) (node (lf 12819226791) (lf 1531274456545656852) (lf 1711436586065690684) (lf 12819226791))) (node (node (lf 14429659287) (lf 139100906021037) (lf 1925283) (lf 3195205)) (node (lf 2214846489) (lf 56630687948871) (lf 131407411765419) (lf 3359103)) (node (lf 1400875) (lf 15906513101) (lf 140203773452463) (lf 139652339056726)) (node (lf 131953275027624) (lf 122610110881991) (lf 141304358887647) (lf 131953275027624))) (node (node (lf 7969714099905612644488) (lf 140200551866527) (lf 130307497435301) (lf 3424599)) (node (lf 1400995) (lf 1477220814650114056) (lf 68727060930605) (lf 102265856147496)) (node (lf 4094009387) (lf 14027448519) (lf 141303419314385) (lf 136354877866086)) (node (lf 12819161239) (lf 136903762026649) (lf 3162371) (lf 12819161239))))) (node (node (node (node (lf 1335443) (lf 12752044182) (lf 1117012018828214424) (lf 3285391)) (node (lf 10671595675) (lf 1441185969646010416) (lf 196819494158374) (lf 3277151)) (node (lf 95119098552483) (lf 119311039013063) (lf 139104396091627) (lf 125355600674856)) (node (lf 4094009381) (lf 16040714443) (lf 9445818464106941382832) (lf 138554169589866))) (node (node (lf 148439304618014) (lf 33539064487979) (lf 16980353237) (lf 3244303)) (node (lf 10537361557) (lf 1613893) (lf 136905372803301) (lf 3342701)) (node (lf 127005338443943) (lf 1663051) (lf 9298226494919463764140) (lf 138550948364346)) (node (lf 7449485359) (lf 5839167571) (lf 140754200363192) (lf 7449485359))) (node (node (lf 117108525670547) (lf 1548349) (lf 140202699579599) (lf 3309873)) (node (lf 6375858207) (lf 954875284611965122) (lf 61030211084363) (lf 3473785)) (node (lf 101716705222821) (lf 6241787981) (lf 132507192090831) (lf 131955623329876)) (node (lf 62125695688745) (lf 120960776315076) (lf 141304224522429) (lf 62125695688745))) (node (node (lf 963857191877664914) (lf 1564735) (lf 195719848296484) (lf 3244363)) (node (lf 1335331) (lf 127008023060679) (lf 68727060930667) (lf 3539327)) (node (lf 129204361732267) (lf 1695823) (lf 9372026984762097385646) (lf 2031736)) (node (lf 12685090981) (lf 122060287959190) (lf 140754603065534) (lf 12685090981)))) (node (node (node (lf 40134926082057) (lf 8120639513) (lf 14966939803) (lf 3449251)) (node (lf 10671579283) (lf 1441184869865881632) (lf 15638257831) (lf 3391845)) (node (lf 11611218085) (lf 119310502125705) (lf 139104127639757) (lf 136350717116456)) (node (lf 11611234469) (lf 8781650092566125297862) (lf 203417839091762) (lf 139654083887216))) (node (node (lf 13825851550) (lf 94905178124558541550600218) (lf 139103053717709) (lf 3277079)) (node (lf 12684894365) (lf 55531042054213) (lf 136904835899561) (lf 3408241)) (node (lf 15503581351) (lf 13758980291) (lf 69826572574827) (lf 125357748158536)) (node (lf 4228243495) (lf 5839151123) (lf 8389615723) (lf 4228243495))) (node (node (lf 14295474325) (lf 68723570860077) (lf 1925349) (lf 3350935)) (node (lf 14966595743) (lf 1026937276964864197) (lf 13355938164705535279146) (lf 3219847)) (node (lf 101716705222793) (lf 7315628109) (lf 132507192058031) (lf 1753174)) (node (lf 7583703081) (lf 990910679573102740) (lf 139104060407996) (lf 7583703081))) (node (node (lf 10330428900450345598996) (lf 8523341855) (lf 15638241477) (lf 3375445)) (node (lf 2886000675) (lf 963883583378350274) (lf 59930565189677) (lf 125354526933016)) (node (lf 102816082649251) (lf 7449747535) (lf 1657386792662171696) (lf 128658162139236)) (node (lf 12617973908) (lf 136903762043093) (lf 141304359002353) (lf 12617973908)))) (node (node (node (lf 13423149193) (lf 12416524441) (lf 14765605018) (lf 3383707)) (node (lf 1286173) (lf 5570617411) (lf 1071984270166769830) (lf 3408231)) (node (lf 1026915284316102818) (lf 128106595131529) (lf 132507057823917) (lf 116560715481146)) (node (lf 12685025453) (lf 114912858317001) (lf 25233924152) (lf 12685025453))) (node (node (lf 10403094675) (lf 105016045559963) (lf 69825364418639) (lf 3309861)) (node (lf 14832607389) (lf 11953940565911115702338) (lf 132506789159081) (lf 3359091)) (node (lf 31339370061863) (lf 15772246211) (lf 61030076833871) (lf 136352864600136)) (node (lf 11745452199) (lf 1531274456545771588) (lf 8255266875) (lf 11745452199))) (node (node (lf 87421443301523) (lf 12685107373) (lf 1892547) (lf 3391811)) (node (lf 12819095703) (lf 56630151028807) (lf 15906726059) (lf 3441021)) (node (lf 8560118005452542083208) (lf 15906480331) (lf 140203773485263) (lf 131955757547606)) (node (lf 132503030833321) (lf 1540282755446358038) (lf 1720444884832075838) (lf 132503030833321))) (node (node (lf 119307280507029) (lf 12819325087) (lf 130307766132933) (lf 3490133)) (node (lf 1351843) (lf 1646665) (lf 62129722662989) (lf 136349643374616)) (node (lf 1053937981860438178) (lf 7449731143) (lf 141303419363537) (lf 139653278580836)) (node (lf 12819308711) (lf 136903762043033) (lf 141304291885296) (lf 12819308711)))) (node (node (node (lf 1417373) (lf 16711622825) (lf 68725718556701) (lf 3293453)) (node (lf 6241394717) (lf 1614019) (lf 132506789404841) (lf 3391851)) (node (lf 1324083581899038754) (lf 8560226109437932765320) (lf 139104127590573) (lf 126456320278586)) (node (lf 8707709976289488486564) (lf 114912791199944) (lf 141303956185273) (lf 8707709976289488486564))) (node (node (lf 46731190542357) (lf 104466222637210) (lf 17114587351) (lf 3424553)) (node (lf 2080595991) (lf 117111747322053) (lf 8855486620552901755048) (lf 3375481)) (node (lf 92919941079177) (lf 5167996997) (lf 69826438291535) (lf 1736788)) (node (lf 16040452263) (lf 121510599237829) (lf 1711436586065559612) (lf 16040452263))) (node (node (lf 10671546515) (lf 139100906021021) (lf 1053968771944300706) (lf 3227975)) (node (lf 2214830105) (lf 12027664488512367419458) (lf 15772246187) (lf 3383707)) (node (lf 58827831894059) (lf 14832738501) (lf 9372026984762366017742) (lf 1867876)) (node (lf 131953275011240) (lf 122610110881943) (lf 141304358887615) (lf 131953275011240))) (node (node (lf 7969822186296669536392) (lf 17114325167) (lf 1062977070777794724) (lf 3473751)) (node (lf 1351717) (lf 1477224663142137864) (lf 68726792429645) (lf 109962437656616)) (node (lf 7315234859) (lf 14966989007) (lf 141303419314353) (lf 138553901154406)) (node (lf 12752191654) (lf 136903761928345) (lf 3187075) (lf 12752191654))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b74466c6df0d59232e0268082919321642ea48c78bea1612361c6c30b29231643385d4918701240f948ab8b6622aa460c4e308c522fe1f985aa917b1b8c45dc6c50d31184e30985989173017404048b7842a169a45ac2470b7d22ce33c86be916303f40ba48af839e15ba456c3a7076d22ae29785d49153086410148a78ce21fd2452c21f0b4d228e1d383b8914319c4232489f8b361f74232479b874e163c3cd8598913b0ce420c489b8bde172a44cc5ef0b911956003800908bd185630a8654912f14d42414135826a15ba3cec79d0d21225610a81ec912714d42424891875a17f2447c21303e1223627185ce911713b415884629113126c2f985a6910f16bc27585bc910b139423146018d9e180230dc61b004d1ebe36f87ae8687134c26683430651220e12381ec91030464242483589ca21fa30cc61900391e7e41a85be8d871e7c361487f855e118a2ffc67108c517f62ff85fc90fb0b641ea46138d92184c1dc4835906a1b5a43dc4630f3e1a42306c60d0da5198e366866290f30a741a982cc90ef17342e584310d1521d6094815890e70d7c163487186be0b32437c54f0b0d01c6007807090db106420883eb007210b404a47c9885a1f22338c7dd0b250eee1dd86710c1b1834435c6c10b2521a62ec88678dc6219630785928cc31ad433048099012164a431c10f03e1218640786c090bf08842d4485d8442169a42dc1190405216640286d08ff30fdc2d5467d8d8a19f233cc6df0cf11a1e0e7813a8c5b1fe4346460b85b2120a1b7c36d06dd181e013860b0c5910ee31486070d0e10ea42bc2150b552156049824490a7145401248518a7e175231fc6c50c7d213e402868c909b06f414146938d261fd2345c5190d15212e3ce8672909314c4241484785b2121a422c5310909210e2ad85e4908304a433b483f837a00ba41ec49b0b4920ee10a85a886df0dbc2ea48398c96175241bc6d50d1d1a2e28d80248c631a2c31844898a6a1222307c60f0d8520d630786c30b2920ce25c880c906317641bc85d6905f13d4232482d8b2e201c2ec437787aa0ddc2ea482b84b608fa414c5970d8e1a6c2424827842a0802320c24d0b7d18463088640904b10f4411c3350831208628f8024903f0bac1f5481d8d82206e36a86d290330fbc2d5481787de16a231ec63d0db920560948202902711041f548118ce2183436085968cef084410146138c2619da349c3bb0d261ad433a480f8daa19c2406c21f0b55202e298859b1013175c403c6bf100b1b7c36e480389061fe435f4801887e0faa325c8010db918ee35e863a8c2f185c32548018c2e1afc2cc47ff87f2169232fc6bd0cbd1ff61f683e88ff7085410147f98dbe1a523fbc35f00491fd615784668fc70d543f147f387de0f9a3f8c6630d9a196a3f7c38b0f851fb627284cc8fd313ac265469d8dbe1a723e1c1c1005d1ec61ab819300490a463e187630b661dac14887b10f6709e42f542918f861d8c2d7876904b61f0c3b187e9052216bc3b487b30b9d1fa63e187630b5e1da42d9876b05221ec43e6827b0bce1fa43f5c25b0b9d1fa63e187630b5e1da42d9876b0f9a09ec2e2823e8fcf14b43b0463d8dbe18f23d8c7c30ec616cc3b587b10b5e1da414885dd04b617323f2c38708211f8e1ab85c88f631ec43e187630b5e096c3b447b185221f0c3b185af0ed2173c3d98412899f059412042918f861d8c2d78769085610b4012825d084e1cfc2d9876b0fc608f411f815d032605940b480910126102c006802f05220d9c2e585ed0bde1d9c3b285eb0a5611443af859309ca1afc36086c30c2e1834307869d0d1e1ac426784630ada0cf419482af0f611f8e3e187630b6609e43b547e18aa21f7e2f785e48fbb1a3c36a86c08fb716543b3469b8d6a1a6a3d1c7a300091f6613c823e8f9f00f41dc47c784fa11242f547c38fb21da412d87d90ed21f0c3e384d90b9e1f0c3e387d90f9e1da23ecc7c70f8605c40b9816d0b5a1dac19b83350662003401780250fb2024c13e80b7047d1f3e0b683550f9d1f663e387c302e205cc2d6876b066e1f343ebc00d0fab024c20947d38c221a4a3e8c58b055e0eda3e3c7c508321f0c0b8816d082e1f343b585ad0ed21f1c3e7c42d00491f3622287cb888600ba3e3c42b082d1f0e3e282430f861f1c3b585ad0ed2097c12e84170f9310ac01247c78f861f14122827d04f600bc22184188f871f1412182450f861dac13e827b066a00ba3e1c5ad0ed2097c3e147c581261efa3e1c5ad0ed20974312c3310049186e3128603803a180c30d47c18a5a12122fec5fd00091efe22d87bd88ba00323ddc005003a17f436686188f6716cc3b5808b012602443d9802f08861044199832d001a00940b487ac8f7317b42f247b38b661dac045827b0f660d5c012819304791ece2d9876b04f6162c0458093082210d421f823d04f6138c0ae8165037605bc012800d067614643b287b30ece17b42f347b38e9e16443d983d50f6f19e430b87b58d7e164a3d9c2910e9e115c3b0852d05ba0b643d386bf0d86185c307869d0d62133c2b683290f630e4c33186cd0cd51ebe34a84828f5b09e411e45118a22143c01247ab866a1ea622184108f4f164c3b347a5855e1cb23d1c0270c021b3c31247a18c4a009a3cfc5bb0f3b183c36b479b8d6e1b7c35f479985a2121a3cbc04d0795) (q (ReplayFast.packedGroup 6 0xd842e449d18116105a4e7c29b05e9273611f8191048906a60d480ef02c124e611f8243037224e2347c52f0d1d251e41b86ae908b08543fd81ff006a09dc03342b3867e0aca335c5b107270a4438d42ad8502019a09ac5ad09ea14c409a85d7055a120c34b88bb10361ac42de82850add0ab629885ad026a175c4e685d509ea0ab435886af0d22206c23284630b7616f41a3c34b014a061c1c84345842a07fa156c5ad0a6204d42ea8375055a175c4e680c709ea15b4311866b068a118c3e986d90b760d1c1c9434586ea0d141c941358a6216b427a86e30dc21b9434888bb10361acc2328463108a04d42dd85bd030e03a41a580a50d5b187c31b8104855b14c42d684f5055a175437186e50d221acc4a3846285f30fbc1f242ad85f214c42d684f50d621abc35686911036201423284630b7616f42eb8187055a02944e683918c060eb217cc5310b5a13d42b6856f07220be4231868d0fa6201436c85d70b7616f44e683ad014a060c30149cd8a6213d40d781a5108a1a5634a856e9397115c4e4c45900190eb61ba80c70f410b4e1d682d307b1271e182829b059127162ea88ab0a621de24e1c885109e22aa4e0c5b504e226fe29985d69043147441049bd893616aa4ddc24f09fa16f209ac84509ea04d423249b9853a0d4c16449b7894e17da4dac427078d0f5616983d493670fb41e349b1884e0f224d7c4b30b5523be29f82d711de21421eac3ad07a91fe610d87f8935b0e9c1ea49ab87fe128410d85aa9353170c20849a792b2105a4cbc3f9132d268e4d18410934b0bac00649a381aa105a4d0c12b03fd25ae2da896a82ff093c2de817f0455267e2808656808f011c05c499d86a20e7a4cdc5970d82206c32049998162020a341c8590bb1182621086090d05265e16183c686ef10dc1bb49958b9a172c4c9c51f0f91264629a8762931f1d942978762931b03e40ba498b87ee25e24c4c3a70eb9260e02e8982930f26041f58985887a00ba4c1c3f505ce0fa24c0c2ed005d25fe297878492fb0fcc1924919874e0f5a276c4ed0999245e2e689170b911b3621385cd0b92067448c86cd0a1a147401280a90166105c1e6897b870a23e2366c4270b9a17240ce89190d9a02cc01287e3082e00dc4ac46cd833a109c1e483cd07f20d841648025053a1b321dac7610a621d921d5c3b508cd0ea61d483ab0bf920b6135820d105925e602e83e692ef047408d87a292eb073c143497380ba08024b8c6630c3125be24d85a692db0ff442f46678c0a199a4b5c26b0bb1059e0b384e092d30dfc1c4832292cf003415183e892cb0c4418a858292c716c42d7872092c30dfc1d1495f87120bd24abc9570f1213ac3bb495d8f121e3c3c0895b8a5a132a4acc0d50129255e231877692ab13ac231494b849a221a35ec6bd0f0613ac3b84567871a159c3f3c02908951b7e2d885ad0e511b5606c80668d9f1f9c3b146c581ee07b235ec4e709ea1dba35dc3cb016a0f1a35cc06304011ad600386b48d6f008404a46b580921aae0f881ef0332045a344c3f9094216aa332c3f90cb312b42d5465782061192327c1b112950076327801c800b193c00240278d12009a304c6ab0c11181635e860483cb1b3c0f2464d8d9e1992321c6cf0c85163e362858e8c931b5435c461d8daa1872315c6d50c99188636f862085331ad414c458f8d76163a310c6b70b1d0a6632c82988c3b195c14c41e58c920792013c62b004d0076310801c8c13187400e40058c120012302c6050009254e296860a8103088c04049518b5a175a3f4c5af0fd122fe25688be91f30d4c47c494f895e16aa4a6c109021e05da4a5c18d03b5252619a84108dbb1b742eb494785f215b24a2c335071d1a8e35a86a28da71b4c2cb44d989b2105a34fc6d50d3d250e160847e8da71b4c360494181aa08fa49fc5090a16009249ec5110b9524ee0b6823c8c47188c0134939832605da21dc43b004d187e00e86890c3d24de2d7893589ce16f2499c81b0cf524c642c88d8925f16b42de46018c02001232ec6cf0cb924b636e856e810300441ff80809257091c369c6d50da616f2494c18f0479249e2aa85ea924b14d42ea492382e608f2490c43f0bd5233625785a68d2b233434a4853897216aa291c56f0b7a206c35745178a2e214a290c5210046148a48fc12903fd1a6636286990909247609682069237008400f85249233109c2e68917882610440ce80a90fc6009248ac2d90b2622cc1ed491388721762488c431085e0092487c0db050524360f881ed121702cc0284909849a1c82483c35d073d241625a88a48d731ae42c749038aa6240613d85e691ff129c23f48fd87de0f2247dc2810bd11b3605484168c471b3431148f9853a0ce2317c4830c5a118a314c5fb0bc9015601380550c521aac31748f78b5e13ac2dd48f58b5a16ea479c119090d1a3e231868f0daa1abc457484b89ea0abc2dd884b076d19ce36286728d231b1434848f1842a096c0f748ef8dca1a6c241489d801200e444e48ed8b66175a475c4df048923a6109820291cf13d443f48e58bde152c2f248e38d3619fa470c8bd0ba91ace35a86b290c3164c43083b691bf09ac2eb46278c4e009a46ec2d907b1236e401859291b316bc27385ba91af0024049889c91ab15142f548d389ca1192468c0ff08c919062d88640919f119407f88948dbb) (ReplayFast.packedGroup 6 0x272a5b9c06313952dc60da858496df0e3406d87c2892b1124032849507d52b9e573823c96db084448f4b59839e148a4c0c12f13020faa504c5fb0bd10bfe2a98b5885fb0bf450482fe96d700bc13f8a9b0bd52da60ac8157032a076a5b3c21115992d963978739110e1cca5b1c90d16c3014400f8116821b04340f84b5f825e09fc0ff4b5d8ab6157401748b1916213824fac53d13e922ce1d388b30b252d6e48185e716b315440174b578afe15ec0cf4b5588261044045862490bb217442f83ff097d24ee12e893a96a712e41fc880c96a308445264b4f841e1bca43bc877168e2d362e585c9085e27525a5c27f15f5238629a88e111252d262e685c9168f14644ea4a3794fe180c51b4b458aba179a5a1c25f04ba00925a0c5cd0b92097c4104b3f8bde28ea59ec20d0e0529fe0c58a7e8303061c0c04807900e237a583c23b160d2cee2a38549005d2ac60218ab0967312742a68b3785ca125a45cc21711712cd628384e0966710a421280248163013405883c89647084c0268b229663115c0064b2f88a22cb6229800c9657066c0f94b29888a00ba593c5e71536081a592c36106c60f32591c9dd03e22c860cc8b1f816e099258ec19d033607d258dc4a1063e0c6c1ff801296330e1c58bc4191002104458ac0ab15a5250606d89409627001c3fd8215006a1aaa588c8bd09092c3e2128416961b1e342d6878e960b2c1451c4b0996121382585c54509c2179c584c45d160f06e40ba4b05885610b44ea893c947328e42e44b03816a07ba580c063040d2bfe1778afd8012019a57dc55d0bd52b4e0688ad295f303fc0cf4af781b62bba57ac1870c112bce045824295e30b8c1f24aef81a6104a576c5510bc92bae06b803a829f053c0094ae986f62672425c3a710952b9e0ae84cc95cb0fcc5324ae391be216454648c98b5e232447b4ae185b218be29a862e95bf21644b54add855e2b6e16c862e95b30d5419c4ad788321044055809495ab007c2194ad3807202523f7c5e90fde1792568c35108321044055835b08650d461bd835107412b3e43c8419082202ac1af8432959b04940ff40ad81c60394056801100fd2b2613f8ac89597111c2ab85e4959315642f34ac78382158a562c32106460d6416647ef81ae1fba54dc1bf005d26ee03283e68d1f13943474561814e00922afc55f005a15820bfc5b102fd0ace2d889ba85270a4c159498d836e2632532c383153511ce2398a64945303d4514432586420df41924a2180722882561c007021a2432560c8f908212afe007820b02752af613c81fe91d301744744abb921a2a140038a54957308440f64ab787fa2ad611185aa956703d408b4ab187f60f22147c04d0799074609181fe834b0a2414781a503a103a60748464955f15044a881af09092ab61238aab8c1a16fa479c8bb11e52aa61fe89bc954f0ac44304aa5830a062c1474aa383060742550c06300752a7e27588871106119227cc4f90c312a76371867d12311b7629786dd115d2a6e15082f09533141c2e44a97813e0a2254ac5d901860f5a549c255083e16fa548c3a710c12a3e106859886ef19e440283768d0f003c1058686951b16c412685bc86db0db41bc856c95170cdc2084a89864e1042446c25b11192a1e27288a0950b07c401a890c95070a8c1784a818072104a53fc185050d05161038145040129f62c987dd08cd29ee06e828894f3024c1214a7789d6119253ac06307d529ce02483c894e30f34021840490f713d443d4a6f80920f32536c4db0821220e07f888294d70a7c1664a698126105a533c8bd0bad299614f8a2e94c708e42e74a6189c6160a52fc29f0591297602683c894b70a8c17a4a5984b608f252bc4e5099529561018a0f0401294e0048050949b07c40f680b3149929460f68a4f84ae09640124a4d833a00924dfc1a5137d292e2dd85bf09f6094430c4a49843e08840094a4788022916009831e94871104047841294830fbc1e34a3f86c602dc0124a3d84ba172a51dc5cd0b92097c3454a398a22098c2e64a378bae20c405d81a70f4128d600e86a70a0528ce2ca87dd110927864f084129463035c0334a2f86c20b22516c19703b528ae05480949453063c0ba4a2783de07cc10f81168207040c08087ba944b01941004a238bde179a510c0d100cd287e08c8053040d287621b8850943714d4476485b8aa609d42f5439580a6216a1b7c36f07292866137861a942f17bc2f44a158aae110c2f540bb817602f42ec4a13836a076a508c5eb0aea17a2507c1bd026124ae242823d12561a5a328c2870b7a206c3284a0d8b5e16fa505c21103e128261b58394940f096c0f94a058b5e1922501c27b047906060c08286940305c412249ff86ea120a4fec17104f609124fdc177048527e629788ec93ef128c2d549eb93d617624fac53b0c4527ce0db8176916722cc1ec49f1883a16ea1b9c37313df0a4c19447b58c421ed204ec28d013a0a1a04dc0a10512027c04d88a28143029405088a293db109c1e649eb906210ea46fc5b511bd27a632683288c6b0ea431a81048197020c03f80cb01c5279e13f85e693cb034c20c49e385620aac3dd49e1870a105a4efc22113bb01340f749db8042007c29349d9848e07ca471c3d911c6121a4ebc2db05ba1e8a4eac26104c600923fbc5cb0b92098413187f693a7097412f8911004a))) (q (ReplayFast.packedGroup 6 0x2fc30d4949929200ba539ca7315ee0a0c14d8af714e62fe63d5802e9763104420989b9059e2eb2539c46b05362ec45fb829f1372003418a8a72976321e45d88bf7005e10441c68a6b00462c225fbc1c102ce2c225fac8bd14351a560e7852d09ce1a525f9c02f070a29a25f8c7d5158210425f7c353053a0b1a5d4c3e717520f9214dc46f05352fb6542820297d71e4c3c287370eb21df450d82d9117a225a5ebc78909ce1e3a03ec07d03f2020a14dc29b08d62e440498bd697d317d42c284ba97b7099c1538bda95830a74006429b85362bdc1338ac10b9e2e442e482cf015226c456983150b3a26e420884350bc22f6414181bd040608243b585d90dc6183c3ed4ae18ee61e143c887370eb21df42758ae097cb13ac3694bab8dc61a443078baa9753018c5c4c2e900192b065d4829b15ee11ac14181c1037a2b045f2802d0bee112c5c487fd097612fc5f3c3ef043216a23fec30505721ff45f1c06300192e262fb8b8907de20ea5c4cbe3062a0f741ef884117112f8e5f183c897cb0a6c57b8ba9050607040da8ac1005a2edc22585850bea23f45f1c2cf17212b060168ac097c300e40334bdf8f0e14d43bf4bdd976e16142ce85f497532e440698ba91787110c5d14bbd843a07ba5dbc31306b20e7a5d4c29b1722034c167841106a60a745e1429b853621e45de829b08d62ea414f82cb0942117a5d4c27912fe21e413382a717ba104235bc97f176e1adc2ec86e30c1e16545d4429b853621e45d8828310f21ea40174bdd886a2f6e58685d90dc6183c3d34bd997b216d42d9872097b31ca42db8788853711ac14d42cf806e2ed214dc27f005200b443c8417059e1044225831510f2105c14d83e900722f5e14f800c97ab258c39385b70f0d2f4e36c8a8c8d7b1af42de4bd187d2112a5e7c029005a2f141ef844a979b1e74546495790ce2ee235bc9570f290b3e16582cf00121ada5e5c31306b20b3a4d3c0210046099214dc30505360b2a235c9a708d62bdc5d34bc98b3e1b124d3c46b15ee00bc22989a6978f0f741774bc583f217dc2d44bc18d7a2f043ba49a788ba00a44d3800b000e2e4404a8bb500422f0e5d682c8934f114c4d34bbf84f609f401749a7934e11ac43c8bbf01b62e9a5e0c78709ca1e325dec5cf046e105a3eec7950fba2ef25dfc41501222e9e13a802e92ff25fc5d34bbd951e1c4a4d3c00b000e11bc16688790042269c2084bbb8dbe16d43934bb9876a175a5d3cba70f29213e4278792976f1a343e988050d8e17642ca87929763036c0698414974709fc017446b88d62e8c5d883150056001c4f083c9176b029c04a4bb188a62ec25d9c80514352ec6015846b0016001c1648021012a27825d7c75d0f02211c39d4bad862a0f225d2c7750f1a22143c34ba388a62e8a291c4e70a452e8e235802d0056002c00382cd10f2008404a828308861052235c45308d6002c5d184b30592008c1a9835901ee10441c689e1046e12d401681d90b0a167c0f64ba393c208dc2e7846b04ce0a9c13c8ba5086a11745868ba71746127c434884e9747278411b8ba508ba11ac13c837f071a2e8a5d5c59317531e143b989550f212e9e2d685b30f0d2e8e2e7802d00160a9c42f8023059212745d14ba588d6278411b82790116002c208832d066a0e1c1bd82c9093a00941538ba38b9e099c2fa8585032a2c344278a5104122e8c2cd484f8f0a1dcc3be87911436213c4aa4ba38d7e2e7e40287631733286c3b04b0d8f261e542c987dd8fba255a4e2c76f0a6a1db24e1c97f0bad231e3c98a7d0eed217e0ec88c68c5f07b40f9821300a111ae229846b10be11644f082370b9e022c11d8279054e2c3421a843d08ba18bc25c82bf13860092317c7690d7a25fc317876b138a1b8c34888bb08c61dbc3a8876d12a61cba39ac21f03d918be35e878f0ef61e0c3b887570e6a18ba586c46b13c208dc045823b0016104419682c9004a12e44e1c0f7005a07740cf485f88a6217a39ac77b05b21cd242fc46b04f2002c16688790596008418a8417046e03dc00385cf10be01440f9485f8bee217a4bfc5ad0b5e1e22235c45313c208dc235840f00160cb416485cf08b22e6425e446b973e278411b85cf011608ec13c82a708ba104421a8b9b057e00944e18267086a1af458686bd086a099c4bf80ff1746255c23585ad10d21dca4bfc19f038a2e8c4ab85ad0bb21b8c372860f0d66164c4bf856e961b1e3c3b88b0d0bb2213c2314ba38d1a1f4c40286c70b261e144fc8792973f002c166887900422e7a5d0c5f90b912e7e20b823708b212f407b800703da07cc10e805093871e343ca878713861dd25cec7510eae22143aa4b9b88b212ea5ccc109159e278415f823b011629440128151033d097e12f802486230c441ac82c695e7293c5794b9781ae03441224b95889a0fa41f38389150514e608e853909092e4e130851b0b952e464f088f9082d2e3e21389950b92143441080a901662e364f0841711f20f325c5c1e30c410fc61f88a5c9713125c22684c292eb08344ba4b8790f20c7a5bac12f16e92e16017812f16012e0e017827f164d2e060db82069447154c5114af187da2bc25bfc125040d2df613f8b7b850200ba5bcc3cd00ee0f1a224c4a5166d111e53a8449088d2dde140805f040d2cde2ad8b3696bb01945ae444794ea111c0174b759602) (q (ReplayFast.packedGroup 6 0x2ccc621c10f141530fe61f83c89863023c0064c0b8d6e050422a84bc98132f046044be1805e04940ff8207042e2f825d5c5eb180e10424e3cbc1054e302235bc14117aa01f415386b7138e302c5c88bb1062a0b2425d80211755308608781ec982f07bc0a681f298170b34165887900421294586841098131d9c2c986c1106e118c3af46b7828201f415384c3062a1adc5d8841b17aa302a5d8cbb1172230841e44c07870e23e25eec19103e52eae5698c30938f106c60546b7897a21c416688790042104420b8959007230c20a0c07d138e308c35b8c07096e00841a98c29082e31144ac803902811ade35b8c43060a0c544e38c2311322a642e7857517562f4615f89d49757308c16688790042008c2088417134622c44ac8039005a2f424e3c9c70d6e2eac1af8871078a2ccc164831317ba312422e800d00be305a5eec5f5167630225d5c9c70d6e2eac60384b70042008c1a982cb1852105c62289a312b2001c59d84e102ea0f2401681d517b9312604787bc97571adc621831500fa2eac623c3c900921ef2622c4111842105a621c45509812eae16688790042008c208841701aa2b4c59d84e1131b263410349c78d6e2eac1af89c705920c4c4a2807d10e22ccc620c545142211142048167005d30fe20980370f7930e616781f2975701f435b8a11088a15145d583150f56117461c8c3b079230f6024800c987721e401784e1082e06dc5704c3980420b3461bc04f07912eae03e86b70a8a26e416484e1082e0084011898d15c32b4c10346b78d6e308c6168ae1093a308c5d54c35972226c4610c0d5059d2eae2e789d504c60d4c586c4170caa2562570c6b7184630b403e89b90592105c010895915a600dc0a0cc3109820844505814104091f763ee8792909f04bc10346b79756308403e8ae1062a0c14189849d096e10d41538c35161a1adc61b8b2314b91ade35b884e986f30dc35a800d0daa081407981f1078a013c4ac8b90986f10f422086b9185f00bc4d0800c8d6f2f6410486b70b2a1b0435f8837100a17544e28c2f18492c361538b0c986b21c41668879082e00840118ad301aa0fa4619c44b005a0e3442f4ae1886a2f6415389b905920b2c5868021161e2b4c06a8c33093e2b8421e8b7f005d30ce2608c31891e081a617c53512aa1dfa570cae10b261b0435f8837100a17544e28bdf12aa1d8a616c411176221e2615c26b0e392eae614849d159e0c4c61085f517b20a9c586884f1762106c5d54c2993720b241af841097570f14599859317561b0440d8ba5184f09ac393484f8e4a09ac4274c2584d61c82611c42710e12ec62088bb1005623e2610c07d1842284422284430aff117c07e802f01f6154c2f3857f0385308624e854b13720b2416585e70bd600840118b0f0afe11142218095000e00bc60fc179091e070a5d2cba50b7e23dc4844c1d983a14c42978778983b1dec29a8782974f09dc5d34c1b928a00ba4c2c98505f1306625384b30591304e0dc81b5033d27ee13a89fa8f9709ec3e5407d853e01f2603c4ab096e0b225edc0db180d0a6e278853d0c3501f614d835f17b60f14609807c982f11746004c15805e2cec19a84e098272ccc608ca4f08d6063c0858c058486300e049800c928b110c2ab894497fb10fc1f24bdb85362f3e2378870978b1f2412e8bc38bf226525b8c7c904ba265203ec46f00f929ce004833714e5255e3a2874d14361d0a463c0b5016e07ca408c7870e721d6c3bf89530f190a7640888ac80fb01f414d829d08122fdc06d8bc305050a7603e829b06be271c153829d062a0c5c1898bfd078a109c15c8bdb16e23044463845d05062fdc0068bc51805231e46381c10505231e20d8267128a11745e7883f036a2fdc0068455081a12f401d81f902a603fc4638bbb12ae30125b8c42709662dc4608c45d181f035c0698c0097b70a6c03e829d06260d7c4e38bda9807103401d4c01807600325edc28104fe2f3c2ab802e979f25140174ba58c821c7214ec35f174901f603e829d01b630045ed829d01b60a6c03e8c03084e0efc1af89c7087a0fa40178bcf05360d7c5ed84b314bd2f6e14e843500fa0a6c601842717aa2f6a5b8c2830bea07045b8429d853a01f46038282974b26e45d282c897572f545d58c098b0a2ede0ca819703e52eae2958bab0bad0a7614d802d11f22e9414d8c03005a2edc1af83bf00fa109c20d82a705920a742598bd38bee20ea14ecbd5036a07042fa829c80fb01f45e1c0db17850a762c28c0a80fb0a6c03e8009053a29ca03ecc03180e0a6c5998427077e0f14214835f054e0b2418b830507ca09fc6048bd3094201f2606c655012901f6071807d08be195407d80670ff5302e6028b6f90d62f045b74bd388362f4c314855b070e19545394bd3893a154422f85e501fa03dc2bf819f048e2f5460587730e4a1e143c884eb17a61f4c4aa4c0b8b261b0440d85bf0ed130260178c078056034c47c8418980b1dcc3c8887b0f15300e14d835f14d530062258bff805a0a0a5fec87910e22e960048a7394e610625b7c837103616ec5d24a738156034c04a429b88de0a6a235ca4f03e50a6e5fe8af714e62ffc6008bf3053611ac5b782b900192dbe4dc8b6e980309d45394bff94e60a6c23587d795161f5a5feca73053621e42088b6f96de2fee270823b082d29ce2378a72817f) (ReplayFast.packedGroup 6 0x25fc20d85bf048e06cc2388c6b918e18ba0d9c41b000e024c20c89c306aa06ca633c4a918ce104453283eb07ca01742034c6788a2114c23888c70866008c6018c5788320d5452789c393f608fa4abc86714350a6e05d829a8367293c08a8a5103e6082401e845108a61adc0d9820704ce2fac2ca86c10d7e203c402895711461d743a987550a6a270a623c3eb187f018c5974c338efa225c3c24c23805e024420c41b3836604c260cc9d50c5d30365278c5498131da45e8cadf0e3506ce0db81b2899f09742674bcb90ce0b32494cbd50b261b0440d8ba50ed123ae20589cd166501f614f807c90e302541678a2b003e289a401c76317aa24d43b247fd887a110401747dd871a15923dbcbd10e9d15a65158c388acf219c25dcc3f0ba911ee31d811e836706cc0cf446f8e661edc3a287790eaa103e1d3887c878717c4481435f881e23aa18ac1d90b090b3660e85d482e71e143c88c330ee5050634f84cc824305cc122407d828201f4166812106be0f145998143949e24a42354121859a0504090846f02860c541e185a3137207c453480f70019050e16683c90092272416683c900920504090846f00fa11ec4dc8c29028610f4606414382420504166846f14ba01f41e4847b137201240a1447b809e11bc15f8a4f004a08f40b4816d08bd050e2b38826824305041668121062a0f0c0a189b914d22724260847b0212003223dca0b0981050e23d82c508d5048616683c90092272c16683c9009200340a082cd00fa1fac52e83c9009e0124237856906a6104415f80150982268c1ac84bb021204843d4843d071a159c0a181ed02a22fa20a1c4c103d22fa40a1820489771f7425d82bf0ad11f761628569949e009411e816900190486084802f02de04840ea823d03d2054a166c14100fa0b341af887110e6293c11f80931831122e3c887950efe1d6c3c387390ffa164a166c14100fa122c53487eb054e11bc16682cb004215a425984b90942003422e8803048e2f043af84630fa620dc36c86af0fba1c443bf878d0f0e271e29688ae900708f407a8c548fbb0a4435e457f8256070a2b4c46f059615a424e81410fd611544e3456988de05043f58bcb059601f42458a69054e302425b800d08ba15fc4bf85690822268c21a843d005e05bc11e82470fba200c3b18c23186725543ce888698471e44388877f0a6a308a401c7730e0e2714611456994d20b34006802308ba1fac2b48c33082115a601580290ad2217a2bfc46f00fa05042458a691812003422e87a9100615fa604c46f02821fac03e848b14d20a9c006845d181130b6557861a981b209c10a8c0d185d308e1068838983311ec1608a4f047e022c317448b86a621e4527847b047a08fc23580930ac205a45604141891611bc61181410b9e098c4ea835300fa30b4413448b88de050462b848b094226e4164835f18d2168c4dc802100fa08045698b0e8acf3034033448b8282315c237848b0ace12cc60c89b90042008c1af8c6907de104420b89a312b2112c0038655005a151c63547e7805a1f9a2b3c14118ae11bc2458c6713720b24010802306be31a41f78411082e268c2b389590896001c623865498d705d42704c69988a0f22633c48b0bee050418a883a98cb04bc0ff4c638d6e2952630c0f7022d31666228bcf972223e401582ce8917050403e8bcf18b2126425089b905920b2c1af8c450792122c6304bcf828217b43668bcf0b9131862ce85e698b311bc03e814118ae31642f88a110bce11142218c5f8aa600ba62ccc5913720b2425f835f134e087c62281ee98b312e462c83c518bb08540f88c5b81ee1aaa62cc31517620f2422e86b7104d315e0a0846f10e20b3443c89a7004631140f980f7144d31560f981ed044201420a0c46f02812b7e56f86408dbf1b7c2df4c538c82216446f42f197fa24841c582f090232f544088c518b7e16ec48484e70c821c8a627c977090d01d60ff8075040d1ff629a87fc989b09ac38a4c3f8bb2309429a8c1e9877139c2b74c358e42224c38f4c2d95a6105a5d7c7930b261b1c34d8bae983f09ac38f4c0d81b2034420a498993121d32605c8df0e352f463b0860b0e592e6e04380249007111403e8a108ffb0b6440144c38efe1d6c48a873886271d8c3e0876083230eec0518860828306446118141134600ac47c8305866205e64ea85ce828b051422e86b6828305e40c88c23028201f418984bb062a0c142618bd10b9d1ade01a800c8987308c1668879004210446268443005e156461d431388aa05e60c88c23185a05040bc84bb062a30d416688790042303420b417982f206446118141174105e60c88c23185a050403e8443087e23e462283131362172418a84050bba00bc16484c31736049c0118179043a070c0a581f086270b34165802f004612942ae81df08b2307a0c8c07d181630fc0c880d9028906460a086b708aa12ec18a8305187e0c4c62687fd0ace112c016833509c211745148175032207cc1e28c448ffb050435b8455097630fc1898455062a0c14626845d0ff9313643882cd10f20084011841713462b4c4ac800707d2159c2258c4789c200b40ba431382821adc6058455097601f418a8c3f060a0c4c4a28bfd188e3132625c55902cd311e6258c46989b1114438887917c2105a61fc1410d6e302c22a84bb159e0c5461f8c4b878a)))) (q (q (ReplayFast.packedGroup 6 0x199a00dc83710362a7a000c5350b66165441488390d821b1c35f869b100a225c50d80c706ea1a7c08d811d0a6a16cc1d686270c86197c46f82970c92000400d816109d90a5e1ba83d3052e0b7a000c64d0c8600020f2c00f0ebd00060f280010652132c26984ef03510dbe34f881b11ee31ec3f442fd96a2269c55c417f841a083c374400f8ed6113c1b7878515da1c940bf877d183a237c37186e511761acc4498119001e044c50584530cee114435b400f8f16003c38781cf0ade138c17e436f90ce05fc60e8aed17b2003c25d8b95086a30941b784e31042147423c842d04c629340f98209014e10542cd832716e21b021b7c17f001e0bf65e189d508562e82134c327099506ce35186e482ff113c3b3800f0a2606cc5ec84a904d2164c3b087630a6a201a007caed001e05fc3c987290f2a1e3c2d882fd02262ae422782470f12183449a42fd82fe2bb4007844f0e261e5439485b10f1e1e043c48bd70a5a0b4a17dc8650d410b5e20f841d0c3105fe0bf876685a709345ac42a987f61e5a0bfc17f001e0aa42c942b780b20032154c44f0d7e201460e88de82ff2bb45dd817f0962113c134c7150b2505fe57687271776003c37e85930e3e1c8c29886c10d8e1afc40d869f0d3620142eb85d5089e1c7c2988c350e420474273889711b2132c1d680df052a0d044f440df86da0dd435888bb112d030e2988808817f0fac051c30d07cd003e227800e80e3013c63f401988b60032007caed17aa12a425580190f021e4c39487950f121c4c39d800f175e1d7408e85930d821b1c35f86c9103618ac34d86790c62182c29b8071049a1b7c2de834f09e61324115822f0b1a026405f88dc80e3206c3ae811d02321ca4133824d0dbe16f41a784f301be014c06182050f42082410986030df6028c04f807081bf0b641ec82d3122a0ebc0638976801f1e04254873b09561c4c394856b08c20a6c104821308a2114c2ca86fb001a1b0436386cb049a003c01880631036198434d86150da61b7c29c834f09e605fc29b82690512037406f861a84d3099c1348b010f42181c08c865d0c0619b42438a9305fa0b5415b417f890a120c08c82d705aa081c4bb826714f5006657684ab00321dfc3c8878705360824613864a80332bb425484ab00321cdc392877d0f0a14d4387829b0412084c59786f70062237c126826b0dc61b9c45d86151866224c14482d705aa03744bb40198b262f5425484ab0d8e1afc34d880500321c2438586ff0a6a225c2ea860b05a210d46238702803312a45ea87150d96185435f88050d82206c255856b00321de40bf829b88a2114c2388c6303e105fe1048213183e1bc446f824d151a0a2406f8a7f10620a6a00ccbd50e2a1afc40286c70d361984360862b1036118438c873312121d5416c8a1d07aa10e412686df125e0d3c40385410ba6181c33686850d4e0dbc28182fb003205fc21081e30552313a484c6cb0c2a1afc40286c110361144229800d00c6295410482131212309437986d30dbe0a1c14480df069e28da38cc535112e224c50d85390baa0dd4139871907a60b6c50281e312ed1c66139843a8e2b1afc40286c70d361c5438f87210a6a225c30585d505a21c645e5c435188d11de23b807c8c97192c50d4bc589b2090a5cacc1d0bad2dc634f84ca961f1a6c3e04aed88da06ca506cb3313c124ce599841288df2844254843f086a11c4229845108de31d42618c03048a05dc0db820700a61d9c2c986bf0cf21d3c396886b922a24643a144c3803e273412b80930c5d11be508843f086a106c435840b0812091c5278257048a2c3c0bb81b7040e014c23787910f0a1d243ac8a0d12662462237c46f0b261b0440d8a0d098525765f987d4926331b43d448e188862bb2435c23f081628420d9c44f0365184e5b885c88367184c0d98bc51741199e2d988c48c2706cc25584a908a2114c23886670f261c4c006820d0fd6281c20d8427007a1adc020874d0c26101c5ca89888ccf11c42298451036612a43338b2f01261fac503882b084e1adc0208267080e2e545f5466788e206cc12d81ed0412166c35f845308a20034049882b04ce2e7a2b6c24503860da6048802e867b1fac08a87c88367113c0d9897f067a1e4c3ca845108a60034435878917ae1e3c40d869f11b2257420d832714d10cf64bf81b3183a24c421a82cd0dc61b8437288bb0d3e1acc5e5877d0f161e443c28b2f186623842738031099613342b68369067a0a5419480ef0ccd24c660e893108e2114c641820914a2008c62b8b2e990730742ca86bf100a175c1338c8198f22cba63fcb330799315e0498c570fa924c63c587910f0a2cbc63c87d504ce106c49885d6979725fc21a8bca98fb104c208808b065e009263dc41b151131e604987d5139a08fc20c8b33016e31de1aa843298e7114400641b3889e06ca638ca6507d506ce0d9876a87ab164c36386bf0d36201433c85d50bb2214429a87330eaa1c2c1ea82d9122a31cc43e4aa1965e024c0248aa0836725fc0d984350ece164c35f88050baa1d8c29a87608f7713cc3dd41b3836631c45974c75878e0f34026840498e7030c1d78c4e98e3001c04987d50092315c212811508d531be34d889298db0ccc0064c67866600ba56ac093165d122e0118ad483671d9c0d987d5165d06ce25584a918ce164c360881b0916) (q (ReplayFast.packedGroup 6 0xb56210817884a31f2420585930d7e2014128825d02da090a073c1a50146000407385930d7e2014128c96b0e3506960518001086a141c0838145860a1042083c42b0f9227540b540e78a0e116c281825d03ae041a051c00f01ce028c0a2877305be1e4204fc09f0349051605180e70ec225fc43389910ba9028e0a282510e4a039c3c8800f0ee6028c16a896b0dc61a441ec837594de1efa16ac72508362b7a0a2c0e7001e05143ba85ad0b261afc40285d904a230aa0a2c86704a22eec07380a30002164c36088370bb2099c1ec82d5079a116c0a242d588363022128c0010146052c5998251052f0cc422e8a690031094659983930d4e009411d80710ce201f2051c7670ed2003c3af876101ce094439f85ad11de164c36086c70d7e20dc34d880510fe2abc2ec85010145094600084b70e59093e24281af0bad039e07387668297142c351410782da29e4083800c81cf003c00084b70266039c4bf814b0eda2714397824f0edd052e073897f000212dc099814b0efe1e1c39c8bdf049f164c0f2c6c10d8e1afc34f869b100a224c44b8a1b035e0dd41d682d5018e189c326863b068603bc08f414b81ce052c2c9419184ae30820c5c501049e24ba0b5c10f1571052e3b082970ec5041663e800c81cf003c3af80e7127e142c2718435001e000425b8105166624cc20880a713720f32082c5930d8220dc396887f0e7d039e0f2816b00fa10d408280e70ed10416599893308220cc42b083cc81cf164c0b584350002052c07384130822022431240e7896e1b0422d8133106e1cb439f800d0a6e0abc073887f0fea140408286350c6e064430f414b8002052c5dd816b0d82206c22d84350836062c2df824704a20cc4012814d816a05344634251883200dc60b414d829a07ba0c5c14b17761b0440d841b0b7e000425b88f50e36094427f818b0e5a1cfc00682af0c32039c1d4886082d705ac3b444dd8092282a0b5c435029605ac03e865d02962eec00085930d82206c087841b116a2ae20b5c435001e000425b848b1516075c011845d001a104c208808f066a2cec36f4107820e05ac0cf414b886a003c00084b70296138c28580a10b261b0441b881b0a8e13743ba454789c61a1226ec73910fe1d2a1adcc7915d600ba0a5c001086a1a8c5aa8001086a1a8c1ad814b02a21ac426e833103da08e420c44dd804a293c05a81f486b7000435186b102e217d400084b7086a1a8c26e833106b610642c2854706d1137601284dd0116106226ec00f066a137436fc39f17d11ac621a86a7066213842a3854918451a9e57980248d47095c0eb816d021e067a350c9d50b9919c65278bc485bf1df43c285350b5a0b7c2ea88bd1865199e04889cd126519860498c79104a09142208171005d0f4e13683d2856314fc16e8482800300043b340a196662d52000c00f0ebe003c26080010142142415884270a0e05e2320cb3300e2013c5d642b180020284158800f0982142438283470b261afc40285d904ce0e4c416871a8563003c260800101420ac4284c50906620e7415f842506c90ac600080a1086a0ac42858b331266158433883d907990ac615885ad0ed10ac6433859300fa000405082b1086a197420d86408cbb104c5458a6f079a31245da46418d821da440d83198c821c6a158c0010cba000405085d70a5610d452782b10faa1efa158cb3302da198427040a18ec2028400082b10e0a0d1c18c4661881a090a18cca8f0d7e20142ec85070631097e184893b04bd0ac600782b10ebd1976133839285631c14050800f0002130439f83470bea2a3c1068839056214ac011850906620e7442f858503621382158c6c1106e1afc40285d90562267c3334393949e0c2611f823d01161972158c6c70d3619b436086bf100a21442ec86670147206c29b83d28143003c00084c103ca02843b08705041a165439f850701461b0441b86570d96185418c8a7e8147141c1a386c1106e0c24158846301460d3c548874e868f16d41c9430986321afc402883106110c66133826b0e361fac49d87c886131b1c34d866d0d821b2c30a880f014619843a740a3886a028a050c7610e0a164c0f2800f0002130410685f50ed21b0441b899f0a6e16b4363869b0cda1afc402881b101e10d439f83470d4220c4184831901420f943a746a18d8220dc4cf85370b5a1b1c34d866d0d96185435f8805103610d45498603068e2544418852b0f4202f41468289038a09342c2871b09c6142c342c8f508362d52336c11d0a821212333c267184e293c11e8923047e05b408b856103e5198621c809b0c35197e1a784628cbb05b4012464b8d961854360881b04aa2a5c2df4537903620dc27f8463069623d21a3c6c1106e0d1c35f88050d8e1a6c557881b101e174c063848306ea16b4050843a8147117422d800d00c6028c53a45038f922d52276c54104da175a210c33106c90f6615388c100f90f560c78ab287a72a4c50c400180021d8a050c4390f42180c20f80a10b7d0d1e15884ff08c50006000876085ef099c60f825b14b220ac049808b0d161fac3e48427031e31aa000c00f09820794000870485bf16cc2ea86e10d3e206c3718691119229dc4aa88870fd20d2c0c380a506e225c44f742978d821b1c35f883710361a6c4028a7712aa23dc4438897155e0d1c50d400185ee0834000411b8a6a) (ReplayFast.packedGroup 6 0x121c50f83da845f05342548001045e144c2f784211132226c3f087c90856065c1cf858508a2154c508802f06722792117c001045e28423c9c115166631d2117c001045e0ea22bec0a904c90c561aa8418845f1da4000827f0afa1e4c000814d095612a42278bd50b261b0440d86c70d3618ac3d687630e36099c3e88247062a104c042822f09921eda3e8c28108e230e4209457d800209fc0a684a900021e4c2ba857d09561eb4140845108e20bcc01788c718ee0e3a3d6c00109be00bc14d84530426101c5d44793829a113c5ea8769029a11dc3ca8b33083615ec3c98115155a304a3c9c14d08ee1e54227860d0f251e5620983cd01a60b3a3c9c41b166616fc08a824716ae05ee229817a8a371f2428d8a3c86e720dc40d869f06e5094612b8250837306e459a8409153110862f78420829b05343b347198aa6179a16fc405079509a60f8810f0d5505d60f082de829b00040a6826902ea111434ec27916b505d6000817504d10536134814d000217bc34e85e10b261c56360883710361a7c3b187150ed1195e27786568e2b1d7c1b9c5af11ee255444384eb14ee0d2c12380a5030e08f430c815d0cc613341b984d08e131c24397469d800215d43d982688d0b0f3435581f102162cca134c0010d3a1a141348b930f911c3e13f8a228e131db43a0840f0ea109a644c8b4704d11c0e3a1873d0c161caa36fc8e10dbd1a160a686848dbf1794508855316f51ac636086a3903619720b8c43f02e223845088553005e137e21f80d701a6137c20c469d829a00042f786858b261b0440d87690cbb1c6c3af894b0ec5190601a806689bf02fc63844c18982104a26ec27f11a9130616783cc896f09e446a44218a8a17921c9c7750fea1d2a186c00102eb09e4508414d829a05d449f850b00e219042394175829a01f4186817500e3007c038417580fa00041c98023066210940ba865c87270094087845d08b61374006430d829a1304284830d0c820092186c001029a130403e85090a8a11741c98421061a179447084b688430f345378420861b15f4000845d00fa0c3450a8c40896f11142048c4b005d0c3626080010bc2283c539800d00920f2c5bb827f061a306a1c9c279072510866228337001905360008545029a15ec2f383a991c22df218ac5bd0b621c6a0b8c43f0bc905360b8845b029a01f4000854508ba1eac18a84b7001a02242098417088a137c01781d5075217845b343158002130418a801308410c5600f81170096223a0b8c00102e2053434287ab062a28442228b67005d1a162608013000215140a6807d08b61eac210c421062b0c545d14421800228442f3892112be15f43584315888a2bba0b8c315029a00040b884210d0a00941328331188a2ef2342c45d021e087422d86a703e1108622e845b001a010410986aa862b000418a825901161f6218ac14d000205d40b682570f5905d603e8545004a0cc42108bfb0afa179a0a6c001029a05c62f78b04829b000418a84c102e205342458545086611741988b0909c22d9c0ba417182e2053605b814c82e3122c2a2843308ba0cc427081710d3a09f434288e1005d0c5624584b70d460c5436f848b000210cc381833116150c5625b848b0002318418a8703015602dc3ec47038afa12dc009848b00fa00042a2843308ba116c19884e10d0a2844490895f0d63100c18e46a3896e1a8c35880b5016e1bde10981ee8dbf117408b88c68d63122c22d826508ba045c0f986a780820032351c001096e122c63086a3062b231c245854508660e7448183148d4712dc2458c6100021514463843308ba0cc427081710d0a1a7650a8b2914211a162f08b07083119c621385cd0b92096c4ea836106ae197662283cc8c6f05b453c463588562d0c2e545478856172226cc08b09b21a9a007c32d065e0bd2000c547000217e400784bd160a041c48b85c90b9a246c12d89d50fc62c32312c97911d225cc21e8441107d17f610883e50caa0a8c22f80f71219151e2a3876a8beb091c55c4567963a2cca2a4c1911665151e000800f0ec21d7c3b483bd826a1d921d4c585133a1382182cb9114dd0bde1fd8a5c85bf18641d48b8b0bf909a62e6857b0b9d09460b4810b16ad0006000876a83cb106405a8c76834b06e411f416782ca08f208dc69d04d1039e49f854902cd028e003805080031d9c00780e7014600040d2843503ca1db408d876e83cb07945ec84350acd079625b81e5084e0b7c51d41e5826607942c984350d7e201412887790b660bdc2ec4251886a1afc40282510d8220dc1ec83050e89094639883d90e65079620d842b04a106963b080e7034a2f640008133077a151c2c985350d7e20140f283d88a8f039c3b143bd800212dc0738733034a31344ab4305911a21fa0d2c0a3001e000425b80e7034a245c16fc57b0fd50696099841b0856109c2c986bf100a09445ec81a5138a1dbc61588ec834b1afc40286c102660b7c0d283d90ec50b7e40787310e860abc45383bd01fe00f450541a58e5a06943b142518b261d7c35f88050d82203c182825107b21ccc16f874487b316cc4924305901e1cc43a182df855e229c1de80ff007a11aa128c6c1101e1cb412885b30fa21d12128c72d04a206943a242518d82203c15788a7077a03fc01e8a06834b14d40f240e78ece069405180e704a2141c03e85c90afa))) (q (ReplayFast.packedGroup 6 0x17dc45246938d26104a066c0b9019a0392134c769042a1d7c05f85ab04d21cfc38d876509ea2a3436b869111ce20bc39680ff07fe21840f681f1121a269c022843308251a4e20c848b06aa2c7c581843284d309a42f881068afb0fcc01780d301ae31c420c43bd8ed21d7c1de876084d308544818923120602fc2be85ab0ed21d7c39f87610e9e0e9c48183ff0e5a23043498a8b082602a4132845d001a01041344861814e07bc0f889a710c1248e05f85ab07ee15f620980a703e207bc62e810f0af9029e01b80a700a1240e2458b1f08361d843b4873f0e361dac3358c09063209341358c5306f21b5c36885410ce6185c2c782150745163e116858f01820e9c21d47cf87ee2ad21d1c58d0f9e07ba083c8b7017f041c05f83a30d9a109c2ce83c908260f1c053807d0a2231621d1c10712060e8c05f85ed0e75240e1d180bf020e17b42f487b911de2c145638387082210ac46889d5157202fc08383a30bda23bc58287b90bd22b1c1c3841111a2217446ec2151575234621587c913aa066c2e543a3820e1f0c1d1485f80c6295239dc9950a8e27521d1c761020e237425c80bf11de248c48183a30e070a6c3af87630ed61c6c46f86e30d2222ec38188350e590e8e48188dd1246041c05f84b9160a211c54582cb0ebe02fc0838b05108e087c25c873b07461c6a39dc73b13121d34349885f13a90e8e582884711de14c446f86e30d2222ec24281190ff60d1406b8283005a0e8c16a84e30a1e23445a84923820e12e405f88b50b3a2c1448b8655085610b43e4810f1831237646e8107017e240c477829b0e361dac46f86e50d661d8c38288af09ca1d7a484c78909ca22bc4a384649207041c05f876511df17cc46acb930f922d2234ecb470b9902fe05f876088ef113c46442d386c614a214dcc1d0a5a1e2205fc107042a02fc257829a817f041c10a82d30d3a235405f84770a42195403e807111b2117c07d80f70ff60d140f88281009a019a46cc86b054a2df4236882688ef1174464845b097230a423b859d187a0f2a23bc4770bd1235646a83f917a52356477876911aa0fbc5e948d58ebe1d8c46c878f0e761d7429688d491df085422e88c908b612e4614800d10c729bc02488631665204610a845314a90b4e08382d30f8712bc10a829a89bf2b0c52a40bf820e1a7405f84b9116a16742f4865f0bca137c56587c2817f041c34e84bf07e602fc1f2846d05c60b843f7859f11c611744088bc891c71adc35543bd877a1daa23bc5e50ab211da45ec82700a622f2169c7690e361d7c08382d309721a7447142d38d3a23bc5e08bd50eca1c1436782d291df1a7408388dd09721c6c3af88e38e7e1d9427a872d179a239a46ec8c9020d236609a88c70f051a4e15781ef03da00f407f86928d3b041c253869d096a232245ac8b507cd232610a845d18ba295422d86b68d3b1d843b4869d11921daa46ac60b06de1a5a453c7f3114e0be2464c763020e129c3af84eb0a6a2b8c38d48c78a6a0dbc34b86e11126286c08c8267068923063af82af0ed61d8c275853515b61d3a45ec8e3023207fa45ac3e5114f2994236489d8e6614d439d46df8e8a14d43a6469d820e17c436f465f8bca197c2f445478a3a151a32fc6a3158d11b62088b150831041e0838766861b084c52a417b951630c42094107861a00040a6865f020e05ec403869d122e104c20885df070e2a6c23680a915c1226e39188af0df91a76186842b0f92053432f817b100e041c08a826108a207cc23c82cf083111e61c3833888db173c41084790d3905ee186817b0002041c208887710fe11b42e7802f065a275234ec0a703e511c60898a0a82f705341868001020e1a743e4851f10fe17940ee85c708e205ea34ec7c90a3e04442f285eb0b8e304c0bd81510d3911be21384c0820f053432f889b097a041c2088387158e11ba44dc14d0cbe0c34000889b020f053425e81070619226e20988770caa28ac04a888d9236173a43fc27f0bd521de14085ea90d700ac0048333012a1062430c1990152009232fc14d0cbe113c25e485f8662104232fc85f14da0c344238b0486970d2c32f485f80020c3458288470bd61eac5be4175855605d2423c7c9105b171c0b548298426019a408c9a70671201e01580290ac51e4e62484188d470e2c58c430d8f261a8c0a68001061a2b1c50447e98072227420c835508250c363c986a3061a164c360876910360e1c0158bd508e2106420882cf083627642df47d98b261b04363881b0d3620423c9c44f06191a8e0a6862900011a7623881ec82f7113c0bd819e861b0c343b4448783822dea186c30d000217a42f281c10b261b0435184778aae2dea237cb670ac50c360a685fa845f17bc43b414d8ece0534117830d00021114227846f0d3a0002237c001090e11dc2f0846e890f144c243430d861a08ba2cdc27d18f20032243c5ef0c2508be0a684a9000208bc2218445090e144c2f7889911361f242158197073e317c2c24487800208bc0a684a9087e11142218435095611dc24385930d7e19e4363869b0e5a1d3c43580531746166a243c43f088a110c21a8793005e09fc2434793889e2f5421f85930d82206c63a8793083616fc3e8c45108a6091c3d6c8c30019166e3a7872d040e04644238760890f1dfc38887390eb60b64106859b0d8e1afc34d86790843) (q (ReplayFast.packedGroup 6 0x262c02e843d15060fa200fc74f003e164433d805f078617c44708963005d017e00f88ef00be0b043b082150ebe1dac3b187690037231c00d84350dc20f6200fc2c100be164433d801f022e2f0426185db0e861d043a387450e961c0429688af0d5e09e41b945db8b2219ec00f8215157a03ec2c8867b003e09e44138053042a2af408c84c300be04c40df87b3086a1d943b083a707ae19fc58787628987007c2c8867b043e176c261827903a1176e10f805f0582164433d801f022e1d0c3a087470e8a1d2c296801b0d2e2202261c05f0582130c00f45cb8472224420b44c38b2219ec13c8b670b9605dc0c784c28b97164433d821f157a046413c8827022e2f041228b9717c2288422187b30a560ffc3af85cb15ba1d822e5c7310e661ce42d7892a822f096c2f685cb0b9a246c3e488d1032629e462a401f85820ef400f85910cf6096c10a86c4803f0b0400f83bc810307ac121401f8582017c04085910cf6195412d801f011631541ea8a5904ce19bc08b819b0fd6106c07f8c5d007a176a337c7410e8e1d343a286dd0e01176e3b288a30cde19d43e985db0eee234c3c445db900a0b4e60e88ed0ec5020602f82c108be164433d825b043e1cd40f780ff021e1f244e187eb18fa029c27184350fce02044a6876b14b2307413385db173e1b8c346867d08ca1c2211acc1d0bb5007e4e182430046007c1ea8c0c80bf117416088c905a60b0422d85910cf6003402f8275120d017e02f8b3b043e116c017895d066a240c39a81f1058e1adc2708235104d240e02f802f01260cd420c837f167612d410f845b120629e40f784d70d6e160c09e87fa9207017c0178093066a10641bf895d167612d41638c150b0608d409e834480bf09dc02f882680af010402b803a85a70b042c8867b1206257c169894a897312e4017494b9216252c017495f8bda2c12481c2c10b2219ec22d845d09b20ef231bc3d5022e066453c44d984b6136431b800c89b31f243f5850f09b1166e222859a8583164433d82c1089e085413c8abd104e11442298b2f0d6e024c0a189f304890b0622782c1132923fe52780250116270a160c4a70b2219ec10a84530b56114448184010582044c08a8475002629545108b2f1386315c527895f073a0c7a160ca510a2a0b0447f4903842a114c228890308a61a9c44749958b2219ec19e85f70f8622da4c3ca4f14a207bc08a804b00490cf6227825b042a114c0f6833d1042022c49c4977939a05da4b8c219129d25a616d8482910308644408abc92c7111413e85e892a317b42a3c9950a8e2d0a31ac6350b91252e13e88bc92171efc04989fc917b024409084b98052111444c859a87ff0ffc25c8ab491330cdc61142d38886285419a85570f52106424582d30476138228dc5f30a3628ea42ec3ff135d19ee33d876690071f24209478d88121f242e18c4a8ebb116c52d8ac48eb72d9c10089a108b6238a39dc45d02f51a762f78b930f921a7444c467b8ec21c6c00784350e7e19ec39d87e7121e1d6c3ae8757068a25ac298811916211d6e39d800f0fce243c21a882700a61dac54e896a8e7719ec0078443088a1d6c2f6802f0e7609fc5b3473b8e762c1410a885d1576234462e85cd0caa242a3adc00f088a110c33d843510061d6c017878d074e09fc5b38345104e046402983d70cfe1a6c3e084770f0d200e33d800f088a110c017876504fe0d1408c88030dae22ec5b384770625200e1268a8d100613d4227875e8cf7003c4a588ef0fce243c21a882701b200bc1bf838d0ed2209c1a282150e9e0e9c33d872d05b222f233dc3a700a612cc2d583ff07ae2a1433d80f3103604c4546813d14c1252e00784450886251e4a3802e920f2d9c46441b98372288a2c3c089017116062c389070b01251e13f87198be21c62040c3ff002212e44b4844b01b2033c04049358be624122c2c1970b090c462f984a7062216921aec35d07412436159890c924b01945b546dd89ca1b7242fc00710bd0a6e2b5829a87a716b41e9492397620f1a486c5b11495136626c802486b7024c1ad46dd8b661b72408c96318a11fe64b18ba48287008c0a147cb878a3162381c43f162d189609789868903084c31240e7803e039a14dc48105351a4e5398a8a8b13036c3e543a987122f1a19fc33f13dd0b1e0ce8a3e806f17bc1d48a16801f003c2278037001e2c142c488c9108e10441a8887909aa0b52007c0bf001e1fe400782c7006e162434980bf043616ac1ff88110e061d82408c4531022240e0898a5500b22cba381c7030ec920462088bef08fe1474526400f858e204400784130822239c01c8b2e91cf0f9c57283ea801f204416380370b1202fc10a85ab08261044053835103e207bc089847513aa003c52348c18b8a250c4ea4891854a117a408c2c7042a104c20880a7054a117c07b81f0858f00dc08380bf058e08842e387c9108e16ac0f681ef021601dc52a42c7820e00dc2e185c70f9210ac2c480bf1022045423f84510e6a07b40f982c700261684053841906a223e41c183229023041c01b85c7085a08540f7865500a116264778036862317cc4ca85130b9211443e48199032e23fc18885888d2700dc05f85ed116d15f62f285e911c2154c2be43af82262ae2134c3af112100de134821508a2114c349800d006e00e40f88113102122962fb88b6905f) (ReplayFast.packedGroup 6 0xe2600781350712111413e8091124e0e4c1fb82448727024413e8564871304d400784670712110c017838d842a2d7a1c4c00f026a0dfc00380930faa00bc20c855b066a0cb43dc84ea86ff09ec57d4135801e0e4c22c8455026a024406d8564826b04d428d800f0936115422c845707260dfc21e89cb005e09d45c2437f88961f9c006838906fe0e34049895d092e157c245812903b227ec1f1c2c70b050f760978496826b003c09a848f0946113458989ca826b003c22c8457072604d41c4800d005e112c04983e307ba069401d81e90b5504d6007844d08aa116422b8393026a00b41c6800d092e024c4ae855f025207dc31b85a70bee171c2614135826a20fc2408496826b04d40178497001a06dc42a41358fba06ec09a45658052157e4bb8244881b02440fd431581260c543ea4393801e0e4c016845708b2115400680930faa10641aa840d09d7122c2198177016e29e2206c393001e116422b800d012610641c18387089a1f541aa840d0f922d0c53c818f0986128c26fc48f1625130e24b81f703d90e4e007845508ce0e4c0498315862a235a240c1c10ac906ce2d984cb036623b2172c2e51635119e4e5800e881b003c22b8459001a024c63c87d5139a1f221fbc0f906890f0e016802b18ce10421c9c00f0faa272a1b9c98f0ed50d7610c891e86b31134007433d870e2b5420c42c183b600ba0f2c89d0e61076e10c87d282e30e0c18d406380c61be209ac8550019045e2d685d910b224ba082c7d502de059408240818e3a1c7c3948723026a1c9a031c6f10dea04d4377405f81760a2200fc01f012231e4090800c803f00a40158898801f007c031843f001e017c1f98bfd07ce0b8c17087ef0bda17c45688081005e09ec4908c79153600342298acf07e6045c4198abd0026167c4be405f803e018c21f805f0be205c42be85a4810300ac3e3827d117a201a02fc01f00c610fc0078081003e018c21f800f00be00543d9852b06b209e463c85e9067a08640f282c103a21f4c032802f17821d844988ba9091616740ed815b01fe1d7c232862d11010d6621f85ed04f217a219ec01f00c610fc007845312a210fc13c8c7918e50c8e3c784f50eed075636f8742822f017410d811712e503f60ea812502b1018e07e88ef003e018c0078441087a10d410a8323067a2f641ac835d157603fc18e83df0b5612cc1b984bb0ed50dce37186e10d22206c32e83930e590d761fb848086b3085425384530b560f7c52a433d803e03f4031800f087a110423b8323896a0cf440641a5834a090a031c063003e02061e1821510be2aec07b800d08a231741ea80a70101018e00f835d00c61daa188c92f04bb1d8c275875e83cb0c4410c88a907d6239c1008123083209dc41f80931711018e03180fd126a007c0f2801504321f4c25a8905058216ac32a897f04ba0c441f58065005e2a1407f810f021223fc0068021065a0e6463e8051071e106c0f7852b0af2091c0ac811906461d0c3b687310efe1de415784eb11ee1e74234432386461d043a288c70e950c8e19185bf0d321b5a191c7750e721e1c3fa862d11250c4610c87d30ff9079610c837280c703f400f831104321f4c2288453001a024c03186b9007609dc5d3895d087a0792190c32306420d641d043e988ca119c27182a705a90a6e3af87650e5a20d43b140fd87d20a6c07e800f003e10341fb83df077a085426f440d85362f4a1f4c29b0bee007c07e800f088210f410c802f024a080c1ef85a88537007c14d840d07e6130c10a8abb07d2217c62e80f716c1130e1f98480881b007c07e800f088210f420683df063b0c743fd440d853608541f484bf0b550fa610a87c30b550d761f988328537007c07e800f088210f414d833d87be19dc18ec83f104d0a6e10c80fd05362f6400f800f088210d43fe894f0b5204943b58c1d0ec20b3437188bb09060b441f4806300ba211c5f6810908be21c415284168537113c464801f01fa003c3fe812508ba19dc22d8be281fb03f41de801f01fa17dc2288453001a018c14d821514a90a6e10c88cc83f7106456c841281fb176c19e801f0caa07ec1f9876b07ee157c07e831d05361d7a18ec66f04ce096c62e80a7047d0a6e3b287050e5a1d8c157868e81fb08643e9825d0ffa03f212ec3e1054622a4091800c81fb08643e983f707e600541f58065005e097419682a51686003409180fd16d2090c2ce840d122d0976208838f08560e920fdc67f067a176c2af801f0bfa130c3fe8275104a0f8c0fd87810eee1e3c389829b121203fc46e41fb803e1ff421e801303f609742e5859f0c6a0d7418e836114d520964b3867581f6081a2e5c321053e2b1212ec27503fe06dc52c41fb983a007c3fe8275087a10d425f8a830b4a16ac1f4867503f61d8c2d985d50dc21a7c41285cf04ba077c0e180fd0b95209627185c515cd130e1f282a3001a03ec07e84c305c62e9c2b6823d032e077a261c3e7097e130c2d285ab0b8e07e411e45fd803e19fc19e85db04321f4c3fe85fc8fa709d4566470997ea225a33fc3c3003d19d63e4840b0b8e05941214661885a1f244398821022211fa2edc01f08ba116c26c800d0cc2024c4128ba689870f94532841086e70dcc4c543c39316086c1b9c973087a2e9a160c21908b6117400686b90126018c13b8825022f20fc101405f87ee))))) (q (q (q (ReplayFast.packedGroup 6 0x106c0df822f020e01d421f8445029a059401787370eb21e143c8877d0aa6074c04282d90b5e16042c18725049a178427181930b82070c47986d682cb06fc03a8107029a110c03c8425073e2ccc214841b045e1f342a981d3010a160c28b8928810b110c2a9827b02c901e603c81bf045e1114221843f00ea041c0a68085005e1e44392824d02e6077c5c882bd058a0e7c118851701122cb20b9cc75054e05ca042c1bf00ea041c0a68079087e021463a87cb17220b142228443005e110c1cf82310a2e11f405481f28463154c2c181d3004a0224597408580f206fc1178107087e10d403a8bd518ea0a9c3e58b91010a0f2420284ad090e1db43a8872f0ede1c7416c824d0b261b0435f881b0c5619e43d78a8d10fa13242c68230895b1dd4243ca7d063b03fc44741df83be0f3203cc07912f629a418e82bd16590c7603a843f088a110c3e6829f08be03ec13d8c2f040e084c36a429183ae056c0cd858282df00bc0b78bbf047906fe083843f00ea06fc20d842705221f643b34291888606fc22283e3005d06fe0df831d020e0a4415e8b91165a111422185fb00722e0a18ec107087e06fc63a8b91058a0af42298179001a02244104291837e0f3421f810703bf0f1c2028043165d06fe08381df0cde077c222843f00ea041c14882a7172206fc18ac655145622344ac4291887e19da0efc10703be106c21382910ccd077e08380750b121f3403c82a7053e117c0b7823d048e077c5e0876902e6164c36088371036118c35e85af0edd077e03a85890f9a01e414f845f02de08f407d8a5f00462e4421f84450886274c2ee856d17c2077a03cc1070b1210fc1e683c7080a2de403c8200837f2f043b385930d821b1c41b869b173a118c3b687710e5e254c3b7407588aa113403a83150a9624841408075037e0c542a58921174604c621f802d05da29d40984315837e0c542138bd5020e2f0420d8658862b06fc03a843f082226e42608a43139506fe03a843f037d01d622a807485e315542f2810705e101d6226831d062a01d216fc5e90a9617ea03ac699084e01d420d82df0a96041c24342df8d32109c083831d00ea17ac25682df04fe04c2256c02b09591b7e2f5827f025200bc1c1849685bf2c8c02482de8d7715743144699863a10444dc8677820e31d21eec7950bd50c76226831d088a110c2a58677005e115c17783dc8cef0c74117810700ea19dc20d87a70cff1b0440d87f90ed119de22b8677145e01f233bc45908ae0034083807514e2248a337c41b084e121e5ea8666824f15740938487092d0c7618e844308ae0bbc3e6855d07b90c760838075063a106c2138bd5089a199e5e086598ece164c360881b0c6f16ec3b4407588aa01d40df4567809212e203ac07509871f341f1c27b11d501d603a831d820e15f463a42f1884e17ea03ac075089a0bc418ac45718510bc603a897b08b2115c226856714d2003203ac075037f0dfc3d982790ab6199c0174075820e110c22281bf0a96130c01785e102ca0f341e38405025e01d2120c39f0b0505965998425081605940e9839f07c609020dfc4450886041c017855d063a04bc2fd849705e226d2083c1bf020e0fe4175c4a110ad06fe08381bf087e1fcc17c82ed05d60c5422a802188da0ce40fd802115a50c56083843f05f20bac17684590c6e0c54006463788aa041a2b3c42514bd152609384968987240401744b988d6095c0c78242895b17ac069848f88ae07ea243c45705dd0c862f8896e85e3115c1d441bf820e115410a81be838309fc42741bf820e11340838567037e07044dc87cb05e20efc5c8841114420c842d385e104010bc64de85ab1362130a0e0c1070ace06fc00a81c105e2110c22283210b4e1784632802e86431114221859d005e0c7613f8b4485e3041c22c8b4b0642169c2f8848700e21ad446c800c8383041c2d583cb05e2070422184450daa0c72098c13115ad121e0948b688643041c2ce851b0bd2121c2f242f1820e16ac35d83cb038223644e441c1806a123c10141bf84f211641008b5f1442157a098cc671391041e083843f0fe604c45788b7d124a0d12098c107087e0be41f788a704f20a8c1784107820e17c40df8b530382232409842ad939e0c820e0c3f90cb212b41618a49064a07020dfc2ad089e08541568107097206fc46444b9855a232408385f10bda0c1425c85ab0a92117443180188a9330a41df8a8a897312fc0df80be860b09e4485845d142a12e2156c1070bda04c41568453042a1144006804903e207bc08a847500e20992156c1070bda09e4597809318f223ac18241318ace04c20dfc443088a1784566802e8263085432a82ad01f600341528131024a0a7c03887cd11b215242084131826206fc5078a550daa17aa156c2150ff60ab40ff462d883623da2fec443066a106422d8c028bb7195456b456787fa297402682210ace0ff4110879700fa16aa0e0c3f9132e0b0c2128a5b07420c6a083c1070382176c56482190b4e1f3405f45db820e242c4b185cb84f2285401745a594de00320e0c477020f070422185e904f2041a0c8c21f0321041e0e08443020d07060e085a50ac62ca42f245a58b4a17a422289468b4b0a044a3457d88e601f20e0c9e70052070454d83448a37110c42144eb895a1ffa261c52100f90fde5b186aa8157106420880ab10d5) (q (ReplayFast.packedGroup 6 0x674294417b800e109c0bd81de82e701d408282bf00f2041c221844502d600bc2ac81df02e506760ce819b1185077e0248075084e05e44ea8ab101ca161c288419f8ab221fa0b2cb9b1265041603c8075020e04140b28b33084a109c17882a902d6002402483cb07da067c22781bf03ba077c2ab80aa83bf0e8417a823883bb012462141bf858e2caa0cfc90b063a0d6a0b5c7bf00f105a6015833515ad059e08385590c5105960828079151629bc3de410588861114082802f00f210245998c4b058e066c22d88c302c90416082807914de0f34622833702cb1ef403c414f84fe2dfa08dc45500f10416222844303be01e603a810700f204140b487850f161c942db814f054e0b0c15f81670ee605943be84e50f2214b443d895508361a3408d841082d301d40a782c300f204140b382bf02ca2f54153816908362dba0b4cbc108220c9c2c986c1106e1a7c231876f0ee2256c3b6416780ea0b0c15f816902cb1f2c213822c829f041403c8107029e059c314816902ca1954403842515ae0a9423c4169820e18a435d855b08ae12440fd8021040e034c0174167889a02fc22981bf1666045423f8451058e1eb20b2c10500f206fa0a7c10500f2109c209846f029e109c53789ca822304440aa415187060a840fd414f900e0bca082c07900ea04141618071062a109c41087ea820b01e403a810505720afc0b2814f16660f14608414f80ea0afc15c810707d21042082c07505520594290810516661094184814f02d6024c2b3414f84ae059c0b4810b005e067c528846b03ba053c1e08151064905ae0828b3304ae059c184810702ca01e41bf8075055200bc00682a30c520e040b5823882cf09ec0b3410582ca041c03c8411082602441cf802304ae041463383e988f218a2082c10514050e7e2098411079a041c2b0832d177e28220b2c07902c90dfe083837f08b2115c1cf86290b360e962ad802e873f109c2d2431584f23202184c27d01222732149cc070f6501e6083876700f2106c21384c30b261b0440d88110ed101e603c8075058629bc597422d82f20c542924079820e1d9c222844300f200ba0b7c2930fe20cfa03cc07500f2177433885e3088a110c2ae822d054e0ae415f897b02de105c20d88eb17aa2dba0b7c655001a03dc2b48a4f02dd08b603c85dd0ce22f042f185930d82206c116841b11d62f5431b422d887e041c03a80790bba19c422282a90bc6110c53786d5045901e62228443005e01e4213810702e501e62228443005e11142218075020e01e45378049057e2e440448039004a0c2418ac17913aa2caa03cc07505ee1114221843f020e1b5403c830984fe08b203cc079088a01d418482b91722003422c8314861301d433885e105ee01e421f86d5079a3114103812b04830a94006417384fe05ca11cc4bd148901e6222844300f200ba116c5fb164d01e6083807904f605ce2fd85e680f31fac13d843f00ea148417b8a59105628845c0407582e601e403a8107045a15140a68241089e08e2120c02b0e7610a45998425127e11741cf8583032e065422d87ac847308b411c80790a8a05cc1848429166624fc12080ab88ba00b419a80ab001a13840248a2917b90906116823900ea041c0a6802f00f215140b982410bd50c265458c290981090634981b518521e542148425127e0902179c0d30bd508e603c8173096d08b60b9807904720c24179845d045a0fa403c817308ba08b4083802f0bf62b2a116c42702f608b2179c10700f205cc18483a504720bcc01783e982e601e4083862908ba116c00684db011e10621d2c427089e2a2c6148c74861308e403c81730142095c011830904fa172a18ec45d0bf90bfe305874e85e705cc03c80750f560cd4055842505e60e944a24239820e05cc03c890b0ab200a4314822d884e11bc545844f1851075e2c6822c82e705cc03a8079020e10fc2218545029a08e4222802f05fe117400680490792101413f805903ad0bfe22d8078847310a45998425081224fc1cf818d89c206342c14173820e05cc3b342318bf62b220b9c1730886111408385fb005e2b2403c41df921600ba0b9c079084e05cc5c785c90b9a144405480b3082e26e44f64173884e2584083843f00ea10d403c85e102e631d422789b90ec2311463484050b261b0441b81df0e5e0c741f441df8e9e245402981d7842608020b9c5dd0bc2109c12f835f0a1e1384531841680f301e4083876682cb109c20884130116059413c8a58810b09e40ef407980f202140b9860d0461056e0eb810f02b508c62138bd51666106c3fc85bf022a1f420b9c085084e1da203cc085166605cc13c807903bf1ecc4e685530aa20da20b9c107010a109c2fd827900f217a2042c07900ea10442098a65010a05cc0ef83eb0072034401782ff12621ecc26084531371077e0ef810700f2104433b87cb13720f242028475111d077e03c84110cee26e42298bf082e7021403a807908222994209810702e60fac01c80d1005e24c41c386290f66114c4dc846e837f130440383dc82e701e4208810702e619dc603862882e7041c03c841118ea0d4c239817882cb08e43d885ce810b021403c8411005a23e4014885b0981021608380850bf601e4208802d11f200a4260827b0bd102160168079082223e401484c104f6041452c4079888601e4212839f1666) (ReplayFast.packedGroup 6 0x14c2c986c7024e1a6c5978779029f21fc295827f008e120c168880107ca01742038b670471049e01680290032046c03c827f10fe2a6c5808ad711f20d44193852b00a602fc02386c10d8e1a6c093848305a2053640083e500ba101c18f8b670025049e34f871f0b6e295c597876c80f30214014802d00321d543ab8b4b0ea6164c363869b00f21f0208dc0190156039400c827b141101e608c827f00f103de0ff8829040d039613d80e503762962072c01910fd02e62a987de810b00640cf827f00320f44014802d10fe2a6c03cc20703fe084c3f4806680eb0d445c3405380322d2a018c2490c0500662228443005e01d400c804708aa003a00cc43f0e9e011c21f80f700ea242c33d8593008e10d421f8075121603dc33d80310462041c3b0871b0ad61b1c35f81730d3619e416e82db1232014c030801904fe13140d085d10ed219ac100820704120464242879b0a86078430286a8806301d4042843f0e9e01d4023843f01ee046c227845d08b60034485867b0b261afc33c827f15921e3421a8443088a24640298201029e12f4109840301ca004c3ae896100f20b5428885c50112011405c40198062006208dc075121610fc02380f70cf6110c21a873d0e8609fc227845b14b6164c36386bf0d3619e421082d90e562d9c3ad84bd0426100c0098ac481ef115403a40858ab217bc0dc40758886011c0b1855300ea003c38c85f1093606f40da883d092e1604183886e80eb10fc3a780f7087e011c03a867b086a021439f859317aa1b0435f81730cf21d8448c876305b6206c1d386490066041638d876906322a340f08a93083a1eea042c70f02c501d63b38163010a01d407b814d020a164c13d8714820b049c59740758ece011c21f80f7086a164c35f867900e9021613d8085167d03de2268047087e058c21a869d01ee041422c8b31024e05c43b3812f16be046c10482d10b2e05ce35f8679135a1d3a0b8c7170e9609340b9820916bd049e2a9827b0126215411f81b1149e0e742c182c706ae29a207bc1630d3a011c221843f086a049c0b880f682f71ac42c940f782f61d9c2c986bf0cf203dc3a7417b97aa1d243a287170e821c043a5820d049a2f920b8c75f008e10fc0b1827b144604bc55e82090382084c510823f048e05cc3b381710e9d05ce3a487450e821d2c2d78be482e30e9c21a85930d821afc40d86791232014c4e58093007608fc01e824707760abc5b24127893e049a0b1c04702c605ae1c6800e82c71d9c21f874f0eca058c21a8107074e164c35f867907ae014c363869b04fe081c08c831282c71d9c21f874f020e10d42c986bf0cf203de07b8918820f011c39f40f784fe014c42740e7894a1522042c7c90816133a03cc29f059501d63b0873f0e5a103c3a7405785361cfa024c73f11461d3a023c05700f2151422e845b008e01d40068c49009200ec06b85ea80eb01d402b80790a8a041c08280e7166610a449f80f7010a00ba07bc39b066a0632073c079008e1cec5fc8085808e015c26e8078808f1f3403c8057010a01e4564844500ea0bdc072810700f2242c02b85090a8a08bc1d885e108ba0dd415382c30572003402483c901ce025c02382470eb608243b385970d8220dc40d871b01ee1da42d885bf0ebe29f40c4815189fe182207bc463151a1dd2073c93f004a074c4b240859666102407340478112011a03cc079020e01d402b810501ee2ccc0a882c305720f1404281bf176e058c2a58c070aa2117c2368b7d0ce9058e02b807510fe17ac2c18bdb073600ba0a8c0f7166610a4083807500ae04140a88517025505460b88075055203dc5998079020e015c08281510a96154c2a8802f050217a42bb816302d6296a0b1c31b063e0f04621801282a3015c03a887f0bd60a0401781510caa012459b816703ee1a120a8c42910d60e6c1548b3315ae0254006815102c6042c18f83c11416004a0b8c0f7166601e4042c08500ad03de03c810700ea015c0828411082605c416188f9005605cc3e5817b0caa2b0451580f703e505ee3e5841300ea0bdc20888f915e22884161845910822cdc5d581f70d5505ce03c8411052605c603a82f700f2104c208805714de26cc51081710a96154c2a883690f2a2cbc10382a501f6117a0b8c07907ba01e43d9416b87da26ea0b3c129166d05960a8841882c70e6c0b840ab8aa621fa03cc10700ea015c08280790886111401780ab0aa625ec0b182bf172229a46348089004a074c0ce896482c7015c59981d300ea0b0c2a9827f0caa04bc24b81c30602064c2c14105893a0532055c07900ae01d405584a914de012459981bf025502ae02b8443088a01e4017855300ea29bc0248b33079606fc0e98655093a04bc08d83070b0501e62228443005e01d408282b900ae154c00680ab00ea0ae4006843f05ee01e2082c1050f9904ae08a847e8237152c24e8496820b2cbc03a82a9087e1b540838057045e041420d83e304fe0804104867f0fb504161e68075055210fc36a8105188a0184120410584f6080410381e9036e08f2055cb3303a6058c13f857e80f31b54030c27f0256081a02bc07900ea041416182bf02e6046c0b5804902f60c1405f81df02ce02ac015808f02ca104c02b803b077e018415681dd002502ae01789490aae02ac599416780ea041415f816b00f205cc0bd816683bf))) (q (ReplayFast.packedGroup 6 0x275415f83ce80c30364023c0050895000600280008077013c11083fd0162020a010c1ef14a2013c0cd8024803f13ec4f8401984fe17a2002c005008e003c22a8005008e003c226801f003223ec01085df008e0064002801f0056003c24780d1104d008600f801910ed007e02380050712003c010803b003e023c017403b800a011c00780210032210c017401f803e0014023800f004200642f8803b094200bc0b38acf15a20b9201dc047000a003c010801f003217c456883890076177c030845900f2122c58f802f071e0cb421980b5144d01e6023838908260b3c0178c5d008e003c251809280c3011c0028389003e003c00c845705de05941c182cf15ae1044003848b163e289a01dc005008e003c0108019074a17aa00fc019000a17b42f48281008e001400780190bda210c07240058ece001400c801f00c201e435186290076311c00c86a3011e02fc0158021008e0b8c1c182e906fa2b5c208841908da122c43980890a2e160c23f81d9028e04f4101403b80f20064002801f0d46248403086290236023c05f80470056008456780b910021c0c223805d03f20cb41bd803b063e004c04a841309162c7c2198527016a03da04ac013059e28ac04a89db01ef160c0a481f481731a8c49086290236023c01583830bb501e6030801f003209e43d985e90aa217ea030c019000a007c030807908a600ac01080b910da111c63640b98032001400f806100f2023c05f84531752011c171838305d20f8401d84110cc20c32047c02b026101e619e87b280c3007c00c8021011e018403c408f808e007c00280190fc200ac010808f017202fc32f85db07060dec43c880107ca111c02e840701ee08e205cc019003e0014023802104f21ecc1c3838b0822200422387c9085a01740288142811f007c002802105da111c4e5403b808e101c45a401f804200bc14080051242006400f8021005e0194400803b05c202e201dc021000a00ec01780651506200201dc455003f001400c8021005e019440082d1011e248400f852b11b61d8200fc019000a0084017808f003e00ea047c0d701a60594400401f80320084002802f1242285c2b18b5d092a200448e8b011349001600f8005003204140478557142a17942fd811b866a155c02381690f5610642458089127e2c22083c2b305ae2432082c0190042001400f808f00f3155c19a85e5005601e43d5841909c2171c1678a2903e5023e0028019011e116c05c80e5804200ba05cc4db0f25023e00c802101c9007e00280210032023c13c8a15003e00ba047c0050042006404740618aae01842f2408f84f2285449d825f005e1f2419880910829018619a87a90a06170c0b684e0800b00143b3403b85be17aa002c74f0b26041c1d380b900c2006408d80bf000a2f5436086c710361a6c3b0865d011e00ec20d87630e361f945028a8d03c618a4082812705b60a9c4b484c70c3900ee023881b0cba203c5ea80210032204445188ad0b7e16ec2a8803d054e091c27185eb08e2049c0f78b2f03f2122c01d81d90112160c1cc8432811f206c32e80210032114422981fb001a023c0174127965e104c2088089065a145c09580248237018405c844d02f5040e22c86aa817300143b440938bd60a0436f87a880c3001401080190f6609e42f485fb0aa200bc1c98091001607ea01bc11308fd001600280470042018433d80190f6600dc049400580c2001400c80b90fc21d9207bc211108e24c40848123157228b40aa40b98032008434e80f6800b1d3c023806101721d8400c802102060d9c39f871b0ec61b3c1d385930b6e1b0436386cb0c921a7c34d861503c607843e089690c02001431c86690686057c113822912ea047a081c56b01ef158c072cb7b0bd502e62b580610042006402387b3012709e4403825b14b220ac045809301ee18bc07c80ab831e05da039c1cd09d215ba030c01911ca1d943b3844d00420064030820f041a02ac140807301721c2a039c209008e239403980b9005e1c1c2c9851b150e1b0407f883703da221441a89d50b8e171415386ff065a0e5c1b240b9817200ba055c2090bd6156c0178b6d0402016c37440738e821c0454380ff00e5018602380610032239401085970d8e1acc055802f050217ac29581030e7e046c3b1874f01ca1d7a08dc2810ec6165c35f85eb0a561b0434f85b70e9e1d7c1d387ed04521882081c7210e3a13945b6889a8157011c030801911ca156c2f582670e3602ac39f40e58b2e1b0440786cb0c2a026c2db88370d7e2a1c519888b0f3606040ba40b98a3623940238841108e01cc1e1810915020032055c5970d961854360880f106e1d3c3b180570ebe026c2db80ab150e28cc44587050f360aac0f18102815704a42244073908204a45058ab904222a140398a2d02a5021627481cb0add018600c80210f66156c01780910612200a029c73f0f4a1d7a010c04702d6008400c827f0bd217ac2a985fa8043014c0728019017202143ac8047005200b443f827f0ab2157454d80bf16022b5c010835111f20a840a640538032067c00c80ab00a50086016802100c2003203cc4d51351014e08d8029005a006403c805310fe09fc54d8b0115ae0d4447c81270b2609fc016802910fe2a6c5808b2f0d8e1a6c0a7877a824f00b40148019023601e413f887f15362c0456b88f906a2) (q (ReplayFast.packedGroup 6 0x9b453340858dc61b9445d86b30a72021430d4221802e00ea10dc5f709d5066e10d819a843f07dc25f41f9800a0dca01dc221007507de0d08c5c8037085400d41f19666300c0b682570485077e22d845d0fae300c0aa841713c200bc57b835e83bb113c3b141d98b6614bc52b41d3894a21d20e6c91104c207320b1c163039b244408a813103e5058e3f588210a3a013c0b1846a83971a544a941c789ea2a32058c8371036118c2dd82a70161016e1fe821b0b56217425a805a81970874065405f84de017a0e1c21313b907061f78856837706ec017406580ca204a0ddc277001906e6067883f092d039e0948b39093a247c40a80d7005e033c0da80fd01ce0c2c2c141b7842e017440a41b188722a5201dc04d07fa00ea071c3b1001d01fe428853f13fd016e1fe804d002e00ee03f803b1196016c07141ad842a07fc3fd80d715f9068622c84571879001e06b8006833f0f64371867d11760f6c1ca8488833b11c4098c45308a230f2047c131011e28e20cdc3fd0b55064e1a58aa6831f0de40d38622831b0fcc175417b8b2e1b0440d841d053a0d3447a41439526050c30c83d313ea175a0bbc53718590536137891281ef00145ec4051842e0fd4028408d88ae116435b400181ee0002033c5b5029900362b2808d0019010e021800c800f001c03341759382071c4964089811200320b9c155005d05c61d3837682cf162c2dd83b308c5057e10180fb14a904d6026888e82631734218893c825f113c004410b8b56002400289b70b5103de03084be8197013406540e587f2057a03ac76113221daa030c039000a00241de405987b2225c21a82d105f101061f7810480730024002801280430ff411189f6802704c4251882e801300e43e482610012043c39a4009804205c4020800f0012085422c84df07ed00260208013004205c4477800f000a04d400489cb18ba215c0728b13014e100424980750831002602c802102e201040078005026a085462e845907ee1ae40538009029e07ea02cc02102e201040078441087a00bc10a812f162611641fb40418042003c01c87c904c22254020810b166100e601c8021001e001409a821b000a272c02c820102e6080a01cc021001e059c0b88007000a04d410a817501ee00e42518061101905d600288270ff605ce57b884c82e300841ac416788ce0086213817113da059c2e78021009e2082010c8ef02e2008421381670b9e27b462283570a4a066c44a416782e226d41fe8427004227b462286cd148217145378179065e003407d816682e300843e589b107f205c416289d5084e11cc2e74171884e00843e589b107f226e420886cd11fa268c0238005029e2e441fe8a210b4208020b5c00512fe00845ec40838446020a031c0630df505a63af876309ca1d920b3c34514621fea025c04b1331010602086f6808b0114006416589461f3a0b1c4750799057e2d585a9096617da0aac2751401053e0158bfe806b114c0f8844d14aa00d4597414d8a8209c42eb414987d60f9c1738406828f0c3c24b4087810e105a067c54f0a9a00ba056c21312e50146008897900ba22e406780ac80430084004800702aa17b409a814d0faa29a453784d912f500860aa85f30292096c0a787eb0042051c10a81ef00a2029c48d84d70485051e478814f0fd6147c286825b0042052405389c3042a2b0a011c21503dd00860a787eb02aa096c01188210a3a013c0108a070b4211f41e740238046053c3f5814702be05543f585f302c614941b089b482c730dc288415f82aa17cc327814904b616842ce83f903da008400a80f507aa143c0bb81b702b1051e0aa814f0fd617cc2f6814904b62964133821503de0084287835706c2104452084350d8a0034422845702321dac60e82350dc622ec24287608047053c3f5825b0046051a0aac25b0b9a053e002814d884e04d20a4c25b044227741c44147842a00820a1c41d09e223d209ec25b075d041608285a88263087c02441058b5612d42fb40d196e6210203bc2150093113403b89bd06422224082813d02620122018c24b006101263b587690cd61cfc18c871b0dae1b441268673100a185c068874f009222b401e8053135607c443081ef03322c7c030810281a319cc135873f07e603442c688df106208ac0d6858e827b222419080770ed21dac5e88131820a0e22095c4550ec5049e59c802e820b04145548689002a26f41f7849b0b4e04a440a845508ae05645108579092e0ea40b24105889a046a03bc215089a01dc082811b8d6a272a082c21500ee2aa4344801509360c8420d8b6d102a03f406b89cb12ba0a0a03bc2150642126c42b841b089a041403b881500c200e44e540778712085442b8c5d00ee080c413811b025e034c141411b8712085420d8203104e04bc4878412820b085444483890642126c42b841b089a2184030810501ca0f7c22086250405041620d821511120e24430841281ef1aac01a83f681cb08543f3890f068a209c09688e300121b52030c8150826105c1ef838500c1034639f8053076d03263a783a70e7d02e60028988816b02bc06480e2812b0fbc04a880c8163106c520409597ce0254520882d122102565f3859f012a24442e38c20812b2f9c2cf88fd009e02544ea8c21004902561b0807c812713dc27c408f858e2d32041c4a30b4d01e64ef804d0b8e) (ReplayFast.packedGroup 6 0x59404a800e8077000438d80050ed6006c477803b0e0a1d94097826b0ebe1b74095403b801e006c02386ec8037006c376876900261cfc1fe8223000a041200dc6ed0ed2004c39f819b07fa000401d804d026a005c0118b2100350166477876900c2016425381c080c3004c39f405991de1da4009873f11de085440b85f100b1016e23b876280b31dac3b4847700021c6c2d88058805b03d4055402b805a0582000c3890002116c0ef845d03e1000610a80090712001407280610712016c40c88170afa2904599807900560a8c24680f904a20002015c3890056261417c827511d5016e1c4806100b6114c226845102be042c35b80b1077e036a058c38908a6114460182570799016e0048769003205ac1c480050ed600ac02d845908ae300c058826704ea00bc4f0841b0d06021a058cc650abd016e03083890056057c058826703fe03ec22f8afd0336016c00040b180121da4002875f003209743b58b9f022e1a3412388ce80c30e24030819116650186030826707122d4c10c80b1103200143b5802b0582066c00a80e1102a2e7c34688a901f600243b4801906ce0ec44f08c03046e114412e8ab901fe05bc23287510eda067c3b7416f83ca1cbc39981b302de11a2070c1fd1442055c50640b1895e12d4251800080c3076c10c838900560d740e882010abe300c22882a300c226140708a2080b309743af87630ec202c402c413182620f3412082c508fa05e2006c45508b2115c0068be31302081a038c453089a08bc15b821300e105de3cc83ea82eb091c1244173842620ac0538a0682b707ac1e441079382188c083412180fe05da008c3fb00220bda08dc5970d7e16b41bb817b0c35010e1fd804282070b1411640e394fe060445040e180b6003a02cc6970dc20162065c45908ae1a9c0814013819616e400283b10452004a065c07701c5004e009844d01c5004e1d8800f000a0ec4029875f0b721dac03b80130eca1c1405fc68f0255028622a81f880fb0fe4429407983821264229812080e311c452a402d8c861e8200dc317079d006600280190b7217dc038801b0ec601dc23b401b800a1dac00d871b04d60934016800f0ec214d450d86e30dc222ec40d88870ebe085433282ff0e5900b600280190b7200b2038c071001e00e622a803880e3086400c85b9000a17dc25a876b00361c6c1358435156e2d4c00a807908ba113c22d8c2902b601c461e8265144d01e63b1807900721d8203cc0050ed610d429a8a1b0dc20dbc11e875e803700143b580190b7217dc21a83890056006c3b180790aea033c0cd807d014222a410c82c101f608041c38267083210445cf8c0308361b4422888f70ebd028621a80190b7200142fb8389003601e42ba819b00fa00ac067821502bd01f61c4802b14422bf420c838703f501e61c480190b7200142fb801b005601e4050859d0b3e15ec03e849b0796057c02d8640814308541c4819b003216e400285f7003601e42d580a101f6001a050c4350142104c20c893306aa0f0425c40a19442300c22b8a5480f30e243b1802b000a1dac21a84b504322adc5a982c1002a01e451088a9102a080407d8267046e08ec6018b9f04f20f0c368862d0ebd01e620c893306f60a4200dc02b086a028459d845d0a1605b422d84e118060cd40b94019916e10d403c80bf093612cc253801b0bd2179413e85510031006e3b0875f086a1dac1c480cb00361d8a065c02b0142117459d850b02da116c2708c0515d2161205fc74f0b721d9405f8761000a0ef41c4821b095e1cb438281cb03b902fe24c84a109460e242be81a10236168c1e540798cd61d3c21a871b049a00143b580bf04d610dc21c849b0946128424c87650e0a1cb43af81cf09ea071c03c81750db6082c31186150c660a2c0be873f01c2107c42540438586010a025c217056e080a008c011043a012c06541598c3e191a0abc157032a05620c7c253154a1b4a0bec83b116e0fe410f41758a6605d203cc4f5039e1942023c3fd12da01e4110402d80ee17da014c02d0052011a0a0c47b0c4d04de0c7861882430fbc10a8971023f114407ccbe314a903be30f86a50a0900660238019005d037e1fd83ce8187030c2d9853101be175437186e111761a7c241837112b5030e43388ab05f603e406180c70c4e18ec3d085b30a62256c26681210dae1b6445d860f0d66224c2ca856f01de04dc08f4121925e16ec052817d0682180a061c5b3018503e62d9853101f21b944fc89bf0356050461d40f98a621acc34d856f0346224a06dcc030461036606c802e8123044c108825f14a100ae048845b00550246015800b012200a406cc2770abd021e12e85ba80570244015893304ee2732015c02b01b603644758087134500ae015840d01b623ac0488245001a03e44a0809117220f3406c80db03d20812043c091047e27341988121010e009213cc45108a63012138c4f309e218620a0c1410d5d001e101800703fd097e28a894284af109425c8b328497044c3fb847e8087114c228804284930844420808d03dd09060e683cd058a27540f94035842a00d20cfc2d9033d08f6226819d001d08e608985f4846b083c37d423197e225ec20b422f88a61144353422d839a0a3a05bc1e10c41021e05b80b3010e0cdc600422b91be18f4343404380860f2a114c00f09422292113c66d0a82)))) (q (q (ReplayFast.packedGroup 6 0xe42a380d48057164c3b580890eca307435f880511be1b1c34d86b30d821a7c41b87630ebe0d1c0b4831300e603a401540898112037643380d581ea1daa044c0390112184c01c808913262d02044c0390c6a00a448d825b01aa0d8c01281bf08b2022422b86a681ab096c05840c780521cfa061ca1b0ea502fe258847102260ebc05988c11042092a05ac28d15460a22054c2ab0f45028e1048180811f02b4046402b915627e4297836d018e00aa044c0a3014e24e2041c2d1179500ee05980a9079a26e420b403186721042015c02b0fd900a6002808913aa10bc01883f104c2096c0478031042604d404489d5085e0fc406e804d04c6096c01d83cd0a32020c5c88411016a2b4c014890f00f6081409f8016811f023c01c850f085e0cc420884170052035459d88b080630014018404b81da1ab2018c08913aa00c415f842f04b6006c02583cd188a0cc41978c3d08b2165c06d86bf100a1d8c5cc876a8063022412d89d504c202fc01880c301ee012c00d859707a2091c04e80db8ed6032e135871a81871464217833108ba116c2088be308821ff406d8bf71319027635f86cb100a185414382890ed617642eb88310176069c21d40318112275412d8031085e027407383c8817f02244ea8039085e032c5928b4c813b03ec1e44089884e001407c8005084e02fc06180e50036012c2e685cf013a0f241e6803909c615ec2b982a705720c0c0f980ff1722022c04480f3092e165407788a10d7e1dbc6158bb30ed9030e21380c2813b027434585ce816302c43f540fb988a2f3c1e340bf884e02fa07cc5cf0a0e00e404740bf800a02fa07ac71b06e6237a05fc5cd0b9e11cc05f40ef8bfe1dda05fc0bf0799037602680dc81cf0cc462240e5839a04c2055c1090155036e59d8b34816302c42e6404b8036012c06cc20f0dd9012e06c842f041204d402681c301b604241e682bb056e300405a807b027e012a070c20d0e09037e106871281bb0afc06f40db81b2040c09a804d0412316a06cc01b041227540e181ef03da013c012810f02fd032e2e687e304b63112003c123000d030e2e685cf017f013c058c68b007102ae09181d10406054c06b81b5050500ee21382f7007200ec5a683610d4100de255803681431344266853b0651027601c85cc8133084c4c3402d8dae1b8c016409583d202462298091034a03643fe8c4708320b8c532402b835600aa016c3d314350026004825b03de07b4053802c8127113408f409188a2300a016c243034a00b2046c25b14b220ac05381ef03e608441ea40858f4219342d984d306860a5444b400188b2115c0388be30001020e1a98178801b003422c8b7508ae10f40dd407d8836171c1d1407188b2115c10982b7102a01c203cc4b108fd01de129860280e31134065406188b2080c0ff8b3901ae113422b808d005e238c0f7827501ce018428c89a680c3084422a844d01ce2c74012852704c6092202dc8e9037a02b202cc4e70185015e2288070809303dc25d40478952024201acb4f00690106252804101fa049a020c12903a6055c509891e807f16d42ec40018002052201dc00118e900e600085f8806b00043c2403180021012011c001080d008600087da803700043b34019879a0bdc1644013800a1da42d6876a801f0edc1dc803f13c5002612d816280030854000871b001200143b580210e9e003c3b288ef0ed2004c00c80770e7e00c43b0400f806a1d7c002876b00021c6c13585b5001e1c142b586dd0ec6006c22a8bb88037003c38280010e3600143b581cf004209ac00d820b00d21b8c373863f0c2a0a1c1238023112a03fc09c81190ff606b400386b6806b00143b580210e9e000438d826b0b6a006c0078705041611842268761006a1d941da8bb9039e1b8c37286e711761acc30a88af0ae20a1c146809d14fe0d2412680dd01de0ac40424035889a1d84002876b00421d3c00480010e3623bc3b4801300321cfc018c96b01ca1b8c396867d10f90086010844d001e1c1400d8021117e1cb4002876b00021c6c02c8765076a08ac07f80348043000438d80050ed609ac2da801b001e1c14105875f00421d8411380590eca0ed40e788df0dc61b9437388bb0d66185442488af0ae20a3404e809306d60374311402180921d940c6875f000a1dac00787050042014c05f4021801e07da004c0090ec2006c00787050416000438d80210eca073c002876b04d60ed446f86e30dca1b9c45d86b30c2a120c24288af0ae20a1c146811d06d60d2401880dd0f41008600288ef0ed2004c39f80090ec2003c000871b0ed60394135872d00b21d3c16c870900b50026024800f0e0a162c3b281cf00021c6c22a876303f200243b4824d0a45003e0108219000a00e4068800e807302540204021804223bc3b480130e7e08640ce875f004223bc3b480130e7e0064000871b049a16c425a874f00721d842d3807d0be21cb43b5826b022e25ac56f84ff0a021b8c37086090cfa18ac04c81d710f90086002803900021c6c3b585b504d62ee437188bb076a164433d8b530f6d006e000871b0dda006c477803b008e020c2f6876b00421b8c05088de8043006c376803b07fe011c010806111de1a4422a805680c304bc00d4047808e006c376803b07fe23bc000871b000a1dac2da826b076a2ee437188bb0f6d011e01d801b0dda) (q (ReplayFast.packedGroup 6 0xc40898471075e1134059803b00fa065c003801502a6164c22781190d8e31bc01a4007801e000401883af08e202cc03e8197000e029c1048113150a02ec2588029089e0804088814f024a23e448784188063003c000804900ba115406e4007833a003c0008209046a012402e8b6d10820104133814f01ae022c0038afd187a020450581ef08aa10d404d80e5006101761078062800301c402b804900021dac2c9826b0d7e2014051405b8b26207403440498022003c02d804900e205fa024c49f00922db4420814f01ae06e40388afe80b70044007820901a205fc028c97300b6053c487805d103e019a01ec20d0e0100ee10786f08043083402f4011802203840074019807a01ea005c17f038604d4072809b009a0824355800b00310046008803b0b261afc40287610ed6302c010853503ba1d7a010c5930d821afc33c88050d8e20dc38d874f0e7e032401080c28077003c06c805100b602b402e87fd05060fac0698a6508310046007819d01b200440e1813501360394087803b0049022e1088841036e115c00a80ab17c501961738064801f003c04240898a7a022203cc2851875019e05688e9025a20fc3538c0e8083084425281a1123e282c420812908aa09240a7848101ae0104072814702b50186173898314890126094821100c1003e007844d0b2e1b0440d84550cb9003e002800e807f165440e809e807b0f3415e82b6805707240c4813a801f1dac3b0800f089e165435f88050ec6036c50d4029822601e2007c0850ed6003c3b6871d1856022c2ca899b0d821afc365803d1036201430a8a8d143629fc1a78a34801f003c38f8c1f0b2a266c01586c1007a206c0c581511519003e2ca86bf100a1b1c34d86c1106e206c024800f0e361d3c01f8029007b09ac05f4021816e1a6c15881e301ce064c0338021015200f2015c24d0b2a266c36086bf0d9602fc20e881b100a18540c5896b11be00ac09b8286801f02142ca871b049a0f44007826b0ed503ce21a807281e313f42b7818300d100fe21c8273007d027613b8a2480e7206c34f807318f601ba007c00f0139028600780a08103003c434400180020202077c00f031d021e0078086816f003c05b40e9801e1b0a03fc00f00fd039e00781b081cb000459040e3801e13b206ac00f1555032e007814c818f003c0b840638002018a062c00f0285030e00787b4803f003c00f40c180020ef205fc00f0c9502f600783428177000417e40b5801e0b32058c00f1071028e0078bb8813f003c35e409b8002269a04cc00f1525025e00783768123003c50e408f801e1b4a046c00f0c41022e007880a8113003c2eb408580021da203ec00104c901ce00785ba80df003c2654069801e16f202fc0010e21015621282968047003c2ca86bf100a1b1c34d80230d8214dc41b881b00921b2c30a8055017609bc325815901690156007807f004600a401382550c8e027c3cf4049801e14042de818708c900f6007858d03c606c44eb86070f4219a4300832b053100ce052846506962bd2015c00f00bd00a600781208047003c2a0824e8043225c4498a1b035e275a009c00f0b2e1afc33c88050362046a007c0010025002645581d9086a2a22000c0050002113c00d876b0002002406d80c70ebe00a4015800100121c6c22a87610a0e0d1c4348435160a0514216842b0b8e00940078209041a07b40878704801f10ac21680250b8e0d1c2c986bf100a13b436586150d9218c4363869b0d8218ac407883710d2038c00787b50f3603244f58021018202f406286ed04660a34037815d038a2be41d5400f83c607842c6841b00fa003c10986ec80131f14004842b052d00260aa8b43047e090c13b816d005e009419a842d13a1000600d87630ed600240158001089a00a402b8c3f0066008c21a87fd00921b8c3078597041205fc0928202804730fc02b84530a260fac1f38023095202fc181809308fe079c08a87c90b9d00ce12d809080130004226800910ce032c5cc4009818e00ac0008513005204f43f5841b085a10ac04c8025001205fc08a8597140e05cc36086bf007a099c40788051146030a000c00100350086010805b0ff900063b58593000200cc35f880500731d8c1ec8760806700041a388c500021d8c1a3853b0a7a00cc4348267001a036a019c02901921d3c2c9834700521cfc36086bf0c92201433c896b029a176448c871b04ce00cc02a806901190086474805d023205da000c0290ec60084000876112ae099c04780da800300840148435000100863b1875f068e00a4064874f086e10e4010876100ea164c46d87b50d821b1c35f88370d3e1a6c40284851436237c27680f1075a02140a086430cae0582010c07301b61c6c3af834710121d3c21c8437068e00a439f853d13ea189c044802100721b04365880f0c2a026a044c20f00e21bb201cc6810e9e00a439f85b900421e6c36581e303c2185430280390556275414e833b084501ce01588d50ebe01cc01480c9068e1cfc12d85930d821afc4078649100a175c133823f01160234058821300f901ce3a78439068e27d42e9807310ca194a039c25b0e9e00a4064873f0b7200e404b80b10b261ed4360880f0136082403e403981921cfc34085930f6a1b0441b880f1116186421184ef0746028c232402b805600e4582402b8036164c35f88050056) (ReplayFast.packedGroup 5 0xc00887430e9a07540588083090500460018aa1000100362278002801306a405e400784da0222001c085000a164c360881b0022021c00186bf100a1a7c20d876b0ec61d94004875e8007005c008825d000e006402d85930d82206c04380a5106e1afc402869f0ec61dac3af800314ee118c32b810106961864331800d0e9e032c13489f5012e0cfc037400d854e0004029849d00ca0b9c03080cf092e00341cd883e8007029412e87630ed61d7c53b8187069618643568663000603ac050401980220974007801702fe03a420d8007000211640d0845718062e3200bc007002209740ba805a80231154003c005000d002e38987810f1e271c3c44007800e002c12e8017001e05fc2cc86bf100a1b0441b80e900320d2c3b58007001e05fc2cc86bf100a1b1c34d860f04ba016c12987630e7e00443b0401780160974003800f02fe166407486c10d7e201400b801984ba1db43bb876f138a03cc1ec401780b6003c0bf85990d8220dc1d88032802b06140c48abe800f00140038133001e002c12e80150ad600a402e80310b2a00fc074889f04aa094c36086bf083a1ab441b881b01da059c0464015801609740038133001e00b42c9805b0d821b1c35f860f106e206c34f869b100a021c01280a5083a094c00e86690032005c00a84630556228401a80a101d61ab200cc0b9005e1dda00ac00b04ba001c016805b0266164c360802504a6206c043841d0d7e2014363869b0c1e005c00a802301960062017c8a10096030a016c00b04ba001c0078001042202743e9802f0b26016c36082471036021c20d87fd0822104c19980a7180604240fa400b80161daa012c00f0dd61d343a0802d0e85001e0128211000e1d7a018c7710eda1ddc02c876e804b0094002856b018100960028024805b083c011402584ba04cc00780250ef61dc4191805d00450096000800f029601543e28a4f004a08fc0278429019900a63a1874d00b21d12007c005001d00863a98019074e039a00cc8050ea61d0c3bc83a7012e0314279825300d1003e02b800f0109005e3b6876f04a6004200ac7550ea6004603f802c801f164c360883710361dac109800b0ec62a7c3af400b80021f140aa800b00021f1411f826704ee020401784351045002e2c986c1103600041238a4f01aa0c4420d829680030014000400780b6220c4504001801e0824024800102fe037c0108007001600f4008801500a22cf41d385930d821afc40d88050cf2031c0738106802b0004007820d0df9002e106870c800f003c000817f0412013409a81c30332039403e80af000e010c08680170031001e007800b0003003c1048001046a))) (q (q (ReplayFast.packedGroup 3 0x1e2ca86bf100a001c360881b01321b1c34d8a1b00fe09bc01140138b2a1b0440d8099001e0ec436586150d7e19e440286c70c22000c23086f30ef21d540718091074e05ec07380130c46094c077865b00b629fc13380250e160054015806d00d60eec45982db05690096007811304222a1410040238c461e8413880e9011e107403b401d802e000c22783b10002114c2288c3f180630040228517003202540494019808e00dc4398b90802f1dac00b8009801a1d842ca86bf100a0004363869b0d821a7c11280e30e9e00e43b180750196024421a889312d201cc013860709e619143348008802f00342ca86c70d36) (ReplayFast.packedGroup 2 0x206c001844f0022001c5eb800b047201a2003c003089e165435f880505a602d460e8013000e09b42ca86c110360264001844f0d8e1acc3c1801f01e20e4446d4011801a000c227801100521d1a009c6c70d661b0440d87790ef601e449b400d801a005c00e876b0b2a1b041d886bf0cf2201440d80130042)) (q (ReplayFast.packedGroup 1 0x96452980a70076002c227803500b2083c37a400b875e096428b844f003100260038003001e06740bf4007800611343b58009001a165436386b30d82) (ReplayFast.packedGroup 0 0xd8005010a000c2268009000e000c0078235001e05fc2388001075e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h48 h52 h58 h59 h64 h90 h91 h105 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u109 := (R (R (R Z4132 u45 45) u48 48) u112 112)
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z2271 u112 112),Z3319⟩,⟨Z578,(R u91 Z1579 91),Z2594,Z3742⟩,⟨Z849,Z1826,Z2771,Z4037⟩,⟨(R u6 Z1069 6),(R u71 Z1994 71),Z2907,Z4157⟩⟩,⟨⟨(R u70 Z278 70),(R u90 Z1417 90),(R (R Z2351 u45 45) u48 48),Z3380⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),Z2681,Z3805⟩,⟨Z925,Z1849,Z2800,Z4085⟩,⟨Z1110,(R (R Z2061 u72 72) u112 112),Z3097,Z1110⟩⟩,⟨⟨(R u90 Z450 90),(R Z1478 u125 125),(R u109 Z2421 109),Z3512⟩,⟨(R u7 Z701 7),Z1731,Z2697,Z3859⟩,⟨Z981,(R u6 Z1914 6),Z2824,Z4116⟩,⟨(R u71 Z1156 71),Z2156,(R Z3182 u64 64),(R u71 Z1156 71)⟩⟩,⟨⟨Z513,(R u90 Z1525 90),Z2541,Z3656⟩,⟨(R (R Z761 u8 8) u48 48),Z1774,(R Z2750 u125 125),Z3882⟩,⟨(R Z1025 u5 5),(R u70 Z1950 70),Z2854,(R (R Z4141 u48 48) u112 112)⟩,⟨(R u57 Z1234 57),Z2205,Z3247,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1375,(R u109 Z2304 109),Z3327⟩,⟨(R u109 Z613 109),(R (R u32 Z1610 32) u64 64),(R (R Z2620 u49 49) u59 59),Z3756⟩,⟨(R u90 Z873 90),Z1831,Z2782,Z4042⟩,⟨(R u6 Z1076 6),(R u71 Z2002 71),Z2911,Z4161⟩⟩,⟨⟨(R u71 Z311 71),Z1439,(R u109 Z2362 109),Z3386⟩,⟨(R u70 Z667 70),Z1695,Z2685,Z3821⟩,⟨(R u91 Z933 91),(R (R Z1874 u5 5) u45 45),Z2805,Z4089⟩,⟨(R u7 Z1122 7),(R u57 Z2072 57),(R (R Z3101 u122 122) u123 123),(R u7 Z1122 7)⟩⟩,⟨⟨(R u90 Z457 90),(R u32 Z1483 32),Z2427,Z3555⟩,⟨(R u71 Z714 71),(R Z1742 u66 66),Z2704,Z3863⟩,⟨Z989,(R u6 Z1921 6),Z2836,Z4120⟩,⟨(R u32 Z1174 32),(R (R Z2166 u105 105) u122 122),(R (R Z3205 u122 122) u125 125),(R u32 Z1174 32)⟩⟩,⟨⟨Z527,(R u32 Z1537 32),(R (R Z2566 u49 49) u58 58),Z3670⟩,⟨(R u1 Z795 1),Z1783,Z2757,Z4015⟩,⟨Z1035,(R u7 Z1962 7),Z2858,(R (R Z4145 u48 48) u112 112)⟩,⟨(R u90 Z1307 90),(R (R Z2220 u105 105) u123 123),(R (R Z3260 u123 123) u125 125),(R u90 Z1307 90)⟩⟩⟩,⟨⟨⟨Z187,(R u91 (R u90 Z1403 90) 91),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3335⟩,⟨(R u109 Z622 109),Z1640,(R u113 Z2633 113),Z3778⟩,⟨Z884,Z1836,Z2788,Z4046⟩,⟨(R u70 Z1091 70),Z2023,Z3052,Z4165⟩⟩,⟨⟨Z368,Z1453,Z2374,Z3437⟩,⟨(R u70 Z674 70),Z1710,Z2689,Z3828⟩,⟨(R Z947 u67 67),(R u109 Z1886 109),Z2811,Z4107⟩,⟨(R u71 Z1139 71),Z2117,(R u57 Z3112 57),(R u71 Z1139 71)⟩⟩,⟨⟨(R Z469 u66 66),Z1491,(R u121 (R u113 Z2522 113) 121),Z3615⟩,⟨(R u71 Z723 71),Z1746,(R Z2725 u49 49),Z3873⟩,⟨Z995,(R u70 Z1935 70),Z2840,Z4125⟩,⟨(R Z1186 u8 8),Z2170,Z3211,(R Z1186 u8 8)⟩⟩,⟨⟨(R Z553 u44 44),Z1549,(R u113 Z2571 113),Z3708⟩,⟨(R u1 Z806 1),(R Z1795 u67 67),Z2761,Z4026⟩,⟨Z1045,(R u7 Z1971 7),(R (R Z2884 u52 52) u64 64),Z4149⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2253,Z3295,(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u91 Z1410 91),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3372⟩,⟨(R u6 Z642 6),(R Z1661 u49 49),Z2675,Z3787⟩,⟨Z898,Z1842,Z2793,Z4080⟩,⟨(R u70 Z1100 70),Z2040,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z405 65),Z1462,Z2401,Z3500⟩,⟨Z682,Z1721,Z2693,Z3835⟩,⟨(R Z973 u52 52),(R Z1901 u69 69),Z2819,Z4111⟩,⟨(R u71 Z1150 71),(R (R Z2140 u44 44) u58 58),Z3158,(R u71 Z1150 71)⟩⟩,⟨⟨(R u91 Z503 91),(R u90 Z1513 90),(R u121 (R u113 Z2529 113) 121),Z3627⟩,⟨(R u71 Z730 71),Z1754,Z2736,Z3877⟩,⟨Z1002,(R u70 Z1944 70),Z2847,Z4129⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z569,(R u91 Z1573 91),Z2580,Z3716⟩,⟨(R u65 Z830 65),Z1800,Z2766,Z4030⟩,⟨(R Z1055 u69 69),(R u7 Z1978 7),Z2894,Z4153⟩,⟨(R u91 Z1354 91),Z2263,(R (R Z3315 u96 96) u112 112),(R u91 Z1354 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2272 u112 112),Z3320⟩,⟨Z579,(R Z1584 u96 96),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3746⟩,⟨Z858,Z1827,Z2776,Z4038⟩,⟨(R u6 Z1071 6),(R u71 Z1997 71),Z2908,Z4158⟩⟩,⟨⟨(R u70 Z279 70),Z1421,(R (R Z2353 u45 45) u48 48),Z3382⟩,⟨(R u6 Z651 6),(R u113 (R u65 Z1682 65) 113),Z2682,Z3806⟩,⟨(R u91 Z926 91),Z1850,Z2801,Z4086⟩,⟨(R u7 Z1116 7),(R (R Z2062 u72 72) u112 112),Z3098,(R u7 Z1116 7)⟩⟩,⟨⟨Z451,(R (R Z1479 u89 89) u125 125),(R u109 Z2422 109),Z3519⟩,⟨(R u7 Z703 7),Z1733,Z2699,Z3860⟩,⟨Z984,(R u6 Z1915 6),Z2830,Z4117⟩,⟨Z1158,Z2158,Z3198,Z1158⟩⟩,⟨⟨(R u91 Z516 91),(R u90 Z1526 90),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3661⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1777,Z2753,Z3883⟩,⟨Z1031,(R u70 Z1951 70),Z2855,(R (R Z4142 u48 48) u112 112)⟩,⟨(R u57 Z1235 57),Z2214,Z3257,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1392 32),(R u109 Z2306 109),Z3328⟩,⟨(R u109 Z616 109),(R (R u32 Z1611 32) u64 64),(R u113 Z2621 113),Z3763⟩,⟨(R u90 Z876 90),Z1832,Z2783,Z4043⟩,⟨(R u6 Z1077 6),(R u71 Z2003 71),(R u57 Z2924 57),Z4162⟩⟩,⟨⟨(R u71 Z312 71),Z1450,(R u109 Z2363 109),Z3388⟩,⟨(R u70 Z668 70),Z1701,Z2686,Z3823⟩,⟨(R u91 Z935 91),(R (R Z1876 u5 5) u45 45),Z2806,Z4102⟩,⟨(R u7 Z1124 7),(R u57 Z2074 57),(R (R Z3102 u122 122) u123 123),(R u7 Z1124 7)⟩⟩,⟨⟨(R u90 Z459 90),(R u32 Z1484 32),(R Z2433 u112 112),Z3589⟩,⟨(R u71 Z717 71),(R Z1743 u66 66),(R Z2721 u49 49),Z3864⟩,⟨Z990,(R u6 Z1923 6),Z2837,Z4121⟩,⟨Z1176,(R (R Z2167 u105 105) u122 122),(R (R Z3206 u122 122) u125 125),Z1176⟩⟩,⟨⟨Z532,(R u32 Z1538 32),(R (R Z2567 u52 52) u58 58),Z3689⟩,⟨(R u1 Z798 1),Z1786,Z2758,Z4021⟩,⟨Z1037,(R u7 Z1965 7),Z2859,(R (R Z4146 u48 48) u112 112)⟩,⟨(R u90 Z1312 90),(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125),(R u90 Z1312 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u91 (R u90 Z1404 90) 91),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3337⟩,⟨(R u109 Z625 109),(R u1 Z1647 1),(R u113 Z2636 113),Z3780⟩,⟨(R u90 Z886 90),Z1837,Z2790,Z4047⟩,⟨(R u70 Z1093 70),(R (R Z2033 u8 8) u48 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4166⟩⟩,⟨⟨(R u1 Z382 1),Z1454,(R Z2381 u112 112),Z3469⟩,⟨(R u70 Z676 70),(R Z1715 u2 2),Z2690,Z3829⟩,⟨Z951,(R u109 Z1889 109),Z2815,Z4108⟩,⟨(R u71 Z1142 71),Z2122,(R u57 Z3116 57),(R u71 Z1142 71)⟩⟩,⟨⟨Z474,(R u32 Z1496 32),(R u121 (R u113 Z2523 113) 121),Z3616⟩,⟨(R u71 Z726 71),Z1748,(R Z2726 u49 49),Z3874⟩,⟨Z998,(R u70 Z1938 70),Z2841,Z4126⟩,⟨Z1193,Z2181,Z3231,Z1193⟩⟩,⟨⟨Z555,Z1550,(R u113 Z2573 113),Z3710⟩,⟨(R u65 Z821 65),(R Z1796 u67 67),Z2762,Z4027⟩,⟨Z1048,(R u7 Z1974 7),Z2887,Z4150⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2257,Z3301,(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u91 Z1411 91),Z2329,Z3373⟩,⟨(R u6 Z644 6),(R u65 Z1670 65),Z2678,Z3789⟩,⟨Z902,Z1846,Z2794,(R (R Z4082 u48 48) u112 112)⟩,⟨(R u70 Z1102 70),Z2043,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u70 Z1102 70)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1468,(R (R Z2404 u45 45) u48 48),Z3501⟩,⟨(R u7 Z694 7),Z1724,Z2694,Z3837⟩,⟨(R Z977 u52 52),Z1905,Z2820,Z4112⟩,⟨(R u71 Z1152 71),(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),(R u71 Z1152 71)⟩⟩,⟨⟨(R u91 Z506 91),(R u90 Z1514 90),(R u121 (R u113 Z2531 113) 121),Z3632⟩,⟨(R u71 Z732 71),Z1760,(R u113 Z2738 113),Z3879⟩,⟨Z1003,(R u70 Z1946 70),Z2849,Z4130⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z574,Z1575,Z2583,Z3718⟩,⟨(R u113 (R u65 Z834 65) 113),(R (R Z1820 u44 44) u52 52),Z2767,Z4031⟩,⟨(R Z1056 u69 69),(R u71 Z1988 71),Z2896,Z4154⟩,⟨(R u91 Z1356 91),Z2264,(R (R Z3316 u96 96) u112 112),(R u91 Z1356 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u91 Z1373 91) u123 123),(R Z2274 u112 112),Z3321⟩,⟨Z580,(R u32 Z1589 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3749⟩,⟨(R (R Z866 u2 2) u26 26),Z1828,Z2778,(R (R Z4040 u48 48) u112 112)⟩,⟨(R u6 Z1073 6),(R u71 Z1999 71),Z2909,Z4159⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1428,(R u109 Z2360 109),Z3384⟩,⟨(R u6 Z653 6),(R u113 (R u65 Z1685 65) 113),Z2683,Z3816⟩,⟨(R u91 Z929 91),Z1851,Z2802,Z4087⟩,⟨(R u7 Z1118 7),(R (R Z2063 u72 72) u112 112),(R (R Z3099 u122 122) u123 123),(R u7 Z1118 7)⟩⟩,⟨⟨(R u90 Z453 90),(R (R Z1480 u89 89) u125 125),(R u109 Z2424 109),Z3524⟩,⟨(R u7 Z704 7),Z1736,Z2700,Z3861⟩,⟨Z986,(R u6 Z1918 6),Z2834,Z4118⟩,⟨Z1163,Z2161,Z3199,Z1163⟩⟩,⟨⟨(R u91 Z519 91),(R Z1531 u96 96),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3663⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1778,Z2754,Z3884⟩,⟨Z1032,Z1952,Z2856,(R (R Z4143 u48 48) u112 112)⟩,⟨(R (R Z1237 u26 26) u27 27),(R (R Z2217 u105 105) u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z1237 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u32 Z1393 32),(R u109 Z2311 109),Z3331⟩,⟨Z618,(R (R u32 Z1612 32) u64 64),(R u113 Z2623 113),Z3775⟩,⟨(R u90 Z880 90),Z1833,Z2784,Z4044⟩,⟨(R u70 Z1086 70),(R u71 Z2004 71),(R u57 Z2928 57),Z4163⟩⟩,⟨⟨(R u71 Z313 71),Z1451,(R u109 Z2365 109),Z3390⟩,⟨(R u70 Z670 70),Z1705,Z2687,Z3826⟩,⟨(R u91 Z939 91),(R u109 Z1880 109),Z2807,(R (R Z4105 u48 48) u112 112)⟩,⟨(R u7 Z1126 7),(R u57 Z2078 57),(R u57 Z3106 57),(R u7 Z1126 7)⟩⟩,⟨⟨(R u90 Z463 90),(R u32 Z1485 32),(R u121 (R u113 Z2516 113) 121),Z3591⟩,⟨(R u71 Z720 71),(R Z1744 u66 66),(R Z2722 u49 49),Z3866⟩,⟨Z992,(R u6 Z1924 6),Z2838,Z4122⟩,⟨(R u32 Z1178 32),(R (R Z2168 u105 105) u122 122),(R (R Z3207 u122 122) u125 125),(R u32 Z1178 32)⟩⟩,⟨⟨Z538,(R u32 Z1543 32),(R u113 Z2568 113),Z3696⟩,⟨(R u1 Z800 1),Z1789,Z2759,(R (R Z4024 u48 48) u112 112)⟩,⟨Z1039,(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64),Z4147⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2251,Z3291,(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u91 (R u90 Z1405 90) 91),(R (R u109 Z2326 109) u125 125),Z3339⟩,⟨(R Z627 u69 69),(R u1 Z1653 1),Z2639,Z3784⟩,⟨(R u90 Z889 90),Z1839,Z2791,Z4078⟩,⟨(R u70 Z1095 70),(R (R Z2035 u8 8) u48 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4167⟩⟩,⟨⟨(R u65 Z396 65),Z1456,Z2382,Z3488⟩,⟨(R u70 Z677 70),(R Z1716 u2 2),Z2691,Z3830⟩,⟨Z952,(R u109 Z1892 109),Z2817,Z4109⟩,⟨(R u71 Z1144 71),Z2126,(R u57 Z3118 57),(R u71 Z1144 71)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u32 Z1497 32),(R u121 (R u113 Z2525 113) 121),Z3619⟩,⟨(R u71 Z727 71),Z1749,(R u113 Z2732 113),Z3875⟩,⟨Z999,(R u70 Z1940 70),Z2843,Z4127⟩,⟨Z1196,(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),Z1196⟩⟩,⟨⟨Z556,(R u91 Z1571 91),(R u113 Z2577 113),Z3712⟩,⟨(R u65 Z824 65),(R Z1798 u67 67),Z2764,Z4028⟩,⟨(R Z1051 u69 69),(R u7 Z1976 7),Z2890,Z4151⟩,⟨(R (R u90 Z1321 90) u122 122),Z2258,(R (R Z3313 u96 96) u112 112),(R (R u90 Z1321 90) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u90 Z1415 90),Z2346,Z3376⟩,⟨(R u6 Z647 6),(R u65 Z1673 65),Z2679,Z3801⟩,⟨Z905,Z1847,Z2796,Z4083⟩,⟨(R u70 Z1103 70),Z2049,Z3095,(R u70 Z1103 70)⟩⟩,⟨⟨Z421,(R (R Z1476 u89 89) u125 125),(R u109 Z2419 109),Z3508⟩,⟨(R u7 Z695 7),Z1727,Z2695,Z3854⟩,⟨Z978,(R u6 Z1909 6),Z2821,Z4113⟩,⟨(R u71 Z1153 71),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),(R u71 Z1153 71)⟩⟩,⟨⟨(R u91 Z510 91),Z1516,(R u121 (R u113 Z2532 113) 121),Z3633⟩,⟨(R u32 Z745 32),Z1763,Z2742,Z3880⟩,⟨Z1004,(R u70 Z1947 70),Z2850,Z4131⟩,⟨(R (R Z1214 u72 72) u96 96),Z2201,Z3245,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨Z575,Z1576,Z2586,Z3719⟩,⟨(R u113 (R u65 Z837 65) 113),(R (R Z1823 u44 44) u52 52),Z2768,Z4034⟩,⟨(R u6 Z1065 6),(R u71 Z1991 71),Z2902,Z4155⟩,⟨(R u91 Z1365 91),Z2265,Z3317,(R u91 Z1365 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z2275 u112 112),Z3324⟩,⟨(R u109 Z610 109),(R (R u32 Z1609 32) u64 64),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3754⟩,⟨Z872,Z1830,Z2781,Z4041⟩,⟨(R u6 Z1074 6),(R u71 Z2000 71),Z2910,Z4160⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1433,(R u109 Z2361 109),Z3385⟩,⟨(R u70 Z664 70),Z1693,Z2684,Z3817⟩,⟨Z931,Z1852,Z2804,Z4088⟩,⟨(R u7 Z1120 7),(R u57 Z2067 57),(R (R Z3100 u122 122) u123 123),(R u7 Z1120 7)⟩⟩,⟨⟨Z454,Z1481,Z2425,Z3550⟩,⟨(R u7 Z706 7),(R Z1741 u66 66),Z2703,Z3862⟩,⟨Z988,(R u6 Z1920 6),Z2835,Z4119⟩,⟨Z1170,(R (R Z2164 u105 105) u122 122),Z3200,Z1170⟩⟩,⟨⟨(R Z522 u67 67),Z1534,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3665⟩,⟨Z792,Z1780,Z2755,Z3886⟩,⟨Z1034,Z1958,Z2857,(R (R Z4144 u48 48) u112 112)⟩,⟨(R u90 Z1306 90),(R (R Z2219 u105 105) u123 123),(R (R Z3259 u123 123) u125 125),(R u90 Z1306 90)⟩⟩⟩,⟨⟨⟨Z161,(R u32 Z1394 32),(R u109 Z2317 109),Z3333⟩,⟨(R u109 Z619 109),(R (R u32 Z1613 32) u64 64),(R u113 Z2624 113),Z3776⟩,⟨(R u90 Z882 90),Z1834,Z2787,Z4045⟩,⟨(R u70 Z1089 70),Z2005,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4164⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1452,Z2372,Z3427⟩,⟨(R u70 Z673 70),Z1707,Z2688,Z3827⟩,⟨(R u91 Z942 91),(R u109 Z1883 109),Z2808,Z4106⟩,⟨(R u7 Z1127 7),(R u57 Z2080 57),(R u57 Z3110 57),(R u7 Z1127 7)⟩⟩,⟨⟨(R u90 Z466 90),Z1490,(R u121 (R u113 Z2519 113) 121),Z3613⟩,⟨(R u71 Z721 71),(R Z1745 u66 66),(R Z2723 u49 49),Z3868⟩,⟨Z994,(R u6 Z1925 6),Z2839,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u32 Z1181 32),(R Z2169 u122 122),(R (R Z3209 u122 122) u125 125),(R u32 Z1181 32)⟩⟩,⟨⟨(R Z550 u44 44),(R u32 Z1544 32),(R u113 Z2570 113),Z3707⟩,⟨(R u1 Z804 1),(R Z1794 u67 67),Z2760,Z4025⟩,⟨Z1041,(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64),Z4148⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2252,Z3292,(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u91 Z1409 91),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3341⟩,⟨Z633,(R u1 Z1655 1),(R Z2645 u123 123),Z3786⟩,⟨(R Z894 u66 66),Z1841,Z2792,Z4079⟩,⟨(R u70 Z1097 70),Z2038,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 Z1097 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1457,Z2399,Z3495⟩,⟨(R u70 Z679 70),(R Z1718 u2 2),Z2692,Z3833⟩,⟨Z956,(R u109 Z1895 109),Z2818,Z4110⟩,⟨(R u71 Z1148 71),(R (R Z2138 u44 44) u58 58),(R u57 Z3123 57),(R u71 Z1148 71)⟩⟩,⟨⟨Z501,(R u90 Z1512 90),(R u121 (R u113 Z2528 113) 121),Z3623⟩,⟨(R u71 Z729 71),Z1752,(R u113 Z2733 113),Z3876⟩,⟨Z1001,(R u70 Z1941 70),Z2846,Z4128⟩,⟨Z1202,(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z1202⟩⟩,⟨⟨Z557,(R u91 Z1572 91),Z2579,Z3713⟩,⟨(R u113 (R u65 Z828 65) 113),Z1799,Z2765,Z4029⟩,⟨(R Z1053 u69 69),(R u7 Z1977 7),Z2893,Z4152⟩,⟨(R u91 Z1353 91),Z2259,(R (R Z3314 u96 96) u112 112),(R u91 Z1353 91)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u90 Z1416 90),Z2348,Z3378⟩,⟨(R u6 Z648 6),(R u113 (R u65 Z1676 65) 113),Z2680,Z3803⟩,⟨(R (R Z919 u3 3) u27 27),Z1848,Z2797,Z4084⟩,⟨Z1105,(R (R Z2059 u72 72) u112 112),Z3096,Z1105⟩⟩,⟨⟨Z434,(R (R Z1477 u89 89) u125 125),(R u109 Z2420 109),Z3510⟩,⟨(R u7 Z697 7),Z1730,Z2696,Z3858⟩,⟨Z980,(R u6 Z1912 6),Z2823,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u71 Z1155 71),Z2154,(R (R Z3181 u58 58) u64 64),(R u71 Z1155 71)⟩⟩,⟨⟨(R u91 Z512 91),Z1517,(R u113 Z2537 113),Z3645⟩,⟨(R u32 Z751 32),(R Z1768 u3 3),(R u113 Z2745 113),Z3881⟩,⟨Z1019,(R u70 Z1949 70),Z2853,(R (R Z4140 u48 48) u112 112)⟩,⟨(R (R Z1215 u72 72) u96 96),Z2203,Z3246,(R (R Z1215 u72 72) u96 96)⟩⟩,⟨⟨Z577,(R u91 Z1578 91),(R Z2593 u122 122),Z3721⟩,⟨Z845,(R (R Z1825 u44 44) u52 52),Z2770,Z4036⟩,⟨(R u6 Z1067 6),(R u71 Z1993 71),Z2903,Z4156⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2269,Z3318,(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
