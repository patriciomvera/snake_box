import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195139) (lf 286739) (lf 286739)) (node (lf 7315234859) (lf 136353804124246) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595480224) (lf 68725987057741)) (node (node (lf 14429642899) (lf 3424565) (lf 14429642899) (lf 14429642899)) (lf 12282405043) (lf 972888033719779464) (lf 12986944728738600517712)) (node (node (lf 2214846491) (lf 3424615) (lf 2214846491) (lf 2214846491)) (lf 12416639145) (lf 1712209) (lf 6778593321)) (node (node (lf 125905692565667) (lf 1474612) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 53332287348821) (lf 135255098540210))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 128658162139236) (lf 15906349229) (lf 15906349229)) (lf 14161600707) (lf 139103322218653)) (node (node (lf 14563942549) (lf 3309887) (lf 14563942549) (lf 14563942549)) (lf 11363464596172608782372) (lf 129207314784459) (lf 9445746396616225063072)) (node (node (lf 14966579355) (lf 3375481) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 5839151171) (lf 1071986469458690218)) (node (node (lf 3154452519) (lf 139650191573046) (lf 3154452519) (lf 3154452519)) (lf 35738356211759) (lf 136903762043081) (lf 140754200232120))) (node (node (node (lf 1812127763) (lf 3326229) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 117111747289283) (lf 52232909938767)) (node (node (lf 120407194837147) (lf 3342667) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947558) (lf 14027432139) (lf 1053967672365564066)) (node (node (lf 1008911880453079196) (lf 3359103) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 855787295844221098) (lf 51132995624981) (lf 139104127639725)) (node (node (lf 3825541157) (lf 119859653066816) (lf 3825541157) (lf 3825541157)) (lf 106115691405471) (lf 51133398278171) (lf 69826438225983))) (node (node (node (lf 10537312403) (lf 3178789) (lf 10537312403) (lf 10537312403)) (lf 106114751783081) (lf 118210990497987) (lf 140202699612375)) (node (node (lf 4093911069) (lf 3391835) (lf 4093911069) (lf 4093911069)) (lf 66524279136309) (lf 5302214727) (lf 811079)) (node (node (lf 15235080355) (lf 125355600674856) (lf 15235080355) (lf 15235080355)) (lf 68723839311925) (lf 52232641470487) (lf 140203773485263)) (node (node (lf 10994736874783114616866) (lf 138551887888456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588483047582) (lf 999920078253867162) (lf 141304359002361)))) (node (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 125358956118106) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 118209782145171) (lf 3408183) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 50033081294923) (lf 12986944727638820388896)) (node (node (lf 2080595991) (lf 3309933) (lf 2080595991) (lf 2080595991)) (lf 12953526453) (lf 114912858317001) (lf 59930565173323)) (node (node (lf 125906229469349) (lf 102266795671606) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 66526963769431) (lf 17114783959))) (node (node (node (lf 647199) (lf 3326221) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 139653278580836) (lf 4228259887) (lf 4228259887)) (lf 8338874188302428700867) (lf 9298167940976811278492)) (node (node (lf 972865490509791368) (lf 3440961) (lf 972865490509791368) (lf 972865490509791368)) (lf 99517816152213) (lf 129207314768067) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 3473785) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051482) (lf 102157552558725185994768402) (lf 1941613)) (node (node (lf 96218610196643) (lf 117660227125306) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956063) (lf 136904298930389) (lf 208915598770236))) (node (node (node (lf 82814444134824463330082835) (lf 3277079) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 125907840344261) (lf 69825364418591)) (node (node (lf 120407194820755) (lf 3277139) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579116744491030) (lf 14027432133) (lf 59930162520133)) (node (node (lf 6644080675) (lf 3473791) (lf 6644080675) (lf 6644080675)) (lf 855786745484361882) (lf 12544200349672429731860) (lf 1135037413930598572)) (node (node (lf 97318121824393) (lf 1572928) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117047) (lf 12765561280206010400794) (lf 1720444884026638398))) (node (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (lf 105564995961000) (lf 117661167575234) (lf 140202699579599)) (node (node (lf 6241624093) (lf 3162463) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 7449862223) (lf 581671)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 12617996333166656897046) (lf 131407344681134)) (node (node (lf 129204227498147) (lf 123159530176596) (lf 129204227498147) (lf 129204227498147)) (lf 11806208974138999439392) (lf 1810525) (lf 141304358969537)))) (node (node (node (node (lf 17717329929) (lf 3449251) (lf 17717329929) (lf 17717329929)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 6644359235) (lf 123709890977949)) (node (node (lf 12416376981) (lf 3359035) (lf 12416376981) (lf 12416376981)) (lf 12550824083) (lf 58829979639883) (lf 141302345490593)) (node (node (lf 6375596055) (lf 3482023) (lf 6375596055) (lf 6375596055)) (lf 16711622837) (lf 114912791199944) (lf 13355938164705535475786)) (node (node (lf 1026919682362613922) (lf 117659958689846) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808194401632412) (lf 66526426865737) (lf 206716306915384))) (node (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 139653681234026) (lf 7449468971) (lf 7449468971)) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 972878685320413320) (lf 3178821) (lf 972878685320413320) (lf 972878685320413320)) (lf 846777897163571348) (lf 5436448843) (lf 811043)) (node (node (lf 1297071879269629980) (lf 3219847) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 105016045559963) (lf 14295916691) (lf 68726792478765)) (node (node (lf 95668787273890) (lf 128655343566906) (lf 95668787273890) (lf 95668787273890)) (lf 69823216705583) (lf 16711885013) (lf 141304224653533))) (node (node (node (lf 12013723795) (lf 3277083) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 1026932878649893058) (lf 140202833862875)) (node (node (lf 981871590655615122) (lf 3473749) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925158) (lf 15906480325) (lf 130307497681061)) (node (node (lf 6644129827) (lf 100066832859176) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 121510330671253) (lf 1957999)) (node (node (lf 828759099802173576) (lf 116561655005256) (lf 828759099802173576) (lf 828759099802173576)) (lf 105015911309471) (lf 121510733439179) (lf 141304358953151))) (node (node (node (lf 117110136348821) (lf 3457325) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 44535120453701) (lf 9371954918371161194654)) (node (node (lf 14832345243) (lf 3408225) (lf 14832345243) (lf 14832345243)) (lf 11511308769138242404392) (lf 16040730831) (lf 991333)) (node (node (lf 55528357437477) (lf 105565196386356) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 122609976631447) (lf 679987)) (node (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 53332555816989) (lf 141304224555201)))) (node (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 12685025453) (lf 1835104) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 12416376969) (lf 3522875) (lf 12416376969) (lf 12416376969)) (lf 31339638579221) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 12819112095) (lf 3473779) (lf 12819112095) (lf 12819112095)) (lf 16711622825) (lf 6107603027) (lf 130307900137643)) (node (node (lf 25841275035683) (lf 128655075131446) (lf 25841275035683) (lf 25841275035683)) (lf 35738356244535) (lf 14564384981) (lf 140754200477880))) (node (node (node (lf 1543675923) (lf 3178773) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943850287122169894) (lf 138555109113976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 11953940561512800755778) (lf 69825498701911)) (node (node (lf 50031738707987) (lf 3162443) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 7315529805) (lf 15369789635)) (node (node (lf 123708011454623) (lf 3441021) (lf 123708011454623) (lf 123708011454623)) (lf 105015911276699) (lf 14698569923) (lf 139104127639781)) (node (node (lf 1384489) (lf 139650460008506) (lf 1384489) (lf 1384489)) (lf 96111964126363120197550110) (lf 16711885001) (lf 140754468831420))) (node (node (node (lf 46732801122323) (lf 3293473) (lf 46732801122323) (lf 46732801122323)) (lf 1369121227842879528) (lf 5839069255) (lf 123710025162911)) (node (node (lf 2214830107) (lf 3408215) (lf 2214830107) (lf 2214830107)) (lf 9076653868811560468630) (lf 5436465227) (lf 125909249589412)) (node (node (lf 12013838499) (lf 116559507521576) (lf 12013838499) (lf 12013838499)) (lf 68723570860077) (lf 990909030104334484) (lf 69826438324271)) (node (node (lf 58827026554915) (lf 125357748158536) (lf 58827026554915) (lf 58827026554915)) (lf 140200551833775) (lf 122610245066907) (lf 1153061708850118846))) (node (node (node (lf 47832447049751) (lf 3244337) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 5973286921) (lf 53332690051161)) (node (node (lf 12684861589) (lf 3375461) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 14966972615) (lf 991273)) (node (node (lf 95119098552483) (lf 119858847760436) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 9076770979996205891734) (lf 2023603)) (node (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 68725718605853) (lf 1157564758855778496))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 68725987057693)) (node (node (lf 12282224791) (lf 3473717) (lf 12282224791) (lf 12282224791)) (lf 12550840499) (lf 972891882211819656) (lf 12986944728738600517664)) (node (node (lf 2214846487) (lf 3457383) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 53331750412361) (lf 8120770601)) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 48934106603593) (lf 17114800375))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 1867876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235342531) (lf 139103053717709)) (node (node (lf 12416360585) (lf 3350935) (lf 12416360585) (lf 12416360585)) (lf 11363464596172608782356) (lf 120410416439491) (lf 1859683)) (node (node (lf 12819095703) (lf 3408249) (lf 12819095703) (lf 12819095703)) (lf 32439015923739) (lf 5839151123) (lf 1071986469458493610)) (node (node (lf 3691323431) (lf 105565599039546) (lf 3691323431) (lf 3691323431)) (lf 35738356211743) (lf 14564384969) (lf 2072701))) (node (node (node (lf 5570224147) (lf 3162391) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 125907840311491) (lf 69825364451415)) (node (node (lf 120407060603027) (lf 3178833) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947542) (lf 13758980293) (lf 1876069)) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 2751766537) (lf 123158187999296) (lf 2751766537) (lf 2751766537)) (lf 140200686117051) (lf 52232909905947) (lf 210015244632158))) (node (node (node (lf 12147925139) (lf 3227941) (lf 12147925139) (lf 12147925139)) (lf 106114751766697) (lf 118211393167559) (lf 122610245099679)) (node (node (lf 6241394717) (lf 3440987) (lf 6241394717) (lf 6241394717)) (lf 35737953558569) (lf 7449731147) (lf 811047)) (node (node (lf 12013887651) (lf 128654135607336) (lf 12013887651) (lf 12013887651)) (lf 68723839311917) (lf 52232641372183) (lf 140203773485231)) (node (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 999920078253801626) (lf 141304359002337)))) (node (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 7315365933) (lf 128657491050586) (lf 7315365933) (lf 7315365933)) (lf 6644342851) (lf 123709890978005)) (node (node (lf 118209782210711) (lf 3424567) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 50032947060803) (lf 123710025212121)) (node (node (lf 4228112411) (lf 3342701) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 123709085573325) (lf 59930565173291)) (node (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 66526426882121) (lf 17114783927))) (node (node (node (lf 647215) (lf 3162383) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1917034) (lf 7449485359) (lf 7449485359)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 972878685320429716) (lf 3522881) (lf 972878685320429716) (lf 972878685320429716)) (lf 103916265447589) (lf 981897982156300482) (lf 6778806307)) (node (node (lf 1318945) (lf 3506553) (lf 1318945) (lf 1318945)) (lf 11584825526706189451290) (lf 14430150867) (lf 68726792478821)) (node (node (lf 100616656707747) (lf 119859250413626) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148527) (lf 15101272277) (lf 208915598639164))) (node (node (node (lf 10134659219) (lf 3162395) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 125908377215173) (lf 105785658228184424664121374)) (node (node (lf 120409073901723) (lf 3375445) (lf 120409073901723) (lf 120409073901723)) (lf 101717107957911) (lf 14832771277) (lf 59930162520101)) (node (node (lf 2886000675) (lf 3506559) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 12544182333624451366932) (lf 1067481769849749676)) (node (node (lf 6789194545579406164104) (lf 136352327729216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 12765570287405265141786) (lf 1720444884026638398))) (node (node (node (lf 12147990677) (lf 3244331) (lf 12147990677) (lf 12147990677)) (lf 105564995944616) (lf 117661570236615) (lf 140202699579551)) (node (node (lf 10805813403) (lf 3318163) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 14027448523) (lf 7449894983)) (node (node (lf 29139809902627) (lf 139649252048936) (lf 29139809902627) (lf 29139809902627)) (lf 95507501207548606221221916) (lf 12617969311018801217558) (lf 139654017433774)) (node (node (lf 129205167038635) (lf 125358553464916) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744829) (lf 53332555817045) (lf 141304358772929)))) (node (node (node (node (lf 13490266249) (lf 3482023) (lf 13490266249) (lf 13490266249)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 6644392003) (lf 121510733455565)) (node (node (lf 14563860629) (lf 3391803) (lf 14563860629) (lf 14563860629)) (lf 6863008549520194945170) (lf 58829979607107) (lf 141302345474265)) (node (node (lf 6375858207) (lf 3359091) (lf 6375858207) (lf 6375858207)) (lf 12953526441) (lf 123159329751244) (lf 13355938164705535475754)) (node (node (lf 1026919682631049378) (lf 119858981978166) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298010295745849426076) (lf 66526963769417) (lf 141303956299961))) (node (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 2031736) (lf 4228243495) (lf 4228243495)) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 5167996997) (lf 7181459523)) (node (node (lf 1297089471455674396) (lf 3375485) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 103916399648939) (lf 14698602707) (lf 68726792429645)) (node (node (lf 100066833784994) (lf 1523770) (lf 100066833784994) (lf 100066833784994)) (lf 69823216705567) (lf 136904298930377) (lf 141304224653501))) (node (node (node (lf 14161240211) (lf 3178785) (lf 14161240211) (lf 14161240211)) (lf 26941189365801) (lf 1026937276964839618) (lf 123710025195679)) (node (node (lf 981886983952629915) (lf 3490133) (lf 981886983952629915) (lf 981886983952629915)) (lf 9076653869361651925142) (lf 15906611405) (lf 130307497435301)) (node (node (lf 87650737709102135901454371) (lf 102265856147496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 990910679573217476) (lf 8523735147)) (node (node (lf 828759099802157192) (lf 117661166649416) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551866551) (lf 121510733439131) (lf 141304358887615))) (node (node (node (lf 954862087519248530) (lf 3522861) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187619) (lf 48933166964805) (lf 9371954918371161129118)) (node (node (lf 10805813397) (lf 3440993) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 13893198023) (lf 827465)) (node (node (lf 55528894308389) (lf 109963242962996) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 9076798002144061571270) (lf 203416228479026)) (node (node (lf 129205167022243) (lf 138552693194836) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 68725718605909) (lf 141303956119745)))) (node (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 14161584323) (lf 139103053766813)) (node (node (lf 14563860617) (lf 3277117) (lf 14563860617) (lf 14563860617)) (lf 33538661834773) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 14966595743) (lf 3506547) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 5704933443) (lf 131407411962059)) (node (node (lf 30239321546787) (lf 1490998) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 123709622509769) (lf 1153058410315055288))) (node (node (node (lf 1812111379) (lf 3195157) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 112713432342723) (lf 53332690001951)) (node (node (lf 10404224882845128286226) (lf 3195211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 6241755205) (lf 15369789603)) (node (node (lf 12953329821) (lf 3473789) (lf 12953329821) (lf 12953329821)) (lf 105015911211163) (lf 14698569875) (lf 130307900350669)) (node (node (lf 26940786663461) (lf 109964048269376) (lf 26940786663461) (lf 26940786663461)) (lf 96114251527134608588390430) (lf 9150593986187843240136) (lf 140754468700348))) (node (node (node (lf 46732801187861) (lf 3326241) (lf 46732801187861) (lf 46732801187861)) (lf 1369129474381430828) (lf 5839052867) (lf 140202833862863)) (node (node (lf 1946378261) (lf 3424599) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 5436465223) (lf 1062975421309026468)) (node (node (lf 15235063971) (lf 117659019165736) (lf 15235063971) (lf 15235063971)) (lf 68723570860061) (lf 990910679573102740) (lf 8523735119)) (node (node (lf 58827831894059) (lf 128656283091016) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833759) (lf 122610245001371) (lf 1153061708849987774))) (node (node (node (lf 1252030385236402194) (lf 3260721) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 3691405331) (lf 99135164195684672269221896) (lf 53332690051105)) (node (node (lf 14832345237) (lf 3424613) (lf 14832345237) (lf 14832345237)) (lf 106115288719529) (lf 16040714439) (lf 598057)) (node (node (lf 99517145063587) (lf 123157382692916) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 9076798002144061472918) (lf 1859795)) (node (node (lf 3288703019) (lf 125358687682646) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 53332555767885) (lf 1157563659344150720))))) (node (node (node (node (node (lf 548899) (lf 3227907) (lf 548899) (lf 548899)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 9445602263833815416992) (lf 68725718556749)) (node (node (lf 14429708439) (lf 3522869) (lf 14429708439) (lf 14429708439)) (lf 12148170915) (lf 972891882211803272) (lf 12986944728738600452128)) (node (node (lf 4228128799) (lf 3391851) (lf 4228128799) (lf 4228128799)) (lf 16711622839) (lf 53331750395977) (lf 1925227)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 66526426882133) (lf 16712130775))) (node (node (node (lf 13691617436) (lf 3260685) (lf 13691617436) (lf 13691617436)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (lf 14161633475) (lf 139103053717661)) (node (node (lf 14564139157) (lf 3375425) (lf 14564139157) (lf 14564139157)) (lf 11363446580124630417428) (lf 129206509461699) (lf 827491)) (node (node (lf 14966579351) (lf 3424633) (lf 14966579351) (lf 14966579351)) (lf 94902964506261946789871642) (lf 6107586627) (lf 1062978719843958954)) (node (node (lf 3691307043) (lf 109963645616186) (lf 3691307043) (lf 3691307043)) (lf 69823350956087) (lf 16711885015) (lf 68726792364093))) (node (node (node (lf 3422773267) (lf 3211543) (lf 3422773267) (lf 3422773267)) (lf 12819226795) (lf 125908377182403) (lf 69825364451407)) (node (node (lf 120409073885339) (lf 3260753) (lf 120409073885339) (lf 120409073885339)) (lf 11437233557518980268054) (lf 14832738507) (lf 7315693667)) (node (node (lf 2617548835) (lf 3408255) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 51132995510293) (lf 139104127590573)) (node (node (lf 89462576903014139050622984) (lf 125357211287616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691372719) (lf 12765570287955625001034) (lf 210015244632126))) (node (node (node (lf 14295408787) (lf 3457321) (lf 14295408787) (lf 14295408787)) (lf 97318457409704) (lf 118211393151171) (lf 140202699612367)) (node (node (lf 4093878293) (lf 3490139) (lf 4093878293) (lf 4093878293)) (lf 66524816023607) (lf 6375989319) (lf 909383)) (node (node (lf 15235113123) (lf 1376296) (lf 15235113123) (lf 15235113123)) (lf 68723839311901) (lf 12617996333166656897094) (lf 139654017663182)) (node (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779568176) (lf 990912328639266970) (lf 141304359002305)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 1785946) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033746499) (lf 123709890977997)) (node (node (lf 963870386419851410) (lf 3522871) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282388627) (lf 58829040083011) (lf 141302345490653)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 12416622761) (lf 123709085573321) (lf 61030076801099)) (node (node (lf 810742502202319010) (lf 109963377180726) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100905971869) (lf 53332287332425) (lf 16577650871))) (node (node (node (lf 148439304618014) (lf 3211535) (lf 148439304618014) (lf 148439304618014)) (node (lf 3154468903) (lf 136355146301546) (lf 3154468903) (lf 3154468903)) (lf 46734143692867) (lf 1826911)) (node (node (lf 972878684649324680) (lf 3547567) (lf 972878684649324680) (lf 972878684649324680)) (lf 103915996881045) (lf 1053955576194228418) (lf 876643)) (node (node (lf 53330676293663) (lf 3539321) (lf 53330676293663) (lf 53330676293663)) (lf 11584834533905444192282) (lf 14698586323) (lf 59930565189677)) (node (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148511) (lf 136903762026697) (lf 1711436585126035516))) (node (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 125908377247941) (lf 123710025195735)) (node (node (lf 120409073868947) (lf 3391829) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 15906513101) (lf 7315693605)) (node (node (lf 3422871587) (lf 3539327) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 12544200349672429617172) (lf 1135037413930401964)) (node (node (lf 828759099802173604) (lf 138551351017536) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117023) (lf 122610379350219) (lf 141304358953199))) (node (node (node (lf 14295474325) (lf 3260715) (lf 14295474325) (lf 14295474325)) (lf 1466419) (lf 117661570228418) (lf 9371954918371161194702)) (node (node (lf 10537361557) (lf 3342687) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 14027448519) (lf 7449894951)) (node (node (lf 55528894275619) (lf 100067638165556) (lf 55528894275619) (lf 55528894275619)) (lf 95509714830349899919622172) (lf 12617996333166656798742) (lf 811091)) (node (node (lf 102816082649251) (lf 128657088397396) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744825) (lf 53332555817037) (lf 141304224751841)))) (node (node (node (node (lf 13423149193) (lf 3514795) (lf 13423149193) (lf 13423149193)) (node (lf 15906218155) (lf 125359358771296) (lf 15906218155) (lf 15906218155)) (lf 97322144410151951708749891) (lf 139103053766869)) (node (node (lf 12416458903) (lf 3440955) (lf 12416458903) (lf 12416458903)) (lf 1482805) (lf 12175328513094859710530) (lf 141302345474257)) (node (node (lf 10805829787) (lf 3391859) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 1728595) (lf 13355938164155175485482)) (node (node (lf 1026919682631073957) (lf 123157516910646) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808193998979228) (lf 119311441764553) (lf 141303956054201))) (node (node (node (lf 13825851550) (lf 3326223) (lf 13825851550) (lf 13825851550)) (node (lf 7449468967) (lf 2064508) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 53332690034719)) (node (node (lf 50031738724379) (lf 3342661) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 5436448837) (lf 7181459491)) (node (node (lf 12953329823) (lf 3391869) (lf 12953329823) (lf 12953329823)) (lf 103916399648923) (lf 14430134467) (lf 68726792429613)) (node (node (lf 100067236446375) (lf 136351925076026) (lf 100067236446375) (lf 100067236446375)) (lf 69823216672815) (lf 15101272265) (lf 141304224522429))) (node (node (node (lf 7748434236364146507923) (lf 3211553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 1026937276964864197) (lf 123710025162959)) (node (node (lf 981886983818403986) (lf 3539285) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076626847213796245654) (lf 8707854109071898132676) (lf 129757741859012)) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 990910679573217428) (lf 7449960495)) (node (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 121510733373595) (lf 140204310388927))) (node (node (node (lf 1237015) (lf 3440943) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 5436416071) (lf 9371954918370892693662)) (node (node (lf 12684894365) (lf 3490145) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 14966972619) (lf 827433)) (node (node (lf 55528894341157) (lf 116560312827956) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 8191327264458147414166) (lf 2023651)) (node (node (lf 837765199746654370) (lf 139652204838996) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728433) (lf 51133398294557) (lf 1157564759124410592)))) (node (node (node (node (lf 147339658756124) (lf 3227913) (lf 147339658756124) (lf 147339658756124)) (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 15235326147) (lf 139103322218709)) (node (node (lf 14564139159) (lf 3162431) (lf 14564139159) (lf 14564139159)) (lf 33538930286613) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 10671579287) (lf 3539315) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 5704933395) (lf 129207851638955)) (node (node (lf 2751782947) (lf 136351656640566) (lf 2751782947) (lf 2751782947)) (lf 35738356244511) (lf 136904298930391) (lf 136905708208312))) (node (node (node (lf 3422724115) (lf 3227925) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 117111478853827) (lf 69825498701903)) (node (node (lf 10404368998033204142098) (lf 3244363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 7315497029) (lf 15772442819)) (node (node (lf 123708011454621) (lf 3506557) (lf 123708011454621) (lf 123708011454621)) (lf 102816351084699) (lf 1744981) (lf 130307900350637)) (node (node (lf 2751782949) (lf 116561118134336) (lf 2751782949) (lf 2751782949)) (lf 106115691405495) (lf 1794139) (lf 139104060407996))) (node (node (node (lf 1243022086335799314) (lf 3359011) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 97318524526761) (lf 5839118407) (lf 140202833862815)) (node (node (lf 6241361947) (lf 3490135) (lf 6241361947) (lf 6241361947)) (lf 35737953558581) (lf 6376005711) (lf 129757741613220)) (node (node (lf 11476983971) (lf 119858042454056) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 1761367) (lf 8523735087)) (node (node (lf 58827831861283) (lf 1638472) (lf 58827831861283) (lf 58827831861283)) (lf 7084410014100092207262) (lf 120410684874907) (lf 1153061708313116862))) (node (node (node (lf 1252047977422446610) (lf 3375413) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 3959840803) (lf 972891882211819716) (lf 53332690018337)) (node (node (lf 14832607389) (lf 3457381) (lf 14832607389) (lf 14832607389)) (lf 12953526455) (lf 16040845519) (lf 8121000009)) (node (node (lf 125905424130211) (lf 125356405981236) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 9076798001593970114710) (lf 1859763)) (node (node (lf 3020251173) (lf 128657222615126) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 68725987057749) (lf 3162371))))) (node (node (node (node (node (lf 141841429446674) (lf 3260675) (lf 141841429446674) (lf 141841429446674)) (node (lf 4094009381) (lf 123159932829786) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 14429905047) (lf 3359031) (lf 14429905047) (lf 14429905047)) (lf 12148170899) (lf 1663051) (lf 12986944728738332016672)) (node (node (lf 6375612447) (lf 3457387) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 1513254010252525640) (lf 61030211084331)) (node (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 53332287348809) (lf 16712130743))) (node (node (node (lf 385055) (lf 3293453) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 8265136760400524181660)) (node (node (lf 828750302433935496) (lf 3408193) (lf 828750302433935496) (lf 828750302433935496)) (lf 11363464594523139899412) (lf 129207314800843) (lf 7181475939)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 6107586579) (lf 1071985919098699946)) (node (node (lf 3691372583) (lf 116560715481146) (lf 3691372583) (lf 3691372583)) (lf 69823350956079) (lf 123709622493385) (lf 208915598770268))) (node (node (node (lf 5570256915) (lf 3227927) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 117111747322053) (lf 69825364418639)) (node (node (lf 102815008776339) (lf 3342673) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835849238) (lf 15906480331) (lf 6778806309)) (node (node (lf 2885984291) (lf 3441023) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 12544200349672429731908) (lf 1135037413930598604)) (node (node (lf 97318121824421) (lf 128655746220096) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372703) (lf 12765570287955625000986) (lf 210015244501054))) (node (node (node (lf 99516339626131) (lf 3162411) (lf 99516339626131) (lf 99516339626131)) (lf 105564995961004) (lf 113263121064130) (lf 140202699612319)) (node (node (lf 6241361941) (lf 3277149) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 7449731143) (lf 909351)) (node (node (lf 8338730055520019054755) (lf 136350717116456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 103366625961301253300994070) (lf 139654017663150)) (node (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568160) (lf 999919527894007962) (lf 141304358969569)))) (node (node (node (node (lf 13020446866) (lf 3416479) (lf 13020446866) (lf 13020446866)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 5570617411) (lf 139103322218715)) (node (node (lf 10805764245) (lf 3178809) (lf 10805764245) (lf 10805764245)) (lf 12550824099) (lf 58829979623499) (lf 141302345490649)) (node (node (lf 4228112407) (lf 3342703) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 123709085556937) (lf 61030076801067)) (node (node (lf 1026915284316102818) (lf 116560447045686) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7084401006900703232156) (lf 66526963769429) (lf 2039929))) (node (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 138554169589866) (lf 4228243499) (lf 4228243499)) (lf 46734412128323) (lf 53332690034775)) (node (node (lf 972878685320429704) (lf 3457347) (lf 972878685320429704) (lf 972878685320429704)) (lf 846777897163571364) (lf 1679437) (lf 811075)) (node (node (lf 53330676293661) (lf 3187075) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559979) (lf 14295916739) (lf 68726792478797)) (node (node (lf 100617059360931) (lf 125356808634426) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 14564368585) (lf 1711436585126035516))) (node (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 954875284611965122) (lf 123710025195727)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (lf 7010591510958326464662) (lf 14832738501) (lf 13134568224772871192612)) (node (node (lf 6644097059) (lf 98967321215016) (lf 6644097059) (lf 6644097059)) (lf 35738222026797) (lf 119311307415701) (lf 1135037413527748780)) (node (node (lf 828755251310133384) (lf 139650862661696) (lf 828755251310133384) (lf 828755251310133384)) (lf 105015911309487) (lf 122610379350171) (lf 141304358953183))) (node (node (node (lf 14295670933) (lf 3309867) (lf 14295670933) (lf 14295670933)) (lf 3691421747) (lf 1646665) (lf 8265145767599913156766)) (node (node (lf 12684861595) (lf 3375457) (lf 12684861595) (lf 12684861595)) (lf 66524816023593) (lf 14966989007) (lf 1612349146315407398)) (node (node (lf 29140078370853) (lf 102266661453876) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 129204361715875) (lf 1736788) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 68725987057755) (lf 141304224751809)))) (node (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 14563942551) (lf 3506491) (lf 14563942551) (lf 14563942551)) (lf 33538930286643) (lf 113813212455107) (lf 141302345375905)) (node (node (lf 10805829783) (lf 3424627) (lf 10805829783) (lf 10805829783)) (lf 16711688377) (lf 5839167571) (lf 131407546245323)) (node (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 136903762043093) (lf 140754200477912))) (node (node (node (lf 1204243) (lf 3522835) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 2080894) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 50031738740763) (lf 3424585) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 6241787981) (lf 15772459235)) (node (node (lf 15100813471) (lf 3416479) (lf 15100813471) (lf 15100813471)) (lf 103916399583387) (lf 14430134419) (lf 13429720636300764741676)) (node (node (lf 100067236438178) (lf 138550948364346) (lf 100067236438178) (lf 100067236438178)) (lf 69823216672799) (lf 16711950553) (lf 140754468831452))) (node (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 1630279) (lf 140202833862871)) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (lf 9076653869361651826838) (lf 1695823) (lf 129757741858980)) (node (node (lf 11476967587) (lf 109962437656616) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 972894631594852500) (lf 69826438324303)) (node (node (lf 58827831877675) (lf 123158724870216) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866527) (lf 122610245066955) (lf 1153061708850118878))) (node (node (node (lf 47832446984211) (lf 3178801) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 5436416069) (lf 1843297)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (lf 12416639157) (lf 16040714443) (lf 991305)) (node (node (lf 10773348923201055662114) (lf 117659824472116) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665325) (lf 9076798002144061571222) (lf 2023635)) (node (node (lf 1053937981860438178) (lf 119861129461846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728417) (lf 68725718605901) (lf 1157564759124213952)))) (node (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 139653010145376) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 139103322218701)) (node (node (lf 12416458901) (lf 3277119) (lf 12416458901) (lf 12416458901)) (lf 31339638464533) (lf 129206375243971) (lf 9445746397716005126304)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 6107619411) (lf 1071986469458690250)) (node (node (lf 30239724216359) (lf 138550679928886) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 15101272279) (lf 1153058410315055288))) (node (node (node (lf 5570207763) (lf 3277077) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 125907571876035) (lf 69825498701855)) (node (node (lf 102815008792731) (lf 3260747) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 7315628109) (lf 15772442787)) (node (node (lf 15101075617) (lf 3539325) (lf 15101075617) (lf 15101075617)) (lf 7010609527555859234970) (lf 48933972369429) (lf 139104127639757)) (node (node (lf 3288670245) (lf 117660629778496) (lf 3288670245) (lf 3288670245)) (lf 106115691405487) (lf 52233044189211) (lf 2089087))) (node (node (node (lf 1243039678521843730) (lf 3457315) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 106114751783085) (lf 113812943986883) (lf 122610245099727)) (node (node (lf 2214830101) (lf 3359067) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 7449747535) (lf 909411)) (node (node (lf 12013854883) (lf 123156577386536) (lf 12013854883) (lf 12013854883)) (lf 35738221977629) (lf 52232775720983) (lf 13503584176538449985582)) (node (node (lf 10994520702001000833058) (lf 136352864600136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751483038) (lf 999920078253867210) (lf 1148553160883421374))) (node (node (node (lf 12282159251) (lf 3391797) (lf 12282159251) (lf 12282159251)) (lf 3959840787) (lf 936859236700815496) (lf 53332555800609)) (node (node (lf 8117414157133615939732) (lf 3359079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184567) (lf 8781650092566125297862) (lf 8120999977)) (node (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 1777753) (lf 1728691)) (node (node (lf 4094009387) (lf 1753174) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545760) (lf 53332555767837) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a453f833d0bcd301e35b8a44980b1e242bb4c03860a1e7258ac7831629300639486d697ff0d5c3d54bfd87a61f625fdc78317f316c43cb4bf785fa100a576c78515d92f9e3c28be697eb0a0c1a14bf380de02c25f8cb650f552fbe3d38b650f852fb657988f097d709bc1504be9872e1f625f3c5970f2d2f963b5871e97c71e145f0c5a10f392f7e1d28b5d17bb0b045edc9471117249c4454901924e2402407c80f0a912f6604380ae97af002400586c097ab236449b891497a7145c22c84350aca2a342a34bd186961eaa5abcb5717812f3e3c187e10f2d2c8e3c38b22979b235c4904bcb886a151a5e4c5170a8d2f1e3178680978b14ec0674bc3861e1e625e0c5170a912efe30787ba95c712b42f34ac9873e2b8a455c7891591205e40b88aa977b18e43e14bbb8a2e17f42a48b310f592ee61798404976f14843fe4bb587320b0a5d9c51b0a3a29f25d8c72b0f512ebe0d182c4900324c44004a81950200b25d6c26f05852eae1758271069a0a8240fc81f00392ea61b082eb0fff1eac57a87908ffb1ffc3fe4ba788b215925d2c72b0f4d2e8e1b087aa95f314cc57c4ba1808e02f20ebc1d703ba171c2e280b501722e7e249848f14f922e649788b8973b10642618452928314b42f048198f5624cc40c894114e52b6e1c48ada9737133426486d497330bec1684b97972e187c3a187b6972f2bdc5cb413d827a188434e4b978f6e1ee43108ada972b1f5c3ed83cd15452e4e267844e9723133c2294b8f92ca1bec4ee4b87970e288a5c6cb890e861d14545802517170e243dd4b898f6e1ee41c38a8a970f27743808964970b14cc2f385df0afa013c30d80ce9517186c5454b8387921f6a5c0c313027e02ba5bfc77b0aad2ba62cc8ae896fb0bac3c84b7b843e00925bcc1a9039d2dde0d582d496eb1ca436a4b73875e2ca25b8cad512452dbe10e802496db0e943e24b6b86221e6a5b4c3110f312d9e3d38b65959624ca5b1c7850b4a1e5a5b0c63916b92d4e3c28b5296bf0d845634b5d874a1f1a5adc63916522d6655f856491b7249c46d4b57951a159246bc94311ad2d563c2831116a716943ce489f805a0ee4418890d113d2d4635b8780963b210c497885289bb137458e48e9925e23a241ac28306de0aba406c02d101a20d25a7c35706512d363c3879c96970bfc5974b498a3e18bc2e34b4785fe1e6a58dc53316352d1620b846696870dec3de4b41819a0d2259fc3850f752cf63ad87c296770c0c3ce4b398afe1e7259bca650f552cd62bf8ad29667112c36a4adf8f160f2456f4a6594ca2202598ca65119d2cbe3c38798965b0ef45814b2b85120f4c1a14b298c721f1a593c7870f2d2c9656588ee91a7092401a481591a61eac40a893c96470be43cd4b218c7a2c7e3438b1d89be1f0a43fc93710fd2c6e326857695cf1e145734aab8f0a2aaa492c44b0db122963a986ee910f221c4a188a490232044492484b925e212a58cc925124e22a258bc7850f2d2c562bf87969627049c1f04b118f8e13a43e24b0f805a02f4416884d92622132586c28906ea0d0a585c5ad0f392c1e583887c9613159427387c2960f20644a087c6960b0dec1a14b0385120b4a580c78705f21e6257fc1890dad2bf63c3828105f20b4a432c3510f55204e409886495f71dcc43e894312252be632f84a70bcd2bde3a2802495eb248c579c93712692bc63c2859d15df1fcc3cb4aed8b2e1e6a575c7e90f312ba6295857895cf16843cb4ae594f221f2571c6330f8d2b86316857695bf0a0417982d2919b2b741504885902e2212407c80f11992b7643f880f901e248c3c84adb870e009256ccacd0f212b5e40a88d295ab24dc4664ad3861e1e72568c307159f06240e64acd92422b2e4a18940959319842be4ac78bde1eaa562c327112320644484ac38fca1eda560c7390f712afe46d8927128d2af635687729577147c320845d0ac92ae6140878705f20b5255bc7e5070a1ee255ac85110db24344364ab384e20d5c15048ff928623fa558c4cf00492abe15a8aad87060e040124a9d898a2a72555c52b0b2e15da554c6d90dae13442274aa389f62a8a553c1f30e4d2a96353872b0e212a8e1268034954307b41a44a9f898e179254ec4c70f6d0cd63bf83350bc12a6e35d8780953301e403b8a6a920724444814a9780ae152254ac78907ae19ac3ef4a93819a178247ec81311f92a460d182c0951b2a3446b4a8f88b2275a546c819119529ee003817514f52a2e30c802495130dfc53b4a878e421c9c1108a85898e0092541c24902cd2a064168803803a200c41047fd8ffa001a53fc6bd09521c9253ec00714f700743fe892f103d29e64a1888694ef1d0439f802494eb129c33285de94e70ebc3e24a7186c21ea2537c45f094610a2536c6f1142929ae0d281a714d3001c0168801126220b2533c82d00592996408893894c71e44530c2e51391297e18080ae94bb021c2bc4a5b80d2155a52cc17b0565295e17287909497292c5244a5185d6262a525ca4b14a2062452ac98b14a70bbc4a84a5194960b9c172818912a9293e2bf8a410aa6112c526ca4d13f2164c4e94a4d8b12162c4eb4a4b85b60abc524ca4713160bac4b64a4785c20b944b84a4594661bc45114a4393f6162450a4a419482290c4f2858913d1290e2c7858513f129064f88a010b02286a51fc0ed0049) (ReplayFast.packedGroup 6 0x1714273868108261c3425888bb94ce22ec24a4d138a3e15a2688c683164217ec5404d0f9a1e0bbc175894e9a1f255417689709a1b343417382ed12d934364a782e112a123de1a688f69a17342c6868a070c8627e2686c6330c7227da685ca1f140a18bc5094d0984ee0b02683ca1b0bde283a682c6690cd600d2277c4ef09f2120a681c00f084615e2680c1f30e91290e3c88a430dfe257c2c4895a99ff1ddc2a884190bc933f64af859312ad33ee4c68cdd134933e650f85ef142533de51486ff12d533d6123824b02cd33ce4ce89b519ba28ea678c03309ea1c9c47281f499d713e427a842898eb31d46754cef873e0ebc4c54c758f8e337463a4ced8242033a675c9a316ba2622674ca2b0e56288a673c6b71222250a66ec3af0f8d314e017876a97a713f43b58bbb805e19d25cbc6bf0ce30a143c0466d8ce200c43364b0d8d7a1e024a1c52d0d6e111425485590e3e23942f2873b147d24de4cb891712d924c635e86bf001d24be2ab80fb0aa524463098910924f0224169491f8832110448d406980120a1c034491d92f625dc2c4898292371c7c472874e92332674007815d05a123860ab88e0922f05cc5594913860a265a488c5cd0c2e2394012406980d2243615982b1043a063a47bc27105d205cc15048eb895210a2472c71f042a1c9a470c2110319221e44383e491bf16045dd48dd8fe22e5a464c58317a5228e1de8b0c847708ec66e401d91460072003c8a3000d216e451885a9083228c420402d91d600b2404c8eb101121664758858904b2434412480b921a202a403c90d100d231648688c4917f243445f487b921a21ea402c91f1009218e48f8862908f247c423483d923e20f240ec91f103922ee49888ba90d324c4434483b926220ea44ec92f1139219e4978866908724bc421485d924e2172457c93718a522b649b88e0912724dc4494837928620da414c943105122664a188de841b22b41064049915a012243ac8ad113121ce47b88e490e323dc46e441592221052418c9111061054e48881528ee724743b9485f92361dca42ec9170ee520de4898772906724643b94529919214a220ac8af082908e643a8238841b21cc106483190e208320a9c85f02a520a642e8152809320dc024402d906600b2412c83100590076414801c9047208c00e480b904a0072003c80b000d20264048006900f201c0034805900a001a553c6bf154d2b8e29d8ae2981714ec6054a4f8f1e293a665c6b71995229635688a499cb0c646514c998632326262dc2fd18b52c161418b04827b1fc409e4ce38b122df264ec21119393386185883499130c1c6444c0d8f16303261fc4c3187d337e0bd818503ed3376107826699b703f431580230729336600980ae957b04fc34f4915926e245455e4cd7894e1c7a66ac4a709fd241e4888906926b24d43c84cd381ee189a668c013016132f638c85e49103249c4404905926e2412416c0eb07fd20866608757005a20b44988821197a1cc4397801c999f10fc2144ccd88921b72665c73b0e3e130c36a4935926a248a664c1210685331e0f58340905720ac0164cc5842a07da661c7890cae1f6a660c603197f0da43d54cbd8f521e9c1b483670c02007265dc237046a0b0265cc3b7196f18fc3e34cb581ce0a8a413c01d11d6209a659c0fb0d3532c62f789e6995f1eac656caf311b1200640080069167247c4594cab83e20d02654c34b0681329e02b82a2994b0dd43dc4ca38b721e82650c5b90f3d327e02680ed00e532760ab81929937004c053415f82be05741a04c99802616e40574c978bde1e9a64ac5b90f39324e0cb81cc926b24dc49a87a8992318cc647c7530f8532360f983408aeb1ddc2ba4c8b887e1b52644c1891069321e2308572990b19843ef4c838a661e02640c01303a131fe3f9879e98fb021c5964c7b8a3e279a543c4490da91d261a4834101de2a1a3a3c74700461d2263cc277075e0ca263bca730f8a31d61cf898a98e7008400f874a98e314b430a87bb128231be2ef822101de0b5e54e8024859f0b5c3bc82ce98db24e447986030f5603843414c6b876e192632487c698d31894311802498cf187c310802498cb18dc34384db0ac9318e1f983eb05a131860108023071d317e09383de98bb16045e44c5b878e020c1694c5993620d444e34c5785c609dc62ac3990581314e48a877288e711cc238868098a310d44ea4c4f82fa1b5a5e5c9a7134a26b44d5858d0a322f2a626c3db0fb5312e18c8798989309c41378988988f14ac2cb8554988b0f6c33587da98871bcc4e944258bc2178c21284ac988303bc2f2482b925e20aa61fc419095930f650785ad13a92f563b98bd50ac930ee3ef87d707861fea61cc02d00f620c44868848986f09c41504c278e72309a61ac7e10f061f5a619cb310a8d233e49388ce98630a243c048fb924e23ea617c8db0ac930b63f4879a98530e94614471d8e3a179a614c26f17460b7461448b7924e22da615c0870aed30a649c888b05852236456888c984f1adc36a4ae38016013c5714c258e3a0d22611c189039530861408780983f0c4c1fd4c1d8f061e5a60dc39705a12dc65b8854698331e242b94c17850e1e0260ac39f0f89304e3c487d698230b0c54c82c0905f20bc0164c0f964a1a0a606c7e5170523d647b88f49817002c0668ae2981305a436c433d8efe)) (q (ReplayFast.packedGroup 6 0x9f419083231002201453388bd1046125412981710e5925ce2a3843512e633de2dc879699a717ac28b878304e234dc35288af10be2f5444488f115ae1a0426d85170a8e10d421889570b721e6c16d83051822254247ec517072e28744af897b02e609c4698888911b21594352885f10661dcc56b887311fa221447b8545138617141e4840d18a3265416f82c1033634722a2c5e90f6e1eec394834b0d9e151415348319a1620c46288cf70f8e251c4a288111a323564669851f1aa9334e5008cd312b535665128cd312c1355637a86a5129e353e13888ae9a3325745078cd39a32290a418cd0b135a269c4dc89af12de26ac4d485eb0b021f1c4188519128e2b5445688db18ba2f042e3843100b601646a74c519a1631444fa89eb13ce27944ba87c70a3e334a69ecd3d128d31466858c5113f628144fb89770f8e14646694d43862e1e6a628c5171a86284c5038a0912ba25e450887c70b0205cc5838271128e251469289c1119e217416d82df0d4e264c50587871a661e6c2f485b918a2151a6a1c5171a8628544be8a290bd6160413887c7128e25144a588cf11b6217445688f50a8e2f042b284110b8a1a04259847100b235426a1c5171aaa16044af8d4312f535566aa8d578dea253a6aacd550f8e287c69b896a9aab145c669cd3112892aee55d8cd31aa71e0c3ed4cd39a16334c4d689a7137226bc4b789ab135217ac28c858110622b5445685471782171c2e2843100b601646a7887111ae252c47787c70f861a0c08284e3046e346c05d4d4f8ad21a9408488af017609cc6a5c805109d20c64d389ad0b0226ac28c85eb11b223c44a285650ad21a0434187c70f86136c0818237101a209446388510ace171c47188cf1796151c23784370a0d159e081804101b202ea0edc0b5016e236447886810d0604ac25884d902622c7442988550ace0ffc20188b91056200c206834b04a212540ed872d8e5a20c2697c3050f31334e6698d21929e1bd44be4cd384e2342c69789f513d625644f389e513e62c1c28f89bd19a615fc18b879b0f0e35044c74cd393ce147c6908cd29a671edc3dd838914ed334e4f3851f11b225142b2856919ba115c03a8cd3131d34be1388d0b1a5e285451489fb141217ac28f85811a662b5445688af0a8e2f042e385c50816016405b84b31a9e352c6a8c43911621ac43fe4d4f90e2235c4a588ef0f8e35361d8839f1a3d352e2b2856909c211c434088ef15961f1c66e8d49876230e26a3c847105d34ce4a287c719ba0e7c4cb8b4b138934be1388d0b1a5e1464699896b1a42257c4ad85810bd6146446c88f1128a15a434187c719ba01d4095839f12a225543c382ff08060b3c169823d1a8b0a2c0d84d338a3209c46858d330afe350c5028b07137e0c5c3cd87871a8226426a1c57f04e2160450f8b0713860c5c3cd8787132a35063528d3f99ba34ee45789449a6714646858d331a6e287c50e8b07138634c446c89450aca15a466e845700ea2654669c78705fe0b4c3be877f05160a340078d3b15b61eec66983fe9a772a7421484d1099e1eda68ec271054a30dc02d805906960d4c40287bb104617a468e4d378a3209c42f58d3711b223c42b486810d06040c69d82df05d22c742e388e31a7b1a9442e4b1d820602d405c8131163a01ea69dc6a502e61464138885d0ee6238c44285c70b8a23dc61b80b509620d4c69cc1311016215a69bc5191a6122fe0988495117e215a699c519140a27e45838d3111e225143e383b30762347a698c2711a4134be6858a13140e25744fb8d2f05b60b7c59789929a5f2c1c4e0851702e61604692894519ba2d2c4c94d2584e22b5443f88af054a30dc35486ab00b601641a987fd103e17ec68ec4370a8d2aee55d89671a2b1bd45124abb9a2a29046928d1d157627ac4ac89e713ca25d4695c2ed0a3e345e1388d3095772aec68b894e957709c469585191a5e2aec4af8a1505da34c255dc51904e217ac699896105da1e44491892112562b5445688af11ae23d435886ad0d5e2f042a385c515761a0402c84b51a6b125440288bc9a6709c43ed878b1a1a34c63c88d21124534be4fd8d2d8dfe256a692cd151a4e34944d689ab0c5e26a2692cd251a5134ae50486ff12b934a64bd89790c5e25da692c2711a4a248c5218d0d1a1e0bb460689689a4f27a44f3862f13c934966928519115e1a9450a862f13f5349650489f70a2e348635288ae9a2b33dc6858d1499ef33dc51d4d15948234544f88a1b12ce289450789b51402260c2f5851904e22c1c6908947128a252c467885d115a23d42a486a90d56171c341803b01b61ff405b8d2390a604c2690cb0704e214642f587c70f860ecc1d88d1f11e623c446788db10ba22b42a485650d521aac2e3803b09ce29a268fc5190bd61a0434184dd104a215c09880d901be171c2a488cf11c52c1e1cf8b0711ed345668a8d1d92a61bfc4d74d1b909a299a68acd1512ca34661768d178dfe25f268ac791124624844958ad5115a235c56588f50f8e1f0c1d983b11a2e09c468a895f12c225644ad895d0a3e15942f585c50ad222bc27385470a92102401c86ab14d1345e4ba897b12f225dc2f585190aca152434185c709ce037c01d8a671076017268ac79112422b2c3e383b107661f0c49588f511ae248c45682710dfe27ac50a89fb1412147c2b285eb115e) (ReplayFast.packedGroup 6 0x20bc05c880490630bb43e1876d0b121e4449088d70dd61592336c2710cda257c4b3895d0b12147c5ea88af128a1b943e1466d84e2067c457851f140e283c2c482ed0f22248456587c70f860e7c4e083230ea6282a0cfc9450f8e0e7c37c819993561f0a0a9cd0b0cda0c6c0a98199144e25844be8a2913f62824138851f033e28944188947129a2204445885d102e25cc4e2839f05d20d3461b83e5037616c4160899712261e1c3cd4973864623e63568a2090631f1c3e1839f138a0c8c2b3c7531441067e4fd851f04e228544b0853d0b1225cc4918921125621fc45688af11ae2b2c47a85650ad21f1c3e184e70822043c1d8839f105e271447c832302d62884402870d0acd0666336831b02a614f46858199033e284450e89851472280c4b48a3d0a3e16244b98173160e20c20cfc19f1a5a28020cfccd31a161a940cf82710a3e20dc4908a43147625cc4b54a4394862aee3788966948709c428f88af128a1f1c1cf87c3106e24844b989ab93961d4c0cd497385da290a418c923124224ac43f88ad11ae2b2c47a85650ad223e43e3419b864628b20ccc53d1a1606645028a0312b627dc4bb8b0702e609c44df832313fa1a9c64789471102222c42e85270a4a20c40cd899090632d2c4df41998a7a0664509895d12f22844583817304e227041918a0b0d4e323c4a388811116217429085230bda264c0cdc3af05be0b0461b82a503360d54396c05f100e20fa2f6cb4b1381066628f81990afe17b44c28a3d04e22c9c6a0899e8bdb15fc28f85ed0d4a2c9c4c3896d0a8a09dc69d45ed8afe147c138872d0bda25aa396c271106221cc4e788f70e5a21f2439c3170f4120c613885ed964e34f42a2c7c70f861d4c41841998a3e15140cc8d57072e147c13886a5115e25143e3840d8dea25aa11cc7870b620c143cd41998332355a0edc0b914f906664b282710a3e076c2f68199147a34f4594419984e2147c352883710be22bc42e8bd511de21f443888731112251444a86810d0623dc2b485c70b8a1f1c26d84b10256040c4e780b50172103446281d7064e0d2c1a983ff0802207c16d82ff04a220ac3fe89a11976066411c45ed84e2147c29e86a5106e217c457887d10e225142b487c70bd920ce400884500f50c7e2d88d4283b705cc138851f0a7a1a9441b885f115e20cc5ea88ef10fa21c4439894511ee15a447c89cf0bda23dc0b9851f0b8e171418f8c3705b60b7c0ed45ed91ee273c0b982710be217b45a589a105be01dc61b82a500be0d4c4a9c83d104523e608783b10f86139c412882b107e215c47c85c70d0602d409848f984e217c42f6881f06a60a9c01c805e918b28c419189ce91631e1c17f85b10f3520c61d78cef064626622b3c0410b95151650f8a1d12be25ec583827113860c8c50b86a7115e2f544a2854519ba26522a2c78705fe1e6c2d68a8e864734cc312862302e329dc56d87b882a72aec1cb883102a6254c4d7896f02e21bfc4da432185b61e6a0b8c6a50f0626b44d389ab0a3217ac0b88ad5115e2f2c6248305194105c63528783135626b44d4862f134e160428c85eb11b223c42b285690d021a0c0b88d2f189105c626d89a7135614644d685eb106e217c46588731796151c2e3846f086e159c42888c50a0d054e0a98d2706460c845208170833f067c4ae41719a5205c450389f70a2e25ca0b8c51902e218bc50088b112b50c8e50a89fb0c5e2822190c7831a5209c41cb8b150642256c4fb89f90a320c8a190c271072e145c2a2862f12ba28440b983208a8b09c41cb8a1d12be34c40b988890d4a20dc47c88cb10fa23dc2a289c30a8e0f242188c50833f1bfc507415382a629040cf89eb144a258450a897d13f6282468bc2ed04e2145c2f58791124624844958ad5115e235c270c8f50aca23f4340419f9482067c4ac89e713ca25d469589f0833f067c500895b13ee25dc4fc82ed02e61464270419f8a2e05c40cf8cd3929e1bfc4c1419f8a2e067c4b9c95d141e22c60b982ed09c31e446928922833f09c428b85eb1a6e259c352883710be23bc490887110e61a0c6718a430ad2171c1708b1c82e3257c50d897b05da345a0a9cb1502e227ac4b08a1512fa27ec50485eb04e2145c0a98ad5115a22bc2a485470b8a104c02c84b3033e159446b88ef0d0213644b941d98872001c45a419f8bd6151c259854900b2104c270897282a7145c13885eb11b223c42b285690d021a0c26d810319a620dc42f8833119621cc2a485470b8a01642038471096a10e44588843117220ac3fe807b092a067c0b581d902a5334e2f5868109b6104447e88cb1132171c2e280b9096225ce35886ad1a6923f620885490a8e016423884b51aa105c61cb817112b2279c4f289750a3e09c43528837115e21f444488f7137a0f244c788bd85be2a420b8c783072e05c44ad89f712ee27e428c8271064717ac69888890646232c396c6a5106d0c8e2a3843513a616e43cd82db060a2a444c84171872e145c0b8895d12f228440b9827106431a9441b877311f2232c43e88f70a8a27042a383c90862264c16f8d1d0336223416041718a2e1e0c1cb88fd0bd6334c4a786a502e22b5445688af0a92151c2e3827d04fe10c405a87fd107201720b8c5eb0a2e236447885650ad21a0434184db020625cc46588d115ae22642e385c5016a02e420684b110be))) (q (q (ReplayFast.packedGroup 6 0x1b6a106c413128a22b44a681d70d6a123c248870910021ff440f8a6706a605bc129820c800f104c58386a70d5620040038855118204c434284b109b21252693c51b0a3a1ff268ec5a51a331e6c59383170646262a68bc5a50f3531463c285a51a852aee65088af0a4f149c40241998332054c628896117ce2aea52ec78d14b931460cc81530df22f9c68a419983322862208c52b0b3230aa0ccc19908223144319895d19a71be45074c5188223142650c6b303431494457419d83420674534419988220664628ca3b0df225aa0ccc41102a606645e5c9690df228e20ccc9810332251c4a68881102e290c4b38bcb13960e7c1a682e9187b0f940df8c3697972f2c5fcc6fb13bd2f2e295844b0b2a154c58ac62318d22b6c3a287b894871be44b249db8a0a1a024bcc6d90daa087c0c648bd810e0b4a370c35302de0a82208cbe702a506663e387c3073e1b820a9cd0b02a61b0c0cc841113e6284450e8985140625a451e85eb0b0209c427087c719ba0ecc1d8839f133e27345a58a3905da1e4449588f51a3d13862c08517128e252c46788db09c22172438cb4b139910463618d0b082229044388a3b143e25ac50289f51426345c4c3487188222904685887113ca28044ad89f712ee27e428c85eb05da1e444918921125622b456588f50b8e1f1c05b8d4c90e310445208d0b117a21c44ba894f12f6260c4bc897f0a2e17ac6478947128a252c46d8811115a23d42b487910b8e1a0c17382ef163921c66858411117a276c138851f1062258c37c8a2c90930bb43c848418d6e1ce438f87b70f722a7443844119a16104450f8a0513ea284c4c385810bd6145c13888bd14621ab45ea88af106e115c22c88f11196278c34085470a0210ac238c5b908f91046685841113ca27dc4bb851904e222f441889fc88231b0c68588bd082225fc4ba897b12f2145c2c085eb1092251c4a2894b119e236c45688f50a92151c2b285690b8a171c3408039080e123c05a84710872017442088b490931f1c66e839f12da2d2c4b84411917a342c13888491486145c2c084109487279c4f6851f1061212645e8d0b1092276a510c7c719ba0e7c505c9951696270a4edc27113ce282c28b8830909309c445e8d0b0a3e20c4424896313b60c8c4cc89d58f0e33da45ec6b70e721edc3dc86d5099e21c607e86269093147c13884590aca2f54438894b0dbe1f0a396c8071091067e0cf89e90b06275a0cfc5810b0e27420ccc1531a1606640cf898512d228f42e5c2390a8b267c191ccdd075e0b7c0d18544833f342c0cf8a1f12d628145098987064615fc2c385cb13c50c8e138851f0646273c1a682e90e5a28c43568bd5106e116443e89e3054616b422580570f2e1ddc2ab472d8d6e1ce436b87b70f72087463443238b6221ca0cfcd0b033e253c4bd8979064625da2a2cbdb1a110c8e28f832312e20e7c594894711162fe43c3896d034609dc17182c086470c8c4bf8b4b12da09dc418419f833e2862208c831142d067e1388d0b082215fc2a2895b033e251c4a688811116205c39689bf073e0d3417483e5186e06ec510472d8afe1e845a582db13220ebc54845458afe161c2a289d50b97112c3cb87750eee1b6436a892f0e862dea2a2c2710a7a147c4398545073e0d345948947128a2534440885d1126205c193832902a202d405c87a105b60f94151822703f6172a2a2c271164e15144a3888b12aa33bc45e898a882309c4685841112b6067c4a3894d1102222c40b872d137e0e7c174834d07ca30dc0dd85b114430b04504cb2713211cb64458271169626441d788bc882309c429e841112ba1cb44e0839f05d20d345948947128a25344408893102e26ae151832907ce036401d810112e702f402f883d109d1cb61918a0b191e251c480872c92270ebc161472d92ba1e3c39688a503461bec4c98c3d118b0bfc3d0472d8f1e116461e8872882309c429e851f0e5a23144aa839f069a2ca44a389451102236c42e88930aca15a419383290822054405b80b501721ff440388391092017c03d82dd05452316191896310631ab43a988af128a1f0a396c51f04e214f4418839f05d20d345948947128a220446d885d112630dc15185650ad20ca40b58039082202d4396483190621a8c46286ad1061231637d88c51376271c22587390da9231646285ad10e5231619189da9063147c13888af128a1f0c370c75314560c8c4e4419982a6342c0cc8a11143a261451c8a0312d228f428f827105da16243c88923124222bc5658830833326046858271033228ec50f896b140a284c17685890a3e1e44491892110fe22bc46b86a30aca1b845d581690d5a28c439c84590db61d5e22589e28dc3147c138896b05da287c2c48791124622bc35688c483330664500866d8df2256a0cfc7c70f860e7c4df832303371d4c4fe41999a1619b43b6819912be259c2c4819b128e236c370856483371f1c1cf895506461ab44b141999a1619b40cc8947102228640cd819f141d066e4a388110336067e17685890f21066e4a68817033e224c43f82710a7a066c1cf82e9069a0a8c1948327186e0f9405a80b9028e05bc12a85cb80be20e443387fd0d6607820cdc9cb0d5a066a0ccc19f115a1f1c1cf81990b96270419186ad1415172e3e3839f07620ecc3e1876d1062270c1918a170d661ad438687570b96) (ReplayFast.packedGroup 6 0x34dc1cf87c51ab60e7c1a681bd005635840e18c37110a21fc49688a707ce19f423d41c38b7a06f40158d610c7e18f431c839f1a6e1f142a1816f02d218b43db85e90385150e1a682710a8621f453c88910586351c02083288a8709c468d82a300b2351c2a188889a8f0b0c65d8d4700f9070e29e81c30afe29042c78533116f2674420c78d1855070e4208885125a1e440e1899c908309c41cf834d0b7a346c1518059038626743c889230a87224c1948d17064d070e0e18885125a11ee3c88a32838705ac1a6839f04e216f468d82a300b2070c44a8329064e02f4118885110da1d4c0f041c382e6233c45b88110f22289450085330f1a021c2be857708ae168c4ef81c310ba151c351842b0db5070e42085430a0a070c23d4d619a6e1f1c1d983b1073e272c2c78791124624ac43f88f51a36123c688cd110262214c42a882b11ee357626e86809a6f251c4088d37139635462c787909a6f251c440894d102e0e7c1a68c3c979735040f0402b84e216f44b389550b1e0e7c1a6802b0f221f143e389230c7e18f443f88931a360a8c194832700b2345a0dec965037a0b6c16f82e91796259416f8d5c97972cbc4c541bd837a2f2c5c48d5f1aa12f2e4b281bd179618b431c8d371ab71bd42b34d3786361ee43db8c610c360e3c3a88d36979725945e58d5b128e35566aa87c69abf1bd44b24d5b910230dc1a689c8979705cc6ad8bcb02e6357c31686391ac2159e2b387390e8a2a2c63785330335159e4fd853318de186c2b34d6186361ee43db8c610c360e3c31c862d0f6e186c3a8831b1a6d2ad605e8ab503c134de69b89fe9abf0c6c6978c74979705cc6ad8bcb0766357a6adcb891aa3358c5c6856794ee159a5e5c5bd1ab506f64b281bd0c722f2c6a88a731aba35926a8c947110230dc1a689c90dea35825e5c1bd0c7225940b98bcb14e635446b2c7c5073e356463b4bcb92ca05cc0de86390c7a18fc6b08bca9ac7186c5c54d61971a27ec5738b869aab0e7c4e44bcb928e220468d85bd179627220dec96504e21f0c4a3894d1102205c6aa83b31a6206f461b834b0f7617a44e486f509c22e3462889fa837b0ecc3e18d5f02e61f0c4a3888b0379357e4a688171a6227226aec6f51aa32d2c6a84d5b928e2514449894d102e095c4e44d59937e355e2d28b269aab16f44b287c3128e2514449894d102e095c4e48b8d170e0c5c65141bd837a2d2c6848d51971a265a6a6c5a10909095e4408d1b04e20e7c1a683e5186e0a8c194832704aa095c0b58059017a350e427885110da07846a088049a5f1e1c6974d418a3634f6359885c9a6f1e1429985a50aee15cc0428081019e179c279841f095a003c695ca770d7e07a4390402b929a205c4a28893128e22041a6839f0b7a30dc6988d2b005534d628b85689a630d3409683e69a5b16e45c34d2b86a609c40ba81fd12c20c9c5c6839f12a900ae4a388811a36253440b8945112609c41cf834d17960f9419482a3005621ee01d80bd10a221ec12c4d1b84e20d54604c05b05452f2e4a68817128a224c4a3888104e20e7c1a68329064e0a8c1f2803b017a089c68d45cb800e172c6048bca9a530a8c06d83289a4b213443481e1065600ec05e4c718d6e1cf436d4c09863631c44b589f5147614b430a87bb0f6e31bc11086ff14522e3439c8c09071d31c663889f11a3f1be44ac4c7192ca31c468ec2ed05d2272c68acb8d1a2931c64b286150f6e347468f862d18e1347e4b287c7073e272451986ff171a288a68ec6150f760d2c29682710b7a251c4d588811882272c61b8b8d02e628925d9c38915b62a7426885e517661562620c88110220a8c3c880570afe15522e5c007188227cc51e85cb0c722f9c50145cb92d2172c4f94545969615124d5c94d102e25144498947110209c41cf834d1355310662089ee9a2f08c45874c6f8f761edc63785e099e700ec4b941719a66186430d817099db29dc3dc4c41863622e630a87bb0f6e08842968c7111721ce43a18025181303bc07c85e50ab213d461f415382a60ca245cc6150f761edc110852d18e222e407c8025153a17945d9c04d19d922e6110852d0c2a15542ac85ad09a2114401284191881001e00389808967230c2834007800e28620ccc6f912bd054e43a894c800f09c40cc8153000e25ac51e89f5142614642f58b6314760bb42c78791124624ac56a887f115a22bc47a85490a8e1b84351805b00b2102c2598635117228a45728bab186e0d2c5608a310d6a201c3fe8857103e04c425a868895cb10ac60448b982e63492259c40b0b8a1a0425984d9103e22e43fe86b50929001e0cc815312ca290c00348f78bfe17ec40146e185da123e13886e0800f001c5b18a38800f001c247863316c6283a420c16b02de2eca339cae511ed123e3e38cdd073e123c507899313821e1417f8d16891f1f0c3a887c7073e0ec41d9839704e20c6c24789f119e6272c28c85eb0f1a021c17e82d3059e1dfc145828d001e12442bf85a31a3e277c47988f1119e217445685470b8a10d43868a25108228b2248c5790aee1194339802f0361123e3e3839f0f0a3472129c9bd041b2d2c4c74007929623d44a288ad128e09c418d8b6313e2283c28c85eb0c6621742e385c50d4602d405c80b7090e001c512820d145a210439c87b90f6e1c9407e8213048e189c0fa84cf02ae)) (q (ReplayFast.packedGroup 6 0x1c0ce81bd14312b1613889391266220442e889106520c9c0a8870f03c2005c0b780bd00b20a9a190c27106ae2094415885106422ffc3d486050c0e207c436c48f04022b1443e432184e224e4499888111222fe419441bd8b7a09c41ab85fd17fe24e4499888111222b2c19483270f8a1f1c59482310c5a18fc31e81bd16b215fc436895b104a1e14428832117f121b649c85bd06ae21b416f82e915c2262c688c861137d21b6118888104e230dc24782a317f205ac29f885110ba21b4615c70f03c12d662fe8bff12662b2c3e3863d0c7e1f141ab827111220c9c11883291272220446785bd141620945338851017a016c1538549028e159a45bc05b054d21863c385330b4a30aa0dec63d0c7e18b42fe8bff1272204444088cf0b7a09c41ab88b712ce20ac533858f1aa221844268a0b1a1a02f40de801700b61b0c153814702ed22de2fe8bff1272220429e85bd06ae2d642bf8a410b1e14cc533884d17f20b7c45b4bf984e2346c151805901792d662fe8bff12722204467827106ae299c4268a0b017a016c584c2a70a9205ac2b34a0b8a3a01642a4488f8bfa2ffc49c88cf127a23d44998acb110209c41ab8c371a36123c151816b00b210ba0cec007075e0e7c0ce888f14151e7e2bf879e9473191c58448f78c8e2d6459e488f873e0ec41d783b306ae17f45ff8939126624f4467888111b62b2c47a8a3912a223dc5d9878f10520bc6415888f05e123de1cf8955075e25441d883b304e230dc68d82a300b223dc5d9c57f164d23de56588f702da05d42174a39947234bc6774a39875e28e42c08ae18afe255a51cc5fd17fe0d5c4998acb127a23d4414893911b6220446783af04e223dc0b98701054e016451c86390a2e095c2b44a3998a2255c2dc89d291ef23dc31c85170d02159447e88369413255c6ac8cee92af314450448f7969631444c8419d873e0ec41d783b3072e1e8c18d819d12be259c4a889550bfa163c5ff8939126624f44088acb11ea1e4416d84df0c5a18e44ad85330f1a021c2bb85a30dee255a0cec19d143121c60f0832a833b0e7c1d883af07660e5c3d1831b0bfa2ffc499893d159623d443882db05da272c4ce819d10ee137e34187c30d0204ac26f83ff080620ac10c88530726035c09848778c5a18e450085330f1a021c2bb85a317f121c62fe8bff127a23d44998acb1272204444088cf073e0ec41d783b3072e09c41ab8c371a36123c151816b00b235444ce842f13960bf40ce442f885e20a631e8d5c885f20ac2178a66800f001c4c0481b8c2a1edc3dd852d176631ba2e5c7bb0f721d14545442f903e10bc400414f8c7234d2003c0071431036606c802b9056214c0994007800e172c015814f1479159e28d851d10011516351842b0db1150e4158a67105e201440f88f7085d0c760ae81f484af0ecc6a4414f92d2053c1768a3905be267c1748870829f25a42de814f14720c744e6839f16c6280c5948947128a253444988171a62095a18ec5bd12d2053c51c8c51140618e42a242519112251416187c700ea2b820a7c58f0f22248c43f814f139a0e7c2b38baa829f163c3c8892310fe0f8c2a18c370b1e1e44491887f091e0f8c2a18d6707620ecc4908acb125623d468d8d110c7a299c47b882b103e206c0e183af133e0bf41cb892910262b54138834b063a22bc1fe814f04a207142a384330021150e2c78791124621fc2478d1b125623d44908acb02d6159c2a183b307621f04688431d8a2e280c3b683e30b1e1e44491887f091e346c49588f512422b2c1388d67072e0ecc1d783b1063a34444cf863d05fa021c0e182cf032e20a2015c5cb0056001a403c7390d6e1b5a015c02b146d1bf628b8a048a0b273c1cc89a084b71c0c4f1402b805625920dec9610c5a18e44ad85330f1a021c2bb85a30dfa255a015c02b037a34720cec53d0afe29042c685330f1a021c6b289de805706f413885bd00560f8c4b288071a2a163c3c8892312522484495887f10262b2c47a8d1b091e0a9402c8d6707660ec4688863d038620ac53380051036214c43b881f11ee04c434485050022096c0ce81c49a23163c6884d6784e2163c3c8892310fe0a9402c848f1a3624ac47a8921159624a440988930f8a1f1c31f863d1ace070c4158a671036214c43b881f109a23dc09880bd0d120cb4282814b0022096c0e24d67845608c411a81c5065a02f4381884f103a00426b2c2d30af23586145828d1ab711840074d3781661782453c2311501201e1f185bd02e605ac0b788a70b1e1e444918921125621fc56588f51a36150c2b387c107660ec468841c38b1e1e444918ad50385159e2c7879112422b2c3e3863d0c7e1f14491887f1a36224c56a816b04e2159c0b788f70eba299a2b3c47b0ace146c2a3840b115d159e403880510a220bc05e8566914f2e34512456784620cb22a1c58f0f22248c43f8d1b12422b2c56a87c30f8a18fc31e83b1038720ac4178a67103e23dc217847b100900ae0de85bd005634dc6b0862d0c7e18f431c81c3139626fc2c785330a861f0437f85670f22248c43f8d1b112609c43dc87b7069617a4194832708f6345a2a1c58f0f22248c43f848f1a3624ac47a87c518ee0ec43c6882b14ce214c40f88f70262021c34485770a0a168c4dd447b8a3a0164407442f8a3610bc2a341c3837a00ac6b086390c5a) (q (ReplayFast.packedGroup 6 0x14a616d82ed13e200fc46d8881075e2674570839f07620ecc138835717fe33042f48601112e23c44778893159614a43e1489785da27c4441c8970b5e277c4a1883b1006220c4abc16f054d250e42a8a670262140c343489785da293c43ac05703830704153454f8f1a021c1698ae905160a342a98417001d14a61ab87a90e522ffc30085e9198227c401f88db11020ebc4ce8ae1073e272c1d883b3072e09c43a88821145a102c5008875144a14a435b85af0e421c7c00a81d511c2129c19586db0166153c4a08675024a04d4053487582e61cd415388031016299c41f84e700be00e42b6452993e214b45128a4f0d6e250c03680650aa61c84007844d03d20092205c4110f1a021c331865f05a60b3c3be8721048600d201fc3af133a2b84296839f07620ecc1cb85bd04e20d5c44a8939128e31b41dd8bff0f521f0c20585e90c021ca43a88821100628b410087350656289405980bd0d6e250c4a085e5006e1c8427a800f02ba07bc16780830069001600288970a520d5c13888810546015c2bf83af0b7a0c6c504803f12662b2c43a852d0aae2c9c677893712ae112c2c38cfa90eb2c9c4c7403f86ae220461b816b04e20a8c24783b107662ffc66087a90c0211e4405881f107e219c415805f007e2174653832b10ea253459e4a09875e0e7c31c8a088a5316f444a8939128e14a45ff887d0cf22d625d0c057188d2d663e185bd167a2e8244bc89716b11f061d883b304e20d5c31e87c1105e299c40288031a4a123439786b30e21225e440835704e20a8c1cf83af0b7a225c49e88f519ce180c06f86830c5a18e443b85b11411339e44b893d11ea24cc56588911102123c1cf83b10766339c68ac63d105213743008d390d0d339e1ab8881186e05ac13882a3091e2094533883f1a4a017c01f8b1f8d5a217244bc357110230dc0b582710546123c1cf83b107662ffc66087a90c0211e440f88031016219c42a883f0262017c01f882b10ba18f4653832b112e21d447a894d163d329e38581e097430ec41d9882514ce21445d04b598b7a14a443e893917fe18042f483570f5233044a38895073e0ec41d9840b16b20eec3e18ba197fe18041ab87a919820ecc138880304020cac05e80470dbe20da5acc3b1075e0ecc13883570c5a18f431c8a6710ee200c100832b0166250243bc98f10c22792294c9390a5100161ab8271000a24e444082a300ae245c49e88f512662b2c448881111b60e7c1d788770df2228257dc44b0db922862bf89f1133a272c512852d0aae112c00a89df0b0e0bf4500808701591c3e4128a67107e349402f803f00762174387832a90ef0d5c13882a3075e1e444ce88a10c06037c43b868291431e444f88357186e05ac13882a3091e16f457d85e90c02228257dc3af133a0ec41d9827106ae20a45338d25191e2b863168639140210463c68410800b09c41ab8bff198217a430080051102236c40882a300ae22842bf86f9149f27c42968554914309c4247880b107e0d5c151805710060ec41d9879113e214b4533863d0aaa220e4f8805f007e00e42cc85691401216635b872111c21b5a294c947112a2ffc3008cc107620ecc1388357186e123c23c816b1006209c1958a6710de18f40f088210f85001600289470c7215745ff86010bd20d5c3d48cc107620ecc2de85290afe29042c485870a5a277c4098a250e6a20764018b3d14cd204e22585528dc330dc24786c582d629f2294c639112a0e7c1d883b304e2102c1dd8803091e080443e832b11ae02f40e2c523008215a2002cbff0c0217a4660839f07620ecc00289e5140214b437f89fb149e1e44491887f091e200c533863d077500462228552800b14cc4a3889517fe18041ab87a919820ec41d985bd04e200140e286790f862084008832b0402209c437890903c21cdc0a88afb122d00463e183b1076609c41ab8479110621f440988370a5205bc1028b3d105e207437680108a53209c48486c50e6d11e6138848f0546202c01d8851017907162998bff0bd20ebc1388357038a0ecc1d8839f1982102c4a3889506ae1ea43948bff0c020e5c2de82710f1a021c37087c307761d444108803091e080439a887d110a0cac41b892d017a1a8c3c8803713e2272c5168a2508220bf43908ce7001e0574167400597fe18042f483570f5233041d78271000a21640e2c99d131e1e442cc892310fe329c2aa4005928e22545ff860106ae1ea466083b1076609c433c87c3104207141958201104e202c43781e10002001429441c587620ecc02380bd10a22cf44124011838a11e40084859912a0e7c1d883b304e2102c37083bb100608045d0832a8777251c47988550776299a370c78d07620ecc316863d0822299c4f8880315ba1b82205c94711e62144425882510a618f41ddc4dd02621a1a0cec5bd04e2001c1ab819d143e25ac2fe8bff127224cc49e88cf11b6224447a81bd05be0bb41748a3b139e314450285810a2e31745e08a0b10ba102c02d83bb06520c9c0a88805109e02f431d81010d050eee2c083bb022615160828682877716045e0805b18ba102c505851704e20eec117832b017a213c4258847100a214c03d86ab026215ac47e868887770eec4508859005a04c463241bd8bfa2ffc49c88111102233c13883571aa230dc48b8a3b02d228a45b18a050a2e31742a2885c833b) (ReplayFast.packedGroup 6 0x2ffc3c885e908e91d5e4fa83570dfe28a413882a300ae21d45ff893910221d5c3c8487586ae09c4151848f13ea139c2f486011882208c44a883d10ea0ca2436c19d000a287c436800691070a8c48b8a2900ae27d445385ad1105229e4538556916325ac2d88557164e112c4d080150732273c18b80ad00ea2eba436c9f512d614b412d886d1475229e225888290db21b44fa4113822618dc53348838df6278a436c5b1164e26841cc8873139d096e4fa827106ae1bfc514825b1272220440882a30f22015c3abc57f0b261d5c2ab425b8dfe28a44fa8bff0bd2096c442892d0f2211d62bf85931026278a12dc35713ea1bfc51482710546015c2ac844b04b500160ce85bd000e00144af89e908ea21b416f82ed05d2265450d88b1138521b613883570e1e24e4499888111222b2c15183290f8a1f1c58880db00761d740868b0e8e1f09c41ab8bff0f5212fc294840f01ba039c19486cd8546220444a4475873e270c1d789950df22d2c50d440f8c12202c4734005833a16f4138800706ae0014207895908ea1c3c3e38947128a2204579889317fe33043d48329064e18041008823107a218c100886d00be0a9c0a386cc90db000401d82a70d9b1b340bb470f85b618e44ad870f15da259a387c8831a1911d6138835709ce11d43e38947128a22045798893186e0a8c5ff8329064e07f40a3803b0c02208c413880b10c621bc4288177017a2ec401381e088eb139c13883570c7e18f423a8939126622044488acb05460ca419387c50076345a23ac63912b618f431f84e706ae2ffc3d486010cf211d43c88be712cd11d61388923124221fc4498acb186e0c9c3e28209114d103e138835708ea1c3c16d82df05da0ba442187c7128e251444088db11260ca41938af303aa02cc296827106ae2ffc66087a90bd21804100840f0b621e6c59385550aa61dd43bc878519fe015c03289410bca0a9c00784f502d219d40b3802f0369103e29685bd133a272c411880b107a21444368a01081e15fc2c389df102628940b982a710eb00ec02f486d8a5a104420586630cbe21661e28034908718e442185b110ab1e6c59387851321210e570899c8e1f139c387456d89ce15b22a7c54f09cf09c41ab84e68e1f16f413883570e1e24e4499888111222b2c15183290f8e00ec31f89728e1f16f42b6c27106ae2ffc3d486010a52153c3e38947128a220444982a30652202c01d883f00bd11d6106847505be0ba4129440f838a017c05e82a7021205ac2b68569081e201223ac27106ae11d44c7847909cf330449c89331102224469444798b7a09c41ab84e70f8e251c4a2888111162bcc44982c317fe0ca4084860108f1139e2de82710c72153c4f28af30a661e142d2825088eb16f4273857f0e1e2ca423a470f8f0e26ac5a389bc8a9f18f431f827106ae2ffc3d486010a52200c4138a671212153c3e28947128a220444984790651153e13883570eb208c41938737112a220448b452984e221b2273c27106ae11d431c8b29128e251444088db15e6123c1518bff19822074300895300bd11d615c85bd10ee27943168c510f8e26ac4de420d8df227c2002c19d000e0ebc1cf800512a225541068b4b12cd0eee49e88f50d05095e30089da841b0ebc4a88959072e1c3c16d820d12b20ebc4a888830a5a0e7c4aa83b107660e5c3d1831b077624e4499893d11b62b2c47a87c309be17a430086030816256c12b8b2109ce04c42b6856510a6148c421807a84af0e7c1d883af076620944068857118e04c4343850708ea15b42b2804304ad0eee4ac8951110614b4138835717fe33043d485e90c020eec3e189471296220446d88f50816256c294883b1006082443a4529908a215453381310a51102e2cc854e87771ca4660895111061d4441089630816256c1dd88030e6a21644b043bb908a0eec53388db09ce15b42b2804300f5220e31686390822256a387c3af12a20e7c1d883b3072e00fe4aa82fd007e083667e858912b61e340438ae91ac20b4a01fc3570f22248c490892b15e621fc56588f517fe33043d48c370c0208243874005833a001c002803f11060832450c57f0f41220e16d85b10f4121d6153805f103b00e429185688e1f200c68a8a66841b0e7c4de83af041914a63438c6509b6148c03d856c807f001c0ce800505da0b6c1cf83b1075e0ecc1cb827106ae27c44ce8ae1007e14a449c8933127a22044488acb11ea1f0c43a85e90c26185c441870f004a280400c858713be2cf440688c7103a05cc15380df112f141c342481d93e22894450844b00ae0a9c0b48c7110e11c3e17683af133a27c41d883b30e1e207243ac57f0a5a26742a78a010b0e277c4098a2502e60a9c02b8554903b2b843098617004a07e440e470f80360bb44f883af133a2b843e18881073e0ec41d985bd04e22cf438782a702e621d2387c8250e1e20fc000805e90eb0bb443a88a091071d44208878d010e0b4c3be891110e31d4c51645298afe27c41d7899d15c214b41d883b3072e09c41ab8bff19821ea42f486010a9e28042c389df102628940b98bb10e6a200c405881f14ce20fc4338b3d128e25144408893054e017c000803b10e100fe003831b033a001417689f1075e2674570839f13960b6c1d883b3072e09c41ab87a3007e220446d8529126624f456588f509be17a430086031105))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4431689ff0f0a14cc43085a51336094443f88931a36136245fc8bf146a14f442b80050fde24dc4a38945129a220440b894292bb16c44abc7871805250e4498271141a27241cf834d05d20f9c1f282a3186e0ca4193848f025e095401d816b00be20e443387fd1942078249bc00510ae1fbc489ca0d15922722488c39f0f8d23062768512917f28d445f85bd10ae14f400287ef122223043e24911800a215c3f785bd0a7a0c6c3a888c10a5a18543e3862d0b62177c4a085550aa6130c20c806d00ca28fc0678031001e34ac61f48c190aa27221a9c27106a6255a45fc00510ae28d41cf87ef139122c62d88c02914f16b4409479f8f3e177a450c5fd1aa22bd45ff48838db6238439248758a760a343c04857948628ca42ac2e91355210e35f87808f3f04842f247578d0e12dc341470d835e0b422f6c9bf082233ba1aac27106a9138e4c58411137d137e4cd841113fd136613882a306520c9c02c810d1a2d12c639c87bc86ab0d5465a4491897e200a245c41f09e6119a217c7390db50bc60ea872084b7168c233420d86b21ea41008326837b0ecc1d88a66807f09dc4894005800a2602003c5af10250016003835704e2001401f896b142633e45ff89331122096c19480b5017202dc0de89f50eae25ac1ab8cf917fe24cc448827104b6284c19480b5017202dc0de89f5113224e44408c37091e0a8c0b586f9147617b402f8b63107220fc50287fd1016147c24585c4837b33e45ff893d11ea24cc44c8939119e284c50f8271037a146416d82df05da0ba442e89a114761e1c25885c50f3e083212dc96b05e227d43ab896b05e227d467c8bff127220444458881143e09c41ab82a3122e015c514825b147608e445889a10eee0e6418f89ce84b727d412d87910a56104e2c48a0485e333e45ff893d11ea24cc44c8939119e284c50f8271037a146416f82ed05d221744d08a3b096217142e380b5017202dc5d9820d88261a0c340813109b2214c43a86b50ff900fe002831b000e1e8c01f820d12be25742f787c117fe0e5c1d983af07620e7c499893d12a2255444c8acb11ea0bc44ac842f0472259a217c95512be257431982db09be15fc2c4849112b50bc631987c305b614642e284df09c6163c178420d807e001400382df05da08342178a07132a286c11c84b113d21f1c2f9870c885f1f044c98a0f114e12c424a842e8e1b2d945ff420d807e0bb416f8005000e08345038995143608e425889e90be62ffc4998acb1441083601f82e905da0b7c16d8005000e0834421870d114e17bc4508bff127a23d44998acb07620ecc1cb87a306362cbc26f8cee8e1b00fc16d82e905be0bb40038005041a210c1d883b3072e09c418d87a3141e341c4ce89cb17fe24e4499893d11322b2c47a87c309be15fc2488a010a3e21742e285c709c6104c05c8a670d0b1ac440044918a561e3404382cf05a60a2c1468491001d08361d883b3072e0c6c3d1820d092a2ffc49c8933127a226456588f510ae18cc3e1870d131e1a144de470d8c66233c1d982710a3221742e285c709c61c3420980b510ea15fc2c0885490eb151c3418681096a22fa42bc993138212c4342cbb309bd12c66ab8d0a892b17f4658420d87620ecc13889f1141e341c28c863317fe24e4499893d10ba226456588f50b8a171c3e184e30e1a104c05a880d104a230442b8495026212c4342403f800a09c40038357041a257c4ae85ef0c661f045ff839707660ebc1d8839f127224cc4a88881102222645658c3705461f0c01f8967033a08e44ac419d8a32016442e85c50292067201fc95f1aa200fc4ac420d841a28622f6cbe71a15083600280070bda1f0437c8a0f041a1f0443a893315962ca45b189f690eb1f0429e856c8bdb0ebc1cf888310ea221449f8bff0bde17b44c94875841a220c1cf83b1075e0ecc1388357054624442f7863317fe24f447a89331596015c3d1831b127615fc5938d1918ea24dc3bb831710e924ee4148683123320ac06f8d2292230ebc453c2391325220e1cf83b1075e0ecc1cb820d04e20d5c3d1831b19a617bc5ff8939126624f44408899159623d4151891700ae1be44418a24911f14ac2ab48839396267431987c30ea20bf426f857f10ea1dec28a87770efe14c429785c510ba2464243870d0e4e28b243ac5550aae133c2258629002a21b607b80b08643021c3c682d2841b09c41ab820d0f82279c2fe8bff1266224456583270f8a1f1c58882310c7e0c823e0c5ef0c6610be5ff825396ca1f1a106c3af073e0834129839f07620ecc13883570bfa2ffc49c8933127a220444c8acb11ea30dc68d848f054605ac21786330a321f0c2e2885d09c61c3420987c1092a007446047c189621a1423ac1311056214a217c0590bfa2ffc49e88f512662b2c448893b120e24e4467839f07620ebc1d989930f8210bc3c3857f1a31083610683b1076609c41ab85fd111e2ffc2c789391266283c4408899159618cc28c8c3705461f0c2e2885d02d601640cec4e3082629a2002c19d000a25ac4fa84750eaf0b7c17689a1047228ea23ac19d000a27d4296896b143e16f4138800706ae21b4273847514761d5c43e888514f2224449f8329064e2ffc3d482010c02202c4288109058608e44d041098212010405e475788ea28ec1388357110511d64fa86ff14521d5c442893f125a) (ReplayFast.packedGroup 6 0x2e2e41b892096ff0ecc65b4b598b0a2f0225bc4b5096e2f22074c0e907ce038c06f8bc081d303a40728bc0969b168c2bb4b478ea21f22199c33303e92ce63bc83c30fd62cbe32887da964306b41e282ce961f0ed465d87c48d930e9416046ab95e61e9c56a88af0d92151a354c6a90d561ff2584c60514f92c1e2db879c95ef02c405681170281230624088c109092bbe41b893295db13d42f24ae98c7231d2570c73d0e760092564c311158b01bc1584abb884213b42364ab188b611745344a7b87160e340124a658f721edc1c5838d1561293e3dc87b70dae03f45b748b9917218543dd87b706fa0dfc268802492d703142f246fb8df625aa512c41708d908b61a182130691077e116814b03bd28865fa8347048a3312509c76f054128261e9834093cf1aac139885c922f05b453d48dd86ce1cd43d448c58d5609cc45748b785f20b4241ac309106908ce16182330589225600984808c3b187434c46458c8a2cf2387c57909f22d12383c5190b8d1b8609e89648b87123c19345298b0a34d2247c14703fa07820cec14902ed04f609e84e7033a1c32118c0dd081d067646e88c50b6e067445b835704e214a449c8933110222445658ab30546123c19383290f8a2c440b58059021a08c4417802d100a21bc5e5452986ae09c45ff87a90c0a181c2948827100624242e18737122e21f44488acb064e0ca43e28b11021a08c453345c384e2170c4408d410546016437045c3912a251c383419d93de067417482df1392266c11cc7f3047106764f7835704e219dc0ce8939126622044488acb15660a8c247832706521f14588816b00ae00ec0868231105e00b4402870110de28340f085c31a7906764f7835717fe1c3c321819d13fd23162db88c491bb16dc1ab82710cee23143e38947128a2bcc4498bff0f520834193832911ba22de17482df116d237606e84bf104e2424411888106ae09c448b8ab305461cdc0b5803b0e16201455d8d41081d23161d7839f116f266c4e4878705fe31fa383c3270e0e1f1209ec13d12c9215e56b885e903704fc34e43238a2e256209ec85709ce0c8c09e8a350b6e1fb4316831b1036283432189ff0fda2c5a40dc60f0d3a1edc3dd80f504420e3a09ec13d14691c06296860b0aa904f63f9813d0b3a16cc4ff89dd0c8628345c68701144504f63f988b7145609c418d88c513360ebc09e8a230d4e2bbc3c289ff0ea6206c69d87c4827b18b409e88dc86470c8c4e4839f069a0ba43e38947129a220440b8c3c8647215c19184e693b71ad4402497391ba18845c543238fe628d44b989ff0f0a16743cd82ff0646266a4b9c7f3116e28ac138831b103620c245bcd330c4222da49dc74315ed24de2268510916f34cc676838718cd225e00e88c69037145c28f89ef10362832381c70313b921de2508510904b0bb417489ca8e1b1be4519435b8c060d6c3d546cd85161c32273c4e7130116fe20c84c308a115b635d81810dad0eee1dd8bfe8acf16b42258b7f0db1139e0028a3689bf145c5d3447984e21ab441b43538a5a18542aa4005800a28620a8c151194d067613885e90b7e311c19480570d99005e44082a2800b2594002885709be005c3e0835706a618fc31e819d0bfa2ffc4998acb0f8a09c44998891064e08c41948939110200b44128a6710de2144562851d0ace02f40b588b6833b0d4c31c862d0f82279c0ce82df09ce11e21a9c7c7128a2bcc2b641c194ca2ffa00bc35704e20ecc1d8839f002e26f467785fd17fe24e4499893d119e220456588f5038220a40de8b09127618b431986391a2227020e0c3050f0e2ce200bc017075e18b431986391336283443089fe833b21dc4f3401b94ca0a8a00bc317033a15b449e88f512662b2c3e1893911020e7c1d883b30382005c00d835309c624ec4f7858d0eb6203423a88c7112d07062b6893d11ea24cc565827106ae24e444084e313de24dc02d81c0926f0e7c1d883af076624dc2bf85ec926f345442ac4750d0517b65a6899a833b15b44998acb0f8609c41ab89391102226444883b107662acc151848f02d617b42f7819d13dd17b61ab827111020a8c2f6805b13dd17b63e1827106ae0ec41d989ef00b21d6c0de8d251a8220022b6cbff09c717f44f744df800a0d5c42b82710a7a137c42a862d0c6618fc31c85ed09c6139c2b689391266220444882a319e60ca2271c2e905be138a2f6c39f0bd9215629e89370f821f1c4a2885515e616c42b682db05be2d344c5493792ba33ba2a7c5210ac9137e42b8005126e137c68587850b2e0c5c3ce44df8a5a25cc31c85b10c6618b413889ff09be1e1416f854f15e609424b9c6390c5a0ebc26f493790ae00144b98a0d062e17bc5ff8933159624da4d5cbff17da1a024b9c857000a0d5c2968973128e25144408af317fe17a413885b10aaa015c0e082a292e70c5c49bccdd13361e1c45fc5b10f39075e37a8a22800b259442b8005117e075c51a4913860a2d4a12ac5170ac9075e3f7825504e227bc50689c9122618cc28c85eb073e0d344a28b07115e224c4568a230d460c9c0eb85c503aa28ac24387390e4909562de8937128e25144a68893102e09524a1c3050f0e325212ac88104e227bc4e4839f069a0ba469883e5054630dc1948327091e095401d816b1a862fe249bc5bd04e227bc4e4839f069a0ba43e38b290f8a)) (q (ReplayFast.packedGroup 6 0x1e0c6164e498daa1b7424286bb00260632723c4a1004a184406085e09c8b022416c4e4382fa33d2712c11d1c493566062834698cb004c6ca489780f22f32086c5c90b8a043463247358246015221bc5fd0c7223242c08517128e25144a588cf11b62bcc47a8bc9178215943d387ab1ab210dc072845d0e6a225a720c31919a10b261d78277059138fe3d38b6516b938f660a8b651b5138ee2ce85729c7308741a04e378952128406280cd004a2a0c0074e359b5238ce5b2891092db25bc13b896c9c6313142564bc78b022f1a717c2dd176938b628b8e2b95de1e9a4a8c2dd05d22542714c5e70bbe03c40674e27803e18aa712c04f019d38063ed8e010fad125624a89e90be6281a711c08100e602c2710ca231c3f1bcc4ee4e1d9c32179c2ef80f11c37132c3154e1989d613042894e17973a179c2ef80f1099e18aa70ac1ad05a105060a080f3002602b2709c303069205740d84e118a2e16045ea877308ba116c4468c109c1f0f647044e0d8cd2382e3b087d69c131d8c3ec4e07849a1da2702c6f512d1380e23684538902120c26484529c03048c5514d8f8026074a68bc24b0069340e045857691fb1db447e425786c2095a09ec1b902792ba61f18ae88dc31efc3704005852a001224bc6bd092d249e3ba8d028ecf0a3449347658eca00cc3b3491f8ede345a12bc36904ad04f63df813c8dc30a5437040058f7e001224bc4971b1d107620e891e881714ac2054cf189fa33c2681c77b1a05249e3c689269b0f1afc6c34d1d8f1a3472590c2fb164128261448a0884031e0c51b41518402054218ec24306390cce0b183329ac3055c6b04dff890213b42424dfd831a1b6a6fdc9390f5537e61828c949bef0dd43dd4df584ee24526f9c057056137c62fe8c5c9bdf0c445f14ded8f0e37ae17c8c9497d70b745f54de9851e1e026f3c78b05120f4c1684de58016033a6f1c311055d37860378ddf861a0aca6eec3570f510c7e3c187e9063d376e18c879c9bb30c5c3cc4dd78b1234c26eac157031d374e2d78554915714cc4554dd183560b421f4c00900e5096618685af00de3342114c3e707d208a412c4dcf8fca2cfa6e6c26f0589372e5f887c49b9317f43d34cad8c72145c2fe8565195a1e9a344c20504160fa225cc4bf09721a226e3c5b915a537162998c30829f16040a74dc3928e236c69a4dc18c662d726dfc1b7039536f607183e698631e346184dbb8a3e190c5d3491f888a247a6dcc3651b6f181c3d544338c0a10cc2a34d4586221e725c1c2d31a8a0b3a581c3d316051aae3c58b8288731aac21c4db58a721e026d9c439100a00f42a54a3991ae2b2c51c4a938a762a4a6d8c183056936be3ae87c49b5b251c4a288cf15e6151c5bac7a708562dd26d5cb3119fd36a61a887a89b4f12a42ef4da588361e026d1c42308cd3686211846c9b3f08141f24d9d819a0d1a6cdc77d0eea0bec1694897912e141a6ccc0cd0bc9365e28f8d3b1a71365605880af009602326c9c5070d0d36460378554944b120c51284849b1f1cec221871f09f610a26c6c78706061e626c5c37b05060d026c4c54905321e4268ccd1905a9361e0f987249b030acc15780f91b01361614182af06f30ddc1bc80249b070a1435d82b3055e1b5c36c80f909a23606110802495071afc38b821f15061d226bfc28f1afb0a440074d7b8eea1c826bcc3470bb61c926bbc77906860d2407e8213004935d635d86da950314ec44ec539001d149e26980fd0049149629285268cfb0a0c562450381d603421dcca77071a1eea12bc35706ce0ee444e881e81c3095c34086830a060384540467b879a1f6a33cc67d0f5619ec33c8b188cfb24e449f8811102e1e4433e83e69ae71f1458881070456299a68bcd1704f22012576c01d12161cda509c6cb142525062968aed128130f61378c3c957709bc16e82c08a9f121455d8480880f101c2a74d7181fa03c41a24d6f8c861f0a6b6c5af0aa535ae2c38ba69ad3130c255433384260cca6b3c21904cd359607780ce9ac308440fa4d5d81e20342611c3071845356631c8680922f1f8c3db4431886e10c448b44e58ad613942b44d199a320b4a0e0c1c11565355e22c8d498a3e18bc2b24d438ad6065c03a82d8967b191c59e4cf38362092c6794d418b661e8269ec3a9150134e632187c69a63147c31785689a5717f45e44d298bbe349627e871e9a471d8433287de820f041408387c698fb0bf463e4d1d810e167c58d4d19849206c20a6c14d028a0a82217c6b7085d345e13d851d115d345601c8a7c9a230dec15a4d0d8be61eaa67fc5190be6152267ec3d506810d761ae82a10407080c1f2404980b201225d7c26f175d33ee2fe8bfe911f16644474cf98bfa2e8a679c2430e41339e12683e099a707c41ea8348998b16dc60ec7e7183906ee1b083a504de0b744a3894d1102222c40b82a1058206ec65b42538be6190c1298ba299771d743e54cb786c20f9265ac1f7068d302613782dd074601e416146c582de1b121afc35f18112c663c88b1907cd32c608b808c95eb2bd452b4ca78fda1e5a63fc01b0f510ede1db82c302221f1a632c03b01752f363c88bcd0ad5314631987c70b8e0e5c0598342988316143c84c3d8d4a2f525fcc5b70fe621ca5f6c31516a5228617088a097971ddc3eb45458c7615125d9c0790ad10dae405889b06d5) (ReplayFast.packedGroup 6 0x1c8468b8f4083c30cac194822f03c13e3601a80c31ef200924c6c6f7131920b6077882c9f1711643568f8984ee2f527c3c9e513d235ac4e84aaf8efe33d4540406780ce2aba7c2c9f90bfa27927c1c9c90732266a7c0cf81131d012e025800e9f030e644de4f7f8e3e091c3924f7d933633744d94f7b9336260417082a29ef31d8c0f287209eef032400742d1835a0c041684f75830a0aba7b9c6530c9e00d27b8c9a3074a26227b7c35706553db635f81ef0e413dae35f81e90e493da603f800e9963273c4df8bbd138531262ef8cb10bc925b6624896c9ecf0bdc1684f6593fa285c79b8b289ec70b4400781af006932c609080ec80d302c40348cb101593d864d7839f13893cde4d8839f138d2e463058b9098b33cdc3d58ba518b13d7e3a98a2a89ff193c27f4f5d85121e1c3c04cb5879e0a2465a4f5b83d61c92798c1271e613d663be86bf1e712a8e3308c191546304a60cc66118313cbe1418f2e9eaf3bec0f587210e4a129c3b54f558676179a7a9ca8b06fa172a7a8c5cd0e3e13f43b54f4f977a26a2067c539019d3d363c58c20819f002c25480ce971b1fbc5c64f4b8c2200927a4c9b31e8f2ffc4c04f4585ee0aba7a1c2f51e293d060b3800e9e7f1f945c64f3d85ee3c5279dc35706a225c279cc055001d3cde4d7886513893cd6145828d001d3cce50e85891405033e06785e69e6300c408f8c3f0bcd033e078811f019d3cbe1bc82b49e5b266c4b289c903762602795c11f001e14ec2f04f2995263c5c2ef44f5806a13d46ccc53b1b313c9e78d8a369e4b138c3d54ef98b4a15ca4dac9b514763be44b34f23898610642274f2193fe3b942b74f1f93c6160c5024f1d84e20d341944f1b93021b844d94f1980660f7278bc419001d3c5614082b29e270c341584a518b1a27e2523ca47133a0b744e54a47948e2942788c6651502177a787c4591ae503b602680ec9e1b33a43d44f0b94521bcc4f1440d881a28a2784cce914693c1e14782491e0b07b40b34f0387aa3c061eb80349dff27ac37a89589dfb3b9c3e34efb849a09143904ef9827a260a77bc127023e178a77ac4e7136503b607680ce93bf29344ef8a010b0e286a5a7c271169d03ce05680af01e601ca779c9ef0a2e27fa778c6ad13d93a863c583c91d4130662998c189ddf26a428b89a69db73b6c4f54eed8cca178a747c30f1d1d3bae18782ae9c0b38145134ee9947a280c31c8a1c9dbb3b744fd4ee7946e27fc31c8a189dcb11644ee48f98d4a23e2771ca010c72286a209ca1f082628ea770c7bd0f6e0dd43fc4edf8356059a76ec63914293b6e2fe8a149db30c341574ed78bfa270a76ac37f00493b4e06280f9068d3b46269871e9ab30de46ac4ecf824604741a44da7823a013c04643ad8a72369a1d5c3ab075a299a766c189060e0ada6d1c77b0af215dc27c8da2878b09841e284029a230a0c68849418a5a250461f85e495bb15642a980570afe2b741514ecb9792151c28c89f69d9310ec23f84c108513b1e0128aad0af53b1601780310ed13b0e28f862f0b121592760c27f106d3afe3be82b283b701bc44740b5816a076a75ec0870b3e15d46618c1307b62a8a561cac30f760e2449d4ebb810e0bf41674eb987b23ade1ed803490b3021c20883011a0a19ae0d682ce839709840e5466990b219ac3344eb5806a119474e466990b219a401a4eb3877a0d0a42cc0890a6e15f21e3c3c710b13ac643188229d5f12a47284d3790ca0ca42f48d369d5b134c0124eab83a2073c10b82669d530a0417a8e149d4f008407985110d353a965798c969d47085c1324ea18ff61f5a74fc18b1b021b6a74ecd050a6a15f274dc4630ae93a661e987de9c8f194c7234e97850e0a140074d738a2e2f5265bc2fd165915ee03582b08aeb15d42bd46ed8be61722248c5e10bbe03142508024829b0e9437686af029908161b088a91272251c65b83e714e22e8c1028d7301c6124274ac88b10ba1abc608431d8ef61c9c472831c998f0df46634d158fc6330a311c7b90f6e188c53d414d86c20b7413787c5128e25144a6888111162bcc40b82c105862e8c538835d0546053407384bf1a293a4e09b83db010604a259fc3850ef20abc3dc8b3f043e134c3a54e9182fa1b62747c17b055d22fe3bb88be83df07bc01a4e8d868e047c0684e8b8ed21f7a744c37306e20092743c7bd1d0b0dfc1be80249d071eec3db837f1275314e0188c529d031dec553872115120884263874e9cff14ac298852f001e1dec37b86f90de2274c4ad89fb124b05f44924d9f8416367a101c20704050dae105836a9abb047c6ae4b8b8a2e2e2c6204ca58fca32925ecc30117b139f630b8613004939ee3bf852f0a620acc0bd800e9cf301bc07a80f7158a1dfc2aa4e77843a064a45ec301117939d635c86bb001d39ce3328667006939c63ec8d1705b139be0c48aff0db213446c04e6d946e0e944e44e6b8eea1ddc5bd4e6981fa0e42733c221043e0ada732c5fd1749398e53b87209cc3168c2b94e5f8a720094545849d0bbd39761bf837d0662009454584a10bc5396e27b8e598a66179c45585df1caf03c47124cc9824e332272ac3a50f91394e39c8a449ca31c9438f824703e920ee03d805d10762112727c6190c3629ec67643b987721eda726c0fb0561392e3f7817096f7112c40986d50db224bc2698b7a985b))) (q (q (ReplayFast.packedGroup 6 0x3a7bbc7eb0d5519ee3f5867a81832b8438b861101813dae2f38f6b1eed423e3498b1a99af1d8466b4e479c72391c2ef40c18182178a72dcaf31f663d22571c4fb1cb5013e0278ae30bce13142f0508d8f023cd41d6908b9c4e407e25483ad203e3aba638c18718e1422635786b110022ac408985649f1b3db47c6800ea10f060c00748e5894e239283dcae120f53a863c58ea10fbd03ae0758bc4815f046409180aea10b0c1c0bd82b69f5b3bcc7d6899a9da31284768508384c60fea840c02109a62f1283fc00f205314ec814439181de0e4283ec4c50bcd41ee35b8efb0e42358436d4c858f123212178c35115e6224c6d483270e520bc27d6c277115d2e9e5d389d89d333eb45174c598f163a625d3c9eb09be27ea4d2c9a9134a3bbc5d3472b98b23e5476d8fad0e5636a44de8e65138541e61ea8d01001d383e3c58e0ea0ef3cec3d4422f8d7a12a4117471d8ef6033438e8d9ca0eb1c843be8348a0e71de4158503993c2401c81c5071879a199c3ee48eb8a7223aa837ca031f0a26fc43289a8a0db0204007506b938621944d64dd380da374a218c059086141a653b861b15121eea833c2e507463042832ce190a2613c438f506383d63672830c0cd001d374e2968dd2a0bf18e472a425d8e8208ec12e8e630e4a417627b876a997b031465e8d589e273c4c3de505b85060dec5a18f139e2601ac53b4e4f9c9e0ee20e5c185004906a60d481caa0b307cc0b34c878ef2321c74b50578b5e3642760cd271d821ff282ac18f02b6055c81a4fb5851e3ed2829c32706560e7405e505183e23672827c28f068d41361228342a09709c441b4bc58bbe2f142f1504983c60d025ebcbd705221e02823c52d0aa5411654585cd0b9e0df40f58f5b0efa0d1a821c78d05f61d9e6e88767001d37461458dd0a0833a246de503f8c021ccc3d34eaf801a1af475741e982f207a4111503d862604fc202503b8d7a12a44725039934a21944dd50378942361a7f8c0fb00491cd61488ff10e6a00d281acd5909421c926acc2831ab20092819c77b0ba23d6a818c1eb151540be29980cd05223fc457c8349205b198c0f880349a031afc1478d00a057361c64684a11d1140a61488ff0974b24e410283a7174931f63c68c7c9fe70a0c1bc8dbc9dab36f46638ed49bab29ec3de4dbd86860d040628dbc91d71af44754dbd83d600921b2c92d102e248c57983651b7a1eaa6dbca8b09210da61b48db69a7b08446ea4ba59b7234f2552c90515e62e947f98aa4a04f409c0c58a8b0961409e10e87390d6e060c53d84a11ca1409654587bca04726cc539899aa04300c43298424a03f179c0788ae0a03b266c1738964a03725d4170898e9fab14cc7ea4c179502305c007501986ae09c41934f998a5a182c7cc5017895e009240cc35710313ace7448eb2a02b12442f1877f0e320d1a809ce6d0f8d4046566900f9ebe1f1210ac371042a0d02806c94515e628d4805c9c914e22602759c2891d65401e80389e0a01303141ca500793a217f44eb50059f923c426bec6b7043a3d5c6be84b09ea73d4c3db500386fa2a2a800c3d1079e00d27ffc28f0692093c06580349b3b0a446ce4ffd9686062c5454ffb895210a438f84fb1f493fe66c381f302ce129c390824b0ed53fde5b387c49fdb0a0c0668fed15253fd629c85e10bbe031424e80249fe717a424385de9fe30334549822d0686179c73e8e3901fa13143154a6f94de003a7a5c3091d8d32ae77d8caa9c7318347a5418d9c7206327f7c3670f5529f63988a7c9e5f062c7974fc98946003a713c0231c4d3f167e4858f1f893fb62f384c506f23fae5fa8347048a07da7f4c21d07293f9e29985e7019a079c0f1800f08ca3f9629c80350196179a7f1c7850af93f866778504814b29ec0524fdf8efe174c1164fdd86f20a0c6f14fdb8f0a38ea7e9c219049d35f67ad85d51fa635f41164fd98bce3f4c11682911e2d3f5e744834497131fbc5c44f4585023d127eac78d18413f4e14781e706913f467d98f9e9f9f197c33180349f9b0a0c3c04fcb932a17f44c74fad9f5a285a7e0c7c30ea63f027e4c9d10b2627a27e3c5fd1c653cde79b87c29f8b16444eb4a5594aa3f0e17282e712a93f064e38b5d133108be29c879f045e3dfc01a4fbf9b32003a7decd870bb63ec2612c77d0bb63092646c28f19193eee19b87249f630a3c7d84fb99ebe1f0a7dbc5df0bc2130c06280249f6b079c0b34e6d9cda266a7d9cfa313dd3ebe3bf877b1f5d3ec60f98348814b0ad405282ae9f5f00d40d48f049f5b17f44f64fab806a06bc7824fa98196194c2f14f059e0a00d27d3cd87001d3e9638f8f7f0ed52eee0198bba9e2b2f6c55d4c498a5a31244a08c3f006203b2528cf7f045e2f924e9c28105f23c543c0815b1219067e0cf89d314a227927c2cf8514053e8e51a85fd14312cbe3c187e7165d38ce719886498af068c62b4fa18f563cec4b78ba313453e7e4d9886513913e76299864d0bbd3e6e01981b09f3316ac6c84f378f8e1d4c79b4f97809e003a282c50513713e564db89ad0bfa269a7a7c1251e9d3b8e1d289a294773b8c51d4f4f823a178a37ec6fd13e934a63298d290bc532c66588c151e9e26b2694c1150d3d08be2538d2883df07bc1174d25894e34927c9c28105ea0aba7c8c21907253e3e37587c29e83129c32785de845f) (ReplayFast.packedGroup 6 0x54a1c8cf230da901ee61988730f063f4403d82f905021cb43bd86b717222c7c0768f3d0562062c1c8472d9e9a14ec29c9087155101ee4d9807b1431070622c85171102236c42e82a709be15ac35786b100b20444419407b90e630cc7e889ef0f0617f47d0893900f61a8c4ff89810a2e09c442e407b8bfa3e8449c88db119e0ae40cf90dd00f626fc4bb908d0a2a14ec29c81c1001e2aa4174817d12b501ee695842b0daa1ca428b8d2b0bfa26044ee8ee504e2282c26f842d0ad638b431d807b0d621cb286ec5fd1f4211e44994fd1840627bc3c18c3310e60c4450c88910ef61df435b8b91163e2e3c07681891bbd22460cf85fd13fe3e7c5c789390312233c36c842b1a55080e4d989ef186621cc7e886b7033e16f450c87051e7617f47d08939126624fc46788811116224440b90dd132226fc4bb82dd0732282c5f58d1b0406342478e9019034a2ad286ec5fd1f4224e44678d2b08561b640b489c91f4224e444089811e76434e5f5899a9fa325b44ff8fd10a2e24e442e86ad14554296445885d0d5a429280fc18315513cc60c48e6f15fe2aa43bf873d203d396e7918e4d9efe38ee6b08724986730cc71d85b906221fdc3d04b1f9c9a17823a9c933163e2b2c13b8753134138ee6198e3b09ce1fdc6724e3b935a3e544d489b91f4218e44998acb128631d258fc93912662b2c3a986fd163e28c20a9c9e913ca43742f481529c5f0c4464a4c33936630cc3c18df898671e0c2dc879d06220c6471741c183822b946198fa09c5f396c621c889214d2e460188ec50fbe047c79885e10bce389c262874d095a1ae436a4b3186323252439ca35166221cc5788b9113652f8629987850b3a15dc71d87e71c012e46439853316621e142ce857700ea2e443f390d3146e27244cd8f8317c235144c04be184ee0b747174b9190e61e145f08b3090e7288c70f8b3117221fcc2d9887297232e4451142c9911609dc63c885d064e04240a881a705912e464d98e1f166216cc4ab8b310b66439c62180130d2a0c64875879c8d2b1a545c850eb8eee177c2f08b9d1b4e16cc0098c990d2e1212873cb310b661e8418c83110ce5434e3ce830305f23c9a7b1cb9d08fa107c279846c97c316743cb4b91890a120c20b8b9084630834118832896632cc418b8f6316622bae3c18aea966328d45f083111661310e3528f649663288c7b187830f3a16942dc89ef1662310a726c5e71c4e13147348e4d0c552f865f0831921a52f867b1878321ce431c3c18be0a1cf286487390e98d4a288a873cf630f0627bc87389b304e22602873c5fd1f4224e442e851713f632546214fe38a66168401a811f02463f8c2f34f639ec60c44872c3191e4d3d8e8728f63146943963c2879d0b4238827b1c9b3146e23242dc879d0f0e3d8a871c85d040938be102888b1c5d005e00b820496c3353c4a241538bc202cc2fe8fcb13ea26f47c0827716c20d440a950e18f3a15fc86fc26d0ee22a5c15850db92ee261486d8970a1bb27cc4fa89e5137a436e31c8e3287070e0c07d9072a1b31f8461a87b70e2e178a7b5cf6b0ef61c92339c9651366288c4c089c90ce6429a854c00b0a7642a42f350d78c322a2c53d821f0f71358e07780f5084a178c275869e9a53172c8598a7a978b2efc3078d6315b62a742668d29178943564f78a230d4a277450c858d13fe3b9c7728d7290af215c2a350818fda183c5df87b714f6131c2668d2921012cfe3f7830b167e2da276eca150dea257a5efca291dba265c13b81a305c62f7a443c8871575434e51189b312ca3ecc4c089c902e60ba40e04dbf8f0a14cc2ef848b1df108ee12481b683cb32740f2823b1b7d3f8e2458fe2a1a3134c3a746718d7619c2867c18b1d7e399c36d50cd8f06354c3eb8f191c0d432e296860b0b52154a864cb651b91431e2d28cb0960f0c4458350c58096243285dc021004612843068e4717892cc64ee8fb3143210d47cf8b3118b93d964b2899b1f5a27244448c569193288c3df89ff13de3e8c4ee8ee711910c763df831d0fee2c0445b90ba863b0c747b1ca23116f1efc4ff89ef14323b9c7b2899a863b274c29c853b05021e1c1858c5b1ec6129c51182810f0e1efc4ff89ef143210dc77e8bbd072e1d4418e88b680d301bc18885b100d1430e3c285971961274e3c389d2a18316dc59350bf82aa003a85dcedb138a3b747194b5b88b22d6a7b2c43719b90c8e191895a9ec70a041e38f62996314cc85d857693a70be45cb828113a61e0468c86bd00951d4e7b28753196142f63c2859d0a662c6c85dc5730916395a0cdc19b140942e601880210c1a12645e250b7842e087420050b58b0a27ba857c789182642bc3ed50b38e8618643db50b19d8a41c2857cae31c0d423e7ce908f1caf177c72b85e682e31f940b8443180b610c22e8c77b0ba23b4448d50ad879a00d2716c5fd1c5942ae3a281810db511e67798a2b08f22602854c4f70959429e4e4899b18ae2592852c9c71332315c4b14f4383123d0a6b2c7e30c1e426476290a70eee14ec5df87db1aca429470350a78c1e1f8c63750a589ee178a851c9c705ca266278cc0311e3142863c583d90fbd427e25885e1043a42760778024a1371c5c48b50998c1e1f8c5e58c6e956b0f941f3822702022ad284bc6a512f942563528b8aa1272a2c3da81851f25424627d84f70852)) (q (ReplayFast.packedGroup 6 0x3c125e3c5eb178d360e3308e58809314740244ae986362ba26c0c6171ba5137e2c184de9ad31d8c83c467b8cba19ea6b1c2711edd13d627a8a92819f033c1d64d57850a3a3a334c7890cd1354e32e8e929a831e2474e4d2d8f123ad2695c7751b450f1617d83c499df195c75e4ced8d76390a45ec78d117933362c38d5699771e347224cb186363f82643c6bb2155320e328909898af18548234a47852a291a557c77b155d140e08a8502883310646b445278442149a61ac2710bfa2bbc5ff4bdf8626363a5cec63b025b04b434142cb80a228ca0e1c35d03850a4e1d38cba83371bc44e241598c72323a052c03b03c101ee5778fa080a301ec0528bdf03361e140288def218d014603d80a517be066c3c290c70a661e145ef85a10aee1e7472b8e1900a22e7404c8d4c80a31e1435b87390dae320c02882cb02b20a4a5efce4b0fda183c8408bbf0f6e31bc6308a770eee03bc07a87970bc61a7c2d984a70a21066e03d80a517be066c725819f18692f8635b87390daa396c36b419b814a01ec0cd8e4f04ba0c442dc8be10f3a2a2c3da87b10ef241cc1578063042205fc53f800e8337066c03d80a503ca3c9a621c34d17d52f7e0cd8a3684bb1adc39c90270dad079618c85b90f3a1dd43bb81e50e721b5436b8449030e2a2c84f41e5863216e43ce87870eea004c6728e4b17c2186430d8a8b0f6a1ec412e81e920ca07942428b9d0e4902960cd807b014a1fb45ef8b5306320c4477a4bdf80f602943f687ef03362f7c3c383050f3a15fc2dc8a37186b28644d98ef313fe27244ee839f16b52f7e0cd8a371ebe2f7a554caa90bbe3c8c36c86dd0efa1d0c6c04aa98ef614e45544be18b721e743bb85df1c323d8a5efc9b31456408c3568794978b1ecc6668a7a884f109c360474b898e1d2a4b0c5811db921ce27984828f2b3eb44a240a5833601ec3ca80a50f0e2c043cc83031e4d1e563079081177e1edc1108bc518c2358c1c740a5833601ec0528c6f0eee1e643ca8d2921c91e5603d8c6f0eee1e643db87bb04421d2c18b831118c1029603d86190c362a2c05285cb1276087452786dd0eea1ae43cb85b91725029603d861903361e541888b6921ae1e843bc80a48f2b25b477a831919ca1e643c290d48e37387c4f54717938a2f7c4b0419b80f61f84697807b0f061f843cb8799186a354c126819b1c960f7408f90d90c32186c54580cf19da29dc1098f6b0e36293c18c8d2c833701ec3c187e10f320c5c866407b90e601ec3c28533033616745f08af10f3a15dc16d80750e2e0be43ca86b7217a321c3c04795946e3d7c4d98c77128e222c01f899a8e2f01ec3c2819b0b3a1e745f090e4833701ec0cd871706160c5479387850fd21e5c3c28c13215e354c70687631fc51c5e38b831103351c5e0cd807b0f0a1c5c62187951961310e5b1807a8e2f066c16d807b0a661e1443985a10f2e15dc2b9807508c611843fb8e5718861adc3c0826d0596014400781590dae1ca438b87df072e28d44d990771272222c161899a9887013c61f84ad1cea1a12601cb3d0312074c0e78261036d066e5a9807b80f62fe40cd4685898e1b520cdca3513fe21cc03d819b13de0c2c3428c030f0e37e46198c21143130ce14087511ebe1adc5a58ccb0a723b1c2278e9e98431e742bf85170bfa2ef46d68947128a1a8c467885d15e62f448704c038d0a21cc03d819b13de0c2c5758b2f965e26ca5dbc1891f252e462918bb696971adc6104b3d8306360a597c5171432266c7738ae504ee20c435b8a2a8d0b01ec0cd830b15d628da0e0c1891cde1b6421f8e96833728d44ff898100f621cc0cd8b4b0fe61fa43c38df9146e26cc4f782b90d862cbc35b81c0837b09c428b8bff1b5a24e477e8b3d119e21740de8a0b0d5e1a120e0c35704e228647d989dd17fe070449c4b2f84e23d7c50c8fb31dce13845de419b80f62fe40cd496f862a35020cdca3513fe21cc4b7819b0d6e28dc4f78a1915cb160428b85fd0c7236b47be472d8b7239020cdc96d0e5a066c4f78517146e3d7c572894515e6245474c8f4695cb2ef4539899492df01ec40cc7830fd23762396c9ad13523bbc4dc89b10c7220c20cdcf85132225dc502819b1031054e62b89690b6e0c440a98ad280f701ec51a40c18b6e224203dc07b131226cc4e4887300f625bc0608ae50e5a28dc67786b717222cbc60a89471116429a5c8c76f1ec92cbe3a882f118851cb635b830f0e5a39bc2d98b1f8ef22b4a0a9c77502a52b9677989a5946e3d7c60a8e3d128e1ca44cd827710ba42943518afe81831f9c58080c092df01ec4b789898f0e16dc601496f934a25b458f8eef134626e44b78989074a2b9258fc9c913fe26044f7851712da28dc1cf899b15cb0b74102888b10ba053455d49a580f621cc3c187e70f321e5c2d980c106062e3a060c7e70f061e5c2d98b2f0fae093486683dd0d6e030436a86d71e4638ea448c3190f4120ce4a189e08ea71e0c717472d8d6e3cc203dc07b146907062c088cf03822b9462e4203919e222c62e842d182101ee4d9807b1431054e3bc8e6e80f721cc619807b04061fdc5808153112217f43be86b70d721aec3a987ab001e0c441a580630561080e03d8c330e5a139c3fb8d8d04051cb60cf89ad1f2a26a44dc8fa10c7224e446d89a482a7067c4f489e513ea27447c08b5b0a2a) (q (ReplayFast.packedGroup 6 0x161e0c484e7967a08f203dc07b14650c7654585e0847b074c0e7823d036d099e754828105a61b348628a81161901ee03d82cb09ce3be451a82cb00f6139c4c082670b0e0c744d9458784ce1a9435187171352269c4d68587135d1c5e13386ad0d4643a44ff89ef00a22f4c185862d0b0e287c4ca8a1719ba251c46d84df13ae332c7178aad0ef20abc0c58f4a8b0f2b9451b44e7930226cc0ec826709ce28d418ec9ff13de0c7451b8a191bda1e1c1858c3318410c764f781d900a218b450c8a3711923af418e8fb91e124322273c1d9146a27fc13384e713de2cbc51b44e7943228dc45b89ef132e145c13b8d3b16e5099e1858aea83b32e347258b3e80f726cc03d86ad0d4a1dbc3b680510c5a0b2c4bb8bbb18be139c0ec858704ba3bc44fe8a1714623cdc4a388db029e01d457e82672149161e5dd8c5f0c5a27ac4fd8a291ec2271450a89110b0e251c4ec88db029e01d457e8ebd0e2d07660288bd30d4a1a8c31687f713de3a4c6578b0103b2270c4e78ae513990766356876f0d4632c40ec8a1f142e287448882f11289139e02889750f2e139c84b897f1d7a2f824bbc0510c5a199433389771d6a1f847278d2911f13ad6028862d13fe27bc4e48a1903b328d401cc5810d621abc35283510bfa1eac49c893d119e236c47a8df11782137c69a8681007212dc0ec49778f061ab4351897712ea25ec4b8909712fe00d41128eb5130a1f8477a4eb58b021ac43b683510bfa1eac49c893d119e236c47a8bc11a6a15945ce803915613a4e7498a029d2b3a544a34caf944e28a44e28fc7142901ee4d982cb13de32bc03d89fe9d3b024c3ce407b80f601445dd8c5f1302272450c8a3715fa0e7c5948075128e34be46d814e84cf0c3c0288bbb03122cf40db81cd1ace099c157821b0efa2bfa657c2cb00a227bc03d862d151f28dc3ca901280f72a3c03d4c6587b23aa2547c7830fc22da44c0407b946a01443168783151e27fc02886670cca18b403d8a1905f2145c2fe8581006a0f6457e80750ad223645e8cad515e622bc5e890de80f7145c4bd8971006a3cec2fe8581044a1eac03d8939127a09fc13e88db11ea2afe2b28b9d15612a3e547819f13fe145c55f827713352afe41b8bd51266116481c4a8f9c5e26023cbc98712f626142fe90da8cd736a476b87a687e329e446b8c09157615940d28ab0859706f45194231860219aa0dec2cb037a0fc411889b28ee7183c3f687390f6d08c65fc86510c9e0a54118860f0fda2efc3db822118c20e3c07a87ed0d4a1ab43cb87730fda3394370477394521ce45184151904e21bc0a842318b7a18b433b865104621a8c32786a50d5a1dcc51b8d55151e251c46d8abf14062e9e26f89e0957f35544a28af3052a41dc39486d51e463e945154a8f9ec227ec4ec87c7111b2afc26f47738ca2194c2d98a370dc233943488943063231920a6c14d0d910fc64d982cb037a19443278a8f0c1e1fb43db87bb0ee62e3456d84cd1c4216cc35083f10f411dce3f6860f0f6e1eec110829518c20e3c07a80f90ee61e5e28885b70d411dce3f687730dfa1cb4370420184021e5a3b9c2710ee6223439690c1214d2a3e16581bd0ca218b45fc82710cee16f41188ec7140a26fc5018e33073e0d3430286071222251c4a2888110ba2bcc449851d0a3615041068327054e208c0a38804846309c44de89f513e60d34719839f1c6a244425f894515e6224c11841bd85962a3c6978ef9136627fc75a86a5052a139c4f786a30c5a3af45d38a351432067c51b85fd03792e9e0cf8a271db62e9c1ab8cae9a5f26cc75a8bbb0d5a1a94351862d17a634bc74989fb13fa280c39c88071ac21c82697ceb5052a139c35686a51a5e3af45118be1145534be14a84e70eda3bbc31687f71d7a34bc6588a190d4a1db474e8a3d0b0e2782777c9a7137a27944f489f509ce0e7c75e858713a13ad633286671dde3ad277ccb8d1c9623e2777c7830fd21ab401a83cb0fb21d8c5154eb59dde1f843c18eb49deb1ce43b18efb0fb13bbe4f7862d136627fc51a86a514323a763b682950b0217f47d089ab1272233c46d88fd0ac92a3e1658e9d13fe26cc4f78517103218b414a8271151e392c42e88af128e236426f862d09ce3ee475e89e2951f18b414a84e71d7a067c5474e0987963822547c271151e3c3c4f04e9d93660b2c4f7862d1d3a27fc763c51716c228da75ec5b9002613bc33a8125023632625b0cb611aa93a7674e8783146a1f8475accf718962e3a753c7390d6e293a74fcd5f14453a764d989ef13fe145c61a8a189d271e8c7c28a051c6626fa547c2710a2e30d45478bd49d1f098c0c38bde9d0311240124e718ec600d272dc81f10461ff4431805905460a9c1748176873b0e7478e4e5980b617fc2a44e459e7e2912721c05b0a910b261d782c890431db484447598eb22082706c7bf1df92a0e1478a8280cf0a1c0334da38d7a368a376c5190dd9012613a8048997b1e247064cbb851a32ea4b9c7f112e5136627484d896b732f40124735819a1cd2443c2dd110d161e2c38b5a9c831e2c73848f788ba23da34ac6930d2938f61418fea9c7707cc7404e3781f63a9a6f7c7191c6d2a0e0f98a8294430a0c510413d852a04f2537ca8114dd019e0108066989315446244dd9824e3caa6e9c7851df1368e3bd8f589b1f0a2c7d54d8d851e) (ReplayFast.packedGroup 6 0x3fe439e873b1ab10e463fb8b68824f0a0c694837b13f60afc1c881270f623ff46f1412786f62d0c49d87430e8a03146ac8b05144207b41f08127006210921c8c2bf06f60a0c17c8b3d055e3ff449d80c514410afe35b87391ffa1b5a11ac6b70e7208d47a987b5151607ac7ad8f57052717541a242358e7212c411789af1d0907960f289fe8457250c0cf41e5943227243c7807b0526079415f875113de145c1c887bf146a17f44c08361077209bc11584150c6e18ec406890f0ebe1ab457787aa845708ac11b8235110d105613783610bfa160428b8dfb11b61594375885c87730d842fe85810a2e0ee4316899b12861eac7728c2f12710ee662c899a872327bc0f28391146e1d6c3ae89810c7217f42c08ba3127224cc49e88cf11b62b2c47a8a0b029e2d745ce8c3887231e3c03d829303ca28d415fc75113f628dc7af86b70e720afc1c8871e83cb07944e442bf8e721adc4fd88070daa10fc2248d7d1d0a40920f2c1e51431080e11681f683cb26043c7807b052607944fd8203127227bc67c8a3483cb080c4a3848d03ca080c4a382bf177a1bea15fc9ef0406251c49c8415057e251c1dc44158406251c3c7841500f5158e72486d50dba08741088c870d72367400741e583ca2602246cbbd130d07961498203128e24e447989ef0f1e01ec0f2848d13f63e8c5d18a34891b105428b85631ad62a34246456399f23ba2246c581091a17f46f8847788ee1a02246c7c31479105651b8ee702b21f244ec8a2a83cb080c49c82930f1e01ec4f089ef0406251c49c83b903ca0afe67c8a8e83cb0a4c101894707720b744f7826f10422354442835f0a2e160446588d714f2302447f88d11152274c31b863913c62cc42dc81e50eea28c451386ad0856158c377856b034e0afc54c8a6706ba105424688028ac71ba42b18dcc93a715942b4845708ba116c03a89d314d6278a1dccbbd077120ce419899e90430ae482f85810a2e2082547ca3d1dd239524f0c78313f62cc44f090071745080e10189c894d70c6400985b9193222542418141089200c4289482193c62cc42dc8775144e10ac62e854b0bd2015c4104a278026225424284ed1736144a410c3191662004c75e85b90eee17846d380ac8407260410189ef1432236c44585170b02289a101c9ef05261e3c03d89fb1302080c51a8a19119e16044c08901111622041b085fd1be2282c2158965171e250c4cd8c0917d6068c0b4816b15761b641d086a315621bba101c78311b6233c28b83191662067c50c8a351f463b944ee8df10ad610b403a82031606266a101c8db0a2e159431b856b0222233c505890104de0b74535820310421bba514c0c50691053613782dd029a1dba513ca371dce35ac2b289dd08ba116c4a189d31335287e33383d70fb527ee3f085cb8b96279e8598e848527260451189c913fe0a4c6af49d9872e39b43c38289198e3b542eb8a8b0e7e26be25090371f7d0a4e4d789ef14323b9c51b89d9128e05645158e1f135e0a4c0f2cebd03c927662c085171116236c6b5856513ba117422d89d3063216e42f649d384de0e9416e8c10935f288c14987e11abe339471047af8f6e400c3dc429393021e3c03d831b0f5e0a4c51a47af8f5e28d24d2c3d7132d1ebe3d78a2286770cec464cf03132e00d445bc8c90522033466947af93de1e3c03d878313fe28644e48ef31f460d8445b89391cca1ebc515872906763c0c4cb80350ec607c446480cd20e9265e0178667019640a47d8800f12ef12a47f248b786c216043c188cf110237c42a48435116e37e44ee48c98ec607c46b486bd09521c9a19dc6651a46129c3b08aa715023c442f38e2721a20cec3914293943228dc4f78a23052627fa45bc99b08622faa410c3a11041151671390d0852716042fe8293086e2ca42a2810f1a5e23ca44fc78705120b4c70982d88527145c2c0829311ee10dc5948bbd046e18ac44f47cb8f8e1f0c1cb87958ea234023b7c26f074a0b74871462b8c72145c2c086e518790a4e31c85810bfa145c5d18939126624f446788db13ce2b2c47a8a0b05262afa2ebc6bd1b690ee64d0894313c50bc6552894484cf00bc06585e10bce131466d8e270c560d1c07d873503de12b400681f683df12a40f9800e82a32fe40a889b282a71e1c17c826682a326040f781510fda34a20a8c9890772014445b89ef0c5a19446aa894711161ab43b6864f0bae05444e68153133d0546658862d1aaa25144e4889315e61dbc10686a310ca36a41a88db905e21814193876b044a05422ebc9c7134a28ba1dcc8b700a218b46aa894711b60ee43c382f904ce27bc4ee84df13fd0ee6028862d116e27bc4ff85170f2e266a133c5b30f3907be4c080510ca218b40f7860f0fda0ee447c8a371ebe099c164c7ed2181099e65887950f9507be4ff80510ca227bc32786530c5a16f428b82670d461dbc35286af0d6223e44e28a2714520d447198e35073e24442f486050c0e1ca44a38945045e2bcc449820d064e208c40f81d5100a212c4338725006e0b242eb800f132e274c142817b03dd099e4f780510ca2193c329862d151e22dc51a8d55128a2bcc4a388db13920a0417c8787006a0d447198e351e1a17a43948267045e09241268ab91eda01d48628b351a6922de0288651146d1e5e13b8d3e8e2f17f456a8af316ea37c2162c8890589)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfe17f84370efa24c4066836b15f20d1c816871c85ff10dc3c285330f020bfc6bf462b851e003a257c30b031d10de83487ae86d71ed474284a11b310c2e18c8b5285ff12a417f8a770f6225aa17fc22f208a0cf211ac2350fee2d8c0c742f98fee063c3c28c4a85271adc528871b0bc9095e1498f5a831f063c4ff41d997ba1f1200dc01b0f55063e0c7825706162bac17c818f04ae27bc50c858106161e3c03d828306de0ac402b829507c60c6c0ec85fd1782233c49c8a230f4e1ccc77389390bfa1eac3d3858118da0daa0ecc18f04ae076451a4257831e206417c825705fe3c2450c89ef146a17f4206c7a706771fa449942ff943227bc0c7878f00f61fbc6fb8b891516086c12b8a37062e16043f78df70bd20dd41fe8405072e04ac31c8c0f0819095e17c818f0f1e01ec72582570f060cea12bc2f9031e392c50c89ef146a1e3c03d8257146e266c5118981086e18ac5de425794320f8c18d82b90f0e0ef414482ff165a410403a84af146e17f42c08639029e236446d8af311e6251c6368dc90f561a0c5de8b2906d6041c11b825685f3063c17c830b15d627bc0c78b8d0f1e01ec17c8ce103160c2c141836f05621e7c51a8057143216042fe8bc111961fa65658a370c723ee23cfc28307723d2a24bca810bc90be60c7881913de063c5c682f9092e2862375cdc3191d125e51b85810a2e1b0c7af86390f86251c4a288cf11b62bcc6b584970bfa3c944c08bc10536138224bc6390a2e2614517883104de20ca17cc18f0f1e01ec17c87830fd20f0c45b8a1f08e3348c01a42f993de28dc17c8a18877311c424b42f98772063c35b878f00f61e7c1cb82f920561c6c7d842f9831e1adc1dc879f072e1e3c03d84971d1236f413682910dd61ca417c800e8dd718e42fe85811c5a32b43758bee8f3f17f42c085171b5a383238dc0c515c1125e54084968d830c5c64a44718e7640da1dcc18f171a28d217cc4a9067a2f4c38f424983123baa0c7c9ff031e0ee474f41e587a637420c7c1e50772063c3c18dc71c41067e13d8804831f09241dc81e5033e063c3c7807b03ca0a0c1bd847105f228da238ca8b02fe378a17cc3b9031e07943c7807b06f6355c17c8edd0c72092477f8581001a0a0c5a18de302fe055c6ac874b1b16134426683971dee0f842068033128e11b446d84710f3d0be60c781e50f1e01ec1bd828305f21e1c15782b102aa3a7455c418f84920ee40f2818f033f3c2450c87f713de067c5808e050bfa1e9c4998acb0d81067e4f78a190fee23e45e187871f66067c360ca370c72404a0cfc30f0a2e16044a28bd11469063e12483b90f1e01ec0f2828306f6067c6f18d3d031e362c10f8397168617a477f89611dba0c4448680571782232c5658a37081b18e446f419f84920ee420686c10f1e01ec0f2837b05063bac0c28a8b1fea18b45dd8ebd19be067c51b8d8b1ebe0e5c3e4894711b61c6c3cfc5171dca1592206c78f00f607941bd82490506103429d80cd1b3a1e0471e8a2104221ee43c982ae881b1e3c03d81e506f609241dc82830f3e3bfc46a8de31a7a063c6c5821f072e2d0c3dc85e91dba174c2c082830f021e4c48680571dce2f044658acb081a237e7af87c891ab0a0c71e8347004634f47ee479f8f1e01ec1bd82831dd6061454588851c7a2d0c26884c7019622742ef88d5001d1e66066877b0e3a24f42f343918a2e2d5a124c2490f0607943c7807b07720e4419d4415861e3aaa1c8c7e11c9d09263c7807b03ca09243ba877b0d7a1afc1c8832f86f60cbc831800e865f2a2c5a1873f16b509261dc878f00f60794141832f03e610543fb87991ff2059c3cf8b01036a092412587488f3f27bc394878f00f60a0c775830f06960acc02b8a1911be28d23ccc78f00f607941dc832f082a1fdc0f9817b02fe2c0482a8d5921a2131c5538bd30922178c3bb80cb19ce32341558798882b07cc141837b1b16355c1a380c514ee378c7ab9054865f1e3c03d81e5050610541978de306f20ddc250879f001e14ec066890f0bce34947d2432f8f1e01ec141832f031e34f410f821d1eae0d02197c78f00f60a0c18781850f3e003c29d80cd121e40d41978d250cea3e94664893d89420de2487c74f21a22a7a197c0cd0a760a0c24890290bce0cbc2508ff105611e7e254853911a21d3c86884d1075a1e7c46acceb0ce9234629c84a914a23fec7bf8f511c2d1056141837b1bc60a0c20a818f043e3d5c6634415830a2a2c82d43b991a210541dc89ee882b079473a831100c63afa1dcc8d10d761dec3c7807b03ca0ee420a81271cea235450c48ff8d72003a46ac58103161e3c03d8283019a3fb471e862d06960ab402a80751a6a23645798a351f661eaa468c78f00f607941dc87830506221e3c08a810306221a410c0211041221e36b86d909a23f72410c01f0e9910563c182830d6e22dc37d8821036a105435b82830306416220ac2830829208635b82f9167a2082442c379004a031471e48218f0e3d7443a889c87730ee43c7807b03ca049c3fb83111946067c51a8a3713de286428b8f5f177a17f44a28a2b0d5a2f421dcc1e50f1e01ec14183b9082a1ddc24b875f8622123224bc6b70e7612847bf8fa514a23d4424b85e7019a3e9a37dc30f1cdd123614183791b0a0ac40c5806b004910565408b5087731adc141818303e6) (ReplayFast.packedGroup 6 0x3fcc0ad800f1f6203145708fe90dad056e25483ad1c72149c7ad40558232028c0c78181146a113c4cd80551e123c2c4b58f0d0f4e0d2c2f48a931cda278c0ad889d1aae2e3a0adc2830bbe378c3c0815b084d01564cd8a3500aa1dec3bf85390a76003c0f9871d19ce0f843938e3b0bba206238ec53b0a723ec46808c8d0bba1d441a58fa70e523c2c3d48933159639b43e24055946a198c22a8291019a40a45498781072e17a438e87990696253c02b805500ea1eac49c888b1302049c4e44455801e1af425483ad0c1a115448d88eb212211aa285c7c509ff2514579900a889f2624051432f8512175c331800f019a40a42f384a72001060622783970146060430685e9031e0cbc3af8469201e28da234c94515e6272451a8ba31301113e05181811c720cbc0c790291fbe20cc47f800f0d721e041418b8f030e1b5c3948a371cda278a0c0c32f02322a4c4e9877b13b222740c083e11e0e05f45c7418181462a4c44e853908d21dfc3bd87652002060406285dd09fe142c22785a10049278e7af900d0f8906060c785e31e4612644f1801f03ce06041a386d71fba21824f1c74d0da927664e9853908d21dfc549832f0eca0464051818f001e276406285dd13c60d040f381ed004a00d428584fe93c71dec4f18fe913f7218436b49e38efe1dec4f0c6fb171d27662f1822d06923c8c0f68157006a35d424c874c93a720cc7948a93001e1ae44d7c5a11fe923fe41988ff1eb90cbe051818f0d6e0cbc3088e3915c240cc7ad8f57106612a483f432f95260eb419789af018a17745708fa6935f028c197877f07720eb42278a930d6e04642f184a70a221ec444f83e11df6206457080f50b6e1a6a44fc6b706921c6436a47b1a002227a197c3ad15261ec208cc0a3031e032c19781190eea1ddc3bc85e10bce17a43068e391aee3c8c2d0899b146a265c7848f0b12d61e9a4cbcf5703d6149c1a345a18db2087c36a41198146063c19780cb0b42266c51a811919d223e47858f5f12d63c343d3834b0bd22a4c7d485e12042127428a877f001e0d0c1a38157072e378c3e2894710ba25de137898092d724cc56587af93923d7c5b6473581961ebc7d445d18d32032c5498ef70bc237640f7877f1c760d1a08cc0a3031e243c34c85a1146a0cbc4cd8031005e1dac2db81190bd2174471c866303d6003c6ce873500c621de1a58057129d046608c80311dee21dc34d494f9392260400dc26f05ba006a487c699019640a444fcfb1001d1a66017803112ed168601880a30b6e04dc2d08ddb002a1a640578123062202a471b8073152618346054699814616dc09b80cb031e40a40948e750d321dfc1168e391e9e1ebe34d84c120411a662db8ddb0bce1e044198f23050625e22d0c031005e1dac06586b70772144434d86111c722b840f58f5720e90cbe065802f07a2020c44f418f8fda183c5df87af1d0a13342db86988147063c299878501461984028832f0b4230642bb846308c238043f08e1d121e00d41ea9029001e20cc70b879d01321212487c031152a0f5c4cb8ec48147063c487894f0145243e4878b8e92c3134c3a6494f8f0a1b0249ec01317be074464e81551cee0d02487c0a317da063a468c1b703a1210e0d681d090671aec6f44819a09a0d1a3f4c5770ae6020423087b19cea37a4007468788461a1a3cfc93d0e451a1e2998dd28cc70a3c42144c992722e8a241c4830902132428944afa14e26ca051c0a3065e12bc0c787851c5e3c9a32fc2c3007e3b8a051c18f0b4a028a2b1c5e71c621782051c0a30fee2c5c0c7454585120f3c70a40a3814612bc74f44438dea258a11ac2dd05c6253a093c2dd1759028e11a818f024e028c2d2818e85ff186c5458b931276061c36e42f98d0e2c9464740a38f0a1ae429986bb001e033417c865f0cc600d43be80811a5601545f18cf701460bfc6cc8c3f1c32353217fca8b0f6a078c6ce42f98a6615cc2bb804f09e6179a093c18f0b4a063c11a84af024e14cc3c28781051e0a4417f865f05f2186c49d86190a26003c197843f0ac50be629987850f020a44147800f024e0be449d80c50bca30fc4bc432f895e2e3a17fc7850a66003c2b9841712f10be636a87bd08863a12133c61b151624ec0c386d6846b063c3c28533046a0a0c5cb8b510f02175c197800f205e03343cc8af90cc6400401a8ce703e236741bc83770942243c391423593de063c17f87a3143217f411a86bd0d7e003c81780cd15f2400451b82670e3a336c5494267819a2be4316866311be00d41a59050846b08d417f87a3031e1e1413382f9001e14cc6f442f9831e0be42d0823505fe1e8c50c87850a66234423087290ae60dac3d842678522099a17cc18f0b4a08d417c82ff0f461fdc50c818f0f0a1e8440c88330f3e1ca42a287e9121a197c3318d8f043e0652486c5330ae6122c2ef4819846a0bfc3d18a1911a21ca42a28305075a1ec651b862d0f61099e299902f019a2be440c80cd15f214cc549826719b61514655803491bf2fc480948d584820742430c221072920ce299800f205e033457c84670ae62066331803503e23bec6ce8221121d0be617f87a305f11fa66df862d1e161ec66e489331596404a3cfc1f30a66361c39084a709161dac1268fbd0ae51cce0438b7685ff08d40c784af05fe38121b5c28910c20c14190865f2001)) (q (ReplayFast.packedGroup 6 0x31fc150855f179210c424b41678e521c843be8da310ee0d1a08cc44f026e0e5c05186a10bba28d451b81910d6e0e5c08c824d048a3bec39387290e7a2b842548e39018a10a41a5846b0f5218b449c849111022a047838981139205a4869411987721adc1f081b50062194c06586990ed6088c394873d1c72391c08c90151bb21dfc38c834b02ce1ea40b489391102260486989c88bbb028c02a844f015e04da2edd00f128a2bcc4c08ba3139110a640c8d9d0c550cf60178033150205f47d742238ca63d5c71c8428815f16cc0098319015e0f84019826882b728dc7848f5f1c0a1f144a28af30f5227241b08d20826f056c0178033089e04dc02a80a3044609a47028a371cda175c316833d0321175e7028f2d2025125e4e2814d12f90cf60f89029092e32341a0800f0efa12a41d6833d0e4e17a439487511fed125e81481f1092e183471c85270bba3f7c53f85da892f40a41d68335001e175c35f8cf51a0109a62d9801301820c6451286971b29088e0ad8033089e04dc05180550b661fb430787bb0f6e10dc672837d1d0a1d943a5826b0a1e134424b824f03660034236847c82b7113c09b805501461a2c34a81b51c0a28dc736815b03233cb4807415b84d20a4401a864f2052056c1478c8d03e61afc2eb816682b71434327800f0322117c35e83ad19aa056c2f48e390ea207ac11187c50e522d9a34ac0a30b66004c06083190d2a1e747b990ea8d173dcc0c745db8cc6003a2e7cc4f0a231b3c53742918ca6243a116c787167504de05186a100aa16cc2e781370a2200cc2ed868b00160a440668819045a0d241ca80211c7212b424b468b9cea1b4c14781ed06820d242eb80c513f5176e01986b703e2176c125868b0da61c6e1488b408d171a2c64646d392f21b3e21f800e8bb707c435b87490522176a345c28f0bae36322edc1f10d6e34043938f1712f114462d989430d4204dc0da85db006a33dc32787750eee1de4814868b0a211a86307871a8d171dcc1dc80351b7a193c2538f4102b6149c8148fa68bb7250c0da85b30fda04dc01a864f2052144425381190c2206ec71c45119cea1a2c3508511087e112436985db001d144636c897911c21442350c6d50dae10fc4708d7f06811a2e34586d90daa20847f4468b887e11246bf800f0bae1b5c2edcfb50e99175e4708a291fd104de32980cb121e04dc81487351cea38e47ef8fd90b41173e4a180a30b66004c06083190fda17340178d950d2240a404680f28b9b3aac0db817d02be359c0e9449783da0cdc24b4511851e0d0227fc283068234f46f1446b8f8e2d943d444698ef21dd40f8874888ab087c7ee442981962a4c7d490210bc207bc3bd872087e338e47fa42938eee35dc2f041bd952607b40f18ff5001d0156051878f00aa05460de815081c71adc556838109421cec728405581462fe405180550ca6193c31680e30bd2173c3078e3907e200d451a8a370852237c149834b05062062214c289200208b21f8c0a301c6183c71c80550d1a18442e6868b164e22740ddc6b703d62b8439240e381460154327846b0ca618b407181bb07e228dc22a80351e1228d47e084ff11fe251c141834b11f6206406685d90bb6378c0b48b070eea10a4007817b171d10a647c842908561b3c511445581461fb42db8891171d0fc60dd80e301460154329864f0c5a051401a81f1146e0a4c141831107e21dd422a83791ab2361410f8d7888ab0a0c01184a1206a1c9c3948ce7195223fa1f8c0550c5a038c0dd80a3146e2c1c149c99b13de404c4ff89470a2e260413790e910b906ee07180a300aa194c327862d0f0e06ec51b8293006a40047848a3509fe3aa45c742938592028a0ddc2890f0e028c02a864f0bae400422a8c250d7e3efa0a2c7ed086d038e02a862d01461b0c38d88eb0eea1de43c38293146e278451a901308d213fc4a3894d133612fc4c087a51102222c40b89c9074a06ec55d82dd17d605141f38d9f02ee038c758429391d61e1c3bc87770eea028c38d80550ca6193c31683b90526144479185db113e0e5c1f08245044a3bec40c872915c20d2c1bc8ed301ea23fc4fa8a050dfa3c7c4e789a1130e1e1c3ba85b70d421e4c05586d9011a05a401b83f110fa2faa47fd013128e251446d8af30f52280c5d389f289ff13fc7dc48eb814616dc3d8cddb171d1c6e3f689e70f75115605180550c9e0a247ae88750bae17643d8405581462fe402a41818b422a1436a4119875a2a4c7d3871b0bc50156051818f023201543bb87870302266c51a84551e1223e47858f5f1cda403c4b589450f4e24142f485df090e1c4451544558ef21ddc3ba84550c1a38e40f585dd19ce0f847ab89971bde246a2eec7790eea36f46bb85270baa1c9222aca930bbe3d042488455006a2a0c655821d1ff1060602a87870ef21ddc3ba81190146063c0c085dd001603348148a930bce0f84306803309591776051818f023201543ba87770ef21e1c0c0889d0bbe177447f88eb146d23fe0068775203d23ae7918a3508d239b44f1900f0e52266c3d289470db62724440816917d626022eec0a3031e01543c381190eea1ddc3bc8181113a1774007489d814617a43068e390e3a11a451b471d83163f72234c4691cda403a2eec7770eea3ca44d74181814606041f08efb0e7a109e71c849083030ee405190291b7a) (ReplayFast.packedGroup 6 0x298c49088d70ad2095403c807715620c3400981430479175e3c58c6489cf0624186801309cd05fe519866100a218b452289ef14323bcc4ff8a2b1392260467186ad1246248446b904b0a5226cc03a83d50bae24541ea826f13361e2c14487811cea05fc16c447393ba11cc0b345d78efe17645508a8089bf27a44eb84df13f1044e401839b0225027e200809f07f9144e28985e68ba31e2c1ec81af05160b622d9c78b10e9167601884a71c5109a613487de8adf291c5248982839b061c0e6451389e6107c2b1450b9d8a047c3ef44ff8626336225dc1831ae9125e1ea9048852306f467e405180a20a44296844b0b5e12462ab80651cea2dea23eca3513020d5c4d94455897612d4340444f936e412c4c24431888e10c2221c3f307ee3652218c52d1ad910a61e587630fb910961d685e108ce04744554423972222ba1dcc2f705a50de62d5881a86d71fec8574339927600943de821d0dad0cd61448c63141106d63c581b4865f39d436a428f851e00d40f68f0306810c8e1868e6e80a3014451982f18dee2772148c051148909a63eb83cb0ff5095e09a8c1e8433395c2568563004238920dac28b1535014602887831161014610c87830a5a01443308597036a1fa412b41b580a2165c3c187b083670d8400d405184322fec3f3852d04d206d42d6844b16f606cc3328e75019a179c70c8050836b1e0c0da42699c421e0c2d682579bb63a7a10cc31f0f0608642d881ef0f3a0c6412b8aab21860244447844b0ce5095e3c185b10f3a0c6418f81ef0ce62e3c2d6821917f61f9c18f87830a5a229c22581b316f6184c2ab80311e321adc73a80ed21521f7a11ac0351a2e235210ccbfb0fce0c7c3c186610cca07bc2d881b51bb606cc339420380ca155a0f7c5b11a8906d62d887b0836714b42d688a708962dec3098da10a2611f20cac8b918ad063e4fe8e9907210606445812682ff090c38d416793fe3bcc2b2416584060d220b0c0cd152641f4605415b8c323a14545861b14ee07ac12b415382a61dfc76a873f09421ef47dd85e282a71e046db83350e821ef2051c0a3018a24ec36a87bd02a3112474240a38bc610942618684809f028c662804e826f179c06683391cea1e0208cc4f71066179c0668e75212102be18c8c8080ab0c0c2a2405189e611f2027c0a300aa2bc405180550c9a01443c285330b3a15dc7ed818f015e0a0c3c084230232118c569836b009e266c7028137146e288c7af87af05e2110a09bc2830f022e5c3cc800e809f1e045a8804f1ce90466051864d00a20a0c2998fdb0b3a1e14486848b0c1a38e42f38379019a378c0bf800e815f028c02a864d00a2063c3c285330b3a15dc7ed80af0232118c23081370eca2f5c007828f0f0205940b08145072e0c2c0ad4145851e3ffc1a083490432402209bc5330cc641b208cc0a300aa1934028818f015e16743c2890d0bd2046409b8397146a176c785413780aa028c3268051031e14cc7ed80af0f0a167448685e90232051424585e7019a04dc5c74145946a3c2c73685da826f1e146e283031ba2108c00741198146015432680510a663f6c24585e7019a1e142ce890d1c723f9c0c780af0cc60cbc007868714fe1c9c3948751146a3c2c736850a815f14cc326859d0f0a1fa42998785106619347ed859d121a122c71c85e7019a003c73a84170b410156051878f02a2028c5fc80af1d3e046409b8153028a015405186a10302059c38e874c82cf028c02a8119015e04dc0a98145030228dc1cb85b30c1a143c22484c708fa366422b81b50eee177c3168166830306cc3ba8e2e82cf403c4a3894511b624044cd816703462294515416792b60c8c4b1856f114a0af448a4145814605140c08167032a11543a741958c1a12847d48d9919ce0f845538245001e1af439341678506059c35f86bd001e03343cc864f0ca600d467382450f3e20620c0c6b70772059c39e8e391ab207c438c8fa907c1059e77d8f57032a40d41f08e390a7607bc7d44153826e02bc08c80a302a613fc1a5837b06f20ddc4cd8e0502ce3c344998acb0f5e28da0b3c60d1c0a12846cc81810e5228dc73681670f5218b44998ff51596003c3ca87c4830312846cc9037045e003a0a9c137015e046402a81530eca060451b41b38dae1b540c1818b089222120c0cf5f1c5e1ddc3ba80a30ebe0c4401080230c1a112459e826b03021b540d985df0e5218b47b987c3049e25140ea8905044728ac3568712836b0a0c73a888682a70ee47f941378232028c0a98054815f028c02a85b3045a02bc09b41959df63d5c1f08e390ca6124209bc119014601542d9822d026e065451b85b3061e1e843f6828315a61dd437d87471e1239b4807894515e63c343d3834b0bd23bac5fa8d57030a033400788850876143c24e84d4832b028c2d98ad3061e1e843f687771fe60a443068f4104d1059e736846a826f16cc18787a10fda28d208cc055014604dc1cb844f023202bc0b3815b0fda183c3dd87b70d160df47428331098e06542f2877b1e0e2a020b3c0a300aa04dc22780af023205144cd89ef146a28dc4ff85170bae059c0da8981139229c41378939111621743528496836b1ca477d86a3139206463b7898082cf18b428b8a3707c200c406581230ed617442f48e3903d6059c3d38981139224e41378c29046a0d8446788811116))) (q (q (ReplayFast.packedGroup 6 0x1ab4134c0511882177449141c392da2e2a0cbc99b14c200e435680511482176c50c8c411246248456a8a790df21bdc4e489dd12ca291419780a30b96065c3e981a704d1065e0aa86f70df2310449088d704ce145c192892315aa24b440b8a791252240c43f89dd12ca20bc051839701d204640cb81a50dd215ac15e80131d560c340e1898082331bbc160845b123d028e5228155007204643b480a2865f1bdc37c87510dce09a64ee8965148a004c05183971576260418685868147291408c87df0eea028a133c45d04d1046613387df09ee0cbc2f48a8b17923f7c2158118865f2a4c2f18e75065d099e3bb877504ce2a4c2f0832f8b9e031449d431d8502020c1dc427d84fa3b02147c82b0ffa01dc27242698c6e095212dc9b1073226620aac051009e055210cc7fb0fb505560aa8a3282e309dc10c4161948219920aac03902c21d8c0b8815504d21e244ff421986a234da0b0c039006605840aa817113fe1e24017826906d6381c68b8ebb00a205840b88039136605544ff878904d20904019802f1a2e0dac4f78a19146a266c52288a113022b44521417182c200e40b8831d148907ee2f4854882e305840178033007201440fd8533215e1f940b890a107b2345c65d8e29090e30fc4f78a19139228ac10c8d51148a0bac73a8fd51301086635683d9006600bc8508d1719761d4449189050e221ca41978a4482e300e4019816103f6086485787e50f1214cc01789b31392266c7c1827705ca298c4908a79058601d4455857704b6002c0b842198f1214cc028857f1f8a30642bb8461043105860b083d502aa00bc019803913fe1e2464287db1a2e091c3fd833507aa01440aa816113fe1e242998039205200bc0198a1913de28d47d1899b148a39d47e6898105c235444918af30f560d2c147800f02fe0bc20b0c039116e00cc0b081fb82aa27fa0b0c53302c207ec522417f88c239820aac15514650426084817e82ab014401c855d1482055419e89ef148a12d43b186b7214209a43bc8a35143226cc4cd88a10e2e260449187910df20b6c73789648a530b9c17089690646261225ac0510072055419e8a450aba29044f78517005e00cc25a8d17048228d450c89b314560a443568791186a1be416d8981159e259225ac55d1482428413487750ef228d425a89230f22266c37c82db05c225947378980896b145c38b89ad142e37d44ca434f85ca19e2076c0ed0bc10cf62ed8155116e15740288a41148a1be451a8fa31456259419e89c90c56322449189810f220b8416d834f13350cf6028803902aa0f5481485db148a15745208e750df2259419e8a351f460f8c5d487fb13021f741418aff0312091c67683410a4e3ca436c434f8f161512192c63b176508d61728a5282ab05545228f3f139105561f1855d00a2290401780330072055403d8a45063a26cc1488a630f220bc437c899b05b608d44b2429194561ab4017803300a2248c4908fad052211e218ec02f00661d8c35b873919963db47bc8eaf1f1a2a0418e4235802608d485042918f1642841ec8d1704bf0a047b3415594660f5445b83e3006600e45228155048e1c6c0fdce7501470bc437c80a312c905562e583d5116e00cc3ef87750eee1de40b081fb0f6a0dfc3d9837d037a3edc72f86db001e05547ff817d04d507ee14884971515028e13380a282ff0d3c1f281fb064905c629c841f1c5100e601c8e7281c7160428b82e51752295c4078923124224ac4088ad515e6235c47a8c6d1be21eac40e868100ba12d41b1895280730144027866113fe00e40bf80e30f16176c45b866100a201ec1e583e3148208943168517143205c42fe85d70f22291416d86c30d9a2a045a5898113662ffc61a89ab1272233c46d88fd04a905c60bf803902e228d2071c66113fe176c0bf88b70cc2014403d803902e20f2c52087630c5a28641f18225146a17f42eb87911336291416d82e10d6e260459e87171996038c46c88f104aa14a4340868300f2136c095847507f6035c12f80248baf17f4490892b1022235c47a8c6d04aa14a4340868309b6175a01cc0510cc205fc45b862d00f6184c01c4665937e41bc57a8990838b27944de89f3134e263c1a88f8105ca295c13b8365124624844968af3112629e446b8817041a0c9c1948d090296071455a40398ff6383c4f78a1913fe27244d9899b1f0628d401c82e504ee3842331c99f1f962192309c17f180e05fc45b866100a201ec52087630cce19945228ccb0e7209744038f6d1ef23abc527898102d22a04545800f0f9e1e0425885b304da0d2c52488cc82ff01440278a330cc227fc3308051148205fc1f182250c5a0bc423785db0c2628645158fb3146a291437c89650c562364478852904aa1a0c340845d0206203423a88c70032141a315c51715aa2bcc48a8bc10f56015c1a5829b1d9a2602309ce4502fd17767d689b28bb701444f745d7820611d22b2c9c3135a2874835866b04fa36e43028a7c83bb0d44491892110222bcc44988d718da36a4398872f103e0774457856504fe09f42eb41dd90961dc42918b9103ba414a227c92312422bcc2278a17136225fc67d8a2e889f1ab422785db0bfa3e822edc97b209626b22ecc6f113d5175e22d87fc82ff01440278a330cc227fc522866102fe014452082250c5a27bc17886f912ca06242eb85171336) (ReplayFast.packedGroup 6 0x1ec0848ae31826032409b8d83094614cc3c485731156291464283ef07da026c040800f171e05f40e9413780ce01ec23182f08213042403385330f1200e473082f08213028c03d80670f1200e427d8c3a814700e4033807b148a028c0848533036a00c43c48155026e2e143348fc8826f00e4033807b148a14cc028846309e611942ef82ff171d04263c4853318b20a2427b832e8147291479f807b00ce00e405180c995c63c6464240a3948a01ec0338789007214cc05185730b46019c01c85330f1201ec52280a30ae622ac0aa88331e7e026c04e8081001e128c09b85cd171d028e3c4853309f613cc09b8c8480f7028c03d803902aa019c01a8a45134a1e242998051010a032445584252116119a051c03902aa019c03d80a30a661e2401a8051148a2f84064c085169901ee01c815500ce00d403d80ab8a66048c08f85131155028e2998db70e8207ac1be8d9d14fe3c04646800e80f71da4642406780a2032403d80c90146055401c815301561d840678d230fae019c1e487fa819f129c3ba877711ca1c9c2ce800903e902ae028815301920554033878b019e0f244ff89ef146a286401a831d0bfa145c5208f491272233c54b82fd010604d40558b83193616ea074c0bd028e0caa067c03902aa019c3c581531d6e0862033c051014603240a98a45019e28d44f78a191366266c35b88a10df22604178896515fe06241838ae10db22cf403386ce819f028c52286b700a2054c0648705148200e42de8161038a042410c80cf034a28644d980e913161c5c4918a6281d301442de80e905b6292459e8c16834b28744e689b7133e0b94074410980a216f438281c50d6e1de40848a190e2e248c3c88a490df20c8c11a8954821328744e689b7133e14a4074c5170f22248c490892d15aa2bcc4498a7911ae205c3318267064a09dc1cc8c5501d20b0c0d381a514ce01dc42681090a8507164f489f3038a269c4c789bd1f020d441a7415382a627fa0adc1691885054e05180c900a2054c52286b70e72201c5f085b30daa10fc37c800f02fa25920a9c0a3019201445208a451e7e1adc39c825d100e1b544b68a4902d210ac3c8892315aa21fc4f78bc90bd212c41a582a11301044e3c583d31a46243c01a40c9814600e408980c90eea1ddc3ea8153094e3d5439340c98192028c01c81530ec230ea0a9c11302aa3c02089c0a302261dd43bb877902a61d8466b8a750a4e3b446de4153819200e4051890f02aa00d2089c0c90072028c487815508e1032601c80a30192044c52285cb0d6e1f4c0ad8152822700e405180c9148a1f7c35b87391cba1c8481884b081931ddc3bc84371b6e1f4466340a39466032402880a31482055401c81130f160f243ef876909ee27fc13f8a45051e1e4416d82f10df20ee44b282d31ba22a0472b428f80a226cc4f785171246248456a8af3146a0a3c50b8e991e4a3d245ac834b05e60a046f9428f8d5a3e8c23c82f317a109fe064811300720f243c587df014640a413f81550ed2291473a82f10df214440d5896484ff0bf46f3411393fe0a3c0518051022509ee59e81b6822729044f789b30a2e28d44cd8a451f46286451586ad04ee044c13f8e2b10ae1ca413d901c851f27fc0288a41014603244f78155146a28641e1811306de0a0c1a0828f1489044e515899b13020b84089428f906a060c0c581f684ff09dc3c88b8b1246248435986b515e629e446b87ab0f4e0d6c19283590e5e038a0eec99b05c22602089c5fd0a2e1e44407892315e626043d3899b04de11ec02d872f0e622e2c41186b313b5038e411881f100a0a3c03b8232819328cc4ff836b058e00e408980e300a2028c520815501921e4416d84b504fe0a0401880390f16291459e8a811e9a39d40ee807f1a31077602881dd0312389c7348f92889f25940318f4284ff145c13f89c3138e268c4b886ad186909fe3c882eb13010326089851706d60b1c01c80a301c601445208923125224842278af31206235c140872b019200c413f85e90bfa07740cc427f95e63e7a064caf30a2e1e2c0aa803900a2032474c85fd1f2a2454356803504fe0f6c2b287df08b61d446a186ee81930144579872b02aa00e483587170ef61ae435d8563001e032401a436b814628d20eec28105ea39bc7a1877b01d9044e05182c701c6014452085bd13d227944f989ed137a269c77884e50c02180c2ec811305d60bbc4ba895905020daa089c3510f2224d40ee8731022619e2272cba910ca25d449c828110221e4437882ef13d625641b5c18906463cf419ec0631ce90b1e071878b014600e41e9821884f710ac0c486dc81c7014452080a301c5065e0d3807d058d038e4f78a1913fe2724515899b146a3e8c3568a6305ca038c5c589231252248431b863b04f609e456a8af3120629e47928db90f4e0d8c2a1872f1046069c1d087550231028e7228a33139227fc0cb80510072286405189b3067a1be4522836b12c90cf64c084791242338a051c1970f162864028815513de29041e9833d1302338c4918ad50df20bc40518964896b1e2c22eceb71d150dae69490931a520bd41b543b98efa0a2c146851086d706245548189178a3e4a197c781065e179a19ec37b1b16097c7a2815d066b08440fb4197832e28ca197c0cd1ce9065e51589ff032e0cbc4cd41c39492070a197c5db14c2)) (q (ReplayFast.packedGroup 6 0xe432880811eee266c024807b0192019c04085db007219447bb90b901460b6c1708981155a02ac066901c815700c401c865101561f5c5e580ed20e5033671c8a4504c609ec0e640a38d5a00e43288f7704d1020606480390ca201ec033808100a2028c3c587d70d5a02ac2f48e391f3e24e44678811019a0b6c4f785170b0a151c2a4885d148a10ac02b8299219e2602066cc4113dd02ae27884f7006200e43288eed01d61a7a033c07b009200e43288067198602ac01a40678102032403d8049019a27f401a89b100ce046401a876920e104664cc827700a227b42c289c721460e6452b802986ca248c4908af3112629e446b8865041a181401440cd80f601240668119006a42c44df41198192012403d80cd00a200e43288111023200d43bc87752162268c4de898b04ee1ab45c581c305b63f0c737819a82331da43eb411180ce00d2066c0c900f6012402880390ca20f8c3b480a30f161f5a064c07b0072069406481611985032651580c900f600e4328817113920f0c59c87db0fba1ddc27b8a450bbe183471c8e89042a0d04108809a81930124040805100f600e432880c9034a19dc3df85bd006a135c4f789ff1336161452b8923125224844818a7911ae2bcc4ff8ef31336161448a86ad05ca046448f845b02222f344768079057620343aa80cc823336e408489350f4e0d8c302882282131cbc3988822819b161428b891f0232116c15e8bcc81931e2c1e987da80f7059c024807b02121e2401c87eb0ca2142c01a8d1d019101ee01c87eb1392059c01c8789009214cc08480cb006a033403d84f31f3a17a4232800f08c6020402889ef13ba16445228ba90ce226020b3ca2b13fe00e43f589c90102059c02481a705d60b941778981133629140dac28112ca113c0de41a7807201444f7858513660d4477987eb0cee1efc2de8c41126a248c490872f0e622bcc46b8db9103e23a40d381b509ae0444356891508b609f20dac78b0072194422e41a7912626cc4cd85dd1f0609dc385832682cf28ac0b389ff00a242d20b3c9ff00721fac4e4803901021e8c328816705b60bac17282ef1302266c4b2878b07a607948148a81001e291435c8fcc82cf00e435680510cee02043f5817109ae27bc28b8031009219443df85bd0f222e2c491892104da2b54579890511ae36e40da84f5200a07140a181a71336181462c86f10ea207d43988823103e22cc474811108b2116c6d9411182ce2f34088864a83eb24d4111834b03aa28220dac5e90c1a06d471c41c580721ab402886770102135c4f78b8b04de26043c8892315e636e41368517006201243df85bd09ea40140d38605148a39d40c181c5180224d20e2c7911242235c4918ad504da145c1a58363056a208c40f8057123e23a42a5845b080e225c32541a7834e29120dece75064506d63d18791101e248c02b8af30f4e1eac4e48f0906c23cbc4c041a78f22248c5798ba9101e1eac4c08057069636c20b8c039009219443b4803507ae032c0b887de82c3167c55140818102058451a41a5807219441eb80cb143e05c614987770c1a17820b0c049007219446b2803919061da401c8651028a1f6c3078c8309ee3bb41988bbe82ab0d3468d8e5a81c700e43288c83028a09343ed404980721944024815502a6038c51941558f160f643ed41539986093460940e380a200e4328804901c627bc05183cb0fba26cc4cd89ff0482092c1488a4518821be4170896515a22602071ca33009200e432883d50fba091c3ed877906821ddc0718e890c1a177c2608abc81c7012401c865107aa1f7412387db0ef20d041a5878b1986054c3d1902900a227bc51589c9133627fc07182e50b0a24d41bb8a450e520fc4843809a82a7054c51a80390ca235920a9c049007219441ea87db146a05163bb80390ca2183c6374049809228ca084c7890a6600e432885e10a261a4c2b94049809200e468e804900721f8c3f58109146a04de3c48533007226cc4e4899b04ee0b9409b888912462ed452b80750afe2c6a09bc9b31f062bcc44980390ca226cc4e48171133504260248a4505e21e2429980390ca2167c3f4407b8f1214cc01c86510b3e15ca024c05100721fac03d8049021204dc1658982826f00e4328805113de27fc4d989c9130216141488b7c821300e432890a104960f643c5825e809300e4328807b2142092c12383d90f161f8c3f582891412379c16c834904be0d2c16d8075016603141ca81f9146628d44ff805113de161428b8c41179a248c49689810092116c5158af3122a1eac1b48273161101ee519805100721fac03d80a393fe27bc4cd85851456298c49186ad0bb901ee4ff899b00a200e43f587e313de01ec3e68651148a0f548148e75014628ac071c58514921e44491851712ee2452051cfcd1502060c557408180721f8c51a407b948a0f5401c86510fbe1de43bb87e3205201ec12183410102026c29382210e9a131c2ef409b8eea1b5a040c0390ca242fc04083f080f70f5401c86510fbe1de43f190290fd600cc03d808107e238e400781bd03060512040c21d092d00a628b858517161abc35880e30052419a03dc3d5007219443ef87790eea00bc0198d8d001e0fc424b81e31fa5019e3c58667189900e6028804f1466019c01c807b014604245718ea10072019c3c48533026e15cc2d1803900ce) (q (ReplayFast.packedGroup 6 0x82c717893b04562d0c2f484df1f0e11cc2a6420b8fda28641bd831116aa19f40278a0d13fe041451142039d1a362a0fcc38b0f7107d639883670f51079639787a6839b11542a341cb8e721adc44141c582da1494457415382a604da0e1c3e700ce0ca20deca770f79054e5448152802f0e9416e826f002d06d60518b0a8353007c0f58e62834f148435988ae834b0b946a841258fe625ba091c5270d7a1b5a072c5270db500f60148a0c80072bcc56a85191a1a1e9c2a3820b01ca12f440f880b003a20fc45a890b034a000c02e829b024604944574003800600f421c41a595aa14642a384bd115a10d421687370246017401e803b115e1c24376412395aa151c25e8a0b02461ff20cdc78503dd064e2d48700831f007c314417b8dfa00a4049c17b012627920c0c50519623dc20bdc09318f505c65ae83a50302251a0b3cc771ee21f12093ce6d13922604093899a82c3165c29587850e1e2aaa0aac5b10a62080a0a9c7bb0e82319a079c08701e505160c58024826f1ee43db837d18cd049635486b30e6d048e46282730e6e046635a88ae802f0d8400b4113958a3644293862282232b2403787b514f6111c2ad4105860a1e1c2ae810515aa04443ce41058d8623640828787166233344ee41118b7a15fc2dc85b113ba27bc21a85eb1d9504163c38deb170d03b6092808e81d73a3c74040e383a2073c131819281b3009449d8a86813f1f941e683fe80970c4c009804b00c6038c04f404b807216e418980130095027e0768038809703ac52240398096004c5c081110906012c27f8013062602b40318b8101b201bc01c809f022204d40828113001e108420f81190a0600d4590826108ae04ac02b8a25047a07446018501030a0ab415488d31a2e090c012833f099a1c8c52288f915d6342c4ff8a19133627bc28b8581031e0be47c489b88233177c70d8a248227356c2ba4111813e012c74d8033009613fc09a8313002604441168ce508860fe46ab88d08223012c0098313015a018c52280e3980639d41408322813f004c277804b09fe04d40098313015a018c5c0808f020a356c0098313009613fc09a8105170202b403180d9013e038a082c17b035200d2071c0130626012c05680af80c6003a04fc08f001a00d429a8927164208f476481ca811f19bc01486748073038c0258013062602b4031808f001e13fc09a845f006a098401c88d3184602bc5224039809613fc0098313015a018c047800f026a117c01a8261070a027c3f7803900260c4c02580ad00c6023c00784ff026a117c01a826117bd038e0098313009602b403180d9011e003c0718025030a098c5ef40e38876120206cc31300d6033609d8cd08193024c07185488127146428b89f6811f05ec14283851db1012e04983130026023c0188085010604d4601825900960034701404b81260c4c047813519a201ac02b8259010a020c0098c030062289408e81230096036411e84810552061415684571b42107c012850f099613347a783431c9a1ef447c8a4515d6342c4cd89ef143227fc2c0851707223e247ca408f81260c4c009808f019203ac5698a44811f024c189801300de018c035808f019a012c06c848108be118401a808d04c2210a066c00d02f62cf45bc8035019a118c22940d9809610ec556802504c60362081ca0d143234c44ff409380260c4c04980eb01db16e452240eb9e86300a071c4950bd6284206cc0cf03a20fec16681b6819f00cc017826103a2234c1fd40cd801e02340bd81ab039d032618987790eea39bc06683130ef241cc3ba8e6f07ee0322066c72d148903266728a44814716b4735407180e20c442d88e790161022e4458204810328642c789ee80f7041408182c280a326fc2c289bc8093251c4088c40805301440278029146500e60c48a448053012401c865100f600a401987610102033c3eb4029809201ec01480390ca2022c21480d9014601444f789ff133600d44d2867b079a04e44d9877704ee42ec72380c9019a42dc4c0809b05c242545114029809201ec06c802901c50366707811080530364051805113de27244ff89b313363e0c2c2827705ca00a453140e3809201ec0458a3481b3022c46440cd8436088420040c9807204e4556830907fd02ae0c586d6814700e432885330f12330c0a980350246047c58d88ab0bce166c245408b807219440a280e30fb600d401c860f1906426c77b407b809200e432880510fd61f8c03d803100661d842538081019e348c1ee80a3136628d44f789c913fe022c49c881118820bac1778a45036a2602051c0390ca214cc847408b9b52219439485e919ae1dec53a4081894e1d8401c8651154e2a0421385e72076418203dc05100721f8c3f580490ca202043c580a3015601ec4ff89b3146a27bc4e48eb70b0a0d4401a80cd126a022c39482711302032452240cd85d60c744c0408b86a2161462089351716248c39486a50d5e1ac4579887f14462194064860513020a84104815480f700e432880ab00f6022c01a40c98d6e2d2c29c853b210e1b5a055c7632141028e01c8651116e044a040c05100721f8c3f58049119226cc51a89ef133627247c1827705ca04dc4ff8029188101ee3c480390ca22c6c455859b0d260eb42334049809228ca033c10101b1012601c865100f60324033804915c6304a024ca2b13fe) (ReplayFast.packedGroup 6 0x70e4d986e11bda2602088c9b30dc20442082c9b313920e7c4b2899b095e09dc17181a303b22224445875b0eba224c45481c28147028c4ff810502232d544c04105946a028c4ff830b052a04143f08f27014627fc088826f1226266a088ca35020a1fb450c87e1146e04445068633014627fc185896513920ba448981cb946e266c736901302a72f6c54841118b72013c62b833b088e3a12082c0a315ce27fa051ca35139216e4237855d020a26040518ef30222339410589d512a2266c0d182010227260413786c9111222bc48a86a51456072c5114111820a2604051855d1de6054c4e487e10fda28dc77388f71286266c736901304de0b7474a41058aba27242dc831d00aa044c51189b30fc21fb43528a3714323b9c4888947128a222c1208111009e3eb40828a0c82a715744e485b902a6260402a89b302261f843f68a3714323b9c2c0891113de251c088888b04831de41408b31214d044e18e8a230d4a01544d983110b7233945b58b23048212bc3bb888902263eb20a9c55d139216e42378295014627bc779858114320f443f682c904de339410581a304d2245451581cb02a619ca134c2dd04de22243648200814716e44ab855d0146288c23782690dea082a134c9c913360b74137855d0146288c35285b90fc21fb451b8e6d1dce365c506835318ae0cec02b844706963a1415189b310fa09a45b040a3939216e40518ddb12860d946538965133639b451b8ee703463c543e343d98abe1f1a1eac64304a634e451a87ed143217ac270433b8b620e3c30a835300da06f218ac63911962b544678acb147223c46368c6b046e2152181c9ef141a28d450c85ef15aa000c06442bb966e0a820e9cba3002e17a45d0419380de2bda0bcc319009e064c1c783d500520c544ff8a191e1238842d687a10fee05e42f4840c82f314b42a98555088e250421e8a3f009a003c131801302f2074a0c9c303009e16a40c990cb0c161e843ce87790f0e31244a0804d05763dd46ab88850882003a15dc04f0616432c30589411b4e0e3c01487f30b523c242968981146a0cec2ef862d0d2232647858e6d057611aa19dc5bf187e13ac009887286070e3c51a804f06763e64027833b0b520e3c0c98f090696015c1818bf90f0e266c4c0826f18fe0b744e4430395a61e744c082db060631fc137899a86770d2c014838f009e28641ea833b062b165c3c28be70f3a0c543fb433b9e1227fc19d87a887ab0e3c51a4171946e266c0b88980871f0e3c027430f861e29621c7c3d50b62315a156c0f9043a0ab41c743d587aa31242d8835287ab28ac1ec8a2307aa0c2c6af43d587b2288c3538029146e0f543f686150a5a3b9c7dc8f5f128a241437989dd08623a143de87290dea1c444b284871d7a177a1ecc6150a5a16c42a9835300da113449d8e8687ab013c2d8819481e70b343bf8785060a03cc399801487a32864164899a8783195c60940f38b4a14ac29b830501e50eee24a8dab17450ee61d787c0849309242e343ad8ec239c20b1c0f11ae20d0c0b181f6873342b43ed43918a3e18bc2f783bb17fe24e449988db113234c41c5cb1d0b8d0856269852704290dde3f2878b181a316c19187d886df1b5c36e86b917261ef2031c0631bbd0dae65e8e0f188a00d2060c7ed0181072e0e58ea686cb1e0c3f08cf686b701ac436409380fe39d4049800e863b38bc3ba8779015603641c6831c86b30e3449d434f859a30c21a3c34707160e3449d833e868f1f8c197433180d60cc219fcc67122d0cc617b82b0865f1ee43dd874518cd02ae3a280aa85ff196c17f432389fa023a0a2c145055d0c76188857a84cb0ffc202823f04c9072e39f87b7153a133c0e542ff8cba00d20c5c03103150be632185f31c7d0bce141834685df1dec39084f70e490b3629b8535001d0b2e03680fd0aa90b1e2d8831100de02b2162ca5109860ce42df42c388da120a08fc3470682047c1f04215868608540788024857b0dd41a042bb86c22722154c1f3209d068635781a0853714c4297800f0ef62492149c45114b6003a148c3c106810a3e1e0803484ff04fc2da84fe84fb0ffc201882d1f2109ee56c8cdc84d32b2c53c8cdd0ac200fa12fc5f70f59097603a82c484b339f482b424b939e00a44e04249913224ca0a0c0131082021c5ec811b028109063bc879a846f1f0c11b87c68457162434140b990d2200405c81e0843300d432d8e0a826f04dc49d862106fe1eea106c6b70e721edc36a84cf149d082e4ee8ce512c9080e78c87d909fa1f6a0c5c03307c1024e6d286d480ab0a0c1bd83110cfa0abc158804f00d6018c0498211004a01543dc84d30f750156141837b06220ac4035867d009e018c04982af02ae08443f787e100aa062c01781f714ee003c35e80250062127c5f2418b8506034440c83e117e9024e141837b040501563f08a3705060dec18882b100d60abc33e804f00c6082c10880250f0e055c00787ed0fc22d546858093031634f402a81f70d7a29dc789849f0e3e1d441068bf5072e1f22106cd5d063a0342105c28306f6362c1a383d101a1062e3c3828306f60c44158806300d619f402782af091a09240c1818b1276003c5a186b9098a346404180d117ea32d41cb8b470e3d024e188837b0cfa013c3f6828305622d5404987e11a161e1c0358057128e252c46788db11ea))))) (q (q (q (ReplayFast.packedGroup 6 0x146404640038036277403189ef009e283451a899b183a28644e4896500b6260418882e3034600542c687830a32000c67f88cb119e29e441b8939095e2a4435186ad1a1a0e5c7e68a2b06963234166400380c6013c50689ef0be6015c001825d0159016e171858d0be614641b0826f17460eec15d893900b60164467885d08661abc362408d8006152203cc26f146e2834185863312ca1f1c16f815280e3190c4468d3880d3272451b8063009e28344f78a350be6146400d8ba31272222c46d814d13361e1c1828069072e0e7c4d9828905a60c8403a89ff0c863c82034ca35139228dc03189ef009e283428c85f3174624e4445814d133624cc56582950036094c3e389ff0c5a03cc42040638b6225744cd8063130201e44e48071141a02340148e6d146e0b740348a350fee022c3d081a306322592034c5b100e2283429680c9005201a400d8353071e185453b806512620b12046c029146e1c0402b8017146a1fb40ca407180c626044ae899b00f2272416e806904de16c400d80711432307451b808d13fe147c32190130396251c4b2888b0182053451a407180c626044ae899b00f2272416e806904de16c400d89dd014633344ff816116a60c2c5f3809112ca01c462381a3146a17a404d84c88147236446d8af3128e370451b82010fc22d7c51a409b93ba222c46d8dcd199a01d40b089fe811b266c1d287bf13020b7413787850a560584128807515e605c40e9862d0c6628d42b98a19168a13b43f6861c80f316c418b879d011a28d418f8a3700d2018c4c0895d1336006c4ee87790f0a27fc5fc8a1900f2113404d8a0d0a3e17bc66683b911b2236c05189b2813701a42d8831700f21114226831f0f0a2fe4773801b13ba27fc22c877700c628dc06480250136087c10d8ae114563ee44a38901171e324c452409b813615b410e81870422003c6ce8f1a819301b430b855481473a24456894718a1023618b85b10fde1e82034c01b00d22e3a038c7ed0fc2286451b8633039501a62d880690aa624bc03c85b11bb61dd42d08ead0da901a618c88be80c725742d8801b00de01a403180710aae1dfc297830f001d01c600d895d00d2018c2d88b1f00de0c442d88de1158a0c3c0c2800f08361104165802480c716c4004800b050e14c40aa80631b220624267829280d301bc18885b1002a01c45f982c7022e028c0cd808d00d20a1c2268ac516de0aca051c2c7062216c45f9811702aa076c04640799446006c70f4039872226ca00dc5b900360c5c2f6801b007228340278d81062e06d451180a313021a9429e846f057209bc03c8af310fe22bc37a8965041604945988be30fde28643bc89ff146a3304290852311ba0324071903f1045038e0098981107a201402f8143054e038c11e823b08fa071c49e40c982d205b45ef880504c6405c4114079803600e4506804f014601e44c040a38a5a0c5c12c81ef00de0e048394079928a0ae400d83170072283402781b5144600a451b82950dea2594092801316622f8c0bc8a191dce38344ff8bbd1efa0e5c3a887cb08d206dc071403980360c5c2dc87a100360c5c2dc8943133600e46168a3704de16f41f187ef0fe628d450c86330bde041451186c1036a2f8c3ba89ef014627fc77987170b0201e427088f111ee1a0c18a8111019104166af86a50d86006c3f78a350fe628642f783170b72250c4cd8039185a28dc319826f052a2cc45f1877913fe147c6cb88af10ba1e5c1cb894511c626cc49e83f518a100e600d83170b7230b451b81050f0a27fc321851f0eea26044a1899b0b7a0f8c01c831d036a2fe451a89ef092a028c50c87170b020c5403c88f1128a23dc0648683022308dc48c4039803616e44c080391d3d0416360801a814728644ff89ef0b02053c18188d8803716e4082801b045a266a00dc1050026339418c89c90b720ae40b58a0d00361b0c6ed8587036a2f8c3c1898113de27fc51b8e6d04de0f5200dc16b141a0ae408280130632028c4e48a230d4a044400d898117c62cc44ff87750ef21e0c51b8e6d1b2e190c13b8e3f11be26cc3948ce9069632ac6ab81b70829006e0888a230d4a028c0b58a0d020a06e44e4836104de0b745d1801b057624e449f805702ea05b442e88170e5a14940958879045105ae0828ce501461e8c4e485b90052013c51b816f0fed04460828ce501461e8c4e485b9022228dc3fb816b141a013c0b7cf990e02260402b801682d7028c0828ce5022228dc2f48a230d4a27242dc85f313de0c2c59889ff0eee147c6c88190822300a43f38a0d0bde2862082c96503ae27244a1899b02e60e841d180a3022200a4506878312ca0b8c082831b0b721b0c7178c1d130228641b0826f0bde006c5d182bb00ae24e4499816902de05ac2b38881113227bc28c835f00b221743578e5b100a213c4178489021905ce051811112ca250c4cd81a313920b8c3d185b9048226041b0826f15762224579887f17d60a8c0b4817300ae288c2b38c1d1f662e8a120c753022325944a1899b034627241718105014628dc7368e9f011626041888e2f0ebe2d540da8775089227fc4f7804f0daa283439482f88117022c55d41059286041451b85b90222070e60e8a18822312bc4448af3020a28dc0148a0d014627244d98351158d041605189c913660d4408889ff038612bc0828bdb15d1) (ReplayFast.packedGroup 6 0x88e2e08525028e358a10fcaf306ae00f45638a1884331c8c38f81d50eea2fa41934211816a0caa0e2c87f06ae09c41758bab14260712107c6a9115d082e46e8a22833b0824758819c840307540ae8c1b064d07ee5798ba311260e7c5a780dd14e212fc1388005115e19dc2e0860883df067421189fe83b7015c15381690dae1b7435b8c48833b1b2c0ce41d78efe36c416641178c6a045a0c8c78d05f62c841698fcf078e06442be41d38a1e112424241cb8d6e201c39c8e4d0daa1064224843f00663584390872509ee12aa0e3d0010681068e11c8a330b5627fc73f80870346104459086550069019635d86b90ef601942ab40a58c5e18e4125405f80be000405241c38bde3fba0dbc0230e8637f20dac5f91045064e186819283471e3432c8d028337019405641958bf232fa0c8c4f909e6177a0c2cacd1add00562f98014823309e408c417f85fe1f7208ec17f023a00220bfcf97023a03420bcc59f14b905d61b08d0c82e70a6c5bd4171827e2fda089c78b022505be24f8e5082d7061c633409f9882248c5798605013e12f43d341598eba05620b0c3a90c9105661d387c4820f18fc0838682802b2b5400a41418602168c0a041138fc6044c70782ff0fb505562cf884082a7346c26c408b85ba022a0a7c1210a1504c629a817e818f0a2c39940118a5e0042039c52f00e5003e063800e81130224007406180c2003a032c065001d014e029800e80e714c4007404d809a003a01bc037001d002e005807281ab002c06a40d180160342004c00901a104b623185a30ae904ae48a8a2a824b195c3fd41178bd604b208ac01314bd044e70783db043104464f7810f8be62832082cc39029e27fa079c78d0ecd038e21588948187030c00740c985020cc2060c7391469028e28b85851471027e2c2851716e2310201cc5b50b46286401c89fe813704fc2da869a812318b47dc401b946609b400d8981070a0abc5228189148502363b8858f0a91006e519877104da09c413782751366266c1ba83bd11460af4059808d0fe21f9450c8a37012217a404d820f03c60fec0958115006a0c8426b89ff1dce162411588f311de236c5658569046e006c3e3409b8bd21dc45458c69141a27bc319858f0e0e238c46788111b1102461368271136609bc4cd808d0fca28dc3f88a19077a0af41ba87bd1ca61ca40ea826f133609b45158f5f0446241c4a48159064227fa046c3bd06ea37dc3dc807f89a60ffc1fe80f70436009203cc55d0cee18bc01e8ee680d3373c26987b880c7157402785af1de627bc2378003146616241f18069124624844958ad511ae23d403c899b064a018c0148a0d0c5e17ac5e38ec316b208ac25b84db0a0e037c098885b118d018e2ae86771dce01e44cd80691242013c2d789ef000628cc2c488d704aa3bcc1928063125623d453c892315aa11bc1f1826708b601fc038898080ff157433b8ee7146e09bc72c8c11076a20ac23a88c30eae364a03cc0031466162402785af13de01a449088d700fe01d449588f51596248c45680390aba3bcc33b82fd00f2012c4c0808d146e3b9c12a8c8f145602444d983751146327c64d812b027608ac2f481bc81233e3c6a7408d85fa0ae403a855d1de627bc1f18003146600a43c58c0d141a2cb431685eb13660e2c115407f8cee15740a78103005228da03cc96500061c32034c04f000628cc03480718096290a034c55d0cee000c5198589009e16bc01c80691dce28dc3c8806313360b6c4f78ef3130221244b280710eea291474780d9071204ec03c8c9b193e03ec45184b1136628ac138883080f3000c5228a330b1201d403f814f0dd601e446c8a2b05322b540fd84b080e3013c0018a330b1221244b2855d0cee16bc01c80691dce28dc3c8806313360b6c4f78ef300e201d403f814f11b22b5452280790dd60a641388a2b0a9226cc39c85e91dc101e652288311cea28ac403873902fa1b3c36a4071946e000c5968b21136609c4522883114561adc40387391ac2393482e872080d3000c519879100c6266c16d87e507921e2c60687d906ee13f4140828d011e03b44c081351092027c4b2838900e6326a01cc04f0b5e27bc0018a330b1219dc2ae83e3146a01a40148a0d060618bc46c89231a6a1e4403a82db00c6266c3c58adf165a00e44c040698cee013c2d78fb3146a157477989ef000628cc2c483e3146e3b9c3fa805b0f220b6c031899b00d2232c49988ef0a921eac1158057053a0d2c095898117720adc1ff804b047e3a8a034cacb11ae2ef4372825480c7000c51982e705c22594025898080b7162449085d7159608da02ac06f1b9e0c243118e6718d1013e4ee80030dee28ca00dc10f1871000e00d89dd00c627bc0278a0d000615fc2d285b713fe286422c8d490bd618bc46c88db15aa23cc23b8c5c8007000c4ab899a8007016c51b800300c6013c50689ef0036277415c80690fde1fb44e48e6d143201c46e089ff128e01e4445898106160154257406980b628dc001806313de013c50685190f420b6c18c8311062e25944e481a30225016e5e78003811a018c0278a0d0036277402d88d9000627fc22c8dbb1a92070c51b400396aa26045a9830b060a0c5c4cd806904de000a046c06313de006c4ee858d0b0628644ff8bf916aa260460e806880b72b54031804f141a27bc51a85f3002b)) (q (ReplayFast.packedGroup 6 0x24cc1d28c2915960f62025c78f003a24744ff858900460c044ca826f0626270c16d85e9148229342bf8e7d18d2281c799851f06c22e8c15d893910ba1a8c36381731429008e3c78a4d002629042bf804b00460094223806e804727fc2c48023149a3a3c53640238afe29343c78a410096004c57b855101ca008c46040e5949a15fc012806f89961212025c06d01ee334200ec9ff0b121e3c5208a4d0afe00744af8013061a012c0c9814c803b1e3c520806f0afe29344ff8589003a06842ad401d8f1e2934520806f0afe00744ff85890346155c3bd80730dfe28540c180e50569068e4ff85890f1e293452081a188961bfc50a419386b6064a0cfc44b092106760098301033600d40d6819f004a111c24284cb0aa5045604181148337004c180819d004a37fc21e819f03563da40cd419f839e085c0e8419d888e1424242419186c61a2449a418d91c206320c7c033005e023a0bfc0fb071a0ac20bbc1770ec23ae20bec44b090212142768da10a9e2dea0bbcc5307bd0376312893b01b905c6011818e80f301e44ff416d8ab6155c6348c8700e50536037830d1cf6415a054d06d0151051e35b8e4d0db504f60018870815f286c5008a3b0c5e00a450740a585ba0814445814c8087270c05289be80833a5c057403f823a15e2016c89304ee29cc66e83af007e2c3c1db84e91a8e00b4021804110de22bc63c832d03fe30aa074c38504ca03a40fc40af815e0ac2087d0b513fd042e3368c411a3d042628c85eb0b1e203a074c4050436099200ece970efe01bc00e405f8caa017a063c78d0602031a073c18914ca1b7206ecafb030e31a205fc279033d003e1eb83430682323400780bf14ee1ee43f081eb01ba12c452240dd94ee009435e84cf0daa291205ec02f0062071c08f409b8536204a023c2150f7100e609f82fb0b6a09fc0098cd11d1e020c0e9802501f203ec06780350a1a13bc04d4027900e009c05587390daa39340e584c31e4631a46ea4027857e409a00ec43d0aad001600e8a3715e600140dc803906d2009a002c0bd15e60d5c02387ab10fe0a546878005027a05f201cc0bd15e60d5c00180470f5617a46ee87290072224c43f8271063606e4013860301ba0d542fc83291ac60b6c52382eb13820e5c0a389bd138616ac20589bf02da05fc7b0402795e637741ab87ab097e00e4104889304e2202c0ce8851115e039c1d9810f004e000407440e795e60d5c3d58039112640645a781470b82009a05ecaf30006011c6ee83570f5612fc01c8209112609c44e5839f20322d3c0a380dd104e202c40f890911ce02f445785c11a4e009c0dc81fa817b0824365870b0e6d017e32c8034808f017c05c402780722bcc6ee820906ae1eac25f882710de208c431880b10a2224c13881771762078402380bd004e042c084405f95e637741ab87ab097e00e443f8271052a04f40878a0d00be2864073853d06d205c40ce829f115e3dec68e8ef281cf2864506831b003a0a547938af31bba0d5c3d584bf00720824394889310fe09c44f7840f0b56039c06e8f7b1ac6068c0a3816d144605fe0ed870082db08244498af317621b2c0f088af10de148c290880880bf04f40878a0d0f460c6c00e82951e4e2bcc6ee83570f5612fc2f4803904121ca4449887f04e219dc67d8cc11f66202c4118827103e14b441f886310de05fc361816d17623c340f7805f045e3dec79a8087032105fe394816914462bec027417d86aa05c6138803915e60d5c3d58ddd097e067445782090cee21fc1518541081e043e01c8af31bba08241ab87ab097e043c0da403990fe09c41ab82a711262bcc6ee87ab097e039c01c8ce91446082c382880b104e207c41f886f00be150402c820e80730d5c43f8c37000628cc170899b1756272413882a715e600743d187ab0bd20c6c14a8f2700ae0b6c44981711f6604fc178803919a105c60b885550b5e013a0b8c77b0eee1dfc039817d04023b7a087caf306ae1eac2fc8ddd097e224c1388223021d007657983570052007405a4109891e406205aca0d1a1a27ba00ec87f15e6087c05a80b902720d5c3d583551bba12fc5598209003a242c41186770a7a103c4e48109038a1cda09cc2eb1391043e0ce88ae8173000c51940b5800628cc10f87eb005222b4449887f15e60d5c138817102fe2acc1518057021e0bfc10886ab043208b43ba8777141a266c4ff81a10a3e22bc0a486a5144602e43b087dd072e08a480c8b4f0e5207f412f80b48173283428f8169006a04e411c87ad0e52082436d80b908321c940ea832706560eac05a86410912171211cc5e90be61a7c34e89ef0b4e24dc2ac422d8fd608b433d8761006908663f58789197a19ec01a421182e228aa087c171145600cc1ab8af3043e05fc3f580290ec638243bb87ab021e00a44498af306ae09c46ee87ab0e5217a410c841915ba27ba0bfc7eb05b60bb44b287ab02fe0bfc1e58261027e100a0bfc5e905c21fac01482950d56264c1bc8d0d203505c610f87eb0f460a5418d821105b60bb4170896513360f2409f817104fa0ffc1e282631aa60e4c17f803502fe03f4278869e842300a4506887f1566042657983571bba1eac2fc8109097e224c1ab82710422088c45742118d6a1cc4108422d8fb21f5c1e582fe84530e5c1e5901905fe07546bd87d68423224c650870b0421) (ReplayFast.packedGroup 6 0x5540ea86d50e2a1dec35d890703622524048415585120d2406581ff006a05540d7826b049d02262cd878d04460b342bc8111191602220d8c1ff0401068e0d181b10049064e1a1877f0401052e28a876d0a3a146c10484870e2a077c0a58192845b06b45a14131876a20aa096c7890b46021c098812d0ba211720e2c43f01b204ec0e2422b9d061ee40f08e8484531ae466742238d76313a10fc5e90a8d07ce0fe81f282630b340988576843703bc273808283e7078401240bd85e620640f9402f805e07cc05e42198f721edc0f08ada8243048406942178e06259210ac0771001011e136896d06ea011a04dc51915de3432041c23501060b8c04d405f80be067205dc62f0175016e31c805a829b1ae40a640698fca01a20ddc78906d5007e00f81ba842316f431340d58b7a0352004c5bd001103462de80d0841f16f425540d38b7a034a105c5e5141908262ef8a0c8403178450641ffa0c22832061c0c3141907f630d8a0c83f7175450640c5818a2832065c0cb141907de2e98a0c83db185450641e5893a28320f0c619141906fe3298a0c8373193c50641b58c9a28320d8c611141906b63078a0c83471834506419b894e28320c7c499141906362548a0c82fb12845064179950228320bbc533141905962968a0c817717ac05d40a5874a02920b1c2e10335057e7bd80b882bb09340bb403180620132014c02903c102f614880bc829b3a5c0a640278d6e009a034c38500d101fe293807e80ab1f9402a41558d763a420a2c30d036901be03780b880a3014404c41438bc6283209cc139130104962f38a0c823b021c06382cd02aa05e402f81ad04620474122824d0efa3cd420f8726823b1e34043830105a9044635c86bb0111040e04382308007000c0dc40ef800615ba00dc003003502d600189b4815f000c770409d8006209204dc00312cd026600189ca812b000c3fc408f800628b2041c0031339014e0018a00809b000c520404b800627c2022c003130500ce0018a44806305047e24011800629141e982890f16004416c803102be282412181b100220112018c28907a61e2c00882d900620574121833702c900c6001802905120f4c3c58349029e068c07780d1009a014c01882210e9a13444b0834b00220b4c16d8a350ab200cc43082f5012a0262019c78b002232da018c28907a61e2c00882d30602000c14483d3069203bc1a5878b00220b4c16d82d9146a00a404a8031029e068c0688d171c82020c0268c59011e1a3434786d700960262018c3d3051200a40188033034606c204ac28907a60d243c582d90052026c0d18f9b0129026e3c5814e812b000c3c5828907a60b4c16c8d171c8231641f9812481070aac0c640458f160a241e9830105a500461e982890052004404d83408023000c3c5828900520f4c0228083048e07ec12180950686318c1a58de718b228d43fd868d0d1e195c180800305b600a47b48011013328cc085892315e602d204ac02905120f4c0228083048e31643c58f970d7202540c785710f0102560228029023a03c47cb80b305120f4c04182431bce0b6c12381fb18b218b451a878b141a1efc347865700220b440bd80b90216248c45681110b8d020e0b281f7003e0472022c3d3051200a404181ed0089020e76781a2808b0a2401483d3028a379c17b804505fe3ddc62c81e7051200a41e981451bce020c04a809d02c600d2022c08705120f4c01481451bce28d404c828900520f4c0a28de705b6050c03a80450f22248446b80750052040a022c003005228345168a011a0e02bc50d851f1a26236446d88ad1d4a171c2e287310e1222bc6368045173d0266001857f1482277c04c817c83470d040df834882c707940d1816300122caa0fdc78b17f907e62d7817c83e7055c19a41ef92ee266a0f2c4fd09e21a6a01fc1eb06820d143be8d7f1eb629fc20f803e838f0eb467341a381fa0e520a2c15d0136057a08fccab0e4a1c8408f84f7038d03263e281a31b9500b617b828114f603240a24001962209dc01680011a8d053635d8775067a3da417b814c83c30a0c3c582f707a60324595811d05a5076e231803483a709d440241d18fca2c540e04131826241b20e7c3b51b5d072e16681f305dd07063f28ac2837f03bc004419f83d6319a0cec19f02a9026e04d8348833709bc5874115877e0a3a011c5af00460454009819d033614bc29582c2822b04d408a41b5831206d40e041018746299a06fc34d04e20bac4a38945129a2204449881717560a8c1938f1d07ce0d741f281bf01be089c080887a838b0c4c03080a6837327cc4f88ba9137901962d78064836b0cf475f41a3928e253440888170f2219fc1f3416d8c5e08aa036c93b00da05b20d0ce85096205ac40341418282067e06382cc820f24ac47a89211596041a06dc60103c9022e1d2808a8017002c83640bb8b02095447e8bc6807700ec06d80ba83272014435417389ba20ac25941718a56067a0a6cf431a31039635c85350f123f3206ec2851b61033603c8a18813703bc08e406f93920b944cd402380da008a032c44b00ca2cca00ec6f90039012e3bd855480470c4c066401d93fe16244af857f149a1e3c520801d013629b200ec9ff0b121e3c520802306260c044ca804b003a293406e8a6c803b27fc2c489c30bd21e3c00e891d1e6605c40148ba30826))) (q (q (ReplayFast.packedGroup 6 0x344445680bd01662d244ff408f801200cc1a38a18811300240198347007a01dc2f58a1880df1a0c58e870680c30024014c37b0051017e319851912462484495810715aa22b456588f500be151c2e282370c8a102445d405f8bf60732029cd1f0b1e0662028c8ad0a32171401d849303a6213a01dc51915aa00ea024cd51034a086c4c6403b915a152401d8706801301240048095041a00ca027c7390f6e2b0407e86b70e421c7c10982d6809302e44e48049006609140048a1913de354437c82f1043604e40358964809327244908acb0066002451b8f5f012a30540278a2b13663244024404f80122862025c9bd0b1e270a024ce83045607f449d404184e20d342e18baa805f14642fa8e42801b1c94107821d0245002605c8a43005e00240068033009e0914035803f0e721adc0c9880701120104726846108c63184107403f946e27244f7823d007d00be00480491e4e0124004804f0066003401786b70e72166c1118041100e083436a8c610f6a0ab421f833901ea004c054404980660024013802f801206041228a43005e28dc4f7803f93023d7c3e28945139228ac4d986ad01be14646a7402f809e05140194009801a00cc027802f0e721adc08f810b18a600240e38efb1862072c3b5400980a2028439c859b001212c46468c670c420b346638779007d002635b8e8506fe11240db80091f6100be521800d005e011614488bd079e017a017c04f006601bc0178a3680831ef40b586d6805f3d7c017831b001a09144e48a2b13de39b44cd89810d5a1f141378947128a25340ec888110ba241440b835d0a3206b40da814a805f013c019814514850036019804f001a012416d802f00821ce435b8045004e02d411188070daa061c21f85b5002603647b48061015901160278033001a00bc024804102721adc39c82db00d600b4010861f0a1e112425d84d519e6127c7b482cf02ba41ea020c2450122026451b804b00a6023c09e89b30a2e30544a28041008a1ab46a74091827201060a6804080d73d0c0c48bb701f22f1449d80e6808302ac016802101b100be0248033009e00bc39c86b700a2047c4b28d0f013a0112017c0b900920034019813905120b6c1bd82b1055e01ac05e8183005e01040688246809302e40248a3680a31adc39c8a870341012612280c300a227244f789ff047a0122028c0c30066024439c804f048a06b40518051069629ec4e489ef13fe26cc11e89811882037c49187c7182a21fc4498152818700cc048804f048a0284085875113de27fc0c28c4081232724048824513de27fc11e90111881024603b89ff1882248456580910c863ee2048ca2b006604dc006804f035a1d947af8fb9201e1ab43168397024e028c1be8e850a1e1124048818f09a901de12289ee801b00cc027800d00df0484033c1450105003600680b880a3143c224819e801b00cc122800d00ee01444e789f5140a2684620892310fe26e4013880702b6261a028c24500de251c408879100ce0142037c077030200cc006816718ea1d44316823b0d6e1ce439081ad0146084c0618157100d019e1228033001a01dc0c089ef0e7219dc4ff899b136601bc2c28c4104ee028c13d892312420d2c3238893159629e458c8c79161e019a085c6b70e7206a463386d502a212c203bc00d0066028412289ef00df27fc7368049809208ea006c00d146e09144f78a2b13fe3bcc4cd89b3188209dc4918921159629e4587806e801b28dc019804f048a01dc0068235128e2044273810a80ef28ac4f789ff1de6161462088f700ed00360d6828306f6091c1168343103228843a18b13031600342568142833f05f426a411f85060dec5a1819f023d064e3c681770326063412040c38d6e1ce411080eb02f2030c10040eb94ee03aa0d3c0c50551028635b8739014206b405181bf02fa3a12051c1ad0f7901be05189b300de266c13b865f0232069c10a4193836a06b40bb8208824f24ec3d980c5032501de4908acb139205844c08a791246266c093826f02c6046403b81a714d1091e11f822c848b02e4121c03305e206bc521406d889616bc03642419e6a2d420e9c27303a505b605b839c825f04bc2f8816c847f031449d423d946e0e7c4d9423b946e34e44ff42398506003c1d681a8846b08d44ff407580ea301211ac6431f81020e0418a55013106ae3bf877703562e62118c63514cd04061d08100845f066c1044221831a1af438f4085826a02120efc0fb0b46004c71181de83d707ac7ad811503f63f5a105c5ff0bf60db4405889a83e307c43b1872083f31adc09f80a1022a07e41b8908283f304fc0d181bf02fa3a240678024837f3dfc6c3803502f206fc10440a18336007c6c380a081d703ac38f41e588ea12e2075c17d0049028e56580a318d6299a058c13f001716d4668827f001603ac05840cf818a0aa407f817900c2063410540b18b46004c0ef8085016200d400580f9019d021604281df8b4613fa0eec13504ae0214110909d025107561318221207906e62d18cd08243077405c40eb802614342da8cd109de32ca050c1a302f2066c0dc820880170fa400540978fca04ec01e80131d1e0704075893b004a036411184cb090a11fc65287750ef61df435c80a1012e2e540908f388363031410541af82aa05c600981f882ab16540b840918892143c26a848703ca) (ReplayFast.packedGroup 6 0x1e0008009006625cc00681c10bd207444c087e5007a001c009899b145627bc13786ad0a32217c56b85490626015c17880970371004e00481c112e607442bf8fc50626025c0ef8cd0801b0024606878b0fca0f243ec84fd001a3b143b481030645003600487e505f60f24606878b0fb213f40dd8e0f075a34cc076811b00fe0b4c6cd83ff06661c942628ada800f1e2465e8e091a0a0e62000ca370012000403882f0800300cc0068009006e001c00082fd1432006c0098a2b00920bc402180791de620c2009c7390d6e007c78d801300121ce435b801f043200640f981fd0f6a31c413181e91e462e4c0bc80608033002439c8219003e1adc258805d15b60e1c1c483eb02fa03ac7288fa518a60c8c0d5822e8003001c01b8033001a00241f18121143226044f7899b0b1e1e444918921125621fc5658a7911ea32e40b18001005217a40f9847b105220bc423802f12ca013c23780190c7201f45d7401990521a043418173003211d2027c0090066001c4f7899b001a28642c7898102421e444918921159600dc43f892b11ea29e40b18001005207cc10b802f9d1e0bc2014ca19133632e400483e3015e00a449d882901ae11d4341862d019a05dc0274001933632e44d99023075e2dcc00040299302266c1378a19024200241f187a306360dd4057893b0276031407f805702be00bc152401f8e72002401481f303c2007a003c033006e05940f6800700a6085a01bc00d0012019450c89ef0c66146402f8a2b006e0bf400d8830806f17ac28c858f0c662604090899b0f2209ec1378923020e0464650803680bf003450c806513de17ac2c7898100661c1439c86b700be21243c8896502420bc4009c0091d1e004c11186d5038a10fc7b4403b8b3200ea032c0530066085c036806480933c6c033800911460a2402480c5019624ec05781f303f607dc0f181e7006a07fc22f822880cf00241ba88a30512012406288e112760dba030c71f1f4a314c27e8de50249017635b805d0f1a002417d87391a6612c456d838707d603cc6e8816e80bb00241ba83bd191a0d3a029c03300a306bc178401f8d6e07ac0cd801e809f00241ba8201047e1ef2024c009077a0af2021c0870086021459081da8087031c2d182cd14b900ee03189fe805f081c105402980120dd401481bd034e05e2014c00906ea1ef40de81b1031a066c38c8d7f022a0af2007c00f0011009e4f7859113b9003e18480e8801b00244b98032801302e401782450102002401782450052043a004c0b9005e0914040803b0066003c004803d0fc60cbc630800d007600243f1802f048a043c3c48d15004e0f0201dc02f048a020401980090fc604da017c02f017100de56a803b1416352a017c9c9001e002409c802f0f22248c56a8033007a01dc28c85eb0a8e10ac6138009001e04e43c88923007a01dc28c812b001e002409c802f0f22248c56a803d0ee201dc2f58547085600dc0198c27145500de004800f130200bc01e81390f22248c49588f500ee045c2f5827100a200dc316870500f204b41784037801e07ba017c9c914320024021878b022601dc004803d0a32003c4c087e3006604dc4d98271065e0d2c09c87911246248456a887f112622bc46b802f05420a8c0b6814900b200dc1cb839b1a2a1f6c31686ad13fa2ac412a40439432010c03b400d8e721adc0278917067e1d84109800c8087002401e851900661f8c197834b026e003c4b6898102721e444918ad510fe22bc01782a1054605240b480590d5a010c39c842f122e10ac10f4043801e00244c081390f22248c01987e3065e0d2c01e813712da26cc12d8036808318d403d8682806f224c19480b7064e21fc3c8892d102e0f9c1f28133044e214c43387fd19420102016c6310461003e00780b8805300243f18cee801f00cc007824500120d1c7e2814500a5009e1018e06801f0024019800f005a00a4013402d805a0024019800f00860184140878b068e00f44918ad5006e146450c85eb0a92151c02b842b00ce0b347a686b902223ce40a780d3071a03c415a86d10f79010e021802d801e0a04004878b00661e4416d8b3d0092346401687430125012603582f0808724ac47a892111ae248c4568037001200cc007806105720d1c01e808f0bd601244d18043137e01bc69a4049848a002401e800f05721efc0bd8037011e00cc4918ad50bd6152402b8f43125623d414a81170cda24ac47a892111ae18bc6eb812f103a20ea01bc00f0066091437c86f712b201ac4e8400f806601240138009007a01dc28c803300921ce435b829506360dec1418b4303e208e40078a4b100e17a41d680350f22060c407871f094a126c4918037090e009445680d700ba20e4425810c809300cc02487910106051417840498092002401e809500ed012600480490f12157401e80770a320224019834706f60a0c0728a4b101e015c68880dd03ae02f401b8781143202cc35189c90f2224ac47a892114f214644918117133628ac45681190b8e17244578631092602fc400882f108a04040cb406781ba0d6425d4049801200f403b851900660d1c0488049138e262c4d18043137e1ab413b8f8b1716019c4dd40498122023c004803d00ee00cc0248095933628ac4918519122a09dc4d94091811e01dc0448033001200f41bd8283149604243c880571246)) (q (ReplayFast.packedGroup 5 0x743c88a1909c6000a002c00102820bc2000c0b90026290c00080050242002401940059302001c3c88923000a26cc019800100a627bc00a800b133609bc0078a2b122a3bcc0008053001a0bc2007c313027e07e439e8ae103460dcc067400d862602c2005c0330002002601c82f0800f290c019800713fe043c2c5817113b9001e000803300a20c4c09f800b004d000652180131432002401e85ef13020004090803307c6266c137800d0f22001c4918921125627bc5798a7911ae23d401d8195192e070c3d58041035e277466689ff1cfe003c11282331a0a01d2007c5ef01c218c401684750972200a006c01d0b1e164c4ee815513dd002600989811432000451b82f1001200cc1f181af13de04842fe87ff06ce1e444908acb125623d4414810712462bcc6e48cc100661b0c4cd8011039e079457640098066163c02889ee80030c4c00487bf007a26043c583c91ba2003400780010512151465b8c5b1ed20eb401a86bd0fbe1294316871f0e52006c01989ef02f61cec75980b3018217cc12487a680371af4039801a801f004c01982f1143217bc361817102f627bc4d9800517fe30d446c88f11272233c05d89fe801b0f243c5803d0626010c0438c7d1d76040c8218d2d1a0a21646a08417026a04a40a780330916327c06a8147014e00840e481dc8013260450c8013004631f4019800f146e0bc4361817113de00242fe801d019a00344ff4023806628dc15c802305e205c450c801d13de26cc2fe800519f623644788945127220a45bf8e0d119e0ec450581048047010c178400f946e004c178800f18fa00743c883e3004627bc50c805b13fd003e17883e30046010c02687911246001400789ac804b17cc5d4401f80560642001cba90006016c4df40198b1e012c018897500320d844c783a501161b9c064400f934e003c02d89a88023248c4908af3159633040fa80db0022207a00dc01b19d5004665c87590f861f1431e81308003000400840038002000a00dc0010839006600089f28027000451a400f800226da006c4e10f861b9436f8d72801317f414c8297102a0232003c791002a248a000c0b90012003400089731d3d000600680090002001c0348dcf0fca00f4032821101ee003a006c0090002001c0348ab71b9e1f9401e800d002608440ea80248027002400080071b9e1f9455b830700fe0f2c1e6803507860e141c1817f01f61df4766908518e633c41d687d6801b01540044007948600040048033038217a44b981d10f7e0034003801d02f6006450c89ff13de0334031801314561ab45ea885708ae038c772401980121f944b683c3008d004e00487e50419) (q (ReplayFast.packedGroup 3 0x266c0ba85f304de24e40d9809b1116016435786b10dc620041608dcd108a0e8c03e40058172004c1218007000a0026001803d130227bc0878024800b000c00082f11486050432b819c800702e451b8243000600040778013130227244f7899b000a029400b88110a7e1e42001ca370026000409c8243130200240018677000227244f78ef313fe043c47b8c41013e2ea4490892d1022181c5658817174a05840ac801e8013090c0018a430002011408e803e800f00044e440038172286451b80010272000c4c080130486290c00c8791102200160008e6d040a2722001ca43006628dc00282f102e2004c4c080010272) (ReplayFast.packedGroup 1 0x5c803305e2290c0a280b90026001c12180090aba000c4c08361000a0004077803d13de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h51 h52 h56 h58 h59 h61 h64 h76 h115 h120 h122 h125
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1067 6),Z4129,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1637,Z2343⟩,⟨⟨(R u76 Z504 76),Z3566,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u121 Z1246 121),(R Z1849 u116 116),(R Z2456 u64 64)⟩,⟨⟨(R u7 Z688 7),Z3787,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u76 Z1409 76),Z2011,(R u52 Z2663 52)⟩,⟨⟨Z878,(R (R Z4059 u56 56) u120 120),Z878,Z878⟩,Z1518,Z2224,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),Z4148,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1681 65),Z2371⟩,⟨⟨(R u76 Z566 76),Z3611,(R u76 Z566 76),(R u76 Z566 76)⟩,(R Z1291 u58 58),Z1886,Z2487⟩,⟨⟨(R u71 Z727 71),Z3858,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R u57 Z2078 57),(R Z2748 u125 125)⟩,⟨⟨(R u51 Z905 51),Z4076,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1539,Z2257,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3420,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),Z1724,Z2393⟩,⟨⟨Z610,Z3670,Z610,Z610⟩,(R Z1344 u59 59),(R u70 Z1935 70),(R Z2537 u115 115)⟩,⟨⟨(R Z789 u72 72),Z3880,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1476 u125 125),Z2124,Z2788⟩,⟨⟨(R u52 Z966 52),Z4093,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1563,Z2283,Z3231⟩⟩,⟨⟨⟨(R u76 Z448 76),Z3488,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1194,Z1774,Z2420⟩,⟨⟨(R u6 Z647 6),Z3735,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1379,(R u7 Z1971 7),(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨(R u65 Z834 65),Z4041,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1494,Z2183,Z2846⟩,⟨⟨(R Z1027 u5 5),Z4111,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1585,(R Z2325 u125 125),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1076 6),Z4133,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨Z516,Z3574,Z516,Z516⟩,(R u121 Z1255 121),Z1854,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3816,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u76 Z1413 76),Z2038,Z2706⟩,⟨⟨Z886,Z4063,Z886,Z886⟩,Z1523,Z2229,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3380,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1118 7),Z4152,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1687,Z2379⟩,⟨⟨(R u76 Z575 76),Z3616,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1303,Z1895,(R u57 Z2496 57)⟩,⟨⟨Z735,Z3862,Z735,Z735⟩,(R Z1451 u61 61),Z2086,Z2753⟩,⟨⟨Z925,Z4080,Z925,Z925⟩,Z1544,Z2261,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z391,Z3427,Z391,Z391⟩,(R u71 Z1153 71),Z1731,Z2401⟩,⟨⟨Z619,Z3703,Z619,Z619⟩,(R Z1348 u59 59),(R u70 Z1944 70),Z2547⟩,⟨⟨(R u1 Z802 1),Z3884,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1480 u125 125),(R Z2140 u58 58),(R Z2801 u120 120)⟩,⟨⟨Z983,(R (R Z4098 u56 56) u120 120),Z983,Z983⟩,Z1567,(R Z2301 u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z457,Z3519,Z457,Z457⟩,(R (R Z1214 u72 72) u120 120),(R (R Z1796 u67 67) u115 115),Z2425⟩,⟨⟨(R u6 Z653 6),Z3750,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,(R u7 Z1978 7),(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨Z845,Z4046,Z845,Z845⟩,Z1500,(R Z2193 u59 59),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨Z1037,Z4115,Z1037,Z1037⟩,(R Z1613 u64 64),Z2329,Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3333,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1656 1),Z2359⟩,⟨⟨(R u76 Z556 76),Z3589,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u121 Z1261 121),Z1866,Z2471⟩,⟨⟨(R u7 Z704 7),Z3830,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u76 Z1417 76),(R (R Z2060 u72 72) u120 120),(R Z2721 u61 61)⟩,⟨⟨(R Z895 u66 66),Z4067,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1531,Z2237,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z4161,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1701,Z2384⟩,⟨⟨(R u76 Z579 76),Z3632,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1318 u122 122),(R u6 Z1909 6),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3868,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1457,(R u121 Z2100 121),Z2762⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4085,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1549,(R u76 Z2265 76),Z3198⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3446,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1163,(R Z1742 u66 66),Z2411⟩,⟨⟨(R Z628 u69 69),Z3712,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1370,(R u70 Z1950 70),Z2574⟩,⟨⟨(R u1 Z811 1),Z4033,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,Z2161,Z2806⟩,⟨⟨(R Z1002 u116 116),Z4102,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1572,Z2307,Z3244⟩⟩,⟨⟨⟨Z466,Z3531,Z466,Z466⟩,(R u57 Z1223 57),Z1800,Z2431⟩,⟨⟨(R u70 Z668 70),Z3759,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1400 u12 12),(R u71 Z1994 71),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z858,Z4050,Z858,Z858⟩,Z1509,Z2209,(R u57 Z2928 57)⟩,⟨⟨Z1045,Z4120,Z1045,Z1045⟩,Z1625,Z2333,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1097 70),(R (R Z4143 u56 56) u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨(R u76 Z561 76),Z3596,(R u76 Z561 76),(R u76 Z561 76)⟩,Z1272,Z1880,Z2482⟩,⟨⟨(R u71 Z720 71),Z3839,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u76 Z1421 76),(R u57 Z2070 57),Z2736⟩,⟨⟨Z899,Z4072,Z899,Z899⟩,Z1535,(R u76 Z2253 76),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3412,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1132,Z4165,Z1132,Z1132⟩,(R Z1716 u2 2),Z2388⟩,⟨⟨Z599,Z3661,Z599,Z599⟩,Z1322,(R u6 Z1921 6),(R u121 Z2522 121)⟩,⟨⟨Z775,Z3876,Z775,Z775⟩,Z1466,(R u121 Z2107 121),Z2784⟩,⟨⟨Z951,Z4089,Z951,Z951⟩,Z1555,(R u76 Z2269 76),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z431,Z3473,Z431,Z431⟩,(R (R Z1186 u8 8) u56 56),(R u51 Z1754 51),Z2415⟩,⟨⟨(R u6 Z635 6),Z3718,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1374,(R u7 Z1962 7),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z826 65),Z4037,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1490,(R Z2168 u122 122),Z2821⟩,⟨⟨Z1017,Z4106,Z1017,Z1017⟩,Z1578,Z2315,(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z493,Z3547,Z493,Z493⟩,(R u57 Z1231 57),(R u52 Z1819 52),Z2436⟩,⟨⟨(R u70 Z676 70),Z3775,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,(R u71 Z2002 71),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨Z872,Z4054,Z872,Z872⟩,Z1513,Z2220,(R u121 Z2938 121)⟩,⟨⟨Z1057,Z4124,Z1057,Z1057⟩,Z1633,Z2339,(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3320,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,Z2345⟩,⟨⟨(R u76 Z506 76),Z3568,(R u76 Z506 76),(R u76 Z506 76)⟩,(R u121 Z1249 121),(R Z1850 u116 116),(R Z2458 u64 64)⟩,⟨⟨(R u7 Z691 7),Z3789,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2016,(R u52 Z2667 52)⟩,⟨⟨Z880,Z4060,Z880,Z880⟩,Z1519,Z2225,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,(R (R Z4149 u56 56) u120 120),Z1105,Z1105⟩,(R u65 Z1682 65),Z2372⟩,⟨⟨(R u76 Z567 76),Z3613,(R u76 Z567 76),(R u76 Z567 76)⟩,(R Z1292 u58 58),Z1889,Z2488⟩,⟨⟨(R u71 Z729 71),Z3859,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1445,(R u57 Z2080 57),(R Z2750 u125 125)⟩,⟨⟨(R u51 Z907 51),Z4077,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1540,(R u76 Z2258 76),Z3158⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3422,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),Z1725,Z2394⟩,⟨⟨Z613,Z3689,Z613,Z613⟩,(R Z1345 u59 59),(R u70 Z1938 70),Z2541⟩,⟨⟨Z792,Z3881,Z792,Z792⟩,(R Z1477 u125 125),Z2126,Z2796⟩,⟨⟨(R u52 Z967 52),Z4094,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1564,Z2289,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u76 Z450 76),Z3491,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1200,Z1777,Z2421⟩,⟨⟨(R u6 Z648 6),Z3737,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1380,(R u7 Z1974 7),(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R u65 Z835 65),Z4043,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1496,Z2188,Z2847⟩,⟨⟨Z1032,Z4112,Z1032,Z1032⟩,Z1587,(R Z2326 u125 125),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1077 6),Z4135,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1650 1),Z2356⟩,⟨⟨Z519,Z3575,Z519,Z519⟩,(R u121 Z1257 121),Z1857,Z2462⟩,⟨⟨(R u7 Z700 7),Z3817,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,Z2039,Z2707⟩,⟨⟨Z889,Z4064,Z889,Z889⟩,Z1525,Z2231,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3382,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1120 7),(R (R Z4158 u56 56) u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1693,Z2381⟩,⟨⟨(R u76 Z576 76),Z3619,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1306,(R Z1900 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z739,Z3863,Z739,Z739⟩,(R Z1453 u61 61),(R u121 Z2093 121),Z2758⟩,⟨⟨Z926,Z4081,Z926,Z926⟩,Z1545,(R u76 Z2262 76),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3441,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),Z1733,Z2406⟩,⟨⟨Z622,Z3707,Z622,Z622⟩,Z1351,(R u70 Z1946 70),Z2548⟩,⟨⟨(R u1 Z804 1),Z3885,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R Z2141 u58 58),(R Z2802 u120 120)⟩,⟨⟨Z998,Z4099,Z998,Z998⟩,Z1569,(R Z2302 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u76 Z459 76),Z3521,(R u76 Z459 76),(R u76 Z459 76)⟩,(R (R Z1215 u72 72) u120 120),(R (R Z1797 u67 67) u115 115),Z2427⟩,⟨⟨(R u70 Z661 70),Z3756,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,(R u71 Z1988 71),(R u51 Z2606 51)⟩,⟨⟨Z847,Z4047,Z847,Z847⟩,Z1502,(R Z2194 u59 59),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨Z1039,Z4116,Z1039,Z1039⟩,Z1617,Z2330,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z3335,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1659 1),Z2360⟩,⟨⟨(R u76 Z557 76),Z3591,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1263,Z1869,Z2473⟩,⟨⟨(R u7 Z706 7),Z3833,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u76 Z1418 76),(R (R Z2061 u72 72) u120 120),(R Z2722 u61 61)⟩,⟨⟨(R Z896 u66 66),Z4068,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1532,Z2240,Z3085⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),(R (R Z4162 u56 56) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1704,Z2385⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,(R Z1319 u122 122),(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3873,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,Z1459,(R u121 Z2102 121),Z2770⟩,⟨⟨(R (R Z948 u67 67) u115 115),(R (R Z4086 u56 56) u120 120),(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1550,Z2266,Z3199⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3469,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1164,(R Z1744 u66 66),Z2412⟩,⟨⟨(R Z630 u69 69),Z3713,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1371,(R u70 Z1951 70),Z2586⟩,⟨⟨Z814,Z4034,Z814,Z814⟩,Z1486,(R Z2164 u122 122),(R u51 Z2817 51)⟩,⟨⟨(R Z1003 u116 116),Z4103,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1573,Z2309,Z3246⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3534,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1225 57),Z1801,Z2432⟩,⟨⟨(R u70 Z670 70),Z3760,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1402,(R u71 Z1997 71),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨Z860,Z4051,Z860,Z860⟩,Z1510,Z2217,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z1048,Z4121,Z1048,Z1048⟩,Z1626,Z2335,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1675 65),Z2365⟩,⟨⟨(R u76 Z562 76),Z3602,(R u76 Z562 76),(R u76 Z562 76)⟩,Z1275,Z1881,Z2483⟩,⟨⟨(R u71 Z721 71),Z3840,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u57 Z2072 57),Z2738⟩,⟨⟨Z900,(R (R Z4073 u56 56) u120 120),Z900,Z900⟩,Z1536,Z2254,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3413,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1720,Z2389⟩,⟨⟨(R Z601 u5 5),Z3663,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,(R u6 Z1923 6),(R u121 Z2523 121)⟩,⟨⟨(R u76 Z777 76),Z3877,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1468,(R u121 Z2109 121),Z2785⟩,⟨⟨Z952,Z4090,Z952,Z952⟩,Z1559,Z2270,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z440,Z3475,Z440,Z440⟩,(R (R Z1187 u8 8) u56 56),(R u51 Z1760 51),Z2416⟩,⟨⟨(R u6 Z638 6),Z3719,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,(R u7 Z1965 7),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z828 65),Z4038,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1491,(R Z2169 u122 122),(R u51 Z2823 51)⟩,⟨⟨Z1019,Z4108,Z1019,Z1019⟩,Z1579,Z2317,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z3548,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,(R u57 Z1232 57),Z1821,Z2439⟩,⟨⟨(R u70 Z677 70),Z3778,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1406,(R u71 Z2003 71),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨Z873,Z4055,Z873,Z873⟩,Z1514,Z2221,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z1060 6),Z4125,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,Z2340,(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3321,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1639,Z2346⟩,⟨⟨(R u76 Z507 76),Z3570,(R u76 Z507 76),(R u76 Z507 76)⟩,(R u121 Z1251 121),(R Z1851 u116 116),(R Z2459 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3803,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u76 Z1411 76),Z2022,Z2700⟩,⟨⟨Z882,Z4061,Z882,Z882⟩,Z1520,Z2226,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3376,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1110,Z4150,Z1110,Z1110⟩,(R u65 Z1684 65),Z2374⟩,⟨⟨(R u76 Z569 76),Z3614,(R u76 Z569 76),(R u76 Z569 76)⟩,(R Z1293 u58 58),Z1890,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 Z730 71),Z3860,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1449,(R u57 Z2081 57),(R Z2751 u125 125)⟩,⟨⟨(R u51 Z913 51),Z4078,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1541,(R u76 Z2259 76),Z3178⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3424,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1150 71),Z1727,Z2396⟩,⟨⟨Z616,Z3692,Z616,Z616⟩,(R Z1346 u59 59),(R u70 Z1940 70),(R u52 Z2542 52)⟩,⟨⟨(R u1 Z795 1),Z3882,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),Z2135,Z2797⟩,⟨⟨Z972,Z4095,Z972,Z972⟩,Z1565,(R Z2297 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u76 Z451 76),Z3512,(R u76 Z451 76),(R u76 Z451 76)⟩,(R (R Z1212 u72 72) u120 120),Z1783,Z2422⟩,⟨⟨(R u6 Z650 6),Z3739,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1382,(R u7 Z1976 7),(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨(R u65 Z837 65),(R (R Z4044 u56 56) u120 120),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1497,(R Z2191 u59 59),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨Z1034,Z4113,Z1034,Z1034⟩,(R Z1609 u64 64),(R Z2327 u125 125),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z4136 u56 56) u120 120),Z1079,Z1079⟩,(R u1 Z1653 1),Z2357⟩,⟨⟨(R Z526 u67 67),Z3579,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 Z1258 121),Z1858,Z2464⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u76 Z1415 76),Z2042,Z2712⟩,⟨⟨(R Z892 u66 66),Z4065,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1526,Z2234,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3384,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z1122 7),Z4159,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1695,Z2382⟩,⟨⟨(R u76 Z577 76),Z3620,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1312,(R Z1901 u69 69),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z749,Z3864,Z749,Z749⟩,(R Z1454 u61 61),(R u121 Z2096 121),Z2760⟩,⟨⟨Z929,Z4082,Z929,Z929⟩,Z1546,Z2263,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3443,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),Z1736,Z2409⟩,⟨⟨Z625,Z3708,Z625,Z625⟩,Z1365,(R u70 Z1947 70),(R u52 Z2554 52)⟩,⟨⟨(R u1 Z806 1),Z3886,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,(R Z2143 u58 58),(R Z2803 u120 120)⟩,⟨⟨(R Z999 u116 116),Z4100,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1570,Z2304,Z3242⟩⟩,⟨⟨⟨(R u76 Z460 76),Z3522,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1216,(R (R Z1798 u67 67) u115 115),Z2429⟩,⟨⟨(R u70 Z664 70),Z3757,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u71 Z1991 71),(R u51 Z2607 51)⟩,⟨⟨Z854,Z4048,Z854,Z854⟩,Z1505,(R Z2195 u59 59),(R u57 Z2926 57)⟩,⟨⟨Z1041,Z4118,Z1041,Z1041⟩,Z1620,Z2331,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3337,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1093 70),Z4140,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1661,Z2361⟩,⟨⟨(R u76 Z559 76),Z3593,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1269,(R Z1875 u5 5),Z2475⟩,⟨⟨(R u71 Z714 71),Z3835,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,Z2064,(R Z2726 u61 61)⟩,⟨⟨(R Z897 u66 66),Z4069,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1533,Z2251,Z3097⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3390,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1129 7),(R (R Z4163 u56 56) u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,Z2386⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,(R Z1320 u122 122),(R u6 Z1918 6),(R u57 Z2506 57)⟩,⟨⟨(R u76 Z771 76),Z3874,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1460,(R u121 Z2104 121),Z2771⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4087,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1552,(R u76 Z2267 76),Z3200⟩⟩,⟨⟨⟨Z417,Z3470,Z417,Z417⟩,Z1168,(R Z1745 u66 66),Z2413⟩,⟨⟨(R Z631 u69 69),Z3715,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1372,Z1952,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z821 65),Z4035,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R Z2166 u122 122),(R u51 Z2819 51)⟩,⟨⟨Z1004,Z4104,Z1004,Z1004⟩,Z1575,Z2311,Z3255⟩⟩,⟨⟨⟨Z474,Z3539,Z474,Z474⟩,(R u57 Z1226 57),(R u52 Z1805 52),Z2433⟩,⟨⟨(R u70 Z673 70),Z3762,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,(R u71 Z1999 71),(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨Z863,Z4052,Z863,Z863⟩,Z1511,Z2218,(R u121 Z2936 121)⟩,⟨⟨(R Z1051 u69 69),Z4122,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1628,Z2336,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3353,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1100 70),Z4145,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1676 65),Z2367⟩,⟨⟨(R u76 Z563 76),Z3606,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1281,Z1883,Z2484⟩,⟨⟨(R u71 Z723 71),Z3841,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,(R u57 Z2074 57),Z2745⟩,⟨⟨(R u51 Z902 51),Z4074,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1537,Z2255,(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3415,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1721,Z2390⟩,⟨⟨(R Z602 u5 5),Z3665,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u6 Z1924 6),(R u121 Z2531 121)⟩,⟨⟨Z781,Z3878,Z781,Z781⟩,Z1471,Z2117,Z2786⟩,⟨⟨(R u52 Z955 52),Z4091,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1561,Z2276,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3477,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,Z1190,(R u51 Z1763 51),Z2418⟩,⟨⟨(R u6 Z642 6),Z3722,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1376,(R u7 Z1967 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z830 65),Z4039,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,Z2170,(R u51 Z2824 51)⟩,⟨⟨Z1022,(R (R Z4109 u56 56) u120 120),Z1022,Z1022⟩,Z1581,Z2320,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z3563,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,(R u57 Z1234 57),(R Z1846 u116 116),Z2442⟩,⟨⟨(R u70 Z679 70),Z3780,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u76 Z1407 76),(R u71 Z2004 71),(R u52 Z2661 52)⟩,⟨⟨Z875,Z4056,Z875,Z875⟩,Z1516,Z2222,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z1063 6),Z4127,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,Z2341,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3323,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1074 6),Z4132,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨(R u76 Z510 76),Z3572,(R u76 Z510 76),(R u76 Z510 76)⟩,(R u121 Z1252 121),Z1852,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3806,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R (R Z2034 u8 8) u56 56),Z2704⟩,⟨⟨Z884,Z4062,Z884,Z884⟩,Z1522,Z2228,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3378,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),Z2377⟩,⟨⟨(R u76 Z574 76),Z3615,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1294 u58 58),Z1892,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),(R u57 Z2083 57),(R Z2752 u125 125)⟩,⟨⟨(R u51 Z916 51),Z4079,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1543,Z2260,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3425,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),Z1730,Z2399⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,(R Z1347 u59 59),(R u70 Z1941 70),(R u52 Z2545 52)⟩,⟨⟨(R u1 Z798 1),Z3883,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),(R Z2138 u58 58),(R Z2800 u120 120)⟩,⟨⟨Z978,Z4097,Z978,Z978⟩,Z1566,(R Z2299 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z453,Z3517,Z453,Z453⟩,(R (R Z1213 u72 72) u120 120),(R (R Z1795 u67 67) u115 115),Z2424⟩,⟨⟨(R u6 Z651 6),Z3746,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,(R u7 Z1977 7),(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨Z840,Z4045,Z840,Z840⟩,Z1499,Z2192,(R (R Z2854 u115 115) u120 120)⟩,⟨⟨Z1035,Z4114,Z1035,Z1035⟩,(R Z1610 u64 64),(R Z2328 u125 125),Z3296⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3331,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1655 1),Z2358⟩,⟨⟨(R u76 Z554 76),Z3581,(R u76 Z554 76),(R u76 Z554 76)⟩,(R u121 Z1260 121),Z1860,Z2467⟩,⟨⟨(R u7 Z703 7),Z3825,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,Z2048,Z2713⟩,⟨⟨(R Z894 u66 66),Z4066,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1528,Z2235,Z3052⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4160,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1698,Z2383⟩,⟨⟨(R u76 Z578 76),Z3627,(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1317 u122 122),Z1905,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z755,Z3866,Z755,Z755⟩,Z1456,(R u121 Z2098 121),Z2761⟩,⟨⟨Z935,Z4083,Z935,Z935⟩,Z1547,(R u76 Z2264 76),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,(R Z1741 u66 66),Z2410⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1369,(R u70 Z1949 70),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z808 1),Z4032,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1483,Z2158,(R Z2805 u120 120)⟩,⟨⟨(R Z1001 u116 116),Z4101,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1571,Z2306,Z3243⟩⟩,⟨⟨⟨(R u76 Z463 76),Z3524,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u57 Z1220 57),Z1799,Z2430⟩,⟨⟨(R u70 Z667 70),Z3758,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1393,(R u71 Z1993 71),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z856,Z4049,Z856,Z856⟩,Z1508,(R Z2196 u59 59),(R u57 Z2927 57)⟩,⟨⟨Z1043,(R (R Z4119 u56 56) u120 120),Z1043,Z1043⟩,Z1622,Z2332,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3339,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨(R u76 Z560 76),Z3595,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1270,Z1879,Z2481⟩,⟨⟨(R u71 Z717 71),Z3837,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u76 Z1420 76),(R u57 Z2067 57),Z2729⟩,⟨⟨Z898,Z4070,Z898,Z898⟩,Z1534,Z2252,(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨⟨Z368,Z3410,Z368,Z368⟩,⟨(R u7 Z1130 7),(R (R Z4164 u56 56) u120 120),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,Z2387⟩,⟨⟨Z596,Z3654,Z596,Z596⟩,(R Z1321 u122 122),(R u6 Z1920 6),(R u121 Z2519 121)⟩,⟨⟨(R u76 Z772 76),Z3875,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1462,(R u121 Z2106 121),(R Z2776 u56 56)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4088,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1553,(R u76 Z2268 76),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z421,Z3472,Z421,Z421⟩,Z1174,Z1746,Z2414⟩,⟨⟨Z633,Z3716,Z633,Z633⟩,Z1373,Z1958,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z824 65),Z4036,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R Z2167 u122 122),Z2820⟩,⟨⟨Z1013,Z4105,Z1013,Z1013⟩,Z1576,Z2313,(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z490,Z3545,Z490,Z490⟩,(R u57 Z1229 57),(R u52 Z1811 52),Z2435⟩,⟨⟨(R u70 Z674 70),Z3763,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u76 Z1404 76),(R u71 Z2000 71),(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨(R Z868 u2 2),Z4053,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1512,Z2219,(R u121 Z2937 121)⟩,⟨⟨(R Z1053 u69 69),Z4123,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1629,Z2337,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),Z4146,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2369⟩,⟨⟨(R u76 Z565 76),Z3610,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1283,Z1884,Z2485⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R u57 Z2076 57),(R Z2747 u125 125)⟩,⟨⟨Z903,Z4075,Z903,Z903⟩,Z1538,(R u76 Z2256 76),(R Z3103 u116 116)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3417,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),Z1722,Z2392⟩,⟨⟨Z609,Z3666,Z609,Z609⟩,Z1339,(R u6 Z1925 6),(R u121 Z2532 121)⟩,⟨⟨(R u76 Z784 76),Z3879,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1475,Z2121,Z2787⟩,⟨⟨(R u52 Z964 52),Z4092,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1562,Z2280,Z3211⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3483,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,Z1191,Z1773,Z2419⟩,⟨⟨(R u6 Z644 6),Z3733,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,(R u7 Z1968 7),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R u65 Z832 65),Z4040,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1493,Z2177,(R Z2830 u56 56)⟩,⟨⟨(R Z1025 u5 5),Z4110,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1584,(R Z2323 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u76 Z503 76),Z3564,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u57 Z1235 57),(R Z1848 u116 116),Z2448⟩,⟨⟨Z682,Z3784,Z682,Z682⟩,Z1408,Z2005,(R u52 Z2662 52)⟩,⟨⟨Z876,Z4058,Z876,Z876⟩,Z1517,Z2223,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z1065 6),(R (R Z4128 u56 56) u120 120),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1636,Z2342,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
