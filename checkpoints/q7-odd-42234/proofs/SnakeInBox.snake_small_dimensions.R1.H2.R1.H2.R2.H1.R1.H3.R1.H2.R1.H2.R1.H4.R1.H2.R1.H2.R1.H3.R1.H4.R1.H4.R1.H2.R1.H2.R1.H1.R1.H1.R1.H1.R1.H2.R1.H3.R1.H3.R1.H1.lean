import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2442223 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 14630469649) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55530505183301) (lf 1585320401457250336)) (node (node (lf 385031) (lf 3408201) (lf 385031) (lf 385031)) (node (lf 4094009387) (lf 125356540198966) (lf 4094009387) (lf 4094009387)) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 7822230220957683957892) (lf 3375473) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387141674136125460) (lf 136354877866086) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 1080978823360118928) (lf 1080995317913796814)) (node (node (lf 1286173) (lf 15301640197) (lf 1286173) (lf 1286173)) (lf 8389107741) (lf 1794139) (lf 16980353213))) (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 10200875032) (lf 125905692565667) (lf 125905692565667)) (lf 8412634141899923931268) (lf 59930162274341)) (node (node (lf 139273) (lf 3424597) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 6241787981) (lf 1117024664621465828)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 1531274456545771540) (lf 141303419363537)) (node (node (lf 12684894365) (lf 10200743943) (lf 12684894365) (lf 12684894365)) (lf 4228341815) (lf 51133398294557) (lf 3187075))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 12214255656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127007083520195) (lf 61029808365607)) (node (node (lf 3422773267) (lf 3277151) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 15705210964) (lf 12819226795) (lf 12819226795)) (lf 6376005711) (lf 13429788193594314162220)) (node (node (lf 18143619768329) (lf 3441023) (lf 18143619768329) (lf 18143619768329)) (lf 101717107974297) (lf 47834326425623) (lf 25233924200)) (node (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (lf 105015844192414) (lf 1135028616763703500) (lf 3211529))) (node (node (node (lf 630829) (lf 3408193) (lf 630829) (lf 630829)) (node (lf 10920940892388331929636) (lf 116560312827956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 12101532530700077023300) (lf 1908841)) (node (node (lf 83417800140907063963435012) (lf 3506533) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131953275027600) (lf 131956025983066) (lf 131953275027600) (lf 131953275027600)) (lf 16040714439) (lf 9298240007368016167116)) (node (node (lf 7969822190145161560200) (lf 12080021509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819341499) (lf 122060220711062) (lf 2072763)) (node (node (lf 53328528777241) (lf 10200743953) (lf 53328528777241) (lf 53328528777241)) (lf 6644342851) (lf 6376054863) (lf 3178773)))) (node (node (node (node (lf 548871) (lf 3211553) (lf 548871) (lf 548871)) (node (lf 93469629776035) (lf 15301640209) (lf 93469629776035) (lf 93469629776035)) (lf 97926681079912863791333380) (lf 6778806307)) (node (node (lf 9961593105864873607174) (lf 3539273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 136351656640566) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443753096) (lf 66527500509225)) (node (node (lf 30238650343447) (lf 3482023) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447589) (lf 16913350780) (lf 103916265447589) (lf 103916265447589)) (lf 5704933395) (lf 1076488969238724782)) (node (node (lf 6241361947) (lf 1916933) (lf 6241361947) (lf 6241361947)) (lf 103916399665325) (lf 12765561280206010400794) (lf 7449862207))) (node (node (node (lf 172037) (lf 3195179) (lf 172037) (lf 172037)) (node (lf 1026915284114751620) (lf 109961363914776) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1630279) (lf 13134568224772871192612)) (node (node (lf 1187977) (lf 3359063) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 13422559304) (lf 3288719399) (lf 3288719399)) (lf 7315628109) (lf 1117024664621449416)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036711958) (lf 121510599237829) (lf 9445818464107210014928)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 4228309023) (lf 68725987057749) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 14362001448) (lf 127005875364007) (lf 127005875364007)) (lf 127007486173379) (lf 13208337187768711561254)) (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 7449731147) (lf 132507057873101)) (node (node (lf 1261025489527685128) (lf 57349) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717040857240) (lf 1540282755446358038) (lf 141303956185305)) (node (node (lf 10671579287) (lf 15301640199) (lf 10671579287) (lf 10671579287)) (lf 4228358177) (lf 1826911) (lf 3244301))) (node (node (node (lf 1679505) (lf 3522881) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 12101532530700077006856) (lf 57731273498665)) (node (node (lf 86321931657363) (lf 3424615) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187619) (lf 15435874400) (lf 3557187619) (lf 3557187619)) (lf 53331750412361) (lf 1957999)) (node (node (lf 50031738707987) (lf 12482723845) (lf 50031738707987) (lf 50031738707987)) (lf 4094124077) (lf 136903762043081) (lf 138554170359994)) (node (node (lf 88521357631641) (lf 12080021521) (lf 88521357631641) (lf 88521357631641)) (lf 97322144410151951708749891) (lf 122610245099679) (lf 3293461)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1916945) (lf 55528894275619) (lf 55528894275619)) (lf 125907571876035) (lf 1876069)) (node (node (lf 1302663) (lf 3260747) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 981897982156300482) (lf 136905372803303)) (node (node (lf 47832446984211) (lf 3391859) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 6107586627) (lf 62129856716849)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 999920078253801626) (lf 210014103650366))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 10201333784) (lf 56627600613411) (lf 56627600613411)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 1204243) (lf 3490135) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 131954818023496) (lf 4228243495) (lf 4228243495)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091751) (lf 120960776315076) (lf 9445818464106941382832)) (node (node (lf 2214846487) (lf 12482723847) (lf 2214846487) (lf 2214846487)) (lf 4228341815) (lf 68725718556749) (lf 3350935))) (node (node (node (lf 900799099506311300) (lf 3522871) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 15435874344) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 15705227350) (lf 62125695688745) (lf 62125695688745)) (lf 14027448523) (lf 130307900350637)) (node (node (lf 119307817394327) (lf 139269) (lf 119307817394327) (lf 119307817394327)) (lf 136351858458776) (lf 122610110881991) (lf 140754200363224)) (node (node (lf 14966579351) (lf 1916935) (lf 14966579351) (lf 14966579351)) (lf 175926021685296) (lf 6510338135) (lf 3162383))) (node (node (node (lf 1417373) (lf 3195205) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 110514274869385) (lf 66527500755017)) (node (node (lf 117108525670547) (lf 3178861) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 16912449632) (lf 3691405331) (lf 3691405331)) (lf 62128917192781) (lf 7449927759)) (node (node (lf 102815008792731) (lf 14227767301) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 119311307448473) (lf 208915598770236)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 111063963566275) (lf 122609909481630) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 16643981329) (lf 55528894341157) (lf 55528894341157)) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 1695903) (lf 3260753) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 5436448843) (lf 132506789388489)) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 103366241058964) (lf 51132995624981) (lf 13577312605488242360368)) (node (node (lf 10537361557) (lf 139271) (lf 10537361557) (lf 10537361557)) (lf 1135011022429913244) (lf 68725987057755) (lf 17249042680))) (node (node (node (lf 73735) (lf 3309873) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 131951596797976) (lf 56628540137507) (lf 56628540137507)) (lf 98530627489893313900199942) (lf 129757741613220)) (node (node (lf 5570207763) (lf 3440987) (lf 5570207763) (lf 5570207763)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 15906611405) (lf 68727060930605)) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168998) (lf 120960574849172) (lf 679987)) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (lf 4228309023) (lf 139103053766869) (lf 3514795))) (node (node (node (lf 368645) (lf 3522875) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 16912449576) (lf 26940786663433) (lf 26940786663433)) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583703085) (lf 14630518874) (lf 7583703085) (lf 7583703085)) (lf 13893198023) (lf 139104396091597)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051482) (lf 122060287959238) (lf 1153058409375531192)) (node (node (lf 2214846489) (lf 16643981319) (lf 2214846489) (lf 2214846489)) (lf 1597507) (lf 6376087639) (lf 3293455))) (node (node (node (lf 253969) (lf 3211591) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 116560447045686) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107132035269) (lf 62129454227529)) (node (node (lf 117110136316053) (lf 3162479) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834789) (lf 136354743648356) (lf 33538661834789) (lf 33538661834789)) (lf 101553901350691461298487312) (lf 132507192058063)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 4094074925) (lf 977398781112287384) (lf 17249050861)) (node (node (lf 6644080675) (lf 14227767313) (lf 6644080675) (lf 6644080675)) (lf 46734412128323) (lf 53332555735073) (lf 3490073))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 14630920282) (lf 11208532131) (lf 11208532131)) (lf 55531042054213) (lf 1585320401323032608)) (node (node (lf 647175) (lf 3424585) (lf 647175) (lf 647175)) (node (lf 7315234859) (lf 126456051843126) (lf 7315234859) (lf 7315234859)) (lf 8560226109437932765320) (lf 66528037642313)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 138553901154406) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 5839167571) (lf 1080995317913796782)) (node (node (lf 2214830107) (lf 15301910628) (lf 2214830107) (lf 2214830107)) (lf 68723570810925) (lf 52233044189211) (lf 141304224653533))) (node (node (node (lf 873787397950718084) (lf 3506473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 98966247473176) (lf 125906229436579) (lf 125906229436579)) (lf 8412670170696942895236) (lf 13134568226422340206660)) (node (node (lf 270353) (lf 3473749) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 116561655005256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315529805) (lf 1080992019110461640)) (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 1531270608053633044) (lf 141303419347177)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 4228341807) (lf 68725718605901) (lf 3195139))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 12482723880) (lf 100617059360931) (lf 100617059360931)) (lf 118211393167559) (lf 61029808136231)) (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (lf 7449747535) (lf 13429788191944442740780)) (node (node (lf 10330320810210796666888) (lf 3473791) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614297269) (lf 52232641372183) (lf 3080313)) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (lf 105015844126878) (lf 1135028616763703452) (lf 3227913))) (node (node (node (lf 9887797121271134814212) (lf 3440961) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920940888539839889416) (lf 117659824472116) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 12101424440460528091144) (lf 62129454243941)) (node (node (lf 83418980732527781374738436) (lf 3539301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131953275011216) (lf 136354072559706) (lf 131953275011216) (lf 131953275011216)) (lf 16040845519) (lf 9298240007368016167084)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 119311441764553) (lf 1925339)) (node (node (lf 6509830173) (lf 10201735192) (lf 6509830173) (lf 6509830173)) (lf 5033746499) (lf 6376054815) (lf 3195157)))) (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 97926681115943859833552900) (lf 6913024067)) (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 138550679928886) (lf 4094009381) (lf 4094009381)) (lf 1486230763086635074) (lf 132506789404901)) (node (node (lf 47830836387863) (lf 3506545) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 136355548954736) (lf 103916265447573) (lf 103916265447573)) (lf 6107619411) (lf 1974385)) (node (node (lf 2214830101) (lf 1917061) (lf 2214830101) (lf 2214830101)) (lf 103916399665309) (lf 12765570287405265141786) (lf 25636487262))) (node (node (node (lf 303109) (lf 3244331) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (lf 47833655337027) (lf 13134568226422339960868)) (node (node (lf 1319057) (lf 3408215) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 16040960235)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (lf 1396146124410372118) (lf 121510599237781) (lf 9445818464107210014896)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 516151) (lf 53332555767837) (lf 3260675))) (node (node (node (lf 79791760533807327459983364) (lf 3424567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 14630469672) (lf 819750800901554310) (lf 819750800901554310)) (lf 127008023044291) (lf 13208364209916567142438)) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 14362083414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989319) (lf 132507057873069)) (node (node (lf 1261025489527668744) (lf 1105925) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136351858475188) (lf 1540278906820018198) (lf 141303956185273)) (node (node (lf 12819095707) (lf 15301927012) (lf 12819095707) (lf 12819095707)) (lf 4228259873) (lf 53332690034775) (lf 3260685))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 126455917625396) (lf 32438747504683) (lf 32438747504683)) (lf 114912455614661) (lf 66528037642343)) (node (node (lf 99516071190675) (lf 3457383) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 1917024) (lf 3557187603) (lf 3557187603)) (lf 62128917192783) (lf 7584211047)) (node (node (lf 10404224882845128286226) (lf 12483338298) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124061) (lf 119311441666201) (lf 2072701)) (node (node (lf 88521290514576) (lf 12080783412) (lf 88521290514576) (lf 88521290514576)) (lf 13356277955) (lf 122610177982670) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 1917073) (lf 29140078370853) (lf 29140078370853)) (lf 125907840311491) (lf 59930430972003)) (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 1053955576194228418) (lf 132506789404873)) (node (node (lf 47832447049751) (lf 3424627) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524836) (lf 6107586579) (lf 13577312605488510992464)) (node (node (lf 6241361941) (lf 16644087928) (lf 6241361941) (lf 6241361941)) (lf 139100905971885) (lf 1810525) (lf 210014103650366))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 125354526933016) (lf 30239724216359) (lf 30239724216359)) (lf 56630687899719) (lf 129757943210180)) (node (node (lf 1543675923) (lf 3539287) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 136352864600136) (lf 7449468967) (lf 7449468967)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 7895918115861830975622) (lf 3441021) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091735) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 4228128799) (lf 12483354682) (lf 4228128799) (lf 4228128799)) (lf 4228341807) (lf 68725718556701) (lf 3416479))) (node (node (node (lf 237585) (lf 3359035) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 1916968) (lf 26940786663461) (lf 26940786663461)) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 46730922074131) (lf 3539297) (lf 46730922074131) (lf 46730922074131)) (node (lf 7583703087) (lf 131955757547606) (lf 7583703087) (lf 7583703087)) (lf 14027448519) (lf 139104396091621)) (node (node (lf 101715094446217) (lf 1187845) (lf 101715094446217) (lf 101715094446217)) (lf 1531963) (lf 122610110881943) (lf 140754200363192)) (node (node (lf 14966841503) (lf 1917063) (lf 14966841503) (lf 14966841503)) (lf 175926021685280) (lf 53332690001951) (lf 3211535))) (node (node (node (lf 1679517) (lf 3227973) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 138550545711156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013063) (lf 66527500754985)) (node (node (lf 117110136283283) (lf 3195245) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 126459138850916) (lf 3959840803) (lf 3959840803)) (lf 62128917192777) (lf 7449927727)) (node (node (lf 120407194837147) (lf 14228168788) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 136903762026649) (lf 208915598639164)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 1613893) (lf 53332690051153) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 16644186232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377215173) (lf 55531981545509)) (node (node (lf 1695919) (lf 3342673) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 15704997946) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 136904835899593)) (node (node (lf 84023517546408279781031942) (lf 3375481) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 46734814781461) (lf 13577312604388730732592)) (node (node (lf 12684861595) (lf 1187847) (lf 12684861595) (lf 12684861595)) (lf 1135011022429847708) (lf 53332555816989) (lf 17249042672))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (lf 98531217785703672605851654) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 3178845) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 14227865684) (lf 12819243183) (lf 12819243183)) (lf 1695823) (lf 68726792429645)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 104465954168982) (lf 990910679573102740) (lf 203416228479026)) (node (node (lf 6375596059) (lf 14228185172) (lf 6375596059) (lf 6375596059)) (lf 105015911309487) (lf 121510733455517) (lf 3547567))) (node (node (node (lf 630789) (lf 3277117) (lf 630789) (lf 630789)) (node (lf 26940786647049) (lf 100067638165556) (lf 26940786647049) (lf 26940786647049)) (lf 44535120453641) (lf 127558852591782)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703081) (lf 125358956118106) (lf 7583703081) (lf 7583703081)) (lf 14966972619) (lf 139104396091565)) (node (node (lf 7969822190145161576596) (lf 10201636888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834534455803985946) (lf 122060287959190) (lf 1153058409375531192)) (node (node (lf 53328528793625) (lf 16644104312) (lf 53328528793625) (lf 53328528793625)) (lf 4765294659) (lf 52232909938719) (lf 3326223))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 62129454227497)) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661834773) (lf 138553766936676) (lf 33538661834773) (lf 33538661834773)) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 4094074909) (lf 1117012018962530456) (lf 17249050845)) (node (node (lf 3422871587) (lf 14228267092) (lf 3422871587) (lf 3422871587)) (lf 55530505150531) (lf 1585320401457348688) (lf 3522841))))) (node (node (node (node (node (lf 155655) (lf 3522845) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 786449) (lf 11476967587) (lf 11476967587)) (lf 55531042086981) (lf 6913040483)) (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 15704965174) (lf 3288703013) (lf 3288703013)) (lf 8560262138234951729288) (lf 66528037642281)) (node (node (lf 30238247673875) (lf 3441009) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464594523139899412) (lf 16108044400) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6107603027) (lf 1080995317913600174)) (node (node (lf 1946378261) (lf 15435874309) (lf 1946378261) (lf 1946378261)) (lf 68723570810909) (lf 12765570287955625001034) (lf 141304224522429))) (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 100065759117336) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172895966150788) (lf 13134568226422340206628)) (node (node (lf 401425) (lf 3490133) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (lf 6241755205) (lf 1117020816129425608)) (node (node (lf 118208171548823) (lf 3506553) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 12544200348022960848916) (lf 141303419347153)) (node (node (lf 12684861589) (lf 327687) (lf 12684861589) (lf 12684861589)) (lf 516155) (lf 68725718605853) (lf 3219847))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 13422362664) (lf 127005338427555) (lf 127005338427555)) (lf 127007486189767) (lf 13208364209916567371846)) (node (node (lf 82814444134824463330082835) (lf 3342687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (lf 5302214727) (lf 132507057873125)) (node (node (lf 1261025489527685140) (lf 3506559) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614297241) (lf 1540282755446358086) (lf 25233924200)) (node (node (lf 12819112095) (lf 786439) (lf 12819112095) (lf 12819112095)) (lf 105015575691422) (lf 1135028616763637916) (lf 3178765))) (node (node (node (lf 1286289) (lf 3473729) (lf 1286289) (lf 1286289)) (node (lf 10920940892388331929608) (lf 119858847760436) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 12101532526851584983048) (lf 66527500755045)) (node (node (lf 83418980840616371454885892) (lf 3359079) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691421747) (lf 138553095848026) (lf 3691421747) (lf 3691421747)) (lf 8781650092566125297862) (lf 9298240007368015970476)) (node (node (lf 50031738724379) (lf 12214255621) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 136903762043093) (lf 1925307)) (node (node (lf 6509830169) (lf 327697) (lf 6509830169) (lf 6509830169)) (lf 6644359235) (lf 105784551419033653416149022) (lf 3227925)))) (node (node (node (node (lf 548883) (lf 3522851) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 15435874321) (lf 29139809902627) (lf 29139809902627)) (lf 112713432342723) (lf 6913024035)) (node (node (lf 1433745) (lf 3195211) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 109963645616186) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 47832447000599) (lf 3539313) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (lf 5839151171) (lf 62129856946257)) (node (node (lf 4093911069) (lf 16107044869) (lf 4093911069) (lf 4093911069)) (lf 139100906021045) (lf 14967087323) (lf 25636487230))) (node (node (node (lf 565253) (lf 3260715) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 117657945423896) (lf 25841275035683) (lf 25841275035683)) (lf 56629748359235) (lf 130307766132933)) (node (node (lf 1450129) (lf 3424599) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 3375485) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 119311307415701) (lf 8892402629997261095088)) (node (node (lf 1302559) (lf 12214255623) (lf 1302559) (lf 1302559)) (lf 516143) (lf 68725987057741) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 3473719) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 786472) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 84672462880915) (lf 3473761) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 7449731143) (lf 139104127639781)) (node (node (lf 101715094462613) (lf 1089543) (lf 101715094462613) (lf 101715094462613)) (lf 1116994424628740248) (lf 1540282755446259734) (lf 141303956054201)) (node (node (lf 14966579355) (lf 15435874311) (lf 14966579355) (lf 14966579355)) (lf 4094042145) (lf 6510338139) (lf 3293453))) (node (node (node (lf 1417349) (lf 3490115) (lf 1417349) (lf 1417349)) (node (lf 1342097980676988962) (lf 15704948788) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 119310502125765) (lf 62129454243913)) (node (node (lf 117108257235091) (lf 3506535) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 16107044960) (lf 3959873587) (lf 3959873587)) (lf 53331750395977) (lf 7584211023)) (node (node (lf 10404368998033204142098) (lf 13422362629) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107771) (lf 136903762043033) (lf 68726792364093)) (node (node (lf 88521290481808) (lf 12214255633) (lf 88521290481808) (lf 88521290481808)) (lf 13624713411) (lf 122610177982622) (lf 3227927)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 16107044881) (lf 55528357437477) (lf 55528357437477)) (lf 125908377182403) (lf 57731139264549)) (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 12483035194) (lf 12684992683) (lf 12684992683)) (lf 1053962173398221003) (lf 136904835915977)) (node (node (lf 84022336846697872777953286) (lf 3506547) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366442524820) (lf 1744981) (lf 13577312605488510992432)) (node (node (lf 6241624093) (lf 16912449541) (lf 6241624093) (lf 6241624093)) (lf 139100905971869) (lf 53332555817045) (lf 210014103650366))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 126454038577176) (lf 56628003282983) (lf 56628003282983)) (lf 56630687883331) (lf 129757943210148)) (node (node (lf 1812111379) (lf 3359067) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 138551887888456) (lf 7449600047) (lf 7449600047)) (lf 14832738501) (lf 62129722662957)) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107859607) (lf 120960776315028) (lf 811091)) (node (node (lf 6375612447) (lf 13422362631) (lf 6375612447) (lf 6375612447)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3449251))) (node (node (node (lf 368657) (lf 3391803) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 16107044904) (lf 22542605918217) (lf 22542605918217)) (lf 1646665) (lf 130857454854342)) (node (node (lf 46731190509587) (lf 3228003) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703017) (lf 136353804124246) (lf 3288703017) (lf 3288703017)) (lf 14966989007) (lf 132507057823949)) (node (node (lf 119309428007061) (lf 1089553) (lf 119309428007061) (lf 119309428007061)) (lf 34638710399003) (lf 119311441649815) (lf 140754200232120)) (node (node (lf 8191210140627843104918) (lf 16107044871) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 175926021586976) (lf 6510338127) (lf 3244303))) (node (node (node (lf 1679533) (lf 3342661) (lf 1679533) (lf 1679533)) (node (lf 1053944579064430763) (lf 102266795671606) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595147913) (lf 57731273269289)) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840787) (lf 15705342052) (lf 3959840787) (lf 3959840787)) (lf 101553310987325458780586000) (lf 13503521126143398363182)) (node (node (lf 102814874558611) (lf 14362001413) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860077) (lf 136903761928345) (lf 1711436585126035516)) (node (node (lf 2885984291) (lf 13422362641) (lf 2885984291) (lf 2885984291)) (lf 46734143692867) (lf 53332690051105) (lf 3424537)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 16912449553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377247941) (lf 59930430971973)) (node (node (lf 927837191354318982) (lf 3375445) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 7315497035) (lf 136905372803273)) (node (node (lf 87421443301523) (lf 3408249) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 51132995510293) (lf 141303419363565)) (node (node (lf 14832345243) (lf 1105937) (lf 14832345243) (lf 14832345243)) (lf 1135011022027194524) (lf 51133398294605) (lf 17249009904))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 138548666662936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98531217821735768159698950) (lf 1892455)) (node (node (lf 3422740499) (lf 3277149) (lf 3422740499) (lf 3422740499)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 5436465227) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 1761367) (lf 2039929)) (node (node (lf 4228112407) (lf 14362001415) (lf 4228112407) (lf 4228112407)) (lf 105015911309471) (lf 139103053717709) (lf 3383707))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 102266661453876) (lf 57727649128485) (lf 57727649128485)) (lf 57729796874309) (lf 1071984270166769830)) (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 126458467762266) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040714443) (lf 139104127590605)) (node (node (lf 7969822186296669536392) (lf 327685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584825526706189451290) (lf 118761685827734) (lf 2072811)) (node (node (lf 6509830175) (lf 16912449543) (lf 6509830175) (lf 6509830175)) (lf 5033730115) (lf 6376087631) (lf 3424531))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 119858981978166) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 66527500738633)) (node (node (lf 6641530511650192507012) (lf 3309935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 15705358438) (lf 29140480991253) (lf 29140480991253)) (lf 132505178579145) (lf 131407411994831)) (node (node (lf 837756402579759250) (lf 786437) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107765) (lf 1117012018962432152) (lf 17249050813)) (node (node (lf 3422904355) (lf 14362001425) (lf 3422904355) (lf 3422904355)) (lf 55531042021443) (lf 1585320401457348640) (lf 3162395))))) (node (node (node (node (node (lf 286727) (lf 3178785) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 1187936) (lf 11476983971) (lf 11476983971)) (lf 97926090784102505085681668) (lf 6778806339)) (node (node (lf 647199) (lf 3490121) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 131953610063926) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769480) (lf 62129453998121)) (node (node (lf 47830433718291) (lf 3457393) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387141674136010772) (lf 16644915320) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5704933443) (lf 1080995317645164718)) (node (node (lf 4093878299) (lf 15436128358) (lf 4093878299) (lf 4093878299)) (lf 95509714816837451367415836) (lf 12765570287955625000986) (lf 1153060608667254972))) (node (node (node (lf 73733) (lf 3162411) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 102264782405656) (lf 810742502000967812) (lf 810742502000967812)) (lf 8412670172896167501956) (lf 13134550210374361710628)) (node (node (lf 663569) (lf 3539285) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 119860189937736) (lf 3288719403) (lf 3288719403)) (lf 7315497029) (lf 1117024664621465800)) (node (node (lf 118209782161559) (lf 3539321) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711974) (lf 1531274456545656852) (lf 141303419314353)) (node (node (lf 14832345237) (lf 1105960) (lf 14832345237) (lf 14832345237)) (lf 4228309039) (lf 53332555767885) (lf 3227907))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 14227767336) (lf 127005875298467) (lf 127005875298467)) (lf 127008023060679) (lf 13208364209916567371814)) (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (lf 6375989323) (lf 139104396091627)) (node (node (lf 1261021641035644936) (lf 3539327) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280857) (lf 12617996332616565440534) (lf 25233924200)) (node (node (lf 14966595743) (lf 1106016) (lf 14966595743) (lf 14966595743)) (lf 4228358193) (lf 1135028616360984732) (lf 3195149))) (node (node (node (lf 1417361) (lf 3506497) (lf 1417361) (lf 1417361)) (node (lf 10920940892388331913224) (lf 12080382004) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 12101532530700077023240) (lf 57731273498697)) (node (node (lf 83418980840616371656237060) (lf 3408231) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3959857203) (lf 15301640288) (lf 3959857203) (lf 3959857203)) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 50031738740763) (lf 12214902838) (lf 50031738740763) (lf 50031738740763)) (lf 4094124085) (lf 119311441764505) (lf 1794235)) (node (node (lf 87046200935750735069642768) (lf 1187880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6644392003) (lf 122610245099727) (lf 3277077)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 15436226662) (lf 55528088969251) (lf 55528088969251)) (lf 117111478853827) (lf 13060754226330580041762)) (node (node (lf 1695889) (lf 3244363) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 116560715481146) (lf 7315365933) (lf 7315365933)) (lf 129206509461699) (lf 128108608659657)) (node (node (lf 47830836371475) (lf 3359091) (lf 47830836371475) (lf 47830836371475)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 5839151123) (lf 62129856946225)) (node (node (lf 6241394717) (lf 16107217008) (lf 6241394717) (lf 6241394717)) (lf 139100906021037) (lf 14832853147) (lf 25636356158))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 119856968712216) (lf 30239321546787) (lf 30239321546787)) (lf 47834058006599) (lf 130307766132901)) (node (node (lf 1712273) (lf 3473751) (lf 1712273) (lf 1712273)) (node (lf 7449468971) (lf 15705112648) (lf 7449468971) (lf 7449468971)) (lf 15906480331) (lf 1941613)) (node (node (lf 118209782210711) (lf 3391869) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 121510330671253) (lf 9445818464107209818288)) (node (node (lf 2214846491) (lf 12214919222) (lf 2214846491) (lf 2214846491)) (lf 516127) (lf 68725987057693) (lf 3326211))) (node (node (node (lf 684626317392527492) (lf 3506487) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 15301640232) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7896134315035445444742) (lf 131407277777063)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 3288719401) (lf 126458199326806) (lf 3288719401) (lf 3288719401)) (lf 7449862223) (lf 130307900350669)) (node (node (lf 119307280507029) (lf 1106053) (lf 119307280507029) (lf 119307280507029)) (lf 136351858475160) (lf 12617996332616565440534) (lf 136904835801273)) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (lf 1441185969645944864) (lf 53332690001999) (lf 3326221))) (node (node (node (lf 1679493) (lf 3178821) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 131953475846196) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 62129454243881)) (node (node (lf 99516339626131) (lf 3539303) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 16643981408) (lf 3691405347) (lf 3691405347)) (lf 62127843418185) (lf 7584210991)) (node (node (lf 87421711769747) (lf 13422862408) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504365) (lf 136903762026697) (lf 208915598770268)) (node (node (lf 88521156264080) (lf 12215001142) (lf 88521156264080) (lf 88521156264080)) (lf 13624729795) (lf 122610177917086) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 16107315312) (lf 55528894308389) (lf 55528894308389)) (lf 117111747322053) (lf 59930162520133)) (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 136905372803301)) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167217803412) (lf 51132995625029) (lf 111225344864161882050265136)) (node (node (lf 85837127663781805736280084) (lf 16912523388) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135011022429913260) (lf 53332555817037) (lf 141304224751857))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 15704719384) (lf 56628540153895) (lf 56628540153895)) (lf 56630687948871) (lf 127558718357668)) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 117661971955796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15906480325) (lf 68727060930637)) (node (node (lf 7896026205551489900678) (lf 3506557) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642742935) (lf 118761551593620) (lf 811059)) (node (node (lf 2080595991) (lf 13422878792) (lf 2080595991) (lf 2080595991)) (lf 4228309039) (lf 121510733455565) (lf 3482023))) (node (node (node (lf 630801) (lf 3440955) (lf 630801) (lf 630801)) (node (lf 57727112241189) (lf 16643981352) (lf 57727112241189) (lf 57727112241189)) (lf 44535120453701) (lf 130857454854310)) (node (node (lf 46732801122323) (lf 3260771) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672361) (lf 138552827412566) (lf 62125695672361) (lf 62125695672361)) (lf 16040730831) (lf 132507057823917)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455804051498) (lf 122609976533143) (lf 136904768684216)) (node (node (lf 1318945) (lf 16107233392) (lf 1318945) (lf 1318945)) (lf 175925887369248) (lf 6510338079) (lf 3260687))) (node (node (node (lf 918828892453732484) (lf 3162439) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944578930204834) (lf 109963377180726) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119311039013061) (lf 66528037642341)) (node (node (lf 117108525703317) (lf 3342701) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 131956697071716) (lf 1482805) (lf 1482805)) (lf 101553901283135817486237712) (lf 132507192090855)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 1117012018962530504) (lf 1711436585126035516)) (node (node (lf 3422855203) (lf 13422960712) (lf 3422855203) (lf 3422855203)) (lf 55530236715075) (lf 53332689952801) (lf 3473689)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 16912621692) (lf 99517413499043) (lf 99517413499043)) (lf 7822338331541218279556) (lf 59930430971941)) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 100615582834835) (lf 3424633) (lf 100615582834835) (lf 100615582834835)) (lf 34638307680295) (lf 1531274456545771588) (lf 141303419363561)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 68725718605909) (lf 3162371))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 12080021544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118210990497987) (lf 61029942616103)) (node (node (lf 5570224147) (lf 3342685) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (lf 5436465223) (lf 13429734148748914294828)) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (lf 104465886920854) (lf 52232641470535) (lf 25233924200)) (node (node (lf 6375596055) (lf 14362402902) (lf 6375596055) (lf 6375596055)) (lf 105015844192430) (lf 139103053717661) (lf 3178761))) (node (node (node (lf 630813) (lf 3375425) (lf 630813) (lf 630813)) (node (lf 10920688686960707141640) (lf 109963242962996) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 44535120437257) (lf 130857387475110)) (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409680) (lf 15705260122) (lf 97318457409680) (lf 97318457409680)) (lf 14966972615) (lf 139104127590573)) (node (node (lf 7969822190145161576584) (lf 1089576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 2072795)) (node (node (lf 2214830105) (lf 16912539772) (lf 2214830105) (lf 2214830105)) (lf 5570601027) (lf 6376087583) (lf 3490067))) (node (node (node (lf 253959) (lf 3375433) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 12214599734) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769540) (lf 66527500738601)) (node (node (lf 7822122132367603810436) (lf 3342703) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387141674136125476) (lf 131956831289446) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 941365585509941392) (lf 131407411994799)) (node (node (lf 981871590655615122) (lf 1089632) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107757) (lf 1117012018828214424) (lf 16980484285)) (node (node (lf 6644129827) (lf 14362484822) (lf 6644129827) (lf 6644129827)) (lf 46734412161093) (lf 12986944728738600452128) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2442223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c0f28c0782961fcc3d9889f180d2e4e0158029004e2dac2ae85c90eaa323c3db87f71082052c5c983c907560c1c65e4c8f8ea219842ae8429005a009c4428465191e25b25c9c429172533061f5845097271d44330802d004e323c5c94cbd997a25925d6ccc1073e040c1d283ab12d22594619896112fa07945d68c8299930b941814cc192ea040c0168029004e33042b2856912fa25c44b681e502961fcc3fa87f70f661ed43db889f1196221429385a9132a1e5c4c684f30c02118c2e48bca998f25b4662c4f308d133064ba8103198225f2661c3430ead3306014802703ca052c3f887bd12762fda65fcc3f0fe132f61a189609977052c65cc1e512f932366468bb2996f1b5403b4cb5924e098c412c7bb104932ce362872c99631bc43c54caf9242207a656c1d3058a0f0a655c9850ca21572654c307194f327c3b9463b8e4a18ea652cbdb16e1328e2ea8792976700b40158bb29943106c3194c658db2319264fcb1b107d2eae5d58968993b2c6c4504c9b8dd632663028644992f18143244c95987625c2649c6050dd6198c3234c498056009c5be834304563122648c5d10f1d323e016802b004e1d44330869d0d2a1a6c4ae898d130a260416d860504ce189c646cc671039322e231896c9913111c32a4c878f1632165e288c6990700ac014802702960c1c640cc6d0fe531fe162809c98fb1ed44654b43968624ea63dc6910ea131e61a1875498ef31b44304c758ff21ee4492874298e717543008c7189861e2a637c02b004e30e2636c931107931ae279898c98d319c43a24c679262236a632c6db00ed318e598881a98c3249462fc8d10ff12e4e3c7896d17262512589cb130dd62f2262ec69d0ea1316e20b853098b3211c49e885e98a308ac5bc8c5098af1ed448f47fd92521ff262ac91f1242218a629c69118a3261411b895c989f1e3c267878c989b17343e9c08902da1f4c3ffc92b0ffd312e330802b004e08dc133898505b61a444c64c4998721d4a623c6b10cc62dba622cc3f1075310e3a18bc70f1d3106376878a987f1ef449d878e9873198461c4c3d90420f443db8864987700b40148c349873098c4ae4c37883a01da61ac5030a4530ce1a1833a98630db43b94c2f8f6e2082616c73b107624f44874c2b8dbe01da614c5a90a4d309e2258560984b1d14611c7731843247460fc931125d30762cc87b3125e1dca60dc25f12b930665e2883a982f15943ab4c158aca1d525b0cb6112752e0e01680291705304e2b2875098231594607c68d0ead30362b48750981700ac01482e506060c9c604cb311075301e2938c058b2a16a44bc875f1329300e2e6878e980317242ad4bff8ce62fea5fec6e90f192fee0158027170f2e1c1314bb1976220825fcc5e90ac12fde2ad8bf58b921e3a5f8cbf1108d2fce5f482fe97e31ef45f7c91b0e8521163dd884497db2f9c44f4beb86062fa641e8be78f662f9648e874297c72f1c3a14be18e8a2474498883d06052f7e3dc88a497bb10a42ae4bdb8a462f6646f890911452f5e1818bd5914a23444214bd39262227a5e8c6eb08d21e345e2887e979f2d4c4204bcd8da618d25e5c4290ac12f263c68bc792362f1649e893a977f18145df4bc3805a009c5bf896d0e8a248c3db8885170a11925e0cb7312352efe016802b177b189c5afcb5f0e892eee490890497731eb40b64bb78b321dca5dac4310c892ece3028626976324244914baf8f42209c1364bad86fa2eae3b089948007254400189491753022412087d51033246440c4b8b8ce62e2c4c24ba786ae214e3de8852974b254c4a583bd077602725d1c545099a1e2a5d0c2e7173f00ac0148302973b25b45c0c44717012e6e1338b87970e20825ccc41b09112e5e5c88822972b1a343a84b9388ca2e463dc8886970f1edc491874496ff00b40158029170e111c48e8b810f6625c444f88db0a461cd43138b7e971f15bc3a84b8d915a24844a04b8b8cc21a244b684470cb521ee48c887a970f2de45c347a581121e943e94b89886611925c3c74513212e16214865a8f4b1e94414826c970714142914b818ac615725bfc9810d1e196a5aec74516ba20f25bdc02d004e2dea416c50512e11eb640187ad105a09b25bec34306792dee23284bf08d12de622386950cb52dde173837305fd2dd617282370606192441d8b73927a23925b8c4030c4d2dbe302862496db03e41a3878506292dae2b2855a96d30b9449d89410f7a1ed441d885f10960c041e9813d06512d9e31b8635096e1b5c03b4b658c6e18d425b841e96c71384164809c96c324f440d4b5f91b62d76498891c96b7044c0888b2296b328c406e8a6696af2134475c90911d52d56067852096a71edc46f4b51821a0ca25a7c4030a3d2d3611b832696972d0c4544b498f6620f41804b478f66227c2904b4581ae14825a1c7bd11392d063de88a90a892cfe2b5855c967b1f4c3e3c0630f4a1f1a59dc7a101ae1e7e3cf800e9673037c59bc00f00c61e7c49487c4966b0c9c599c91b166324f44234b2f8fa224a444a4b2d87621e32595c6b116530df43b84b27888e1562592c40315512c8e11c823b1643003c04487a312561f4a58fc7d301112c763b78b1b8f6a24ca58cc1270ab92c5e33b8740962b03e429b4b138cd61cfa588cb1115f22c043318b0a96232c44579866b15ed2c46332867715fd) (q (ReplayFast.packedGroup 6 0x150c4a8802d005225243a1891b123a247c3de87b30f6a24ec44f88630a4e1e343c784cf037e17d40448ce9855a0f52231c543020600b401480270e86246c48e89230f7a1ecc3db893b113e22142938cd90b9217cc2314ce78e8630ec452cbd312391ee645287410f722492671cb8b0a861fe44ac810319c6259419d839f08e225d43a1891d123e1ecc3da889f10c630ec4b880f902b60c540eb836507a511c6081833d06760b142a1847112e22fb4672c95312962e0c4bc855d0ab617a426f809c99c72e2c2a187f912b2040c4a9894b004a1d0c48d891d0f7a1ecc49d889f178630ec4b880f902ba01443fc89590a861d0c48e87b3113e246c3de893b178630ec4b880f912ba2ffc4c28cdf99c232a25e1c10319be25d2238c7f912b2040c4a9894b004a03e40ae85370aba11c40284b8b8a861fe44ac802d004e0d044b2895d17162ffc3a189851236247449187bd0f661edc49d889f110a33845e18975187625c42b88ce29787150c3fc89590ad62f0c344896c9717150c3fc895912ba0d044b2802d004e2ffc3a189851236247449187bd0f661edc49d889f104222145c58975187625c407c8ce11952338e4b6868908ca2fec214822b0cb9338637483ab0f1932a663789810cfe2fec5c9c22b0cad2e2e2a1810317862e2c1158b930ab92f0e2a1810317f608ac5e14c958cfe2604637c41b0a6d2e6e01580270d0a0b6c5cd4c4b868e1d52605c3470ea52f46115833c974b1dbc5d0cbc51259237e2b687568bef198434d86951999150e4c885430ff225642fb896117a225d45d0802d004e1d4c33087550aea302c4b6897d113e228c3d987b71102237c5d28468974300ac014834512ca25741728303107a210c3d987b9103a22945d08751181715cc64a4bd18ff225642b687550ff225642b685f712c200ac014834512ca25741728303107a1ecc40e8751174300ac013866117a1150e4c88ba112fa17dc4b087f912b200ac01485430ae615d44b8896d18762f2c65488a50f6626543dc88c90f2e210c4c6830709e6312c2e883c90c01150e670896518161d5c33081030056009c19d833d073e08ac637895d12da150c1314ce18bee2584015802905ca0c0c41d8cc78f7a24ec6284c0b8bee25843fc8959005600a41a2874b12ca2574172830310761ef449d83ab18161e3411582370dd2195c4c24c518ba233625d0c9910bee25843fc8959020625d42b68ce112fa2e844b88c5119522652628cba112e22f2c3d98881005a009c3cb8757131a19846288cc6979700b40158029179532a61be85a919512e86016802b0052009c5b5855d0eae10a426f866118a225b423288810f6620f41818ba105ca2592628cc6f04563144635c33d12c92e966678c6a97432e844b48ba5067532a60158029195133863fc89590ada17dc4b08103005600a41a2896505ca0c0c41d87bd1276337e2ad8cdd8b92336266dc37d176d33661d5878e99af00ac01382370cea098a66ac5d11922334e5c6854499a324844564c538ba22db65a58544910f24f445445f78bee2db43fc89590206221c1a38c4b0ea92db62fb8c530206221c3a487f912b20d1c0818953129600944be8c9112761ef444e88d91876333c4b8879b01f22db40ae853b195711f40284c538ff225641a38103110e1d5c625c57312e225f461d8b4319212f466258262910f0e7c1d58c3312c9207e16d82668bef25d43fc8959068e15b43aa8757020617dc4b28c3316fa0e7c1158c6f12da33443cb898d12fa2f4465545f78cc2040c015802718a60eac3cb898d12fa257416d82671036207440f88230f7a1ecc3da87b91276227c43188870f1e17dc1ea4c8d96e62362637c6610d361a546468c6e99a31984015802712ba098c40e87b311b61e6c667c6610d221a5c666cccd1309314e4ae879b0cc200ac0138c530d221a5c1318c8d930a32344c04ccd97662602665c00304bd33162198644997b00ac01482e517d52e763398689173931c62608c70973b2e744c24c8b805a009c3418cc4985300b40148c2897ff08dc5ff4b938056009c5ff8263130a1a24223896c8bef00b401480270b9217dc2fa852712e2156c2b085630852322a3fccb930ff132e619283d48ff3264401480270e8624943dc87f919751f6e46287b181121ec43ed47118f260f543888600991f323c6194c4989e61802603c8e5127a21fa5c9c103172604344b2810b180e32e46244bab860e0df45d54c498052009c0a587f70f6e20846248961190632f45d5c3671755150e01680271036208c3de87b91276221c3c7854308c9301e603897c997b0df46414c0792ca301c3a681e5004e00a40a587f10f7a24ec19d8c8f873e3242603c1e5180d30e61cf833a9837206c1314c07804e00a40a587f70f6e20843fa87b511961fc43de893b12ca00ac603896119060df44ca8797131a17443c786010f160eb41e384eb0dd6000c60d4c078056009c5be8343045630e43ab4c05913e24c44644bd1805a009c279866d17a12eb663e8882972725d40818b930aca25f44b88bad073e00b40158029004e07941d5814b12ca1fcc61987b312c22f2e41e889f06061ce42914bad92fa15944b8856912da00b40148027175a3014293889d113e1ef43d9893b11021e3c2e485f708c72f2c2314bad805a00a40138c069727040c4ba8bad172625c44be802d0052) (ReplayFast.packedGroup 6 0x27ca6b5c6c7142522a621987bd89e6151445487bd118e17ea6b4c8b111a2213a6b3c8ab12622442655c23713cd227e655889e9acb140c2198b4b880615145a5851e9ac702bc054808f133e01a44ab8453084a120a6b0c1e50e8617f463ecc7d123d357e1b2877296db2db469d4d5d842e0c1a6adc049042e207a6acc3ab0659355e330868d0d2e283c50b82371aab0b6c1324d53885212026a8c10d03ca15246a7c8a90f7a231c2fe4d4d83ca17f26a5c8871235352634487449a8f033c06e831513d5351608685489a87227408687bd115215226a0c2db0e2934fe281851e981330241944d3d8852120a69dc5030a412d7e5af86249a73091c32f4d37848e196a624c1e5189134d63b0875f13e6280c699c3a5180534c64a3886987a61eee3dd88689a5f17443c54d2d8296096c1e74b1b96362372695c343062534a627987129a4f13cc38d4d258cca1cfa691c5930a71348620086229a3f0fdc21584649a3b14343cf4d1b821a34661d083289a2f164c1f985389a2b096c0a54d138d221e5c3a948478292211c49e87f09a23033c18b4d0f9336254c04f80d301b62cda5ddcbbb0fe9343637486548f4724ac3d14d0b83ca0f5a684c1e3167b2cf40444d078852152a682c10d0a95340e373872c9a030a2c14283d699ff0b941944cfd83ba0ea41ea4cfb81b20c0261ac0dd186933e61b383d299ef0b9c1b382fe99eb1f140314cf3963a247a678c50319df03742904ced8cfa1e8620186228f3f1e843cf4ceb88661512673c37d0ee5339606e830099c3100c3118bd90a3d23f604486f50fb2230c47e4b3f824e2cfa665c3a50f21222e494888a87330fb42568424872f0e6403883969953080c19a831698d71dcc49687bd12762cb25fdc4b3096218ca5dfc6fb048a195a5cec44d17f52dee0b9859091b712d420f4885889620f432a85610df61be4097809c907b008422586550cb61bec1254821955215a456547f9896a1092238c4710ff2291433d8aaa8ff31a1c33c8a4e8f731bec398447188e22bda3dbc661006600d44b786810c6e260a3d9c049029511c6558868114a9046608c8aad0d02294208cc6670cd22912001c4450ca900064ae8543004e00ac3dc896d0d121d1449187b71042098c1158103000231ac3dc854312ba25b4344800312ea00ac013874512461edc410802d110a11942148119130a098c115891b0f7a24ec670865e8003150c000895d0f7225b40018975107a25840158689004e1d1449187b71042099c16d898d005a2214232842908d2139c08c8985059a098c115891d0f66236c48d87bd12761fe44ac834112ca338432e872f08e2332a001c54312ba1ee44b68689020600b401580270e8e246c49187bd0f6e24ec410888504c6099c5bd8465055210a42b085c90f1e1e2c66c81bd0c86000a5bfc5670ab91ee62a187b912c220f60158029107a1d0a3dcc95d0a861fe44ac810312a6252c015802716fe2e744ba87b9130a339c4b8857101f22efc0ad87451236248c3de87b71276208413382db131a1a4c65486fb0df2338404e8965192b071419d4bbf8a861fe44ac857101f232523dcc5430ff225643398bbf0f7226044b88cdf883615c458a4b9d96fe1fe44ac81030ad62e744c28bab888e15725cec95d0a8619cc4ae8543020600ac0138bab0e82259449187b719ca0cf25bfc54312ba1fe44ac802b004e0d044b28b7f12ea339c4b8857101f232543a2891b12461ef43db893b1042098c133823705b626144c6869319bd2dfe2a187f912b20d044b2895d020600ac0138b9d0e8a2eac49189850f6e2dfc672c82119c708ac1314b9d8ff225642b5895d0a86040c3308b9d0d0a19cc4b8898d130a111c3a18655123a1bec3d9889f19c92eae2a1895d0056009c11b8b86907b24743d9883d1755332e357862b130132ae3d988c90bf9322e48e873e97ff25045e5cc570e7d2f26484888497872f2439f40018a8600044b08bc312e22f9c5e54bfb8df219525e1c5430002258465e802b0052009c4ae8bfb12ea1d0c48d891d12461ef43d987b7115224ec41e882106060c1c39c897d0ba232443c58bc30a8a06f41d683c70ce613346654bfb8a861fe44ac81030ace2e742ad85c91787150c081802b0052009c3a0891b123a248c3de87b30f6e24ec41e88210606098c172822b12ca2e6e19f839f0f1d2e2635786328f6b0fac29844718cc200ac013834112ca2574133826305b608dc4c6868b130900063da86610a861fe44ac802d004e11c43a3891d12461ecc3db889f110a000461d89710ae225f44b6811908ca322c4c28429131a1c7c4ae8bfb08c708ac32f400188e21fe44ac89750ad6159c4b6897d12e2118c4b28341000111c63da86610a862e6c4b884710f731ee461d44718f6a25d42a186610e8e2e2448d87bd127611c45e1896497371ed43fc89590206254c4a5802501f22e240ae8cab0a6d2e2e2e585fc971319842a1874112461edc44287f912b200b4013834112ca25745cd8bff17f626344c2822b0e3e1a4c4b6846512a310a432f47b599c62e2c2a187f912b200043a1891b123a1ef43d9893b113e30ec4b8857112fa25b43da8c5112c91ed62a18103067a08ac4ae868917f51ea61d88c90823300b40138671171100063fc8959020600044a489750ad6159c4b6897d12e2118c4b2811906761fb41cf87a90faa))) (q (q (ReplayFast.packedGroup 6 0x1fe601a87f888a7011c229444f808e113a228c04708a1108e01a842280a3010402844ff815e13fa280c0af0a0103f601880fc81ff00c407f41018062040216fc0ad05bd0b8605682e085c702b417141ed815607b2027c041009d07be05581ee96c7011c5b14131808604c2099c043026504de0218136826b010c09a4251808a0942125c045049504e60218138883f00d420f41eb815607aa127c045049d0936022824c884b00d42124421806a1082213c035084d08a60198228844f00cc1134e65895a39921ccc0350731341e196832904561ce4683865c9def07941e94ef580ea0e72779c72b09ae1cca778c4570e253bbe1cf878c9ddb19f45e5492f925e1d0a775c3b70f192e161158b849dd30bfc41fc921107d24be497891c8d97142c55b46c98d921b2c03b47d18fa20222773c46708d20f6c2054ee58b5e3b8e1c287729dc30ad415983269dbf0ee476ec5d70f1d3b6e06c838506011f3603188c30f993b662ec850b0a893b5e35786389dab166455c4dcd89e637346974907920e24244664ed3983e22aa753cea70e251e8e3d1800e9da3040c214855e90e724644394ecf8dd634ba766c7391a893b2e44b8871925621c2764c54d1d8f1ba421486549d8b16643b74ec38b2617f2760c10d14553afe5c68d449d7b2e843b84ebb803a032c1b1876504e524be498892f0ee13ae62ba87569d6f13dc597cb2f01113ad62e68db89d6717246dc4eb18fe20522757c42909ce12026e5c3650ee123966e588e49d5b142c55c4eab8eca2b02754c7151d4f1dc4752cc1f12053a8e20c8632996f1abc38d46e38dae32da370c6e100ea1b8a43bc92910ed23a649088e90c8d3a8633d8d409d3f0bb41d883589d3b091c19f4e9b888a196a1e0c1cf03a62daa1dfc3c1012e0efa74cc67108661cfc6a5854c9c8324cc46585af1c821dca74bc3b91d2b178c3c74e938e6e38dc3c64e918c9638ee71d88e89d1f2934746caed152a3a2e16d8e89874a0f42743c147028a0794526804915513a1622784d309c21cb2741c5bf0b7a01da740c5cd1ac139fe23a855c9cfb074c1e14bc18cca1d045e086489cf70c5c18981a501fd39e61b68a9a96cb2d9473bc0350c6d39d625984fe99c318146704e7385da0e84193491192221cea738c4570bf531fe0228c7e9cdf00c401a8536969f14145a74c5d8ad23172640cc81060139b617382e514e939ae2b285349ccf085c7338d9a9cd3181457e47d192521f42733cbcf05fd39961f684929cc72b8c2b78aa6991b191464686229acf1cec6b385449cc300c401a85388f8b018c37a87c511f324a447c4e5f811204543eb88fb0fdd397617382fe97b3147c5ec86269cb71a747114e5985b61c6a58ec62311bb2c7446e4de7815e02a421484331bcd395e3628a12996702bc05686f71965383e2b78e0e91432484450851e9cab1ac4201876f1ca7327428f4e5192422282727c92111b939364a087f592421fd271bce371285392e1d58e469c930b6c1ea4e4785ca38f46734e458d2e1d5a441c9211105390e2b18b269c7302bc05686af1c7139060c685fc9c7f1d9c4f94e3d9266212c1944e3b924225043c6485190d6214271cca130dee1cba71bc8eb0c891e8630286b10f4138d620185269c6737c4718c763142538be2798e2d83ca180a715c217060538a62198e278a8a1914712c8eb115d388e05780a9133e023c2438489081e114a710cbc70f15387e5ff878e995719846554d6b815e02b46b54e1d93c637844f54e1b8ede22b44994e1982b2278a6f6c0af015a1abc6f6872c9b7b1d0448e8931125e36f270bcdf51861308e1b28c22923f248448f87429c2b0e7c19c4e138d1a195a708c76513e522b649088ad0a89383e34d8b989c1b1bac50b4b99815e02a45cc4e0b9212241a655ccab0c8d382639f88a50a3d381e3478ca09c0b1a646504e038da602bc05687970d2e1cca700c3a50f1937fe3668a129bfb1bac2198cd30f1537ee0868d45075635a41944d939b2619526fcc737064d37de1948b5b064d1f563ea80889beb308439f4df38d1618ca6f8c06500d235cc2e24d6b8dd235ac3974def9b2a37b637b8a129bd71ba43974de9990a17f263ec1e518fa17f2467c8d1119d379e24089f69bcb1054319864d07e1378e10b89e69bc302ac05483470ae637226efcca705fd377635786349bb70dcc3b94be797ce24ba6ecc6eb0f15375e58b86b119e537566bc864a9ba70df46e34dd18ee6085c6e7c939108a0bfa6e6c713127724ec6e5c93d1201372607c81609b8f2e843b94dc58e86286a6e1c76f1b832e843c54dbf99e61d026dec77314261d941b689f29b771a0c3a04db997fe1e2a6dbc3a51b6b36c44f94db38b1a17ba6d8c765142536be1be8dad8bfa36ae3b98c1f119136a605580a9024e369e1a2815e97bb040c5ee4da585ca0bfa6cec0cf1b39368e0a381030ab936861a7831696ff049c5bf4d9f879217f26cec3f30a6d366e10b8b6e9b3315b44f14d978ada312a6cac0af015a1e5c34887309b271ba43c54d9184a61c526c7c6af0c4536363418d8118fb31f439f4d8b815e02a46c4c4470d2a15a42434d878ad21d5a6c2c0dd0605360e11b86469b0313cc2fd4d7f875633646bec3271af72504425c921109535e64a08d77924223a26bac21705fe2f3c5b84d738eba284a6b8c0dd1adf2fb42904d6d8ec2) (ReplayFast.packedGroup 6 0x5947ca4fc389c2113a7e0c0b10222041c022824714493efe3ae8aae9f7b3ee43758fbb8eba2c127dcc75d15f93ede34686549f6b1a5c31a4f9f9e5e3e7c79a8b0e9f3f3cbc7cf8f0e9f671b4c3194f9f9282315c7cf4fb1859e3ebe0718baf0fc13eb607b853a9f5710541f84fa989a613fa7c5cf8b1f4f3e8c57d4fa585a21c627d1c75d15e93e861da83b316793e7e3a18f9a9f3b2fa44cf4f9b8eba2c1a7c5cf2f1f153e6656b8f978eba2b427cac0e30f561f9a7c9c5731f230d143aa4f8b9f163e3e5398f8d8eba29b27c5cc451f1329647c3c75d14a53e163d187eb02293e0e3f287c89f0312a467a4f7f89e6119a7bec75d15093dee2b78f798d2a1d427bbc0a701461802448c8031122122a501ca030036005c00c88b69eeb233c2a28f739eba17ea7b8c3671edf0b6c4a74f6d8812003c43a4f5d87ca12fc290851f01ae115c24f8f5c9ed721441934f6985ce21aa7b3cc3b0a0616542c284c51e913d9679e816a9ec70d143a94f61958e3d7e3ae8ac09ebb102443788770f3e183421d4f5b900a25147874f598a8a152426284570bf6231c5e2878f1e120ecc72f4f578fda1f527aac93f1e1d3d4e7848f5190d624fa7a7caf11e9b1d745754f498c12181c302803f0a3e34ec20180d71e913d2e01f84c51e9310ec7a3c00f10f93d165728f438eba2b7a7a0c5a71e7f101428f488f89161e9c4474c45874a31144cf4f3d8ffe2c7a79dcb1f0fc6038279ccb1f10da122a79bc5fd18e6169c59e4f358e863cce48d8f31978a3c3a4cfc367133d3cbe7968ad90bb22b2a796c5cd0ba22b22795c2ed064d135626a84df090d3ca61d0836d07a13c9e27884eb16793c96086854c9e4701241334f2185860b1c1044f1f848a197a78ec6930ca93c6e26f84db07e13c66037806b0b8a398278bc04700861572786cf0d15353c560f285fe9e272bac2cc8ade9e173c3c7854f1195d63bdc51b4f0f874a1e3a786cf0915093c2e66c8a749ccf399c5824e77806639da784c3b10f1d3c1e279804908cd3c162f584e30bde025c0e887070c9a1572781c0970be117b60198031062d17ae2f680990bd53c0604a80910be13bfe0e881329dfb19ec3428af880a302a40284e678d622bd24edca2f021a29f249ec93d13b61dba64dc537034e14c24efc12d0675276e3b8837314ce166453249d7916e166448949b3803a26ca4e9cddb0ede1ac453449cf80e605f24e5c047008a197a4e3c5410655255e102895693871a143a049bf94460d1452d49bb842e2dda4dbc66314a126ce07989af862e0c544d5c29d045124f649e876e934f15bc4d1c6950ead267e173821705fd26761d083d0932f15bc4bdc69b0ead255e1498226929f0bb41d08237064e252e62c83d0927b2a542cc8a92926308545b7492b8cd2399a494c6631935008e4c78022924325dc490491992e6246248bc967122d24564cb8914922725fc489491193262442487c98b121d24264b7890891f7258c47d48f392b623ca46bc98711ad23564c188d491a3257c46848c392d6230a45bc97b116d02764ab809c916b255c45a48b192aa22c2020c02f008100de4a6803690bb009442e4051805e0142027c02f009d012e050804a809b0284026404b8072012a026c039009902764a7809c8037006c04e40198032027200bc0170139008e4eb8022924326fc01149199376008a48bc9af004524564ef80229227271c011491193b6008a487c9d3004524264db802291f726ac01148f39346008a46bc9cf004523564e5802291a3269c01148c39366008a45bc9c3004522d64cf80229163267401140938126008a048c0910045011e0238022808b011401140418082008a01bc037004521764a58022812b025401140438086008a031c85d00c5003e42e800e8113230c04447e991861fa2307c8fb0c1d1f2e47d87ca8f5f23ec3d747ab91f61eaa44cc8fb1131224647d88908faf24643eb47a792321e9a408c91910211fb648c87ec8fcb24643f247c392321f0a446c92b11e521b6495888c905324ac41447e392561f8a413c929104d205649488148fbb24843ee40c592420312435c9311221216649888b690ab24c442a47d9927a1f62418c93d116908064358200832f21ac0cb480d90d621623fdc86b0ff50fa646883e88f9f23443e7480591a222c215bc909056d1cee48b873a8fbf245439d47dd92261cea3ecc90f0e75183e46b860e8faf235430743e990da0fa215bc831056d08064068200832f20140cb40c58fba03123e7c7df018902263ec80888f971f5c04440638f9e018a3e4c7c900c51ebe3e58062801f1ebc00747ab8f56003a3d3c7a7001d3bee335867314a935d63408d74991b18146464ce18cce3382442c01b110920f600d883c96b700ec5ad4b23807a2c8a742c0471d091e8633687a0978318145e04e5b8ade396a74dc68f1d35366e3348d9a822f00ec08b42dd814a0b720f3c0a303cd038e01480e281cb00a4072421b8056086a10ec02b0439046e01d811a822b00ec08a423f807a08fa11ec03d0479090601e8240887300fc21c443d807e10f221dc03f087510260168408880f00b4203440b805a102a27ac0a709e9012e013804a81cf00a407344f9814e13e227bc0a709ed0136013804c81c300a40704ef98d36361a73ac0af1ce936a62b68da899671a2c6594cc1808e330246dc03511b5)) (q (ReplayFast.packedGroup 6 0x40de201862aa06b15a47bc50338d361d425d7c5a7175e33d2818c6cd131540be2ba8f78a05b037477b8c77060140ae2818548a0530434510502785ce0dc4812c0df06013cf64a387bb127e21544a0883f05ce0e941b3835906ae0c041e880b502da0a9c79e41f983f2408e3af9016a043006c00b8044a03f0c040c283589fbb18dc31982031fb920a63ff882904da0d7405a816ca03b1b1480c501b809211a280cc68b0c69405e3b18b08a02b1acc278871296bb085c33f8b5d1cb9404e10b862aa0232c343758b029f8f251c3dd893f10aa250441f82e7074a0d9c7e3500f830a403615787d29f8b02d47e2500b9fc20d620fcc1f91f1d2cfe2238b3ea013167479f50078dee19520fcc1f91e9d3dc62b687510eaa1a3434b834515d22bb47b88a7e9fc320344a34f358d1a1a5c773cae90dd62bb21f3c49f0c0507e677381f91f120f9c7f08f34a00b16ac2d387c686df0b9c1b7482b8606146e39a851b0c4d0f9e1f38ac715ca2c3c2e68f0f0b9a16542828941128e39443dd8cef147a15b46228afb0ea21a5c1d2836707a20b6c58643e787ce20ac78750038ada1d44346869715ba2b84800c6eb1c013ffe3fd88ee9143100c4504bd781ba2f5c67743e787ce20ae2e68f4287cf0f9c7a147e98a0e14243cf45978b4e3f621f3c9470f7624fc42c8855128220fc17383a506ce3bdc1ac8e5d06020f4c1ab83d1173e05940b4820d0426028c167826d105e20ac3f487cd01c6165c28285850fba0f9c3d38ffd8eba27427fdcd8114713b9e7738f4e9feb17240818b6a9dcf3b9c7c745138a261e9a773cee71fea3e227fcc7d50fda046a7fbc6c100c623da7facfa71fc231127f9c0490faa119c234887b087b0f6c21e4ff1941a273459e4fef8d122aaa7f6c0491fd707940a44fe998ce31b43138d9d06053b9e7738f4e9fcf159c7f1c1270ab53b9e7738fe18b9a3d127ebc51110d53d6e11a823116413b9e7a78f5b03f23b9c52c8b0f1fae2c0c3398f329faf3f5c787894118ae1d043448685156a2c347218b81173a3f827ebc6611e673ccc3a04ee79f1a3b9c7eb8f0f1282315c7f18f9a9fcb165c7ec4fe38e7e19cc335867114aa29143698ca09faf3c3c4a08c570cc23f5a7ecc4ed0bf53b9e77383a50f1e25044a3883f18ae1eec3a183671fb21b4c72e820b0c693f860e885ee9fbf18dc3198fdd853e089a7edcbfb09fd3f6652b8fcb16153dce0e385ee9dcf3b9c7dc868b0d1e3dcc7dd4fd78e7e3e6a7b9c66105ce3e6c39f891d18da3dcc2c98d8d1f7d3dce7b985349f83049c19d4ee78a7a159c2b18ee686df0dbc7dec21305fd3e56133826503e60902773c6610c2214547dc868b1f761d74583898915be294c5578f85146e1cfc75a8d8d0092248c37685971792119c2348ee707b610f443b886e9eb707e42b287510eaa1a5c3468f5b15ca2bc45398a59161a2c0c2e68fcf0dd62a2c3c58345128e28f43dd83671f170b6c6854f5b9eb63d0c2e68f4c9eb73d6c7c64f7585b61c627adc2e70aca1d4434686971eb625044a28947107e233c3dd8f750b261d747c5835306ce3a3a7c5c69b0d2e17ec7c2cb0509e62aba7bac5650ea239ac7b9c531019e18b418083650f0d3d6e7de878a83f33cbc7c586111f2a07e45638ae515e229cc4ee899515ae16541738f0f190f140c4a089451ca233447ba87dc83f307e47978c871e6a2b52643c75d14da3cbc0fc875d15be2bac17386111e1e142c4a089451ca2334462b87dd119e15143a1803f158a26446434f59980a147a5a0cb4112353c4646785fa990f16547b941f983f23e5a3dec6eb190e36020fccf2f0f7a1d74536875d15be07e45754e7787e6082c31b41f98eba3cbc0fc8e77155e1d442ba83a506ce32447ea8f109cef142c2198f5b0a8907e63088f2f1fae11547ac8f790aea3d6c3088f590a160b9c39e85450a9200fc21485431f6e196c37482c70f1625044a3883f0fba1eec1f28e7704960c741d2836707a639741808ef703ba07e40598f849cef0b1c01f8e77004207c41018fc10c6a1e8c36686d310f21c1425d843a9eb3142c4c28f0f1eb2334a7ebc3531fae20144a287510ea615e41a28f0a9faf142c39e86110a8a152421485431eb23edc32d87510ea60b1c2bc83451f9b092c7cfc02104062d927acc03f05ce2afc2ca8f9f1e1d1ef634b869b1eb229845338a651f9a29bc52f85030b2a1ef27acc69b0d1a1a5c7ac8ab9154e2b8456e85031bf93f265c6878a9eb31a6c34686970a163d645768ae91bfa2aa27acc50b05ce1a6c34b873d0c223d647ad85450a92150c7e44fd381ba16542904fc98a1600fc2198aa315621654375878b1f3f25044a28e510fba233c7b94f598a161a3434b8abf1f922bfc50689cd0b2a360446588c91ca2334442c85210a3e161c2c280dd01ae059c7ac4f959f163cbc7cf8f9515ca2bc45398ad70a163f4c3a88573074a0d9c51e8c911dee3f563dd89469f9f3c241d882371f9d3f4e34b868d0d362c345818fd19bfa2ad27cacf951f193f3e6bd8f2a9f9b1a3434d8a6b0866297a7cacf951e993f2e16d83d09f931a3434d8aac9f2b3cbc7cb8f951e853f1e18083591dee0f4c0c180b5035e3f160b680e30fca20027cacf870a160b9c28a83a506ce32444a0893f128e20fc66887dd10aa1eec72e83010a8a15241ac8ef700560834059803f07ca) (ReplayFast.packedGroup 6 0x19cc30787d8810b1eb42c081f9074a209c0428a46a03f15cc3aa427f80322342042c95d13ca0b9c1b98cbd203e1e3c4a0893f107e307c42a8e5d0602376c1ac835704fe07d405a85ad0f9a1ebc4178803010a05b280fccbd134a279417383730bae175480f8933125a20fc4298bc506020d641ab878d016a403280fc5d1149217542eb85c9197a26944ae89e505ce0dcc6ed87710b2616b42f9901f0e86295c2b28e6b182614c42ac80cf0cc20fcc214846f060229144208bc908c1407e173891d123631b442a8bc51cba0d5c3c6828d208d320e00c891099032a248528a3a904f42e42c082e706e632f441390c7169332f417383731bb61dc42d68ba716921e3c4a0893f128a20fc42a88cf173e39741ac8357041a3ddc604c7cd21752d266ed85930e7a0b9c1b985d11902302464189ed13fa15947358c01019e2d22604c543173e30244b24c838bae0dcc3b88ba71bb616b465e82e7217a1ebc002803b135a200c194816d109221541ac4c819bb617d42e885c90b260b9c1b98c83203e02844fe8fe71cd62dac4f080cf020632040a4501f9bb617d42e885d70b920dcc3b88ba70b5a32f417390bd0f5e001401d8039137a200c7f3816d13420d640a487f510ad32f61738373203d209e2c082e706e64314863858105ce0dcc6ed87710b2616b45d39099197a209a85dd08d105e021265ed0bb132232f44b250c58b020b9c1b990c5218f24cc496883f10a62f1472e836f06020d641ab878d0f1e083405a82af0bae2ee2862c58105ce0dcc6ed87710b2616b45d39099218a209e3c78941127e20fc42a8b9f1cba0d641ab8cf5041a42344138085810a09b2862cddb06e617242e885f52176320e64189751fce256285dd0b7217a1d0c4ec50b9a1720b9c1b990bb14f2430c80fcee5126624b441f8853203d430e4fc89710b020b9c1b990c30f1e250449f883f1096307c42a83291bb60d640db85ad2119430e4dc89f912e2160417385d1217a42fc55b8c1f145643062b68c00a17726e44fc89710b020b9c85d8edb217e3f1a76dcee5193e3b6a85fc5d50bae0b9c1b990bd126624b441f8853178a0c041ac83570f1a034480650bd8baa175c17383731bb61dc42d68ba70f8e1f3458f88f5217a1e344a0893f107e21548468358a17b0b9c1b982af0dde0d5c35f8857107e26ea5d3c2e7174d42ee4fc897105ce0dcc85d85d11922250449f883f19a2307c1b783011bb63b9485685ad1f073e0c07150bb863a160484e85c91f8f3f1c3c750b993f225c42c08ac50e8642de1738373123a246c60f8c6d10aa2f146ed8ee506b21e3c2d685d7211942d649b88cf0bf93f662d68fd8a16707d413f826ca1631d8c52950af8a9a151405f8114a15b02cc2878548a157033c29a50a989d21802853c4e9163d42962e485d11fce2b52851c0cf1cd542862b28573145932ee01480271975427e3b18ac0a13b29e45159083156d426e093815c905320a458f509985ce0dcc50c89f916ba282405080a70e8624744918c6d17920c04067853907e6106c4fa868908d1425e4218c5f028d425620d8530a127083459b50918a1e02ec2a4508f882a14c2846c2e706de0c043d780b5100605b2845c763160d42260d985fc8f5b07e41d287ad210d3dc67b88a30901b0b9c1b986ef0de60abc5768ae906ae1a4442b880d107e24e472e89bb0ee2082c6ee8ae683ff0b9c499892d107e1f74429835906ae07fc136805d042605b406b8304a1030b9c1b987cb0fa2200c8408ddb0ee216c42d98cf5174f0dbc1418ba7107542061738933125a20fc429908106b1421e3b18aea8f5b16a46ed892d178a1e3c2ea85d70f1a0dcc173885306ae0abc1ac8933107e39442c08c29168a1eb44f289a50f962c7c401816d01be0c1429081f520d1421606f8304a10715b47f147ad8f1e175c3c682af107e160472e836f210208343d6508185ce409c18080d702d92d162848b44a0ff17842a447598aea1a543ac4ba38bc22e8a83ec4cd0a8941ee2f08cd3196140f62ea903c87f31f441fc8b1ea0f329bc3758a6aa0ef036c0a540d58fa22c7c80290691ade147c20283fd19ea03543d150758d263222839c7d1163e401483990691add41ce06d80d307f333d41fc87a2a0e3182430387a2a0df1744815506d86ce0e94173883b108631b44298bc517be21841ac83570f1a1e3c1e983d103760abc267818305aa1f4458f87b1100e33d43ff88c503ce05b42f280dd0a1e34ec2528522a0d7401467790698a0e14243d15067820615a42ad50659086317c5ef884117922d4c06e80490806412c3d985f908d1418e7db844b16c941863e88b1f0faa1e9c67a900507f1417e103827090031e9c0db880102d9417641d8c6d178a32443c78ad70b9215b42ad8c01024e2a2a600c849127e0ca43c781031801416e06f80d719ea1f243cf90598f8608c40258262a0af0d9c81650558aea40ca829c56d1f21414682782470ac2179c8104bab8ad62eaa827c247089a4082826c0a1014a099a825c4030d02147c39a8b70a0930ab41598260a08f0abc59e50438e8624745e9904287c30f8443550458fa22c7c67a9005080a149a821c7d10faa2c7c67a900507f21e9c820c50901ae35ba1fcc50707f2147a7abc11701760d6208bc3291dc23d5c08b503f87e618e281ecc710bf540ee4648d80a07327bc4f18da913fd)))) (q (q (q (ReplayFast.packedGroup 6 0xec01e89a1137a0cbc84189ac83ff0b9c496885306ae0abc1ac8933107e3cf404487cb163e20bc40181ff0a1241a40b6820d210932f660490030ba217244cc8ab9213a32f486150038f1e24fc60f8ddb0b52427c4dd4edb8c6a18e434d841e981326641b982e718121e3c76d85a919ca3f1664f8dda9db73f141738edb133225c44dc90be98133f141738edb06e6250449f883f183e215479e8b7706de376c1ac8357041a16b46044fc793c227b484189fc9f8b27e42d480dd20052d261b883731f360b9c28a8fc70b9a175c1d29109197a2d24499892d107e214c1808fc506b144262e68b49220f24e4882c7bb1ee13f1e28a83a513323f1a71bc6f1086238dc65850f38a1a151282ecc1f1801403616b86b90e293cf6014802b06093c9e0538f2691eb23d435f4baf8a9a221c43f48298ec62bf21b8cf891f360b9c04283711052277450e8ac70f360e941b39057147a2ebc2e685d70baa174456b905d21e615b48138a8b1e7a2cb4600885520192ebe1d29057147a0d9c4ca8a1d13ba0b9c622878f15f6250449f89470d2e20fc42588550f760dbc8138e5d06ae0f4410682cf04a62ebc7958c8715162b5c1a288dea20710a487ec5030a89408e2798fb18dd61c4a7d7c695191120a617387970ebe3eec1d2836705b60f44431886110be20fc42a8bc5060239741b783590f1e1e346278185041a06ec2e686ef1382280441449a38aea268a6d3c1270ada369a593c569164d0dc6173851520460dc457285cd074a0d9c3c78941127e251c41f88550f763974180836f06ae0d6487583d1041a05940b48fb086e314541b890fd128224fc4a3883f0f763eba880c3a521ff0d9c7e54faf90aa0b9c1d2836707a60f441808e5d06b20d5c1b781e3059e02d47d750fd86e202147cd879705ce43f41d2836705b61e3c1e885c90b9a3cbc4318a2f16d6212c7f38103065229f287ecd3315c10dc60428f9b06e243ee4a387bb21d543e60ed8b3ca1ef122431984850966436e269850086e31e5c1d282e70f1e1e3462785cd0bae27045008ae106ce43ac86d86ef10c61f2c41f880306e20c04068816ca1e717242e890f2a1eb15bc84a50f3a1062b5a7cdc0851f361dac3cc50f18d8a18ca413c5a9104d3e6e86a8be31f3543be45d83589f5f08347d750ed88522dfa5e6c68b1799439e2cd90e69c57033c71550eb874a43a61b38ef6a1ab43547a750e782ca161a7cdcf9b161d4396343901a92a308ac4a850e380921192870c1cd0199202e3e5880aa1bf180425085fca1bb092432f50d5a1aa3c3a121c2430671436e17383671dee0d6486cc85510c143562e690d521af405c572443d8092119c21e8468a1ab1734869c75f1e853dfe01f80391efe26d2868c673046e1d045998f2aa19f1a3c64450cd8c12181c2548b36a01b0b9c180835906ae035c0dd900ca197401458f50c989521f1a863c42908cd42e61b38358a1331d7c4ee4cfb841a0c0a1b8c2e706e233ea82bc2e720ad400e05380a30142180c0a581f98fea232a042c1f9010a299c85c8a650b32400c84c428386ea1dc414183569f4b1bbc7d250c589d210bc23350bd8d7a24c268cc2ed1a3142ee1d28f70a17302145f450b78f1e0ecc1da87730ede17ec81e837509462cf2852c35706b60bd40b64b358ce608dc59a8740a13329946998a66a08f34cc801c93f183e30c27b8c36d1ded3cc61768c009dab27ac00b801b003223ea5f4c76314d92e9e798892c937716a476a4085810a07e44dd8a4d14960e944cc49bb810a0b9c0fc8373174e2b641d289bb107621144298bc512720d643c785831bb526ee1d28be91ee22aec17383731cba0dbc18089bb041608340678ae7127a24b45e2878d0f1e3cd46098f2e927b2b64502897d138a0b9c1b98353127a376c35784a90b2616943e48e6b1e5e2b2c3c7850b128224fc3ee885506b218d40b4868d0f4e182c5744f7195b20b9c1b9859f1bb624cc496883f178a0c044dd878f01ba2b9c7b88f2e97d32b645779003126624b462b8bc50e821e343c786610ce61a243748be91e5d400e1b982e71bb61d0c48e891b10aa2f141ac85830f1d2fa65548c8915d122b621988ac974f02140fc83a5197a26644bc89c1140242dc3a18ae3174e20ec4228bc5127242f43c74ba7933228044e08979197a2e9c173837306a639741b789bb041a2b6c5f48a2f217e1e3c49f8c1f10aa24f46ed835906ae12a46044be993322fa44968bc51922400c5644be993322d225d3c2e706e60e944cc89791382280455c85a91bb624b44298bc506ae1e343c78c4f055e175c84049998b3217346ed88bf97421e3a45ecabf0dd62b0a007c48b1126018c4cc800e917706dc05d816c904f2f9c6ed47d38cc218da3d6c1bd03660522307c6050cd2189a042c7ad0b0207e40428a4d074a030e502897d138a0b9c1b980c315de0d74499892d107e214c5e2830106b21e343c78c4f030a02d440681bb0fa50d7617383731bb61dc42548ba706ba06240c983590b6b0c0441f8856818728144be82e706e6030c2da892d10a62f141ac81bb0f1d16d617383731bb61dc42548ba7123e0d7442b818906b10d762da87af1179030e5f3837316ba28144be82e71bb61dc448f88570186064c5f48300818712a417383730b6a22ec45f88bd0ffa018c1b78283107621141ae892702da1d04005800d0186) (ReplayFast.packedGroup 6 0x100c4c3851f0d222f4c81d8022a35719248d4c10b1eb5469e20283fd166d46963ec892c9ecf1744281894d004a16546288c87128224fc7288cd10fba21647b38544a34700540098011021a0ca442788051a8a142c8d0c75f116d467e0e381eaa33b1744785519b8d7a0dfc3bb46d18da21b3c03b5199868e465e07c8314a32b0d9418c51938a9638967128648980f301c2335191846e043421986750092341445788b3185e1fec428826502920f2c196518f8d3a12228c6c435086e2c828c5c393072a01da8c4c8510e75461e2828fd288a70fac229518586da3dba8c1c2db0d0a1c628c0c37d042e45ca71ec3ab05ca38f4594517f9d4245f66338902a2f70e040ef83d6a2f30ca48b483a90fa145ce727883f22db189470ac73705fd21c61a18b7d0672031c1de81329027281c00c801712251e8630482e90fb9115e1158e1488730e0c35e8770863f1824174886a85f31ac430286630dd61e843c682f90c8a239c6bb8c1f120a1dc41e3871485f31bac3d0878d22e60e7c3c586630c0a1ac401f84570996204c48289031c9e35dc62b8c1f16de188c5d98c930ede1dc41ed822b094a06541458d91063e21e421c853f05f10c7e252822b03e6315c1cf88710f46101c28482f98e7e1f7450c831f05f227b44f48ef186860ce26c8c03f22d9204e37587a10f16132c22b803f0f1a45cc0e086630c0a1ac489087130fa21ec444a887d1026188c5a989350ede12842f984f49027132c1ed849f0872174427a47a18dd6198c30286b1128224fc4a18e4f1aee307c7058b6f0c462ecc6498d910ede1dc4890828b03e612940ca87cd10262ca410d44578dd6198c30286b108ae1e2c4a089431c9e382c778862288af10cc21486eb0cc6172422b912113fa24147278c570f4227e439f8a1922ef15942ac44578dd6198c35891770e2a115c5d988d916a62f1449a878d078e1dc28bbc03f0dd6198c30286b1120a240c4808e4f183e2f145b7862317661dbc3b8878d051610040ca917322db1f1c8b64457807e1bac33186050d621c4c38a84ef08ae188c46c8b53178a24d43c6876f0ee245cc8b69175832a0a1c3e351738dd6198c35882b10556324c4728714a2e30dcc2cf830117aa14828b7c1c9026145b6265916b83822c7a8b4c32905620caa8b3c0d105d60c028b2c37d107e393c18382ff01b2034439b82e90c4a189c35d86bd07ee2cda61bc5350a6e06a461b51638cfe1d028b0c0190036010a8afc5dd19614576115915b8dee195a8acc031006a14ea8abc7631cca16428aac55d22a7137c66051518ce61d028a7c3f30a61453620e8df2a297029c050846913e90d761f9835ca29314142c351478cee293a8a2cd4b0e85450e06e8146a12f00a40138543173e425c4ac5141829244fe3fd88b2a27b1ac438d513b8d621c4a47ac7cd11e944e62d185a51f4144de49688310b0944d65ef87dea267140c523513188de0fac21047db8fb61792897d0710fb144b65ea8522a2571e2c3758afca253225427a512787e6033c2915125807200f44e49123842e098a890c0a7014a1c62615c3b30dde1e3236ec6dd1855447e8268217141144761ff8460a2371b3401980350c7140c60198035206218e288cc03f0076152a88bc75f13814456031889a96772cec67a510d880a1acc80950859f762c3281fc75f15c123063e58b1f1182179428287c707fe167428f4085810a299c81f910d074a299c842878ea22710cc888c6450e6a1512887c6910ead421649f8c1f210a30c2886c5cd17d1442e1ba910319ea44262d686b70edd440e2d790f986ee1dca861c4f31b023f6430085af21f121ce20588730f9142fe4658e411fb233d21bac37521631ae43b8509d99a23944815813d1a75364664986b11b222dba846c3750ee142162cc8be997d2299247fc8ff0de942060f283d4a0e708dc795503f810a3e3a813c6b50e29400e10790729f8f183411886469f370fb425684209d1f0e9477b493d8f8e07741678b1e901b0794071480b841640fa3d2c42b21e5160e0f181930bf90d76067853884bb159c29a40c38b7214d2042c2e7010a3e6c0ff89c512fa281452687a515e20dcc7e383a501862aec12e878f189e1e344068e8f06ba24cc4968939107e214c3dd902706b20f4c0dd836f9016079a1aec97d140a0dcc4e28ddb0ee2167c357906d133e2ddc573820b1f6909761b982e7128224fc4a3883f183e21543dd90271bb60d641e9859f0b6206bc84640c3874a0dcc173851506ba172406185811e5e15942ac85830852376c4998939107e220c3dd899f06022ddc1e88ae7019e097412d853707e6106c2328aa886bb14541d28373140a25f4173878f188a250449f8ae7107e307c1808b7706de0d74067820b041a160449e4fc783fe02147cd87a50f353cf63b18ad89d1f0dcc1738ce510762114429893906b2376c0dd859f210116d68438ad88b070b9c2c985831cd60d6406785b4997b20fc180497b8aea25ea4ccd0871e5d1e965268a05138a0b9c1a98797074a0d9c747886310c2217c41f8855178a0dbc72e835906ae1e3c627878d041a06ec15787a486e3440c32a41ff83fe0dc41d289991691302660f8848969342c452541ff86e23e6c5a483a513320dcc1738c09200617242eb85d50ba232f42d48ddb126624b460f884b178a1e3479e81ff13c227f48608fc69e7b)) (q (ReplayFast.packedGroup 6 0x259c193822b06520d2c4b18031002a004c0088033062e0c641a3836511a223cc11b810d130e24845bc8e6f12de1edc28e8972a19b167c3b9451d8092219c467886311061fd400a8013002225fc0f2814b1ece2454816802309e6406c28e8602a05b1e5c63d4f6790c2307c905877299f30d2c4b18031002a004c008803319f23c664c98317063225fc1a383651dee23ca67cc73d12ce0ca4081834b12c600c40178033062e0c641b283d303ae05641a7465d8a0a167c290434b92ce00c4017801500260044172902d12b60d2c4bb83ab0cba3d9c194810302b2075c92889470f7633e478c88c29ecf0d2c4bb897f249e259a32ec34b12ee25fc2e88967075640b44ad82e512aa2534018802f004a19748668743132615cc2ba897312de140c7b38849109e212c5e98c6d100a233c431894123da40ac91a8597248e1e4c08181130f8e055c58f81d719d13d9e00880150026259c172834b12ee25fc816895b0cba43343a189930ae625cc7b388b7075600c401783290206055c0eb9251128e1eec67c8767118549464b3834b12ee31444bf50cd92ce25fc1a590cd12ed19761a5897712fe259c00a8013002219744888743219b331c48d465da4a20d2c4bb897f0ba2259c1d5902d12b60b9401a80150026004401985730aea1d3c4b9896f11a2140c3db865d06520c9c0888237130e18dc4c18403042e195c37487931282251c7278e51107e1eec8f68fbd21991976427884b100a250467585450f26261c21486e90cb949461a5897712fe259c1d582e504560c9c927c84b249b25046284f19802a004c00887610ece245478c88b7247225ca925c2db249313cc38c4fbd86f23ef2923c37905fe467e14283d09c8f16a46ed434b802a004c008902d12b60d2c2b68911248625cc7238742869740b44ad834b024a01ac018802f02b2467c2ad50418ace14da1a5d02d12b6005400980110696490c48c4e4792362f144b383ab12fe14f48168edf0f1a313c8208e46a48b16a4673504192ce246c59882e51dc2247463683ab12fe40b44aa894d004a045c58f80d7200a0de4180434b92ce0eac4bf902d12b60b944aa894d002a004c0128011069615b472389110e86246c4938bc516621eec76f878f0f1a313c2fa8ee107a62c7c1bc9004869700440098015069624544b383ab12fe01ac0f5902d12b60b94018802f02b2040c194884b12821e3c2e691a09c8f14f44ad82e512aa253400a8013002215b448887432082246c5e28b311dbe1e3462781168697259c1d5806b03d6482c1a58e46a487159c7375241899619121a5d02d12b60bdc018802f020605640ab856d069548fe4308c1f19cd3dae39d82371ed548f61be83ab05ca25044a3923b907e212c3dd82ff064e094c91b52398b3e176445f8ce6a46f0df41e850938426424a812c37b204948d62f0842f0a8933e61d08cf8a19b25544a680251a7e18ac8668626a467070c09c523192aa2534916c78f189e1f6a913c75f122940b64bf801500260044816891112ce0b940f28743123624944938b3118be1eec9168915244e0c9c1ea88d104b2052c06e891923ba398445b85931d01489e0088013002a48b448a922712cd48be2e58d44a45b00540098011205a24444b38743124e1eec1be83ab1ded40b64b383ab205948a61be80dd0b524882912c5cf215140b60088013002a489448a837d12fe07944b382e5205a0f4c48c88632406212c5a88976a44b004400a8013244a2484914897f240625cc915d057243948a64b3801500260044913c3a1243948964bf896705ca00540098011244a24648ee88b70a16172c6fd522592ce04340f282e512aa009406e8503028a1fcc3f88bd318da2cc44438cf106020ca48b4902b0a96169c2d583791b21488e1d58328a4430c0441f921f9266339a90ec7611185419606e9064a25b085c340912ca437092c32f47d3806a00cc3e9521990de1efc02580dd080d0ee61dc8329242f06fc3c75215894a1dba909c0b502d542c600a801300221d944874383870642c2908c3b902120ca2907c40109421182906cd4b0a95482e8ef897ea4131d8448a445f8296117c27b51dd806a00c48ee485b8f5e216a903c5d92341481648c92038aca39ba900c5b10edd47fe17b8084a3fb214419550898ba642228fdc1130a9147e62c98e60a3ef1f6448d51f5876a3b72651c6ed194547ce37685e10f2547c61ea818d07a147be24f84a11a7d47b68f583d3031e062c69d51eb832a064469d51e98dda17543c551e78b9636028f2cdf50ee1478e10c837905fd47861db8ee10f19477e00a80130022164c2d48e61123147762dc8538a3b70eac19351d5983e47543b751d98a3a0c0a8ebc6f720e947565e9886b0c2e147a8e9c74312214746223898696bf19fc10b8b5ea39f040c0eb8156a39b1b1431c51cb83ca47261e9891f10c5471e5c88866a38b19548e1c65b0df6092a6f5c605046e3cac424884d18ce30bc5e488eb0c46099423486470d5e0b342738deaa38304940f551b9842e25544a68025221a46e45b851bf8c0e18243cf5065842e4194181512d88062dc41818735225946f63758ea8a13700c4017909aa3771cd429151b98c0e182459b51b785b626728dac5d919b146ce1a3895aa36305840ae81c303d522a628188a8a35f32146c051ad83ca227c678503b8a06005400980111aca) (ReplayFast.packedGroup 6 0x794330806f130625544a6801500260094008869111a2235c10b804923f217f446587f5195e220c6ad814904c6347c86280bf2351356e330806f130600540098011195e334467589870d2223446ad8022a06f0ebc59e4e618bb21e3a4ebc0150022004c4eb89109b43348c6b049d78022005400985ed1b4225fc47981e5249e249446789d7122a477473088b70b2631362e685fc93af247460f80130022005447d8c4d13ae339a6d0c01300220054018802f2062159c4bf89770e86246c443815102ae040c6d08c958a16172c2a4415184b601ac0a88c9503d540c60358031005e46c27c0c5731cdd3c6612d856d21353b5e2d48d3e9b43243c67cc763116d31363b1898a92cf096c19e865f020610a42268977112f140c2a54837862e258a3e9c1b3036a1e3a363c24d012e04ca28dc2c504990d2e0f280dd028901be0098011002a0d2c4c986c7006a00cc28d8085118601bc31c47c385b60df475446c784b600c40198343062d17e616d83d10ee2173e60f886080df01b403787650ec21b9228ec76511850d2e01a80331dae005400980110fa61d0448e8c1f0696243c88d877112290d2e00a8013002200c4019834a8a3731344c5434b86ca0c6447d837d06950aa615882a8871b07ec0f982fe85530aa41e8434ba062245212dc95f002a0044009851b11ae0d2c4b180310066096c4c1831906ca3c644b3838d122225544a680250fa61d1c491891b124e23ac59887bb07a20f4c16a82cf046e0c9c39b832d0c92191c0d8925f0bf213340c784a91679146e12d89832346263c01a803307f31a2c31b425b9e3200540098011071a24443a189270f7649541e9825b121214744bb83d10d8e0a2449288cf12aa253401288d1059e49644bf81dd07f21f543e485cf094612a42fd43f9802a004c008838d1222259c3a1891d17a6246c59888871e32249c3dd925507a61b1c1e8828904b6242441b851d12ee2344167851b12e649641fc85030cfe248c617834b129a00943e187e500960384291862107fa098c11787a687f3140c78c896712aa2534012810d03b23514196854b099608bc3e88f8107f1147628e8015002600442b58cf911e520de78c8967002a004c008851d05e20ca4082811112b615ac490483585e2142443546c7802a0044009825b12123c644b3838d122214743a189270f7649541e882cd2346263c2fc822b11a208dc4c38693121e1bdc4978659122a11cc363872c8a370e3428e834b12c600c401985711b41096e78c8015002600441c689110e86249c3dd925507a2247463391a30cfa096c2fc82a9106a146c200862b0c4607cc1298605047e0b7440c8836906b00540098011071a244492a8f190e86249c3dd83d105aa257a28dcf19002a004c008838d12221d0c49387bb24aa0f4412d85f9055219f41e989231792247463391a312aa009428d818f0f8e20d492182dd12e6094c81b45f992ce00540098011071a24443a1891b16623c641a589631e56230c497925c84b700540098011071a244433e8f1912ce1d0c49387bb24aa0f4c1e8891b1662248c5e4891d18ce0d2c4aa894d004a0a24930818f09521f2467a88110bf20cb419381b10e6e0bc417787a707ee189c10d825b059e11a423284bf0fa117e64aa92610952009478c8015002600441c689110e86249c3dd925507a20a241e9818f0f8e225c41a867d12462f248d182a924860b744b98259080611a423285f924c712fc27c52619e3200540098011071a24443a189270f7649541e882890cfa248c5e4925f0a361004251846904b2257a28dc015002600441c6891124aa497c33e8f190e86249c3dd83d307a2248c5e4851b2486246292fc967002a004c008838d12221d0c48d8b31123a307c78c834b12c63cac461877324bb494c48a5243a4b20aa492181dd12fd49660f1897ea48700c4019834b12c60c5c8d1838d12aa25340128cf50f8e1f44404883505ba09641a7813b2486079c86289768a3700540098011071a244433e8f1912ce1d0c49387bb24aa0f4c48d8b31123a2f4c6338955129a009420185270a3e062c39c85090a0e146c3e4832703e61e9a92ac34b232b258c01880332329481e0598b36a39b0fd459b51bb880646ec67651a3802a004c008838d12223c643a189270f7649541b292589ecf10cc27b4c4d806a00cc8e6438d802a0044009834b12c600c40198317068e23cc18c896707563d9c48a838d12d60bb46268977240e468a626c34b12c600c401983190022004c00a8f67122a0e344b5896705da0eac18b834711e623441b2851d12aa2534901856912e625fc4b781e500923a3c431886110be1fd44258855178a05240a58f2b07720d64627878f020a036c1198c4c9ecf259c1d580150022004c1a58963006200cc18b834711e60c641b28f6712fd496e2e8897ea36704348154f6783ca3d9c1e94d0790963344683451d8022004c00a834b12c6259c28e82ed1186494c48a803100660eac4bf83170632482c1b28773126624e462b87bb0e860f4c4c981e5236549661e8925785b6257a92ac34b12c600c40198318a4a700c40199251871a0c6228ec51d1e330eac4b3451d8696258c018801500260044019851d1096214443189270e863c6267cc1e512fd147600a8013002233e44318c570a3a2444927c0150026004446887410cfe1f4c4c1451d99f2))) (q (q (ReplayFast.packedGroup 6 0x234445b90b102ca01bc4c18669013a096c1a18911032e25cc2828e090b2a25fa33bc04920b5065e036806b006a00c4019819682cb25ac495806f1306181404e825b002a004c00886210f02258c1a1816512220bcc1188d25123a248c4358c2f0a0a19dc59d478180de260c00a80130022267c1738b5d10761f644c98505240905964b5825b00de260c302809d00da01ac01a8031002a004c008803306860d0448888f31a4a246c49381651232065e29c83190f020e6a0b2c06f130625544a680250a0a10141fe87d905ea1e9c3e485a102ca077c06d8196925701bc4c18669002a004c008809d04b624ac4b183431222349448d8bc512aa253479985dd0bbe3804379890f163e46a40a8492b86ce0b9c49551a980de260c692891d183e319c334860512aa009449789310c461dbc1c084a50f8d468e1be9208a30701bc4c18955004a129c1fe831119e945662ef878ea23704bc19f4b3b92322cec484509b870a0364183503b8bc232c26adc2f900452f06668906e9677158c73749d78a16446a4b3d227116d20de10b912d0e6e2dc233bc67d1782116413145ed89ce0b3439643f787ee181c3134311929a009417582e90f3d02760188033013a25bc59d883682a31d7448a409d802a004c0088d5b1222259c0a8802311a201bc4c186770e8e248c70588eb062210a404e892923a22482188c035005e120c27391830dd21bac32a8986813b275c4b98503002a004c0088d5b12220544011806f130619dc3a3892311d6246c443825b085224a42a589870206111419d809d062105460a8831192d6004c00880150bda23ec1b38d5b122201bc4c18b5d12bd05464b38035006200bc00a8013002200cc81d831111f605444908b3b121225fc84d809d09f6110c241509b802a004c0088d5b1222275c4b9825b249e0cec4928c5f2135027612d83bd0776027259dc015002600446ad891113ae25cc03789830cfa1d1c48e8c6717a631b459d4151a076004c0088015006600c418888fb1ab62444037898313ae25cc3a1891d18ce2f4c636815112de19f459dcb3b12bd05464eb8973002a004c0088d5b12221d0c48d88870a06259c12d81510852152c8ac8103130e0cec19e8249088a0ef404e41518a7a25cc01a8031005e12142bd815112fe055c8d0c10320dd4566037898304b6152c5e08bd182062f4281dc7612075446e2ec8548a137096c00a80130022040c093834b11e540ee018803300da01ac18b839c92cf00c40198837002a004c0088d5b122219843a38923185e24746368bd318ce275c4b98967131e40ec4af505b885a119281dc66100de260c4aa894d002a004c0128011042e2cec484869311ae366c307840507fa3ffc17582e90f3e1e9c818830706f20dec3e4503180de260c1fe8405042e25544a6802501ba486482d828904cd3ffe0378983042e25544a6802506063ef406e905a967701bc4c1821712aa2534012840316e2412c80987350e6e182430384a90a4640947de8b3a92cf005400980111ab6244433087471236221c4918c2f123a31b4037898313ae25cc12d870b11a21a8410b82db133e098448788c304560ce41de83bb013a1bf44b34d5b9ab625fa78cc5a92135356e0098011002a17b447d825b13ae25cc6ad89151e3223cc7ff833b073e004400a801324553ffe0f280dd002a004c0088103028a1fd443190eb24393c660088013002a356c48a8fff0ea61d54037898313ae25cc78c857512ee25bc2e8911b20753ffe0088013002a356c48a85ed11f601bc4c189d712e600c4017879700463ffc4bb850322b2256c818857502a225bc0ab84030cf2040c468906f1156319c5e990130a461ad406b91b90326147a8accfff12ee17444eb89730a06005400980111ab624543cb80230bda23ec06e81e5235a16ac8ac86012342051489f906ea3430054008801309e6242427385d10bda23ec12d806f130600d4017810302160cec19e839f045646844318cd11aee15146498429130e1a5424151a183ca25340128ef707aa0de41698f26a2b3275c4b98fff12ee17440098011002a17b447d806f130646b42d581e501ba356c48a87970046096c4aa894d004a232c46388d31ca21fd45e287bb028a040c085833b073e3bdc1ea8ca306f20b4c8224fff802a004c0088d5b122a1e5c01185ed11f6096c4eb89731e3223cc06e81e51ffe232c46987f50f760514081833b073e495c1ea4fff802a00440098f1911e607944eb89730bda23ec06e8d5b122a1e5c0118fff0022004c00a8d5b122a275c4b9911b8b2a46827ffc06f130600d40178015002600442fe86030b92139c27989090ad21224240855b0d2a10a408188d7028a3ffc4944d5b8026004400a85ed11f6275c4b985a919ce24cc49b8e5119a2233c6ad89211e3223cc84dd2291f031ce46774d5b806200bc2e88cf120de17f48e7895a93af005400980110bda23ec4eb92031f0225dc4798d5b12fe07942e8909b0f2e24549058daea137005400980110046275c6ad8f8111e6480c4bb81e50ba21e6c8ee88b7213617f4300859309e645642b78908a137142c12d88cb118e33445e285491cc230e60818c389ab7005400880131f0223cc90189770bda23ec03789830eaa1d4c2b7897f12de07942e8909b004613cc30088cb1192356c60f850b165622dc8ee8914a137480c4bb897f0ba2) (ReplayFast.packedGroup 6 0x6948c551a98626468e1c4838b00ed465618b83130c6a18dc0d284b723170a8403b51838ba21e2c2a284cd087545ae3b787730d6e0ddc67a516596e6221c88885450a9a1bc439a850d0a1e46aa888cb73110e44428b0c347009d44b62b28530a1e712e40d480768a2714442894f6590b216148a4878f099206e405a8185056a1f2c3ea8b1f10061e9c838816b05e621aa75bc5cd0e7e247448d89251d6a382442c8bc5119e101420191490f1e40f42fd81b9056a3ada0c4c58b0b0a06e40c48f64a163393c41f8e150c4d348635d8d20831b3f642fd85fd09d2063459e507393de006400b801b122d41b67218b8103a204c282dcbe70ee617d62fa91c8a0a31e3462787d3055a2c7a827c02d005618aa818c6570caa11041238046906b20d417787a688c70ec459683270dd2118a810c0df1e2e301469d4fff93c6006400d801711e53f1617283269f0713c42d381509e2f078c2d585fc9e03073c0994e839cf60c9c1948237021a28d273dcacf20e62a42737c47b11b5319616c8b3c986f0f6c87940118022462a5edc01122c11b7600886dc8da300443684b77802230da5b3c011209d272e0089020931f004482840938022024a4c5c0111e010246008809080870044021409580220252022c0110089261e0088f16808f004402349838022272a4bfc0111d051b8e00886e28d9300443644977802239ea4b7c01118c925ae0088b6680ef004403b49639336027c4a9804d81ba07940188eaf029641ac3e0804c92bf12dc210495b8bb21e2a4aac57102b1253625684909263066c0be48a58dd2197a3dbc29304e11476008851c8eef100c70444c1898245aa28ec6e90dd6272c46b425b84520c620cbc5e3075e1e4a0a8c5d10bf502761be877680d71814036806b00de0272035cb6f126201aa04ecf5b163e098414487c680df08d4824864680db0854035c20f166d00ce2818523042e00c41fe8303060e1cdc17591eb0c4a1e9c14787c8806308441748302805f04340a24025914a148a00ac0dd12cd004e7e28b768023262c0088015002601bc4c1825b013a00944ad834111f6234410b8345122219fc3a3891d18da33dc28e4025813a096c017896300660764018925312d6065c00a801300220d0c488806f1306234433f8747124e1eec48d8bc5004a25544a683a5189e1e341e882ad0f620b6c47f4033813a096c01789630062494c4b58197002a004c0088343122201bc4c188d10cfe1d1c49387bb074a0f4a018c015002600440178963121e01b4035803100660c643b2839a806b1af41bf8770805f262c0088015002600bc48c813b02a20bdc0128987013a00d43db893316511ede04e8025130e0bdc01a80150026004462b91d300de260c00a8013002223448c087b70ade39ba01ac06f1306005400980110d5e1ac44c7890f0dee096c036801506a2480c34890070cae092416f872d1d0a11cc737402f81ba01bc4c18015002600444af8217005e229c422899f060e468c461402f804a261c06e895f013a0bdc09d8351005e00d429149678d02100c5ed8836805f01bc4c18217002a004c00887390a060c0c4908841005e2d4c896896e806b01bc4c1809d05ee04ec1a88025130e0054009801108062424017897719e225fc905859512cd00be34a8035005e111c2b484849d5f0de410c83069d1310cc6d0c50b0b9615124c9c12f0f0317a42ad43118a161764675416582060cfa012c16512ee0054009801111a201bc4c18035005e25fc01285150a06264c3c089111a4a2474491891b124a319c5e48887119e0c44479857b03ca25cc4848da10a8a3abc3004da182ca496c4bb478182ca25dc012850312fe0054009801111a2027412d8343068a23ec47980dd03ca1e043f988ab11921ecc48485d1013a00d401785450c0210a427384810e9e120a012c97f02ca25dc0378983002a004c00888d10cd2027412d8035006224646d08343068a23ec47985391cde085c0f285930ade25bc2198025122a477445b850b0b96353c2a24025802a0044009825b013a0d14479834311f601bc4c18955129a00948b2921e9b43004400a8013123225fc0b2897711a20274037898304b6255401289111a4a247448d8c67183e31b44438da1116e477448a8e8902760d0447d82171b360df435d86bd060e0bfc77282eb1f053a2600a80130022244447991df0ba235826d0c01500260044488897f006a00c428585cb19d6242473785711b4223ca4c9c06f130619a404e825b002a004c008881d185e248c3a3899306860d1447d88f301ba1e02188c06f13060054009801111a219a4302809d04b60d141a0891111f634945af8217123a183c5b88c6d06212cee16a821504c125ce33484330806438a495c6eb0e310c463c084a707fa40c41888ffe8f0301bc4c1821718ce31b46cd860f060e0c0c147837b230505960b2876702ca160412d853d00de260c00a80130022234404e896b0f02258c1a18341122223cc692891b124e2f143dd8197074a380474783d30de60764918478192d601bc4c18669133e31b448e8747132600540088013032e480c4b9825b013a0d1447988610b0225544a680251d1e41b20b2d0b112d605940cbc3672329059600a80130022234445b90b112d624ac03789830c0a027412d878112c60d0c0b289110512349449387bb1d11059600a80130022)) (q (ReplayFast.packedGroup 6 0x1a2c50b8611041e27dc4cd808d0116254c047853319f63b542a087a70fae143c05e87d899f720644f781031336254c3da89e3020e01243d3822d05b63e52299c20f13ee378c50780c3027e1a2c50b8321178a19845cd810313ce1d1c4918c2f123a31b421589ef1336027c29984a10a8227ac3da89e3021601243ea822d85a208b413247b5815602a41a0815e8a830ba467d45339336027c08787d50dde0eb43c944a19336254c3d187eb041e27dc6f18a0f018604fc3458a1706422f1421589e70cc22e6c4cd809f0e8e248c4938c2f0f76128408580490faa1bbc168879305620992250c115037a06c4724442b9bc6283c061813f0d16285c4f386611736083c4fb899b013e254c08981110e8e246c5e28b31110e08bc8a787a506422c841db86ef0f2508be177822f23b50c865e28c40827f030c330914f0e7e246c5e28cd917360c842a0850d0a1e1ce439a80c30cc2282c39f891b178a38cc8a7820f123a319c4fb8bd3124630bc5e48887027e27ec3c7878b056a06f4636808d0116023c4f784a11daa10ac261846107e614cc71589e68857266c04f8953163e1e8c108862707e600c406785328643030c3308a0b0e7e246c5e2914f041e24744fb8b9b110e1e3c3c582b5037a31b44cd809f011a022c4a9808f246a151458f87d508560c844f784a11daa0c7c4f387a7042e02cc17583028643266c4a98111064244ba250c0c30cc2282c39f891b178a453c107891d13ee2e6c5e98923185e2f24443813f13f61e3c1cf892518be040c19f833b04560d044f389e32406012413280cf0796052a09fc103015602a42818403246a147c29180cf032605644f1810d021604fc4f784690942266c04f89530f1e1e2c1cf82b5067e2c7c11587c706e32cec4f340c3841e27dc6f18a0f17361d0c48d8bc5110e248c5e48c2f123a2f4c29e808f0186282c719867d229e0dc44fd878b0dd219543da844e86e3040c4cd80ab0152027c4a985030806151428f8523085210ac0678193215a05644f1813f08d2128432d822b13ce01b413140c3841e378c507874312362f1444380c3229e1e2c3748371211e14f40478e19889e19521b8c37113f5030e0618a1f041e27dc3a1891b178a247460f80af015a164c3b786af229e1e2c374872d1b1a285a6ffc3f30c65030e6ff820f1bc6283c5cd81030e86248c617891d18da2f4c046808b011e18cc31a83f30416489c76a8e1913f6030c067830324570b9c6b64e19815602a42818523019e037470c52278c6a082c31983f3020627dc05580a900d2088c4f38689244e27ec20f85030a460fac067815913c60124131822b0cb5489e20a88b501e6030e29a80c31be1474e39f868913cd2e261f98b890edd2e6e5cd8de3141e453c8e9854d08521d0c6868e20a3a7083c4fb8de3141e2014492873f0cfa1a0c5058e23942e32ce6598a129b1b164c50385d11b192e6e330808d0116023c39f891b110e275c5ccce311405083e6f18a0f133602bc054895308aa2e64505914f1c461984349873f13ce285c48e891b18ce221c5cd854d0a92388421487350a1e1434376848108760fcc43c8627041e1e8a5cdcde31732388c330873f1236221c5e2891d18da2f4c6338103141e1a4c50b89e70cc2453c505899b015e02ac054809f011a022c4a9808f244e278c0ac80cf173627bc089811123a60fcc61b848108521514281878b13f61bbc37680f9163e3b5401887a2a3a7033c046808b011e474c29189fb01f248ac76a4b9b815202ac0ac80cf02be279c33080af011a022c0478b9b0682120476a83f32457085c8ee52278206283c8a78a0b015e02a4086810b020e27bc5cd922709012e6e3288b9aa44f1a4c50b8a130cc20fcc3c5899b013e254c37786ed163e41c431186b123f31d7450f51d39336027c4a987350a1a1e2c31386ef0dda083c5904e239732453c505899b015e02b4054809f12a6121c244842907e61d0c48e891b18ce2f1444385450a9a1cd4287850d0f161e3c37482b5037a279c33f86230c4e1abc107872d0f46285c3768b1e9733378c50780af01521a3c5cc848713f610a48a28503229e15125f6cbed0a3d378e29e80af0152474c8a791f91246246c4758bc5110e378c90c89f71c4627ec28185450852121c34c8dd9142d48664438bc51336027c4a9843319d6153488887350a1e1434378878f0c9206f47ad89e69bc738cc6f14e238c7a14f471186990836285c6f386eb222147e629e873f23a718f405780a9011e198433891d313ed453e2e88a069bc7281c2e88a0b140e349448d8887123a2f4c63386652432278c9058605229e189c6f191f8a43f1e9c90ec1bd0fa948665058d251236221c48e8bd3140e482c8a78d25124a233c48d8bc5123a319c62b86650c0a266c04f808d0116254c04786230c4e0a3490c8a030ebe287c69782f91c821aec81d8c910de6018c3e3889b163e06f43e98e9909ee180290ccd251236221c5e2891d0cca18144cd809f12a6142c73089d71d6a21ac2a282b50216041c0fb918ca4170234045808f13f6140c2a28de707e6147c904c5a90b2a287c902c75f1405480e7198534a3f327ac8efc0f90a69477631387370605474e2438453091147461b68a74938f1ce44e351cf928e1eec1e851b9867a146c19d51ab834e236c00f80fea1b30e84176899d21b20d5a8c5c3170626) (ReplayFast.packedGroup 6 0x36dc3c78c4f0b92175c04488391fc6156c2ac89e30206111c0f2814913ee0f541e980492006387614382dc99d337bc4ff8a07143613bc2408bc30e7e2494467891b178a248c617899b013e02340458953011e38744fb8ce913c6049c2b389fb1ff241141cf8789075e3c5c19d833f068208ac76a89e71676085c79b83cb04c141162018a070e7e246c5e2891d17a6319c4cd809f12a6482c8dd85270a4616ac39a878f189e2dc42eb828d2089482e2018a070e7e246c5e2891d18ce13bc4cd80ab0152027c046808b12a6023c067815706823b544f3821701ae2ef41fb86090f1e313c3d385d70fa93fe667489e3143613bc2408bc30e7e249c3dd8923185e0eb415689e720920f44105821706ca27ac1a0831299d3286c6f789ff1c3a27dc50384ef09022f0c39f89270f7624944678c5f12362f1418e81e513ce01240a58149016645d48548ff9075a33a2854c5d5215145d650391f51b693fe64cd809f1ff1400e50381e509021ba44cd809f12a61bb437784f3250a1804301865f0bae1e242148b1f07aa0f4c90791749c3b281c24086e917861cfc49387bb124630bc48e8bd31336027c4a9844720ea158c2b5865f142e27ec4f1822b13ce1bb437782db21022cec13083af200537be50d8a070ba22f0c949448189023874277848112c627fc50385d10cc20234045808f2416279c340867b13ee285c9538ed51bde27ec2b7878b205a24fc50f8c1f1bda2ca26f7c4ef090219844b189ff2416279c34089f70cf6285c047808d01164a9c76a92a9068a278c50385d1235a16a46f78a1ea553281c2e889a713f61d4c4d1879713c6287c2d491aca54f281c2e883430ea6268c4d3879713c64a9c4fd520ba4161202953ca1f03ca16a46f48d2e92c7258c905ca0f0cd2279a4b1cbc31436362c4b14e1d94362f0e33f89e692c727dc34089e6890336dc24048718c0a191a240ca0710e2283c3028bc314364a9c4ff85d10f2625044a289471c9e39443fa8caf107e33446bb88cf0f76444c3228647085210dc21a822b13ee27fc5078605140e02bc054896313f6396c2b78a1709020fcc4f3862705b6085c8408e1c92c727dc50385d109de266c04f808d0116254c04785150a0641bc0818f1724162df42ba8ed513c646b493681070b4e01ac4b152a79786286c4388a0f0c0a13bc18e853d20721e344a089471aee1eec323822b1b62281c046808b13e60f0c8758ef113d521c64f384ef140e1844033878d128224fc4a18c57183e382c8b18a1b1ae6287c6f6876f16523a843b885a913d6285c1b2836d13f60d0c8878313062a27cc6f085650452080c4384ded8d62285c3488deca5470234045806700ca0e6c1e1831306724a861018228a53f1ad467a4d6b8756181433482371c76191a277cd7309dd1b9e3758a170f2e35aa277c9ef13ce0eac50380af015a0234045808f143e1b9c94f86b1142e284c951872d0e5e19843cc87490d221d2c34e8a0f13ee181411b84ef0de21bcc95089412532493a950c3ab133602ac054809f12a6212c6bb91db065a192417782f1020610b40af87a713c604243ea44ef8d2213bc507529f9426022c046808f140e4a844f746e7943e18440338069253e1b9a952c2cf0fa14a7e4f786af140e022c046808f253d4a8e37486f70f1a283c4a086050cd223a611b88e8a543287c94fd24f253b16645d29298a53734d450352998b9a336294bc3ef08a14a566b9879a8e230eac4598cd10f76232c4a087109e4b33449264d698ba22d446b48f24a5273ccc6da5291831e0f4a947c0cf060203e44f5528d9bc2278a945c76714054a262d285a30f8d4a1e00e817c9b971abc6e552858456279c0248d54a5071e3c0de8548a503140c704527f870249f62d98772a4f716c41ff851e98cb0d143ab42d385a6319272bce57141549e63468752a3ab4754204497392e649de2199275a2ca21fa939c10318653bae3778eeaa4e30dfc35c892ea4df0374183526d8216178c2a4526b8d721dc41438714a0fb133c83e4ba3910e2f145d152699336027c1d683af163d499e1118318a4cb0eb4379878ca4c31a1c40fc049103d497e4a0893f1ca2307c92ecb890a3d496e2cf80dd24b3339c92bcc9d0cb9231603188c499e733cc3a1525586da1dc2929c37f07a1493e3b18a02a4870eac5a852318dde2c7a913c2db07ad480e1e18c32900f201c0f3512f842e3b5288ac67d08062ef27cac317018e25da724c1db0bf938ae2ca8a029c530a241e84df18b7237c26f1d11509ed2c763588b1c9a07167c3b74cfb91d6250c6974cab8a0638a25cdc0af015a019c0348d951a051f5e2e783d28a6707946f444ef9c7632aa250c88719d510ae2d4822d88062c72107c37d125d04fe21490068187083c4fb80c30cc21d1c4928805027e453c3d2413f818619845cd81031bc6283c09f89e70e8e246c4918bc9185e10ac3458a17041e27dc4cd80ab0152027c046808b12a6023c29980cf016605644f1810b0092453c19084a1103233ec3d38ed5045a036406e87d11f2a27ec16b8d8d0a7633d41f984ef2035128610789f71bc6283c061813f0d16285c3308b9b0206279c3a3891b0a66453c19080a90156033c0ac89e30092042c0598923185e266c04f87d5045a1282299c0c30cc21d1c48d914f018619845cd8de3141e04fc4f38747124630bc48e8c6d0856))))) (q (q (q (ReplayFast.packedGroup 6 0x39ac4ff512f93c6281c0f2822d1416383c4fb89e7009238cc59489330fea42ac0a550459c6608b4505808d0116023c6f085731daa411450b869716520df4499883f0eae0d144f7853505ca4a3a822c08f011a022c6f08ed5045a282c70789f7140e13cc72c8903183e2ca2215c6050855400e2e791b69aa702bc0548103029e354c2a5485b840a08a21c3c85b070d3fe650385930b5227ec7b3c0f90a713cde1be91811cb724cc3b842dd98ce31b48b642ab87a60f5c15582dc9c371ac43b74e0d803a080c4bb4def85ca0caa6f6c4030b522c72072ca07013e254c2d685af0f5e1f9c0724db79336027c4a98109020a2c820f9c60903e618926d8c0cf1b2b0d9418a4d638de60ac63c682b110e1318e50385d1110e2f144cd809f12a61ce417582e919221e2c5d185490f4e0ad490e4c238b9a4a2a5cdcc230e7d258e1958c6304c51b9e00f80fc89df35e43c944819ae6287a229c36507cf371c3c643718b521dba116c37109de0f9c4ff8da91c661204308806513ce08b4735856508a603f41a18c790dce283c88792948dcf0d0c3738a130eca4a8a229c08b011e04b45b58e310bdd08b61f389ff06e2120430880af015201a44fd8b9b141e1bac50b822d13ee15a434e918f090e0fac212422d940e0dc42408b9b141e1b9c50f85a914261bac50b860509de0c741f3903913fe258c37480af015a0124201822d08a61abc232872f0e5a10a43a4808b011e15643b185ee973713bc18e837107ce40e44ff896309021ba45038faf13ee01242018453203611942798429142e25ce348865488a7281c277831d06e20f9c81c81e5011a022c44487fb0296052406e81031b62480c4f543e789020dc43748a07015e02b42e8845313c60f9c4fb89e71736205c4fd8a1712e6283c3488d950caa1cb450f84290d5e117a4b9c681140e17444cd809f12a625ca5cdc37107ce27dc503845313c607942e8853d09de120471986e90c22266c04f895313ce01243408817142e2e6c507843306bb45943f8887f02960d742324b9b9c6602bc056808d0116023c34887311736195422783eb003e1d94099853107861d3419d48178d0201240f282db09e6180446588cd195e220c70582672036188469343e78a7a0dc424086e909de205c1f3856f0c22269c34a8f79068602144f987650ec22e6c3cd4817940e114c4f185d109de0dc4046808b011e27ec40b83431daa02148d689f30b5234563b08a1e902f27ec503845313c6079429e84ef09020dc437486111a2a205c5094d158116283c3758a170d3a358c00f8021178704cc8dc48178a06281c2e886950caa10a42a28cd1119617f42d491f888a713bc24083710dd2281c1a28453141e2f0c50b8a131a2a27ec2818d73143e37b42d4845f1caa10a44fb86950ca9090640b82409a2b3e4c676c75d0f352f0e50380af015a1a446ca872d0caa287c357842908be27ec2cbc573221d117e2e885030b52386a229c4ef06e20d1450385d10a7a120405780a9011e18f437586e7142e287c22f89fb0b5235944fb85750d3a463c229848688bf18f429e80ab01520234045808f0ae6378472d816102be3b544fb80cf02060df421989e70a9a085c4558c6d060d0f9e5078e5b1c190dc65038a1b1786283c332873f124a233c48d8887178a248c61784810dd61bcc37884ef063a266c04f83e713fe1744061845f06e218042cb813b0afa115427b889519da1f422cbca0707ce27fc2e88a1b1786283c332873f124a233c277831d09021bc437986eb124630bc48d88870186117c1b88601178a165c676c3af1921165e4cd809f0faa1ec43f6889b1ece42ba1b8c665140e266c04f895303c607940ee87d50fa21fb467a90af0c860dc222fc6650e7e2494467891b110e281c4cd809f21be07940ee89e30faa1fb4857843313ee15c44fd85030b4e101470443e7940e286c5e18a0f0cca1cfc49288cf123a319c302859713c607946db862308be12941f3445f940e286c5e18a0f0cca1cfc49387bb0b2e278c0f2891d18ce36dc5b78d01124a317c24086f30de21bac4cd809f12a6117c2eb878901121f441ea83d3107233d416e81911a29117e5038a1b1786283c332873f124e1eec2cb89e303ca24746338db716de340448d8bc509021bcc378899b013e254c22f8ced19e9117e5e18a0f0c0a281c50d86650e7e24746338db70c46165c4f18925119e317c24086f30de21bac4cd809f1bde2cbc0f286010b06117a6f7ca1b1786283c332873f12362f148ba4db7940e286c5e18a0f0cca1cfc49288cf0b2e278c0f289270f76246c5e284810dd6285c37986f10dd2266c05780ad013e1abc3da872f0f321dac67486c111e233b68ba87d099d30a2414783d68f6b12a425186028b2f12045e18a0f0dd6286c27781270f6a13bc0938a0714362f0c50786650e7e2494467891d18ce120437986f10c0a027c4a9856b0ace27dc4fd911519da4114146878924d23c5c2cb87c68f6b199439f891d18da319c30280ab0152027c046808b12a6023c0ac87b5019e3b5475789e7042e2d7c3078307094e0dec1be8ff69787286c24084ef140e0234045808f17861cfc4918927185e1eec6f789ff19d236dc1d682ad07aa07944f189e7024e41243da912e9b6f37bc4ff8a1b19d2281c2778bc30e7e249c3dd8925119e317c48d8bc512462f24617899b013e) (q (ReplayFast.packedGroup 6 0x315c6b98a1f013e02c22bbcbd31a7d07fe04780210406113c32d40ab815608b450580c392a618ca055c0c3143602ac4ff822d14161a3450786610d2e285c4f38433140e13cc2e886eb222224047ba40c3940e02ac4ff8455045a282c046808b011e1cf45fb868b142e284c06185770afa36347b38ed503fe38424a9ca13045a282c35786cd12a52fde5038a0f015627fc330873f1246246c47585d124310ffe2e8854d041b2e3464840ab8156285c1b0822d14161a5c50d868b141e279c330808d041a27ac31c8223049a0ffc5c389ef046e08b450583610c72088c047806917ee040c09088b50e8a248c48d88eb16620cac39b82ed0c9227cc21487650ece12541f84bf78e8a248c48d88eb178a2cc45fb8c638e6e476a5fbc649085233742b04b87824e0d0419e43ff845a282c1b086390416286c4f18049170e08dc4f789e30092286c5038e3308aa079439f891b124a2f1462f81490296040c067833f0a720e7c2bf8bf6841b02ac50b8361045a282c34b868b0cc208344f782f707fe286c3a2892518be246c5e289e708aa08b45058067011e18e41138021040611446318127067e15841cf8bf498c727ec22a89e30afe03740248da287ff38cc1168a0b00ce019431c85310a72089c2b383f5803a03f21b0c22d1cad08361168a0b142e1a5c50d86610d16283c3a2891b1662279c11b89c6815719841168a0b140e13cc1b08a1b0d1a279c50780ab120a0b6c49540ab8cc20d8450d822d14161a3429e8e33225a08346bb8883109632bc3fa8e51140e27ec50789e709e602ac4f79039068636a4024901b07fe0fd45e5820b0446099c13191b905ae08c40818d0f028d2f2e4bb8f95003a46e2055ce33225a27ec1168a0b13ce02ac4f180491aad02ae1168a0b13ce1a3450782370cc202ac05483470ada05840af80cf02060cac39b87390c92148c22c8d56841b212c3fa89fb141e279c29e8455015602a4046808b00ca023c76a8bcb05ca08dc106832b13c6040c2b681590202157400f84509797279c047808d01163b54503903901ba266e0f287b286c319845e5836092a702c450f436186c2281c279808d0116023c6b98a1f013f1adc35c8a130ec6280c2e68a07128247a4465899b013e254c72086010f161f1c3e9923086c31204058ce311266315c6e28e31126633443fa8e51140e318c05889fb0b521dac03380651b3227bc1a18d4713fe140c29080cf062a0e6c5038361234230ca6a3c9ef0686279c1168a0b140e019c032853d1df240e44fb81e50092052c0a48d4702060e6c1b08c329b33281c718892d178a24e43dd8c1f011a022c0478e4d13fe4a641d58a030ece27cc176836d1d1e36646004e4d940e38c4663892c98c7318c7288e4c98c7318c726c9331c6302c44fd8371140d318e04289f3011e02340458ed519a238c405889fb140e16a44ff8d3f0a0608b44cd89530ece3cb43b7845f186e24b449b8c630fb2233c7ae81509c6302144f9808f011a022c76a80b113f638c406e865d251538c629e883f1c62286c047808d01163b5405580a913c640e42b682e506fa0c040678159020638f2718c0b113f6281c711c5a919e536de1b691b69a031754658435d9cd6031c5b540b1845a282c4f380b106ba283c6808a1b0d0a388a680c9e701620d74507822d1416383c4fb86871c45323e503822d1416383c046808b011e15cc2b289e313fe07942e88c8f048e340422786550dd21e2c4a28947119e1eec2fe90bb01c934064f3822d1416383c4fb89e3009227fc7198a070116007c20a81331fbe14e461980cf073e052c7268c90991f15942b9822d1416383c045808f0cb6113c00f8021082a04cc5be8fde938f0eac7e2435d845a282c33986751436383c4fb40e58b3238fa058c0b1143638c4503808d0116023c50185991b7d02c64f3822d1416281c82289e31b6e15944ff835d141e1a3464784290cb6195411586e9225e105405889ef0ba234bc4a0884b19a2271c6a240b1845a282c34686550dd2196c1158a071c1e27dc82289e30092145469b88b5016217446978941127e25144a387f5195e307c46787bb03ca2ca40a585fd04c63404072512f845a282c4f38db706ba283c3468c8f08521954374865b0aca27fc70789f7140e023431b8203049644bc6e68a16991f279c6db835d141e08b45058c8f1c4544be1168a0b0d1a18cc4ff904513c6281c046808b011e44bc374871d1a5e1d4c49f8343183e2ca476a512f940e07941168a0b0d1a18dc1058e0f13ee012471986570456098c29c88231f63033c62f814a991f279c6db835d141e08b4505868d0aca27fc5038e0f13ee41144f18049011a022c04784f308ce21fc4418bc5120a1c4c3748fb70cae113c00f8021082a04cc1258c8f1fbd0d762b2835d13fd39168fe88ee86bb08b45058e0f13ee41144f18e33140e079421980491336027c4a985d106b936de1168a0b13ce44bc6078a0f1b6e391450b4db7940e08b45058e0f13ee41144f180491c6613cc6db88832036119c1f98de7225a27fa6dbca0709e624147d8420d846e0b9450384f3009232bc425888304ca098c195901b08ce0b4410683db086236da897c9e7208a281c4f3822d1416383c4fb89e300920234045808f03ca44bc4f5834313de45b43f887f5178a218c94c90bb1c7f38fc501516d9c66052c0a480cf021a) (ReplayFast.packedGroup 6 0x383c4fd80ad143e281c05780a90aea122424383f30852279c0588a0f1b1627fc2818c531a7d02c61168a0b1c06285c16d808f011a022c0338ed505ca19bc11b826110362cc48ed40ad811e023404580671daa08b45058a0701620df435780ad0c6a27ec10585a901ca27bc6538da481cb02c435780ad13f608b45058635041603944f18a070b52023c046808b00ce3b541ae8a1b06c32f9c673435d80ca27dc1168a0b02cb0d144bd40e5811e023404580671daa0df450380dd060e2f5478c40c398da2f4c047808d0116019c76a8f811b0902b603289f7045a328450540698d1e1a643308a1b011602340478a07141e285c3758eb51731019e033894118ae3714033894118ae01a4668893f00ca27dc1168a0b1c1e03944fd89ef015a15a42ba89ff13c6140c8a78d44815b08b4505806513ee383c4fd80af015212241f98165090101a603289f7045a282c330869b0e8e286a033c0672536287a033c067143608b4505806513ee02c43a186af123a01a431983f3083605944fd406980d227bc0338a1b0e86249c3dd822d141601944fb869913ce285c6db8db481571654902406780d227bc1168a0b00ca27dc707869b13f602b44ff850300ce25ec4f180c3143e453c6a180aa80cf27fc503834713c607941168a0b00ca27dc70789fb0d36030c50f80ab17a6232403340c3845a282c03289f71c1e27ec4f78a071c06285c08681e50ba21c4483740ad80d227bc503808d0116023c056875f2532280a056c22d141601944fb869b015e15a403489ef0ea202b450f80b10d5e1e6c1d58bfd0e5901a61168a0b00ca27dc50380e5143601a420d80c3143e02c435786330cc21a643a389e7142e247449382db183e1eec509876513e60db46188d0b1ff2278a061c22d141601944fb841b140e286c6f889530c66198434c8f670e8e279c50b89e3124e0b6c0f287bb07ae0d943ce878680d301a450f80b10d5e27ec50385a901ca286c1168a0b018618cc1f98be502cb281c2d4808d0116023c5e98c1f0a3e30c42828e3e818719846de406981ca286c4fd822d141601944fb80c30cc21a64347874713ce285c48e892705b62f4c3dd895306ba01a40b288b5224e18e20b2c9ff01ca286c3308747124e1eec48d8887045a282c03289f70d1e283c4f38699142e0b6c0468631044609340b283412372354c1b0416593fe281c4f1857b2102379c1cf81650a950d8618a833906ca0e7c1e8406986ba039450d8a07045a282c03289f7011a022c04780690ebe280c2ca8d6f0a3e033c1f988b504460d8421f83f10eba125245aca07062e0c641a083651a16278a1b0c08d011622d41268761025a0f0c19f40c381ca286c4fd8a07045a282c046808b011e0d743af8a030b2a1d0c48e8bd30a3e0fcc061435d811a022c0478505240903961168a0b00ca27dc5038e0f0d360d0c4fd89e71df225ec4ff89e303ca019c46588d31ca233443dd80ab143e380c50b82db20de30e484040ab845a282c50380b10b521abc6ff8d3e813f0074111897680cf281c046808b011e453c90485fc80cb08b45058a07015e02b4046808b011e01941b08067143e027c50d86970c6a1cb410586e906ba02ac4f780e513d60d0c4f38757184607940248c8f10c6232c4a090bb1a5e27cc4ff85650ece280c4dd8c4c991f1fd4657814917a2098a611c22d1416027c50d80ab00ca1a5c07289eb00ce287c1b080ad015e1cb43748a0713c640e46f08d2f13f616a4281925e81cb308c0338a1f06fa027c50d806506c208b450586970c6a082c503808d0116023c4a0893f107e307c72e80e519cd02ae04f8a1b00ca0d841168a0b0d2e18d41058067143e0234045808f1846250441f80ab1daa07fe1be8da4815732cc4fd8c8f013e286c4f3806506c2308c4a08d771ca20d7405680af045a282c34b872d0dd202ac1f9851f03fe1cd46c18a0e9967027c50d89e7184625043fa8a071bc2278c0f2804922d9323e04f8a1b1846251c3dd83ab140e019c50f80b10eda16a41e989fb03ca4a32611c09f143601941b080ad015e08b450586970e5a1ba4503808d0116023c700878b184627ca1aec9e70cea283c0ffc22d141632cc032409f80ce01941b080af015a1cf404f86610f321cca04fca0700ce287c39e80b100ca0d8405780ad011a022c04787990e5e38e437487091d6a493a033ca07045a282c0328e0314360234045808f0ebe1d8450189f30b9a3c3c4a08c5723a501960558455140e0234045808f142e351c0338a1b00ca283c660866d0dd6027c50f875f1a6a280c2f789410b9a33446bb911322ee27fa04fc067143601945078a170dd6281c046808b011e284c3b18765140627cc2e68599235e332a033ca07013e285a032c22d141602ac6a3841512a61154046808b011e38cc346863500ca1e6c3ae875f0e0a17bc7db8657089e080c1ae88b480cb01944a9822d1416351c34686351c6602ac20a8455011a023c3c387511826287c22781ff0cb6323c125406592a608b45058d470d1a18d4055841508aa02340338065011e35cc6ab87530e0a0c243ae839c9ae71df43cd4d57845a282c047868d1f6e304c2274d47940e285c27980ab13f60fcc503808d0116023c50987631406173428285951eb217ea684c1dd1a11343e642815099bb254c31a4bf78b9a16642fd409f811a022c04784f31b76))) (q (q (ReplayFast.packedGroup 6 0x379a931ca591e0f28f45868f0715e1493e526868515d948c619b865ea457158c6f340fd8a6e326c07e521d8896011a90cc37d07a5483e4a9865aa41b0aec39750ffa1fe0b54133507783be41da905ca0706791bfe37f86fd140d482637c86fb140d0a6e398872905360b7a408c8110f91481e371872ca40b112c2268017008d248600d80170032248208dc0b30235480e3428a50983b0db47b88c1d10c147f6232926308d147e64bb80ff00e208a28e9cc1f1d893186024874718c2051a8d7c6570492000a8d4cc1f1b2a1dca8d2c4d3089d468e6108c30a34301440af519f844a419c31c511da3de44728cac503241a1cfa6cfc5d10b522f9c3b98743123624945e288cf1b3e32428b8c59f0b11205628285951add0aa6735912d034a12dc03b423f86fa0aa41e882ff248e094c11f8815043943261d586410c1645c2144c37d10c624cc4a0923707a62ca4673828920a2063c864518d90961f743058df6a317302c62585750d4546061e88c7705fd45d61a28d469eb316542018f59143d45c61be82e50f1a250449f8947107e212c60f87bb064e0ca46738b29248e0c041c681930952481a8b7c29504e945b61248338a2c30b6c8404c2d933e18146164fc38cae3f0c32d514f8d5e34a289cc91d1236307c5e28c2b229e44e437685dd0f1544e61da837522721f448b5514f92362f14615891d183e0dd43c78c4f0bbe1f4458f928922d5453612386a687231a3c001438f87220e3c03b512f87e614ea893c4330bb22a9a886c4331acd23f63c68c4f11f938a61478e28a1ff0a2c8cf50f3a1e6293c3398af2a1e7199433f8a50a17b2bec33f8a5880cb0194879509580ca4582833c0652315419603291a8a0c701948ca401180ca004236ec0650db91b4603286d096ef01945bb4b6780ca2d9a4c7c065131d00660328018802f019400b401b80ca006a4bfc06512fd1b8e03286e28d930194364488580ca22124b7c06512dd25ae032896a96c701945b1407780ca01da82fc50323ee1d0a822c66504322dbc14782fea0731a4c37c84450cb1409e7308ae49ff3181433286229fe31b1435645b780ca16ec2db80769f7b06848cb4e5d868203e472e4f81853e0c62641c0650036320a7b3c4df09c634e27aec7a30f8e0ba47de4f5b80ca25fc3724f4b96e62cc46de873706553d2653f823715d13b3e5f18e609d6f01948d14e5da32e0c5c72bc29d1c9b06a41cd431b85420a7c18d4e3f8bf6160c6f1404f80ca1a54241847f0aea013a13fc065003609fa4e5c065067a196c4e586569c73156c719c0c7026113a621884e908cd0f1e11b86690c0a085c31388d911c62cc44128845064e09841e382fe9c630b1c1254e11803a2df41a180c7135d383e3c98e039af221c2277c6eb09de324a6ffc3ab0f2537c616c90269bdb019400c80170036230a138c2c104e1379e032841b212a18cc31b8c9b09720a7c03b4de191d6250c7674dc58ba237f26dec2370cea19226ddc4d907de12426dac01f026536a63328eb50b2a14143758eb6941f07245074da38d16195a6ccc68f0cad205640a880e9b1b0dfc16c83d09b1716242c281bb242535b609580909aaf394469f4d538b5217446b28503128224fc4a28e5119a2307c4678d3f1a7615143b7877302a210140c884370d7a378a6a3c065009d350e2e78c30865f0ec4176832e9a6b021452e4d158ede33765d08cd899670be45374ca7a13a17f2646c185001d31fe0ee8f2698a72e8492a4c238492195a5fec86b0f2b24fc3ca4bf389be02325edcba724a92f565e288310f1e1e2c2c282b5099223f25ccc4330cce323259cca5d05da296a50fc5cb0bf5286e28191a50edd285e54b82171485284e54e86b1152d283e065817c94170e847b84a0780ca005c5ed49ff8c0a1914334866314a927ee4dd8abb0b3e2b624fbc50704222ce24f9c1e5113e33ba4f7c99f18ee43fa4f5c0650032006c00b891493cf121424384b10849278e82b8a3c9397073c5b14953858e022a46bd2291459022e032808a88c70bb423147118a063d22215c66708551c0e282871089831a34260470180ca066403b45c38e02026c38145c18b8201cc2e148358e6e20d245ac6791bd920de34088368f6f1a04832406d805601b23cec03f23191c4617391708af700f47ad44c1a19e418a240c9851fe110fe36a914c86bb19ec886422d87c63d2a072c6692179030e05384c081630afc82f40af89b24a5a056c2050f6d02ae065916e8153019400c80170036235a001c003011f019400b801b0032260a046c06518fd022e00c89ca80d316a46124067958e41bc56b4065845a282c03289f700ce1a6c0344067815a08b4505806513ee030c50d8e0f13f6023c046808b00ce3b54054835d13c60374055883b01620c1a056c0ad015e287a061c08f011a022c0338ed5015a287c915808f011a022c0338ed501562fcc058c08f011a022c0338ed506ce27cc0568d14815708b40558a0a815302a40568a1f14361d0c48d80af978a4a6a054c9ef045a282c05480ab84163372054ca07045a282c0568a1f011e0234045806513ee383c4fd80af015602a2057c08f011a022c0338ed5107e36941b38d6c8153281c1168a0b011e023404580671daa01944fb8e0f13f60b9446580a913c603740f280c317ae17f43f985030b92051483389fe815308b4505806513ee) (ReplayFast.packedGroup 6 0x107a987ca990dd62a72955ca0f0b21498e54f91ff14e139ee53d8e7b14910e663af8398884b03cc0788397054601da1ccc42526460f0c1cc92630d2e4aaa97eca9123fe298a97bcad32576153a955c2c5077e4aac9945263a5ee10928e3c0ef019928ee21990e2884b4c8c1e1809b1cca109415d82c1058a0b241df83990c620e7c2c8875f25724c8429a8415083610749878093019605dc19e807705460d941cb8341147615f2559ccbb12b128ee1f986610ac24bf42148a3b0e8e248c5e48ab324c62ad2559d32b153528ee5598aef14ae2c2c51d804922c2471c232532b8e8e24bc48d8927178a1eec3c683d11e1e416c3878aeca64f4b7c5488d45144d4c8e04c8e6526014c861df8399073e0f0c04d82c51cca164495c9321003e032c19e9323264e4ca65be92e6a64f198495a5325960e1d0448e8c5710aa29b485c8969136227c41448aa0a1730b9c85c53238c6219842b0855b08de1d3c20f92ff063229b40428a8f15422a7c54a837d00d14c861e1809b1cca164495c863102fa066c98fc31925cd4c760ac833302c10e663b383988d3f1e64397869ea63739941f6809487331d7c1cc5319a3be14d471980f3243a157298bca1714b94b5e96b8b06a61b4c642c852db8dd24ab43c651578036005c4c343998732455c1cf83c3077e4c3498b809b0be21e6c96d856518f24b9a98cd2b90a694c5e1cc915707864c3415d82c901360efc1cf9308a62b1a4c98b53098b920fcc33092b70be24bf439787991cd61a7434880cf198215740938b091a5b4c2473c8d2ca6132a5c5738a33260b4c247874d2d8f1e4c144a0894714a62bac51b87f50f76079469651578132455a986c3990136025c1628e650b224ae429a930d26294c5e989865ea62b11ec95c83bf261e1aa2989c3eb089d4c3e73585730e9e0cf40658132a61b0e6404b92b90a6a0aec164809b25fb4adc39787490f314ade23c84b109fd0e663b392b70732072c1e14399a56e0e6473e8590921f005c48752f78b920e7c33092aea573032497b52b7a56e4c341df92fd058a0b2432f875f257211ec98753119cce1dc2987c79b161231e497c52b98cc20fcc3af92fd058a0b2432f8e69012e0e641cf89cf25721642955c09701364aac2a985f0a61b4adc3af82c505920aec04b809b261a0e64212839f0d3a1cbc21389cf0e9601d497f8591077e0cf411485c90be20c4c093878f010a25045478aa1152a29745138e511e314ade97e82c50592197c95b86a0a5af2ffc95852b7a5fa0b14164865f256e19841f98b070e82247463392d6939f108c213801f139d4c3623c84b1084d4ade164875f0576025c1cc8425073e4adc039807525fe4c3496d8590a61b05f4064825aa56f1d7c2138479256d4b6e33092daa617172470f52ff80e601d41cd52fd88de0fac21144258ece1092976c37d14d11096976915700320b0404684250c620822967c551089d455e0e981cb22ad10963b18424a5570ccc3cd8754884b109404b82c505824bfc23d8209003a4bb473292fd25560fcc96752fda5fa164297fd2ab25da399404b8021003a0fcc210807302fa164496792fea6133f5485d5307991e2502982ce69260a189a955c2c9255611bc78f52aba5da399404b8021003a0e7c1f98661084201cc25892ff02fa082c2c8875f0b924c1c348930325554c1e3af86a905760b2495b44258ece1092981ce6716114b3617c8b04884b4bb4212863125fe1d8c73252b18f1e1e3496086eb25851096976930308de00841f9842507324c0403992ff003a05f42c887630b920064164820b0cc23c7c73492cd0d3a2c1457a862725622362966c0191e3e39a4105866125994b3e105839f0cc217249675305987e2362981c0210846107c31884ad25ff4bfc980c1d30396164297fc019011a0b0410452fda5ee14d297dd2f325f3021454b8a9905f22a7297bc19902f94bd63b192e6a5e702145504f678136026400e8763048e08247b3827500e205f42c884d909ba34e2012c0250e7d04060ae815f033e0402978ca9d14de2bb482b8a38a5df2b0c2818ad29e933d2452652ed8ece4bae04d92e981320f0a973c08515354b962818ad0a5bf2a442818a8ea29b008420f914d25bd4b8e010801d0b2205f4039841f25c311ec2378558a5bf082403a8274a57317245848e6725714b76311876f25474a8c55e52db8b924aba967d2db1cd2393c96752db92821e3a96cce4f25af2bd473492d58c4e29b4969c21714a54b4649387bb15d6420451b52cf8c4e2bd2966caf5177a2c1a965c5a90a3d4b2616f92b78f321cba895ce691cce2c1495b912a878f0b941e352c795ae174457852c5a5860be4953d2a715994b0e57485d1159d4b0656985d115d94afe2198ad0a57b3f548b052bb95fe10cc5584e699cd22bd2955c78f1282393c95552b98f1e4ade4a092979c9e4a5a95acad1160e1cfc48d8bc52567324457552b1978a44aa957c78f255b2504954cc5725514aae3158af4a5531cfc58352a78ba22b9a951c5a915cd238e3dd88e2a537194410452978c462bd26adcd5b11a94a562dd8e6aa5272c0c2cf8adca51f076c2fe81bf029127de5b88b450a4e27dc28f44ab9a7e147c2828ac8881b103424184ab07e14a3617a87d8a51704ac2b052898ace477a942c0f9208131fe63f83d49ca7100c72946c380c623dc36152698d1e)) (q (ReplayFast.packedGroup 6 0x4e2e0428a9514ba29d4785837d0756416a9adc2ed26b54e2654a85d115214e1e5a18ed6a70b1d1c48d8bc525620e945508a95151e367c54852bf95fa2abc7c292bf08c14dbe9b78ad0a70728ac7c58a46a44f489c5285381973e258273dca9114f60e8473d537f8cc24df6583873f123a2f4c9bdcb0915a22bac76b8ac0a6f32afc55b8ceb15454dde7bb8a04a6eb2a7c52b8b01161646145444811959616a455b40698ebe01a210dc81104354dce1d08a86a3ef47dc39f537185b6293a9b7cd45146d3c7e0478f1f13054db62818dfb85da37ea993d32714e94dae063804280d31d8c03453698b522ba29b3ca97165a2a029b1d3430dd62a1c7848a9ca6872a647848a829ab7005c4f580a90032356a6edca9d1bb629ba2c7c17b01210aee54082f9150d01a615d82a300d24b9a231c4dd1cc901a603486a908de11ec35086610b1e163429a80f308c64d8432784e3067e0ce43828043061a3c822c7c0690d5211bc23d86a10cc24b849a1852f0b1e2c1c9b186e9267a36e29b2c21f04120a5418c53638cbe4d8c4d980cd066a4aca9b1d36125674cf495953438cc214d48ef80fb01e6118c9b0864f067e283c09993430b214d8669c898280d31984034535f8bd24b82231c463160d0aee3b182baa6bb0eac53a4fe19fc20d5a9adc3b1166939b695c8318967339b459c5359960e1cfc48d9357978a4d565688aeb269a324215dc75f05754d4e1d88a78a55b4ab43c5535184920cfa121c5e70bd215744ef8a070486261a15dc2bb255f1984957534f87622a129a5cbc5268f4d343c752af8b924d349575315960e39a439f891d1246246c62b8c6717922f148a5878f15ea2ef4311802b051a2c244e88a9b15a22bf4575903b1c823e82959d2b3255d4b6e55083b1151548ce0b089b324660572964cd1915094ace54283b11535118e39f891b178a2cc45428463153511e61d28a96857719849a382bb08f21a4c3fccb070e82246c5e28b3115360e949598e7a88f34d1c210842300e601d425884b525fe11e2384ce9f153511e67cd85910cc24b9c35287090a5a0c641148203003a05f404c847926291c269868097259211e69a692da857719843cc934b08f611e43498b0725ce1c242c987f90a5e16dc39f82bb123a307c99c92d1874a2a82384cb070f3201a48ef873f0e12399426e92d08e134c3404c80970e124b4639782cd25a24d361d28a9a80d301a4584534b85463e6c21086a500e601d425884b50b22283c19f864f04924b229a3c2a325c23e6c210842300e612d497f8591141e156c29693470ace4b9c9a4c34f06294d1e9708f9b08421a9403984b50b22283c2b08651067d4d1610b8a72a1a32a8454583a121a14ca69948b06a68702647324069960e39e4560806915d50a8e3b382a2a63b45dc98e855ca6831a5c34e8420a56b4ad42ac5329a2c6294a98fc5d115d54c762f38a0685471d8c1514e6f8a5239ba6f6cd2f15210e660428dec85470e642c682a2a5af2a8c55d8d8115854ad60e985e7011a006c164865ea3972b1c2818ad68b8f069c2e3433386320c4c1a080fe85470ccc1cc875f05461a7e20a8631096a1a7a6facb07122337d496b8c31158e4a0456b469f8b8e4b9c0d3c1a703520c62199c2a307324ad429485b9263a1a7c1df852f0c62198497385b7062e163c18c83310666033414a82092396244298ec399256a0a8c31886610d2e0efc2978b0725ce472e2dc8593073e397418c836523954ba6548810d144d4ad61518631073212d433088db1cde3b6c23792b4a5af2a3c96f8e08a56b15641cf92b4a56f2a3c8ff8a60a52f0d0418b42a38ec60a8a906c5d11b8543465508a8b16062c3c8688a58991730c454b4bc38ab211ec25a84270a521562151c3990b1a0a8a160c2c924190a8e1cc92970b7214a416082a30d3a1a7e97383bf072f1e6c63c42a385820a8c1cc84b522624a5c29485b9084200841cb83c3077e1e6c04c87550e0a0cc432f86a2872f1a4428d83c3077e073c99442c185460e6425a9131252e14a42ac852f073e1984160840f072e4b5c1e183bf0132073c0e587051a7203344c14397a52e0b0423c83990cc216e42db852f073e1e6415d42c187324a5c2dc82a30b6e14bc16092e9256d0b061cf86610f321aa415dd2db0e5e0a5c14c931e85470e6425a9131252e16ec29485590b7214bc04d809705920b1415d92b70546007c010840f0cbe1a7c1df81eb0d461cbc028874b263a2f0a151c399252e026c95b84b5226214a42ac85b70b72164c1f986610842322c34e8695077e39a415d82c1073e1e6c63c92b1072e4be44a082a315f6393c105862699171984645533d95d617445684c8b85760b1416487990e5e4cf4645533fa6061dbc99b893310c2393c3118a9715022bdc6db8a4e921f006c00c890ea67b197c7344c8ba67a322c99bd303266d472e39f891d183e1dcc57891cb14794cf657c8b0f163a2c2a94bc75f07e60e6425a84270b26198499e869d0d2a4a5a99ec593161219845838741123a4cee60f93399cf21dca94bcb09260639a43b7929712654cde60f876f16110e663b18398a66b3adc18c53338fa21adc67a43998ece0e6211fc38d047d4cc67358565018e1572997cafd0dd62c1251dcaaf14a62bf45688a3b146d4cb63c7893f183e2bac5848773265716a456053238e0a023a990c4ad07da) (ReplayFast.packedGroup 6 0x1d7c3fc86a9081e4b849be46a98d520fb43af87630ece164400f83eb07e618c420a937f0ac20b849d647f9a4ee4abc15183ed00421d8c3b38591003e0fac33087f9275e0b845fc9358a75f05f40388229275b39b497347f987da00843b187670b220fac00f86610c621a2c9738e6d012e0b841268bf9067e1fe2736c9311cd94abe3b38763255d4eae73c8770a75316a45d353a794c2085c52348f999b22a0237ac6f511f242fa9d2c50319d54e8e57e8aaf15a22bac582932f1bc233124c5c98713154e86997878a84df09bc1044dc5955e2c146e28aeaa68b4d1452c539f87562a1a9cec3ab150519363268ac2a4ef1d9c1214a3b942227445578afd131228dc529927714754c8e1d58a84a57f2f14211ccd91509055618c81550625090e3af8242878f2a5c5218a99078e29d2121c0af00d20a8c211824325ea1a547cd842100e612d434893230e9e4afa991c53523be03cc3b1939d255617a42f389870b924c8c1228ef127171d8c9c5539d8ec6477c23d539b85c204ca23dc79b18f24cf49c5424380d2108c05782a308f6090c97a53998ec64b129cbc08525b22a54926ca75249a2a42781c09b1e05090e34e9341096a01cc7cd92ff048614b43a783148487466429a80f3272e4aac2f485e708a21574098834304854e5e3b19199258b4da49aa447b815e11ec351512b8ec62c2458292c522554cfe58492c325824cfc17c8acca67f4b0c2e882f915cd4afe97f879b062a14b43aa447b815e4bec3cd806908f602bc1f9866118f24afc2c993950ec639a499f539596062bec5868a5915164e4e3758d6aa5930be454b52bf80d211ec3cd8c790846477c3b1932f26d237b478585c925c1108e21192f49cbb2504785442380d202bc21186950d3a11ec33083f30f3631e43b18e6916122b0472e933e815f1d7c0574edb95364cbc70089411cdf220c95f40af80d21a3434b8edb015e39bc96492f4a71f1bac32552c98cc21e6c63c8c4b0ec64e4c2c691770ab610a4081932f2592290c54c8a75046e0eac74852c9a65e38044a0884b25913dbe5358a3f1ede296a057d2f51db601a434b8631271e02bc3b193970d361a3429a91df01f64e5495585e90bce38cc228855ca72b1a5c8ef868d2725136e5428afd1ede294a057c0690c621a5c346869b1db602bc3b18e6509b645dc9ca93978a5a1d3c18b5395a3be4e4e9979391a6d237b29c7c343062e14b41cb4edb80d218c476d876325ce1a6c99088db0c624e3a955d2ab0ab54e3e03992ff04ea0c6418980eb01920d0c2c885c927173c2c9b4c98f128d4d965798a51133e29aa9afcd81155d3cce1d08a829cbb2bac2d48b08990311bc55f498390222b5a326cb0d0b522bb2237d369160509d618c8313068e03fa034c75f211601a423782750d1e236c2978e6f0c620a8c2c9866126be16dc2c9866119020c6414c82950b1a156c2ac86510c9a11341659365130604ac0474c819e661cfc48e8c1f16031d8c99c446f84ea164c03486310cc211bc34c88db0a5e397454f8b0115de295c5878c31174e24cc49c884b0f764d6c85d8c80974f2e9c61850d18ec62a6a72ec59326be164c18c83650e8224744938c1f0f761dcc5508af121a239747478a3c9e672a8456b8af10ba23cca237c46f211524466188ba11c0111be13a806908de1a9a2e3caa116064004586446f9cde12d42c9863107e61984237841b1222171c2ac85c9010a2a6454e86eb1b714d7e3a0891d183e4d44979535b846e39ca9a8c77306da339c52e52e386da0df452e529b8246281a13ac75f04e910967ea8e0084eb01a43b184250d1609d4583857f95fa2a6c529935b150909d63b192e70ec62c1c330876300d2109434c868b26be0a8c31882750afe4a2439f8927131f1eec3a3ca9b16122bac85d8a368aff107c3a385e708a24b9c039898f068215fc97f855d025a0cca4c7cfc117951d1e20f807326424b8c2c88a0f0ac20cfc228809b0499109613a876300d2263c94d874708494ab626f84508e8f18c43308b0725ce4a241a7874712362f1478585c9062e14b471c4425884a107c318866125fe4c8458392ad25e60214536938b148648f453a52ad8e82246c5e28f0b0b9239b42c84f67819e0c62212cb070d1e4cbc33084249e432cb4542498f84ea1d8c034935f255a1a9c31882a3131e04b40218f671cca4c8c7908f1f0aae155498692e2931f4d444c7833ea55b198434792e10b924cbc95652bfa57e2baa9c6cbc5270b4d343c65375953a47fc53753618b9216429afc7632535032e0658042a64b021454a52b3a5864d0a13ac06904ea1a2c3b180991cca0b8434c845117f24a6e3309358a29b2a8454a85a9151d34e61d28a98884b2a1439f891b178a2cb454d42e183a2453213cca7f0ba229ea13ac06905461d8c13a841b0d4e0264732841d012e1c14318866105c209e495985e90b222dec0b1817b039201dc04885610ab619442969365010a4d749924279813209e42278651223509e604b8d3926c209e40bd8129084a03328a6c1c90b2109d604c8e650c624534353841f012e01d413a866126b217a42c8817b0392024494d8560a29b4534347935ea6c74d8c3c5535f961219849ba935f2709453604c8e65012e18c4330938d229a02440bd85910bd24d629c6c66108f611bc347938d0bd215629c6d385160d37b67008ded1529)))) (q (q (q (ReplayFast.packedGroup 6 0xf5296ec085152d09fe00b827ea5b3440c7d04895912a13da962c925119e247463381e50f6a180c24f8ff8828b040c0a252b98baa175c58f87c7252316bc1c0877290e308d43798870a4fb12a43115253924e1eec48e8c1f07024a443b95215983e319c35d92151ff147ae01f803d0c9103563b180d4a06f0b54929485b894e1dba352c38524f9035612186a50e162bd452980d526521d7c48d8bc516122bf43c586f3196226244e88a1108aa24744928c5718ce307c46780e515d6390442d8d8f8b5a1aec3b7485b80c61f1c44d8b1f09ee1f4c30040698cc20fcc6c7806885270a4c42d4ed1a4fe40da06acafd04862bd473486a50ebe198439f891d12362f145848a530cc203542e48aeb0ba22b448f589270f76294c33085631da22a147f387670e8d3b4648d8b31124623ac11b86491da20cb28f5c76726992ffe2d991eb0ee503566338ac1233e248c4758d6301ca307c2c0927f01aa2ffa8cfc4050d76188a5ffcc4f183e49fc4c489d114221f1c58f86a98bae2baa06acac11312274450887890c8a03546c884050b621aa20e0c875080d03563a0891b178a248c475891d17a636e43228fc70f1a132c0e080d50fb52306081814884871d8c1218b068aff01d48cf4243848619843b387630e7e4cbc9c6891a84874ae43b387631cda198434c857f118218e436b86e308f6090a460c22504461d9c3b182430b6e11ec29c8077061a1cfc8dc891b141e4dac5e2848d26c24d1a121cbff0ebe1d9c3b1873f15364d3448e89231236249c5e98c1f17922f143dd8ac1268e2bf462786f3048628444e88989161239e4557853d24aa30c493f8e290b520f4c3e988c097ff4b145ff8e00a58b1d9c86852b98ece4bd2954c0f30a714a067058b0515d63e1438952779c02297290dca871f962902895c5b30b6233d208fc11f008518be31786cf20cd44763758a829db7182c322447b81f611ea27cc7b1113613e20dac1bf036a052227cc46508ce127c27c4ed383be2cf2736c62d00d137d63c7878b273e1bac9ce4d2da65e1e32641cba515692f0e7698ce6974b2a8c2d48aa88d3f2ad42198ad68b1b0ef41dd80188afb4cf461f4529974a1e3223dc5b70a71109e2c98c248667005c64142758a6214e407c857c84871e3c627878d0de628444e8898916122abc568927f0866178c88e87d119ea0dfc714892e82e70a741ce40af82e612d413a8069015e1a34348858d226214a42dc91770ece1d8c973879b189611ea057c75f04ea05cc33087630ece090c1f5869f17864d62034c75f00d205cc25a80af084e0ccc3b387630b264cbc99b893f2709109e33083f3015e01a40b98593096a09d421392e10ece1d8c6fa49cf86fa29c2057c75f015d05562e88ab6815f02bc0b984b500d20ccc3b387630b262c2499c932f271a24b2057c75f0ec601a43b380af0c6209d40b9866107e6164c6fa801f07d615644e781551611273e954893282ab164c9a88d5f034e0c640aa80fe8ff32aec2798aa28e4f291c11b8a788e3f339c53646a9960e4a04560406980d205cc2dc8275096a0fcc330871f0d5244c48bb912a8e3f01a40b985b90a5e09d425a8697268244c401091770ec61d9c97389af068e4b12034c1730a5209d425a80690d5244c42ac406982e616e42c983f30cc21aa43b1876700d2103c5838b090e7e247460f876f15ea1aec99e93148d53105493b458d8d1a1a5421343338d2e1a7421342e1902e28f2151ca8d148a2ab49ad8a7684eb16340b9c2a324ee007c01083ed07d61aa43b1875f0e3e16443b3817304ea1c9c170869525c2170c97d933f02fa025c19942e1939e026404b82e10e0a1a8c9738c3324351c9e1f583ed003e0fcc330863108221a349738e6d05c22fe476d427582e60fb40108767003e0fac20a840f04e905f60be92b9126201c412d42758d4609d404c809705c21c1490d8c3325e909d62c892b912624c343a792d882e70fb401087670b22007c1f583f30cc21a5c34e86910e4e273c213809702e60b8403a824d17f208a419f92ff04ea4e5a393c6910d2e0fb4010876707d60fcc33091770e4e025c170824d067e4b149cb87918ae6477a393d30d0ae64e6238fc7670e3e172493b87630d520a8c3938b0915360e9473c932c8e4f1fe404b809b0b920fac01083f3082a103c2f88565012e19843518d2d0492197c77886e90e4e4d343c84d2da6324b9a3fcc5c925ba4c249958333a63a2c24010801f0ff20ccc34a824d1de24be2199c3f316124c0c21392e700e601d4114833306ca34b43b8532b8bce17a400d531d80421a3412687f91de24b9a984c3eb0042007c20a840f26121e6c96e86a324363e4c77f8c3325cd4c262f4856526394b762718704a5b30c5497352d585f22bd2957ca7f0b5229e2737d32b15d534b64998e5126f51fe61f5802124360fcc33093a1128224fc7278c1f16121fe49818e6925b91fe633083f3082239ba393d3031282393c57a8a6d2026294a38fc75f24ee1d8c3b386a90d3a1a5c010801f0e3e109c039807525fe08a413a92e68e3f1aa43b187670e3e15cc2b292c48e3f1aa4151927700420fb43b187670d221a5c2e483f30cc214d406787f9255e31e48ef8ef118661c7c393824d05c2026c98492d1269a34b2957d2d912824d1a3fcce6915ea3c2c4a093691c9e477c96a46a9a4ee0fcc33092af0ec6) (ReplayFast.packedGroup 6 0x3a3c1ea903d0c0647d4700836906d60ab42768b3ca83f2abc4e88a1103eb199c0fa4b558e722d5418a540da82625a44f88a9115424b7c54b85d11aa64d443c58c9112661bcc1d78e5119a21e845a2879d0a894416a09940d220a504aa0dc2e72451235e9f582e711ae506a9f5ca63282229ca899c76327812e965d293eb0cce44caa0ed2b7010a2a849a8837d1266394441f8f19144e420c59c8a1705fd504ea098a8e85630ac45478aa1144e50669a889e3993a3c62158d41905624b444f142b185ce4d444998e51185248a44d08a2913c2199c1588ba6a8372b5c96391ad1479235e9a889330fba140c46b5415a826506c57d84792829506ea09941b15ae4b1c6b28ab4a8370e94a0a510795322c0c5748d39146a441c9945419958e28ac53093510b9e43aaa0bcac726a628ac9468c59217544168828a8b15ae4b1c9b6d36d147944161d28ba71862174449c9105145950063028403280150565d293eb0c0a100c333940106da140c4ba89fd137a07d2a09cac7156e50462e88ba6a81b25a44f8940d1521503e54c8b0325862e9aa06caa1152e29d46a98c50a7e72b1c55b93f31455333e6678a96a81719d452752f1a5e22b0a246c75f0919502609691b8a22344444808718a80f2a5c5348abd15ce28cc1d29056a80b021454c54038aea3e42a00d1350a3d4ffe2818cd4a5eb2a5c521939314e949ce5748acf256241bc1cf92729297252c7e2448d891a4bd29fed37525e64b2417c93f9a3fe29a2215d303161210ac57a53f78dd62c32966c6eb15ed4aa65508ac715e228f45398e6da5a2415a246c48d0f221d8c9fb8b088aff1d8c57a92cd272912369fc80d506864ff4736847b0afe16dc03b912d255214c42b9839b0626088c8dc8043091a4e6a9fec0d527f21e44351856f072d4fee1268ef0a30b29348c28a7ea7f31d8c58487910ec64cbc54d93cb1221301e6038644a7ef136c54d53a3813e46e26e2d3a315a21cd46e2442b85f24dfc558842b15d94fd614b82990631464e6198103232523964728d82a79b005c9e64d1184163442964d2c915391e463b18790a7e71744982523381f20d1c2b99232a6b335ec1964fe99fd2239a459cd05021a4d6445953f1900a1f7a9f7c4031bd5329620183150626033c1058ca4a7db080c02253eba54e2e9a5d2cba5266e2e9a899c36d074a33544ba89fd137a07d455b4cd588663352667ca91151e2a3454a914d27d528ee8998a488f232bf458487910e4602bc06a87490d2e39a434e8ccf0a62164c51d535783ca052a51dca3b26134ce4857d357125928ee8bb8429267224e43dd8747155e3f9c984479195fa2c2433080d50d3a1a5c9f68af51cd24fbc5578a9b131227445088ad115d6174471b90af010a1e4456885d10866294c50889d1131228dc51d91650802236449680e521f2440c6488cf5128233446bb854d10e2042c3e853ef8aca45dc2148a9b010a31e49848aaea7db2bf45848ccf81aa1a5c34e8ac11cd219849e089331c9e35dc66791eb15ea2abc54d8a111cf22bac9a681f49bd701241d88deaa7d717446b253099536294c9eb8a84a3274c248c953e9a6a62a3a50dc5a914354f9e54e8d4114854f9626e8492a7c74f7c54d53e195fe2a1c9ad8a54a7bf2bf4542935b14a54f7657581e5146d2ee614e819b00ed0a9e1e883d3054e06bc5dc527d894a49f226dcb051cf2136a9edc1c5039e057a9ecc76f0ee60db45094e1b95fe2bcc6408e1aa7a74bbc9e98a86a7af4d6c5ab8dbca7ab16a455f528d951e1c9c7958a7883eb18142d487731266393c8cf892d10a639442018b710856147c29386bd0e72141c1ac8357030a07d494653d385da21aa9e8ca0d279f4b644fa53cd8032006c46a421f8a7226bc18b821f0b6d0c8e32483230fb14f2e7378b08a7932bc45458ad7005e28f29dfd3bf15a14f1e54c8a91151a4b7c67553c5983e4f0e58493c19cde4ce29dfcaeb146e2a14017c1e5005d4ef658193a5158d4eee57d8b71158d11ee038847aa63b2ad4641931ca77317f49d853b795ae260c6188a90a76b2b2c56b8f7115214ece0908042a76330c454a50258e7240929d7c5d11bfd4eb67f18b871f82179c2f4808ca73316a46eb431b863616da17ec2fd0c4d1a8617c8aec84871d9c55040d581aa090c3505397961a4004550538d833e068418a5385944e30c451e537f95860be4563537d95a60be456b40b98172038a946ccf50fd24a343cf53618852325a6d2c627179e36929acc85106593dae1768f6aa683140c53c48138036204a415cc6718da20ac435533f85fa009299eca9505ce299a99bcaa50ba22aa2996ca050fb5444e05380a30c05063e0c782aaa15f10cc2c985b704f642bc4a0893f128a33446bb8c1f119e444c2a687730bfa1bcc0d8818ca15f10cc3028e370f161e3c78491f50de64cb43e588ab11921fbc7ec85fd215e07847d0532d98ce307c69090f8a6573c3c52e52d9814e02844fe843308cd43e684692d893ef16cc87c42b1880618142ea85d7163616a421582b10d7a24cc7278e5113ed0ac630284390d4a33d43e886f32656239c49f82b0a657100c6338bd313ed423635e908ca65330c454c531d98622a3206ac0d5211517fe3e985fea63324cc1448ed1875a3b4298ac6f1086e1912984c22b06712c6e35d919f16360dc297cc0e5163600d2970c0a3014a)) (q (ReplayFast.packedGroup 6 0x1aa85bcf77216d3d960148f64806730ec0194e3f9eee38fa0c6cf770319432601e90c89eb3140c7ac5051814a4142190c5e1064141ee21b907aa1df27149964d5b8036356a630c68918c13d2e11b8f4aa17319946b150218b56408233bc6750ced21c63348870943f165450f50af86a64672154c34127590a8615082a89eb712e47ad4b6784922d9a841c5b90a61415e26f92ce929b14bc8d543ed87da2532032c2a100c90f5e05180a507ad402e2e981dd83ba17f2760c3ad0de61e4a04fc75f013d37e66fc8a9c9c972adc5158d1b14f137e61d292f09bef1ccc77984fe9aeb100c5464d4395ea2abc6ba8a5294373b0455b45cf9862173c85d409f813e350c1a1876315360d1c50d409f9a861d8c04f874d1bed027e2468763013e1d442b6898f255137de979809f0ab6040c6fb9083131f34d48ff898f151d37de69a8085229a392c53a4dc59b8a19d43368a549b8b2ac43378a449a871d8c584876315d61d8c54d848d013e1d5c2b68763158216a46a1874694374f7c62c8746931f263c54a8a1b1461263e2d49351131e24e26afc7631b892d566af8b549a3b143c68e4ca78446418a400c5d1194d146e33784db846e37e46c1428381ba394441f8c351cee0c1a0fac3a520ad027e1418aa116062b1c56b8503258e4b447878941109633442a28435086e027c4008a8a813f0a0c5788b0315ae2a849638f0f128233440338103158e140c9688cd5156a136c0fa834302ca30cc5be809f0a35200650e89dd132a0bb46fb44db85062b1c56b850316062bc44ee8995154207d4308858114e60b9c96392d11e1e250449f8c8719a21f7442a85ab00ce182c30690b901762002141cccf26120a0c26d8a8f152a45345488a8d153a174445444db891a42bc141879b220a1d8c26d4283a6121d8c1418a95152217449aa8b8d278d0a0e24681f5261242bc3b1858120160d0c3ab828315d62b4424685030b52497c9aa428395762adc551836d074a17449aa8cd5269624fc39c892d118e2154a0991031fb20a0c877500b8ec6402c57593218b524c846188a7b1266212c9ad8a48a64316a4618892d178a24cc7288ed707e618cc3629354a15f1d8c857500b95762adca0985d10b26402c5ed81630d5e16449908632a81f088c5b253f39522174496f925f1e154c26246940f27e6421c3b185a926114fce9f98575220d4fce55d93f3151d503e0fa8085151e2a548a68a9114ba4d442e8892d235a2f1451381651e1542be8578e6f26a1286e99e836d12fa27145028a1b14cd50365188a2d26ff16a4a0852c3868e25ea959d35315762adc53c8a2b1ee249ce62c8d1aa20f0d1c3ab510586861d4a835ca831b6e294282bc36d05ce48a268dc2ed1a350ac61588abe9ed310a4273847e9c37212c1444a1b874a48a24dfd3531ee11c4654c8abf15d229aca0d8a348d430bb48c4935a84d70bb47b88a2483eb07d413586a1137e333a350c6a127fa0d0c9ca46a1860a4b249fe8343068e5034a0b426b83ea09ac182caf115ce1a84574426b84d607d45818abf15e6320457f86b11c3624cc7288cd1125a2f1449b88cf091a3da45358a9905ce1c441b9883f141a27344c291f51856415c51a80dd207a0c1458f8219042241aa388c985159e4b0c2818a1b0a8a40f43884f6995fe3da43ab8569155a22d645a87351ca93da693992b284d709ac7b45057891a237a7b4c1f525f50ac69bf8abc83eb0ac47b489bf03ea421a4dfcb03190234e49949107183e420c2b683471672415a0fad0171ed20ac4882909f0b524d4449c87bb1266212c0fa855b0206507452e90bb1a3226fa882c343068e4414868940d8b5230c4499893910961eec85d8a2526b62882882d417151d3da6158870b199e3da4578897d138a28145738abb152a2b2c30283a50a064414533933d280f1f74144510586860d1c53f88d714613da68828aa1158e2bec56b92c70c0a140c7878941127e1f747b482ed14e60d0c5455105a20a427c2d48085281944161a18347220a45342d4941685630ac4843522981ba32f665e828891af0bb4435884924850ac6a0a88d705622a645818abf190234e49948a6b05ce48a460f8a35210615b482bcc0115050ac646b9415091a0ac45508ac725a229cc82b88df14790ac646b9415091a427c3ab81f58b524d444998e510ad215b46149407056226a44f48a5d14be0e940fa48d791ae333e640940e91af505446b8aa1158e2bec56b92c714e618142818f0f1ed224fa46bd4150e1612342c08757283e16a46678575280e181446b940da81a2972a0fca8f157a2adca09836d0ba216bc2d68bdb0d7a43baa0ac82904d7123413587570ad21d8c58493c11266394457a8ac118522a6c1b683a5283d2ee607f8315062e4bfc5dc47ab853a01da135c581282a2a844ca89dd143a2b1c57d8ad7258e4b4430285031e1e250449f89451ca233443ee8855119e3d04033854505da0bcc17a8f17020610d421b8a8b18662df43d587a7058a200c3e483c311760da40d6835b04d61f52a0ad4150b52427a877c97113f233d43fe89830ba23c3c49f8855128233441d290ef0aea4fca877c98319064de4219873921de1532a0ac7632611333e66794150e722e92805c5a9255e4d4c1768c5106da402a07fc0c9033203fa3edc3590fba06ec28187da83eb0db40fa542183ca0e9443188cb1282) (ReplayFast.packedGroup 6 0x39fe6bd8f0a931f154c54a442b8b5210ac9c2455394fe4d6c526442b83ca4ee2106caa114b24d6c545409f841a1d7c3b3809f0b923c2c3b193c5127d0836215898f0ebe08343b3809f0bd2179c2e483430ec639fc7348f191796082c99285530eae198434e9347128224fc7278c1f27824eec98e4f198ada0aa273fc3430d2e329c3ab85532371263e3b3809f0b92263c3af92f3010a34d45218a75247a3c2a4c7c767041a1d8c3af92f3131e4f0473f8f191a69263e3b392f3041a01444c7856d27e13c664998e5115822bac78c8a36a7c71ccc39482bd05bd1ede17287b693c716a44f153e1825e281a9d1d3cb0ee51466172837d0756300460f8c6d10d614643b949e393c6339a9b1c5a90e3d48a606e814aa30b0b949145033890e121425885008e274f9c38984f3230a2bc2215c7670856027c2e493631282212c3b193e29bf34f8454e44efa7d22af439384ee8eb72a049ad8a4e8e230d1c46f442b8ece08343af879b085615a463c92f30eb61c4481993fc8eb715a4093834527e2157423a875a88571d7c3b3809f0b9208349f5856d0aa61d8c2158df906864e8a9f5c0510ebe1e6c3b3809f0b92083463c93f10ec637e273fc569024e0d1446f8e7f27e14c969f58b7c9bf34c946fc932f1b8a4e844a18e0b010a4fce546924b14854fc61548127068a46ac08053eb811a30ca6e2cdc515fe29443438aac885710ac57e48c1918215829efcaeb27ba3e1430053ad95d62c145578a37102e294a9d4d28112854e5e6e38df4a6fb023419e536d8086011419e420d8e7a1d9c1064d7d9afa1e3289ad13519dd4c86302866719493206158830515e62bfc5818c810d6234ec64e8370a59b4b346974b438b5217443c78b431a7521a61d58edf19b22c7c95c87c71272078c1c08868a59f2a0457d92a7231a28ca924c3bd025230ca5b6c50316d90476075811d019947be36a8ea2a32701cc03886e4a31b140c2d48d50a2ff01c4112896aa2330d1c832ceb720ca0c5411280f500ed427e33692489edb0ba47b6508b86f23c9a7e8c5d10b52140c67391ad126624b449b8e5119a22f144678b45223241bc66c900b1eee397a76dc37d1f1533c63b28b04986b401458447bf99e230d40838fd0886b10d476d42138f7e33d4025821304cd401634b90f09fa3169c7b64e278d2e389a7e7cd4d14453b0617293df1f9d389e1f990f11611027660f809c821f198c2e886050a06389c21a84371c9e39446688d77256a0d7480285ab20de21c47e387c9163e043c3d341e183c217f2203c6b51e4d01be3758ec10d6a1acc16d86630c0a393c6578d770c4e01bc49493151f8e0f6c203886f10ea1f443cf8063075e0bac1bd91809d8345fc6cd4df185b6294a0cbc6050a06198c7138437119624144a08f831d82065c3e88df119e92f065e088ca9f9f0b941d594069f2b0d1475c4f53a6fa2b3215dc2bb1515357e08981111641333e3b19310841b08348454b8985da3d4a2bfc5a917a6307c5c48ed6841b08343af8cce841b43441068fd11f9e15fc3af809f0c0a17243cd909f23263e548c691050cc21a6c6af518da10e0e9439b873523de265450e89dd151646349cb51ef8c1a182c302873506da16a43b98933126e394466888cf1dae30ec69d93a5223240ac2fd80b323de3db27e7c605013e17247818e7d0afe1d7c84f8f950d2e464c7e78343281a3bc28c9d2cf15ad3f3e3028f950e6e1cd48c98a7f1f9e29328c9c3a50d2e4c844ca8a1d13ba2a2c787918da0f646344a04f9595f64ea4573457f94c21d7c9f5420d9fa2083455f8ae91532027c2e48acf1f2a4eb2106c09f1fa2083452e857f06862a445478a9525be1d7c550914d1e0639f4619810320de2d54455457f95222a3c54a89f112d24b7c04f85c914ea15fc54e86eb07561e4c4a08cd11aee41bc2a28437086a2d6c521866f0c8d15fe5488a8f152a27c44b4809f0b921c2c3af8aa1229a3c2c6a98a970d2e4fca106cfd1213e15fc04f8f031cfa08340428ef11866093400e8ca91dfe053c63c875f0f353d560818bc1128115fe7e8909f0ebe083404f85c90f364fac9b68f55068e15d43ad869b0afd42d65198dfb15012d565e98c1f16aa21aa7cac5a90a0630c449989371ca233443ee88cf18763b5c69d9119186e0bd41798f170bfa1e7c0f287e101c12e960f290b4841b027c3af8f031cfa17249f593f11866040c5d28ad715e24b441068066974b30cc0818ef106864b3c2818f950a9222ac60f931d0866464c3308667174a5036653824c9f2b1a743ab85751f2a4ffe101824ca7e317249b68f55068e3ae634e8eb89eab0e947aa8ad715e24ffc55a4f55a59e3d541769412a6db4fc456b936d15154fc6a0692cf0a064fc4a09d2af174d4fc617693f11a894fae5338a730b524faaa08c22b1de1239633188e51d4150265c693a4a7bf43248ed53ad8ebe2c0a9a5c66d19893d56281886b1ea933966728a329fa347fc8684e758e6a3f445864ba595f64a8c5d28ae68e631cc473a872a8a331464180532d802e006c00c8908a61315e43aa52f186ce0b9c672899f144112ce2598500a59f1dac4c18ba68b57037c2d58520a00b3d0495a87c7200a037c29052b58d6a08645b74f658a0a3d9271fc0291c7d48a61be9228a2d70dd48b551ab803a50228cec44b256945c6282917085430194150406b8cd2))) (q (q (ReplayFast.packedGroup 6 0x52daa60d4b91c6552fe700935d0f1952f62c9912ca9771d841e151558aca45545b554b981320744660ccc122ed52de71981310a6a007c2de842081fb14dc07e80c7003e4ab65b592ad0ab951562b99454a53f1acc94f54b5852e0b7aa59c0212963080c7e14b3b842e19ec35891728b371ecc16a80d90f8d10c62168431164107862cd81e08ba7174c08887a70faa0e9c11982cf167647c43e4425396de1c540f9828504a6086aa57caed1bb22ba2a55c9fb15ca2bc42ca8ac688eb11d4028536d98da21ac18f830705d61e7c1bd8cf4a05746fc35f4cbd86fa32f20dbcfbb0c2206dc815879b1f2540ae010801d161a16641a285cb158640ac0678315062e0d949f690cd067224b41cf8c3ea05734ec5a1889d073e221ca5741b78c2252ac7dd8b0d0b320d1418e813b0a16172c4c689d5135e033c07c80eb15864db469d83d9113a20c42c285871a76228c5a9889d110e2db48159091098a06dc08a87eb10da41c48cf848aa333033c4d74785a33203e43c28011082e14eaa57c34518663bc4081906f158603e4a57414f829e3bc4a57cca9135d52b62c085750ae62ac456184030b2a12aaa55c66108e215d466154a99a82091649d8e00811f16445bd8177011e0914a124ed387de124e26c84929cbf0f441e982cf1da521f63d8887d0a0640ac2a28e5f001a10ea241c4410822120a751c0770dba3a8a5c5cac715ae2b942ca8b8aa94b529ca528520a94f14142818ac8a94b27ec2ca8ae4881b110420643a3859e0e8c8404fbd8d1e18ca779c05108ef03ec1a385731f7a058215ec7330c66026c15e84770e511cce3198ef30e6611de23b8fdaa94716546a84fe19fc23c3a5d0cf0b17424d4291fc37d05b648fc1e8523b86fa0eac6738289247624e2a50c2f726a1518e1d58e1b248548be285922e81ab0354a31912d013d06ce2f38551283906c60d981b106510dbe1128634835f06bc0c1836ea4031adc9004b9397260c9aa4fc01b289d52763458654a937263c574516b953a2a5c550914d1bad23ce00b88f2a2570dd4895916aa933081c1255497846e0992a4ad303162236fa8b4c7c919ea1e9ca4a811122d120d68f68c1f17a6140c7a0919b07fa1ebc3e487e7106a0ca45a8811101c131fe8f88c7e9183048c4604897807e00ec44b89bca92b1f443cf811120fd465601f803b232a26f2a49c6830d0a2912a3bc1e51451451e2018024805f00bc5154efd94ae2c2ca3b8af694af3bf48a38a56964b2aec5928ae6a3f7199457a45d38ba647eaa48d2e105a61f1c1b483d0a91f0da43e3548d8d1a1372801c36d2005522e01d8e5ea3431d248d0548995164abc61854878cfa2bcaa42ca8f29074acc5635481944237ec5204d6785da359a4a8c84b19a20c9c4a890fca8c3518454a547f8ff22b0a9d2cae915762aa49d28acaa8fb2aec69d8acaa8f743cc3a0547993d2447c4f254778cfe2952a3acaf715ce28cc9b88d0aa8e72a546858a26a8e32bec3078a589f0301947c04c9995f632645814f278d1e4eea0edc1db1e4d1296252849f0bf551be22083f0a6af29fc9ab8a24a8db3f6c39646718ce219cc52248c186820cea22dc42908b62302a35c05102ad51a61108634a8cf19943388aaaa1d32bc455090e914e5399626c8e650c66464c2575465961a350452c54638c5a02baa30ce7314fd517e33e867f14895176057875f0dc1516e1f78654a5034a0449a5273a4e62c32170c2e115f5376e6c08a5e93df296457d8aa113de29ca0d1c37d1bb5067e0f5819f034614d27f4c60505ca36f410b8fe8a8b31814a2954578cf62c72a2ac0ed0a6d0c6e2b991df01f20d1c18d8573068e2c540578756a4e728e45438aed15a62a749398a0aa22310cc2799110a8a7391439c9190a8a34d9454c4b8f8d362e3a722c433046e04347228dbca89f113c26e544d96ca3f7c1138075083d512e56b8d1b147951265468a9d0d0e290aa23c4d907de13728fcd1f9135d5116357863326050b8652c8ab505c22bc2a21ca4715462af440b8a2aa8830d1c4d1543fa71a07aaa1ed37107a14e0e55d9383158550ee2248654a873092432c5437909633faa1acbbf0031371e6e3878a975b2eb46c0543387562a2aa18ca7b26821512a17c4df09c61952a16c7730d624bb215cc2bd0572195a161c2bf0586195a77ac0731de950ae91e878c96c713740468b630cad50a61648704a84f2adc55d8c5114f1509602280470cb548369818aeb15a22c249e5920c91e7006c00c88f2a59f2af49678ae6a84729a41728a80a83f1cd458e541d8cb6195416387049e3f483c78f541b875635f29d7c5d119a64eba26ec65b12a6195226cc4dd09b21952270c65709c2196a9f5d3eb1479505e3378d40a82b2c0c5458a7314b24fdc1729413846e35f2a06c66f0f853d461728f50a81708dca03c6eb1af9046608c8aab28162bca75ecebd0f1d4ff60108fdea7e32a5c54c8a9d05f22a82257d3bb0c6612bc03b5341a68229ea7a9cf53159d4fae51a8a3905f228ca9e2c7d307a54eee31b829f0c650aee15d8a829bb70b9491049d393a6376a905c08b241537ae2018a9b1bd6294a659ca6b14e632cc53453b9955e100c5604913931227445088b3c921326044e48a09167923ee25c86e491e7011c02185608f6f2464468890911aa245c48988f30f6e23ea9bec127068a4df47e04f19841a) (ReplayFast.packedGroup 6 0x28b4248c5cf152111b60f6846d0852401c54285d119222504668936e88db52140f684638ba232445c690fc8827176487e4309a3a22a2a103cb7b294e2ada0f7c8550e1107a60f481ed874a4d720f4ca85026e212c4a094be826f3cac974832c81eb1974291808f956a100c57d402f875629f2001c08f293a1a440018ca70686008411190190e3a03d43a886d30d8a1ba436a849312d61abc1a381a70c6e535c017852d266a03fe9b494be805f04dc06780ff035600bc2e485911e5900be3c58941127e1fd460f837114f200bc55b41ab95160eac9638cbf279104de18c933506ca5214a5f893f128e307c3dd837102f503d66098c5d16c9023e214808f0d22000c1118637177e00843a8846d16ca304c8d2844f0df20a6a047c0030446406436a86d30d5e1a446538347068625ac0d38bbf00421d3438e8da30456081c04784c101f639aa047c1a7011e03ec29a408f8c6e0fcc5b28391011e293453f94d315e1023e0478767266a05c4a558f2f019e22141cf878f1282251472887f519a2233c2939431005e1ee2001c6910006007c45980f519860d0c09b8fb71b4640c422583eb089209242bc80510c66527c0f486e2826f118c001871d082503d600181370896000c09b83eb08c61a44319871d1b46092c04b822b0dc61abc31b8797085222cc07a910f068e0c2418681ed03561d9c248808f811e07ba248c4630d22000c09b83eb0c661c746d18e9714fd07be545849115ad023ea4285a906e237940478932835717040d581630aa22b5c5658a7b253a2b2209bc69103dd03d623186910006254c4598579003e18cc371871d01ea368c1258097027204da5bdd4a71d59254e22081ee9167118c001869122fe10fc20a80770c66326c07d874d0aab14e4032831488c7000c34891050ea6302c41e81ef08520fac22084490c6e18cc18686e30aaa14e423d8fdb0b26118c14d86e91e5e1e2c4a0894519a2233c3dc85450a9a142c4ed47b9945a3534565455580061a4488281ef08821d4441e8c0b0af115462a88a7d157228bca5383ab116515462ec850b0a8a22ac66888591282161c66c8a790b3e2a2a248ca3d158e4b4428188b2811f212c6688e73144e2a4496f8d0480071a440478003220a1d440f785510ade11b47d984908aa34694227846304961382248c691284a000c88281ef08521d4c3a88c0b011e45fc2bc91ef00ee03bc236844508e618dc31983090d5e118c00b829b02de1ba42a88103039e070c75d81ab0b2637946f689411096346408e8a9488c70ae43dc41efa38652720bdca3d1d1e2a8209bc347288250fca35411d95222a3c22f8aa080071e5c0478691284a45fc0018099012e04dc039816f0aa2047408181cf03a204a412586570cb61ba437b871d27ca113c1398ca1110a52143b494cf16f6164c6f28ded1282212c6688d1920de2a4209bc003012e02643cb808f0d2250948bf86e300ee18cc20c84ad089e401c32d824b249205ec3b44003811e1a44a12917f025604dc00186e300ee18cc20c93131d0a066e04d82de826f195c27086fb002d04aea4e86f92919000e348942501de01cc3cb808f0ca6000c1a18347049604dc04d82c3019a05d40bb84911fe21da2001c65301de01cc3cb869122fe303c18a8eb703363934066812b2586000c09b82c522d904ae2279057013613642c882df0ed21b14742408f8d2250945ce81ef0256137400b8b6312a6111c15c82c328da1abc36986e30d8a1b5407784930e62023c3a68555062a066c066408f8d2203bc223895316ce08ac3888463020602ac2ab88850ed24a5404785931bca0eac1968849109e212c60f8c5f10c64b848e38a95151e0dc455051c7a38e277455a8a3d15e22acca1051c786da1dd2870d4bf1282212c6ac4de594fe2a2c51285cf14e922161c5836288c703342ad81770bdd04ae3488b9d22fe025c09582df08c615448678fdb240d07be34894250cae196c37486fb240a04ac5be85510dc618cc0f783f3110915460b791c683df1a443198447173a1c448bf8fdb27c61e5c0f790e1221d07be09585650e9a154420f807303de07540bc8bb8910b04ac388839f077e0f040e587610ece0334a55888515762bc456c850524be1e32442c0cf0f1a25044a28e51119e149c55c8a2b03ca3132231c12b0ca6092ca6c928a88271bdc348863308c61bec37c917f07d61044209801b0cb6014403b824b19860d0c9c694d51bca221409794d983a630caa6ac12329a9535ea67949c83d3048c0f494d581ea055a6f2cde5082215e20bdc12902f630cc066930101de12d403b4e9784562b2c18e869100420fac2208633149a092c36986e30daa0a9457883ab1d2e0cb4a30810d223228c274bc3ab03022aa45658a05138a25f4424884b17a6218c4a0903719b2313c74b8f2f163e11ec3e38abb0a0649eaa68c75719860d1ca6854d394622b2c08683ab140a27144be8abb1a0e218c4998941206e33646278e971e5e1d9c54a93b106da16c472f54d1a99e29fc5188acb021a0eac32b822b065a212c4a0899919b1533e37b8aeaa1c340645ce8223061a509487084dd002e111c37d82b928d9438609590e10ab5533632b872d0572092aa65d3f70f1550de66c83ab286e2502a64ca7f0b9a29f2a63c78f0eca4c8aa62c5cd1b01530e42f8bc510c6212c7858ff5244552de2ae855903a2)) (q (ReplayFast.packedGroup 6 0x15bc0f7859902c6130ca128f2f177e1d9c3b1916f25fe0e6c1049067053208ac74286550dd207a20f7ca7f14622b2c843810d15b2275c89f8e8682c71a4401091c508920fbc2c9813f05721d3418b80110ae6159406781ab06ca15bc2cc84c30b923cbc2c887630ece058c97f906709fe533437485d11bda29ec0f7893e898715942b9873d037e1d9c9c5430ba6d21e3a0dfc02f037d0ae609f856f00061a443a9830b09860ae44af86d980420fac8e242b9857201d49fa8df68987348c09f42b9a7c612c46fb82b905bd004600186911a2640b43cb856f09860e4c185877f00224f8c258853889871e5c3c386db12de1b6407d853904b6008421041bf9cc62b245178a4b13b6012461f81e51d6104fe09f817b0ebe1d740df445b9106406a0dfcac10b2a2b7a09fcf4d02f502ce059817b205a15a400187610ebe1a44388853d037e29345188abb15ce2b644108b250a0a0124340883511462f24575813f08c906fe0df8a25145628cc5178a292532141426141bf83ca06ec0df8a78837707b40dd89c112f229f456d8a011526292c55382ed28421a042018e511096220c28f8f2b045e484480d90690466429a0ddc50503ca17342fe88cb118e39445e2851f253223e42018a7682f71a440598711037605eca5589bf29561a44388845b145e17345d38a270eca28da22dc6910e2252ac00185cf08b629d43b28a8488b707946a3845b037f06fc55c445b8756079451d929919b2313c3c689c112f22b6c5008a4b08b6180c46488d3183e1eec3b7919b07aa1aec156886888b717245008979138207942738d89154e0124340840309da116c49b886723364ae416783d488b7317c5c8845b08c928ee4a0893f128a251c7288c1f119e1eec614927f0ede17f4301911307aa128c67485cd0baa175c67a89c1254a292a4dfca3d15162b940f281bf8b9a37a494c417b83761a4400180b30e221d9c0bd8763037e24cc4a09385267228744ca89dd15162a8466c85c928422c9c98e41bf9612212c72881ed10ae06fc9e08a9712d229d44d889f11486289c11781e5125a24e45e287bb1dbe313c84083d3206e0b3c1c0886920c214247a041bf909614f40f6836d186237942e78c6b125a0bb468c89a113c22f144298ba7037e313c7ab48579456173c547417b8d221d9c0f681bb01661c448a6817b1096220c4df885710c20db460f8763274526fe348800301661c4451e8a5915162b1c57d8f2b04562de4641808f00921a0423288a18852401c584417b83da218c4a0885715162b1c51e8a59074627744ca8a1d02f63b7c1b48c4f2195215e2d489bf145506ee348800301661c4429e870b12fa27145028a4d146229fc55d8af1075622842c08767152a0bb41b689530b6228ec42b886312820d6481b8f0b189e06ec72f4a3b94fe2a541768a3115ce28144e2884b11065184908822b04662de45548b2500921a04232846923fa12fc597495394fe0bb44088ba7122224cc267884b24223b8487748a194fe0eac5788003157652ac56c8505102224cc4968e51178a1e343749075106b2aec592851e9023055c9d841af974e2a540abc76515d502ce00180b30ece3cbc3b094ab035e055c5658a3114fe2aeca208cd9164a355c4a04157835e02cc3b380030ec252ac1038f2f02ae2b3455b8a2d14f6510466c8aa5098722844a04157800602cc3b38f2f0ec206bc40889ad12ca27b453c8a811516289453e944102ae29dc6488d2f08063d6415a83af09863b5c3e88e51217e24cc01a4811a956000c10382f718a20eac4a0893f128e394442587bb02ae26844f08959145628cc51e8d3f106a14820abc945119e25046688e512956000c1038691068e510402885490a8a17f4081842903ae401c0ab80cf15be03d456041af81661d9c00187612956081c79781af08db07942fe88c7178a11b4248ccd914f511b60f2813b0bfa231c5e288c9183e232c72892cf1aa226b44b289ed14f22a2c5d18f4123363b4464841af81661d9c1038f2f159629fc56c83ab1a8a33444a08e608167000c34881af01665104236875f1e5e12444088acb12a329fc6fd8a949023124479781ed102222ce5488a8f14ea528c54948119e5e20446fd870914f1204653d82ed19b22b444a086f710962e4a384c1e51bf629f485785951bd1124679781ed144a289c5188a2b145a0bb4628894112a21bdc51b446d800606bc0599441290a12442368a27145a4dfc51e44918d22000c0d780b32882293453f8af115d61bdca69446d83da11b42e88c91128224fc6688c1f264e3514a44446d95ae204424841af83da28ec10392df0ebe472c15381af0276520c2d485ce854f2b2c2818aba835f472c103858125be4d0439c81af156e509c55e836d0a1e17444a0893f128e2f6c5d38fe1109621543dd86bd0b5e08bc1538358835f472c96f87390a0614242d489fd137a4edc4888ba7126617542eb884b022d02ce001869108da04ec1a38d130b8207b438489c5140a29345548a7f15e22aec5738b25152a0db417680b310ae218c4a0835706b20f4c6f68c4f055e06ba059ca7f152a0bb450289c512fa39444258cd10fba148ca30822f1a3248d430380b304661e9c08987d48e1307b42e88c91128224fc6688c1f0a8a10a480393c28b832b5c5668811156e2a9472993b688db1a442bc902d29a211b456b88110aa3) (ReplayFast.packedGroup 6 0x23c0f285fd1196231c7288bc50a3e3c3c28281ef9542053e3b38ae4827f000c68980c50d220a4c09f9441029e2b1c0478d3f113a221c45090fc829f000c149910f018a04fca2081ef027614f431e8209126624b449b8e5119a22f14467903d1a5e32449bb82b5073e0a64a13814f18650a66844853d21fa3b5c44b8e71075621f2104c69100060a4c062813f2882082499c900708522e9c14c44538aee22aa14cc53d152e2a3454792df169508263488293018a1dcc1b28315019e1d945608d3b16da22742148bc51b2507be29e897d138a28145738abb054e2c945d38d3f152a22747288767178a20c45d1893315b21e3c2c2876f23361274768413f8006344c0628691052604fc0f781af00060a4c68980c5027e14f4104934108da2892104c69100060a4c68980c5027e07bc10485fd03ca28ac14c83ef848e0f6e4e583388533031c4d78c33019e0e7c5a14209818a000c14988c7178a232460f877319220d941cf83131de230cc10180c683df28f45788a8b158e07942fe88cb1ca2334469d90fd019e10a418b83151a6e26aa09fc53d063a4b3c09f81ef147904fe14c831d041204fc68a8c511ca228ac49f8ed70a06185c5aa42998a7a28c41538ebf19b1087e2e78767152103fe10f8a3c81cf321466c40c5a21e1594689829301fe3cbc073873d0d220bdc0018293221e344c2cb89a70aca03fc0628f2f07b62b3452490a1154a1ee402481e50d020a621edc73d0d220bdc0018293221e344c2cb89a70aca03fc0628f2f07b617f40f28a3d145e142c1f789331282113e3b983c90f1d0fbe2fe8cd10a8a10a480393dc87b7232c46387f519a22f143c7839f1de230cc1238103135e275c06787868617079402485fd0533232c3fa8c8f030734440a540c59e5e0314073c1af15e103167978515037e031453d87b9190a4a62062cf2f0a16039c1048cd10a8a10a46c9893f128a216446785850b0e17f42fd8499030607940628a248413232c4a085fd18a2079451241e99e5e3c2c4a089451096334446787b902fa06fc28585450852401c0f68f2f061505f653f8a311a362a5207fd10f0b2e1a446898293000607a40be86e90df21bec37b8209004203fc00d421f83de2a2a07fc9b30aca26bc29587670d9203fa104c9a70aca26cca128fc3048e52cc3b38209062607b4229417d936615944d3817d0cae19549f69057089e0c4c04c83170ece24c4295859082fb159401086550cae0fac22482990be226cc10f852b0ece05f42c842999366159404b824b0d9214ac10f41e9a21e15944d3869103d2516c26c8e1883d3443c2cb8d130dee1ba40f4429380061a442c9801119860d0c68982990b2e15944d983db05261d9c3b186c9008a1ba42b29390808b195c32a824707de0112364d39b260230ca149c0110686000c14c89b307b61a446618565134e165c6898f2f0e5a25bc4e583bd048e01144d780fb0ed2401c37b86c907de1ab414980b1052a0c4a4b7c3431de230cc1238103135e033c4b787f1178a221c764878a92df1e1c4af85991d0e28f24afce8714611e1e7438a2e8e5b2b2c56b859915910f6e008834300060a644d98691198615942cb8133264a0cf437c82472876011214cc0110686344c14c40c7935e031c8fc4299a9561d8c9e54259a55e2a2a0f7d2c7053233620b1c5d1027f0a6462840e7947a29645788a8b15ca2ad456b81e5245e012408691408023164c09f801100061a44073910f068e058c1ed8a3d14b22a2c0f28259107a39ac89680cf01e603ec4c3906d177e2ad47cd8b9d13d601240f7814b15ca1fc436dcbc5253109660f283ab258e2b5c61f810d1922217c3f8894107aa0524425825906590f6e2c9813f01ce058c88783470b320f6c36d8f2f14fa2b24517802f0f1e0a664a0884b19a20a6236dc593027e039c0b183db221e0d1c00887630ece07b456885d1061517ce32a8721090d130e98d898b01221d9c98643db8b2604fc073910f068e1a44001883d1cd644b407980fb130e41b45df895f1f3610845ce8075096250d416f872d0dee3c4c0f7c7670bd24aaa0d5c76715bd058e88783470d22000ca68883d1cd644b4079898720da2efc4af842100ea12c416f94cf0e59039e2c9813f0022000c2b985650ade058c0d5820901ce15bc2b285730632033c0f740e78b3215942b9863d01ce29ec5128a7d0ba24c143b38a7481cf16b42d7856f0aca15cc28a82f70756031456689fd137a25d452490a1154a1a0402480e70be6175415c8863126640dc84082cf25710ae602481e50fea212c4418149045e119c80d843d020a0f6c7a340e783ca1e3c4a087f51ece052a062c3ab18a217444a08945128e1fd44258cd1119e1eec5598f77053228844d08a29045e40dc3d287c919ea1f943d38d1d01ce0bc4088909101890a667669242841328f452c8af115164b1c56b8ab507560794024810d187e3ac20d5c13f0aca15bc2b986910b26004400181ab00424714114842907d6112403a829f0a7213fc06794cd0dd21bdc0f78209147a2a2c56b93af07561ce46b442098ae615942b781ef0e7a16641048f2f037d08262b981e98aca1d9c9c841ab9f864a841018297053e3a148e24163827e15bc2b280030d220ae43a68163061e0a744d792a100423f0a0b1c6910b2604fc00885730aca0ae43a6800313660c5c06781ab01f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45846099035172a218c3308ab505c213cc2ea82b8974b1a5c8028de722a92e4e3b28b08907b2c0c5848af10eca3c643b183ee8e6314dc25a8e6a81cf2bc407f85650eae28f42c98a8b03de351c1a4883d0a6e000c25a84211c8636242e484e701ce3c520f7c1ef01e60d220f7ca8b14b228f40678a1d13ba26541a4801115e203fc0f2906d156a01240a587f10fea2f14a10929903dd03fe07f8ad6843f1cc410f829a96f70494090943500852d2e64e8ce69687155c0e884dc965f17344f949db9eca1e2a4d5c04505260d0c059498b8eca2a4a0b0c565068e11dc07c815d238205820e2c3471b4e3f040e2943e92df13cc33d88172036222444187bb120a45843c4924a92a72ae456c8ae5295622d2498d41f1ca922863b28ade90af111c6c48faf09ae5072408cfb70fb738c432d47d79a8e12223c3cbab20ea04949044137952204dc425894119211cb667a9179074e0b94177832d0466086a17dcc1f17a61414866876f0a3e0a3c0c884a719ea1ebc03187e710ea23dc396878701c20bec815886a8f0f003405b91d48e5b2f4c282851f094e100c35f44c7801a02d48b89149098e122a364ce6b0a6e10742e2466d9e2225122f9c2db0cda13cc02481e50c06232c4668caf1106382c6aa84670c86427a2f8c6eb0cda12642e887351bf915462ec850b1bf9126667d8cc484d715cc23b831b250a477c25a85c484b745cc72d421f89fe01d416f40c58ed601141a1829302f60314135825b068e17242e685d11c862b2410f8a2c84b709ac0228343068e0a4c12d8a2503ca17f44638bc509f5096e0228343093209ac3b5817b018a0d1c149869119ba1dcc1b284fb128225143fa884b119e055437b86570456096c0f6813684b715bc63d8045212a0d1c1a180030d22154400e80f30ece14dc29a825b096a170603885c48aa3195c2f9844127da0c640678765277d13eea638f0a893301141a1876b02f6031484a83471b12390c2238b8120da13ec0e88db3266109ae02283430ed605ec062856f05261a4453f94d11022390c49685c9178a3362062c04506861dac0bd83470526000c062876704d625f44e28a0515ce29fc5268a3115522b641d5881100921a04499892d1272307c7278caf10962f143dd90ff19b2313c2e48f2f0bbe2dac2b2810318020cb439b82331a422c7c72f83810f8d09ae1498045068603143b383470eca2b7c2e68423128a233c0aad3dd0bf904fe9178a32818b01141a1876b02f60d1c14981ed018a160409f826b125a24dc49c8155178a233c3dd8a27151a27c44d8896914ea290c0f29081206e180c854878d055a13b4434426b85262c020aac1ed125a24e460f8bc50f7632441358155145a42846008a2482ab07b47b8413fa7622a54518893312a6212c0be40c5808a0d0c34881ed0ed60d1c14980c5027e05549d88a9514fe11b660f8f3082ab05545179047144d05560aa85cd0b9e2a4a0f4c92d035f2f1478541558a663c2a09fc1ed0ed63cbc7858941127e251c60f87bb0ee64ce49c293b506121bdc0868d06818b01141a1817b068e0a4c348873d0aca07a2022c29300061a448878d13018a04fc0d7804502aa3cbc1f787110b9a28bc24c8a9282ab1d8c689815516110dae1b5948e82ab000c68980c50d220a4c0d781550ec64ce44968bc512663944887813f008a1c442b4846d0aa2289c5468a9703ca38d406785c1297e1e341cf8c331de232a406345c18f1236542bbc7d70ee5154668981af0d22000c149910f018a04fc02285d50bae0554388856908da160461883a506da24cc49689371ca22f1442988cf222612644d08a331452100c28f85271c021ce42848359201e0d5a24cc0031a2603143488293186224e43dd81af221e04fc85d804488db215c563442b8b9e28aa0aac69100060a4c8878d13018a04fc0d7804502aa06bc689813f258e1a440018293221e031402282f7085604eca2092a70bae17542e8933713fa26f49db8a910b82100c499892d074a0db439c85091ca22f144298e0106b20d5c2938185055e3cea215cd13027e1a440018293221e03140d780450ba2443c0628d13027e4b1c3488003052606bc2a880458b922bc455d93b1152a24cc496836d1ca2212c5e28853085616042368acb28fa34fc0678e01164a1ba4a20817d062e2ee418a829d1c9a16444d7801d008911b672883a5157628144e28569106a1cd439c8e01189e0d5c15787da88572aec7978ad90ad2141441a41af827e1d9c3b281af02ad0fbe2e68ae4835f173456f413f9a2603143488293027e06bc55d8ac7156e1c4451581e50bfa232460f8c3104132b043b28a8e835f04fc0018d130d22443c1498209035e1a440018293221e344c062813f04120fbc5e98e51119224cc2fe846d276e1c44215446d8d2204fc23687110eca4f72236c76515a10fbe34880030526443c68980c5027e08241f78acd08da1d9c25594a50806033c552831528820d946d587b888db2e9c54843ef8d22000c149910f1a26031409f82090e2215a4236852707de033c8d4893e88db11b43b38577080628cc24c8ada8aef28a4553849983ca19742fe80cf23522322236c46d080628a45d2931c88db28cc5d28c8a87df1c4428f85270a0a033c3c7839f07de3c2c6198ef113be32a48fc43ef8ece0c5418b802f07120fbc114420995e22b5c3888569147a) (q (ReplayFast.packedGroup 6 0x6e791880b20350066388856d038a049c23a855e802f006400d8017140e022c0bd83328a3b48043e343338036005c00c802306661d0c48d8bc50a39152e252851e8a3b1e3c28e89210a96243a27cc04909f1152e7308cf88a3b172447944cb99621bc4265864a89871cdc17482eb0f4e15ec3ea86f30c8d0e662c4849d0edd05ee1cf83ab02f50a0637486ac84db0d7c74f828104d90b862ca850517ad09fe40289251a49034611b878d1afa02a64a0873711d1008e011881280d73bbc19f406985ce142c0b4810701a2459c3e78842808f0b9c61640418ec6517201bc9d70bb23f22011c399265a006400b801b00d6008c13f80a90dd60b8400b8019003601ac1cc932d04fe02a449085d10046011c02080370f161984331894120664f347278e5119a215d428e80691ffe3514839427f8d2a509201bc2e1124217441cc932d0c7a1e2c4a08e4f00d235dc01b406985c2248403580190036005c02380410e6a140c2858919116e15bc819869b11aa356c0349082806f0b8449084350c7a17441cc932d0032005c00d806b004622c442e8037140e022c3c5907b128224fc4a18e4f1ca2334470585490986191c5ad891716fa3b5428e88d5202a0c7c95a886b017a0cf43cf827f068a33d410b936d01b23ffa28eca0701162df476a806b0032006c00b804700821a6c0b290331ffe15bc48c809f230e280a261d32d05c2248403580190036005c023804110ba00dc503808b0c0a18349e6869b206615d42b78fff123235143df891716fa3b521ccc2e11242006400b801b00d6008c1cc85f101510e6600c80170036234400c8017003601ac0118047291a235433c82e11242174428e878b1286382c92542e18032005c00d804718520b842b4856d0732152c261948d23f21eda261c0190036005c261454b85c2006400b801b0e9e3174261c8d105c2204c2b68fff0ad24cb400c801b002e30a448c806b004602a404f8e2b0be50e66170856d1ffe006400d801718522464503808b16fa3b5406e881300d6008c2b4932d09e622c442e827f03ca0b6c02486870f661fdc3fa8e0b1792218c4658d272496119c68591610c021ed414782b506f63642170c01922ad01ae00d8019002e01ac614854a80d7006400d8017008e0104035932d10261a7417090731242230c2b78485073222dc0cf89150ec6130a48ac01b0032005c0208a070a5e25540b18ffe8733006c00c8017118601ac996869d0082011c2b784850836204c24384e712420b8483992991282251466888cf245e2fdc7ff891524661d841cc48c385c241cc49080190036005c035932d10262464461857509623ffa216c5950859230e00c801b002e2464023804100d64cb4409869d05c241cc4f384870256139c04f8a030b2a343c94c454b80d64cb400c801b002e011c503808b16f215a404f85ef0abd12c60868f2520dd01ae00d8019002e234403589eb1ffe15cc00b8019003630a4490804709624f3409580a908661a5c1709073075608dc2a593d71b7a230c47788511f8a3b5458a841d2231152e11b86750866006c00c80171162217401b87350e6e183430591db121e213442786c5185e23ac40286350c96152c91a820b2092357a4f5c0190036005c02384b1279a04ac054806b18522484170907304fe261ea298735232112c61709073002e006400d806b185224842588fff04fe51645df80a88d430b94a3144b18c2201ac17090730036006400b8573130e2484258879713d6204c62880170032006c0358573130e0b84839804104fe48cc91e8ed4896301ac2b98c7b0152181400b8019003601ac2b98987124231ec054843305c241cc1d58c4b04fe3b5411b8dbd16ae3f12216c5cb1aa101ae00c801b002e246461f8691013e280c28284b111aa02a430282e120e609fc03589150ec21a84461406b8a0a1814201801b0032005c458885d006e167c6b58ce10a3e500437886bb113a228c72882f1178a2dcc5a98c2f126633646de927f0bbe10b40354bb98a0a2ee262ec0190036005c023808b0cb530fe00d8019002e0b840238c3f116e471404f4c3f8036006400b84b111aa246420182e120e6141440985951773147c36d889c896311542589005121d12c600c801b002e2464023812b013e280c17084b113d6167c282907307e6147c44e8bc52532204a258c6970f2e1b4c319841f096201d49f149678d22401a170cbb91ffe204c0f280170032006c1708c291242281c0458b7d1daa259c48a94bb067d30a62b2898692cf0cfc1cf8c911faa4862170cbb91ffe281c0458b7d1daa006c00c801712320b843cb89eb13c6204a170c0190036005c48c8a0701162df476a8bb91ffe037417089211852027c62e80190036005c48c8a030a0a09fc503808b16fa3b549968967279a1a5ca264c298032006c00b8bbf808e022c348865a85c3006400d801717723ffc503808b16fa3b5402382e10d223c7a170c0190036005c48c809f14061764170850313e6204a170c09f1406006400d80171232167c1704bb9868a482a4dfc3ab05ca32f241ec68f0cb10b8648a875d121d05ee19f891681cf039c0f787672552027c5788a3d158e03fc52c817b161a1e6c81a8b95156a2bec047896e83df2bc4a5589be81cf03fc545883d05c21a4488780e703de14d2170c63d14b214f451e83ab15e227744ca8b0d0f36) (ReplayFast.packedGroup 6 0x1a440dd8a6b14a21d844accc45153106ee4ac8e971d3e1d840dd8a749d3f0b941d58b4d1f0d3a5e51f8a5b26b636be3b08a5c9aeb100c5dc49599f1a212463680110d3a3efc4ac8a41133e1d8453a4959802219847c38951909a23ac617884918ce181411b8dbd042e448c22c860e902720ec3ec87df8eba39a22e9c60522190ca65668a9114c629240238ace837f2aac52f8a8d148a011c55641bb94b6311452040118ebe1e5c3a881bb0aca3cbc2b9856f0ea61d743b087330e7a396c1a187df037e2b44285801112a228c2008c50b1b5e142c0f68329144a29dc53a81e5215e33544a28a83119e00442fe43298652289c94c8b8d245d0ca628582ed1bf625644d089e114521a0494c8941128a251c657884b19a2233c3dd8329045e48d43d28fe50ba506fe79781bf15b11f7e56688130a162b6a384c59b163d06ee3cb87530eba1d840dd834725cd06ee3cb87530eba1d843af87330e12396c1a18ac113563a1c0dd8a970fbe2a020ddc9ab1d0e35d40dd8a249aeb1f7c6ba8e96837729fc2ca81ba9d2f1f7c54a8bb98b2a2ee23efc5051cd207b469182ed1e9216543ef4e8782322b6c5538a4b145e2a4c55c8a7d27de2b72738c5130f9131de4cf8c7721d53976532850514c1235e52e8a8f152e290c00a8a8c91670bb446b886b109239ea384c7970ea21d4c3ae87610ebe15a47978e5b06862b045758a37040e22cc3848ad09cb71d74729c76125cd37be52182e7147d2f7e1d28a92819b033404841298b9a2baa021c12900851f7e73481ed0fbe1cec5ef8851106a394c2e694c91bde2b72729ce690fba3972726ca8515d64a6456f4e35959e176456e47338d2e1e5c3a886970da61e5c15ec733057a18d2718c5690d2a111c59384e31811287e34c91ee8fb747fc52147bf8f7e28aa363c6c723711f067788f0116f913c62ec8f0e89d71f6c32a4233874a34cc7ea908080970e8416d88c71036217c50f900b09d613c4a4887c1163e012c119825e920f479c4838d8c83b717f40ed85fa8cdb19b47874db1885236c2454c5cb115138ae3cd875289ab13542ac44d78ad21a6c6c48447219e135c81942458d0e091270cc8cf26bd37be5a68a4a9bcb0084a074dc3952a289c52185f3151936ce2e687bc9b631ba47db4daf9486292c2e594809b571fd40a545338a663c3a6cac4290e222b4c1a38ca70ec24aec7db865b058e1d74a0e8099078630cc40842bd857a52d2077c0ef01211b7e36f836e9b272fec9f14d919fbe1d4c1a4902f1022513422493129b1b1a1c9254d73820600da61ec68705b60db41d28c3d103d140624184410a02135c7db4d698d8a3ed26afc5cb1bf50916122924a9ab7082c6474d578d363a8a056c0ad0d59116e22d88ca9aa315bc6f34d458eae1d5434e879a89c3138432d8fc326264ff2327c021003a4fb43278634995b3abc1818031060e0bac1bd91a696a319a43e49059234d00661a28fc1170e32b400c472da26e1dba28ec8631266363493f851c8c531ac44a0893f1c9e212c6688c1f16a241fc936927f240200d439b82ef05e21f1c8d38b1f0e5a18a2692ca39150e2b4c08688f28f9f02643e74d1594ca296c5318a610bb2167c68a43fb8f460fec3e34d2385da46247954d219ea23362689c37d24dd344607b81a90a69343e16d867b04c133ee2b9834701f20572447c44d285e45da00dc2db0d0e3964357801a818318141fe8405005a35dc2828c930dd624a43ee91eb0f1607ec49f88592292161406084c5111d094e33192b50d6a094a07ac8cb1192394460f80f51b62433267ccab1156a2aac17c8aac92a72b844a98ada86672bfc556833315e533965588b4f15ed3376375895a9123402c2fd816b097a2242669c50513e5227e06e81e5113e149a662ca6515b227cc5174cbf8b9a370a65ec19d00ed03c6078809099530be495d8c96993b532c5814c8399a2394410393a5294a4de2635cabb157251fc5fb4c63a4ae340a62ec3432372025c0e793fa987f1a1c657868d187e1d3c2b685651462012440f8d5504162f2c7a44c3f9e6a1a3457486871aee212c657870b05b630fc53f8f4918c6360a61fc45500a2071463c834314623c8c1058d73062530b6282865d0a3e49ec06d80d323990ece37983b30f1930a62cc91371d89182e3b18dbb0d5911fe3058fd6881f1104207847e981315745a18558980b18d43198225083a01da5ebca2f006e28b25dfc5cd15752e162e68aa891d32b9c2e68ada812b167c56440938a1623a2048c091012a024c00b4b79923a246c60f8bc50ede409c56b4b5b9ce6302492a4b578b3e0d8237dc6fb0df2005a503c4451e39280e573867b149927ae56d867b1495279e57d867b14b125565708ad314de28e45768b0d0b960794490c5991b5d246654882ed14f5245e1a08fc0922b08ac6be4121973a15642ad8121024a50d490e418d91860632487c203049523ce7308b8d13ad23a62ec8cd31cc123561768b31065e190411c85130fb1234601d803d1bde26b2461c78b056a1e3a45bc687185e2f246aa8b8508c922c618481ed239e52fa42ec2f706ce0bfc42e92f1274d21766728abc90272b3485a8a96901712dc29847cf81360f123dfc40314511ede1a183148f6b28dc56f8a850a1635422c4cdd9159d157e2b284470d2a390c26ac4d520650cce6c0817b980a2d3a045c6b11d89))) (q (q (ReplayFast.packedGroup 6 0x1ba4657883f1096130488f83010772045c06b8abc8e770b9491d473385ca0eac8c046c796560df459d89328ba727ec92c4015947a2b1c00a8ab48b7b167c91f453fa0ee16845a387f289431ae41bf91bc8653288c8ff8a26802b29cc52c801515f50b0651e8cef158d095670c894484832b045758a3715be461c53641bf946a2b745748fd314d506ee5498a8f144e461c52e40478d0e24fc44084f319463fca008c1bb04aa1d7c008869d0d2219843cb804720a6396c3b0834318f246ac2b289771546291c5478a2b15762efc10583a500920794983878e81b31d7497340478ec2011c034c75d1535011e12a8f5f037e03643af80110d221ccc160806915b6292c56e804714c901a60df82c10f2e06ec7c9831d01b2004434886610e660ca4250898515e627345288a3526ca29ac0248217108221141b382e7185e1cec03491231e46182483882cf0481128639980d9037e0b043ae8af514da011c52942c18f2e06ec7c980d90ebe004434886610e660d0c4d9875d0f823cbc734822b0d8e080c695831706ca033c160823115a10b065288a3515d2012474781e51b56218a118c4331c4a33aa0dfc0110d3a3efa0ddc0d900221a7402886910e660b0425087610b7a48cc0df84a100221ccc34e8051058216f491981bb0d221d7c3308f970bb208c2250c4a104aa00443488abf0a7e16f62de82c08a7f09540088691157e0b043af869d00a21ccc9198e3503750b0616080110d223ee2160c75d150a00443ae869d155e1d8400886910e661d7406c875f0a7e39a42e982371cd228dc3bf843305822a423bfce691b7a239c4768e97100a341448c45d39496292452184330bb2359a29fc0110d221ccc250875d1cd21d843af869d0aca38cc0f684291d3e263c52982371b7a3cac4758a9312864a62250c76104aa03643998abd14f22a3c393860527d2348a1e3c33b06723bfc00e824c85830e84691425580221a747df80d90ebe0044348879704aa1d8462282c115ba2f7c1e38d971592335456c43c78ebe1d8454980110d222b7452584030a2a036434e87330f2e28bc743834317964c84105836515b2183c4718e8e8583145412a8c4508061d8406c80110d2219843998797078e128429f8343179646ac10591f904062df4778812f07861d747348ca517b2189c3bf859511c20b045188a4d1722139c80d453f878e31143b080d900221a4433087330f2e07b43ef8f7d0eba14fc51a8a211ed6289a29fcdeb15f912861e38255188a0044348873309421f7c00887610d2203647be875d146e22cc5218a9923222a42250c51501b2004434886610e660d0c5e5875d1cd232941c992a11c221f021e3c255188a1d843af80110d3a1a443cb8d971e5e3d3428a8595169e22745e288871a664f1a12ac51501b2004434e86910e661e5c1e3825520a612845348a330ec2235c17388130a7d12863cb83c704aa414c06c80110d2212845358a51002a28d2250c0d90f2e0f1c12a9053080618142508a3f14420374291889d0fb21d846f744a181b21e5c1e3825520a63e3400a80470ec2289a12ac0d90ebe0044348873304aa2b6c5648a4b15ba299420182170c1e236479784a084ab1d84008869101b2198439983290bb24b7412a8a6b12b2294229fc2e710b9095667588af11d62f244558c670866100c30285d3192e11945b882551bdd0f1e39980110cc21a443af823103760f1c3b085cd28a220ec598949a878f1ccc7d180110d22036439984030a7e290452d8761008e0f1a29fc60501b214fc51f83ab046e348c6d7453f8022181420186910d3a1ccc1728761078e0d9c3ae8d4284632b6c5258a7d15ba299417282371d4503663af80110d3a1a4433087330f2e1ce406c8207080214fc4218b53046239c42828a7d046e2f3c6cb8e5d1d4725448ed4bcf9ce2141411880110d3a1d7c06c86910e661e5c3b08e8684630044348875f01b21a744218401040e19843cb9053046201245e78e5d06861d845e5820b0eba3a8c55c8a8f157634cc0f293069d47141456f4bcf8ebe03643cb820720a608c4008869d10861ccc29f84010e721cd433082171ce22dc45e78d849ce303647af4bbf977e2ae25a9cadd0a0a2afa421caa70a0a2a8a29fcadb0a0a2af2200ca4b0a0a291a118ca2b0a0a28ba06cc0d90f2e14fc2b28c791cb503663cb853f1f261d843af80110d221ccc06c834313661d743e08f2f0d8e4d1c10189471a561eec1b28ad10a1628bc5498e8f15b103663cb853f1f261d8439a875f00221a7434886610e663a8c4ba8acd159227f44de8aa514922b3c5488a2d14c62b2c0248217133e0794420884316a630bc62f862722463c8c0a5840104620b5406c8e709d47142c286850f15b62a9c525897914ca28bc5008a9315ba2b644cf804903ca21044218c2f1792317c0a4912309d23916085857a8a7f1d7c008869d00a21a4433087331c8a15cc2de8f972466142c0dd8adb154e292c5328a7d15ba14fc7f445bd8ae6004439987971b2e1d540dd85c916d615640a685350a6e16f48984e4580221a7434887330ec21d7c7228f970eba15947198429150a2bf455781ed0e721cd474f8b4d14a53a7e426884b11d625046de8aeb2532292a719c5590aba52dc0e88e330a6d391639c87350a162a9c5258a2f14fa391456e4e979cd221aa622c7331f4506ee3998fa30022) (ReplayFast.packedGroup 6 0x1d8c5f6876511664dd25f6c79b171d22ce10692e303da4adc3b88bed252624b437588b29b9f0b6c7528d269b5f2bc40f28a3c9b5733ac5534d958d36354207bc0f70ae6056260ec3a1183936465868aed153a28e49b98c1d15c1359e54a8a7f146237ec5654727958e2ae45478a2b183a2aea389ca59148e340c525462f8eca1c9c3b186d10d9a1b1438983430c5e38aa389c6af03da1e6c5c78ef31b8a350c31692b124e625044a186eb1096382c38982a28c5b1594609862d1935350e57f8a9915ba294451a8ae91a4b0b6c1194d238b9a2b7267dca4d0b9a292a667ca310b9a28ba393c6cd0ec61b1435787270c5e1c9c71548d5961a2b5c5818ae50aa22ad2393c34303da08345f68ca90e4e167c5708a4b0cde333a393c72711a9333e5708a4b15261baca544ca9a5262afa5f6c76f0a5224cc49c884b0f7637e4375906b1531171e3758e34841b2c0c1068d7b0b8d2f466928ae0979f49548a64bbf810a29d237ec6fd20652e6657892c716064fdc56b8ab51cea37849a54b47951a2a542f88a9082ef05dc0484b4181de0c5246aca8f15864fa453c8abf05da501a3d5c50316821d0a3c1c5031745145e2818bec88c71cd43b785170c45070e09d846315fe2d1c55881c3013e2b843c1856d15a62bb42198da111563eec5e747839f761e0a080c127068a01448d581c502011e0e23181c3013e2b845618b0d0b3e2c143c18ba70eca2a723c1c463168e2ac40e18ac3013e2b84586859f0f561e0c5438b0515fe2d4c5698a1513aa26342e485dd0bbe156c0818765153a244446a86f30fa92356618891111aa24b23c1c783072e29ba5a9c5d9281239823d5c78314de0e5c9cf478388c6070c04f8ae115862c342cf8505168e2bfc50a89d5131a339c499884b19a23b0454383450f060e7c19d8fc102062b4c2ec92f68f07263450a8b0d13aa070c5618463013e2b842828aff0b3e339c499884b1d822a1c4968bc524721e3c56985c91fc518c607b85bb0a69070e5a98b470c6204e607c834700a211dc09c8161246610748cb87ab062d04e667d83470ae637240e19455250a04e2318c5730c622efc58a8a6e8c6315cc1a287570f0618c45a987c181f24a5a3c1c463168e2f445698573068a1d5c3308ab115fe2bdc3c186050f824b0481f8aff0a16335422b82308f072bdc2318b4717a22b4c1f98ab115fe1e0c981932f17311e0e5a384630ae60d143ab8b0d15ee2f4456987650f052f4609391548f072f442e485d90f052f465588aff0866199c54e83a5199e142c730894119a235dc2a78bd1195134162b98756999f1d8c5704cbf8b3232fa652c2370cd2448a127c203049d24f630282370ee624cc49c8e4f1aee1eec0728d83192e0f4c1e884cd03c624f2644ce1b1f89312e1728ca4966f161c2c2818507ba2cda5a3ccf1210a2a748ff8a6f068e1dac2ba8d448f07123457047599af62d3223ac127068a2c645a3847511bd06de29e857508c62bfc96187610eb22bdc54e860515da4b04787893f0f0a027c9e981b715c11d662ba8c4a88db381c20d87831f5a1b72231c7590f3611b49608463113a2f143b08f0f153919361d78bd488c72efc3ac846d15da4b0466787490c9a2bdc3cd8c89158629bca20846d15a61d8454e83a51e1e1d7c231894115c23654668810313ad1936667846d177e2bb46448ac314de51045588ad3080652b469f8ae10ebe1932667c46d177e2bb464492ef158629bca208ab1068e2b4c6078af700a2100c69f85230c9a033c8d88395062932265378347288211b456985730636303c0288ae115ee06dc9194bbf85ee2d4a5a3c33b02be05749ed80f703d51d662368ad3177e0d147c992790eb22b0c57b8ab108062d1c5868c8914de2bb45a5c5a916963b5a644cb47161a2efc1a2927915ee1d645588f931586100c2368ad313aa2634576864d25823b5c0db889d17a639445708bc5119224cc7208767216e2a725a3cbbf068a49e457b846d15a61f045a381b7207d2efe2368c8915ee2efc1a3898d13aa285454383ab14de0b9452a821716762d1c5864bbf88da2a1c6448af7203e1d645618ab10806333c5df8b0c999f11b45438c8915ee407c56187591562100c5698aed270e3142652c2171675328e3468f6319132e5434690550ae6302c6c88f9f09c131161be82e51ba12f3e5618ae1161a2bb42cc8a1513aa26345e982fb294911b64bb8557150e2ac45a987110d1a014457b8161158611b42018bbf95da2ee481f446d96a61c443468b0d0ada155c5438ac3075611b42cf8ae10ece2a74176836d1802307c667446d961a33c454e846d27b12d4e6789374968f1d849ba4b3b85120df477449df99ce26fc2c990a2936700842258810922b1a542238c890cb61ba448a4557868a15b47f18b191366277c2ab49b38ada2c642268fe303a64df22abd21d0aae3a724d1c1d316c5263e1a289a292ef1a5446b49598eae1d7c3aa86970f35252e2b78d4492331bec32c48e394c6058c53347818ada04943c048d79c623222459cbc5297d2176594837d1b9d210e34686de9027112c32a47df8b2a36ca3e0c01115d91e5e3bf91ff046e290a3bfc6eb2835034631e8a3f20f20eac06844c185ca0c7431e83ab282a35f41be8727046e0f9c2cf8a4a84af0eac16d82e50a7a0df4363923d246e1ccc4a58c4f0f1a218c105803d04ae)) (q (ReplayFast.packedGroup 6 0x4b8c79b86bb1c2220fc8588d9d060d38462e8893312823b9481d8e4911862cf2203c1b700222a6407990d11526101c5218aa1152a16642e68a970cd24be465583430032252c513830b151932ae5508a950b322a5c4f889b114ba4c5c97193511e6e377c499892d0d761ce417582e9107e42c44188253060d101e54b8a99148619a453a80f315322a5c11b84070b9245dc5b584290206325c477885103da0cb2203ca9914ea08dc0798565152e0774081855d0852325c47589431e15077654c8a75046e07b49ac8f0a836f06dc54c40f3951e027c549850501e6289c54a85950b9a07944f985fd14ba232c4638e51178a226426041b7a59239d2079c09f151e2a4c2828a99152e18140db80f3152a16542e692991a4225045218a5d1ca24e4c3888b4f153a1a7454640f3836e15b454c8a75068a03cc55092c91d720402079c56d0022040454a801901e629720dbca99013e2a3c5498a9712d226c454885d919562a342ba81b714ea0d143ab8eb91486198454e84c10dd60b6c4a08943128a35dc70588cf152a21c49f3871903ba3c5c20341b795322a5c547809f152632ac54685d90a0a181418e8cd91a4229747088aa100224bd40db4e11952e25a44f888e5152932ae2ec86050cce3594655859f0dd638445504b518ebe2a4a50bc75f152a1f5e5498a99153a290c33782db0dd60d744a18e0b0e324fcc273869b02ca15bc20d87d68f2f0b941d5941281e72a7417b8a99013e2a4c1ae894101e62a5c0b28a7516721e5a1aec5cd098103ce547813b08aa2a6454e86630c0a18444b489f11362393c657883f01e6290c50b835d1c36189c5a880df19593a561088e19063d3a1e26782ad0fa139d654d8e3f8eba2a826f1c5691a8e1a5422384d4897b14540088aa1018a027c25e8a92911725a428285950a421dcc0c8851f0ede129c4f8828f19ea222c3fe858507ba39d244cc5050b2a147c1f984bd151a100c54b84f7a00a2a6a25ec50500222a8422a8a950b321c2c4b489f1018a2a6427b889d17a6394441888c9126639042c285fb0ee61dbc24e84bd051e378a27bc0111542141454a85990a3e1a7422a870b113238fc49689371062233c2c285fb094a0f7425e84091d9613da71fca971542141454a859924b922660088aa10a0a2a542cc851f0cba145422a870b12d227c47a083fd113249fc8cd8cf50ffa222c73a8859119224fc8af8e3e9ceb14142c38585098e05ac043848a91332a3c2cf85050e1624cc49689371ca220c4467865d0a3e100c2028e710b0e161405a8185152a07742fd816b097a13dc44c88029ce3173454a485b8e86247460f85b110b6145a72dd21521722cf2724c3af1d2938f637783ad0f1938d658b8c21165538ce0458a9c9c63175c3e985fc9c4b175c72442fb97a60bec32e4e1b85d6035c1814e198e6a1ce44154e1180222a7267ed0710c4a188c10883fa98ff19ec16d8cfd23e231fc3e8929f1cb11b463688c049aa718d4602822501f614d42df85b70ed1010e021816f82de0332681c6050461327657884f316192cde9308e2f1499094e0148b3680c301841294bcf863a530a080c5570201262e3b58bce8a7f036c29f49558a2a52924a8c31d21c1239617c8d528f8737143e1481f8c0a23920bfc68112a103ce33192b4812303cc048417582ea02420b7c16f012105e60bc8090825b04b404840e981d20242076c0ed012103ae075809081930324048401f803e05fa00ec01d02fd04c600e8130826700740994135803a04d23e1ca51146a2ab440f8afe8e27292c2cf8a4683bb16540ee46cd95ca2bc42e58ad68c5f070c4aa462d87de32722f8cae90aa32aa42a88aca8b8f2b8456e8aa70be22b222c4ca6523fe2a4a260c78b1e1e4c3a24fc6c50d9a1b4424f862f0f362e3c3b2862d010a50145a39374893f1b34317849f0eca4bca24fc7630c5e1b14357849f14de29945359079147e298468189351c16505a24fc4c10ec61b14357858902ca171c389849f14723844570471395ba384451a449f8d3605943b186d103021b3435791ff1316127c3378a4b0e2628842cf893301ba0df4728883f060e39dc292449f8dd60594594837d0f8624cc4968ea91d4e27944ae89a5149628847288bc50b3e0374292915f0f1a127c1d782d2931714144c54e1181ba318a2e3c62f0eca4ada2c4c6c50d5e37142c48ac3157e171c52345898d8a371426086cd0ec61abc2c44def8eca290a459c1c314711626a55876f126624d47288e0b0b12037432e88b315c11626a55876f126e233c2c48de091672b744598ad89bc328a45188ccf1ff51626a5585890f363e426e8c0cf0cb916260e18937119e24b45e2893319a215b49588f2f274a1e2c15a8589207a3f42506ca4b28162b72459d023154d16f64968937178a233c2fe94ae89831b3435786c50ec618bc4598dc5098216f43b281ec8b7b50542de898d13aa285457f8a6f14aa2a1c11b8c888b7b16f452d8a411506171e37587c28b7b16f40688a6a8b7b2ca471e837d125a040c75e8bc50b921e345b585c6898337146e88de1282a130453e8a5b148216f453c44c1898241e437582e5139a28344c28a51195248ea260c529195213040684de1a86637ac6f0939c9bd70eac52d4de18dd60eaca068a409ba326344ea8a15161a070c5378a39150e0eac8c28ac291671b14366862f0d5e) (ReplayFast.packedGroup 6 0x1eec0a48cb91aa907ae5218a2702ba03cc4d38a8d008a2a7453a8687152a13cc079863d12d226c40f6816322c2147415c8862808f05443c4804682bb22a40798343008a269c168815d0a5a03ec63c8c0f28923e6c0f58d2b06ca1df45508a130eea24d454d8e0b25fe0e6c9f39067052a0a020f5c0f306860b440ae852d134e0114a248a431986048c1f98a9d115212dc14f81ea896f0b440ae852d01e60d0c4d380452892290c66180fb02460fcc54e88a900ee12dc0f5c0af1526289c5468a9509e617345d6901a82bb03cc1a189a70246289c168804511520c5c5468a9d152a13cc10583f31486512480d8889179220944668b3682470d0c4d3857301f201440ae84771b92048c0f542d185a215cc58a42d181e60d0c4d38a8d008a2a744548a2705a2159454a8a910a5614e40678a43174a30cc08180490ba2360446587f5028d2e960798343008a2a74454839f192232147174b4786860ce45be81cf1b691dee1a18247168d14ae0798343134e2a340228a9d152a13cc2b28a91115214ac18a831706ca06a414e85b712fe2a4c55085cb0bf6232460f877514262a6c34686d085a3289c0798343134e2a340228a9d115218f44f889b118f2303c52194490a6214dc3bd8aa114261dbc49a8937183e382c4678ba50122091c19c8b7d073e073c099853d152a349c71282d1008d2e960798343181e31e4298877b154222a40228a130ede24cc6578a27134e2a34521804928922a745d2822b1aa92e966618343008a0ce45be81cf1b6a112c8ce91771e0a197a5a3c33916fa22de0e78132915339d454a859903b9226654a8a270e1603cc6a3855f1522058c53a80f3134e0d0c2b786950ea203643cd46778406089a28ec4550e162a54376944927e6240448588cf0dda17545e28dff14ea03cc19090a9152207942ab8a2689ef29d4079896913e226c47248e3d297e47cc58f86e91a0e147225ec049185e22dc73b926086bb2d4455041378bc23102079c137151e027c5498677097a1c2c09b809f152603cc5138a9503ca17346f4835c81e713dc07988992586297244cca4309ee03cc0b28a75097a1e5c54c44bd81e613dc09b809f15262a3c4b489f113622a740088e711542167c25e813b02ca3c2c17d893e897b04dc04f8a93151e0044550859f09ee39c42828a27152a27cc25e8a5c89ef04dc04f8a93151e13dc33bc59f1ce913de33b8a9d09ee2a3409b809f15262a3c54c8a9511522a4444c81018ada040244cca270be6290a3ebc20b24c119de54a8137013e2a4c54780111542167c33b85cd113222745e98e51178a2324499878f168e17f233bca8d026e2a3c04f8a9300222a842cf80f30d2e13dc54c8a5d26a2174c49980dd19a2289c744834511be2a4227bc137151e027c54980f3152a16543eb8a5d167213dc54e801115424b8c33b8dde89ef2a5427b8a8c968f0f24866488b8b2a360446588c91ca2307c42c888a9153165445447df8d5e0af23ebca95151a04dc5478a75013e2a4c54c85cd0fbe4a6454e89411ca2226233bc20b1ad22a6a27bca99026e2a3c04f87df152504de09b80f309ee19dc3eb8697198615cc74f47d789ee04dc1a180f315322a743eb8b470aca25623ebca95026e1f5c0794a1783ae369a33bca430cee2a7416d8a9909ee2a3433a8a95026e03cc3758a1727e62a843cd890d25c63e4c3dd94728cef297427b8a8d152a290c0088aa125c619dc2b98565144e370c548467780222a849718a5d01e61a5c5218a9909ee2a3433a8a95026e25a44f889b10eae0d14513804903ca2e940f88dc3152203f48aa83f3020605243f987f70fea31b45e4828922ce13a433b83af075a2c826e1c1e5153219d44b489f1136210cc72285d11526459474b892d118e217c2d785ad244a0f4c1d78b3c974b2a345218049153219d409b80f312d227c44d88fdf07e610545d28a910866174493a8464974b04b48aa44f7826e03cc0b2856f08361a6c6a38489090a134c27b88478966328209bc0f3153204dc54e8847174a15bc4cb841b0d36425487b4ba5952a290c53a866f046e2a3409c8dc3144e164c024898703ca355454888231f6239aa423ca99148629d409b8a9d14ba1e5e3758796826f03cc09b841b09ed04de5218a751d46297454a81ed153208dc0798a8d0272289c09b804903ca159454d8ba50206211c1964ea380222a8454c8a4314ea08dc53a896913e226c40f68c889d3f289c54a856515222a645468a9b0eba2a843b18a9303ca391259ecb29243233a41d68b3c9d2f17f44638bc50ec64d1a722c5991a9d38468aa85369a9f172c6a78e88880f0fcc07e40f381e62a520eed0d1152503ce0798407152e290c0ee840701e649320eeca9914ea08dc3348a910ba225a44f8884b1aee21c40ee822f022604443ce8c96995733446bb85450a9a325c05f8e4481e7101c54881b700222a8454c80f3152e18144b489f1136232ac2b9856f152a289c54685d10cce10cc24c8e370de636746688d770a8a15343d28c97017e042c2bd8a429b3b24cc01a8d038ba2250485f8e490fa132ae5218407152206dc54c80f3152a17440088aa1152e19a497c8d9d1526142c655834312962a3422bccd508ae340a6cec1b7153203cc2038a91152a00445508d9d06360d0c6618791078f3c0c73e83c69b3b2a5c97c866912d227c44d88a5d262e)))) (q (q (q (ReplayFast.packedGroup 6 0x232a043d31f15d61d0c48d892518ae2f1446793771c823f64043903d0a55021e3b5931f0e86247460f876d274612a42c98925119e4ddc48d8bc5110e248c5e48c6d0e7a115429e85af0a56021c6388ba318e610bc4c48af50a1e153435e867d0f92431423087ed02820fcc310811504ea07fc536452b8e86246c5e2878b11861e3c62b8e670e1614740de8e9915ea1af44c486f48a3b2bd435e891289ef178c941447781f215cc23b91b0839313dc0e4801c89ef032c0e4801e89db17ec2fe84a31a110d7667a929f043218aa14cccb10de249020eec73f18421a920ddc6f1176903ce1d5828881b3177c1d7878e81870df486640698c364762027c0c3009e2a84454829902ba284c3b78937119e24cc07980d914ea01a44c78a27151e2a540ee856910022a42027cb51152a0d740618a8f01e6036453a8069131e289c282858105322a5c027815d153a22a44b489f113620d0c52e93170376290c06e88a70cf621146568bd886bb2a540618a8f0a0a160407980d914ea01a44c78a270d2a1d5c2b48f2f053203cc03480d914ea05740618a8f115204ec0f289f30bfa297446583431bc61dec72891990a410a6603480d914ea05740618a8f115203cc0b28a2706ba2a5414c8a5d09da2a4c2828b2e89db1d7c1ae439b81ba174a1aecaa100d2036453a8165144e03cc34a815d01862a3c4548a9503ba15a4548857f0ba223246a641dd8f363de208ece771a2501a654a8069154207740ae8a9d151a030c54785cd1115013e54a804f0b9a0772027c15d153a013c54680c3151e01a4550888b03b9013e079804f152e1a3439a80d914ea05740618a8f115218f44f889b108aa05945138a95023a0a6452e8cef07362a4426b856922ea1d5a14cc1650d1a210c1a18d57194e351c03983950a022d0208ec04f152e036453a815d01e61a3408e8a5d052b1e6c882411d81862a3c0278a9701b229d40b28a27152a057422a8735115203cc31e89f1136233bc1cd82951521013e54a8a4302ba2a6c30386090e6a036453a80c3151e22a4079863d12d227c44d88299151a0d7454885d10736148402788cb118e33445e28ba320de42b464888c3243d013e0618a8f11521cd4079815d01b229d454d8299151a0d744d889f10c7a2a44276861707e60544273804f08521d7408e439b8ba21cd444e8bd3178a221c5d188c9073513b62e887350a3e22745e98bc5110e232481e839ba0de32440de88c30bfa079443e435d8d2a155c2b484471f5e351c37e429982ba2a7433d80d914ea030c54788a901e6100c279851f11462f4c5e488c92036054451385571521036606c829901862a3c0798695151a1a3454b84030cc2057454e88a90e6a141458e835c8533030c54780f301b21a54546868d152e057454e88a91536395471f42959a8e135a06cc0f30532235c03480d91542057414c839b01e60c740f68a27153a030c54788a912d227c44d88a8d09da497c66c8a9b0ec6290ca248a930bbe0a52276c0c3151e057454e88a901e614145498a43097a1d8c49a93388737057454e80c3151e22a40798a971bc62a34201867912610a660618a8f01b2289c54892e9063a4b7c0ae806915422a74454896913e226c40f684f70c52497c54b40d982ba2a7445480f301b22974388944115222a3454a84f302a2331c46341eb8afe232206cc1eb15420bdc06c41eb915225a44f889b10735057645480f312d227c44d8801115420a640018a5d02ba289c0f5839b8e76290a14cc011154203cc14c80c514b90a660ae8a2703d62a5c0088aa11152311452141eb83d603cc3488c6514e907ae14c857503d50a660088aa101e61a440618a8f115218f44f88a8d03d604ec2b68a9515224b7c2768a97073624cc496893724be394466888cf19222e8c2e883ad053113b654a80111542030c54784031dae3944499839b80222a8445480f3018a4d420f5ca2702bb2a540088aa101862a3c45480f3018a506452e40c3915225a44f889b102ba29740f58a27148614740088aa125c62a540f294a1126624dc49c87f5119e1eeca398ef7059e0e6c2b786030bfa2a34276859b01850e6e52181eb144e057452e80f30a3a2a540088aa125c622a4a5089390f7651cc1678ef7126e233c49987f503ca351c1cd896913e226c41d7852b151a38b485484ed0e1114ae63d841b1c0e1c948c7451d952a2a740f58d47148603cc1cd868d144e22a42228a8d096f38bc236c4bd11990e6e0ee815d262e290c52e8a97073608ac28e8825108a1eec25b8d0f154211b4971892d05fe1ce40f58a27115203cc31e89f113622a5477b85cd0c990e6e1cd851d927201a4236c15d14ba22a4a508aa08737057452e80f3096e0e6c54e869108d912de41281eb144e004454e926111322a32222c68d0ade106c2428489088a211a236d15b153507ae0ae80f30ae607ac1a28597181e297454b8a9d148603641cdc6c715410b467bd857308d907ae53a8a4302ba297473a88a912d227c44d8873a82bb03cc0ae81eb053f510409c429585b60a5440e881b185e307c5e288650ede38f46278e2922f64cca14ac0490d1a49846aa820b045618d470986af0dd214a2140c3a903b20f520f5c1eb212a057453a80f305022a7400880c515410a065138a9503ca290c45480f30e160b6c0b18a910abe2a34a2480491c5e232c46987f5195e) (ReplayFast.packedGroup 6 0x24fc60f87f5225a14dc2c980cf19ce29b4154899b146d07069918a851aee212c0a081b515a2000404f85651cd2294c11b8dbd17ba0cb20dac141000239a421981b5150a07044a08d771b7a294a0e0cc5115d506d60a0843308aa000473481b514da0d0c57581c115be142c6d085991c8a22ac0f28b55146e2b04028847683832bac2e881b514da050421980011cd2262404f831b146e27445088af50d7a199c24c8e370de6340c52988831956012468f41b594a605040da8235007a000422a811906fa39a44c48af5042e284498f8aeb1c6e367441f8cd105fe1ce467541b5a63e000422a811914a605042198e690c9223bc412912505ee51e4476880511ce31b460f837d1312062c11887a50e72143c17f83012126064c67341ada3f605020d5c5a51dc505060008afc80d71d9c02740019cce01ac583869102822bac0008a85035628dc0b18ad10aca1d5c0628348835701ac58381411cce2bac0008a850d223414529834714da021491e804f253206aa0a0c06b160e399c5758001150a2b044d5859b26c62b7c36d892c80d701ac5754115918a1792043cee514d901ae0438adf0e86246c5e2876700d5021e0008a850e8617342cc891b124a315c5e288cf1c8240f4043406b80022a1454d82ed07622bac31e874312362cc48f0806a810f062c76f811480d7313c3c7818b1cce1c2c2eb851d00a6274447e400182822b44000806b010e2c1a0c5c6bb15e901ae733869100d61954733861714da0504568842915d64c7c042864d0356013a0a0c141089614ac0c5812f067e294c3288e9d0676025c0d6844d085201ac00084551cce06d42ab8617146e29b4575821f23fe07943a6804f0ece156c56f85c9124106d6097833f0456399c3578b071a9224744918c1f185e2f240da8a37122e29b41be83a5153605e4066876701da2b7c8668ac0836b1a2402482650bda119a0c5c1ad0a56050422684290002399c5b38017067e0a940818461024e19843488a37160e294c0248d4918c2248c48d892517922f1462f846702921eb42518c71031506b62958141089a10a40008e67035a2d9c00b833f054a040c23081270cc21a4451b8b0714a601246a48c611246246c4928bc9178a317c2338c4f0f1e052425181b50317062c28e41ad9cce06b42ab8617146e29b4575837d23fe3bdc027876710c22b7c60f8cda835b294c0008b071a92246c5e2878f035a1d9c0948ade835b2c1c52980011a92246c5e28c4f035a249c3dd891d183e4ce4929876d09520702295c141089a0004733839f0a8e005c1de852b0d222c1c52985411a920b3c48e8927183e1eec99c876d07a114ae0a0876b089a151c00b83bd00d6000422a8e67043e14ac3cc4547873e01ac15282490776195c2a0ce670a821a44583454194a600046a4891d1236249c9298c1f178a1eec99c8c4f0eda12a49e2851c8a57185c0ae91ff14d905060a08aea89bb433456f41419cce01ac0a08973160d0506000806b14a6352448d892518ae2f1462f88cf081e158486e85c90c5239044618fd90f1e2b7c1d7859902821472207c103024e3fb451b411591861472035caeb1cce103c58386fb022a2b4409786e90002294c3448d491d6a2b7c48d8bf9178a194c035440f9cce1bec08a8ad1025e155c30b8a3714da2bac8ff804f077a0cfc329855d13c6159456041159cce045430b8a6d0dd22bac8ff8d2f009e24fc60f871f0b3206aa08ace670df61ba40008b0715ea19f439f891b178a256c56f8767160e1cfc0d685408003399c55780010df2281a000caaf0a8e14ac5688e670d260004220865509ba1ba408a861715d64c7c0428d2f009e24fc4a283bd183e233c19d8345146e4d8c0f28ac10c0215bc273840e822b399c22086930caa2c1c2958ad10dd21374384874315be1d9c2f040019cce2abc3498001022a1beca1c8016822b1bf453687250efa2c1c08a8a528efb399c8ff815c8e4b399c349852b15a21d9c32a8adf0dd21764575859906fa371a384c743178e256a37ece670d2634dc2a38617160e1d0c48e8bd30bc205e43b38adf019a02446e88ac08bc306b42958ad10a83294c48e8c1f267212a43b689270f76246c5e28a9b1e1e0e942f0925303830f44167851c80032abc2148001038106f60bc8362822b0df457a8b5d153500062a3852b15a2294c4c78aeb02760c745838743123a246c62b8c6d178a221c98f8c910f5639042a68545073e00ec05f8001037a0454286833b0fd60d043f187a314da038c2a041c188522abc2958ad114a62bac37e8b070e86246c4928c57110e317c4678ab3263e1eac720854d0a8a2bd49bb803b017e1cd428686bd0d7619fc036806303822ef237ec52b15a22bac733861714da47fc027931f0deb06ac326c50b0b322f0c2a245478a562b44733864d08521bd4583861714da040c5688aeb23fe013c3b38adf0b96142c2cc8bc30a8d1bd608187431236221c98f854c8c9b14ac73386930caa196c374833502062b443b58e67263e388401b874315be2c1c4a5859a8a57399c34984471a6e1934097852a8c9b111c59f8a37170215842ae8ac10b9215a45758b070b523582315d467290d18a62f485e7002d185e1a180448c0735ec3d4459b813e26ac2cbc7670a5b0214027452b8df6204c0964461889611340979435025910be225844d16f5050681e8af51dda)) (q (ReplayFast.packedGroup 6 0x159473785650ec627ea324c3650f6d18ae1fe86268c530c5c1128b770629172e66e8d791925134e20d869b0ade122424284d3108d16fe5c08447090e0cd439086588ad71bb42ee8db88a5f3f7c31b863304061c74709439392fe0e4c4bf8225063225fc11285bf0dba14bc31c442d9482363453b43a78e862a22120c765048104965d5856b088e433c34781250ab2138c90742b997ea1582140c28114e2296c5f4874312362f1494c8a6685032fa41a4828114b628fc2168a630c5237ac5118581057229bc008910f14e6159453389fb14c207942e542b98dda0e9c52f863d12c226a45338687253213cc15c8940885b288c52d810d1bd623cc5f443a78d2a1d5c2b488e285030d245118a5b0502298404f8a651cba0e9c3158a5f1df210b4531462b94ce288c51f8a6b14b60a04530809f14ca07942ca85f314de00445398deb0b9728ec94c43a78502027c5328a6114b629a41d38a5f08062ee453343a794d60d2452d8a3f074e298c2b4862a874f0a0404f8a6514c2296c51183a701a110b62168a66874f00445398a670b964632140ca3f14b629ac1a48281074e15bc315ca690eae1a749c98a6e874f296c51f8349050229ac11b8a2314be261c531856501fa45543ab875502061a8c39180af14ce37ac532935925310a065358237144627a44b089a9132e297c33a8049130e298c2b280fd182e455434b810314de0b6c6aa881b185e2cc47a58865065a0cac14083a705e20bbc218462994da288c6f58a3f0c5618a4537878d128e1eec8b08a668c5737ac51f8a6b14b608dc6be8765167103465358a3f14de19bc06846298692288c6f58011221e29cc533856503ca1e3453080850b52013c3b38a3a8bdb2b84459918714dd17960d6804e8bc32e4c97945db87ce43343898db714f915de5429323265e34b44a0884b1aee2bf428d8a528a931a8c388454794da150617283ab20ba2ca2295d4332829147602792f323fe0db47b740d194d6034452d44b18d62495224cca850eba2a2a23acfcd09c111861158e1288b3167c616440f9bca13aa118ca2f01ba2ae20d6c76514d9062e9ba804f25e64fe43589255009e4dd48ff8a3f12721eec9718e8a82bb17248bb410998ce307c311876f07e652f2043ca85068a3ae4028847714da000457a8573068a1d5c3308f3714a500067338109155e06b45838001146e021c7ca8a84810f2bd450889d113120eac0438a6d1896294a043c1ad160e000451b8109155e15d4733869d220d00060848aaf1cce06b4583869d081e2b042b78aeb03ca021c2e68adf046206b45838e67081e2b0457581e50002021c2e68adf150a1d9c0ae82ed179e282a043c109155e06b4583856f1cce1a7457580870bfa1db42cc8adf03164c8c6988422831715bc1184087828204245578e67035a2c1c34e818b1192231c60f8bc51186108c10f8d010a3a330c0434001835a2c1c733840f15822bac0f28109155e05042b7869d000239a44c4818b15a24c7c0b18a851986294c536845909ce18044e88a1115ea232c46488c711a619a410b883f1aee307c5e287bb0532426c7248b3c88b306b45838e6702122abc2078ac115d62b440b18a850d3a15bc6618085009e29b409d8d47263e121c21486f4881f042455781ad160e103c2b480010a2a027c56f859f1cce1a74575839b0b9a079453685fd19864afc463440f835a2c1c0008515013e2b7c282859f1cd22b442ec8aeb073607942588a6d0bfa2a14464834316a90c2e28585db0216152213dc59f05f506b65758141035a246c5e29265123a307c0c58d01043e4a4428e421f875e3b720ddc3810b5e30920d6c1ad0e7d042622a800102122c1c315873f12362f140dd83af0d521e3a0ddc14102122c1c48d8bc524ca1154000862b1cd2248c47581bb123a307c0c5851d07021dcc2d78aea838319241598644836b0ebc9e2415f8682465a084c1c115be057c0da821f146e04241c081df264615da10fc59915d504260af8a850282294c11b81b5146e070456f818b15ea1af46b593230de61bc448985df02124d6466c41b582be2a140e08adf08aa2bd40da8a6d02722b046ba8aea836b05040008af50cce06d4568856d02be2a14734821f07e6100c3108ac103fe14dc4208a53019e30bc5ba84591949087e1be814100022bd4333815f150a39a49698da482bf06d45688455000209ec0af821f1fc6454c58c421f946e2bac10f8a6d03822b7c2cc81e519ce24dc4678c4c84f71dac0e08adf036a2b4422a85650ada2b0451b8aeb13f614140f2839b14da0d0c07a8c4c82bf06d4568845504f63f8c1a28127163201440af82a989be071c9be427b843e29b40e08adf036a2b4422a8001146e03f492d8ac0843f070456f81b515a21154000834314a6014408c8aeb038a17342cc830b146d07060da8ad108aa000404f856515d6103c29b8a53019e070410f82a9146e0794024814b0fea218c85d806a843f00042b2847501f90706000809f036a2b44207912d0b6e09ec10f8aeb028226240c593230382108c3c6893313a2284437992b8881f06d45688aeb0282087c68089890316103c542932303821e3443189d114221bcc7148868881f000404f85650d5e02bc118ccc30b2d087e4a081c10fea06d45688001013e11545758a53043e103c8aa421f836a2b44000809f0aca25040e08a5315d6) (ReplayFast.packedGroup 6 0x44143a8850103da15a46a18ad117a2081c79794810cde52a2025c7610d361b7c3ae822304ee355c1ca92c301de1edc17183bf03da082c0c0804f08aa05bc5e882071e5e4d546b38941128a2f143fa884b19a2233c5598e4b112e012c2ca8ac914fa37ec517416f9a8e1a6c2b484d509ae110c12785c30596005c6b6816e80973cbc7bb85fd0f720794a408a25009628ba3d6c69122b51eae23b88228f531d8c797477d81f218a2154cb7f1b4e0aa47f14159819e071c0ac414d829a45521b9c04f06e648823aacc0f00060d223a6c6490ee51cce3b2804e8e4b0e9470091ff128e28fc3dd8fca8e4717646e347098e46145438487330386006c0b2857728821c92399cae5013e1d9ca2092f28e4b2a149918a6d2856294a391cbed15811c862bb81c28e13006c0b28b090b3e4c8c1f3837d258629b2381cd4709a5054e34d841b182e054c82046fd8216041c59046f588ee242a370c51f07e610f2229c45321f91aa62b792688cb32a9456b8ab71caa2b32288caa5189228b223bc0490d0e07942798c5f1722233c0a5901b1c5e11b60678d16888b1a1c32a8657085208ac2224461868a341222dcaaf15d638bc51b444588ce2e5c6aa41e18f362e520a8d0fb1a65011e60f90cc80372c1402381e10036054456084018ae6095e3cd875082a3011c12b8ad102a21d5c0f08b0904ae2b4400d815108020bdc973876715be167c5298345264648fa200c047220e29b212bca530a2a006c09d81e116124cbc02387110aae29b412b8a8482a3145400d81e11612011c2ba8aaf15d64f2c27988b502a207ac57a401b80362baa185ce49171a49b216bc5d102a217f4386909d12660dc200dc01b146d095634382d70d72349a00dc1e116124cbc023879b14a6006c5368751220a2a14991816322c22b4443390350c9a233c7c28e2c8037294c0f0879b16121b1c76d89e315ea218c4328ac1171e32bc4418e0b155e3e1400d41e1808e1d7c12a932f15d6116c51b8401063a4f7456f85cd142226244e886ed0dde18f45298d4705b611842af856f15a2330c536844515ea19ec185886311962504685860103c23924845430b842e142c6578cd10f4209841858ba888c3294c51b932f155e4eb457a846d27bd10067269323128e1eec200445b8ebe2b7c997804704aa2bac2e686ed0dde1ba46828345068e294c5428a6d08b60b9457a84611afd09563af8adf0dda1bbc99786e9158211dc575859504aa2b44288898f155e3e148f38f5911962bd46688fb70ca310a476c45118b2a17342828a1113a239345429323128224fc4a28bb911e6334442c88cf094a30dc0898f390b090956560875f15be4cbc23b8aeb0b2a173437485571f5e095472644778ebe2b7c5608a3715d64f742e685950bfa234c3dd8761269a10068b08a52833f45044eb404795d64cbc0cf80470ebe1a543468af500a210042058e5288b7085c16d8a11131227447268a852646250c4a387331c161eec1bc8c7e833f067c560440195be17349d6419f808e1d84027932f0d2a1d7c56f8aeb0b9a3e142ca866c81db165467240af8ae6067c0768158808f2bac22d932f0d1a2bd45848401155e1b8405793030c7a3e1402385931cde44b456885310ba215cc9d6445d926a24dc70588cf1a4e0b5c8614047960a1bbc5298a1113a21dbc49b8c1f119e117451b8d811c4a011a22ecb05116a2b0418d876725cd116e997868d260610043308b0516122bd45578a5315be2bac6e7808a88170d1c23b44018d2a4cba194c68d136506ce326856d013e25dc32881b3065224cc49c88830f76102a0d9c64d031a159419489331106027c328876b0ada15a458284010d1a06cc04f868d0ece10f473293bb232623ec22d85911fbe283c74e9301250d116e354809e88032bd49dc8400887b1a34319440b8ece013c1f98401217622ca200ca531f0a2abc8728a3686531d9c580418d831a100419488cb0cb110060c68937119e1962194c18d15c215a45538a4b0d0e1944279856d145e0124441846907e632bc3b5856512a619343b786af0fae18e20c6c6510c9a15942b685690dea06346678a391456360446588c91ca2307c51b865d0ee6033c1b287b70eca0ca20c6c5650ad215b432686510dea116c2008a5515861734024818d1ca232bc32e85ed019e0d0c3db831706ca082c866892d126e2f14467878f0bf60e7c22e8ce31de10636465893312820632200c5650ad215b432686510dea116c29e84f30b9a2fdc46588c9118e39444418c1f10b22f143b9876f01160a3c35b86fd0a221004282878b0d0e102c37586ed10de21dc21e46fd86ca00b42c38585030e0f7437e89f910e51bf627991870cba033c3db89e9147e018c02486871126119c262848a8deb2e145518a291a9a232c4648e51183e461c32e877314be1b6e067864888b71b6c515947f1586291c635868708b51b6e282851f113a2f4c7288bc5119224cc6f0818d8ee61dbc1478e250b9a36044ea898d03191966328864d0ada15a46f08ae11c5e2a9a328caeb1e7a2bac2b68565157619445338b590eca1c0c027465195da194457586b115ce19343b58765009e196448846a986861a3471546518aca2aec326876b0ada15a43b789331ca21944575876315b21414631883516b219663cd8f3522091946326876f126a382c576853d104229343438d408c9b))) (q (q (ReplayFast.packedGroup 6 0x281433d8687141227d40f5d4411a8e135c4fe86a913f216a40f59112864b0f5c1b68324895b1b1425690f08a0314044f4451d8d56195a280c76523fe27c2256c6f70ec61ab42568dbb200d135634284d5138513763a084d59762413224dc5990aed0f3e2cf8576864b1d944f843198a3a28643488a1500aa015c03c807b00fa014c26a89090cc20c64a3c8caf120a0f3c28043198a3a28643488a1500aa015c03c807b00fa014c26a89090cc2029405080a7063208ac1328caf120a1d7489e8a1c8633147450c869513ea1a4450a86610142029c18c8823195e2e4448284670852137218cc51d14321a543488a1500aa015c03c807b00fa014c26a89090cc202940508265209a0c9410585bd06310f3e05280a722790c961b286610d2a27d4105849b13da1a4450a80a50142028c2de8317068e1d3c4f085c311121fec3dd8149064a0f3a2e1c9f522960fcc201853713f116f64fa820b0936029405080a3014e033c2de914b08ce100c310842913f2197c09c86e913c21c5c5dd814a8b7b033c05080a3110222245e987fb0296278407c89f9080616f224dc0a50142028c0538d2b1de20d0c5be8365073e073c24d842908ce22243dd83ce8a3b015402b807900f601f402984d51212198405280a10dbe248c6178bc928f20994826822b0416176c50a85c30a3a0c6236fc05500ae01e403d807d00a613548b189088b870d942e145db8cc2028405386f70d26197c86389f48b872c5c62a83d68b7b148c28285778ec6280228ec51d019e198405080a3014e1d1448e8923124a319c5e98e0b18be052c4f080f913f246ec4fa86931cb2285228ec6610c421d144918bc922961a4c50a86b10a031d7450e44dd914a448226ac68d0d1e27d43458661142a286405280a1014e1d144918e0b185e2f24826846904160fcc65b86388937197c37f833c890f2b9476c8ad68887110c2d285a30f99110e3b9876f07021aec3e64419978a47d21f6c433180d0f866368cf687bf181456643bfa85e268a1cac82915b90bce6b4891285c71a2423242cb87be0f82163c5a518490a0e30482f30fb109c63d787c910061e9c1ee8d8a84d345b494d833a834b38045b09260823b0a740d28076816f012c3cd8271295602dc2b490351b2e31e407382b1060a060415d93eb1bea0eac0f28a3a816f09c4a55879b00963cbc14182952806198434a93eb05620c14134811d03ca033c2de874d016d0a0e1388f2f2956012c1418695060a3d4c1349395057604740b19397019e4fac1b2834706290a0e1388f2f2956012c14182b1060a3d4c6fa82bb02c625044a293eb1ca23344467857502dd0a0e1388f2f2956012ca2081ef03d21d9400d920c83d307a49ec42718f36012c04f87670d2a510481a829524e609c413bc763003509c61388767009e07b4a5f893f128e307c3dd84b106da50f2138ca3d28662a2c56b878d021a250401b884b15ca346c03542698562027c5708b0d0b3e2c345d38cf1009d093e43886f3075a38ea112c6bb11ba467a10ac2f90d624a4c3b7420d8ede1cb449688310b0e1ac43b7892d178a24cc728878b0f1e230c37681b9163e21b4106849b07fa122a106d4570a4a02d483840b7932a296457d8b0d15ca2c0c808862d0a0a18144a0893f1286393c7288d770fba030442c8e0b28e232647e385250b0e161480a821507c6131405b8c8c83030c1447480ad0b9a0fbc17c8adc823b3d4c7978c811bb252ac103893f183e2504728852128fa2b1c55c808b157902b657085cd15d902563b2852c8097012c04a879b00e502560c080ad00961a6c106801b044a1d9c5848a6d012a2b041be811d126624b45e2828312b628ba08ec37d09b902561038ab7159228b41be90cd126620fc08e8094844b006c02792f3049e4dd2106c763015a012c3b2804f25e64adc97e91ff14ca167c2ec8ba6812b394406e8283012a1492056c1811a8e012c34d8295015a006c106809f0ece089402781ed1c0225044a3884b0f7609a4138944b151509c61b68df107a109a651c8a871a362b4a106c0ad0d36012c14a81811a8e083411285771609089634d8856841b02b41068adf0bb22b42106c0ad0096060434d8295084625046688a85158228dc8d98ad0815b1a6c02582950302351c05684d70ec61ccc07f92b329563cbc103925f1e1d02b63b281810096127c34d86350c66089411180ad0832027c6a3804f04d2083413886ad0c161344243856913f63cbc5d342718dd227ec48840ad813e0fb43b2804f015a09a435686e9058e0b24778820d03da52fc4a0893f128e0db4488884b183e1eec6548df90bb64a32134c04f013e09a405882711de208341b682771bf22b0c5708047109109de1b6827714a21c4c375891084ef0b6c86c911d116102b638380ac83034b0c0c0816500961c240e182771c2608ac3b2804f25e647fc1b68a3f14b60b6c4ce8c591ce509de025870903861ba43b2804f25e6093e1b687248303012c38481c302ca1d9428e404b8ec2012a0b7cd3f07e617ec7b490fc81df2514467894119a2394469f8c3b1f0630dc5a28f6d190d01ce34d8c0c809714b43af869b0ec21d7402792c30dbe355c1ca804b1a5618dc31a83f30632033c3bc87510ad2081c9aa89411ca2212c2918e4a80971a6c36f8d5700e6012c20886330d5e1a6c3b0875d0036013c9618d470ef2) (ReplayFast.packedGroup 6 0x26f431e849b135a0d0c63c8325182a15a410589b916e226d224dc851080f00f41f0c03b1ab10b364778851104a00144de8009000e18f401e803900760b344d489a504c6082c1928d5913590c966cb8343182a2f2a166c8ef10a223b462f82cd137223440048007000a26f401c803b20a6450c4d042cd904a00240038005137a00f401c8c130d2e27546aa89a480ab00e401d81e500a900264ec89a50ce6001c01e8039007e1d144918c2f179223ac1328009192e192c16689d513a2272437486c50e561cbc34c89b509ce119a06ac56318dd002601e803f0cd64e3a003c0071ffa1e62003c009000e272401e8039007e101c64b88ef104a0aa2004c007139200f401f89a9001227544e289d101aa101c64b40d58022277400289bd0c7a00f401d88e711de23ac60f885112861d944d88f0f1a6630c419785c9138219344d687911985002600389c9007a0be43758c9313ba23ac3b089431c0226c2003c0070011003e3b389c0801302140044007934a00f401f800713ba00443b089d513621bac3378dd51c01001e00389c50b2600144de863d0b3216a44e089b90636035400789a0800f271400289bd0c7a001c4e0809f063615944d0800f0e962562007c005137a159401e803b198626b41d5832d1096218c85d80098e662742003c5cd00121a5c34d800713a900262e68005137a1c444d089d10eca4c144d840078f7a26d2002c3e1000a276433989a4800b00fc19289c10a1600ec2ec854f19a225044558859183e020c0048007000a25244e28dd913aa00444ee85990b0a161c24d8ec50ee61af435d8187001d126e19289c10a1600ec01f85d90a9e33444a089c51bb2275400889dd1156216460f894907ad12064e484078cd226921f0c3251382142c01e803b129200fc7fe89dd0bb2153c45588af183e21644758c970c961bac4e283d780a6166476287730b0a161c147849d030e23d2192c76313a10c662e8854c8553448c4d2425f8b0e0d543c7424d998a2ae20f5caed149a3d246aa414395c2004457140a19126122a03ed42d0edd01ee31b83eb16c901e60458aaa80af16c479f405380a6279202acc750291014e03c807b00aa01f4029805703d612040508a190ce6050c50e8741124e1eec1928a108287050c49288cf140a1d7c50085cd26ed050e0508a1900f201ec02a807d00a6015c0f591510901029e3ae801a814b014420540a38ae60aa2050c0a1143a1d7424d40a1814627a40a18a1500f201ec02a807d00a6015c0f584810cde029405080a7195e1bac8908901178a1e341cf83ab13da504413240a78286285403c807b00aa01f4029805703d6120433780a5014e0932051c143142a01e403d805500fa014c02b81eb090219bc05280a701460936482892a8147097c02889f50286285403c807b00aa01f4029805703d612043378caf110609344f6831901460f5c04f92d91fc6369c58c84df1ee50f5e0a18a1500f201ec02a807d00a6015c0f584810cde097c44189f525b201e403d805500fa014c02b81eb0902050c50a866f195e09344f680a304be0c6402882a8814701e403d805500fa014c02b81eb0902050c50a866f04be0c6444187f513ea0bdc05189e107ae27e48a5840727a10f5e06e87b28633220c3fa81eb0142028c9e8856d0aca278491489f884bf050c50a825f14121a6c03c807b00aa01f4029805703d61204337831904160f8448687bb06fa0f5a1f0ca15014a029c6ee871a8633050c50a807900f6015403e805300ae07ac240866f014a029c826881d195e0f8448289f10e320bce3b2801a84bf01e403d805500fa014c02b81eb090219bc05280a7042e1ac4623917d0e35093603c807b00aa01f4029805703d6120405280a1292d03d628280f4828713544f481eb02860f5c970836506da0e7c4f8801f075627b200fcd2b0f6e3bc46198203049a31749b582bf06c61d9c0cc801e828713544f4807900f6015403e805300ae07ac24080a50142218c4338caf119e050c330866914120c641798cc3041627b411b825e85e701e403d805500fa014c02b82f289af0d0c8314143910632bc3fa89e900f201ec02a807d00a6015c0f58481014a0284051904d04ca082c115823713da0d0c5be83170206033c0a189e11d722e1c9e744d580f201ec02a807d00a6015c0f5848105ee0df41eb8863195e1354484866928f11356508837d07ae218460f8863195e1dac03c807b00aa01f4029805703d612046b4820b209a19d44fa8ce70b2643d404f94aa83d701f403d807900ae014c02a81eb1225126e02a807d00ae01ec029807912250f3e08180cc863328149bb91130ba219344fe41eb86321d7450e81eb1432126c50484d5142a1b14878901907e6082c26e868913ea475c70289fd13f20f3c28b44d5814a029c34284d51386082c49186351c1632da24dc1eb14321d7450e80a5014e458c33f89231c16126c89e8a14893702940f58a19014219fc18c9163124630bc8ae826483d71d742808a1d014a01f403d807900ae014c0538055140a031450a84d703d62424358871b1206307c258808b13e21d9c50041eb8eba28742808319018a285450281eb13ea01442bb89f90816278424d84b68aef0c643ae8a1d0a0207ac4fa80c5142a28142d484b72226278446487110afe27f20f5c0c503d6281226bc75d143a140418c80c5142a)) (q (ReplayFast.packedGroup 6 0x65e0028053032d084e029821280df014c002806e821f0014029810e8cbf00140298ec085a7001402982d283eb001402981f48c97014c00290f8809b0014029804c8c43001402993188bb7014c00292b88b87014c86445bd80a6001447e428980a60014144457b800a46fa2bbc053000a44e22b1c05311c91536002805317a90e1e02983868a27014c0028f5c8a03014c0028da883130014029818889bb001428944d580a600148b244cf800a4142019c00500a600ca036c00500a601b224fc053217d126e029910a8903014c3ce4465800a014c8614407800a41a21fcc0050fd10f86002805320850f2e02980051f41045e0028053022d0dce00287a286bf00143d3434b800a1e7a19cc00500a62c7a197c00500a61f52195c053000a1f42192c00500a61ec218cc00500a61f2a044c00500a60222173c0530f5d0b8e02987cc80c7014c03142cd80a61f2215ec0530f8d0ae60298cf485530014643428580a615ea136c053164508360b18a2282831a5c3718c04822b10cc5b640db80a600144ba8a6314922b5c39d8a7a8177014c0028a691502508c4c08a4f24762bea041c98b0edd0206a2f8fef149d01fe19e88b7067101565728afb158e14140478bd8807f22cc5698d5f15d900f6029800510aa0bb45968f09076234648f083b9099e045c04480bb105e09b201cca490d0a2b4a007c35706be061c45d400780a600142cf85050d620832002c00713b22fc40028407135900164e2800713b2001402a89a0800b001c4ec8083137a269400289cd007a00e401f800f167e26d43448d49010201fa041c00713b227148a282a88103248c1058c2f1792355417189d507e60fe203fc00713b200f401c8689196a3522007c00f000e276401e80391392458c33f8923185e449413189a904161f02007c9a5000e27645f7800713b2003c34289d50d1226d44dc8005139a221c44b91d713a100ee37d91ae801f26e400389d9232a001c4ec8741137200144e6803d007224744918c1f185e098c105800f135244946aa89d5179a277492289c4801f003c4d88039007a248c61782630416246c5e28bc9000a27344dc800713b200fc6aa83a513aa1e343749075136a0b8c20189c9293a1a2c03d400f80a6003c4d68039007a248c617826304160994142892518be246c5e2891d183e14f44dc800713b2020c03f803b1292020448b89a1028e052406d80cf24a227747f583cb079a1e3c3b88c25219a12a408a4081800a273401e8039073e0eec1de80171aaa11344ea86fb24620ae2007c03d12362cc41f04007938a003c4438007055226f2007c7f1001e26d400389bd000a273401e803b010226b44e28141134251044d482e50656213c40282a9807600fc18c4141807200ec7f540818fe200144e6800f136a00e401d89c5010226a4a208feb1341020604089b90fe2003c4da8005139a00ec1a5898f134102063f88005139a003c4da8695007200ec23082cd1341003e00389bd001e115401d803f134a1a1c4e285d1175e3dfa007c053000e26f400289cd13aa271400889dd0106020401d8949007e17442a688ab19a2307c46589411fb234bc00789c9018a39044d484390f89003e60f801113ba00144e68003001e26a2003c005139a00e401d803f000e27240a09035136a0aa44d089a50d020af44dc840308ca22243fd82cd9fd6271215ec2a91342269400289cd028240d44da800713921a0401e80390aca31ec4ea8d550f562712154c005139a050481a89b5000e272401e80390076155c6cb89ad13520b944d28681042e258a0a0c141222e00144e682a9028200444ea89c5000e272400289cd007a00e433c82bd1342155c4d689a525322d846aa42bd828227142e6801113aa001c4e48817134905064ee800913aa269400389c9000a27340a08681055325dc4da4141800e272400289cd018a26a415489c11e6e1d8c0a042a9938a001c4e48005139a00f401c803b0b3217346739437126624dc4d68caf119e155c4d08d47134a3c5489184e70d0236244da40098e161e6a003c9c5000e00241a189a9000a27342ab89a1134a1a3446b89b5007200ec7f587f30fee307c25e89d500222774007cce723fe1664007804e8013271400489c1135a00ec15485cd286e26a2154c007134a00144e6800313aa0b6c1a389a1007a00ec1d5832d1096218c84089c4801326b400289cd007a00ec15480090ece2542154c9a900d747fc0354009800609da003c005139a00f401d8ef9136a271400389c10ece26c415489a90006275415e89ad065e21345e480091efd0af600289cd055226a4001868d182e001c4e08c0f0ec606cc84c42a9800a27343468c17000e27043b389b1138a237c4d089b901ba0b9c3af89dd0b520dca003c005139a271434688df1342305c4dc8ef9136a00e401d80070552229c3fd8009228626a2004c00500122732154c005139a461c4d480098006275434389a4800f00144e689c51df226d493c868d007200fc00384651efe0fcc4ea843d008a1c747ee8da2800f00144e6868d138a237c4d08039007622243fd8fea800b0aa42408005137a002400382a900e626d433a89a485530024003863d007a00fc154860513a2272424f82cd0c961bac4ea8697057a1d42154c03d007247ac4778825059a27241548009135247ac16689c911ce319c4778007000a) (ReplayFast.packedGroup 6 0x319c5e98c6d00650f3e5259161079e217a244c98f145e1a5479785150e7a1d4c24481430ec2292c0278bdf257a3c3a244cf2f040e52ac3cd89ab049912165178ac91e5e14548378cd111963d0ca558d4c879f2f1444387931d8e43f214bd12d10ca39aa0dec565225a326c2e241539c061e320a4cfa5127630aa054d3bb0c6612240548bfb0dc902a63198489090a1b3c86d40a382ca01440518100801302a44bc815315ca292c0a4800915c21a5c56c81bd052e000c532852f07e60b4453e84610aae2ae45a58ac885a348f43a7878d04561ba46d1429780122b8434b81491496054c5728add05a20a5c38888df14ca0d1428d42d180122b8434b81491496054c572877d08c2146c532429782a62b940a4800915c21a5c56c81bd1592324449f8c1f1282334479794ab040e339c3e292c314c906f61cf802f068a118446f8ab906762b24081906f0afe22aa004c153001202a20a4ca4b145e054c57280a915b21e6c0f28697096e144c00186a914ca14bc55382d1082a012409586af0d8a1b8c38e8b290ed2195c49982470fea03c40ba83cf029104ae34b86a9000640644ab84ad0ed204ac43b8247111e1f642c6911a8257000c80c8957044e0a7414b812b077a06f2095c69702561f647424513896e28bc28988888a3725e453e802f046e1d3a289cadd0152054c3cd869715b207942898a7d1496146c425935b10f9146e0a98ae510c642ec43e451395ba292c39e89790686330c60b8ca72372398c5648f2f0206012433a8433029213543f844b7945e2b640a994ab02a61f24572439391422f7a168ca2f14fa00bc4bc82e50d422b242b2905d0e89054e0a98761009e1cf40a18a4b05a22a9c053824515b10b46008804b072643d20a9cad90e7a050c53282d11496029c0a98aa71b1a24343dd91010b11054e00881530095029e00880a685a3004405384b715ba3cbc56c80110e7a050c525878b1286382c6c68aa70096134c1688d46896f3cbc5648a6515b2004439e81430dd6292c16d87970cde444453e8aa70096059438140a98a2612dc56e85c7015228bc28987a50a362b8434b80a915ca1d44517864d15b21f262e7887c8a3712dc56e851307561bac3c68941109635dc28d8a4a896f02a45178513096e1e963e48ac8896f3d0c56c868d18262ae40398aa7015228bc57294ab13c629940628ae1096e292a054c0a911322b72054d055154e292c28983ab063a25e433a82370b8e2b943a78a651816365c09c869701522b822e3c63d0e7a050c44585898ec2013a289cf4514fa144c2e3818d18f216222e3ca7d0a26225c2c4834324f2171c56c458991421622289c6971ec644145178a6515b21a5c3a88a4b0e7a25e44f18ab91cc6304c5648f2f0a261f7c594451386fa07946d685af0b5a24cc4968937107e33445e288cf22ce1e94461821f244a144c19c4899972a15b46514897971e012a445c2ed07622832444c08510fb228402742b78ec216220fec1fb03fa0ada43dc32f103208f243bd4b10c6912b634584ac87eb0fd429c479d8f3a0ae2439d0751c862e0434986f91685046e0f28feb0236052a438c69b1bcd21be7d4829a90db2c0c5749305146921a62e485911e5d219e2b281e090cb53048aa485790f60cba2adc55b16fa30cc2ae81d317e5214609691b8909f024462e8db4908f52e48aa41459cd644b4067814522a91df62b983470ef9208675c80a48917208424547858ade00443c2918a908b17bc66041538022134c0a98d46908708dc3fb45c180ea1702420c79b220a03fa414c09b012e513a09fcadb027e2a02412c30f0a71083652d820d14c5054e0a984d28cf7209433d89b6904b29543348afe904321b419c44ff88963eaa0cdd3e31bee066c27f480190022aa2402caa9149a1a1c57648018cea2ba23fdca2514ee3fb452047f7a53235ec8ed47eb866a0332314c0f90682159c31447e99a66290a3eccb9d0df6308c00b47d78ae214ea3eac01b160d1f468798dbe8f9b00043b747b3867a0cec11587b28087010c5b347cb806a49fc15c416f919e05ba3d7c10d0f5d1f260b18ad88143216460f94ab0ede1dcc2c385850d721adc0c383e3098a018c05047c786be0cba3e2cdab15b90f7e1ef8ace8f670e7c70747b1800e2bca26dcb731662136a1a5c34b05711ebe1d588f28f4f2bdc0088afa8eff0cac15c40a98dd61e9c52482370efe02a43c647a78f4e1bac11b8e91224e37fc4a0884b1aee146a3d3ca4b148a2d4c523444394a20be4527405380a6110a138c05311e90016002805304e103ce002805301e503be00280ee84f70014029827a8dfb001402986fc86bb014c1ae47a3800a014c91644ed800a014c276445d800a014c22e479f80a6001467e479d80a60014743479180a6001472d4253800a014c129474f800a014c644474d80a6001459d473b800a014c39d474b80a6001449e42fb800a014c17d4745800a014c4ef406180a601821b5c05306d51cbe029929e87f7014c00283fa83b700140ed4431800a014c2184459800a014c22c472d800a014c4ed44c380a600142614725800a014c43e471b800a014c8d34717800a014c4df4713800a014c72f4709800a014c91d44f9800a014c27c46a180a60014350421b80a6086a383c00500a645a237fc05322551b7e029948a8d87001468e46ad80a63fda34cc0530d85))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c11b804315f629cc29589c70d3a05fc55a4115853e1782057cd05068e2a2c0578b0d010a2a8452c8a7305ca2bc40a788430fee2c0c8ae8b08815f010ca198b9313dd010e5c9824300860544581869f022a03fc51e8ad715e202bc963804f25a23c3c1ff894702061eec8748343194e46e20a8c151022a36bc0218a3d04862ad457892c70ece013c9688f0f128a251c46787bb0bfa180487482931939054608a8daf00862b5c1218ab515e24b1c0b081511a9e17f41548b0282a3058408a8daf008603fc51e8ad704862ad4057815110820d0c653829314b246e40248103033d05460b08af1022a054451e411580862b5c12180af067e2a2c7b184610f362b1c08a89ab0a5e021427083f31542091c3b3944d02c252ac1f58d3f1f6e22743748bc512b5045602191cb158e2b5c1218ab515e24b1c581809f277a335483d8161295622ac66883a5075e0eb408a885911960ce42c387ff0b06484a19fc3ab079e0cfc52c43cf815e2bc40218ad704862ad4605877d0f36472c0018cd516050cfe18e80af15e2010c1218a7305ca0cfc5818ca309c21e6c297822b0db21fdc4148ae508ea243c2b9863112d50cfe53982e508d22bc2154c8cb118e33445e28ed91b62256a057c04304861a5c3468b991619010e1548465000602bc51e8a730d2e2bc402181590aca039c4c987d882b30f3c5634043855202bc51e8465000629cc57880b307de010c56394ab19a5010e1548465015e1a5c5ce856501ce30243ec844b025e0f040958e9d067e1b8c0788042815f0aa4232800314e6090c028869715e215b42ab8c7b151614bc17283f3015e02cc1f792990fee50dc4a0822b020620fc6d186fb0e3a40645dc820b158e0c0c0ac8b6a815f155c194856d0d2e2e7400180510f023024a1a842f015e5132232ca5905521a5c5788b0308ca1c4446f8a73068a2a2c17284699086435a232ca3d1b5e07bc80b82a90d2e2bc41218ab514b22c0c33a80b308ca1594661815194e6054414a446585521a5c57883ef016629641218ab500922b1ca5585051a9a27cc4658a7309ae0d0c6ad41ef81ce159404f81ee8553090c55a8b0d055211945788b03013e52ac1f787bc88cb11942b681e088cb2c341218ab514b21a1c5788c9d147a01242328e0b17923c1c234842907e63edc21e86e9229d11964668243156a2c34154901708bb2bc4a5583ef1b010aa62b28b0d04862ad4578879b172a404452c8245052b2e4c55042438d36090c2b48de70096090c34d8d8715e20a540b28343147a29cc1548ac7186a0fcc20c94ab07de227a20cc69b11ae027a154c2430ad221c214ac2430ad22a2ca1980e7258629cc1728a5915e2090c0428aa10ece002442189151605090e14a84650006117420c8611258e2bc45458a7305ca2b1c56b899518a2021412182a888cb012c22ec6a90529106614a86a908320d0c5398165147a2b5c5638af1258e46b40428243848652aa20cc29502ca28f456b869b134e1d4c563879b15e24b1c0018a73235a52ac1e7c7671cda013a14ac41902ca28f456b869b15e24b1c6d7845d0ade027c563820717160f3c4f988cb14e6394414a8e271a7d11769638af10832059451e8ad70d36330c5398de7013e2b1c1e791ac88332c0c54580ff0aea4b0c52c852b14e608dc1728af10fee2b9404f86310dc638121e7c59321ea52aa15fc2bf29310e8e23e853a8153106c2b780a88697035c06f834a872f26642e887a915a10ade02483a3056e046a1c9cd411a522912056cee7015a1bac6914375819e44ba17cc2e310710ade3f6832e84ab19fc10b8be0849b2284549419786fe33a4497416181662b62091d4410245050e35885f881672284027808501662b840178ab9028628bc1a388208287002456d873d0166050c5728ae1018a2b74450804f149625e498292f9049e05262e785d50bae16b42d7877e816700bc55c8a4b00122b6c3858f4315ca0be456e879b0d8e3dec5328adf0eca2a9c279805100122b6c7a18ae505f22b7435889eb005e2ae45258979009e02cc5648f2f1b9a05243768161024628bc22e84650936231c20c832a8247048c09c416184aa3a9484640b389e6002456d86b113d6292c4bc856502c228bc02480b3183e1dbc1ba91030b2616b415e81490a620fcc234887f11062f1448291f51a52057637683388167012427988811192240c2338d2904aa3e9421484cd02ba1192019c2db0f563c8a017cadf0eba2b9428a94ab006629f40048adb149625e4017873b14ca065c0598add0c0a19a458d874b15be0db4399419795ca1454a55800915b62b8405b88b5154d05be36d877280671454019816f15ca065c51794ab0f9108c60c68396832f002456d8557068a237c56e82f915c21a74080416f80660adc3b080190ec2013c008873d028628bc525800915b60e948b0885f178a05bc5538de320022b720b7c40312dd00ce5648f2f00662a9c7a1800915b6100c28a8ae5295635945a5895315ba26ac532410f9ca233440b740339e5e2b240048adb12f200cc56e810f15ca158c1c98c90821f2b7439e81430dd60044525800915b619a44bc810f14ca1d841a184c11eaa1eca087c6eb2042043c0cb403395923cbc28a820700122b6c525873d0d2a263c51784890686299412684850462085c2d394ab0206050c4f583cf073e0cfc1158d0f103a) (q (ReplayFast.packedGroup 6 0x307c42c8e0b0a3e14847e39201201a034c129406192fa26146d9896c80871d8400a4033a20a103a00ac0330086030400a85c9164e4b1a019c0c1002a00cc4bb91ca808700540738a3d0aea2bc40308033018226ac539863d0d3a2b1c0218afb021e2b5c8ff8aa10ece0584a55806e821f0184060801523ae2c22037c455011a01bc4ad88c309ee336483e872481cf2bc40308033018226ac5398ac702b20584a5583ef19a503060198ac7013e0584282801500c21a740218afb15e252ac1f780c115ae043c539808d01ce019c6488103073e30cca19410f80662b1c0608ad7013e2bc41f794ab02c214140218afb1606181400a80610d3a0bdc52c93450cd22f641fe810f1a4202340738a8b00ce32441a28c38821f2b1c4ca8a3d0582037489a889d16da2dcc443843724da130a060c0c105ee1782060c0150ad2018434e8a7319861c440f74061802a00cc563804315f62c340308af102162c0c04f862d0302198c0b094ab1282296405b93451c9e0304307410b8f3640d2030c03300c21d9c00a80b725e5041e3b380b70315039e4a288cf128200540198ac700de17f42ba909d147902364558cd117a6250469f852107fa1cb2037c941021e2512030c6cd15ae01840b08f0f12b60bcc5504061961a010c4a0894319a2382c24380610dda12fc52c89e71ee901860218afb00662b1c56b81611282394407391cb0d9a023466884870852250c7058e4f161a00544ca806f057a1ad40308b030d2a34347508a5880df010c57d8033158e2b5c0b089411ca2039c8e586cd011a334424389431c16393c586801508aa21e403786b500c210ec1fe860713ce188a030cb0d132a4fdc03085ca81cf10142ce8d3e811b24fc42c89411ca2168429081850b0d01be43c8ad702c2250466889d70206121c4a387bb12861b3401991cb161a2b1c0218afb132a0ae40468a3d00de2a2ca198111022615ec1698b891a420e1c1e8408d85723944185810705a60ce42bd86ef075a1f740fe871b0a4604f41ea406f9c9e00cc586801508aa2b1c0218afb068a01bc581843b28820ff4303934513ce189a037cb0d27ee198c3d9405581b2230c19c401580de00541a2805100aa02342b681271f822c647f1833d27b62fca046cb09202e010c0198ac7011e2ad457d8ad70d9a52ac6b28453160610a44b340558086023200ac033158e405c0b085050086005403780550086185c046cafb00662ad480b808d02c1015680b8ab500662c0c037804315f6199c1a186051796082ca558054811b039c586406f94b22a2c0218033158e023c046876700de0582073c0e7158d0236085808d1516013c0218afb042e2ad43408033158e023c1b3899f216220ec5848863166244047398b0d04561eb2085d0d714e6023401989ab161a2ad4563804315f61604073d4ab02f61172046ca8b0066027c0b08043158e023c037cbb915e100ce046803300de15bc073408d806601bc55a808d0aca039a046c0331516010c57d808d160618140378a3d15ae514c52c403395e2042c56b81470aca00cc34e8cc30bc1051e0a3901707dd051e0378a3d02162b5c6d7808d028e05443c74147928225143fa88cf1d860512085c08d1606010c57d81470ade2ad433385d10c0a38dc29e869f00de28f44ca8a5903ca199c2e8804909aa231c40d87f110fe437c7f6814b1a3e041c0858583050a01b4131414780862bec0468b0300661c2c0378a3d132a36bc52c8669049e051c0a788c7178a32440a8cb090eca4b420a7c06f147a29640468b0300862bec3348daf0ba214f44ca85fd0c02164c273814f156a1a7c02484d50fe221fc0a5837521c5053e0378d4714b20234581803300862bec34e918f19860fcc9a2860e828f174446c88e1178a13544678e490866051a046c08d14b1051e30090df022b31c41958894811b01bc51e803315e2023454580430c2e2bec5398c770529023618e806f01ce159407f4033822a1594046806f1a8e157c0738b0d0086279c52c856500de28f457d8ab515e21e6c0198c7926890456586804313ce296456b808d00de28f457d89950e7a054408a877b068626bc4d380cf01222ad45a380490456355440d8823195e2f141908c5f120a392471e814702960cac08181df0e5e0ceca32839f029e1f520a8cb0915ae1d94a198a8b00de28f40278d1b109625040a7c763204d02be3018d18811b405c021808d08aa2354351856504ad023652c804315f62c0c80b824f161a05843318605202201bc51e8995015e27fc7e3808d15ae4c5421a86fd006d02be581824f161a0b6c331901111d635dc4a189050c5a457c06c8ea10e320cac3599128811b010c67c856f00de28f452c8b0d05b6405c0b08afb1606198c8088995085215642e4878b1286251c70587bb1d421c6435a93030d6612fc3b2804f25a208cc8f884f500c6226a037c15125e61d9c0218afb02a24d14539814f015e0d1423085730a2a01bc7f18b19024e3f0426f833d03a60232037c1611606198452c804315f62b5c366850b00de2ad422b8af080df010c57d899508aa1a745868cdd00de25020a8c14f160602bc1a28043063603e43e08161135e080c5c38b7d1de22b5c3668103073e142c813894119a2153c4a5869e829f02bc7c984610d221e6a08ac0431726062a057c115015e010c0a781390d3a4e520a7ca591516) (ReplayFast.packedGroup 6 0x113424b85910b1e005c1528f210bae17542d4893f183e1dbc3b99103051e244a06dc005018600bc3b187670b523c3499d893e818700142d480c3127e307c3b785cd0a0a21642c2849d0ee60a3c2c38187128a233c035861101ce00b41ee806310ea036c20440e78186250472880050a0a4b2a061c0050b9a141403585a90186039c28f83f31bea401421140e7800a001c03580c30a0a16a407386af0dc1039e2e688c30f161e3c28285a91d8a30a44968937099220c4467858703720ce43ff80e71e121484076c0b5030a05aa073c63d0b9a141453b8d810a99030e2e685050b522274728883112661dbc061877281b736041eb40c3851e161c0c38585093a1e3c3c588c304be06e4264804f0eca244a03cc5a9128224fc4a28e51183e233c0768d8100f1028600d8dc10f9901ae00380050b5201ac061802f0ece028402781ed1272307c64887bb01ce036c5408acd05da282c8608a3281cf1d9c0f6804f14ee2a941768a0b218228a206dc0050b52001c061802f014224dc467892d10a624cc728876703da013c0358403207a52fc8fa851f0a4e1ce4284836d06b20d5c0c282af02da1ffc19c40d393560212061c06b0b52173447c80c3169e2f4c72888c91266113c2fe40c3a53229da035c5a9127e307c050806b02c1028628a8773013e1d9c97189ab27b101ae2d485cd174e02840274007800a01ac003870b0a2a027c0b085cd09f602ee2d48941127e251472888cf170617f40f2827a8147339c52d40a18b5224fc03dcc1f00e71d943e640078a2a027c0b085cd0ed61cf402580b7057632cc17280070386110c42189850f61001e3b582bb05ca173428285a927d603746779135212e0b846319221113a2f4c30c828d070a2f14464800715ed01be3b2800080d71a54002876b0a2a16a4035804b135601bc1cb80db1742140c2bf876724be22ac0b0878b1d8e104a037c69500e6111c86788110cb61c74327406b92ee1a5431e8455000a1dac28a85a9072e01ac0f480b70ece036c05d862f02c2081c04586b1126630a468a845f18c61e8401480d7045901ae31e876b0a2a16a439e89ab01b602ec5d085030ece05840468413192a10a42a1900700021f346148d1518c624cc06b87a1045900ce20c809f00060832003c8c303b5001628a80050066012c019876b060a01ac0b0803315da2b9c4be806f072e001c526406f806600143b5810a80d700cc3b58515020e0012019c0050a2a00cc0358977013d01ae00280330ad21a740358a4d1b0e0d0c533834516b228c48ba87510a2a05844fd8505018624cc728883f0a4a344c1f9820b042e463c31d8ae680d729fc03582ed01cd01ae28a806b14ce26ac04f89fb149a2ba453f83ab169a2bac4248c1f0eca4ec2035c005006629fc1d5897d05ca1d3c48a8f48806700cc5758515013e27ec1cb8ba70e6500ce01981610a2a0a9c1cb8acb0e1626ac533839b00f500ce28a87671356013c004d1ff14cd00164be800514ce00245188b5900d61d9c019406b8a2a174c0b0400982761454035856d0012040453f4009800a299c4be83ab05ca14643a7874d0a82170c30c8ae915ce00140048aed14ce25f4037813b00d6028c53f8a4d07560b42035c0050012299c28a8acb072e0a9c035807b86fa25f428a816113f6174c91c827b1b8e035c1d783ab075a22ac83e86df13ad01be0028a3114ce1454037876707360582037ca67146225f4019c1f5009d001655485150ed6044400280030d1a2bb4526806f02c21d9c3cd804f181600cc518807b041630f2002c1110a2a027c0b0806f15da1a5c28289fb15d22aa44be80a11462051c1a1813d17a6307c42c8b5524f6197428f876f24fe1dcc618860d01a60a3c002413d8686145404f8161027a28c45748de515521fcc40e893f22be036452691b90206257c02480d306862ba44be880109ae214410583d9050a098a0a3caed0d2e2ba405085151462027c0b0850513f61844554897d14fe3d245268801009214fc0a3881d10922204473893f04ca476c11784cb01b20b3c178843109f1051e2828bd3183e49ec3b78773051e09c209eca31159615e43d78cc314fd028628a809f13f605844be813b0e22028417d88aa82230bdc28a8111013e2ba40b089fb15ce2aa43338605044a141428a8b2512fa20d46708bd92802227472886bd03ee2f14499915f01b249fc3e5821b049e0caa088c51513562bb4037908702c10026533800915ce1b1c526400994ce01bc0358008821f47fc02740a1872e4e92037c5810a2a01bc53380a1073628c2050c06f14ce167c2828aa9021e1dac385879b12fa293439d8a7f068a028c93c85f080df1dac385879b0b3e1414554806f1b2e154472a8ae919462b9a037c76b0e161e6c2cf8505155225f45188e5515ce2934402811115d23b9c2a8806f0f1a02841d58a7e822314142cf8e5515ce25f493c868d097a0d0c451884d126a29fc117877306fe1162087ce5515cd039e0ab804e814329345548a310e16028434684bd126a1dac3cd8751220a063432680c18ece4d42050c515013e2b64518876b0e160e6c1188a6680df25044a18e511aee382c7e3900d08b101862cf80610e16371428a85050b021dac2e6806f146a2ab452884f31b02012446588c911060284233406f8b9a167c28286eb0f7a1e2c5148a45128224fc4a18e511aee))) (q (q (ReplayFast.packedGroup 6 0x438a0a7c095029e2a0c52081590d2e2a1c3758a850eca52fc18481ed05b6473a0acc0d30146305c1a480d3012a028c6ca80fd22aa040c14b894d02b23e041b741598b26028c0698d95144a16dc53f94c903ca1fec0fc85fc81fb305c2b280fd0a6e0c3431b414f81a6028c6a3814f02a30044269414f80222a1c04a8a830dd629043378a7f01a6028c5128a77009213cc0a78151052e1cd41f68a7a82a3028c53b8011150e034c04a8a83029e0a5c53d82791bf9053e53f8011150e02540698a830b2616e40a840a9a2c20d547c54095812a126453f80a3150e351c5208a250ed6001453c814f0d1a02a453b804909e6111437486f50859053e0028a790ed629fc5438a81029e1e6c7bd409580222a2c54280c50129028e0ac80a301a61df414f81390d3a1e1415d40a381a615cc051875682b3296c54291ff0e650546a6487bc81a729e400284988147034c7be80a30801034e1a38767177d004e6738c9f0025028e0088a8b000a29e45208a7d12ca34141a38a5b14fe53242cc80a3126624b441f8bc51062004c06982171501034e1058d691509004e1be8ddf00260c1c39c82e90b0e16146e381850992034a0a7ca770cf21ac40028a79029e289452084f308ee242c72c414f800a29e409c8a410d8e296a0a5c8b912660e620a3c82d09b904f62d882bc823f249c3dd891b16620ea40d883d2822319cc11b874116660cb2013c0270056099a083cae925861df404f8aad157e2b7400285950b9a2c0c3b0801115322bfc279866c81eb3ee458140db924a233c48d8bc51c6102ce3c7934d15d6036c2cc80b281b72bac78780f501b6058207ac4232742336407a809f010e15cc1a2895881eb2bac1be93dd1b59039e17b8085009e05843b28aeb01b70df4002898901b6039c077c1e31b59039e02a87e319ce24dc4678933107e0df4069800b05d20c046a680e281b7340457e40d399ce24b4418878f075e230c1be8055065e1ffc26e858701da4884175816a81671d9c05940c38eca2bf2060d0ab0e2d02ee06c915f065501f616c84a080f31adc582406b805a00a429240618bf61ee42738d3d21f900be60e8a20803f1a3400d87cd1d4a198434680010725001e6a688b2800b00bc3858007000a16a403081610b9a2e9c027806b003e0bdc2e685a901761e3c46180d900fa23242fe903d07920cbc86687e500f101f62d4807a803f185c28285a90d2e497c17b85a90b9a2e9c027878f118603641cf801f06ca433449b8079119e1f8481e832a80f31414499892d126e394441888cf0a42161c6a68f17016a0382035c0050b5201840b085cd174e141428a806b19ce0df44968dc7178a20c446180d90b0a161c2648319100603b42e9406b8b5217345d385e480c300bc28a859a805f001c00285150b5200bc1cb806b00f2027c03086110186250403e8e510bda03040b2824081870014003802f072e01ac03c80610a2a027c10385a927421e2c83c80d30a2a027c49989371ca2233c2f68d810dd62ab40b281be80c3145404f820702c20c743b585a919663d4c03080a108aa030c46180d3126624b47288cd1174617b48c384f719ba1c92069ce470e65030e28a809f0ed616a44a0893f1ca2307c2f6821501dd03064a288cf1b022a940778a5e80fb01ac29640798182001434a868d005e0e5c28a80070ed616a4035818b0ece058403c82070c7a0c74317807d0cb21e2c4618933125a24dc5d18cd1119e13dc6c082d70e49030628a80050b52001c017839700d61dac3cd87511ec615e4025810703160584103862f06a601f4499892d126e394441888cf12aa12ac2c285870f7212941ee8185016a2242035c02f000e00143b585a900d6250449f8e51183e1dcc1b287b7019e14844aa876325c901ae01785150ed602dc035800706860e5c00280c10f1e1e2c1cf86e9003630cc7788269048e1d8c08f81610bd6123c22484e51f6e139c07a8bf681830d0c3c7877b0af20e7c60780c7186501ae0038343005e0e5c002876b0a2a16a405b8dc501824ac4035839f1562263457f81c31166295456992bb1de22f2c02484d50456082c60d40c18a2a027c1cb8007000a1dac2d48941127e320c60f816e80d74ac43c5839f0dd630cc5568acf02062f046c040618b521dac67c807906663594966402f800e1454030802f013e1dac118402f800e01843b5802f0462001c28a80050b521d8c03580a0805f00142e6802f0ece1d8c027801b000a16a4488406b8366030a030c007000a16a43b58061126624dc72888cf0182155c085859700d50306030892d178a24cc7288007000a145404f81610bda14142e680c11bb206fa060c76b01a50186003876b01820184069c79b20a5030600380050b5203040c680c30f9a1d944e9804e81871dac0f04061800a16a43b585150ee61dbc147806100961f343b292fa80c3145404f8161000a018455880050a2a027c0b085cd0a0a16a4061898d15fe22cc2f6889d17a639445e288c9093e34044618e250655030e6c088cb1ca21ef40df406b82c217b46f085cd230e376a003c515000a030c0178767009e027c069851500d60014061802f0ec61d9c027809f0d1a16a43b5801b000e51149a78528800f0014061802f0ece013c042800501b60e5c2e48515000e01ac061802f0ec6006c04f868d0ed639943b3804f1bca0ca4408841f11b6) (ReplayFast.packedGroup 6 0x472090c88f07822d8a08ec56501921b2207ec87709c220a412540f780ea1d9407b40a180ea1d9405080f78002010a050c0750d5e05540ef80650d1a10f431a841d082a047414e8227071e21dc07e8e6a80eb1d943b080150ece01d400d817902c101d600881df00ea0194028868d02aa004c0508565111e1d54604842f02420efc2f781c7039a03dc0b9896a8143077c03a868d02aa0584008801500ca13841158397026a05fa03ac1410eca2bac03a8011002a02843b78937119e24b45e2870b0c7a004c04a85cd197e3b7c461810ba07a05ba050c58100ea004400a87651e2501d63b0876700ea00541cb87651e26028203ac1410eca006c3b08015021601d20bcccbf15d505563b28aeb028216040ef8761002a004c062829f0eca17340aa842310ce24fc00091d282ab16643b28013072e1ed4568414b8bf617f4279947682831d9c0b041359266212c0098095117e476c1728dea825712e440540ff8aca1cc2009c767002503f60d4839c8027004c02140f194922a946c68ad281cf00540088af5160a2b442e58afc810f0054008867b0f4e2bcc3378a4e804706640ce8e6a8027077c00980230ed6021c0c083050f363e4c3b280e6810f008c0b081df063a1d940438aeb0b9a039e0b0800123a623242cc815480471d943b5801303be008c5f680b382c22bac2e685990ed61e6c7c993a1128a233c22d8b048047077c059802315d502ce34b8d50804705842cc81df0d2e118400980230aca03f46619155020602cc4a0893f0fea307c6738a3f14463fb452f40b38d2e330c0b085cd0b32004c07381ac8047077c34b84610026008c1a18ca72372213c18a838b0281008e00981610b9a16640d68dd30165004e3b5816103be004c032868d08c21d940e5861700460e5c27082471fba105409586af0dae1b8c078817515d61fac06685990206052c09a83650eea24cc49b8cd1119e275c3dc402383be1a343b2843f01fe008c3ec84ff223604ac12386d7054205e409a41cb8ed605843cd801b220a304c78981f880eb2bac23892811d89004e3b2816100de072c3b5817f126e233c4968933107e077c0fe869108c201d41cb8aeb10622f142cc8fcf0b320df40e9801325a62bd20bfcec50ee20df4533407583be1a442b2802300ea1bec37c911b0ca63022011c69103be305c1de83bb066205fc01140758d22204c0ef84611a8e15946098c170b7e1f6432b824702f208542108075041908560ef912d037a1704106cef5026907f60b0876515d616642e680a0839701bc3b581df0686185c4d3879b1f2630540e583970eca006c0fe810318660e7c9d4879283fb05845eb803715962b345248aa5102e2b4a0b9c95702e60d8a0fcca6d15a20df439141f7846200520fac015000a2b02030c0610b2a1ee20f7c8cb118e33445e28ed91d8e1e2a0f0ca4715862aec55185f31455077e3b081db802a07560028eaa80c316544ad8941128a394466888cf1a7e0fcc03041d3805200ac18341cb8cc21d442b784708383165456041bf809e2a7a0dcc21716be095417f81910e5d06ce19e8e0d237106c62fd8545097e13b208bc4a70d5902fe05f81168343390486f82b882c30584126419f874a133c1e687ff057a09f485240eb848e26bc61380ea807b313c176803d0016045a0b0c1611e8906361d28be30bea3c3a0b0c3a502c22b8c56c818b86da416c62140258e6a186c012418785d60d7a0c2c6c3101d05fe226891882f70cbc17a835e82e33adc20e88250c7105be19288fe82db0df43a782e5047d041668c9211020a09b20b2c6bb05790566615832b0dfd053e30282990f2102762d885170e86129c04e891c82931d0c48d8ba310b61dfa09ac16506c503fe26c849480cb1a3c6f385710ade48ac20d86371942052437186c5029e01941118205040604d41a6903925ce1d9c07f94350bd605c41b181a103a901960a781490d1e379c2b7857108363f7c65086e301f614e40329348829f1a3c65081490d8a1b8c369841b1e4e053c0ac8fdf01f611ec29c8769033a05944428331077a1bec6d14165858609ca0acc68f1bce15c42b7841b0c6e088c1a841498d1e379c2b8856f08363c9c65081590dba25fc29c80fb02920d440a741498d1e379c2b78ca102b21b7420d8f2712fe14e407d85710c6e082c1408761167205220acc68f1bce15c46a3816d0ade106c31b8ca102b2088c0b286d10d5603ec29c8065033a0c540668657066a0d3a0b6c41b0d1e3284241946f09a212ca0b2c68f083618dc1118f2719423d6c8c98539095e51bc04841598d1e379c2b8841b1e4e18dc65086771fbe05647ad919307e90566347851d194105260678beb24c503fe74d868f16c6072c6cc82c9073e1ba432d8441088e106c31b820b19421abc6f386ab0ae21c14369843f0dc63b4c0ac814910d21e5460f80ff16520a020a4c5930b762de407f828102920b9442e4159994e02442aa414f8d1e0f6c20d8f270d1e18dc65082470cee379c2b88d470aaa03ec048840d00ed052e19b89ca825b1a3c223812f025a1044a2383f0829302541d340d38c0a325c0e0887a8147168c0a540958932034c04a8a83150a2a0452080a3144a259453f92f9049e1ccc0a4930481a7028c04a80d31b2a29dc512814f14f62a0c2198a410cea01244b28a7f04f2079426a88c70fe221fc2fe935708da)) (q (ReplayFast.packedGroup 6 0x135c0f540458026013c1d280ad149a25f4573804515d219a412780ff15da3b9c16d8e011282250c4a38d771c161eec49494170e320f548f8872f097e076419540ff8022014c2b48d44808b2b9c009804f074a2934022933d14ce0d9c10b918105b62bb40088691002a305c0028aba808b03540228c151e9a1e6a07ec9af109e46e204bc09715d21cd40568a4d12fa004c02780fd15da0b6c33783a51dce38044a08943128e35dc70587bb0c8a191ca0b871907a20f5411a84bf09460dac0ec833881fb004400a80051576025c4a580531596142c2da40978026013c04b80f7808a021204bca4d15da004c02780f70d1a2b9c575875d002a0db404b40f795d633b43a940d595760014065cf4d00290326052877d28821e12056cf4d0159026e04d9100815b28c400a8005157602b457480ab2882030c09c40ad946200540028abb0c7a004c02780ad1092526c00480c388c215cc009840b01f21f0402887b71cae0e8a056ca31000a2aec2b98013009e307c8ff8a67068e102c3be875700a22b9c34e84b1116501c61a180531b8a004c027807114aa22cc55881e500920e9474783651a56082c64789411c0213046968763015901c61a18051038a01c4009804f0186291451084f303ca1bac7008945119e18042e48cfb013e123460b40c380a207140388013009e01d451486eb048901d600980c9009d01c602980510026013c5748a5115fe01c403a80c314d6071451a80c9874a4582061ca5115d2004c02783671f16489c50b8a3480eb004c0278863018632bc3fa8071155a2944574805300a207141a18a350f860794024818280e3294404a8013009e3ccc0298aff05b62ba40389101210229ac51a81070a9101c6009804f05da217c5e78bc5013e4a640b0405380a2004c0278011002a0014029869700ea2ba455f8a51130a305c064809500e20bb42c98bcf0e12282c535826b146903260028abf0aca004c0278cc3018747fc53540758022005403a80530d2e004c0278c1701860212060cbcf0e8d01d6002853d0026013c55d8a47013e2a8c4dd8675186224cc49b89390fea212c44188cf0f764d6c04a810114560124274928f056d014e0088015000a0144009804f00a62aec523809f157e2a8c55e89bb186224cc3fa883f1096267c9ad8a61012a07141a181b31456040c7f640538022005402880ab04d6014c5748a3503ca004c02790bb0b9e218c2c987f50289014e0088051015609ac009804f002a032460b807500a6218449f87470ec60584065915f018225f45268a311e1e4be41b683a501b217243899177092e44c40de40c1802634cc02740538026013c1d28c1f00a209ac2b281190026013c00a80c10ec6156c0b0812f0196014c068c5991861014e009804f0c0a042435d8c1f211a319c5d9816110aa29349d8824f06da014c2c985a5105e44b415c83f3108a189c25d90b30656059c1ad40cb95ce28cc4749304819302ac061c34300eb01d404a40c180022bd473481088157004c29640a18026013c04a82ed1d0634648148e7a81371bac21240998ec6058204bc3a5028501d6009804f063a01d409c808480eb004c02782ed0aca0ec46008c1f063a0a5c2c98011002a004c618804e80e3159429a912d029a0a5a011c599028100762b7804a8027008c00880150eca0074308800100260254575929d0281010e3b2804280471d9400e86110046010e3b0930280471d9400d8b0500461d9400e8013012a207c529402380ea030a00ec043002602541d58071128224fc4a3883f1096307c3dd81d5003a06b41728ce706fa48f47e28b9f03fe491c0b6859316d208e432f821d01820614850401d83aa004c00e8765012a2b445758163004501c6009801d0eca0e5c211402395ea1df451b401d8eca007457a876500ea2bf43b2802300ea294c038801d0022005400080131cd2025411b866926460424424893f065a3fd421140718eca008c00881f480471d8400e8765002a01d467892d515f9008600a94ab000a078455f401d8ec2076c2b2801d004210548478537019e008c3be8fdf0d2e1d843be859300e20052011c565003a105429b80130ece008c71c8f1b0bdd008e00e84150aca326c29b86e70ece1d8484780210eca025c1e0809916d607340114099812e1d9c64d87610a6e1d9400980ab004717142e0812b04e618e41878362803b01d400980231b2a007409c809b026202640e8845122ed026e2b292ac803b008c00e822104de1d9c6ca856500ea004c128809b012e11442f78558803b00743b3816100ea004c2b28765012a01dc20e80ff025618e4067863304161a5c53682e515d617341818c19274101c603a8013012a068c068401d80461d9c3b0801500ea004c6ca801d0aca1d9464d9155108e04c468888450f9e0d8c10280710d5e18d434b872080e3004c2b287650a8e0252011c01d0aca01d43b2801300464dac6b680d50a6e14d405080710b7606a4422809b04e60f141b140a180464dac3b385650ec21b22011c56500ea2dac2ae84df1b2a114200ec56500ea007406480cb01aa384200ec0230ece072400e81cd16d501d600981df02aa01d435780a101ee0194346843d0c6a107420a895701fa15940908363023a51a43808cbd0a690476050815500ea1abc07b81df0d1a18d44ab801300ca10f420a80fd02420d8c3b0876702ea) (ReplayFast.packedGroup 6 0x5846998015001205840018013009e0e5c43689470f762514467894119a216643dc8e89217628a200fc01303da39fc050401d81f215cc1a38d050816004c23e9197062e395c29d40078012004c02780070efa1d8c0b085cd0eba007c00a4007803a001c3b18f2f0eba004c02780150186007ea558ba6800f0074009804f068e000c0038015072e3c2c49f8c1f003e3ae409c809f295630c200fc0030f36462a003c01303da0254001801d009e0d1c00480110192070c958809f128225140b082071e5e394442588cf1712001c1ef85951b0223cc69d85fd0546040c06781d70aea056a00ec3470006365c07f8cec800f13bc55f4003800e029c00180070022007434687111bc61d7c00f8041801205842e68013009e1e2c4a288cf008216542998de080830184561401f8d1a004c3ae856518261de46a9401d800e00447dd8003000e0024009804f003e007438894410aae198404a8b2d128224fc4a189451ca2216470588cf072601043b1816100c2165402840619546091452340518b9a14146c09149171201ac8738aab02d215ec39740418ebe2b0455781610b2a531200ec003000e00446f180410ebe058400880090026007402740418eba001a00fc0070eba004c0278007000600440918de300121d7c0b0801d8b9a00744808bc5199500762388aaf09e61c649d693708007000c7cb800780060024009804f002a0014003801d156e0e5c09180d506da28b4569851111a61eec7c58a48803b001c04d801d00820d0c00a8005001207dc3cd8c79182a19345618763003d010600e868d0136004c00a804500a24f642c991330d1a010489640518026013c4968bc504ee3802022c013001205842cc85cd03d10076388809b003900fe00a80090b320254009804f1b2200bc8018c30806f00540028013009e4d4c393401d802a00140048013009e1e6c3a88c130c9a10aa003d441000e03546f14007802a00140018ab71ef603543cd40038012004c0278003015a05840038015295600140628ac3186224dc46791e71546510404b40078a7a000c01b8011000e1a34022801d0af1001e29e8003006e0044056820702c200242e88013009e0144561803f0b2a025400383430ef6232c72891991a7501460018037015a05840048013009e01445158d25148d01460288695006e024c6a38060812702b40b080090b2a00dc2e88a3303de3532030c0ad02c214f40018037040e00242ca86950ba214f404681ef00c23b1c2a24045802201143ab40518a7a000c01b80110026013c056816100121744a2185950296232c46488d31ca2334442c87bb1a7612ac8a480cf00a21efc20180a914890146004813f0c9251d201bc53d006e328c00881c32882000c056816100121d7400d8ac1155e165427989071eb2293a01bc003288200440e18347015a058400485d10026013c01b809503da3c3c04988f31282251421481031096233c02881d72342196c1158e7280a318042fe85950ff100de008875d28820d1c00980ad02c2006c4ad80371282040c6688b7d18663b6412492eb07860144214942927b61d2432a40ad800600242e8853d135602b43af81c30026013c00a879b000a328c55e86b117b502b63af8097800626ac022853d016e1e6c98440458012174429e8013009e1cf41a38343012a07b478782ed015e25044a289470a86286c08681131ca2212c66888cf0f76140c87e88b3144247b45c48f83045e46dc1f283690e0d000e06a8003008a14f43b18013009e1d7c981801b002a314c6f64003808a004c091853d00061d8c00d875f272101160228161002600242e8804f0eba00542cc8ba6808b048c0048013009e011404b83430c2e269c00d80ad116628841228a28815b006c00480ad149e2bdc55586f51b1902b600485d12759025e00980090ba202540b0804f146e142c6fd404582c2142c00485d10a7a000c00d8045012a4dbc00485d11f910116001801b0d1a01146b98c32808b004c1cf92eb012610a4a0e40098026013c056813b149a01140048aed012e2b2c07b8343012a05f442588631b6e032a04bc09701ef299c009810e812f01141a180950196004c02782ed149a002457682db000a3ca45e78aba801301140568a4d12fa004c0278011002a00141b68abb012e0e940048ae900a602141a180951b2a3d24176894f179e2b9c6be82d507a62d6c37881d90d761c4a004c013009e002406ac0110137031400a4097872e025c4a080131e1e013a04bc0ad0026013c022813b1596212c0be834300110116056813b0026013c04b80451596026c5768011002a02140028397018a2aec06a886c81370114009804f074a026c1cb878e8137026c5018a4d0026013c16d8ae7008a2b2c1d280ad027625044a38caf107e212c3dd899f02fa0f4453383650f6e34ac105826104562df45a3807f26d5026e0228013009e0e94526897d0c22026c57480f715da3b9c95882db0cde250c4a38e0b0f76505c38c83d123e238a4251836d0d3103de04d8ae9008a2b2c04b8013009e004400a8005072e2aec06acf0f129625044568aa88137004c027809b01ee2bb204dcc0f24f21a340228013149a02b4385879b003a1d745549355097a250a022c0450136304406a409b949a02b40228ef915520124009804f15d203fc4008aed1dce026c70081a514ce25041058caf187e)))) (q (q (q (ReplayFast.packedGroup 6 0x2bec0008b28819303249ff8b8682bb1654083874282b7148c1ae80d70af5055628286ca804b028418186150049041e2e68505123a246c49280db17a621645e2854d119e041c28f85851186457c1ee848a82a31bdc6d1414d829a1814332874312362f1449188eb123a319c14c8e9502a20cbc1f0812b043218aa0a8c6050cca1d0c48d8bc5123a340474a91f7080e0ce208ac3b90f4503763ae80dd0009041e2d3854a81bb1d8486981070e85032e55d929914f101364928c5f123a31b45e980dd0196013200bc1510192005a05ec21f10d6045405e860103ca1b7a0a9cbe311f105465c3812704564d842b0414da04a16aa0a3c02d005200ac8ee8960828b30ec4ba413f978a2cc409f94bf189e03649329223064e0cbc11c86430c8218fc0a380ae827f2f1459880d9027d050e1dc813fa3c216f2098c1310d8104e61ea8e1d07a504d60fd823c82532c5c48e8c6d18ce0cac0dc887b03e604a41c6413385a61cbc38a41318a0a4022095c2e9030d04a61bd872e8247475c535400d801a0f8c0c4412195ce19f4554411d99b229fa08cd3230af9044e1d28a94821f247448d8925124e21545e28c5f0f762acc1e883d30f1e1e3462787d3055a43bc0f281e3033e289a086cbe3020504264ad878b0b9a2b2a083c91b178a04a49a3410398063984565410181f2105c3eb40ff8d1e111c27540fd8132001207bc3b70de608ec0a940f1837e1d9400240ef8dde0572075c6b70579031e285895b118613dc8c1907d10ad02de8b693e1067502d61a09064816702d42924009a50a10542b3928523be12d406381a7033a088c0044017816e02cc00b40e98682245c0648b87024e39f407540e78ae2316a06ad49314aa1a2455840d18d260f6a065c67d228d03265c382c5122d02362ec808c803316bc00c40698e6e01a2063c5810b8903162c08768818705dc0b040c18b76058205bc5e902c102ce2f38160811b142c0464027804e084a057cb73064501fe3b5807e815b413c3cf40ab8b3e131a054cd8f0c95029e2cc9046814b45ac0df40a180520d2a04fc02d07f500e6016871a806f00e401b409ba49e013a04bd0bd007d02562c88160812719ac323408780821ca2004d3b30011000e0018efc80ff000ca4a40758006295a038c003139d014e001827480a3000c1a8404f80062bba025c003132101160018b0a8083000c3cc403f80062c3a01bc00315a900ce0018ac4805f000c538402180061a9a00fc00315f100760018b108037000c5778b0f0036173404c401b80062b142d48ba70eca06fa00cc38101dd00560018b0f15422bec7ce8a58802749547628a94802319f43bb400981d20332003c003161e2b5c963827f0a890016583800381560024009804f0006006c1a3800700223ae400a801f000a027ca558abf154630c40b0893319a23a240298ab6800f006c1a38003004225ec00387850039001e00d800300420d1c4bd80071cd20024009804f013e058401780050a0a17345c480950032039c9d0822b12822df4668810320de2b42010c0070006002400f809f02c20704001801f013e001c00d80090026013c01087111e5e3e143364021800e2abc00186a3003e027c0b0801b038600246d9801b0006041a00fc0a50037007c00180210036014c1cb800700264da49a3401b803e005400280070012004c027801b15821e6c01980370aca31e404a81ed05da35f45e782371416288201bc01f0f36000c0098015000a001c0108ac1007e0d0c0599105078e1232019c00700062bf200fc013009e00cc04a82ed000e1d7c0b080210006004400d800903da2c142e68d7d0082350c00f81af046e0a5c4638a21148a164c71740338ebe004400180131a860024003875f02c2173401080030022006c009804f1e1e25044a1894719a2382c3dd807114a603c47448b0500ea28a2010c003004200cc1a18997013e0114008804a8067008417b800900a200446ca8033006d01466a3802100a20544025405197da012a010c003000e2bf400180071cd20024009804f012605840288515000a165428280150022006c01083430366021c06381f11c1a3bc403f839f039e361c1e182a50b9a13045fe8941127e0bd47498e4f10b217dc8a4858502ce0f8c26287c68043024c01081608127001c0018013009e027c3af894b0686025401f82ed01810146010802f0ade330c330869d000e006c1a18581000639a400480130b9a13044a08d770c8e1914115842916fa3bc497581cf0bde45dc09980fc805f001c5604021800e294c04a8013009e0e84009804f012a0bb4003800300122d34424884d183e23ac01080d100290086734876b0022006c0438d82800f00bc0038003013e00843ae80368043004c0278003005e027c0b0800700120084008801529560014515836d03ca17346d6402180a2000c017809f000e1d7401040518686000c017809f000e1d74022c013009e0054a55800506da30c449c87bb008a361c34e9382808b0014009804f186224dc4678009145607941cb85fc807f0e5c00f402f807e001c0018d9500a201140088763002607b400a804f012a0bb400481610b9a21b47858759005d014601f83430eba252a022c75d0ec6011400a403f8eba014404980070006159463c80530ec600fc0b0409380061e6c029805080c32edc04c40518026013c00380090ec6) (ReplayFast.packedGroup 6 0x8c54c4007802a00443328741123a319c66680dd0cca1d0448d8bc5124623ac48e8c1f18ce18140038a7314ce01ec10f800b8376053a003c0dd0cca1d0448d8bc5124623ac6b186050532221c48e8c6d18ce1c2c0198af1043e0ce4018800b15ae001c286850f00960dca018c6650e82246c5e2892311d6358c3028299043e0cac4198339111a249c3dd891d18ce017402f837b03c60aac3608d9a801719943a0891b178a248c4758d630c0a0a6410f83390fc6249c3dd891d18da319c28a800b06f208648228eaf05ba0bac4068ce8801719943a0891b178a248c4758d630c0a0a6410f83390fc624746368c670a2a0af493e92c5012e002c0718030812f037451e853d0cca1d0448d8bc5124623ac6b1860505320ce43f1832f1662249448e8515012e1ce405c8255013e0eac3c680bf19fd027e06e8a8b21da034a04bc0dd057a319c43582e505d604ac54580ad013e2dfc24e842907d100ce38580970cca1d0448e8c6d070a309404682170065025e3328741123a307c3028c6700f6246c5e2892311d6315c0a783af0511023e35d85ad1b7d001e302886b063e0bac06e899515ae001c27b8480811b19943a0891b178a248c4758d63123a48543028c67183e01ec49387bb011a1f4c1d7925305f204e2046c6650c0a0a646b1814f01120e0441c818f184901463a18051123501ee35e87710516189203ac6650e82246c5e2892311d624740268377058d013660f908d0cca181414c92150f220f2c8ac404b81ba1814332899505d2084401891e305fe2dbc3138191022d00963a0891b178a02ec15c8381058d005600a804d004a012c03a8741123a307c0d583831c6a1d0449288cf12362f1448e807113022b9c15e85990b9a3ad48e980ef0e1a17fa006cc030b9a142c0068da080e31adc2d18dbe80db1d0c034c5d9123a246c60f8bc503560e0c3b8813701d60152026c04d002b009400a8027041d005606e802502820052033c0dd21ad015e08481030f122fdc08e4051910e2f1428585d912b62e8c27b88c302dd003600680c6809b0374012804d15f60144976892e80a3037457d800123fe05a2026c025009a083c025404d804a012c000804d0cfe47fc6f7404d8d761af43a0891d1236249c62b8c67183e31b442c91ff178a1eec0d5814705c60af415c883910121ff41be828919ce0364079839f075a166419c84bb0bba36e4264804d14820aac0f3813b22ce01440b580b70b16142c524404d842e357417f80ed0e72162a025c0dd004a0054022c0dd172500ce0c98195060d00be1d88142804b06b469a401f910e2f142858e6112b613dc91a82b502dd0046008800301ba009400f803f002201143588033005e012c0268861120624fc0388b2b04b624cc10882191c9e39440338e3d036a015a033c40700ce16cc06f81790a4a0bac1fe837280cf04f415e80ad080a035c2924057867203bc638913a809b0374012801f007e00440228033005e012c60f92010d621dbc3528c6708c631b45e9817700d2056a012c0dd004a2b1c55e8a6100222b0c55d8dd70b3247fc0a080a4804b00440128a6901ba2bec9518ae70e86209c48e807b01490096008802501ba29cc533939914dd00e60b0891c804f026400040258022006c0018024803703742f0401181ba004400d80048023059c06e801115f64a8c573803914d100460138743123a307c008870b009a009409085a90f9a041c04c40258e8624745e98c6d183e10e40128c67028e025a012c7370049013606e80270e8624740088ab50cfa023a008c0dd14e6299c52f85a90e86388c33e84030022247435d8c250e6a14242838bd3222a149c0c8806d147d009e0b380dd0246009c57d92a315ce00e64138743152e01ec48e40278e8624746368c1f17a6048c01380390872015c9c08025012e19949228ae8807303743a1891b178a24746368bd3132a2c0c5789265043e0532013c0dd0e8624746368c1f17a6048c0138b29087200048eb8039004a417c4c18ce680731d0c48e8bd323ae051460f86a50872315c48d873905d20bac01c851f0a4605d4922808c804f048c22a802701ba2bc44ca8743124a233c48e8bd31236115438587370e720b947a08a8b00ce475c59f817d147a19fc026406781ba2bc44438bc5258e2b5c03388c30f0602f204bc1730e85015e06e8743123a307c352843917a61cdc39c82e905d605dc01c866508de147a012c7350c12181c02b8024804f03743a1891d18da4e044918c2f17a62bc404b8a59268a3a5412a82ff1056361470c8e1b01be181c7a0857b004e0a1c050408d96b22cfc06e808d130505f606e87390e6e1d0c48e81771611048e06e8a7312c2299c5348e230b521d0c06d80010d7a2474491891b124a307c4758bc5119e1dcc81e83811b3e1e440918a6282f30e142d980df244105de6338bd3183e3a5443584390d4a0bac01c82fd0a45058660f91ff02d205820b9c91d1d2a1cfc48e8c1f0872319c0ee919f05720fe48fb82eb00724cfc5de416d82da1cfa046c09902e6167c046416782ce2982047c0dd18da2f4c6338afb156a023c74a80dd14b24d1441b901316e2412c1fb8e1509520a3c05041498e86246c4438bc509ee05220bac17501e629ea0bac85b0f0618820b9c6f70132194478e416d84f624720b4c765152d059e8ff820882c70374584416181ba)) (q (ReplayFast.packedGroup 6 0x2a0455e836d05da008c3a1891d008e02b2011d05b02a5003e00b803903da002c026800f130a2afc01e89850045003e00b8039009a07b4005853d0cca1d0448e89231236319c60f88eb178a2cc4666908d2172003c071803d009501360f68a9912d229d433280510e824be4088891d1246246c92988eb178a485c0a7404b94f24fa4176811480733e9c07a86650c0a002c7b08e7500721d0448e89231236319c4758bc507660a6401f816300963fe41fe80990a0a045c141817b10d5012e7d380f50cca1d0448d8bc502c62c4c1d989270f7624745e98f611c52026405d88f1026100f61b687411c2e247448d892724a616c460f8bc50f7642347878e01036a1e741e840178016005c07a8fa71e9e3d842808066802f002c879947b123a319c60f8ccd007a012c0038605123a307c04186bb0d7a2494467891b178a248c475853d21720a6402680e300ea044c00b836d021d01360418a9500ba176c276404ba546322a01ecae927aa4ca2011c743124a233c48d8bc5123a307c5e989270cca2a645748abf211a388c2d4910323ea40f46c782bd0572187430f8613067202a428f878d0e720fe415782b30401003e08b807522be2a049b382ed076239cc01e847f0209002e29e8023001e002c879947b123a319c666891b16622f1449188eb00961d6c579404b983e42340258ae915064d0c047910323ea0bb48f085d50efd012e60f908d01c6154a005d0f328f624746338ccd12362f1449188eb153229d45218a95152e039476f800a801f00e407a8e751f4e3d3c24c804b0cca181417680f70e82247448d8855178a2cc4601878d189e47d47398d1901120c6401e8105105e200c165800f21662ef2011c04d007203d473a8fa71e9e18143328741123a248c48d892718ce23ac5e287bb0532358c8fa833900c2008c747836b24fa4b12026d47b21e62474491891b124a315c4758bc5119e0184034836d009a43cca3d891d18ae248c475891b178a2494467806100aa01a66338ccd183e2a6454a8a97144e358c90a80351a02087c0f285db06560682030c00701921f02026c741184a2474491891b0b3216944758bc515d225f40268ae680ab307c013c02724a901460db8a9912d22a5c385808c80530bdc003c0070149006e71e8148800f001c02a8a6f00361a1451f401b8e82246c5e289270f76001c51f80290eca006a014c00700aa29bc7c7932b24ee4b8c3c48fca803729b4003c01b17ca001c08f809d183e0144636802907061d0c48d8c5702ea0312003c12900a201a4030811f00a2001c34790cf088e1ba432d822b01ba0b94a0d406980d21a0c53b896d01e501a609480510e82048c48e8c5718da00a404c80bc80a3015408c80d700a204841be81230d0a1d0c01b895d00d10146003806100ca035c08c837d00a2048c3418aa512da01b2028c0d70232018431e805500a22b4a06bc129023e0464030805502461a1406a8a47167e035c5104129823e046402a8120823f001c03080650232015408f80d502470df43a08c25123a246c49385a5183e31b45e287bb0706074c0da8e3d0055047e003806100ca015406a805502320df4612859915d902761be8055131a2b0c5698743013a367c1b0892f123a246c4938c570b6631b45e287830f760a240da8621075a047a08cc12302321a140a087da8233050408c412382820df43a0891d18ae31b40e9828901324d32090cb57158503ce48f80f2823f065c146832b1a26201a08cc05523fe2a7208bc3b522b1042e86780f10dd23aca083cec50ede167c55d40f1888e1a3c69b812d0ac103be8f4833922120af2015c56b00e21dfa014c029005633244b240d78a0a035a076c5e3076a1e3a075ca971c662a52071cc1f220647d40a740df8b322aea06ed2af06c1035e2cf8d7081a700fc7308f98818f04bc1de833a818b25c40798a7881732a645488a8d0622352c63440ad874a246c08f8bc507661e8a042ca9922a2290a02ac0a500aa018404280ac80ab018438580b9018e17340628f8f1ec21d0c40a8595123a246c49280db01be035c42c8bc5119e4524699903d02d61ffc02a40c58c7a0312063c0ad00c2019421f80b900661a2c2e680c70e86246c5e292990f1612643748c2310de5272042c08515d5031e030863d0e1602e4062c0bf0e8502e60a080b8817f166449288cf12362f142e6878b1186036c08540b9815a01849738085895a255c80e4061814a02140308157010a01843a1876502c602e40a040bd94da4c8c14440b9923a307c2cc871e80c339d454c8a4322a2247460f8060816f1d9408c4061a5c62a540308a9a815b001c052c08501e1002606e800881430374062408781ba021a04fc0dd0611025e06e825881270374158408b81ba0c1202fc0dd2709017606e914c8097037496d404181ba4dea01fc0dd25a100e606e899480670374020403181ba00fa011c0dd1479005606e8ab480231af40b24007800e29a401c8742800f037400a8007003a0c146598741123a307c0088b0315fe47fc045814127e1004606e8015000e00743a0891d18ce333449387bb12362f1449188eb1c1632cc18280110c0a0a646b1821f06560cbc40c802327ee2c346dc90150f1a024c09985c9258e50cc1d5812906f63f9c09a8f8b27d5008e60f84391dca1e42003c015000e2ba45358be501ba2c0c60f91ff19ce) (ReplayFast.packedGroup 6 0xfc005801b1d9e3e648eb81628037019c009c01b0026007c3a1891d183e00cc012859f0ede035402a86b7219a0a3c5e9850500d62164032805e80671d0c48e8c1f00ba004c00f8743124e1eec48d8bc5123a215460f8099267201e454d876d158227dc1d28a5307a206d41e98fcb131a067a017cbff0091007e00f800b004e018400f801b00161a2c03a86af005700cc6c9819a802700f402c801b005603543a0891d183e004a015c03d00b2006c06a87411236249c5e28b310f76012c0f6802f00fa387c3c686b91dd6177c38783d106da1d0449387bb12d247c401540658e82249c3dd891b178a15dc5218e3d05b645ec06c802a8097001c00d803d01aa1d0449288cf12362f1448e8c1f00b2012c03283650eda057c02a93b10b9a052a032c9270f76247460f8bb71d1900f602c801f007a002a02ccbe700b2017604c93aa80b3026402c801b153603543a0891d183e4ce43b6818d15d50166003800b003e006c3458075004e10fc03b80fb018214e420a8743123a307c02c822324ce372c80c4059818603342498095285e2d0c0e8944e8093140c0a4403d8142009e3458075095a02c40a8401f80d2006c00f809908e20122012c97100f5007e00d8099004a02043a0870b001618f400f40258132006c012808103da1c2c3a0891b178a300c0134025800e002c074801b01021d044928c5f12362f1448e8c1f0e160264005863d0026009465d803d022e012c02c80bf2761016649387bb12362f1448e8c1f0b32168c3b6811315ce313c01a871280971fa4526403d952a16642e68c7c805f002c31e802f1539007e48d80bf1596007c55440398b3e037a013c74112362f14598800b0c7a29fc0138a94805f2a1c013c2ed005d006e005805900ca009c01e874312362f1401c891d183e2f4c0239339158216cc00d8f0f15a24b945d185e3009500f60058059004e00e43478447283a433c27180f10dd2017201cc00b00b2019404c803902aa1d0c48e891b183e2f14036876f0d5e3ef41f980708073026400580590d1e019422390cf0cb600e407f864f0d5e010201cc00b00b202640328027007200f4342810a80fb027c90d401b80160164032802700362a72024c741123a307c024401b951e2a4496f92710035016601380030e82247460f8049004e000c04c8e7900b101ee5478577158501d68bf800680e31d0c48e8bd3183e147c3b9836d151d01b62cf8a8f09e22ada034c00100c339e4497404180221d0a013c00b00d201c40368743123a2f4c60f80830d5e009c6f9806107e60102036c06d00e301a4038800b00ca009e3a1891b178a01d40f6874312362f1448e8c1f0206009a03ad3891e1501c6439800a80d300cc00580690e86247460f80830d5e4f0434986f7200e308c395872905be13f4148860a80db002c8eb8743123a307c9e040698066002c0328743123a307c0348001275501a600386930dee456c8038c23048e110414d809108e611ac29b40618d261bdc25686c521e20afc41e846b010d017e01490cd0b3e1dbc147850524fe35bc17380630fce224c05580e080732a7401c8ac280b72f4c023827b158501663a08c212621015670b8a9c80a3337c003404d931a05b45614049a7b203ac2cc8aed09622b9a01eca47148600e62cf91a30e850096518859900bd004648e8c1f020d002e008800b1cea03d47c49151002f246c5e28d331e9d0046033800b80220144005898515322bfc2bb874280170044028800b0c22005c1d28b13131a3bec02a401792d22a743358b1300e201f41d680248023013402481ed00a2002c00b803906da1c2c308801122a2290452382ed219a04fc496403980b2005e02481ed00a2002c02d80170c221b14702803d0e8200e4491896512da25746178cd680b72a6c0248a7512d207b4028800b0d8a38140428a43007a2a3448d8b350222136c5e287370e720bbc17880af0de603642184049809a01240288a9b002f029c00b91511499005e1d2891d1236249c00b8c1f178a1eec92a8c3122be045c1d98e290952244a024c70b00a2002c308804900b21d0c008c3a506da24744938017183e1eec8669255186225c4008405980a225a454780851486167c282891d1236315c3398c251b7e2f4c5e2837f0702457c06c9265004a0c6405184a7100602cc0b5404980161b1438580510c2238143388741123a246c4928c1f178a317c8af80d924ca0c9447b804900aa495402c805b0d7d012600383190fde1b14702831d0172290c546853d0c52289c024811b152901765f194be80a30e5404c80510ce62d22028c00b0c224d340284055874a00e2028ca9b131200e2026ca991a72062c574404b960a05645604047828a25c201ec671155a1a2452840238f1a300c773400f8626001a005c00b001e03d47d386650e82246c5e280d300cd003e0078af308f22c4c3a1847913022a5c48e8927002e307c3dd8023191500e658987411c2e24744938017183e1eec011d255002338a42548270801f003c4c28a991a720db43a191c9125e246c493801700222f143dd84cf07a1003e332874112362f14302892311d624746338c1f00f63334005800f01c62b2c076814f002f0e94929400f8cca1d0448d8bc50c0a248c475891d18ce307c03d8ccd00162a44724814f070230942d78a948017005c005853d007207b40078af3152e))) (q (q (ReplayFast.packedGroup 5 0x1d0c05b891a801f01641b28025001e002c02c802b06ca003402880d50042014c35791e4801f003400e808b0b323092003c007002600940068743123600f45e283ab0045001e009802500720034005801f1f82001c1cf800f0eca0d9499783e6807b246c5e2891d183e00344b28a7f150e29e404b80db24e238f493f80ee8027004c006803d00a2002412e8dc5004203042c98dbf0d5e014a009c013001a002c049808b0b521d9403f4013801a002c0218012800f032400340098012001a02ec629000d01660af800680ab1f040034053980a001a025c8c1000d01260298006808b2e1c003403f9d6e001a01ec0f9000d00ee18a8006805300a407040338712001a015c38b000d007e1a080068027001c07c825d0b261f42006c02d000e003400580330026198403a802b0d5e1b540a080b5008200646794013800e0034009868b22fe0094019800b00561abc36a80b5008200646df4013800e0094019800b001a1c2c009874112362f1400d8009016d006e09d8039003d004e003800b0e1604ec05a86d50036004c0af8365084e05c200dc007068200240648039003500d653c91b5156d00ce005800d028200cc028870b027600d43a1891d12362f4c5e2804704f6032a01ac035001a014401d8a470ce61e1c55f403b806a002c00681410e1605740928a4d0ce62ba201ac00d00a2002c0a0803900661c2c09d874112362f1400fc01f019500ce0038a1f016900360058045001600340408025006601bc0084033804a0034040800b0e7e247460f800100e6006600385930b324a2453f83ab0219000600380810016057c1b2876500024792006c00b004a00340378040801b006422a800b06a600cc31e8787021a1d0c48e891b124a21645e28887119e042402b8789056a31c408e800d092100ce00590f328f6247448d892518ce307c5e28887119e3334019810d02120ad43c4811d09223b1447c85990a1600d40d84033800e03e412e859300e50066003870b001600ec00c86930065006601c813b21e6007c00c403b800e0d0400580f90f82057c4d783651d6e080c08080d10b2643cc612403380760ef44604015802a292200cc73f123a319c666891b178a248c4758c1f148e2af455d8abf043e093c97c808f0032053a00fc505003d00662ed8018805b058c013c765001500960a0800a803f3824016816c802f3bec00b8afe80372e6c189401180221cfa00bcefb240500565268d9f148d004e39f891d12362f4c443804702da2afc55b83111545002e00d80130016421473a8f89002e270a005c013001600540138162802b004c73a8fa7003e005433e874112362f1486a401f8026) (ReplayFast.packedGroup 4 0x247448d8bd3183e216402d8bc5008e1dcc35b86b9001e00d2003c0250006010400680070012004409280d4802300043a0891b178a247442c8c1f17a6000c0128039184a0a3c065801b0a0a2e0c900800e80130044001c001001a0094001805101aa1d0448e8c1f002a0034000800300a203543a08925119e246c5e280250012040c08480570e1a4e7a001c025000200340018741123a307c009801580321dba009c00b001a010a000c007001a00040098015002e026c34280371b3e2b0a00bc01d0002009401c800b000e005c0068013003e1cfc612891d123624941b28bd3178a233c01d81030212033c1cf86e90f1219748b6839125ad00760008011804a003400580030086004200bc3bd0095004e00f800d001601147e08127018e2d9c1cf8b3f0ac203549854001800e0034005805906ca00fc01980130002014420e80d5084e0122000c00b001a016401f836500060004612859301cd004e02a805d008a091c114400f827635bc0c88063059a224c3f280ab0051001e0078007001a04ec00a80170e7e246c4928bc5119e00740098025009a04243868bf6803b001c006800f002e1cfc48d8bc5256224745e980471246382c60f8aed1dce2aec56583ad24d600ba009c00d0e7e24744918c1f1c160dc456188bd1a81003e0058007001e)) (q (ReplayFast.packedGroup 1 0x1d940008004800f000407e4003806200060168027001605040008a3715d616647404001805a000c012804100060094003815500720004006813b0e86) (ReplayFast.packedGroup 0 0x140018001037e013c0538006800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442223 : (runProg 6 (evenMask 217) (s2442223,get4 s2442223 0) p2442223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h53 h58 h59 h63 h64 h84 h112 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442223 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z3997,Z814,Z814⟩,Z1705,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z293 7),Z3653,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1065 6),Z4070,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1847,Z2663⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,⟨(R (R Z1292 u28 28) u58 58),Z4155,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R Z2061 u112 112),(R Z2853 u127 127)⟩,⟨⟨Z633,Z3925,Z633,Z633⟩,(R u32 Z1497 32),Z2276,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,(R Z4015 u84 84),Z878,Z878⟩,Z1742,Z2560⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3710,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1920 6),(R Z2695 u84 84)⟩,⟨⟨Z504,Z3861,Z504,Z504⟩,Z1334,(R (R Z2140 u44 44) u58 58),Z2893⟩,⟨⟨(R u70 Z673 70),Z3943,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1535 32),Z2336,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,(R Z4033 u84 84),Z924,Z924⟩,Z1775,Z2607⟩,⟨⟨(R u1 Z385 1),Z3754,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1150 71),(R Z4118 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1967 7),(R Z2777 u53 53)⟩,⟨⟨Z532,Z3883,Z532,Z532⟩,Z1404,Z2185,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3961,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1583 u96 96) u127 127),(R Z2376 u112 112),Z3352⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3615,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u28 28),Z4052,(R Z973 u28 28),(R Z973 u28 28)⟩,(R Z1820 u44 44),Z2647⟩,⟨⟨Z442,Z3782,Z442,Z442⟩,⟨(R (R Z1214 u84 84) u96 96),Z4136,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u71 Z2003 71),Z2800⟩,⟨⟨Z579,Z3907,Z579,Z579⟩,(R u125 Z1458 125),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z752,Z3979,Z752,Z752⟩,(R u1 Z1650 1),(R u63 Z2399 63),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4001,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1716,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3660,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4074,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1851,Z2667⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,⟨Z1306,(R Z4160 u53 53),Z1306,Z1306⟩,(R u57 Z2074 57),(R Z2858 u127 127)⟩,⟨⟨(R u6 Z642 6),(R Z3929 u53 53),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1512,(R Z2301 u61 61),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3519,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z894 u84 84),Z4020,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1746,(R Z2566 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3716,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4105 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1925 6),(R Z2699 u84 84)⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,(R (R Z1345 u28 28) u59 59),Z2154,Z2906⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1540 32),Z2341,Z3322⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨Z942,(R Z4038 u84 84),Z942,Z942⟩,Z1784,(R Z2618 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3759,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1974 7),Z2782⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3895,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2193 u44 44) u59 59),Z3095⟩,⟨⟨(R u71 Z723 71),Z3965,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1590 32),Z2382,Z3375⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3619,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,(R Z1825 u44 44),Z2651⟩,⟨⟨Z448,Z3787,Z448,Z448⟩,⟨(R u57 Z1225 57),(R Z4141 u112 112),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2016,Z2806⟩,⟨⟨Z599,Z3911,Z599,Z599⟩,(R u32 Z1483 32),Z2257,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z766,Z3983,Z766,Z766⟩,Z1661,Z2421,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,(R Z4005 u53 53),Z854,Z854⟩,Z1722,Z2541⟩,⟨⟨(R u71 Z308 71),Z3666,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1900 u69 69),Z2678⟩,⟨⟨Z490,Z3835,Z490,Z490⟩,(R Z1316 u89 89),(R u57 Z2081 57),Z2869⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1517,(R Z2324 u105 105),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3540,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,(R Z4024 u112 112),Z902,Z902⟩,Z1752,Z2583⟩,⟨⟨Z368,Z3722,Z368,Z368⟩,⟨(R u7 Z1127 7),Z4109,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨Z521,Z3875,Z521,Z521⟩,Z1353,(R (R Z2164 u105 105) u122 122),Z2910⟩,⟨⟨(R u7 Z691 7),Z3951,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u63 Z1547 63),Z2346,Z3328⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3579,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z949 u84 84),(R Z4042 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1795,Z2630⟩,⟨⟨Z424,Z3763,Z424,Z424⟩,⟨Z1170,(R Z4127 u53 53),Z1170,Z1170⟩,(R u71 Z1988 71),Z2786⟩,⟨⟨Z560,Z3899,Z560,Z560⟩,(R (R Z1427 u84 84) u96 96),Z2201,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),(R Z3969 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u63 Z2388 63),Z3382⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3633,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1829,Z2655⟩,⟨⟨Z454,Z3810,Z454,Z454⟩,⟨(R u57 Z1232 57),(R Z4145 u112 112),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2025,(R u63 Z2823 63)⟩,⟨⟨Z609,Z3917,Z609,Z609⟩,Z1487,Z2264,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2433 u112 112) u127 127),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z4009,Z863,Z863⟩,Z1731,Z2548⟩,⟨⟨(R u71 Z312 71),Z3692,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1909 6),Z2685⟩,⟨⟨Z498,Z3854,Z498,Z498⟩,(R (R Z1320 u89 89) u122 122),Z2124,(R Z2884 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3939,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1530 u96 96),Z2332,(R (R (R Z3313 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3550,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z4028,Z913,Z913⟩,Z1768,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3737,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1951 70),Z2768⟩,⟨⟨Z526,Z3879,Z526,Z526⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2168 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z700 7),Z3957,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u63 Z1553 63),Z2361,Z3337⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3596,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,(R Z4046 u84 84),Z957,Z957⟩,Z1803,(R Z2643 u113 113)⟩,⟨⟨Z433,Z3775,Z433,Z433⟩,⟨(R u32 Z1178 32),(R Z4132 u112 112),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1997 71),Z2793⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,(R Z1451 u61 61),(R (R Z2217 u105 105) u123 123),(R Z3103 u123 123)⟩,⟨⟨(R u32 Z745 32),Z3973,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1640,(R u63 Z2394 63),Z3388⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3644,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),Z4066,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1837,Z2659⟩,⟨⟨Z463,Z3818,Z463,Z463⟩,⟨Z1274,Z4150,Z1274,Z1274⟩,Z2035,Z2838⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,(R u32 Z1492 32),(R Z2271 u112 112),(R u125 Z3186 125)⟩,⟨⟨(R u1 Z802 1),Z3993,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1698,Z2450,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3998,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1707,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z294 7),Z3654,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1067 6),Z4071,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1848,Z2664⟩,⟨⟨Z474,Z3827,Z474,Z474⟩,⟨(R (R Z1293 u28 28) u58 58),Z4156,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u57 Z2067 57),(R Z2854 u127 127)⟩,⟨⟨(R u6 Z635 6),Z3926,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1499,Z2280,Z3198⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3514,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z4016,Z880,Z880⟩,Z1743,(R Z2562 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3712,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4102,Z1105,Z1105⟩,(R u6 Z1921 6),(R Z2696 u84 84)⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,Z1336,(R (R Z2141 u44 44) u58 58),Z2896⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1536 32),Z2337,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z4034 u84 84),Z935,Z935⟩,Z1777,Z2613⟩,⟨⟨(R u1 Z386 1),Z3756,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4119,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1968 7),(R Z2778 u53 53)⟩,⟨⟨(R Z548 u28 28),Z3884,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1405,Z2188,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3962,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1584 u96 96) u127 127),(R Z2378 u112 112),Z3353⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3616,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z975 u28 28),Z4053,(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1821 u44 44),Z2648⟩,⟨⟨Z443,Z3783,Z443,Z443⟩,⟨(R (R Z1215 u84 84) u96 96),Z4137,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u71 Z2004 71),Z2801⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,(R Z1475 u89 89),Z2251,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u32 Z755 32),Z3980,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u1 Z1653 1),(R u63 Z2401 63),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z4002,Z845,Z845⟩,Z1718,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z301 71),Z3661,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4075,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1875 u5 5) u53 53),Z2674⟩,⟨⟨Z481,Z3831,Z481,Z481⟩,⟨Z1307,Z4162,Z1307,Z1307⟩,(R u57 Z2076 57),Z2859⟩,⟨⟨(R u6 Z644 6),(R Z3930 u53 53),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1513,(R Z2302 u61 61),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3521,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z4021,Z898,Z898⟩,Z1748,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3718,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),(R u125 Z2728 125)⟩,⟨⟨Z513,Z3868,Z513,Z513⟩,(R (R Z1346 u28 28) u59 59),Z2156,Z2907⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,(R u63 (R u32 Z1541 32) 63),Z2342,Z3323⟩⟩,⟨⟨⟨Z163,Z3575,Z163,Z163⟩,⟨(R Z945 u84 84),(R Z4039 u84 84),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1786,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3760,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,(R Z4124 u112 112),Z1158,Z1158⟩,(R u7 Z1976 7),Z2783⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3896,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1423 u84 84) u96 96),(R (R Z2194 u44 44) u59 59),Z3096⟩,⟨⟨(R u71 Z726 71),Z3966,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1595 32),Z2383,Z3376⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3620,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1006,Z4057,Z1006,Z1006⟩,Z1826,Z2652⟩,⟨⟨Z450,Z3789,Z450,Z450⟩,⟨(R u57 Z1226 57),(R (R Z4142 u53 53) u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2019,(R u63 Z2811 63)⟩,⟨⟨(R Z601 u5 5),Z3912,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1484 32),Z2258,Z3158⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3984,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u65 Z1670 65),(R (R Z2429 u112 112) u127 127),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,(R Z4006 u53 53),Z856,Z856⟩,Z1725,Z2542⟩,⟨⟨(R u71 Z309 71),Z3670,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1901 u69 69),Z2679⟩,⟨⟨Z493,Z3837,Z493,Z493⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2083 57),(R Z2880 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3934,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1525,Z2329,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z4025,Z903,Z903⟩,Z1754,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3724,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z4110,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨Z522,Z3876,Z522,Z522⟩,Z1354,(R Z2165 u105 105),Z2911⟩,⟨⟨(R u7 Z694 7),Z3952,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u63 Z1549 63),Z2348,Z3331⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3589,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,(R (R Z4043 u53 53) u84 84),Z952,Z952⟩,Z1798,Z2639⟩,⟨⟨Z425,Z3764,Z425,Z425⟩,⟨(R u32 Z1172 32),Z4128,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1991 71),Z2790⟩,⟨⟨Z567,Z3900,Z567,Z567⟩,Z1428,Z2203,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),(R Z3970 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2389,Z3384⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3635,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z4061,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1830,Z2656⟩,⟨⟨Z457,Z3811,Z457,Z457⟩,⟨(R u57 Z1234 57),Z4147,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2028,(R u63 Z2824 63)⟩,⟨⟨Z610,Z3918,Z610,Z610⟩,Z1488,Z2265,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1693,Z2437,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z4010,Z866,Z866⟩,Z1733,Z2551⟩,⟨⟨(R u71 Z313 71),Z3696,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),(R Z4085 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),Z2687⟩,⟨⟨Z500,Z3858,Z500,Z500⟩,(R Z1321 u122 122),Z2126,(R Z2885 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3940,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1531 u96 96),Z2333,(R (R (R Z3314 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3563,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z4029,Z916,Z916⟩,Z1769,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3742,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1144 71),(R Z4115 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1958,Z2770⟩,⟨⟨Z527,Z3880,Z527,Z527⟩,(R (R Z1371 u89 89) u123 123),(R Z2169 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z701 7),Z3958,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1571,Z2362,Z3339⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3602,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z963,Z4048,Z963,Z963⟩,Z1806,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z434,Z3776,Z434,Z434⟩,⟨(R u32 Z1181 32),Z4133,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z1999 71),Z2794⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,(R Z1452 u61 61),(R (R Z2219 u105 105) u123 123),(R Z3104 u122 122)⟩,⟨⟨Z746,Z3974,Z746,Z746⟩,(R u1 Z1644 1),Z2395,Z3390⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4067,Z1057,Z1057⟩,Z1839,Z2660⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,⟨Z1275,Z4151,Z1275,Z1275⟩,Z2043,Z2839⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,(R u32 Z1493 32),(R Z2272 u112 112),(R u125 Z3187 125)⟩,⟨⟨(R u1 Z806 1),Z3994,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1699,(R (R Z2456 u44 44) u64 64),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),(R Z3999 u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1710,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z295 7),Z3656,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),(R Z4072 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1849,Z2665⟩,⟨⟨Z477,Z3828,Z477,Z477⟩,⟨(R Z1294 u58 58),(R Z4158 u53 53),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 Z2070 57),(R Z2856 u127 127)⟩,⟨⟨(R u6 Z638 6),Z3927,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1500,(R Z2297 u61 61),Z3200⟩⟩,⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨Z889,Z4017,Z889,Z889⟩,Z1744,(R Z2563 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3713,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4103,Z1110,Z1110⟩,(R u6 Z1923 6),(R Z2697 u84 84)⟩,⟨⟨Z507,Z3863,Z507,Z507⟩,Z1339,(R Z2142 u58 58),Z2899⟩,⟨⟨(R u70 Z676 70),(R Z3945 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u63 (R u32 Z1538 32) 63),Z2339,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,(R Z4036 u84 84),Z937,Z937⟩,Z1778,(R Z2615 u59 59)⟩,⟨⟨Z391,Z3757,Z391,Z391⟩,⟨(R u71 Z1153 71),Z4120,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1971 7),Z2780⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3885,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1411,(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z720 71),(R Z3963 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1585 u96 96) u127 127),(R Z2379 u112 112),Z3372⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3617,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u28 28),Z4054,(R Z976 u28 28),(R Z976 u28 28)⟩,(R Z1823 u44 44),Z2649⟩,⟨⟨Z446,Z3784,Z446,Z446⟩,⟨(R u57 Z1220 57),Z4138,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2005,Z2803⟩,⟨⟨Z590,Z3909,Z590,Z590⟩,Z1481,Z2252,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u32 Z758 32),(R Z3981 u84 84),(R u32 Z758 32),(R u32 Z758 32)⟩,(R u1 Z1656 1),Z2404,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3486,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z4003,Z847,Z847⟩,Z1720,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z302 71),Z3663,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z4078,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,Z2675⟩,⟨⟨Z484,Z3832,Z484,Z484⟩,⟨Z1309,Z4163,Z1309,Z1309⟩,(R u57 Z2078 57),Z2862⟩,⟨⟨(R u6 Z647 6),Z3931,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1514,(R u125 Z2305 125),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3522,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z4022,Z899,Z899⟩,Z1749,Z2579⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3719,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1938 70),(R Z2749 u113 113)⟩,⟨⟨Z516,Z3873,Z516,Z516⟩,(R (R Z1347 u28 28) u59 59),Z2158,Z2908⟩,⟨⟨Z686,Z3949,Z686,Z686⟩,(R u63 (R u32 Z1543 32) 63),Z2343,Z3324⟩⟩,⟨⟨⟨Z164,Z3577,Z164,Z164⟩,⟨(R Z947 u84 84),(R (R Z4040 u84 84) u112 112),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1789,Z2626⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3761,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,(R u7 Z1977 7),Z2784⟩,⟨⟨Z556,Z3897,Z556,Z556⟩,(R Z1425 u84 84),(R (R Z2195 u44 44) u59 59),Z3097⟩,⟨⟨(R u71 Z727 71),Z3967,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1601 32),(R u63 Z2385 63),Z3378⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3629,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4058 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1827,Z2653⟩,⟨⟨Z451,Z3791,Z451,Z451⟩,⟨(R u57 Z1229 57),(R Z4143 u112 112),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2022,(R u63 Z2814 63)⟩,⟨⟨(R Z602 u5 5),Z3915,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1485 32),Z2259,Z3178⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3985,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u65 Z1673 65),(R (R Z2431 u112 112) u127 127),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z4007,Z858,Z858⟩,Z1727,Z2545⟩,⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),(R Z4082 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1902 u69 69),Z2681⟩,⟨⟨Z495,Z3840,Z495,Z495⟩,(R (R Z1318 u89 89) u122 122),Z2117,(R Z2881 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3935,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1526,Z2330,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z4026,Z905,Z905⟩,Z1760,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3733,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),Z4111,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1949 70),Z2766⟩,⟨⟨Z524,Z3877,Z524,Z524⟩,Z1356,(R (R Z2166 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z3955,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u63 Z1550 63),Z2351,Z3333⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3591,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,(R Z4044 u84 84),Z954,Z954⟩,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z428,Z3769,Z428,Z428⟩,⟨(R u32 Z1174 32),Z4129,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1993 71),Z2791⟩,⟨⟨Z569,Z3901,Z569,Z569⟩,Z1431,Z2205,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z735,Z3971,Z735,Z735⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u63 Z2390 63),Z3385⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3641,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1054 u69 69),Z4063,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1835,Z2657⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨(R u57 Z1235 57),(R Z4148 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2033,(R Z2829 u53 53)⟩,⟨⟨Z612,Z3919,Z612,Z612⟩,Z1490,Z2269,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3991,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1695,Z2439,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z4011,Z868,Z868⟩,Z1736,Z2553⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3707,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1915 6),Z2690⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,Z1322,Z2135,Z2887⟩,⟨⟨(R u70 Z668 70),Z3941,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1533 u96 96),Z2334,(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z4030,Z919,Z919⟩,Z1772,Z2594⟩,⟨⟨(R u1 Z382 1),Z3746,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1962 7),Z2771⟩,⟨⟨Z528,Z3881,Z528,Z528⟩,(R (R Z1372 u89 89) u123 123),Z2170,Z3052⟩,⟨⟨(R u7 Z703 7),Z3959,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1572,Z2372,Z3341⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z4049,Z964,Z964⟩,Z1811,(R Z2645 u123 123)⟩,⟨⟨Z437,Z3778,Z437,Z437⟩,⟨Z1186,Z4134,Z1186,Z1186⟩,(R u71 Z2000 71),Z2796⟩,⟨⟨Z577,(R Z3905 u84 84),Z577,Z577⟩,(R Z1453 u61 61),(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u32 Z749 32),Z3975,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u1 Z1647 1),(R u63 Z2396 63),Z3405⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z4068,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,Z2661⟩,⟨⟨Z468,Z3824,Z468,Z468⟩,⟨Z1277,(R Z4153 u53 53),Z1277,Z1277⟩,Z2049,Z2844⟩,⟨⟨(R Z627 u69 69),(R Z3923 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1494 32),(R Z2274 u112 112),(R u125 Z3188 125)⟩,⟨⟨(R u1 Z809 1),Z3995,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1701,(R (R Z2458 u44 44) u64 64),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),(R Z4000 u112 112),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1715,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z296 7),Z3658,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z4073,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1850,Z2666⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4159 u53 53),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u57 Z2072 57),(R Z2857 u127 127)⟩,⟨⟨(R u6 Z641 6),Z3928,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1506,(R Z2299 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3517,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z892 u84 84),Z4018,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1745,(R Z2565 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3715,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4104,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1924 6),(R Z2698 u84 84)⟩,⟨⟨Z510,Z3864,Z510,Z510⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2143 u44 44) u58 58),Z2903⟩,⟨⟨(R u70 Z677 70),(R Z3946 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1539 32),Z2340,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,(R Z4037 u84 84),Z939,Z939⟩,Z1780,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z396 65),Z3758,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4121,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1973 7),Z2781⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3886,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1417,(R Z2192 u44 44),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z3964 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1589 32),(R Z2381 u112 112),Z3373⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3618,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u28 28),(R Z4055 u112 112),(R Z977 u28 28),(R Z977 u28 28)⟩,(R Z1824 u44 44),Z2650⟩,⟨⟨Z447,Z3786,Z447,Z447⟩,⟨(R u57 Z1223 57),(R Z4140 u112 112),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2011,Z2804⟩,⟨⟨Z596,Z3910,Z596,Z596⟩,(R u32 Z1482 32),Z2253,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z761,(R Z3982 u84 84),Z761,Z761⟩,(R u1 Z1659 1),Z2419,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z4004,Z849,Z849⟩,Z1721,(R Z2511 u53 53)⟩,⟨⟨(R u71 Z303 71),Z3665,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z4079,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1890,Z2676⟩,⟨⟨Z487,Z3833,Z487,Z487⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,(R u57 Z2080 57),Z2863⟩,⟨⟨(R u6 Z648 6),Z3932,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1516,(R u125 Z2312 125),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z4023,Z900,Z900⟩,Z1751,Z2580⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3721,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1126 7),(R Z4108 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,(R Z1348 u59 59),Z2161,Z2909⟩,⟨⟨(R u7 Z688 7),Z3950,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u63 (R u32 Z1544 32) 63),Z2345,Z3327⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3578,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z948 u84 84),(R Z4041 u84 84),(R Z948 u84 84),(R Z948 u84 84)⟩,Z1794,Z2627⟩,⟨⟨Z421,Z3762,Z421,Z421⟩,⟨(R u32 Z1168 32),Z4126,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1978 7),Z2785⟩,⟨⟨Z557,Z3898,Z557,Z557⟩,(R (R Z1426 u84 84) u96 96),(R Z2196 u59 59),Z3098⟩,⟨⟨(R u71 Z729 71),Z3968,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R Z1608 u28 28) 32),Z2387,Z3380⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3632,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z4059,Z1035,Z1035⟩,Z1828,Z2654⟩,⟨⟨Z453,Z3792,Z453,Z453⟩,⟨(R u57 Z1231 57),(R Z4144 u112 112),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2023,(R u63 Z2815 63)⟩,⟨⟨Z607,Z3916,Z607,Z607⟩,Z1486,Z2263,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3986,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u65 Z1679 65),(R (R Z2432 u112 112) u127 127),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z4008,Z860,Z860⟩,Z1730,Z2547⟩,⟨⟨(R u71 Z311 71),Z3690,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,Z2684⟩,⟨⟨Z496,Z3841,Z496,Z496⟩,(R (R Z1319 u89 89) u122 122),Z2122,Z2882⟩,⟨⟨Z656,Z3936,Z656,Z656⟩,(R Z1529 u96 96),Z2331,Z3301⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨Z907,(R Z4027 u53 53),Z907,Z907⟩,Z1763,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3735,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1132,Z4113,Z1132,Z1132⟩,(R u70 Z1950 70),Z2767⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,Z1365,(R (R Z2167 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),Z3956,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u63 Z1552 63),Z2360,Z3335⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3593,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z955,(R Z4045 u84 84),Z955,Z955⟩,Z1800,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z431,Z3771,Z431,Z431⟩,⟨Z1176,Z4130,Z1176,Z1176⟩,(R u71 Z1994 71),Z2792⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,(R Z1450 u61 61),Z2214,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z739,Z3972,Z739,Z739⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u63 Z2392 63),Z3386⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3642,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1055 u69 69),Z4065,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1836,Z2658⟩,⟨⟨Z460,Z3817,Z460,Z460⟩,⟨Z1269,Z4149,Z1269,Z1269⟩,Z2034,Z2833⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,Z1491,(R Z2270 u112 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3992,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1696,Z2444,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z4012,Z876,Z876⟩,Z1741,Z2554⟩,⟨⟨Z315,Z3708,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨Z503,Z3860,Z503,Z503⟩,Z1333,(R (R Z2138 u44 44) u58 58),Z2890⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,Z2335,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,(R Z4032 u84 84),Z921,Z921⟩,Z1774,Z2601⟩,⟨⟨(R u1 Z383 1),Z3749,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1148 71),Z4117,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1965 7),(R Z2776 u53 53)⟩,⟨⟨Z529,Z3882,Z529,Z529⟩,(R (R Z1374 u89 89) u123 123),Z2181,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3960,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1582 u96 96) u127 127),Z2374,Z3351⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3614,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z972 u28 28),Z4051,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1812,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z440,Z3780,Z440,Z440⟩,⟨(R (R Z1210 u84 84) u96 96),(R Z4135 u53 53),(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u71 Z2002 71),Z2797⟩,⟨⟨Z578,(R Z3906 u84 84),Z578,Z578⟩,(R Z1454 u61 61),(R Z2221 u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u32 Z751 32),Z3976,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1649 1),(R u63 Z2398 63),Z3408⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3652,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),(R Z4069 u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1846,Z2662⟩,⟨⟨Z469,Z3825,Z469,Z469⟩,⟨(R (R Z1291 u28 28) u58 58),Z4154,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R Z2059 u112 112),Z2845⟩,⟨⟨(R Z628 u69 69),(R Z3924 u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1496 32),(R Z2275 u112 112),(R u125 Z3193 125)⟩,⟨⟨(R u1 Z811 1),Z3996,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1704,(R Z2459 u64 64),Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442223 ok2442223)
