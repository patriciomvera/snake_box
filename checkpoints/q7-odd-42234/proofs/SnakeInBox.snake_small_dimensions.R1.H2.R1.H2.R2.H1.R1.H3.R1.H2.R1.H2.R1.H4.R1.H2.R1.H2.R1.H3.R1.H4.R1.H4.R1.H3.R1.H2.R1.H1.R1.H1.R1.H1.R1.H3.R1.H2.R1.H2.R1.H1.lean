import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 138554169589866) (lf 828759099600830600) (lf 828759099600830600)) (lf 55531042021443) (lf 139103053766869)) (node (node (lf 954848893111279762) (lf 3375425) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040583343) (lf 114912455598217) (lf 57731139264549)) (node (node (lf 120407194820755) (lf 3342703) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530086) (lf 16040730831) (lf 1117020816129425608)) (node (node (lf 6644080675) (lf 125356540198966) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 119311441748119) (lf 1144045712696983726))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (lf 129205167038635) (lf 125908377247941) (lf 6376054863)) (node (node (lf 100615582834835) (lf 3457353) (lf 100615582834835) (lf 100615582834835)) (lf 92484965266054652776169490) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (lf 12416639157) (lf 14027423944) (lf 131407411962059)) (node (node (lf 29140078338083) (lf 138550948364346) (lf 29140078338083) (lf 29140078338083)) (lf 4228309039) (lf 136903762043033) (lf 206716307046456))) (node (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (lf 7315234853) (lf 113812943986883) (lf 140202699579551)) (node (node (lf 10330428900450345598996) (lf 3359063) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782372) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 2080595991) (lf 98966247473176) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 14430134467) (lf 68726792429613)) (node (node (lf 1368103) (lf 1736788) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 12765570287955625000986) (lf 139104060407996))) (node (node (node (lf 46731190542357) (lf 3375413) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 44535120453701) (lf 7181492323)) (node (node (lf 7969714099905612644488) (lf 3391845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 15906480325) (lf 1908841)) (node (node (lf 8191210140627843104918) (lf 109963242962996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855786745484361882) (lf 121510599237829) (lf 69826438324327)) (node (node (lf 12416508069) (lf 136354072559706) (lf 12416508069) (lf 12416508069)) (lf 97322144410151951708749891) (lf 990912328639266970) (lf 2081016)))) (node (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 1044936280432230536) (lf 2080894) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (lf 11879702701) (lf 119311039013001) (lf 13134568226422340206628)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 855784546461073558) (lf 14966972615) (lf 59930565173323)) (node (node (lf 87650737709102135901454371) (lf 136351656640566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 122609976631495) (lf 811091))) (node (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 1026937276964839618) (lf 8523603999)) (node (node (lf 118209782161559) (lf 3342667) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 129206375243971) (lf 1044961022799544484)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 16711622839) (lf 5704933443) (lf 1071986469458690250)) (node (node (lf 1315106069726666786) (lf 119860189937736) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 34638576148527) (lf 136903761928345) (lf 16711884985))) (node (node (node (lf 14161191059) (lf 3309861) (lf 14161191059) (lf 14161191059)) (lf 12684992683) (lf 127007486189767) (lf 1144036915530023070)) (node (node (lf 84122774184073) (lf 3490135) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608667668) (lf 7315529805) (lf 128108608643239)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 8043744303020015894674) (lf 130307900350669)) (node (node (lf 1324114368627269666) (lf 119861129461846) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1144019320927797406) (lf 122610379350227) (lf 210015244501054))) (node (node (node (lf 10182981046451145187346) (lf 3506485) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4228243495) (lf 12101532530700077023300) (lf 7181459491)) (node (node (lf 7969822190145161560200) (lf 3408231) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307581975) (lf 5436465227) (lf 66527500738633)) (node (node (lf 270367) (lf 125356405981236) (lf 270367) (lf 270367)) (lf 4094124061) (lf 990910679573217476) (lf 69826438291535)) (node (node (lf 12416508041) (lf 128658162139236) (lf 12416508041) (lf 12416508041)) (lf 15235326147) (lf 6241869901) (lf 3195139)))) (node (node (node (node (lf 17716936713) (lf 3260685) (lf 17716936713) (lf 17716936713)) (lf 58827831861283) (lf 117111478853827) (lf 1135028616763703452)) (node (node (lf 47830836387863) (lf 3195205) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 8560262138234951729288) (lf 130307766132963)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 1712209) (lf 13355929156955920744490)) (node (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (lf 1135011022429913244) (lf 972895731106496662) (lf 1859795))) (node (node (node (lf 1204243) (lf 3326231) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 56629748359235) (lf 69825364418639)) (node (node (lf 118209782210711) (lf 3260753) (lf 118209782210711) (lf 118209782210711)) (lf 12550824099) (lf 129207314800843) (lf 61029942616135)) (node (node (lf 14832345237) (lf 3539325) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 5839151123) (lf 1071985919098699946)) (node (node (lf 99517413499043) (lf 1638472) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672799) (lf 1117012018962432152) (lf 208915598770268))) (node (node (node (lf 12013756563) (lf 3309863) (lf 12013756563) (lf 12013756563)) (lf 15906250925) (lf 127008023044291) (lf 193520355475488)) (node (node (lf 119307280507017) (lf 3490139) (lf 119307280507017) (lf 119307280507017)) (lf 99517816152213) (lf 14027432139) (lf 131407143526599)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 1531274456545771588) (lf 139104127590605)) (node (node (lf 12282355879) (lf 1753174) (lf 12282355879) (lf 12282355879)) (lf 1441185969377509408) (lf 121510733439131) (lf 17114587327))) (node (node (node (lf 99516339626131) (lf 3473719) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 119310502125765) (lf 15369789603)) (node (node (lf 10404224882845128286226) (lf 3309929) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835849238) (lf 5302214727) (lf 15638257893)) (node (node (lf 270361) (lf 136351522422836) (lf 270361) (lf 270361)) (lf 4094074925) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 15637815461) (lf 139653278580836) (lf 15637815461) (lf 15637815461)) (lf 14161633475) (lf 68725718605909) (lf 3293443)))) (node (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (lf 102816082665643) (lf 125908377182403) (lf 6376087639)) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 58829979623499) (lf 130307497681061)) (node (node (lf 6241394717) (lf 3449251) (lf 6241394717) (lf 6241394717)) (lf 3825639449) (lf 1513254010252525640) (lf 131407546245291)) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (lf 4228341815) (lf 136903762043093) (lf 2039929))) (node (node (node (lf 5570207763) (lf 3490073) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 47834057990211) (lf 122610245099679)) (node (node (lf 963870386419859607) (lf 3424597) (lf 963870386419859607) (lf 963870386419859607)) (lf 33538661834789) (lf 1053962173398221003) (lf 61029808136231)) (node (node (lf 2214846491) (lf 3441023) (lf 2214846491) (lf 2214846491)) (lf 32439015923739) (lf 14698586323) (lf 59930565189677)) (node (node (lf 15369347237) (lf 119860995244116) (lf 15369347237) (lf 15369347237)) (lf 140200551866543) (lf 51133398278219) (lf 1711436585126035516))) (node (node (node (lf 29138736029715) (lf 3211569) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 1035945575462789314) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3440993) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571364) (lf 14027432133) (lf 1071984270166999206)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 119311307530389) (lf 1067481769849749676)) (node (node (lf 127005338427555) (lf 125358956118106) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 120410684874907) (lf 17047716088))) (node (node (node (lf 117108525703317) (lf 3391803) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 128107668906183) (lf 15772442819)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 7449862223) (lf 136904835899593)) (node (node (lf 10805805208) (lf 109963377180726) (lf 10805805208) (lf 10805805208)) (lf 8389107741) (lf 1540278906820018198) (lf 140203773485231)) (node (node (lf 12416589961) (lf 138553901154406) (lf 12416589961) (lf 12416589961)) (lf 46734143692867) (lf 6241820701) (lf 3449251))))) (node (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 1044936280432230564) (lf 139653681234026) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 954862087250813074) (lf 3408193) (lf 954862087250813074) (lf 954862087250813074)) (lf 8781505959783715651750) (lf 128107668906181) (lf 59930162520133)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530070) (lf 13893198023) (lf 1925227)) (node (node (lf 3422871587) (lf 126456051843126) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 122610110881991) (lf 1076488969238724782))) (node (node (node (lf 13691617436) (lf 3178773) (lf 13691617436) (lf 13691617436)) (lf 102816082649251) (lf 954875284611965122) (lf 8523604055)) (node (node (lf 118207768879251) (lf 3195211) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 10537361557) (lf 3219847) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 1728595) (lf 131407411962027)) (node (node (lf 55528894275619) (lf 139650460008506) (lf 55528894275619) (lf 55528894275619)) (lf 4228309023) (lf 136903762026697) (lf 206716307046456))) (node (node (node (lf 10134659219) (lf 3391779) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 118210990497987) (lf 1144036915530088654)) (node (node (lf 10330428896601853558792) (lf 3408215) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608782356) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 4228112411) (lf 100065759117336) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 14430134419) (lf 13429720636300764741676)) (node (node (lf 56628540137507) (lf 136353669906516) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196298414) (lf 12765570287955624935450) (lf 2089087))) (node (node (node (lf 46732801155093) (lf 3391797) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 57729796874311) (lf 6913024067)) (node (node (lf 7969822190145161576596) (lf 3424613) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 15906611405) (lf 66527500755045)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 121510599237781) (lf 61030076833871)) (node (node (lf 11208532105) (lf 138553095848026) (lf 11208532105) (lf 11208532105)) (lf 13356277955) (lf 999919527894007962) (lf 2064632)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 1044936280432214152) (lf 138555109113976) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 11953868503918762827842) (lf 139103053717661)) (node (node (lf 30238247673875) (lf 3391811) (lf 30238247673875) (lf 30238247673875)) (lf 11879694508) (lf 8560262142083443769540) (lf 13134550210374361710628)) (node (node (lf 981886983952629915) (lf 3473779) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 11208532131) (lf 138550679928886) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 122609976533143) (lf 811059))) (node (node (node (lf 1695903) (lf 3162391) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 1026937276964864197) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 3178833) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 129207314784459) (lf 1062975421309026468)) (node (node (lf 12684894365) (lf 3441021) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 5704933395) (lf 1071986469458690218)) (node (node (lf 11611185315) (lf 125357748158536) (lf 11611185315) (lf 11611185315)) (lf 34638576148511) (lf 1117012018962530504) (lf 136904835801273))) (node (node (node (lf 10403111059) (lf 3162407) (lf 10403111059) (lf 10403111059)) (lf 15906218155) (lf 127008023060679) (lf 1144036915261587614)) (node (node (lf 101715094462613) (lf 3359067) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740197) (lf 6241755205) (lf 131407277777095)) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 1744981) (lf 130307900350637)) (node (node (lf 11745419427) (lf 125358687682646) (lf 11745419427) (lf 11745419427)) (lf 1441185969646010416) (lf 122610379350219) (lf 1720444884026638398))) (node (node (node (lf 10182981059645553156114) (lf 3359031) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7449468967) (lf 12101532526851584983048) (lf 15504023779)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 11437260579666835947558) (lf 5436465223) (lf 1621361843598295112)) (node (node (lf 2214830105) (lf 126455917625396) (lf 2214830105) (lf 2214830105)) (lf 8389107771) (lf 990910679573217428) (lf 69826438291503)) (node (node (lf 15637880999) (lf 1867876) (lf 15637880999) (lf 15637880999)) (lf 13624729795) (lf 8389369947) (lf 3219847)))) (node (node (node (node (lf 17717329929) (lf 3293453) (lf 17717329929) (lf 17717329929)) (lf 10994520702001000833058) (lf 125907571876035) (lf 1135028616763637916)) (node (node (lf 47832447000599) (lf 3227973) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 8560262142083443769480) (lf 128108474425541)) (node (node (lf 2214830107) (lf 3375481) (lf 2214830107) (lf 2214830107)) (lf 3825655833) (lf 5436465229) (lf 13355938164155175485482)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (lf 1135011022429847708) (lf 999917878962077846) (lf 1859763))) (node (node (node (lf 1543675923) (lf 3375385) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 819742003801809042) (lf 3342673) (lf 819742003801809042) (lf 819742003801809042)) (lf 12550824083) (lf 129207314768067) (lf 61029942616103)) (node (node (lf 14832607389) (lf 3359103) (lf 14832607389) (lf 14832607389)) (lf 16711622809) (lf 6107586627) (lf 1941613)) (node (node (lf 125905692565667) (lf 138551887888456) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 1117012018828214424) (lf 208915598770236))) (node (node (node (lf 14161240211) (lf 3162411) (lf 14161240211) (lf 14161240211)) (lf 12684992677) (lf 127008023109831) (lf 193520355377184)) (node (node (lf 119309428007063) (lf 3318163) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447573) (lf 13758980293) (lf 127008828350631)) (node (node (lf 14966595743) (lf 128653061865496) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 1531274456545771540) (lf 139104127590573)) (node (node (lf 15503581351) (lf 136353804124246) (lf 15503581351) (lf 15503581351)) (lf 1441184869865881632) (lf 121510733373595) (lf 140203773386943))) (node (node (node (lf 117108525670547) (lf 3506487) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 128106595147973) (lf 15772475619)) (node (node (lf 10404368998033204142098) (lf 3359083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579116744491030) (lf 7449731147) (lf 136904835915977)) (node (node (lf 88521290514584) (lf 138550545711156) (lf 88521290514584) (lf 88521290514584)) (lf 4094074909) (lf 1761367) (lf 131407411994831)) (node (node (lf 12416491657) (lf 128658296356966) (lf 12416491657) (lf 12416491657)) (lf 15235375299) (lf 51133398294557) (lf 3326211)))) (node (node (node (node (lf 147339658756124) (lf 3244303) (lf 147339658756124) (lf 147339658756124)) (lf 129204361732267) (lf 117111747322053) (lf 6376087631)) (node (node (lf 10256632915856673923090) (lf 3342663) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691405331) (lf 58829979639883) (lf 125909316706469)) (node (node (lf 4093878293) (lf 3473785) (lf 4093878293) (lf 4093878293)) (lf 8120639541) (lf 114912858317001) (lf 130307900334283)) (node (node (lf 15235113123) (lf 128655343566906) (lf 15235113123) (lf 15235113123)) (lf 4228341807) (lf 119311441764505) (lf 25233924200))) (node (node (node (lf 1812127763) (lf 3522841) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 56630687883331) (lf 140202699612367)) (node (node (lf 963870386419851410) (lf 3473749) (lf 963870386419851410) (lf 963870386419851410)) (lf 33538661834773) (lf 1053962173263995074) (lf 13208364209916567371846)) (node (node (lf 2214846487) (lf 3473791) (lf 2214846487) (lf 2214846487)) (lf 94902964506261946789871642) (lf 14295916739) (lf 68726792478797)) (node (node (lf 15369412773) (lf 125358553464916) (lf 15369412773) (lf 15369412773)) (lf 140200551866527) (lf 51133398278171) (lf 16980484317))) (node (node (node (lf 46730922074131) (lf 3244337) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 1035945575865450695) (lf 7181475939)) (node (node (lf 119307817394313) (lf 3490145) (lf 119307817394313) (lf 119307817394313)) (lf 846777897163571348) (lf 14832771277) (lf 1044962122311188646)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 121510330785989) (lf 1135037413930401964)) (node (node (lf 127005875298467) (lf 126458467762266) (lf 127005875298467) (lf 127005875298467)) (lf 6644342851) (lf 999920078253867210) (lf 17047716088))) (node (node (node (lf 117110136316053) (lf 3440955) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 119310502125705) (lf 15772442787)) (node (node (lf 120407060603027) (lf 3244399) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 14027448523) (lf 16712016101)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 1540282755446259734) (lf 140203773452495)) (node (node (lf 15637881009) (lf 139653412798566) (lf 15637881009) (lf 15637881009)) (lf 55530236715075) (lf 8389369885) (lf 3482023))))) (node (node (node (node (node (lf 141841429446674) (lf 3227913) (lf 141841429446674) (lf 141841429446674)) (node (lf 1044931881714614408) (lf 2031736) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 55530505183301) (lf 139103053766861)) (node (node (lf 954862087519248530) (lf 3440961) (lf 954862087519248530) (lf 954862087519248530)) (lf 1450033) (lf 119310502109321) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (lf 828762948696850582) (lf 14966972619) (lf 61030211084363)) (node (node (lf 6644097059) (lf 128655075131446) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 122610110881943) (lf 1144045712696787118))) (node (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 1026932878649893058) (lf 6376054815)) (node (node (lf 100615985504407) (lf 3244363) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 129206509478091) (lf 1062977070778040516)) (node (node (lf 12684861595) (lf 3375485) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 5839167571) (lf 131407411765419)) (node (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (lf 8523341879) (lf 119311307448473) (lf 16712016089))) (node (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 127007083520195) (lf 1004422578034032798)) (node (node (lf 10330428900450345598984) (lf 3424599) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363446580124630417428) (lf 5436448837) (lf 13208364209366475784230)) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (lf 105016045559987) (lf 14698569923) (lf 13429788191944845393964)) (node (node (lf 56628540203047) (lf 138552693194836) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196298398) (lf 12765561280206010400794) (lf 210015244632158))) (node (node (node (lf 46732801187861) (lf 3424565) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 44535120453641) (lf 6913024035)) (node (node (lf 7969822186296669536392) (lf 3457381) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680279) (lf 8707854109071898132676) (lf 57731273498697)) (node (node (lf 2214846489) (lf 117659824472116) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 119311307415701) (lf 61030076833839)) (node (node (lf 15637733541) (lf 139652607492186) (lf 15637733541) (lf 15637733541)) (lf 13624713411) (lf 1810525) (lf 3162371)))) (node (node (node (node (lf 13020446866) (lf 3195149) (lf 13020446866) (lf 13020446866)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 1135028616763703500)) (node (node (lf 47830433718291) (lf 3490115) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 7969930299079227113608) (lf 13134568224772871192612)) (node (node (lf 981886983818403986) (lf 3506547) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825655861) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 11476967587) (lf 139650191573046) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 999917878962176198) (lf 679987))) (node (node (node (lf 1695919) (lf 3211543) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 1630279) (lf 69825364451415)) (node (node (lf 118208171532435) (lf 3211601) (lf 118208171532435) (lf 118208171532435)) (lf 12282388643) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3473789) (lf 14832378013) (lf 14832378013)) (lf 12416622745) (lf 6107619411) (lf 1071986469458493610)) (node (node (lf 12148056227) (lf 126457259802696) (lf 12148056227) (lf 12148056227)) (lf 69823216705591) (lf 977398781112287384) (lf 136904768684216))) (node (node (node (lf 12013723795) (lf 3211559) (lf 12013723795) (lf 12013723795)) (lf 11879686309) (lf 118211393151171) (lf 6241787937)) (node (node (lf 119307280507029) (lf 3391835) (lf 119307280507029) (lf 119307280507029)) (lf 101716973740181) (lf 7315497029) (lf 131407277777063)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 46734814781461) (lf 139104127639757)) (node (node (lf 12282290339) (lf 126458199326806) (lf 12282290339) (lf 12282290339)) (lf 1441185969646010400) (lf 122610379350171) (lf 17114718431))) (node (node (node (lf 99516071190675) (lf 3408183) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 12101532530700077023240) (lf 15772459235)) (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947542) (lf 6376005711) (lf 136904835916005)) (node (node (lf 2214830105) (lf 128654940913716) (lf 2214830105) (lf 2214830105)) (lf 33539064504349) (lf 972894631594852500) (lf 13503584176538449985582)) (node (node (lf 15637733513) (lf 136354743648356) (lf 15637733513) (lf 15637733513)) (lf 14161600707) (lf 6241869853) (lf 3227907)))) (node (node (node (node (lf 13490135177) (lf 3326221) (lf 13490135177) (lf 13490135177)) (lf 10994736874783114616866) (lf 117111747289283) (lf 1135028616360984732)) (node (node (lf 47830836371475) (lf 3293509) (lf 47830836371475) (lf 47830836371475)) (lf 3557187603) (lf 8560262142083443753096) (lf 128108474425509)) (node (node (lf 1946378261) (lf 3408249) (lf 1946378261) (lf 1946378261)) (lf 8120639543) (lf 5436465225) (lf 131407546245347)) (node (node (lf 12013854883) (lf 119859250413626) (lf 12013854883) (lf 12013854883)) (lf 1135011022027194524) (lf 999917328870719638) (lf 1728691))) (node (node (node (lf 1812111379) (lf 3408153) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 963857191877664914) (lf 3375445) (lf 963857191877664914) (lf 963857191877664914)) (lf 6863008549520194945170) (lf 981897982156300482) (lf 57731273252903)) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424628740248) (lf 6107586579) (lf 68726792478821)) (node (node (lf 125906229436579) (lf 139651399532616) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 1794139) (lf 208915598639164))) (node (node (node (lf 7748434236364146507923) (lf 3260715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 963883583378350274) (lf 193520221159456)) (node (node (lf 101715094446217) (lf 3375457) (lf 101715094446217) (lf 101715094446217)) (lf 101716973625493) (lf 14832738507) (lf 131407143297191)) (node (node (lf 10671579287) (lf 1245208) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 1531270608053633044) (lf 1135037413930598604)) (node (node (lf 15503646887) (lf 138552827412566) (lf 15503646887) (lf 15503646887)) (lf 1597507) (lf 122610245066907) (lf 140203706269886))) (node (node (node (lf 117110136283283) (lf 3522871) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 110514274869385) (lf 15504007363)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957927) (lf 6375989319) (lf 16712016103)) (node (node (lf 10805821596) (lf 139650057355316) (lf 10805821596) (lf 10805821596)) (lf 8389107765) (lf 1540282755446358086) (lf 131407411994799)) (node (node (lf 15637880997) (lf 1884262) (lf 15637880997) (lf 15637880997)) (lf 8338874188302428700867) (lf 6241820749) (lf 3350935)))) (node (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (lf 102815948431523) (lf 125907840344261) (lf 8523604059)) (node (node (lf 10256777031044749778962) (lf 3408201) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840803) (lf 58829979607107) (lf 130307766132933)) (node (node (lf 6241361941) (lf 3506553) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 14027440332) (lf 130307900334251)) (node (node (lf 8338730055520019054755) (lf 1523770) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 136903762043081) (lf 206716307046456))) (node (node (node (lf 3422740499) (lf 3162395) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 1253401) (lf 3490133) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 1053962173398212802) (lf 13208364209916567371814)) (node (node (lf 4228128799) (lf 3506559) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 14295916691) (lf 68726792478765)) (node (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 52232909905947) (lf 16980484285))) (node (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 1035945575865442498) (lf 6778806339)) (node (node (lf 119309428007049) (lf 3514795) (lf 119309428007049) (lf 119309428007049)) (lf 828761849185206420) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 121510330785941) (lf 1135037413527748780)) (node (node (lf 127005875364007) (lf 128657491050586) (lf 127005875364007) (lf 127005875364007)) (lf 6644359235) (lf 999920078253867162) (lf 17047716088))) (node (node (node (lf 117110136348821) (lf 3522875) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 128106595147913) (lf 8634112179769926238370)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (lf 100617327796375) (lf 14027448519) (lf 15638241481)) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 12617996332616565440534) (lf 140203773452463)) (node (node (lf 15637815433) (lf 1917034) (lf 15637815433) (lf 15637815433)) (lf 46734412128323) (lf 68725718556749) (lf 3514795))))) (node (node (node (node (node (lf 1335443) (lf 3293449) (lf 1335443) (lf 1335443)) (node (lf 1044936279761125512) (lf 2064508) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 55531042054213) (lf 139103053766813)) (node (node (lf 954862087519273109) (lf 3522881) (lf 954862087519273109) (lf 954862087519273109)) (lf 167129056133164) (lf 128106595131529) (lf 13134568226422340206660)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 16040714443) (lf 61030211084331)) (node (node (lf 6644129827) (lf 1490998) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 119311441649815) (lf 1144045712428351662))) (node (node (node (lf 148439304618014) (lf 3227925) (lf 148439304618014) (lf 148439304618014)) (lf 129205167055019) (lf 1026937276696404162) (lf 8523604047)) (node (node (lf 118208171548823) (lf 3260747) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 120410282221763) (lf 1062977070778040484)) (node (node (lf 14832345243) (lf 3391869) (lf 14832345243) (lf 14832345243)) (lf 12416639129) (lf 6107603027) (lf 129207851638955)) (node (node (lf 1315079681447600162) (lf 117661166649416) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 8523341871) (lf 136903762026649) (lf 16712016057))) (node (node (node (lf 12013707411) (lf 3227941) (lf 12013707411) (lf 12013707411)) (lf 11611234469) (lf 118211393167559) (lf 1144036915530088606)) (node (node (lf 10330428900450345582600) (lf 3473751) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464594523139899412) (lf 6241787981) (lf 131407277777123)) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 14698569875) (lf 139104127639781)) (node (node (lf 1324087980348203042) (lf 139652204838996) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1144019321196232862) (lf 12765570287405265141786) (lf 210015244632126))) (node (node (node (lf 10182836931263069331474) (lf 3473717) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468971) (lf 44535120437257) (lf 7181459523)) (node (node (lf 7969822190145161576584) (lf 3359079) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 1695823) (lf 66527500755017)) (node (node (lf 2214846489) (lf 119858847760436) (lf 2214846489) (lf 2214846489)) (lf 4094124077) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 15637815463) (lf 126459138850916) (lf 15637815463) (lf 15637815463)) (lf 14161584323) (lf 6241869909) (lf 3187075)))) (node (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 139654889193596) (lf 58827831894059) (lf 58827831894059)) (lf 112713432342723) (lf 995415378645057692)) (node (node (lf 30238650343447) (lf 3178821) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 8560226109437932765320) (lf 13134568226422339960868)) (node (node (lf 981886983952621714) (lf 3539315) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813337) (lf 8781650092566125297862) (lf 13355938164705535279146)) (node (node (lf 12013838499) (lf 109963645616186) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913260) (lf 999917878962176150) (lf 203416228479026))) (node (node (node (lf 13825851550) (lf 3277079) (lf 13825851550) (lf 13825851550)) (lf 1053944579064430763) (lf 47833655337027) (lf 52232909938719)) (node (node (lf 118209782145171) (lf 3244369) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 129206509461699) (lf 1892455)) (node (node (lf 12684861589) (lf 3506557) (lf 12684861589) (lf 12684861589)) (lf 16711622837) (lf 5839151171) (lf 1062978719843958954)) (node (node (lf 15369281699) (lf 128656283091016) (lf 15369281699) (lf 15369281699)) (lf 69823216705567) (lf 1117012018962530456) (lf 2072701))) (node (node (node (lf 14161207443) (lf 3227943) (lf 14161207443) (lf 14161207443)) (lf 12685025453) (lf 127007486173379) (lf 193520355475536)) (node (node (lf 101715094462601) (lf 3440987) (lf 101715094462601) (lf 101715094462601)) (lf 103915996995733) (lf 7315628109) (lf 128108608413863)) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 51132995510293) (lf 139104127639725)) (node (node (lf 15503515811) (lf 128657222615126) (lf 15503515811) (lf 15503515811)) (lf 1441185969645944864) (lf 121510733439179) (lf 17114718399))) (node (node (node (lf 117108257235091) (lf 3424567) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 12101532530700077006856) (lf 15369789635)) (node (node (lf 50031738707987) (lf 3539303) (lf 50031738707987) (lf 50031738707987)) (lf 11437233557518980268054) (lf 7449747535) (lf 128108608659657)) (node (node (lf 270365) (lf 1474612) (lf 270365) (lf 270365)) (lf 68723570860085) (lf 990909030104334484) (lf 13503584176538181550126)) (node (node (lf 12416589989) (lf 138553766936676) (lf 12416589989) (lf 12416589989)) (lf 15235342531) (lf 51133398294605) (lf 3260675)))) (node (node (node (node (lf 13423018121) (lf 3162383) (lf 13423018121) (lf 13423018121)) (lf 96218878664867) (lf 125907840311491) (lf 1826911)) (node (node (lf 47832446984211) (lf 3342661) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 1663051) (lf 130307497681093)) (node (node (lf 2214830101) (lf 3424633) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 5436448841) (lf 131407546245323)) (node (node (lf 15235080355) (lf 125356808634426) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 119311441764553) (lf 15168323762))) (node (node (node (lf 3422724115) (lf 3424537) (lf 3422724115) (lf 3422724115)) (lf 3288703019) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 963870386017198226) (lf 3391829) (lf 963870386017198226) (lf 963870386017198226)) (lf 1482805) (lf 1053955576194228418) (lf 61029808365639)) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 14430150867) (lf 59930565189709)) (node (node (lf 12148121765) (lf 117661971955796) (lf 12148121765) (lf 12148121765)) (lf 140200551866551) (lf 52233044189267) (lf 1711436585126035516))) (node (node (node (lf 1220629) (lf 3178801) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 1035941177416278210) (lf 1859683)) (node (node (lf 119307280490633) (lf 3408225) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 15906480331) (lf 1071984270166999238)) (node (node (lf 12819095707) (lf 136349643374616) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 1531274456545656852) (lf 1135037413930598572)) (node (node (lf 100617059360931) (lf 139652339056726) (lf 100617059360931) (lf 100617059360931)) (lf 4765294659) (lf 122610245001371) (lf 17114833145))) (node (node (node (lf 99516339658901) (lf 3359035) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 119311039013063) (lf 15504007331)) (node (node (lf 120407194837147) (lf 3457387) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957911) (lf 7449731143) (lf 15638257865)) (node (node (lf 10805821592) (lf 102266795671606) (lf 10805821592) (lf 10805821592)) (lf 8389107757) (lf 1540282755446358038) (lf 140203773485263)) (node (node (lf 15637717129) (lf 136354877866086) (lf 15637717129) (lf 15637717129)) (lf 1613893) (lf 8389369941) (lf 3416479)))) (node (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (lf 129204227498147) (lf 125908377215173) (lf 6376087583)) (node (node (lf 87421443301523) (lf 3424585) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 6241624093) (lf 3539321) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 14027440328) (lf 130307900137643)) (node (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (lf 8523341883) (lf 119311441666201) (lf 25233924152))) (node (node (node (lf 5570224147) (lf 3244315) (lf 5570224147) (lf 5570224147)) (lf 4094009381) (lf 12027736546106405347394) (lf 140202699579599)) (node (node (lf 18143619768341) (lf 3539285) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 1679437) (lf 108202919607636519910162470)) (node (node (lf 6375612447) (lf 3539327) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 14698602707) (lf 68726792429645)) (node (node (lf 1026919682631049378) (lf 128657088397396) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551833759) (lf 12765570287955625001034) (lf 16980353213))) (node (node (node (lf 29139004497941) (lf 3277107) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 1646665) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 3375461) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 14832738501) (lf 1071983720075411622)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 117112149942421) (lf 1957999)) (node (node (lf 1035927981531652258) (lf 1785946) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6644392003) (lf 999920078253801626) (lf 2081020))) (node (node (node (lf 810733705035423890) (lf 3350935) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452263) (lf 128107132035269) (lf 1876069)) (node (node (lf 102815008776339) (lf 3309935) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 14966989007) (lf 16712016073)) (node (node (lf 2885984291) (lf 119858981978166) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 119311441748167) (lf 1144045712696983758)) (node (node (lf 15637880969) (lf 136355146301546) (lf 15637880969) (lf 15637880969)) (lf 55530505150531) (lf 121510733455565) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe63fc8916969f2d3c60a4c2d92262e0a615c1bb05b930a65a68912984f014c0844c25812615da60fcc1f0585308e292855098430ca45cd4c1f969a218260ec547020d306e216848e983318042ed4c1786520c125c0c6e917022a6a60ac5250aa5059e0b3865298272e043444c1183b61b7a607c31f0f3d303625b85e2959b0e7c5664c0b873e30260b883cc980f2b141644c05863e1e82601c67d0f2d221e49f83cd0fff1ffc4434c018ec21aea5ffc6230f892ff614b82ec97f71e941054a2d945a238a5fcc32505460b625fbc6e30f352fd6202868697e70fec217846a97e314bc3f34bef82e203025f6c09317d70e641764be98e6a17dc3d84be78e6a1eca5f2c5290a56292a5f1c65b0e6e1024343483390d624d44194be1852e1e3a5efc7bd06b12f76002884d0fd3248c3f44bdb82e20f4a5ecc05f02da0302406c80d004d2f5e11f8bd584760f2a5e9c42d0af12f460498578979f08fc11d83d2979b0a3c1764bcb82d20e8c1e84bc9865e082a5e3c05f05852b8e0318ae2978b0d941e64bc3811216525e0c17101892efe3af8bbd83821af25ddc31b05220d941604bb98dee1b5a5dbc1d50611202e405801a976b28bc48b47f78fee249c5d34bb38a4a2ec60318552975f1ba42038686975b24543cd4a4f863a1e7a3f3c7e7149d2eae21b8574975324743fe8552974f0dd43da4ba580c60b0a5d1c4070d0e22ec2a84add8a7e2b725d0c49d0932292a1c8c3e509a610a21c7c391003a0e3a5cfc5390bb92e7602680b2973707541044b9989ba13643524b9783b21b6a5cac1d90db12e4e26f84229723137c2144b8f8cd61aa25c6c9d70b32271a5c5c53f0bc6176c2ca804b0c0e041a52ac60714a92e2622486d6970f1e442b64acf8b362b3a5c2c4130d512e0e18d879e970329d43cd4b7f8396081a5bec1cd06092dee57c879a9143240c4504b798e661a925bbc65703821b7a5bac1db06092dce30c865096e307541824b6f875a2c425b6cabd12292dae30b865096d319cc36b4b6783820c125b2c7bd0d4d2d8e55b892496c316843d64b5f8d4a1eec2b44b5d8c462d625adc37515592d661d287c896af10dc3118b5596222d4e552857496a324644624b4f94be15d25a6c93511812d2e47388de969310dc35d4aff8cda1e5a410c4ed15fd1fd601387f510412d1e1b7833e968b14b45a1c6190b812d063c9872a967f0e5c59b4b3d820a178a45bc8b71252235a59dc78d0aa92ce61f18456966f0ca41814b358da61e5a599c7690f892cc614782c4965f0c943d64b2d82e2031a595c10506c12ca655b88de964f09f41e34b25963e1ed2472c8e515352c8e39987b29643107c3524b1f945a219258eca2d11712c6e32c86ba963319643604b178f5e1f0c3ef4b1583aa1b62589c2ab076e0d6a588c6230f912c3e22586d6961b07545604b0b8ca21f14584cab711a92c1e4318834960b09f401747f98ff2236252cca5912652c0e2f586509603218c4414aff89de1f12431c92910c5238649488e09073237441c4afd90d62bee49a888095f31fe448b483d924220f257bc9171232221257ac6ff15752bce3e484f90f8d2bc6152835a95df12cc2f04aed95721f22575c80112661f22574c38306b52b9e155830295cb0b5c3554ae38a4a1552570c2a3064a0c0a56fc36b0f692b7631a84b10bc52b6e20a856895b31d4c0114ad79252249a56ac5eb0fee249c3da4ad3956e2182568c5990f592b3e29b8590959b18743e44acb8c2e163a564c6390b292b1e1608ac590c61fdc48a879e95871e8448a892910c60b12560c2a306420c123fec7fd117923962aa88bb91ca240c45d4abf91ba21a255ec929116d2aee19787ac9573244c55bc93512652ad635d8ab391ce244a558ca750f412abe31b8594955b17ac3da4aab886a1aea427c911109d21de40088769553112c5514aa7887a15d427c86ba954b231448c8938954714dc2cb859094e729cc4314aa185460c941824a9f88961bcc2ce86db0f22164242ac84111fa215254ec29106de0b02473c93511cd2a6e203868a953319643444a978a6e16642c74a9584ba084a549c6a90d4e13842114a918a162a0a547c77d151b142c0174a8b84521cc2544c1cf150f1bd436d4a858cb61cd438548f3926a23ca541c281005d2a0626b824b004529fe111836094fb1e541a685dc94f708641ae4a7987ee154253bc6710f2d29d64708a7392522452538c099012e28d2476c90311d929be02b855294db0b040cf86aa94d70eec32087d494d304cc1ad4a6786b6057c2ee4a65820a17723fdc7fb11c9298e04982ec94c3101c2a84a5f94b2230252ec7bb0e51296e339879694b3200445a4a578df61a92524c005034a292252ac6050045294e1c38a4494a31cac39882571033135c011480d90321fae00d87eb1019293e3f28004949b19e4259872e94970014524c01b0fca24844054a47926a21aa522c74f0e9a008a521c4b10c76176a520c793144928fe1d687c6947b0dd43d94a3b8896163251cc441146f12b41fa4a3583860714519c005004e1fa44918818946320640134a2f8f6228b63fc892a94570fa41f287289453073c36d4a2781521642512c1d50db5288e0d682dc944301ec2b64a1f930e287618a879e943706ec3544a19942a06ec50bc30b05b2285618a831b12b9284e50289eb0dc627d2508c1230045) (q (ReplayFast.packedGroup 6 0x32b243fc26f1ac9006e43f801a800b21fc002483190fe20c2404c87f1011009e46980268fe3234c3f8480791a6201a408c8fd10211fce47e87f28fdf23f43f748b191fa22c2453c8fd114d1fb648887ec908f244442348279222209a402c9111009228e49188a2904b248c41248539242214a425c921109520ae490882a9087246442148c99252241a1f0c92907c106264948188911b24a44664879925221e240fc935103d222649a88ca90fb222443e483b911220ea40ac8dd1029222e46e88d090d72374464478f921e1e3a42fc90d0f1d210e484878e903f24143c7481d92161e3a1f0c88b07c1205644683e08543217c150418990860622013c81f004d204640e80268037205400d480f901e006a3f9c811003500163f980048fe31fc400247ef8fde00123f6c7ed00090c5e18b886a999f19646674ba38dca2e8a029c05100a532d62a38cb4987b0c7461e4c7d8a8e31f2675c65919d5350e3368d4297b30c645ec4cfb855a33ea692c3331a492ba61528ae8972f19dc5cb4a898cee2a226b5c6f9189534a61238d28952b08dc54a4cd189a63342460c6fb0f5921ae049879f122624d443588c117a70bc417681c10f1a2f4c36e4d69835a06dc11647e58cb2198c332800503521f9449088449acf1e2c14c81a70d113596122828a9ac70aac67f4d6182e20c641e64d5f826618546aec0210729356e25885da9ab312c43974d5788a61b7a6aac4b10e51354e1758c430f8d354625886730ee61ca26a7c4b10a1d240e1f186da91ef240c47b4d4d802a03a26a5c42d0db5352638f85e090cb24644324d4785660d6a47ac92911e9245e48c89170f3d351620e86ac9a871d2439484d30d4935063cf8927924e245269fc15906b534f61108358902f205c0134c5d849608b22fdc43718b90df62fd837d0f6918a631487c89027006c46988129a7718b429685749a7317ac4dc4d37851e024c18782ef186e15ea69acad7118534ce32c89ba8fd31fa4002489591a622525a0cb4106b1224e48888929a63098412f82ea9a5f089c1ac4d2d8f1a3092448c923112134ae0228123010934a60c681be9a4f06540c983589a4b00542d480e69a4717ac3d84d218bca194268fc093129134765b187b2924f24a449387b29a37091c1ac4d198386199435e4d178c3a34563b087c49a2708a41ac4d1188861642687c3f70d15343620986a4994f0acc6534d0b88861632684c6370fa9341e29f879682e7053409081729a03340435d4d05895e0fd2681c52d137134063c4857898af1074352475786c20d640928a508eab1d54010875680a7014c62b48999242226267fc1d5060133f614b83ad067d33ee0ed830899f3007c00e8758878b056c0af8a9687870f1401483c295f70c4c0b88c25079a2bec4604cf78dce10dc3cd8c290af5309e155879706b20d7c1da8c2699eb29cc1604cf38c16182401141f383ea07cc24a4cf18c42194c275857499df007c010838c99db057c1e34ceb8dc61e7455986c099d30b7416c812f0101339e1b5899a974719645d14ce5852e338e1cc82ea99c30a343cb4907920e1e3a66fc1af0d4d29862938a6099bb0a44147897699b714dc2cc856a99b3056c2ca4cd7801233560058c9e99a717742ef83f1096d30ce32c865b13e52f865f08c331849205e490881699a30f9425b4ccf8d762d2c3434ccd8f1e30cc2ba4ccb804e026c40e88fd105d332614882c09177154445d868a998f0a3c5314a2f8e6a1ec2471c687145e238a662c2ab0611330e58e85509173246445c4cc186ae1e5a65fc2ab0f2d32de48c88e2906f246441b493b996e24ea65ec7270bc532e61478ba7061a32e265dc37500c60c645d3892b123222e443282c30f1a154a44fc919113d31fe2cb8c7e997324ac43782ec90eb222443a4cb791da1aea17ec2fd0f2d2f0e2168bc2996b00240258c0c99671c9c1b04cb180a2041a657c66b195532b6004845101661652655c2a30f2d32a62038556994f012c1ad4ca582e21952651c5750d76328647688c6993f0ad43cb4c9d8dea1eb2462c8c51255326e37a8c99839e1b6264bc6ed0db1231648c88c50ae932562968baa95732ae43ce4c9387ee323a648c2a50f2d323e3cd8b6d0aa132361548796991714dc2c64abf8cd606ec37886a8917b22f455f82c299130e7c3e34c8781260c4c61283a5186e0bb22a4c00700161522642c65b0d11320e37886a499030bb453882ea9037206c0134bb5976a1e6a584cb090ca11fe60b886510ff21e8a46dc8dd11b531fe29b8a3a98fb00240828c0c98f71e542598a4d06ae178a63cc32b18ef1bfc3d64b25964a0b0263ac92b0f6931ce0b88c2518d731ac3284c7186de1ed2637c5390f2d31b6370879a98d72d3446a4c6996c61ed2633cb630f8931961ba8c638ca21ed4630cad711ad317e19580e698bb198435d4a8b8cf62a2a62dc28f0581316602b8c58959f02a45674c5987ee15b262bcc350f2d3156391836098a71674628c6ff189f0ca43d649338e661a1a400c80112662d62626c6ff189716743d64c4982e21942623c063058931161d28b5905d6310e49c886f923221ba620c93911d724644754c3f927a1ff42a84c3d80c62ea43d04c3b8ce61ca261cc365067d30de46488dd10e530d600380090cf930ce4618929120d30c62928437080e15d452f8550985f0c7c0b8879f0ca2) (ReplayFast.packedGroup 6 0xb24160805f00b21e2c14986890d161cfc3a083fb149536763c98d9c9e0f106c76b4f058b22142459c4f0387ee15a2780c5270b813bfe021807e9dfb018c5278a7394e60b0a77dc925111216fa43ec87d12613be63fe885e974b0c645d24ef788e60f8c212481d8ff6207256cc75115b13bd633088c89de7006c4594e838cd63a0a778c6bb0f1215d2777c7af0fbd3a2e1568e8a9ddb05c41e84eeb87ca3ba626984249dcf1774772ce890add2e1e2d186f9083e2e1c3544ee38fd639ba402c805101d3b860b880689dbf083407583409dbb10bc7644edb82de04743284ed9883e3b5e29b85970ad13b562cd856a9da714e4300856a9da316a446e4ecf8d4e1aac37c8422963f2c7c6384ecd963e0b0a599c5370a7236e249dc769086a24ec5994ecb883e15b2764c52f0ae93b1e56b8aca98c331c4630864e9d8b17ac6384ec38dda1eb2718c3191c613b0629285749d7f1bcc5874ebd81560c0a483c5a9120d317e05485a118bd3aee3948eb98f76176a51dc59d14753ade2d18e649d6b336c7448b9e9d233a442ed4eb3904e01a2758c5f900ca3052757c45100193ab632b86bc9d57151c754c2af0f2d3a5e2f68e969d4f24fc3ff8ea5873e3a8e1b28d609d4314243244e9f855a3a7633d87969d37083419e4e99855a29da74bc0ed0b813a5644685c69d273a242f04e9182b21782747c653098e1942746c1dd0dbd3a2e0eb83009d13048c022807e9d0f048c2b74e8590f2220a741c6ef161d3a063a387c09cff133c3f54bc78e8e1aaa1b6c29106da2f1a718c2911c6139f6106872a88db1454219846c9cf70dac6044e79817e194269cc5f71a7139de29b856c9ceb04b40744e7396c61f22738c141007603ca737c14b0c4228c2562cac5058537866f080689cdb00cc29885769cd71d844fb4e698f261b62733c41f0d59399620f85689cc714c401d85769cc310642b4483d907a202a72fc53f0b42383a72ec52b00ba154a27bc4f70ae92086313882087fb205c1fe8a309cb705c44a043fd90160ff43f44e598cbe19743f44e578c4638a272ace1d1762394e294852b0fd139461fb86a89c9f19b43534e4d8cd637bc2288a929c97205c518881b0fda202c70e83fc9c93064c1154acb90da24dc17687c901122b2a718c3651c61391e29289d69c8b0e644c64e43855a0abc0064e418a7e38fc2ca8635005d38fe229802e9c7b03ac2ee4e3b8f3e245455e8817103628c44058e1d07fa1fb471cc52b00ba2ea21fec52907fa154271bcaf910f52086410864e90ab148c40f421581e6215410a4e358b3a1252719c5290cce210a718c0631c5f3584716cb01058538ae33d821f0e5538a629285769c4f0d940b483cc9c4b14944214e2385220db4710c0650585387e336874b0d55370e2828cd097532ea43cf45ef8bde370a70ec5f90bea1faa2a6c2c50f1215343454e1b8a5214ac3f34e038bea380a70cc61701122a5a70bc5350fd91d163a2801b11f13856230864e9c272384431868b18b20b12708c5370b36383e054858e9c1b199c705c533119138261b282c29c0f166c2b44e058bd2380e28b864e913302a4181488f9132223a6edc525127224f445c8b511bb6210a700c7ef105d37fe55287c49bfb179c2a94dfb962235846fcc7ff127d37de3308761119237d649b87c49be7142c22a4df1984a261a6f7c66b0dda1b5a6f6c53b08320fd26f5c66b0d4937a63c983029bcf01a43f788289bcb03bc5254de38fd220b404d4de1904e203a6e9c88d0b82374c2df4ddf8cb2196c4cc8771133537764e5861913b1376e46d85751b9a193a6ecc40d000a225a6e6c3dd09d6154c2a8805d08c213146e64dd78cb2196c4de8771137d375614888c89ba715d42bb8dc90282232407882931ba31fb441f4dcf827600ec08980f09b93196432f8dc89b9b103444788990fce199421f43ad875a372e46489369b8f197c32e86590aa23054203805d1b8d37262788dc7887e001444d4dc58bea370e20485509b8319644644dbf92ce18644b24dbd8a5a15da6dccdb91b77187431189c89b73275c30c89e49b6f0a5c1754db584361cb26d9c63f1b63190401744ff89fe14242494daf801a0fbc2c84dad87320dac1e5475784521d5a6d5c399067d36a6049857a9b4f05640844da588421aaa6d1c27b04fe06726d0c1d90dbd367e01685051b3b1cc4469822a9b37142428283f49b33057405c4d9789fe147a6c4cd891b2b0e7c3e44d8f9b1e364e501873513e136460ac81069b1f280c6c389f09b1b30cc39a86869b170dac5f34d8996b225da6c3c65b0d0d36164fe873513d535c6336890d1ae10eb61d687c89b07190c2868649005205743c386cb0b21360628687871aff00a43254d7d8cf6191e15387968c87191c01586429af714ec33c87969af3057405a4d77882212326bac6750dad35ce153879703220b626b8c5390cda1064259856f0e52234c2f08749142135be0058199096a1cc26b6c6791acf19ec0064d65995a184c2b44cad8ada04c42b44935855214f43cb490d8bfe2432494c0af0605248e1f284151221248658f87b29233007c08349118e52234c3ae490f931200340c98300921b172c30188d30045242e29c84b30956172c21285689213168c483c6f30f59241625983f491fb168c46ec6f90f59234e394824b0e61234657e83ca919b0a3c6b348cb8a82))) (q (ReplayFast.packedGroup 6 0x149464745fd8bfa100c2a8509b862a0bc2573c3b715cd426602b80dea12f15143cb4633812218cc2bb44f789f213da532c54714c942560da82dea1272e9c58e8fb6a1230e94531508f8966176a846c22b0e6128963788a24a1170f9c3cb50898dbe07ac36b508785ba010c6744b3b863a3bf40318b3aa10b0fbc22b508380961772840c3ef08b941fe18481eb060541f63cd8a750d1541ee082835ea0f31cd4344507780de16c283ac1171de73bcc28c48ad915a1462839c7a904112fee3d48bfaa0e30d8c1644fc99f920f32584c171161141be1f48428a0db04142f0506b8bee238e20388e2a0d3015c063506787d21092832c3e92021418e464886d14c541860ea83c8a0bf14b46e58fd8a0bb013c0268796a0b7015c5d442a18fde0a82730c53b1cc1416622a86d6a0af03a4073804301752de61fb8b790f61415603d856aa0a711741f783eb0e5141461c182a506b13ba65158ee8a09f04c45c9904d80120202825c2290e5d410616e82d9025e4102824c2a505b2411e1bf838100454116153867120870b7416c86a70d5204bc270904184ae008a81fc7f5120140f6158903b8566003281cc6f515753bc64738b4d1de140de07e8134a06b222c49e502f8a6e40ba819c6710d5540c62a3863902021772817c5990ad140b62a3902b8a8a0032814c4e30266008a70bc5331c2d13ce1528f40828722342df8f010f9213cc0a18035022a09b4408881b146221043f68e5901e20a744644bf583a61b6239fc73f17e92bce63f8aa902ba02ca09fc7c715e604fc1318a30a04f1b6436b844503b60032812c52b05321fb2811c07500fa04227a4c5391e922e7a810c065203622de45b8c14914f127c4538840a03f013c6bc4f8d851e3e3280ec28f061a0baa80dc16f0bf2194280cc79506020c140ad80b49e7b125479e8490a02f01240415015825e01fa7f5c48317253b2616e804919d11eae10287ab04010f5e1eb8ec89cab018c0b88ff31fd6031c72a8803002535061ba830d1a81404e099812706b940462708424a01f18b43e2500d89ae12da805cf870f3540262d2807ea00f1bdc36d500589a612d2801c24f05153dc618f8f70a00304940834fff848e08aa67ac311051e33d43ce4ffd8ce61dc436f4ffb865e0b6a7fcc6730dbd3fde1ba87b8949310242008a489feb2a9c21d84a1102913d62bc84f50aed3fce0d1829305893fc604980c096db2db42aa4b1f963e2a727bcc6730eea3de27f7c15501693fb6405801302d6031a7f5c371034a0b227f4c4371fcf14b430c85749bfb018c2938dfc9fcb02c41844fe396a2395a7eec52d1fb93f863b087c696cf02245b34fdf885a33aa7eec62d0aed3f6e2fb8f9b0f1a2ec27ecc62d0f913f5e29686190aed3f562fb8c229fa7176c7e8c50d0e513f3e3bb863b0fa904fe09e813f0f913f3617f85949f9709cc1454fc995ae220a493c9270f3909a61348fc88307060c0be82c09f93097c1e54fc786420c025e3c66d178d14ae14d852b11913f160be82ea89db195427685189f870fe45254fc1812638a25e9c86f16a22f4a7dfc38305bd3ef620085509f7717c43da4fb98cae1e5a7dbc5270be2154a7dac93916b93ece1dc83589f6310e45ee81c897ab0dc45ea82c09f5f074c36e4fad86e605bc57b4e778b3639da7d5c08919713ea62fb8ba6900b089c1b04011900a00427d3c28107913e9611383b906c13e8e1ba83ca9f430a3c18683a301320bb2710c3731c412bde3cf8af7079918c631884330ae92f16186839917893e7e0088bf29f3b18646124f9b86ea018c2fb8f99858621947cbc92b174d3e5601a80f087630ec404782ec9f2718047c8c5390add3e3e30e87c90b820e5c075835a9f1b19646664f8b813215da7c4ca4705dd3e1e40f89129c4f185c3ea4629873a389a1d7c3af0c51131e26284c71845047e08f83cd0232045c60a411f823e046c60a4f858b3e163a7c1c1a31ca53e061b587b29eff0dbc6a04f7d80ba0b0a7bdc1a506e20b027bcc2270e553dde1d282ea9eeb2b5c3d88abd11921a0c2a84f7382be05641ae4f7182e20f344428af9181d3dbe70d8845034d3db632e865f0fcd3dae103820b04e20a2a7b4cb9d0056115a7b3c5a11ecb0ccc3d64f6386ea0b0a490c9210585307e2928063183e30927b0c0e901ca053c0ba4f0d8dea3c327afc17117663d7645b86509eb71bcc22a4f59925e236c6244f5788123d562008a4a9ea71ed47a8c81f1249297e2928c2514be2ec27a7c79502ea05347a285dc9e9b058c3284ca38cc2328a7a5c7731b393d2628285e09e8f055c1e04f4582a605d2642c1a519093d0e3a5874900453d0603d82da9e7f15e4650cca10d813cf61f684fd08b93cee21d843d146521d61c4838b00451e3e43a878e9e7303f42f048bd8a4a018c45e85549e6f0f8c22e4f358c4236a2799c35b04920d82798caf106be09e462e4f2f83761a9a781c6570f223c0c3434f2d85da3c441d188169e5732dc43286891e531e2c1604f27864a2a841808043076a02d2792c3b706b13c8e261840a903b20743434f218cbe0a4c4214a498346292278fc3bf01691d061bd87410f653c7632f829311913c6e19283009e3318fc3bd87d49e2f05540594f158cea3c4e33b800c9e230bb413482ee9e1f14bc21785789e1b075419482069e17016414a82c29e130dd418c8865196e) (q (ReplayFast.packedGroup 6 0xa8c1908cfea433076c33b802f0ef6355a71ec5e51c792b561b58e7b15aa220a90bc131010148561048207049a0a2a909c7770fa9484615183212221483e33a800ca41b2b5c691520b8dee1b72904c4fd08a9481e0ee83bd060148163bd877d005d480e6d985410b2909961db87d4827f05f41328239027d48060ca818f040947fe15482a7001947f62928ccca3f717c42e24e7f8a4e179c5d4484b99b640bc09784e1004506a60d485dc847b14e45cf81a98bb603f42558022827f072442581a882330dd4442892b12723e8c1e68a3d174e08f409f81191cfd47e62a3800ca3ef16646454d3d870a34f28fac6ff0b46313a8f9c31f062a250a8f8d01923df073400651ed833a0b64124822ea3d70ef48ab51e98f2214ec29e841f001a479e0d786a8a3cb06b416c4df38db237cc36d51e3844a00ba8f0c6450fa93f1e1cb83991f8e25f28efc6f708a9477643d833ca3b71e540d891d987120b7a8ebc193045e00b46d191d38dbe1b6437784549b4b474c1c4838b1b49474e3ca82df23a6157456c87c0a3ab0d7c0ab8108a3a71e5403e82dea3a31bbc5c4455b8f221aac210855b239f1f048e6c38723970e1401151c98de21b628e3c499101936963c8802315b236928e2c3a512f9470e29b89d0a1a714dc29e853b001a073480c807b235d26b64b589bd12a2434c4d651c18212008c0ab8385237f08741ac51bd86aa45aa8ddc06f21b13e1e2928f870f3d46e637181a51532090c16051b788921b728dac9e31fb2283a8d9c6590dc61a1a8d8c6030bfe008a8d7c7950a7614f416e81ad001946b603d812b025a3d043ca856aa0f3196c83c51ab84a606fa8d4c361234f049408451a5864e22628d1c3191e15468633786710019467e12a82dea33b18ec471c63d005d1cd639a88e2a33733cc3ad51998f221384271856ea08706ec8215197874a28228cac3a505d9464e2a180b2a32304cc1c9518f84ae0954170518d948a1caa8c5c58d0b2a167c05951898a8a008c52a84a70bb5461e1c383850692008c52a84ab0bbd441618286db220a1b628c2c507230714fc2f18aaf0bb646060939122a2ff45f42c785370a8602028bec043016545ee1dc835904f61f5269fc15f1a7d45e62ff85e0a2ef0e943e54c878c46321a8bac72f0e5209ec115516d8e5245b43965173873245c618a8c80a2df2094416516d8cf645ae13c822aa2d304c416d5167883e399435286a9195a138c8b2c2550045458e28183eb0969458600584af0459457e0578308a2bb06bc6d1515b856200328acc0090169455e3be87d4a2470554891515382be454a8aac6ef0db1454e0ab85dca2a303f41af514f850a3bb28a6c4470b19452e3b0896c96ab14945aa484b909621128a4c3bf228f0ef401747f1834e1fc44244f95802a16ba0a2c5c50b7e05147ca5145841a09628a1c92b1172308a8a0c0931281027e04f800ca27f040467d800c98cf319c3d8480190021ec289ec15f060544ee2ce9100999f1d8466751399f022d8e5b18d94a26f10dc3728cce974714945d1513592be0a5c4ae513389aa12da898c6190c9d44be1868beaa25b1494895cf510f6144a60ad83c0a24f178c2ed8127020d449600e8614a247012c083512192ba25044af911f86260e6473d511d974e25ba88dc6e51361446688b85e30bb6049c26d8614a22f13ec268851ca22b0e442f185db024e137c30a511382e23d745d8511183a20c025f7c06306322fba887c12f072944361068730a2170a043c151099c622562883c273041144160ad8a90a2070054104509184fe00ba835cf9b128540967cd894a9b9b1e246e64dc78a4a371a471c6e511c53bf6372906a9c9b0c7477e4d8d8626424260fc28f183d331e3768e4c990b1c0c6c64929861e331a3c0c73919091dfe15789288c231dfc01687808c1b183400f86109ba714b46e94f278f164092471c65911c53a0e1558f26983f0c3c60f4e4d9d063932491c3e9124535be3c98d6e8ff30c7c3fc4f9b86323e6a6e4c3df1b91367e2868d9e980319846004daf8f2236ba6d0c6771b41412e33d904a9e470f647914f2585563c926f6c66f1bd9392613b8e48a203140c85550658d2e41927ffc18d1ffd3c5e0258f1697132e240174fef80963fba87fc32b1da143f61fb86aca1f7107c2b750f9800e06d467450f786ea316e1868c5aa1eb0ac43cb50f38a6e1e5a878c5a121df0cc43d650ed87e212d2875c2ab076e0c023fbc7f7118543a637d90dea1cf01ec872c32d05b920064008924979306ec5e450e386de1eca870ccdb00862a5a86fc5a71ec943760ca8796a0d7196483550db87061f0286cc5a50ad5435e114872a955f14fc55750d5839a0c025fec39917f9434e19685a500f63532713ce270ca143461e683d304c20a1a867c3130f3d433614782eea1970d8c58950c98cbe05f434450c78dea1b625eecbdd038d431602b836305b5401e2259006a1870fdc34350c1801201fa85fc7a9060542f643182c8899f08f412183d28993133c2648654a1770c9c18150b98cb21af27edc3191fb542de1518f1aa16b179c32850b38a7e32fa858c7350cb62f9c3448363033e0b62857c20b0412062c0df50ad8c3a2d62855c3eb08ad42a62a18796a14f17dc56f4fb596a23ed2852c6f50dad428e1ba90a1851e0b0a84fc52d0c5a2eaa491c4191245051e0a38576a13b) (ReplayFast.packedGroup 6 0xe4a506c47307c6109a46fd29515f24bdc01792df141a39ac46f4a0d8ce21a8497648dfa5be4a5457c92f7005e0ee494383490f8214e466885db0c2e0ac41cb83f711be4a8c5068c330dc2281c6c28a090f9224e449b8cb715ae1a1c3d9837512d128363d38d7291bf4b7c57c928706921f0429c929519a2176c30b92f7005e0ecc1dc839707ee1b8497a8a0d11be2ae4576c32d09e52ae637083f7141a185c5768a0f13161f2418a8ab895db0fdc5068617253e25d44c68d931a81237e46f8aed141d237e8f9929911be244c5758d8ea5eb4b7c57c853925e70ac49514aed95da4a6296fd29515f24bdc0178279050214e497986710d421cac97a8cd1250e176c96f80eb024a1f043d28b05005e09e4338819d054e0a341cb87d10c2e1b845038a050f3624544898879156e1f244d18b4712e94be62c18454a5ef057c0ab8b9ea5e739ac57c802925e6120c97ac539000e15ac95d9286a5e700a457c800b000e109400f8107250d4bc66c28a06a5df1ecc4cb836f12d139ae33d92e495f34a540058e6b15f219c435092e925da00bc081815f0bbe3344255822908461cac3778786a5db0ac413e92eb84460672974c3b925c70eec0174af99cd64a5400583f70722109c2398af90dfe057c01783b90fc14a668f9879c95f3412c15883972532177c2ed810306aa1e440178b0505020ee40ce8da1033e1bfc57c4e6ba52a4b8c37e8e6aa5cf4abc3e452e5850209e43954e6ba52a002c214839125c2007c00381070bbe4b942f0853f0c952be63708c33141a41f457c4a0d9cd6283257ccaf913e1237e46f87fb156e246c3e4879d14194b9600381070fa2177a971c00b084e108c33886a1003e134c96fd2df25c3057c0ab85dea5bf001c0178b05020e09e42f0879503394b7601592db805a0f1a95dc123020d4a560159295005a4aec1e352bd835a067295dd2bb0a724a54016802b000e18ec2ed8f490946041c09192bd25b3120c2b552c185222d1a95ec5390016109433892bd0f2d437686e86dea57b0ab41e052bb80164aec96084a325792db65b6879aa5af198435e52d5933225ac7518950a5a726744b78e3112a94b464e092cf8a4a2742966c9bf0cc226f2965c9c112de2b8c4aa52c98a7e1632960d295005a00ac96083c6a58f264c2928990a58b08bc0ce52c3890611cc2c652c1a5764a54015800b000e4aa495fc107003e4af637e8422a5774a54016802b0016001c2148391003e041c95483c6a5731a1c3d892b38bee26ea954c63b0bbd39ae4ff89ed13ee282c7f08b2919092be66198af9255241f473589fea55327a43b089e695f31f1c49c8cb715f21a2c3cd89eca53f1f2449c8cb715f21e6c4ff8c8513d94a5615892a90a7229dc158929f255214e49518f4906921f0494a83f7256618d4282904b0dfe1b84667cccf140d4ade19791e4a56b0cbc16c4ccf9b0a28244fa89fd13d627449558ccea5674a7c95485390016176c25192b18dfe1092957ca090c462742954d29f0df64aa2956c9d1194728244fa89fd25561d8465152ab93ea10dc4d852a9a53e002c953c6ff084d30ce61989e90cc2279a952c5f7191d4a8650489d10c464a82951c6770f2d4a8650489fd13d6196c3e48b290d0d4a7e94a87e0a53b0b6416f832d01014a6e32d907ca52b18ec94d87e30df618ec94d87e305624a5429c85db0f2e128c37f9066a52b002c31d83910f9e4a5294dd2990946473a94cc5df06921f02637c00b0e02109c33b8c6ea52f21b448a879b1312255c49489d2a52b176c29c8429084e1364239850ea5270e1c0115291854a3a228a8d04722a14a3e0ad815506c102ee0aa804b01754a363018cda903b196c40e508f85660d821d5c545211d0ea61d483ab14614a2e3c8866b0b22163c2849084a5131d9435e4fbf854a3efa943c5391e9233442f04ac58ade015c56252859846154429389c8a5070a7c40f52818ee21f5293fd1ff0f2d49f6154800ca4f71e4c16e52798cd61bc436b52778a8602b42ca52758ce61dc458752738cd61bc4938c1af152549be1fb8abea4db470c2cd9054a4d7166c931807b0ad6137c679887524d306dc17052678b1a163c22980a7005d49960b781710021498e03d8e76a39319ac8e44de581da3792905c44b241549861c8848ea4bf36cc63f525d9e2a1b7a8e8c66b23a148c633586ef22cd48be92d8db18c7e1f443e68db10c8218fc92e81dd24621e4c156922ea463077418492310b16368292ec2af005e07748af525ba4b6489492e83bd077e38fa92ed225055e1f5436a915ea4b7496c3ea9157246a33ec75792030019496e1de83bf0f9e486471f800d0cea48f417f86dea4b30dbc871925790fa0cfa92ac5e71761494e1f48568a29b165c8a6525183a20c22927c3bf005d49362b68cad00fd492e0548e11064e49266d9924783a20c1a922c56f019a15a2921c6f7088a2902920c327246d48fe37b91b6a46748943209232a47b00bc2269202a477179c8895239877e02ac18451b78ef646da91bc3bf014a0c1a91ac0b1240948ce912863f005d48c67f2915f240a3c54917d22b00193f961df8fe4a45b0dd41e64a258cd62892915c4510dbd48a60578f14a44f3d742a94a838a1a057c5415225815e150c2ca52238a8615040065221908e203a90fc64101620efc0148cfb0daa480c2ca8543001948762599174a437)))) (q (q (ReplayFast.packedGroup 6 0x1e4c33d9344a5b71f6c9a392da9a9f18ec3bb8d4ea6c318dc9644919854a24629abd2e504421cac39784b10f0d4b6e3ed935517212a0e1a8834504b11f4e54186fb0fa61f827f5c29106851f4e96d8a830d261f6c3e986fb1fd51f4e2e587d30e514cde16c82e1055202027f5c7db25b64cb47f58a830d264b942f293570a72159c2b0860126c24d2c1cb86e1078244a499b815101c207fc07153618fb64b6c99693570a722a0c349927d25b54cb62a2932ca4fb1e5c6be927c9fd74b6c541869325ca1f6c29f8797265a3fac2b091b10b1e056c0268d5900194cb600484b326593fae5c98feb08e64b2296dca830df64b6a99dc9c712ea444c4ad52dba6c24cec0af92db15064cec0af87db0d4218d4017827904e64d9452a87bf04b14d9e502879b12262adc3e48a08a6cb4d843ee536382be18d4582802f05021b7a9b0c7d126754d669b0899ca6771f6c9ac80090a8a4cea9b0cc7112dd4d7e16f82d9064602029aec13102660b7a9adc32126154d663ed8a830d264d5c29c934b0d4246c430086030a7241bc1e0802d04f209cc66882590bc60e3c49a8106a6af2a0c3ed93558dfa2e4a9a9c991258e323a9a8c19d00194d3e191930aa69b1f3c287534b9c861e5a6acc21f005e19ec6ac534986de31c443e833ca68f18043f15337a66e2684505897312b20d947b85337a66e25144cf895f06ea3dc299bc36b0f6a4cdc56b929712e14d1602a800ca6732b7c4cb48df89be10ac77584250a72180c2f1800911bd2a0e3ed8a8326724d0e30087dea68300ac1e3533fa246178a99cc7d126714cf632b86df18654ce654185390fb64ce4004933b87ca4cb299cca830fb6180426f84250dfe1f8a774c053020d2eb65028bad25e23ba299bc79b122a2b5c3da8f7112b141be015815719a2178a541c7db09be0e445068b9120de10ac004854509062a0c99b85e2a5b74b6c32553378fa2057c2a283c702be00b432583c31a0e0bec2c8533390ea327a996ca830bc53ba656b8ea98f62281a541c12711bf055c08347db91be3aa477487db0d264b94541841925ee4cb498f800ca65b14e45cf835315fd4aee7408385070e0d1c01184d30e5d2a0e75487db0d264b9477488df1506057c98f92bb2653104c00652bb9506057c7748ea90fb61a4c972930926592a0e7748ea90fb64aec37e93089233411c16f47db92324bdc77493330fb64c7c75488df15064c56208800c95073bac54193288fb7246429c8ee91d52237c14083b904f24b9498a93290f2604142558eeb06be120c2b5807300460e1437f87daa66b2994006533391be3aa4774933194ca0eac006532f862a1e72996d3292657143401753298e521cb43c883550bc14c561408a2b00194aee2ed85df0f220d543974ee99dd24aec97b8ea90d264b941e392bb25ee3aa4774869311be1f449728b9f1ab6041c00e916b0e561f3c1e352bb9d523ba434992e52576057c98a52bb9d523ba434988df07561bf495d4d5b8a8e356c017532782ae4c8e00685470bb94aee98492bb08454c563e883c69dd33ba446f8ea9262a4bdc99183c6a64b419c8ba532391be3aa498a92f70fa24b6629c85db0bba3bac6c992d89dd3237c754931525ee14e40168281257228ac774800d090611cc2b58d9300862e7c55187d10c954c561c892e1257200bc81685db1b3e1434837802122d94aee0109174a5730a046da916c9d53237c95d8ea925721f041a48385070e4a1c011841d082e4c5295cd2bb0df64ae2620cc411fc14ae646f92b91d514c86532930d0bb54c7e017850520d94ae695c87daa62b4c2497d506d8a8e41b295cc3b9233a4ae2952c52525494ae61dc931514ca4c3495c47078e0e0cf298ec7b50bee270292cc29124b14c6e2ca858d0b423c5a98cc5210a1d4c2626983e508454afe2c7930925913aa698a92bb0d26237c95f83c3078e00b48168cd126321f042f081251d52041a98cd2bf0fbd44268848972a61f0a8c8438304a57f4aec34988df257e14e43e8930ea57f1f4495f5317a58e264c6128944a62b00ac66892e098730a4461c53138cc23e1a95fc8df257e40b42ee85db02ae3344988c02d07814afe95d869311be0efc98785450a8e4c3495f85dea61f1e5c2ee85db00a24c3297ec1b725694aee48c853925fa237c95d9286a61b0f9400652fd92324bdc29c92fd0f824a1c6c981251da6041c891848300123bac21285db19de1f441e383c304fa2b02985c2a305b9452e8a5896aa61302bc983c44d00194c062399304a5fb246497b92fd078e4c04016864b0fba336c6c99286a60300b466893010bbd4c161f18454a607012c05a5301923214e40148d930ad64bf43d287dca5fb1f4497e52ff865a0b6a97ec919250e055c6c985390bb6134c1f292d908494bee8fc85e125eb041400652ed86a61e5a48cc9190722237c81685e1257704141a992bb00194b7e18d830d13114aee1f4879692330e4497088df12320f1c1c892e1257300bc94fc63b252b40b42ed4d8fa0021f0248cc0290722237c81685e11b1e176c3e88919090600b4506864b0b22448c09287c09b1f237c6c74e6b833e08026c9c0452575363e1c8902d0bb61f443ef4af998662be43e48939126e32dc56b8a071b0a4ae26a0cd850f652be64f889c7136a283c4fd8d931df92466213842b0012246223fc47f09b210aa55cc01f0042) (q (ReplayFast.packedGroup 6 0x7c43f187c10d4211fc1fb86e10a461e5429c853f0a8e30247e39001273a185c31d87cd2602219c37e842319de4a5c5028a1f122a244c5a693d116da261c02b90e505de0a5c9df88c90cc24f764e68c2512a14efe4e78c2512a54e763ea93af0bbd3f1e29c81f10d2611fc7e786fd277d30260f887e30a7e14e42a387950a461f041b186a10d2611fc1fb86e10c7a475c00692810dfa108c9848cef0e5e177c0c9939d140a287c489891f169a1ffc60490e500ae2db44e04c09a3e64f6c4c9894b1f8e30229edc955130e4aac5e853d98e4a087c2ef80f70045475e31e802900561a843498cd10bb61e5429c853f0a8e1f5400687830dde1b34211819d0042475a9ebc02f01f64f0c01153d592f22eac4c153d1937a26dc5d589a49b471e546d1902ca79717dc4db53bfa6124c5e9e7802e941b32c43cb41f18fc2283401487e303e21e4429c8391262e1cbc7ff8547001a064c10693790852109c24387c106c614fc3ca847f0dc218f42ef8cef200603ac9ce820106160cb49df899f13a6255c4c4829707320cec531886f10f54efe4ce8e37277b0a5c4c35221a442069a9cbc399130d4e461cc897aa71f2db408e8c8ea62f07c429c8427141a1f84014802b08fe18f43ea86f70f0528360f885390852008400f83910a8e1e443f19379141a1ca439793d122e94a5e190938e941b1f843f181f10a720e449bc85470852007c08385df0c2e109c24384830f82283429f87950a4611fc31d87cd02ea33bc4338a05252e0204169938f20ad4a5e370879b122a244c5a689d10aee0224070907f05de30cc8a0c98713ef0a5c4644867805e368400641f18fc21f8c9bc81f11d220e4477584831da6015c0158cd109561f041b1848710ea3bdc09b847f0dc218f49df93610bba4e5c0a6815502023a243af8721001a25bc073879702f60c2c193828d14e6267c4f689f713a6262432c82c310ce21844768a470d7a1aec89781c51dd3025c79d4a7394e61e7257dc67b27490bbe98b897683e307c43f1937908fe1b8477487010906121c2398afb0f82106c76992d906c621d402b8d93025e1f841c68f490c6e1f341278249274646343c993a520fe44d4177899f12e2262400692df23760e641618863252d0bbe6b691bb005e47cc14187a3038224544898863148e47cc4c382c305de45044b24afba6f210a41c8801f0bb617849cc8cb12246185c9e580eb0c7618dc01787790e5a4e443e0820d06c605d407093bd133e274c4e1898912ae14941cc8afaa77b1e6c4898b4d122a21e44c39317052e0e6419d4ee9a77a07c63f19379270607c43808483271a10a41c88ee898df307c4ab41f18fc21f8c9bc938308fe18ec31b8cd10bc24e649e987c11da6049424185b10f9a32c4017842518de1e5c0e9802119de08c4196828303e249ea9e9c6f7084d4f4608391e30a1a177a9e7c72904f61cba9e6c311063a250a9e5cb9108520e4400f80210bc23a448918d91000e16446c0864b0e5a00b411553c98ef236d29e3c1ab03394f160148786a7871de410d872aa783040400653bd8dee354433993bd1dd610949bf872922f21dd40ac802ea77f4a043398d510c7a1f347fe872b04ee00ba9dec6731aa22e44214839100421cbc74891e322e94e2e978938aa7774c0c01752efa5e21e6c48a88e115ae281c34392eea60707441808309064e4c0a9dcc77d03a61b7a9dbc7d5275e176a9dad2f107ee28149bd879b122a238450392b31b0e27f29d9c1b705b14ec696f896ea71728145d6879b122a2384503868725654cae9959287271615aa9d7c50719a14eb699592870ad618f46c953ab874a25da9d4c36f06814e9e2c893a5808600329d1c67b23c61caa9d0c67b043e1cba9cfc0f702024e569ca8022a73b05540808309032600329cdc5910f2e02bc6b353998bb64e2c2f053978bba284402293959c5600329c9cd9305bd4e461c8802f0e5a178413b9123061144d666e9134a03f1e5418483010646407a9c7c301001a075c017538da50e3b4c9c5c1591b254e2605a8302a70f07741845385862a4b7c4ae53838bb64cac1c85381873e26629bfceeb084a137c2ed537d873e266a9bcc60117214cae2ed92d925db00ac6684e378f3638dc1a04ee98bc2007c77452b193da26ec4e592b321391f4e99c87b5145e339a23fc47f0df61f4a3edc9f50ec227f23e9c7d325624cac2a2906f07d20f943ed93790c024bb43ef537988fe1f6c26f93678dfe10aa59ecb3d00194ac623f86fb0fb6137c958847ea69b24ac65b92db8d0e27aa23fc7d30fb6137c96d854507ca0f8c995906f08fe1a84209936714aa0e149bb802f0a421f849b9934ca6cf4b6c23f84190fa61514995906f07ca1f6c26f86e126cd4dde13c827304b14b2e96589d0a5db15149b992eca6cf15141cb861501fa178c30b937326cd4a862f181270c2911fe3e992db0a8a4cac83783e907c60f943ed84df072e0fdc370847f0ac2180420892f10a421c049bb937925414cae1f483e50a8a1cbc9728a2b06aa178c0af932a88ff11fc96d83e307ca15143e9906f0fc20ee4017863b26994dee4e089d1213a28129bcc54526c616329bbc3b9005e18ec3bd850ea6eb1a1c3fd892d140e28bc4fe5373877218ec01752eda5da178a9b8c981062225a29b7c2210e5d4db665f83c8a6d70f24837c15f20dd4da681e8796a6cb) (ReplayFast.packedGroup 6 0x2cee4df89f3139e297e2928baa91c708644718258917b15147488fd3262d1fee4b789d113824a944c38a5f12a9121e24388bd0ff61bec37f937e8ff746fc1b18b3b090e22f40f887fb08fe185c6e1906d0bc23a4407e834d069e4b7c3eb87a70f2e500400692a3032e184418092a70c6a00bc141828514121f6c3e2893f0ffe25bc4c39197061a0f2a953c38500461b84953841b13fa27d450487db0f8a24e4475940918014b7e0f891bf117a2cec6e185e1069a03f424387fb28021bfc6ae842493e327c43ed87c5126e2b5c6a08a06a37f2cec45e81f108fe4b7c9909423056246fa96fd2df05620d6494bc19b0f2d2cee45e81f1167650a453285db0bba06a453e810304a612c4006867b252d50a623f81f128524bec23f81f1285222f4659941fa0761e5a59dc1f108fe344c59d933499830d5c3974b3b88fe07c4689942d25f52836660872e890f121c45e81f108fe2834a148b3b285e507a59dc47f03e2121c5069429167650be65992fa96772cec2438a0d117a3f4ca1794130f9a1ca2a17c48708fe07c45069429285b175c81d835aa853412c2eb8b9099671e4c2eb8cb29a270ac4689541fa852134ca1485d7172240ec1b08221044e008c097800d283e4c7aa15d03d06b550a62f09425869e1cba5c8c2b11721507e0ae80549acf18f415981051f4a4c7a506c487117a07c423f85db0bba06a42588221283e08840818a6514fa094c6b38a0ca83f40f41ac541983960a0a4f8c9f1140632145074487890e1f82637c1cd060207d40ce49278fb61f12243c1f1117a477407e8103283e0ac4003942516761fec23f83f70dc21c04241848708e64d849db86170c7600bc111835906c6249c1c2802302ea106c04293bb017625bc9d880e12832270c4c48c6f13a55066a0c879c924f0ac48ee8103276e18ec017822306b20d8c0e580fd07ee4ed420d802303560a24100830b124e509e4ff8a0b190a27b2493d2f1124e281aa12c8bd03e21a4c87a941ea847176c2ee84d301fa008aa10c3a51309507e0f888bd26424b7e6e192fa967707c423f8b3b1aa23de496f82b10452505601793d382060d829cec3850f814b7e37881f10dee3bac97d52b185661e5a59dc8bd03e22cec94381051a9b4bcc0064b3b8de24f4a500c21d033922f629c88bd254e1bec45ec1f10a722cec1c88547282a22f43f048e383ca0a0a45ec3f70ff61e542a38b3b0a7e4ac40f88a01001a30cc3e083630a7210a400f8085084e120c1c8879108fe1b84471939d02ea507c0ce819f03ea43ac6a6896f25be22f483e8cf51301507e37081eb039a35344b792df283e22f64e189d312ae262414788bca83f1e6ca0cc915157a4b2a500c53916760e442a3853f03e20fdc370941514014ac659d853927a5280650092b0967714fc29c8b3b090616aa8cbd197130d505e1d2898296771bc459d52a5a7fa270259dc53f0a722cec1fb8f038dc2281450389d1254a270268dc7950f22507a59dc547001a346c3508539261207c482587c106c61fec2a38423003e02143ca879108fe0fdc37087e1273a238c0ba8361033a17540e081eb03da1f54074875f140a1e6c48a891b157a23b44b789fd25ae26f459d89509a3707c420e91cf0fc52e4611483608ff707c423f82a517221fec26f85672362411c68d89188ff7505c3d294170dea07c45c88539283211fc2b594211dd614e42b58075054a1e5c00690db054a1b84825819b06b2281c978836313d63c0c3fd892d1a81508603e9419054a106c823802306b21e5c10e82210cf950661529400a5d70a9433b81ad039e4baa5c8c1f1054a11fca0c84df1722411c350835915e20b7c0828a11043a0032a0fc02f03964baaa0ec28b04015066a0c84270dfe505aa0dc5f7137d4e76081863d27394e2e56b8d40940328149c5879b0cb6245455e8a00990b32145168be6a5634ac44f754198df6505a471c34f04464e7495488e2a82f07c486d87e2a5d74bac0175415a0960032a09c729279e1e1a6bfc02d1afd504629c940fa73215aaa06c22b0e59502e0ee8300a8134aac4e854078a724e649438cd10056364aa00c6930f2d07c60f8940127fe501c29c8eeb084a137c9cc87a50ad5501e37f81f0a80b28b434354038732260aa00c1f1254e4ffe37d81f0a7974f2c4ea53fd8bee281a9fdc5f713f14d5616f82d90662020248bc7950bc23a4465841f183e2245c3f1860126a94fbe1c493ee96c72d8c56f53f995ae4d629fbd3611a12142c22b53f586d60dd44af53f3a7e2281a7c4cf8911694fc656f899ca7df0a8c655854726bd245e48b87e0a7c728fc9f187c4a7db0e7c4c74a019402273c7ea89bea6fb1f249be876127014fae2c793e98a12115a9f3c04b0019391672289a2959314fc56453e5934217dc4c853df82ba4f7a9f1c62312f94f860aa8594a7bf05542ef4e479c8e271a9dfc12119614d4603c856a9fa712c47e95297a3c628327e8c4b11fa1475e151832105b130260928cb0941b1cac8489350922f07c4349847f0fc61f04604891723ae47740928a0ca3bb17742f0863b19a1245e60481f10fc61f041b1869314864a5c31e87cd0f2e4e8c394872b051a134c1068875001a0abc4ce8a05272e4e1448b91dca52f30240f887e30f821a4c37085dd0bb603ac26988750f2e390c50293850f463f1e48a8879133a25bc9cb8c389813))) (q (ReplayFast.packedGroup 6 0x4392a40cadf131d45461529151004551fea0b87c6a8fb06dc12c53ff844e00ba3abc67b05621d5a459c2b327fd059e00d87eb116628c428c8166a8f71464327423da36208f2a19c679096650ca83ac5e514aa154c328864f046a41d2949d4751a7a4a4aa3cc8750f8151de4558518a8eb0d6c1ac80fd28e9132648e88db122a23840b884c90caa13148d949058cf22412a3ac221004506a652a81a8926712ac27241f18dc20fdc49981f0a8e7238456b90b0a0e318047c887c100ae41c2a38cf910b4a3a22a37c897081550be47a8ad7145e50bc542546d81120312a35c0751f2151a6a3481bd14aa3a02a34c2530e8e19b40da8875095645d2a33ca550f81519648a946391ea27f4385866113e95186644895ea8bf267451f8986a8bb178c0938f42a8b71694510545981420032a2bc07705c1515633186ba944314e451054538b2a11e42c74ee5a88646c477254518a8e1e5aa1ac5392869513e816944d991a0032a1ac07d2869512e07d85dca8930dbc148833ca88f1a740f854458fb61f1aa21d1b1173d4d7e00e8f3306fe04149af543fa87e26caa20c4b720d950fe2fb89a4a63f4c7c5325357a6724a7a81dc66d04a64d5c81d8e80a87b0ed41d9802ea8770ac41b082832873040c017507b856641eaa1bd0db037a2952a1ad1b10add333e1528105199e2992a19c44307e950c62a285dd0bb603f42538022a85f179424b85daa7ff04145328f3306b6178c8d8813309aa18529fcc539236215bc8048568947328e400653a9a20216521bdc37b0f694de62b4856f00f616c29bad22523414d9e79991b0a67312b400652a1895a00ba892c0212249333e2f184d5208e2836578835f04f208b22e4c2530729121e1f78796885307c437a85c9090e137c2f283f70dc21f8c300842926f210ac2a292c326f511fe2a2802f0206178a214c6f103e310a40f8848709be11fc9b3442983e211fc24384df085215142e4842b09063bdc2f283f70dc216349bd447f8df611fc9ff83e307ca07c42e484870bca0fdc37087e123064dea1a0c365068126be43a935e8d270e7c722447f8d421a4c0f885c9090e137c506847f0df23b3c98485450fae4a8223fc6fd08fd1e863ca85d11e6511fe4d7848714aa2834350869303e2172426f85e508fe0fdc37084230a8a0f8c9bd93090bc6040c11a8385155e42cc68380890faa0a3415283570ebe09641428289005e139c50289c113ea25bc4c393850f42245448d8913123e218c4768a470ffe388468c8f11179638ea4d7c6fd03e2172424384df261226ba506c6fb0fc126be2118545254121f696b86c3086e26ba0f8c5c9090e179423f86e10a721584301856723621804a188ccf0faa1e9c3af9433141a07c400483e507d210442f1879701d6448c083828d005600a40a6878301c6293400b820d0492091412382e104020704503887d13ea42e49fc88e890fb25a44cb933910fa4ea2506d4310b92121c26f94330c0214e42f286e10dfe0fdc77590670bc628349788c3326ea27aaa09c1b705b9333ea1885c9090e137ca198ef723ee1804301853907ee1b84a1781f100120f941f484110bc6041c0159413199d50bea1885c9090e137ca198ef723ee180423f83f70dc250bc37f8ccea85f46c4a178221149950ce37d9430a54f24641528247254d2d2632c8b48a8634d1c243542fa36240ec3c9867b25ea3cca81dd36f0ba640eaa02c6ed0de610aa9a6c2490e5d17262e494330fae172424384df2862172437a9433285e121c8d8863d0c7611fc2e685cb0bca0fdc3709405005e4f249788c33269a4fcaa02cf330f264dbc1fb86e1005e08641ae836325e230cc50389eb280a1ee2a19c5c9090e137c3ef860128634d9ca17c6fb0b9150a612482828b93172431b87e09fa709ec7e945c9890e17242f283f70dc24deaa00c2a31a0d29ee1c28a7a9fa30a8c9af45c99fa2172424385e50dc210649d6c60117594e4e9dc919c976b281c5da8a049fa317241f484870b963f449e7802f0c7a1f822e4c48708fe07c426f85c9272610a481e9400a72717348d8903b8fba40ec79947dd856208741b04487890e00242a283e507d220743ee9392a397364c8008ffa903b1f042f08e910f2e0d3480047dd890e0f941f488bd0fba1514004881d0fbe1bec37f91dd1b22007c21587a527592be631a8639005d27c62868784903b121c1f285450bc203f474883e9117a1f7423f83f70dc227c431d8637005e2be437d91cb103a0aac9dd51cb992225ba40ec987051e4bc440e4af987d210543cb8023069a472a4f8c48707ca15142f080fd0c2e0fa445e87dd08fe0fdc370942913e21bec37f86f515f20aac194911095f3465c57c542987ca151474883f70dc200bc31a86fb0dfe50a2a16c5f712f550a637a8ccea76b27044e88987183e255240ec9fd25a220744f549f187ee1b8420c841500461bd4144861111c60d8c4f8539387ca15142ed47dd890e0f942a287dd0bb54df619082da9b1f40049c947dd890e0f942a280090fba1f8c2f08e911b1d4c5e1cc8996a5bf4df43e251cb85121f3447147dd8fba121c1f483e50a8a178496f87c09e071f0420a91ca96772cec4d747dd890e0f941f488bd0a8a3a441f186e10fba18ec31b802f1e064ed420893b90e014b7e1a687969e070fdc20c8f02a54f411c1ac51bfa32e1f227e9c2770dbd) (q (ReplayFast.packedGroup 6 0x29143de85d89cd71f0439583631d3538866ac879b122a23841cb85470a7e15143c883bd077e38843998a450e9e1ef40888fcb1eaa1764185831b23e225a44b580150cb239aa2ecc1110f36247c3ff8915157a238448985230bb21e2c14e829112d2258c34486871b8a2f5ca7345d990f2148c46485d920a725a432c896a9eab265c4cc899112be264c32c94df06360a547c34e6b92d2003434481cd1cd517663c88365079a29cc0b18057026a03ac2ec910d067538863e0872b1aaa478c124822a9ab31e4452a85cf11a531b63f087e3273e1c0463690532a923d543ea4c6d8fc21f8c3808c6d123e1ffc4898a47122a21e44318abd11c24e7c6ac9135270a388495e935329d617740758c3912d225ac4b1909912c953ae52a874f25854d4e95e93910732260c4c0909912f94b0e2f287d50f7e0e5c8a252bd932e26644c88993213319647c34e21a26a514c6848e2101120e5c4af831112ed35663f087e30e0231b448f87ff122a244c9cf86e10faa0ef41df95431ab23d5652191489ab30e5c43c8863157a179452a86070f761efc99682351ab205d47aa914506160c6c18f896312ca00344a08c15002a028484c5145846a3eb44b4896b12c6259432c85251846047c7c38dc5080254327d6c29117760d94a4a819f067a0a148a24f55957a265c4c8895f26a64b1c6e28e5d1e3a0c6c7d68f54a0a74b0c82985dd0756290c2ed84ab28f2291438d871f01ee03ec006802f03964af2829c7e114aa18143dd87bf036e10a4715954b005614748298905001a0aa416f82d900da07fca75554b836e1f54a74d37707814b0e961943328a634246be9129001a0aa40258d070bba178c38d8a550f7e06dc9bb4e218dc24b0ca1994531a12362c0449129072e00b41768983130225ec4ae8e311c420d944a18a7329d201749d1873329bd552652a87bf2a8f06dc8eb554586ca25baaa1d2c32866514c05782fb001a19ec683539f8a7218042ee92d90756176c07b84ab148a4e7aaa0c323016952ae2a387950a0e40b42ef81b51b1d38f610894aa968f0a4456b887926b238f45a3553f9b1e368c2ef85070f0554f6285850707ea0032a9dc02b00521e0aa9cc5e327424f026aac7771aa954de38b80f70bbd54d633094a4aa672b5c9529358a30b142c8c25531809632d42f184d50bb954be3379085096e460a9f9c91515ae4fcaa2ec3ab224a12cc1d5945d2439387e0dc8e1e9cdf198c33287e91e7639bc2ba552d888e4d8234ac7930d2a0b62a95c0eb06854f5e9d193d7001954a625888d2aa273d0ca8942339c3e1aac1198258aa4f1794a8a5525896224428b9c29722e5548e01780a5054641fa8a3c0e7228e415a073c15102b6039aa90c53f0bba0554a2952bd854e4af28a0d2d12281547e3c187d4981b514c9b091230886303296cd2d929e5547600f84e31839546e1dd800d1167151c4595519824a0e4aa8bc4d50bc554565cf8f9102ae364aa79d4f3173d08ce3388232aa2719b4972872b1ffe1aaaa88c2b326cd52fe25894be91bf237c96c550f8a62189451a4e7d86d62b5c43c8f81067a1ccc73e550d853a52aaa0dd41b13554d9e2e69366aa1728d43605509801212daa83c4472936462aa82c6c105ce207a7e2cfc51edd540e4e5898129fa253aa80c98b13aa53f44ac54ffa9fe273aa0dc9e71376297c4e552b39f02265a6c5c63702b6055c9d485e28fa71f4c9f292b31b16506aa7fc953130a53f60b88ff0a9f70d9418d829115894ea6a2993a8a9f30ee4a7bc757001953ce6c98f90917b19e425988bc997b1e440828cbd20f55206395879306c150d600e943481cb0cb4a7980e4a87f26cca1f9480a9eb0cb407494f383ee0b82482c545120953c64ea93cb15be264aa77c63d264d53b6051800ca9d716bc24651bd8fa246f42f154e98c6e00340519452a1b301e486c54e7880252aa7facff50fcd539602e8a48a9c74e647c84887910e3f82a70c78d1c41537e32c8a9914921a1a729c56b1ca6523a7f6ce890ad5394e74492868813254418e85e50c0229544de823500c630f47f985571ca6386c20488031fd9537629f85dd28a6012c80054db92be0c744a254d9844241eaa6bc2770326077a6facdd51be95356259800ca1b314e486c54d384a6093c10051778c4645daa68c4ab2399533e32c8c12a99b0d944ce54cb948a1f02a64c74f10fe0a248c6872f0a0e1e1aa63c53f23e1352607e8d4922a14cde0db9336a98b0eac00f947907160b6416f81eb00e2048c00685df0cf61c7c0ce54c380ee2912a60c1b7004552fe469823ca97b463c8d854bb857a1a2aa5cd489236152de8d88568a3e315142a391f086230c445e654b584520672a59c12902560b6a685cd0b23fd52c64a28adf12b152be01c8068a95b169482a54ab90164a0e70d92830fcd28061588a00a9530ac41af54a784f20d6aa52c291103d30762ed8c1d0bbd528e02b8c14a94308641ac549f8a4a25ea85ed0bd1229153647088630a9a2322a4ec0070101526e61a92b0a93329542e585cd292f0e14110936f0f260d7a7c1c8e111923e0c345549586ca0c6c1e5549384821d1286ac2ad21a9524621b8da8a91f14e42b4548d83a200baa45cab71b2928b63c08a2d0e812f962ab855100ca2f92a44c37f036e0a9416c521d801619e490e54878356087c12c54858cf212cc469548380da) (ReplayFast.packedGroup 6 0x51928f6c9cf14c6254a82dd0e505be47cc1b187a3122a21e44ce93bd067d3ca64ce898707322dea72dc0eb1cb61f546c9839716f6362e0dd935a96f72dec4ce887b193f30e44b746958fc61f84119847c8bb3002c3378c9e846729543a994470dc206e435587d50f7e0e5c9bb8233050a07ec34a8b7b133a221417dd49512dd079e3f08d091b16079c2ee85db1b264ea417d91230096388478b801f024a468479484b70f821e5c880800b0d3e4d8415a80d305c1079e0f387e085f7342474d80af05f64a8453b800c83cf1efc3dd860514aa3424a2386fd03721aac2ec93770f2619c4a97937504664afc0fd81e70b0e0c12606c60129e511f610a87e30fc21b8423e85470a7e14e43ca8791181a416ca9d9323205a06b4a9f505b8a4614e429f85470f3624542a28c3320b632d4885ce9b001a0c843ca8791035a07348f6505b933a25bc3cd891318665292606ca550c0e4c8c0db8389253911f610a847d2a761c04370910b181a17742ed85071e524b6482d4c0da216085423e953b0e021f8c3f086e10c021814303905b230a3032885c21508fa54ec38087e3262217742ed850722161e0c90892c32606302476f8cb0a5874e0c3708ed728a602a496153118e0208543f186e10c0229549889323267f0e24aa353238f36244c619899d25a252944b753118c021b84a2980a92a924b0e04491e38f36426648e88391eab27044b78bef12a93ca6a2991230096007c8c58443096d11f610a87010fc61f84370847d213217747aa8f290f362454489891d11ea291c41c905b0bb64e0c61992d91f2252b4015805723e653fc88691e30f820d8c9cb8f719ee225528f1c4970e66135c38584b707aa45164e889f5130e1d8c8b9510d92ee264ca7e8944a13311f43f18a55071206dc8eb8601042a1f8437085d920b71e6c48a8c33196b45044ce45d994aa34246c587bb29d111f610a8c330e021f8c3f086e10bb24e0c2ee80eb08123ca489a93851eaa11f44ce8365196911f69c2899d0f3a245443c913508f93d562ee94531b16448ca6e8ede9e53396c0299001020e3b7e67c87c08bb31f8c3dd85d89c4300ac98845d98fc6181c3028a550c02179410a87010fc21b842ec802d00523a6c9c28c0d1c4132d64b18f8712c93036a298c0d0b3e32d40594e9b877a1f522ecc7e30fc21b842ec802f1cb64e146c585e50c02388452a4d8b9b16342272dc3bf0fa917663f1860714aa18042f287e10dc200ac71b85d9270a0f046848e218f7e1e7448a8abd133a247c3ff887910c6244c89a8e209c6f00ac00484ad020e178a2ecc6e1042a1f8c300899d0fc21efc01584290c0e29543808e430f2e30d433e8107033606442f18259222e140c14281fd091a1e6c48a8913123e2af443188790ffe176466ec31b12dd17663ea83970bb2167c96145d9a92a396c1e8425d9d02177411cc253024a008a10ac7e3042a511c3a3866d1c3e1aac52a921d037606bc740838d024a4c8a10ac7e10bb21de43bb87e30dc209743c887950a8a14e429f85470f36245448d88ed1d3608543e7823919ba00340d694c5148a4a74a3c83630956177c39780eb041a38dc3c5914099bb1d7c4cb89991322377c0178993001a25dc85c86bb026e05ec0e2852b1e7508e629f83212a4647c210ac6e10fc21f8c2ec87770ef2097429c853f1d361e6c48e8839123623b448a85470a8a1e5429187910e02117c66e8edf270a00bc10a87c12a6e291210ad1350f36247c3ff891510f2218c38185b506c623249a9833d20a63ca419f823904293b7e3bb8edf148a1c5c2ef80f70f9e4eea76fc7790eee1f043e78cef005e00349ec8c6e99bb218c55e875f132e26644c88ddf12be00bc85c831b1192070472a8cdd2482251274dc5470a8a29542e7874f1cd74e84006425d8bb21c043f186e104ba17741d585db01d61c8425587170f2e10a43e09479051a01441b190012a42390c9c2879d122a21e420492bd08fb4d4c19f4409a8e2523a12ec7e10bb21de43bb87010fc61b842f2860114aa1d3c21484092a920e240db8d7d03be267412e879b122a21e423e830b23e60b6400a8793040221fc526944e88fb11f4146878d052e0b7c82d897a88fb4d4c23e84b3149a178c106952a88fb00bc93e87212a710976a298e6b015a00ba10ac2c114e605fc01a811502730f2c1e6825d02720852204c7e314aa1d3c30085e50fc217643bc87770e021b843df8409226a4e143ce89151226247c55e886310f21ffc4ce847d1c434d4c8a2447d8dc21e7448e88391226291c48a8863157a117ca298089005e029c23e8beb12b911f6897898112f639544a144098fc61f843e78a550e9e10a430386010e021b847108797051a0ab4157847d0812414c3cd891510f20a341b28e430966293476f85e29cd750cc006447d92be003418d9433257910263f186010dc21e6c48e8839123623b448a8863157a1f843e78a550e9e10a430387790eee1d7c3808e210f2e0ab415780851cd600bc52a874f0852117c3708e43096624142f1842d08f211f40aa814d0d76038420489e69cd725ac00686bb085a2412710c7930e424cfc83f4c6d92f625745d889428bb31f843f1939f0e021b8463687910f2a15142a387d51ab217647108a45001a06b4a624e21a8f212ac39445d99ab214fc3cd891510f20e5c3c88e21226a4e1495e8e6b0e66))))) (q (q (q (ReplayFast.packedGroup 6 0xa444b752cf8bee4d6449592cf10853896712893886df44d44b7898712aa4d641b7830f00c63b32a6ec59d1e2e163aa69c843023153163728c84a7070a5c464886d1b194d4e6ca93499baa24da594cb29153508e699182db05ba2ae411c53418546151c2a2901923b233a2991c04502460202410c3250f5a167499143af82e20e7c44288d91272302c1e888210caa0ebc644836706d2098c28b880ca66f0a343c68a6f94de0b6a991c2a305b604c40408009244a02bc3bf8457154209f49a040e592ca03944b95311928a4d6458e8fdaa04b4d6449588430a4a4092969c95b1c6225d28fec993132225143118f5e913b196420388de81cb188c5b1404181ca010444e85390c021e942b58b9f0ad2048c2148a45280d451e4c989b71c62252a44ec0e500821f5c44e4f3f9c62253a5d1cba313e9328ea9c87910e5d2fce96989c097bb00242a391450bc5227607286fb113924ce4e0919725a523be4fa89c113d61964477489d913a039437f89c113d625bc4fa8659133a0a44072932311df274495792ab23f9237e77c8550913b2274072899d13ea27ac32c86ff11de237c4d8489d913a27d2477c0e5065e1bfc0209465229618143038a550b4221d499b48df938245044e888c3255e297a468c93328f122769c180e5065e1bfc4f5865901ca01044e089b105461b8496889d12556239479f88750716181444e84ab194522769708c1c808327d407286fb00811d06468901c808303949a980e50dfe281c98887df008227444f589b111be25bc4c386e113a20c344ce939706de0a4432c85390b6a22743af8b4911d223bc56b886310f22324a1787ff06fa1d0462d8c39289214c40d18138913b25bc4c386e101ca2744186899d272e0a4432c87d50f4e1e947108bdd10da220c44e8929178a25540b19147001e2fcc2368c8097bb238456b81f12a4e4d6246fc9eb0cb201044b792ab1362267407293110a721b8446f8b4911d2238456b81f126b217945cf85691f22169c74448df85c60dbc14886590a721b843af87d50f4a0e5c1df88df0ad215b42f2805726b24d24495826710ca23ac42182c70d8214bc29881a317b9525620389b0a8cb14fc2ee85db22024c6aa29c3ab0a7e176c3cb91010cf648940064ba393a227044f58ba313614f6613e81dea78b00ac9e253a989c61d72020c0410df6039278dc6710c8d01069d4853901ca1bfc197945327b24ea478d80e50dfe0cbca29946525e2504ca1a8539056e1b842f291b1046a1e94510801728e200341ea9495051a27ac5038c330f6244ac4958925196e21dc4ce898715320dac1cc8215067a01040bf87f0a92b14e4a38879727660fcca6985e303be00a40835471854e35cc3cb819729a5514e29c9452a8cb039429c8d7d065e4e0c37f94352826513c00654539dd64dfc21485db082a1d742b3918ea82751ac1548075282646c2a27c9051c6e116a78dc0e50df63c6a9ecc7a50ad13c6e15180e5064a4ea429c87df27061e5c9ec8755186a10a4a1a94330cfa065c0c88aa11e364c2c1df807b016950ce15187971c6e0fcc8a4910b15c14f6615185391afa35ec37f937f0f4a4f062b693bf80ea00329d4c0e50df64c429cfc1271961328e4e892d1255e328a9c2c2a721f14c46988938381ca4d4e37f93238f4a452a77ecefd13613cfe57080891e7d4c4650380e50dfe27ac8a1c9d1138226c4952840722864fc292bc19f00ae4c2a8f6c5992295239620382db05b2015c0cf88e4a3b3062c006514b8a7e452c2c75181801202ca79fcf3f0af207044618301051a23228a5c58d2202442a896d14b12e91d864df8761138d442e2ed91810bc5416e0dc82589e5329542e7874f2741368e1d593c10bb931be1cc8e3081cb0394502469f80ca539223ec1ad05bd08ce2fb912c842b0a5c1b58f810732495a072c7e3042a11f4a2380e50f2208cca9d902d15ca295434f94ab036a368c3c1469f8fc61f8410a847d288e03943c88233205a2b9452a85450f2a079c00f91450bbe03ac09287c10f9e1a7c6d1822f0dc231bc7944ae58ea606cc355423381ca1f8c3f0821508fa511c119879116f61f542a385450f2a442c0dd8e210d561d443de8ae519a52dee52a87bb037a1aaa119c0e50fc21f8c10a86e10f36245443187d5072e1e543c8847d288e08cc5bd899d12de079c0758bbb003e0074669819f005a40b4710822f039a067272dc9f525a227f4a9a896e981326444af8bef128903963f087e3042a11f4a2380e52a7630343af86e10dfa396c2ee85db0f9e03ac6c984970a0e1e0c848827523b216ac8f68f290376416c3c98c09277e1aaca7a873323e651943d1505ba0b64b0e9cb899ca3db4eec3cd8c090f821ccca3251d98dfa1f842ed91010bba4ea49b091230b66034c068812504021a7c3e04e5b8fc6085423e944701ca54ec3708a550c0a181c3a981b90d561e4c33791450bc603ac6c98e5b23b23ca272dd35b1cb5451628384b69cb71b84075912316f60e5c83f4ae58f822b6434f91448d2b3e44a1a8ad915ca1f020f3cad90f821aac129838c81cb1f8434a85db092e1f8c2ee821508fa079c3708e5b01ca1f528a2c12305bd039637e94470dc203ac79493790b5606ec05d839722a6364c82d8793051a0a9c1548c090d560034072873307aa47cc3d18913148e26748a291ed130945164898a47228a) (q (ReplayFast.packedGroup 6 0x2634330878e93370dbc4cd8c870a7e17742ed93231c660c94151930b1a0e06b41f9867c9c6714fca6e9464990f266c1b78c87064a0a8c9a085dd0bb61e5c99183f30cfa064416e4c87a89230cc64387db29ea2672712d3dd1305302e4be894b0626302a6fbc9b712922fb44bd4c8793ae268c4ad8e47131a1e3e14b878f17d9266e1b78139133614fc2ee85db00a623bc00e9123020e163c2ca802b0b3a42aa4cdd449027230cc1b78a090fb6208419491f10bba176c02988ef003a448c083815706060a34643899913264b1c4cd4c879412548466148ef87621f04092838c9043282489a8c8719861a4c71243b189ae1d621b7c139289201042f287bf06de0ec41988b61066228243ed899d13ea270496889fd255e32246fb893911724cda1d8c36f02721eec3df8a5500820ec40de86a70f264ad21d8c36f02721efc2f29449008223bc410899d14121a4c1d846278b3a2aea1d8c7db191224f446d893910de24dc61989f5138225544fe898702e20a5c1898e330a56194417583b10c4e28d2477c7bf14aa181c2f28a091da223bc643828d25f923be3ed88ee9da30c9415193410f2e0b6c61a808091df25549578b0919110dbe09c87bb14aa181402088ef1da223bc09c87bb14aa1794a24804106de28243ed946123fa2824a308cc3052206e435386572a4123bea2e9449008254ac72f832b0f5a16a44b7899d052223baa95d4492a4f2824a8cd519133951864b2894128c2188c5845521873e38966448e25228d54661cf8bf2a8bb04e452a87bb0c0a5124020945d2a323b4619981b90d4e1ab43378ed1084554661998b61141226743ed8c3329eb3224a75d141126d0dbe0dc853f0d4e1ab43378b930b3a163c2c6844706dd5176a248932a89b083c79d4c8793264b1c4d18945190e25daa24c7d70271451e8a38964a63b3a8c57e89289a3f347c4db436fa892442a09cd31d02720dbc3d4914a910f05c4443436f827214fc1b780410b3a163c2c6844708861f7c88594490cda1e5c026800d031e065435486a708ea1d2c38b87d51f960812a24d53119a212dc8d09256a63b1f7c98e813906de01043d685a10a7e54aa98eca0729d604e2988d4f512dd495e26b86a497e314c45f85045836a41128c8c4df0d4943e687c89529337266c87cc6231bed43be5ea87e49ca30c34189894097930e640b8809306262fb4439886f1072221406283d1001e0a145e441398272281a163c8b9058e39446114de3917221bc61183f9190104e64fa81390fbd20be417809a995301b416d4ba58d4a1a9c98481b9035e45d209ccba506de010409c8de3064a0a8c3d685ad1c461e44336906f1952364c9a782db037a5462711c2a32085378e711899c858f10dc292886516a2210c1638a5f0af2198c332805d0292378a711c36f174a04e44e085f726b224ac711865713a225bc29282911085388e0208e2328ba151c2a292710019388e2fb93591cb6249209cc13913820dbc7118331008243bc3c887930cda41bc6548d9303764392877c0410bee27449f8892b037622e435483f71fa9388e09c8ba5008216b455d4139933a27041b7804121de19b42da870306d617dc9ac892b124a24c445c886510de21dc3ff90f912fa259418683991cba316c7118bd71b6e30e4a2481c3027143e62fb9359125622e47ea83f70d52067c9ac892b10ca25bc1b58c5b130d43be1b5913513a24c74292892b108619844fe5025a79e3ffc3974ca99952177280cc5a921dd2e965d287de9bf316a47b24cc3936e271c4b18949073e3a946fc8b10974b0dbc5d28cc306623b42661c36f19861e542a38545001a0cbc87c4cc386de3c6ca26836f065e549a5d2cba513224f941b7895f198643fc9884cc3974a257c4c8836f226a3e6c8b48944974b0dbc02092572322270487f8ba50f22148c2a3854519864764194901899871aa41fb85f719852e96a90836b263a24ac43292a512de0dac1488ba512a619848125191864a0a8c76890f904724d048c8952f8cda32aaa90c66d28bb51749a5525786de495ca9788dd065e0ccca904e51833e3942661ccc326b154ce71087d4aa5f0dbc92b80410b521ea4a90952b0f221e54821552b9e36549ca26c66d28ba5132a93cf1b008241bc8c882390f260aa4658801f003a049c3ad95270bb546462ee85e3224a135430a91910eb604c416d87930552549e98686a4a0df00aca9d87d502ae41bc2ee85e3224a13543ad84b70cde1a92a90c36b17e65484a8655238ef200baa90d135263a54cc495888310ca2e94890550d8732250a967c18f0d4d495e8a1916986663b428a1d39112f6252418991428bb317742f184d5096e2f742ec5143936e25ec4a48e7b18972bf45f6c29706262fb21b7ca0706de0cbc4f580410f5a312c2d085a92285312e4fa8c4b133932a62f1912509aa46448b48614989727042fb836f00824fc44958931196e22e43ff92cf1896255432c85f71362447c3728a9b1952495c4c352cf938217dc9f8892b11720dbc967828d0f1a4cdc14b82390aa6015c16e82532322261c9a085dca59f27042fb93f112561964968884286df4b3ca86836f1381543619992ce86df0ca44b791350bee0dbca7acf9b12894b3e96794eb8082312c8a585a1138217dca75892b26b153ae45c896f29d33f6c4aa52cf93ea4b3ca73c65913d54b3e4e092cf133a) (ReplayFast.packedGroup 6 0x2b844fb89829eb326f44cc80cf0c2e27348539362962326740c389c126e627447ac80cf1afe33b44b78a0915c20e7c58880891fc624e29c0c32f019e35fc37d81bb208a077c101900305160b6412887931e5d4dce0c380cf13823d6430b8a0929d646fa7acc7d71eb14d964a78981186f309461b8bec9eb3033c31e863b0c2e3d649b2937312e54d9606786170c7618f47ac936512ca4dce638802ea6cb033c30b90a78bee149456f892b125e22e45a8884311b63f5460a83d7053e0a7480d86510fce05c441180669eb3281c7ac89d10a4a4ef440f8ccd124a10dca1f4f599eb225944be94f115ea24c42d487ff223e252a7acc52526ca2bd42d490a7285a250c7ac8adea14f149414b881f124a429a9b2d1350bee04e2072c97512e617dc0724dc7838242da638c3bd2421061e0c38a0498c30c9c92348ad954a297a1eec0fb0269061e45686170b6a31c43c4878b26e626f44e6899918c20d943eb89fb270236548108939126e2d4443c8e570aea0cfc19e83dd1cc639c40c38dd098c34dcc4e689bd0c2e27e49fd89990f122e9c4958c6126ca22e45a8857509d6371a9eacc3712514e363a388df1ffe1caa9b9d3730cc219643ef938d02a627ac37d871313f94e3615b9526a6e71f5c4e08617133a2744503865926cb1e2415b85f726b2318449588b916a237342ba4c1f86ca307a9b1c7d713f131c64ce88ad1382185c63889d10a4a4d4c50453418df61c4a0a9c5a9002a1bfc27f864b02ba054c6924c7198e24cde3eb8a06a6670c644a14c798b5231e26f3c30d18b60b0c0d18de698e326744e092d118e14cb626e851ca6570ca418353278a5e10ec666530d80ca17e42a9530380ca154a0a1c527028539be3c48e6ea5f314e497c52e78f864b9a4d7c2a3135d4aee3a392baa383001c8e04b7b8a7e4d0234acb7b0d2949ae300926aa5fb1d3ca4b4b498dca2d228cdc451233545e633c9178a3d31bf48f4515d865a45728fdc52723f548e615792389097330c425515f855e457a72ac3191ca936ae3c68daaa5f34cac2b452bfa39a4cca95bc01d27dd4a9e01594aa9a93352401152738f8646fa651ca4d19451d061868740a383470408644098c021022506c2a5141949b60149302a4d74e3476751fda05a4afa86ec67721b940862fc90209e630a947984a39a05a28e28f8c021254d46ee2b39406a33719d49b1518382be4c9a8bcc79126c94586005927281c70c9c071515d8a6e49aa898c5e72261455631b9182a25f0a3c8974e4183ba3902685c7951a15436630190d8a2771de4a7c4d679ace299287cd32d075542ae0af9372a09f0a9c95b484b84ae212a814c53d2375304633b8c10a03314dc8a650058cd645527fac57324d93f16271919a9ea319c48ae4ed18a7245e2349c3370d252b963388ae49d9f1804a474e4f8a124be2719c02d22c137d62b3904e9bab0f948024cc384ae40a2638c2910bee3d446384c0b873a05a457b48df8e8e393a456c0cf140922a686a81cd077a485240ac6250ed705a432844a190d620542ba86210941189e02e85251b8a46e40d194e50036202c4548ff4874f0e9c3b587ca875f19843718dc523722a9c405881706df1d940e292d685ef188c68a41399ea24d62067c13906de010445680cf174a189c1d78c0b2296168415b899d138227ac17b8954875f0a8caa4945285ef26c4203839f13ea446c32c9465130e179452a829706260ebc46f8235196e21bc7e28a9a819f010409c836f115a033c8a585a12a5507e69f689611c62251a067c53f0b3a163c2c687ad2216110c88b84ab05ee0e4471a8329019e3c5c0fc81f30bba29543df87bb290e09640068727009a341a17bc66d0e8e3b3c683804d05ee063c15a48ad9816330c0208dd52032010409c836f1baa2e9422f8c0b289226744fa89c125a227444aa92af13d619640b88d95127224f445c8b511086236c6e28575053a0a7c3298cf108761fa44564df186ca316a6eac0411bf254aa5d2c66d0e8e51a435347138cda1d1c5d2436f80820dbc7b3836f28920104389832b0f5a16a45048cc393ea267496889d113620e7c5ab499b835e0032389c71313e9208641085db26121aa435687930ea24102410c7910a8a2a4a389d44914121f6c4ce89fd28be1984a75436f86de51244cd87130a7e17742ed8e330f1e012c8d08cab2a4d1e3e2c7913b0b291c4e4cd836f0f1e20844ce8c0b0e260e7c8a347138272302ca248cc30fb61e3c4cd836f008237c438986571d560ca48f887ad0bba176c3cb85ad055a4c3435281e714721d4407b84b7016a4a840e88307072e4b9c49f87ff25aa1984751896c8e271f6c6f8839f25ce24dc49f87ff12724b54194852516a218cc47a8b510a4a210c6ea91f1053a0a7c4b685db0c46125c2ba944d0e2537c629289511282254c31186611be9302ea248a0890430c949a085dd264606ec985478f933a51244cd836f0d261e3c973893f0ffe20848a38c0b06c606ec1978df09043512409c86930f1e4b9c49c8b5110de37dc4cd836f008214944108ed1052e2fb487c89509da3188c9ea81bb065e37c46a2c7bd1a8a21d26f8c2d905c21e5499185dc90431a4c3c792e7127221bc6fb8525127e1ffc5a887db226a4b546f8882121f2198449489849be325044ae80931cad321e96889d112aa4abc6f8478f93ae27ec4ad8a031c8e))) (q (ReplayFast.packedGroup 6 0x1ee495a82db036e31d4506801f020602ec99181751a4a4a945d147b98022333c4808c330f961f5c978836327fa14944fa8a07130e2e8c3dc8af50b5224ac4978931046625545a888db0ffe0a6c14c8313012605c440a857907a60f341308f3a9ad30a6c3f64d018f32039415283b724223404116824726bd34063cc80e5076e2b843eb92f1054a0d84947805327763fbc9ab85e5280e2e8a3e5c7df0f961e640728ead00211f2e3ef8ccf1202340433e879901ca00441c182a5065e4ad416d81b714aa2834a1893230c2e35fc0a98d69141241443ed83970f9624e45a8903b9382149495585749a031e640728011054a51440088ccf1a013f563ed87ca9a031e640728383054a4ad40db8a5518ea283486d84e109ae040c81685db1a0200327afc3b501562b825a7c525169d333e480879901ca333c3eb94489ea750fc0174ccf8f3203940088ccf0f2219e433d87df1a930e0c6a494d90019352652a90db0e9a3522667c79901ca004466787df1d5b0e0c8274ccf8f32039466780109a03366c3254ccf854a1e5c84b91f897ff18f4a8d490192021e6407280111a022ffc75686fb199d3ab60dd8010999f19c43c8879901ca00448d08105054a4ad4197837f199e18ec31e87d1005e0d8413782770405378e00f801d0eb52ffe008879917fe0392680c2a5118b19b44624c75a08e008c07e8a0c97ff0a94462490180221e6407287f50fbd231637d832f20851fd615283830fae1db43fa88c50f7618143038a55286e4d548248547020a41ec3d38ae904324dac35648c58706436c56c87510ea603f48a88ae91e62088c1e4815f0056334a3fac76d07060a9419286fb208a0b64a1b8ad901fa3cc23b6c66d0e8e50dc35584290d4d1d062e9835c8023274400889f48d6f19b47d286b7077600bc3bb95290962340235bcfa502933f3c9fd802e80231e64072801102922ffc3af89c10a4a378c3e18a070bee25bc1ba88c5051e1d0435b86210c4a1fd4480876d0cc23d4a3a0c26304da09ac3a046b7851e0dd42fb852518ea2d442ba86b7108523161ba85f70a4a3ab430b8f5f12aa261c87f87b525562312756c265130d39be32784ef1bf340fc3b64de38f32039400881490fbe2ffe3af87d714121f6c336874717fe1ca49848a569a032a2c398902d23792ffe3a3866d0fae1be446f86a50826107481d91cd28cd2ef6799822c95cf3ea45074149829225ba3b4c66f001905264e08149127224ac3b487d727fa23c65d38a068ed32ffc50446eb85560c0234fc43b28a90b1e19490eb0d3e0704756414992de052416389c100222d4443785251a022d4445c85250cfe1e644aa92cb255e2ecc5d583d70bea1bac206889511e105264e080110f3203943eb896f16a222e42928bbd066645a450393fd255626c47ea857907f202240a48ae7130d05265a885250aea18842bc814911723974475828f061a28d46f18e6f0d890b1e4b782c7002227043b48b5110de1494680ca09255e2eac2ba89b1087a10ec87f9461130d1da6163879901ca23ac5a88837190e3d5434f80890cae1da2163c9c100221f5c4b786fb11d62d4445c8525177a02f48b48a0727fa4aac4d88fd506ea397468086bb0d8615d41fc81490cae1e2c3108a35058d2ef650388b929d12b8e14788428ed32ef41d3469f997e0ca4a63401192de00444f5446b8bf205b60b68650802300444e843a78556305a008d45d13824abc81089f50cb228242928df9110a236449c82f713fa0e9c955911b136215d42038e031186231c4708abd11421a1c54d8ae308d6090400843a7a8ba4abc4fa8a09074e1a7c3cc80e508be51343e58769280e25540b88d611d1e0dc40b3544d8dfe0e5c8cb82ab06521eb469e929306060c042d48a5509564f7c05a81d1263d37e62928b51175626c4a2686ff1bf22552a30c28f074a0c34640545d8fae1a7aa29cc351d55513645c883710ca395234fc96f0fbe281c34f89eaa8934fb489dd2e927f600bc7d2d13b056604147d2469f93821e6434f80e4a87f00a431e8c792a35501e2d48f658dfe3d9234fc9d125a24ff41ba869f12562fa43dc89fd0e664fb497493fb005e1de4113913b020a52029fdc0290c7a040c4598b91001a31e6259847e8d3f0dd445c88651faa3f6c2a9840712aa1a7c63c89b0a2771de4113913b0cf24fbe2598730a7db18ec7e784b10eee2a2c816929f0bc644949d493c986aa1cb234fc9870d3e316a737c3a11cdd4ef689293a8a70321946f353738f921f141cb875f0ead4d8e14783a5061a534a84bc679212d39ce7398a3ca59b1bec79750a78df62aea1d6c29707592de62fb8abd15ae2de47ea4fe3837641146ec4f598e8e51a45d294470d5539c652a85dc9bb3082c103827103bd297e0b8831317da20cc7f849f78b9629543dd93c881cb039450244c782e205bc03340e581ca27d20c3c65f1eda1fb4405883f06ce39c467e40e5933a27dc3308659019e185c0c384c71afe33b407287df13d61bec5d292cd139e280c96f893916a2395c0448ae127010396067897512c60394829896d0df61c4c0a99518898f1f5c067861713a2270450386650cc619641b585f70f6a24ac49788b916a2236c7ea8c1514be38a43278033098e3762588c3251c4527de0678617030e2c444de89cd133225ac2928f591afe27ec6768d95127224dc5a88e570112) (q (ReplayFast.packedGroup 6 0x2f5c3a2493b810a033c6b58617002216841998b6111821b847018a09130e27d449d82b713821f6ca10893911d634646198cb7126e26744f589b113fa0a5c2038a9b1192361c39c8f6e9df3221c4b14e038f5e28244fa89c10e061b844ce89eb1362365432c8407127224f465b88db15361a1c701901b292524ee4e089f5226a26744f593972a8a261c4d8896f1b2a19641868407127624e449b893f1f0621bc3ff901d0c5209a45184d6b8fbe004404280cf0c7218d46b585a10b0a549c756cac1160a2b826b5c329010a35ac00880cf0c72185c29f8af911821eb40e88c3314121b843ed89f5124e24e447586bb085a164405780a92a4e5524151930f0f2e06b433e91cb07e617826b5c01118a6004404280cf0c7218d41948d6b0b0a523418283070f260ab415783c704f20a049f7800c9ad7004404280cf0c6a14fc57c81d11ad6549c6be82a31582425c72ac0af001935ae0548c610b2209e41409101210a1cc2042c0850fbd2b4e116835c8ec33c5c2c3c5e322661772042cead002214fc3b0949b010a28242c380110b3a261c4fa8ad30c2e508449c8937127a090665b88eb11b609022c3cead0ec2004429f949b010a18442c34c41a8da1652120c7db186627ac88d86bb1a3227f44e0852b22362f8c80d89b1080e2a6c21886870482292a569c0110b3a168429f949b28ca18143038a5518824734040842d15a531064c389eb13ea446c4fe83a503212b4e2d0859d002e4c6c2ca80b30052056c1ae87dd23e234a443f81df0f55161e29f8cbf06522a0c2c38af915a5161e2c383ef23de0e9a569c329150614fc65f85a10b3a005c2ca80b1005e238c1f9800d039a3be2471c5db0a1e181429040859d5a1d84008853f010a238c56986170c7202cc2c8842d180328243ed9421127222e441b886511d6300455d89c10fb630cc4f58c4108be25bc72a89549a57254472a896a988327d488d86ba980330cc3708bcd8d7627d2569c53f0b1e4b2c78b80b30bc61774015913291c7004429f8cbf1d5a0ca43d686e115062be44718a0895070aac1d9911091c74b2421683ef001a43541cb89fd13ea06466208c00810b3ab43b080110a7e0ccc5b086e10dfe29645048085054a0e0c6b992ff256a003403b819f036e29548c490db0c2e1ccca108939196e27ac54c89f4810b3ab43b0801106662d8437f8a0914b2184429f80850322002c1f78daf0b1a022430b9421127221bc4c383a515a51fd63e084e5239906463c98a090c2214fc33e819103361fd430b86350c72508401790851272164443780891506238c52a85cd0f7e1eec9bb8f3291c7178469580fd02ea03a40fe88e328312c1e4c38ad3910e25ba541c617284224e443785d706c2238e4c3896f072e221e1868bcc8feb14fc2c6858f23f2115c05387bf005a0f241ac40858fb600441998b610dfe2964619853f0f2e0ac400687f50c2e18e457c9421126e23d4471873319f21eec44389fd010a3d3c24b870d01d2178410681fd03da0d4c14148e3866620743038a550b9a02140ba8a7b05122a0c0fb80e8910f1f6ca10893711ea1c2c4fe47f58a7e0ac4006858d0b1e47e41f5844d014e00bc3028a55257e1eec2f1828906a6238a3b0cead00221fd481b87930cde19c498f800d160e221c08289bd138e1d84a2686170f8a24fc3ff8105289a18d431c802f12c625246b5897b15a60e948368d61096e0d8c3a887c0a63f40dc338866f0f261fd475680110b421674006931f0c0a181c52a8b93239a2b6483d87a5048e1ab298fc1050a7e299483686350b0a12dc02a801f010d40363038a5517262b6471ac1b90d5935ae082853f065202bc3bf805507660ed40438607263d2c1e337853f0ce20034082944d0c6a18e4017879301464a2c02a8d6b0df20354569906d19a2445c71a488780223ab481b866f0a7e19c40068105289a18d431c802f0c2e1e4c3fa86fb11820c2c194833315a641b4806888695a729543df821920f5221e082906d0f8233441b183870d5a021c0cf80550112221c4ba898d12b6316c5838bee910f508449c883715a65144147896b12da25041d28886a8a325745f7894295a7514456954219faa5084a0b545190de4652a10cfd51a2a5082569c95d130a260c4a18d1515a6311aa26c53f0b1a163ca9885030bc5207640e87c126bf129c8e65037802214fc3cb82b3197e1fd437d935f0b421674041903d286e519431c817728922b641c39036a8931a943e08417239950de3038a5515b24ff60dc86a6a6d71ea490a535f8df614fc3cb82b3056232fc460800d0666020c965863902ee02cc2c883e30d4a2b643de87bb206d4b2e29f858d0b1e0fac947cf170bc547e629f858d2202176a8dec2750411454612b8394a1ff02a45be50b389c210aa756c7df0022397c75687930cf219ec0068105207e41ec65e835b044e18e41e4503f8f7e4734255906c9df31e9490a4ead8a7e333c3cb4e5f855642cc19490970cf600343bf8105015e0ed456e8d01960a0c12667c53f05620acc00684b3199e29143dd8f38999f22f4a4c8c7a94b3168429f8e5f015242cc31a90850b211d063a0936e92033be45d848e58cb21b9447247cb94b230523dcc3630f3306ec95a401193a21f2c008879901ca0cbc4e08901209e1ee45d1c3b721a92406008832f199e24043cc80e50f961f5c97882a51a02) (ReplayFast.packedGroup 6 0x17442f2801114fa00b401585c90de62e243af936b03824fb4224860714aa05d43d08d6315121e5c2f180bb051a0acc1528d2514720fdc90489c713ae26344ad8c231ca2024c7c45209930e394494945d194fa00442e4844914ca51349a045c994fa4a5400885c90bca482447188b325e2282450387b1124a2adc9e9844f001a40f495185d106b60d846af8193216e4abc93953d3a52a238c00888b3005a00ac9a08545254244541fa48e3802200b4015860514aa10ac3d0879705620acc81e953d089e4a8447152099aa21d049de45c994fa4a540088a6527a65134006842728921d542e494152412140c2729047209d172694a801114fa4f4c3aa944d084e2994006903d282a482428184e50bbe03f4011821d06b217240e78a00a89b00b401585452542176aa24c01114fa299494a800d084e512490485030fea1bd4a26545592d20a3c4c0544da6d61ef4693544994ca0034a0aca8900214f4e5328773075653da53eca7d0fbd4ed636d86d704fe1e12975c6f503a61b6a949c3a51aa545de36c81d9032650525a9c6df10ce064c9e94a7d802251345a980110dea29f452a87a10f2e1d0481e844522ee1b6c0e9847e8e8318148e68a550c0e2914110874094fb00446b18b530dea299453e92930f2a151400681cf0db21e140148e5f04ea4bac1ac910306c64abc9da896ea84b1eb423d8208a5271e5c2ed85dd289240f253eca7d0f2a4a4c3a684ab0f8250942ef4a7d8f2e06a453e874f0f81358e1948d6296a700445a9944d8ce63c5463e860514c92d4e00886f5252a5134303860514aa10ac3d08cbf0f2e0ac4159800d18f62d4c8bbca5507d6174c36b8a7b0f092d4e00886f508fe0fd40e9842d0db21d7c4e892d1255e28244c38b5322ed31ee5228c7aa89b1bd453293fb0a8a176c2ee944987d6040ca17c6db21221b5a9fdc45526832a240065295a52a1f7a999c66b08aa4d04549529580221bb4335933326d64fb43359437039e4a529f6c5070a061b5a9b5c6d90a161b6a999c0110dda4dac9995361a4ae03f456c86a526c21f029b5c66b286e4dac92b810301fa00bc56c8d1b0d4a3dbc990536b8e8e3a043529361883a47329a0d1d90db5495e2ef8cd309a6495a999c0110dda4c7e3359161286e299400694310ea65122983ce5126654b2e2f1810506a646843cb52c98a0e3dbc2f18105234254f2881c6ff0666440a95fca83005d4a3e7f7830295070ca454151fd8a06122a8f7c6610e19472e25384e49a3700a4016902d035e346a6e5c28f1b9544ce66f9132a313378c8a85133a65228e2595c2b3165541ce90a81df035e349c837d0030415347668e87c89dfb09540df4e5f94ca088c10c94310019033e1558cbf0ed219bc08280cf20d932e633682211e861cba067c4b71e66033a40ccb2910321a92600d49f12f92d2e26b8a568ed33dbc3b48cbe96531aa412a86a495330a3c1868f9893f31e3c08188b3172200323c7c029005631e2163c3331181033e00f83948023004429f80850c6e033c163859d26c2163c22387d714b200bc1dc88b318a611ac05942c78022021431b80cf058e1f5c52c8a9928ca4494016828b0a7e41bc9f6949b0f1e41bc00880850c6e033c3eb8a9927da27ac16389870a7e4bc4a3285e50f4a4d8454d907313f2440422683311ae6178c1a493f693f318dc29f93610b1e113404493f7072e2d2c594896b197227e25a5c9c51972258a594cefd140d1e3e01686370a7e3d9c54d801701662abc3c7923d0a16178c0068d0906a61ea43cb819704112a6600880850c6e033c3eb8a59058e5194837853f005e0ee47d28d09186627ac3af827b13ea404c88d861509aa300421686bb11d227f4a178a0694b300ac53583bb27f654ea163c011010a18dc0678a59002e09943af87d7076e22cc83783291652397c86a8a83016200bc97889f526ae47f489287a50516082c0cf89eb22362a645a582c6a22314fc57f8fcf06a62b72839c6370a7e4d8454d858f089a53b2837c011010a18dc06791110a7e3dbc3eb86fb1ece2a6c00b906f20e600b40ef936aa0e700bc1dc8d09212209d4839506f9ede00aca1f906ea22314fc7b787d70c6e0edc65f88b30ed140de00f801d0eb93e0e271875a9a0302a41958d0111313dbe33890f49e9f529c1af4e9d87e60fbc6004e038bee32ea6b5c0b1005d344600680b31a21300629f931b0bc52d861588e9c96532ca419482ab0a7e0e9c2ca878f060607342f183b5160a04149834b2986522a0c57c47618a7e16342c792cb088e1d8254dc53f0b1a163c880928e89272e9c4ae42418926124426c851c810b35ac04280110482167457a846b126524ee4a489631d462642235c6ff1ecd09063ef8d6b010a033c30b893b153611ac50489871b1224e449b893d048227d2235c085019e185c6b5893b08d62a6c00b80110a7e24cc6be832f0f4a37640cf8a0913d627044ce89f51362365432c911b1651234632c8a990d161ccc1fb88d09537005c3a28932931f2524189897a8e8b1bec1978fe288d724ec6b58011010a033c31c86170a7e11ac3a28c01085a16440598b9d186a341a3a2c8c1065e24ca0fcc1f9131d11ae04293411276033c6b5861712662aec50489c113ea1b8438187af133a27ac9cb8987136225546ca865902e20c4c2038939127a24fc65b88db0ffe2a6c343846b1d1e)))) (q (q (ReplayFast.packedGroup 6 0x2c625e4cf8d0082437c7c687d70a722f2454b91ed1e2e17742f29381140d510e3369166a70353dc9ac89310ffe53d44ce4bc99f1a01043eb853929e226844c5895913aa0e640b8831317da024ca758873179220e4062800f270252f27f6c539288646c47f64bdb97b62552967c66d01ee04047a192cf05695486004800b056a35eaa5ec7d500820cbca5b80292a7648546be81dea96f1f5402091bd1f9e141c2f18053224d46f6017909123794e060208539065e441c0148157242a510ca3881dea20f38841e08b05220d3e363eb86370c7618f43e695211f1a281a993c21b05120a0a7c6c5a71eca28842d38539297a3e343368797121a15ac0378079056a3d0c9d14f8d933a169c48589870c2e3e32871c06f0ad93e3651091350b4e02f429c854b13ea2744955896f13d60ccc32c8f8d264e1eb429890e30e6600bc2148db5296d438e186836b21c6248410a892b022a4e02a5eca2112de0dd4a9289869443169c29c905500f60cc4a5e85a70662288421487acaa4b169c29c8333058e1eb43aa842925f228842b685e512de015c54c55218fae54845034eb78a72168c75b841f22ce17fc840851d0915548631b94f0aa332684a8bc98b073253aaa7cc0170e8953de2d18af4a9eb261c88f8954a9e325544c389d1133a312e625911ea94f44d4495893110ca1ffca5391209f473e8c89054eb9342262c4ac8973263a27527b1d4e5226a24ac49888650ffe3d8c89054e99dd6537439654e59f023fdc4af54dd9dd641943985489865e5222a6cc2ed15fa48b2a69c94f1302265c52f89caa98f25444e6899914be260aa59c88512563fdc89054aba0ca10a2a53c3750581527e80a835ca93314e48ee8f90a92f1d5421447758eea2fd2a49c7732a49523e22a942ea91b0754194910519fd51b69f683eb285d50160089405085143d62a284b3224d36863ba873097ff26746db89868ba3004404385d1005618f41dd810325021f5c4598ad300160ac4951835b06c214fc87a8193070242dc7bc948727f52b4e08183bb0c7a00a40158bff177a151415285dd21ea449456945d180221bd42e84d5f801600bc22a877d1b41174604385d10c7618dc008917728da00241598105005e3d3c3be83b91f4a2cac3eb826f04ee357c36e948108a9521e1988906a9030cbca1251778cee0ac401792e90efa45daa36c0870ba218ec008802f0efa519e006867517e951263be800d088a35d22e8c087002251842e886f528915196a5981748ba300440439461000e151c0828a65005e178c25884a30fae1742a30c3b922ad5126a24802f0022517633b81cf26d5512604380111e2a207600680bb1472455c01740bb8ef6113c36b4087802202ec40e86750cee19cc043810302be3e22a20c1dd0db9357e6ae8d5f2881021e043942d8dea0042830c86f110d40ae1e48bbc810f004440e86770cea1e4c3c880bb20561424006802f0c9604142c585831e9e01543d682d3025e0ccc043502b8022207433986770cea1e4c05d902b005a143400686dd020a41845de502ba0562c1490486dca05740ac01786dd001a4db613b8b2aa05727c413d8b2b00193e26014800d05662ef2634cc690f892d4e26f842a95df142428686d6903b02ec008936d1f12207400582b12546341c2ea942d0052057c5c8878522ee3d6c5a9481d9f1240ac00887df1f124db405d881d0206057c0068aef0dea5122577c74115dd51263ef8cbf01764db440e86390022185c9da842d141249cc49c8b51233727449688574903b004405d8f89282a0034017864b1d5e466c7e9881d14f60d7452a9449239920760088f890b9a175c40e83f5280b1384a025449894e1782a16c02f04460d8451c82810de611546d054158c963abca174bbd977a0d829e9c27504e21b629b6c0bb0022142428690a4a68325a4958c9cb130224a44a7529593ae25d44c6892912b52ece20389a71766251a346ccb70d1a0af44214911801a12cc4884c7d820a31f453250f59abe334c6aec01f1ab917468928615045a04cc83d40bb8ba243d43c880110cee19d400681050bc6140c283802d005602ec1e486f503aa1b7287ac0bb21ea00442e8802d00560f240ed86f526d5461e8c385dea527141c2818c10a30f0ac43028a55239a087610e835ea1eb02ec2e8902d005a00ac9b64c7daa2e31f22e8c5d10fbd31ee23d8204947350bc5828a910db117460088c7b0ce617443028a3898f7004437a80bb002231ec15892a321ea48248c386d8a4130a043c25187802202ec0e78c7aa1eb0ac48c38f2904521f041af80fd148931ee7c486f518f53e262a392b098f700342a2879713f20d4c30385e318f60fac9da4f79816e29f60bc816093f3176c2ee8103285e0fac00648e3889e28da2e8ca651e2a00422e4d42d18d902ee0089295017614fc2e485d111664ef488a8f1511c635444fc48e3802202ec29f85d111663c5494a91150b924ef447189f9a1ea44940068eaf07ea135430a90131fa608b2471c9f91ef200ba2e8c0110176172429f92950c0a47342e884530b1a16542ce8ca71e2a238a2e8c6050ba219cc51ccc7d1e29174630287411a0e31f41588eaf0dea4ed22e4c53f14ca177478a8797197e0ac4757931a8177004405d87930cea19dc0068105116629947998a54817729f494a80110b92112405d88b3151240b488a8a388177) (q (ReplayFast.packedGroup 6 0x19d43cb832f056923a640e88331dc63bac067863b0c7a4c1443e88e89dc720cc775881d019e14e43d38ee328c24dfc23fc675017611fa771c81d10661e9c29c80cf25e63bac31d863d260a21f4836920f285d21f62ff860120ce1d54214942e9067207419985391dc615b4419881d0d92033c43e8e691e1e493474480090b0d3c3e29c82cd125301d4459c7972546483a43ec5391dc62074067863b0c7a1bd4197924d0f9a002401784551f5d20ce40e83330a7221f477185690ada015c2f28ecf103a0c2c364832f249a22cc1cb873d131627544ac8973125220cca804ee582de0f32771c7a9103921f640e87a9066614e42b4832f249a1f44a88437f854a24641bf824706bd207640e86c910fa3b363eb8d4e9d7b1f540ab85870bc63ade1f58d749cd31deca994da98cea11526a7d4f1140d2f9e33a8796903b2074067863b0c7a1bd464e87cd005e074c86386dd0cea393a40ec6c910fa005c5f380cf28c214e437a87d7242a073c6a7800d103a19d405d860313f1353e29c800905660414a8d80b914ca158c02a481d801a19d440e83bb195f040c7bc4be7993a033a5a3c28f06ea2f9a364c0cf0a7230d436486730ee23aac65f800d0966234c8d887d71246538a364c3290d9123a63d494108ed30ef49c346c98a72033c61a887d002e1b2433586ed195e3aac3b446c98a72033c43e88e9186a1b2477591bb168e158494385db1d224a7c7f787a5260a50bc3e88de8968f1eb476994968d9314e4067887d11d2005c3648b470c7618f43d287d10f9a00bc0ee8e6928152d1e06791eb0f4a2f22364c0cf0a721eb42b68b470d9218ec31e8d791d5a493261ac2ad254521ae43591269793075490a4b47819e14e43d68cad0ada1b2492682a328662886951800c8d930abc75580430d920c12474c3b7197e0aac33b8303240e3fbc5de487d819e169c64e486ba5424a4c0064149a3d61dec3669237005d033e0a491f5019e18dc8fb8599029214e48f683b7197e0fbc9fb40cf829247d406747619e6e09022bdcfef0611033e3eb8a0702920ca42bd8761002e0524067866d1d5614e4a978e9f02921bec3b4c68d10d61064006457b82920ca4067876902921a3406781490a721f5c2bd876910fa1eb45108e9f11d20a8ca098a599af60032510c53926fe15841d548e9829214e43eb857b0ed221f400b88a9106a008400e8521289e11646a79149296e390c75e800c90fb1a3402047698a721f5c0a4857b0b4e0cac3d680410c7618f43e887cd121600bca0881d1264e46c22bdc3b71f4a2d847e78f52819f05243eb85390af6033c74c876905460c94655866f001a01d498582db037a1a6ca1a83928ed305242bd87610ed221cc3d4868c90e70ca44604769829215ec0678761002e01043b487a910d605242bd8761019e1da44b785390ac24edc1cb899d12aa2d1c4418ea290d720d40dc820b04a21ab241ac5391dc91da60208c4e819f05243eb8539076e0aac3b4810511662c4c31d9367019e4a1ca354761829214e42d3832b0f5a511c2b4856d00de1da4020863b0c7a1f442e5845b005e37b4745800c8af705243eb853925e21d542bd85a714420cac3d6896f0dc210a42b4856d0bca01bc7fb892b11d61d84020826521d61d7c0e089f510fa27423b0c63b0c7a1f442e5845b005e43540e8800d06021e4c1fa457b829214e4194868d0af609941db82ab293654ec9c4457b8fae15ec4b792f113ea0dd44ce895505220c64474468d8c7618f43e8802f03a20c1c18082af1af115ee0a4853905460c943cb8c350af6065c00683f303a20fa4a1a919d286652e42ed457b864a0a8c5508f1f060105263eb8a0717921f5c0a486370b322964346857b1eca1d822bdcbc9029218dc3eb8a590d1a166454d8a21058e15ea39ec9870d6f0df44b7457b8b3215ea346c5391f4a2d849c0437d86ea2a620a4cbc90a7205241be85a30df2107c8b38eb70c76468408285e3222e47f21becbc902921f5c35b89f502921a344b7898721d20a3c18689d113624aac4fe895502e2024ca6c83a107463c3c39d873d106a21b44398ad710d60df47718da8906b024c14790cd03863cd441a88c31fe201647664f3595ae3bd41be8bf110153b360498ecc9e1f024c186828f02e253641d18375147a2484495805910de2d44766cf0f01263cd451a90cc8d1b2884a7c414982922f243eb85391d9a1a329c0c02f18b314e49c0468d8b463d9429c949b0eaa168ca7b924d082210a43d6830b25e249341fb8c3313ea25544c389d113d625bc006817101260dd4147817b29b228f449083a1074624ac02c886f16a21a3479d90cd0a5e3cd451a414997921f5c29c814918b23b367d28b611d9a00bc9c0c63b0eee12c4a5f85e30cf24bd27c6c175025204b42b54ecd805650fa62cca210b4e15ee29c92f10af625ba5f3cecd1fed15ee1ba89f5130e27ac4fe830d051e446c6428c59124105265e487d70a72005c2bd8fa516c2077c5f38fa512aa261c4e8896f02e20c4c049828f29b20e5c0a44be78a720a94a44832f0f2e46c490a87a5295615a22bdc9f50fae4bc44c3857b1ca225bc1ba828f11d330cc4aa89d1136227ac4fe911b145a32145f38921080a24ac02f8f2b1086202c0d18bf08af72f24152832f12aa261c4e889b1255627ac4fe8093223651cc46188e90af215ec7878f352a1e) (ReplayFast.packedGroup 6 0x489443542f598320bd436380e10c6e14e42ed85dd1dd653cc81881551e2a2b242c78451001a166c8a280210a721e5c153883485eb1b1c07082f50c6e14e47b1881d10664dfc6068258903b14e431b8f63019e00bc3f1860119cd1b1e07082f50c6e033c29c86c70ef631f478a93470bba27e408191768d8f18dca3080cf0a7229ac3f1802f0c02242217ac0cf268e038431b85390bb61774775814905ea1b2c9f092d885eb18dc36341498a7218dc2ee85db28c2299408192a11a99038640e8c190292038417a928121f21dc433985391486545422a869d0dad0bd60a4853914b61dc4339863b0c7a243417a8d7108aa219c34e80471f2120760a480e10a72207494090f912234dfc9408c192a29207631d863d1abe05243398771121a467407085392772115440e8009096624442f0801f1b21207622a83e3103a3b3a0a4c14904b12eb633593ed19a21a946f1881882933cdc3358149175a038406785390c02176c6a093ed19a13d968f9879e9e6f306479b4f6380563af27a9c7d51ea60ef40ea802f0a061b727a9c3c11cd236a279bc0e1175a052406785390bb63bac9bc87e30a72176c77585dd1f26303447780450056008425b800b0cea0fac3cb8a41056905260a48c198c0209620a4c1490d3a14e43358797175a038406785db0bba0144a8a94f31f2215a43ea86cd1c9e30640064f35a7e252c44ea8f1f97da262a60cc5b11832036491b4e4f8016063c8a284d70d551a7634e84289a8314e42ee937929e603dc0f34ce78a72176c016802919a253ca0a4c0cf268e052266ad2f115ae23d45038d4119ce2a1495946c7aa2a1f520a4c0cf0fc6033c29c8bad0bb63bac9bc85dd01c23b3c7c992d92a2a16c402280d911de00ac3ea80210d8e052466a84b6975b18ec5d6919d1b531df40e986d91b521b725d6c0cf0dc2393c2f286010de22eb2727c63b0c7a00bc31d863d1abe03840678e4f0cea19aca5592f9001a41dc7c84e4f84b20384935881d27713066004841926f20ad240ec5391c9e0f8c1f593991f25038640e80e097e319d4471802e8d9f0ee4a88800c88ff19d41fa85e10d9e0d5c14140e1819e14e423f80e10cd63dbc9a385390f2e0acca3085dd26ae50e2070c47f01c214e45f884291dd630643aa4bf1819e2fc49a3847f0a7229946a64bf188fe518406785390cea238c0178103268e177223fc0e10de211fa43ecad90f824d7c3fa447f8c76038423f930129564e4a23fd19d019e18f431d8d5f0a724d1c23f800d020a526483b856888ff033c29c83b9268e4de407081d30efa365c30b86e10cea4ee421683eb0bc21f8c7c987970fea32fc02b828d06ae0a0c1448759097e281450a89eb0f3624544318913169a23844b78ac51fe60dcc4fe8781101627445f8857481c314e40708f0f10fa11fa787c66b08323dbca0f447fa8c24dfc775847e90fb038431d863d1b8645dc982942f0cea19ac43e92fa9213176c53286c8906719d405d40e181c2518429c82590c0217742ed8a65020600bc364d3ed0cee4d5a17ac63d0c7619aca17919d151e0b2e0e991c881c309640708ece84b3033c3f140e1819e16c43f186010c7618f48bb85390ade01bc3e69467005d033e06782cb01c218dc63f40e18596168c06786f30fae14e448486c904b219cc3b88a5b0dae1b64222844905ea06540068047126a01342b6856b08ea24349408397160a054407094f129d5096636480cf059624243798f1f04b21dec73491b705f21f5212ccf1f0596033c29c85a324621bcc3eb92f10d9224241858833082246ec2c388e90ad617948d88259020200bc7c6877d23d6455c58286dd08ea0384a7b83970eaa0e3ca75937726b2067ca5342598b4614e4379890924624bc441991bb0ad646c42f284110b0e23a4668875506163c3c89386772546066461a818f032a053415386db071e11d412c80e1050a54649ac89310ffe44847d1837507a605c4a8689449e3f0b2c06785390b4648c437987d725e21b24484863b0c7a1f3441984111e3e003433b92a3032a1b6278fc5a30a721bcc484923125e220cc8dd856b0b9a47d42d186f31e3e1e4c02a8f651b313c7e5fa802e90670c2c2d185390ad215b42f285ff00ae147424a832f065203547b195188d930b2c2d180cf0de6242429c92f310661b24a308f1f00561dec22491b7171209946ba8793266a00347b281e9020a02e4248856700a93c7e29c8c7d1e1f4c5429c85690bfe003428e844509151b264198539019e4bcc16585a30de618ec31e87d1005e5124159810526ce4a1c2b442cb819e14e41658637152e47dc22984510d9223a4339877125020f1458290c691d3442c25b8587003e448a364c0cf0c6e47dc22884530a724bcc4198c7d00190b2e06786c9059619cc3b888331e1e18ec31e88e9005e4c147e98def29ba1caa787c77118f319cc9408e6921f2115485248e9859620cc067853914b61dc4339863b0c7a24346af856f2732011ca6a4833819e207629c8a5b16c23e941598c59001a467463c42cb8d92033c29c881d106619ac376879711d20b2c20c8f0f1cd2161c02893fa9e1f18ec31e948e859714e459486a923620b2c0c7856f1dc7011c15a48e98a72033c33587970dda4bcc3eb8c910566003420c8b290d4a46c4874856f1bc601fa419cee31066207436480cf0a7223a49bf80090016))) (q (q (ReplayFast.packedGroup 6 0x2cac9d281bf10fe09dc18483350dee080a10cc3b90c6e00fc22f80cf0a72152c399875519f21b24a5682a520a22ba47f78219044609dc0828023061200343cb84bf23e60f5433a91991426015c3d1891d107253fca8191f30f46247441c891511c2361c20588971012004e0098b2d135a2742596cb2d128526b6a7e8954921726b44e694fd13051b261dc863d0c7600fc08b86c9096e4734836814900191b2629c841b09ae10242f04117801210449fc840914f503860ab87d4807f1b2467b8117007e038402085391afa096429c86011b46242a6f1c1010bc535c63368b2898b31ddc2588a8b18b135361d585dd08ae05545574d418a723b9a364ccf704b2038401f8041022e14e430085dd0bb6242c25580f71b4604040118a450cf61f040d9824f04a63bac3cb8f910ad20654364807e99ef045c01f823d04b2339e300874f2739242e29c8601181a0eac9bf842104ba237a01fc0cf140a033c01f87e288d30c8c181403f822e31043e886010c6e185c07080cf08d212ac01f85b11d9e3b4c485866d1d021a74097890c807f045c06780e10c2e18dc31d863d0fa21f346208469095612cc29c89f519ce0fdc775866d0e8e1e5c9d1800d055e00fc4d84ce79f2601bc03c8a45272911a630094110b6226c4300853927323e4c1fb89f5007e2744373879b12262d3448d88ed086e33dc5d580890f121b040e08327060d00fe4c389d10dce1e6c4898b4d123623b4450843719ee3b745d584691de200fc04c878909de542a620cfa523392ed60db820495031b9c4d849f9874628d208bc1171223033c502487d8a7218042ed85dd01fa21f413283b720a24ebc7448f92921310b42328c40903b06f487e47dd836e246208bc0cf268e045a0d9c67103661a9a367c6e30dce26aa364c0d70409045e3ee80e10a72045c2ed91010bba033c36491f90b2a166c0258155005e3c5c9ab92a10a0e390c3f1826514ee3bac60646c9819e1f8c06787dd0a72045c2ee85db01c2242402086c90d9e46ec9d78cd107ca134c769802b0b621f541e08e431d321e5c9ab865720ca012ca3c8327103a0c12486cad900461f0412986a68d933bac3644909822e033c3ee85390bba176c0708a6501fa040c950915b10fa24241a487970f82419456c93791f263b3c380867d1d12065c06c80d7242924261ac91cd094600ba43ec34f15021f0240cc3b90fa91f7606787e3005a147c29c81170bb6334401485dd01c2033c7c98ecf29e6048c02283b91cbe414403f80d901ae1f7443e8ad9234200340d786aa8fbb0ee4014802d0e0246f43ea46cf8a723e442b493990b6201e403791a1103117fe53a91b28bb303f40978f4f23390526158802f04464ba41ac4117819e045c0a485e5236217fc30085d90d9e46ec50293f3143a1e7c4c3831b03724d6c4b746cf940a4fcc3cd879f0dc20c2c59481b90f261ab48208cdc8bb305242e691b10c76176497487dc8bb3038431b863b08b6045c0a485cb1bda18f4367802e85f70cb4821414984b2033c50280cf0c6e045c0a4926b0b6217649438421083214e417d8f1b28f2003407d8ad885f7033c31b8117029249ac2d885d908321f343e8863d0c7614e4484800d005e29dc74c8195033228541418285133a261c3cf8399123e1ffc17d4909819e18dc08b814924d616c42ec928708421f343e8863d0c76038429c805101f600bc3cb8ad90046195c3e08249049e0a0c40ec1c113ea27444d892ab12de1b9c3608ab31705176629c93791f2201e403791a103cd052612c81171b2e18dc06785391ede05246e1841925f5052629c8f910ad216c403c806f10fa003208bc0e1019e284c0a481170c7a0384067881d07ee4a1c4358a1318661762435c05320023b7c6c8481d822e18dc06785390d934de4502899d29f625ba08bc0cf01c2284c08b81498bca4eb208bc0cf01c242ac50981490f26467436483f707d219f4111835906c6045c50394270f364e2c48a4117819e038485581490f26467436483e90cfa088c1ac8363032e419c25f9287142618dc31e863b0c2e14e42a590510f9a2814a1d879b050a244c48f93bb169a1ffc9d8896f130e27441478cf507a629cc02b8e6d022e15ac2d880bd00d220a43f981a513d51b260708149019e42ac31b85391f2215a402b85b101b2035c2b485b1248a1e4c1818a0526f21e4c50987010f36261c50a891510c625bc14782c3058a0d8c0cf8359033637620a4d0ab019e03845098c3302920fdc36485d9a5e2176450246c982924a1c07e8dc320da0fdc06780e1142614e43cb915b1e061ccc5028c330bb31e6c17ac91511c24b6a0a4c0cf0fc6038431b863b08b6033c29c87971f263b3ca4d85b122b601e48ce83f50bae129c53d802281c303840a482f50c6e176460c92810ce614e452185dd2a2a055c34e8a388bb30524070863725020bd487c853912210bd63b886730c6e5184a5f8a6b005d052617a866b01c218dc29c86c9029220748d886010bb22eb4594910b0ac2163a2ecc0e105ea1b243bd81490c6e207430080cf2362179433585390dc21a7436591550b2a174c91a85d9037a1aac3998bb4903b19ac29c87970bb617749d78e4f00a253cc75793e08d930bd407081491832342433585390f2e18dc2ed85dd19ce54540ab8051005e1a743644149819e1f8c30081488d8f18dc01684531cd2) (ReplayFast.packedGroup 6 0x291c23c91b3139a25444b589831332024c897447999ee25a2083c02319ce041a239c03f0836104420f80130a72306494086730ee2290c97b8a391dee219a112c0cf0026014c1fb803f083e1044239822508f2284c31e863b0a7246743bc800d27463a7c3998a050f36245447089f5236625a44cb89ef26e23dfa2ffc0150ec111e631d913a844b033c31b803f0026014c20884730c7a18ec29c8c41122211e434a87cd0c0214e41fb841f142617fc2b58411044a291432345ff80ae4054a6994c70f821ccc2ff42258822107c1fb8565090a089234ace9f001908965098335140a00bc3cd891510c6238450a913502ee0034112867b27461cc439985d7026a0d8c34a819f16fd1a5634782c112d111e6067863700a624440098c410c0200fc20f841108e6284c31e863b07ee14e421484830e663b4ca08805708f2534ca6385ff8d2a17fc3cd4911807e004c208863d0c76436452287cd0c8f4e8c00644738c7a18ec3b88867233a0034239864680a73064029490b805612c48934173866a080a029c053002614e41d5817328d623be6be800c82e700fc29c817300a7014c12c41e78dfa479a061c3bd24a1014e31e863b0c6e004c01f80cf0a7218047678f930b4a31049cc84b30956014c0619435148a51e2061c0c30cda079c0978e808187015c509847901861a564cf898913a6297c4ab44799d3e08643cb87210e361f04097838d0fa200bc0e893268433011c00640c38f36247441c8a15221a53ec4a0895d022e2592029ca5b0ee2011c006802f10ce11e43234013819e281410c80c30026014c067803f083e106c3f191bb0a7218042ee85db25da2e5a10cc25900a6004c06185390c02177460680e10a7218042ed84971f26015c01f8ed72a2a51aca2d8f150faa1a543cb875f05460b3c8f987c10e661e7c48a891d11ea20e4a8194ff0cb61c2a029c0cf0fc600fc10c841f0026030c29c86010bba176c66888ef005600740838053043214e406186010bb633449d7803f002646ec769848308e21b740ea8e6890fb1bbc3358b288813140c1f585868433306410c40e1aa76038210cc03f0a72030c0b9c5dd019e10243f140138026086401f841f286a05cc12c44cb836a40ca0b9c60115b2436a009c91104b2086401f80130836411c20883f7054a0adc061845f019e14e42a586010bba436c2ed94ad2642508c0b9873304aa12dc283850310fa132c50b914d21ba015c50987a3122a24744708839121646cca81480787725282009c01304b11b2672f8fb28027033c0618219149e284c01f945b0a720a947dc82b708be18042ee838321b63b5c7c9887d0bb6040c8f987330762092c02b87a3046a0d6448e83b910724a84a8186c9182605ec0d38849100e004a527c2a5019e14e43cb86770cea1f8c364c60128d6003217ac6ab0dc2067c5614219807e030c17a841f1832086217ac2f51221086629c85dd14ca03f410c431d8776040c79942f59832030c06787e3019e14e42ed803f14ca177407e8219275e4c84668850321ba284c1588fb904ca0fdc20591cd142a1f043ce873305e9030e06780c31409045e0b883131fe1030e0679347022e030c18e82588bb319ac3cb431d807e107ca3591a10d2907be9fa8a068187096429c8117007e107c7c88e650b4a3a242f086370c761f443e680c3063a12dc004800b0cde1e5c15a919d03a207ba18ec751101107be29c841f1f2239942d28e890bc21e4c02381e7081635e400e84b700160ad41188307050607ec0f786a8818718f431d80c3005d09be4e8896f12aa293c18e8171123a20e47f880c1130e022466240c3807e045c3e8841f0d9209bc13b85391f2239942d280cf01860acc021807306122b6419a8f650dfa080c0cf8a15083e2454431907112dd030e29c81170c6e00fc73285a5083e3e4474487d10d9209bc13b8057019e086480a85d916260a3419a8f65123a20e448a8863142a1bf41018209033e003c59682c512ca250404980c28d932cac3644117819e045c5024b97a8f233e43ac8cb109952e5623a8204822f1f3408b46c98a7215a47c885a51d12527a08bcc19022d191e78a8b94822f18f431d802f007e033c3648117055251ac03a841b250e03ec01187e3099751e443a919e822f033c3f181170c7a00fc93584cb08224a1c2418471001a2e5c43544cb8a72033c01f86c90c8e1f44a5681170c6e35e47c8939909960a8c184879703ae0fcc00646478dc2284ca248f150c8d132ea5691f300ae1e8c48e8839221a27444c38a5f12a9131626584c50c9d364637b81d3289219dc36c49ad888a0fd2364c117007e033c29c86c9205226b41fb841b23764a1c2b5805101f6120c2388485004636447dc92ef142651049788a0712de4f347bf899c9b2318dc06785391b220ef49364d919eca0cd44b78915122623845238cf71dce3ee46c84ee78e661f04727c24f04a6082a6c8c6871f5e284a67bc981262e4ac24d6c0cf001218ec29c8f91273212dc26b87e3101333bc3e046c9822e18f401f80cf0a721b241fb841123764a1c006856b1b2240042388cf921ba1f046198a1325dd1b2601f80cf1f2208640978cf90f821f8a205c01f0836086208bc63d0c7600bc06781170fc5086629c856920123e4208bc219077200fc067853921b61f048e68385070e106c9fc81171f26001c159949b2052)) (q (ReplayFast.packedGroup 6 0x41d406a899d11924504146829f053a0ef41818f3b064602444aa40d593d630cc31e863b07720a941c18ae921b6052440381050e6631d40068c13081e067c1dc85d5054a18ec009838315d21a447df949b05b21f0407e808101b20354996848c85df1e6c4898b4d20750766502818905de18dc23f89d10c4e1b843be863d0c7618dc30b801313fa26742a781d913d5153e3be86e90cb626c40fd842d1d82230c2a7914083b307646d446278026270223fc0130c6e0624177879b12262d3452389150efa185c4e089d1133a3b04714842d011211fc4c3939722820c5414b8b7705d5153e1de921a88ff0a8c3b441d98cd6401437781d9285e40b4222927e85df0ee415285d50fc62ba408288b28313281431b82ef0312117c009861708fe270496889d113fa25bc4fa8b830cc224544898b4d294a38a44ce80890772175431383b9051e153c4c346278c6e198400992d11191153e155879723424db4184447f94261e6c48981671cb6267223cc62714e5059e3cd891d11b6244c5a68a47123623b448a8abd11c230cc12d83b913824b444e889fd12de27ac4fa8eb11b8a15dc553878102ce02244058955102e31847d0898685df062400986370c2e1df4177847913fe25c44cf89c30522153c23f89ec8a9f274c292877d0cb608c61188ccc88f30bbc3be8189002618dc23c847f83a6401223cc96f25a227f44f5899d1706196ca5289128857196ca5242ef940a0ee43be8189002618dc31e863b0c2e0bbc370896f22ee512459582770dba10b48cd8c2917050bbe009877d031218dc30b879b12262d348cd8231885a07ee37b8fae8313004c31b818903f60394323899d0f36396c48941fb802618dc31d861703f6179450282310dc236a2118c79b26f6244c48e8b4d11b607f64d88e15233507ee3f181fd0fa207ea0fec63b0c6e36a20fdc6f10c7618dc31e8d5f205a1df40c4801303a610ac0fd81d30f2e3c5433a87c119de12dc2f080fb071a0a24a1441fb83a61df430b873319f23d140fd8283049608c20fdc6e10b5607ec0fe920720ae0bbc4b8899f13a6270c4c48c1f12ad0bbe89a879b142a245448988e1157a291c5a6847905de27f44b78d8706ca37dc539854f176510ae3c986df08aa0fac00485e1122e400476f41898f9a0ee42ea80130c6e185c3f1869108fe062408282b31e9e0d8c502842b0c8f2a044fa418987721f8c348847f0312175434686468d2329542e68a7a8bab1e542ea8a7f20591a3631b847f07721f8c6cb80130c2e195c3c991a1140a284c3cd8915122623845a6941b13821a348e687bd0d221fd48e585d714fe0032348c3e9084d1a363e08733175e26c2323c7e30c8e17848ee8797077229ec31b801304b6185c14682b10556003425391cd0046473c3ac81110d5228140cf8a15130e1e7c48a8913123a218c5238b4d11b625bc16082c506e2015c4e8813513823e840b185251d1e33c440646478c6e18ec22d87e30026175c07e879705620d3400687c107ea2b64859447f8c7618dc6d481898fc618f431d86370312357c15887011a3629da0c4c6e11b2e004c31b8617205a062421491cf09ca472c2eb800d05663d3c1b18a0508571e6c4898b4d12de0c6c4e0842b011211fa215c0550186015c21544f786120c9c0448f5488ff38a44e8442b930e0a3c539418987721ef40c481051a8d06261dc87bd205a004c006818915b2191c380802114f60944403842b0bae11fa0c4c3d50e661b841dc80130c6e096c30b8cf901fa1a442f0835b16260d7424b83eb051a083413b86df140a1e6c4c38a15122a244c48e8abd10c623d45238b4d11b625bc59d870f13a23e844e085251c5213dc518868d012e38743f483710cd206840c181888d1b305402b8f4d0269191e37086370026185c56c80230e020ec42708f1507ea10b450285ff8f36244c5a6919a8907056c3ea4473805200b4940867314710f76122820484b30734184424f83aa46da112c4090bc505ce1168f24820f0eec3ea40cf802a0812029c2a3018500fe1de81d7055a0c22009c03f00a6106c08381730026033c12c80070a7218046d18224819f041c01f80530836004c067863d02e61f8c112c075007e1804a3c8875205205dc1ee8a4482e7004c01f80530822041c29c88ee820f09640b98107000e00fc029841f07ee004c06785390c0217746d18d6720524b6402880451ab6296c76987790b2e121474d822482e7033c3f180130c76041c31e802f0ef23e9431b800700a600fc0678601205205cc239824f226a107c509860107ee285494c8647122a1ccc43187c108520d8c112896f090a0b0c02b8ed288e7033c502803f00a6107c0678013020e18ec31e802f0ef205cc50986370c0240a475583bd055e14e49dd868d03a2178418587270e360a0c3e0828506c61e6c48f87ff17b508965098335044a093e4b8899f13a6255c4c483992639089632387330f8246ac6ec4173807e14e43398a5b008e3b4c23884830dad041e0098225020e14e462c890a820f0964067803f00a60894239841b0822004c29c86010bba041c08180f7001a05540208023148a19ec74f87c1049e094c3cb819502e6010429c85a50b1e17fa083c539044a18042ee805308e600fc20d8411083e0fdc00980cf020e007407e90d9024a3fb43e087330b2e284c34a8a050c8f1e6c48a891311c2) (ReplayFast.packedGroup 6 0xee40298029005a004c177827504ca0aac848827b06c243ac184830b01121e7c48e883924da02a47aa42758942014c17783b91f4a00b450a879f123623b406a853f1a1231f413d82750baa3dbc00683af070a1d4c82d45d5877234243af802d00a63e9429f8c7d28c200a46198a130d7610b4557858d231602cc38080d101a646f206ac0d513a11286029946113e90ebe52a943082cf110c8c540f385ce1b02072c6251f1503563f1857301e6004c014802d00a6059c02080e501aa153c4fa899d075e1e6c50e879f181e2a044c3830b094225521d7c9fd13ea1984014802d002624544899141075e396a2a7c029005a1de433687471a864e8c9e1921d27ae40b473844a1802a46f474d43af9d360ef4151909106760c242a3953081ab189c07985730026059c072852504b6014c2da8a130f36244c5238b4d075e1de474d89f5133a261c18a829719c6006406a8574803318841cc917300060062246cabd0a4a15cc4cb89770cb2371418a92bd0a560a647938f3b080212821d7c0130ae603cc0b380e514261e6c4898915005200b40298c33133a396c8a08e9b28a642441de833b85460c04aa0830882cf059c50242ef854a0e0c19d416787723e94079802d00a6059c40c827b1656468417789f503b22a02177c1670772014c40c827b165646843af8fa501e600b43cd891b11da27d44fe85fb03b226c20b3c62707723e942b980f30026096c014802d142612343af827b20a2059c4fe82ef05564eec1b042ef942a30cc3cd891b11da24544708abd0a4a244c5a682ef0d3e2a9c4318625130e27ac4b7881b1e4e0eba177c9f313ce2f8c177448d87720ff602987d4875f3ac41d742ef93e6279c4b586250c421e04758880c82cf15cc177845f02cd0f2e18a87a31236244c4768a470d3e45ca1b3d11724c10cee364880714a9076637e943726c1035621d843d01aa29c42bb40f38efa014c8ab827d00525184298862703b203cc50242378a8e1232079c3bd072e096c2da854f0062261c00cc6210c4a149418a879f122a244c48f8abd10f2291c3ff811f1022205c42080f3133a0a5c6db817d17da0064405417d86ce0f2c11b833a80332044414879f122a218c55e80190bea2ea41fe806702fa2eea2a7c02d0ae61df4014800d1b22357a298c0090cea103c36f41d98c4e15cc0299157077a09f43be9461002600b40ec8009046228144c3877d0ae60c543cf891512262d34760842d1ffa4cf465a448d8ce61cac23fd18d0f76512a207c54507d6449a118c66b23a507668ab857304fa1df40168f150dbe08c42a281d884631df48ab827d1e2a1b7ca308029005a449c1f581d99b2211520c1c6ed0cd650ba029d19d00a6060c009801103af19cc37a877483071f8c31b89d100a6004c31b81d90c4e075c3368a130cf619e40068fa501ca1e6c4898b4d0f221e4c0c186171c5202240614183802618dc0298fa501ca1e6c4898b4d123a236c48f87ff148e245443c8863081e274400986170c6e096c0298fa501ca08c401887790a4a38a4044901b030627dc2468617130638941cc829700da015407585d701f629143e0872d06c6083419d41839c5244d450a8183087a10ec8b9847e8307260c4b583990132060c67141d780a63e9431b801303b203943bc863d0c76075c3708a130e8e2e9446f93a3278648744b7819f205a295400687971d023aac1468363142a2b1a0ebc62703b2153c029853103ae004c30b8fa50c6e03942ff89d1085a0ef4171879b123e1ffc4898b4d04b638a4044803f13ea10f42ea868d12de551414886291c9a332a346c30b248d1756292879b12262d340188e6d001a2db41fb89048a9f014c7d2899c8a63103c00986170c6e096c0298fa501ca1e6c4898b4d0462291c4e889f5091b261c9cb843d08760c5414b8c8088ff38a489a8a1512ba0d9472682c30c5239b4665418386ca2f540c18fb11c75103e00986170c6e014c7d285ff01c908c69638999132625dc2ba8577062a025c04c8f3b0cca0a647c341d7877a18dc15182311d56425c0eb800c83b328140298673081e07643cd440f80a619cc00986370ef23e9430b8913148e2d344ce919b085a3ff474681c1272e261c18a8bfe8463407c65541d98dc21dd20c4c9912286271206cc65b1f0d014e31d86370c2e004c02980110ba2036404892d113a227f44f5899d0cb606244fe89eb0cb6267496881d883130624a43898717c225520ecc96f052227443be86170461036600980110efa03620c4c3250546481a06cc6ed0cd62fd2048c6f51b51014e502863713a202440ec81890026096c30b80530dc227044fa8a81037631c44fa8525130e28744898b4d0aee3b046128099012e255479d832d002a05ec6ec40538312024433f81d9056e004c12d8617081e26fc3cd89f30a4a244c48e8b4d11b615dc7608bab2036022421e843b01b2014c4c2440f812219fc31b81d903120adc009825b0c2e270496889f50f36198448d8913123a23b45a688db154e15dc7608bab2036022421d80d900a6261a06cc79b123a236c4898b4d184a026404b8a31104a22440338b6d098a103206ac5310f1a0c544fc8c80812318dc4e889fd03b2284c00986370f36244c5a686170312270471480891d8210b448a8abd0a4a096c177845f123a236c48d88ed15ae238461989f513d62fa45538be3140e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb413d896e88d31b14175843b1e4d032650986e1001e014c064951e881f1b9c292875f0d661ac42bc83af81261b844d88a1312aa00543ea8397203a25bc1968fe281e71e7c48d88ed06de14943cf8913169a039448d88ed0cc24c4c14d82991e7603cc2bc427b97aa38ea06cc43d04f503263ea85070192179452a8c230f420fdc96440c994ca177c8d0913301fa2b62048c0530026003c04880d913822744502899d13fa0324aa2896f06360a447c38e4d0cb625541b489ea863b0a8c18e40c9a4360efc0644369944a07541b39241151d0d9e0ea91c881930324017431d814a11a2064c013161a5524064944d035a0034816908285df075491f40c985462c340ea935b23ae0c8484380c92006080215fc8170fce025c27a40d981220364029800f1cd200bc177866b0de250dc79782bf24ad0bbe33586f1286e495c07b8ad91012243215fc0f715b10366048801313822744502899d13fa261c4f58297062a036213dc6211d8109d698b898084df1bdc7b18791193240b2048c0530026003c0488265076e0aac3bd802f02062ba41b08bbd032633ec05289c1140a25bc4aa806304dd0246029800f002602441dd82750f9e4744378931e84eb02441dd800f046202441dd827b04e9084e109871084f7003c02980130dee00bc5c48833089251743c88367167909d6009827b04ea270213dc01301220e5c4e08a0513fa4b444f589b112de285432d84070dd22e045c1937b16da069415f891b0bea2bdc450864d24ca11ba067c7950562033c0064275940a27f496889eb1362196c20386e917022db40cf80571f7d076651080cf802651345a98bf08123076404885470a8a1e5402987d5001e08c40818f89063a0d841ad828b031a064c1c38caf0dee033a0ecc0910a8e15143ca879100a61f543bd800f00260764999869d005e040c7c4836106b606343de86aa83b3014c3ea877b0122151422a85470f2a148c3c88013001e00bc0818f89230e2ba41b0835b02f612dc0c98363070e12fc36d8caf0dc202f44e089d1140a261c4f589b112de28543cd8407051e29cc67a891b26f64e3c02e81a51142387440588031f3e1f9a048c0530faa1dec04882750cd6076213ac09100a61f54009800f0462040c2f184090dee0d9a11bcf1d081908c63bd802e8123014c3ea877b001e02447b7866b005e040c7c485dd0bc60ebc1f287bb0f7e1aac123835c8123014c0078013005e040c2ee85e50122059e50280dd93d61ba44d84091a6f62704a4a89ea801f014c009800f002217448ab877d04f21f5c048853f01ba19cc23992e50e621bb43d293bd09ae1d742c785dd003a448a06ec00f00a6024429f8013002228ec014877d0ba2455c13e8531077a00b4474858f0f4a16843d48017220d024602980290026003c008877d0ba2455c13e8531005a037404884731eb63ff206ec01300221df4014802d0f2240b436c86f31abd02460168013001e00443be805322ae09f401485d10a6208c43eb92f104e60ef41cb858701d602443798a390dba195c216816701b905f65038215130d059e379910302ce496410a948112b9059ea4094ea81bb4b1c4c989a127ca25dc89587d3226a24aca438b5117a22512048c02d012103560048166801f28143f1847f00a600b413a817d0ef23a6c11b80410a9e284c06a8d09072e09f413990f906d209e429f801301ba09ec17783432572445c25583910baa014c020800f0bae2852007c79b123a20e44898a470a7e103c007859f128638c44ae85d790ea51e4a3e8a54801f163c24a80890146003c5e089428bab004c842914b0b66028c557440f8a7e103a250c53f13060c54207c29705da0224557858f081e115a06ec0530ef2342487c827904e609f41cb853f0082153c74d8029005a19ec9d1918d0e6604443cb8d7d051a063c50a879d1226247c52387ff01ba28543ce891510c6244c52388e1094225744c083651efa537a250c53f005a0bb40448aaf0b1e31ec22b40dd831e0a344c192d505da4804101808901ba163a23fc275133911de0db82de881f167c23d8209040a0cd40db8a5528f10da629f8013008226f44c8897b13760a5c18a932f122a244c4708a4705da0224557858f08ae167c23b847b0412081419a819f036e295446843678722445c1b38f9509150d0e38d8eb885df1de43ea827908fe4b9213dc02921ea003211bc05302fa1de413a91570ce611cc1cb827d04f243e436f918d0dc208dc006860704f614fc6be85dd0f3603ac48a8879193e267213dc02d23bd05f613a8029005a014c06a853f04f601040be8e9b077a42448af9127092e33444fe82ef0f361e7c509831b234250044b742ef93ea19841de802d00523a6c848915f0ebe245447a870b0e660bbc48e8839123623b44fa8e9b0ebe0ef40098a130d7610b45578089015248447aa42efa3421a920bec053005a09d406a827b0a7e096c0148013138227d44ce89fd130e4e5c3308297062a287448a8913123e21e44648a470ffe2ffc17681c30112386c557858f10ae0bbc2c3845701d6167c0be8955050e3bb2177c009081d09ee06a853f04ea00a401680530026455c3be8397077a09f429888e90b0e2abc075844b239227ac4e0899d13fa261c4d8865b17020a5c18a86e90f3e2454489891f11c221e446487ff17c60cfc1a1852917ae0da471e42758fc6) (q (ReplayFast.packedGroup 6 0x10b41018443087a117494c891b123e23b43ff840f881e0f2a22ec53f24fa35f43908de3001910f60538f84881f1024207833b0cb2414c13a8f3e881f500c96a4409932e266432c833a84070e44101809087fb1c5c75c420380260064029800f01c6010429f802f2296421488084571a9a16cc004800b14aa1eec0ef8ca31a0e3ffc12282b5065a080a1e5c9bd163626ea1c8c053001e006404880e30a7e00bc9408673062e0e5c87c915314aa1efc3dd927d142a1e7c48a891f10c621e43ff899d1f5a25ba1a1c6cf06772ad43cd40918032014c007802f012206a629f815b02ae08945574091801e00640178d090f060244083d235243e2abc67d915f1d5d024600780191a12014c3c180910a7e00bc08388e90b0e2abc07581010da23abc0d48a151f8e1e7a0d4c2a71a0d041e00780191a121e0c048802f08a219d45648089014e47cc7b289131a0e291c146899d17d6261a071c53f03521d3c110838520f629349718d130019024600c853f001e014c00992e3012200bc0818ad30016161a048c0190a7e003c029802f0206178c2048ac90162014c0078019005e040c29f85e308122b24053808900262ba484c8f64803328143f180910032038c33687471aa9038e04881070032004c0718a13138227444ce879b122a2af44898b4d123623b443188e1123a014c00781210e0616d44fa89eb12de551432c831b05223ac423c8bba81c7038c4e841218eee12c43ea8e2121f2390c01581210f220d0c52185e30e5a1efc6c98fff05bd04862588777005654a43988eab14aa3ffc6c792a881c7004c04880190eee014c08384b10faa388487c8e43072e00ac00786731aa254a43988ebb148a1eec8b58fff1c92148c2a392a91822363c36c8d93024210b422486e10b561e6c4898b4d0af202240718bf285f3258c7518948803327440488053020e003c00c82f900260c5c336804111be1d1c38986a5082606bc1e542f980320cec3e7809100a6003c00c831714261e6c48a8627123a20e448d88ed10c6041c19d875f0082103c17c845d087a27ac721875f00262d2485c81c124720c24180800d0112029433d85af08de123488b84ab0e4a1c5c1c8819d0916067c5dd896107fa49f2246d10b1e524f7a237c321181110f6007802e85f31e6c4898b4d123623b4292891510c62af418b8545075619e417c85e514aa10b460a8235195615e435d80330cb2414c4cb87e51775103e029800f062e27d21fec5cf28f10f2e755800c8677014c007924f0fa90c5e927928080330244029810700260c5c3b88041003219b43a38f5911be1c4c3528a1507ee104c20e879f122a2af44e08c230bca09742a3899a8033024418b87711426004c083833b0ebe1c0c2da8019130d0be61d589050bca324a00cc79b05f214944898b4d01ca006217cc5250f36244c5a680e5148e246c476891d122a26644cb80d90d3e42e417c8a35053645c219dc0130f36246c47687710ebe26444bd89bd1376375c35d843d07950c5e0838091001e014c1fe8627062e010419d866d27190cee4c385b50026041c0488a13001e0f0409b8703133a006600c89f4862f024402983fd001e041c1e08f47067612ac87c8397130e19cc18a879f1226291c23786d9062e070480e8db705d6257c4a2828d10ea103a237c3150f3e244c523867308de0a5c67181c123be1b7a237c3150f3e244c523867323be3ff40e0901d05d60bc44af828d012621d44a2840fa4fa151c6ac91d90f82530c16f433ba5c235642f14019862a1e6c4898b4d01b22454523891d05f236dc1e581c50d72006476042f987320e84518881b11461232083c1070fc50bbe3bb82ee820f041c04842ef89622a2c816929f03521eec110872c820f003c02981070eee4ba4017878f02062e440068a65207e32f43a0410780a6003c08387d5005e12c4545902d253e178c3dd93c8857f203c40587ed057e025c78842e780da362a079c0571b1503263ea83bf05de51747a9929e81231f8c50289fd13a2024407989f50026014c007866109ea0324020899d06760b9c17c846f14250be60208013138213dc20782f9000e151c94f85dd094603ec56c947885f30a8c00991a126ae06d482292b705f24b1227bc04128a60ebe190954926ae06b40e691d72006080a173c0f300a602443ea82e7075e284a19dc96f1cb630b2173c05301e61f544ce802b002602443cd891b122623b472d83af28a60cea064c0f300a6024427a802b13ea004c00789c104ca0edc3af82e712de2e0c48a891b123a2af4476883909ee032454044f785560edc00992d7038213dc87544f580a6003c23fd24f2a3d11beaa4832108dd11ce02b92fe86771f545df833a88df06ec2348820875f0a8c00983af14aa181c30287bf037a26bc16f804517b911a60dd8d4523ad103e2f28a550f76207484e43af8a0e4a9c2ed411f8f2e047c2f142e78706414457480fd020a0cec7e8819304f7091c11640f381e6281208fc105234103ce4fe89d1012203cc4c389f5062a1984009879f196a2452079c987062a014c04889f50cc2189c3cf891512262af45238b4d01e61b9c4d8840f0192047c1cb87cf038a0ebc178411f801e27d437386e10f3e244c5a680d90a4a039448a8abd123e1ffc523891b11da218c4d8881b01920e5c08f84690382070c35a857905ce024c4aa8015242a) (ReplayFast.packedGroup 6 0x6402a80130ba20044029823302021794748849719aa21b4a0393e5279606242fb8f1f12b108ce0158231046623a489f858684671bcc33a948c8463490c72141018032014c00980d322324454101812100aa00ac2e880110466161c0758101001a4a8c14682a7042b4bc4a0381890462545ca598215117230042e442338ebe1bcc97884450cea0fd424584970b5233543cb818910da220c14682311e6a24b447b8a07130e447c4a98a85129d08c64c989971342377c11942038032004c008812100aa014c137418f92ee40744af4121803201540158013002204840c741d9a6ba4d520c7c18f0f9e076400980530032015401580110406093c2c386750461093e0808f1504631bd4520948c8407006402a80130022014c36a822502aa4caa0ecc0130032034c0c7875f130e1f3c02a802b0ba2004402981d9133a05f407582250bc6177424b8cd510da161c25383f3052e0e6430a86db025a07040b0808905e505f6978817c83b3004ca168018831f006402a802b00260044029811f024315142a393fa823f00ac00980110dea3af202ac01300321744008800f00aa047c01740558242006400985d10022003c1e080550de60326127802e80ab004c00c85d1001e04841e087cf002201543c885450a8e00340ed90c680ab004c00c8011001e034c029911517e244642e8812107821f3c0c78c11019200bc721850f001a128c2e986150262015417f86f50db9032601780130ba2004437a80c8831f004c00c85d101a600440078053222a2fc409083c108aa140c721912722160ca400c801300220c143698eaa824300640098011001e014c11887d481a71f5c00c40cfa43e3f9200cc0191409033608185868123065c10340198fc6014c00c8091019a033c069853f1d3200ac0078121171648cc99c412180a6006404880cd019e034c08f80410a7e004c2238503089a40342ed411f805614fc36340d38a7e09941558507023d033e06680910032014c0699111019d034e8c28e211a11033e06680910032014c015853f001e004c7b78121155e163404480cf01aa167c8c593a51e2e2e745328bbd14aa18141cb837f1eca244c48e8a471072063a067c01900a614fc04880cd02421634557800f1ede033c0ec80d101a6028c8d0800d095a28dc965869d20e5048629f850b0a064b2c68440cf88a61dec93c40cd81220064029853f001e03343bb84b115ba290c7e782ef22aa03ac3dd83970242114c3968a13041a1e6c48a8879133a3fac4b740cd8026024400c8053005614fc00780cf019a080c8c280411a120e5c12e8503155e48cc05483af17e50976a2991268407014c06680cf0122006450980130a7e003c1db82650a0e142c2ed8aaf246629543038089015202048f891e2819b024400c80530056003c066918507823422066c0cf012200ac00c853f00a60334a8381d9802616cc54d40cd81220064066859f2a59033602980910032033c50980130a7e261c3cd89151236244c4708abd11da291c4e081d9072e080c557858d0112034c066831112de0e0c15282da8407004c0298c330a7e10b4281844d13fa27d42ed85e30d82179452a86070f7e04141a981c3136227ac11a800d080e2f8c0d5929d17ca25ba0ecc0910032014c0678a130f36246c4768701186614fc0078d090ebe142c4fa86bd155e16340e080d101a64852067c0910032003c78c84530ef62abc067923305fe4972067c01900a602442298aaf01123c641cb80130056003c73480cf01663c5c8be8f6514ca244c48e8a550c0a291c41c837f031f038ca28831112dd038e77c897a819f14fc229858d155e00ac051859f019e0762048c7e30122014c00780190a7e00bc07183910082063c87c815b22a62abc2c78a5508ae11c46b88053003214fc007802f0122038c0c790f90722056c5578457087a10b41df801314263d9448d891f11da1ffc101875f08ba103a101c01900a614fc007802f031e056c2c7809101c643e41c88aaf08ae10f41df8f65123623b4509847b22a629543a7842d008238ac0ef820324fa195c18e84090d76097218ec053001e006429f802f031e0efc1c8809122a629543a78e2b03be189c07190f902b62abc22b843d23e6163c2f281570f8604dc020842d08f6080c93e917900ae2ea42948657001a00c47b2891d11b6246c4768a130e06267412e86c104d6261c73784f91469097648f87ff1226291c029800f003214fc017818f077e024407190f90722056c5578457087a47cc8a98a550e9e18141cb804112a2453c2504203866a48520c7c053001e006404880e30722010429f802f002634241fe82030cda237c7ac87130d4a341c21e8413083a063c721825d001a4b3c30380ad14f9080e00c8d090ebe014c0488391001e14fc01780131426080c0588aaf085a1e6c48a891b123a2af443188ed10720f2c18e845f088610f4721845d061207043618d2b13cd0c76029800f0032024407183911a121d7c509853f005e080c0588aaf085a163c009879b0812245443c83fd210a44042d985e30e5e0c74075820d0f2e0a344fa83430682414a101c3910122014c50980130032342400780e3005e080c8aa8ac909660224053845d23e64a6489a8913123a247c52388390ffe302417c8beb28a10be69c882f884070e4404880531426004c00c8d090ebe003c071853f005e))) (q (ReplayFast.packedGroup 6 0x1aeca0b896b110e260a302c7c5027b322409e4487801a0ad424345ffaa4239aa17ec6f50f4e1bfc37d86e10fae166429b82fd205e16ac7678cf30f7e1eeca4481b72766475c3c98605152e164430b8d83085a44043948c3314121f6c2ff460585fa40bc67986f50b321bfc2d587a70f7e4ecc3c981b723ae14dc00b947129123b3c65686fb0dc21f5c5ce802902ba077c8fb8201085a53246198a090fb617fc09e8c89127223ac35d861d13b517fe6c485fb927223ac5e642fd8dea1e9c37f86fb0baa174c17e82a30bf633cc3df93b28bf7166429b87d70df61bfc3d386f50baa02bc05885fb0b1a0a8c66d807d0bfe21d49d980228bff138420a842921b6003432490d5005a33b22fdcef707c62ce4006860909c200b486a90db078d0bf637f86f50baa1bec2e980af05fa47dc77b801f0c1201fc66d42fd8a6e166437d86ff1dd6175c37a85d50ba602c43d387d70c2e360c324802d05fa15ac30487bb084a419c5158cbf1412255496f893f0ffe2674752896e8bc70c6470442fd815e005c03f801f003a1094833828b001606fc17e82008baf3b4c3008e928bab166429b8f05152d174e2cc85370b92173e015815d167247da2e4d17d016615ac0048609084916ae29b856d249a010c0048a9727d216422c3caf3155231fc02180ad1da6192427f850d03d2482a2a7c5a70a7a438a298cc37131910d6751940712b50b260cf82c8886310c421a8a3282db17b40b645299a72278c2f389c489ef1f4492444f592d22764293923a895b3db4333874289473c741498743094319a44644471861a0a3c717446f8bce18644fa8c310687501c4d840e986561864151847113fa11bc50385eb280e26c407389c1186227d433986f50685039e151832b00f6169c87387ad03ca07dc18080e701d111be23889fd05461864a0389b108de169c4e085e7186227d4247c673091b1bd4a46446fa80e26c4195852d0f5a327437087d713ea4aac504846f0cb2231c5ab88ed072e371c360447185460cac29686190ae61c0c23888e1157a2b5c22e87ad0dc242c450387d7280e32749564479993a07545b886f501a24852238c8c308df0a8c195940713623fa44fa8fd701122dc2073c0e728c911762da85a90b4e26c44e084070bce4a12224d3ed096d10e60ae83fc88471114209848e881f008c56c8c5688131e4c3ca83f487fb1914007864a87230f2c1c885528797149c29289c88783277c7eb89d0875f34e43da43919a72179c4f1437f835a0734103434399fe075488243418a7614f4006433580fa0cc42d391ad01d10c762ed8e9128290c5e29389e485e706dc52a42efa3d2510a137cc5123ea167400889c713ae44c44f2425d854a0b6c824807d22c9093e2f58c728467179c63942158392213442887e9004e14bc31084390ae9080e2cd8a26835314b47ce418f8f9a1f3c0b04189801e1cc40cc8d9d22d600b401491e0830716342c8863f0c820134006802f0ef235ba09ec6010c3a265209dc13d02760bb20bec6671191048600787e0823f0c4c4ab4107837a1a9a080c7791d35034e94083bd062d01563788f2e80a74bc43d840198d762acc997401384220cf2007c01300a6003c00c80110ba2034c02a92810ee219cc1cb90f9020e1bb46f78d43023e0c5c7a39129020214fc51d8cc724fe17742c78423033e17942d086a50e6644d4090817d26223e0473e94a711064c1c890417d9322263c58f89628243271488489a0823f004c0088449024104060098019002201543b881071bde1744029928121f2040422a800f078219cc37686d903820e5c0699407039e00348c1902d191a179489291471c921cac39981890a4a53ac89a811f0b923944175886d15ae539208fc8b51172291c4958f81031d041e00c80530026004402a87710ce64a0406985d1001e047c7a39129020e14fc2ee858f02fa1e9436c4107802600642e8800f00a6004402a92810ee2034c08f83c121f219cc08386f30db205f40e794ee82fb44949de8e490e55047e3399281062e0efc2588d512a3a524a083c0130032014c00880550ee2174463c405580a60064009801101a6174402a86ed0cd62eb408f853f0f2e176c2f18107273d047e009801900220154376866b001e047c0c18eab204e1dec0be81070f2a52320c1c11f0026006400880550dda034c029800f020205f40838795205a19ac0e781af03ce1a9c0ce84e104961d6a0bec66b0dda2e245478182823f01540298019023e048600980110cd61bb4419936b02022a4c75591d8823f004c00c801100aa1bb4007802f020e15142a39332820f004c00c801101a601543768bad0cd6014c2ed85e3224a3e0c07b91910045040600985d11cd2004202ac013003200440298055020214fc0d4811f020e004c00c801100a60154080853f023e034c3af8987005617444ce817d07320a5c0758587044a178c74e8aaf0b1a125c04487a519aa1b6c43681c105e5040600c80130022048437981010f221e54a4681010a8e1e5410187cf0242034c00c8055002617440088053042a08cca0393e5031217dca8b4215802600642e880d300aa04042a3879504061f3c008812100a60854119d48704660cbc11c4215802600642e880d3020201542a382030f9e04840299135042a03aca038233805602dc7bc8161003e04b4669410184061f3c3af812101a6) (q (ReplayFast.packedGroup 6 0x13fe27f82408e1f235c46a888d156e3e3a262c4c50aa11b5637886d48e130944145416b82d6434236ac66b0db51b467ee862d1bfd1b3e0498fb51cad1b2630c8c728d8f149c61f90ac837306e4679452f803a08848c6417d8a5e05f2236c89f16a211b476e8a328d8715b426f8cda8d73162c0ae942e83f326d44b0854b128e07e404389a90d6b149c359c5e70d631874889414382861f1234fc3310546317c44c815128c91a7637a82a3161a48a4a464693865e3132266ca2508a20754378866b26d60d9c8af800d055a33ec7a88d6a895b137c16f935d0ace183a251d1c30ad5090e66181330cf2137c1f2934d0045006e29d84190ade330c355400395ae2af42938fbb0f621544121811b099a202c3f9801b1052225c47c86930006019c15d84a3095a2322001c003006e3dd42064693957a149c2a884cd111a101c1fc87430946019c01b803511921c248fd44a3957a15442668e5d09461f9a348c6230c322634007897e8d1b14dc66d856d0842184a334c4df0ad5199e00e86128c9b06a44a74645841e0cf231eca0f0c3a278a31dc089161918de75b8f1327da4162313c7910a8a40b40ed8df28c4b2dc42ee85e10b0a141421c46218f2215142a3800d039e37ca30ac5e513aa17ac4e494312669175e3118b5d127221bc5a885d68c0b0a9c95145d79a5a36322e4c62316a90f2e723800f05d30ba41e589b68b0f391434993aa88e33edc2aa89b3080e27ba21ac3a512fd0ba61e58d02840731244a5414d86d61eda09ecf33221e0d6a095c12b029a05d205fcb59074a418449c40ad8fbe011e2cc85370fae07b43d68f6715760c2c19480ad0b0e02fc09e86090c021efc02387930cea19dc833856d00ae4e949d38a9708a6185c3248d3f226a28242e4843524e6080c24382e91272219423889411c122512238c99d12de551423840478b3214dc3cb85d715de19240ae859108a210942b680472499175e2cc853723ee2a5c228804d084a49322e4c98711022adc442886f1b1238648ca413d817e07b47b387d70b321eb419480ad0b0e005c55d8537205e336c77585d7027a0bf41f18453084a007c010807f21c2011c324802905162cd41024435a26a49cc49c893f10de1ffc7bb848684072824101927285fb14dc2c8858d02ba172209ec1e1027a10948338902827b007c010807f000e06fa05fc1ed1ece1f5c2cc87ad065202b42c38017157614dc09e866b0842106417e8cdb017e2a5c2c88509086a06e40d785e38046174e039800c886b1064335853711be1a9c6e18ad90ea6175c03985d90c920034900802905150bf667987bb27f902fe9d2917d035e51740e7802911be1e148e440ad8b3207b43d6832906162aec7b387d7017e04f420f84190baa02b466d81b38b9e45f2056cf17011233cc3df87bb037206cc35388df001a1e4c05682fd1e9e40aa17ec2fd12b625d44c689a302e22f1457e912e85fb1f6ca2f8203927224fc43787ff0ba504f60f6902f19e61eec71a40bf8b3207b43d6832906162aec7b387d70a6e02fc817856d1d9e49343048cf300ae3a2400380090086011c9d38a970f2e458c30b867d25fa44d42f1895b12ea26344d1817106ca38b45e240bf83da3d9c2cc8abb0f5a0ca410187d7061614dc208841b027a2a8c54b84470c2e10d432483c502b2181431082fd141236244aa85e3127a015c05f88db1a4215aa302c2031546111c3eb8a97086a1924014878702b20f1420d91630822166429b860500ae1854310d1cd2855185654b86170bc62822302c56b22f2297221ac6170406106c3eb85990a6e3b4c2eb863900ae3a246e18605226a178c4ba89a31c8a0d9471684348bc726744b789551b1224e443291350bc5174e89a85d28c0b333c8e694750bff3d3c1e4413d8b3207b43d6832915763d9c09e8ed30c023ad40ae917c827b07b47b3859915761eb4194820308220c2c29b861523ee11d409e801d0c16336c8709015274a45f4014828b2402181217ed13505fa1f6c2ff945e8c0b182c3e087970cf633e209ec203083618548fb916320323c5c20887d7004604f487080ad009a00bc31087bf1e9e0f0a09ecf170112080c3eb85990a6e003403f856b0f7e1eec9d0821d05fa1f6c302886f127204f4a104621a03202243eb8537000e4384056804d005e1eec799879705fa19f46da875f0c0a21bc49c813d237d185604487d70b3214dc30b815d22fa02cc324856b005a1efc1e48ca7226a0bf46c485ff927224fc43787ff0ba74654243c95d12863a944bb42fd92ea26344d18e45225e2bf421a42038b3216ac2e985d483db1f5c2cc85370df61bfc3d386f505fa457424380a91c22080c2ea8509195a3b3c7a2864918be0f140f68306890f1b843eb8537090e33cc8178cdb0baa01e403780890046138420a800d0c2a17fc504461596c220222ffcc330c0a1f6c438886f11da24e4a10861723ee10b435d947e890f1f5c2cc8537090e16442c680890146029c30b85ff1412508449c886f0c0b465c58345ff803a29142ff84291d9d17fe00e8a451b4e192428292fd0bfd121e01087d70dc210b48808ef70a9e40bc3dd84870c2a18145044615a7424dbc1f7800c8c0b30cc3ed85fb232e1f1a10ec2b10439121e0108ef7205e1eec880842d0fae1b8429b8a090bfe1f6c243800b08ae142454b80891866181449c886f11d6) (ReplayFast.packedGroup 6 0xf2201dc03b0ba218343eb82ab1506501c0c289d113be28244d889f505ee2a9484f403b80760aac54189c1030a174430694070f76277c4e889fd08de27ac37d866d0d4a2bfc1f38b92830b0ccc23c403b9382261c2e889df0ba218343eb80bd007624dc8568a0880770a3c2e8860d0fae0ba46dc85e5111a08dc4eb830d017e232478085bf188a00ec0a0809d07be06147004237866e17442f2860d0fae0ba46dc8abd261a3974611888d051e232478085bf07b6130c27488d910de2d447d0857501e208dc21988a689d3205432780f109d2229a2abc28f215a1b1c81080bf127224dc6ed8401012e2d442038dd289eb25fc4ae89430a4e444a0fcc4f50aae07e227ac4f5129d155e4b7840712aa018c0b88f5d0aad08de44688c91e020f6c078883f112608dc3f649778cc20a3c48049698c3a319a49fd2ab163117f63bf800d0cf215043cb405b8a4e3edc2a885fd00c2016c7e14911845252a2486cefb1a45242e3318e0a9207485447cc029237923be20f81e687bb06ac1ee93c6829f053c09a448b8822122a474c42527811ae62c886b90b1923464ad8d1d12b122663788898918f256c4a686d1129522de3ca8ec8900719cc3b888031ff922ce339802d0ee64232448c67309ae458c44848a38dae079436f48a19d5e1b7c582815f19b1227e339802f28da3d2a44cc66b2085037606e879a912f24544898ad7156e1ec48da89d491231c5c36b48858ae215bc29b85b081ef03dc2f0488193be27444b78955140e18640b885eb18c921c631f8641089607ec0174851a2da1f52412d39925221782410c323113120767ec8aa51fb9046e26f81330c2500060d180011fe60b0408d8de081930ef41df80c89007392439844cd865a005437e81bb05f641147f18b8f05524ca21b3c367099a07545128a9102b60c142288e428f971ba43cd4799801e1e64395872922d600848b14799801e1d243a5916322d61cc2136c7c504da1f2234fc9cb26ca265a2aeccf30aba476a12ec10f02ee04d2119c4e10ad1010e1c182a504ba200c0214071805a0f22021c7cb072e1e64357876104ba001c3eb80e9054a0e0c410805726460124038804306be3d3c42888250046291486d85e509aa136c3cb872304661a7c1e4802b1a7e49dc2c7859d21091a7e1c180e90fae09743b0869f0f960e5c41080570092010c003932310a201c452290db0bca0a941af88250046135426d87970e4608cc1928c4d14122074436c61d13bd20763e48939127a22e446d8651138205c42ab894f0ed3101c4a34233854a36e432182e9103a08cc7af8ead0a1e10b42ba88c316a22af444689390ed23e3c5044851854a0e0c1af8a0d003a20923ccc799054a09742a187970ec2001c3eb80e90706011c4108057264601c41af8825141a291433990db12a227ec4de89db0bca05c4293861d244d2096010824b0c1e436a410c2a507063fea3ccc76104ba1f5c07482a507061e643e58397100620764eb89c91b7226dc2f3820315d6235240cc32505b51e663eb87611b72097407482a507061f2c1cb879913ca256c29681711032271c2f38c730ca2263446c8325117229ba40cc53d00ea0b6c19287a9131a15ac2f28c728ec3097400480070fae021c29c876114ca41b4a358d491b851f2e12e82a507062ba40228ffa8f3336e415288190f320c9416d87cb1d051e661748799129a26e4367897e90330a94401c0751ff51f2e1748799129a26e44ed86cf12fe0bfc58647999fb224e449e8b5111b615dc04487991a3e26f4586897a8f33179c279c65104df05c44aa425d8fae03a4152838309e6436c12e85d10d3e0cbc16d805701024c8c00f8cf906be2bc438e871904521c7c1cb800d0f320ed495f8cbf0a820fb474186430a1e0754288852113a21f2c4e389e504de179c45b47cb93be27047ec893d11b644c23ccc3970ba21e5c2a089d1046736e41748799131a271c4f2823312b51e664e0879912fe179c3e58fd88f331b3c4aa4721854a1e6212ec4f321b60e0c3908ad90ea201f412e8fbf0f521a8c2b84721a91213cc86d82a50706200c40c8721004601f47fd472189c23b3c390481990fe03a415283830f521e942d182d904ba005c0c6874d045a09dc104480389e6436c3eb80e9054a0e0c828835f072e055c19782db04ba408c3a684d709c214e42ed902f1d9e185c6bf864b0f4a168c1e489f10a1235cc3cb800d1d0635d432b81c114121f6c7ea893911d627d44f5911b0d791e9e2b4856b09c22842279c0e9054a0e0c279948919e513ce27987a68fa7422c35247a781023fea3b0c601010d13ce0988ffa81d30a941c1833105b601b416c84f30ba201dc3a0818d001a091c01187d701d21e843d38db90fa600a41168a45095219e4394875f0f8a0a941c1833105b601dc27985d100da1d0416c818d048e1f5c07487d3005208b452290db0bca1e9c17487608fa70a940848f4f07922bc23d3c2a506620b6c036807709e617442d0800d054a15043cb8daf0cf2029c0848a0c8e830a941c187408f431f5c504469f854a0e0c3cc40e987060a943cc8383054a0cc416c869f09e617444ef89d101d227aa3b4c9b9182a272234fd0f103ee1a7a3b0c93911720a941c1833105b6015c3a1c55313811d068ea90508e430a941c1832f209e4ecc16d825d00ea01f43a68f31021200a40ab822d20a1)))) (q (q (ReplayFast.packedGroup 6 0x26821eec0170f521e941ee8783120647640c9820b0e120a2c39780210969109e1ba8ba7125622e44328c5b18d90f763d287a9002e23e21e1c5370a7e185c29187d70a5225bc1e489c084fb1e5413e832906010c5e3bb952284fb07349114241848214dc29f87d70c1a14a478c851f002e150491187950f221bd48b08a89039e52341ee84270afe16248638c9d22ae4a04547830b051612f43aa820509ca067c694802304fa03d41b0427d940e529c9f84241a4461e443e78c9a844745242298c1083c328fc4df41858df63d9c0c281e103d315040058009189a167422183290b1a16440ae8d1083c3011c4e08047090e00444ef86fb1ece255424381850cde1bec7b3801703c212ec4b741e18df62c443a24185808e121c00886fb1ece21841ef81e1030a25444ed89bd097625aa0f0c2230df6011c33688df03c2476462684790e2506164308223090e1bec18b87c30d6231340f081e9078609f49ec82b10ce2064c5b2818483d3088c62681e110c21bec0f48671032606542408bdf0d4d07a61118c4d03d21bec4308f670b3a09042238047090e00440ef800d090200a413b908f0c923c5c4cd46b190c2088c24386fb008e21fc9ec86b090ff19c493846b18f861bec7b3848710c20f7c11180470022488c0ef800d005a00a413b84570c924c6c84786b0862f121c43083df008e004437d8f670fae26344e389e512b60c5c50189750bce25da430c7d714120ca411181cd001a1dfc1cb9223055e2bfc023848700221bec7b387db0f8e24f446d89df12aa270430e81712169088e37d82231ece0ca46268017041248541398e8b22be0032111c22309011ac63e189328903121c1ef86fb1ece011c3eb893287bf1bec7b38745065e0f7a111c047090e1bec7b382230cda27040238011008612044b786b113be37f44aa46b18fae011c00888b5156e1ac44a6895b1a2e2542358c8bf107622d455b87d7008e004425d89db13ca2fbc7f08089074e10d225dc5270bce1ac43d0448192a627744b685270bce444c30e87d71405088e0218047090e004437d8f6708f200347b782b1035e0674500852311be1aa454986a7041a21fc111859d081e107439987bd040a1f5c50484bb08ea120430887db10c200bc2878617124e24e449b88b911ea26ec51291ef147f254c4ee8dfd12d928964a889db24aa25aa4ddc9bd23de26fa430c0f51a7e0d6c0ad8592890f011c335848708f221840069161039e401a430c4870fae011c37d803b0cd63d9c2a084511aea1ae465f92eb10c219ac4dd8747082e2e645a584e490c329043c2802b1195121e33586fb1ece011c2438def25d6289454492230d72005c38984ff1482335c0069277240a24ca243c0470df63d9c225866b08a22a4c0cf81bb1486114c64b801712060c2c1948a4f226a121c4308c4712dd21864a189411be22512243c99d149e1d7c3eb88631106218455b858725a628fc2434a4f92c626441b282f916023322521c44b008e19ac37d8451152606ec8b0800d1ece07543eb8479126529066d989f09477126c8e3485f8522217a51bc43719422eaa519c9490a4e253217ec58d0b220bf40ae917d0ad928864be852d12fd14c64d1853112b51b1e2f386c6810b02142f085dd0a0a12dc33a8cd6890f121c4c640ab8156003218bc317138d1ae62ce86f3089628ec28686b8942f1bd452047698ed2252250aca09133a277c4e8862d1b29188e4b28dbf0c46003c4ba4a0f81261b4227fc66b065e06ec02a820b04a213fa03bc0771ce913fe0dd8f6a848313fc120858d0b2600ac8c949ffa06a16fa3e9c0a123421f4c00649fb8cd606ec02a8ad90f7a515a4fcc38b15b127b65848d9484ff10b487889d106624aac3358ec31bde1b6c083827f051601540dd820b0f7a27b24f9c07713e527de03689f386460b6a256c4ad0f81183e007860e820f1d4c08349ef8a923dba4f6c0d705c1275e37d8fe311821aa4242801693a7186461b49bb8dda1c4c3a391cd00761f024dac6f51ecd26ce00586771be526be34d856e818b168ca21406b818a031c019806a80e300ac038499b8b3a488c2c743ff8fd20ffc3f54999854a0d7a4c9c791130b1cac283872e91cb1dcc6ab48a78e561cc426b84b491271e4482382d30ad6201626f856c8c730ecc402463580f204cc2b545838c6a18e42c191bd1f5e00ba140d4870dfe0a8c586921b03aa421c0ad81b7078e3f2c14094810db91c3e53088b50d9f522c4ce45fd8bce2982238c8d911ae22e456b8471218a3eea27ac4070aa222e44958a2f13be0cbc7dd89fd06c60b6447289f5193a296c3b886730afe228a23cc2b3215110ce1cb8d62807717443068043007625ba1efcc4d002d00ee4e085d10c1a1f5c02185e50076282443683df0a4e0f221efc94d02e2194446c88d5106e2adc5f783df0f9202241558b3e87bf2d6427a403b938200ec2e8860d0fae1794199846b0b42230464e82f710da282217bc5d11412277c17b87c9124e46fc1cb9373055617f217bc939117208de4d88a6113d500ee2e8860d0f7e1f5c02185e51b720ba401d933b05ee0f7c4dc89b7129231cc0b8823712f50f7e6dc83c9a226255217bc2e912c625044b389650d9e05c44ae82378ca20aac387403b8ba21834021896f007627042e8860d0fae36e42f28337130e27444ef8557141106161af835902ae) (q (ReplayFast.packedGroup 6 0x2bbc71b40a193fa28244ce89eb255e4b444b78d950cb64d2203fc04b00e600440078087136a1bd40508a09001e01fa050c66b286d01fe03f899c80a328244c380bf12dd012e02580730022003c043805101f630d40508eab0f2e1bd40ea800d142e4dac1f5831c81f701cc025940700a202141958011001e021c3ca85450a8e00340ed83050602029496e84552412219a050c32b001e1e4c33a8f1501420c0c07d8304810b26d40084051809601cc00889b5001e01cc043899d00e601440078a0900ff01fc4f54081852e2672028c04b00e60044a0386f50c420ccc007808713f619ac0f38797056a01442f0838d010901fe4fe8987255e4b4432d83ac809701cc008800f010e01fc0048547010232348ff865708160cbc0258c4d0565012e0398011010240e419786f50096003c043807f001247fc20585870a8e323400b85ad0b0617742ca80eb008a1b4c7fd820906c60a14504899d12aa261c0b88cfd1d0a0f3a025c073002201fc040800923fe102c2a3804b0bba36642c290388817151c0048007001e021c192840b00961bd43128aba8817003c5708aa101f7460c593408180fe151c0398011001e021c20585e11d22176c028804b01f6112404084871c82305a243c5ad08eb0ca464e4081801e1bcc23a808119da42fc62744759c822a7a224c073001e021c499440b801e01cc043807f001200441c69145096e140c37a86dd03aa24ca1c6c4d710110ace504899d13a225544c392d1270501fe039801105663c5403f807300221bb4007848703ce40b474885db15de0ff20f3c6ed001621fc0d7945d039e2a240f390c708ea1e149e98204856701cc0088f1500fe003c1598cf90f8204942ef85e10a7e15146bf800d13e2326a159c07300223c5403f807300221bd40078087122e341c3cb8081205a51740e78785218d054e00f8cf928f10416006854517cd020600780291afe307203fc0730022003c04381050f82054c03f801f094e33bc040800d23fe094e1978a2282a701cca16410580e6004400784d70dea01fe03f8eb71e261122048c4511ae901fe2838785228a00a478a946c80e7003c29c8601020a054c767902f1f26169c3d285a32732125c03f87c10e66024456c875300fa01cc41a86171afe27c431b8a090fb6249ca3189368123054c76785a30b4e005c08287a50c0201fc3e085391f264e6426b875904aa1ea4128820a80ff054c76785a70b46005c3008539020a3e4c9cc87a90f4a1ef40ca86ad00fe51aca3c82cf094e1e5c048800c80ff180429c93991d1201fc6778f492a110656097825305ae0e320a9c1050c0246ec9438ed30b4e1e943d485a3002e054c210819510ea0494727838c832b18049438419002e14e43e0906515b21a8c3cb80fb001a06541034153820a46ec76985a30c024a1c29c8eeb1d22176c43586010a7204148dd8ed30b463bac2ed8cdb1d220ff4286800f25ba185c94385a71fde1ea43d280eb0a962bbc3c9906506061f041b1800f0b0e054c4d18b8d0a62256c4c68dab0626024c5e9887a82a749cc49b8879133a33f44c3410593fa1d843008539001e282415989eb0cb6054c32585990f4a168c08289d1255e01fc7c992871dd6040c2ed8d7f07fa27c4284857f13ea1f6c9558927223617ea0a9c0470b4e3b4c03782b313d6196c0078a090ec2180429c89d1255e18f4979892713ea1f6c49c893711d623d45a489b1081647343e087330e16125c0a985da8c7b003c50489d1255e180429c85a70ad24a1c0818ed300f201bc1fb876112de0acc4f5800d26420f541f48f0307fa32fc39984e724e6261c8cb8939061a0a3c65b886f1b0e32043708aef13e90ace30085390c7a169c2b48ed300f20aca31ec76112de14e400789550c961664082863c8c97180429c8e528c7b28242cc89d1255e3dbc006866f197e261c2c4c093017d04163008007020901fe03f90151dbd15fe9798d7500190ace2108ad9239d041629c800f020a0acc5328f491afe192c8a98bbc845b0d7c7a7822c8a3f016c9118795065643fa246d223151215fc64e40b38df621fa02dc0b30a6e488c0bd853f091a259c4b1897500b606140fc448d816614dc29f8a09091a27040fc89de891b148c29f853701660614294851f091a271a28fc52913820f2430e863d197625320fcc5e70c3a07e225ecd39212512364ad8ae7163a2ec202dc5291282259c4b1896112ea25cc30e8c4911b2235c45c8ad700b60ddc3da4481976215443b4894e87bb0d848d3835884831e543c8848c83c33944983895c8167148c2a1853f0a6e405c12081e1016509f64959359140d07863eb83dd13ea1f5c30685290f9e0e5c45c81e109020edc1df838f021e05dc09a896f04fa4d6449887ff127612ee2a9855100c60fdc3b49513129d120645c852918da39444b783c390de219445c8529051e221c13e837518b60b0c5d38033108624c43f287ff17ad09f64ac8bb11389078645c89f50fae14a40f0866112de09f45718c6c84fb0e5c1db8bf28167090429b853f0a4609f4059863f24261f5c29483dd11720f0c63643dd8a5224ac478896e878727d445c81e10cc22b8c4b740b384fa090429b853f0a86150491185230f22115c1e187d50fae14a41ee8593011202cc78b953b172211e49ac892b117220dc4378c6d12de44bc604447992b2262c4b989c518de) (ReplayFast.packedGroup 6 0x1ec19885a721ce3d0412981b7001a0f9c20a86350045039e2d3800700120aa429e854f290641540dd84df11d101062d380410a9e039c4b7807b054615b40c8c53b04a60032073c32b0b4e039c4e885370152383c27b85a701ce274419587ad03da1f7a073c0e7280e021c020854f0b4e0cac3d686e1141227d42b989b10fbe4abc76789df0a5a3fa45ab92ad16a20e7c6b68939133a32fc9b9853b0019039ea0389b1010e27d400787d713be281c0748ba71a6a3fa2020c5a706561eb437d8040814b01ec9a74041810e501c0c889d10b4e0cac3d686e1136227d44f580410cb21f5c07392af141225bc05289df056a1ef421440a593ea14b45ab8a3726a60e5c0e086eb13390106a038087032227444d889f5140e010400780e913be039c7f487f712dd01064f58087280e06444e883f7136227d4504804125e21f6c89b4041a80e021c2d3832b0f5a02945048a071dd627ac0c889d104fe32fc020419181521752020c1910c2e18b4020427f9ada419c0378668832326c44fa84370dca26741cf8b6303221794a0789de832314b432c8fd920be24e41468b5111d615f45b3893e814b2824195808713ea27ac32c940713621b9429187950a6e14f429c853b0abe27444ef8425001a094c21b862d003e357486a81cd12de0e5c60b9353032202944ce89fd02122442051c537140e169c0519263205e15b44b785e500ae0dd454c89871c1e1f7c3e8924a8147021ca0380a31ada17540538141062e1f7a0a0ceeb0281028e05185d50a9d09b62f589688283248c80887288273082446140e9801e17ac4ef40418082277a043c105136a04e495780e9157a235c45a8889169a2adc50489d1017a27049688e57280e26c46ca8631133a021c4ef85e7215a3c0413688151cc6332a074c14102720bbc3d282f313d61f7c08289c112de521c09c8a09136a2744074899d073e09fc2e442f385de1e944da8141020a4b444e08139255e25bca4389b11412274405e840708ba308c2aa89df0bf24a94043804b133a19cc1cf8d950b9224e42168b510dae1b6c72b8e6d0ee6019c8488823026e20ac7b683ad01350bbe0a0896f066232720a0c139136a05044f5810505de28244e889df0c5a27044f5866b0bce0bcc19b8557130e090465f42f393be179c50489d10c5a267450a82911bb50bbe3768139010e45a43ef8713009505060a0810513810ad62d3804b0c023b4c03c94ca830f32fc4c341418282101c1a14141936a2744292854b056e04e450480bd0aa2155408e805d255e37142f389df010e26741489545073e3654a0385c9127224dc4d8842f16a23c8442188791cae1fbc19f8141030e20ba0fec375051e2c9209cc00f0fae04e40fe832b03aa43aa0fec337020a261c4da89df140e17ac4e886190a5a02f44e082091186235c7eb80e5203619443278089012e058c15a8c231a4a07f215ac8b51172222449585bf0b823eec26080f106ee20f2104c9c113be281c2f58abd00060e4209cc00f13be1f5c50385eb136a274430c899d027216a42d389c115be24ac49788b916a2236c0fe8c22827304e416389ea8273003c4ef87d7140e17ac4ce82b5174e24ac45c8291056e26d44e8852d020a27045308c2304121a0c09c42b5a07225ba11dc32b015208ec3ca8b75244508ee19585a11c1e289c229823b02be0ad43c98d0084771dfc11d42b58b42289c2298e0f02be340454882ad055e228211dceaf0b1633ea0fcc96f13820cbc62685e7046e22e449587d71a46281a042c1f908d6270404289df0a4e179c2d082c713d60adc11b88b50ffa26d44fa8659103e217c146828f133a261c8d2851f144e383c1da8ea083f308ec4e08955056e2824a938e030ba2281c4ef8185189a07e211dca09056e0ccc1948955130e08ec05689c12a4e174435a89de84772824957858913a108264d882b7001e277c2f58d23125624b449888b910ca23dc3ff823b13fa08241858333065225544c3873d1bfa05c41ba911f18b6015c02f8059138248b41e9819f179e0e8c1d08287170e28ec42b89eb10a63db40d18a950e21082600789df1362348c49588b9041231da159cae3130d08ee00789df1362348c49588b904121bfc3d6800f13be348c49588b9041224c43ff88650bd61bfc15b87af06160ccc1948955130e37f40b8837511020a3c4e0922d07a60b04785927505de0e8411d828713ea27ac42d87e50346385c89542098b52168c4aa8dfd1381079e03d8f6083b30e9473940a18dea0ca405041bf9282175c4b241b18d2225f2082c5a70666327207dc6b9161d02fe37a8329189a30d400b80a19e1a2e6c12681be80ff012c039c00f0fbd012e039804b14aa01fc0508389036e0cbc95a82e10552485a050c07f001e01cc043952680ff0ccc0258a5500e6004403f838901421e4c6548f148143012c52a807f071201cc0088333017e35cca038797191a47fc07d8b5301421684757858d0b96102207dc6ed020d0286039804b14aa01fc1c480bf001e021c30380110f2e47fc2f28333014203ec17081051c6e161c37a93b5141210b44e085c913a1041602b86171afe27c437a86d7085a27045a789d081f701fc179804a817f1e542a2854703b206c400640a185462fe44fb81b1020901fe02594070c0e29540398011001e021c03f808501421bb433587530d4a189c5c983e3276a))) (q (q (ReplayFast.packedGroup 6 0x1e243c6854c87ff3964344868703460ffa214c59722cd0ea614b87ed0fd2206c1d48644884f11842a8440b86821e5a140d1f50501060e00781828807002c44f43f99c864e6a1eec6af298903860ac80e083db15040f640418ee201021e7c07f024102ce00580b287931e5441243c3801e282206ac54101a90e4615690fe871b03fc7c4427f8a7209fa129c2a704a50d0e15189f2867f151447142f98a722dea173c2ab0c710436151882081f31dc461d400d81f2003207fc0ff001901be037800c80db01b4006404d809a0032024c04900190116022800c809f013c006403180620032004c009021904260048108821f002408740b7801202da003c007021102d600380b4815f097405786410c7e2c1417c40af84ba02bc17382f98efe0cfa173c3bf160902be17382a3015e111c91281bb19d102be12e82f9015e0cfe8d08caa85f30b9c00b802d054609742c781bb05b216cc3d2906e85cf0a8c12e882101520efc1de923d1e360b9c006425d8f2a488c12e8b7c855f111c2cf859284bb488c2a18795001e02c412e83b721d6064c8d48d2684bb0974911853701524e1429182af29b625144af899100c62ea429b8991001e179c4ca42af816202a40449223055e4352177cef513f90abe91185370a460e5c1de9219055e25444a0831b001e253414889490f3e179c48a891f1c72218c46487ff21de2eea157c31f21321e7a12ec581244614dc054938504ba02c42a085430f2a255c4e1897105de0abc4cf42ef801e0b8c1db890f07b90abe18c8063001e27841b28291058621a43fe8dfc84bb237428f41fd8bce1daa08cc0590e8e1f8a080c02d00520ff408040598e8e046406d805900b507a630c894c8107278c30c89d480b7000c4404059818a1bec06d81191e861d2c3a3866d140e0164439859d0a523d9c503851f197e005c194860d071e25bc9fa8797051a0abc041825d00520a2c105819f164a0c6417940598e8e046406285290df63d9c06d87330cda01644b786fb05de24ac45c8fdb1466109c0cf8a790d51016637d8f670cda1ccc3a3811901b6031402d81e903c214a44de8963137225ec4a481fd1a460a3c0b88b47124a24c402c87ff05f22f3c4c887e510aa039a02dc9f500b61e5c14689c112de0cfc7cd894c867f14a40f0906b0a4e348c895892b0792199433188b90786187c30d8e5d0fda0c761d0881a818b1bec06d81190e9219b4062831d067e3d9c2cc85ab10e610642ea80ad21e63da40c1433fa1d2036c08c874711010cd62f583338a5a1b2218ec0db02321d1c29b90e91101031637d91e901890bde6ca899c85e7000c4aa42ef9fee348c4b341fd938a258c0fe897a83db36cc2c64189a0ba02da06dc8c5054a0a8c0f6874b1e8619b419787450376275c46091690df60f7c06d80d101ae0b8487486a9024a4c240c4818f8ef21ddc0c7802e85930e6456a42b5940e0ace4ce8955272e0aa656a89de848f27144dc899115aa2522104c93514b107c631691c483db1d1c3ef41919fa6368209cceab0d29021e3ba808682331d1c03940e9862a261a073d03d15fd028e3e086ad06c60b22043c02f0ee62e2203ac13119e6180403a82470e8101462b9861903ee4aba020c67311a6200a001c0411382501c4d880030b422744043801113be179c4fa84371fce230c55e8c2308060fe430c8b51127223644468b4f017a014450487d70411014630c85e70a4e3c042df901b1a2a365401a84e88007021c020801113be2704a0389b10006282402889870656179c30e887313d611bc38782f713a101460018a09010e010400889df1382501c4d889f505c6465c02886c713a2101c04289eb07be25ba001c7d7010e010400889df280e26c44fa8003118606440518f6680072af404380410022277c4e08a070be2149c05e800281470104a0389b10146274404389f50022277c05e81391fd1028e02089c1280e26c43ef80a3130e021c4fa801113be281c2f885270df627ac44e828d051e13d44b740a38dc2021c020801113be270450385f10a4e501c4d889f510e627ac11b8659080e22e445d892b033e3eec5d3836317f225ba001c0030aa5014631688ad1fb1010604389f50b4e01044c380e712de03a4186805113be003c29c827f1412465c86f8429288e27ac03f865903e2291465b8119140d014602880e712de01044c394071362021c4fa80a31fd23d9c4e840a391862d4456b8939215a28243eb8b5b140d014607483f701ce25bca0389b1010e27d4370805114121bec4f587d7140e0dd42f58c850f6a27f449580a303d9014607480e70082501c0438987074a25bc14789f500a227442968fd9126e1bec6e089ea80a31f0c2ea80890c3a014213fc0790c0615aa0f6cb5103233fa44e840e981ce25bc2d380e90ad243a44f5808713ea19642b680570bca01044c3828f0322281c0238ecf13a207b44ef41f7801e277a0c8c0e712de01041be898681d30ccc020898701ce25bc147808713ea169c29185370a7223044e889df13d619640f68a07032203a49b18a0883db1f5c504919720bd0646073896f13d6021c4fa865900820acc7cb40e78b4e501c03d80e703da15b43ca819083db501c073807b0662169c4d8808713ea0fdc0f68795054e415455d800d09be07dc17083630f7e090c50389fd298a23044f541f7836e07dc19a802283db) (ReplayFast.packedGroup 6 0x14e04281f90ebe0bcc504800f13be1f5c50385eb00a625bc04680f302e22e9c495892f1172236c7ed89c115a218bc5b5826481e7021450480530ebe1f5c503896f001e277c2f582f3130e0c3c1ba8171174e162c497839711b6389a046c7d7001e016a029c0851412003c4ef89fd0fae281c2f582f302e2014c04689d10c3214b432888d715ae22342df85c10e0a03ac0a687b721962672046c1f900a62cbc192808514121d7c3eb8a07001e277c2f58ad10b3a2704293808d27e224ac45c855301e608da046c265076e1614570405383f20214504875f13fa1f5c503800f13be17ac1798987011a267419989d100a60e5c3ea861704c6235c56b888d145e27ac1bb89c10f62149c2c14377854a2b442cc853721e6224c219426398920bca029c2f3010a282400789df13fa1f5c50385eb130e02344ce82a5062605c4029878d0536098c97887b90b15098e0b885eb0f6224c43ff83cd07a20ddc1bc82630782186c24d890c878317ac3d8892f11b6249444481710782187c32843c1902228ec42080f10b89014e17980851412003c4ef81f90fae281c2f5898706662744029852713820cbc5684053810a2824179817113fa1f5c503898706260f041e88263079a0de41bb800f13be17ac029861b0c3e205c013880b11fe1cec3b786612255014e1798987010a282418989fd0fae281c0b883c1079a0d8c00789df0bd602344ce865111ae2b5c390805288671664292856d0d360b7a1e0c2f313fa021450487d7140e003c4ef85eb011a2674152888315ae28bc4f587b9155902364c38297272e0dac88f888315ae21e438387b6810b0bcc0468987010a175c4e84085962e281c02589df0f860bcc30e83c11382179c042896f0086121a1e0c7c3015902361798b17140e012c4ef87db0c7625bc325899d0c3a023421987c8811b1f6c23a893d11b624e45a8863b12de2c5c503804b13be1f6c253861d05e605c44fe87670ebe16642d1865313a20f044d8852d1a7618cc046842d08c611946f7846d1e4227aa325cea7159918ee58b8a070096277c3ed81f9094e010c597899d0b320e7c4e8863b1039129e58b8a070096277c17989c10c96010c253464b92de2c5c503804b13be270429386b305e514f633a8677277d07e60fc86f50fb512c617989df0962274211bc5e7046d12de17989df13a225bc258c98727aa06a20fcca090fae07e215ac9b113ea277c15a89d0842706a44bc41f98dea281c3ed86ff0dc21d7c00182f313fa28244d889f5001e277c2f581f90426267437d89eb27e21cd40b8836b1256270425b8c85196e27441fb90790b3214dc2d5902f195a067c5fc8ab90c250ad62968a3684270bcc4d8800f13be17ac4fa826502e212dc4e88a831b6507e617986ff13621f6c5048a07001e277c2f589fd13ea19843af8171096e27441798987062605c400789df0bd627f400186e10df64bc44f582130f620ad44b781f9125624bc53582a5065e14dc2cc8cb711b641e43438651033e0fdc30b82dd195a45fa09cc13905ce07be30080728273003c50482f3133a12c42f28139255e27b209cc5390962179430091b103de04e474f85991caa0fe454b850923ea115a0f7ca07001e282429c8d7b09665214151875f03de31a430b92af22162a5a258c5391d3e000c2588d7b0cf20eac25989171b3e3a441e4928d07f912c629c8e430f2e12c438d94112732168c7c89199084912c625891f50a7912c672185391d3e000c817856f27324efc9d284b11a820ff4194913c8a7b14e409c8e9f001e3bac212937f0a7a00846c08d7f28190b9e15590970a7232fc74f933125ea0b9c2f08f49005e460c65943678dda37aa05fc367017d17763258f4f0bba1784282802e8c97040c53346458f2a15a2320c00f1ddd18f6744813c8c5f1ebc001830b06520ad200dc2dd00360b82315c62b0c5e206a31cd03d0bb118de15188188c631b7c184877b249d006e3c9801b23fd06f66798389037914963388524837b182c6798ad9037a18c416f879323fe18d620c86aa8c6333cc0de860b15b2159c31a44ad854a18c467986010f7606f425682df0c6b1aac57285248c630a9422490db15b21d4403e8919135e1e5a313c6191cf23f5a1bdc5eb06f5144e30d85e90a26193a312c9df05e637f44b746218cde3952303d17d230210942b645fb824615f22fcc28f074a3b1c51e45f1825e0d722efc52d20c50ffe9ed89d080c7253403189b886db1bd458a421386ea196c0b88a2d147a24ac4968931196e219479588f70ffe1a1c8d181a31ac243441e9885710b2098442987e707fe0f641b682128b9736cc80c843d005d079e19681e68917110c24545c989be419a135c6c104d61aea2d4c3231e81164e1968f408b173f243da45899822395417f86750dbd160e38285be89430a6425045818f2228a4911457f9bba506a2bec57d02aa001a2bed3e702aa042201cc0391dc1157e26f84248aaf0dd47dd454f885a3f9a2a6c32b120d12f603184bc817f1a7405f436786520d9a09cc6730271151e19282a303b60c0455080b582b602d22a2cd7d277d150e2d390c08a7f03cc2a9453d9caa1752298ce231b164114292c66f277d13d62ea856c896f18646358fe8894f179c30e848782e2194436788d4885f068c2178f1c88df47fc16f445d8dd21f2c53a8d86889336940da8340885f)) (q (ReplayFast.packedGroup 6 0x49ec17091ff259a1aa412b841701b61d6a42ac66d0df6020c06286a70d4a06bc20c903d08150b1e2d082c690a70ca447e427183761bec1978207041609c427f900317f23762427c40920790ff6016802907f92106098838b05b5071e40d884f038d1d863c688e7169a1d8227ec979128e312c4d342b580a20ad20d9c1b30ba90ab6284917e816b0ab405a44958b3221ca248c41f0922125427e90811e7a459a2e7c5cf0ba920de8a487cf0fa2143a41ac04729ee5022253c4a722d920269e283c68e6b1bf440441b98dfa3b6439a8ad9037115762ae83408c7f18fc80c482f8a6e3b52415c5371955199e0108666904b06b49ad45a9854616a2410c32d24d115ee1db857b162520669df856a902b1eec9a88a44902301444e840a1814247d400b464d93b219344c048098f7606e2401c66b18424f4c5e447fd883240f20dfc1bf12b912c64b7939709611fde03d832d235e52b23edc67513591bae3ca86ea8f731e141a047b78bae31cc4ba85eb001e259a19ac95513a2277c19a89868f1f42b46218f7689b7107c27184db03e6399a3c2c1cf13651dfe0dd9039065e2afc2b2801a8eeb0654355476d80f204d23b5c15d1739025604a87e6895716942b843cf8cf61cba1c6ccab064237a2112c66f0ce201b20f7d1e921f5040e1558103005d033606683ce82bf14e457c822523ed033606685390f1e12cc33c8e91236208849b782571ee5040e1da8bbc81ef36143d840cd820603340f78b9e819b033481e853902be05749b380f71d21033629c903d005603340af810306c24a5c1c640f782060d6c79984ab172203dc01147699ede039c1c647678b8e170c70b85ed101d177629c85dc8ec354142bc475585ae0b4c105474b86e63b923a4c9650a5a259a3a0d4e713e91b7e69989bc89e313c44e646d783be4852367c9cd13b6283c4a8457f8afe2742306c1d912dd16be49c88eb16a252445a4894e8aff175c4aa4479a09613542f040b5860a02d4180433185e6274c4e841eba3fe1b7c04881eb03ca0b82043c6f70ce6021a17dc57d0b2107e68ff87950b4a01ec36740f386623b0c376866b05f613fc55f81f9037627ec15280d7261213848c780f30fbe200c3ad447381061f7a1c8c32707210c762cb8eca815f1bec7b383df065e06ec29880af261d06e60dc8e66842719c43378632826f0a646b440d98bce26da031c3bb06b208841ad80f50046344c07f867907aa0ccc0aa8d3f2502003c09b8a450e521d7c3eb84790c1a179467984db09be27d41b68d130f2e488c3cd8915111a148c1ad80eb00c626e45a189b680c70db4689879724461e6c4898b4d122a2af4291835b01d615442a9805700c63efc16d8473064216bc0dd81f30afe101c3b489a90426269a031c79b122a2af44898b4d148e246c476888d00c642ec06c86d713a103664bf89671392346472e828f01b21fb418e917080c71e6c48a8abd0aa622343a086d700c6259a3a0c965187a252a36bc6191e01183607a94ca88f31f5c502436d8dc21a9450943338452088407f80f50952008a0d8cd291dfa1caa079c6a907c62a4a041c6f50ce61dc43eb81d706da1b640e780f303821b5c216800f05e606c44ea89e30106262c2968479066630dc4b98529133a0d0464841b1801e06c44ef44bb872e4a020d8c2f30dea1dc4339836d0db2075c0e780f3001e12ec51081b10bd605c432888d715ae22342df84971a461ccc07c44bb85e61bd43b8867306da1b640eb81cf01e617ac19989d088f3186469b438f80423922079c6730ee21b5c00787d701223afc9118db31c7e4a040798a6b072e3d1c0a883c50b4226741f6927d0c1a14a40f08479051a08641b5896f04fa0e3c09a8f99048e22e425d852700c51cf66d99266891f0aac247473b874a207239ac597083e47a4656446f837a15bc210841910ea11ba390c5250add1c6e37e81bb05b21e4c5c291fe8e271494354470f801a008a383c65920151bae87381ad068111c629384708db710442b446d391be1b4c08387470d4a409420984d3261233cca3c46d38eda51a2367c4110ad90fb63cb922307da115428188d311651b264ef8d3b13a11ae6373879a89db13b432846b586c64ad2298c6fb0a61100e2598e9108051ace259903c8d63197446444f18cb2272a206c64115ae3b144ef43db87b616fc76084c31b9213c4206888f087d1a768d893671e663c5c54b4695882243042b646919af64efa2edce9107fa176a334c6a516521d6a0fec61f03f9192e32f829d853a207a121c56b0ada090c212463b8f260a3453640f7a05a04cc09780f709664d12319c06f0ad91786005867b08c510d681692f50bc253442ee41f18f8a07c43e3441d92aa261c5f689d083e307c421a44138cda237c3a390250d4a375420e8413005a3ffc23144338c1633cc1c282ab044235ec2198c2706be264c33d80450ad918be29d856b0ad201e45228f028c0f14dc2cc91f70b22057430345c980de15aa2c1c41901cd129e124872c890f055c003446d854a08241148a511221118e395872f0a0e12d2219d43d06b10f060648329046233fa1bcc02d00520ff4a3043778192486a187c47506da075412685ad0f26034460b424d9e1a0db40ea832917361e4c180824d1f9507e63358f2e81e71b5c229858f0faa056c51c408d917224ac75440858a6e166466d85c90ad9) (ReplayFast.packedGroup 6 0xc46505898b219e25620c8c4b30ce60eac7c88d9f07c60644017430f8546296a163c1c507420baa131c91f0ffe244c52383a302760f32112c22524f5060e18a828f122a218c161891f0ffe244c5238bd50622358440780331d6505ae3bc8db2814715bc02b80a2828b18f42b581450ad9046e01786490b1e45f478b856b0ada046c7a7414589be184c0938a68818b108420c841f0a6e003c062866d0f2e219c0c140f78452344c6ae85e081670dd4495886523460c6465b865912621ffc37286871e121cfc1fd81a503461f9c42b816b101502be01982ec811b06c439487090415016602c80b30d2602bc04680b300b20f7c4d8808d13ea0164777800f13be149c2fb89eb046e446c44e8659080e22e414688bb1256067c35a8fba81af127c0a240b38f5e02bc05980031a9d02ce2a580b30f5e016477782a50c82003c4ef85f7065e035c23882628167016477782a5001e277c29385f7058e02cc07b855300ae0cbc61542c780b23bbc1528641001e277c29385f70e06501c16380f70aa6015c7fd42c7866e149c2fb8363208e1ed425f892b124a24bc45c8b511112236c2a985510b7e17041018edb1cda0f6427442b38c9e080c2888c1b1d8103de32085f7157a235c131405992de0acc07b82c7061e0acc0578eef001e277c29385f70a960e447d4892b0df60a3c0468eef001e277c29388b910ca210c6fe90f70cc2067c02c89528723124c58e8c6c861f0acc07b808d015e260c1478f9b058e2542159c08d13ea3bbc00789df015e023407b857312de0acc32c830f06570a3c4c3430f9dde003c4ef85270bee240417942b38a4e17dc4f3898128aa4474186837d1f3624ac492893100ba21bc42188890ffe198c33287e90fda20b441f823b0b820acc09d83a324590ace04e912f006908ee416861b0c3e28c404e8f1081ef000c07b40fb8c9a272a07bc0af0c82152c3d787fa811b000c2a5808d0c8202bc777800f13be149c2fb87af0dea03dc33f866b08ea228425e8ba71286252c495892f051e22e45a888db0472210a07bceef01060234059c6410bee0cac07b408d9dde03ec04180b31b0a003c4ef87af0bee023207dc6f50b3a112c2c0858d0f9a21c2059c6f50cd602cc225858101f502ce777866b01061bd4001800f13be149c2fb854b0f5e005c05984ff175a488c11d8639012211441fa877d07ee480c2a88089117e20ec7aa423b815e0784777800f056502be77780af072211343e6823b0a96153437a830e889b3bbc057839104760c1a1c8c0af1dde0e446d88eef015e496c1c842238446114c91185890b290ef63b88a5b2502088c91143919dde003c4ef85f7077a3eec1b183910bf64fc21c8c5f71dde0ef400789df06520e421dec6410bee0caa1c8cfbb26b20d8c15583b7251e2c4a057c3911dde02bc00787af00b6003c35943919dde02bc320800f13be17dc7dd832b925e09f646d826284733b046e69130815f08e46288eef04720cac057800f13be149c2fb854b04fa25bc2408b1d0aad09f619487ad1dde003c4ef85270bee1acc7dd892b1172154c02b935b104a079455090b71caa45241de844d03d908e619580af1dde003c4ef85270bee1ebc2ce82390a960a8c155896f04fa22e424042399dde1ea4195859d002e1e944549223015e003c4ef85270bee152c3d78391076e0ef41df93f1242a24ac17f88b9247a12042a9896f00ae08e49a243918f523bbc2ce80af001e277c2fb87af06060c04058858503a200bc9098d85011b023411b432b9dde1684054832b0722488c12ec4f71c1d02be12e80af1ddd0976777854b0c4a0edc1558329189a02cc12e83030c4232fa312ceef001e17dc9ac892b048322e43124115848208ec05f4035806a045407841938326229a456c32f0e3522864a0896512ba2de44618fc0913f0c4c1cc8ad5140e149c4d88331030a27ac20386c70f41224e4a38949129e28cc2f3889c911f04a40bc414391862d4455e89391846154c200814290ff03fc1ad487b8ebe2da4029486ba09a300a434c81728ed1fae2d18c768eff12d439645cf946202245ec87ea83f7112c8fb925f0f9a07ea20bc3b70ead03ce29b8599001e1ccc97880f30eee1de40178db30b9e47dc81785ab220242143338d7d192245d2079d2f10e66003c20b80f30a6e166426f84d50b5615b43948d7d0cf24efa079c0f320ce0502353c6a7010a19e433d806e8d4f1a9c0a085cf062d1a9e00780f3205e008426a93a90e524f3c3bb8db3005e029c54b4637889e49e22a0c66f0a823242153c2a72129016633680590d4d17ee2fd86368d670d8c1b58637133a17ee1db8b130bf62b8223ac1bb08e9190632089df0c3227422eec2a5141a0b6c1ac8123008a0eec08444758dea2aec27f8b8f0efe121406b406580ba019452543078dea0ca48f581d508ea0f045e480170b4e034418787cf060d03f629c8601299603f479c86b30bb91016202880a90cf458c22b850b0e5121862268d048d1742f43ce40058f160a4c14a868b000a51ba10ec60919e618048e691c10439217e3c8821290b318246798601043e1782193c7910ad5079e1939459060901de00a832d00ee079a3adc81310b9105e8178cdb0baa05044918afa836740bc0d98cda8143090461a80a081e714dc2cc902f195a184a06bc6fb01660cbc0dd90a704e2005c06b80f321ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc5038043092a028406841138682169c2e440a1820a0282081c61d0a5a403c49e888b0b7e170446d86d10ca2193c0898dcf098220f2068c4950a9a3bbc50389df141200ec15583a70b32169c6dc810301a217943df8cf3044234f41af839701d64b9c49b893d111a236c2e083e98a5a080a068c03b1dde281c155854d092a0e9c2cc81031af61494205834101a2532c3e085d320ca15ba068c03b074e3bbc50384950a4a1e943d485a7002e010c54180d0820700ec155840b008619f408183e9070e3b7a1d3c4951dde281c01d82ab0a9a102c1a08047074e19f40819252874f00ec7778a070a9a125429282ab08160d045048d7b086615ac03783a6886718243dd906708650e9e01d82ab1af60ca43d686e1008e149420586570682010c2b585690ba64e94a658b37074e0d8c1cb834703824b9ca7489390ebe23ac35e896f139a37ec4a84525a3ea00ea24ac03b10a60aac01d854d06822bfc029840b0cd6195c50484951b72190c4938329150643a437d8939002e23ac90a81c113ea1494362454d839a00ec7778a07008e0ca400180b4891f19ec118448989aa3592242c537055635ec5b08e5487f3483449b43b5927224f4180cb5111b63f5c10142ff925624bc5a888db1fba080a15ac2ab14b50ace15985e70405090646c88d516a22adc69d87c5023310b443d40ab8cf21c74006835e807717441948a830c4a010c01d87d70c060ad43d280ab030a31347b3801701a2532c3e0801d0e1242ba068c385200642ba055c625091e17443eb8603056a1e9415580d105fe02ac57f89ef023219b4686804e81571894068940705fe3fbc044803b0ba21f5c30182b50f4a010c541832913be0aac180839721aa34f41ad828b215e47345298485091209043fa802f095202aa180c54d14110bfe31280d1280e00ec24787d70ba236e430182b50f4a277c4e085271412010c541832905560c0c1cb83b525ce4afc0bb8939126e22e444682ff0482291452983010aa6170402b80eb02690c062f389de84831f041c291cd200642bc28d84a5090a1fd2068c625091e1f5c2e88603056a1e944e08a0900862a0c19482ab0b5a034412042ff823219b495d86a481a30aac0689215039a0bfc69e828b215e04643e942b58c4a123c3eb89c10ba2180c504804306520aac46087ad18a21b841fc82410112277c2a68397060207043a082b513a1153640e89d084830ca4181839704824b9a1fcc0430a3e32fc5b086791caa4fac1fc448f865217444ef82ab091e04540ea8d6316e243ac1cb8089141220742a689b68c4b281c02c89c08c4309044e04603938228244ef861d00a6010c3e28241848224e22a6c059140e014c155804313be149c2a586030a9a04546dc832916e2022436888c712ca036488942b38bce403c49c893d11722d4446d8c2307ee0aca301c603022a014c4ef89d1201e184649c88b9046d180e155866b0dda52321f4c00b0a76102c1f485fb8ad2150c2b7410380961f5c6dc8a09124e24dc44686430c220aac2f287bf0c120874205867d07de0fcc2fd8f4f0206143c8fa85208bf7277c07585c10a5a2742292c42d255647dc4e844998a4a11ba0e4c65b123a236c48a88f511f6203c289873709321dbc3854025852e2454489891f1c1a232452387ff0a5a14d41758bfd0fd220b442681c9004a34c4776809c897b33cc23844a3897a128a2fbc31b1ef504767478651101604741b982c288df15bc23784210d4651e2057c67b21ad00de01b80ae8bc705c461786550c2e24222c4c791037a108439045418a824f9a2c2c1bb1f7d16063c4868516d90d0e1528323076e0d0c589857d060515e60448bfc8aaf1f041b18ac48a2319ac20c8c8285e319bc31a42998f760a6214dc7c105332d041108cf2838b0a543f640d581aa53b2072cb4d148e298c178878b0f1a0a6414d8761038a039479d44ffa44608a44c9421d8c1608720b2c50d278a1922060c1cf1ff9023e0b2808f018113ee0918fbe89ef52ec5b6447186821b6c23844e986821b6c22644cd86462ba49918fbe897b18bc03744938682007c210856f21823a2410c835a8667089c1108333005e1294719870e888b0d0456d844c80ef169403b87f6844b1bf40dd82251c461332214c08f102d108e1d18a308623432414c82ea859704dc40f4231856252d2090c6ef0cd62c8420f8733171e47a421491670b46169455f8475088a1d1c7a182310846174c0f78121072e0c443b886390f32228a090c6ef0cd62c84222874723d2459c2d187d90dde19ac590844523d2459c2d1812108ea296c3b888910596474427487691b3908c68f4866b04621e5a222d1e9092618e4211c6ef083e2e3c222842303c61b52249c41f157e11d4377866b164221f47e281ef097a124a274c6ef083e2e3c222842303c61b7225ec2311dc50c462f286031b72225c18887b1093f24ac492886f156e1f2494a4423a3d2107c377866b1642108c4d684fb2659124e8f4879683d314e429191c30f3e244c5a685750af2024c0f444818e5e1cac9e28507212111d633888ee88e30d042b4856b0836178a226c341103110d606688bd207a4bd41b08f4927fd03f630080fd207a10d21ecc7fd0c750f2632c8b1904d6071a1d5c5e50bd6277c29c85450ad50e4656885370b3216ac2b682d50e2506461e4819081fb180407e87bd1179) (q (ReplayFast.packedGroup 6 0x1bc3ab80cd044e08841a0803b01ce1f5c14c8747148a1d341458643036201e407e84090a1e104429040fd88820f8c22780170ad2535c3d540e780e21ccc04f903d054a1e4c0378757019a0d0401d8987140e248c6cd87d5141236ec30640b98ad2359427184d50e51027e037875700e208841a08d7b08162bfc073835b013e02e4226856908e2419c6ae806f0eae102c339803b013e35ec0898071044202e423881b308b20d042b593a50ba62bfc2b4906709b2039c39380cd044e1f5c32181790a1e058401740b980de1d5c6bd809f0226039c1ad80710076102c33994d706822bfc11385a3002e02e402190031a521eaa05cc06f0eae35ec07383410172040c9a240b98b32281c320806f0eae01c406689df007635ec04f81130442022405c815d0faa282401d89870e7618541da8b58813f01bc073835b06c61d5c1a08d7b00e203344ef8227044217940998cf30046281c07e802f02224d141738089013e10e432087d514120bfc3da411180e201bc3ab822119e6039c1a08d7b020503f6037875700e2088467980e706b604cc01183411af600ec01580fd0207151409e40fd86820c049a240e780e200ec0378757081619cca6b834115fe35ec1138221001a01141a780231ff634a407e84df0ada168c2d380e681fb01bc3ab840b0ce600ec1a08d7b008a01c41108aff069e3fec694822729ae044c19385a301cf005c3d4941c819b089c11080cd047a46c401785051e924bec1ab909680e301bc3ab807101161e4c9f7903c811735ec97a836080e301bc3ab8071011603466bd804506c1022e045807100de1d5c1a08793054a40f439883e50ad2169c8608e890be1022e038806f202603440458a450c25022e3ab8b410e56411c8e687930cf2011409e4071811601c4068c4e309aa1cb2038c06f0116404c038408b80de1d5c1a0856b0ade168c2c194e880e301bc3ab834100e24da48c689230c2615ba038c06f00461d5c1a087930cda34f430980e680df00ec037835306aa055c6bd808b06824bd4022840b001a2bfc0b980e701a21f5c522860900e21dfa068c06f06aa022c1a083531af601142058aff0076055c0b980e7001a4bd40688613094a466439640e7864e15bc2d194e881a300ec037835506a635ec045834125ea0114006815702e6281c2058349130e4ba450480d10e5a1ccc8cc802304aa0b7c4b7886d03b1034625a8dd509aa15ba045c06f06aa2d8429c83531af619ec243801f08c6055c01d8173114e01c43eb80e680df03440378b610cf608a404585e1209602bc97289930042134c26892e91f961e1c5b0853700162a240e786f508aa509424785a303e5022e037891114a61ccc1b18b610a6e03f41cb91510116039e42a90368117281c3208d1d141102161148cc308f101be068803b00de35ec33c8351010a0f140b9873107d612bc8fb92e90c9102160378d7b06a20d141468679068203f406889df072e00ec4c380850fae36e450480710f9224dc44680e7011617943dd92e50e561cbc3c3849707d616fc3a4830d0f1e0704543408b8fae282401d87c9127a236c49b888d127221bc4328d7b051a19e41ea8987066e532c74081350eda015c0f0808b037e0b0c162823f02221cc43af81030405044624b83e90b7d039e0a88f8d0b4e05da045c111026a1db402b81e126820bb40df85e905863fcc162823f101e1fb404b808b129502160378d7b06a219e406889df0076281c04287310e5e1d7c0b98733077628241fc81f0810b281c0378d7b06a219e41a080fd01a2277c1cb803b130e0f9425792e914120214322856d0bca015c24b89df06fa25943a4862d13fe3f62042c03b1412281c19b85a70c821f2424f893d1a46236c399872b0bd606fc3af820306f6040a037c34101fa03444ef8397007640f40739369010a1c9c1af815b04f2281c08d8d5d096a1414037427986c60d0401d89870fae47343df8a0909a6044c973856f03c224e402b81bf10ca42820add03d06824da4042872706be056c8e687bf09a640ba0adc599207a0d049b480850e4e0d7c07e80d1023635741dc8db322c61632042c34126d2039c07e80d113be00ec0ad83bb077200bc3eb8a070fa201be2f58a07130e021402b93a500de0df454b89650c461d243db8940810b016c31f808482b70e041a09369207a00ec038811b25fa33cc13c802f02b645e42e98a4529960d1c396427984f23d3c529872c823700ec0388341207a03f40688397140e0e541d38599078a046a1d3c9df1412190424f85eb174e06fa1cad03d068200ec0378113268a199c0ad83950bfd0e061a093690ce600ec0b983bb27890c061a082e70172169c402811285cf166436140fd81a2277c0218a07072e00ec07e87910a460d0429b891106c60e04236875f02e60eec50487c7126e2b5c44682e72096125c32085eb0b7d0b9e5918a0681fb0a946bd803b16c232442a2934502b603f40b982e7068e3fea173c9990e5a46648234173862e3e9a07ec7271332411c26a84d30add0346007853916c203f43ef403b80760344007817326860b9a0b9c07f01a30aac06883b706522a0c5d1830306022ef42be801d024a05ca180c9df074e281c06883b705560ca4181808900762e8c6bd848527ce51643208b1306c617ac3da892b060224ba1d3c7d701a10e56099839481ef454407b40d18076) (ReplayFast.packedGroup 6 0x80c5a8808a8157016c37a81210f0a1ee4053c66b011a1bd402d8105000e1f7c31c8f0f01760d9c33492e909c64624249408d80b6041401d81e10dea001c4c3804b008e014c3eb8a0903e224e443781bf051e3ddc0e0808d0cd604848e486d526d6005c3dc930512061ea45af408d8076261c3eb8a09000e014c02581f1127206fc1478b5113be03ec4e8808b8a5a06a4421865b12a5016e4e0805900b6281a042c963061a038c3a580371ac201a48b7809c80df04ec1d1858a800f01bc5038059000e2702041c269042901c63c980aa80df001c02dc7d70086174401d89df14121874310927280430a3c4b74007807601bc038875f0042016c291853913be0d046898b91024a03ac00387d7148a2824599904b03e2125c74a8936800f01bc02d83410a72020c037805b0682344c0108a070c8214e44ef8b9101d60d8c29d8523000e1ccc04287b3124a22241d585c0810b02141a0400780b60d045038007010b1564129400780de016c1a08b9101d614e44ef85230042190482584970b8e233c5a88d13024a001c0158dd50f220214038803b0ae20b4c03d82d70f5a08c43668af507fd020e5c88d13024a03da02dc02100e21d7c0378b6100b6020c81e9369001a4bd407f8723062e0d6404585e506c628246dc808d0c1231a4503408da39a184a045c07116c2016c04180ff062e2824010803b130e044c2bf408380b601bc6bd867906ae020c39783e50116404c743408b80b635ec1ab867901061cbc1f284a9092e2d8405382a501d617ec4ef802100e21d7c2f286130fae28246dc85c3206a1f12041c06f00b635ec1ab8083202629142718733004201c43af8a070bca19043098c670785020e6bd82a500b6020c2b785690246150a041c7331af60a945b084150822106477e8083148a008c128808b0ad6015c152805b01d6008401d8987140e19043ef800f13be348c49288890bd617041be87488117169c00b8bfa810701c438b805b054a008401d89871e7203d418b8a09074a12da02dc07100de03f46bd82a500b61c641ae82571986294c041841508321d72041c56f0ad204bc2a1405b80de01c407e8d7b16c2016c066808b0ada15bc04185a70119022e20a808b004502362d180a7140e0084320803b0cf206246bd80710ebe01bc2f285610c26295c25493cf109e142c22d8771141202340b18b0a819b01bc03880fd00b635ec15280032181029e0668a4c81071efc679822106b9016e037807101fa19e45b080210076016c097813100f204a41ae84350f82062411387250106104420c818f011b281c320875f130e28243218161005e1dcc3e286cf13a216bc4d8408380de01c407e8d7b0042213c656850b0b46116c01787710221016e037807101fa016c1f28725202615ba02dc01d00de01c407e8d7b054a19e4010872f279e016c2d185a7002e020c07c877708b637b4694808c8107008401d806f00e203f433c805b0b4e06245b0872f019a277c6bd834b279e1d7c50486431b72020c3e08135140e058c3e281031279020e2b0812d109e0584546405b96c201bc03880fd0cf21cbc066801d0ad633cc6bd82a500b60086038806f007614dc5b080830042029c00680fc814f14dc2cc8cad003e19e4208841907ca0f8c30393cf0b22163413f81ed014e14343244021810614dc5b0807100de008401182e701a2039c07ed03d18aa4da2073c53716c2020c010802305ce03440388d7b0cf2105425482a5109e21849e78ed12182114401780a7152e05ac0b240d1808a35ec33c84a919810086041853716c216640378221004215a466d80d101171e4c81e83e526dd008603785370b32020c04f8385044200840458f33207a2934309408b80de14dc2cc8083013e0e14110802116c20d340458612813f08841ac835d0f2640f49b78a4d07d60bea041c5370b3201c4037803b130e1c5407e8719109632449b4835d0106008c5228a07013e1794073856d00ae1ada073c5990a6e0f8c2c685cd0ccd027e2cc85370ad20f8c2c6816b0fbd020e00e90130f4d01c6037803b0eae0d040388221013e1e4c81e80830b32039c07e8023195a104420c83e30c0e01e44178cf3028103f6271823281cf1ca451584a9195a008a041c071013e40f4152879300de1d5c11382210682020c3948a2b14ae12a40d88023195a168c2d38017011b1ea43d2828b0415020e038809f06ae0d2c81e879300de1d5c0668227068200ec073802f011a0f8c04187d705322914321856f01fa04a40c481608107027c81e808d07c601c411380e7005e0d5c3c9806f0eae03341a0803b023615bc2b485a30b4e116c0c4888f0105046e04f903d011a0f8c038822701ce00bc1ab879300de1d5c0668221068200ec27180b90046168c2d3812d08b60624041c1610106190a046c0710e3e027c81e87931bda1024208808d0281044632181608207236c581408d813e40f4038871f1bda088420484150046104411380e7005e0d5c1a582a50f2601bc3ab80cd068200ec3eb82990c8603f40c4801702c204a42b587a90f4a023207ec5a70c5d039e0738733013e40f4038822100de1d5c1a0803b130e03f41f185090ade1f542f28cf31412281c320880081fb01c438f809f207a1e4c0378757019a37b42048411082a03f43d7814081fb281c3eb86432631039e038871f013e0d2c81e82a50f26))) (q (ReplayFast.packedGroup 6 0x14400d801101c6000c068808d01b6261c4ef8007133a0c2c4c785e70a4e31343eb8a091b720eb434f84f1028619649ee40e381c6000c00b805101a21d12071c0510006006c0088007133a277c0688987052e03d407380e281eb277c449895081cf261c003889f1339038e00d89c0811b281c0468059131d034606880510036038c02280d881c70a8c46240d98022277c504861d000e270430882f681a30a8c192800700a2006c00889df0006033406882e90fae28246dc82f7127222e406c808915822b840e892dd10120f1c0ab80e30f2e45e402b874313be179c4e040e38f2222dc0db8e4909021d34876873081b324e45a88fdd01b20ed206dc0070df2104a068c325189903365038529189a02fe02c8007133a2b7c49788db129205c43208650803753dc00d4091a3fe342c221876b1545006e00d804700a2006c00187d700b6001c504832f0a620a8c6bd809105ee24e45a8832f0a621f5c504883502721b22048c6171b762ccc9bf85451f25016e003899d1412161c06692e680371f7c1978051003602442cc805a8123001c3d68091036e06b41a080b90ada15ac77584df27524c9205cc2d10d210246007800701b619b40da86a1204a0d04244856880b7003c4ef8a070c8217ac003899d06d6318c0b882f28037281c00789df0bd6001c00180510036166432093f1125624bc5a888db040627d464a89b08037003c0018051000e006c447807d01222fe416c805b0f261e548ff81890012063c49180b8812301f4007800715720b3c1c98d7b208209242f093be8037006c16e82e10f2a2ae4121405180a202fc37a875f00a619cc75f800710f6024436c845323fe341c0c983ec818b1d9c2f485c2817f01440628047018a000c0288693002e0bcc003899d13820cbc37a848d017e1f5c4c3858714120a5c189889f1aa6277c0e0804b03ae4852028c05113a1031602889d10dea281c02c8007133a43c408a832f15a21f7c4a49391131e003c154408d940e0164003899d2722091a039c00f0592277a028c08d0c4a15cc046800300a21bb43358107157616b4207838b115901462b9808d000601cc1748051000e267406280d1129230dc4c383250fae0a02068c08d018a1bcc55d845f0ae6001c4ce807313be0ba402886af0bce038c068832f08f621ec3eb8a090502050c7ee87c5130e025c49b83ad0d8e22341ed40e380e6277c2f3800300a2253c62482410f41034603989df0ae6023400182e90f42179c37980510ae6050c12082b3023215d2062c573011a000c2d6903880e7003c3ef8051001e2824003899d1b2a24e45a888b9011a03140398523205a15d42168a8880e7012c33985730f2e47fc06881d700e6179452a87bf1382528c41040d1809612cc3399405120a0cfc36585db11a62952062c08d001e0cbc50480510ae6001c4ce87df018a365449c8b51190d031617c830f00950236046800f0a72001c082807f0ce618143cb91ff268612cc29c8e91032102360628987000e04142b9899d011a1f5c5048b6f019b24e4437841c811b11cc04640c5811a19cc08285730546151c104408d820a02340448b0d13be14b42b98007133a0cc44c3408d800e277c2b98fd716a224e4029900f14123b3437a83c1002e0c1c3e6824c80e7001c201404385c6010c4e8805b801e001c29b8599008e016c0d9866700e602ac9d481310ace184c2d584d51afa151433c917480e7166437d80c50721016e02390e90d4d010e4e887d7001e277c50385eb140e010c003899d0732281c2cc82e325e20f7c87485ab12de3eac2ea4043800e26740a689310ffe447c179403b831a09ea003c00700fe010c01d898713a20bcc00183350bae1e8450340459382016499b40218042261a021c0030086011c5038045000e01fc4ef80731b0a348c4b789310ffe24b447b80450086011c02d800700fe277c503808d00a636142cc8c330076261c1528af5291202ac4fe870d12aa08341898171019a0d8c1e6839706c2038481140cd865e001c82785dc811b001c0298a071b0a0232039c045000e01fc4ef8043008e281c01d8987051e0adc6c285990a6e0c341ba80731242015c2b680cd000602aa066c043008e166429b863f280e1044974903d0289010e4e08059140e01143eb803b130e01645038007008617444ef852700b6282461983a512de372ca224045808a02ee0c28624808b43a42cc80450a6e10642b68cad0cde324486040458a6e3dbc022407380b600ec50485990a6e001c4c385f9225a09b2022c045207a166429b800700e64e942b580bb003a04cc11640bb80e64e9405d8599008e1a3205dc07329da14dc9d2831d002e16642b5856d008a40f402d80070076511c34e815f08164f64139869b040901ce022903d0b3214dc02d8a970b224d1428485d308ae23f437c804700e6399426d8612808b166429b805b017601149f3831d09e902ee29b8f6e814f40f4879408d84da2822045c28f1bcd016e02d80070076041404580432072281c2cc807f0669022e04687df00b6022c29b808d140e041401d81e1000e261c00789df03f64bcc0538d851a4624ac432896f0156015c85140ab8b3214dc173856d084a0f8c303408b800e01fc055805b020a0234003803b130e281c4ef8d851a4624bc46d892b0c82022c4ef874912ca093c4a0408b851e2d444ef85eb01f6) (q (ReplayFast.packedGroup 6 0x3bcc232806a832302d402783048273486c4b740cf9b623c643ea9157019e00ba025c96f0e661dc433980d3076e012c574804681a719cc3b8872b01f20a8c0fb80470f2e04e41f881912292034c0a8838f203d064633987710e5603e4151850524261294949916b28f2082400e860e812b14b44228847102e18ac2bb83d70129026e275852d087e226c418809b1cc617020c6c8f5111a1e343c58711067217120c4d1c30c7e04142cb8b6125d2473425e874f053502b617581c317ae02b20c2c66104d24a220b9c6610ec62aaa0b5d22309fe4ba4689407f8f1201fa0a2c6190289059e29b82fc80030a4c000407380e6540a048c5970121012e057804a8277112409d41658ef618da0b0c01d197100262da8008821316d4084410f8b6a043a0afc5b50a91056e2da84b882a316d425a410b8b6a042a0a6c60113bd01fe3c5807e828b179c11c41438f2607aa048c1f90121026604c8ee882830aac2bd413d8a761a5209dc1bd08dd003e0078342811f0c4c04741399b620ef2099c6e3299d04c672181e6825b0d043194129865a27ea092c67910c1048e37b8376823f19b4369411b8cea48aa08cc5370b9504562cb848a82270c841bf41118ce62392064c6f70191041e196822481d303a407941058c123c1a081c2b104390156335805481fb1e4c33b81dd0cea03f207fc66f0ce2395207ece55061102ce03e80b28007000c44240fb80060db207bc00302cd03d6001937881e7000c50240f1800616c2077c0030b65039e001897081c7000c4ab40db80061c0206cc003142503463399084819b0d049df844d0abe15b2062c5350a4e0a3c67a81a31c2e216c868816f02e2379a05fcdb324463f343ea40bba3fe43ca059c56b0ade165c80840ad9192242c29a87f081570c54371879d122a23848d986590d12247c3ff8913148e223414781a3034a232448582c70a6a385c3f4883f10b6203c14385e90992130c5e5823b01e2170a050cdb30fa234ba046c6e9080e323a042c28f201501fe32e865f057d01ce00191f3023e2622037c66f07ce1aaa02dcb1326460a9a02cc00f1fae277a029c1e503ea43aa028d03d10fd012e39583330e51011e00187e280871694248401b870612b2008c05700f22b643e0856704260bd435240078fc2000e0018007133a006c00880431412003c25840438022274402d8007133a0d9402882f28023004402180ba8023012c3eb8007133a010c02386af0022000c4c385730036281c294805927ea0ebc9c88963125624c4186837d10de1ffc31480848097010c02386af00960362023c9f5000e006c0218047136a549a023c0430006003c3eb89b50119010e02585730006261c02386af008602b2023c05b008e01bc4ef8053000e26740018987061a0b24179406f801e06143ef405b803625ba023c003130e006c003899d00b625ac02389b5140e02b40f080731281016e0018987061a001c4ce8365073214dc2cc854b0096006c89a8047140e10344418acb1cf61d2c504800f13be17ac556837d1256249402b886510ee0b9c2b680ab2582109408280ef07aa379c4f3404b800e2674025800f13be1f0c2b9801b000644d44c387a1140e01649fa85eb155a24ac498886510de1ffc02d939112c60c34161806f0109016e003804b0f861e8400d8a0727ea003c4ef8aad12621ffc495886f10ca1bfc2ce8003226a261c4ce85370fd6437c1859121153a0b0c0cf8399203a44bc6d6805703820224142856d172a2a8a025c0ad08d6001c00d95268007000c629804b00b2281c001818500fe1f5c02d407f822a000a029c047140d012e02989f500962702029c0030036001c4ce86af00a6117c28f807f001e277c05082f312de55144e08599008e21cc50380f313d602cc55640a1865202a42d0825c80ff000c05689c080a7014c8fa89b080a7000c62989a48007006c4b7801b000e267400182f32a8a27440288a09001e1f5c4404051873e37ea025d1f5020a005c194801b0dea200c05040459bca031200dc00300360144003899d019a0cbc0258053017e30cc03f89df00b601140238ad1140e03cc37085eb06d60534495892d125e24c447588f711b61ffc4aa89fd0e161c3488f849b0422083c4d881710bd632944fa89eb0ca20f7430f8461038e1afa022c051019a012c05f804500b702b406c404b8036014402d80071412012c96f893916a2033403f89df1362274484f89f4817f0cbc06680170df64114138404b8c8236ec0258a0680b7016c197801b001e277c3eb8a070c8217ac05f853125e2483446b84f280b7034450387d700b5034602880cd002e1d144c3801b000e267402c86411b0a03444db804322722822068c007133a01444c380d10036033400b87451b0a13f43208c33086e1ebc14b839906d6312c66688d10a5a07da068c95118962732066c0d10df2014419794f70e3606ec0088d450199034606d80d101c60c9402c8a0713be179c0038c4d0fae36e450482f704fa24f2071c01b01b6277c0688059140e014c29380511866001c4ce8987052e210c49c832f189a1f5c9f18a0881b70144a7b801081a353dc4e0401b80a2001c4ce8003003600444ef80d1130e0a5c04680e301b6039c07a894927221b7c2ef8693136d03d6028801b0022277c071800301a2023406d8527000e26744c387d7141218743a083ac81cf) (ReplayFast.packedGroup 6 0x7dc01680291e9e0524084867c832f1c24102819703bd00f615280070f82006c079806d0b2603dc3d1891d1072245447082a50e6607dc0a7805700e600f47dc90c301e900f607b87a3122a238448f87ff12262d3419b82b70a460d048e1817b1fae18644fe865b1b0e304c80583d7007a1f9c150884505ca2f5c46641d7883a26720a7c0f1029d074612f8913148e245447081c91c2e0c4439b875b050d070e6bd81c30a8a15ba0e3c07b038d01566388054839b1f04a65901100fa000a0e5c875070611243a884210b121dd42b7414182823c941db8d2704ee3172065c2a3020a18fc87985970eb2452419384e90496094406581970f9a0a0c6d941c38642434a0a7c0030ad60f9c80840b38a6e02cc0488d7a80e33c5c0a78b9c801b0e0c15290db00c6532c3a7874d02ee01f409a8919035a0d04038800d0f4e15bc879841101e1057603d814a827718fc40392e91b66497ca8f4131854a24a47df40238ade037c270901107c6008c844918e81bf419429e856e803706f4224813b0932006c03e8ad928f21f04210877480db03cc06f806c82570c0c8ac953b02ba1f5205ac60901e202d422240df8386182407482a30616029403d85a921a606b42b7841528b24d1409580df03c604c20e3c41b095506fe00b80db037e081c0e89002838703a4151830b10ea0b6c16c807d298106fe00b80db041506e615190d30f2d02d60e680b482970e2441041478296051a0dbc6a50d561b840cf868a8357187c51841838742108a09ec31b123e1ffc3a58182803330cc06c81f70f46245448d8913123e2af44768b4d0ffe26c411b89fd13d627d44aa89c108ba4a6c39b81731fd2470c39c89d1027a0dbc00c880b1026205c42e8287179500663d1891b11da0dbc0b9891d11b620e448989150bda05b42f1861f0d82006440d81c30e0a385c1f082ca827b07dc3d18913169a3fa44e889fd13d61ce40b8891b11da05cc39b891f0ffe247446d8839130e01140d1813d0bda05b42f1861f079104f640788131c2e217440f82b921a104be4f580d918661e8c48a8399123e1ffc4898a47052e41f41378bc5015a27d200ec1b7003a457400b8167025e421422b90f300160b346ec412f80560ab208cc5370b2e0414048811510ea06dc16f8015802a032a08ac759025d005631f81050a3a04142cb8015037221d40db8091022a110c6bb81ff05b1032e00e81050c7e14742cb853718fe163c2c68443274a00540d5807710ea475c8bf953b0905005600e8537027a06e42c78eff274a005408c80cb0356072c1448200827b110c09e80151aed06e63e68db30a6e0a2443881bf042e06e20dfc5371b661f443e6941910e206e610c8c02825f008c679856b025e1f020dac0f70f3906ce20887da824347fc8f293be81cf19ac64140e3844e1de4395404381e6010c023873503de039c20f86fd0d52067c50d805723d225bc3cf891510c6338416240438dfa107c0738a1b19ba06cc02186fd083e039c50d80e281cf011c39a91e90366010c24c812119ba038e073831901c50486023873508ea07bc33785d315b21f041b186fd083e1ab40cf91e90932015c0798c0712dd010e37e8121002a010a0d9c1b9008d06c614e928281ab002c33a845124460fd2061ce431caa030c6d985948153167c05480d5055e00fc23f41af959e4fa470840cf8326033a0b4c67119bd056629b8e06821b006c1c182db05b24c8c08641578a6e011c65f85d904ca06e49ba850b210904e61a081af0ab503569118e0f0b1e10f406a410d93323d3c01d40ef87062ba4991937c8193056408540bf8cee4da2058c16f02d22032030c323054624544898abd169a30542bb805701124d3c182804b83c6037a022c96f01e6018402580d9054607dc4fe89d1102227d44f5852d0e6e1ce45fb806b122a246c4898323111a23b45a68fe71fae10ec0448305060607041db92d7133a1c14325804480d7255440880f3063e30143fc8913123a179c5a6883911b601aa030c96f18e2012c4b780471b661ccc15181f700aa02fc3c184e70a16140428380c900c243cc64580b119e651e427284150aca209433e40b18e660e240584061938203cc06c879b122a247448f8abd11b61ffc077845f13d609bc03684cf13fa255439b85e70caa39fc0308ef281df08dc4e040c98f9e043205fc0f31b6607dc3ea9149017e02a470882af1382037448a8abd046d02fe6d987d522921ccc02a82a3064202c443a87bf0716400c06490f32032036c00b8755242a044c00180bf07c619f2064cdb30faa452415180c9293a2092064cdb324461e5c33e83ef07e607b4287851b01dd02c619082a30f82475c16d8841035a06dc9118cf310d501b618f895480ab36cc15181f700aa14dc6bd8e9f0a8a39549a2838d0b2a055c8a483b70f9e140c085801d10a101561518055062e1f3c0588321060501566d982a30faa09948a480550f22264c91187291ffe087c252802326ba51e202ac7d5229209941518e9f0f2e19e472a85950b1e111c28180ef094e214403688208097012c399896f03ee04e41db80f3032627f44e88811133a01544f587390e6e06c406489b08363196c29687cb0dd22454489900b111a2d34325829f1d2e3b745d08044832745243bd8db1044501ae4fe89d113d620444aa852d1fce1ce439b817102da1fcc3298cf11052)))) (q (q (ReplayFast.packedGroup 6 0x2ef200dc2ab1d1200b41d98f4f01fa42141c38eff0b290036370816880133bac833872e800701b4079800310ea0e2c30481cb001201ec0e38ff5000e03dc3d1891511c2003415180a50646067c00d8089003a470c4e58cab0ade195c687401d81ee1e8c4898b4d00b1006e1818305077e05d4025400d800603cc43a86090396002400383831fea27444ce81f70a5a071c07b86eb00f615bc4c38415052e47fc7dc900a8013000c43a860903960e0c079806d00120a8c00381f7003614dc082800d019e00641fb856f032a0b4c0df401b8006002415188750c12006c20d81c304de01b4079800310ea18240e5800703ee002400d80230f46007448e8397123e1ffc46d8913169a117c15184bf06c60f4c01491c30f2e0c8409190d5025619f2014c2610a5a051c30c8cf110d2194a011c12301b10076079800306c63dc200dc003001221d419080b4802f145430d8652801b14dc151838b07063a7c6bd85450f2e395401593448013000c1c1836301e64b0c7b84003800600a40068cf32a8e002200ac95510221fe2004c015001a1eec3058179037a1824679814d000603cc03680170fba11dc3c991ff0122002400380b7031e1ca41f58bb901b2052200bc015001a1eec42c8cf3000603cc9df8679000e005c00d809121e5006e06f8040802f0a9403183170a5d003600a94cb00fa005c0038015299601f43e087331d02000c079806d001a00f4059856f130e0fdc20891ff05be296c0cf80d900361e8c4a789cb04ea279c489809301c9006e558868e802b000c03b8015002e0054003801b000603cc036803d003a33cc304802308ee47fc208806b0fb60364048814880d701c40fb401d807a1f0400e856e807b1e5423e8340803b106c208801d0eb10056003801b000600f46799547002a001c01e855d0c12015c00d81f70006117c079806d056e01045238987012a30cc06c87a3123a20e403980b900d6075c67982350bca01f42a58103277e0a940fb87a3122a238452388f3056e304c3438075072e0eec1888109034e0d7c424820d112a3c8c388407595e203ac03a409583ee14f43028797277e0a9403881b2807b001c00d80030f8200f40658118807b001c3e0801b007a1f040a0809505460c8499f812103721d641d883ef0256137441b4095854614f465583410016076c0c882d5033a092c11783fd23d501c60ad85050a0e54ca01ec007000603cc00d898703ee117c036854b00e21bdc01e879523fe06cc41984d702b501c602b8041148e1ccc61980d90f46245448e891f10721ffc0398c1303ae07dc02b8c3301b21ccc4708b4d01721a1c52388f3056e01c41cb92e90622139c5eb81a71092225479189d10e221c2c133809480e323cc3998057056e4144578820d049603ac50884bf01721c4403a85b9094201c205cc953022e273a03ac889168a2742038c5ed244209bc5e7403d8a7a1bdc3cb8341007a073c6a5404192263d9201ec1e9130d00a60fc8592803b47fc23b401785464df2001c00319e60574003801d000633cc3a78859037a005c15180551af603c40664017808201b400180f3037a001c07b87a30c1605e400b801d19e61d3c42c855d029a008c23b879323fe0024038803d01b601d401481df176a0914395818f0112261c4898a4717fa267203ac793173a0c5c91e821b231900f68ff8771007901c607880b70ada063c5154041800606f40038017003a33cc3a788590aba158c9df86791956010487980b902ce0b3422880db1bb100ae064810b0b2a00ac068403d88a2050a00ec00319e6057400181bd000e03dc2ae80f3056e007401e82a3008a3ee416f819f182627aa01ec01d0006001c0de8cf3029a1794079806d004611dc8ff83d5032e00f44c380f7003226c44aa87a3123a236c41c8913148e1fe40b88ca50c3e186c233899d272e27d45ff80c7006e28d201ec609029a00f4228856102cd00760018cf32a8e01c400185631bea06f43048cf3029a01d406d801c80eb14f401e80ba80e3000c0038cf32a8e0106079806d000606f407b87a31226291c00b81d7037a15743058cf3029a0a94081880700ea4efc09880db03be0814122899920a20eec084403d81aa056c01585051195008e30487dd19e5000e01194cb1d021f0403e8007007a07340a780030cf220aa01ecff5035a008c74087c10e6603dc079806d000e3fd43d1891511c2244c5a681f707ee00f402091b313e901064d589cb1fd2279a01ece810f8240441f18eeb15da0102001c1f7299601f43e08e81039a00340a780030cf20f8c8798071240600a40bb810f0269008e079801b0f8203dc3998023054616a401e85371f7227ac609819f23ad00f600d8017007a0d0407a80db022503d61a0800b0546076c1908190807b0a8c3cb906501e9008e00387c1003603dc0a981f701e601b401e814b1fea14dc3d18913148e07641fb9011133a0f8c0b389870aca04bc01187cd0af216520ecc7331fea07dc15b8003130e076407b8c3313d61e8c48f87ff122624546098a4713ea02b64ce9397052e02b20ecc53703ee18149df80d509ae056c7108f18829700f43e0801b01e601b40cb807b029606b637580f4829713840a58758832f03dc0a4c7a31226037e52381d6807b001c00d81530f820a9401e8ff50a6e43cc00b80df20ca036c0018149032e0b540d686d68293) (q (ReplayFast.packedGroup 6 0x1c06c879d122a0004005865913e90006000899c801725bc1b2829103ee152c43188c90bee2eec16185350a66068c70b87ef1052004c005885b06ca247c3ff90d0802705bc01c400b81b21e72002c9eb000e00140018cdd0016004c29b801a80271e7c4898b4d03ee27447f3842d03aa3ff2005c0050006000400395210016148c52d8013009a07dc299852d0a6a33744b7854b13a2006455481b4801700140018001000e54843398cdd12de152c005853721e6004c018804d155203dc3ce8915226a1ac400c400b800600040038cdd12de1abc00581f68027296c339877103ee066486e918d0e62007c281815080171e7c48f87ff12262d345238811133a27444c38dbd06ca302c3258ce5012e020a002c6af00063374000800712de07dc2a5800b0a6e006c89a8005132e09d44f4898106ca1e7c00e89150f1221e40098024803b0d943cf891512262474131813d10c621e42508e0d148e236c28982c3110e00cc1d4400592de07dc2a580048037033c6d881931c861f5422892350b29001666e879f000a14cc29a8019922a218c48f87ff133a261c96195450e96358404540058f3e0014489400b8002000c66e800712de07dc2a58019003500260058e430cee07dc7f38fd7085a022401f800880371e7c48a8863123e1ffc48e88db12262d344e5899713d21864035852d05222eec1b294a502fa0b0c0c08e6d0fce208c0348171179e047200cc9d100063374000800712de1e7c48981f70a5a00164ce842b13f90006079800500020d043ca800700320edc20b8b91062e055412c4019800e00048e1800319ba1e7c4898b4d03ee3f9c00180010682001400387910a46470c66e879f122a22344898a47169a00640bd896f03ee27d44c38fd701320a3c1634019845207dc3b8918d15160e1c24b891101d618642e3400581e600041a08791000e07dc0018cdd23861e7c4898b4d1fce10b400286e114520362002c0010a6e000c66e879f12262d348e1800703ee148c1a0891d11b62454002845f02f61e543c8833712de00647f3861911c227ac4fe89f500d61e0421d8ef5052a1f9c6e985e91015006666e879f12262d340fb8fe7085a3f5c0448379001225bc4f589fd130e196c042400983b618c2002c0f300020d04002800701ee000c66e91c30f3a244c5a681f71fce10b406092aa800b03cc0028001000e03dc0018cdd00da470a002c0f313d6000c66e800701ee1e7448e88db12262d34523891511c200048e18537068225bc0bd81f710223f5c035808900960edc67d400181e6001c0028573000204142cb863f239a4ba4004818916c21f3418b858d08860142004c105239a18fc2cb81f7022a056c09d903d0822110c427400193d600040018cdd000a15cc003833712de07dc00c859b0012006c65f81af07de2b3a004c59b0ae62d8440a84a319e6182c30487bf0442027c00492e9024a04b200dc0f718661e7448f87ff122a218c470898713ea27f414787811c1a3bd47098535018a068c1b987e701561cdc40540199362001c00e83b7000a0aac000800319ba27d400c8b61090a35ec18481c11fbe030a00cc001000e27d44aa826f003a000c66e80f70f3a247446d8839123623b4002801907ee006c30b8c2f0ca6179423390690add006e1db8cbf04ca006c3af856f163617942f1401d800e000c66e8001000a25bc00e8703136203dc0fb87c30f3a247446d88391226291c48d88ed122a218c470898704de25544fa828f058e005c0158659237200b430f85cf007900764d88003000e25bc66e80f703ee0cdc000832b00320fdc00287c307f61e7448e88db1072246c47689150ae6261c4fe8955005205cc77a801d185e05b42f280ab0e66155a00ec5350c3e16dc51a85e319d500064f58007000a000415580ce80030014003800114b61dc481e8a6b08a2046c0e98db303da166c46540018006001c4b78cdd01ee00140fb87c300b2166c00e873d0c2e261c4d8825b017a1abc3ce891510c60a3c2fb891f0ffe247446d854b13fa381432d8e0d0002232470b80c506e6072202cc9b103ee0cac35780f70f8600a63ce891510c617dc48e88db130e27f413789550cb6383400b802911920e841d181830a6a205c3f481a31fe64a6c02f8404800b03cc4e8800319ba1e7c4898b4d000e07dc408896f00b2247446d891500d627ac0fb8fd7011214b42ba88e108be0cdc2a58f1d00e203644fa86590876402c14a8dd30fce17a440581a5000901c64f5842d00e227f432d88c9051a0a3c4c383b7176d01c63b886731771016607989eb0006001c66e80f700b22744036c79d12262d340fb92ab1fcd0166003837900b20aac15a8cbf076e19dc33a8bbd27ce2eda02cc0070006337407b881112de274402c879d123a236c4898b4d148e245443188e103ee14b47eb81471e3a01ac0258a5b0ce64da414683d50bee23244c38097074201fc3f48513146101ae0b785ed16e501663ce891f0ffe247446d8913169a291c48a874b13a223840fb852d1fce3c74216804b1ffa070480e8986809707dc29689b113fa261c76e8e050f020a3c7d082be808316f461c403d8c2e187c2ca842d0d7609ac6fc402d823a10a4796402b8bd21322014c65b12260a3c40f891511c21e0448f87ff148e0f443a581d1203900762c6858f08a202fca76401b85563a2400d83610336) (ReplayFast.packedGroup 6 0x1ef49be40098066001c0fb8527006a005c00280230012036448e88db1022274400a865102c60182004c007020200c40fb80010ee219cc18780d302be1d3c115873107e2013c586400593d600a400b82b7000200d44e08987000e07dc2938a1f1226291c00f800501b226744fa82970e0d001600381f70a4e02343b8899d136200140e08008803f0c5450f891d11b6245455e891f0ffe244c5a68a47123623b401b86af0cb202b400f4037862a149c55e85510aa622340468527133a20444e882971cda0f6c7c3402993d600cc003801703ee149c01a8383054a018c18b8039014200a48bd87d501b200bc1cb879b191e245448d8913123a100455e88ed148e236c2a980571f7e067c0fe8987054a015c16d830b09ce028401b89f50cb204cc51a87330d82426c0b58bc2807300cc003801703ee149c01a808d054a0e0c15b8a1f122a246c489891d157a23b45a688db0aa6015c7df82db033e00e44c3801f81b2149c2a885530006023401e868313ea27445a685270c3206a4898806b154e39b4033801f105100f609989f48073001c1c182a500c60c5c0fb86730072269c2a7908880730e0c00382a500c6021a01ac033000e179c0fb402987060a9403180a122f600bc52d8029148a05aa019c001138100a6152838314b60444911818b09f6244200bc007000200a401889eb13fa270401181f70a4e245432d88c9157a000c48e88db11ea244c15b804505462674325829f0bce07f40c6849d093606c43f488ab1462083c3868765002e27d4067881080630a8c003800107060edc00780ee805327ac000800703ee0adc4e089fd130e03a450e85270bce196c73f8915123a023455e84a10a56232446d80030aa200a420088af0fde13b441484c680470374011879a805b2af472e8abd0a4e15442008f1d1ba20072015c4f91bf100a63c68fbd026d009e2fa84c4804b223429385bf003a127400c883e803b149c55e801c803f22c428c401191c200443c08abd0cb610bc70d88c9052a3d5c2aa82bd253500764468553006a3c0200bc91d11b6245455e85e70bfa51ea008cbe30021004ea70930c80231e04405400d8a4e17cc981400b8dfa11a2004c44b1ff1001618a8ce48007149c2f7400181e600040218001000a19b43a38007001a000c4b781f719ba152c4ce829106ca1e7c48a8913123e218c43c8a47169a1ffc16182c1033e2f1c1788421001227d400890f31c864b0c0058986801307dc3b880f90e560544106850509760cf2002c003000e0034004896f03ee33742a589f5133a27f44d886e70d720a441b2866114e6245448d891f12162324002886311da1ffc29a839d0736004c5dd40119362007c4e84009801a000c003896f19ba152c00885370682470c5c18913169a002489a80168023000433580070f2e0a34008800d000625bc0fb8cdd0a96009400d899d13fa26c4961898706ca00743cf8915123a04f443c88db00823812012c0010cd6001c3cb828d001a000c4b78cdd0a961e7c48a8863002e4d2c20c94cd0c75005e0fb92c3130e26744fe89d10a5a0072008c001004a00043358797051a1d4c67986af001a000c4b78cdd0cfe2674aa28ac508321e7c9a5891512264e5c4c3886310f2291c19e901d027e316a006c00100860004001800712de07dc66e800d0e8e00443e780290a460d048e18229079e2e445c18619092e03ac74a8914802319b43a380af0a5e0d04679802a801b001c0018cdd0002003401381391362003400886e713e90046000800319ba001c4b7800d004e1e7c48a8863005a244c5a6801f13a227d467982350f7e040c2f2896f0f3e247c3ff891d11b620e44898a47123623b448a81f713fa004420c8561207a43cc94580ff29da261c4aa8017185d00463cf891b11da27f40b9891d11b607dc0088e05185e19444aa80b10b36217c1b78186802327f44b781f70c2e00444c382ab02ad00463cf891f0ffe247446d88391226291c48d88ed122a0a3c00b89550b36004473b402d8f820d8c8e683d9084215bc2ab80a300ae0a3c0db89870cde19c41db93a520fd009e4d880270f3e470c4898b4d003d009e56c87bd0ea61eec4b7879f122a244c4318b4d003e27447b7802d0ade056402b8e890ba62c4c116866f130e0a34598819f0d521b844b78ac50f3e2454431856f00ae05647448b13130e2cc411f891d1072247c3ff88db1226291c48d88ed13ea05642b78e891626261c163805710c625bc4fe895504de05cc013808f102e0472016c4190d2e029a013c96f03ee15bc0ac8e8912aa2c4c00b8986803f07dc7f489f4801b001c001896f0002007c01383412386156c00681031706067c3e0891306c62d3467a8009130d007e00380010f762b643a8801f004b14dc0128340805325bc014802b8cda1d1c3e08363239a10842b78057036d00a6336874703ee33cc304822102c2387c4c2841902a1009e2888638804b1bc43c2401f83ee18e420c81651cc215bc0ad807901aa03c2009c1731036009c41387ed10ba004c0d0828707a5005e30f866102e2005c431828f058e242c77a88170a6a16dc51a8ca50d82145c23280c700be202c1b88bcf18b5006614981c4800303cc00089ea801700145ea80370fc900161b2829110c621e448588c917760b0c61c833d0a6a16f407685bb02fe30bc3f78829295d0006002800319ba))) (q (q (ReplayFast.packedGroup 5 0x1e7c48a8e7f00ba247446d8913169a291c001898680170014003896f06361e7c48a8abd03ee1e3414782910066179c2a883f70016261c006c007000226744fe87470cda2f1c02986a48017001c002896f03ee0c6c004879f122a246c476891d11b600cc73f82bb03fa2af42f38dfd05260a54148878b123e1ffc012800b0c2e1c0c4fa899d12aa204413280a90ebe191c4d8833b030a10c2005c005004100260048007245e0b8c0fb800512de0c6c3cf8915157a00cc293891d11b6244c5a6888d0d5e00046fe81fd002e0da44a54009800e07dc002896f06361e7c48a8abd0066149c00085e70aa20fdc00489871cfe01743cf8915123a236c4898b4d148e19fc001c00313f90026000874701cd000e14781fd0bce2af46fe85271c1a128446487e90fda0514416883f013a44bc78880090039000607989eb0066001466e8001000e25bc0fb879f122a2af40068527123a236c43180d90bce39fc0fe8e390aa229245dd800b000617dc0074003957a149c2f385510802000c006888d003200b441f88a50c36035a005cabd001a0042000c0330002001c0058005002a33743cf8915157a247446d8913169a223400d400f8f3e245455e800d11c2003c78e900b052a3d5c27b401b8d5e0b8c0fb81fd002e48bc4e840158f86148c00d83ca801f1e2c3cf891510c62af400185f71e3a197403282c50d021602005c00703ee00cc002896f19ba0cac4f5879f122a149c4648863157a197c32e80030bee019473f40098c3606aa002c0f3000e07dc000800500120a8c005874715fe01540af8d8b037601bc024400b802a002c00380050012008c0078015054607dc48a8abd0066149c2f385530aa2015c1fb801f244632ac33780ff268a0384085838b024e0b7c34c87c080470054011800b801200143cd800b0c8d008e000800703ee00243e183cb0046001448a8abd0bce14fa011c0150012001400089bd00461ae400589a48047001c002800103ee26dc30c8009002a1f0c1e58913169a002c9e8400f8546001c0008383076e003c7928b1300b60434266803b22f609dc1fe85410611005600480150009005e2f385510aa618647f38fd72262189c1eb84270135005615183211131002600381f70066149c0028009002a047c37085e7191e0fdc0dd8bc68013002400280171eca1e6c0838646802f0054004800703ee00cc48a89fd0a4e261c00b89f4803f0a9c4fc84ca802f020477a40158066001400381f707060a9450c8e7f00ae1612004c007000a00cc01a81f7001224540948f648013149c55e926f0aa1001600282a3000e005c0fb80350066149c0118915157a154c02b800900aa) (ReplayFast.packedGroup 2 0xe003800512de002c18d879f122a218c0008abd03ee00cc29385e70aa20fdc33f800900062f1c0cf82c106e20d8c5dd87470cda03ec3818e7f00ba247446d81fd0026244c523891b11da1f0c4c389f5133a0b1c071800f1a32392c2738513005e019403183d52079003e01580270ca2193c27780b08007)) (q (ReplayFast.packedGroup 1 0x1e7c48a8863157a00040fb80330a4e179c2a883f7000600243818bc7033e2eec0064009800e00144b7831b0f3e24540fb80330a4e002c00482ef13e9) (ReplayFast.packedGroup 0 0x4701e60014003896f0636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h48 h56 h58 h59 h61 h84 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),Z4160,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1701,Z2361⟩,⟨⟨(R Z469 u66 66),Z3614,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1156 71),Z1838,Z2545⟩,⟨⟨Z619,Z3825,Z619,Z619⟩,(R Z1370 u123 123),(R u71 Z1994 71),(R Z2694 u120 120)⟩,⟨⟨(R u1 Z802 1),Z4070,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2200,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1039,Z1736,(R u48 Z2387 48)⟩,⟨⟨Z503,Z3656,Z503,Z503⟩,Z1237,(R Z1876 u5 5),Z2583⟩,⟨⟨(R u70 Z661 70),Z3866,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u84 Z1403 84),(R (R (R Z2063 u72 72) u112 112) u120 120),Z2738⟩,⟨⟨Z850,Z4088,Z850,Z850⟩,(R u32 Z1539 32),Z2259,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1076 6),Z1773,Z2427⟩,⟨⟨(R Z550 u44 44),Z3716,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1291 u58 58),(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z697 7),Z4016,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R u121 Z2104 121),Z2771⟩,⟨⟨Z898,(R (R Z4119 u56 56) u120 120),Z898,Z898⟩,(R Z1581 u96 96),(R Z2299 u61 61),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z434,Z3563,Z434,Z434⟩,(R u7 Z1118 7),Z1800,(R u57 Z2499 57)⟩,⟨⟨Z575,Z3776,Z575,Z575⟩,(R Z1321 u122 122),(R u70 Z1950 70),Z2647⟩,⟨⟨Z735,Z4051,Z735,Z735⟩,(R Z1480 u125 125),Z2154,Z2817⟩,⟨⟨(R u84 Z979 84),Z4137,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1661,(R Z2327 u125 125),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),(R (R Z4164 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1710,Z2372⟩,⟨⟨Z474,Z3620,Z474,Z474⟩,(R u84 Z1190 84),Z1843,(R Z2563 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1374 u123 123),(R u71 Z2002 71),Z2706⟩,⟨⟨Z814,Z4074,Z814,Z814⟩,Z1525,Z2207,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1048,(R Z1744 u66 66),(R u48 Z2392 48)⟩,⟨⟨Z510,Z3670,Z510,Z510⟩,(R u121 Z1252 121),Z1884,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u84 Z1410 84),(R u57 Z2072 57),(R Z2747 u125 125)⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z4104,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,Z1545,Z2269,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3495,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1091 70),Z1778,(R Z2432 u112 112)⟩,⟨⟨Z555,Z3722,Z555,Z555⟩,(R Z1295 u58 58),(R u6 Z1921 6),Z2624⟩,⟨⟨(R u7 Z704 7),Z4021,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,Z2112,Z2785⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4123,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,(R Z1585 u96 96),Z2303,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3569,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1127 7),(R Z1820 u44 44),(R u57 Z2506 57)⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,Z1339,(R u7 Z1962 7),Z2661⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4056,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1484 32),(R Z2164 u122 122),Z2823⟩,⟨⟨(R u84 Z985 84),Z4148,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u65 Z1676 65),(R u48 Z2331 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3376,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,Z1022,Z1721,(R Z2378 u112 112)⟩,⟨⟨Z481,Z3633,Z481,Z481⟩,(R u57 Z1223 57),Z1849,Z2568⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,Z1379,Z2011,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z828 65),Z4079,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1530 u96 96),(R Z2220 u123 123),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z368,Z3430,Z368,Z368⟩,(R Z1055 u69 69),Z1749,Z2399⟩,⟨⟨Z519,Z3692,Z519,Z519⟩,(R u121 Z1260 121),Z1892,Z2600⟩,⟨⟨(R u70 Z677 70),Z3879,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R u57 Z2080 57),(R Z2752 u125 125)⟩,⟨⟨Z876,(R (R Z4109 u56 56) u120 120),Z876,Z876⟩,Z1553,(R Z2274 u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3505,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1099 70),Z1786,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z562,Z3739,Z562,Z562⟩,Z1303,(R u70 Z1935 70),Z2632⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,(R (R Z2138 u44 44) u58 58),Z2796⟩,⟨⟨(R u84 Z929 84),(R (R Z4128 u56 56) u120 120),(R u84 Z929 84),(R u84 Z929 84)⟩,(R (R u32 Z1612 32) u64 64),Z2309,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z453,Z3577,Z453,Z453⟩,(R u71 Z1142 71),Z1827,(R u121 Z2523 121)⟩,⟨⟨(R Z601 u5 5),Z3799,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1347 u59 59),(R u7 Z1971 7),(R u84 Z2677 84)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4060,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1492 32),(R Z2169 u122 122),Z2843⟩,⟨⟨(R u84 Z990 84),Z4152,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u65 Z1684 65),Z2335,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1032,Z1727,(R u48 Z2383 48)⟩,⟨⟨Z493,Z3642,Z493,Z493⟩,(R u57 Z1231 57),Z1860,Z2574⟩,⟨⟨(R u6 Z648 6),Z3861,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1387 32),(R (R Z2034 u8 8) u56 56),Z2730⟩,⟨⟨(R u65 Z835 65),Z4084,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1535 32),Z2252,Z3052⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3437,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),Z1757,Z2421⟩,⟨⟨(R Z525 u67 67),Z3710,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1274,(R Z1902 u69 69),Z2613⟩,⟨⟨(R u7 Z688 7),Z3883,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1445,(R u121 Z2096 121),Z2760⟩,⟨⟨(R u84 Z884 84),Z4114,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1575,Z2281,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z424,Z3546,Z424,Z424⟩,Z1105,(R Z1796 u67 67),(R u57 Z2490 57)⟩,⟨⟨Z569,Z3760,Z569,Z569⟩,(R Z1317 u122 122),(R u70 Z1944 70),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),Z2147,(R Z2802 u120 120)⟩,⟨⟨Z937,Z4133,Z937,Z937⟩,(R u1 Z1647 1),Z2320,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨Z460,Z3591,Z460,Z460⟩,(R u71 Z1150 71),Z1833,(R u121 Z2531 121)⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,Z1353,(R u7 Z1978 7),Z2687⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4065,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R u32 Z1497 32),(R (R Z2194 u44 44) u59 59),Z2847⟩,⟨⟨(R u84 Z994 84),Z4156,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1695,(R u48 Z2342 48),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z4161,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1704,Z2362⟩,⟨⟨(R Z471 u66 66),Z3615,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1158,Z1839,Z2547⟩,⟨⟨Z622,Z3830,Z622,Z622⟩,(R Z1371 u123 123),(R u71 Z1997 71),Z2700⟩,⟨⟨(R u1 Z806 1),Z4071,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,Z2201,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3412,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1041,(R Z1741 u66 66),(R u48 Z2388 48)⟩,⟨⟨Z504,Z3663,Z504,Z504⟩,(R u121 Z1246 121),Z1880,Z2586⟩,⟨⟨(R u70 Z664 70),Z3868,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,Z2064,Z2739⟩,⟨⟨Z854,Z4089,Z854,Z854⟩,(R u32 Z1540 32),Z2263,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3479,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),Z1774,(R Z2429 u112 112)⟩,⟨⟨(R Z551 u44 44),Z3718,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1292 u58 58),(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z700 7),Z4017,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R u121 Z2106 121),(R Z2776 u56 56)⟩,⟨⟨Z913,Z4120,Z913,Z913⟩,(R Z1582 u96 96),(R Z2300 u61 61),Z3211⟩⟩,⟨⟨⟨Z437,Z3564,Z437,Z437⟩,(R u7 Z1120 7),Z1805,(R u57 Z2502 57)⟩,⟨⟨Z576,Z3778,Z576,Z576⟩,Z1322,(R u70 Z1951 70),Z2649⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,Z1481,Z2156,Z2818⟩,⟨⟨(R u84 Z980 84),Z4138,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u65 Z1670 65),(R Z2328 u125 125),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1003 84),Z4165,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1715 u2 2),Z2374⟩,⟨⟨Z477,Z3623,Z477,Z477⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),Z1846,(R Z2565 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3839,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z821 65),Z4075,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2214,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3422,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1051 u69 69),(R Z1745 u66 66),Z2393⟩,⟨⟨Z512,Z3689,Z512,Z512⟩,(R u121 Z1255 121),Z1886,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3876,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u57 Z2074 57),(R Z2748 u125 125)⟩,⟨⟨(R u84 Z872 84),Z4106,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1546,(R Z2270 u112 112),Z3098⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3498,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1093 70),Z1780,(R Z2433 u112 112)⟩,⟨⟨Z556,Z3733,Z556,Z556⟩,Z1297,(R u6 Z1923 6),Z2626⟩,⟨⟨(R u7 Z706 7),Z4022,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,Z2117,Z2786⟩,⟨⟨(R u84 Z925 84),Z4125,(R u84 Z925 84),(R u84 Z925 84)⟩,(R (R u32 Z1609 32) u64 64),Z2304,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3572,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1129 7),(R Z1823 u44 44),(R u121 Z2516 121)⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,(R Z1344 u59 59),(R u7 Z1965 7),(R (R Z2673 u20 20) u56 56)⟩,⟨⟨(R u32 Z751 32),Z4057,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1485 32),(R Z2166 u122 122),Z2824⟩,⟨⟨(R u84 Z986 84),(R (R Z4149 u56 56) u120 120),(R u84 Z986 84),(R u84 Z986 84)⟩,(R u65 Z1679 65),(R u48 Z2332 48),Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z3378,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R Z1025 u5 5),Z1722,(R Z2379 u112 112)⟩,⟨⟨Z484,Z3635,Z484,Z484⟩,(R u57 Z1225 57),Z1850,Z2570⟩,⟨⟨(R u6 Z635 6),Z3858,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1381 32),(R u48 Z2013 48),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z830 65),Z4080,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1531 u96 96),(R Z2221 u123 123),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3432,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1056 u69 69),Z1751,Z2401⟩,⟨⟨(R Z521 u67 67),Z3696,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1261 121),Z1895,Z2601⟩,⟨⟨(R u70 Z679 70),Z3880,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u84 Z1421 84),(R u57 Z2081 57),Z2753⟩,⟨⟨Z878,Z4111,Z878,Z878⟩,Z1571,(R Z2275 u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3517,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1100 70),Z1789,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z563,Z3756,Z563,Z563⟩,Z1307,(R u70 Z1938 70),Z2636⟩,⟨⟨(R u71 Z721 71),Z4027,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,(R (R Z2140 u44 44) u58 58),Z2797⟩,⟨⟨(R u84 Z931 84),Z4129,(R u84 Z931 84),(R u84 Z931 84)⟩,(R (R u32 Z1613 32) u64 64),Z2311,Z3257⟩⟩,⟨⟨⟨Z454,Z3578,Z454,Z454⟩,(R u71 Z1144 71),Z1828,(R u121 Z2525 121)⟩,⟨⟨(R Z602 u5 5),Z3801,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1348 u59 59),(R u7 Z1974 7),Z2681⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4061,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R u32 Z1493 32),Z2170,Z2844⟩,⟨⟨(R u84 Z991 84),Z4153,(R u84 Z991 84),(R u84 Z991 84)⟩,(R u65 Z1685 65),Z2336,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3385,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1034,Z1730,(R u48 Z2384 48)⟩,⟨⟨(R Z495 u3 3),Z3651,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1232 57),Z1866,Z2577⟩,⟨⟨(R u6 Z650 6),Z3862,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1388 32),Z2038,Z2732⟩,⟨⟨(R u65 Z837 65),Z4085,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1536 32),Z2253,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3439,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1069 6),Z1760,Z2422⟩,⟨⟨(R Z526 u67 67),Z3712,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1275,(R Z1903 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3884,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1449,(R u121 Z2098 121),Z2761⟩,⟨⟨(R u84 Z886 84),Z4116,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1576,Z2283,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z425,Z3547,Z425,Z425⟩,Z1110,(R Z1797 u67 67),(R u57 Z2493 57)⟩,⟨⟨Z571,Z3762,Z571,Z571⟩,(R Z1318 u122 122),(R u70 Z1946 70),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),Z2148,(R Z2803 u120 120)⟩,⟨⟨Z939,Z4134,Z939,Z939⟩,(R u1 Z1650 1),(R Z2323 u125 125),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨Z463,Z3593,Z463,Z463⟩,(R u71 Z1152 71),Z1834,(R u121 Z2532 121)⟩,⟨⟨Z613,Z3821,Z613,Z613⟩,Z1360,(R u71 Z1988 71),(R u84 Z2688 84)⟩,⟨⟨Z792,Z4066,Z792,Z792⟩,Z1499,(R (R Z2195 u44 44) u59 59),Z2849⟩,⟨⟨(R u84 Z995 84),Z4157,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1696,(R u48 Z2345 48),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3353,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u84 Z1000 84),(R (R Z4162 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1705,Z2363⟩,⟨⟨(R Z472 u66 66),Z3616,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1163,Z1840,Z2551⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,(R Z1372 u123 123),(R u71 Z1999 71),Z2703⟩,⟨⟨(R u1 Z808 1),Z4072,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,Z2203,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1043,(R Z1742 u66 66),(R u48 Z2389 48)⟩,⟨⟨Z506,Z3665,Z506,Z506⟩,(R u121 Z1249 121),Z1881,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3873,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R u57 Z2067 57),Z2742⟩,⟨⟨Z863,Z4102,Z863,Z863⟩,(R u32 Z1541 32),Z2264,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),Z1775,(R Z2430 u112 112)⟩,⟨⟨(R Z552 u44 44),Z3719,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1293 u58 58),(R u6 Z1918 6),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z701 7),Z4018,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1455,(R u121 Z2107 121),(R Z2777 u56 56)⟩,⟨⟨Z916,Z4121,Z916,Z916⟩,(R Z1583 u96 96),(R Z2301 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z440,Z3566,Z440,Z440⟩,(R u7 Z1122 7),Z1806,(R u57 Z2503 57)⟩,⟨⟨Z577,Z3780,Z577,Z577⟩,Z1334,Z1952,Z2650⟩,⟨⟨(R u32 Z745 32),Z4053,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1482 32),Z2158,Z2819⟩,⟨⟨(R u84 Z981 84),Z4139,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u65 Z1673 65),Z2329,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3373,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1004,Z4166,Z1004,Z1004⟩,(R Z1716 u2 2),(R Z2376 u112 112)⟩,⟨⟨Z478,Z3629,Z478,Z478⟩,Z1216,Z1847,(R Z2566 u58 58)⟩,⟨⟨(R Z631 u69 69),Z3840,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1376 32),(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z824 65),Z4076,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),(R Z2217 u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3424,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1053 u69 69),Z1746,Z2394⟩,⟨⟨Z513,Z3690,Z513,Z513⟩,(R u121 Z1257 121),Z1889,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3877,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u84 Z1415 84),(R u57 Z2076 57),(R Z2750 u125 125)⟩,⟨⟨(R u84 Z873 84),Z4107,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1547,(R Z2271 u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3500,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1095 70),Z1783,(R u48 Z2450 48)⟩,⟨⟨Z557,Z3735,Z557,Z557⟩,Z1298,(R u6 Z1924 6),Z2627⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,Z2126,Z2787⟩,⟨⟨(R u84 Z926 84),Z4126,(R u84 Z926 84),(R u84 Z926 84)⟩,(R (R u32 Z1610 32) u64 64),Z2306,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z450,Z3574,Z450,Z450⟩,(R u7 Z1130 7),(R Z1824 u44 44),(R u121 Z2519 121)⟩,⟨⟨Z590,Z3789,Z590,Z590⟩,(R Z1345 u59 59),(R u7 Z1967 7),Z2675⟩,⟨⟨(R u48 Z752 48),Z4058,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1487,(R Z2167 u122 122),(R Z2830 u56 56)⟩,⟨⟨(R u84 Z987 84),Z4150,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u65 Z1681 65),(R u48 Z2333 48),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u84 Z187 84),Z3380,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1027 u5 5),Z1724,(R Z2381 u112 112)⟩,⟨⟨Z487,Z3639,Z487,Z487⟩,(R u57 Z1226 57),Z1851,Z2571⟩,⟨⟨(R u6 Z638 6),Z3859,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1382 32),(R u48 Z2016 48),Z2727⟩,⟨⟨(R u65 Z832 65),Z4081,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1533 u96 96),(R Z2222 u123 123),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3433,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,Z1752,Z2419⟩,⟨⟨(R Z522 u67 67),Z3707,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1263,(R Z1900 u69 69),Z2604⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,(R Z1424 u96 96),(R u57 Z2083 57),Z2758⟩,⟨⟨Z880,Z4112,Z880,Z880⟩,Z1572,Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z417,Z3522,Z417,Z417⟩,(R u70 Z1102 70),(R Z1794 u67 67),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z567,Z3758,Z567,Z567⟩,Z1309,(R u70 Z1940 70),Z2639⟩,⟨⟨(R u71 Z723 71),(R (R Z4028 u56 56) u120 120),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,(R (R Z2141 u44 44) u58 58),(R Z2800 u120 120)⟩,⟨⟨(R u84 Z933 84),Z4130,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1640,Z2315,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z457,Z3579,Z457,Z457⟩,(R u71 Z1146 71),Z1829,(R u121 Z2528 121)⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,Z1350,(R u7 Z1976 7),(R u84 Z2682 84)⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4062,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,(R u32 Z1494 32),(R (R Z2191 u44 44) u59 59),Z2845⟩,⟨⟨(R u84 Z992 84),(R (R Z4154 u56 56) u120 120),(R u84 Z992 84),(R u84 Z992 84)⟩,Z1687,(R u48 Z2340 48),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1035,Z1731,(R u48 Z2385 48)⟩,⟨⟨(R Z496 u3 3),Z3653,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1234 57),Z1869,Z2579⟩,⟨⟨(R u6 Z651 6),Z3863,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R (R (R Z2061 u72 72) u112 112) u120 120),Z2733⟩,⟨⟨Z840,(R (R Z4086 u56 56) u120 120),Z840,Z840⟩,(R u32 Z1537 32),Z2257,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3441,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1073 6),Z1763,Z2424⟩,⟨⟨Z527,Z3713,Z527,Z527⟩,Z1277,(R Z1904 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3885,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),(R u121 Z2100 121),Z2762⟩,⟨⟨Z889,Z4117,Z889,Z889⟩,Z1578,Z2289,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z431,Z3550,Z431,Z431⟩,(R u7 Z1113 7),(R Z1798 u67 67),(R u57 Z2496 57)⟩,⟨⟨Z573,Z3763,Z573,Z573⟩,(R Z1319 u122 122),(R u70 Z1947 70),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z730 71),Z4048,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),Z2150,(R Z2805 u120 120)⟩,⟨⟨Z942,Z4135,Z942,Z942⟩,(R u1 Z1656 1),(R Z2325 u125 125),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨Z466,Z3596,Z466,Z466⟩,(R u71 Z1153 71),Z1835,Z2537⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,Z1362,(R u71 Z1991 71),(R u84 Z2689 84)⟩,⟨⟨(R u1 Z795 1),Z4067,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R Z2196 u59 59),Z2850⟩,⟨⟨(R u84 Z996 84),(R (R Z4158 u56 56) u120 120),(R u84 Z996 84),(R u84 Z996 84)⟩,Z1698,Z2346,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3357,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R (R Z4163 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1707,Z2365⟩,⟨⟨(R Z473 u66 66),Z3619,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R (R Z1186 u8 8) u20 20) u56 56),Z1841,(R Z2562 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u71 Z2000 71),Z2704⟩,⟨⟨(R u1 Z811 1),(R (R Z4073 u56 56) u120 120),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2205,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3415,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1045,(R Z1743 u66 66),(R u48 Z2390 48)⟩,⟨⟨Z507,Z3666,Z507,Z507⟩,(R u121 Z1251 121),Z1883,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3874,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u84 Z1409 84),(R u57 Z2070 57),Z2745⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z4103,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,(R u32 Z1543 32),Z2265,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3491,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1089 70),Z1777,(R Z2431 u112 112)⟩,⟨⟨(R Z553 u44 44),Z3721,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1294 u58 58),(R u6 Z1920 6),Z2621⟩,⟨⟨(R u7 Z703 7),Z4020,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R u121 Z2109 121),Z2784⟩,⟨⟨(R (R Z919 u3 3) u20 20),Z4122,(R (R Z919 u3 3) u20 20),(R (R Z919 u3 3) u20 20)⟩,(R Z1584 u96 96),(R Z2302 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3568,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1126 7),Z1812,(R u57 Z2505 57)⟩,⟨⟨Z578,Z3784,Z578,Z578⟩,Z1336,Z1958,Z2655⟩,⟨⟨(R u48 Z746 48),Z4054,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1483 32),Z2161,Z2821⟩,⟨⟨(R u84 Z984 84),Z4147,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u65 Z1675 65),(R u48 Z2330 48),Z3318⟩⟩⟩,⟨⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨Z1019,Z4167,Z1019,Z1019⟩,Z1720,(R Z2377 u112 112)⟩,⟨⟨Z480,Z3632,Z480,Z480⟩,(R u57 Z1220 57),Z1848,(R Z2567 u58 58)⟩,⟨⟨(R Z632 u69 69),Z3841,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1378,Z2005,(R Z2724 u61 61)⟩,⟨⟨(R u65 Z826 65),Z4078,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1529 u96 96),(R Z2219 u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3427,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1054 u69 69),Z1748,Z2395⟩,⟨⟨Z516,Z3691,Z516,Z516⟩,(R u121 Z1258 121),Z1890,Z2594⟩,⟨⟨(R u70 Z676 70),Z3878,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u84 Z1416 84),(R u57 Z2078 57),(R Z2751 u125 125)⟩,⟨⟨(R u84 Z875 84),Z4108,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1550,(R Z2272 u112 112),Z3158⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3501,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1097 70),Z1784,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z561,Z3737,Z561,Z561⟩,Z1301,(R u6 Z1925 6),Z2630⟩,⟨⟨(R u71 Z717 71),Z4025,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,Z2135,Z2788⟩,⟨⟨(R u84 Z928 84),Z4127,(R u84 Z928 84),(R u84 Z928 84)⟩,(R (R u32 Z1611 32) u64 64),Z2307,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z451,Z3575,Z451,Z451⟩,(R u71 Z1139 71),(R Z1825 u44 44),(R u121 Z2522 121)⟩,⟨⟨Z599,Z3792,Z599,Z599⟩,(R Z1346 u59 59),(R u7 Z1968 7),Z2676⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R (R Z4059 u56 56) u120 120),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1488,(R Z2168 u122 122),(R Z2831 u56 56)⟩,⟨⟨(R u84 Z988 84),Z4151,(R u84 Z988 84),(R u84 Z988 84)⟩,(R u65 Z1682 65),Z2334,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3382,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1031,Z1725,Z2382⟩,⟨⟨Z490,Z3641,Z490,Z490⟩,(R u57 Z1229 57),Z1852,Z2573⟩,⟨⟨(R u6 Z644 6),Z3860,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,(R u48 Z2022 48),Z2729⟩,⟨⟨(R u65 Z834 65),Z4083,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2251,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3434,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1060 6),Z1754,Z2420⟩,⟨⟨(R Z524 u67 67),Z3708,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1269,(R Z1901 u69 69),Z2606⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,Z1428,(R u121 Z2093 121),Z2759⟩,⟨⟨(R u84 Z882 84),Z4113,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1573,Z2277,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3545,Z421,Z421⟩,(R u70 Z1103 70),(R Z1795 u67 67),Z2488⟩,⟨⟨Z568,Z3759,Z568,Z568⟩,Z1312,(R u70 Z1941 70),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z726 71),Z4029,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1471,(R (R Z2143 u44 44) u58 58),(R Z2801 u120 120)⟩,⟨⟨Z935,Z4131,Z935,Z935⟩,(R u1 Z1644 1),Z2317,(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z459,Z3589,Z459,Z459⟩,(R u71 Z1148 71),Z1830,(R u121 Z2529 121)⟩,⟨⟨Z610,Z3806,Z610,Z610⟩,Z1351,(R u7 Z1977 7),(R u84 Z2683 84)⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4063,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R u32 Z1496 32),(R (R Z2193 u44 44) u59 59),Z2846⟩,⟨⟨(R u84 Z993 84),Z4155,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1693,(R u48 Z2341 48),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1037,Z1733,(R u48 Z2386 48)⟩,⟨⟨Z501,Z3654,Z501,Z501⟩,(R u57 Z1235 57),(R Z1875 u5 5),Z2580⟩,⟨⟨(R u6 Z653 6),Z3864,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1394 32),(R (R (R Z2062 u72 72) u112 112) u120 120),Z2736⟩,⟨⟨Z845,Z4087,Z845,Z845⟩,(R u32 Z1538 32),Z2258,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3445,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1074 6),(R Z1769 u3 3),Z2425⟩,⟨⟨Z528,Z3715,Z528,Z528⟩,Z1286,Z1905,Z2617⟩,⟨⟨(R u7 Z695 7),Z3886,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),(R u121 Z2102 121),Z2770⟩,⟨⟨(R Z896 u66 66),Z4118,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1579,(R Z2297 u61 61),(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z433,Z3559,Z433,Z433⟩,(R u7 Z1116 7),Z1799,(R u57 Z2497 57)⟩,⟨⟨Z574,Z3775,Z574,Z574⟩,(R Z1320 u122 122),(R u70 Z1949 70),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z732 71),Z4049,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),Z2152,Z2806⟩,⟨⟨(R Z950 u67 67),(R (R Z4136 u56 56) u120 120),(R Z950 u67 67),(R Z950 u67 67)⟩,(R u1 Z1659 1),(R Z2326 u125 125),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3613,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1155 71),Z1837,Z2541⟩,⟨⟨Z618,Z3824,Z618,Z618⟩,Z1365,(R u71 Z1993 71),(R u84 Z2693 84)⟩,⟨⟨(R u1 Z798 1),Z4068,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2198,(R Z2853 u120 120)⟩,⟨⟨(R u84 Z997 84),Z4159,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1699,Z2360,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
