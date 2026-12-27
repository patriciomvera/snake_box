import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16577781975) (lf 155653) (lf 155653)) (node (lf 1026915284316102788) (lf 125356405981236) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12953575599) (lf 1810525)) (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 138553901154406) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 59380406452260)) (node (node (lf 100615985504407) (lf 1089553) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286629) (lf 15906480331) (lf 132506789159081)) (node (node (lf 12684861595) (lf 1106046) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 990910679573102740) (lf 62129856929871))) (node (node (node (lf 1613957) (lf 141304224653533) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 12214845494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 292766964886405152) (lf 121510733455517)) (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 963883583378350214) (lf 61029808136231)) (node (node (lf 3246771085906328846344) (lf 14362001413) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 846776247694688404) (lf 14027448523) (lf 131407411765419)) (node (node (lf 3468267126628559306774) (lf 14362484822) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12819259563) (lf 9076798002144061571270) (lf 132507192090831))) (node (node (node (lf 6198790635083801870468) (lf 17248944320) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174995301750325256) (lf 128656283091016) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197630113) (lf 8523603999)) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 119311039013063) (lf 8781695141208057757862)) (node (node (lf 119309428007061) (lf 1187847) (lf 119309428007061) (lf 119309428007061)) (lf 7010591510958326464662) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 4362346527) (lf 98966247473176) (lf 4362346527) (lf 4362346527)) (lf 11658630518499183001628) (lf 5973385289) (lf 508967238281003088))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 131955757547606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 6376005665)) (node (node (lf 7822230220957885309060) (lf 3178861) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132504104607919) (lf 129206509478091) (lf 62129454227497)) (node (node (lf 14698127515) (lf 14228185172) (lf 14698127515) (lf 14698127515)) (lf 3825655833) (lf 14698569875) (lf 139104127639757)) (node (node (lf 29139809902627) (lf 109962437656616) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 119311374549144) (lf 141303419314385)))) (node (node (node (node (lf 9518817198302440767492) (lf 1040509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 25841275035683) (lf 138550545711156) (lf 25841275035683) (lf 25841275035683)) (lf 12819292335) (lf 6241869853)) (node (node (lf 1187857) (lf 3211553) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 15704506474) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 128108474425509)) (node (node (lf 118208171532435) (lf 11274616837) (lf 118208171532435) (lf 118208171532435)) (lf 32989107363860) (lf 14832738501) (lf 1080992019110232232)) (node (node (lf 14832378013) (lf 11275477032) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 51682952798230) (lf 62129856897071))) (node (node (node (lf 319495) (lf 140754468831420) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 119859653066816) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744829) (lf 139103053717661)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 1646665) (lf 495453140528185382)) (node (node (lf 3246879176145877762056) (lf 15301640197) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638441930775) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 15302008932) (lf 14966595743) (lf 14966595743)) (lf 104466222563482) (lf 9076798002144061472918) (lf 131407411994831))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 117661971955796) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595480224) (lf 69825364418639)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 128107668906181) (lf 1908841)) (node (node (lf 7969822190145161576596) (lf 10201653272) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651826838) (lf 114912858317001) (lf 68726792429645)) (node (node (lf 4362346521) (lf 116558433779736) (lf 4362346521) (lf 4362346521)) (lf 12953559213) (lf 48933972287513) (lf 508966138500743216))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 126458467762266) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 51683221176352)) (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 128656686547147) (lf 7584161833)) (node (node (lf 14698111123) (lf 14630838362) (lf 14698111123) (lf 14698111123)) (lf 31339638497305) (lf 50583441154068) (lf 132507057823917)) (node (node (lf 55528894275619) (lf 125355600674856) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 122610379350219) (lf 9445818464107210014896)))) (node (node (node (node (lf 1089541) (lf 1040475) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 116560447045686) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260897) (lf 8389369941)) (node (node (lf 663569) (lf 3195173) (lf 663569) (lf 663569)) (lf 12684992683) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 7896026205551489900678) (lf 12214255621) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103915996995749) (lf 1695823) (lf 61030211084363)) (node (node (lf 8117414157133615939732) (lf 12215001142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 122610110881991) (lf 61030076833871))) (node (node (node (lf 1368199) (lf 8523735135) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 131954281152576) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 6376087639)) (node (node (lf 1220629) (lf 3309887) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 3837319128084159971396) (lf 131407277777063)) (node (node (lf 119307280507029) (lf 15704342533) (lf 119307280507029) (lf 119307280507029)) (lf 30790016876566) (lf 16040714439) (lf 62129722712165)) (node (node (lf 12819095703) (lf 15704662122) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 48934106603593) (lf 1080995317913600174))) (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 128657088397396) (lf 128104984289447) (lf 128104984289447)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3342673) (lf 117110136283283) (lf 117110136283283)) (lf 62125695672361) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 1269787) (lf 12080701492) (lf 1269787) (lf 1269787)) (lf 31339772813353) (lf 1080978823360118928) (lf 110016824868412175078228012)) (node (node (lf 106113677893785) (lf 126454038577176) (lf 106113677893785) (lf 106113677893785)) (lf 12685058205) (lf 729113) (lf 132507192074417))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 14630764634) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907840344261) (lf 15772459235)) (node (node (lf 47832446984211) (lf 3162491) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497287824) (lf 6241787981) (lf 128108608659657)) (node (node (lf 4093911069) (lf 15436144742) (lf 4093911069) (lf 4093911069)) (lf 4362543145) (lf 121510599237781) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956079) (lf 121510733373595) (lf 9445818463007429755056)))) (node (node (node (node (lf 565253) (lf 8389501021) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (lf 292768064666533936) (lf 68725718556701)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (lf 15906250925) (lf 118211393167559) (lf 1044961022799544484)) (node (node (lf 13745439023113) (lf 13422362629) (lf 13745439023113) (lf 13745439023113)) (lf 6936804533563976614036) (lf 5302214727) (lf 130307900334283)) (node (node (lf 6375612447) (lf 13422960712) (lf 6375612447) (lf 6375612447)) (lf 12819341467) (lf 135804250415255) (lf 110620845065368920025317422))) (node (node (node (lf 79790579942186610048679940) (lf 69826371108926) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 117661166649416) (lf 57727649128487) (lf 57727649128487)) (lf 141300197728433) (lf 6376054863)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 3837319128084159954952) (lf 131407143297191)) (node (node (lf 119309428007063) (lf 16912449541) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 5436465229) (lf 68726792478821)) (node (node (lf 1318945) (lf 16912621692) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 729175) (lf 62129856946257))) (node (node (node (lf 1417361) (lf 3260681) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 119861129461846) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 122610177917086)) (node (node (lf 117110136348821) (lf 3162463) (lf 117110136348821) (lf 117110136348821)) (lf 91882494582086001678942224) (lf 8560262142083443769480) (lf 7047274537)) (node (node (lf 10671595675) (lf 12886007872) (lf 10671595675) (lf 10671595675)) (lf 35737953558553) (lf 14698586323) (lf 132507057873069)) (node (node (lf 2617548835) (lf 10201579544) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 119311441666201) (lf 132507057856689))) (node (node (node (lf 1695889) (lf 3227925) (lf 1695889) (lf 1695889)) (node (lf 15772000427) (lf 138553766936676) (lf 15772000427) (lf 15772000427)) (lf 1026932878649892996) (lf 59930162274341)) (node (node (lf 84023517546408279781031942) (lf 1105925) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499315) (lf 7315628109) (lf 128108608430249)) (node (node (lf 6241624093) (lf 16107233392) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 8117540287063797563540) (lf 9298240007367613317292)) (node (node (lf 125905692598437) (lf 109963242962996) (lf 125905692598437) (lf 125905692598437)) (lf 11732417495893667069982) (lf 999920078253867162) (lf 1859795))))) (node (node (node (node (node (lf 286739) (lf 16577781943) (lf 286739) (lf 286739)) (node (lf 1026919682362613892) (lf 126455917625396) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12953575583) (lf 6241869909)) (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 15436071014) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 486445941139210276)) (node (node (lf 118208171548823) (lf 1187973) (lf 118208171548823) (lf 118208171548823)) (lf 31339638464533) (lf 14027432133) (lf 1080992019110461640)) (node (node (lf 14832345243) (lf 10200743953) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 1761367) (lf 62129856929839))) (node (node (node (lf 1105927) (lf 141304224522429) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421881) (lf 139103053766861)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 1035941177416278150) (lf 60480119693382)) (node (node (lf 3246879176145877778452) (lf 14362386518) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 846777897163456660) (lf 14027448519) (lf 129207851638955)) (node (node (lf 10805829787) (lf 14630469649) (lf 10805829787) (lf 10805829787)) (lf 12819194011) (lf 8191327264458147414166) (lf 132507192090799))) (node (node (node (lf 7379382255801213173892) (lf 3162371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750308872) (lf 131954818023496) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 7121298999747529801888) (lf 52232909938767)) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 114912455614601) (lf 9076843046387410583718)) (node (node (lf 119309428072601) (lf 1105937) (lf 119309428072601) (lf 119309428072601)) (lf 9076653869361651925158) (lf 7583965261) (lf 62129722662957)) (node (node (lf 35736342732825) (lf 100065759117336) (lf 35736342732825) (lf 35736342732825)) (lf 11658900736126696652828) (lf 729173) (lf 508967238281003056))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 138552827412566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 6241787937)) (node (node (lf 1237015) (lf 3195245) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 129207314784459) (lf 7047258185)) (node (node (lf 10671579283) (lf 14362001415) (lf 10671579283) (lf 10671579283)) (lf 35737953542185) (lf 1744981) (lf 139104127639725)) (node (node (lf 55528088969251) (lf 116559507521576) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 119311240331416) (lf 141303419314353)))) (node (node (node (node (lf 1204357) (lf 1024107) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 12080627764) (lf 30239321546787) (lf 30239321546787)) (lf 12819292319) (lf 51133398294605)) (node (node (lf 139273) (lf 3244321) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (lf 47834057990211) (lf 130307497681093)) (node (node (lf 118209782145171) (lf 11275378728) (lf 118209782145171) (lf 118209782145171)) (lf 30789882642452) (lf 15906480325) (lf 1080992018976014504)) (node (node (lf 12684861589) (lf 12080021521) (lf 12684861589) (lf 12684861589)) (lf 864792845495992488) (lf 48384350666774) (lf 69826572574799))) (node (node (node (lf 581639) (lf 140754468700348) (lf 581639) (lf 581639)) (node (lf 819750800968704134) (lf 125357211287616) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691389105) (lf 995415378645057692)) (node (node (lf 12013723795) (lf 3277117) (lf 12013723795) (lf 12013723795)) (lf 3154468903) (lf 40136939708425) (lf 60480052314150)) (node (node (lf 88520954929301) (lf 15301910628) (lf 88520954929301) (lf 88520954929301)) (lf 34638307581975) (lf 14966972619) (lf 1062978719843958954)) (node (node (lf 10671579287) (lf 15435874321) (lf 10671579287) (lf 10671579287)) (lf 104466222497946) (lf 9076798001593970114710) (lf 131407411994799))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 119860995244116) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933327044768) (lf 69825364418591)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 128106595131529) (lf 62129454243941)) (node (node (lf 7969822186296669536392) (lf 11274616839) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653868811560468630) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 87045020344130017658339344) (lf 117657945423896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953559197) (lf 5973385241) (lf 141303419363565))) (node (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 128657491050586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681079912863791333380) (lf 51682952740896)) (node (node (lf 47830836387863) (lf 3309935) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 1679437) (lf 62129453998121)) (node (node (lf 981871590655615122) (lf 15301640199) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 48384216432660) (lf 139104396091597)) (node (node (lf 29140078370853) (lf 126455112319016) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211759) (lf 122610379350171) (lf 8892402629997261095088)))) (node (node (node (node (lf 73733) (lf 876635) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 117659958689846) (lf 56628540153895) (lf 56628540153895)) (lf 35738356162593) (lf 6241820701)) (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (lf 15906218155) (lf 98530627489893313900199942) (lf 130307497435301)) (node (node (lf 7896026205551422750854) (lf 12214902838) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103915996995733) (lf 5436465223) (lf 495455339819909162)) (node (node (lf 1302559) (lf 12885426193) (lf 1302559) (lf 1302559)) (lf 864792845361676440) (lf 135804653084887) (lf 61030076833839))) (node (node (node (lf 1630343) (lf 8523735103) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 138551351017536) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744801) (lf 6376087631)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 3246987285079943315464) (lf 135805324288167)) (node (node (lf 88520954929289) (lf 15704563818) (lf 88520954929289) (lf 88520954929289)) (lf 279253966913847318) (lf 16040845519) (lf 68727060930667)) (node (node (lf 14966579351) (lf 16107044881) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 5973401685) (lf 1080995317645164718))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 131955623329876) (lf 128105521160359) (lf 128105521160359)) (lf 40686628405315) (lf 122610177982670)) (node (node (lf 99516339658901) (lf 3195229) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 7969930299079227113608) (lf 7584161895)) (node (node (lf 17044376608787) (lf 12214255623) (lf 17044376608787) (lf 17044376608787)) (lf 31339772813337) (lf 1080978823360086160) (lf 132507057873125)) (node (node (lf 725166411895472272) (lf 128653061865496) (lf 725166411895472272) (lf 725166411895472272)) (lf 16980091061) (lf 5973286937) (lf 141303419363537))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1342130966160048171) (lf 126459138850916) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 125908377215173) (lf 15772475619)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 7315529805) (lf 128108608659625)) (node (node (lf 6241394717) (lf 15704342535) (lf 6241394717) (lf 6241394717)) (lf 4362543129) (lf 119311307415701) (lf 8855504637150434525356)) (node (node (lf 88253503491431971867082756) (lf 11275321384) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956063) (lf 122610245066955) (lf 2023651)))) (node (node (node (node (lf 1122437) (lf 8389500989) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (lf 292768064666533920) (lf 105181121517887267174711324)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 127007486189767) (lf 1062975421309026468)) (node (node (lf 18143619768329) (lf 13422862408) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571364) (lf 6375989319) (lf 130307900137643)) (node (node (lf 4228112407) (lf 14227767313) (lf 4228112407) (lf 4228112407)) (lf 12685041835) (lf 118211661586583) (lf 110621361578709332567638062))) (node (node (node (lf 79791760533807327459983364) (lf 141304224686273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 119860189937736) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728417) (lf 8523604055)) (node (node (lf 29139004497941) (lf 3293509) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 114912455614661) (lf 135805189808295)) (node (node (lf 88520954912905) (lf 16912523388) (lf 88520954912905) (lf 88520954912905)) (lf 135802505339063) (lf 5436465225) (lf 59930565189709)) (node (node (lf 2214846493) (lf 1032209) (lf 2214846493) (lf 2214846493)) (lf 68723839311901) (lf 5973401625) (lf 62129856946225))) (node (node (node (lf 1679505) (lf 3326217) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 125358687682646) (lf 128105521225897) (lf 128105521225897)) (lf 46734412128323) (lf 122609909481630)) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 120407194837147) (lf 13422362631) (lf 120407194837147) (lf 120407194837147)) (lf 4362543159) (lf 14295916691) (lf 139104127639781)) (node (node (lf 2886000675) (lf 98967321215016) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 119311307448473) (lf 141303419347153))) (node (node (node (lf 1302663) (lf 3277077) (lf 1302663) (lf 1302663)) (node (lf 15772016811) (lf 15301853284) (lf 15772016811) (lf 15772016811)) (lf 1026937276696404100) (lf 59380608049220)) (node (node (lf 87421443301523) (lf 1089543) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 14027432139) (lf 132506789388489)) (node (node (lf 3394471143134332141588) (lf 16912449543) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101717107974297) (lf 990910679573217428) (lf 1957999)) (node (node (lf 125906229469349) (lf 116560312827956) (lf 125906229469349) (lf 125906229469349)) (lf 11732696719620923834398) (lf 999920078253801626) (lf 1859763))))) (node (node (node (node (node (lf 548883) (lf 16577650871) (lf 548883) (lf 548883)) (node (lf 1026919682631049348) (lf 128654940913716) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691372719) (lf 6241869901)) (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 131957099724906) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 130307766132963)) (node (node (lf 118209782161559) (lf 10200743941) (lf 118209782161559) (lf 118209782161559)) (lf 33538661720085) (lf 14832771277) (lf 1080992019110461608)) (node (node (lf 10805813397) (lf 10201735192) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 52232641372183) (lf 69826572574823))) (node (node (node (lf 73735) (lf 139104127525053) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421873) (lf 139103053766813)) (node (node (lf 12013707411) (lf 3211569) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 8486466157489772093574) (lf 60480119693350)) (node (node (lf 3246879172297385738248) (lf 14630469637) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1499191) (lf 14966989007) (lf 1071986469458690250)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 12013887643) (lf 9076798002144061571222) (lf 132507192058063))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 138551887888456) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 69825364451415)) (node (node (lf 83418980732527781374738436) (lf 3260743) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715651750) (lf 128107668906183) (lf 9076870068535266164902)) (node (node (lf 6789122479188201341064) (lf 1187975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651925142) (lf 7583965257) (lf 68727060930637)) (node (node (lf 2214830105) (lf 105563317338136) (lf 2214830105) (lf 2214830105)) (lf 11658900734476825231388) (lf 5973385241) (lf 508967238280806448))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 14362329174) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 51683221241936)) (node (node (lf 30238247673875) (lf 3309933) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833321) (lf 129207314800843) (lf 7047258153)) (node (node (lf 120407194820755) (lf 14362402902) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 51132995510293) (lf 139104396091621)) (node (node (lf 29140078338083) (lf 117659019165736) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971869) (lf 1794139) (lf 141303419117745)))) (node (node (node (node (lf 1204359) (lf 1024091) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 105565330604086) (lf 56627600613411) (lf 56627600613411)) (lf 864796144030826654) (lf 51133398294557)) (node (node (lf 270353) (lf 3277089) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 16107159664) (lf 11879686315) (lf 11879686315)) (lf 56630151012419) (lf 130307766132933)) (node (node (lf 6715326495144419672198) (lf 12080021509) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 270246767524872212) (lf 15906611405) (lf 1925227)) (node (node (lf 14832345237) (lf 12080783412) (lf 14832345237) (lf 14832345237)) (lf 864792845495992472) (lf 423386749323493398) (lf 69826572574767))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 1035923583082487942) (lf 126456722931776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197744825) (lf 1135028616360984732)) (node (node (lf 12013756563) (lf 3309885) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 44535120453641) (lf 128108608643271)) (node (node (lf 84122774184073) (lf 15435874309) (lf 84122774184073) (lf 84122774184073)) (lf 34088619008038) (lf 16040714443) (lf 1071985919098699946)) (node (node (lf 12819095707) (lf 15436226662) (lf 12819095707) (lf 12819095707)) (lf 103366039781530) (lf 1777753) (lf 1080995317913796814))) (node (node (node (lf 368645) (lf 3285391) (lf 368645) (lf 368645)) (node (lf 101716705222823) (lf 125358553464916) (lf 101716705222823) (lf 101716705222823)) (lf 9445602263833815416992) (lf 105785658223678075989245982)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 128107668971721) (lf 7047274597)) (node (node (lf 7969822190145161576584) (lf 11275395112) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 132505178579145) (lf 110016382146554406048989228)) (node (node (lf 106113677910173) (lf 119856968712216) (lf 106113677910173) (lf 106113677910173)) (lf 16980123837) (lf 729161) (lf 132507192107185))) (node (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 50583441113120)) (node (node (lf 47832447000599) (lf 3342703) (lf 47832447000599) (lf 47832447000599)) (lf 8855234388183685070992) (lf 7315497035) (lf 7047028777)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 3825639449) (lf 414379549934518292) (lf 139104396091565)) (node (node (lf 55528357437477) (lf 128654135607336) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211743) (lf 121510733439179) (lf 9445818464107209818288)))) (node (node (node (node (lf 172037) (lf 1702429936700964954) (lf 172037) (lf 172037)) (node (lf 30239724199971) (lf 119858981978166) (lf 30239724199971) (lf 30239724199971)) (lf 35738221944865) (lf 8389369933)) (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (lf 11879686309) (lf 98531217785703672605851654) (lf 1062977070778040516)) (node (node (lf 1253401) (lf 12885426181) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 6376005711) (lf 131407546245323)) (node (node (lf 2214846487) (lf 12886089792) (lf 2214846487) (lf 2214846487)) (lf 12819341491) (lf 122610110881943) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 8523604031) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 12885934144) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728441) (lf 8523604059)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 3837319124235667931144) (lf 128108608413863)) (node (node (lf 119307817394327) (lf 16107044869) (lf 119307817394327) (lf 119307817394327)) (lf 101717107957927) (lf 8781650092566125297862) (lf 62129722712141)) (node (node (lf 14966841503) (lf 16107315312) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 48934106603545) (lf 1076488969238724782))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 138552693194836) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 1004422578034032798)) (node (node (lf 117108525703317) (lf 3277149) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446953) (lf 8560226109437932765320) (lf 62129454243913)) (node (node (lf 1270064574955225115) (lf 12214919222) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 3825655861) (lf 1080978823225868432) (lf 139104396091627)) (node (node (lf 864779649745649808) (lf 131951596797976) (lf 864779649745649808) (lf 864779649745649808)) (lf 16980091053) (lf 119311441764553) (lf 141303419363505))) (node (node (node (lf 1302673) (lf 3178773) (lf 1302673) (lf 1302673)) (node (lf 11745468587) (lf 128658162139236) (lf 11745468587) (lf 11745468587)) (lf 125908377247941) (lf 128658297356515)) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482931) (lf 6241755205) (lf 132506789404873)) (node (node (lf 4093878293) (lf 15704580202) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 121510330671253) (lf 9298240007368015970476)) (node (node (lf 88255274378863047984037892) (lf 100067638165556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 122610245001371) (lf 2023635)))) (node (node (node (node (lf 1220741) (lf 68726792364093) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 131953610063926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 292768064666468384) (lf 121510733455565)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 48930482233367) (lf 14227767301) (lf 48930482233367) (lf 48930482233367)) (lf 846777897163571348) (lf 7449731143) (lf 131407411962059)) (node (node (lf 6375596055) (lf 14228267092) (lf 6375596055) (lf 6375596055)) (lf 12685041819) (lf 122609976533143) (lf 110621361574202983892762670))) (node (node (node (lf 79791760605864921497911300) (lf 17249042672) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325284) (lf 125357748158536) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197695665) (lf 6376054815)) (node (node (lf 46731190542357) (lf 3342661) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 119310502125765) (lf 9076870068535266394310)) (node (node (lf 101715094446217) (lf 1032197) (lf 101715094446217) (lf 101715094446217)) (lf 105015642742935) (lf 7583965263) (lf 59930565189677)) (node (node (lf 35736342749209) (lf 1187966) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810925) (lf 5973401673) (lf 62129856716849))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 128104984289417) (lf 126458199326806) (lf 128104984289417) (lf 128104984289417)) (lf 55530505150531) (lf 6376104017)) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783081) (lf 1663051) (lf 7584161893)) (node (node (lf 10537361555) (lf 13422878792) (lf 10537361555) (lf 10537361555)) (lf 31339772715033) (lf 14698602707) (lf 130307900350669)) (node (node (lf 23092294615075) (lf 100066832859176) (lf 23092294615075) (lf 23092294615075)) (lf 139101174472885) (lf 119311374647496) (lf 141303419347121))) (node (node (node (lf 1433735) (lf 3162391) (lf 1433735) (lf 1433735)) (node (lf 128654538801323) (lf 128658296356966) (lf 128654538801323) (lf 128654538801323)) (lf 1026937276964839556) (lf 59380608049188)) (node (node (lf 100615582834835) (lf 1106053) (lf 100615582834835) (lf 100615582834835)) (lf 1466515) (lf 13758980293) (lf 132506789388457)) (node (node (lf 10805813403) (lf 16912539772) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 972894631594852500) (lf 62129856929895)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719070564040734) (lf 990912328639266970) (lf 1728691))))) (node (node (node (node (node (lf 548899) (lf 135805122822326) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 8389369947)) (node (node (lf 927837191354318982) (lf 3178785) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 138554169589866) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 128108474425541)) (node (node (lf 100615985488019) (lf 10201636888) (lf 100615985488019) (lf 100615985488019)) (lf 32989107363876) (lf 15906513101) (lf 1049465172316979368)) (node (node (lf 12684894365) (lf 11274616849) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 51682952798278) (lf 62129856897103))) (node (node (node (lf 188423) (lf 140754468831452) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 117660629778496) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421857) (lf 139103053717709)) (node (node (lf 14161191059) (lf 3244337) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 1035945575865442438) (lf 57181517430822)) (node (node (lf 3246879176145877778440) (lf 14630821978) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 34638441930791) (lf 16040730831) (lf 1071986469458690218)) (node (node (lf 12819112095) (lf 15301640209) (lf 12819112095) (lf 12819112095)) (lf 104466222563498) (lf 9076770979996205891734) (lf 132507192058031))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 13422805064) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 52232909938719)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 128107132035269) (lf 9076870067985174806694)) (node (node (lf 7969714099905612644488) (lf 10200743943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076626847213796245654) (lf 101553901283135817486237712) (lf 68727060930605)) (node (node (lf 4362346525) (lf 109961363914776) (lf 4362346525) (lf 4362346525)) (lf 12953559221) (lf 5973385289) (lf 508967238012370992))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 125358956118106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 51683221241888)) (node (node (lf 47830433718291) (lf 3342701) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 119860593524939) (lf 7584161865)) (node (node (lf 14698143899) (lf 14630469639) (lf 14698143899) (lf 14698143899)) (lf 4362543157) (lf 50583441154116) (lf 132507057823949)) (node (node (lf 55528357404707) (lf 119858042454056) (lf 55528357404707) (lf 55528357404707)) (lf 9298023808193998979228) (lf 122610379350227) (lf 9445818464107210014928)))) (node (node (node (node (lf 9798992004) (lf 1040491) (lf 9798992004) (lf 9798992004)) (node (lf 30239724216359) (lf 109963377180726) (lf 30239724216359) (lf 30239724216359)) (lf 1581121) (lf 6241820749)) (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 16912466044) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 7895918115861830975622) (lf 12080685108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447603) (lf 8707854109071898132676) (lf 7449976939)) (node (node (lf 14832607389) (lf 12214255633) (lf 14832607389) (lf 14832607389)) (lf 833265998702641304) (lf 119311441748167) (lf 69826438324327))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 128655746220096) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691323553) (lf 1826911)) (node (node (lf 7748434236364146507923) (lf 3277119) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 44535120437257) (lf 135805726957799)) (node (node (lf 101715094462613) (lf 15436128358) (lf 101715094462613) (lf 101715094462613)) (lf 34088619008022) (lf 14966972615) (lf 1941613)) (node (node (lf 14966579355) (lf 15704342545) (lf 14966579355) (lf 14966579355)) (lf 104465551409306) (lf 5973401685) (lf 1080995317913796782))) (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 97318121824393) (lf 126458065109076) (lf 97318121824393) (lf 97318121824393)) (lf 4765294659) (lf 122610245099727)) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 128107668906121) (lf 57731273498697)) (node (node (lf 7969822190145161560200) (lf 12080021511) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558581) (lf 941365585509941392) (lf 110016824881924623630434348)) (node (node (lf 106113677910169) (lf 125354526933016) (lf 106113677910169) (lf 106113677910169)) (lf 12685058221) (lf 5973286937) (lf 141303419363561))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 25841543503907) (lf 138553095848026) (lf 25841543503907) (lf 25841543503907)) (lf 117111747322053) (lf 15504023779)) (node (node (lf 47830836371475) (lf 3252619) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320592) (lf 5436448837) (lf 132506789404901)) (node (node (lf 2214830101) (lf 15435874311) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 121510599237829) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 131952670539816) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956087) (lf 121510733439131) (lf 9445818464106941382832)))) (node (node (node (node (lf 303109) (lf 2072701) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 125356540198966) (lf 56628003266595) (lf 56628003266595)) (lf 2398355985748246003744) (lf 8389369885)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (lf 12685025453) (lf 98531217821735768159698950) (lf 1062977070778040484)) (node (node (lf 18143619768341) (lf 12885991488) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 7449747535) (lf 131407546245291)) (node (node (lf 4228128799) (lf 13422362641) (lf 4228128799) (lf 4228128799)) (lf 12819341483) (lf 135804250415303) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 69826438225983) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (lf 106115557105825) (lf 6376087583)) (node (node (lf 46731190509587) (lf 3195205) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 3837319128084159971336) (lf 131407143526599)) (node (node (lf 101715094462601) (lf 16107217008) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091751) (lf 1712209) (lf 62129722712109)) (node (node (lf 8191210140627843104918) (lf 16912449553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 5973401673) (lf 1974385))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 14228111444) (lf 101716705222821) (lf 101716705222821)) (lf 46734143692867) (lf 122610177982622)) (node (node (lf 117110136316053) (lf 3342685) (lf 117110136316053) (lf 117110136316053)) (lf 91880723694654925561987088) (lf 8560262138234951729288) (lf 7047274569)) (node (node (lf 87421711769747) (lf 12885426183) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558569) (lf 14430150867) (lf 132507057873101)) (node (node (lf 864779649745617040) (lf 138548666662936) (lf 864779649745617040) (lf 864779649745617040)) (lf 16980091037) (lf 119311441764505) (lf 141303419347177))) (node (node (node (lf 1433745) (lf 3195157) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 131956697071716) (lf 129204361732267) (lf 129204361732267)) (lf 954875284611965060) (lf 1876069)) (node (node (lf 84023517438318590189256710) (lf 3309947) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170899) (lf 7315497029) (lf 132506789404841)) (node (node (lf 6241361941) (lf 16107044871) (lf 6241361941) (lf 6241361941)) (lf 106115288719541) (lf 990910679573217476) (lf 9298226494919463764140)) (node (node (lf 99517413531813) (lf 105565196386356) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672799) (lf 999920078253867210) (lf 2023603)))) (node (node (node (node (lf 1351813) (lf 68726725247036) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 138550679928886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 292768064398032928) (lf 139103053766869)) (node (node (lf 14295127719955) (lf 3162411) (lf 14295127719955) (lf 14295127719955)) (lf 15906349229) (lf 127008023109831) (lf 1892455)) (node (node (lf 18143619751945) (lf 14228168788) (lf 18143619751945) (lf 18143619751945)) (lf 828761849185206420) (lf 7449862223) (lf 131407411962027)) (node (node (lf 6375858207) (lf 14362001425) (lf 6375858207) (lf 6375858207)) (lf 12684976283) (lf 135804653068439) (lf 132507192090855))) (node (node (node (lf 110512261243017) (lf 17249042624) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174991453258285064) (lf 126457259802696) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197695649) (lf 8523604047)) (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 128106595147973) (lf 9076870068535266394278)) (node (node (lf 119307280490633) (lf 1089662) (lf 119307280490633) (lf 119307280490633)) (lf 135801968320663) (lf 5436448841) (lf 68727060930661)) (node (node (lf 2214846489) (lf 92369177608216) (lf 2214846489) (lf 2214846489)) (lf 68723570810909) (lf 5973401625) (lf 62129722499121))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 128105521160329) (lf 128657222615126) (lf 128105521160329) (lf 128105521160329)) (lf 55531042021443) (lf 6376103969)) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849705) (lf 12175328519692063703115) (lf 62129454227529)) (node (node (lf 120407060603027) (lf 14227767303) (lf 120407060603027) (lf 120407060603027)) (lf 3825655849) (lf 14430134419) (lf 130307900350637)) (node (node (lf 1351717) (lf 105564391079976) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 119311374647448) (lf 132507057660081))) (node (node (node (lf 1695879) (lf 3211543) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 57181383196708)) (node (node (lf 118207768879251) (lf 1187845) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 14832738507) (lf 128108474212521)) (node (node (lf 10537361557) (lf 1032199) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 990909030104334484) (lf 69826572574827)) (node (node (lf 810742502202318980) (lf 119858847760436) (lf 810742502202318980) (lf 810742502202318980)) (lf 12953575607) (lf 999919527894007962) (lf 135255098540210))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6743354bf5812e024c1a6836117e93196301856898c718042b44c6189d217fa62fc09701261b24372826b1311317633a87fe98b71e3c3514c598a8a1f0262bc5450f91315604b8093044e0982629c3e918a30f342244c4f8f1e1a92626c6010afd2136231867a878b0154431884d11560f12625c331046b08d40924c4987a626e2623c567188b18045c74c438c2615a2620c601105d30fe17a8320987b1cbc4174c3b87a60c82551c94512062a8a61cc2130d4d30de058856a986b0bd418d4c338e76119c33d4c3188ca15aa617c05712060c6c19182f701b930b63988c2b8dba19ea0e1c1c30176048a614c3b50611309e1f4834a908f23d442341a18efe26f20a9c1c701e2054c31e83ed034130964ca8c2387de26f2610c1c710d721ac0394c1f8c7626f260ec34d0661306e1b0833098330a1c1408420982f0fb4079832e97f72fec4d84c1583820fb420f4c13817e15aa608c9b10f1e26f2607c94111fe022407280e91561303610386a49817077c397867c98132bf44c84c07901e26c2602c73117e5300e31d85869803180c2b34bff8df21af2564cac90cf5217642e805497fb07bc5894bfb901e26f25fcc097012a0d341aa8bf788860ffc4c84bf584d2089c4c84bf38dc62faa564c45509a921164228ac897e312242c34bef817e15a25f6c0bf06112fae232867a96ab15745aa48c991e623225f4c4fd08f92f9e2ac85f896a320ec5f28b390ed62d425f2c82b105218a45be40ab815604325f1c37d17c3089c1344b3987c22ce25efc5070a061a525eec50908ed2f5e284847c97a72f4c3b7877117ad2f6e337869897b32f4c3b6876b17af2b5c0348bd587c220aa5e9c82710520f7c56b4bd186d200dc0944bcf834a06c42244ad78c4a2b5a5e6c52d0a421fba5e5c3dd06392f2624d86bc969b175c5a64bc78dea1afa5b6c1890a1a2db25e2c2e908892cde4888355166d2f0e5df891c9783170c2b548f991f200440074bbf8b662d3a5dec6310ccd2eee23f86c69773081c1964bb7853601a25dac6e50cfd2ece41588290c4a2ae25d8c6730d792e86103834696c706e40a64b3b91fe004408a8ba101da244459d834d06da0dcc486891505e624f45b188091022203c49c892512620f4c0b08169063a2ae45cf80dc9677174449e8017002a2024408880f127224944988b3b0032005c1e98b4f123a187c417872f0eb61a0449443f980e60fe45d7c86f11d222ba5d6c2070d512eae1d8830c97370f941f18b9a97531b4c55e4ba78ce21ffa5d0c0e312422e841a6836106e6244448a880516ed2e8649080e30ba224f400c8017002a2044492855d061615ac4868ba112392e961c18ba383f621ca5d0c8f90022204449282f5001e03440b480ae973f187c4174b9d83f61bf433887530d2d2cfe1c18b3e97371dac0344b99839204a246cc8f311b121ce17a83c706352146039885110e51ef63de866a972f15143354b958ff61c9a5c9c1690bfd2e462a2862f0cd52e3e1e9882e971b05a41d74b8b879a20aa5c4c76700d12e1e15e83a6970b0d840944b838c7e20e25c0c4730d292dfe3b587f096fb1dac5b64b7b8f0a1a8a5bcc4890d4d2dde1ff8b5a96eb089c35f4b73893a1af25b8c2bf010d2dbe23f86a296db1db403446ab8f1e1aaa5b5c46f0aed2216479888496d30ec420d4b6785ea0ea25b2c1b508192d8e1ff8b611272202449e4b6185f20f341d44b5f87ba20aa5aec3d307512d6e17c834496b31b4c3524b5788ea01a25aac64f09ca17fa5a9c77100d12d463138826969f006400a856a969b155c2d34b4b85e61ffa5a4c62f0b492d1e179837706892d1659b890c968707ec18d4b418d9a2cc259fc2e908992cf600b801506192cee185890c96730f7c0344b37802e00541854b35870607ec1314b3392522cc600c80170cfd2cbe24386a2965b0bec0074b2b91de226a594c49d162d2c9e23984da964b1d6c4144b238922161c28f86a2964311fc2c34b1f893a1b0a58ec86d163723bc4614b198c8612442c34b178aae17542d34b1587ba1132589c4650cfd2c463a2874700a92c1e27f8b06961f1a6434b850b0ed201a2586c6990d2e142c23b4b0b8a620b0c0434b098a020a4c0344b078a02209a582c7fd073a17e2581cad90bf12c0613a83aa95ff2aec1d44afd81e603c45584afb8efa1f0257cc0b10ad12bde0ef830695eb077c34d4af381620c2a578c3a9036a17e2577c00f15db05a42fc4aeb88060ea2574c6df0cf52b9e076832e95cb084c1964ae38a1a1c92570c0af001d2b7e56983a895bb19cc3ff4adb817215a2562c00903e22b1256cc561001d2b5e311806895ab0f5c55c4ad385fa003a568c7270e5a0a7c2808068959f058c007486b90d62b3602a88499092217a565c77d0d492b264218008958f0024562c055108623cc42e4ac38dba19f2560c86911e6233255fc50109d12af624486a2957705a40074ab98ec61d840344ab785ea0f1c1d44ab58ff61fdc5524ab3893a1682558c21904362abe0048073108e23d44354aad90d601ca555c47f0d4d2aa62af800e954f04142d34aa5844e1b0a551c2f7001d2a8606b857c953f07ec34c4a9d94061b4c5034a9b941a0dc44ee4a99949e1b4c5294a978b72173451c4a95952a28341b389f4952b0d541ad89f695272a4c53986d314ed2a4e36686dd14fd2a462e185b91491) (q (ReplayFast.packedGroup 6 0x251457f46b7937a2c544ca83ef193e187c4ce85c3135a250404488ff0c021ada58ac9bd193e187c4ce85c3135a250404488ff0c0220ec62986b7994e346c58a86c91072190431f86a30d4a15a42b3844f013a2ac209cc9a1165a32644da89bd193e26442ae85950d6e16842d580e302722c5441d8cd113292c561978355162932361aa832e8d6f32644da86b7135a11fc64f861f133a170c03b80790c0232343bd87b50eaa32bc35185670d9a11544d486710d2932be4d6847f1a41323665786c9135a11fc4a280790d4e128c1098ce28d6f327c2ae8903128a1adc65a4b2d993e268464c89b50aba165466a85ab0b4a323459687ff0d6f1ab435b8cae991b251403c8c8d0bb2128a646cc99136a26b423f8c9f0c3e157403b80790bc613145968caf0ffe1dec3da8671191a1a8a66accd51341348636486a299a30d6c1974cb981c616aa64ccc9f1932187c66c4c99997216b43db8941012a024c044807711fe01e4300899d193234844c88d350fe61fdc4008599135a1ecc4de86d30f0a203c4d88cd11072190431f86a30d4a159c2b4844f01622ac404e80b5065e26141a6814499a3327c1f483ef132a314c1e6882119a134d664f855d0b2a01e402d8d3518c2324a69acd3d193e32646908d350ff615742ca807700ea240c4a2800f081a05a41e685ff0e460eb269ecc9f1a6a15742ca89bd0ff6240c4a2880f1362003c0b485ff1a771c8c1d74d2b8f0a1dfc4d68673136104e61f48991012e02541f78995079a110c09c8d2a9a6b327c2ae8903128a32d2690cc9f0aba165469a8d209a7302fc2b64d21935a1b4c4028903128a34844d6847f0d4634de3c289bc9a6b201464f855d0b2a01e402d8b2d19e21ffc2ff867309d134ce23284b0965b240c4a28b2c9a4334842d54d318ef61f02697c389088532e665c8cd899a31c942f883a8997332e464f855d0b2a26f466885a30b4a11fc4008d2e99a3240c4a28d2119a134be5bd89ac9a5b2be40a74cd1932226f448189451a5a0d8466889849a5b2644071832f13220fa41f78995079a3494695c075128a34a608680ab1a4f02a41d44d2581fe324a691c77d136132e63738cb913313486085800e956720045594d1f83de0c2a68ec0990126251403c84a709b1346e04c80970ef61e3c3f687551361329e04c809700ee01e46578ca70fe1314e04b809518a532b62db8cac9a33051c4c24cdb806e08fa64eccdb193a264265fc383197d345e01b84b49973026404986c90da632e426c4d158c6216e42c34b278132024c5934d139642134a688c5b70912343e2a284b09a1b171c2b34d0b8c62333a579caf30af934262ab85a09a0f19bc0fd86f30d3134162d68c769a071bcc34a4d01865e2bf41964b15962a263267fc86d00e533f6244858a99f71bbc34a4cf981c6051264fcc9f13492fd61ba8bf5131133de318858899eb15143364ab38aae2aca630c16918c133ce269899899e305a46494cef88aa159a676c0e3065d33ae4a2890315b133a639f867a99cf077c33e4ce593122f8c4d64ce38e022622670c2130661337e1f48cdd8762110a66dc09501260d341aa8361131a26142eb80d7029d16562ca8cd99372335e40489bc8b2b165403c80750c3e196266ac10b1925334e3be86a299a303fc0074ccf8a8a17343324ccd8e5e20a2570c0b115c1332e1c8831e99932a8c3ff4cc784fa0e9a662c105169933062e88c8a996f0e2c06b839095c311542be471f83de19f22cacc9915c22674317805b00ae26f4315855d0bd217ac2ca89b517f61d5404c8097196e1fb43bd871f19822652661c1ef0cfd330604b809518a620e238fc09701321d543f6877b10720fa41f7899105f220143ff871f075d32de65b87550c02251448187cf10761c944ca87fb001e170c645898501fe2be40574cb78eaa026404b8caf0ef61fc4411883b196e265265fc1fb04d532de41c83e907de264417c83a8995f026404b87ef10421faa2cac05b00ae18ac570855d137a180465b8991100a165465f8c068b2b26f4570805b00ae18ac2ae8601196e2644317899d195e26644d486dd101e26c440285950ce632f22cac805137a18bc04c809300b6240c4d687850d4a20e4351820708fa0fa423f84d305f216541a54cbf8ce232f617c87fe996f26f44ce862f196d32ee397867a997312744d64cb7995e170c40789b10b06250404485670cca14f465b89ad0f0a1b4c41c86a50d460ab41fb844f09262c7658e8072996f251448188010ce632d656987fe996702fc1854cb184261a92657c5c1195b15143324cab83de0c1a654c75b0e49329e3aa87b4994b04141bf814c9947172c5f74c9d812a024c1a6836d193932863398724993f20444de4b15812e02541a6835b162a265264ec985193704140a64c9980b6015c3164c97901226e2570cae1128a240c5694c9584321a92641c059120607fa570cc8300ea01e432a85eb0c5e18044ce89a10b5e251448185890ad2038c0588ae099272514481800e99230bcc33787fe991f05344c24c8d8d9a26a2645c1c90ccd322616a8240990f11fc2694c858c5e3202641c05b00ae179c31545b58b6a2fba640c5b30b1131fe071858898fb03b42c44c7b8bd2139a63cc2d50f8531de232856698eb1dec3514c7388fe1352638c7310cf931be3718b1298db11542b54c6b861a31a61d8882e98cf) (ReplayFast.packedGroup 6 0x97452b84cf1b352b062a38ac100e5133e526899d123e1e146b28207099e0b1c17184390f861cbc39f8db514a9133e526899d123e098c0ef867d0e621cfc5288a55079a367c22182f51afa081413c83aa84bb29344ce891f0e02294c52b87851aca2dec103847f04ba133c41e8d91079a1cbc6d782e31b6b20bc56b8db09b6725844ce8db31022021c3288a4a9b67193c6d8c811149536be13084431b3e35f417a83ab1b4b0a3c102425d94ae1c045298a4d12c2267448f880914aa0f345698d9f07520b1c16e825d0f861f1c39787310a6e29442698be91552169c2d187f3035e1c9429980869b471fd42d14d9f875235f42214d93949a3684524891f0bb200fc0a681cf1b3e368c52a8da51b26295a6cfc5d9007e05342208daf0e0209a4135820703be352423f8d9e9b5f176401f814d088204cc508840f133624745298a570f0a12a41188d910e821d0c6b28b7b040e086c23f826103be19fc22a844f08d2134c45c853711de1f1c45382d69b5b15742d24dab81460ea26d4c3b115ed2b7e693810d03562b7a6d3cd79079a111c69381a50219369652982e90e02111413583c7079208126d1c03f0bb225844ce891f079a111422382dd05c607440438069093215242698bd70a1620b2694c1a5087634a26d0ca571af20f346c28d2785fa349a6cfc4d71b3b115433f4d978f0a36426c9c7850e7e364633e87c30d4a077c1638d8f840e09826c2c9611b25360e2ae87fe9aff20345254b4388fe365a099c99d123e0be41be8d8f0fe6200c4028a4f1492295c09986c915321b3436b8d8505d2293451b8a910c762d0c0dc899d123e19ac29b8d7d07520f2c21d8d889afb068c0be81d296870ba401f81d104d62e240fc8d82867f30341a0413386fa04cc1a082071b1e20145248803149e36446c78803149e0df40998341040e295c4028a490fe60be44ce891f152235943528a530ef61e3c174870114a235dc31d82791afa06e433585370fde1fac21d8757075205f4034413386fa363c4028a491006293c3f980e3067e04cc3648a990d9a1b5c6c282e9149a28dc0dc8269168600fc01a89fb139216fc1b681268267363c19f837d133a36746cf8d7f14a60ba437e844b088a09a40d281870266074a6cfcd9d1b1e0cfc071837d14ae20145248803149e247c6bf8a5305d211141e383c91b3e28dc2de863b1ab9367e380820504c5367652b8d7f1b3735ec5294d7f9b1e295c4018a4f0f0a0df44028a49152218ec6bf4d9988aa365e29b84d29b2b1f0c0ef82c704c1363e1be8b771b1e2a4408285d11391363e6c78a4912c20df45bb810b1b27247c0074d8f9b1e295a6c8cb79146d363e1be8b771b1b038c6c5c63b0b1136265c487f096870df417c83c71685361e0ae83a89b0b293c4ce891f0d922a6436686d90dae29344f18a3705d2110c1e583c91712360e0348d8188e21a526bfc6a50b12081c07183409afb112c6bdc83b1af3202452a4d77875e0e9c0c08ad09aeb0ad415c844307962b426b9c3c7088535c6039886910a535be39787c897131da45c44d6d85ae01cc43488a29ad7124c6b4c8a3117f23cc45f4d67846619f26b2c7850d49358e11383429ac3019403187729abf17dc14f8181160e01a21a4c66f09361b0a1a0c3490fee0d025bac80316e93576244858c9ab703b42c64d598942148c29887ea9aaf18a431380689aab180c31a8cc09aa718e43358d518a26161a6a7c43508520d0a6a6c7330f81352e2d785669a931b343534d47880e04041a24b0d961a351601086989a87141c2a74b7180622dc26a0c01d004215f269fc5c118ed34f60d885aa90d323cc4344d35803a062c5be4b9b92562e6c5004d21803a00842bf4c1f937a230e64b826f935209bc4614c09937a1e7c60348c3993e04e430f899d0b062a4404c80930c02159c461845508ca177c4cc84d308fe307c2c348c38272327c30f899d0b062a44300856708aa119c232845f0ad2307c0588999022a26b44a08099012a024c04488ff0b0e1624332866708fe038c04e8513032a05bc26a8145092a1be41a688c11186262447a88ef10be21dc44580550186072c58ac1eb128b0ecc183426f8272327c30f899d0b062a444d48941011223fc30086cd128a177c08a826f0ace117c2b486a316461a9c2c58587055e2bf404e863d108701cc07a886f11d2220a137c13908fe327c30f85830c022a444a285dd0bbe26a44ce809901262c544ca856708aa119c26a8569137a02c44d4848f09220454366869f12820254049808911fe18ec2c486650cce038c04e81c1038e051413789b50e0a1e141c08c090d4909be2548941011223fc3db87010a8e262446688cf11e623d4421886910be21dc004807300aa030c10681e904de077258acc9f0c3e04e42c18601152225142ee85df0d3e267404c8095012626f431d85670b12115407184d50ad202c40a2837f0712264458a8704928b26a44a2899c9a37038c2c549458d3e160c04c8093128a01e42b3845508ca266425384d299e7115465a858699c705340a780a10225335610386a699a30b543e44cb58132024c23f848919e532be365867a994f0be41a54c9985aa107a629c6d1198504e609c8cd8956717545594b2d87d233b257fc78f19611ade068831c8273268464c89b500ee01d409c87f7100220144c88b15081a1adc4118c9f1206))) (q (ReplayFast.packedGroup 6 0x97451b85cd0a8a25844ce891f10022aec0dc844305ba0944363849f159f021c5698ace9577258448f866b0cda18bc31a860114962aec5814cc79012295a432c05511be2192567cacf07512e8e3038a4a8eef2e8c4fd425d84ba0e244e481331422295c3bb8ac981da18ec2df85888eef09741a6813314220e245648a571b26247c4b08a490eee293c37c849d155220046d082dd05c6093436187fb0ce6331a6d0c801133a11242678d7d0ff60eac35e86c3057a081c6d04cb999720cc23bbcac90eee294c6d3ca571022292c4ce891f17b235e23bbca490eee08c40998a11095209741c189fb1592295c6c9840f14ae2044525899d123e369c5268bd31af1369e6eb8a488eef09741c48ac914ae26743bd8da7149e127437c88010d8a1af46de824d0ff619cc3378a530fde1fa428384cf079a0f243bb4da78ef61e3c3c28a5114a60ba438087e90eaa35e2423c8470011133e26784489177237c45d4ac98266284412e83891392369c5644d9b8c0217da564c25d086a2b243fb83a914ae204452581691b092b265648a57149229344b0891f1022292c2ae8dc115a62e9a564c25d026628441c489c91b4e2b2412e813314220e0c4fd8435095208c45248801149e295c6e68d9b14ae29242078dd79336257c6df8aef1ad537365648a571002293c3c28d9a959309740998a11071227246d38ac89b8b0b5c424c05510922292564cac91b73294c6d9c83b1b7d2e565ca83a6970f01542348861117323bc45c4ac994922b2412e813314220e0c4fd84350952103c11889611336257c48f8a571b7a36fc4088a4b0aba2bbc5c38db31ad6293c24e8db90b5535ae6b2821b1ad52e1e5248dbd095208c44cd895f054635ac527849d044a1b0c36287fb170d35ae6b58b7a95df2044525855d12c2267448f873114a2371413d82791b662b5c5774dc595a60e9a6dec77b0f0a1dfc5278a51093a2ec256fc2a7054a0cb2564c25d069a04cc508838913922b242df80ed065e295c41a858895931c0452986f9149e097412c813314220e0c4fd8435087a0e24254840f046225844cd895f123e292452b883d1aca2dec3c2821b08fe2044525855d1ad62b246d98adf0b5536d613d83a69ad719f433d87c30f8207c422782d70a7a35aa564c99d123e1cbc398882f14a22b5c13d82a08d77364c52b425d8d76272412e81331b4e284235dc91f1b9a00fc0998a110d762e8c4fd86ff04ba160c4b0899d15220d5456482dd05c636d46de81d1039e01a404384710a92135423f8c0314ad36f62238dd51b770ec46c7c0b106112b262228da904d51aee6e68a4d04ba04cc50886bb139203b42df836115920ba45298dd1058e1f0c52b8589106e0cba45bc8f5116d2b260998a11088a112c1d883c70372363c4fd46bb9b7629346e68133007e36f416382e905ba294c6e88dc51bae1f2429b867d03be099c35d8ac89bb3115433d4dd792c219f40ef822f04cd3746397873f1b9329546e1c3cd105136ee0998a1104ba370c6e84d8f860e0cc46dd81df1b1d370e6e681331422097448f8dbd05d20b745298db51b86293c37c8a571b92203c2238dd514a20f1c1e5867301be0bf405387fe9b7b00fc6e6813314220974207899b12be11141d883c713f60d5418381df04d6098437c8701040e293c52983311aca0cb40798dbc9b9f028c0bf80de9b9b373c2208133142209746da8dcd1ba2375601f81449b9b373c21c8961123e37326e9c1b90885373e0998a1104ba373c6e8c9c91b4f03b46d34dcf84ba160c5488a570c76366c52b899d123e1edc407883d14a20f3422181b903a2199c55c8c409a5303b46944dcd95a636ac0074dcb81da306a6e4c961133a073c043849b101e294433987a90d79371e39f867c9b8b04cc508825d0e02294c37c8a4f1b87266c48e895f14ae2dec6b28491091e2bf46944dbb806a00fc4e480ed06c2049a6dccd27001d36d612e80e31b4f34a452b4d91851e0e9a694c5831522362a12ec1331422258448f8a4904ba293c24e86f910022aa4694866f17461b0c4fd8207044a0d546c84da18662038c6d985aa9b230cc40718db49a53247c4b08a4904ba293c24e8aa9100226746948a571b22169c2d585d91b420b746d94da1888a112c1e581a903a536465248d2912c2097452786f914ae04cc24e8d911b4d367e3bd877f1b4134a648f896114920974527849d1552200469482dd1b3e36d62d58db314ad36865d88a509b3f34a421c8a4904ba293c40086f9093a04cc508896101c636444e483611a4e04340d583a90ff61b0c10383309b23247c2ec803f09b2135c281847c9a53292412e8a4f0df212744b0899d123e295c6c88d291af220044ce83cd1b3e1fec3fe86c30b5608946d94d29923e26744b08a4904ba293c6c8813314ae35e41e68d290885364640086f9093a176401f826909b2089455485a70b42040c292808684bb29246d0825d1b22267448f8db9058e0ba4171843914a6295c3c287c30e5e36d46df4db98dfe2e8c4fd813314220d546dc8961133a247c6df83cd1b7537064078a509b7f35e452b4dbd8d4a2ebe3c3878900e62ebc1fd4dbb95a6367a6dcc5d9007e052c0a680b108820c2c0ef826a84bb09746c8ca571b2236de52982e91b5f11146c9c3cd1af136463c2880914aa0f3422282c7199a1f0a267cd7d075109766c98da11492) (q (ReplayFast.packedGroup 6 0x203c4088a51149619cc3d484e50e4a1cb455c83a315b218942fe4aa9833a0394558424d955209346d34d7b998e29544088bd91495338e3aa8828995307442264bb38a6614943f74acf8fd2149c3f84aa98266295c126899d123e2aa42118811149620244078a5517662942554ca4f14a62a6452b8785049a331c52a83cd04aa29346e8882910561dde4ce891f0f86203c1638a51089a062455c42558266295c4b0899d0802100c4368086849b295c6bd8133049a25844ce84010806021c1ff8a1107d2095437987770cde294c52b883d15522b3c24d8a370dce15146714acf97721b0a554c66f0ef61dfc6cf8a510a5232a212aca4d14a61b74099824d14ae25844ce84010806021c1f48acf146e17342a28aa919c609546cf4ce390221f044078a4b0e5e29445b9c4e50ce61ea43924255826625844ce84010806021c52b824d146e17345548433085a1dec3bf825514a22b4e33986c6955311fc24f8c03149109560998a57146e17341ff8a1112c226742008403010e09545548a490bba18ec6718c7d13912aa64b0891f15521dfc52888111062292c667864f09ca366a567c49b0df2367c41c880f0c76294452486730f522db2126c1330852295c4b0899d0802100c043824d149a21b64ce891f101e20244088a5114aa292c338875b09ca1cac417827915ad093652b8d7b04991aee2728534849b293c09983ff1422295c4b0899d0802100c043851107d2103c118899b12be294c1268a37099f1e1436685450f8e1f046b28839050a086c1a4c6411ad90936527813314ae294c3c283ff12c226742008403010e0fa44078839049a2944408862f0c76292c524855d0bb212645aa85ab01520432126c839102218bc31d8a4b149212642ae85a08267093451b8b73149e21b409986e71bba294a126ca571b26247c4ce896102661b244368d870d7636cc26782e914a61b74526866f04ae093417182dd06921fdc5698ddb07521dbc4158bd3030618aa1a4c349159e2c943d844cf9b0e21b46ee84cf14a537763cf8dbd9b82295a267c6bb133a04cc364886d12c2247c36e84ce9b671aec223844514ae04cc1748a530dba29346bc899d123e20a44158bd30ede06243154acf92c2267448f8ace8d771aec6d98dbc959f2b3c6edc66f15a6376c3af87170eba1ea46f083aa9bb719bc5698ddd17b52b3e3378245159e1b0a6dec13314a61b745268d870cde1b244b0899d123e295c41e8ad30eb637026c4c03f029d361e09986c9133a247c5278dbd1b0e0f2c1e4806915321b34174854d1b1229326c3cdbd149e21b409986c912c2267448f8a990d9a0ba4267ca4d088a0e2426787fb088a0e242248d7d07560af4569871716212b4e34a86971b0e11c40fc806890db04cc364886d15a628dc52b86e70dc6294c52682e90fd21d946bc4b738dae04ca569c6bb15a52db64008b7295a721b409986c912c2267448f8ddf05d20b741718a531bb62b4c1d386dd149a2db413e4de1810e05640344ddf90da25844ce891f088a0e2456984ce9bbb11c43ba4ddb953204ca6ebc71b0bf9361e5698d87001d1dde1a683550eed21b652b8d9314ae35ec6de8a5314ae21b46e04dcd90021ffa6e4c1f90d2d36f652b81331af62a625b6c66f15a60b8c16e8acf07522db4360875d049a01a40be844696db19cc34b82450d822b3e24d8ace95771d7439284fd0d2921b633987b7026625844ce891f107a1b74526875b105e2e5439284ff04f201a456981830751217e0d783a8826721b44ce891f0266294c1748cc714aa0f34224844b90522db4415425d8eae1d64034413384ba28dc2258389070627ec0998a11069a21b41188abb10bd36de55c88289b5f09e41d34abb84ba28dc22583891392174c52b886d133a247c3bd87850efe293c5288673198e29541e68abb04b6093435f87f7105220ac1d4818315712aee1e684490372151455d444b94ae21b42258db690d321a4039444b84ba28dc52b886d0a8a112c3e382c71b5d112e12e8a370b9a151452b886d133a247c3bd87850efe293c528867308960b1c17187c90e5e1c944048a55079a20b4223818909fe2b5c315444b889606e455d4b11852609f242fc9c9081e266c48e85450f821f1c397828515be0b5c45288f510be372444d8b109b73142434d4da18a6e19aa436c86d1b7135d6350832c9a5306e4336446d896e12e4227846c96070ac4157832c90db04cc5088b030712272452b886d1a522922577c63b18f921b652b825d146e2c0c1c489c9026628441c189fb086a10f4436489b81760efc184486d8ba61edc4ce891f107a151443688110f82292c3978aef149a20bc56b81f9054209e46e0486d8a8a0d344cd895f0ef61e343c2878b0efe293c52888010ce62aec0df807310da23bc44d8d750d7e1af4103847f0662046c25b4d75949e0d34118895f04a61bcc3638a4d08fe12dc08d811f06620c2c0f4821e9607295c12e8a37160629242de87b7107a151431d83cd1b412c0e52b8b0304ba28dc6638a55079a17342a28dbd12c2267448f877b0f0a1dfc5278a51100219cc35e8abb0d7e127c0dc8d75159d2c0e12e8a3714ae331c52a83cd0b9a15145818dbd8f821f1c39782c7088606e4620866c9607097451b85cd0a8a0f345818a490c763686667866b0c0206e422182c7187a1f22581c785149e1dfc52886730ef6) (ReplayFast.packedGroup 6 0x2a247188a349c6b151425b4e33812202343354e319c5618a43138e2f95722ce441449a5934a00344694e2d88d6002445e4e2b904e20ac1f08ab89c53220467f4e2783963896427888c8a3300ac28c84950012231a711c60f1c43119c2b34e1f949618c45244e1d9c3a0dc41b389da9c3b277c1b589f69c37386c1af836b13e9386e4ed835513b9385e70b8e198c6a18ec52c4e1794ca18c45384e1584ee1ca2709c5250a5e1362708c5430a7a21aa707c80b14bd383640588f49c1703641ed831c9c1338244ee8375138538261b0835f137d381e1ba8037048538163038a709c0701e403a86589c0329ec37289f29bff06a40e94dfd971201a423a869a9bf709743924df98dea1af232ac07b00fe19526fbc033005e169a6fac1b3022137be6f78df395121ce453d4df1901e286a6f7c67b14f537b639c867a9bd719ec4714de9810219626a2c01f1a89379e4f98a83187228826f2c0810cb5195e00f801d063d194e32b80830ca5378e03f807b0cb537863e787d70e49377e0d9810e9bbb17342e889c69bb711bc2694dd184020c8a022c0930089373e4e680ed142936ce2be818d0aed25c617b855b0ffd16562ca861d12e1369e14687269b4b16e42e889ca9b3f16e44a44d9b8c0e234a5b0c6bf0d8e131438549818b7227f24bec01f003a0c8a4bcc03300621b1a4bac72712b21a6a4b8c5e90c422594034496d863e0c7414d820092d311e42bb49658e4a0a4c396495d83920dbc2104959851e07fa4a8c1ed0cf916c62d88bf0929b1b2c5bd400f926e003a4a4c92312a1250e48b894c9277244c4a449279276250a47bc93f11ed23d649988f491e7246c47948f1921e23c2477c90711dd23a649788e891c724ac47148df9216237a469c92711a525561ff8b60810f240c04348b3920222ca016c01b0059008e47d802291fb007c6d2404580360112020c01b0081010e00d80428077022c01d4039811600e201ec08b007900ee012803a8073009401c403d804a00f2043c8fd010d00360068086801f25e4007495192ca003a4a6c959001d25264aa800e928725f400748f79302003a47ac975001d23ce4ae800e91e3254400748ef9292003a474c971001d238e4b6800e91bf253400748d392d2003a459c943001d01f603e800e80f701ec00740338066003a018c031001d00b6016800e8047008c007407f80fe003a017c02f001d01564598054801322cc004485b9166216a039c8df00e5218e4748862909f23a442748c591d2231242cc8e910b1212e477884a912723bc449488191de220243cc8ef10f1215e4778856919723d447148a191ea234a44fc8f51195225e47a88a0912323d4448487791ea21da40ac8f3102921f6479889e90e323cc44b486f91e621f240ac8f11029219e47b881480e721c4039486390de01ca02ac86700a921864308054909f218c02a4009909e0022425c84b00112ebe3c28bae9abb16f46ae4beb8d9e2faa57ec02715f92ac60148ab0889702542254d5980663562630c56118c12f6641d8bd8957719c455d4b9b8eca2e6a0e1c3650385364e3be8ba89afb1b2c6b2486d900621b26b1c8031ac5351e1bf8d4696bb0bd45ae4c91900632426bdc6d10e3d03de01380f685b3023c16c41cb811a072a062c01501890b5e04782d683e7005c0f941f5802e07d207cc02701f103d601380f4843f00a410f421d80520872110c0290441124e0158492892f00ac24b449580561252235c01908d511a600c84688077004c01d4039802600e22a3c0910a8d00f6009803c818700540614d438132350a5eec02117b92f5e0108bd6815700bc0554b2990022ca22a9c0990aa5129e01984a6894300cc25044a580661292251c033094511ee010847a808b00b40224555813215522a7c0990a9d154604c855081b7007406d40dd803a037206fc01d01bd0bb604b82ec85d7025c17542f1812e0bc20ebc09503ad01060168040808700b402141d3812a074a585c03316150436017810c821f00bc0874111805e0442115c0310455044e017811288ef008423b40e1803a0382177c09705dd075604a81d4845f00c4117422d806208b223ec02108f911e60108478840b007c1024201803e0802101c01f040507fe00f81fe9ad702546be4be9803a373a56cc4fd09d12aa60108be892c316fc63e486d85f2358a3bbc6710eba1a5a267c1c906ca106a126c06707cd04ce0998a57133a247c12684cf085a35ea267c24d05d2267448f8cc714aa108e41d8d9284ab00fc0a6424d849a04cc1ff8a1114ae25844ce84010806021c1f48255099e0d341c484231392331c52a88290e5e1ddc4008ae714911dde5298511133624744af8a4f153221b43c28a4d0cf62dec6b28839065e113c55444cf84aa04cc52b8961133a10042018087198e29541e6882b10522b643978a53149e2a643c2877684ab04cc52b8961133a10042018087107a2b64099883d0852294c12687f50fe60ffc5088a5712c226742008403010e14441f4840f0462266c4af8a4f100e2a6412a87850b0629342678d9f13f635ac407872f1022366c5288a4b04f213943954d9f92c2267409984010806021c52b842d049a1fd443981f71b37267448f880f1022294452584e515ae193c2fb4d93879a112c2264d87893e1b1a126c24d0266295c4b0899d0802100c0438cc714aa2b664b0899d123e)))) (q (q (ReplayFast.packedGroup 6 0x2c1b38bed120e404c80ac2f91275404e00e801b07de0cbc20d901181c6403e0dc8144a01b1ff4010801d001615fc30f863511a5402e485900985d209aa803cc81124540163fb87fb0d7a1b0c3d3822aa007017c00d801f04ce09ac15a82eea003020c2514fff8f0a1f0a767c01d00363b3a7fec14f029606940ea4ffb8eaa1c927fcc93b05e6243a7fbc21311bd3fd629685fe9fe71cfc0074ff195b607c40f48fef81823fb6233845f158d3fae34d892a9fd316bc63e4fe38ffa07540d18fe30bf13f9e29585fc9fcb0bd44874fe3835207521dcc74b0772207a7f0c1f10cf93f7e3af875d00d1105e16482b11d36105c0ef8fdd87620c8236dc6db0d4d3f6e29184a69fb3123c2488aae9faf0f8c1f28068976f20a44138697031e2eda7eac3d507ae355c034850b104d3f4e058857a85570a4c1d6427187520a441d741db8556076c1384fd196ce0eb415d8b109f9f07ec34b4fcd85aa1ba43e34fb19f6219ea7e5c32f1f7e0fb44344fc986f63692562c1e9158939c63398e709f8f00ac5668fc09f8b0e144394fc3835604327e0c51b033e2ab27dfc32f055a0cc27dec0b306113eee22c8ac696af15ec2be818f16ad3ee637f803f09ad3ede3cf86be9f6b0dac6554fb3803a00842c04fb188aa15da7d7c47519f53eb6048808b0972265a7d5c765104d3ea60f786e50cf93e9e05080da9f4b13dc33f4fa38ba639f27d0c6dd13d13e7e05f81229f3b02fc0924f9b8172212a7ccc73f0f913e5e25f84789f2b07bc6384f9388aa30da7c8c025005225ac7c7c1ef047d3e36048808f0f8d2d4e3b78b529f173a740f789a69f1319c43ad801f00421a6a7c3c5570af53e1601580270b153e0e02a88d09e1b19bc7864f8188c2182e30585669eff02fc68f4e698b9e39a27bec2d10f913dee2d785869ef318046344f7786de3dd60e4841e9ee715742ec8e5a9ee31d0c3e14f6f841a1a92794cf290e4d3db62bb8f6b89fa11e27b4c5f91e2a15fa774c6f11dd13d9e42b88609ecb19940cc866c9b7319c46dc8f609ec7150c27b87c09d2b077c74a4f618ce21a6c34b8f5f8df611da7aec1c702ee199a7adc4810b0d3d662398f529eaf0c2423a8f55816215fa7a9c5570baa15da7a8cbe70bfa14ac2744f4f813a03da7a6c66f0e113d2e2eb857a9e93156430f857a9e8f16e42c44f4589fa17f27a1c36917d93d062ab85591c2d3cfe239857c9e7b39744cf4f3b8122384279cce331e3a19aa79bc14b029a06140ea4f3585f6250a5b1c66b01c62d8a799c32f143d3cc61d883089e5f14a42744f1f9e3e17da796c7530d293cae34d89590e553ca64ac86969e4f158417d87fe998b20146624f258dde19bc3b286969c4b199c33281950396150c7124cad8b6e151465681730cd53c8e2a087350f813c861d88c3c9777081c5dd4f1f835e17f278ec1cb10c6223278dc66b09e2199a78cc4f50cc93c5e11486c69e2b05fc05180da9e2717542d24e69806e12dc73484b89e2300ac0128e3512b53c3e506883b14393c363788b6c9e171d6c4174f099cde2ab2783c47f096d3c160f0830a9e071d6c34d4f01812202343364eff8aba396a77ec78d1c7d3bee29d8485096d3be63a589509def13cc4354ef58bb63b32779c4fb0a9d3bc60e4841a9ddf263400688f09ddb39643524eeb8b7229925d1c61117453ba63378b809dcf06240a74ee5820a20141a24ee3949e1e145294ee18336065c0934edf833e18e45564edd8da219fa76dc84f11a93b6604e85889daf222455681cb1dab14ec3354ed3911a072a009c01500262cec0924ed188e61a7272ec8051cb93b3e082814a9d9b11cc2bb4ecb8396354a764c51d0b0d3ad64348eb515593b1e233886a9d8b281c3c28a029d8728143bf8a069d8320ac414877115ad3afe2e18869155a39bc2b4856708ce117c42e80b7108d3af623284b49d771bd45b64eb983da3ade2e18869155a39bc2b480bd016a3ad642e845b108d3ace7378ca29d6319c434b4eaf818202e442e8861108a215c756c20d1d5700ec11f4ea98c0233ba753c2fb11ed3a9640181051d413a8e402855d1d3e16ac3278e829d43176424e85a69d3f127c7414e9d8116023c1214e9b85520abc11e4e978b863a5a74cc869155a217473784670ad93a5e4348cff155a2174737845b15b6212a22dc45b0acd38a61978b031c5203da72dc8051cb53a5622a869a9d2711943414e918f0a28b2747c92b0eb61d94499877f126d3a3653b877f14e93a2e517877f14613a260e0841a9d0f03041844e8583521122741c00d00613a0647587b70f3139fe338875f0d3539f601b84b89cf719bc37786969cf31d042a187c09cef1d6c6034e7583de1a0a717c05511ae186a6afc82b104e357c2fc4e2b9c56188c3128e2e9ce714ac56c4e718f3e1af2737c6130c1e2b32736c6031945394e3078e529cd71d3c02a88e69cd3113c24b4aa7900a2a9a733c5451ccb1dfc3e04e63935625bc4354e6183de2b8272fc1c9024d2b8633f8ae1061539762ab85d71cb704142d24e59842208345574e5790d222d272ac6051ca714fc3324e5183be1a725efcbdf0a9d393e16a84189c9b04141a24221848609040ec82209c9722fc45a4e49950a15145204e4798fa2872722c6e91c870b5462b4e418a46153a71fc2cb0f8d38f63fd83449c770ec41834e3989f2217271bc93f137a) (q (ReplayFast.packedGroup 6 0x209c1e68c7b122e1c941f7877b107131ee0308c7aa0a305144834c7b8a5631ea628cc51209135163fe800b205a199c30086131a89413e1d98fe4a09b0b3458187c2a0971ff400586010c063512824c00b208f40cc493430f80160c3c80a503d9a16248a80fc00b0ffa008400e85ad0b96407a67accf5123540de111840506810c3e187843f86aa3f92187c7fd001640dc07880e51292241c1878d850bae3502187d03701ca241c04e80e3087e0c3a81dc811127d0c3e005805d003a006c81685690c02180c30888d3124e20ac1d883cd06123f8c487830f028940de00587fd205a10fc1978331207640f447990371b0a35042ea90459246410e2c490418c7624fa81bc43f205a0cbc81b800b0c021844493882b079a40fa81ec00b066a003c8168545207a247c2328d0d0ad6180430880b9124e243c5af903fa072245a81ed02d0ffa008400e857f0c02199441a893ea077002c19a800f0ff6008400f892b0d323fdc48d85450ff6008400f892b0d361cbc0059025066a003c3e08833127d3fde00586f10dfe3fdc474503987de24fa812c00b066a003c3fd86c90dba409281bcadb1fc910fe21f893ea063241c2eb89489ec32b340ce8aac887f0cd441e8841079a10fc1a6835512fa243a21fc335108220f4816800b001e1ff4010801d1ec236146a0857f201a180466788f30baa10fc2c489229ec340b40058335107a21041e690310ad615a4300860311a63d844958f0b17a140c605c80b52043243c4838ff9870a25f27b0c677066a018402f883d10820f34300882f0ee6002c3fe84650aca23cc21f809f065e05441f485fd0e360eaa21fc01d0036002c07180f101ca252448385d9028e10fc0a543358016017400e801b066a24fc81989271076245c8168ff92042247c81b903112560be448983ef065e038c7b0903b207203c404e80e5129215ac2b4890708ca180c47988d30bb23f8c0a3503b927e0cd40059033124e20ec48b82f912260fbc7fc832d040e1fdc3fd801b003e082c10c890b125e1bdc13287d50d7d3d86818892b2042247c00583352066249c816883b122e3fe4480801108be159c7b088a505ea39bc4a288f0a07323ec008884b114e3d82818c00b2066249c3fd8021003e40c27b0d0372042002c19a9033124e20ec48b8ff9127e1edc030801f101e23d43aa8f6105ea0be4417892b11e2244c1d883ef065a0c1c20c81f104662b7c16c5037a042247c00583352066249c816883b122e3fe43fd890111f60084008801f0c02208434d892b05ea23c456d85690ace0304233845f206e212c430894583e2251281bc00b0ff6008400f9033124e0cd4410869b1256408448f8601205a20ec48b8ff90ace1194479893f101e23d417c891307de0cb410387f704160864485892f0e023eda810c00b206640844934ff980160d9c1ad8ff8a067202449f502d80161ff4010801d0b5a170c80fc57d1b09407613d87269fd7002c30086111a8b34846c247cd901a234a19ac93f0ff6008400f901d0f9a0d3481689171fd6351419a82f912260fbc19682f512263fac81689170f9a0d34005838b203e096c38086f7123e246c47485c708ca19ec39787ed0a6e12c43509032866b002c80a800b0fee3fac3fd87cd205a245c19a86bf11d20d3400d801f07de203c19688f50426242c13282c708320ec481b838711e20edc6718926a06f0c9417a838c823b06e4071801d003616b408e8147120d0cd61a68207066a40da6a2c7f70ff61b246a2892b0d9a1b94497890b0d7e2dd41039037922640d61f7832c9fd740b448b800b127e1dec3e6834d05f2244c8198809124e2f443bd800b0ff6008400f879f11d21a8c3aa86cd1fd540ce23f800b0fee1ff41f7832f1072038c31785850b562522818c7650d3540b6816893ea05f1594185502d8016203c40488f5124e1d546e1502b8f3e3aea814c30b0cf215b2813c1c50cd940966a2892aa047065c43547cd801624fc802800b0f9a3614810c93f004200743fe90130afd407e0058021003a1ff42bf8809124e404e30f900b9022234a3ecc81311a51f3649f800b05ea23c43e6835520291f36005901320161fec00d801f0f9a1f6437e82e90e021bdc4958261123623a41038465189e1a9433d88f50ef61cbc39382b905f208ba3ecc00b05ea23c43fd8021003e237c3ec83b1060e07bc80ec92b0d361d4c5e8c80f12651f6600582f511e2404c3e688df0fb211340dc901d11de02fc2e58bd1061623cc0f786fb12554076809800b05ea23c43e688df0fb2111422681a707d2158c3fb87fb003a006c17c8401122608ac043832d04260cbc49780e30dea1e940a586c7093e17723ecc00b0ff6008400f87d90d3624ac0f78307076220a4802c809124d1f3600582f511e2404c80587fb1a8a24ac80488df03de0c1c18583b1017e241c80e82c705c208f4103800b11be158c3fb87fd0ff6017c02e806105f2244c109892f200a1afc3cf85310f9a204413e808709d220a446990190c5a17da80ec00b2012237c3fb87fb088a11341f481cf05f21004489808704560cb4109892f0f4a1afa804c01b003e4022805c7fb0036007c3648d4512561b94805501380160bd4478891720260ec41db892710521d54499880f127d406e24e892ea03306d40d783aaa027002c17a88f1122e404c49f501780ba007400d8ffca027) (ReplayFast.packedGroup 6 0x6e409a866d0a6e1514479849909a51666005805d079a083c1d481ab02d6157400e801b029e17642cc8ba70ffe19cc381500d8aae35027f5c00b0c223fac2ac8d84a00f09ec0434ff989221a8a7f1c0f30b110f0642788ab07813a3e2d585d5094538d640589329a8b2f6c4974c7b8dc23e52633c3cd074d3146107801d003e25f61ee8320887f0f1c1d3433581c60414803420f8016083c80a430f86da2fb2107c00b087e31ec19787f718a23f8c07187fd1a8a25242d5893f061e06542d285ad08fe25f41969025066a003c5c1820f022a046c7478785125e127471a891a861f3144005843f18f60cbc07187f70ffa35144a485a50b5a0cd40078ff9120e176448d8b830a8a319c1874b838f162e0a7fcc11518a2002c21f8c7b065e038c3fb87fd1a8a25242d285ad0b56412419a800f1d1e1e14497849d1236178c2a2900d0cd53a3e005843f18f60cbc0718c510ffa1fdc6a289490b5611fc2d29049204a20e480686a32036178a187cc51001610fc63d832f01c61fdc3fe8d45129216941879025066a003c48088fb120e03dc71485d91106246c431854515be1f1a6a2c97d00163f8c21f8c7b065e038c1968335001e160c07980ed127e3a3c1078d9f1a89083e483800b1286240447d801d003606e478e8145041e0e244854e8f8f16192441c4d4580163f8c4a19049079a10fc63d832f01da241c7fc893f11e203cc4be90250ffa240447d801119ea1804690882f123e1cbc6a98e8f0c7619ec33e88390aca07c45818e9899eb24fc31d866692fb25f40b8817902ea351448f8cf51246407e2d9856899eb002c21f8c5118f60cbc4be817102f205d46a2901f01c60cd400787f70ffa16942ec85ad19e9407e005891f11de407c2b4497da092002c7f18943079a10fc63d832f01c60cb462887f70ffa40f46a2891f20420c24487897d07060e1446f88ef042624bc07689490b56407c094849d006e246a810c0c1017a40826a2c00b20920cd400787fd004200746a0857f0c3e16b430088d31a8a19b4318854512921754479503d801610fc63d832f20920cd400787fd0042007408e817302de15a46c28d410afe187c46981c5120e176c2eb903d1235412e65188f0a06313bc2788566a05b40b420d817302de15a2816c1791fcb05d42b44fe3a09e103c005843f18f60cbc071832d18a20cd400787f70ffa23ec0088fe30a8a23cc8168fe51e7603cc0748949120e17642d24fe598f610fc0e3841b076a3f92816c20700be006c00f82a3041e086c177890b125e1be41324fe398f6002c21f9049204a0cd400790550c023f8c3e48f2108313f8e02e90550c02103c005904b11a63f8c21f9031123e2404008904f1cde21fc8168c7b065a081c19780e3061e0cd400788fb003a006c00f82c715be0b54485826520ae19ac0e081c9155a241c07b81470b06161c2ee84910df224ba82bd0550c02002c21f9031123e2404008904f1cde31ec1979049204a0cd400788fb033a197c556841b0a3e0ec461e87c0a0ab002c21f9031123e40b48278c7b065e038c196830f204a0cd400787fb120223ec010801d0036004400f866d0cca06e40cc81c9038e241c0a2905715be0b5420a890b070e23c418381d91d6a147c31c87c101ee1cbc82a887ea0af002c21f9025066a003c3fd890111f60084008801f0f8e1f24581851f0e5e2ab482ac69b159a1d04495504f98f6002c21f8335001e0b4c8278418a06340b482487fd004200740058d410afe187c30088d30cda19940e48631206131ee63d893ea0a739bc7fbc0c10ad137fe0058dfe9d1f4124417872f0016409419a800f0ff6008400f892b1d1e1a6478587c1126615144798dff9fee1bc462788e898f7002c17a88f120920fbc4a183cd07ee0fd48128335001e1ff448088fb002220444198835101e234c47a8c7b1a4220bc785891f0e5e41544954c7b8016412419a800f120223ec300861f123e40b433286670ad2328c29e80c11e3931460059049066a003c3fd890111f618bc49f880f11ea31448168dff0c02208463d8665199e1c94395853d0ef614cc15e883910221ecc04383f507ee234c34f865119fe187c4918b1b123e161c6a5844f092937fe005893f20a60bd447883f707ea0cd4007880f11ea41246ff8943079a3c2c495882f0e5e1ff4690891f204a240447d80111066415633e87c103e207a429e8ebea0a7002c3178335001e10fc49f880f11ea41246ff8943079a3c2c495882f0e5e1ff4690891f0fee1fec1968839040e1dec3c28bf3125e23cc17a86bf0df223c47d488de9bff314419a840f10813146005862f066a003c21f893f101e23d4824830f204a1ff448088fb0022414c397875b12563144690882b123e0ec41e6891707de4134197832d1072106c33e867b0f1606540ec845f155d314600590490c5e0cd4007843f127e203c47a90530eb624ac3979025120223ec008860118a2245c1f7904d10220cbc1968dff107131468299049104a1804005862f066a003c21f893f101e23d43ad892b0e5e409448088fb00223144197832d107220443c68dff8f1619f446981d905ea187c478891f205a199c0f881951d7d314649f8833001624fc17a88f107d2412419a800f101e23d4829875b12561cbc812805d0f860b1c7d4844518a2242c1c48dfea0a7002c317893f101e23d482487fb1052))) (q (q (ReplayFast.packedGroup 6 0x419e83481a71136241c00d801d0362051c8338144a0d310bc08e889b120e017400e801b00160754089840d028e051415b82bf20cf4194259c91b085e245c489893f07de047425950658b5a0474491893f0c7610bc48b891307de0d3c17f801b0016007c1c582650df223a441c832d0d42161a259c4b30bb9418e16a90618a8a1f1a441c9131136241c2178917069e017400e801b065e038c4418146a07f0ecc1838b698502106204fc0b9013d12ce489842f122e0d3c44d890705fe017400e801b065e038c42c84b304620e2c0a28883837207540d3887b83462da242cc3b5038e106a259c11d1246244c2178917069e16e419780f1065a158c60b890111f6004400584b3076e0ecc493905511a618c472a8587159a21842428481155a085442544b3823a248c489842f122e0d3c2dc832f01e20cb460b889b120223ec184841904722b7c062887510f621a442c80391df50476489800b1136241c21789171106231448f84b30346059c46986032072226c483903f085e220c08188c5123e16b44898917069e2b6c17f801d003605141c582311d0e176448d81930b060cbc08e832c896710bc48b8913069e226c48388830206231448f800b207e16b474385d91236064c2c182ff003a006c83083e9036a069c197832d127e05141c588110462234c2ae85f90c022b6c08ec11d076612ca830c42f122e244c10783a9076240e4217889b120e220c462891f122e244c1a7830901720c1c0c98583120200445b4832f083206e407b8281023a39bc43f4b69885e245c489834f041e2da281fc89b120e220c081842f003600740a381a3034e06e448b8913069e083c49f83ef16d32da41d44f098bae155c2be48839136241c0058883118a3612441cf09085e245c489893f07de01740ea85831136241c1a782ff003a006c2e18adb0ad20304197832d023a038c1d98147028a220c2ec838b082a246c11886670c8212ca784c93f085e245c48983ef00ba075444d8907069e007400d903f001640cc493842f122e244c49f83ef00ba075444d8907069e0bfc48088fb003a006c00885ad0bb2246c19780e3028a0e2c83088390c82197c31f841b083e0ecc56f8f08a0c3244c217891707de0d3c19682070c02002c40788f50b06006c00f883120c641840e0841b083e19ac1d882c70a8a20ac41782650fae24da831c77b17061e5449b892f100219cc37b86bea0c310bc48b8913069e2c0c1f7889b120223ec0088e29155a02e473783b30611417e13d83aea01b167426948c58bae4032441c5831136241c489842f122e0d3c17f8901003a006c00885c3065e0cb420f80e30382051c0a285d90716246c11884b3000602e456d856b0616183c2328861112607d2259c90111f6004407b887f110639bc5668859118a14fc729846108b600e442384b30432146c24b505d8a361a8a08ec42f122e244c1a7841b038210642c1889b120e0bfc00e801b01c604740a381450bb2175c1c5891b123e08c456d80f710fe0c1c19688910502076463b81f4a07f33b40a35007869e33b27f5c2c30819305e1a78c169d0f0ed47434239858e081c00d801f0d9208e4132890a8c93192424285869b371804690489b8016244c17f842f022a0e3448b834f0036007c2e881c91136249c6ff832d083e081c163826111be08dc09480bf1b0a41546cd88d30c023e966608ef78c6a24fa6ffc913085e40fa6cdc00b20aa348446985571246351631889609137002c489842f122e07241a782ff041e240447d805f00ba004440b83b711360f9c18384cf18320fa41f583ed074e0ea46a286151b362b340b38aad200e38326a2c1c90ba2240447d80111982207c33685151ded31460058feb1b3524ce39f881e885f24fc005842f121e314480247398e7237aa217c913127e002c21790050016237c7d2892b0042007c49986c90db23512499c00b11be3e9449583cd20ba37fc41d89329bff24ac3ad8bd09267008400f869d0d3619c433789331bfe1c2282ec92b164a2f427d2c80903de1b941aa8fa906160c1c0ba840f1202004414583c3115a3e94432442f927e202421750078a22401a82dc2b904f941661fb80e9065d415e23184f109612e46010801f0dfa1a72217c913127e002c493842f172223ba805c0bf0b96318a5c8c00b124e103c5c88d8520164156010801d209f187c812c5590afd2e461aa8b90a04319b4094854500792e4605f8bed06160a1c35ac0bf0b9624040088ca30ad605e427a85998786213c455442f80160e24810800f127e0f344898355041e240402f805d003a006c008801f0b3205140a581b9039e16b435a82c7085e0b7422083a9074e09f40438b2502d61444272892b0dba2e44133902511d21c0c3c28d7d0d461764491863b091e40f657e8588a04b1be433987a912361c942a28d6e97230b1c010801b0016094411786730f521c9439787c90a6e1514479849b09a91ad60059021001e0f34489820f00be017400d8061003e09841358207065a0fa41d483a702d60ae413e8087045e139437c87a90d6a246c2aa8b910a6940861e6801b003e0ba48048bc504c21bdc200822e978b20ec5e2459987120f344898355041e017c02e80210036002c00f80e3065e0cc41f4820707520e9c133826103560acc174811302d609f4043800f0aba193c27285f70c02187c48f85c30b32) (ReplayFast.packedGroup 6 0x17c00d801f1e0533560e488fb0022133c20f83b3059a3cea655c01d003618ec5f78d8b0cce4044483433d80160cf44778917066a04741078021003a006c0e48cab19aa248c819892720aa234c3188cc10b0e19ac300847f0a6e15fc7d987f50bc20d1426a83e908360ec4417882b0fae210266ac00b1f1223c408e820f100a0d141f48cd5124e33d61db84ce99ab155c00590551a42234c3008ef7191532ae0058f89067a12cc4a4855711de245c0e49033124e415469088d30c023bdc33344b381c6002c107805f00ba160c08781b1035633dc469905507ce0ea219ec89b1256002c7c488f1122e0cd408e820f003a006c259892f1006405c2eb8923026a05140718cf711a6415449383b7067a358c441433d913624ac19a811d0036002c00f83e9067a10641638261110732ac46f4135823a083c02e813503aa069c1a244b380ba007400d8ffd113624ac00e801b0bb6175c48d89230912352410384b3023a017409a81d5034e0d0219ac00b069a3e24478833506ce245a19ac00b11060cd44744883869a002c7c488f106d6242c08e820f07fe358a19ac00b066a36141a68f8911e20db4483836b1216226c495801b003e1b3467a85db0bae335448d892305d212244414cf580160cd46c2834d1f1223c41b68907023a007400d814f1d9e3ecc0dc89230c0233d266ac89b12561b3434f801b003e176c2eb891b0e06248c2448cd504cd3e26107865699fb0474107834501c6041467e89229df718442b34e398f421c9219ac34d041e007400f8efb1c72241c1a6811d041e0074005801f1f120c64478836b12160ffc00590470016083c08e8d6311d22f14007900f020a0cd4820d0411245403e44d892b023a0d047cfc2071afa24fa7c4c00b20660f344934e39869a083c00e800b003e0dcc1b68e391285107608e801d00360fa419e900f0839244e08e8803041e0d1c36380e308fe127c4894f03844e358c6b382609df7245c1b38e93863e243a71cc90f078e0c6271ac5f71bff14cc3924d67856e0bba682c3ff023933e61bf887a99970afc1164b9b83923e7a5c8c11d1006083c363834b08fe166c07189138b16248a481c863115e0ff244dc93f0016203c40488f51f12249a441ccd504c121ee0828b76896733e42c5442f855a0a9420c42398ce23c0a08ec20f12060074005801f023a243c8328937047224ac190842f12162e445cd87531c6a249a217c00b085e23a46ff891311062b92217c2391256419449b8021003e1bbc5ed42398016419449b8dff1226220c08e890f085e245c00d801f20d2106420d82c71a0a23cc259892304721c04749826b040e0e1c44d4239885e245c4418dff001621ec2d690690836341447984b31246106411c8285120223ec00888df19960b2448f8d67038238e467f88610c7213cc27c86649c73002c489887b0b5a220c21789171bfe41a420d823908320a1468288f31df612cc49188df0592332c48f8d671c721b9408e88fb0022215c43c803b018615ac33c845f047e082c4254e399bfe244c43d85ad110610bc48b890111f6004407681bd12c20ccc2c5851b041621a471c8eb4896721ec2178917001617642594efb9bfe244c005887b11060cbc07280f1120e17644a44d6790f616b44418dff085e40b448b4239801634144798883085e245c6ff906908320b1c832893720d6081c11c8e931ace237a665c87b023a243c217820f003a007c2ed8cca9d27006c00f870104c93416371906d1d26213468248a79656229a749d06920da1b8c441842f122e37fc20c82810cf93416441842f122e37fc834841920da41ac15286e30836419448080111a0a05cc56688a51df60b6448f82331d2541b64418dff12260cb4480906d09f20044441842f122e37fc43d85ad20d21064142841b02e62b3445286e320ca0a9477d82d9123e08dc2328663097141b6441842f122e37fc489800b10f616b48348419050a1b8c20d811d121e083c00e801f20d6341423184f3097208dc485831f070e23bc08d832e9a0b002c834906b0dc610bc48b88831bfe106c20c8d051df63612835c913110637fc1964efba0d610bc48b82a503823bea835c42f038e245a77dc20f003a007c08e890f063e419443d85ad085e240447d801110ba2b3443488a505b208c411b8391118a3bec4914d059a0a21ea834c11d121e083c00e801f1fb9419e33685150a8d419621789171bfe244c441811d121e007400d801f20ca0ec420c841b058e0b540dc81c91216241c1c3814504c2038c1038332a0cb0474487820f003a007c1905039841e007400f8c3a913723bc076833290f710bc48b8913207221ec441c42f122e0d6c489487b92260cbc071811d121e10bc48b820f003a006c005801f06420ec420d81b9028e12ce0e488ee823b0474489842f122e24fc1f78882823b0474833842f122e244c49f83ef1136241c1a7805d003a006c19780e3028a06e443d81d4823b16b408e8923127e18ec217891712260fbc1a782ff001641a41c58839065a203c3bd8587096623d423f86a120ca24bc12d906aa0d324fc217891712260fbc1a78bb8a0cf10bc48b8913127e0fbc1a78bb920d2069c44d8907003600740d881470b5a0514040842f122e04744918913127e0fbc31d834f00be002c83382eb04b620e41968587101e1dec350847f11ea24bc835c6730d81)) (q (ReplayFast.packedGroup 6 0x17546a0401b801613b4469805f023a0b3c1c088ef026a245c0e4837911e20cd41078021003612cc67b863101d633042c3866b0c02182423f853709aa094c3808d21001e1fd46138cd489db002c82a9046882f128c2d542cf9106226c495800b11be1b4432b8923164604d448b805f066a083c00e801f059e18c431e88d30ab2247c35a88ef0726072427683210b0a0ec4091812712ba02f438842cf9106226c495800b11be1b4432b8923164604d402f83350042007400d858717e2162423f848f11e6038c4628d850ab2234c16789070bb63ecc26981470c0214dc69442cf913624ac00588df0da2245c107890111f6007400881150392330407580e7072618243028e590d4a0b3c20b886a918b002c32b892317e223cc2c3847f026a245c010801b0ac61ad447785df0392227e6d084d29107195c491800b11be04d448b889b1256008400d889f0ac61ad447785df0392220c47988c50b0e2d0c33548c58cae410244fc00b1b0a195c49188df026a245c02f8335113624ac08e889f11a6415449388c506f623c4485c1ef12070edc18348c58016237c48b805f066a0474192820f120223ec00e801f11de0e4c0e48c510cda0c846608515076218ec31e895d08360b24481489f8016245c010801d0c622fc44798d410bb623bc6268cc08c8f03ac32385888d6b226c495800b11be1b4409a891700be0cd408e837b11e23ea40f786b4859f0b3c0f6823c8e23226c495890111f6004416782c904763b1c33f44ed8cae248c44d892b0016237c3688b23120223ec008858b1a921a8c07580e704223964556845f08a6227c33d84ed0e22137a441c6d10912119468b4657913624ac00588df127e195c47881ef0da204d448b805f066a3ea41c988c5123e1ad676e8bfd09ee3aba32bc00b2072401209ac93f113624ac005805f023a0ddc478837d11be3ea40f7837f11de103c19a800b10122044183892711a60a2c35a8bb080bf047409a83ff001624fc09a865700be341449b405f8016047402f880311d220144918d8d127d195e005811d00be200c474820f0cae23c44028923127e04d419a9033124e33f44858883001e36366c6900e99fb226c49581ef1af61cbc71d88289107226c495801b003e33f4174891b04c212244414d059076401202fc05f127d33f6380900880bf20240058927001604d444d892b127e33f408e820f00be0ffc4aa83cd074e0d0c15c82071ad6111c221883b05da003c1138d7d11d133f609a811d041e24fc682834501c604147c44bb1a0aa36125cdccc311bd1f8e22384430fc620f23f2c0e316ed043e203810e88b714dc16387ea883b116433f433d881e0f0a09ac20f003a002c00f891708b604d4007900311be0cf43f2891b083a3a4a3f2c7e5127d220e1038d488fcb245c005845b026a003c80188df113624ac19e888308fe1f944a6901b1291220e16a889b12561b74010801b0016135429b87c91f9a1cc43bd878511ea2ec449747e58016245c22d8135001e400c46f889b12560cf408e820f08fe2534767858a867b226c495811d0042006c0058805100624fc49188e90f0a25342448fcd08fe23cc18cc53709a904d622d820f0042007400d800b003e1f9418c88f1110604d44a4841d11e60cf45d0854b0932135219ec33d123e245c19a811d041e2e6c1a24ba1823a102c2048086883b116c005833d123e245c44d892b023a006c00f86e308ca2ff44858267044e09ac47482c7162615ac05f8305120e107467e41358fca220c005801f041e007418c88f108b6226c495833d123e047400d813512361b8c5fe890b04ce089c4748489174104d619e87e51106116c08e820f026a11fc2c58ba11d9f038c4978345068e08a424d840b010d04d62c18021003a006c26b85df026a051407190429743226c495811d041e162c6a480e3174132ae103826691070cf448f800b023a2014491880311d224fc00f820f003a0c64478845b0042006c404863b1956249c2c38bf10c0211fc479882b105e1f6c26a47e588b6002c08e820f00be0174010801b003e0ec476787f3100a200c32b893f124623a447883e711061dec3c788f50eaa1c9c1cb827b1e0618ec6c5858717e2038c23f88f30682135411687e504d53c0e005820f0cae23c419e891f104e18046554883913624ac19a800b0d9a116c00d801f0d4a081c13388829d9f0ec4824893f001640e476788f08c8b19142c44ecf867a247c19a89171d9e038c5cd8f889d9f245c08e820f00ba007400d834507d2102c26781d520a12e6e08e800b01c604145cd88ee88b7007c107801d08b63a4a489c8190acd116e19a800b0d92226c495833d123e245c47d8011122624dc767890b0e021bdc48d88e908ca19ec589828903d215ac05c80bf01823c0c27984f908b612e4422885300713c0e48088fb00222b3442e88551def211401c848309693b3e364889b1256002c0f78bfd11e61bd44748edd08ce3abe22f889b125607bc48088fb00220c2c58a80bf1d5d2ff644d8bfd1255244e19a800b0d92226c4958917023a083c3db8ecf11be1c140f782d51f2a200c11e88f5040e19cc1a1840b0812021c3d489129d9f1edc005811d041e3b3c4748ef7201e038c7818343100a41127c4cd8b12453c0e44d8f9f12553bde00587b71d9e23a444d892b00be006c00f8d671f3e0982767c11d041e) (ReplayFast.packedGroup 6 0xb40c5882b0fb21364364867a8fb3002c1ce807f0fb6154232ac00b00fe0e743ad876f09d2324c5a9891f0fee1ff401780330fb22b1c58b84730afe05fc2fe8654958f002c479891f073a1d940078ac70eb623d439787f70ffa1fec018803318a215fc34686c311d233f63be8c5898a3002c48f839d0ede1f6403f875b09d2324c5a987fd00f605fc2fe86588fb3002c48f839d0ede01fc3ad84e911ea1ff42fb87d897fb002c33b87fd123e0e746498bfd18a22ae43b084790afe15dc005802f0fee1ff401985ab19ab03542f04c5180161ff403f88f51026234c55f85f697fb19dc3fe8ac70f6e247c1ce872f17fa35846f584550aee15fc17a8c4d8bb6036a5fec7fd158e247c1ce872f1f62002c649839d157205b447d88f10ec200bc3fb87fd006616ac4a48ac70f6e247c397802d00fe008c45988f90b5a176c477855106da37642bf84d5016205fc030801d061617e40f781f111a6237c3188cf70df2161c07388e9091e3f6442287891cf221725e8c00b0cee1edc48f839d0ffa00c403e802d192620ac1d8829f173223ec7188ab911e208144a18bfd03162f442bf8fb50992099446f4b99853e1ff43b98d6108de15dc2bf85db0626036a48fc00b073a324c41088250c3e18a46db8c4c873b002c3fb87fd005e00cc5cc800f073a180448f89490b562c5c3178ccf11e5247e0058b99001e0e7448f807f0c4e154430f88d30c0200bc019802d0c62333c33388f303722d0c5d888ef18fa40525d8c5db028d0e76005882f079a250c3fe8bb10afe0e6c3fd807f073a309c3958c4d8fb223d2613c4fd09cd2ff614b82ee958f002c3fb87fb006200cc36486d3158d2f463fe8bb10af50e7641783cd12861ff46498bb10afe002c3fe83d5073a0f5c2fe84fd00d12ec61d880b1062623c45d0c36706112e6600587f700f600bc019807f19262d444a18ba1105e0ec447b8bb117322c1432d8b4d11de2f1e1b98ef097630fbc80a4ba18c3e2e66469881111ed2e463bd86c6923f002c48f4b43831a18ac2ba857109a5248e0058922958f1b0c4744ac585c6098249fc93f11ee0f7417a831d0162243c41786011022234c30f8d850b8615a249fc00b127e23dc1ee807d070a10b417a8ac5074e20bc47d8b10958b002c17a8b5d00f6324c562818302d60e9c56b828f06412b160c6901301b924fe1ee8829121e23da49bc185089124be0c481d292570d54183490f920e23ee0058755001e00c401988f711f624ec487877b0f0a23a448bc67310061b1a487c00b11ee1cbc3ad876319262ae43aa800f122e243c4a148fb801623dc397875b0ec6324c55c8755001e245c03d807d064a23ea491c77b0f0a25e4474491f8b5a367c3fe87f71bed245e47186dd122d246e40086c6922f0f9417a891707060804190818d02fe20ac2168b5c922f238c6738872921f002c64982f507a6241c3ad87631572243c41c88110c5e234c0b083ad0e362b5c2fd490f80160f4c17a8031005e0fa41f78b5d127605fc1a0832106f20802483c80f11e9240632583f3107123ee2068b5d1022058446948c58c76199244dc3b7103d220e233845f158921b630f85590e2320bc6dd857e8d6b002c01880330d921b3447484ed8ce61e7c36044df9646123c26f8452823b017c02e808702390cd62c5851b0b11017633e895100b9047672c8aad047a0a14566408784223a6c352406181d616240cc812280bf07b402ec1e3158d007e1be83ff10d900760f4830a80370df41a0401181da048a005c0110b86002c2764011927e2f4449f800b1136047402f8011120e0e0400d892f100619cc00e833717421ea436386bf093614a400f870a803b002c08e805f0022241c1bd88f10702237c00d892f003a01743978b73041e0184043420f8ce61eac80e4061823a0044483800b066a017c44d892b0702237c1bd88f103de083c0b38e3b0751017644d8fa912550076005889b1256047402f8011120e0dec478838111be07bc1bf8917066a1b9400d892f0ce624fc401820f00ba018400e83a902d6020c08084e70696081c11e82d5126e1e7c00fc7250eaa401200ec00b023a017c0088907066a226c495838111be0dec47881ef1c750046008890f20720044487820f003a007c7ee800b124e1ad4628881e8d6b002c493889b12561ad433c89131b0a006c497800b023a202c47a86731006083c3ff85590f991ad600d892f0016249c02f811d0022243c19a889b12560de446f86e5101623d43398803041e007400f867d0e5e1cfc49b879f0d6a0b1c388891b006e08fc10383210ffe1c9c1cb8b908e23017c08e8011121e0ddc48b801b125e1bd43f585370392314433646b5913624ac372811d1006002c703823d11e6081c5e34657877a0c1a008c00b002213b66c29033124e415481d88d28967210441442cf89ee166209ac83b1051004644d892b00be0cd408e800b017e00444a1837d1a3e237a008c0bf113624ac19a8021081e0bfc08a805f002208c41c94011866a02fc008401b8016047402f82cf06f223c409a8917070223bc00d891f113624ac19a8231017e0084008ce870ad6226c49589010022119c2328acd10aa00f45cc4021876607c4186401b801613b4469801b1236008449184890c62161a010c00b09da234c02f811d059e0e044778135122e155c6cd8fa48037002c00d89490aae))))) (q (q (q (ReplayFast.packedGroup 6 0x362c0718b211332250404a8093011223fc07680f301e226140a68147016231ac31d8f5b0c9234645574c6b86be31aa68cc3f50f1a20e2635c07700ea01e41059035132a0e147828eee96f712043648d8b164226644d48c1f1a3e038c04a809308ca15ac68c80b1131a051c4c280ed13220bcc4048b131372077c61d4481918626b42408673180d12065908999118626b46c580e316f631ac4d48c1f0dc618ec2408d1f933a25a603b807500f2016c40889a50ab225a2240c0e312820254049808911fe11942c385670ad611fc24080b102ee3b640a3898501da04644c884b9100613c43618207044e262402f823e98d7325c73b8b21118626b46c580e316f601dc03a80790d2a1a5c22a81df1a3e3bbc68c899d1dda02c42ba8c6a9ddb01dc03a80791e92404268cc095012615ac05880bf1a31347e34a805b08ee324c0688f49193d2dee04a809316f534760a7814d0142044a362c7f30d89344e300863b199d33ce1ba8037024932d61b58d1e9807200c3ff4b218c7616244618c03164232d2647c34d06ea323a590c0e3135a1be44c486c90c7626a404c809501262c844c2814719e611546894cf3816201dc03a80790ad6267406b8cc31ddd2c864d6863b13520264049805b01da264459084d308fa200c40789b10ce61be44c486c908aa324c33f81ef12e2263265ac63b0132024c59084d89807230c4d6809901261bc426c847f18052dee1a6814d17ea2612461c58312820264049808911fe3d1c31d85b911862fc44cc8b7b133a32042c3847f091e124465a84d908aa1bfc37d856b131226d476c87851072066c77648c3918633ca5bdc69f0b06347437d8473136a32d45bd4f478d3e026404980790d921b5c801899899e718ec4d485b90b0601e403a86cd0d3e0254049808900ee23fc6798985202a404c06b8eef1e8e038c0a68587091e12242488cb51332115468e867f03de26241c08ff115fa2642809c095012631fc0a34cf39352160c03a80790cb640548098cf3022a1b3403b807500f219ec3978811134a325c4178be707a63c5280ac05b0b0e11f465a50138af601dc03a80790ab2404640889a4a01f18ec660500981ae15ea801c4a709b13fc66a48489133235f438089b49ae7025c04a8d729fcf0ffc7f3817f156d3f9e1bb831c9fbf0ba43f44fdd87c21f6a7edc3d305ea0e9a755c33101e203b4196819b0d4a12245818fd910d2078c4298eaa8e9b202c308856715b603043a6881e9faf0d1c66583449f6b0c7c18d818b1f693f5617a831b1f9b0f3c1e880689f6b0a7c0344fb390a223b27d8c2fd12753e963fb83a9075e063c14880689f3f0f2c0b081909f2b158432881650bf13e26286818f00d13c0e17a8e9a9de30f544144ecf9056209c1eb8b0e9d8f1f6c1f2882a9d831bdc759c2250d7d21363a4884c9d5f2644006893a9d472acc59481b302193a7e41d82e90fe13a6e06b831c9d27006400b86829d070d9c1db889b15b6202c18389131d0e1d36144888309ee0154473874c9c7715647f38be69c6316bc6fb4e2b930a00344774dfd869e0cb26fdc5430c1e23126fbc1c70c26199a6f5c4db1fb6135a6f1c4c917b936de169886a8caf07c432b4da1889e161a6cdc57f1b1b156c6494d77905e0ec42104d5f840e0814132400b80163f526abc00b1fad2d4e0058b529a83002c7ef4d31801636da694c00b1c612ede0058bb696af002c5ab4d058016357a67ec00b1d8131460058e2a97fb002c74f4be580163a0a5ecc00b1d452f4e0058dfc80fb002c03e4bd18016378a5ccc00b1bf51656005859480f7002c03d402f801600ba03fc00b00fd00c600580308067002c0194979801625e25c4c00b1bed112e005844a8847002c2114b7d8016355a5a8c00b17112d360058d7684bb002c12e4b3980162f92587c00b16f92c260058b5095af002c5e94ad580162ce2568c00b17b12b1e0058ad69573002c584491f80162c3a034c00b00d11f760058ad08fb7002c55c47d980162b52010c0bf039200840948eb310aa00f2367c3b1105519560c7818307550e767f885688627002c3fb87fd0ff600c4019802d19260e74397891f0caa238c56386c311d20c4c36686cf001e37642bf84d51a6a1f6c41546cf80161954471803100661fdc3fd8ac70d8623a418986cd073a1cbc0168bd11bb2135428387d88627002c48f831310561ff41ce86551a4215fc01880330fee1fec56386c311d2238c47986cf0e5e01f4016867d03be2d3403180d911e235ec46f826504ce1f7421e82ee969b002c01880330fee1fec56386c311d2195447188f30d9e0e743978c9316fa2ae40078cfd11e90c4e00587fd123e0e7432a8d210afe23cc01880330fee1fec56386c311d200bc6498d0503160c4c0078ab901b623d45a68d9312912b1e0058ac70caa247c1ce87fd19262ff44158c51099215fc69a818b15722e62628c91f17fa20ac32a839d0e5e324c6828c509a43142c23c4d058ffa1dac69a84790afd314600588f30d921fdc3fd8031006631440074bfd80161b2432a839d0e5e1fdc3fd8031005e00cc3eb800f17fa252458b88f318a31c0c2a28d310d8d2ff6005865511c60e743eb800f17fa160c6f14ac780161954471891f073a1ff4649857708aa2b1c5be8ab9001e30b447a4ac780160e743fe891f0aee142c32a847908aa15ec471872f0066) (q (ReplayFast.packedGroup 6 0x303e28f8cd713724114137894101122ab42628e771379131666b89b9208a09bc397882f0762209c2ec8985098a26d441d89bd132a20dc5e344c58a82267482289a9011223fc3dc87431cde409c56640f9a08a26a43668541133a18bc26f85830d3e1fe43f98941011201e4071819d0b4a16ac23f84a3098a1a8c35385d90a3e0abc4c28cff1102347c33f845f181e03e475cc09b1925347e1038541133a41144d48941012e024c04488ff03be07641328eb91311137e82289a90d9a15044ce8941011223fc4d085b31646137c4cc8b1317e611942448bf10512159c2b586a30d4e162c82b8177055e3d8226fc0790d3e129c8228541133a26842d9805b08fa335c4dc826f0ff20264049807700ea135426984df01c616243178d1f0a8226742d98cf69c07209c3aa8bfa984720ec5af490fa08a26a434f8077040e308c11644dfa08a26a434f87fb0fe6137c1a6890f068e0d141038ccb18471c044da8d7d1379243e1a68cd7137241141378095012626441b0835b06aa26144ca898d028a0f7406489bd121e20ba26fd0451342335c4dc826f1c06308c397882f2066335c4dc904504de1cbc41783b109be0c1a464c2850831137e82289a90d9a15044ce85b31282022447f8bfb0cf20a240f4870d0ace15ac27c80c10172218442e884b1192180c26f4c23a08a26a43668541133a26842d9869f0ff61fcc4a0808900ee01d447f80790cf619f4233845f1926026c828834b1322308c8238eee984741144d48c930136077c2a0899d134216cc34f8941011223fc82a89952072262402f8c232059415666b89b9208a09bc04b809507ba2d7c221883b07061c12828d04513522fec649809b03be15044ce845f08ce26842d98cd7137209bc4a0808911fe0fa4828898d20722624382805f0eaa40b4413882f0852265281cc097012640e413050518a8226742d990451352250404488ff208f0e744418565208705e418450398a820e1c2ef4e03a08a26a434f8077040e08b47f889bc9a571cbc3dd886d905e0ec420c4541a08a26a466b89b904de1fe403b807500f221b422a8d2b0af602c42a08673135a324c36680cb01a22614777836d0cf61cbc798882e8a8326c42a089a11c06411402d886d08f234ac04c809309b212744d6847f208a26a436690469c0726c4822805b10da11e422a86c91c061c044c4886d08aa41144d48cd7137209bc33d867f0e5e07bc417903387a626322a0cd2b0a81380e82289a9185a26d2695cbfb00b6411443684790baa268426484551352335c4dc826f0ff2026404b807700ea01e433989ad0d9a19ec39789bd0cb618ec64c8811136a269469587ea90db335c4dc904504de0264049807917f619cc819886d09aa3d4c253486d90da335c4dc904504de1fe42bf857717f6324c0658079014217847019038a06701d403b807910da269466b89b9208a09bc3fc857f135215dc5fd8c9301a23bbc065898506da02c42d68673135a0074050809b0d9a250404488ff20a240e44d080610c62161c7ec904320661e5c4de5043a08a335c4dc826f20854146701886d99ae26e4822826f0ff215fc5fd8c930196261403c807700ea0344777836d014617f438c886c993f187c64f5043a08626d2824cd4b1339411e62d89bca08b19c45fd5043993226f2820c169075940ee2dc8138882f1fe43f985d901fe105a81cc6730ff21fcc74750338ff21fcc4a0808911fe1a8c352847f0b5626842448b19091e266403087011cb2262280dc3bf060d405e3fd87f306fa0d1280ac16f1f073e0c2a35013919e151a808c5c30acd3d1e2de8bf09a571c742fb4c999a56203c64c89b09cef1fe43f9807700ea01e4317863b1342169431a8d1f934a17e40548c929933324c3fd87f900ee01d403c883910220fa44d281691a7617f2647c6d518b131ae0b485fc96f718bc5f848c3816204a22a0c209137912061db8308844316cc2c542098b722c844cc82090c763d6a104c4810d92362c07188c3135a2dec3798989191e31ac37789b5164226644a080950126022403b807511fe01e468f80b1013a051c4c280eb006e192464c8b2b1cee212c7778209017602fc4348221133a0b44689858110ba11542a08e7c99332c844cc88c3135a12045bd86ef136a1b246c580e30de626246478d1f0c76192404980950162051c4c2803701d602744a0808919fe082464c4d1f8c7612043648d8b01c6230c4d68b7b0de626246478c6b0dde26d4590899912820254049807700ea015c47f8079101e26c468f8e771dde3c14425809b01ce0c244c2881110120ec40a389a51372037c776c61f1e1539de59589ad1322200c071894111fe39dc4c280e7006e212c104822105aa26541ff8b469a3f2c844cc88c3135a12045bd86ef136a19243648d8b01c61bcc4c48c8f18d626444a080891a3e3264782898d1cee2614075803719fe08261658209048139de04a809306f6053268fc0e312820254049808901ce03bc4c28cff029a1e341bf883907e2265264ccd8b01c6230c4d6848116f61bcc4c48c8f128223fc423887f1931323e04a8093191d32665908999118626b42408b7b0dde26d43248c6b0de626243648d8b1282022464c80eb006e33fc3c682cb10720ab41204c999322038c04a8093130a03d40a6819b032a0dfc64c899498d7230c4d6848116f61bbc4da86f31312) (ReplayFast.packedGroup 6 0x210416a86cf083136de4c884971312325c33b826f00ee01d403c8db71dde07bc7d48f21125536de40789b107a636b63aa882e99e30fbc5724c1f840a09aa24bcc1f0ef6125c4da8991081e0d6c678863b0b72203c2c3903513621a846d686f7135933c603a807700f226441ad8811134a26842ae8c9700ea01dc03c8991102226941f7840f081a33c419780e316ba324c77782fd015e36ec1d44dad8132025c3f787eb0eaa20fa60fc99107de01dc03a867700f2202441c8811137218bc31d89a504de26842ae812097ff1d5441344979322125c5ff87b707de103c33b835b0dba21044048839137209bc413882b0e5e0ec43e0866108352ffe3fa867700ee01d403c8785135a307c400865b102225a609089a4892f1edc4c883ef081e19dc420835b092e072420d83b112d12eee0ec867c92d320244dc826f1055125e1ad83ef0cee261424b899d12d20cbc41c80e30c5e18ec7a089a10bae16924b4c9850ef61e144d68c1f177626842eb8db712d12eee1ad805d0c7616e42c38bbb2069125e02e85630b86125c4d0863b0412161c41c85dd08fe1dec3c28bff1359125e4c2823100ee01d403c8583092e26642ec8db7065e204441c80e3134a18bc6d64db780ba1dec3c289ad0df22db224bc5c317061b7404488ff0a8a119425c84b10072214c42a88bf1b6e125c3c287c11cf234fc3a18613159936de23285c3011223fc20e8bf30ace0a247374d7381620c2406b898c9093212416c4cbd900a32f26a7cf55061134960cd85889a3f0ffc6b94c99812a024c02b8c8b829e053405080de98e70d6c1994c49859a36da612c37d1ac5304604b80930d921b4c3748ce4981f147c7644aed8ac22bb25f6c4550d292a9602e890f85ea1ffa46dc0dd06411c6628a851f0f8119d63978bf28a831bcc55244df8d8e1af4129870a882f0fbc573431589122532090ccf10bf103e6639858680bb01744d6867317f501764de904501f2335c4dc826f193226d402e89951076380a02eccd71372411413789a90d9a15044ce81210b5a03e464c84df1282022447f8df7062a26642ec898503920dcc660860f082e19ec33e845f0aca306409488611926215c04d805d0079105e09084df19ae26e4822826f0a8226742d680f9193237dc18a89990bb226141b9807700ea01e4397882f07620f4c5f68eee862b41144d486cd0a82267409085ad01f2335c04488ff16262fcc7298bfb05121c34735412189be41144d4869f0a82267466b89b904de1fe43f98095012601dc03a805700f204844cc84a317e6169c39780e3104e20bc18a80ff020a264438c8eef01be0d540a7832f086a309218ac3b10a82267466b89b9130a0c3c81941218a8241144d486cd0242137c02d847d19ae26e413787fb0fe6026404b809309a611fc2ce86a7040e105c413882f07620c5433a83471322084c4c4826103be24ac4c6871999ae312233ac9850762335c4dc87fb0fe60d3421a89950392106c1f4834b07a60e3218ac3b1012a024c03b807500f205340a3834d01620c541848eee882f41144d486cd0a82267402d847d0132024c269847f0d4e1a8c09084df0b3a136c34f8cd71372250404a808900ee01d447f80790e5e19ec33e8417130a05340a3834d0cea324c3aa809b01921c14777838911063a1c4ca4417895241144d48541133a1b34397867d03b2077c33d845f055e081c2e1869f19ae26e44a080970126022447f867519261d5404d89b50e0a211c3c3823104c2215444c8aad069a00f410e80e9037e049a090c0f909be41144d486cd0d3e016c2a0847d133a335c4dc826f0ff21fcc04c8093011201dc03a88ff00f216842d2847f0946170c26d86a30d4e243c20b898502421cbc33d845f18221d5438c8c93136a17dc04d810b0f0e26944c88ab10c0613160df8666882f1fcc26f87f91a4a1692090ccd713724114137882f00b22614649812107a60812090ccd713724114137882f104e15044ce85c301f2137c3fc8097012601dc03a8079021602a44c885f9042626944c4860304c2322c21a899481f315044ce85c30c5e137c34f87f90fe601e407c84a30b42137c34f854100f2178c20b8c9281f303e482289a90d9a15044ce862f09be016c23e87f90fe6026404b80930242077c262867b08be236c0f181d919262624353847f09aa16ac487810b04c230744c848db8952236c28f84df0b0641144d486cd1282022447f8c930136211c42588c109261a9c1578d1f19fd236e26f8583208a26a4366894111fe1a8c352851b092607644608eb9108d1316090904513521b342a0899d0c5e137c3fc87f31282022447f8289098a1a8c352847f0a3607642d585a10bb2261468f8c930216264410d8eb6898b411409089a90cf215044ce84c509f2159a262c51f024241144d486790d9a15044ce862f09be160c3fc87f31282022460786a708fe168426288db1a3e2ab43cb85670c061932090c4a9208a26a43668541133a18bc26f85830ff21fcc33f867d08ce117c09086a70d4a11fc28d84930b421314460412199ae26e4822826f13521b3433e872f105e209c2a0899d0cfe117c23384a901f218bc26f85830ff61fe43f98941011223fc1038c0f0d4611fc28d84930b42231c58d85d910b6261468f8cff0436085c1088991001200f46a780b5132a07240904c0f855e303c68fc6411379))) (q (q (ReplayFast.packedGroup 6 0x26a43ad8cd8969701644d089ad0b6e26f24c6c6311e8d16de2db863b17e1068631d858c80b302244d481a1136a1bf4377898900b20d341b5837506be26344c2899112d30bcc40281051fad01660d089b51a6e02244d486ef135a173437e89890b0604e4364805d00ee01644c6869b03be2fd41168b4b1d922644109823f137a313c4d8808913521a9c25689690cca30644dc83d31e153b261798805020a0dec1a34b4b811226a402e8d370d362fd40ef8985006e08fc1098991100a01745a54059834226d469b808913521bf417f80891352017402c81ff0d3534de04489a90eca33620d0c7b70b0604e40d0872f1a6e26f44208827192d34de66c85830272399c5fd41a18a8a160c09c86c919ae1f043e489b91a6e399c0d089b09ccf02244d483cd1e1534de04489a9132a0b544c486f31a6e26b264cc07900ee01d477785c319ae26e45f78d4b130a26f422a85830ac602244d4805d00b2203c4d8875b0d3607fc04489a900ba1a5434d86ff04b2177464c4e118dd6399a6d5c0e31b152f8e04489a9012e024c3798be29b1b1224258865d17e135ce06b8d5f870e0c7a68fc1fb07060c6a675c3ef1bf9339e14382830479022604489bc99cb16e467b4cdf96de134a66ec5db0af531c623281df0ada02c41914c198c02184460c899d01ae15fa62fc5ad0b8616e481d899d1342035c7c34c5581ae0c82433c86510cd308e1e9882a954b33ac5524c1d870e176c06b8d88983301dc03a80790c22181c764899c9813106c21082a705b12fe6366867c97ef02f42b44bf58abe324a5b6c05d12e2324a47fcc190cf921d63088d3e8f3b3ecc3ce426f8e621f02090c6dd18e1022633b8097012601dc03a805900f2308c77780890d921b9436686e319ca339c4c489ad133226444c28bf5024232cc4ce826f1abe0cc2137c0e301da2ca44d041218112339c4c28ce513221b744da86e313321b344d686e513121b2402e80970126077c62f8265040e307407689a118122db2044cc9700f201dc03a8c231dde02244c48121132a0f3481c8fa88113325c118807900ee01d46118eef10ea26141b68121132a19dc04b809504de0f345fb899117f23154224883b136a022405880bf133a40e447f494183e20a0c18348ff9b1a37642bf408980f201dc03a8c231dde21d44c2836d20b217440908941011223fc185830903e240e464e8cdd0f861f245818e1119fe05c40bc8857204133764a0808915be35b264ec53d0f161f0262ac67704de04844ca842d10552fe61e68bf71322025c04a809300b2110c1f4832d040e08141304bf7812e02541be83ff088521d60908995012e025440489b9079a21d44c4838918aa2fda43ac07900ee01d46118eef0242265440489b9079a2fe443a899d011223fc0f78fa9060e0c2c33f828b01820b3a62ac07900ee01d46118eef06aa04844ca8097012a024c66f81df03de26241308207065a0cc41f480e3088636ec0a2487580f201dc03a8c231dde19dc04b809300b232742eb85db1342266443a834d06aa0dac4c88989040a315413089ad040e2de243acc9d0bae268443a8d1f132201e403b807518463bbc09089950cee025c04a8dab1ae626240f7830707fe33726d5c059040935ce04b809318aa09ac13089ad040e3fc268fc87500f201dc03a8c231dde04844ca8097012a024c66f81df03de26241308207065a0cc41f480e3088605141d88d7299bf025c04a809312560c2c1d880b108862cb40a24875993a175c4d0863b19be176c4cc8f5b0ac6045403c807700ea308c7778121132a250404488ff07120dfc4c4899103de24ac18581751db2031443a8877108a082c19683f507ee3b5a64ec07900ee01d46118eef0242265404a80930412268409c8c9c99bf01e403b807518463bbc0908995012a024c2d685c30b7240ec4ce89a1193b155c6528c9d1322337c1c4898903de3f4c1854cdf812e0254049814d029e038c6b98cdf065d339e6118121132a19dc02c86e513120e241028c5e99cb04844ca809701261b2437286cd19c9308e6118c96985f0ddc68f4c238242265433b826f07ba20bc7aa8121132a0f74611904500ae30bc17a83211b560372617c121132a1cbc04a83dd012e308c224883b19ce26d2611d0451eaa04844ca83dd0cee09bc823872f16be308c21689b5185e339e36e8ce6a08f04844ca83dd0cee09bc4175045824226541ee867704de025c04a8385089a20ec4da86dd05ea0c6c0ef8c3d0cf93d56090899507ba3d54781c3851e053d564c28121132a0f7481c867704de308c4da9045208e2a8c7aa50478242158c36e9051208e26b2828c7850cfa253435287c30f8239e422782a5050208cc16b8545117711a445d88a8a08f1744400880313422bbc4c850458242265433b826f184626d436e83dd0cf640e633b826f187925a603b807500f218bc31a8968a0670a1414584209ec313e4279866c9dab0a0c16c4eb9882608f21abc63f1da9048633b807700ea01e47b083570b06202432d881113722694137812086af0d5c7b08eb913413d8603b807500f2204467589a49eab017403b807500f220443ff8ec98ab2269275cc05d197939de02e807700ea01e440889a51c070be42ae88050ffd362e2d78d8a9b6f1d0c42e46cf8da232c224bcceb0ffd0d5e4c88c970cee09bc24b898906ae0fbc2078db7136a) (ReplayFast.packedGroup 6 0x24e02b800d11d1022602b800d128501e65e4807780ae00344bc4075819602ba02ec05716e1016e2e18efa80b329545478d8b14c5015e4de8057011226a402c899900b61b2437d89b50de226b437f898905aa01e403b840f1a4621043d988091372209c104813880b7015c03c807700ea016c7778367012a261466b89b9011226a402e8097136a34dc34a8455012618046a58138812f01e403b807500b63bbc04b83070f6e335c4dc80570762103c42089751055261602b807900ee01d402d8eef012e335c4dc840f011226a402e86971a6e25d4183859787620266420882a812f017404489a903be2d2c34b409380f201dc03a805b1dde02244d481df0d263eca02bc059133202244d4805713121bfc0498095933a2d2c2cb4093811226a402c899900ae262437f899500f201dc03a805b1dde025c0498cd7137202644da8095069a0d541348991137a081c1138c111aca26b204ac995011226a402c899900ae262437f8cd71372170c03c807700ea016c777805d012e024c04a86011362077c1358699071211546098984936301e403b807500b63bbc04489a9060e0ec47858bfa812b02244d4805913321bfc66b89b9013226d404b8093012a26445f1837d182226b413489bd040e359204ac089135201644cc86ff0b8601e403b807500b63bbc02e8097012602540ef826b0d320e2422a8d391309025603c807700ea016c77780591332025c04a89b106160c1c4c280b107620e246ea8b2d08852c8622a869c954708bc134405780ae33624d8c07900ee01d402d8cb31ddd268667786948b2f01644cc8089135201745c040578b2e265404c8057136925d602d8601193204e204cc099012e34dc41d87f080af26544de83cd0b2e25d46038089135201644cc805d17ea3c2c34a8ee900ad25d63db89bd0b2e08c402d80891352017403b80790f66203c4d88bf51e51165e03c80770462265402c8999011226a437d86f1137a1ecc40489b9079a082409c8e64841302244d480591332016c02e880f041226c42648bf512e9163e31c8586892f11cc2bf405b80b6163c4c4849706e2265224bc05b092e163e02d834d00b2266404489a9012e024c0fd86ff04d5125e4c4835f185e264202dc497132a016c04489a900b2266437886fb0dfe262436489bd0b1e203c40489b11372327c733458f935a26d44de8785012e02542c789a10c76082440488390bbe26e41f4838507ba110a2c7c9ad136a26f43c28cb11cee264202dc059133202244d4858f137a016c23985971925016e04489a900ba3d5434a405788aa015c02d8c830c59165e4ce89a1092e265404a80930412177c1c280c91b5605122c7c497132a26f42c18139192d12ce058831c892f02244d480591332125c09c8cd7137212cc36486ff0df61bc44c489b5135a0b546918b8e8967125c4d080591332017404c80930966136c26a85970b1e3322259c497134201644cc80891352017422a8473133a2a8c59089bd101e26c45fa8fcf09662622590cb2100ba01dc03a80791b0630044d244b3892e26842598991100226f467889ac892f125c66c4b278c22352a24bc4970fee2c846228b27133a2db422a8d4b0ad618040588c3b011226a43498b8e96db02244d4805d18312c9e62284970fea12cc4c88b21011226a402c899908e62c9c64f857f0bb602c44c28aa58392004224bc49716da267224bccd713723114590805913320264049849709aa11fc5528586892f017403b807500f211546a58aa3092d31162598991011226a402c899900ba1b2437f86fb0de226244da89ad05aa084c11e8d2303be1a6c22a8473133a31146a544b389662c862e88c5f130912ce5908089135201644cc8473137a335c4dc84b31eab2fd460344b3811226a402c899900ba1a5437d84b29643336404489a900b2266459086c90dfe1bec3788989136a26b416a8d230967103c1e984b29a471cbc5fa8d230f852c864ce82f3011226a402c899900ba0264049807700ea01e459089a1100a360c4d286030ace115434c869509aa07ec69b8bf508fe12744c489b5136226b43748cd29643267402c8999013202540498583137a2c8431d8d8b0bbe161c071837b08fe13547c98144892f180c24b89a49c230edc689c34f060d16de058856c80b333644de8d131a6e12a402c8b8f0272327c2c18f5480b302244d48d131c22265402c84a900ba01dc03a807900b63bbc7c386fd0dde26244d685b713423f4c65e899107de3fc61098dfc9fa7155c23b4f87811226a46898d3700ba01dc03a80790d2e077c40889a51fa626842ae8f869fa738444ca8d1306ce34dc02c84a90b0608242ee856f1f6731a41834f8780ba268409c8cbd105e264476bc3b11255344e76b8d131c22336464f8841104d3d562ee8208984307046104ed780b2016c25484769a27344c4de4c97992e02244d483dd1ccb3c2c6034e1199ae26e44de8d1300b212a402d8477193e366e1e6882e9a271cbc69b8bf5136a26c42a286e71cc9320e3008139193e4122627c0b30615240e1b3890286df00dc1b7824280b3017404489a900b2306634a8b4b97ea2fea552c07700ea01e43188aa51349016602c89a1095202244d48b4b0de61bbc4da8c19137a08242ee85e11a26320c06b8d9a98332d2c04489a90de6262437789b500ba1a6c3978bf5136238444de4bf58112)) (q (ReplayFast.packedGroup 6 0xc8a88ec7f90cde169c2d2852f0945446e0df8667033a049a88cc211222f1e4c3524eab85d21bdc1344c3b85ea30ea58ec2130d4a14747558331065a2c0c249819b163944562ac8e3b15b217f2889d0a90641444630f855919fa209c3ad8b530302062c71d85fd15b215fa887c7a10f46324a886c50907b1442e3ff82f7006544263fd831ea20f19bc35e86c70de608aa882d0910bae4022881c1f7064544060818c92a1ff215401c48b191460b5a1fec8b107f943f606b8f08a1f719bc37986bea1f30dc472750b1893a42c287bc2bf045543d655484d4a11319bc84450f381fa0e4a878c66f0de23992877c1af05f20ebc42f829104f9437e11490dea1db00c41a550e9a1d20eba875c37f068143a615c834a9b7317546dc50e791523022872c57d1b66036a871c223068143860808340a1bf0d2c72c802ea1bb0e0402281468a8319bc2a050db9636218286cc3ff0751435e56a882ca1ab0adc3f650d3830a074a868c1b50a660b0c867c00d11ed4336085855f0b55432e203805d05e60ddc2028c93068d432605a805ea18f157c47b50c58f561ea464950c38f4a1e9c64950c181620492449c89310c142fe17983791ac542f624f800d006542ee0068948a1730bcc1bc8da297fb08a45fe85aaa16f21a485ac853007942ce0c680dc85df09a4133829505dd336e1ba8cdaa1631be436050af8a461282856c4990b5131962e18c64a1571e8c16f87eaa1530bdc47b50a786fe2dda852c3d3171e0c740698b0e9b47089c40183468b53368c2d443d987b60f6403450a1a14217e2851c55917ce42862fb816109c601a284fc56111d136be1ea8daea13b274c1b98a2ea12f2ce484b909b9052209c3138d56a13320ac41390978ed6355a84ac80f14bd424e5a9882e82d70eb40d6816aa123155c2ad8948a11f1ff406c8320a11b2034531508b87960f2403450898de201e2843c82f210b0f5c841c3d500d14206415882707ae2d4a83fc81114c941f61ea8b7ca0f7203452c50799026297a83bc3ff0685232614588c896d30a1c5b450758f421e8c006507381963372838d07113d21b6453950718d9a1b944f54fdd94f21b944f8405780ae3f727c4c0571f113e9602b8fa49f6b015c7da4fd580ae3f52767c0571d9d002e02b800a9aaf015c6ab4b5380ae2d4a6a0c0571a8134c602b8d309a53015c6944bb780ae2eda5abc05716ad341602b8d0499fb015c67e4c5180ae31425fec05717f92f6602b8bd897a7015c5e94b9980ae2e62006c0570019108e02b842296fb015c5be4b5180ae2d425a6c0571699097602b825c9a6b015c69a4b3980ae2ce2587c057161d2c2602b8b0895af015c56b4ad580ae2b52568c05715a12b1e02b8ac69573015c55c491f80ae247a020c0570081010e02b80429617015c585406980ae01a23eec0570fb91f6e02b87da8fb3015c3ec506f860e0c2c33f817509ee2182836c6cd03e219f41458306a0d71bd43d2849b0d8141a6366867a99370e0464d50658eaa1ca282bc0570c42187403450558ab600ba828c29b040939361c08e4ca09b0d947de504980ae355c4149047853a0c82822c05716fa1dd281dc05703f63f3c34c850b1f6940e63f987f51cc93f3602b8fcca06f0a7c14e83229ba3034c1c28dd0822f16e42b486671db205bc08b81cb018621dc4444f838cca3d747c1502180ae1f6c3934fd980ae0f5c1ea839900d22b1c27185fa980f015c40183470d86301c35f4fd38142043242fc1b510bd3f0e243853b096d3f06160822a9f6711f403382049f5f18742fe4f9387de20e27c3cf290ac23dfe4938f71901223da794cf29151e3d564068a709e5320244088a6e9ccf2a2c4048a8c9aab015c73b8ea11d8e1cbc3ad8755104a1f6c3b1818d0c520bd4733832103be08041c183871aaa2b0c78eca8d102229b26aaca4d1456299c53d8d55139d3be617b8b889d8f0f4c4144ec185a63dc2680c35b1a013a8602b86230c4a355c6984e7780ae3b1c4134e6780ae0f4c698882b031a0c72732c05708e63b3434a86991b66143414e80688db7084c36d4e638a52139a58fc6f9163d3966085834a9ca7203c5054e259022282a699c5c70dc634ca703c161075936e624c85a097f71c045fd4d6586c227d269cc213043207ca69bc85d209a21a2691c80f1409343e371867a8213042403d4cef836202ba66cc5211de5335e07d807a99930a6c1d34c9f89fe13a264cc5af0c62199264bc0630c591b7e36f84650b82343a649c057001a00ba641cc5f0bfe17dc0c185050c59317e29084fb0aa13116111834283af07540eb8185007e052a617c18b07cd306602b800d124d304626b84d90a0611f2603c1b11615300601f826a97f700fc1344bf585822f9602b8be48e9b0c143a64be386d23dfa20bc359082d2f261a98ae696e31b2c6e349998e7a3f823d7c7f313311b1602b817f00d11b0636286c08f5b1eb404287ae8e9b00543a64b6d9c6638925a5c6df18b1017e00b805e9107005c4414b2d8db232c258ac02b1fb126f63a98db8937300a472c49b5811a3c724d8c92d1cc50d8e1b18b14935b1d9c7d749a98b82394a28cc6d112a111462288518933b1bb470349998ff22e224cac6d11df126463d38ec0931300ac7e0498590023a824bac37d206d1a2e29484a284131a2c690413981523f0a04bc67311e9025626b852309b5) (ReplayFast.packedGroup 6 0x4622482ca7d13da2b9450d47d19e8a0e8430f857504061a4437784730d0e415c31085591bc6180422a86c9107e458c8008905081a201c0418167036a1f448a24905952e011420581d5067224148b982790e56139485d9201011145ce54b880f2385400670191fd200210328b1c085234e4352101cf450742187c82b85750a12115436484790dea080c1e482e722c60bd48fb5163a2c645cc13c91aaa2e745948b9918a9bdf04e42d442039e8a142423c86f5098e132c7cb83a120ae187c2ba86210ab2378c30084550d9220fc86a91fb23fa37bc403840d0362059c0da918f2406080c3e852038ff6475a3e8c2790ffe1c9c3e883949bdf102c17c81d506720e4c6f782791996443c1a387f30e56139485d8089219e48068078e2aa21f324c88784e50e5147fe39584e5227147f68d7840d036206d42d451af881646bc8be51fba0ae0bd47e691f79ee2077c14783ad02d219fc4714f7185ea3dc21d0cf451bc62f5c5ee86870d2212fc26386f10dfe1bec1d051f3a30e09e4393872b09ca1eca8f8ca651c1f202453143a197ae142422a83a10ffa15742b085ef0bda179c70791870e4a01fc3d94e0f8c021eb47078535158e0f5467e83ad10820aec20191efa3e242ea1d0d1f7230e47bc8f983a109ca1cac1d185fe8743461c3d9872707422e9c40385a923f306c464951f388160ffc17891f30c5a05842ff84e5226947de30090111b7947d656383d519f947ce5638fd904f20a828f8cd4b1b090e561d08395054147be2f487250a661eca6f1c56f1bc547b66a58948a3d70c6c19182f701b947a647488df1276479e1af8ae4a3cb1ffc17b807a9df31fdc77c51e3901e295a8f0c32106360dec06e51df831a063c19051dd86f246ca8bbc2f322ed476e1bd831aa3b30dec8d951d7815e01ea8e9c50908f146461ec831ca1ab0b0c86a4739801a1ce28c7c083035a451656c85fe9e8b45147a28687231e3c2c1ea83d7072e01a427e872aa31f45147a28687230e41cc0da91d2a0e72bb47bf4f719f9a0c827a2d18f0ab23dc441783d507ae0e647a280689ee3463c8c88f7120e6474e8e58f7ea0e73dc48c791910ab2451404282c30812461c03e91d50fe63dac26484bf20e615ec7e98b170cb53dc68c7919115da2f9c03e807f073220bc7b88c18a31f45145548c6b23a647548689005231e1cac1cb882ea3ab1c9439487f9074617f28e9c5f70bf61fe41d1872aa39b06b403d85610bf147266c28927164e25228cbc45500b546061848a0aa28b465c8c091cd231220bc1cc83d507ae0f3488a806909fa11c48a2862f239210328e8c1691c19473e57691b70bed47360428ad918d601f28e5c00d0a5631aa8e4c6871c0646fc635807f238e1bbc401807698d7158463551c79b0a252447985b111d147165448a47151a2a0c6c98a64920b291c4f98a8314ca24144ec51c3948227b453e8a5f120a274a8e0d157151d01de3d880769d873b0c50551bf89fa11da8dec3d90641345e06680ae920b122468b4013802624128ddca890e662a32706ce0d124d3bee77d8d84a303020c56c91808673051c19c814ea343203c5175197a32e468488a51b9907e1fb438151b780fe2b628dad0090af63f4c0688033227946ce179831ea36328841aa8a0aa35f193c402800d171146b61c3831ca34f131c281854ea32f46248a68aa9231245144139197230220ec8d3840ca357080c15051a9901e290453e8f4714bd469e554847b0992469c2ae856117a1469e2fe816917a220145c451a5801a003a8d1c8f511c630b4007473991ea1ce447151979552465c2fe91a1873220bc8c4519f9d0e39aa8cec32f144146661798bca884b20ec8cc84251059466e2b0807ea33320ec3f640a9815200ba8cbc56100f9465652085c714a1464e0ef867ea32306d40d68be6a31f1fe441783990bf9463653d8a89185a2a328c5c80f14e946268ac9154a30f0b0c15d8726a30b27cc505836b13e62a0c5728a20a307170c52b5181836a06b42fd517f899215ea8bec55d100a16828bdc77d165945e656a882ea2ef0f648bac377063545ce33f8ded140a45c60f789ec885710b421587eca2df0e1474d4def950e37bc547516d951e3bec52b4a87a2b22a1a8b5c80f145e281426789d2a2cf459c505516990122a028b2d165151d459e4f98cc314f545964f98a7b1be63ea4505516394f22a044f88c5314114586547863b14c5457e31d8a5aa2bb18ec52e515b951a18ec530514fa29e29928acc80922af202c5444e0f9c1e45565478a87901e2a1a707ce0f1012453e5938a56a283453c8a0515393de29dc7d48a06a2a30b8c150514f901237ba8a6c82f104e0f34420514b86360c841c380dca29331ec4f15147a28e16bc2dd89c8a28f29242e289caa28b17ec1cc882ea287280c4fe8a07140a364c4fc514195162a1c6168a78a27f0f5c034492392461e143bf809711d144f640085a6a27705840c583aca2732024867459f82c215742fc86510b3e164c89c882f226944e6006802d07623f340c3818b1dde15ec0a38d85061e38aa89bc27b0fe6157403284e322621c9428687db0bfa059c89ad0cf2267202460c513196aa44be0b4807ea25b01a42718b98a2570bd4393875704ba381e7e68e06a25306c40d583aea24f06ac0548112a24b1b3435251238df62e02890d0cf0ca2318288fc1fb0706)))) (q (q (ReplayFast.packedGroup 6 0x1c2c2648943241e1fdc35792510e4e13f455485f504f201a42bd818b0751483e7bf91b585fa1ffa4a1caed128544d6377914d0e7236441078b73022241cc92884fd0bea46d43fb83a9075e0a44034818b23ae44d28dacba7201f0bf47bf4d918ae61b248078d910dea1bdc7b58c6b08aa2e6a6c8d00f236a44540b48d90a39314bc29986c6a36b403c22a8aa918d6468a8c7c3d5105d403e377914d23113d164048a8a9df71fdc03b4bd394f627cc6298a0a8e7315842ac857308aa1b2439c847b17a61c045cd4bd397a6156439c8aa90ac21fe492787390ac2364622a91a29a9b403c4f84b9b91e22e6c4714bd38ab21ce423d86f5229a1ce42ac857308f61be437a856108aa1b244a1c8f111c6249c00788df0e7e39d203bc07d00fe01ec03b47398aba156439c84c90bb920669218a528e7320642ae85610ab21ce240cc82f079a15642b98561103211dc03280df0aba1154548802d1b0a23c4017807b0ad602fc0ea814711dd20662ac8471210e15742b0873988aa47222b9c11105ea3bec2b985090aea415c7e68d911ee115ce5c78efb0ab20bd422a8739099215cc5e98f6b231e31ac40c89431c1932de17a83c722dd250e78f8b730ce648f432d48198c5e1b2438382f511c6249c474867f03be483c6af9069128623bc40c8cc097a71a4423a8f708e732e3c77d855902221154364857b01b203445e98cb71a9a3dac78f8f450dee328403e87389e8b3bec2ac857b01b204445c78bd3196e1b240688d4d231e3dac78f870b217e01fc8da865a9a9b0bd422a846f1f9a01a41d38b6704f209d40b38739924e01fc39c4cb781b20bd434884750dde1bcc6488fd51f9a01a465b883d074e2d9c1468f4497a73bec2ac857b01a203645c7811108aa1b245e98d4d09fa3c7c6f6c07d124e01fc89c4d4d85ea3f3403483a704f237b44714bd39a9a0bd4343869108ea2f4c7e6924a9a9b115490382f50d9211cc23a8fcd00d20e9c13c88f3124e23a400788f50a8a1df46a6524b874e09e47064efb82223bec2848bd717ba3f3437886fb16ce05a4925523d8aba48f42fb52538642050418d5249901229e277dcb8f0222492463584551b0a01f403f807b0b863bea903c07d00fe01ec9034ded91ea37b4493525198d63dfa46dc2f5078e3f1446d524f80fe4936392920d0f65492e34882f50dfe11c47e68f71074e2d9c0b086c523c209e446f88f511d2003c8bd893aa4930bd427e8aa91f9a1a441d38b671ee205a43628279236d37960428de4a48f01ec89a52458f0a1aa2920d241149d490e3088a8aa4831844540523fa3da36126c6ca570b8629946c68d4aa47b164c3ff523b904e20bc56a8840a47302c41905237951a2a2454189f322f628823f1c19100d1096e3f1825b089148d606a857a9c6b139471a427784ee0b6e16d82a0a46700bc018801a9bff13946ff523194160d9c51a4e919d2228c2917c2f306f20c6a916c65d0f8d48ae393807d0f6548a62418ab0a44f010c1c68260a44b297c63e89d2a1db1ff43fa90eca4471f1c14287c091cf3e3490c85670c1e197402a87c111ce1d420adc15b00d148861c581449df73bec60c521f949e29247a38a36926f062c49b521d8ac201ea90dc67f0cf61d0c449c89303e548662b581770acd485e5328a5714423fa44ec5215814200ba909c39112d9484650b8a1b185a2872907c383063d483639282bd0e55482e1aa836d1385481e0069206a41301f4903cc190126238c007873f20d148165d8814b07120752901c0810f65480617d807aa3fb07dc18d45a78b4e02845c451fba3f62f9c8ebc1b323ad47ee0b2807aa1e70d2c1a190f3005d46be8d791f7821600ba650cf6b0e0e1e7c65051c394c62a045f88a44a35f20142d351ab948a2a0455e8a62a31f3dac23c85090bed403e0f78a089f2f187c5eb4f4587b245bc6b584489e673ccc3c2877f14f93cce53f878f1509385631785fe99eb2e4c03f47d185760adc15044cb900216821d0ca1706aa280219cc2f91805096613c872a8407159c6de41119e8a14241d0861f20ae080c17881110d0e1bcc8f9918882233d141d0861f0a12080c178883d20ae15d46f184550d923e5c23c84cb0df2044420183ff07920b8c19c918904f247cc15087fb04b20eb42269127029624ba19cd0570792187c2ac918904f247cc3f987fb20822e22088c61f20ae18842ac8339231247cc3f987fb0fa2044420681b102ce475a088c3e9231202041618e1500fa07542f880af01c604446c4834d19d220247994ce994f62a346748a8e8fa3415c2ac91fd058638542f48d088673187c31085590c020fa42058409235e07548fd8339072a20245318a33201e275a1caca35151e282c67a89d885e31bf4380847884073d141d0861f04060bc420084030fa211cc1ca8708a2e718ec52f47d185e23d141d084030802080c30f8705072b46245b9913485e3080c7a283a120ae187c2ac8de30a121f448b986870d2211cc38491a7231e09e4107872705e21abc1ca8ba6a31f46ac20681b5231d46ae04280810cb6318403e51a790021ffc17e8b88a2e73d141d090570c3e080c3e885590e0a462413c8673041e1c9c20686af0ffe458e17e807a8fa3156417c87d10d0e11cc3ff88030e111f4617c870510061ffc339918884073d141d0861f20ae080c34887d107920b9c150914584f2) (q (ReplayFast.packedGroup 6 0x17fc8f9918709c6139403492210019496682b857ea4a7415c7f8523f82d22bb413883a90bfe415c0c7923d89fe18b290ec7fb0fe600bc474803111be0d2c596893a9833156482b857f189a15da178c1110dfa1bec8c486711c72407460c90cf1506291c178862f0ca2336e7a38a6485e319c471c901d219e059c17882f50d3607f490e855d0bf22e9c2ff84e300d23e9491088f685e319c471c901d219e059c66d82f10d35336e1f4840b23090bc64ac82f103fd306660c91890df618bc3388cdb0ca22a5c40491c2a44306c491e4c19a31219c437d86fd02221b24910869b03be07f417a8c19247e487690e8167174e42842ff880709c6102c7d2523f8ce2336e80e8e392265306617a8671203a38e42ae847b2142202454089f1148a306450f8167042617fc66d84e313ae01a403d8103247b06340575221a3121bec37e81110d924884338869b12b21c9c3bd91ab901246aa7d8c2f91f6140763d1901c9b6b461c6da5221a2d21bec37e8111244148ae4048a44a44315743388e3908f61a6c70d81df12b2202439389f11412287c3d182131256306419683b102ce0fa41d54cc9999207fa71cc4e51c7143ae1ff90ea85c31004170520986ea275a8f7c409001947462bb857f01ae17828e3c61d1ee111ee701847b23472014866870aa2e709c482b514183c208340ee500f82d20ea264bc067192d3fc62e192089ebf471c31d89488e171fcc348c02f0b551a1e5b383ad057609f22cfca8113e228cc50f8ff1141112fe14d83e688f71a2c5c9803285e30a6c1d5411188f6044430f850908fa11ec088861f05b614243788476822311ec2cf8111097e156482b82f10be209c491e87fb1ebd0bc625f855905b6167c23d82f120ae11542ff81690d0e1a4433991a28d231b2412c91408d0f0b6c178870b231112fe34882f18b3e11ec088868705e2156482b84bf0be248f47afc279201d12fe23d82f10ab21a1c82b859f0bfe09648e842f185b61bc425f42db85e20b6c3484de3901e45ca348cbd708f514d60229220898f355c92944bf97ba11ea16dcf5f0d221a1c178859f08f6142430081111bc62b1c31283d519fa210416d8477097e131c8f687ad0a6a115463091ef099215ca6f1c2f10b3e11ec284860102221154915806902c2063c32a8fa507521ff417e85ff236e139413d8de3171247ba29ac5350bda17c491e522b822211ec3438f5f245547be03d91ee9ebf0bc423d85091ebd2a6e7b882f5051e2a6a178c47b0c3e044417891890c3e415c8f687fb04e205a47bf522ba31247b612c82790be21394138922b075545162e68a408ae700cc01785a885e311ec30f91450a12044422a857305e247b48c4523d8bfe09c417e91b6a3db415c13c900f0ff609c40b4923ca28b11ec30f81110d0e45148c4900f8c3e415c39585f1201e09c28a2c61f228a415a48dd08b07550af615e82b912352c061ea8b009c1b33044eb459f88f617ac2f385090c02044422a8de31f4a48fc7068f970c3e167c17e8d85171247b2706c5090bd63e942f38e0d08fa403c2cf4e0d8bd6415c13882fd1c1948fe23d8509022217ac7d28de30bd2179c300845524b21fec17e872b171209e482b923ea4b314242f58fa50bce0ebc2cf827920ae2f5a92bc5330f6149563088a10a4a30e9c159844485b7422c16d806885c30b8422452098b9a28da78bc8031e2d481e51091fb98fa27626f6c7310efe2d2a69dc80f1f2628ba650c9fb03de278a54dcfcd074d250e1e482db84ea0b6a478c22305891ce654d835b06be277a2cfc6870ffd11ee650847b0e7204444a188f10b3e482469d8c6b0bfa01f403f839f0f661ca22cfc47b0b3e23c40888ca1128611546f68d3b105e31ac9034ded88f623c465087391c6a493423d859f11e204444a184550bea20bc1d482fd240d23c665087391bda23c417884fd18d617f41cf87290f9e23dc413900491e337b40888ca11286167c23d87390ae60ec48fd87f30ff634ec63588f1006200bc46f88e3069607bc495893a9a771fec2fa8d3aa3f7115492184fd1552421492185f5201e0ebc13c827b00d2062c91e91fb239537b639c925105e213f46358f1f105e37b2928c47b0b3e250c2b98111105e115492885f507520bf491e5209a48613f4904522b85fa0e6c915524ba49649322cfc943194204442cf8f0b24a2492e2fa900f0751167e343894319421ce4088924309fa421492185f5201e0ebc2cf8279036601ec034818b015d167e92185f51c6a2e9c1d7827904f601a48e5859f17a1490e2fe920f873e1caa904d08523ff38d492685f51c6a483c3fb83af04f209ec034859f03162f4432d81b3015d250e650847b0e72115457685f70bf2250c27e84e502ce47fc92182f12411490e8ff857308f61154576923d91e2238c4748c5311bd47fe65087390bf2059c850827912862bb4493807d0d0e47fa8e7cbf114c946d64f5878f13d9328639c91cf1ce631ac65088f4a26b17dc2fc84fd02c201a26c8ca1b07de28ba650c80f11ed2e6e0178031069a0d541a0893a88f7364489a847b0e171bd437b8ca088f7364489a86730e7215cc08886c90e1648f48da8b9b0df211ec18987fea47b19cc3fb86af105e36bc39283d709fa01a25cdc455236a2e6a4a1c739231e4282385d1350e161be47b592508e17364489a86730e7215cc08884550d92) (ReplayFast.packedGroup 6 0x20ec890827f158e45f61e6882ca2430dac3a788e510ca41be060830a9f3707bc1b5867f1f5213dc0438f9b0f2a23841f988c9233d23861b5886911c241b43a74f9b83de0dac33f845f1f523dbc1b1906f1f360c2a5d5c61f204a20bc0588baaa1f303041da830ca19b40942ed8f14a0b722f4234502393d232c450b4c798baa45f2178d0cb0689096e12d902305e1318639787c085e331e412d8c6115a22a345418a890efa1b24178872f16a605844aa92370dfe1f042a28a4698c3096c63090238eb60bc27ffc0d12049318663c8fff0dfe291c5418a8918c22a343be86c905e21cbc62c4fff98f228d46308a8d13e60b545418a890efa1b243e1872f05e131e612d82f118c21d6c39786c918f21bfc799880f1ebf2a1462c8a4098f3096c1788b5302c231843ad872f0d923ccc7af8955101e46845428c7913d93d7e799880f1c0727b450d8cb114f9318612d876505e12a862ed8aa096f703f40174aa18ab22a8257ac72f15e92bfe4fc8355141d26e64fd8355142124162ac80d924b11a160af85f889e302cc4dc425b8d920bc439786850d1e24148c4875d1a821d7c0b6816115fe096c17c8e0321e62dec37f8c610fa20ec470e8f5f137624f44bf8a83151e27cc51a8a0b151a207c66882d521f213c43e1842106c60ac43c390229ebf202454089f114662a2c16a8ffe98c30584300818f07520fa4630880922d22a2c8b0878510712dee7018aff0e5e3d7c82d8a83148e29942de8b7b219943ce84588e6a0b720245408a8b0f0a46aa7afc161031e239c7af4aff82c20bd47e691df0fa30eb438d8afe84b70bc48c48d410ebe1d74482868d04b61bfc0b0816d0e5e1b243e8839920b643cc4dd893d12fe2a3c4f98a35230a282c5108a8d05aa0edc6898cd107da0fac3e181eb0a2e13c44354399a1162bfc38d891b20820e62879d00f0c5e4366850855d101245823e8c601031e20f482d90d9230a0fa43e8865505660bb286cc809150227c450f8a8b0f0a2cb282dcc6110123ad650f859f07de28ca12dc1610e5e1b2482d908b04b62bfc38d90411efd2bfe7c385fc877b42842fd87fd0e360eb212dc70902da1b2430081890c42494c099883d04b60fa4201840115fe26ec49e897f15062a3c5238a0b144246c454690cf103e2b6c8ce832d199e14441de819d0436086475a505b8e5e2a547af905b15062a3c5238a3514160edc44d90cd21b2353c3088a56a1b318bc2ac855d2306473a866cf872141416e3978afea01f399c4048a81143e28cc3c28f929ebf180457f8c61951e28d444d8a0a95ff20245408a4515161e1462c490787920a4c1d3490585e21d4c8c448e785f243623e8c445089207441c746dba0ae2f9a344d1cb15d911ee522848914c50e661f491e885e3044417883990ce21a6c910847b0d121b6c5638f0b07ae01a42718c6b249d1b6e338829b23e647b478546898ce21bf43e789590e4d11ee8fa882687330bc4364839908f61b6c3fd868911ee239c37f914d148e05a404d8a8915062a343be893d137618043118ac707aa09c48e28cfd07d21f448908841199e14445d28955144246c48ce8acb0d46067491448e788f623dc0b4839905e2453456383d519fa21044aa92368db711ec1cc82f102221a6c0ef922114161b6c37f81f9238a2b1c701882f1dae288236dc47b05e2044434d92210732256491b82f9229a2b1c14d8cfd074e0ffc420447b88f60e6479982f1102e19dc36486db0dfe4534563861f04fe0f547f88cfd108204cc48283e907fe203c41c89af126229f454288f5143618fc32088e70d461a9404d844f156124163fd83a902d2241a36dc47b0d121fec1cc82f1229a2b1c1ea8cfd10821b6c49f887302d210b413846db9e661b6c1f483ff1c3647fa36dc7fb201e487223dc2f102221a6c1cc924b03f22b1c8a6439985e21b2437e86fb15a2496c3f987f90ff61a241cc8a470b9a11ec5c78c3b0c02187c05884a38ad2295a23dc9f315122a0c52385cd223223dc0b48a0b08f618bc25183e9036a461420490cf0c9e473a251ca0b13e62a24541911911ee026c51a897f127a26ec1d7827104da31848a08a21230a084c36d83ed0d4a14742418aae88f705a452385cd146a0dc4541897f127a26ec57685ff0c462b1c30f84e904fe0f5413887d114ae020c288904107d21034136847b22822994244858b10b22fc40ce8e968733496c34482f10df60e645c78c3b0c02187c0588ff10ad236f21ccd25b0d121fec3f982f115a21bec37e81110d920e642518aff104e20bc3f083d707aa01a428785f5120e2414630840b23dd31861d7905b21e5241670e880f1b22241257fcac70bd60f54138885f0fa21c2e00689068947193c8d443998ff61fe43f990cd09462bb441785f9005e237c47a88e900620e6457f834b1275128e25187f90c46187c630870b1ebd4336041808500fe05a457685ff158e1a2c138840d219a46a292dd25b05e21bf4088869b244225640ff829b24bb410447b51a99bc646a292dc6fd24970bc4088869b244225640ff829b120e410617e9040a4432e3c0fe8ac6a3ff203c48245f3901e29f2178c2f1231219c48ff88f70ac248846ff85f3230e06d486751ffa31219c4178925b1bfe17cc8c381b5226517ce6ff924d0be617a427191ff2495496e8c482f110123e1c338892724430bf40b4923f15da))) (q (q (ReplayFast.packedGroup 6 0x1e843d191f50ff217fa8fac1672265381e17a8e0700d145fe64b8aed200917b63fc85ed04b1428e150904103be31bc4794ff9879e0b9413c81f705411f4617a8fcd0fa13b766fb8665159a144c46782109a9b15740b482fd247e2d541d7865104f600325b7c2fd247d23863ca8ff88e3f36842344285900a0d0a108caad0a8e0704334420384b61c1c10182850a1e084430f8c388423096c10892488733415c851421184b61c1c10182850a1e084430f8755022220bc812818b2105084612d870704060a1428787b70d922dbc470872f0eb209746a6821113d61c7c501421184b61c1c82b86c907324784108439982c20f2c47383989a9b415c2ac890501b245fa470d16904060a140888b6f04b61c1c28787b70d9208442078809127226dc4f888e1141235341b58fa91dba41b4185830709ee05d42cc48e1954248244705015900a33e26d6c5d1130508463868809127226dc4f88a33042236b45048d4d24a536b64f88a3306e226dc4bd893905fe488455089d7198207242e88f1b083605e48fa4b6f96de45a2287c75709c61534237861d0a1d2dbe12d8707050a1b24404883113e21b3c5b7890898f30234047841e941b107c7e682f507d23dca484c62f22c231e450f428584061c3412d87070f6e0a144d5892d13d629cc5279169102e1d54088924f0b86388c80a8a0303de0dac7d4830705164482142c28504b6080c38384a90f6e1b2450687550222493c4848929134e29344ef8c39a10a36b24efc5c30c02159c33284ef24963e6a484c7550222493c3648c3913c6170c711901513b6242456889dea21f003446f49098b86261c4a589090eaa205c38687b71bee0d9c836886511ca1d3c834867d110602e456d8f79061130e63aa8111249e205c38684a90f6e1b2461c899b123a40544fd8ca1221e494e7d48371060e0d8c76e83b509ee39aa80ac7551aae48dc17a8d55158e1f3c13c925320c930e63aa870d0f6e170c5988e23245230e480a86011f361994925c79521af144c3515015902e1edc91b90d7166238744fb906d03de44847d44f9b8c022b1c2b486670cca09fc80a4c39842247cc2e18e231662205c38683711f3637dc8fa83e910660fcc1f7924b0d46180461c85130cc9494e2f883aca49f1d54271854d0c46143a86bc83b21ad492e91b89f505f244fe7b98daf227d48de6ab882e9873170c434885306e218045638667198209fc209803b1d7e078c1214a0d84b649245068285245235e491b825b04061c1c36488091466170c8f08e2318720d341af836b143e28247f38067040221ca61cc97b12721c3425487b724960f1c47080670eae138c2a6850f0c0208042b485670162117c1918377143e2c7461c524b927228246a68d7b20da4482470c8e11fce0fa45728a1ea46f0a1412d82030e0e1b248f092291af208448f98b3106e21c3425487b710123e6c50485c31bee388c8fa83f310664884351875709c6153428786010cca144c56052299c6648762e1899aa3eb20e48e787951d1123861ec82f511c22ada8f7c809136d47167e682f51ee70ea4470c3a702c247d2142c25b04061c1c31791ef050a23848ae855d1757428413c83d5208223a2470c62f11c218ec4f2855d214209e41ea904111bd23865d5837106be0dd456888e097571b245d58f73221f2b445124f738c7629242ae862f1ee615743aa862f10622b943518a1105f2428413c847f100a0f546d783ad0b5610240d6910e9ee70fa41f78a1105f23d866d790a09aef07242e88f610cda13bc8344bab8eaa2eac048808d011e170c568866d132618046bb4bab8d9208448f984a9175607b476e845f0c7618fc3208cff1636124c90e4bab8d9212a45d54285a2d20a14506c80913e10a168f7862f04b6080c383828506be0dd44049161143e3dcc4eb48e18c5e28344e2863b1ee6289a142c6c9042247cc598870d09521edc8e28809136e458452a8a330c7e19042e18bab10d2013c029851903da0a14429867f048608f422f803b040e084c470811d143e282405a880505e60ddc2b483470cbe038c0914bab842247cc598863b0c7e19048d58bab19fd4716364821123e62cc42548809136e295431f91c51062473c7b791aa842308443cb86a4a4430fa417a8fcd074e0ea413c82010d8a0c8290ec8310d4547fe27c867a9fcf0f6417983ff1fce0e9c8fac27900d147ce01580290d4d47be317825b040649248af91e98aba428413c83d52082238a850cac72141425e271850e97572c6c106420384b62eac40791e90406462430f90970fae2e3a8f0c6c908aa32ec16d420393da29f453a893112e626bc17f8a512312205c5688a2f0b860dc46fb91e110721e543cb8203239e3a22101c5c308ce183c1014e89959a0f147448aaca3c30bd41e983e91b223f6c5ae816102d247848f6c28f040147a640789ed14fa096c53a893112e626bc5d5870709521b248c48ad1145e18ec31f864106e2297c8f68a51238a20c43528f6f042247a28f6c61f212e3d4c3eb82daa3d33afc8e7c8c90a3147161b886410c7e20dc1f88f6f235633fc28c81ed050a0a2c42b824312ba00ea8d5c6411d7d0836003820d09261a9a8cfc4670e9219ea8cec1c70cd946162e881289757096c3db86c92312205c40789af12e624c453a8a7d140a27b47d481ef06d61cbc088867f175613dc5288f9b145e) (ReplayFast.packedGroup 6 0x36c36487070952016a6c6c3c71d06239a02dca8314f627cc30085c3078e25fc49e89bb00b6117c2b480b104020c8c1bb8b9394422c746f344539726114c1ea80db158e363a69acd8d1055114e5c980db146a2a0c12d8d3502f608449188453167236363eb882e88a7282c3648a7b151226644bf893d1376295c61985c3041a184c42e8e850e02291c2328c6f1b1a07a42b5855d017217dc42284dd08a53a165058a7b13e6459c0f7902e841b170c54486c914f630cc505899912fe24f44dd87b7041908465c787d71d9d05ee06d8a89146a096c53d8a8312fe24f44dd87b70d92180430f8623158e189452b827f0b8630cc0bd8a0b2462083656d8c77148e1c044f9916703de446422f8edd21f22174566811d117e211446782110c7a08320bdc0db14ae170c40b82f502f60eb41478af91ee105ee06d8a8304b629ec52b827f0b861b2461982ff1d0a0bd40a8816902f6452c383417b85fe1b242e1827f12fe24f44dd87b709521c044f9837122323b7474481c702f6106c05883e915353a2642e8acd1d1221a4467819f04213b763c886a30a363b72742c93d13763f941e24d359b1e2ffc5634b9381b6096c53d8d35151e0ec44058a8917260e6414b83cf141648c4547880b15120e643ac80670ab220fc1848307016207bc4f987011d0617fc272854f0fda1e8c8678cef00f53a0e0b488f69727295c6c783b10c023a0c7e684ff1f0e2e4c47b4e83941648c469f8307148e07bc38089f29a6b036c69a8d8f95da23da69aca3523821edc69a8c3911ee13948cd8b929a6b059c69a8bff0db534d60b38601151e25fc49e89bb14ae170c7418a0b05ea2d9c0d888f70ac202bc2ff818d247930e686788f704f641025ffc27924b91f860da8e848bdb0aec1d4418197fe209c5878d3503024454812439b8eda0f7c41642db83be0c32101c38303ee098206dc25b07360b6c10180db23161c0436485ed0ab2187c5848ecf0fae04445c7882f0762203c5178a0506ce353a2f6c7b70c5e13e440b880f166226bc52891952145036e1cd825b23160b6c12d82030e020e6c3f08aed0bda15645f385f71a0a05847b587d70aee40945c780db0bae46a22f6c7010f6e1b2427c880f0bd9283e2328fac8bdb2cc440b89af14a231bc5f982890bda184c3078e6a8fc3180430f918b0bdb13e44078d3f14a113e64078a40884b117c90c439b89f20b6c101825b0bda0e6c3aa90051872138c63588e287371c0484f839b147e24b44d5875502221c3440b87b70d922e3c5018425149e2c244178a2d204a0ec41b38d8e884b26a483a439ba13e1d54088839b105e209c81287e10316425c841439b8e0208c4364909f1fe247cc719839b243e194421284e318d63612212cd85239609ec842904087371b24598870d102e1edc7119075084a20e41f4839b0f9e2ffa1cdc7550736283c89f44258ef61e543cb8425141f138c63588f2884b1d541cd8b8f0f6e44fc8ea84e50a9e109450750759a7e2fcc589861320e9283e0da89f924a623cc511906d1d0e472c5668409114a2ab450782d918290e6e3fd8727073620ba84fc755200b2b1c2f485eb17570f5413c82590ff60eb22f6c4f905b6080c380825b238617b45398a3d149a171c5f891e914b517b62f6909f175517b638091c30bda4012851c46517e631bc4d491b8a00b1c048e18ff1200a2bb42ae894917e223ca27cc25b05b6080c27c915f0c5e47a227cc62f23861d54088870121462a5c27c51c38eaa04442ac861f17ce17dc417902509c60f5436244f98e021d5408890a322ba1b2438688170e021edc59890d524b220c455e84f9149146e690c9074a1ab18ec51c45ed958e1d542f69004a14718bc3aa855d2146187c5f385f70aee409427185d7246e3c52851c62f0aba401227cc46518de34fc5f9921909f241d61448e6aa00b1d5485083d505ca09e485190411b090b6e16d91889f770fa41a042db84b60b6c924487b900a21ea16dd22b20ea080c38088090b9a470c16d8beb9a9a249a16dd22b1012173483a86c904061c045f582db1502470c50483e910721dec802892715da3e548e5840908022a54519883f20da0fa44db897b1272026c0b48aed1f2a31ac5aa91cb09c6153c20490d5143e1cbc12e8dfd20d22eec0b684631f754016380825b0c02415c332875905ca09e429b89270fda46e4214904085b72fac1018ff905b6415c2718c6b20094966048808b133e122425b42db9ff20b6a915c2030e0248aa929c9f906ce2bfc511924b85f20ffc3e8d08b1ee50e8e2ac857685b7415c8e28e0700d20e8c48287d105b5114e241845297d71c3412d82030e021edc4048939136e29e45228a5517d6171c2328c6f051234fc90c84f91cd53fe63ac8ff8a0eb41d48c4523f879e489e0fb8c34a29707dc8a551f580fe13a28bfc039097141d6317825b04061c0483a872f0eb20e644048a7917d72a045228beb14a94366271818d00d141d6101870121b218bc1cc8ff905ca09e40338559200a05a417e923f208217fc1e4829b09ca20fc2a787ed21aa41d4677840b019608bc91350d98c5e45fc86c862f23ea09ec7c3924b0c5a138c2ff81692009492e0c681610bfe13948028cef85fa48fc677800ca3eb18bc92591f50c59492e0b0818f075a41043fd8e39203a491a910ce0709c61caa904c1610bfd47d627187290e56)) (q (ReplayFast.packedGroup 6 0x214c917886907620b34210420d83921cfc1b988ff0ba2371c0ef897f127a26ec308820d233e15a45918933198202c41d8863d064634dc1bc8a20850b072439f837311fe174449e89bb095217942c1855d050a295c2ea857d1ea602c43008129126635dc01e83bb1ecd0a161b985d10e7e1844106919f19822174430871911b2215c326803d2235084605b825b14f62a3c02d8a8d0e061c143648387050a3bac6e381df23c22a8452b861104210a165418b7123c2077c87e8a570c22170c108c93307622be4191420d8c322fda05bc25b016e492208bc5b914b902de12d805b0e0a02dc08b8e6710122a048b08a630f0a35f42dc8589021b043441c411780b602dc12d87030e0a084408b41818ba2274208bc6c90302399c10691690f0a20244eb8a0906da17444a6847f022e35e405f856b1966328c33c865d0f81084612d805b0e0a1c0c05b81811cce08342ec855d0c5e396c404893912f626dc5408a09143e1e1431f8355224a086c10c906d129a46ac23f811714a906060c08e67041b45a43c2880910722a1c1f48bea82f7176477c817a830306047a2916907060bfc2ae8583095208c43648785101224e44bd89b713ae18fc32091e11cf225346be82070422287c1068a550baa48fc82b857684230bcc4029076841b325410d8eb719fe013c58d921b08be124a0c0c55d0bb200fc77c817b22d21764317855d1e8a47844a68c83190d05ee87e8e89221a45ba086c3e9040e038c195801b143d02de02d825b0e061c1405b924922d212a411886c910122a2c49c897b136e28cc3c2810d14120d9c89282071cf2253423f8a8720da045c807883907d20fcc1f8817b1c1e16e42c488e101c621a41a0885310ba0e0401e8f5d038e04a44eb417b8ab217544028d4d1711045e3179161121220d42ea8ced0b5104364048a8b0f0a28cc8f0894d1afa2a8423f820705ea275c543810d0c5e403c41c8cc106f20fa408b860106823ffc6ef410d85ea15641cc8067247e0f3c13c91c506f20eb482081ad021a403c8b085d50b4502de12d924904b6016c382870302f645a43648d7910122a2c4a687851cf228cc5048367224a26dc4bd89391d0e41b442e80b722c2383c41c88e112020fc443440b7840e1e142548583016e403c41c82f9100a0fa472c8f7e816f1e1473c85c30c7e190443480b7059a48b20bdd16902f618bc9248809151628cc3c28d7d201e20e410382f506f20fa408b834101c601620bdd2490d9235e44048a8b14661e144a68d7d040e05ec02c916101c6403c41c83791f7505ee17a820715161e1473c85c3136e25ec49c84a90b06045c41c8b830c8202dc3009072816f15a42b3845f0926230446388bf10a20b3410b87c3108e1d0c05b885c822f0fa41f78a1f06f20a1206dc185030e0c7202dc11715a2036c08b805b0ab2187c69a83b103021f5c088817b141648c46a741818c3e060202dc0db146a08343808a470462016c317825b14f62a0c4bf893d13761b2452b918308ca31bc5f98df713520a2442e886110ae05ec50581e90ad602e405f8ef6841b045c56880db04b6016c08b8707095227cc3178a7b150625fc4dd86c9146a0dc48f0820d0ac6156430f857f1a6a3d4c2bb80b10762299477585db13b207245e3895d1e3619ac094812303360a9c11d82370cfe1a946d085171cae11a2106c0db146a096c08b870713e60dc43648a5714f62a0c8f084a9102e24f44dd87b702f6282c8b381ef1f52114c27b82f9041a1c34108912107d2473a106c9f30d920dc4742820c8423493c89f417b822e016c1e98211158e17a42f5817b0eda2eaa08bc05b01b6045c38083331506291c3178cdb151e193c32890cf080245646a688f68667036c12d8a7b00b618bc08b8701148e2a3c5418a350a1e20fc8f08333141648c466d83b710162a242ac864f0ca2433c16f87a304f6151c12e86211a9d151e3f68ef30e510cce53d8701148e28d428785590666474482b8ff923810cce53d862f148e143c87e89d919821804199450f8b9a295c232916c822f096c38384a901b627cc547805b0c5e29ec49e89bb0d92151c08b856310ea282c8b281ef06d63ea428787490e96422c33f88cf14ca3bac6d0901b170d233e3278651187121d653d82f5078e21d48f083339ffe23da08bc05b0c5e096c06d8a8314ae460c3088667022e282c1b58c70822f3a0c17a83c710be0bfc207862f11ce2d9c51083e908020d7c10990cf0666193c0ca811714c9151e12d87070952036c4f98a8f00b618bc53d8a83127a26ec3db86c9146a0dc48f08995119e151c4ec8aa11216282a2a3c5d11982072430a86170a8e19aa467c62f127a26ec52b9183233e18446fb86650a8f2b3446785470a2e435a5c9c83b105a11340e88b0e88a729ec4f981ef150619fc22f897f127a26ec5c9405b80b62b442294e898bb640226c7c56714ad016e06d805b1b1d36361b689d880b7036c547845300b6295c82b915907922ffa02dc60101b6016c5058a8f04b629ec638836b13e61c0469f8a4698e329ec2e18a0b18ee291c38089f31f5207bc40d830680b7036c547845305ea0f1c02d8d8f10eb415c4058a8904f23a0c1d6405b81b6363c06d8a5708a60f1c547825b14f6180464b85c31b1a288402d834d06be27cc3808a4718e231ba02dc0db04b629ec02d870110ea291a02dc45304b6) (ReplayFast.packedGroup 6 0x17f432d871b20310cf639789d50cfa07c41b68977126a26cc3ed816d102e294c23388830fb221947de882b115a0cf4420490b8d92281c762898b121a19f43e18e791afa0a045dd889291df180430f8ac70ec6233a383c06100b6453438380170a2e0184300861f119f348c44f8ca31b81227e40789d28e0f018402d914d00c22b1c311861f0c02005c28b825b00b61c143838ad50266209482588ee90eb170c4e4482584f24102383c06100b62104264c623210a20a21a4c2b9045d045e33e888301e2362a00bc25b00b61c143818061002e145c1a48a030be629fc1c4840f022a1b2408b85ad099a176c26485d9149e457452e8589104a038c383872f0ec21f6c0b681d11baa02c40bf856b12de26ac33e888321e603c450c4707a12e45e208bc389007e1c1c8ae8a5d022e47842c480e30b0e053423f81b9113d209649686010c3e2b1c527827f12291c1e1c4803f0aba1c1c3b087db0c4a07440a7814d01aa05fc5aa890a8e0f00fc6cd83890c02187c52785c311d203fc57c814a8693096c02d8705002e0e24381803f0d921c1c1a4872f1b2d0d2641287070f0a096c02d87050e06018400b8389007e1b2449983490bb62cc47c68d7d129a04cc10389490e62297c31d8d8b11c2123c41c80e315fa0fa400d8a1a8693016c12d87050e06018400b8707104a24cc0888389007e0d241d18a911b82233c398887514be14dc31d8b631b150d26412870704b6016c382870300c2005c01f8348926700fc2ec8d9b06931e1420782310d92180430f8623158e09fc6e085c31f1a47cc6be88750a6e15443e386650a220a941a448258e0e096c02d87050e06018400b8389007e145c36488250b5a13342ed84c90bb235f410389490e5e24cc56a8623212d24ce3648d7d040e2cc4499882e92931e146ca867c92670e2420781150c022b1c13f82e304c223f44998915026524ce8208948922b18ec6c5901f0cce05bc5b6482580c2005c1e6870704b6016c3828703007e209439788ce921715442fe85f915524032412c825105e0182412c70704b6016c382870300c2005c1c4803f0a2e188c563876305c635f443a820718be1544130852711fa1ca2383c25b00b61c143818061002e145c05b83cd126a26cc3648707104a16b42ec915b14c21624351848f0922038c352820715fa43ac50e48258e0e0e2401f86c9104a1d843ed81d1029e053406a817f01c6294c8f086a31b1611fc53084d316aa1542412c6c9022220bc3118ac705c61a94351820708fe098426988fd18be154429387288e0f281c4bb8935136612a436487950f2e1c1c2d685db0bb2294c8ad8a6113be388c6c5882f0e5e1f6c33e906902da07c44418acd01de2ab2383c7970f2a281c1c4803f0e0e20bc3ed81d1029e053406a80e314a6362c5308c9b1066323450e470792ee26cc25486010c3e294c2e1870701c6362c53080ff001d1c1e0a5814d016206e42b686670cda119c3208ac0802f1c1c2f9805b1082242c1d886c904b61c1438185170e0e02dc799803f00c224543978825053e35840348b070a1631ac691867d1832005c0f481f123421b241b388cf224a1f042ec8029085e02444a6880f14be144c52889011d7d245602d88411216018441386232109242e38385f304b6016c38287030a2e1c1c05b8061108220a43978f33007e20ac300861f158e09fc6918915119e449456185ad0bb200a400b890a922b255c4c98915144a28bc2e18121073a159a485c80f14a2297c31d88c5120237dc41c83f11e7523662ac8cdc8e0f2364383806100b621043ec88269213138c84248d98e0e018402d8098919f1e1436487c10a6e21d6364878523c2337a429c7db105d1c1e0308ac707aa1c1a3f6ca2d06ce280a383c05b00c221043128d308af3457441c450f9082143a28bc06104b6016c38187050d92145c1ee83830e0e15e43eb470787ba0e0c01f87070faf20bc605831b0e930bdc49f470787060f743118ac703ee0b8c1019177045e0afc15c844510420a82344c579105e1cbc33e81df0c330f7419183dd105e1f6c066893e8b4705846eb8e068af30e0c1ee861f158e18940fb91ea84ef0e0c1ee803f04ee20bc2bc87db05e6034c0e88191029e37542ec912684ef143c1ee8623158e20840fb82e3040609dc8bb822e8af320bc8d680d30fb5145e030805b1082145c2a3c61f1845145e030805b1082143c28b880f07a60bd44e98a51105617443008623158e15a405890488a2f018402d884104b61c141c38c230c462b1c0fb8fd48a1f3a8473b421183ee01a205bc80f1509018612d805b0e0a1b2405b8a7b151a2a3c030821114160a1452b84538ab2462447b816908a6422c2718fae88a70bf40b4904107520aec13c840320ae1a221cac8f702d235345aa84030802433a199c96507310a1639f86110b86371c2b48305103d08465468a7b151e0e0c6e3820d83be21ca030c0b700b62a3412d8a7b151e1cfc541897f127a26ec38184a90d9228d40308a0b24620edc56181f119d2478444d86010c22185430b830914ae218456680b10ab222e42bc84690b5a176c2ea844f072a29942c386a7055a3b7a030c0b700b62a3412d8a7b151e2a0c38184a90e0a08c4364821113b217440e483731b8e077c8f0828514ca083452b8b2300c202c48e3902480c325fc4dd823102520044030803d1442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6e0338a9a9f1306d48e64f67a1ba05226e3c6dd1b8d32663018c989ecb0d9c42c4bd984522f6277cc7fd1df1219e310886682f7155c0bd420385c6080a638c69f18e13d163fc91a29e331fcc88e4db98aae36e2782c58322093bde28690449c9b201472640758ab601d276ec5591f5d39664028e58963f200458f4ecf86d63c121cdc83b07350e8e30f83a29d7f0ddc8cc4541900615024d6c66f13593ade14f8f889d632b3442e8aad0af22112600c38918013a867b1846a9d0b0304309901e9d07023404784209cff1d6c7584e678c7a391e0e086668af31e242bc479787e21e5c41c4e0f8d9a388c8368b2310ba21a46efc7931b37086c35249038e9a240a42dc75310b50c6623f83189b2f03b46c54d95a28e29844ea915b1c8d3636280877296971cc45a547f18fe22b3c2a74d7983f609ac13382dd045d35b6854903a9957077c65540dd814605fc06e4d4d8a1a14143f84d0597d20512676ca010e622812674c623158e355c14e882899bf33f460c8d5699b70a7481b8cdb063533765288d8b14bd336e05280dc99170afc1174c8795161e145474c838106480a3bcc50d0ef116d652b8a650b6a2762638cf330efa2a22634c465148d30e60ef80b12365308e2ac861f1a0930663b78623104d0d76076835d0661137606084dc98172b1c41081fd0d352fae29684e89757286c52f8ae713a52e1e0e489d296df07ec8ee49df87c6277a5b6ca2f06b6286a5b3c56506112d8e86683a295f328444fa8ca313852b8e2718724958313d48ff49df83ee48ba4cac0b1203d25760fc8e7e9293188482b8d411cfe0a3c393493389ca259248ac1a703620532485c00d1fe6238a482c383232123be0ba83c091cf138c57148d985c6110a467cdb319aa409245ac07b111f15845b7485b8ce238e2199c4e506651f5e12e8e388e0718042fe46898b0a1a9a28cc73d0a31096e2f59172843b2bf435341f38e4e1fec1d7415380c62412030c7f70639016e07f802e802f016c00b8a8d04b629ec54180610e0a08c438186c902a6103c10e8a8903e6295c2ac861f0d121f5c42d8c2d08aa15fc78a8e3b157e17f242dc5590bb615dc22a918c8faf005c3448a0b00c21b2412d805b0e0a08c45418153081e08740f98a570c3e15643818111105e0e8c2bf83b10bb602c46c691808d13018400b86c904b6016c38282311506054c207821d03e6295c30f8a7b07ba0e0c3eb41f3951a2a243be8a7b0e6225fc49e89bb0b860484412918d0f862b2c22f828105ae076445188a5108a22447378adb03e508760a9840f002e096c53d8a8300b62a344bf893d1376018440b87030e0a08c436485e50e1a087450586890e5e1f6c0b6862510b6295c2ac88670cfa07c441291e11ea615fc78a8be71c76196c0c98f3b0f821f243c38d6c90cf035446c485b8cfa07c4834846710cd20963c486a5054a1f0a344c06100b61a2430f914c8d13005c10e8a0b00c2295c34489d9017e0db44128a0b13b2402c52b4689843a054c12d801700c2016c381870518a21a241c4803f022245e44178065212e10ec2668c8a904b31a48c047078cf215aa344c623158e2b545ff4579842e1a9228bcb6d0b1109de3c487b91eca2ab210ec153002e096c53d806100b61c1436483dd070609dc3444153802e096c53d8a8300b62a344bf89bb00c21c0c254870504621b2451a8841067a2a24398877d02a6282c9188c2d158644943e0845503be07a40f882070a6e150c29e87c319a60b1c166847f089e145c52b84690c3e3d4c45a8a6510e221a460b821c8a2f25fc49e89bb095208c42e18ebf0042276401f826109a60e042ec8a21182e29920a9ca8d15121df453d873112fe24f44dd82ff0a8e295c090918d18661f0c3e08cd31596117c16682d30a7a07640f9888f112a21c445f884510d2219410e815309250cf619e84c889bb02e444144c98992209a00bc25b002e13748c5450f85060a0449544dd802e096c02d806114e629dc3c284dd0a1e145c3ed87630ec215e441c83e9227e05843fe8dd7123515e6317915f0aba428228bc25b00b6018400b84dd229a143e3118ac715aa209447144dd90820cf4264914c84ef018412d805b0e061c1413b850e877b13742fe433d8fb618940c0c7d91055045e33e88830cf5005e08b85f30d92145c08b8a03002e274402d8a7f04b61c0c030870711de1cbc3ed816d193a0cf452783bd0d921f0c8f081811ea60a9c2bc43bd80c2045c02d87070d92096c3818517002e23bc50189d114fe1cbc64e833d149e1f6c0b6878d0303280c3648c9d030224b44b78ac323c219ec0f88f53204a457478a8be71c76196c0c98f3b1e3226c219ec7630fb60db453f892d12de26ac05f801d0fb2058441583bd108218bc4738a191a3241641878cb3050e3ada08bc6c904b6016c38287030952145c00b87070e5e08c419e8d23016e233c2b18117101e01444e99069129a0db40e280bb0ba2113c0948469007a216c45e48cf8462045c46786131b810cf6364825b00b61c1438184a900c2145c383872f04621f6c0b6890b067a045e3c28b310cfa41a47c687c30f823d8c8f9894d1afa07a40f882a50a7a0154432844f117a231c44e84690926045c10e433d80b6096c38187050462018428b80170e0e1cbc3ed816d12161b2447791e120d20cf42ac90251ea63c540c58be71c76) (q (ReplayFast.packedGroup 6 0x2b2c6c98b4f1db2086c57e8aad1902224475087310242402c69c52b59e761f1a71fc7831c7d4ace11390faa56300ac013858b12c54abe39b82d10f854ab6434884501e20cd2955c02b004e08844b152a98ff247aa4f0c6e70dd22782953c73d16d32da433e52a5819201fa951c46518de15ac0ef8b4aa51b11844354fa19f424a3453b4fa18dd23e82933d26714ee1b8c52144a7810a129a950c9f90dbe2802933c6dd24cd43d6475879a9fc7247c0fc80689db318f47f14ea18c7a214455688bd1d42352c32e92231cdd383e7428e0e9d5b317c87a46858ac219cc393902110421a120f3c5af0da6333c2b38da124fa15a4640858718fa3b6433380f3092205bc4da81e70af238b20f3c0f10922123c0798ab10da616bc71181e70f121a920f0c1e11d594a7e3ad8e7f0d1a1a6a94ec38305ba089493c50db8dc629ca5a5c0b1187521de2c480f101e631f47c28587155a33fc43b8b1b018612546d0856a962b2d2c6fb8cd304de39e4398845f0a7a1f0c24982d321b5079e24780f301e23ac458a874303ce19f2935c545090a315c935866aa53740c4332525b8df2496a94cca4317e629da938d271147e1b9c53f4b01958e17ac580407581f601d294bc127130524be4978448976300fc5d851f5a3ea17fa94ac03f04c94a4e37a8016a5230e0401f8a369f17262c7c5898691e30b7c478528f807e400a946c6e513dd056e0ad86daa08f3adc823527f83be3dc2905c38d04c535969058d6513814446888927ea51735ac221528985ee0c72943c1f904c54a16378866f235547d62948c9e84ab0e2412a4fff8ab2187c5c785f71ffe14048fa4c4d8ab217e4576816118994a0e36e8a74954b0d845524c0d8efa3032940c1bf1e7549fe30f8547104e20ac5b1829f0ee549f627a84ef0cc949ee02084d4989b15642bb8c4d204949e637c8262a4ef2d740b4807c9a731df456587c3050234e25b1c55908de14045b185fca4eb19c48d54f698ab23da2939c54524461b548928e790d460a9442e848710d1463e30f8763231d3ce66568f38a4e31b4c36b8a42a4df0b940fb826a964307f4590526d8d9a1b5c51e439f873e2ae4417526b83823122934c2e504d60a743f55143971620ac1d88a950612450a005c00b105505960b28c9ea4cf1b9c51e526585c6110c12382a08d1b1a3408852638cde1ffc17e91e8a4c3059c64f4d2f839e34ba92fc22521f549766678a40a4b70894360525985ea3dc41e7828f0759494e253919ca4a30be412d524f801a00b2924c1d5030a06242bd4eb38f563aca3d8c033006201f48f486c10ce61ec2920c5050aa148fe040807b05fa42a291ec28d04f948ae51983ef143d487e2c38a12a43714bc29986bca15342a41d74bc994ca282c5108bc913b1483e5038a5314ee27545f189eea41309e43ac8726a40b290c3bf8a40a4073a3453d51ff8d721faa126c0650499393e51a8e4f13e547ae2b091e899df17b467751e9806200cc36151e18d861af416087b0a0c3188c8428ac70c4a1f6c13c9060960b2c143fe913f0ec2138c417920f0bf52c163ff90a1160a1d8c4174bf58d862fd435e51dd8a5a14a435e51cf9012275a8e5cfeb2396103275aceb5151d4106820807c971b0bf45c651cd853a08128e5c2b70fdd471e3a986712039470e33882791a821caa8dcd1ab0d2a46ce2808068a3571a6414e8694a0a7414c51051a3926225cc4d7886a925324a44b589a710d51a46019869096e32dc453d519f9412287c4eb835386a632ca51bc2df044609a22f6c5ed075917062e08a370b8a271a2e0c5c10b9e27228cec4d909ae140c2a84c9f8bfe327c2fc40218b8a0082622c2f9081231128ccc3e9069d33b66768a06869f0d3c1975195950629ec5468a4716962a228c8d11d22e7203c6c8516f8c4a2b1c5a98dc8a2d310241775167853e0f9a8b2c823210a138c635514b805e00c41a35061a0c209628a3cdbf0b5e49042b4512189ca466c2fe511d9e6620e288dc7671b01445603181fd123d443663588f6a20b153426a50f9a2f626fa877c2f51f9a3f5418e81fd01a601a2875c75d1c0d438e5c78b5302c23eba86ec69b02221a5a830c5f107551b5636a9060a19b368424a50b587663cea854c27104f90b361f582cd083d429624786a299fb42d40934c1999fa306484250a38c26427e0e286668827104c3355083838219aa209c83908261f1a760d19d159924062d786cb0b0e12446fd8797120221a4760885ca0eb1374183507389ca48243eb50539012287a825c7f50bf941261358267056a08ba796c6711e59411606488dea06f0e048714d438fde350c3f44b4b8efa2d2a479c00d11e540be3be8a50a0372b6c08b50198a0e1542807c2e303f23002806c47100d12dfe2a68b7e98870304621500b9c463fe48298acc9ff31d0c7f04b1d8da22c727c1c0151f053bee01f8ff899e70bf477d45d38ba633ca7f2c1b51fc937461ed8dd098e31edc6384e5985f6396269bce931a6d0476368811c80430d9401045178b5e145a7c1ce331f0540062ae90008e971d2c47f439d80320e722d1c5a300d133be0b48cee9ff3176c9024b638c3e2d8a412c6cb10493bee3fd8efa9fe71004928468785ea1a1a5fec80517f93f9604090ee9fa30bd48524fbb80ce41226e8c0631ba137ee2d78dfa9f5f0bd47e849498ce22522605cc0b19bd) (ReplayFast.packedGroup 6 0x1af436087f7040e0cb41f483cd10be0ea4897865a9a4f3b645324cbf9ad226d4457c0c102e20c221fdca47151226ec4bf877b18e21e043c18a830de23c345328ed90b0e218c23f88af0d82081c1fd832c9353103c2548d2707ba26a4407925d0c02438a4d4c3dd09523fc49148a8914ae333c2a289a90c02184c335882f0e5e2d4c3e087c918e21e043c18a83197e276469580d306be447c4f94cbf858e25fc49e8115037e010c434885d05a227cc3798cbe9a5725fc2078d691369349e2548ff11a4e203c68c8a5112e62814724925d13520d5433586010c2635a4695914d0f161cbc4da91a30f920a0c1874d2789523fc4914893d12fe2a2452b91b11416333c2a289a90c02184c3358d271ad22c0c3c089b510d20c3c659828710b935a60cb8195065d2d8e8aa8b63027522862e68545199e1f043358173114134ae2a28d278f823276397914c96c7187c2ac914d16a61dbc0b08f5091431cd439b8e2e8277455426488a11a7633cc5b18a93002e103c3178c9d1e66203c528893112e626bc50d8a7d0b860f3459688db13da297c328864f1b361a9488e88f5040e0fa41fb82dd1a4e28141c182f516ba110c1348bcb027635aa693ce791ff2310c6e292b4993b2a4c541897f14422a248ca8a57230631c4596873109521a8c3be812104de14f4412918d0f86117c14082d71ad2124a5b1cd3b193a462c64e8f330c3e2a4c3d6862f101e24c44d78a1b14fa2cb44f688db14be194432788f505ba2d8c1ee882f0e5e3d7c65784551ea52d8e30f9125040e10048a682c50e5e0a4c7af8b630ee5236e2dc88da993b2a4c3178a8314422a2453d8d2b18e226ec49e8a651dd6236e3518491091e40f435248a18992228469d8e8b11b6462c46d869f1a4e193c3288c9d101e23d42009276993b236c34f8d270c9e1944207862f101e294450d88f5140a0f342008b011cea20bc50283550546170c4d7897312621cbc80c8c9d20b2274c6ec8ecaa0b332cc05f905903e2428c74c4ecb893a176426886f91d473ea44f64e75854626bc4988a411c92497423289a90c2630f434187c91cea0a046e248db8d3e349c32786510aba18bc5448a7b14ae460c867812103be4634619845508be31a424e8ea314160f7494e89f311b620bc4a18ac691b729ec544812103be295c4dd897f1ac2406476589d92146017c04d88da9d9712742ec8985070a134c09683229d4730cc1518731137624f4207899918f627cc37c82dd24b630043bd89d90f86428c6e24d27881e18bc54892291a4e203c1e68a51143629d452f8cdd1a323fa407992251d4628141c282f510be2f2c32d80b10a2215ac2b484650c2621da751cdfb12623a147518743159a468c4448eca9d4732748d18e6983e22b0a693ca9112fe28845448a7b14ae29948c681210b12481c0ef80f11a4e3f145054d279d0a220a450cd3b1d1613248888df10c5e13248888f390c9e19448c88f390c3e203c68c914d14ea23d43978c9d228622842e889d29143100430f914d0e5e26bc4b983cd0b06158c34f840f0bca450c4e99059155a33fc03988a1163622a47348b291a4e3a8a734ca411c92497433587c91cd2071416b80530c35450e2eb91429e7337c42078f38a3230d841aa880f13a632dc5024f398c3e203c8a68a7514be1cbc2dc8c9d1db2203c79c91439bb20e8a79ccd19244a297c4b981150bb613e47248f38a22318bc5448a7b117634ae328864f219e0a8c4354b159e0a2762435c731137625fc49e861f185a2b0c22a8f530746291c2d685d70a8a118c4ec866b04de1f240e281bf0f020a0443548bb944230b422a83a3209e22ec8d8836101ae276245dca651dd6288420788bb1416035c8fd48bb985a368493e87311442158c4cc8c7b162a09bc3e1854515be22ec16b4b15a4fa28844dd893d16062c5452385db240d2c562a28cad1b8a1f22264c4c91a564552264c4c91a7645543179111162a46445104b15952618bc8a18583232218bc5418a57127a26ec5448a3514f646348c18c711629450e54891911506295c4bf8a890efa2992888c8410c3e151c888882b001642141d1904f160e02c476e91430bae3c52264c4c9231147863278801093a4782941c66f0de60e1c81d87f717e913262648d2b90823062264cd3b09924552679d18b14f5132696684c88f7b07043de8c148993210431784c90e5e33cc41583d31a563a2e94186dd259d34ae420882b076234ac7458a5112e626bc50d8b6d14ea2814963892a9d173a2c967c80f14f53a2e54a8ac3101e48a452b897f258e282a679c5eb158e3adc1498cf3075931a652b8c6914f534ee05b8a8c9a5746349088d3b231a48449018e8b0efe0fbc5b68d2b0cf54b368aa88410ab2187c2a3800b10560e8c8279085160e17f46358f150bae2f426d3c7591b4e1fa2965c1fd0d2d4b263798fce9aa31c646a887c0a21719bc88552c789ba0c22962c7f321b94b0e3b487eaa58319bc37786bca57f49b435352bd85ea0c7295dc4550ad921d62e88874a57300343485075a0ea159a6cdc7891b354ade109824099eb13948cd8cf4960b418458252ad94260d544fe4ea1943a0d5450342858dba0a1269cc86110ba212c95680f11f7d23d600688f499bf113c2b54b2199be180456388211642352a5a7c28f04f9163e248858e9123086c1f5832c8efb1df47c68b23214a))) (q (q (ReplayFast.packedGroup 6 0xc5e07f803f0712073c0a28081026217642ed85ad0b36229c600888f062e101c69748a78b360b1c1748a931b7e47c48a3856b08aa15a426a88190c2214dc64387c6911f0e2401f8aa28f9b04c42ec85db0b5a0e2401f8f7f001a0b743e6859b802e166a3e6c65b04d20174447859b96de166c70f450387120ba40188bfa826303fc1c4803f029604c412a80b101ae03240dc8b390f9a2d8c2b98b711782229c00b850297832dc45b180ff04aa073c01f83890296035c37c92831821140e80184d7233a140c937806896e303fc01f8389029603240194b638f9a03fc8568b71167200fc1c480ff0296035c058813116c6005c5488bc105c601a42a484db08aa15ac6df4bc196e203fc01f83890296005c064803104d12dc6098803f0df2126c26c854900d207dc1718c0096c72ce407f8255037200fc1c4814b01ae02c4453ca91114e2dbc2cd8a491496161468a47cd967203fc01f83890296035c05887cd0a5e1494269845516c52dbe2cd8667174629525b1cbc11b7d1f3607f803f0712052c064803301fe09540e7865b167200fc1c480ff0296032406b87af0062249c58f8ec916c6005c3e64b639af2304259cc0ff007e0e240a58b27819224fa46dd0190a0a20ba253c8290a1a18aa098c38901a6044e0e88d8881ff016c90a811305e6129c59c80ff002e04c40718389007e362475f81b9114f236c6bf8a54894f04c406b90550afa24142848e88822704c42538c1d01ae41540e7857d1d12044c28482f71209129e59c80ff002e04c40718389007e129c68e8113037204ac17b8a911796229c46dca9111b623a683d8a6291b7088467b847f14de2e8c5938d990cd9129e0988389094d229e5248cf71495166e46d856881ff04c41c480ff094f073c90a8d8881ff2ce409880e3071200fc90a8d89114e26a40e880ff19261264291802f09b60bdc07e8bcb209208bc0ef81f704d201a4174846f152223a207fc131114e227459c8389007e0b741348223094e03fc2cd859d0d212ce60988389007e1be459a8cd71926126c90a88a6966b089416e82689643126c2a484d4826304c41c4802f16030bdc56cc3c706392a663018631063126a65b786ff1af123a68f88dbf0b1201646c5915b16e22a0a46dcba30c0629ba45dc08501020b74134805d0885229e1c4803f1b12136426b81d10a0622861ec910300d1129e253822e913b0e241e38060913303ec0e78dd490d70db462747cb8cde1bc434a43198b66352c68a866508aa0c623d6c2f5063a3f5406c829d00d11df60ec82a50502087c45382d68be7220c2b544c996721f2c41743fb843e226444e884700e618e42458586877b175c55342c58cde373209dd1891a760294162813b07f50b162ac861f0bee308c5f3884118be16b41d18f4908aa2b647b584fd226a028c294917906260a74483842d1faa3c548c6880f0b72297c55985a9002e04b426c413b814a308c30f85590bee210409d82c514ea1b74264863b14be0ef47a9845509fa32ec8bc43bd8ab2187c2fb8be71ed60e8c82785d701463da409c83dd105e1cbc7af8f3310020ef2264ca750dba308c30f8841229a1cbc26485f31bb23d4a2f9ca750dba3ce2264c61f184615642fb884114ea1b747b583a31e72175c7ff8f68858b203c09dc0a51846187c420840f12fe26ec5448a7b0dba1cc4090918d08aa0e8c82780b102761c6416284a91ea6176c53289d90c7a0d840768011024a198413787c90f0608ec85b42c58dba2a2439887190c3e2f9c82780a3074604842ac8a470a8a09bc3e48c710f060a0454182c51002175c09c83bd806616aa162c9bb12fe29948e8863d141621a47d488b0827729ec8c6845515121b740528c230c3e210409d8a471ea622ea09dca890dba26ec49e85630bca22843c1886b1175029669d915516c6132409d83fb058a1b9c37486d30d921df42f983dd11b602943d68a91077902964f581fb0706447c18d80a511d10ef61ee87ad1bca495c4d4880f077926a633783dd069a0d845d289bf208a08ac03086be91b72e944f045f3858a1b2436986e90dce1df427c85f315221eb42e18a988be70b1436486d30dd21b9c3be85f309f2203c5028355079a0ef23beca8313e619bc3be83831ad91df652391b11a550b1616283fb9be22882162c62f13520b141ee83fb0a1e1df243bc5c314a11eb633786f123c11df64078ba5148227b41af83bd1e662cb453e43fb858a0f7431789a912fe2a2452b9183148e0fec3d6801715062cb4352877d13e6081c5328b350ca2193c16e90ce8f5b295c8c183dd0c5e19bc37891e11bca299492b85871642481c23f882f070a1af45a980d300c10fee5238a8913760bfc3bd8c710f021e0c54186f11e1a29945908877105e05b45a942c5858a0fec287c5c31b810fee162862f1352203c68c9229079a29444988973140a29041aa83bd1e66447453e83e907ee236c6218a5f0ca2193c47a8b01229a1cbc3e087c30a1e3cea1dec62f0cde1bc48f08de514be495c2c3847f0d7a1b043fb820710be0cb432d83e9225e0ea2162c62f1352103c4bf8a8914ae460c8d88a0b148e0fec69587ad15062cb43528ddf0efa27cc1038a650aba194432790cf05ba0b1433286670a7a328c65f42c58c0210048a682c50e5e2d4c1368161077a1c4a695d1830c5e19bc37891e11bca299492b858708fe) (ReplayFast.packedGroup 6 0x3abc01188d300662f9410f831311ea10dc2768673001e2bbc85d400f801a003c0888eaf219e103c11883bd116623e45f2855d10022c7c34887b111e618bc36486f3172e151468c88e3038a488c3e38e791b8910de86781111d5e003400b857315ce202441c90bb124e18bc2ae90a105c6463c21b45738222433c00683e91012249c21e913f0ff615cc0b08b04887b1d84311882e886f10f46c24313901e433a10fd0cf02223abc0068bbb11a620cc0068ae7217620244938ad110e2003a011ceef02223abc006802d19262f94715802307120ec4183830903be02c413084370289044600683ff2465008e0069139124e0c4c71583891dde2eec469802d17ca008c5e283a7075205843d78ac704fa01a478587db0982005c37c81110aa6425a011c00d1776234c86783bd07d2008c3208d691072203c333877b11ea18045688f0b001e238c33a892280470fa40068bbb11a6433c40788f5004620e4317863b2176157434890a10fe6200446f8ad10f65008e867880f11ea0ef41968e2b071200345dd88d3006622cc016802317ca1dec4188b03165601cc10f88eb0b0e1a8404987990d82248c379867511c52cae867800d005a2f943ca878b01263aac8d2421f96060cb419782311c5233fc001809d16560c2c10f81df0d3e005c13347af85c60a3c13043139c560e240068bbb11a6433c3fd83130f5e0584404800d124e1c2c582d06110a50c4e867800d005a2f94404880f124e23d41898c511b0a10c421e8261002e1be437981df11e631bc47147af801a2eec46990cf246644cc2b9c3ab0ffa1fec40b8ad10ae602948308dd7105d15ce3fb87fd0ff62c1464f44ed8dee13b221ec00d005a2f941348265069a0e0c1c481df1dde32cc71543bd801a35fc2d6800d0066324c1de8d790aae44f21dec3bd0b5a003400b8d9f0cb215ca1dec3bd0b9a23ca1dec5ad001a00cc0168be509ae367c2e185d10ae61ebc6c28e2b012611cc2ab83bd08791ebe3d788010d8535fe2e18d849af300346cf4ce3801a433c20688091022249c89f88d2977720448674675864a1fcc00688091022249c46988df1776200404980170ce9237e0318279204119d600689270cee1fd4019924f158e42842c986b5087a237c56884d71b0a453433a88f297771fd4006865b1012204449390a111a52aee41d8ce2914b157434846b5801a238c32d90cf01123abc1f7862f1576361441c86b510e3248c3c2880101251ad6867862f06b6203c47a90350b86388c1f78839160637dc0068927116623e401191a50d6a1d548028b8f1dde40fc42e8acd1cd621c4452867b0cfa2eec7d4821f05b213743ca8c151d312aee0068eaf01120d6c493865b219e0fbc2f288b311f218bc2b188df0b5a175c71581c91982107c20d8f1b02f2186c1418eda91bf196c2ae800d0066324c1d1913d0126005c21e486da19e022475783ef081a0034407883911ea20243bd8671124e418455d90851e1510f68678659001a238c36684550cf619fc407872f11ea44cc0ef8eaf249e2f940069005171e3bbc1aa81ef11be099413382c7087a02241f7886c887b0f3421e882c859b305416690b5084135b6794918920ae34ee339879f24112ef65de8a629a5f295c3088a8e9a5720042ce81b317e91cde39b8f7c9a2f3f043614ce1844e1bcc400866f1cb247a265fc7f70fe60e0c81d413587ba1d9409a4cbb8a120c848ef85750c55313e05880d7094530e6848857a985f18ec5104c23902228825c3cb87145d30768358c92977b275c5de8a1e982338145474bc1a4aa287a5decac9151d2e8e1d683a7035a3faa5b8cdf3151d2dbe6e78a5896c728541f78a28968f0bdc0ab8d16967309c461783a8962b28d45058481151d121e842848707512c06407881114d52a8e8fe806893531d046db490b9442338454148a78eca448a243c2fd0625120e2418487155d2276304909e9133113c24948938cfa1f0c5dd82810466224a421c5d1162a3baa40cceb721351f4e61c856a8f9b477427447498366196a35cc851118e16242c38843000a12522cdd00f2019140e2b58a56898309a413382e30409109e3378b750a82101c585431780d22d4c6c04131807e0e2459a805905d23aac6008be5039e04c414e828f053607e4932844d122a20ec2ed8fb3062e1ae42609268862f13543e983171ce2462218bc7f30e4e4622098c03f00b20ba41c48eab180204c403480310712031c44c413180ca019c2a6820508e22d448ff84d480b30f1c1c4805901924a2202cc10d00b20e2401f86f9166a01fc923405980b20436593838901ff1d245e54059871201640588b0101fe0e2402c80b11baa06e409885db0bb216b40868017062e29545318a6f0c062ef218bcba31c2e199a086c0ff071201640588dd5039e00fc4d4810d03be00c413482e905ba2a4c49388e300fe242c33e410d81fe0e246ea8323086e300202cc0ff071200fc18b81b9028a032402c81fb0dfe00c4133405981fe00fc1c483170372051406481310bb617642d685031b7e47c48a385691032184432f8a79151e321c02c810d1af90c5e09885d90bb616b418b847f1b7e47c42b485870c22458218bc3170f9a4a9418b87cd010a04c42ec85db0b5a03fc1c4803f135237542cd88a7113a223c5a382f3084e0c7218bc0ff071200fc18b86ff1af20bcc20390172075)) (q (ReplayFast.packedGroup 6 0xb940348033151e22945108fdf146a0d6c16f82c70fce1edc33989bb12fe1c942908cd9001a3aec0ac8eeb01f6458c1d483b107a210845058b150392240c4ec8a5700ea01ea07dc3e90362069c20c841f076e072450589d9070e034c6ea40338f3e1bdc01887e905ca1f9c45286730e4a13ec66c80691d76056a018c6f70f3e19cc0a987550e4a00c44c887b30d7a4774019800d01f60c6403388d3049e0bf43ff90c709fa128218cc6f702a61d54339879f0e4a00c435e899123ba003418c80fb806619cc03281571cc647ac31291650bf20bf442f40318ce6054c3aa879f0e4a20ec45286f70976291c66c87eb21560b940188065210a20bc0c18fa5081a020c03287f70fea1d54842885f01f6428453d8c271e5903ee0329085105e180431488e28063054c3aa879f0dee19cc39284bb19b21fac17282c7215620047758a65114a288441d8a3506b61c9c034912d09fe138470b8653105e128400683b109da00c41cf8397084206e40db80fb240d12ee4008a65114a28840a987550ce61e7c37b815b0976276401f88df09fb3bac53287550e4a01a489684fd09f6385c07c44bb8eaa1c9c25d882f052244b46a28a7089771d5439284ff0633237c034415b94ca2884031815b13b203b418c882f16fa2b1c52b8e1719010c66032908482b7018c032803f210e29943008b7d158e295c5388e170631054e547883f09761cbc3a9825d0eb2056c3fa87f71002148c53286f705d2234c547880d14e2054c52b8d2f203e207c05883b1120a05841d68a0b11fa30042da415394ca1bdc17488d3114a288482b886713b20d8407681530f5e15ec25e8331040e13b23d7c0cf11ed054e0a98bc907d21f42291ca7b148e1b8c4068a710fc6415c33d8455119d056e547883f09761d4c3ac86f705d2234c452879f0ce6264435e8523101a29c48f5815b0f5e41ca0adca7b148e2034538800d094200cc3288f9502b61804471cd3f14ad1f8e634914e8a471bdc3cf86730f66081c4528a210fc623aa25dc6f705d2234c4528a210f3e19cc3f584bb040e238c35e85230a9e23ae0988ebb13b2372c53248e38976081c174879f0dee1fac4528a210ce620043928a650a423bcc0988dcb13b112ee174879f0dee1fac469867309da148c2a78727098612ec75582651e5a0e0c47e48d38f3e19cc3ab87eb116713ec39248a59006089c37b87b290e3158c8a747a78f4e1e94006486d8e0a490426d477996aa1394327855d0bee060c3d4867316e625943eb87db0ef11f8e24d8df88f6719cc7db47b197c6296a3d7c0852392486c37b822a8e1719cc5cc46b5a52a482a350c28d05d9075e1bd8ee4835300fc72d8105193606a40eb469190024acc67082270a822c2c0d89201068d17d601380290b9f0cc44a945738b72199a21ec6ff170110de338875b104e1a542848bb6877b1eec210436fa05e294a167c50b0aed0a2e042840c843f11944e3416b907220443c28a6c828715dc2bd850b0d89050617a83d302d63f6a088c3d3105220ac5928b530ee2060c34340df9436301450b408986de3a5473e402d8392173c336402387c620a2007ca3d0e622902006d0cf226600340118089127e3bbc007910f005a238c0f786e506d6205c45988f90125025e185830702ea0a2c2cc4093860e19f433f830b02ea0a2c167402d901e23d400681110126025c0118089127e3bbc0168c93079a3c2c59286011022234c830861f0c4a10b42198d8501be05146518e2a8047103c011800d0222024c385867317ca103c019877b122e087a088d0cf028220d40a1843d219e04448994143828220cc8674141801a1a4449d800f087a433c34f8c9317ca203c47a88091022249c4698fb1077a42ec402855d06963f5c95c8b890c5e20e43bd8785234a1d5480291d5171e138c2fa8393210a0eb40a1814104f21f8a1dec00f221e1b64867800d0b0610dc6c283bd0b6220c455e43bd801a160c21b8d85001e443c36c90cf077a23843488fb11022234c4048927101e23d449d88b311f2324c5f2865b0c7620e43bd87850ae646941a587551fb220bc300929b1f3510de00690cf1022234c4048927101e23d42ac918f086d1a46007910f087a02241b88cf1219d10f6867800f221e1b640069139124e24fc777836b087a3abc658883315c910f600690cf1022234c3489139124e0f3421e924a8d231c2c86746758eb619c4795400f801e433a189c6f30cde1b0a10fc9790fee20444698ce30ec22b8a007c21f0ef6003c00691331022203c46988f50cea0c9420683130fe61fd43fb88df169a338c85091370cb50c4e10f8833001e022433a835b065a0c9440788f5001a204446983132266205c1de803317ca248c8d284ed002e024c43686a10d6a161c45290ba8ceb203c47a800d1022234c10f8833001e022418991330ef60ef40198be512763ec448b8093002e1e148d287550ae6452c1a683811c56072420f845b0cd515ce3f987f5100a237c21bc65b21410c4e418821fa266003c011c023022302246498be5001a20e4408880f07d20fbc46988f512763ec489f90ed069601943b0862309c61fcc9218b0480470034317863b0c6a42ec469855d25721fdc402840d1012249c4078f6111e9003e867800d001e24fc899400f801a3bbc0078355022224ea007d0cf001e0f34899400f801a433c5dd83bd0222) (ReplayFast.packedGroup 6 0x28bc4078a349617394c5024b05a1022df43b88ef095df2c04544881314e12bb6165928d1cf917063c69222843f17046518567043e273a322ca070c8a28023d5c7ab14ad0e6e03380630c560e6a572c1b31fa615f255ac08301021ed24e4c0af00e9041e13e8654805f041c01749c785ea0f4c61d83ad014605fc0a0464593f230144fd42ed90020bcc76481051a8e2f62116c6fb223503f607e89e71c3a386c17c83ff045a319c176422d9c3638741ff834d13b60db44df82f91dca27942dc80fd13ce08b440190a701c633da116c34d1c36276c1b689bf05f238741ff8ee513ca16e407e89e70c8a387470d83ff01fa276c1b689bf069a08b2322c2b90c8908b64f382f91dca27942dc822d0c8b0d04071864513e503f64ed836d137e387470d834d05f20ffc4e380fd171a0d041a282b912f1271e70d8e1d13b60ffc5cd44398fd610e43f34991901e27b2176c80d13e10a3617c844305da0a341d342ed85f20bb415983a692f3200c116421f843e27224b2c6731805153e3ad867104724a7c2a7493f9a2e1af249dc66725021992493c25911be14b461344a7894e20aa359c3e50d65248e4fe863b141524160698ee691f719bc67d48f98abe32f247bc0d306f60c722a7ccbb105d13c63b892ca8987037418e436986d2049c09281bf09e1095e299865a82170bf42f6407b844e1bdc753880304ae0d2c03d80a107022764017810721861b0423f810b14ca16fc68d4257844e095c83582df881610240064257881601ec75380a1070227641a6837d00860fa451a82270dee1e9c360825704ca0b1c7ba42578dee08148e6825700ce35643f5849f0a9d028611386f71ac6368c0d890c3005e1b0408580fd014242bc0219269040a099a050c2270dee1b04835800d05be28dc93c84c3239a1faa03dcea7044e1bdc1bc90b9217e0fa40d890c3005e1b0407e80a113b20c741d888f71d5601ec24d804291ef2f1c51a48f587024382479cba705fb0bf403a47a38f421e8c00648eb8abe0b12471c5cb017e1d0c2b580bf06da007433c886b061a05e47f648cf8f0e435c3e0428b81060a2a459c7010d69228617a83ac91273ea44f948678e4e14b439548498f52361a3fecf1507511fbe1be8b768fc7102482f47df82e226d23d7d0631469022616a86eb19a21cbc04447ab8c0629c23accab51b451c0e3658ff90e86224a206c3ad074e06b420646b39ac220a2356ca35151a151401640cf819e01d2342c5770af611bc78a908b0751195e576807483a719bc5ed86970a163ed206dc0db03a5186634b869503fa11d4034455b8ab601d22afc55f00e9169e8e789d88a4719bc37884ba89fb0a7410044bba4362fd2127c24f14cd0e7e31a8a4685ef1fdc18d42bb88060e9a106c7a904071eac006410f85760336201800c80ef0e0c03b80cd07ba043c18e80610ffa243a087c0770193032403a40cd8ff62c9c5e5407787ba0e0c03b80cd00ee0f741c1810f223e2d7c28688a103122cfc6aa8d60821f01dc0a990b316bd033617b8bcb0636033414e80690a1a2d7a03bc153070601dc37c85e3021e200403a82f70abe2f2c3ff86ad0b4d043e10190b9217e3afc050810e8407054c03b86f310760e0c3978203041a0e7a101c20300ee208441d83dd102e054c1c184bb06460c6c06e87fd0bf2186405244bb8de60a7425d84ed8ac201d225dc821102e12ec2fb8d8d0e361c5434288fa897702941e8c673121d080e03b86f900861bcc410883b07ba054c1c1872f0fea1fdc35980610636080c06e81df07a101de410883b07ba054c1c1872f00ee1fd43fb88031002018465f831b01ba077c14e83d1873e17f42fc85011b1a37942958df500d200345a388fa873f385c6ca8ac314b629344e78fe9142d0c662d585a5093a178a127c6dd14d9056e0da8d3c80ef0f741c1807702b60c7417b88fa82b701dc3ed80cd11f501de0ad883b07ba054c1c1824f00ee19bc81d424f9ac2336c3b9415b82a61d8441d83dd070601dc5e5815981ba3eba03bc7fb05ee01da0a9c07d01f6142c286807501a2156c2bf407b9006432c85f407580f601d207dc3831c160f64551407d85ee1fdc3fe87fb23ca01d603f807d001900ce2c0857f0aae1782018c033006201d437b879f05d21fbc29b875721161d54547875904ba2294339880d14e2058407d8bcd0e363364098912b07563aec1f48bc881f72a3c4068a7101f6180469785590bf903ee547880d14e23e1c2fe85ff20ae18bc8c1866480eb00cc3aa8a8f04ba1d5c39788a514421bdc3cf8673046228d44068a7102c201d407d872d04f6054c1db8a0b238a056420640fb8eaa2a3c39787530ce61e7c53d835b101a29c412e816d0f6e26ec49e871b2256282c44d865715be18544244075806609743aa8a8f0e5e19cc3cf88a5144228d41ad880d14e21d5c01886f702b61fbc07d871b19b201d489582252082282c6d486b481f72a3c4068a7102c228d4396827b02a60edc50591c5081a03ec0418d4282b700cc12e8755151e1cbc33988a5144228d41ad880d14e205843ab80310dee0b7c3ef807502a60edc50591c5239605660da85ff0fea47aa0a9c81f1f0e1c0a03ac6730f3e1d54547825d0e5e1c6c7aa84e502c244ac0068a0b076e226c20c86011a5e0fa45f38b8d0ca22f42019c0310dee1e7c33987e711661e7c37b80310fd2)))) (q (q (ReplayFast.packedGroup 6 0xa4c7ea89c71fb60eb41a6854707d230b406e8023070e393a6fcc7310e1a26ec4bf8367185a2b0c22a8aef00460c24058904f09ba295a011c3b10046295c30f882a8a172a34300908114f60604413882b15120ec484283d30a16282c9188c2d16ce295c6a7855915dd06060c088269beb1cfc7d44df389da062c4e44ded819615f26ebc29b031601a2484c4ed02d217f4484812e99d329ec4f981ef1c222882643c2fd0ffd31c6886825920ad2d5e06b8b56972f2e5c5464af18e4e1cac29684e685bf0b7c1d34aaf98b22a32075c0eb01ce2aba545c0c913910d76532835d14412616536877f14d51f4e3e9867e90db31c454146ad990e2a022f7c6ad148d165e3cf8726898f19dc70086cd00622a0a097c12f0bda17e42fe852b001904be0b38af08047008c6eb8a0a804719dc2b18c6908aa1edc20783b105ea165c3008ac70c4621040118fbb19d23ed414980b1075a407c2f585ef01ba29942638387027a04bc4c28a8b10d9375e39889bb12fe0ed456188830b862b6c30085978f6e103c2cb4be18df22f826e7cb1107552d5e6e781fd16ae4af26e7c07d063d0a063e087c905020aa46e24dcd8c7628d26c1cdcd07c72df41f18d829b9b156c1f2cdcd16a603641f2857f0d2630fa6e6c0750ab615fc23a92369b072df40fe8075187d14e631986050a72199220bc801130a1764081852309950cee4fa89db082e280c19d91e6882f38946c189f51382282c20b89f69b0727f440089ff161619cc17e8d829b9719cc8d34dbf858647e26dbc9cd017e292a5c6c387171936ce35382af0d4536a61bd8e9a9b3f032c0a54d9b8bb200fc9488ca50abe073c72d8e130019366600b87e69b1b1b8c25c4b71902e20245b84d878f4e01743604d8588162e226c0d26d21b535fe328864f00191ed63f48acf0f6935e61c08d429aa3157c6a3c05b2279350e0828d3d85f6368a202c405080e0032178c2f305e1346e37a854b0fcd345e3f98e3c9843199433384f31841301e3c387b91d8209da341c85d135207c43414343980e0d0a67dc6f9002d33de379801699eb407c2b38adb1fdd076633981d899e3190484148199732206473b4cef95823882671c61f247533866078d50994f089c4018ca699b3147c66c4cdb8a8a31643e4871919b30aa44344cc78162272265fc7431cd1131632084c4884f1bcc2138c24993f0e042ec81a8991f02e41854aed942e1b7450e46199a8218622e4c5c915d931ae366927298a347cc758470380a61c0a365c6cb2015304e308881e84df1b741374aa58b8e3e022d7c5cd172d163e2d7858e8b7716ec5524bd182c648fa5ddc5c521452dde3658ff8968b15645dd48f785e623da385c79f0e151f8e3658d9a83af0be43f140d185e6075a03ac0d100e905760ae807482af055c03a416382c601d2065c0cb00e902b60568074814f029c03a40a3814601d204dc09b00e92a2e24c85d90b5125c62e58c12818f031c03a47bd8c6e180c723475f8abe243a17dc2fb00e91d76239855b1b651d4e0798c808e2f29c45368a6914761e146474599a4562a3a19dcb7713e9079e4b8807483b3200c793807482bf3acc62840af82be01d203fc1df12550186057807f0eb61d4c030833b1a821d743978cc703b2079c2cc868f901246c22ccc16121e6202491841e782c205b40f390f31012282c1db8a3483cf0ec42cc81b503ce4484085800c83cf06d41d8862f0c020bf42f6800d16aa079a2ccc3b10b270bf41d441e7952220245a292b124522a345058a2114ca349c66783b703ce3fa461741d9901234bc40f40af867635040b0875f015d01fe030875b0ea60cec6a081610ebe2a2c03f8a55015f156482b85fd1c761c6c17e83af075a44ec5d381b516ae164c32d407f936e25ec5478a09127218bc0b685c3015e01fc50f83551a320764300860f0b320fbc1d98f93170639bc3de8aac8b3326dc49c816d14661a3c14385988d1f282450f8355233e0c2c0588bd083b3199c3328d690a7a3cec1d9828706a626d203fc1610c5e01fa057c62f02c2076450f807f85f21a3c8cd8b552242298c0c68c8101c602bc03f41d98b8626dc4bd8a8f127205b41aa81d9061e28cc4eb83091a3202c45e886010cce19946b4853d13691a3e0b082f90fc6003442f840b031e0ebc38d856198d601d20ecc36707de344c68c8dfd1706106c81f81d903823a5a19dcd4102c20bf43ad865719ea01d475b818d0ac233ba030cd4102c21d7c19d871b00c2168e27685fe80c31d7c19d87171a8205843ae8fcd05ea17b442f800d23362d5403091210a5e2e9c5d28fe723be08ac34786c1100d0cee33890eb2441018633882f5233637fc5d3875d1a823f348e285a3031a018419d828a82d305a403a4c93905e1a741d882da98a300343d48078828306345be861f01a20a3c0a043f587ea2c0c41c4c2f8b72161c6a585730cca36840e58513110e22fc24a4c058fe61fec7eb4c0396f63f5a5fac0d31d7d2f6606b8ebe97a307447cf4bcd82e205e42b94a7f948629fc2c1915b1e8d2eee06a86210af52ede1d888529737035c8ec46d186a21b4473040098012416a5ccc82b0c5234c25c6c0d71ff91ade3fd86b700e92e263d386c096ef27dc1f78a0a969b30bc50941658ab205942ff91b721c905962b0808302c92d1e51c8a5b14be37b45304b2b946a27cc7218a46964f) (q (ReplayFast.packedGroup 6 0x2a3439f8a0b05a61b7433e81ef13e646240ec82af14c90b4e1df8617103d0abe49e89bb0dba1cfc2b184a90cfa07c4118880d14e2103c4bf867b055e207c182830105a613bc73c927d0f9218f466c82a911610b4e0ef82310952158c20789bb127a25fc430828110ae22e401e84691b4218bc31e866107323cec09482e3104a276419e8c00855f185443082811172197438f41d9a3122a3c406839514e10316547880d14e217444ec803f071221ec51091b1018a038c1988207231219dc0ec8a830ce61de455986f91a55076633b869f002e1302062c03f0baa367a044ca8f14f602248dd80c503b219c415741d981122a3c8dd80c514ae170c6978a7b0ce21cbc6c784550d2a0b5479441b78802483427187d0823f213c0cc8ed2818b0224547881b151a008c0448a8f2376031422a8a470b9a29ec338872f1e52437408f891314ad047e0ef8a8f011246ec5468a471e5229ec01180c50d1a17342a286e708aa12e4338872f08ea047c0ef803713e63f3c0fc8a0b00d224ac05790f31441047e01189d9023e282c495924b1441047e338838500fa18641ed8e9a818b291c2a285cd0dce29ec3388a8f0e8e1d1439789bb127a0314300881d182234bc308861710c21a5434d90251172005c67b81df08da07644f98a21006e24ac4ec80d71415031652385450b9a29ec667866d0c5e19c479482fd018a295c1cc90dd05362ffa062c1990dce103c4dd893d12fe15a4058816f109e22340e580bf023e282c25b83c7223e0c8428d89f303be17244ce409d90be06da044ca8f1eaa29ec04e80c501122a3c54689bb12fe0eec52391c10dce17342a2880b199e19c43e48695002e33dc34f89f3155e1c6433682cb03321e72062c0612381027653d80890c0230446979025013a291c16a833300c20b4c06287750ff60a7c14980a307590cce34a867123110b4e6978a7b0112180460885590aee027452385db1ea60b5481280230a02141c76e85f705a63c542978ba524f50b4e78f865b0bed027653d8d2f182220f40118a8d0dce2abc3bd82d3013a46240308ae2813b2a3404e8a7a818b1a548d58774811320f40118a8d01123044697847508e6291c3738aaf018a0b4e337867110d903163bd809da3121b9c62b82c70ab2180403090dd0e4e38d4147810f00d224dc0578be70c5e16bc0dc8f9e81131154044901114ad02265478a8d00464564338880d14e2018440f83b108ea11cc17e8f73148e36d420186e7199e2abc006862f0ef60cca011ca8d00460224523809d05a6031453d84a10e9611cc8b6474b94f60eee1dd8a8e8943291c53d8a8f08aa0eee4068a7122b20b5433880610d29031654680230112291c04e82d3151e28d436e880d14e230ac062867d1136207c8ac81df14160ec41dd82f50942295c2f7d2390ad1128617a8455137624f44bf8aa106362764190834d03923304058866d0c5e1c6409184ef073206740338c491419031622a8a35148e2a3c4dd893d12fe180469786110c2e18542508a0b24620edc6fa8cbf10c2120442b8879117202c401e84690b0200142ea80c514ca07242678d5308423b8462444a18ab2185430b86110c02115436e8a47137624f455089d91ea615fc1b981c914ca02c43a5812910c2215c45c803d08d2334432e8da085a72a3c2d685d10b863bac4ec8a5705a629ec25084551855128651a90fd141648c424080b1113618042c042d3946a11cc78490fd0162282c9188480813b02245238023151e2a34397873f237629ec33882d30b86027452b42d3951e1cfc53d86710e5e291c1698a571a5e3ca44d082d58de2005a169ca8f0e7e29ec157c72f013b3ba45c080171e5102260118a8f146a2a3404e8a7b05a61cbc8dd867115d2282c2f78671151e1d1c39987450e5e17343738545146a26ec49e897f03be07ec0fe89f306e20b543d78089047a1dec15789d9040e2cac2508d2f199e19b460381990a3e1e72595ca8f0e8e1ccc3a285cd137624f44bf8a711822333c60386370c661e72250c0d70ce212a4392905709ca409478284a108aa1a3453284b10d8212245414ae9951e0d9c1db8af70bdf437479442d3813a29ec0118a8f146a203453882d3141648c41db880b060e2a240ef867100c24372169c09d14f62a3437384a916560bd40fd82d30192357a169c09d14f617340118a8d0dce12a459581fb151e20345388cf718ae0b1c51a89bb127a25fc02189d904ca09ac0e485ef040e0de45cb86170c2a288438c8c49033a067c639409d8b9a008c54686e709522a3c51a8677101a1cfc5388c57155e2cac574845518d211642318dc71ae60b4c39f8e450a8a173437389bb127a25fc1b383b7113612040f486010c2e02c442e88610b02211442b8fbd013a276401c85d7096e299428e85890c7a31226b9c1df095228d450582f51ae627640e485ef172e37e6300862f0cad2ba639f8ae88a171254725846884df14f43c0826e867b1be45414023951a37e453d80231512210428589bb12fe0cf45cc8a570b86159c6ff85691aaa282c83a84dd199b0ec46668ac29bff28d41a6923106e60bd41e9831d13b2034c2534b99830241f45cc4df980462a244209081164a04441d89085141648c42a3c50915ee08e2011c8410e1a008c53d8c1915dd008e3868a35151a19dc6fc8a0b05ea0f4c359882910561434034829d208e) (ReplayFast.packedGroup 6 0x47c3c08f2286230384180cad1050a19bc1248c9703fe0b5473d4249a0ae18841e4891f051e05a4122c2fd07590386379866f22de0224018918880370c048d88301048a0634505831101c20cf412485410a6248c4113840500362dec7d3424981c20cf41808245031a13b41a6832317d20ccc86892311fea1012070c245031a0c0450583110fe6200c67b83232462092407086950b362f7219ec30114160c44959832324620d34122818d07fe0cca191c30114160c4400b8245031a415c2ba81f906462d4434e433381c22dec5ad4323802e0c8c3118088864709140c6830114160c4403481f901120c661578b530d390b560309188848b09141808a0b246246c41b689d904921fcc5bd90a684930c04505831119ee01848b79188848b0c045058311048a43740fc8ac719ee0b5434a42458cde1fec3fc87f30602282c1a6923123620db400b89d916f627241a28347015e091434e82af05a909161808a0b06220d340fc824504922b1c0348145011210cc6a6431186d627ca180c34d06660c8c0fe81fb158e27cc044835f06ea0a1418083191442276475b83110a121a543f9866f18050c8e88483231d6e4372199c33303f627cc1ba80c913b10cce0c6834d06660c6c3fd90dd00c22d4c8e043339d6e4374337801701921a744ec850906e60f6451a43199f9a0c061a6831d06460bcc0fd8a2106be27ca16ac5090d1a0d3417f836d06d648c48d889d913e60b5452b847320ae15d42b781f905c60bec04487690fe24b145bd834508663d9a16ac68d0ac61154547808910e2366c5ee42d39aae16dc19042af8c3e295c2e18ea8850b1bbc00b428182ce2baa11ac85b238e0034201885f116906fe37b8016827714f43198664814b008c2518a57017e282c04483dd0cde205c052856708aa302c4178b5309da05842fc40e798d2159a062c89d01ce3142028c805162d00f66218fec80132a3436e86770112008c561867b03be1154062816d046a14dc2a2853d148e002401e8a0b07ba06fc4ec81c50cce0a040288e170c3e04ea028c5d500a10a06011808907ba06fc4ec8bf714ad06ee400831880a33be418d83830082134c26d849d0e0900f60ef89bb12fe07bc1ce89f305fe291c0b684550dba26ec4bf8a570502179402885570baa3d4c2be8b7d0c4e02c417181bb13b23e9c0e2889d06da2ca431b8129150600f44128d7083770a1401f847f168501462f28051137625fc5328e171a2a36842b9850b08d206ec4128e56850329c430f83a3189a3d4c2ed862f14ca27640e2857280132a342a28a4702da014422a81df0cee24f44bf86010cba18243098a7114ae04ec7a98a0b14ca07a46d0809b001108d60b6804f151a1b7433d84551586077c33b840f137625fc3e487c1055208d430081730c12184c3358a7114ae18bc1d1813b14163da40f785d705ae2994451863d19b104ee40b83dd03b2214c09d42358dba1f043e482a9009e2b0c0ef840f137625fc3368665038a06ec38c89d900e622a416b8fa914160f740dfc385189e0c8a062ca8d0dba2b0c0ef867b0046103c4dd893d12fe031402984eb09ea11742778e7924fa19b43e4871903320aa44da8cff00e622a416b8fa903c60dd41198a0b109645dc51080e50661031654686dd0cf6115456181df0112205c011840f137624f44bf80c503de07c44f9828110ba218429b85450a7a22fc42b8a47007a06fc52b845f09ba220c2b486030cba198c11a8a6509260abc54186f9093a135401f89d906da04a2157ccd3102908d62c3858901de12544128e98837f1514523893d1376218445c84550dba158c234844f046a02c40df89d9050a176c17183a316fa29c42bb8d1521210a161c4803f1802098437c82070d4e2a0a0dfc36d037d08d68278a711a2a299484885d50af906fe2a28a47127a25fc092812901c606fc3308f3b1b4220945328b29150503165468ac303be02240118a0b07ba031403a911283b30bcc8ba40c58112282c01183dd151a2b0c0ef80c503da27cc1c18c34818b1b7433d8a5708be2fcc33b8c6914162b0c4dd893d10c2215c1ee8a57018a077c36e840f137624f42b4911303b227cc140803d00b248bc33189d9170a28820ecc3dd14ae03142b48601105e077c4dd897f00be07647e289d883b31eac3008a5703be04541ba80dd03b229942ae85fd0a0245dc51080e5189507660738c810cbe048a062c1df137625fc058832307060e144f990c913b10226011840f151a26ec49e8a8f01121b7439f80c514ae34bc2e18c130cfa33bc1438569050a23ba062ca8d00460224547873f0dba103c4dd893d018a291c2a281d914160b4c6e38fa9109a0a020ecca8f151a022439f80230dba03145238c5703b22a34547873f0dba371c33d884d08aa116487e89d903be17344dd897f078e0bd44398321069a0e0c1bb80b113e6288411d85d3025203940e2805e83b32a3c54680890e7e008c36e80c5148e2abc62b82a90a8a17344068a710ab2103c4bf8a651b8e19ec22a91d10c02333c40f866d046a1c6431e87de818b2a3c54680890046203453880c503b20abc39f880d14e21b746e3867b08aa2a844ec823583be29941e382f510e60c841a6838306ee02c44f98a2106ba03b411a42af951e0e548ac41d98ba23bac0bd89d8818b2a340118089151e1cfc50581d91dd6031444941d9951e))) (q (q (ReplayFast.packedGroup 6 0x5ee2e185cd0ba216e44cd899702f6260a17bcf010c0e18444d1899b0ab2243a175c0ed024d0a46148867305d6269c73f875b086e077c34a845505ee264c41d89b30dd20e544c5836b1d390e561ee8f0b0c020f8c808899a85ef0bac4d3867305221d6c34a8455081e0bdc03e8b8f0c020f8c4cd8d4b11d6267a17bc23105220bac4d384370ce61d6c73f89590e4e1e7c42042eb8732264c33b867304620bac1a6837506be0dac4c1898f13162fd417988031d7e0f743ed88530ffe035c18d84ed23da18ac27f872a85d70e644c982eb13661b8433b82910ce608c4047808b01221f247c68f8b1d3a0904397877b072a077c1038725105e1afc360860109fe0bdc7318f01070a187c43a439985d626cc3708677052219cc118808f0116103c1b88e8307623e347c58e9d04821dec0ef82070d7e1fdc40182f706420d76064839085d70a4411886e505d620ec4dd899306e20a44047808b011a090420f820707de1ecc401898e85d719cc3cf87550e4e1c943f487e71b4e0acc27d82eb067b2b5455d4291867a0a441b8837506be0dac4c98983131e262c0648ebe867b0a441b8837506d6264c4c1898b067a17342e185b9132e266c0bdc17b133d0cf64db8f010c2232dc4cd431f901226ea148c049009601ac036806f008e0cf449482910d9208c4047808b1f16090474e820703be0d7418f839d136601f419083b107310e763648673011602443cf86f50d8e3c1c4cb4399811e0244741899307ba3e644db431f80fa0c8418f83b115ba3a0c4c98385130621d42df909086bb1b2419e82311f1601f405886c91d3a022c19e82311f160124025806b00da01bc0238929052202341ae81291306035c4cd87070d92023c0488bf3132e1bd43e489b286bb0d744cf855f15b90d762df85b307310a46024804b00d601b40378047067a24a436486730462023c04887f50fee200c3578801131e267c1af8291132e1bd44d98f8d0f923e2c74e872f0e7e19e40ef89b7072a0c8441780b10c020d7480f85bf0733266c06b898286bb02c41ae856d13350e5604683b107ba0ef44c9429186be0124025806b00da01bc02389290462022c04885bd1f163a7425c81df08aa11944cd835d064215fc75b91df0e4a1c9c27f829100d10d7604680b101ae00444c1433d8d921bbc3788997067a200c400898f133e0d7c2de8394867b0cf437789b30d9219cc047808b06ba262c1b58241040e2e447c6435d8de2265c37786c906ba17341ca435d86ea0d744c14395936619cc047808b01223a7425c81df08aa35bc34d435d869a0dc41af8993131e0bcc0648ad8867b1bc44cb86c908fe17340458091096d0cce40889668647131c36e8a8c862301f407d42858ce640aa11ad0670ccd043e2728311203a0032030c32314ae205c7949159081e25fc4dd80891a5e170c3db8061021e08d453d84c70ace31a4949856901620a1417c82f514420ccc505428581123ca4142910d1f0e18b42a6833d0f46100c0b391d711690cf63f587e7087210c40b483a8850b138c8458bff00d108d600d885b238e443486782fd09c6100c3e8410fa2b2205c79480890796043c2638a7b05fa08d2087c40f22b2205c794832314ae022469780610b86159c22a810f0ce20a1434a410f8646205c6978a570b8615a4058856722b23ca4032924b14420f2c031840f011201843db897f137629ec634833314160bd470391c50502043c3d1854b08560c72199c5c30e9a19f440d892a80c3170c49e897f13761cbc030825d14f605b4263867d0ace304c2338287078207a401e4323902e114c7944319870621ca0dbc1b702d20c448868edd20ae422c5ff431182d21fec39184e321160eb20dbc2fd036e31c427184e521160a0400643018ab217dc03e84e301f50b5605485aa855f1bf47ef426d8ce6165a124c6f71fbd079631d866a83bb1bb425a40e188d6392c24a403d8b862b6c01e856680370384547801b0c0202248ac82f9238e216c867840b02ce22d42f392511afe460c3a48a57198e15a2070c01b09da038400b811f8cde0ce2070cac70c4a0c64157828f05361fec052c1690759006e51080a51506005c00d8a8f158e189418c82af03f21fec4f991e707d205a4138401b803619c48ab407f8f2232c200dc01b102e022200dc8170036282c88a905714ae0b548cb86948037006c03f824914ad01fe00d840f1442205c0528a830cee180449e897f1376158c2e18adb18860b548ac91c710b600340c98403116a18bc2f48d7f0cca199c90b872b14ca453c818811504da163c5f88da11c5a389c55881e503b9006e17f87b7102e006c4dd8a35076e01fc08f8a5680ff2884310807f123d029600d89bb0cde029451a80230f6e1bbc1578a8f01c2282c08f83b714ae188457b891e823f282c5478a3512fe047c58a42af958e0abc8d5411f8b86240a052c66f014a03841578c0a81c319bc54780890dde445482b82d50d2a4b2422a914f100224fc24e8bdc814b282c07089d90c0202942e88bef14ad029605286ef0cde415c310891f03f20c02052c0a50c3e0222052c0e113b2180452b85c501122b1c1ef8bff014903865058a2101c227cc08a840f0cde006c300893d12fe26ec1888a8d0dd2022430f8ac70c4a0abc5a983df14ae09fc3e590dd17fe170c52381df1512333c2a2830b1c7e19b40608d69136a) (ReplayFast.packedGroup 6 0x12409389ab076e24a40e9899f163e42c424e87f90ce61dec14089b30f4e056c5e843b7824e26ac0f289870cde2c7c1d1c99f03a716e40e9431f8ab643c2140c6dd1f19049e0938241932626ec0bd898f021a0fbc63c4127811e024409389b30da61f1c3c289ba824f04340f289870116023404882091306049c4db883b1612266c2e881290cda02fc3008b5f1315049e0f289870412260c086808b011a090407183b7024d09060f289870412260c087808d01220edc335866d048218bc3038611133e268c4cd855d1e2508261748208835307ec61a410f83ca261c037806d00d6012c0238049021e0fa40d4835113261004201800d13760a044cb831f13660e8c4d586f909361b043d483be863f043c0d483e906a2264c4dd8809136e2b444d186351c650a061f48351132626ec2008403001a05ec14088071022268c18f89b315a20e7218fc08f01221b9c3e4880f0e5e2dcc4d742818fe601bc036806b0096011c024880113620e8c4d9880f135e1e8c90487f51c660c7c408862f050226da0d4c427100206a2213c10f07d2109c1a88992884f01ac036804900de011c02589b113760e8c4d983b783ca261c17485cd0ba2265c4c1820987122fea087c10d011e01bc036806b009602340238049021e08244d883b713760e8c4d9841f1326170c4cd8b0923dd0e8e047809107450ede4dd87f70fea203c4d78809136e36bc71988110c5e0a0685089a28413043c3fb87f3021a023c04689bb083e20444078993134626bc3e884e3041248345b9800d050220241e689b686a3043463c410f821e0edc1a885cd132d0ede90e810e87471e1436987c686a305ec4c7810f13760fbc4c985ad03ca261c037806d00d6012c0238049074624a418f89b7161226cc2dc86dd133e20041a889b087471bfc81c439982ba01a2087c10f13750c06583908485d71b4c3e4424182f6263c086808b011a0baa104c06500de01b4035804b008e01246a087610eae24a44db83991365043e3fb87f502f6263c037806d00d6012c0468047012201241f789930cd63c0431783010c6a20dc300899f1346200400b85f902c217dc4d8810f120e46ca087c7f50bee17e40b081670fe607944c3810f134e4b148dc81f92269043e047806f00da01ac02580470122012436687c713662b4408783a282f7109c0f2898702f616b42e885cd0b8616e44c189971336267c1c0824082f7109c4c9817b131604340f28987011e022c0468e330c5e0c044cf8f011d06107c1db88050c020ec41f489b705f20ea47268f151306049c09480e3017e266c2ab857f0af620bc3ff85ab097a0822213c1d305f6109a215c0e3252d109e0f289870b7217342e1899f132e266c6d68407820a39340288e5d0a5e10120bdc17b03a50c0631d89ba85ef022c04884651b1905ee6d6817b035316e44cf417b8b5a07944c383790abe05ec2e681a9132d04360f28987069a04344c9837306b6260c4c781d30b5a16e42e685c3133e265c4cd82418ab606a20e9c9bb011a0244408866b1e0237e44d1410d83ca261c12089b303a626dc4dd82f70602263c1aa8361131604344c14301884e101a17bc1e5130e16b42e885b902f617342e18983133e262c4cb899b0aae0d5401f898f194a041472d8aa7039e25d4297800c83a709044d9834d03ca261c0e9898b06da0d544c1898f084e0bdc2d685b90b9a170c4cf89971336041401f8d9e85ef101c4dd41d383a61fec3fb82f683a707944c38241136605ec1cc89a703f60d3418d83d906021b2436981d313550c061cc89a703ca261c047809106021f244d1873319ee1ddc4d743998dba0e62203c42b1f190906120898b06da260c1aa898f063e26dc41d845300de01b4035804b008e0244024862f137618ec31a8407133e268c4cd8805020a157477f8ad70b561764494847f1a66265a229ce3303ca261c2e684530e02265a229c1e5130e16e42e6899f1b36265a203c62f0c763cf2180c6071e0109060f28987069a09044c18361131e101c4db817b011a024478086010c0e18444d1899b101626bc335862f0601101e1748ebf07ba20ec5e2844d080e434a120c1e5130e01644cb817b00de01b4035804b008e01245d28cb7125209044cd442b8ef607944c3808b01221dfc3c289af1356089c40186730d8e2dd423f86f9096e265a213c1e5130e1b7436989a713560a4617d842684831b8c50741e58482267c2dc8241133e26ec046809103c90906120837513060d7c4c7836b13160d34148823112d10eee17c9076848326ec1dd824123dd0eee4dd806b00da0124037804700960a444d886d913660d463c28f8c84830d444c583bb00d601b4024806f008e012c14889b1011e022c36c82410426263c1798e9d03be0234215443985e60f748ba435180d601b4024806f008e012c14889b10db208c4046809105fe3e2c1a88765131e10e441d89931d060ec441786010cda19a42e885c30b7218bc4c18f3d133510e64dd8c19160a268c31a922888570c8418d80b106f646144c1435180d601b4024806f008e012c14889b1011e022c1a892b687bf26dc1dbc3b71d050f0640789ba85230a444dd804900de012c036804700d60efe40791a2877b05a48fa43a3874626da1ddc3b107ba3a0c4c943a39016468a148c291073b0c7c4db4399811e02447cc42f782f60bda1cac6111e01)) (q (ReplayFast.packedGroup 6 0x2453d42258ca6089415e822a844b1cb42958659010208aa0afc6f90ce6057a101c8011092080a0eec3830351074e2ec849d1a8d07361c283c705ea032418e41a185661a820abc16f185d054e1ee88531e163742087cd55160104364078a6a813b18042b48db080b327943748a60805720245104025804a074c4bd4029839a033c0ab8190804b00ac4ab810d00b225bc01280291dd202744bb80af907626b43778ad50fe220b41738b7c813b01644b78025021a00a4774809d12b500a6012875b12e6203c4bf40278dce3162012c02b12ae0434012802712960dd41b5835f128e253c5ec8952804f01644b78027128e00a4057894f06aa254c6bc92b0815f0434015895707ba054c5cf833312fd009e015895700b225bc1b0836d12a6253c1ee808c804b25ac013894f004a17d2014c05912de16e40574025821a01644b780250ba216e42e6894712c64244752895a804b00a4012810f12961b947c7410f8056255c086805912de2c244bb809d12b60a049584027804a009c0d089470ba2430401589570052009c08741a18056255c0868029004e035c087cebf0b9d02be4b185cd0482256a015c02b12a60d6c2fa402b821a0894848896300b225bc01585cd0ba2256c75289468057043c4a58371015e0434112909112c6043c4a5837100b225bc014802500560684752866f12b61bb40ee82ea844b08947c241dd83be32240ee897708aa1bbc34c42eb80520094376823e844b043c4a5837100b225bc08685ad0b7a16fc4ad8947063e06860868029004a25ac3728f91047e253c0ef8b9a821f06840878b7b128d068602c896f05f6368c1a68381015f02bc4a3410d8342251c0868957021f0dcc057410d821a043c4b5410d92be06844a3810d129601644b78029004e4aac112895b0502306c4a94281893a1be41be91f70eb1043e086894b12be01644b7810f25560df434841a1821a252c4bf895f00b225bc014802725560a046bc89570342254a140c95f00b225bc086894b255609044ad822512d60e24348810e844b171c012802b0449043e4a985f5021a252c1aa8ba5129d04364bf810d0dd225dc376895b12be01644b792ab050a203c4b9410d92be4aac4bf805912de04341af837506d60dc44a98947129e255c1768332821b25fc4af805912de00a4012823f03be04344a98281129e3e44175894705ee255c64489771e4a043a17bc05912de200467c42eb804a009c2e58f9c850304344a98025005208fc0ef897f004e0a040688875128e04940588c3b021d0a0602c896f10021024205800d093e47dc2af85ab0c9e0cca04ec6e70139090624e85d91aa108963718ebc80b301644bf410d80520892057c025004e174472f409d895217347884059813a02bc4a98059128e0d840864059815e254c014802b021a0d541ad835f129e255c4a5805900864afa112c0270661079663a87ea80870e0c0d483830dfa07ec174826b07b20f6c3b3891f0d3a442423880c90085027604e897683a720244bf41a187de31ca0bdc2fb080d043e404897a821b17d4057c02b005235244b580af12c61aac4b9867111f1042676881f916f902be013802b12fe16e40d0409d805200ac3699244812313b405789c8811b0bcc1bc90b9242a0c72045c163075101be3648695152501b6040808305be1032035c7011fbd012e0e78cd704a901265a6921e808f0124025806b00da01bc023808b0782468a045c08b132602344d989bb23de023e1e68aba81170124025806b00da01bc023808b125204340878207011e26c4892877b02f60d2404689b31d060d441d883e9074e2e5417a875507be262a047c08d1366023c12081e5130e1bdc17488d31ce21e7c339810f044a4824845806903a6267c85e82fd02ba100c0e681090139023e40083a2811b0124025806b00da01bc023808b12520a044dd8833021a05ec4c78bb9021d022e087817b00de01b4035804b008e012417b89b3011e022c4d886d3011a26bc3388f8d0ef60d24393408d85ee26cc035806d009201bc023804b011626c43698c0d021d022e04589970b9a0bdc4d9808b132e1b9c0f289870cde023c3798bed1f59022e0f289870cde023c964898b021a022c0468ee913360e7420b83a2811f0bdc4d9808f01221cbc17589ab077a1b9c4cb87c50ef63c341d144178abe0efe24e8416877b1cbc17b89b3011e02443e442eb8e5e0bdc4d9808f01220baa1dbc6d315f50e764c180bf0b9604a217bc2f704810c4e2398dec85ef07944c386fd011a024417b883b137626dc18981d31336267c848839d132e175423990391d9a15f43009215169219a21cec08d01221734719862f0c6a268c336860102d22f9a1cac5d50eb90c4e2e1839485ef0e740f289870dfa1d9474f82f70a0a209a17bcad51051056e6ba8838821f074c087412787c615fc23a8d57187d043e09389970b9a043c04580911c6618bc0ad847f096e1b2436b86e7135626cc3d989bb0c6a268c95483bc82b7049c4cb85cd1c6618bc0ad89a7012202343368601133e043c0f2898700de01b4035804b008e012418989b10dae3eb422a82f71336180c4d1855d05aa17e217bc99f021a022c0468d092122175c2bf88c31305056e4cf8127132e043c086808b011a024437182f7096e266c23f8d092122175c21585aa824f043c0f2898700de01b4035804b008e) (ReplayFast.packedGroup 6 0x1d6c73f869508ea2b546718af11e160a3c5be411388e6448c3fc8dec80b30e24089404b8b7236945488a970b5a424402c804b130240240e680d70afa1154239846f027a279493f812c827b00fc1c38905171904b65da8a5a8097284c1aa812d0096279452d86e50f55012e3968a13025a296c14c81a714c21b7422a803f022a04f461c804b14ba41a433f82cd0e7e077c1038a6316fa06241c48ac4853302c409e41a78e021154509812d14b6045414c8a5d0d9a19fc0ef813d18720b34103929505ca069a166c3550d9a1a9c892832d06622c0c28e819b1e9e22041ef4299a12215ec025c04b034f2df482b88e880971be401f8a1300c6012c3bf83890313289c50981a71762038c893834f07d206220d3c06303aa069c0d1818985fa09c2025c355009504f6237845514260d540968a5b2122045409e818914ba0c4c53086dd185a0b3452f80690ce619fc0ef86690aea0a64025c2070662038c77d804b144e40d45324299807e099c94a83890532289c2408a631f2e249a189d091062619a6065857a8627284c0c48a5d025a35b47cb907f14b10b365a280d514b230e4314908c831304541aa812d027a11bc166831300d2035461c86290312298c6c484810712289a166c355025a296c366869f022a04f401f846f08aa42444908a6124a6020c288830907622b84836906903be1cbc3a0873f14c62e7c4178a590c5215d45be8efb0f3a038c34183a309a222ac1e1413d88de115452d83552122248436487010df233ec5308a5d14b230b41848a5f07622b848369069101a077c397874114c620bc3008b7d0f3a1a0c49389210e820e8c455886f101a0ec43fd809b07860b3407b813d23320e9a166c6371ad219a43df82cc8f3b0ed4513813d0ed11cb68488dec86270b9401f83550616077c6008265144e081c6758a64827b09e483c412da1220c4a02cca912122369454b85ad0f3a1cb44c080590f5211cc87886fb0afa40e473287570ff604f40968fd68f53279452d81ef0dca0dac3d440599522369484885ad1bda1e744f28a9715223694396898100b211542398cc314b51cb62d68fc90e5a01f406b896c8f5707bc3d4cd9d21222bca3ceca911b4a2a5c2d6803f07022dec6cf477f84ce0a541344779832a1a623bbc78b07dd1d1633787448eeb2564664443f85ea10fa057c66f114e02ba3b4cad522a102be3b280ae8ecf18c44e6475d80aa22f23acc2fb23ee3f5a3abc4731bd51d461ce88e50ea11d363988a2a8e970a942d341098dfe18a408443958dfe3d641ca810996a604223a3c5571e951d165bd8c048e770bcc6d4473380ea15ea396c55b16ad1c7e41092350fb51c6641782a116f91c162688cfc8e071a6c7a6869c8dc31bec76846db81aa0642055c1b301551b2e20f86bf85060f1235cc46f1ea51abe40192b2892f156c24b46ab85f2003420590a88b3f28141aa8a1a8ae31cec04b433b84f2246a176c16704e20ea46f983e684b729ec8928a82808b1aac0b3825b0db609e45f382fd04e2100c0368eb705da1fcc393840b0c3e01141e78297053606c41f480810ab227242b880cb0d5e469c800822f190622cc19d859f101233a451a46af900e2ef4136880900450bb60b3825b17ce187c17e86db04e2100c41f86ab04f201b414b8eb7081606c42ac85ff0ffe2724339871d0ae2032c00b87e90b4a008c176905284b71aac17e8559036a06cc12d838b1e3d1aae2ac808324c206d45e8404582ce156402282fd04e2415c36d8f1f03662f441c5c167075209c42718df300d101160228167036215640b2c2fd139101160b3840b080606d45f386db0d5615642b885750d72005c378816519ee01141c5891482cb15640b386db17ce15d435c857102ca23cc35789488d73020c93a92608d57187403a9258814b0a3c17d829b01491a862ac812e880f112c59f4047880e0d4201ec3db06a1009601280470079031602380c48d33011c71340eb804a011c0754683808e1a0a348c025008e3082346c047004a33d2316c025008e336a2e4c047004a17221fcc025008e0fe230cc0470e05185e012804711c50da602383688c2b011c4d44611804a011c80d4607804a24ea241c025008e120a049c047012517d602380250f390b3601282cc843b011c10e45f3804a011c35c45e9804a011c7f643fb804a011c1fd45e7808e00942f94097808e025a2e9c047004a31aa2e7c025008e34e22e3c047004a41d22e2c047004a49aa2dec0470d9516de0238c508b67009471645a7808e37122cbc0471cd515be01280471201150601280471c1d14c6012804718911376023802509b909de012804704ed045e0238025022d008602380208a0f00940238d0089f700940238b1c89eb011c0128d36878b011c1e2405f804a011c02f44db804a011c441411d808e009408e44d1808e00947e544c7808e2622260c0471f8d12d60238e6e894300940238e9688d300944da445d804a3cea229c025008e3b7a215c025108d109e012884a880f009442243ef804a011c55643df804a011c67f43db808e009443443c1804a011c42843bd804a011c4314073804a011c03943a3808e213a1cec04710c90156023805486eb011c4304361808e2b321a8c04710b90cce0128047175d0c7e0238afc85ef011c55842eda3e22b242d342eb9b9a289a15ec601199d0a0638084d08013))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c41d83cd094e2e2c55d844b05c2041a18fc73f063e29ba16bc73f14de0b5c18fca71079a2aec08642d794da0b5c5388e1702d50b5e5388a5905aa292c369840f0b160ccc852858f124a362c35282ad063e0fe216ac73f14de2c245368a710f0a1b4c20789250d4a1a8c23f82d514b2012c70b848f11c2162418f82cd02d50b56577855b0e7e29bc34f812d14e22c2402189ff027a1754100816b07d20bf46d78b7d0d09080631788351a1216a440280e3191a28520d4c4650b9a1b342a28c6f20d207bc0f885670972185c25a90fe82af19341de88dc82a7488c16b413594ce19c421e409d878e0bd4190831d07060802046c7230a5614a416a88a080873ca43e28a6b0f9629b4538804305e6023440283bb040e157c5d3846b14ce35f4534408d808602341bb8a710f8a29ac3e58a6d07ba1c6452c8e1700ee29a440187e50b1101de3c2816b0b120fa4071833e80871f1453587cb14da0f7438c840f142a010c34f813500ee18040a980fb0139054e3e28a6b07a2010a09ac7c514d6010c3398a710352054c09a8a4b02ae29645b78d8a826b1f1453583dd0352214c032882f081e1c643e58a6d142a010c09a80d909fa0bd48de41a98f8a29ac30080fb081e1f1453583dd0e321f2c5368a15008619cc34f809d02af20043af41358d3e3c2c30083e3013a0bd4475409d9496296470b901f1db231f466781570ae5010e50a8a710f8a29ac3e58a6d14d2010c3c2809d1962279a04ec09d174a299a04ec13501620e0c3e28a6b14e2010c1ee871901f621cc0ef867d0e5e02745c74135870603fa046c043035229b41ee808d13ce1b9409a8a66880f20ec1ee8406808729a402186d314d9010e53486cd0db2010c53347cb87ba2aea1ddc80506ee0eea3e2c80f14e11efe2e6804b156628ea3d9c67303cd1ebe402855f174d0f4640083d08f5720141e8c55f07a106f60de80e90245162e0cd858a867319bc2ad83388f53156c4b2421d9eb61224351858d0f0e08723cec67306711de616184e1836a14cc006439984f609e40b1800d09c20e62066c40101991d9e3aa8aee8ebb299c3668a6885e31bb436c86e5147629a43058a6683531edc12786e90dce279c51d8383035106965258b131475010e02189e681b70ddc17984050886036c0d2808105e225e41a0417182e219b239fc8171e511cce07483da8e5b0fb41f747198b8617445258f0313991c5e38b87c70d46144c1f747178f8e1f0c14484f306c11c261208a688d871b9436689e7114a29a2079c0f3065e162e0cf8c80818715ac90c80c2866b182c2548a571aca1c2419a8a210de219bc4008f0d093a15743618207058235fc65c43359442276453280ed141602fc2e58d650d3e2f247df9207066a162c0cf83df1636337c24a470994162764538860b1cda295a353c389018e0512305c6f10cde2e04353875b1a82033c30584968d4f11cc378866f250a2e043538ef7092e033c18b91888d4f1bc43378b810eca4622350cf151bae0eb2341c62f1c2e415c62646458ab242442c3858b01da1d9a305c6211e51174e2ad85770af611bc06780688b6f156c399453985fa24221fec07307f91316911836088b3116433d446b85e62592089c5db022507163aa87f30e4e0e5c4144001800a00040e2443587da35a420d42a98c6215ca029c0530a7239e43a085430c0a1f24332866d055218dc0e482d700e622a2219c57f0162324a20ec38919510f662af8c9e869f1b344648b68834f069c3944315940a02fc4e94313819225b214cc645140909de42b8374849706e40a441c58eba11aa0d4c1a91a0e11c41ec41b788ce182a0d3c4e5001906261e088d082830ae4115404781720304023412d825a03ee1ee8d2916120bd413b80fb229a2df413c8daf138e10b40a08bca81f70bd4694875b0fb61d8470580d901f610b461d91ed1fb504b658481891a52092c0d381b7079a09dc14c860116fa3c7413c8821102228ec53489cd124a07142a28785098a1f1c2e982c714ce1c6409681f90e110a6658481b7079a09dc8a6872f10221c5a13bc61f10a6058417e86a0838b0f348a68b9f0c0228ec4e68545204d06de0d3824b1612282c4ec81b714e20714397875b001107165418a4716122a342a2893d031245343008b7d0c4e333c09d866d04fe09e431b81c505321c244f9812d1cfa29ec00484630ba60d8413b429984fe2a0c546893d0ed2077c0fc886b14f6002420e87410b6d06de5848017025a002439781b6834f0624584813d0532069c5238a8314ca34444c6845514e2413c06a87db036d0a6653f8a60834f2c2409e81a713f2280c7628ba913f9069e584813d022a092c14c81a7062628f4408812d002e28ea189c7851752204452d83cd1dda29620d3ca3f22ba29cc6678601034d0a660c4840f053224b451f915d14ba151466785af02e61924189878d08d206542c443138b12488c73c87788533062420787850532435451c89190b122c8c6be90a510720c7c166c2ad03360fe214cc78516120c544088a590c3e3274013424b9612377409e8a96834f34a4584812d1e161c241d883e1085210d456a84750472077c125855b0afe02c40658fa706823594186418996121b240969266827b34a42ab85d70e3e45341e68b7d04f20bf4065805b074e10cc216814880b3035402c407787ba01dc417412d8ce2) (q (ReplayFast.packedGroup 6 0x2494514808713fe29c440781ad14962e6442087b70dc60d9c33f867b03e207ec560853f005a231433284b1139a296423f85d7040107ee2cb874f10b2071c47283f307e20d5c03941ad8dc6310c7118bf308ca31bc69f828912e207bc25a859710aa15148bf41779e36199c1a881771851049e7bc8566821f20bc1d88f572109021e09380871496170c39f8a6f003e28a44928a7115de043c17a83d31876210418e87b70eaa0d345c786010ad2159c22a81ad16c6093c8d681fb139a299c0e480bd198234fc711866d0836107c31f82830731093e00f8a7116c6285439f8a6f15de1d544f391e714d2083c206833323d906b60438a4b0b861cfc5378aef003e29c408788410eaa2e3c3008a29024e0f4c17a831d069a159c2b482ff124a0de41bd89e7139a072405e8cc10cda20d42778f770d7e106a093c0871496170c39f8a6f003e02c45388aef021e21043aa8c63171d021e03a873f14de049c5be827f0c4e355c1f18a670c5218042ad801f145224945388aef021e0bd461d8a9b24b209e43ed8841063a077c0fb81ad15e20d344f387a30fe619cc372906514d2139c046867d010e29640258e1705ad049e03a855b0e7e29bc2bf8455024e2e3c533872f0736093c33d439b8e7e1d9c53741278afe049c23a8693246d0e661b0901286671bbc796431f8baa30e2178c6d3119d0b5e33285870a261a4216ac80305f225945e891f717fa0d2a15ec5d1139a173451d85c31496012c17889e704820e543ae425185e6355c47b8aa28487175479f42258dd2090a10cc51502ad07fe1ba85e910f2030a0d5c1c10b16106a0d2c499001900ee63b823500761054121415181ae46b209ac06716fa156c23a8710822f170c6fb8116821b0bc4366813513cd041e40086bc803f007c79440438ce6321a00fc01f008602146f44043803e010c08383cd05fa217a083c15114d2007c0838a5914e2200416a8659093e14cc960852314da28ec66783cd0c023c2c086404382a229a400f804313fe299c0d58a6d107607fc32c87a70432279c37281ef1f521cbc68d8b090349086617486f7176507fe41d801f03fe0ba41e687e083ff010c4ff89e71f521cbc6e141ab94ce0544534801f020e2964400804313fe06ac4f38c7b14d619cc0ff8659093e14cc8e488f9044907fe02189ff14ce06ac4f38c7b14d60f340418403043106ae3db815114d2007c0838a5914e20b5402189ff03561dec4c282d7142a0d541e6816b03fe054453486730f6e200432c90bd02be12ec8e48a3b09be09446e985ae83570544534801f020e29645388801101e29ac0d5810714b205445348a71008627fc4078a6b05ae28541aa83cd02d607fe0418218838b18045be8025149506ae339865902be14cc2958a3b0e4a1cbc0134107803e160c329401f808627fc083801f06d60ccc4f3401f808627fc0a88a69063e041c40181ab14b229c416a8817081e24940e28a6d101e29ac33983cd07fe0be400f8955074e36bc4f381ff07321ba415e87250b12038c1a586b11cfe299c19fc1ef01250af60a88a69020e29c402189ff003e279c4078a6b0e5e1d6c7d48a66838b2bbc083815114d219cc3cf87551ff61c9c1cc8954820f06ac52c815114d229c416a804313fe28541aa82bd161220ec0838a4b07d2100c7bd832d0f4e11fc5808207038a2b4a15ec04313fe0d540a88a69063e0b5453883f50356296476c83cd081e2494536880f14d60cfc15e8a67049e0e6c300882f10a61cbc0b68e6908ba19ac3e0878b18fa11a21cdc35507ea3b6446286670a7a0f6c1cd845d0c2a3f821cdcbcd02de0c2215ec2d502a229a43058f0b057a28ea19fc2d5008627fc0a88a69063e0d54538880f14d60fd40d58a591db20f3440b840f124a292c6fd8fe91d0a080c19f8a671e1618046678c2e867f0d5436e81f10125080e22e86990cd5041e58481068357080c50a81ab15dd080e0a88a6914e2203c1018a6a8343111c221883b03410cce0a8801f14d10b5657782d514e10c7e2e187bf14950b5e4008673044e212420282fb18490b560a88a691c3218bc0d58a1504070be42af896483570f340a88a69008627fc1aa816b0356127c10c41ab8abe0d5440086730b56038c19882070d8e080c0d5859284330bf41d483a702c609ec4d2416b900219cc1f480cd177221220a8c04313fe249439f8a6f079a0b5452585c305ae160c0a883e907fe03345388a150a220d544078c8d065a29ac10c821b02d619041ef8c43110212848368a671e16180456d8ca301ed05ae1f483cd157605aa0a8c73f14de0b5c16a8a4b079a1a7c02189ff124a0c7c3f987f7100a041c1d483a7142a29c453681510f0a1b4c64a833f101e20e468c8a6b07ee36bc35186a519620e6419589e7013e120c51d83330a2214f4630924c8667170c49283ef0b7a299c0ae8332867f1b4c5388785192a0ea42e189250c8218fc5778daf0d4a32c410d89e707de310c2de84a114ce488c7858545030628ec199c6ff062d0c7e57782d514960c7c53686d30e7e0b5c2e1804313fe103c4928a710abe1e14199816b0d4a310c15688f314ce2ddc73c839d115a0f0c18789cd19f228541fb8cb11256169c38b433394e229b419988f314cd0cce317878514961b4c2e189250352253451d847f0b4216ac2ec80e3139a36dc1b681230cbe198481487c0820f) (ReplayFast.packedGroup 6 0xbf430084ed02ca28cc02284e516aa17fc531862f1982275c0f98c7f139107ce0658274808b0594519809b008a0bf449c800d054609ec0eb810b049e0ebc50f83b11d6e1f747e6805d056e0d6c1078671141212fc75a830715021ab400b8a9314f207a435a84350d46120c522404585fa08b412e816902ca0114006827b041e07cc00b82b7107e1fa2116c18f030617b4022800c82cb0594140822d03d90a0627691210bfa033427182fd0fa107b652a80e309da07b406684e516aa17fc6428a6283db0bf407184ed075e1f4413d84ff0bfe18bc6bf8c8114c505960f6822d05020592116d057045a187419d4281816218042b48a5482cb13b40b2427594aa265453141ed89da17f427182fd139204bc05883b121163f345198ba1141104fe2768601203e02c40b240459e5213b45478a870f6e24e428887a110b613948989121008a29e42ff8a630c023f744f8862f0096162433280e3027e1f5c71c859502da1cbc52a867d17e633bc0f68398827f1fec4e480b1203e32d452a8075141101165478a871e5244c427684e50bfe012c292862f14c6216c8908045143e09d43fd867315020a042c4896101c6275c4e480cb17ae04fa13aca8f150e3ca489884ed09ca17fc53191210b2a295417e8dab1e522a3c54391210fae063427689c8808b3ca402287a304ea00340b491212262298c4528a8110b629e436682f900964584140847f08f6152c35d858901c606fc71c85950e5e376409f41bf9e5213b417c81bf0fe61fbc4e4883f031a09743f3428194c6012c8b08586808b229454082f90102102c0228167116a29541d482710c5e06cc6bf84ed071637cc5318f1f00d214242828f7b027f13b40df847f08f60a0426a89c9027e177a13ac27b081223c212fc3cf04ea22820b1c5db0ead05262ab880505f227240b48163001a10241a582290cb23a3c2d24147951e155c4ec85d7028e288417c8e5d198a041429780cb13923d240b18658828f2a3c1898a8d161228d44ec835b028e29ec0a48a0b04be02c406a8cb506160c2458789f303be0ec45cf882f16fa04d4577425f85fa2a3c4ec87471e121154314862706262a340a481470aae016c23c89c91652058c5418efb17a505260a38a7b05ea3c1487e83d302a2187c22a8cbb1c02464a0a3cd83161228d41ad83250bae155c505814701623cc41da41478eca044c58485d70aae1d1c313862905fa016c78c89c902c649240a481470a6a097c7f1431393b2175c54785570f6e0d5c1cd91b1062629ec01183cd027a2a241da8f491026007a1dac0d516a620bc2ba8dec873732dc0114357820a201485380228627282c33b87b713b22a3c189861f004604f457743138bae155c3a385770162035422a8309176e4632167c2330ef9003e0078a428157132c055913c857b1fec18942a18c0628920a0c14121ee0eaa144c50d059d093e28684ff0e5108b62ac80cd2242139430e90570bfe422c13c8779075a1fec49941fb831e0f9a0e2cfcd0f59068e0e083f3083504d61ea810d84f2093a043cb7d0ba5007e00f8a290e7e29bc04389ff06ce2bbc08685ad0b8617342e8804b057a292c51d89cd0ab62e64420871f0226299c57081ef13ce0bf4065805b176227240d19248821b2bbc39f8a6f010e27fc00f8a2906ce0434533875b026a21048a68b250762151c842413595de007c514808713fe0434533873f14de1d6c3388367038a0ec48428307045a04d40ef8e7f047214248df8de1210107165778087021a299c0e282790e7e29bc3ad86711e1618045be8a4b137a159c4ac84550dfa1a520e2c73f14de2bbc3ad8671010e27fc00f8a2906ce1cac393852d184e08e434a81df060e0ec459287cf1081043600f8a29010e27fc39f8a6f15de2494199810d108207ec0f481c505122e64525428983d20094136c6012299071600f884115de1cfc53787630fb220ac00f8a29010e27fc39f8a6f066624940e241fb803e21045368a29010e27fc39f8a6f06ce3334183410d803e28a404389ff0e7e29bc19981fb14762bbc3aa82a109d6388c8428a4b105e18045be82790512043400f8a290baa176c70b8cc11399043604389ff0e7e29bc00f8a2906ce156c577875515c209b40868a6885132bbc04389ff04f21cfc537875503be07bc144433386ce2512150c7b703f628ec00f8a29010e27fc1b3873f14e2080440789250b2e0d441ce80551f5222a446888d713ce0a841cd89cd06660d5c1f98b6308220f6c1ec8d5314b10e6e0e480210c3608d21abc01f1452021c4ff836714e2080449283510f6e28ec1998357073233c41ed435794e218fc41c8c0f0f2a1c2452c433395de29c400f8a290666285445283d914d2385c3cb433394e2021c4ff801f14520d9c1fa88910e12385a150c9e70e021edc04389ff003e28a41b383071812077c0e489cd007e0a8420c82c705b209ac56f838114290a8600f8a29039227340e08aef14e22d8c1f888a50d860f641ed8a6911c22962100c3b510b20c2441a8f5c83f729c44078aef0e7e29bc04389ff003e28a41b38925035a292c2ad8b9910821edc3aa820108aa118c3888b7d054209fc0fd42a195de007c514808713fe1cfc537892514e2203c0d68a4b06ce156c5cc88410eaa080422a871116fa09e441186e30cfa3ea40ef828993ce093e17282a08403007c577873f14de))) (q (q (ReplayFast.packedGroup 6 0x404862858d08fe245a048c03f0df2063203bca951c3a01741b38017145a089c1b689c5069a02843d3840b11e9005e02e8367152a024400b8a271e6a01741b3836d138a387454a813f02c9005e00b805d06ce01dc7a38a22812301741b380770d3e0db44e28e1d152a0d34048852f094a201417c8c451c9a06d40b24091812201741b38e1d152a059c5199231101e28bc3aa8811003e195c56380a50269059e40b801a802f006c03b869f0c5e01741b382eb152a0db44e28105100a38742af85ab0d1611fc0488a230dae48c462d8635145e007c3aa80170bee2b1c31182e51c820792048c05d06ce01dc51185cd0dae1a7c1b689c51c3a08c454a8a310a8a024440281050abe059c3178e5d0b56289423f868b096e00e442b888b034e19b40cc8c430395069e30082a1030f17dc00f4167952a01741b3836d138a01dc5118a31012204142a285cd0dae1a7c70e834d0b5e333c0dc860102ce11fc34584b7006a326c0a285d70b222fa4150817d8bf6007a0b3c05d06ce01dc5118a311c3a0db404889c5152a04fc0f6412f8a8a072c444888b10ae00e47e184b908d249f43c484c481231b5c51382eb1aba2af465685af0f121e1c0ca846880ef1a7c02e836706da271470e8a95069a0f640258a2705d6024436480170e0228c403b8a348123387454a805d06ce0db44e283d903620244103805d06ce069c0b3805d1c3a2a542a5836706da27141ec8a27007e0d340418f370bb62894175804b0b0e11fc17c84d508aa352c2b58601054202c400f814509da07540be8187025d059e0488e1d152a088c5f2820700ba0d9c0b381a7946a28c4369869f1d221a920b3c05d02ce006a048c05d06ce387454a836d138a0d340d39291037e0d04048840b001902461a68a951c3a01741b3836d138a06fc0d3803f0efe0f641758a270096020c2a58f370bb607cc512858708fe135422a84711a9615ac17d8069054202c4048801e83e701741b3836d138a0d3470e803f04ce1dfc10241bf87b206c602580e305d6162451341a7807e1dfc13483d905d6289c02582ef1ace31fc81b405d9c3a2a541a689f706e627040f9804b13fa248c0d881a7037e27e401f923103f61fb402e8a07153a162403b80e319f645a41a041fb85f61be46d1818d146e30720dfc1f3037e27f20f9c9f706e6270470e8a9507b227e40f98e1d152a081c1a689f706e627040828d3d0fda1b5c555813e836b06d42978be4827f387454a8223020a157c40285ab1afe04fc91841f3952a38744fb8373138207b617d8164837f17342c189231e8e280c70e8a95069a16240718d3c8363387454a8207044e1fb40d889f90dae2de20d8ce1d152a089c3f6820713ee0dcc4e0805d153a48c476286a4834f2a541b38373138204041a6834108162a520c7c5ff003d059e54a836706da27140808081069a48c4408801f101e102c5178d1702cd04fe408801e80bb0d3454a8e1d003604fc918803f07b226044fe880f140a1d540c7805d01062dec79b418f8a6e15344629085188104fe5058d230bb227f42ed89fb124616b4408801f0b12038c0b4813f0a71059e17c87551c720034205816707160d14830904a831b089c17d8be10efe359c6b140a18dee089c40190fb16ea1fec0504165900a04141c08346826f1fec40290de821707241b9866b08b61082083c673020d022e464859680cb156c03a85b723a615f2030c57b0afe1754690405d8e024a3a00dd18900363ca2022c2fd011500be3cd802b878223b200dc16905fa0634015810b07520eb413c84ed025e415c017800d16aa2a44022880900c2006a017c4ed036a06c42ff90d91391006e17e802b075a09e4276812f20ae18041d4810b1012006c0448a57146a29ec3db85c30ace11942338569077202c44e481b1001a14442728e151f0500ae0c6802f101201840158fcd09c6158475b850511ce20fc04486731b3100ae0c6802f10120184126806505fa059432b91210056075c00681b503660bb2015d1210cae13b44048a0b146a0bf4015805d00d2062c4e480e30366003413d9199075d0176015912109da20245058a3505fa09e4138829705360a7c39383e91f12017433980171506479c4f9848104c60994058838d026e27220b2c4ed005e2024505818d00c201941d882fd03f63adc8c0827904e202c439483e9139213940719129001a075c646802a80cb00bc404806500c248c2032c02f101206341e38fcd146a138c1b8837306b615844f989d9144214144738b7b037e0222017c2fd02ca28cc032837306ce0d6c4eb8a09143e00bc2768a8a80cb05940c682fd031e0f3c7e684e31dba158452a84ed0c0201942ff80450ad206cc66341658792422c271856100ca05920c7c18d05fa063c0eb84ed005e27240c58b3922ce0e5c20581a6805f06340eb8b7b005e47dc4eb800d14c644842df8044831f28cc5048599143e063c17e84ed200e27220c7cdbb1411063617e818d09c6139438e87210e2a0ebc1d69187019a36fc1d88fcd001a102c54a84ed139202c48c08809061228220c6c5a305fa063429984ed0ac2180482b8779075e09ec6bf804b0e92272405882751012128a0c6c27904e20eb4161829f0e561fe427085fe80cb415c2e18a54808b05a417e8601008a01940c7818d0c4217b47b9809103da00341458a3316aa2dec8b08e0c808b) (ReplayFast.packedGroup 6 0x176c68e8083233905f66b28e1b0482012c09891b1255a1be401f834d1372019c0d98d8a829f04c46b291b11c3600fc54a834d00b226e42e1817d029e1be412092ad0092019c6c5847f036713540718455186e37520a7cd65152a386c02c89b90b8604c475091b107422bb40b6803f13ea0db4488840f069a28648298c230f0a2ddc4a68d7d053e39e423f814f255a2d342c4883903360ab4101414f8bb209440a78be9003e2aa462f84d282fb46c4408880f1012167c50f829f1e1504c66b28e1b02fa0d3454a81310eca006a098c135032a1c0410482e90fd6152c2a6813100d2322c0e883cb088505f654a8e1b1aca06541a68701007e0ba413583a1183e414447e91cd02f90656104870105d20b0444787a5026105f60be8209007e0ba4380826b03be49a42a581311432322c50f8bf9172a2dc20bec20905d21edc2078f0f178a11340358c8b039e1e9a0afcb3505d5052e6b292ad0bb2386c01f84a9122227d41a685c316ee057c0a5866d0a2a150c2b480c10606184402a867f0f72231c22f84930d45052e2e18d65069a052a0afc5c30cce052e0dc8d2c814f359470d8017081e045475089b90b72022457f803f0b0e11fc407859f1012019c3c28c0f0f1a029c0c98ed914321be40af84d50fea11546a58a1f079a180430188531e162aa40a2c161003d029e2c385890be60f7c1aa80f110f22c6c86680c2811337ec31d85b90dce151465685af178619242c481950d32170423440679372386c6b28017069a14dc62f80670106073c2a885530a0a00fc04481b3035e05140538c99003d02264dc8d650b72160c0a59127046d019e62f853713723a846b2834d0b060224033852503b2177457f85550a0a32640be91b117d218ec12585ae83b3019c292853718be022470d8d650b7200fc0a5c9b9069a32648d8863b118a19ac30081b91a0a05f2033c9b90a6e317c0448e1b1aca005c1a685830aa2154c006865b00ce141401f82dd03b2307c266814b17d208de64c817c83b3005c70d800d05ba35942a9803f2032317c1a686ff04d20b0415c872901d7167c40791b0811316e42c180e301120d545a685888113160c07189230b11004638682311f42158c254880f14f6282c0448023231a1cc409083dd04de11540ef8f0303b227647048a21002249f40ea86451ab629942ea8b2915ca2aca008c62f1e822acc532863101da0a342bf80b100220494330823b0f910316305834501fa03ac3978da5002608dc2238da50e5e203c4f98a8d150629944ec8435229a1b649578cd30e6a4294146849119ca191c31880c4846f2a24408801b051a4532075c3450c16369411b8a89150a297c53e89d313da3ccc369863b214a0bc47b787c30b120b2c0754237846e203c541423781fa0da411b40fd85fe0dac07e43698f1e10d211bcda50026203c4f98a8d14ca276417886d91ede2d6485287c3223203ac11b8368868b112c20a84450036042424b86ff08e60d1454f8f151aca255400b43458036042424b855b082a11143f987fb07ca033c90a8b53104e20bc225834d1aca005c21483448897006c0848497019e2d4c41783b10dfe11cc34e81df0ab60f94058830d1615111e5438088888b1bfc305803f02c510d64368a8c882b0e5400d441182d20a82206c37b21dd10160e886a6880705a437e82a1031e0a7c14084e917d601a429082e525850e961d281691f490e961d287fb02d20ea21d2c7ff0d2e1a6c1d286ff237e063a1fcc25105f232f40b485ed0d560ed47a2818f09321a2a1fbd08110520a0484243e78cde1bcc6e443c7853e0f1a1e7c0dd07790b1612882c483cb32440f243c987fe0e9c7f9923d08890f1e1408068877b22842f68b4e810302045a7806c87770f4c7ed8b5d01ba0c74190837923d9097e1288b8f053e0a040348169034e097c0649215076a06ea1b2c0bf06ca1c1c65943b9907645f21dac27504ca00321d7c829104e0a0456a439b8c262fda1cbc5db16d50e368548de505410e2e65e82d5026e09940b486aa807b071c0e0803c86cf28c43a68a2e86b312642d5435793c227bc3768a428677297c3988a5a857b0bcc1bd8b7b1b460af2189c6dd0e862542177c42f222d0bb63c88b2e85d72c8400642bf840e2d6215ec66f057908b676482bf01a1088e168822c809f18ec111404d809e0132102c3ff040906d692f81b4827f200409f42df80c6470a15dc5e50cb10ade2f2862a85471794273401f8bfa007a150c5f9003d05a60b4801e853f189400f429b8be2007a14bc5eb003d05860b0801e851b187c00f42818c46007a13ac651003d09c6272801e84cb193c00f426389c6007a12ec4ed003d09462ae801e849b156400f424396821502116c6eb0b91088e3c2856e809b013430c421f8b8e0c22107c563043d08161bf828c83f738046f341f39002442a0f6c6fd1fc506f61ac81bc83cb20143ac404780ce1da200ac015008d0756227850a837f1bb47d1406d857601b2075cb3b01d506d6357910683631bfc2cd41318df204c200cc0190bd1069e0339258833300642d9418d86f6094202cc5db00b1059e17c82de827f19cc42441358dfe403a080c6031a7d02962ab82428143189c35c40778952360202ec3d30035005e70e8a95069a01741b3836d138a005c51680770122288c2e68d4305d628d46a18a27044e203c5178d3d01c6)) (q (ReplayFast.packedGroup 6 0x934150818700ba35847b58ab90aee15fc2eb81b31fb63c520bfc28d049a214c785817f1ed615fa0eac28d105e0934150818703aa058442941d58a023cbc4078a5f0baa02a42d441cb90220a341268187105e140439782a1102e158c41c880f02c22d4c429806924063ccc542827f0dba1a7c5c181cb09522acc0e7c04b14be19ec2c3927d03a9072e54286dd126248142d78ccf02e62b040e2c61b0746235202bc3e9102201740d9840f051a09343178839101e45341e683ff019a32dc397805704ca14ac54b814516a6214c9339203240a2a144988e491436297c10e867d0f920b3c196405d851a0934005c84110560ec402e8017001606046a78b0a83670a34126914d019a10045c5842d036617842bd8289038a3c54150852b003d06ce146824d076a10420d8c80f1755065e33786f1093a24fa081c1cf020506560be886702bd05f63fd816382d20eb20afc27904b2033414d891a829f184c30783c3074622aa0a5c60f1ec615b2095c66f1a05041e64a86a50d46086c24140c78f1a1dda024c811053d0016002804906aa282c0958a950d1e28241e6882f0187204414640a7832a01aa002c04906aa052c75089b9141604ac6b2800501861dec7618ec50ce61c940538241020e46fc23f86952541030e0a7804906aa1a3c5048a951416052c75083cd137200140958d65014e20440a980c7152a386c1e6812b069a057c03483a1152a01241aa8e1b079a04ac6b2834d05c6030c57f882f0c0234fa0afc82f050201a417188d907ce322c943414f80920d540a5868f141200140a780a682a70a048a6414f952a0d3470d8d65025601241aa89b90b860f34414844103723a840618aff0a8a09b433640c3807e090413482bf1405001602483550d1e28240a589b9014e160c750804906aa282c54a83cd02be3b14024835502be280c2e186c91c36282c6b2811504622a54207814f170620e43208b590d46086c1ef807310f22c6c45481530926001422780c282a715140a986d482bf170c3648e1b00920d544868d65022a08c437986f907422bfc2328e2317e6151425c92190e8609dc01c414f80920d544868e1b1416359408a8a95069a0c9c5ac8a030de61be41d0809515fd029e02483551416052c4dc89fd1246362c05383291071052e70d8a95069a006c17484228257015c6b240eb85d22c3c41d812a80af006c075804906aa2a543ed805703a23894063c29f02c2031c0c841318de600fc59a800d19ae1012081c1030bb20952095c3e1083901260248a2080cf1fd40c340498036019c0248a1d152a103c787876510220eba024c06700922bfc3db91b1101e167c4048a1f0eb604ac1368cce8257019c54a840f13ea0db40248aff02561edc8d88809143e203c2cf88110a8a173433b8d651222386c3178b4d04a204f44dc814b0c020a7c140866d026201a40b792bb12b9052e785818704c62b52098c6411706203c2a285cd0dce19b40e58469110e1e3431692230ea213dc686412f82c20a82095c0670036012457f86e713ea0db44888e1b04622a5420785cd0a8a04ac66785af02e6065c0e5812f111628648d888570de619bc40780390b3e12e43ad8bec825720d4510406780ce006a04ac3e90261019e40b804915fe025475089f50b9a46c403383a11aca244454a880f0b3e04ac5a6813d035a26e2095c80f1022205c2e68911199e16bc30081b9035a28440958852826315142e686e3081e20d466785af037205cc0cb8443058e1f243e387430e821e341014095944235941a68067152a386c17480951726006a095c1610db503e61318186812b0e840248aff0b9a180404a81b90cce18d4300804915fe006c1468d3f137102561a68067152a386c174844d1076006a033c01b079a2a5202dc3e1062d012602491b1152a20241e68a1e809304c47508d652362386c01f805b0482176450c86d30f0a414c04a804908aa1a8c23f812b09a501260988d6500b609047508a950092073c0e88a1923621e140339053029603e4508414b9aca016c1208a1902623a8454a8049039e07448d8878500ce0e8436989f50b8619fc181856a8257236c2a840958262359470d805b04823a8454a8049039e074450c91b10f0a019c1d086d30bb2160c01f8499012a134c62f85250b5204ac78489b91022052c1288601030d02560988d6500b609047508a950092073c0e88a1923621e14033905308aa025407cc13d2421025654a8d65009207448d8805b048228640988ea1039e1e14033847d093202146b285d91c3600fc2a48ddb09a62aa4284881104a20ed40c340678da635942ec8e1b007e2a541a686ff03623ee404a847f001a0b745d6826880b72a546b2804903a2073c70d803f069a016c09a86ff036201a40af806680b735945a692ad00962a5402481d1039e06e40988ea12362386c01f840f069a0e8440786670cd6167c30085370a7a016c50c86f9166a003424d885309b2176c5e0405b8f0a35f40a78588809304c475091b1152a103c0248a190da61e1407c83a100b6012c9568b4d0b1235f4470814f859a20e202dcd651c362a542ec805b04a903e6024814f1aca386c01f8a95069a1bfc0d888bb00ce176412a80952201019e70d86ff0262359401f804b255a2d340b1806701f101266b28241009605f423f804882fb359470d82410df204c401f834d02fa) (ReplayFast.packedGroup 6 0x2a0c58c833301aa27642ed821d15c239845be882303be04344f940d5839209bc44e83990cd5032e191823714ca345449e84a9240e176c10e83330c020aa40ec81c70a260e6493e84f30cf500b6532804b146a24f40288a0b0ac6205c146802d01aa27640e480cb14420be40bb83e91eca064c26740cb839203b419981c30195042e2ea8051051a035408541af84f2028446f90650fe636e415140bb9022002c028828d00ee035405d85d502173d4c0d7857a8177002c14680d500ee014400b8563102e012c01680bb0026042c17c817707d2203c8b58b2704022e1c0c9c3b3019503562ed83970af6421406a820282ef01dc146805102ee421423783970afe3c541c64177851a080c0b083a88217014400b804b164e203c52f8a1b1b22161c60b83f51072015c0ad851d00e63a0205dc07700a22c2a03bc28d173221043aa882f04ca4212016c28d00a218bc150816104060f54842846f0d05002e2ad800b00a2205c0e28209141628d4918814714f6008c52381150ba2072437187b7011a0a245448755005a0c9417c8cbd0f3a20148fb8a8300ee3304300882f0762133c21083e9054e345c1a583fd0726094c0c987a3021501de31786370b5611fc3518db3005d00b654485d1148e28d40e4808d00461edc53d893d14420ccc0218a83112209bc01681770e661342016c1150c6e0fbc46583610e9e02ec30480770059010e40080428513204c0e24277855a096a137c6051aed01de03b845884b3201416a8409081647dc85e85aa841320440e2c00b00a2158c40b828d006618bc13a83b5041207145448a0b127a28d4918814714f6291c2e88cc103921b8c4cc80cb1eba410a0e2c00b00a20a340198275076a0714104c28d173209ec42082090eaa098c84341c580a2005c005828d006618bc2b18817164e2c2c407893114ea4514199820101962e1c3a380d50162080c1d882468197199c78d81c48067086c15081870bae3c547b580328017002c065828d16fa09640618a4714ca263469d8a8284b3032c14681cb0186032e00582590eaa20bc84283d704ca2a5c1378a4714ca08dc4c68a830f3a1c2c9038f6b019615fa137c81104cb098c0b4801e84b30994544881304b10996408825984b215fc0b4826c84b3024410183b100a202c412342558bc23c54136857681230584136857f19aa15da005c0230186002a031c381012101762bb846f00c63c5402e4247964e2e8458541cf839e2a2210ecb99072e1c7c843421b849a3db40c340879022093202ed08505fa0174155882e80c7018c1ea808680c7214c0318086835f3c54136415190ce0a8a0a4c36102e5035e23486991606488a028c3d300a1026639e8950811b14ec319866a80cb20445238a65090a190c2c3405180ca014439d881901320a345be8627011a2102032c09901ae156c146860100ca052412c40d784aa026610d805180ca014406b85db00fa054462a8d8303be06bc146855b013215f20fbc3e91fb506be028806500fa31540ef80d71b0605442ed8e890b02093404cc45510220872028c06500ea360c04c828d16fa156c12385d500fa07dc40291f700a216944e48499035e0aea123c265013301d403280990b060c7a10eca7b1c0219fa04cc06500ea02646c1882f099234d410e855b0af615fc25e807d06420c741c882470d82201c62e426d803e39cc15042658c020a3412cc811049728d44ec82371981080e04c8b0f105d076611b86648253080c5c7406583b22df412588190c4e0a3442080650e76023617a8daf04f201b414582a304110196125881903b221045be855b00ea019409482f3100a0c840f3828f100a0bcc0368167011a082212ac07507c62df403e81f680cb0f8c2f08064825301d409481d884970764146823b9022072a094c3e30c4e08ec5be402d9bba004c31a86370c660e7c51a8a7b13b2288454181c9005a048c09480e5095a0bdc6a441f783ee0c8211dc2f51ee207de0fb9212846f18c431a8a64843b0bcc190831d06f213f210dc82f10321d5442041d99b0620ac417872f03b229ec52386e31a1e19f422a81df043507662ad81d91b0620bc4158841161e47447b5821c83b3360c415882f108207643b58478843b20440a2421b83b221048e8908f161d07662ab857f01b207620a4c5d500ea46bc8fb8499029101862ab806084131e8c832420390560766587884083ab28d41b889f2839f204c12641cb90262a220cfc19f1a4906c658480c31939062e09583e708ea2df48bc417f85b61a6a045ca2f12621edc045417387d61cb202ec77300d22df42bd818b105d015e408805d079a204402e828d0ac620bc397817f1072203c0e580570952031c88e8a850d3e182c5c18d6124061b740b980cd04ca073a0b9c0c7051a20bc126811b02e60bf46334173852601a41cb846f014215fc6f28f15169e21cc1bb834d0361046e00f8ab90755031e146882f049a214c3b08161028a14ac066848680af05fc0e58811051a20bc02e824d0ac6015c06388530ec2058424340c7901e20e4397840f102244749028a8512624514724869f17061b9c2d78ccf0f9206e40b982c708860d340638a1b05f20e2c1d38de51621031e373878d1ad20cbc19680c708d2046c16788b709722b0c93e846c82ff2044146882f049a18bc31d8187054207540bf909503b205845a941d9851a)))) (q (q (ReplayFast.packedGroup 6 0x1edc024804d00c637042e1880f14fa1e5c66e8a5f1c46038c3668df705f2022c41c86a507d2081c1dd837b0681022e17f8a7d0046205c419808b069a0dc484e8fd1236a0a040c6408b8b1e24c41a791a3078a06aa031cdc1101e170c6fb893114ea2db46c88a1b14fa388c41c834f07ea1e548f3839d023d0136593918b0092051c02688030046018c12882f904b209d41da87a7045210241a581370b3a3c5a031c5c3009237dc01187b70016205c031880f14be33742c380e31c4611fc0458a05035a0ccc52085970dea3ea44f682271b0a329a045c5c30092203c711800b19ba038c17c8df70046205c85c807307a627b41f4840908161b941b8808b001a2fcc33e8a4103be41ac19b831a809b01342e180230f6e002c40b8df7101e24c45b68d91143620e4085877b140a388c1999035035a165c1038a411f5242c44f6404d8d3e008c3db804c81d33f441e982f50d0e0a04362831c809b170c4078a5f16da364450d8587009a20e2039c2f907a603a2024c811164e462c00580230f6e043403980171b7a18ec40b8831101e24c45028a7d0d9a0122039d18b0c7e1904086800b0c5e378c1288dc1102e20c40398835100a170c17f880f126229f436686a308fe16ac0bf80e3213a274c5c38cef02460d3c20d80bd078901ce01187b722e6462c2e1880f12622db450d8a7d069e1b3c4488e2300e6047e01e88a9023d05fe4028ec9020a081c55585aa821b462c6f182510c5e002c40b810d002e051c2e182590192203c5028d9114360cbc0d680e31482074c0dd4129986605fa086c0230016042e12f83d3161e05847d740f9850203e2084cb771afa170c31f86410126310c0f4810d004a0a9491640498b861a8c31f8cef035a080483683610b2e230444c90688047008c02488411022060414f8281210a34c2067c75b0e4e1c944ac91bf0471032659b890c80c72efc490404f9cee0a7c1408d571a61013628e80ce809301240118841102203ca024cb270046012405b804f1e66203c53e8b59040e013400b8b6d1d924272026c02300923ccc5498b33016e013c2c181930b86203c53a8a7d16b201343518e7900c6281474381a90b7a230406483f307e220d422e8412819344745c186410a62226420f865f0acd018e42083d305ea3b1c35981290a1a180403485690162411a027c023009202dc5498b33009607144078a5f14ea29f431d8df7009d0126420802300c6012440883f6809321040319081004601245a9406380c62104011800b102e03247638dc1021233b48c585c306ce02dc39889310216274c0d68241001d0326031800b102e1cbc6b0810907a60bd40ec850d00d2411c06481588213008c0848dc1034621d41208ff0834733cc0118b0b234208c40d186dd1d26203c0d68021148209044e941a3846224d494c8bf3048200844ea406380462044420806301e742041fb829f16a5018e42080f3053e0a04842882900d242140798601038a012c011872f0526068c10482f9074e018c1f48e8d22be20e2031c063164d068e034829d210a0bd42f740f3838a21040118203171e20b41d8918b0096005c593802316162cf434f806301e6068c6c58e85035e08744078a850c2a091c43780b901e9087631d8b3d1a2633ac1fa80f103de07a41fd4203838a008c3978d6103b22c9c8c580638046005c585804b0412042411882030952018c0098021113d080e9338b471d26080a104c0230096348c0028b2719e6425405b8e231d0a32fc36e880f19c2286c76c84f48407012c93384f9016e388c74286df0c7617120ecc3d3025107160a3802283870ccc2cb419f833e0ff41588276835f02fc82685e70619064e0058dbc82ff26641a841778c1a3fda0a8c97113b1051e0058dc0823f107c76a841a8227144c28a8f7a821f19cc40186f9044e0bec1a1410d87de0f6c1b0861508ce32ba085c5cb06c904264078a751d462812083c00b07d23644054c2f5015103ce19d8a6081d33f6c85f83bb23da476a072c86f07b60fac07a40d5960617d2068c64b0ea5033e0798b03005700ac3cc40cb82c2424a054c0d10775029612e811e811b07f45a5407784ba1042036c67111be156c5be80518ce21d6c41783b1210a11d42bf80b102fd00b65be862704f2054416f400b801603a451a400b80ee002c065876500da014400b8b05019e00b423991230df6044c37087f30ff21fec046843316fa0424411828f07261dd41d683e9199602a440883471791023605280a1072a2564350402d819e01dc06587b700da014400b800b102e03542ab80e9127a291c54181470b9a1b5c0e4808d02162a243388cbd14422244059802d00e643d408340b381660394091410b9026033a074c811019d035606a8811148e263453240d590222a0a067c0770016032c3b28051002e0a34126810e80ef0144505881100a2093403b8b0a80db032c00586ef0eca3c944d6860b00a20ce484282fd105e2df41f38295051e23ac3ba806d1ab20a2c6c340cb8016210458240bb8c12409a016c3ed01d23232005c55b0016205c05d8a35004600b40508147210a032c067860116fa3304317881305fa2a2413c81af00da1e8a067c02d0016028484285d50af6033c10140cb80ee042a016c051017648c453d80230f6e28d449e8a0b001612a40258a65005a08dc4098a8917320c8c3aa80cb0f3a) (q (ReplayFast.packedGroup 6 0x24f4532858f01e601247bd848f0a0e0fa417e816921520ea46f2882300ed01265418a210c5e00f44f982130db21a24485403d84ba100a010c023000e1d9401082510072008c3b2803b876a0bd41e98b8f052e17b201cc023000e1d9417a83d3171e100c14f828100d207f461d835d063500865328b8f0c020a7c1408169203e01a405881a6803b28d45108023000e1d9479288fb03be11546238a0b024e344a00cc00b23c5001e0248a891026001a00ac1c702ea08d4210841b119a0a9c1ed40078016012452b85c314f62a2451a893d00461edc02a8df7009a005c505800715061b346198999073a0d844548019007627cc00e89d9002a288417c83d902ca291c1038bf30e1e096a00ac9f30b861edc6ef82d9182a0fbc3c882ed0d463254523847f091a1c042ec803f002a31b426b401d8b8602fc61880208033295c49e85c31bee1b34094886f186626643db8a65190216c42c78a47073219ac0e081c9007a00ec12189d90f2627cc51080f5007e449438083811956323a003c049009a282c00b800b14ae28d42e180551bee29ec49e8023000e094400c86e30dca045a00cca570b8629ec711893d06660d8442a839d11521edc01d89f300f6288400c89d9007209045238c691a7e31bc61884b9060a198c60440198b8607240598cb309b625c2003c69f0092013450580170016295c51a85c300aa37dc53d8a89127a008c5328e2319023dec1998351117e00643648e010dc61b9403d8a47004228846938063000e07a400e8495060e044c1d886650c02159461e868080c703c4199835110fa0d8423f869f002e008c2e7868d08a2122c30082fd07de039456f8b031bfa106410381db07622e24360871301021cbc45987d51059006652b85c314f6388c6fb893d14ca0ccc1a888bf1ef6320434f87b7007627cc03d8a211a4e3fa400c800703d2007433f8b130cfa159424a807105ad006653280f1127a0ccc1b0835114ae173c00c848b0a0619fc1f780e5060a10bc6fe404d80aa002c0248a570b8629ec5448a35127a008c3db809f1c464a8c0318a830d9a013453280730392276405e807f13e6288428c911919621e4401e404d94f62a0c36685c31c460bfc6fb893d102e163c02689d9017a27cc28c911906a20f140d583da809b2a0c2c785c314f6388c6fb893d1fd2067c02640638016012452b85c314f62a2402a809f1c460bfc51a8df7127a008c0858a6519023dec0318a21240e03c46938fe9017a022c70089f30916354c02f810706563ae204fc00b14ae170c53d8a3500460d340ea837306b62764510807b031a2a0c366807f14ca1f4c2c3845518d211fc380803f220901fe128817f045a0ed2039ca5714f61b3461982ff0b8637dc49e88170cd601cc03c80e9073201fc51040558016012452b85c314f62a2451a893d00461edc02a8a830d9a30cc05480171616310c4cc8129073a0d8401d88a910aa27cc0868a470042276404f8a6507b228846ef82d9182a0f6c3c8905c813f1b342e18c43025222144cc8c3306ea18f406981550f2636cc89290a50b0a085c04f8426815328d4011800b015207541b980bd13b102a652b8a7b0b864a8c54186cd186618bc49e87b70152276405e89f30a3244640698a6504a205fc51081fb23ce13ec21284c081a718f42c783c107de00f446884b5046902a617f8a5714f62a0c3668c330b8624f440b81c9073602a403983c506c229941778453178d02f617a83d3070e46b47e8831b01a60a0410840a985fe09442c18a5714f62a0c3668c330c5e170c49e8817039203bc40280a900f2102c2048613017a00342b6812318d2038c1ac40ef94f62a0c36681c900e630cc2e1893d1442377c07780e906c208c48f384c703f503be0e48613017a19b40de821881d30f141ce90e680f30bfc40b80a907d203ba039c73d11fd01560248a7b1512002c52b8a35127a008c3db80e900f638040ea89f3013200ec0318a0a8077170c7118c43196a07bc02a8375017e19fc18388d110ae00ea031c80314ae170c53d8e23127a01cc95180630816102452389d90f4e1bd415e807881d3002c0248a570b8629ec7118a35127a008c3db8a2106b603a4128810b1616310c199805506ea234442b811f0dca32d40f780bf0cfe0c1c01dc5650075047e49e810d022f291c01081d313b104362e186e308ca34fc4b8865d22fd03a60248a3514420d6c0058a570b8629ec711893d14ca349c31c808b1246310c199835106c20f6c0b98adf1bfa107c10a865f0d19022e0248a3514420d6c0058a570b8629ec7118a89127a008c3db82ff05ea0f4c951808b1c0227cc074810d0c26071c816823507d60622086c0990292041e1ad832f065a4a9c078820b03fd03a608a85bb072212ca045ca470dea08c404589d9007e0e1c93780e881170724076870480c70bfc2e1881700e60fa4816804d83921b2c5e34049902246848c5800b009201346e085c31bee008c3db8063102e203c4988a7d0d9a022c6778107140a06b41998a410b2e35ec4c8802107b2274a083c00b009201346e080230f6e018c4078a7d0d9a170c677808b04a224c46fb881705fe041c0548409076a05fc84e8b8701df0d3c1e2841a81170124026800b00461edc6e0880f14fa1e5c36689310b8637dc40b8a5f19ba163c711808b140a0ccc2cb91a301de045a045c00b0046) (ReplayFast.packedGroup 6 0x2d84022820c810308ac15a928b028101fe0098003081e205c52689fb1942024a019c00305ea2adc6d780dd0139003e001800f070600cc0318076801f018c0198875000604cc03f863b016e42540198875000a018c001813300fe18bc00788110192203c585883114ea020436e8003081e205c53a810914f90206128800510ea1be424e81bb01c604e40c78ead006a203c4e98315024901fe05b807b81920014001840f102e203c50d89d3140a0fd41878cb317760a1c0a7860680f3328c143814e801f00cc0018063001e0e0c03bc00307ba0bd443983cf1795003e00180331022018c14c80c90bc6103c099807b00ee01e414c8061003a18bc007407b9b2a13e45a380df0c763fa40444077853201dc03cc601041d01de128829901920074007862f054204e40dd400f801e02dc4078ccf14ea185c4e9401d901e007453a407384a219cc400890e80e309442d085a50d1604e40c7406390220172030c251030e0a843458dee80bb017402ac25d00a9017600183cd053e0a043ed806904f2065202ac003079a20bc429814504e21c6c17e80cd18cd01361288dca807b17444ea403380663774025804910220a3401e4049800602841884033800600cc1c182f500ea2f2a019c03300762044146803d101e015c50d8835244900f62ab85d50b06017461c403b80060f34408828d049a031c09788528067030c01d803d0092204400183cd0aae031c01940498bc2204400183cd051a031c10d403d800603ec01dc03b010e030c2f0914d1a4215da01dc03b0186000c1e6914d00ae0fa403082fd0ff900ee001838307ba015c1f48319087e2d745a782b32515008e0118a4c8073000c1ee8d1e8057000c20788170172323c18482870785008e52889fb0266452200ecbf3148100562158014802f18dc6b48666802b21fc1f780f71f7d0036301813b0ace18c468a8d0b1b42005c070400b949e278c1b78b2c800f42641e982f51d8e2c3c8ef81830779000e006800b000e00ac00a800d0046000c3aa800b102e007452b86030ace115401c86710d2a08e437d86fd12b219d406788670f9e0c040b3403994ae282c301856718ca05dc51a893d0e1a1edc53d8323036e13740e1867c8057005400680030046002c00e8a3514ae180c01581d506e62e744ec8a7b1a7e291c01f870107b200be54c8a6480570034005801d14ae180c8c1801505e6008c00187550ace115401586710d2a23ec37d8a83148e26343d78a648057002c00e9183001a295c51a8a7b1c4631940588603127a0054179800307a60c741bd824b13b21eac0e4839b00f22a0a00ac02f00060054338800d0046002c00e8a3514ae28848c18a0b0c06159c22a82391e5a077c37d86fd1a26033c1d8802a805f008c0018015173a1ce400687550e1a1edc005801d146a295c510918313e6180c2b387bd08aa08e447d8f2d03be2a0c36486fb0426291c11f823d095612bc16486a9005e199200ac00d0046000c0058817002a001438687b7102224f451a8a5714f6460c5058c650c060c8c06080b9043e159c26d83b308ce165c33e4015801a008c001875500160f4c5c782f50c02005400e8a3514ae460c660856913b202c461d91ad23da0eb45d18183049e0ada00ac02300061d545c7860105ea0f4c006870d0f6e002c40b801d127a28d452b8a7b1442460c11b86330c6e0d6c2b385691a7e0f4423380b1150630ec18e801503be2fe42cb834f206607dc0e491ed070e276200ec811001b000c006801c80571f3c592401d800600e400180230eaa05a4842825d005600745b2827b02fa461a00ed085075609e400e882e805705a4842802b04f20912017c51f005d00360b4800d00730a0412e8264801b075c17c908507520eb412e840b04f200340348271053e0512015c0f90542007614f80688033170c50840178c1e4a6a003c8112305000e001800710222a22003c8130007002c001850f2305000e00c8007003a0064001800b14a228bc54489310046001c3b28a5f014a18ec53e802b002e28147bd8e3109221224520879700e200f41f789ed112e0d8c1399141094100ae5c786010502330420689d28033000c01187b71512002c5288d9114362db4517801914be001c0108a7d0056281402a91e713d900ae00180230f6e2a240058a511b22286c5b6801914be09440038765007600e2010c2fd0589006631d80d110723dec6078b0302b600aa001c0070006006400ec01d004100664078019000601245418a65146a24f401180070eca013400b8a0b1886163c03185b1148e00f44f986d9223201c41f78363096a4a6c1b040719cce3de40d5403d8df61d9401e825d1fca05a432d82570a9614ac3f5801f05ca0f1a031c58f188624f4317863d007a27cc36c911907de0f7c42b8363096a0d842508d4b194611840f0404d80461d945c78601053e0a0480f808d00d1012605280068043201417c91f702d2008403b83b5081243a2010c0f310460fe200ec2fb0589000e00c80070046203c51a801d0042282c62180490b062a0c510835b112224f4026805513e61b6448591e706c632c41f6879107de0f7c25084b51102330400180f680ab03cc128876508061bf41da816900aa20bc2f6829f05021fec0f640558762208c689826d1ca101365418a210c5e00f44f986d9121632c40ce851f02ad01265418a2106b6))) (q (q (ReplayFast.packedGroup 6 0x5340dc843b0cce1804429404794ca3b6411b893d148e01942a2898d195a16bc72a80d524461a62021c009017e185c814401380ba002c4ec8a7b141600145108d451cda299452b8557002627cc02185d51b961b4454140438aae000c021812c8027002c2e88a8d14f61b7449e823100a600243978003081e205c1e68097105e077c5be8279008d003e2a286dd004e1f2458189410b4d002e009800b0116003a01ac003070a43bc3b78152801f000c1c283dd05ea3f141de80a31795002e02b808b016e0224030803501162044009800f011a18041e3804f152200642e184170015013e13f880f000a032450d8a0513da294437480950c76297c12883bf009d0256332866707ea35a4457845c811b000c1e68061006a022c00288110026003c2078817229a2d4c40781d102c224c450289ed14a221dc0c880b106120c2c0f5814f0ad10226001840f006a0d5c0308ff101160224300808d00260454320863f101e001450289ed14a2392477e866d115e11a2046c80f24b9022600183cd000a0184064803506ae022c4088013001e103c40b914d0e5e2d4c407816d03a2058450289ed14a229047248f5f03223bf43e4878b01620b441848ecf029e12843208cce806b20440098003001e00d409a83c7007e1bfc1c4808b000a0f34079914d16a607440b088bb032202c44078a050616077c13584311b9d01de33786f304ba0a840c391bf02c246e201ac00500c23fc4064800300260e240458811001e03cc09980770c020f1c41083e703f20b8c023834904c200d44078a0515b649c47998a1b1482392453e8ccf0f8e12dc64a864115be120a03bc00300c204cc1e680051fe20324118808b1022004c007840f102e45343978b53101e05b40e88161140a290472481910dce009c3e480b106121e3414185a7029e11842b640558eb6015400140618026003c408824d051a3bd4408800f007a004c022c28d049a45343348b530bae024201ec28d0006021c7858ad508ea098c33a401380ae004a01cc003047211cc17d87a90259004e00980b70072004c01e8a1d13aa294c007803b008a281a01dc0bf061e0d4c1d880888073004c01d80b68027003c03080130072204400183dd022201dc17a842d075203740b08a9b16a60f1c8a6407b84a20b1440081f3011900e6001801307ba003c785881100430f1c0fe807d0a9d004e0308875011601ec6f1806110ea00e4045807b0c5e20440078251004201c43008095013a004c4fa409d95f2328c4e990f913a102560058a1080f7203c03d8a50811b065c2f180aa8117000c007875b1022015602a83c7050219c40af827105bd022678581df0c024aec11c4061801e360c007803b00c202240628b0a8113018401d85e11022093414682550af5018601d8039001e00847998811051a3d641ab80888043003c40880208073003c030807d00710186030804b00c602346f1808a811b018c030800f068a46a400783450006062c2ad877116a63bdc4088090810f19c43ad8003087a062c0964061801e018c043808d10ea2044045862f04a201c403081f9078d01861288003079a03cc03086ff00e220841e3828105c6250c023822f074a10b4943407180060f3406582a080c3178c030807110420a043f984770d35022e0458002811b018c0438f33001e0e549388089901e000c0d88f5e810f018c001808710ea022431a808b80f604ca044c021001d021e400800f0de6155c931408181fa0cfa03fc00307fe319a03ac10500ea040c4ba81a480eb17642af8aa680d3000c0b48954801f003c02bc00312aa20440b4402585f2000c4aa83ff079a36bc5be815d10a5008e00183dd1e05003e0078063016d003e031918b00c6003c0018023039a1b740028b310006103c40b880f161645c40494023801e000c0e68063001e001400186dd166220440118133081e205c585809303d207c40128601029e2d9c64e867a8047000c1c483cd022a0a341268057105e203c1f480951ac2046c52085db02860bf44834013810e276a007c0131be2008c009800f00ea203c52889d300d2204403c8d9714bd01e617a8003079a097c0ac84fd12f901d6007802305ea000c02b83e9087e47b403a897c80d33e84027cf331c05008e009800f1c12000c2078817004624d453b8a8513de281c8a981ef0ae1008e00780130006013c011918b1616203c4f68be313a5013e007801300060f34585918b10220a34417880f0e5e3a8a009c03b00260116408804e8027003c01d808d00d2003c01d863b0026248c8af8a4913ca2f8c4e54013801e00ec43a8e090026000c207881700fe01144e78a0113d23d0c03c8cb2808b003c01d8fa110ea38240098003081e205c045807f00d2003c01d88750c6a0e3c7048013008a020203fc069001e00ec31a838f13c601147718b2d149d01a6007803b1022013c03f920e809f000c1e682f5009e015414f828100d209e46d788a1085a130a03fc03b10ea003c7048fa10026000c2078817011a01fc044809d0116273a04ecfe913ca1ec44fe408d942e28444fa89c317c62772044c00f00763e8443a838f102238240098003081e205c03f804501120204045c9c1067e26fa044ca730f0a408a040c08117c6021e7628b2d14050206001840f102e27ac4ed906d009b0c3c0a78ca2808b000c1e68e090ce605ac02688010102) (ReplayFast.packedGroup 6 0x29ec0f18a57127a2994693839b0b9d005e0058003001e07344ec80150022460c52b8a7b1442004c4f9835f151a24f40398a651fd203b45738e23073608847df83130981005600580112306295c53d8a21002627cc1af8a8d001e24f4001860318ca06dc2b3813b039a117c4ec839b016a017c0908015150600243f1811d0e8618dc3034015951228844ec8d4514ca000c01980cd080208ac09f40118016000c00783dd002e002c510801313e62a34007800300222a0c8bd80fb15110046005800f0022008c4ec40118d3e002c510801313e6003c17f8a8d0ba235145328801002a00443d98a88802b002c53d801313e6174454686dd001e291c2a28037017612dc0df844f08c6000c07d8a890136017c09040138016000c00783dd0026007c8c18025002a20ba012c00307060f7491383c6803f000c1ee8017851a20bc42180158e5e0022009c00f00060e0c005801314ae319405880fe8027002c5108a7b001e2a34001801513b2004c2e880090e622a246a2812d0092299200ac023001d004e51089d91a8a2994400800307ba0e0c35b81e6801f004c03480150026002c17c807f12b2282c00183cd001e005c52b91830c0639b42b389d908aa0dfc3a282050d3607445a94017802a004c00582f900fe256400780390395005600980690016000c505800f0026005452386ff002e295c3018ca313b200fc03a802e802f021c1a2401580162a340018a0b001e004c1488a830da617344c68a65002a40544ec4015951a15145418231127a000c2078e6d0176295c0438a89086a2b2c91187c71e461d2a009c00f0016282c546893d0006288400280131512009400b801513e60f348bd8a830cde007c52b9183004e1bc401480b100561a5c17e895902c500ae0798003079a2d4c41081d102c20642014c003081e205c185830903be07ac0a792bb17b5009e005800f0026009400b8015151a2a244f98a21000a282c8bd8a83003e460c52b8003079a1ba408a893d081e291c2a28e3f0e6e009c4178601199e19b46b4802908aa1184381869903be41ba014c4b10ada146c0608468804f1ba42a287371c7e03cc00183cd0e5e2d4c41080270f9205b40e881610f020644058830b1d9e08cc250832d03360cc200fc60b0089005600b80250016004c5448a21001e282c546893d0006103c1188389002a295c8c1801f150610d43698ddf1596081c0148a47026a1bfc01f83c704ce09a40ef82c712563c843e140298a8a1b5479192231886169a00fc003004a0e2400b800f0cde1bcc00f8135062e0f1c12e8131028a14ac038401f801e1bcc337800b141600548c18a57002e00940098a8914422a34523801f14ca349c742802907ce1a5c1e381df1dae20ba014c6e7022a000c207872f0ee2009c67083c70f0601dc234862f0b5d007e379825d0cde0b144008b0d015a077c0fc892b078e0ec4417801f0ede1f32012c00b00262a24510800f14162a3449e8003081e205c4ec8017004a27cc1c786e922f62a0c19a8a470a8a06fc39b84550052013452b402980060f34146824d036620bc2bf8b531e2a06140d083aa804b002c50589d90ba2004c510800f0cee2a3449e8231002a295c18780bf06a6077c1438025150610d43698c95029607d444a8c43073900964ec8a0b14ae02fc3798bdb08aa140a00ac0170016004c544800f151a0a341a28a470a8a00545418c9d076d00560078345049a0a34001818b16a6005404840178016004c0e540159002003c0058345148e2a34001872f0ee22d4c77b802707c21dec0da925f005242f2009c00f0016000c3ad8671002a01548a686010026295c8c1856708aa08e433a895909fe219c15b80cd0ca9004e0058a8d000a282c00a89f3001e01543748013022a1c345108003081e04f4036804b008e1dec3058b2d150500560098115001e19c43ad800b141628840028003081e021c52b918300aa2a3449e817718ca180c2b380b90276005c22a812b0d2a2a0c03786ff148e151422b8d0b0cda00542bc84688027003c338875b000a002c5108a0b13b2174401d8a57007a3514848802d00a1003e0058a8d14f6004c8c1802500162a3453d86dd141624f4001840f102e003c04089f2801f002c5468a7b0026295c8c18003001e00ac505806906fe045449e840f020205dc3018a4700ea043c532823715062ddc28b40138056003c0058a8d14f6282c001801315121cc47d489f30086291c2e68008808705ec02580088057002c50589d90056295c1b685d1151a29ec49e80428057002c4ec85d1151a29ec009802595121cc40044013804a003e0058a8d14f6282c510800500262a248c687310056003c8c18008801f29ec5448455039e003c2d6857710260a32007c45518f61cc449e8003081e204c14685771a9e176c523854508c6003c0bc81708057002c5058a7b00262a2454686dd0e622b0c002918d127a27642e8804f14ae310c61989990746136c455802a809f002c5058013151200148c68455039e204c14687110afe3c54150801f0a562afa009c00b14f6004c02e800b1416013c4f98005151a1b740f7893d0006103c40b8092809f002c54686dd1416001449e8003081e205c0278a57230605dc63286030172159c26d8092809f000c1c481150e1a002c5108005151a103c71b813d0096299411b8ce501c6011c02c85db007e)) (q (ReplayFast.packedGroup 5 0xb8422482e704f90036001808f00010026009800914ca00340008013001e072c001883b00122c243e580310eaa295c5058a830c0608dc2da85b1014e291a006c00d0001004e408800f80160002006c00306fa0f341ff8bc48013000c000883b05d2003c00487650dfa10dc74f80170026003400a4017800620ec3b287f10a0a3eaa006c001001e002437e87650abe000c74f883b05d22b3c15780af0cde1e9c1f38bdf00b60032007c40700050026000800316120004001883b001203ac009800f14ae31a47f880030ace18041dc401380ea029a007c0010012204400180eb10760eba004c0090002000c207881710ea003c00980150e5e2c3c0b68017151224f45058a7b14ae2764541836d017e1b343088999029e0c2200bc0010012003c00980150eda000c174870110762dfc56a8811078e20aa00ac00305d21c0441d8b7f15aa01ac3da882d156a0b0c497401380060ba4380883b16fe0cf2007c00f00c620446e08003000220ec1d7872f0039004600183cd0791003e5058a5718d20542006cbcf0fc206ea004c001001208ec005c00310760ebc3b68b0f078e2f52004c00310761e7c3aa82488003000c0058a8d001e0f7400486770022295c8c1801313e61ba40068ebf08720ddc05881fd18ca09741e381e51e1620bc6488a650a062a2421a8b531506334c2278d93255e052c7b7816d00020662006c00b151a004c4f980090006003c1ee8a21001a0054541917b151200847854015801a00240078035001219bc006800b002627cc510835f0022460c5468a57001e24f44ec804100f6299469385df1fd203b41cd862f0c72088423f8015148e1bc4278919d09b20f1c041808518be149c0339088802b1ba42a28037037e088c22a87c915ea0892006c00b002627cc510835f0022460c54686e914ae002400780030c0631942b38455001a2a0c109917b151208e40ef823f039a276408c8330801b000c52b89f30dd231948c18603027628841af8677127a103c34f800d14ca157c4008197148e15145528ccf0cda18bc31b816f002a045406b4015948e27642f180371e0e1682009c0090006003c1ee81dc802300246c1800e8013000c00783dd00162a3453d80111d7e02c40098a57230600243978c63105d004e001843903be0ddc75f83dd0e7603640908a890d6e1f6c4298b7d13be0a3c14a886701b500460058a8d14f61b74001800f07ba288400989f306be004452b9183002a005c541800904261cbc596882f0f761804140823d00fa077c33c82d2802f005400580112306295c53d8a21002627cc1af8a8d0dba003c00181cd13b2005c544918d024230cc04c845f00f2) (ReplayFast.packedGroup 3 0xd80050002000c3e5883b000d0016000800f0002000c584800100160044001800d000a00242078817102229ec532893d141627cc7008a5703de180c6a58467012e19f2008c0010022004c8c18ff10b860a146e04013802200044088a570396180c14280e6802300043db800d000a002440b907104761c3400885c3003224744fd8a4d13c6293c7d48ca10426314c65a892b09ee339c0ba859680230034002800104761c3400490710f6e205c599881114f6282c4f98a57150605dc0db8d7b20da165a007c00310761d946e18002801b000c000883b001a0f341ff895505f201fc008837f1ad6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h58 h59 h60 h61 h64 h81 h93 h97 h112 h122 h125 h127 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3039 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z894 u81 81),Z4056,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u93 Z1562 93),Z2329⟩,⟨⟨(R u71 Z311 71),Z3425,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4156,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z506,Z3901,Z506,Z506⟩,Z1280,(R u70 Z1941 70),Z2692⟩,⟨⟨(R u70 Z667 70),(R Z3978 u127 127),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,(R Z2169 u122 122),Z2809⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3198,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,(R Z4076 u127 127),Z924,Z924⟩,(R (R Z1613 u64 64) u160 160),Z2362⟩,⟨⟨(R u65 Z396 65),Z3519,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,(R Z1794 u97 97),Z2613⟩,⟨⟨(R Z549 u140 140),Z3919,(R Z549 u140 140),(R Z549 u140 140)⟩,(R Z1320 u122 122),(R u71 Z1988 71),Z2742⟩,⟨⟨(R Z709 u143 143),Z3996,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u93 Z1465 93),Z2217,Z2835⟩⟩,⟨⟨⟨Z188,(R (R (R Z3315 u112 112) u124 124) u127 127),Z188,Z188⟩,⟨(R Z976 u148 148),Z4108,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1633,(R u48 Z2392 48)⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,(R u71 Z1155 71),Z1830,Z2643⟩,⟨⟨Z569,Z3940,Z569,Z569⟩,Z1369,Z2023,Z2765⟩,⟨⟨(R u48 Z749 48),Z4016,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1502 u29 29),(R u48 Z2234 48),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z4128,Z998,Z998⟩,Z1704,(R u48 Z2444 48)⟩,⟨⟨Z473,Z3810,Z473,Z473⟩,Z1198,Z1881,Z2660⟩,⟨⟨(R u93 Z616 93),Z3958,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u60 Z1385 60),(R u121 Z2109 121),Z2787⟩,⟨⟨Z847,Z4036,Z847,Z847⟩,Z1523,(R (R Z2274 u112 112) u124 124),Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u61 (R u57 Z3106 57) 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z899,Z4061,Z899,Z899⟩,(R u93 Z1571 93),(R u48 Z2333 48)⟩,⟨⟨Z315,Z3470,Z315,Z315⟩,⟨(R u6 Z1076 6),(R Z4161 u127 127),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,Z2571⟩,⟨⟨Z513,Z3905,Z513,Z513⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u70 Z1949 70),(R Z2698 u124 124)⟩,⟨⟨(R u70 Z674 70),Z3982,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z4093,Z942,Z942⟩,Z1617,Z2374⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1799,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z553 u140 140),Z3925,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1328,(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z4002,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u93 Z1477 93) u125 125),Z2221,Z2844⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4113,Z980,Z980⟩,Z1637,Z2399⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,Z1168,Z1839,Z2647⟩,⟨⟨Z576,Z3944,Z576,Z576⟩,Z1373,Z2038,Z2770⟩,⟨⟨(R u48 Z758 48),Z4021,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u93 Z1509 93),Z2238,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4134,Z1002,Z1002⟩,Z1715,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,Z1207,(R (R Z1901 u69 69) u97 97),(R u60 Z2665 60)⟩,⟨⟨(R u93 Z625 93),Z3962,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1389,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2792⟩,⟨⟨Z854,Z4041,Z854,Z854⟩,Z1534,Z2304,Z2907⟩⟩⟩,⟨⟨⟨⟨Z35,(R u61 (R u57 Z3117 57) 61),Z35,Z35⟩,⟨Z905,Z4066,Z905,Z905⟩,Z1590,(R u48 Z2341 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3489,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1091 70),Z1763,Z2583⟩,⟨⟨Z525,Z3909,Z525,Z525⟩,Z1300,Z1958,Z2703⟩,⟨⟨Z682,Z3986,Z682,Z682⟩,(R Z1426 u124 124),Z2201,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 Z3225 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4098,Z951,Z951⟩,Z1622,(R u48 Z2383 48)⟩,⟨⟨Z421,Z3611,Z421,Z421⟩,(R u7 Z1130 7),(R Z1820 u164 164),Z2627⟩,⟨⟨Z557,Z3929,Z557,Z557⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u71 Z2003 71),Z2754⟩,⟨⟨(R u71 Z729 71),Z4006,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2225,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z4118,Z984,Z984⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨Z457,Z3696,Z457,Z457⟩,Z1176,Z1846,Z2651⟩,⟨⟨Z580,Z3948,Z580,Z580⟩,Z1377,(R Z2061 u112 112),Z2778⟩,⟨⟨Z777,Z4026,Z777,Z777⟩,(R u93 Z1513 93),(R u60 (R u48 Z2242 48) 60),Z2892⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1025 u5 5) u29 29),(R Z4139 u127 127),(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1731,(R u121 Z2519 121)⟩,⟨⟨Z490,Z3865,Z490,Z490⟩,Z1214,(R u6 Z1920 6),Z2676⟩,⟨⟨(R u6 Z647 6),Z3968,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 Z1393 60),Z2156,Z2797⟩,⟨⟨Z863,Z4046,Z863,Z863⟩,Z1543,Z2311,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 Z3166 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z4071,Z913,Z913⟩,(R (R Z1609 u64 64) u160 160),Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1099 70),Z1777,(R Z2591 u122 122)⟩,⟨⟨Z529,Z3915,Z529,Z529⟩,Z1316,(R u7 Z1971 7),Z2732⟩,⟨⟨(R u7 Z695 7),Z3992,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u93 Z1457 93),Z2206,Z2829⟩⟩,⟨⟨⟨Z162,(R (R (R Z3236 u59 59) u64 64) u191 191),Z162,Z162⟩,⟨Z958,Z4103,Z958,Z958⟩,Z1628,(R u48 Z2387 48)⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,(R u71 Z1148 71),(R Z1825 u164 164),Z2639⟩,⟨⟨Z563,Z3935,Z563,Z563⟩,Z1354,(R u48 Z2013 48),Z2758⟩,⟨⟨Z739,Z4012,Z739,Z739⟩,Z1496,(R u60 (R u48 Z2229 48) 60),Z2862⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3355,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4123,Z992,Z992⟩,Z1696,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z466,Z3750,Z466,Z466⟩,Z1186,Z1850,(R u60 Z2656 60)⟩,⟨⟨(R u93 Z609 93),Z3954,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1381,(R u121 Z2096 121),Z2783⟩,⟨⟨(R u1 Z795 1),(R Z4031 u127 127),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,Z2258,Z2898⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3415,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u93 Z1039 93),Z4151,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R Z1742 u97 97),Z2560⟩,⟨⟨Z500,Z3896,Z500,Z500⟩,(R u121 (R u93 Z1255 93) 121),(R u6 Z1925 6),Z2683⟩,⟨⟨(R u6 Z653 6),Z3972,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,Z2165,Z2805⟩,⟨⟨Z884,Z4051,Z884,Z884⟩,(R Z1555 u29 29),(R Z2325 u125 125),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3040 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z895 u81 81),Z4057,(R Z895 u81 81),(R Z895 u81 81)⟩,(R u93 Z1563 93),(R u48 Z2330 48)⟩,⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),(R Z4157 u127 127),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z507,Z3902,Z507,Z507⟩,Z1283,(R u70 Z1944 70),(R Z2694 u124 124)⟩,⟨⟨(R u70 Z668 70),Z3979,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,Z2170,Z2810⟩⟩,⟨⟨⟨Z88,Z3200,Z88,Z88⟩,⟨Z929,Z4090,Z929,Z929⟩,Z1614,Z2363⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,(R Z1795 u97 97),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),Z3920,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2745⟩,⟨⟨(R u71 Z714 71),Z3997,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u93 Z1468 93),Z2218,Z2836⟩⟩,⟨⟨⟨Z189,Z3317,Z189,Z189⟩,⟨(R Z977 u148 148),Z4109,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1634,Z2393⟩,⟨⟨Z442,Z3645,Z442,Z442⟩,(R u71 Z1156 71),Z1832,Z2644⟩,⟨⟨Z572,Z3941,Z572,Z572⟩,Z1370,(R u48 Z2025 48),Z2766⟩,⟨⟨Z751,Z4017,Z751,Z751⟩,(R Z1505 u29 29),(R u60 (R u48 Z2235 48) 60),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4130,Z999,Z999⟩,Z1705,(R u48 Z2450 48)⟩,⟨⟨Z474,Z3811,Z474,Z474⟩,Z1200,Z1886,(R u60 Z2661 60)⟩,⟨⟨(R u93 Z618 93),Z3959,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1386,Z2117,Z2788⟩,⟨⟨Z849,Z4037,Z849,Z849⟩,Z1525,(R (R Z2275 u112 112) u124 124),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u61 (R u57 Z3110 57) 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,(R Z4062 u127 127),Z900,Z900⟩,(R u93 Z1572 93),Z2334⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3471,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4163,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1757,Z2573⟩,⟨⟨Z516,Z3906,Z516,Z516⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u70 Z1950 70),(R Z2699 u124 124)⟩,⟨⟨(R u70 Z676 70),Z3983,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u124 124),(R (R (R Z2194 u41 41) u59 59) u171 171),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u81 81),Z4095,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1618,(R Z2377 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3602,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1122 7),Z1803,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z554,Z3926,Z554,Z554⟩,Z1339,(R u71 Z1999 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z723 71),Z4003,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u93 Z1478 93) u125 125),Z2222,Z2845⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4114,Z981,Z981⟩,Z1638,Z2401⟩,⟨⟨Z451,Z3663,Z451,Z451⟩,Z1170,Z1841,Z2648⟩,⟨⟨Z577,Z3945,Z577,Z577⟩,Z1374,Z2043,Z2771⟩,⟨⟨Z760,Z4022,Z760,Z760⟩,(R u93 Z1510 93),(R u60 Z2239 60),Z2887⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z4135,Z1003,Z1003⟩,Z1716,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z481,Z3824,Z481,Z481⟩,Z1210,Z1905,Z2666⟩,⟨⟨(R Z628 u69 69),Z3965,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1390 60),(R (R (R Z2141 u41 41) u58 58) u170 170),Z2793⟩,⟨⟨Z856,Z4042,Z856,Z856⟩,Z1539,Z2306,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u61 (R u57 Z3122 57) 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,Z4067,Z907,Z907⟩,Z1595,(R u48 Z2342 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1093 70),Z1768,Z2586⟩,⟨⟨Z526,Z3910,Z526,Z526⟩,Z1301,(R u7 Z1965 7),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z686,Z3989,Z686,Z686⟩,(R Z1427 u124 124),Z2202,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 Z3226 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4100,Z952,Z952⟩,Z1623,(R u48 Z2384 48)⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,(R u71 Z1139 71),(R Z1821 u164 164),Z2629⟩,⟨⟨Z558,Z3930,Z558,Z558⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2004 71),Z2755⟩,⟨⟨(R u71 Z730 71),Z4007,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R u60 Z2226 60),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z4119,Z986,Z986⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z459,Z3743,Z459,Z459⟩,Z1178,Z1847,(R u60 Z2652 60)⟩,⟨⟨Z581,Z3949,Z581,Z581⟩,Z1378,(R Z2062 u112 112),Z2780⟩,⟨⟨(R Z787 u112 112),Z4027,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u93 Z1514 93),(R u60 Z2243 60),Z2893⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4147,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1733,(R u121 Z2525 121)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R u121 Z1246 121),(R u6 Z1921 6),Z2677⟩,⟨⟨(R u6 Z648 6),Z3969,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1394 60),Z2158,Z2802⟩,⟨⟨Z866,(R Z4047 u127 127),Z866,Z866⟩,Z1544,Z2313,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u61 Z3167 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z4072,Z916,Z916⟩,(R (R Z1610 u64 64) u160 160),Z2354⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,(R u70 Z1100 70),Z1778,(R Z2592 u122 122)⟩,⟨⟨Z532,Z3916,Z532,Z532⟩,(R Z1317 u122 122),(R u7 Z1976 7),Z2736⟩,⟨⟨(R u7 Z703 7),Z3993,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u93 Z1459 93),Z2211,Z2830⟩⟩,⟨⟨⟨Z163,Z3305,Z163,Z163⟩,⟨Z963,Z4104,Z963,Z963⟩,Z1629,(R u48 Z2388 48)⟩,⟨⟨Z433,Z3639,Z433,Z433⟩,(R u71 Z1150 71),Z1826,Z2640⟩,⟨⟨Z564,Z3936,Z564,Z564⟩,Z1355,(R u48 Z2016 48),Z2759⟩,⟨⟨(R u48 Z743 48),(R Z4013 u127 127),(R u48 Z743 48),(R u48 Z743 48)⟩,Z1497,(R u48 Z2230 48),Z2863⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3359,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z4125,Z995,Z995⟩,Z1698,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z468,Z3752,Z468,Z468⟩,Z1191,Z1851,Z2657⟩,⟨⟨Z610,Z3955,Z610,Z610⟩,(R u60 Z1382 60),(R u121 Z2100 121),Z2784⟩,⟨⟨(R u1 Z804 1),Z4032,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,Z2264,Z2899⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3417,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u93 Z1045 93),(R Z4152 u127 127),(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R Z1743 u97 97),(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z501,Z3897,Z501,Z501⟩,(R u121 Z1258 121),(R u70 Z1935 70),Z2685⟩,⟨⟨(R Z656 u142 142),Z3975,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1404,(R Z2166 u122 122),Z2806⟩,⟨⟨Z886,Z4052,Z886,Z886⟩,(R Z1558 u29 29),(R Z2326 u125 125),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3041 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z896 u81 81),Z4058,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1565,(R u48 Z2331 48)⟩,⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4158,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,Z2568⟩,⟨⟨Z510,Z3903,Z510,Z510⟩,Z1286,(R u70 Z1946 70),(R Z2695 u124 124)⟩,⟨⟨(R u70 Z670 70),Z3980,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,Z2188,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3204,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z4091,Z931,Z931⟩,Z1615,Z2365⟩,⟨⟨(R u65 Z402 65),Z3546,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1116 7),Z1797,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),Z3921,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1322,(R u71 Z1993 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u93 Z1471 93),Z2219,Z2838⟩⟩,⟨⟨⟨Z190,Z3318,Z190,Z190⟩,⟨Z978,Z4111,Z978,Z978⟩,Z1635,Z2394⟩,⟨⟨Z443,Z3647,Z443,Z443⟩,Z1158,Z1833,Z2645⟩,⟨⟨Z574,Z3942,Z574,Z574⟩,Z1371,(R u48 Z2028 48),Z2767⟩,⟨⟨(R u48 Z752 48),Z4019,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1506 u29 29),(R u48 Z2236 48),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,(R Z4131 u127 127),Z1000,Z1000⟩,Z1707,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z477,Z3816,Z477,Z477⟩,Z1202,Z1892,(R u60 Z2662 60)⟩,⟨⟨Z619,Z3960,Z619,Z619⟩,Z1387,Z2135,Z2790⟩,⟨⟨Z850,Z4038,Z850,Z850⟩,Z1526,Z2276,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 (R u57 Z3111 57) 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z4064,Z902,Z902⟩,(R Z1585 u127 127),Z2336⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3472,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),(R Z4164 u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1758,Z2579⟩,⟨⟨Z521,Z3907,Z521,Z521⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1951 70),Z2700⟩,⟨⟨(R u70 Z677 70),Z3984,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1424 u124 124),(R (R Z2195 u59 59) u171 171),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u81 81),Z4096,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1620,(R Z2381 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3603,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1127 7),Z1806,Z2623⟩,⟨⟨Z555,Z3927,Z555,Z555⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u71 Z2000 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z726 71),Z4004,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u93 Z1479 93) u125 125),Z2223,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3324,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z982,Z4116,Z982,Z982⟩,Z1639,Z2408⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,Z1172,Z1842,(R u60 Z2649 60)⟩,⟨⟨Z578,Z3946,Z578,Z578⟩,Z1375,Z2049,Z2776⟩,⟨⟨Z768,Z4023,Z768,Z768⟩,(R u93 Z1511 93),(R u60 (R u48 Z2240 48) 60),Z2889⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4136,Z1004,Z1004⟩,Z1718,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z484,Z3825,Z484,Z484⟩,Z1212,(R u6 Z1915 6),(R u60 Z2667 60)⟩,⟨⟨Z633,Z3966,Z633,Z633⟩,(R u60 Z1391 60),(R (R Z2143 u58 58) u170 170),Z2794⟩,⟨⟨Z858,Z4043,Z858,Z858⟩,Z1540,Z2307,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 (R Z3129 u29 29) 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z909,Z4068,Z909,Z909⟩,Z1601,(R u48 Z2343 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1095 70),Z1769,(R Z2588 u122 122)⟩,⟨⟨Z527,Z3913,Z527,Z527⟩,Z1307,(R u7 Z1967 7),Z2729⟩,⟨⟨(R u7 Z691 7),Z3990,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u93 Z1455 93),Z2203,Z2823⟩⟩,⟨⟨⟨Z141,(R u61 Z3227 61),Z141,Z141⟩,⟨Z954,(R Z4101 u127 127),Z954,Z954⟩,Z1626,(R u48 Z2385 48)⟩,⟨⟨Z425,Z3632,Z425,Z425⟩,(R u71 Z1142 71),(R Z1823 u164 164),Z2630⟩,⟨⟨Z560,Z3931,Z560,Z560⟩,Z1350,Z2005,Z2756⟩,⟨⟨(R u71 Z732 71),Z4008,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,Z2227,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z4121,Z987,Z987⟩,Z1693,(R Z2430 u112 112)⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,Z1181,Z1848,Z2653⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3950,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R u60 Z1379 60),(R Z2063 u112 112),Z2781⟩,⟨⟨(R Z789 u112 112),Z4028,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u93 Z1516 93),Z2251,Z2894⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3412,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u93 Z1032 93),Z4148,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1736,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,(R u121 (R u93 Z1249 93) 121),(R u6 Z1923 6),Z2679⟩,⟨⟨(R u6 Z650 6),Z3970,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1395 60),Z2161,Z2803⟩,⟨⟨Z868,Z4048,Z868,Z868⟩,Z1552,Z2317,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3178,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z4073,Z919,Z919⟩,(R (R Z1611 u64 64) u160 160),Z2360⟩,⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),Z1780,(R Z2593 u122 122)⟩,⟨⟨Z534,Z3917,Z534,Z534⟩,(R Z1318 u122 122),(R u7 Z1977 7),Z2738⟩,⟨⟨(R u7 Z704 7),Z3994,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1460 93),Z2214,Z2832⟩⟩,⟨⟨⟨Z164,(R (R (R Z3311 u112 112) u124 124) u127 127),Z164,Z164⟩,⟨(R Z973 u148 148),Z4106,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1631,(R u48 Z2389 48)⟩,⟨⟨Z434,Z3641,Z434,Z434⟩,(R u71 Z1152 71),Z1827,Z2641⟩,⟨⟨Z567,(R Z3937 u127 127),Z567,Z567⟩,Z1365,(R u48 Z2019 48),Z2760⟩,⟨⟨Z745,(R Z4014 u127 127),Z745,Z745⟩,Z1499,(R u60 Z2231 60),Z2869⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z996,Z4126,Z996,Z996⟩,Z1699,(R u48 Z2437 48)⟩,⟨⟨Z469,Z3754,Z469,Z469⟩,Z1194,Z1852,(R u60 Z2658 60)⟩,⟨⟨(R u93 Z612 93),Z3956,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1383,(R u121 Z2102 121),Z2785⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4033,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1520,(R (R Z2270 u112 112) u124 124),Z2900⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3422,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4153,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1744 u97 97),(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z503,Z3898,Z503,Z503⟩,(R u121 (R u93 Z1261 93) 121),(R u70 Z1938 70),Z2686⟩,⟨⟨(R u70 Z661 70),Z3976,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,(R Z2167 u122 122),Z2807⟩,⟨⟨Z889,Z4053,Z889,Z889⟩,(R Z1560 u29 29),(R Z2327 u125 125),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3050 u124 124) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4059,Z898,Z898⟩,Z1566,(R u48 Z2332 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3469,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4160,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1752,Z2570⟩,⟨⟨Z512,Z3904,Z512,Z512⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u70 Z1947 70),(R Z2697 u124 124)⟩,⟨⟨(R u70 Z673 70),Z3981,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z933,Z4092,Z933,Z933⟩,Z1616,Z2372⟩,⟨⟨(R u65 Z403 65),Z3547,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1118 7),(R Z1798 u97 97),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),Z3922,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1327,(R u71 Z1994 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z720 71),Z4001,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u93 Z1476 93) u125 125),Z2220,Z2839⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,(R Z4112 u127 127),Z979,Z979⟩,Z1636,Z2395⟩,⟨⟨Z448,Z3651,Z448,Z448⟩,Z1163,Z1837,Z2646⟩,⟨⟨Z575,Z3943,Z575,Z575⟩,Z1372,Z2034,Z2768⟩,⟨⟨(R u48 Z755 48),Z4020,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u93 Z1508 93),(R u60 Z2237 60),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4133,Z1001,Z1001⟩,Z1710,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,Z1204,(R (R Z1900 u69 69) u97 97),(R u60 Z2664 60)⟩,⟨⟨(R u93 Z622 93),Z3961,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u60 Z1388 60),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2791⟩,⟨⟨Z852,Z4039,Z852,Z852⟩,Z1533,Z2303,Z2906⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u61 (R u57 Z3116 57) 61),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z903,Z4065,Z903,Z903⟩,Z1587,(R u48 Z2340 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4167 u127 127),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2580⟩,⟨⟨Z522,Z3908,Z522,Z522⟩,Z1296,Z1952,(R u61 Z2702 61)⟩,⟨⟨(R u70 Z679 70),Z3985,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u124 124),Z2198,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z950 u81 81),Z4097,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1621,Z2382⟩,⟨⟨Z417,Z3610,Z417,Z417⟩,(R u7 Z1129 7),Z1812,Z2625⟩,⟨⟨Z556,Z3928,Z556,Z556⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u71 Z2002 71),Z2753⟩,⟨⟨(R u71 Z727 71),Z4005,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u93 Z1480 93) u125 125),(R u48 Z2224 48),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z983,Z4117,Z983,Z983⟩,(R u1 Z1644 1),Z2419⟩,⟨⟨Z454,Z3690,Z454,Z454⟩,Z1174,Z1845,Z2650⟩,⟨⟨Z579,Z3947,Z579,Z579⟩,Z1376,(R Z2059 u112 112),Z2777⟩,⟨⟨Z771,Z4025,Z771,Z771⟩,(R u93 Z1512 93),(R u48 Z2241 48),Z2890⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1005,Z4138,Z1005,Z1005⟩,Z1730,(R u121 Z2516 121)⟩,⟨⟨Z487,Z3854,Z487,Z487⟩,Z1213,(R u6 Z1918 6),Z2674⟩,⟨⟨(R u6 Z644 6),Z3967,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,Z2154,Z2796⟩,⟨⟨Z860,Z4044,Z860,Z860⟩,Z1541,Z2309,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3158,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z4070,Z911,Z911⟩,(R Z1608 u160 160),(R u48 Z2345 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1097 70),Z1772,(R Z2589 u122 122)⟩,⟨⟨Z528,Z3914,Z528,Z528⟩,Z1312,(R u7 Z1968 7),Z2730⟩,⟨⟨(R u7 Z694 7),Z3991,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u93 Z1456 93),Z2204,Z2824⟩⟩,⟨⟨⟨Z161,Z3231,Z161,Z161⟩,⟨Z957,Z4102,Z957,Z957⟩,Z1627,(R u48 Z2386 48)⟩,⟨⟨Z428,Z3633,Z428,Z428⟩,(R u71 Z1144 71),(R Z1824 u164 164),Z2632⟩,⟨⟨Z561,Z3932,Z561,Z561⟩,Z1353,Z2011,Z2757⟩,⟨⟨Z735,Z4011,Z735,Z735⟩,Z1494,(R u48 Z2228 48),Z2859⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,(R Z4122 u127 127),Z988,Z988⟩,Z1695,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z463,Z3749,Z463,Z463⟩,Z1184,Z1849,(R u60 Z2655 60)⟩,⟨⟨Z607,Z3953,Z607,Z607⟩,Z1380,(R u121 Z2093 121),Z2782⟩,⟨⟨(R Z790 u112 112),Z4030,(R Z790 u112 112),(R Z790 u112 112)⟩,(R u93 Z1517 93),Z2253,Z2896⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3413,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z4149,Z1034,Z1034⟩,(R Z1741 u97 97),Z2541⟩,⟨⟨Z496,Z3871,Z496,Z496⟩,(R u121 Z1252 121),(R u6 Z1924 6),Z2680⟩,⟨⟨(R u6 Z651 6),Z3971,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1402,(R Z2164 u122 122),Z2804⟩,⟨⟨Z882,Z4050,Z882,Z882⟩,Z1553,(R Z2323 u125 125),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z4075,Z921,Z921⟩,(R (R Z1612 u64 64) u160 160),Z2361⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3517,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u70 Z1103 70),Z1789,Z2594⟩,⟨⟨Z538,Z3918,Z538,Z538⟩,(R Z1319 u122 122),(R u7 Z1978 7),Z2739⟩,⟨⟨(R u7 Z706 7),Z3995,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1462 93),Z2215,Z2833⟩⟩,⟨⟨⟨Z187,(R (R (R Z3313 u112 112) u124 124) u127 127),Z187,Z187⟩,⟨(R Z975 u148 148),Z4107,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1632,(R u48 Z2390 48)⟩,⟨⟨Z437,Z3642,Z437,Z437⟩,(R u71 Z1153 71),Z1828,Z2642⟩,⟨⟨Z568,(R Z3938 u127 127),Z568,Z568⟩,Z1368,(R u48 Z2022 48),Z2764⟩,⟨⟨(R u48 Z746 48),Z4015,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1500,(R u60 Z2233 60),Z2875⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z997,Z4127,Z997,Z997⟩,Z1701,(R u48 Z2439 48)⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,Z1196,(R Z1876 u5 5),Z2659⟩,⟨⟨Z613,Z3957,Z613,Z613⟩,(R u60 Z1384 60),(R u121 Z2106 121),Z2786⟩,⟨⟨Z845,Z4035,Z845,Z845⟩,Z1522,(R (R Z2272 u112 112) u124 124),Z2901⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3424,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4154,Z1057,Z1057⟩,Z1746,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z504,Z3900,Z504,Z504⟩,Z1269,(R u70 Z1940 70),Z2689⟩,⟨⟨(R u70 Z664 70),(R Z3977 u127 127),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,(R Z2168 u122 122),Z2808⟩,⟨⟨(R Z892 u81 81),Z4054,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u93 Z1561 93),(R Z2328 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
