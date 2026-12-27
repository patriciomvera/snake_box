import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2448728 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372022478413690945710) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 3408255) (lf 15235063971) (lf 15235063971)) (lf 4094074909) (lf 999917878962077846)) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 58827026554915) (lf 15704342535) (lf 58827026554915) (lf 58827026554915)) (lf 15235326147) (lf 140202699612375)) (node (node (lf 47832447049751) (lf 3424565) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702701) (lf 117659958689846) (lf 11879702701) (lf 11879702701)) (lf 12101532530700077023300) (lf 61029808365639)) (node (node (lf 981886983818403986) (lf 3391835) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642841239) (lf 7449747535) (lf 131407411962059))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 12080685108) (lf 15369281699) (lf 15369281699)) (lf 1135011022429913244) (lf 1117012018828214424)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 13422362641) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907571876035) (lf 1859683)) (node (node (lf 6715326495144419672198) (lf 3309887) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 138550948364346) (lf 12148170915) (lf 12148170915)) (lf 119310502109321) (lf 1071984270166999206)) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 16040845519) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 8389500989) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 15436128358) (lf 12282290339) (lf 12282290339)) (lf 69823216672815) (lf 745557)) (node (node (lf 12013723795) (lf 3424537) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 16912449553) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 119307817394327) (lf 3342661) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782356) (lf 136353669906516) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416455883) (lf 16712016103)) (node (node (lf 10671579287) (lf 3309933) (lf 10671579287) (lf 10671579287)) (lf 34638576115755) (lf 5839151123) (lf 16980484269))) (node (node (node (lf 1286277) (lf 17114833145) (lf 1286277) (lf 1286277)) (node (lf 15637880999) (lf 12214255623) (lf 15637880999) (lf 15637880999)) (lf 4228325409) (lf 6376087631)) (node (node (lf 117108525670547) (lf 3211559) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 139648178307096) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 130307497681093)) (node (node (lf 10404224882845128286226) (lf 3490127) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163456660) (lf 126459138850916) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497035) (lf 1925227)) (node (node (lf 88521290514576) (lf 3424633) (lf 88521290514576) (lf 88521290514576)) (lf 102816351084699) (lf 118761551593620) (lf 16040943847)))) (node (node (node (node (lf 548899) (lf 16040927441) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3539327) (lf 12013887651) (lf 12013887651)) (lf 68723570810925) (lf 119311441764505)) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 16912449543) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1017924579749298371) (lf 140202699579599)) (node (node (lf 84023517546408279848181766) (lf 3359031) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 128655075131446) (lf 3691421747) (lf 3691421747)) (lf 12101532530700077006856) (lf 13208364209916567371814)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (lf 828762948696850582) (lf 6375989319) (lf 1071986469458690250))) (node (node (node (lf 565253) (lf 1851570) (lf 565253) (lf 565253)) (node (lf 12148121765) (lf 12483338298) (lf 12148121765) (lf 12148121765)) (lf 4228341815) (lf 6107586635)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 14362001425) (lf 3288703019) (lf 3288703019)) (lf 117111747322053) (lf 6778806307)) (node (node (lf 7896026205551422750854) (lf 3440961) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 119860189937736) (lf 12282388627) (lf 12282388627)) (lf 8560262138234951729288) (lf 1071983720075411622)) (node (node (lf 6375612447) (lf 3539303) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 5436448841) (lf 15906726117))) (node (node (node (lf 9740205138888510980100) (lf 2089087) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 16644087928) (lf 15503646887) (lf 15503646887)) (lf 105015911309471) (lf 8389353557)) (node (node (lf 29138736029715) (lf 3195163) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 98966247473176) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 1876069)) (node (node (lf 119309428007061) (lf 3342663) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447603) (lf 125358687682646) (lf 103916265447603) (lf 103916265447603)) (lf 129207314784459) (lf 16712016103)) (node (node (lf 14966579351) (lf 3285391) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051498) (lf 1744981) (lf 1957999))) (node (node (node (lf 1679533) (lf 17047716088) (lf 1679533) (lf 1679533)) (node (lf 15637717129) (lf 13422362631) (lf 15637717129) (lf 15637717129)) (lf 1441185969645944864) (lf 8523604055)) (node (node (lf 117110136316053) (lf 3195179) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 116560312827956) (lf 12819243183) (lf 12819243183)) (lf 8486466154191170060422) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3162451) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680279) (lf 139653278580836) (lf 34638307680279) (lf 34638307680279)) (lf 7315497029) (lf 59930564976683)) (node (node (lf 2617548835) (lf 3539321) (lf 2617548835) (lf 2617548835)) (lf 846779546229620890) (lf 1540282755446358086) (lf 17114718439)))) (node (node (node (node (lf 1597573) (lf 1941737) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 1106053) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665309) (lf 136903762026697)) (node (node (lf 927837191354318982) (lf 3326217) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 10200743953) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 1144036915530088606)) (node (node (lf 118207768879251) (lf 3522871) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 109963645616186) (lf 3959873587) (lf 3959873587)) (lf 110514274869385) (lf 13208364209366475784230)) (node (node (lf 499741) (lf 3490145) (lf 499741) (lf 499741)) (lf 3825655861) (lf 14027448523) (lf 1071985919098699946))) (node (node (node (lf 1613957) (lf 25233924152) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 14228168788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228309039) (lf 50033349713947)) (node (node (lf 3422740499) (lf 3227925) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 15301640209) (lf 3288703013) (lf 3288703013)) (lf 7822338331541218279556) (lf 7181459523)) (node (node (lf 31338296188951) (lf 3359043) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 136352864600136) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 66527500755017)) (node (node (lf 4228112407) (lf 3342697) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 14027432137) (lf 139104127639781))) (node (node (node (lf 368657) (lf 210015244501054) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 17046741118) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 696349)) (node (node (lf 46732801187861) (lf 3359011) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 57731139018789)) (node (node (lf 7969822186296669536392) (lf 3457353) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 138552827412566) (lf 99517816152213) (lf 99517816152213)) (lf 129207314768067) (lf 1908965)) (node (node (lf 2214846489) (lf 3359091) (lf 2214846489) (lf 2214846489)) (lf 11584834533905444192282) (lf 5704818709) (lf 69826438324303))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 1044936279761125512) (lf 14362001415) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 126455917625396) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 1044961022799544484)) (node (node (lf 120409073885339) (lf 3424597) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437233557518980268054) (lf 139653412798566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480331) (lf 109411845445267746617638954)) (node (node (lf 2886000675) (lf 3391869) (lf 2886000675) (lf 2886000675)) (lf 4094124077) (lf 12617996332616565440534) (lf 17114718383)))) (node (node (node (node (lf 1335443) (lf 1908913) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 1187973) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139100905971885) (lf 1117012018962530504)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 778273)) (node (node (lf 100615985488019) (lf 3440955) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840787) (lf 125356808634426) (lf 3959840787) (lf 3959840787)) (lf 119310502125705) (lf 131407143526567)) (node (node (lf 10805813397) (lf 3424613) (lf 10805813397) (lf 10805813397)) (lf 8120639543) (lf 14966972619) (lf 59930565189677))) (node (node (node (lf 319495) (lf 16711884985) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 14630821978) (lf 56628540203047) (lf 56628540203047)) (lf 8523341855) (lf 14899962010)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 15704342545) (lf 7315234853) (lf 7315234853)) (lf 8412670172896167501956) (lf 15369789635)) (node (node (lf 10330428900450345598984) (lf 3178821) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661834773) (lf 119860995244116) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 15638257893)) (node (node (lf 10805829787) (lf 3457387) (lf 10805829787) (lf 10805829787)) (lf 16711622809) (lf 5704933443) (lf 16980484325))) (node (node (node (lf 9887797121271134814212) (lf 17114718399) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11208532105) (lf 10200743943) (lf 11208532105) (lf 11208532105)) (lf 1144019321196298398) (lf 8389304349)) (node (node (lf 86321931657363) (lf 3178789) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 126454038577176) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 13134550210374361710628)) (node (node (lf 32437673631771) (lf 3244363) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571364) (lf 128657491050586) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053962173398212802) (lf 16712016073)) (node (node (lf 2214830105) (lf 3539315) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 118761551593620) (lf 13503584176538450182190))) (node (node (node (lf 647199) (lf 3293443) (lf 647199) (lf 647199)) (node (lf 25841543503907) (lf 15301640199) (lf 25841543503907) (lf 25841543503907)) (lf 6644359235) (lf 69825364451359)) (node (node (lf 30238650343447) (lf 3227955) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453641) (lf 61029942616163)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091751) (lf 138555109113976) (lf 105015777091751) (lf 105015777091751)) (lf 1062963875027697860) (lf 131407546245323)) (node (node (lf 87650737709102135901454371) (lf 3506557) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504349) (lf 122609976533143) (lf 140203773485263))))) (node (node (node (node (node (lf 286725) (lf 1958125) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 3441023) (lf 11476983971) (lf 11476983971)) (lf 8389107765) (lf 122060220711062)) (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 15704580202) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 84022336846697872777953286) (lf 3473717) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450159) (lf 119858981978166) (lf 1450159) (lf 1450159)) (lf 12101424440460528091144) (lf 61029808365607)) (node (node (lf 1286173) (lf 3178845) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 5302214727) (lf 131407411962027))) (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 12214255621) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429847708) (lf 1794139)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 13422960712) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747289283) (lf 6913040483)) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443769540) (lf 8781695141208057757862)) (node (node (lf 2214846491) (lf 3424615) (lf 2214846491) (lf 2214846491)) (lf 8120639513) (lf 8781650092566125297862) (lf 13429720636300764741676))) (node (node (node (lf 1630343) (lf 208915598770236) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 15704342533) (lf 15503515811) (lf 15503515811)) (lf 69823216672799) (lf 745549)) (node (node (lf 12013756563) (lf 3473689) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 16912621692) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 15772442819)) (node (node (lf 119307280507017) (lf 3162439) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363446580124630417428) (lf 138552693194836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509478091) (lf 15638257865)) (node (node (lf 12819095707) (lf 3342701) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 6107586627) (lf 139104127590605))) (node (node (node (lf 1417349) (lf 2089213) (lf 1417349) (lf 1417349)) (node (lf 15637733513) (lf 12214919222) (lf 15637733513) (lf 15637733513)) (lf 4094042145) (lf 8523604059)) (node (node (lf 117110136283283) (lf 3227943) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 130307497681061)) (node (node (lf 10404368998033204142098) (lf 3178833) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1499191) (lf 128658162139236) (lf 1499191) (lf 1499191)) (lf 663629) (lf 61030211084363)) (node (node (lf 88521290481808) (lf 3449251) (lf 88521290481808) (lf 88521290481808)) (lf 855787295844221098) (lf 1761367) (lf 17114718443)))) (node (node (node (node (lf 9518817198302440767492) (lf 16040927409) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 57349) (lf 15235113123) (lf 15235113123)) (lf 68723570810909) (lf 136903762043081)) (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 16912539772) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 140202699579551)) (node (node (lf 84023517546408279781031942) (lf 3408183) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 136351656640566) (lf 3959857203) (lf 3959857203)) (lf 114912455614661) (lf 108202919607636519910162470)) (node (node (lf 270365) (lf 3408225) (lf 270365) (lf 270365)) (lf 855785096552431766) (lf 7449731143) (lf 1071986469458690218))) (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 15369347237) (lf 13422362629) (lf 15369347237) (lf 15369347237)) (lf 4228341807) (lf 6107586587)) (node (node (lf 3422724115) (lf 3522835) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 14362484822) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 7181492323)) (node (node (lf 1253401) (lf 3506497) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 125357748158536) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 2080595991) (lf 3178857) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 12396576851988690042896) (lf 16980484331))) (node (node (node (lf 13490135177) (lf 69826438225983) (lf 13490135177) (lf 13490135177)) (node (lf 100617059360931) (lf 16912449541) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 8389353549)) (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 100065759117336) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 59930162520101)) (node (node (lf 6789122479188201341064) (lf 3375433) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973740181) (lf 126458199326806) (lf 101716973740181) (lf 101716973740181)) (lf 120410416439491) (lf 15638257865)) (node (node (lf 14966841503) (lf 3309935) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051482) (lf 5704933445) (lf 69826438324327))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099600830600) (lf 13422878792) (lf 828759099600830600) (lf 828759099600830600)) (lf 1441185969377509408) (lf 6376054815)) (node (node (lf 117110136348821) (lf 3244331) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (lf 8486466157489772093574) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 3195219) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 128658296356966) (lf 30239992635415) (lf 30239992635415)) (lf 893005) (lf 61030076801067)) (node (node (lf 2885984291) (lf 3187075) (lf 2885984291) (lf 2885984291)) (lf 855786745484361882) (lf 1540282755446358038) (lf 16040911055)))) (node (node (node (node (lf 1204359) (lf 1941713) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 139269) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021045) (lf 119311307448473)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 10201735192) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 1144036915530023070)) (node (node (lf 100615985504407) (lf 3178809) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405347) (lf 116560715481146) (lf 3691405347) (lf 3691405347)) (lf 119311039013063) (lf 128108608643271)) (node (node (lf 10805813403) (lf 3514795) (lf 10805813403) (lf 10805813403)) (lf 31339772813337) (lf 14027448519) (lf 1941613))) (node (node (node (lf 1105927) (lf 206716307046456) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 14362001413) (lf 1368103) (lf 1368103)) (lf 4228309023) (lf 12765570287405265141786)) (node (node (lf 5570224147) (lf 3277077) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 15302008932) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 7181459491)) (node (node (lf 10330320810210796666888) (lf 3391811) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339638579237) (lf 138551887888456) (lf 31339638579237) (lf 31339638579237)) (lf 58829174300739) (lf 66527500738633)) (node (node (lf 6375596055) (lf 3359083) (lf 6375596055) (lf 6375596055)) (lf 12416622745) (lf 941365585509941392) (lf 130307900350669))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 1187847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833759) (lf 1024077)) (node (node (lf 83417800140907063963435012) (lf 3391779) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 7969822190145161576584) (lf 3490121) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 139652339056726) (lf 103916265447573) (lf 103916265447573)) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 2214846489) (lf 3391859) (lf 2214846489) (lf 2214846489)) (lf 105016045559963) (lf 1531270608053633044) (lf 69826438324271))) (node (node (node (lf 385031) (lf 3227907) (lf 385031) (lf 385031)) (node (lf 1044936280432230536) (lf 14362402902) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 128654940913716) (lf 12819226791) (lf 12819226791)) (lf 57729259987013) (lf 1062975421309026468)) (node (node (lf 102815008776339) (lf 3473749) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835849238) (lf 136355146301546) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 3422871587) (lf 3416479) (lf 3422871587) (lf 3422871587)) (lf 4094124061) (lf 122610110881991) (lf 140203773485287)))) (node (node (node (node (lf 1597587) (lf 1712305) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 10200743941) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139100905971869) (lf 977398781112287384)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 12215001142) (lf 129205167055019) (lf 129205167055019)) (lf 97926681079912863791333380) (lf 6376005665)) (node (node (lf 118208171532435) (lf 3473723) (lf 118208171532435) (lf 118208171532435)) (node (lf 92484965266054652776169490) (lf 126456320278586) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 119311039013061) (lf 127008828350631)) (node (node (lf 12684894365) (lf 3457381) (lf 12684894365) (lf 12684894365)) (lf 66524279136281) (lf 16040714443) (lf 68726792478797))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 10846928735012479320070) (lf 15301640197) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823216705591) (lf 122060489179290)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 15704662122) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 15369789603)) (node (node (lf 10330428900450345582600) (lf 3195205) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 29140480991253) (lf 125358553464916) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 136904835916005)) (node (node (lf 10805829783) (lf 3539307) (lf 10805829783) (lf 10805829783)) (lf 1116994424628740248) (lf 5704933395) (lf 15906676941))) (node (node (node (lf 1286289) (lf 17114587327) (lf 1286289) (lf 1286289)) (node (lf 15637733541) (lf 10201653272) (lf 15637733541) (lf 15637733541)) (lf 1144019321196232862) (lf 12839492371139302883356)) (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 128653061865496) (lf 3154468903) (lf 3154468903)) (lf 127008023060679) (lf 13134568224772871192612)) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571348) (lf 136354072559706) (lf 846777897163571348) (lf 846777897163571348)) (lf 1679437) (lf 2040041)) (node (node (lf 270365) (lf 3252619) (lf 270365) (lf 270365)) (lf 105015911276715) (lf 14497259668) (lf 13503516619794991923246))) (node (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 15301927012) (lf 32438747504683) (lf 32438747504683)) (lf 97322144410151951708749891) (lf 69825364418639)) (node (node (lf 47830836387863) (lf 3277107) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (lf 57729796874309) (lf 57731273482311)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091735) (lf 139654620758136) (lf 105015777091735) (lf 105015777091735)) (lf 1695823) (lf 131407546245291)) (node (node (lf 11208532131) (lf 3539325) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 122060287959238) (lf 140203773485231))))) (node (node (node (node (node (lf 286739) (lf 16040960209) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 3473791) (lf 12013854883) (lf 12013854883)) (lf 8389107757) (lf 119311441764553)) (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 16643981319) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 140202699612367)) (node (node (lf 84023517438318590189256710) (lf 3506485) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450157) (lf 125356540198966) (lf 1450157) (lf 1450157)) (lf 12101532526851584983048) (lf 61029808136231)) (node (node (lf 1946378261) (lf 3277149) (lf 1946378261) (lf 1946378261)) (lf 855785096552530086) (lf 6375989323) (lf 131407411765419))) (node (node (node (lf 172037) (lf 203416228479026) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 12214902838) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022027194524) (lf 6376087627)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 14227767313) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 7896026202252887867526) (lf 3375425) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550856883) (lf 116561655005256) (lf 12550856883) (lf 12550856883)) (lf 7969930299079227113608) (lf 1044962122311188646)) (node (node (lf 2214846487) (lf 3457383) (lf 2214846487) (lf 2214846487)) (lf 11511308765289750364184) (lf 1712209) (lf 13429788191944845393964))) (node (node (node (lf 1122313) (lf 16980484285) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 15704563818) (lf 12282355879) (lf 12282355879)) (lf 96114251522628260181950494) (lf 1024091)) (node (node (lf 801725406134829203) (lf 3490073) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 17046683665) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 15772442787)) (node (node (lf 119309428007063) (lf 3211591) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464594523139899412) (lf 139652204838996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410282221763) (lf 1908967)) (node (node (lf 14966579355) (lf 3162479) (lf 14966579355) (lf 14966579355)) (lf 32439015923739) (lf 6107586579) (lf 139104127590573))) (node (node (node (lf 1417373) (lf 2089209) (lf 1417373) (lf 1417373)) (node (lf 12416589989) (lf 12482723847) (lf 12416589989) (lf 12416589989)) (lf 1441185969646010416) (lf 6376087583)) (node (node (lf 99516339658901) (lf 3309863) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 125909316706469)) (node (node (lf 10404369013426501156891) (lf 3211601) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 34638441930775) (lf 136354743648356) (lf 34638441930775) (lf 34638441930775)) (lf 7315529805) (lf 61030211084331)) (node (node (lf 88521156264080) (lf 3473785) (lf 88521156264080) (lf 88521156264080)) (lf 855787295844221082) (lf 52232641470535) (lf 16040943823)))) (node (node (node (node (lf 1204357) (lf 1958097) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1105925) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714816837451367415836) (lf 119311441666201)) (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 17046683655) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 1144036915530088654)) (node (node (lf 87421443301523) (lf 3424567) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 138550679928886) (lf 3557187619) (lf 3557187619)) (lf 119310502125765) (lf 13208337187768711561254)) (node (node (lf 4093878293) (lf 3440993) (lf 4093878293) (lf 4093878293)) (lf 855784546461073558) (lf 7449862223) (lf 1071986469458493610))) (node (node (node (lf 1220741) (lf 25233924200) (lf 1220741) (lf 1220741)) (node (lf 15369412773) (lf 13422862408) (lf 15369412773) (lf 15369412773)) (lf 4228341791) (lf 6107521051)) (node (node (lf 5570207763) (lf 3178773) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 14630469649) (lf 4094009387) (lf 4094009387)) (lf 125908377215173) (lf 6913024067)) (node (node (lf 18143619768341) (lf 3522881) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 126457259802696) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 4228112411) (lf 3211625) (lf 4228112411) (lf 4228112411)) (lf 12416639129) (lf 114912858317001) (lf 15906726093))) (node (node (node (lf 7379382255801213173892) (lf 210015244632158) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 16912523388) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 696397)) (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 102264782405656) (lf 15906349229) (lf 15906349229)) (lf 98530627489893313900199942) (lf 59930430971973)) (node (node (lf 7969714099905612644488) (lf 3408201) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995749) (lf 128657222615126) (lf 103915996995749) (lf 103915996995749)) (lf 129206509461699) (lf 16712016101)) (node (node (lf 8191210140627843104918) (lf 3342703) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455803985946) (lf 5704933397) (lf 61030076833871))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 1044936280432230564) (lf 14227767303) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1441184869865881632) (lf 8523604047)) (node (node (lf 6641530511650192507012) (lf 3260715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 1062977070778040516)) (node (node (lf 102814874558611) (lf 3375445) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835947558) (lf 136354877866086) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432139) (lf 13355938164705535475786)) (node (node (lf 3422855203) (lf 3219847) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 1540278906820018198) (lf 16040911023)))) (node (node (node (node (lf 1335431) (lf 1941681) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 1187845) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 136903762026649)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 12080021521) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 1144036915261587614)) (node (node (lf 118208171548823) (lf 3359035) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405331) (lf 117660227125306) (lf 3691405331) (lf 3691405331)) (lf 114912455614601) (lf 131407277777095)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (lf 66524279136309) (lf 14966989007) (lf 68726792478821))) (node (node (node (lf 73735) (lf 206716307046456) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 14362386518) (lf 56628003266595) (lf 56628003266595)) (lf 8523341879) (lf 122610245001371)) (node (node (lf 5570256915) (lf 3162391) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 15435874321) (lf 7315267629) (lf 7315267629)) (lf 8412670170696942895236) (lf 15504023779)) (node (node (lf 10330428900450345598996) (lf 3424579) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339638579221) (lf 139651399532616) (lf 31339638579221) (lf 31339638579221)) (lf 58829979639883) (lf 1621361843598311496)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (lf 16711622837) (lf 5839167571) (lf 139104127639757))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 11879637157) (lf 1105937) (lf 11879637157) (lf 11879637157)) (lf 860289795624386718) (lf 1024029)) (node (node (lf 83418980732527781374738436) (lf 3424547) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 119856968712216) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 13134568226422340206660)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 125358956118106) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 270367) (lf 3424627) (lf 270367) (lf 270367)) (lf 103916399648939) (lf 119311307415701) (lf 69826438291535))) (node (node (node (lf 647175) (lf 3252619) (lf 647175) (lf 647175)) (node (lf 1044936280432214152) (lf 14630469639) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 30238247673875) (lf 3244337) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 3359063) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579116744491030) (lf 138554169589866) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906513101) (lf 13355929156955920744490)) (node (node (lf 3422904355) (lf 3441021) (lf 3422904355) (lf 3422904355)) (lf 8389107771) (lf 122610110881943) (lf 131407411994831)))) (node (node (node (node (lf 1597603) (lf 1071986469257216176) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 10201636888) (lf 11611185315) (lf 11611185315)) (lf 851282596235411612) (lf 1117012018962530456)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 12482723857) (lf 129205167022243) (lf 129205167022243)) (lf 112713432342723) (lf 663585)) (node (node (lf 118209782145171) (lf 3522875) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 128655343566906) (lf 12282405043) (lf 12282405043)) (lf 114912455598217) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3506533) (lf 12684861589) (lf 12684861589)) (lf 3825639449) (lf 14966972615) (lf 68726792478765))) (node (node (node (lf 1122439) (lf 136904768684216) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 15301910628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 69823216705583) (lf 14698496154)) (node (node (lf 12013707411) (lf 3375385) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 16643981329) (lf 11879686315) (lf 11879686315)) (lf 43435608825923) (lf 15772475619)) (node (node (lf 101715094462613) (lf 3227973) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661720085) (lf 126458065109076) (lf 33538661720085) (lf 33538661720085)) (lf 12175328519692063703115) (lf 128108608659657)) (node (node (lf 12819112095) (lf 3178861) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 6107619411) (lf 15906676909))) (node (node (node (lf 1417361) (lf 140203773386943) (lf 1417361) (lf 1417361)) (node (lf 12416589991) (lf 12080021511) (lf 12416589991) (lf 12416589991)) (lf 1144019320927797406) (lf 1826911)) (node (node (lf 117108257235091) (lf 3309861) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 136349643374616) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 13134568226422339960868)) (node (node (lf 50031738740763) (lf 3408207) (lf 50031738740763) (lf 50031738740763)) (node (lf 828761849185206420) (lf 138553095848026) (lf 828761849185206420) (lf 828761849185206420)) (lf 5167996997) (lf 1908937)) (node (node (lf 270361) (lf 3375481) (lf 270361) (lf 270361)) (lf 105015911276699) (lf 118761551593620) (lf 13503584176538449985582))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58826892337187) (lf 15435874311) (lf 58826892337187) (lf 58826892337187)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 47832447000599) (lf 3375413) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369121227842879504) (lf 109963377180726) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 44535120437257) (lf 61029942616135)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107859607) (lf 139654889193596) (lf 101717107859607) (lf 101717107859607)) (lf 5436465223) (lf 130307900334283)) (node (node (lf 11476967587) (lf 3359103) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 122060287959190) (lf 140203773452495))))) (node (node (node (node (node (lf 548883) (lf 1958121) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 3506559) (lf 15235080355) (lf 15235080355)) (lf 8389107741) (lf 136903762043093)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 16644104312) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 140202699612319)) (node (node (lf 84023517546404981246148614) (lf 3522869) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 126456051843126) (lf 1466419) (lf 1466419)) (lf 12101532530700077023240) (lf 13208364209916567371846)) (node (node (lf 237595) (lf 3318163) (lf 237595) (lf 237595)) (lf 855785096552530070) (lf 7449731147) (lf 129207851638955))) (node (node (node (lf 303109) (lf 1859763) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 12482723845) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 6376087579)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 14228267092) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 7896026205551489900678) (lf 3408193) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388643) (lf 117661166649416) (lf 12282388643) (lf 12282388643)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3506535) (lf 4228128799) (lf 4228128799)) (lf 12416639157) (lf 5436465225) (lf 13429788191944442740780))) (node (node (node (lf 9739988966106397196292) (lf 16980476092) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 16643981317) (lf 15503581351) (lf 15503581351)) (lf 105015911309487) (lf 745501)) (node (node (lf 1220629) (lf 3162395) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 17046839422) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 8634112179769926238370)) (node (node (lf 119307280490633) (lf 3227975) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608667668) (lf 119861129461846) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 136904835915977)) (node (node (lf 12819095703) (lf 3211631) (lf 12819095703) (lf 12819095703)) (lf 94902964506261946789871642) (lf 102157552558725185994768402) (lf 9298226494919463764140))) (node (node (node (lf 1679517) (lf 2072825) (lf 1679517) (lf 1679517)) (node (lf 11879620745) (lf 12483354682) (lf 11879620745) (lf 11879620745)) (lf 1441185969646010400) (lf 6376054863)) (node (node (lf 117108525703317) (lf 3162411) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 109963242962996) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 130307766132933)) (node (node (lf 87421711769747) (lf 3342673) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772698647) (lf 138553766936676) (lf 31339772698647) (lf 31339772698647)) (lf 630853) (lf 59930565173291)) (node (node (lf 1335331) (lf 3506553) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 47834326425623) (lf 16040943791)))) (node (node (node (node (lf 1335429) (lf 1958065) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1089543) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 136903762043033)) (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 17046757502) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 1004422578034032798)) (node (node (lf 100615582834835) (lf 3506487) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 139650191573046) (lf 3557187603) (lf 3557187603)) (lf 128106595147973) (lf 13208364209916567142438)) (node (node (lf 237589) (lf 3473761) (lf 237589) (lf 237589)) (lf 1515577) (lf 100949364644900102929465414) (lf 1062978719843958954))) (node (node (node (lf 1351813) (lf 206716307046456) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 14227767301) (lf 125906229502117) (lf 125906229502117)) (lf 8523341883) (lf 52232909905947)) (node (node (lf 1812127763) (lf 3195157) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 14630920282) (lf 7315234859) (lf 7315234859)) (lf 125908377247941) (lf 6913024035)) (node (node (lf 13745439023113) (lf 3547567) (lf 13745439023113) (lf 13745439023113)) (node (lf 6863008549520194945170) (lf 128656283091016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1663051) (lf 57731273498697)) (node (node (lf 6375596059) (lf 3309929) (lf 6375596059) (lf 6375596059)) (lf 16711622839) (lf 14027448521) (lf 15906726061))) (node (node (node (lf 237585) (lf 210015244632126) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 17046683653) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 1024085)) (node (node (lf 46732801155093) (lf 3408159) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217785703672605851654) (lf 59930430971941)) (node (node (lf 7969822190145161576596) (lf 3424585) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 136353804124246) (lf 103915996995733) (lf 103915996995733)) (lf 129207314800843) (lf 15638241481)) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (lf 11584825526706189451290) (lf 46734814781461) (lf 61030076833839))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 1044931881714614408) (lf 14228185172) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1597507) (lf 8523603999)) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 1062977070778040484)) (node (node (lf 120407060603027) (lf 3391829) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835947542) (lf 138553901154406) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13758980293) (lf 13355938164705535475754)) (node (node (lf 6644080675) (lf 3375485) (lf 6644080675) (lf 6644080675)) (lf 4094124085) (lf 1540282755446259734) (lf 17114718415)))) (node (node (node (node (lf 1597575) (lf 1908945) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1089553) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 136903761928345)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 778321)) (node (node (lf 118209782161559) (lf 3391803) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840803) (lf 119859250413626) (lf 3959840803) (lf 3959840803)) (lf 128107668906183) (lf 131407143526599)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (lf 3825655833) (lf 13893198023) (lf 59930565189709))) (node (node (node (lf 188423) (lf 16712016089) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 14630469637) (lf 56628540137507) (lf 56628540137507)) (lf 8523341871) (lf 14899962058)) (node (node (lf 82814444134824463330082835) (lf 3211543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 15436226662) (lf 4094009381) (lf 4094009381)) (lf 8412670172895966150788) (lf 15772459235)) (node (node (lf 10330428896601853558792) (lf 3490115) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661834789) (lf 117661971955796) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 1621361843598295112)) (node (node (lf 86441664369572614550798358) (lf 3441003) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614280857) (lf 6107603027) (lf 139104127639725))) (node (node (node (lf 630813) (lf 17114718431) (lf 630813) (lf 630813)) (node (lf 12416508069) (lf 1187975) (lf 12416508069) (lf 12416508069)) (lf 1144019321196298414) (lf 8389304397)) (node (node (lf 83418980840616371454885892) (lf 3522851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 125354526933016) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 13134568226422340206628)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 126458467762266) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1053962173398221003) (lf 15638241481)) (node (node (lf 2214830105) (lf 3506547) (lf 2214830105) (lf 2214830105)) (lf 103916399648923) (lf 14497259716) (lf 69826438291503))) (node (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 14630838362) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 69825364451407)) (node (node (lf 47830433718291) (lf 3309873) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 57729796874311) (lf 1892455)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 139653681234026) (lf 105015777091763) (lf 105015777091763)) (lf 15906480325) (lf 13355938164155175485482)) (node (node (lf 6644129827) (lf 3473789) (lf 6644129827) (lf 6644129827)) (lf 33539064504365) (lf 119311441649815) (lf 131407411994799)))) (node (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 12080021509) (lf 12148056227) (lf 12148056227)) (lf 1135011022429913260) (lf 1117012018962432152)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111478853827) (lf 193520355377184)) (node (node (lf 118209782210711) (lf 3277117) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (lf 128107668906181) (lf 1071984270166999238)) (node (node (lf 846764701413228692) (lf 3359079) (lf 846764701413228692) (lf 846764701413228692)) (lf 8120639541) (lf 16040714439) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 15435874309) (lf 11745419427) (lf 11745419427)) (lf 69823216705567) (lf 122060489179290)) (node (node (lf 10403111059) (lf 3408153) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 16644186232) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 15504007363)) (node (node (lf 119307280507029) (lf 3293509) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782372) (lf 128657088397396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 113813212455107) (lf 15638257893)) (node (node (lf 14966595743) (lf 3195245) (lf 14966595743) (lf 14966595743)) (lf 33539064422427) (lf 5839151171) (lf 16980484301))) (node (node (node (lf 1679505) (lf 140203706269886) (lf 1679505) (lf 1679505)) (node (lf 12416508041) (lf 12080701492) (lf 12416508041) (lf 12416508041)) (lf 4228358177) (lf 6376087639)) (node (node (lf 99516339626131) (lf 3162407) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 138548666662936) (lf 7449468971) (lf 7449468971)) (lf 127007486173379) (lf 128108474425541)) (node (node (lf 50031738707987) (lf 3440975) (lf 50031738707987) (lf 50031738707987)) (node (lf 846776247694688404) (lf 139652607492186) (lf 846776247694688404) (lf 846776247694688404)) (lf 630859) (lf 16712016073)) (node (node (lf 725166411895472272) (lf 3408249) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911211163) (lf 14295793812) (lf 13503584176538181550126))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 15436144742) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 47832446984211) (lf 3391797) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702701) (lf 116560447045686) (lf 11879702701) (lf 11879702701)) (lf 57729796874249) (lf 61029942616103)) (node (node (lf 981886983952629915) (lf 3539287) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642841255) (lf 6376005711) (lf 130307900334251)) (node (node (lf 12013838499) (lf 3383707) (lf 12013838499) (lf 12013838499)) (lf 4094074925) (lf 118761685827734) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p2448728 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x31f45e38cca9a1b109c21a8c751445342e51988a914360edc3078d098eb620f2683cc051329341639587410e9a340e51f8ce11475340611687510ddd33d6263870699db1d941e64ce58d6e20a2668c0e302f20312663c027004a312e1848c4a998320b44ee89df111221fc4fe8997109e33843e58a3b148632de116875112971adc3d486ee8a0712ec28148a99296331c523457f8afe32da43ec07d10fa22a24a5cced01fa288c0798cc10262252a60bc3fb0795252e67a8c1718ea3024119838f0256092451f8cd1084e0c7441b8a15141a00846728a2707ea193c5178611009a28ac263894b111227f46658cd6929700a40118925129611a428282fb0e5e09d41168a3a99cb109c01480230896293c66589fd14062224440894b12da268c63e8a2f0c2228ac26388290a0a1a843978ca519ca28ea60bcc1719eb0e7450f4c17871e20f4604872b0052008c64b87491456305c51f4cc199da03f40798a2319ea20e40ee8023004a04ec4608881125222f444489fd1a0231d41c38a1f064a33041f78a269a03109c2338ccb149e21842258a4b07ea289a67ac1dd19e933e6413878a99eb008c012813b1182220449488bd111227f45118cf5143e330420183ef1496289c4308325149e19a4428842719f133d663a8c09063a0eac213883d08ce0fb412d835899db28cc0798ced19ea28545068397073a288c50f8c75181209142ff85fd0b3a072c0484cff868633f641185d299f711f42734ced946603cc6768a4f10c2292c67d8bff0c9e28ba67dc6810c8a28da676cced084e03cc2178435144e32045114cf9875e0e1a67bc7d5109933b65198ced19eb181c679ca2f0c9e3342676ccd7146603cc6764cf18cba1a7a677c3ab107933b6012802303ba04ec45e888913fa31842fe4ceb83ba04ea674c17907d5339e3dd806a99cb1adc5214ce398662652670c029004e30a266fc4ad0dd932b63df8cac99bb2e5c4804cdb864a0f9266bc865149d305e66b84c7182e269a66cc6a30e0d335e395823304921d7c3aa8a3f145628ec66ac4c719a71a8c3864cd190ce292a667c2490e413336192844b07c9332e3348850998f07746634cc989b61c7a663c3a3004a008c6554cc584923102661cc33131133060138025004604ec1a38cbf996222fa65ec2f301212f1e5e389fc997732c44934cb98cda1a7c65bc581109932d646288851967279c4184cb193e623fa657c9f3132d32b63e0806a995720c409d8ca993ce329e4c988c4994b1f2c3884ca38952175a650c90913fe249264fc88113c1327647888c793d6231a64dc3ed08cd32664f089e31251325e3af8c3c992b072c22e4c9390a216344274c91863e0f92647c07d02c62284464c9ed119132363348c8b9062322661a8850990f17a42c5884c990b22244fe88509907104c1f24c81875e31fe192838698fb00a40128c7698f7092451f4c7993ca26943844c778b6a174a63ac31d07560e1a639c67f18e3153c31f4c6f8946175a636c7c500d531ae270860298d3277c633c9f313e1319661988fc98c7181c41e4c0d805200946064c618cba214262fcbb111f93176331885098b719742fe4c598d06180a62acc551211315e621884e98ab2224629c9dd106131462a8863e920f221c4834c4f988e25ba626c88913fa213a625c343189323fc623c87f188b277c4184c43986a20c2620c31d074e0e2261fc9f312dd30f61da883c98772f344814c39845a09b261bc84f186b2774619c9ff13f930c63838c2f980a2772616c6810c0530ae262870698531a8c36c4c2786520c9c00f4c2593b6238a48ac8891229308e50a8a0d0892111c0484c218e861fa43934c1f8616307601380250685306e26d8c0a983312b42964c178a0a254e4428952982b132c2f4858d0e0d304e4bc89e31405251e4ed89469823131c28246718b7a19c426585e8981f12ec3834c0d8b6e174a605c6050bfd2f765ee88fe98130c741d5838891db23344e488ec980f0c2c1fd833e980b27fc4cf4c03892a1b62600c6a30dad2ffe30385fc825b0c244fe8a031112220447e8925121a0d04233812d06dd2ff6169828697f725544f5893897f31bc437785770f7a01aa5fbc6f10dde15dc2584be98b3e2fa25fac29d0f212fce12187490e492fc63f0879097df1a943ca876c97db1a943ca8ba30eda2fae4f789ff13652fa617b809097cf1b0400f4be58d4a1dda5f1c3d70c712f8635d882897bf265c5eec9f313bd2f6e08080ff173926964e789a497b30cfc10786f297af113c345885e97ab031c1a14bd387ca2f460e58638979f05e431c4bcd9106266a5e5c0fd06dd2f2635e8828978f22244b64bb78016085c5db4bc58f161e44166857100d52f0e4508bc180b22efe4388894977b091c17c486b90d6002a5ddc6c30aa21e3a5dcc00b176f016443589eb11252ed61b68bb393ba2ec64ff8908975b2eb444f4baf92ea22244ee882c975b27ac4b147b78f6e1ed40354bab8a9e2ea63428636974f209c5c54ba58876213a5d1c40310852e8626d85fa973f152c2444b9d846e08e45cdc00b00fa21bc4f688a09733228403e4b97910227d25cac48108fe1e225c9c3ad02a52e461218724971f045c2ff4b8d89b62e2e124872497131c6c1c64b8781d217725c2c39910612e0e5c0822d071e0d645c0c399073e2b8a5bfc02d017606540bd807f00d5) (ReplayFast.packedGroup 6 0x2a5c10a82171aea2b1c3e589d3136a294c50a80a1013a024c3848707046609bc3ae8aa309821314426884f05c206d403e88a1114621c443a886f11d2255c471800b04760c3c21d8825050e17146bbc7770ede158429c4d7590c62b0c385c795174513d655d8d7110722afc41689dd111227f44cf89970d4a1b2405180a1013a017c02e83a7153635cc563886315861f1c3ca84f50daa2a8c245875d0a4e09bc40e84bb04661f243854d738f96347227ac3a7153620e455f882d13ce221446289e11102263449489dd1112267c1c789f1132e1a945298a1501261e5442186d51a9e159c2038405154e016427a8893112a1f3c3e6886d10e2227c479807d05fa0754219846a9ae327c435280a1013a09ac13a8233106e1d744038abf154620b44ee8889133e1c2438687cb098e2b1c555886315861e543228843155e0fb420183f50d0218e454b8a9f10be0f741ac4d6f876a09d26b6c0cd06811b4610780a1013a1cac396872f0da209d455f8aa3076a18443058617152e2a9c5558a9318ef033c63b4d6b83ba1a7a6b4c3ef08cd13d638384bb098e13c427a8aab0c122a4c0ee869f027219746b3c0f30c05359613787c904661c226b1c39f06160fbc19f4d618eba149a6afc74b0e3d3576124838c9ab7224c02c4d59872a20c26a5c65d0cc6352a6abcc69106135561398d5384922a6a6a8c275071e20c26a7c733092a1b526a6c3a11061352e31b8aae9a93277c43f89f11745351e21383e290d721b44354d45898e17a26a1c0cf0681350603e87db114e261c4e5495593d62552210c47f0ade12da20fc42100ca107a69fc6a30d4a2db43f08b729a7b03040904d3b849209ca2bac5750ae61bb269cc7ed1a6f0934390450389c6140a69ac7e9156d34ce35a86f09a632d4c3038b449a5717f428986029a4b136438f4d238c1217fa67fc7430e4133ce32e8d10978f0e7c418410797be20b2000cbc70002041c6954cc184820e22083cbc700020e3c6608a33020e28bc63e896f10fe277c4168d250e562f1c4548a1b01e628545068021063a31046918249147e1cb451d822d06ba036c072801f0d722fe2660cbc7020e00041c788a9143603cc679860d145633fc698839914460c7462083870492109c51f860310b633045274d318e561ccc3988a3b1a6228fa679cbc7020e03cc67985ff19ff28ac25d8d33147e138467f8a2b00421cac3998a3b0d6a08b45fb4d338e6233fa679c001071e22a450d80f3142a012c0a981510332036c6998cf30c0134ce0008bc701e6283401084d3003e3494691c2411881041e0008bc7020e34aa63dca031427327c41641079152286c69186131456284c5198bc701e634cc5118c41020e31ea699cbc707320002698c6b51a5f08b437788030e3d33fe014802319fd34b64e789509a472f1c0008d231a570e7c50f4c47986e20b2083c1070e62311a692c3991445284e6928a13143d3496000839f178d33fe2828c4792a2220c611c9e51059284e4548a1b029f18246904001978e000450f814f145e311c67f45038fd61c7a0a7c14f178e000450f8cc7144603cc01380250a0628cc41889dd13be222443f89fd11fe0d0c60f8307144e0e1c213844b1996293a281cbc70002287c6638a231152286c07986090bfe17f42ce8c4901e6308a0a7cbc70002287c6638a2311520eb450d400194261cac5e388a91436053c41a89df13ca21fc441896f12a2000463e8a2f0c2628ac0838745147d00060a788a9143628cc3068609145628bc2818a230752000268fc4bb0e51284e0a78d1f178e22a450d8001106227744ef89e5111221fc441890913fa25bc4f8895118fa28bc07486131456041c51f8d251426288a694c7e90e413496079831d193709241c44a1394260c1c413831f144e304452787e90e4210a4119836c982310ec6654a1386b60fb46828a4f10c6292c421882917921ad452187951475041e01480230e623042000c8a9143603cc0008a0b146618343048a2b145e140c5118107063a0e1c45c842710ea228c5e38a13141620c44ee89e1111222044fe89290c9e292c4318a4f109e21442c681b30d3201f4627c2d908d5140e5e380f30052008c41889dd13ca222444189fd12a2193c5258863149e344432e86970a06180a606cc3f13bd053e68f8bc71152286c0798d2514460c741c38427181a28cc41889df13c221fc440896f125231f451780e9029e0d6c0e78c9a981b03cc18e8389070e0bcc5e38d29145e313c50a8a0d181a28dc2ff85fd0d0616740484d299152286c07980e902a209641ae4d25978e22a450d883113ba277c444887f13fa25bc6928c7d1a4228ba693c04b02a134960798a331a4628bc6068a370bfa1a0432e8d11149d348e4548a1b1a4303a42ed4d1f91520ecc50d4d1d886a213a68dc6a104661c8268cc233071130ee44489750bd12f1e5e38a470eb60e3c4548a1b187620f268bcc3313dd3456307883c9a27341c3864cf3837e07825e3ca471152286c5e38c3b8c2a33ca5e3cd13178e287c41e88671875344e45483b9143534163348d1099ff00a4013802511fe25bc67f4c23804e00941a18c1f060e289c61183869877009c0128a4b0806341461d83469a2310d44284d0f898e19a4686cccb1a17304c2f4497993c625e266bc9ff12e92f1e685875b19ae22a450d83b701e6343441e8615145e)) (q (ReplayFast.packedGroup 6 0x482292c5251545383e3f1885e8e2b1bb438a84889c1b1d7c41e4dff813e02741db86151bfd382e07985ee9c131e4c3774e078e5620b2702c7e90fc62adc3558aba827b01fc52b813d01720482483c9fb120e0cfa701c82b10d1380604f809d071e0e541cd8a97152618246ffc0e902a93726051809d0e561ccc6e44dfd98f621326fdc09f013a045c1d881529bf31aac3834bf58d8a2fd26fbc309067d250e25d89429beb038c1af4df3813e02741c7839907462a6c54981170c12054a6f8c1171a4537be6e888288f071e0c1f54cdb953e336c54d49a38f922132440c9a31102280c4264ded8ebe37ae1d7883c93fb1e4c36a4889911227f46884de98146027426d87470c1614aa6f3c75f1bcb182c41e4de3819e0d0a6f0ca03121b278c4864ddf940637764f189a29bb71af43c44dd9822e054a6ebc399153537561f783ca9ba725f44c9890e9ba3006400d86c69b9f25dc4f989d29b9b028c04e808314ae017c50c84ed096e149a5f3ca5714321afc5f34dcb813e02741c783a302a62a4a6e4c52d1545361e66b89dc932f03f42f54973890e154a4b7c7c91039250e3e487069127028404e83af1a75220e6c3881c90ff109c4284625875e0e221b2c4f51576189454988831586219c55f8abb09ea18945498dc9154e1a941b28aab0c1a2a8c436c733020e300a1b2cabf157613d43128a931b92178c30c84ef157613d43128a931b922a9c2da80c711062b0c0a486c90146028404e8a5700ba2864436872b0e5a25cc55b827311c607ec1248ac704622a6c33480db003e1354293848b0ba625b44b7888910fe25d44fe89df0bd6332c1b2883090db2a9c2da86a514a62854049882d13ba277c444887f12ea27f44b789970ba61b5c6c7865109221e6402c889310c621b456389430cd221342f487d10f96133a6e4c88315861a9405180a10c2a18243098abf15562a8c399882d13ba277c444887f13fa265c36b879310c62b1c334884d0f921f2c40e8dc38e8a2ada6d9c347110b0fb442348838d4a1e543278aa70c2a184c55f8aa30e663702312c4f50d92017c02e8883110a2b0c3e38625157e36cc6e38aab0e56028c050881d10ca1f2456381dd1b85371e3038dc58c9e2a9a6e1cabb09ea1a94334884d13fa22244c489950d3e1b6c32784fb154e18445514db395761a9427a8ac300be017436487c70146028436b8995111227f43278aa70c0e2aac41b881d10ca36ca6c4c1d30d3d26ce67a8ab68c4b2b0c02f805d0d921f1c55d86a51b122b1c6e086a5142a028c05080930e561cb455b881d0f92355441889dd13be222443f89b313fa265c4f88bef0ede213436d8d9508e6157415686250b0a064402c853912aa224a6aac0a1013a0e3c1cd8d549b132aec35286c91b821cac3968d889b83041c36b488590c622124cdc24f0e5123161278724910b2b1c0638abb13362abc3318867157e0e8c0ee883113ba279c444888513fa2314428884d1a2204d4213842f0f962a6c0798a9f156e0c946ae499b933636fe4338abe9337266c4cb887f13be360e1d188309337220c27a8abb0d4a028c04e808300fe017c36b86db0e561cb4399848b156e2a8c6be85270d2a13542aa86369107220c55d87930f2a211c56148ff885e3172441cabb07da220c55f8d830f2a2b0c47f835506a6104c4b98a9f1336278444089291b460e8c6dec42f1aa3077423348ff91062afc1f6812b018e13d4364805d00b6286454b80ed074200641a3823111fe21fc4ef8d511069360e4418abf07da031c27a8d83152e0e846dacc49068d360e55d86a506aa0d4c4b986d7132e21fc4ef899b874620ca4b9c0a1013a1cac13a48838256031c27a8abb0d4a020c02f805b143236d455586071b062a9c077801b017615546de86db1336220c4b985d30b6e18f45574dbd9b162aea6ddc6c7105124b65048467110f221c4964db98aaa18f26dac3ed10ce36d26dbc7cb0e0d36d627a8abb0d4a1b2405180a100be017456187c70f2a193c5538611154636544f789f5111222044fe89990dae1cac3978ab7103a238c6d9c7c91b632b1c6d6c669109913d610784f5157e36b427a8839157d36be188836e9b5b028404e875b04e92e5e5cb89989b4b028404e83af04e913d627a887f13be36926d5c72d105936a6263870c9aa3028404e8d509b4f1f2c3844da5841e028404e882d1aa31cac6a84da390c62b1a6d0c4930da9367e2df886a9b3b077409a4d9b81fa3666214836e9b2f122c2ef4d958f2a210a6c9c6510b7216ec5dc4d9186420c8c00f4d8f8d4a1e5c24b86d49b1b24244ff88bc9b171e546c04d8991c62ada6c3c8670f8d36064338ac289eb083c050809d09ea2adc6c08abf0e92361641c82749b07182c3038aa3092a2a9a6c0c4f5156e083c050809d010201743a2826f0466090c12482a104ea1b243a288e3158e0e3c54d80a30142020403f805f00ba20c44ee8889121227f422e843506da213c18383110f922a7c40e87c7108a0f8a6bfc4270719238600588e110df27b44374d7d814602743a584db0a4d35ee0ee846c83b303340ec813497872f0c03e4d79856e35d615884649ae312ec2f6499f81fa17b2471c0a30142017c02e87e910c61f1c40e4875856e0ac4236487181fa0dc2368c30906dd13d64f8896f041e2aec35286d11ae220e455f882d13ba22244cf89fd09ea) (ReplayFast.packedGroup 6 0x23e418d41f991a607e2453c8d503f1229646b81f8913b23440fc41b7919e06da05bc8ab016d01f6453807c9133229403e4059913a016244bc89700b121ee44c8058801721ec005487990f2002a43bc877001521ce439800a92130e6c484412d872604b2683c6a31a0d1c5635f871497b700dc5ed4b9d80722e7275cc0431d7137be0618dee9d571a8c75547b38d6e1eca73bc6111ced07661ce81d8994b1aac6524eb780863ada75ec3271d793bbe1dc8eee99070c7c6414d398d8234e2663c395198d041601b810497e31af45f842fd81320bf206ac02501a9035e01280d68433009c10c421b804e086a085c0370215040e01b8102821300dc084423d807208f211dc0390475133601d84cc89a300ec26844cf8076133a24dc02909351266014849897e71b045f940478046011a2d5c09b0b550126011804881a700940694ef98ea63792769c2bf1df137ee3078dfa99f7010c67d48938e92224a69ec03f1a7913b602184ec89cb010c27244e9808613a2275c04309d5139e02184e6896b00c425a45b3814616ca076c02d01d903be01680ee83c7027c0f141e5813e0792026c03d00992ff61548bfc83bf027c0ef4be980862fa2090c03f0241048e01f8122824f00fc0934125807e0492094c03f025112c601884b083c3027c0f042538082094a25bc031096d12ce01884b2897300c425c4231805e08c2746c09f1da503c601680f09ae315bc7464421806210824bac7551079242607e883113ba27fc484897506e60dbc11988231ae21c9a79dc3251d813ce60ee839d08cd3cde03484249e6b153c31b4f339406332a798c4e30e51284e3998a129e5f30d46a64f2d86da37844274f2b8a9e1af43fa878893c3280c4f189e11b55273e661869e9373273c4dc4f2984b2149a793cd571b293c9602581549e47310c6d6490193c6240278bc673167126d64f989b49143278c4f08830912b19543e8807d114227b444a8f170f3a1e6c02c4f2189561bd23d9c7b30f1215bc37649f1906227c44ef4f1f838a0f9278ec7ad0f5e01aa78dc29507c5227e44f807c9e330b0c1504df9898e37e278bc8430816102432980589e2b0b94171836c9e27110c788c66f10a13c3e0c78340913701644c3889a9e1b19cc2de85e89e17191459c4f0985f609d2783c30901fa0e4c1b88dd30bdd21be437800a927f261c49f4f058976213432e8602977f01645df88f299f333e41f1493d93b624f2781c2d705aa0db2780c29b07c53bfe1f68efd818e0d0277dc823132d24ee4b289ed127503c605d819501e13be60fe82309def012c0a54ef5840a080c1f14ef3904e1adc35d82a107c53bc625d871e9ddf012c30b81529ddb03f45684eeb9a2e210a4f8c9f313e2210a774c6691bf93b9e11b86af0e113b963318ee38f9621325d6cbad00f93b863318dfc9dbf0a741f14edd89a617fa76dc2fb1ce13b66107826c9daf1a0442f4ed585f608cc1354ed38372064c0ef4ed1839e1a7a767c27707d53b361f688429d9715342444ec98b7a2ce2763c4ab0dd93b161f583e3032e2f12673c7bd19cd3b0e03e889f11e13b0612483849d7f0c4421d83ca9d7b093c1c64459838e072c5ff445788b2022c22b4ebb8e62131c4168d870bdd231636088c49d7313942c9859f10393ade2248be89d6b0bc41504eb397ba0cfa758c6670d3e15f42f44eaf80ce01a420e4ead8396116a755c72d105e30bc3864ea986ba0d640ce80ee97ef2fdc01886f09d4f0c44752c42906d93a8e183882893a7274c4124ea184421bba65ec04119793a7e01680310bb93a763a686f49d370b1c20e4e9986160c2457d4e978c0e176a74aca8701213a4e0e386029d23006c00e8e409d1f1a8c3528b6a913f27ac44f4e8d88fe1552745cb5b0c222ca2683c7071a0e1b52744c02d033a32b26e7c8251b9e17a2743c02d0062177a742c39906dd27164f589c49d0717a425d874b0a4d3a0603e8103114a272445d4e7f884e217a73ec30b067d39ee225838c9cf30c245e54e778eb2391273ac865158d39ce119870c8a4b028c04e84bb098e1492738c23304e539be192838c9b23286452b8d909cdb1f8438f4e338c2238ca4b8c9e312e139ae1f088289cd32a7c733c32510511c6641c871904e526664f189989183278c4604e619cc22812732c7870c7d253e4f1894e9cc718145d04911925e244262bc39918ad39864d287069cbf2a4c08b8a9a9cbb1e1c1f54e5b80fe016c72cc0c302f5395e4148c279432295c6134e55875a0e22729c31d1051394654b8e4f9432295c6c888289c9b20b44f089e314063472725c4351535392626385e90e0e391e4d2897a9c8b028c04e8a57010614ac296849f09d9390e61a884c9c830cbc4144e3f956e1f2c55d4e3d8e9220f271dc14d152538e605180a10f261e5440e87e1157538de12187209c631cac3988e3092a3273c4a885049c6b1f244274e338ea63062718cc191545336e2138435085e336a717cc35105d3066051809d183138b618f88289c5705545494e29895a1d5c3764e27864620a2712c6b5045a1cfc3784e23885e213a710c9f304ee245c1e44e1f81fa0e5c4cb84351ba60dba70ec3ef06160d0270dc6a50dad38661b78bdb06d9228e451807c93671f243f48e051365385e26385ec9c2b31a44164e138e721bb26f9cdf3106926464c989909c2301fc52b80e901c6))) (q (q (ReplayFast.packedGroup 6 0x331c511506d90622a127d0cfa101a941ae2f785e90166040a834c0a70b8217aa833c00501a941963e58b6ca0c7169c34f50618cba19a47ec8b4ea0bf031c74b505d8c0e1854569505b8ece0a2282cc025004622a409b505795fe2b448228b36a0ab12b437a50538bb62d02828c4ad0bad413e2e080af0bd5413625385d6a097231c6ad50498ed60a22823c0d1068941163078fd6a0870c2c7fc83410196058a643c67b190d41062c585e8a07f19ec6858cf6a07b0c64435503b83ba2b2281cc4950a0940de3a18cc8a06b1aa4353886ea06719a480050318b7216ec437502f8d3a1422816c6b70ddd40ae35a8fb309c22fda814c203053d409e43981ab1196058a62dc90b14020dbc42880f318b540961f79006a04716d45a9502188522c3a80fc3270652274280ec1172037183426d85fea033093c2718ff4a02f0f2c80ac1570c71404e1f68157079540467f38b98a01f327c48c4f9586de3c547ca81049bf72a6c5498dfb155523b60b188ed051140363528b4ca01708cc6d350098b721ac44985007819e3ce4802ccbb0681400e36282930f1540062da85ea9fff0fbc7fec1d508cd3fee2da89309ff30c2c1fc8ff781a20d027fac017002601022b0c76f0ac21dda7f9c8e917313fc635a87a90e721bba7d5c6a50fa63eaa647c2df191d3fbe2cc8d709fdb3fa41e54feb8fa6213a7f4c91d14113f9e328864d1781173e1a1881f0b9e1b627f2c5b90b7621aa7f1c65d1fc303cc5ff4fdf8b8a21ca7eec7a500b2270a7edcab514fa2f0a7ecc6091faf045c2fe4fd58d623f4e2e189369fa30fbc1a04fcf8c12175a7e6c7cb1f97390c4174fc9841e1bd22bac5750b653f1e08b83869f8b17142e1815d173530ee61d89dc9f87304c4264fc199963ce47dfc88714113ef63a686ee9f7710ec1b74fb98d561f2c49b8fb7940221327dac59f09c93ece35a873b0e3d3ec625384889f5f1ad43764fad8b2616ca7d5c6d717321e5c5e04fa9887e10f45e14fa7904e0e1a7d2c0d510ee22ca7d1c15f17713e8645888969f3f026c04b869e9f3b2d2432f8b54955f2abc00b8013002a25a27cdc49b001625027ccc30b126d3e367c681609f2f21cc4654f959172228a7c9ca8f1f2324dc50045838076160c267800b12913e3e576865f15d5319663288509f1b23245cc4f8b8b7a17aa7c4ccb90c9a2f0a7c2cf851f0f198c3348b469f0b2d4c32f8b5e9f070c441b64f81851e1e327bfc5dd08fa17fa7bec64516b53dee344868b002d3de62ca859d0a553dde21483f508c93b1614e8ec49eeb2c7421483ca9ee7146c28f881c9ee3274c4be89d713922e147b7cc691b293db607e85ee9ed72c243ca8b049ed319145af4f67810601fc3494f6599ce01ac25786f29ec70bc417a820c9ec309343944f5f853a3c743c54f5d9e3a1e227adc08f0b323d663c889e3053d3d5e021803f0bfd3d560e481269ea716742764da78d56369a7a8c64516b13cfe79f8f4f885e21427a4cf491e9b2ddc3ca8b689e9707140bd4f4996ee3b4c5b44f4786ca2aca7a2ce8f1e871e5436a4f4187ea365279fcd1115f53cf64e4897d1da71a9436a4a8f88762142545cb1b160e0c4421d83c8950f022c34a4a83805e00b41ae4a7f8d8a1a4619088288d1b1a44046868c94f70224042869494ef201c408878894e71b0c4144a6f8392048a535c1c90251299e35f871e94c70c8452fc82904020d6252dc64516a9295e08e838694ab33744214a4d80ce05ea51cc04300821ca22f3c5e706e1286658283b115ad28463088a0d8e8e20f24ffc6b7094e27ce2a8848893db18444f5c7531079278e3c482c30f21007e51a801e93b328c44ec49d7944a275a4eaca4d13a9274e52489d293a329444e849c9948a27224dfca2d137d264e5108992930f28744c34981948226024beca3d12f925ae514896a92d328e44b44091943202424b0ca1912c1257e50b895e807b00ac01e4033941e00ca491c0211245276e0178ed2809b00ac0264047812a011a024c0950091011e01a8046809300d402440919422024200bc0170121005600a80908027004c048401f94e6007a4ecca6f003d275e531801e93ab2a2c00f49d3950e007a4e8ca8f003d2726541801e937f29ac00f499394be007a4c3ca5b003d260653f801e92fb29ec00f496b94ce007a4b4ca77003d258652b801e92bf295400f4087810e007a042c085003d010e021801e8083010400f403d807a007a019c033003d248e506801e8113022400f403f807e007a02cc92300b1002e491800a9123248c448407d930e01f243cc98710f122664e4889890f7272443d4877939221da455c9db115521ce4ed887291b7276c46d48b993b622e2458c9db1161223e4ed888e8b8f27b42e3495d93da26fa4abc9ed12ad23a64f688e8915f27b445748f993d623e2473c9eb11cd237e4f588de916b27ac45a493193c624c2469c9e311a5229e4f188a6926f27cc4e9447b93e611ea0fcc9f303f124be4f98980922f27cc48b48fb93fe23ea467c9ff119d22764ff889c914b24bc45240b7925e02da48ec92f1239163e4c9858e91a3264c4684935932625f2412c9d9104924ce4eb88249263275441248fb93a220922e3c96b0b8d23e64b485c68b1f25842c748d792ba163a46ac95f0b1d11ee499847a91a724d423d48d1926e11ea467c93108f50c6e47d831a9157) (ReplayFast.packedGroup 6 0x4827ffc42d1ffd46de0798117236d3c4621f8f10a3b306448ebc18b08cd475630685fca3a71f2442951cd829628728e0c01f0d0225a28cec3f5108546261fd89f09c2b38544214a6b978206cc5cc46278022003c0068a6b13a60c1c030802d0056471c528919d1062277c4ee8c3f17623a1c51891c1147a189c512843506de03cc8e991d5239a16ec07f80a701ea007c2e98a1d092a19044df89690c1a46240a651d5a38e2944006800f0022189c5128435233a29ac4e9883113ba2ec4183836d0466209c015802f046e29043a2826f101e1c828e9d1c1147a3a1c5188011001e003453589d3233a20c44ee83070b721a9c47d51cda38e2944006800f0022189c512843514d6274c8ce883113ba2ec46198307142e283c010886f1e26213c6498f151731189e7438a31001a003c00891c714a20c74192899314520fbc31351c1801a003c00891cd13aa209c018802f2381474610b83ff067d473e4eb842f064a25aa8cec011001e003453589d3073e0e648ce51cd907e471c5358868a397110478a884ea3930a6c3c551c7801a003c0088863232547161d68a1ca38710d41b651c18f721bca8dfc7e1206d46f641889d2a377072c0e283e68c4f10bc008800f001a29ac4e9839f060e285c507883113be2774658891718663fe41e5884f10a2324c3138c8ea373073c0a551b7a00228d28dac1dd08ce24a464f8d82a3673f948d8c8d9043146be030802d005605540a8811503c1467e35386a910d529ae008800f001a29ac8cf51ad873a261a8d5c3b9143929ae5359185231d46a640f85d2a34f183c8d2c3b91079468e201834094ab29541a041bb82aa05440dd81e0a3431eac3c451418e9245028cfc86713a946764eb831d1441466e1bf8728a333185c7065197892e46562488bb894d70034007801114d6464e4ea91919d0e463e3278a30a31b219452850438c8225a2535c86114a228d47438a31208628942da8669060e387c50e8061005a00ac008800f001a19044b4918914d6052c41c814c94d729ac094918b838218e28c4c1e10372460431c5043946a218452886691d0e28c41838a0f0022003c010800d063a0c944c98a2907de10bc665908d1406280448b83c90796190482151878b3218f28c2c6071d3d460e0a59181837e07828bfc6691e7d386e10b8e1aa2fb0edc8bdc0e906b545e603380650f8d45de2f691759c8e1c328b9c4c909962e6a8b8c419083601aa8b7c1710c7945b623e84eca2d7199c7b6516981fa2b828b3c3e505820faa8b2c2db03e20a1a8b1cc9107d20bbc78c5161845a1bba8afc6a1225e1b528aec36f228610cc44f515b933224048acc6d722af208419f515588960f8a8a9c55d09314546354830d12612ede10a8bb69cdb1af4736514f88121e84421514d8d520c3449b514b87560e128a4c03b178245128a3c1c1024145162c481b51731450e1b782e106e112fe2df84bf0bd9450612483af04e144fe064830f068144f6201839d120226641a3833f019a0324410830d0dae1b643cf87a1091a2ee289dc04b0a513d664138f58a27312a486c5137802a005c01f46778cee33da89ac7e10e4144ce2df886ea26317fc2ce8cfaa25f122c2eb512d895e384a895c09b012a142455051298cee2132893c0b901d9449688e83c8a247033c6a6912197ba0d0288fc39d01a944760f582ab0511446e0f7821aa23316d42f591179b0e20c2704c20f1c11445616f8b98a227246450183c90eca213a888ca0312f24002887c8c720f1443648e89faa217057c0ad80d49a870e746a15109973240d447d51078906165c2725105898e2c92881c0cb206931b63e18c6ca20300ec01b85eca1ff1aac49b504786160fe482350958d6a425287ec4c721f71c1c40f85e8a1f319543298d5aa1ef123443750f58f3a210a879c1dd08d543c63068fd6a1df175c876c47f21d715bc25950e98c72439e84d85dea1cb184486750e3911e225a870c1dd01a9437e25f90cca1bb12b486c50db818e177a86cc6050bad435e053810497ab083c5ea50d58c12176a82dc1f720b5434e480834093d7185c4f550d19c160e1a730c7d5098a398467b50cf895a1772866c5bf0bd1432e39d883ca11b0e7484650c982a2054c0cc81e0a08725e448083ef061616d42f4904f200224c423c81ab03ee21bc43988b71196040c1c89042a18f16d42f44a0d8c2e28325d0c60b1741431684d8e96a187197431c50c18c22414285fce97213618e2850d0a10c6d42f641f8868a1771ea437650b99162035285bd079079542d61948828a1671ce435a87b90ddd42c65b986a516c942be5048887215b10bc855c3ef1e7142a619390a78d8a20a2852c32717c1428e0e280c4a143071431e509f8ac61a7a84ec2510e51426e0ca80bb01d9424e8498830a13306542ef5097922e249a787c30b1e1d425639e8cc8991f0c2c1a083cb0792032c0d78c8ea127279c4c88f9ea1231ec44234f0f87f23c3a847c56b178135b618583f91ad942361859024a11723044c6508984ee1e2a1fec3fd10860abc1e45087887e10f45cc4fbb86223eea842c0e1033d420e1e483cd0632058a840c56d0b6541fe1fa8d50a0fb2a5c0098017002a264a785c64f1e1541ee68b8850a0f306ac0578162a0ef06d43338b98a0eb169c2804c4998920d02839c0a901a941c600a89d2a0c32c2c8308adca0df)) (q (ReplayFast.packedGroup 6 0x288291dc6370b421e2291cc7f90d0a217a0d4c1a70352214291bc80710bd47fe1cf8992a3ef355c5d14a45806200bc8fb8a49148a1ee474e4ed583ba033c09a4a45a46e2944006800f002227548fb8a491daa264c313806300c200c40178e9d0e9a10943c987a90de234cc5d18a450d4226044fb89ef0f9626e46198e230ede213c8ff896aa46f47dc4328a48a41f319c49351f7801e0034008920f13260e7c8fb520f8e0a189c016802f074e0d728fbc011001a003c313802d005e483c1f6835f1326100c4ea87b923ed483e907879323ed48ce1709232a46b07cc0f4833ea4670b54232520f8022003c00691f70f7227c44ea51ab862a16ec49b51a99782464647982fca31f029c5dc4a25892a46a46a747058022003c006918f13a6464451291ab0e0a2884016802b005e2e144ee89e91762221c90783ed08ca119c17d81cf03ba28741d9814b04d603cc1198372a45f131c2d5522b81fa4002907c7051442189c016802f06bd4826313802d005e471e209835ea3571c145108627071e2a0a8c7c70514423b56313802d005e0ed41ae4e9f8d4220a2382ca25238e294421a87051d3e48ac5048887231d3a7e74f8a35238e29449178a248e0b3a7c51a91c714a219a451284351daa28741848391142e283c016802b004246ac9048bc71492185430b8a31145a16d4382890b121e243465889351252280c8ec9001242619346ba885301e604045e0814b1732073c6274705944a0c2476a8a1d2356471c5288705086a0e44030802d00560dbc079814b039e07840dc922b1412221c907522b944a3a7c51a91c71a0a2942904ca25238e294474f9209146946ae74f8a35238e294451283910022003c00691ab245548c63e48726a45f2434916ca031a091c1638281bd1daa2874015802d038e052c74f8a35144a471c52883910022003c00683b92457274c418920993ba30cc68247059d3e471c76a8a1d00c200b4015800d03c204a422e814d02960ba4179870510723a7c90447059d3e28d48e38a510cd2289421a8ed5143a0c241c8802b0022003c006802f0c2e184c4e98a31106209bc2da89dd0e9630cc5d88cd71302214c1b687050bd148267438618a31f289476a8a1d06120e44030802d00560dbc079918f029935d61ff8d75067d47061238726816f032c05b51af85fa11b28c7c1cf03c206f40dc920ea30310040ed9216a087193c4ea4e9f9daa287451283910022003c00691810c1e274c41889e9110e3a7c514842907de35a40e791ae9d3f0044007800d1daa28748c78e9f146247040bb9042a38328941c88ed5143a463c74f8a310022003c00691810c1e274c4189209089e4704528520986622894313806300c20f941f6842524123b5450e918f1d3e28c4512839106120044007800d2302183c4e9883113be32c41a080cb067e27a444389dd176206842f18a1700420dbc232810505623f9c45b520f944a0e443138011001e00342338d6907da483a8c0ced5143a463c08a8061005600b40a691810bf948a630485dca31f3b5450e8011001e00348c78e9f13b147064ee8c33144a10d42f18f13109e324c8e052238e8a1c828e0ca25072227745d883091e2a277c65884351daa285c50780211f2a2e640658fe707fe0d028c7ca25231e294421a8ed5143a0c241c88a17141e00440078021001a470430789d3106227744f48c331762221c7898851109e324c34c8f1508ce2e641ff8fe6a38300340078011144a463c528843500c2078476a8a1d06120e44016802b2445463e76a8a1d231e0034008800f144a0c241c8862710521a84914860f0c12274c51888312382477a914c031005a1774518800d0022003c8c786812085489e14d83eaa1c7438c0234e9f8c123a7a912c8db0435463e431918ea423162438351af8bc63b5450e8a2506120e4450b802d005600440078021001a46bc1b780f3029a183c30489d3146220c44ef89e91962221c19f834108ce119415880a703aa3f9c45b8104a35f0044007800d122227a48de860f077246ba8c7c06103c23b5450e833100c60044007800d13aa109490892250c12463a912ced5143a28941848391005a00ac008800f001a488e8d7814d01e646ac4e9836f244324444f48b84a3573b548d55211944a189c0318011001e0034213842912d60f8c908885ea43f0bdc22e521d853611341f5521b8806119290cc309072210cc080836e9fef10047fb52179062485664c8466a42719ec26185e89ad30e442148d68a4230bc404887f90541483e1f2896aa41b1a8c4c0520b98d22e128c2cc431a213b56008800f001a46144e98a25066204ac1dd8309072200ac01781dd1a9a27744f48bb1110e46441b68ed508d54646006800f002246444ea8a25241310d4903c86314a1463632f8996a30b28948c28435231948163339062a30b0034007801110ce275420181dd144a0c241c8900708ce27644949185121a2f2c51a5203826e36341b852018fa2227a8ffc2771a8d110e221836f036621428fec44301f20dba2b1c4930ac614028fdc83123f3361c2f651f7806200bc3a886f4a3eb04ec27e85aaa3e721ec48f51f18d46373a8f7c36f18be0d028f6c58723d711cc29c51e9820217aa8f3cd87132d4796301860509cd478e3438636a3c320bc8efc8fb13b94706008800f001a16dc2da91c0a3bb0fb44f851db8c12) (ReplayFast.packedGroup 6 0x340214a39801a28e2673c00d19cd3c760068f1c9d5300347544cad801a32b25fcc00d17f101ae006806a978b00345e247b7801a1eda91ec093142a483606781dd232604ec7f3888d009148263e4876ca373100c1c889f086930034904897d0082010c413923f0e4a260491e924f0c22274c39683490f2600f46d589df195e46e49068526a49f493c43389d2a49f00341a492090082010c413923f0e4a26044be89bf0e5e1e4c01e8dab13be32bc600820f102a09ba921c577096548fe4088348a47b00341a485d70aee4824259848b12fa1e4c021803d241a14ac395923d179a2794416875f13a548f639586d50d461d2c4c0520d90260d22904c7b9069147fe339884ca39f1a948e6d1df1059471630980eca37b1d2c39251b9801a209c02080430916147c36a8725241946d6309814c9d6715bc2a94d23875a052a4b4c2fb04dd0d260068085007e010c044884710c6219c1f689d113a63acc1a489690d2a348c4c38eff874646d25f1c8a1125125a631c8be3069b065c0bd4349801a27447598041007a25a433188511406327c5e3882d13261cac1a6834904e13ace21a91ce9d0f1f243944d4794060e644504c0d857e0a7a5dbc39506123acc4174a458d7a1fcc3944a41876a0d6a24bc49709222eda518c8471dfe177a391c00d0082010c395872d13021af43f08722944317b42c485ea8e0b0034020803f060e0c2418589d71cf625aa0ddc215061a0d0a031c0fd026900b660685d28057047c1c3400d8e0a00b400691c480431af43fb91c8801b00b4382800d074e2882008c7a1001f1014421400d801a00440078021148206ec51880630055189e2138f3880c7189c0108bc9148100be0e0812280570034008800f148a0fb41f7896b125207743828021148209240dd862700c600ac007802f0e8a09bc17d830308d60a846a34a4592521c140108a41037600ac01782490e8a09bc17d8d7a947b27d45d14a31993e490c8de4a178fc21af4018c745199d008601681bb148a28f43828011001e00341d783ad074e274c4c389931b56277c4f38c3f1962329c7438a31019e464c0188343001a00440078705005a0e9c4c983af13a60eb44c38e871462291451e81bb1b56277c61f89e7194e32c4067919300623fdc657872d0d460854010924f0da900865228a3d142e008424b8495178222348dbc04919d500c60678a45147a285c01088230ba6125c24a84910062222c6ad804903ae04ea8c9c3ff042e0d1a821c4c71dab16f432f85e89b0f1a0c2fe4a8389ce180a528c23301e60e3251ac9dd18663172516c2ed07d528a62178140943b047c1c64a0f8cf633da1abc5bd239905063e5884e8123169417d881c80c3123435386d88063283c010830f061a21aa016c02d1452003c00680111506264c1f7830b2326274c7438a3103761c143138a2d137e00c403091ff070e0e144ef8cb10682033c122925514390186514800f001a0044541899307de48f48c989d3037600ac0178427106227a4443827505f61192018d23d0022003c006919313a63a1c51881bb006200ac2d785270976135c26c8a35130216d44188d87241100b691e8627006200b40158011001e0034017806106ae264c0a0801f145a26fc52880910b5e135c2934a518022003c006919313a63a1c51881bb0e0a189c8ff838713ce329c76a40918e0a11242238090945b48f4008800f001a464c4e98e87146206ec5228a3d0e0a00ac0178733092a20d44ef89e9195e221c138824904ea260417d86a31a9e300c10a8217249e033c19e8a1d2372410a0a0c00f001a0044017923d2326274c7438a3103761c1401585b51062277466b8141145a09c41248981098e48220a0ce8714620044007800d2326274c0dd883113ba335c2da923d0e0a189c0a084bb0bda48240798a41070e0e2412884d9089202420a0c5e314621c14018802d0056149c29485af0c3a05040a580f3022646dc81980910cba29443f8844710bd48260dd8a45147a1c1431385ed1d5634660798d18a40f08cc138406187da494c903800f001a004490480611325473633985ea80c33a1c51881bb0022003c006919313a620c44f4888713ce329c4ee8cd700c203cc76a923e80c31c143138061005a00ac1c3842708923ce40f091cc9dab1c14008800f001a03cc08b8ed5130d494e313802d005e018c030835d084948f6313802d005e494c91e525582260242929c1bb0022003c006919313a61cac41a89e51a5a277c6578a45147a3a1c518875d0e8a28b44c084950d461b5460182b9042a493c06580cf01a215ac50b8a0f00422f046ad888d24a321ac02384c10a09493e6588c3f142e283c01085d310463f942b58ff71ab5464e006800f0022219c8c9524d81e6109c1c3524b88722f0a924c67310a1491e1f692459022211a8ffca45147a1c143138dab1d822902524c5bd0cbe17aa0a0c7050c4e01840a081e1037a0e1a0ddc011001e00341c78a4913b206ec4e98a8323fd46b63958c7a83770e3c008800f001a2a0c4c991ad00c200b40158615037548fe8198a34a087291451e872f0d461c143138387070a03cc08b8233146a16d42639176949348fc8218a489507189c54150438022003c00688672085490e382802b005e45028dcc705005a00ac2138383237211a2920c5b50bd948fe1c78627005a00bc1cf923d86ba)))) (q (q (q (ReplayFast.packedGroup 6 0x4ace400881c99b72b0c040807f00ba016c04180bb01ba038c549907d084a07742018ba319b64ac69078466a55f028c050807f01061e4c3ca881d15761e043628961017602e431e86930bf94a9624084b6a4cb020403f808300be19743348aab0bf617f43318d4b090a2abc2aa86390d8a02fc4b0523190ce484e3278ac2a25f05e431e4ef18fc62aea725c4810965390e24092429c7716f47c892489c5703044144dc390c62b0a6d9c5e306c636cc04f809d00fe370a6d9cb7f158e020403f8083071e0ecc83e80a301421fa4431881d15861e4c8fb4d538142027412483ad04e5306639e8c1896ff2dfc55b87451aa50c6e43b831a9aa7354c0798e2b15462dfc55b80a30142017c721883113be27746578c331b661a8435a86bf156612cc33485d7109a2a9c3e491711a9d36ce7158aa316fe2adc6a980f31c8620c44ee8c3319ae277c61f85e3010636cc55986691c762a9c42687c90e3e3916272847d0bad38ee079809f013a16d424a85e90ba612ec063814d152603f45c58a9a9b6738ac5518b7f156e354c0798e43106227746198cd714a6024c50a8db3158619a4428884d03621f241728e3b0f2627c40c88e45154e16d432b9213173210145e04e45a09a178c0418e449c7719a42f180831c761bb42538e4589ca1c7a71dcaa70b6a3bc42f4496f8cd225bc4264db38f722dfc55b8d5301e6390c41889df196230fc040807f01061bb4377848b041e458483e8e3b154e176c0638db29c77027c04e85b50ba6031c0678e3a9c87027c04e8e449b8705540a980b90251354e6e18b7f156e178c3348e4b0bd617bc25d926513ba390c5d887c9225e48c411985e71aa544be533912ea4cb2dfc55b85e30142027c04e807f10620e3c6aa912f04e62a4c00d82490252054a725ce2b15462dfc55b8979126a280c4f3882d0e662acc35a884d0f92333c5c28a9a9b872dfc6e14e2b96fe2adc3a58b7f1c5619a455b85e30146027402f852b0a5a12ec23e84b7225e20c44ee8c3319ae17bc079884d10a21f242138e4b15263db454d8c271ab9392e04f809d029a03745f392651c9544be050809f013a01fc1c78d551526054c0aa80b90252258412782729c572dfc55b80a3013e027439e8c190a5614b455384bb091616d48978977126a30fc4f385d31062031c1c78d551c5544be2da86690bd139161c781531aaa2a4a5bfc5e3014602748978669254a277466b8b7f255e2a8c7228aa70b6a17a425d874f0a554abe05180a1098e43ec3e487cb15761ea4955c7511039391637b85e30e9e3912952c5e3105a44be37b80a3013a020c395873122da2a8a5bfc669156636ac4ee8cd713ca26944ef8caf0bc62124041807f0d2a1cb45bf8a930a4a1a8c89786d9254a1a8c37b85e3042a4aac2638aa3255b1d7472252ab99ae30cc5298093142a17a42f7870d21f617042df82e30faa332c43981b111452dfe5598dab13ba335c42485e300fe020c34a85250bb644bc0958dab13ce26444ee8c3313be32bc39686a314a6024c040807f142a020c36a86d90f260ae49538aaf16fe2b0c6d686550f3e283c66587d700b22f044b38b99036206a475d92a98b561a7a5bfc05d00be211c31c8b7f0826426a953cdab13ba335c61989df0e5a1a8c5298093142a16f492483571dc224dc2f482e501f603dc0f691728a4b020403f8083154e16d42f485250842190431b8aaea54b348454b52a3848609ba8b6c52b22da14b2950c07d11ca08ea94fc413063e0f8a2f3c8230bcd43ae5ca90eaa53b006c077529ba12e0f2294cc29d0f1d4a3e1ae8359033a4a3a94bc31f06b24a56207841100d54a4e19086bb25230d741ac86ef0de206742bb928f859a01aa4a5c72b12954a36334884d0bd2162c267528b86560cb44eb5289889a1fec42f52878e9230f287dcc0519ae43ea0f7c2b9067601646ad893713861b2c0f787a30d6221aa942c683250705d431c52818c0e175a7efc5c31fbd49fe18f917aa4fb136c60d90370e4e299c08886c100813e3631981ad030e3e3293dc9991202455c36c52798e8a49de12387209b431e7c6d0527595360054009801713ad49ce7318c1b03920482938c6a50f3209fc3ba83cd123a26ea937c699242d49b64278c9303520b645cc526b96423a94586526986461af41908a39063e3d6424187450e3d499e50d8a9111354996390871f09aa093c0215263a3560c4c439526180b2270c3d1525f8d96455a92ec0e301d605f28c3d1870c71496e5498015002e004c4c351f1861247c292cc30924af0e441b65255838e048a929c19d01d920ee050809d04de20ec135524f891620c44f38ca713ba335c2f181dd02561724415808100fe020c2ef85d7018e187c09d84ef24a62abc32f90cd249d494e24585d70bbe0d940ee883113ce329c063813501fa2a6c07b85e3105604ac30f84ef13ba335c4ef8cb10b92294c50a92530cba159c8668499127221ac0f381bb152e038c18e8a7312c1433623890cca4a718e431b812b0bbe175c1b2909b0176154453f8960a49f159c24c89411122012291fc7c9180245c63c9881c801b00348b85137801a44da636c00d18d9406600690189feb00347fa4f65801a3d927afc00d1ebd3b160068ec4810f00340434a7b801a29ea7aec00d1eb902160068084807f003401f4089801a0222020c00d00813d5e0068f568087) (ReplayFast.packedGroup 6 0x1c6603f808101061c6455787170bbe2acc2eb83650d8a1b0c4b080e320fa037454986e3157e0e8406386bd156e36ac4ef8cb10376277466b80b9014a294c50a8a3125862aac30f85bd0cbe13bc2f484c910d6222c38b8ab30dc62afc55b8dab13ce329c8db4a318e3207bc56188631ecd1c660f78ac30e2e177c55985d706ca1b14361896101ba2a4c3718abf0106020403f80e320fa0e8435e8ab71b5627a444389df196202ec413863d0efa1e1c518884706160fb454f862707d51c5e38b8a030e3136c66db8da28e33017c04186b70d7215540f78ac310c62b1c6a58e3f109907460e884668e2f1b8c55f8c9f1c0e1ad435b81ef1586028c05080810106218c3dc92b28caf05e41f441ef83de1c643718abf107e017c3278aa70bae195c5598e4b1b621cb455b92af0e2d36c63718abf020e017c0f7864f154e175c38c86571c962acc240848b1b621a8436a879515761af43628961017217f495646578bae12043718abf01061ad48288ab709ce38c42fd882d155627944d286569b6307bc2ed8dc49acb1e5436b49419162034a41dc09f013a0e3c0a5810f1bad195e3718abf0d6a2adc35084ad15461cc426387070f9225020f7c07f0102020c38c805f03de1adc35c85550c6e336a0f7c7190dc62afc41f808100fe01740418ab310763bcc35e86c50d862adc4b08dab014a277c65892bb071e36c483e82311aca4afc553865703de2aac8ca8a93019e19245578bcf153e0c2c960c3fb068146563068111150507be3718abf1b56277c61f8cb118ce453c8ca80d10b6a294c0498a1503de125c96041ef81a232bc3508a530126285436a81ef0db146562da8a53012628540dd85d30cb2195c8ca52bf8106020403f8db120fa017477986c5046235943718abf15661af455b8dab13be319c41f883b25760e3c8a789dd19ae27944d28cb10d86258405287190d42177c06380bb017206ec31c8aaf25862aac2de893706162a7c32592bea5871b0c35e91e4a57f209c35085bd126e0c2454d92bf0e1a17a41198673071a112c56352bf94a6024c50a84c9257b21ac32a8d5a9b9b131c6e64d6595661b8c55f8ef30d7a2adc6d589e5134a277c657883f10761a8405180a1013a017c2458e4b0daa147c3c98d65103936c655986e3157e3bcc35e8ab71b56277461989df195e1b0c3628961107e20ec35080a30142017c95f92bd0bbe122c72586d50a3e18143c98aab103a1f243f18db0a57b1b0c362896115661af455b805f154e4a9495f8719107e209c040807f00ba016c04192c1041e0d7c2118bcf25794b063718abf1b5627944d289df195e1a8405180a1013a3704601879325814aee55986e3157e1af455b8dab13ca26944ef8caf0d861b144b088270d42028c050809d25764afc1ae820f1b821b643c9848b0bbe2a9c60192c195461d74293894310394afe38c808100fe020c05d80e30c722a9c95ec649155d4aee55986e3157e1af455b8dab13ca269436186c50e32017411892ba881732c4205818f068d4aee55b89610d42028404e8081010609d4135875d0466094c55184e70e1a131c55592b9823a180a779c83f10762acc3718abf0d422aec27a87951b8120ee55986e3157e1cac3968ab7107621a238cc6e30e3242f271fc6b50d6e38fa4a0c0a30142017c72586df0dc2207238bc6e3157e028c050809d0e561cb440e852b0e2e2ada38cc719107e017c02e92af156e3bcc55192b90f8e1b0c36289610dc62afc559872d0f261974350882d13be27746578c6719ae1b542458d85155643344a052b98146027435c874f0dc2149c29685f31ea54abe02e805f0d7a1ad43e34ef38e321e4c3718abf01020174408885b10762adc398882d13be319c957884307da0fd47798a9ea55f1b8c2778719107e017402f87c71c96193c36286c3154e25846c292318bae177c06e861e90771af435a88e28e3348c441d87190e5619746c2864f154e175c2ef86e3157e2aac41689dd19ae27944d289df1962031c27788270d42020403f80830c3e052407480dd027e41f45f38ab7098e3514386882304660e2454d8399234548c638c8dcd8eba2a8a6c5c9650b553616040807f01061a0466dc645155d25062b384ef0126020403f8a150106193c32a8aa70932177c071894120fa453c02c483b8902017c41d84b30eba1c6241dc6df0e33028c050885710391b8e38c8ab30d6a1adc3a6883b0dc6336c050809d1b0920ee05180a10102020c40e886510011c66041808100fe220c02f8cdb0d924abc7a386c50d862584071907d0e3220ea441d231154d1c6638c86c919b61a84041805f0d7a1afc3a08abb09ea238c44185551b162b1c3e486d7132a30cc6a5884c8e33336c6e6861115461cbc38c8ab69b9b1cac3648cdb0146027402f92a50e322adc3978aa30c16373238cc72b0d92336c050809d0d7a1c64441c0a30142017402f88829b9b37342428526a56f1e0431b52b58cd2220241dc6c500ba0cc4364823119b6020441d8253106e3692957c6111c96177a66dd231154e175c05180a10102020c4328cdb15661ad435b86df0dc24aca66dc865158e219c5619231154e175c24085db00be1b242598759107a0e3c9578be71c72336a957c05f24622a9c2eb84810d9212cc3ac883d071e219456388671586176c05180a1010201740418e77255e336c4b086c50f8e)) (q (ReplayFast.packedGroup 6 0x219c3c987c7158628f454b83b504e64ab41299269105128f621a8bd514794ab6050809d04ea07ec1394de984ea09cc0fd823099e72a6c37187c9073220c44ee8c331762277c657882b086a21245298093142a37a455b86a30e5a1f543eb87cb157637fc3ae8aa319e62b0c6d08f131a22227c9378405080e356a679c07f0102020c54d8fe1155e07bc3d587890f1615449538cf30c714a9e03f805b254e006414e817aa54f020402e896102f20a7a7f0c6631a21384624184e69bff028c050881d0f5621a26f4c1ef0e8a1c841198ea323851b8e54d8de9157e0e6462186e29bd32a6c21a884f0eb62a6c21a80a1013a0204501890d12f23f845ea8a97076a09d4139821f04a637a45558dff1c222a9a5eac90d1202028404e83910612496495392ad04662a9c555826f17aa3a5a7f0c90d0eb610d4040807f01061974334866315562abc6a5907d07220c24953836f1fc22a9a956c0a1013a0e441849259179608cc54983b904e537fe6ff8a93072e3bec5e54e1192f21d6c04f809d0b6a4a9c4cb85e90bd62a5c54984bb01e630f41da8e6d06ca052a6f4c6c91bd2384444152a7921a2404050809d07220c2492c823304de09cc10783b91bc62a4a916c97924593846050809d0102017402f92810c0e3a5c259801d08fa17fc09e8e11107a08c43a4926584a609aa8dbc0bd105146566218f4e9caf07bc2538e56a083310c426501b88063e2618483409ecf16f43398d449de707bc4144e83803205ea72fc8511cb706c42f54df387320dca63fc44b18fd375e11992589b97080c1f54dc98b1a4102643ccd71866321a6beca53012610dc21c8b989aab10dc3eb884e9a9707bc31c8829063e396a67ec5511c9d2f9e0618e5b17170cac4b04a31886a2f2a38cc5510c6d1c5e39f8b8a8dc7347454d45638732372c1d18e5e83df1c6455387171566352c551849519fa1b8c55f805f254a28c46e48563156e1af455d81ef15861a845298093142a2f9c41a89df13ba32bc6198d8f0daa1e644318ac70ca221444268d5b086e10e49004be79462158c55b8be70dc62afc1cc8a9b1b960e8c0878a929a9728c46eb4cfd9aaa28c602f80830ac62adc35e86bf0aaa07bc5618a311a96368a518ca3115261c5c2b18ab70d7a3d1c67e8d7d156613d438c8aa70dc62afc350883113be32bc6f9901b15461ccc6014df38dc62afc38b8563156e1af47a38a31152633f441889dd19ae017c38c92a5154e028c04e8aab0c3216d47414d7d8ac62adc5f38719154e1b8c55f80f3022244645554cfd8ac62adc5f386e310762afa518c563156e017c38b8719254a1b8c095861d1afa18822b1c1ef1586368c38b8ab30dc62afc3968719154e33f441689e9110e279c65389df195e158c3508093142a19445188aa30c1a2a4c0ee83a30c9a37cc36a8c010ba221d409d8e85912e223c0244df38dc62afc67e856303de2b0c38b8ab30e5a1c64553882d13ba30cc4f389910ca228c4551860d15260e8c0ee89e9110e294c0498a150f26211c1f6846708da10dc21c82b51f1128c638b8ab30dc62afc3968719154e33f441689df195e07bc3508093142a300c6a7864d09ea0ae45184cfd9be6158c38b8ab30dc62afc39686f70e322a9c0f78ac30d42020403f8083105a277c4ee8caf1762375c5518dc31806353c24a85ff041e1e4c079884719fa045c54d8e8520fa0e54184836f086a368a742c1ef15861b8c55f8413153e0c442148e8499fb0fb43718abf0e322a9c38b8ab30e5a20b44f4888713be30fc2b181ef1586209c040807f01062a4c67e8a97082638fc54f838f1b7a2b1c3208681155d38fe1ae80b91d5133f61d09123019e33f26ebc7190e2e017c95280a3013a375a6f9c7170ac617ec38c80a300be4a9404e80830dee370c6ebc75d0a59370e24284e69aab07bc6aa8ac29ac31d7440e4d55a4ca368a535c20f04dd158e38b8ab30dc62afc3968719154e1a845298093142a2aac2da882d13be27944ee8caf187e34b44d28cd7182a35545518c031a9e12542638d450572174c383870d0bda158c0c782e314d5355604186f709da1c5c38c805f254a028c04e8d6089db12142764a3180b21d844e187a492df0ad423247198dc62afc38b8ab303de2b0c41386a101460274040807f0106017c38c848b0902392c4b785db018e355435e86c5156e258439680b901ba038c549907d074220bc4ef8caf19621b543c9884707da0d041858309153e2a6c518852b18162aac5bf8ac7089636c61c68261070d28c638b8ab30106020403f896f0bb61c642408d550d8a2584071907d0dc62afc35e8ab701ba2a4c1d0805d0462017c72580a1013a12ec2878a311d55355655d8d551556370c38b8ab30dc62afc02f87191c9625bc051809d0a56136c55b872d097636c44d289e51be536c638b8ab30dc62afc39681ef15861a846d84dc38e2e017c38c875d1c9535563718abf12de2dfc6e18ac692df017c38b87191c96122c3718abf156607bc56186a10a3e18143098aab1526375c27a8e310e5a2adc6aa883113be27746578c330db61e4c6d180a3014225ba718c82d17be1b626ebc6e3157e017c38b87191c96181455586131526147c2458ab30d42028c050808100fe020c35e8ab71b561cb44ef8caf0daa1b643c98dc3158e1a5433492a7155e4adc40e4dc383de370a518c23304dd) (ReplayFast.packedGroup 6 0x7bc3c488a11c5a2a5a450c3a31586020403f805d00b6020c198842508062edc54d8c07067e33fc3228a9f060e217c557863507c90186265916a80bf027c563800f188e344c56181dd03de024c040807f142a020c02f882900c241f410b8215073a100c67e86530caa2f044798e7312522404529846f17ce18e46c2865d12f22aac4508abf21be39dc5514cfd810201fc0418cda80c3077418f831d153e2a6c1fa839708524ac4421405f813e2b1c03087e303de020402e808300be1e4c3c587891cea2a5c67e8553003a29cc18f829e99fb07bc67e4e75813e2b1c6898ac310ca2afc367882d13d2221c1d1879f0f4207740498a150806195471c4e7388ce11b416b82fc9c73119c2368bc105ae46426e6d07d144b0e848fb4061957601845518d1315861e540078ab70d46027c5638865157e1cb451286d480c3344c5618abb0f2a1b24623800f156e1a8c39786d509160182689c09f1b45311e04f8ac710c637145614a258746122c3278aa721b22892529ca53012628541ce8403227e4af2512d24f1555003e0078aa30e96344c512800f1546027c563812b0d921fa46234d13813e2b1c5128aa710c2484a623c1ef0146027402f871f1992135430e84b70a5928960078aa3144a09246234a259b9a2afc0078aa31a2607bc54d8397144a38e44ee8bb11d460dc271cc397106137fe18483709b9b027c73a46dd861227d4486837080c3175c7a385de801f3734689809f158e04ac36481ef0142027404087e910ca2afc4318ac3074620d44ef89dd195e319c5d8874511c6333c71c8a9b001e01841078275077649a45e4406194a6024c50a86dd0dae0184421849310421aa420383711ab603d44354dcd813e2b1c3998dc790ca2afa689c23303de344c9114da58d5207a436b4d7d8e921c82689c09f0fd22b1a470c8e1047533fe213844b21562a7a623c1ef013e2dfc5634b8d89b646f25bfc7e919fd289607980fd18362aaa441c7d7109e0b8491e46e39bba39ca1b2c01b01d9027e371809f06ca2aac1d7886715861d6c6e3883c86cb220c551809f06ca1f2437180a30142027444983af156e1a8c39784c70eb6369440e8273041e1e4c1198d130dad220e2f1809f0dc6220c4498e769107220c04f45638c2a38f227ac6151a11027e55f84f5156e1cb441689e71322277466b8c3310920d943e487cb157637fc3eb87d50dc60d8c5298093013e2aac3348b7f0ac6289434f8b8d0256187c27785ab12c62eb444f4b8d813e2aac3348abf09ea2adc396882d13ce2644371836306ca1f543eb88490f921f2c55d8dff13ba335c5bf8563144a1a7c6198b8d175b10e46654b8d94a6024c451887d1172259c917906a944b294c04981dd03aa228c45c8dcd20d5158e396882d13ce26444ee8cd714a6024c84f81dd03aa2a4c45188b920d6131c55186130c9a2a9a04fcabf09ea2adc396882d13be32bc3518a250daa159c55f84f5156e1cb441689e9110e027c54983a303ba277c6578a25180221d41b287d70faa294c04985630cde212c03e846b11ee0bf22b1cabf09ea2adc396882d13d2221c04f8a93074607744ef8caf144a300443a89dd18660d943eb87d514a6024c50a8b8d0ac6356a5c6c4f5156e1a8c55f872d105a277c6578a250daa027c54983a313ce264465383650fae1f545298093171a2eb40ee869f031e47d25c6cabf09ea2adc396882d13ba30cc9574a25957e13d455b872d105a027c54981dd074627a444389dd18660d943eb87d50f96212452980930ad621a441f85250f4a26f42b1d2af113d149615a82bb08d9027e3718117013e1b8c08b8abf09ea2adc396882d13be32bc1b287d70faa1a8c0498a150c1a18245518aa710da353c51282b91fce35f204fc09f013a2e4a27ac3650f92212427a87d315761d146ff44f5971a2aac55f84f50ac61b8c1b287c90a4a20b44f4888713ba30cc5298093188e2144649865d0cde01f447b8fd715264aee0ee92b788d6119c15982fc9a470eb41c34a25892a20b44ee8c3313be30fc6578a53012628546918a250ba6207c4288c93180619bc959c2b92021348e371809f013a031c69150638cda418a957c66f255b10e44284b8d957e2dfc27ac6e306ca1f2429288490e8a2afc05180a1103a37fc3c98abb09ea1a946e0452583de1cac66743658dc607bc292872b171a2aac9568abf0e5a1ccc5bf8ab71546354c66782490c3a1f8439283650a1a177a956c6e311261b8c2928b8d156e1cbc5518e7711052e3639586c900ba4abc5c68abf075e36949568230971b1cac0f7872d0e662adc5c68aa2a55f1cac050809d255e2afc3968ab7074e34ea957c72b075620f43058aa30e5e224c55b523d8d461c22292c525188f10bc6238a9e9bf7198c4264c47a56e1b8a292d2af156e1a8c6238abf1bf62aac33488531406230448089791bba43f4384823315462124041807f0d2a2aac55b85251cee2a9a292caa30cd21b8c364808100fe020c2e4903301e61494604861720fa2a4c1ce923c9bf7311c55f92af156e1a8c37183630bc637ec4278a0314123774443870904664acc95bc1ef1ccd4ace424808100fe2a7c22d90ad152e452e18e914aa55f1b8c4498c47157d33ce3ca86a51b2a1b5c5eac3ed041e0d6251ec1ef1c9d1b8e54d86c903de028c050809d0102017402f86e30f9233cc55f875b103a))) (q (q (ReplayFast.packedGroup 6 0x2acc050809d045a1d5c13a40a3801e2acc4b08aa30eae0d445558961154607bc051809d147a149c2698e4e86a3003c5598961154607bc6948889154e12b477986f106a2177a444cd2911122afc4b08aa3014602742da883113ba335c51e85270976352c2f44a3d801e2acc4b08a3d1545016e02d879312c22a8c0078ab303de1bb432784ad154d28f62508a3c9527309c37749b388062b1a4b0cc2703de003c5598961157e1d34377820f153e2b0c02d8a93140624044208a97153626cc563c3911bed2a5e0078ab31b222a7c561864f1cae2a9a549c961157e309c4328ac70142028c0078ab30e9a20743e481ef1c462a4a4d9c889152d258654f882b12c234d44344961984e003c55980a301424aac4d98aab1b4607bc2778d91105a277c4148307184e003c559808100fe020c3f48e050fc633ec6b88937100e215c37786030c6e07fc0608aaf12c216dc2538aa69b472a7c70149b3953e20ac4348d35105a27944d2800f1566028461380a313664aaa4aec95d173134d661380a301421cac3988d3510392a7e6d18867157e309c6c881ef010201fc0418e51105a27746198e75108e104c54f8f4f1c46197433187c9155e18dc31c8d7108fe4a9c3c54e75801e2acc040807f010641f43a8800f1566219c55f8e51105a277c6588c2703de1bbc1078d631cea2a7a73bc885067d39d60f78e67108e2a6c1f68bb69ca3003c5598867157e309c0f780a30142020403f80830e561bbc40e820f0f92458483e839f1062277c4ee8cb11866358c549c84f153e10d45494e33865620a2700c6551f51371606483429b670edc41e4d919a5235be0078ab303de309c3764d4b810201fc041865d0cbe352c5574d59864a112c1c24d578cd2354e2f78d499826332a694c00f0ea22aca66ec31d022e0ea41c44c4b803203b2613c00f15661e4c3dc805b15852a4e7338a9a8697006c0bd405b80b6371209ec3fb14a9016e0078ab306962afc02d813d0bbe129c6138a930106020403f888920fa1d540f780a1013a20a472b8a9b0726312c4b08253065a09bc54f820f180e33745d14c4b801e2acc050809d04420814137405b86962afc613888903de016c8db80ec984f003c5598c198eaa371a5f9c403172310d40968d109113003c5598755014202746b7434b8696020c040807f111236ca41dc66d19ed0d2e0078ab306962e44110896101ba20ec5f94b9197220e3c5f9cd570106020403f88891a252f9e28086971a892e460078ab3014202743a88274971703a455bc3b306b9222651e834b827a003c55981ef01420274040805b0036007425388890bae177c30480ed045a20a4729834b24c922260078ab3094e20ac0f785d70bbe222411680e90de21d5c30f4889801e2acc25385df0bae006c09e8ab7010201fc02d808320fa03b43098aa30e623524416413d801e2acc60c813d0036129c712888917162afc041808100fe003c5598e2520fa07bc39f86f1041e175c2ef861f018e354c6258a9a9717016c2eb85df112718240764889a5022fca09ec13d1832003c559873f03de020c44484e50fd21c7a444c88912c207bc5c58893157d2e2e8db8e96912704f444982491536380441889df18ce07bc5d18e509127003c559873f03de34a2444c00f15661cfc050809d04424a8a197c4e5172104f6563800f15661cfc040807f01063bcc6c8907d1716006c00e813d153e0cbc6e688931aa627d455f8a93193e353209ec00f15662b1c7798083010201fc6c8907d0e7e0c9454d8be713ea222464f813d1ab22afa5f3c083010201fc6894889911227ba5c5cc2717ce2a6c7198a9f065a2e2a719c08100fe020c6e6843b13de19146198aaf218621426c8c00f156636442538e249adf08b46b74dcd87f6210a625c39518952fce0078ab3010637342ef84a712c213945f94dcd801e2acc02d8dcd0c2a175471280ec9b9b003c559873f00b6432c61e83b901d9371e30a91a49833003c559808100fe020c7198c19095a2afc3098e251b673734549413d8cba19a45558e970c0e20f409e8bfe9b5f10d492c4cfd840a20a204fc5e7132d003e04f8ac710ca003a623c4831eb12aee0798a48942b104c42348e3a3e61032007c09f158e218c00740938c26176a007c00f1526024c0f78ac3188e1e5455d8cfd14ee201c40886c90eba43ac3278aa7081703a42ef40939586020403f808320fa33f46238abf073e100c205875d15461b4c471883513d2221c4f28d2d0f3e1e840078093142a195444d8bc111ee22347398047205d102e4718abf106a277c658879f0f42003c0498a1508160cfc1a3887b061e193c6c2c8b301a9344e5d1907c99ff0a743c54cfd988e027c56380a301421e4c3ca8ef11039311e55f88e3105a277c6338843157e238c41689df18ce467454f8403152e0c7c77948e3957e003c549809f158e1b24395872d0e66218c55b8aa31586354c4718e6d1536136c5558db30c263712529c241070922862148dae80bf0ecc30980e91e4901766578cb122b1003e02e8bcd13ca003c55b809f158e36ac6e3405d801e2adc351809f158e07bc040805d1a262b0c02f8865157e1cb44168dc113be27a43c987951962221c55d87e30f161e244508a9714a629fc14f4a53813e2b1c6898ac300be003c55b86a310ca2afc396882d13be32c44f488871b821e5455d87e30f26) (ReplayFast.packedGroup 6 0x119a9b6c4e31d6e111c2248712a6d34da49b647178d6a1c5a9bac9e713221a7a9b9c4e10e514dc660d936f823a4d329b6c1cb0b420bdc9b5c013002e27429b4c5a103960bdc00a53678fd61fb4779536591b6225a9b1c55125914d8618e83a71d814d7e27084e30026010a798c24f0d8200543fe8f30a6bb005c0098015003d1c4e97981ef0e26180a9adc2512032180a9acc86316dd4d5e3f887ef226d4d563fc885ea6a70c741d38e74a6a312bc2eb534f96562ccc6ca8b2ea69b1b0435f803ea6971d2c39353498b2613929a3c25108a20e129a2c7fd0ffe3bca9a1c2c908454d067bd8602a67f326441a533d8896217a99dc7e7040b0c0c40e41ff840a07fc137533986460c844e853378e5a0e5441953358f1a1e24105829ea4031f4c9004d6f8f961aac6b751f98b6a47e44165333882628541ad80e519594cc640c8811059d463e74b9281033a15dc03548df8c7218dc0b8854900d508f62019233067e35d411e88df0435423e21a87030d5a463a0c5c403125227d4501921b08ce2e8c15a926d0316423a997c465265b32ec19f532b8c0e17ea78dc4151e354ca63af86111bd5003e1d3831d001d4c9e1d1839915954c961d18adaa6470904020518f88060e44184884f140628045048901121a319c443836d06de2e8c6ba8341246a063c2b5918ea6430b04151531f88a2499298ec2210de122063e588811b4d4c6e3908fb50e490a6614c8014a6331c843a584e4a62f31ec62e531593be32c46b153138e521c8439e84e4a623211c987c417261b1054035530b90c62d422f0c48b0bc14c262258d5910be0e341d68a6e9a83213c6498d4080bf2bc459e8ad900be2cb24b7c2bb12dd4c1e5009305922e3afa981c7e50fce004a947c0dd0125003e007928ea52f003c94b5293801e4a4a006c00f001944de007913698db003c6365019801e40627b2c00f1ec93d7e0078f5e9d8b003c7624f5d801e3d7200ac00f0029004e0078012802f003c00b4f7b801e3dea673c00f19cd3ade0078eb69e3b003c78e4e89801e3a22656c00f19592fe60078bf8809b003c0264be9801e2fa2035c00f00d52f160078bc48f6f003c3db53018b6a4bfe8ef8830a5fb16e42dd8b9ca5f71cb410b8c0105760cfa97cc7430fd64bde26c8726a5eb2d749248b7ca5e7003c03f8013002e00540218726a5e31a8c39686d49bb30eb46ec52ef8f561e320acc89702b2228a6b2c6a51ac94bb61648230a5d70eb47e352e9873a44fa973c6b90d76274a972c2cb06bd41c6007801720e13a5600786850d0e3a52971c5770bbd4a46007822d25214b864108370a5bf10d41b75295801e4a5296ec2cd05960d8296dc00f0f6e1e2a96cc00f00d6151431b52d7801e00343dc8ec69c87003c1c487251c861c8296ac59b0c6d4b4e05c81209e3f072c78f52d1898a169c28352cf9b22225a966c8532597377c91e52c98f1e1e24178829ea58f003c00a8013002e25aa95fc789257e1e32962c42907323862961c8af116d4afe36292bd85de0a7a723ce470bdd428e41381c921454ac62cb84830aa54a9e00e854d05414a8e08e838c9ec708847b15299865a0cac4c952798116023c27292698036048a932c7ff10bd3d1e0e08f46a4c71a8c6a7524f839647d2917c7390e41484e39984950a0147d60e18638a3e705c41f450f385f643ca8dec4d70bf546463e58af29c371d7470d517387462b22686c5b51a19456657a839915c5237e46f88d8a2ab08dc10c5153a2ca239c6ad5147823602128a2c591210144b621d831106e9448e0868084a197388c68b919ca187090c1384fb1892a3ec284ac2510e41416e49b8a0110a940be6ad88e7050d341e26387cb1a0d40ae8ce8d171e9d40a67a78ae49feb1a947a14fdb898e3ec63978d069ec32b941888ae29b330e446cc4f5b838e11527a3c0bf02f53d165718ac915ca3c961cb842920fd3bce0078013226d3bc617787909cf3108431b4e75848a0e12734c0cf073a3672693c1e103c606646934e57833a1092412c5b51b9e209426584c912223862728c00f002a005c00989d49c9f14a42958573096d39268468ade9c87071c5f44e1b809609ca17ac2f500ff003c03f4e11801e1a2c7bd8015002649d4020803f071938160ab83ea9c070e848914a31872e28c26a5c73b1a9537de3b08f449b7f0e4c73c4db78f32386a52bc32914ad368e007819500d536464109262892f009c24b4d81807645ca6b7c7311c91352e84a902a9a6b28fc7ed4d298f7644b22c1c4750b0534962d08f5a997b1aac6db4c278fda49e2606c03b22892b0e3608f60957f1b1494c4ab388e6454a555c32522a92a9e157905a95471ae47d84a9f85da40a254dc5971c211b863708e42952f07f46064a93817e451a4b0c00f002a004c00b8980911334940f7402f817e00ba0f7c00f0026005c00a8a38813b09245b6408381ba0312040c00f197901fe00a8ff480b72d0c5be903316a1003e4b08aa3001e2acc3ab805b158636fc54988890106020403f809d20fa07bc5e389df1962358c7344a9383de003c559820f1525222602d8ac30106020403f809d20fa003c55981ef15360e441848889157e20c44ef8cb11ade2a4c041808100fe027483e800f1566083c3758e76947b436c1a1488980b636021a8c3b113d5028e6588e7c814312b42ef409d81460e3c4b08aa3001e)) (q (ReplayFast.packedGroup 6 0x115c1798c40a8a30f2c84b8dbca89f34842ed92d301c64df42ff544d863a0d72a25d44b0c7546468c88af09a0f2d3c5b687951a0d512ea1885daa88719fc00b80131ead3fd6a0188511406266464f8ff49e7b32249278f3d08b6510c047869510d23a5ca1893baa887023c6b894430c75512623e84e4a88f02fc09154439912022ca1885db1e7a510aa22cb750f962dbaa21c83710d13cf642d8f3ca8370ecc1ad4f3d99124eec0e194310c6e15bc23f941509653226644842128363cf2a1ecf5714f53cf65f08c89287a3cf42108759096a120431e943587ba20a279ecf3d084e122c39594351cf15106416943f97be37da79ec4212832122c3958ba9002e004c72884b5139225f43ca8f3d179a2794416875f20e150f6644842117c218f40bc83dd287350e4043543b873e0e445855439890220a2a0ec39915fd322621094191912116c210941917522934a0e54378386116a526c0170026293425b54358cba500c4288a03193e20b4a19cb412853193c5bc53f9869a211a644c08b084218f4a14863710b64fe428f808f19121a542ff8f47032e211aa14c4210c7a50a431b543181764ff2a14c08b27f21d64a0fc85b10d1505e5a2940b8c9e2df29fcc4b50972006c52653f380ce01a42114c898a1e11f425a4be197c2493c00a941727e6502c64453f38d761ba4a144c898eb632228dcc8431e93100c5774ce384460b3a644d41727f24eec1e9884717c235c431b865d249e0054223844d084e122c395943119c632247a483b324fd3d26395848b19c619747a48b7d161a21441cc8e2e9e93122c671865d27e62be45878f4d237132267a48c8916f93d269939423283e27746428f48a863505ca17c32b27b932266449422a82f2f8492780150ea2505aa15c5f309c9505ea0593f90116505c28f8019285550b64fb919ca857176c9fe93baa82f022c00e80190966019c0bd93baa8171b14a1053f997c20074a0b93f90d761ba4a14801502ee072c31d8d710a92502aa14c32b05e6509e14b820ca84b11342278014a8474c9c417541b908e0f4c31e5417a8361d5ca0b542185ee0bbc3c55417803a12dc210941900ce505a671cce316f5507e4ca8bcd18662794428882f16f5507642d863aa837007425880670ade505ca0cc1cb038618eaa0bc01902f618f2a04c08d011e116a9fec19502f52f860468be1011e4ff422d4da996a62dc46d48b34a7fb4ff45f0808f011a00643428637230e15040bd81952812505628f85daa8270c2c60b5409803a12cc35d9409105133f667e8728a8130c9c22a53fd803a50249fe8541281500b6016882c8e131aac384541196362bc48558ad8a81f2cfc3558b3ca7fb2f84047808d27fa116aa06cb150b6a2c4a9fed40917c2023400e801927fa05ec033940b8eae12c2a04cbe1011e023400e8019096e1084033817b27fa116aa03c64f16754ff6342863a97c30cac5f0875b27f950165018850a7ff2d8c5a48b611656131c65e53fda30e0f4c42393fd0b322afc395848b27fe500c32e842710a2280c4cc8c9f108e1cac2458abf1feb20b45b98b651fea2de29fec01d27fa18da671cb7316ca2db45bc814119c637daa01cb7b16fa20b45ef8f48a7eb4f949fa94011c6241968328b72a8032d8c3e58b60a7ff00745d493fd8a824fee3ae84b2a7f300749fbc75d09694fd64278a031332327c36c882d16c94fce4288a031332327c4168b731bee2d929f8c3b514bd4fbe1da8358a7db2df43348b50a7d719a45a453e98cd22d2a9f3c75f09694f967478b630d562d829f1cb7d16ea22045b753e18cd22d3a9efcc7b10a14f763608828a7b70d641af83b301dd4f663528e30a7af242c4ef882d16162b746df8b4ea7ab105c03553d38ae612c29e8c99f01a54f3e5ce836ca79b01ac2a48f5ca7970c7c3c587ad1e3a47ce94a91f2a793071c0e083eaa78f070405f8128a78b1cb491e8c2f105d4f0e35a85ff0bfa4f062ce8dc2a77f1f3c384536b802a4daa8e3c31f238d4ef62098b22813f25dc485809ea777461c6b8863ca7734ce41af4c498bbe031c62450c3843e430a9dbc75125214ed63f9885ea767209c1ae53b18d6a1cfc38f53af84422fda871c5fb0bfa138c08a8ef29243076c0ee90e2888b248422253ad81d248a2917c1110c053e8e35a922e82b7056c7d1534b89b64d2a9d5c19702fd4e9e34593a6a4fb1d0c93e53a98d821afc4eb53a78d1201fa9d2c329064e0d22798c1c5064a0fac78f82c105413846798868b0d12216c42b8a1d1c22209c0f74a1d8d161a249bd8251143a209c193937d0e512876128838d143a17e4561537b8652004c12892a29e633cc400c92b926f61144229935ea6f74ae4194885f0e3a4a8a798cf3110be4dec75e937d0c054e8e020838c9e63114422988591e624d7c9d180890d7e4e141c18728a74744dc38953a187f63734886d10d07954e7e1938084a73b05dc4b0539b87d60bb41c651bd8c0a46f29ccc8f71ce54e5e0ee84031ce54e56122838ca7270854435539188a2114c00b538f848a0e2a9c6c5df027e175a9c5c74b09aa2e9a9c4c3ad27054e1e3a592f6a6f34ae43459378a70b005c26e9340a5ef1ff497b538388a64e06089838aa4471fa4911537f8aa21e229bec4e100854dee08f9344a6f34ae43448012943b28741c692a3268a4d349b9803e943b114c50e53778806) (q (ReplayFast.packedGroup 6 0x53a62da83111c3d515ea2b8afaa9cf02e401f54e5874e4e3aa71c78905e21e3aa70cb19174a2c12a6fcb0515de0e541a054dd96a22d0c57b8c7715bd536e10e820ca36b07848da54d98ff60a3c3c5544782ea02129cfc329273d3cae9da86bd1e561a1c42b8a450f160bb40f75137a26e09141c2838d075a511aa6ac85f260712dc31b507584520d6225bc59b1ae112d6061872b096e41d443193fb0eba019c034856f096a529431e94c32142211c32e81571e9602fc2ed83ed1d5e4c0ca5993350f1a023c13b86950c125354a6b8b1f159a2bec416932703ba10d490a54d7885e3d3c7f483cca9ab2c8c5bd8b0f105a0c4421489df122e0f1aa69c43515f553467f483c8a99f0fec1e754cd8bfe02e47ab54cb8d8a0a643c554a182d605d4a50806aa0eb41d443454c98bfe20a408e86c5007d530e31b94b70c7952e654f838ca943400c04251e3a8620d7a83ac75d018612dca5c87e309161cac87684b3096a52943c4878d0c7a478c03380690cba1a04350882704ee2a7c0ab8f4b1e8e50c4052838d0bb6187c9f9941b1d3252845238a85157a2c7c5988b0b16da2d3c57a84c7085250eca618dcf123216fc486894f20ea3862a50c82d13be27944ee8caf1962245c6968cd722565282a63cd45163553165a88b6f1a8a2ccaa50ce9929862bec1cc94a0a9870f3c1e883f5298310a458654a19d32289c5328b1916222c545908afb15ca2c6ca5092fb21be52fe11b8f6190d643e274cce991ec152e63a186bd21da29daa5acb4d293e332a5f0c43b15fd12de7c094b50a3e52e425b84210c7a019c5f08f4aa97b3d3ca5dcfbf1b7952e69dd85db296f0714a1854b59f0243b4259863d00ce3d2c3a28deea9670e9ca3b825b071552c62f3870ca95f09441c65137802644dc03f838ca95b0e64a1d8ae2a9572c145848f6b1da53e0631b8f81084152a62178b18a94f10bc58d54a5a1da18daa51c42f1641527e2178b1ca86b1a143439434a0a7004c0bd4f818c6e3e040468d709e874f5c7a19053125227d47a2943b293e528658f8b1916222c5458d84c71d554f5e5b38b3316de2de45a884c7264e3aaa7a1cf4320a7327c41690529e8724644948f4528264f5c58c8b1d195e3d0aa4fcdcd08523daaa4ecb2115ee42ac56f5493a656524c2ff549b85de0ba41675499960a0e545775497852a1e3a9fdc75127f552563348b4ca92719fc77954919052523e196832b1ead40368068b48a91b05049f4548b92fa38c44e9548996a22bdc5868dbf15bd521e3f1878aa90b1a042fd52a5863e4a92a41c1c71de552066d68b14a8ff20a453f8323010951f65a185b516a151e659f9479168951ee174826aa8f3050459e5477874e5132a3acb1501fa2b32a39c3a9289951c60e381c3010a0ca4062546b87de3bfaa1ace511d2a041e00b8015002627244be8795020e3b4a95ecdef02f543ae193832901112f863a18dee949b0c4498040c3884e1cac5f080c3149a43ac36f9421286a129c927947128d651a404492bca8e351ac42e878b28db0f6c414546b8c720f746725435818643ac36f9421149a2f84213872b28da50d40e5946928e21d4c250946aa8e350d40e58a4d018643ac36f942128da2f84213872b28ba4afc2d08017257b1d3495e546da1d61b7c52680c3286a21743c583db19c950d687586370eae5172952d29506bd43aea3892a5249e2934a36943528d2030c5f084270e5651cc24f875913a2022432e90eaa8e7493ca34865d084e43b495f863d0f9216849b483df002e1e3c4df92bd0d421af44b088551406377467a945526b951c642d946ca86b293406182f7286a4afaa36c637286b1d748765415873220ba952ca4d01862f842138421283244bc31b92a5257e21742d080170cba1cac25a875928d94afe3c683df0c794a9617b8b95010d2936526924f01861b7ca1092a508b54af6009946aa54b493c0618a4d0dbe2f8442d94210c7234940bd8065257a1e2c42c845a9a4b3cd40094a4d9a4a493c526845aa1d74f7c8384a4d97c2030c526924f10b63e0631b863921da50c4a0a4d2597c2030c526924f011e0bdc6448b9521d6021c28f850f0bb650c405c86391816216c34a4a4d884250646448a4d0c6e34942d092a500d24afa526c421149a18f2644c2f71f024afa061cc8901861b7ca1a93baa8d7274432e946aa8df377c0a0546d93a64f7c4e8546b90a231ec4e95469802616648975467979e514c31b423da46a08f26fac3231be9519618593a0a8c7180c2fd860f152551762b7847f0961030ea1c8c890dbe030c22b845b011e35c4a2e88470c7a065c85a817aa8c32c7c57a830b0795517e07180e1083e0b3c035545d99121d340618868a8b70c7471f8388a8b32dec5b98b31169e2db40a084c71bbe32f282cd0591435030e42d80c2a8af503458a8997159950e60468d71283137561858dd49feb1aac7c88140983f307c5134f3d811e1152061cc890dbe2f8441486390c6e030ca294c8999123cf45f093bb02f2514c31b83d3108e0f74927848b0e563fd4a2b943908b9515e31b872b089a2ea400b8e51139225f435287950daa2f344f288290d8e20b43a48e949feb112c7fa8829090229eca2ac6071ead3fd632e842709163fd2a29cd7108fe022279ecc89249e3cf442393bb2862065c2ed817b1e8e147c00d90ed096618dc757885b08b6) (ReplayFast.packedGroup 6 0x1b7e42384a3261912765798b3f1cd22b6a17fc4b508fe18f40b88481254221a434090a10d0a005c06187450dbe1974240848b0e564f9417f9553041e55bc24e943f16f22d445a1882d0b6a277466b94c4a87f5544a1f95718c9e2d02a1fc82d287e556aab7c06b051a0c0437482ce85ff1fc424084a300d60bfca2c86e987ae20a236fc4a500d60a343748301059e0f5c36f55699a222c12ab1c24505f137f6a008dfcaab72cbc5d78b3f16d62d34aacc5b51a895166146948b059d50d66888b0ca7f7344458452a1a14248eca7180169cd7082c4144e5d87c21e3a683ccd72ac5147e735878e896b1d6c25a8d070a3e4fec2b7863d07b2201c3c649a3904e18d472e451f8ea24a8432e8d070e8a12d428f80c309161cac76f93fb0eba019c034856f225e42844e98993008200fc491895f010e26044df897d0112556441789e513ba34b46198cd71346209c1c689d71a222744340935d098e3aec86f8eab0a02169c5ed49a3aa8e4f344d1936a9dbf0cac76f4f2b86563caaa01c687065a05e490e9468a54318dc2b793fa9a0f1d14a1a955b03ce1d449f284b50a3e030c245872b2ad219747f7863d2142341c41f875d27f6156c42383ed07b2201c40c952f002a15ec33f94032ade2a1455e8b7316da516421b8439086a4a84440556fa7ca20b44ef89e513ba27a46578d2d134a30cc642888722564ffc71886d5057221344aed19105ca55b43e58a810f4a10e44ae556d94fa0e7c21c889f1a6a23c4ab5c1db1ce5500e5bd9511280554be11f82f8a80720bc4f4888713ba335c4f289a5166a2dc45468a4f158a197434a8b531b5215ec75d90df1a8a2f6c91980b311c1341e25a95691fde428432e8745286a556c19581e70ea2030c245872b0eba55b41f18297002a19fca01952f1a0e20b4ab7956a9a0f2dcc5988d0716c955be9f2882d13be279465789a527fe210436a556da7f601a428f84b52ad23fbcab2863caad7277c4f289dd18ce34b44d28cd7108644ac9ff87950f422a045b58a43169a2cbc75d90df1a8a43e4059886aaad350d425a955b0656030cab0829107c6105443455098b6a3ee2a1ac4b52ab61d4428f80c30e5655a4431950902e20cac24594350fe20a5c1f1842506020be41038828aad3030ca6a556796e62de4aa68b64aab71d1425a851f01861caca33865d1fde44bc4e9899313022724aac955b096a1d44a338fef225e021c245872b10c650d2ab2c1710849558e6a2881f0e19558631b86390ade557e0b8806aaabb10d4584555b9f9a2742aacc03f00820e3c1ca838b13ad555e0bb83eaaa970cb44145535973244ce2e09132a84f0cac3609426a9670a44106548b84b60be2a27c435160d51065968d7315f94fde0ee8ad89e570a741f5451f8eb612d450a93f7063e030c2458f2b0a3e1754a2090ed0966529431e912f00d2513c5e49535007e021c4ea82a129660f8c1f68f70a89f197418f872b289e4f94aa5820f043e522aaa5cab70c3e1a04434544f863e2afc4e98043007e25f44c086a31c62083c1af835d156e0f641c7861f0f1a30b43e48fcb13a15106374943d895e4a92795d3f70bb603ac06184b5142a50f4aa5872b01c65104a5290ed2142122c9b0953513a6010c04389d50112513c34a8f2b020d54d618f93dca8830c7c24584a9252a01ac1f18c9105220a54146817713a627540448106a87b4fdc2ed80e301d6348425a8a15063e030c245872b0ea251042b784a9214218dc32e955713a625f44ea8987130236ac4ef8caf1bee2724a1e89810112021c4df80412a6a1f8c9ae8ebb01fa4c244eb5557896a4fdc395848b0186285469085db01d6038c3a894410ade12a402690a12aae2ea44345441863e4a5403583e305220a544e9944112f9509e1219426aaaf0c7c10f8015052e08fc18183e306a609aaa97cb7916fa2dbc5a88b75166620b4355952eaaab193c59f554d9bee2e5c6ca53f7aa9a4fdaaa9d5511c6250caaa8d40716cd51064e4944113a9553e21a8b0aa84f509c00a554d896a552e18f86deaa932c2c21a9458aa8f1f8c9e65545a0662d2aa8cd51902452a1e0478a86aa87530c2ed554184a20e12a9fca031e7d4f9ea6193bb1ae220de04694308dbf1b7c41444b5896a4f9ca9f954121da530c41b85daaa831d7c25a53e7896a4f9ca9fc755096954f6a9c8b3caa7753dc5a855398c9e2dbaa9bcc131a8954d6a428ed70b3e139aa99c3f508062b92a98c1131de52f9e41689dd19ae27946968b532046131c5f353a5a74a20a2a8ecba52a3a2132a97c7cb185e33d2a96c42f162154ae4289527aa4e527aa94c07f1de60e2aa93c7cb294d54962ce84e6aa4702fc01f5021a0422c8aa90cb1f085e5162a8fcb210c9e2c4aa8cc1c92a3154763348b00aa374f845bd5519838218ea811d023168952067119480aa2f039c2ed523b8a9e48eaa8ac42f2a2719a458a5511873e2be2a87d2c71e9e4daaa86c31d074e0d62a85c1971cb1542631c863d0d0a35c2a83c3cf079206b40b15505809a0eec13555039696265c56c4289879e0f2c16e8288aa03307450f54ff95fa351458344b58ea212d2a7ecb3d166e351459254fb80ca05bc043829ea9f3033c01654f78c9e2cdaa7ad365043153ce2148afea9e3063c01654ef86222c2aa76c311126d2b0e0f78ac314714486890882ea9d720a46d886c529cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6431c86370a922a6c40394a12996274c05f860289a31d44434872b09a220b44ef89170cba573458c87ab0c6e1524af08aef295258aa780c3ef073e1192268c65d09a21eac06186390c6e211c38c85df0a92201c6d194a1082a50c2268c72b0eba1eac06184d127d21cac3ae8f00a2072c541858aeaa10f19a45934f01905a277c6578ce10d46277461989e5134a34b432e87ab0c6e57f4b168549109e1c1c91e85072aa65784aee82e115d621b460682171fcd134632e87ab09a218e431b85d70bbe152430495e12135134632e882d13ca34b42f187ab256629f451f8b2d167a12543368f01103e1a9c01686970c6e484c2a484d12bc225148818af09e0319bc336865d1e022c6c51f8a7d156a20b44ee8c3313be32bc3d5886d1a9e0ae4b17884f1fce421ab17ca7d156a19743b087c91096350416887190c7218dc2a4854f29422582959c65d0d4620b44f289a52b9e277c6578ce113ba30cc696962d2bfa213c383923d036a0b84aee8589256557f632e86370a921eacaf0882d2c5a1a8cafe89e5134a573c4ef8caf19c234b448b884b0b1a1f5c337962f256712544368d4f22564acab17c63902ae2c4c6ea8ae8ac5b197435195fd13ca2694ae789df122e27743d58aa1162219b433786370a925784573830b11f658ac425843d0e0e21f44a485e4ac5718e4b14c1571ba957f63d595ff11be105418282952c0e57f432b89d894a70c9c529537f9d8a4dfc4e98f1d0aa245bab13c427071558362a4960cac4b43e421c889e8a0f026c04a8aa9098e141ab11c4c71ed958867a78b1eac3f091403f561d8676174ab0dc82d13ba30cca538850ac3331ec58c56179e9e2c4a63dcc7b1e9d2e5e6db8b97229d58567a390f4ac27201c3c555fb8612316aac6c7af2bf53806336866f0caa38046ad958d109d58464ef89e513ba32bc4da89a51866369c65e814105c2162460684c1036a228c4748957184a35dc0f8823b087645943cc82ab0dad583e2078229063e0d62b06c8170af14f6e5e78065063e103c11493daac1702242aa5609a29e356aa65c6c52476532c00a5363803a1b0c9b154cb8fce532a4a1c6c30aa212244a18f5cac0f087414982ceac0b0c8c05d835ea4c72d9c5b78b3324c62d0ab01c549157d580632789d8abff1b0c2a8923b239255da8f9c31f23e601aaafec2cf0cae083c10e886d137d57ee2078305052a08a416755f982ee18e29bfcec513a61b0c9bf55f782f20cb45e78c7307d61a0c14d80129d8b1b141958ec49b1301645e089671b1157d63ea84cb0e0d36265cc85ab1b1157ce7df8f4eabe311242239070a73b0c7c94a939cabdf1eb42a495ed8b6212a42bc55eb812e026423553fd8c721c64add85df29424ff2af4d30f2bcf1eac42355e58afa1c1aaf1c5b10af14f569ce8f1b27a957860068846abaf258c2d5539d87ca0f8c0b895d69e031eac46f8295082a2eec32b89810d8a0cac91d8f01273a0fa2aefc96f0dad5776213842f086a2c4c57f83251e36237a4f9c6c313e5576e336866f173219545e055d98ad61b52aebc29500d557563c986d6aba727a4443840723ad5746657879f0ace4bc2ae7c03b00721c32ae6c7ab11be0a5420a8bbb0cae25f4362832b1dbe48ec8e483e903860052ae5c5490af127f6395848b13fa030a7fecbc111c63ff45cc55c9884e529c64181712b8f32b450a4cf3995e319c67945e58b12179423b84ccab8b10042335593936a564c5f755c395e21c2c5b055c19022030a007c00f27e65432adfcb1b0f962c72adec6210bf556ee07185deab73424416487b10d6e089c0068549259156de7118b12aadf388cab755b5937228125c3c613170d56ce087803eab6303941b045178c06145c2fe55af95ce0e5457e55ad9c4e275aad5c0eb0bbd56a61fd830b0791569e20191208dcf1b9c06155a5a402356aad1c15728c1553eaa78b7aab433aec8008b3cab3b5674599559f8aaa44baacec64f164951a6a348bceab17562c5d4559b9666131c5a854958892111c00a4fcd93923f344c04c85986632149f481412929566619583eb05f205dc00a4657865a195aacbcc9f1c0d565631c863702e2151403555938a5e18da838c01320e1385e2da8e16a5170c9494551c98fce4722780d4211e0143d654d86029507005c7798a828813102487a5591aaaa2dd2ac7c5d70bbe03a430f558d8fae227aac3d2b92b0d562e2a58088ab13152c00b5587aafa180aac2cc9107d20bbc1505583990e34d2ac0cab91502290c0c58b74aaff0b24212557d8d721aec01f557b986a0502abccb6d197a2dcaabbc01702ee18faabac40315e955ce2179020aadf2c745918b1b1ae62beaaa9c6a319e95306a608b20aa571f8c5ca54938d561c329fcc043007e1802723cdf9098e391a8f1c6151a41402e30394929e970c9489b4f438c9e2bfa061c75b018512d64d2900a818712d423f80c30c6d21c61d3835a85ff0d348f140c3896a11fc00d82ff018618f485093f8897330cc66b86e9166a2d4c5b890231a89098e57f887115a1030e4348685096a11fc85080170d02007424092a105fe006c31e8f4b00ca0a940c98067069a530c06187510eba1fc40ab848b0e5612e42e4874506064f9417c823304b60984131824506c24f1c0a5861f1e8550fe2148b18a61b31ec374d52b10990bfe17f84b5090211fc31e86e9108d) (ReplayFast.packedGroup 6 0x194c3e781eb205d25765e7871913a20a741958edf07d2070c0b888099e3a532a2e7c0832b2e2dea27cc32b07d1134617783e486cf0c2c47d42db8b6a2bfa099ccaf1962173c49b40838ea21cac3ae886901064f942688b6d16622dcc3e582db1012197477188811406281c50488c11bba2644443957919ea2d3c4a18b1f2b8208cc32e85d70bbe17d430480c715ba0774856869f15ea13e4620813b02660d9c58549439022030c4238a150bae177c20b860901da224e6e8954a901321a416d808309a21d743a8872b0c7218dc8768a9b1022177c0ca88092a4222367a38602901318e42ef80bb108e175c31b8a1502ee105498783d3213656542a08609271a05244e990712a9208fc1c542db810613445b98b6d0f961d74598875116ca2af45428a4727ca1cac3118b41092a0b6c32e8ee3110239845018a01133237744da8d8f18063b4cabc81e90f321304404888d163d202655e8a47077a19446ad88e712aa179216dc72b0ea21d7404184d116622d945a0849516e62db455e8a85148e4f9416d8b1f1012280c50089991bba363c6018ed32af2369c0f487990982223655f82192366236481e8936901328a458f42db8e561d443ae8869010613445988b65168212545b98b6d0f962af452393e5077a0b6c7718881140628044cc89b51b1e3b4c3cc86370a5e19448a987768b13239c8b242db96822cc45b2849516e62db43e58abd150a291c9f2951b0cda19bc31c863702e214bc54d8cad142a2bd42c4814127ea280c50082171bba26d46d387771fce0b6c5cc4589884e553c19292eb2b7913463a8808310d21cac268865d1bfa1cac2c4865d2619162632e93e5107e1d7439588091022030c50a88470bbe0fb498780c70ab620b44ef89dd13ce27a46578c331322221c2c48f9f111a2dac5788db710a2213421b87d12ad9223641689e713223e7c4f4888713ba30cc4f289a513be32c46578ee319c2573c579839f189206ec8c9830f10a2213467b8439086e25745cc90f725e120269f2882d0cba277c4ee8caf186616244048b6b11262cf2404c65d13ba30cc2c489df195e20fc7718ce1128516265968ee3165d1346041875d0ea21344a008589163246b471145898e560ef44168b63165650045b08ab127ca188c4ef89e513ba26d44d28c331b4e32f4771814105c216242608c0d11d2255c31b8d770a5e4594157876c89a31cac3a8875d10d2020c2688809111a18e47c086370bbe381c54d819513ba3d1c61986e90c064fa2446cb1b16d62cb451f8a7d156a4f9459e886d105a277c4ee8caf122e30cc6c78d4f0f322afc578901511192afe18582151b2624da446c7932b92211c42783ed19d9202604184d10e561d443ae886927ca188c44688090f962afc31c8f810bbe381c4088195286227944ee89e9108e3d1c92789a51866221c1f695cf1b4e3b8cab782332c220e2c04b8099071e11b255fc623105a1f2c4f289dd1a5a269461995cf24963b8a404c88d0106134439587510eba21a440486391f0218dc2ef8e0715360654a1889dd1e8e30cc62c94b490134f9459f886d105a277c6578d4f05722cfc5218ab9107e2022446c75d01062cbc268952d2af6381a268c72b0ea21d74434808327ca2f3c2688b6b111a18e431b81771022201c40c8a15108e2bc420a930f07b20f4c1cf95950a823f34a9789609127363c6a7884d10a21e643e987d10ca210e469a488d965a2f3c395888d0c7218dc0b890ed10224fa42eb85df142a224a446ca3f14fa2ad459e849510da20b44ef89e5195e34b46c78d4f0f261e6450a8af1042a194434b8fe71ab614244468fe529f2011a268c8690e56020c5e784d10c7218dc0bb8811100e20644238415261e0f641e9882d2b2a15044ee8c331dc62724a97801489a321a439587510eba020c5e793e50c46134431c863702e243b440885d70bbe2854076882d0c1227944ee9087190a34b44d2884b0a0e573caa99611169913463ae872b0c46134441689e51a5a2694ae78abf0f96492eb088aa5092a44aa55fc9df195e338441f894395722cfc4368d4f05722026328864d1fb913465158a69165e1f2c41689df13ca277431b8caf136a2694297876d0f3230cc26845e5a2ca35da268caa1165e2c940a08cbd1b4e19a4336866f1b1e0b8443e889f1ab6252426685e5092253c2041c869107e1d743a8872b0ec21eac06184d110122db45b28b310d462afc58f924b1406280450489011bba245c44393d515ea0c2c9598b41108e3abc2ef83ed085e375440380c7033a055c1a0806b128642b4a1d900313a62b74a73832901054ace4cc849518064acc36a53d58f56030cb0695e0a5670ae45428a47061608544988fe5137a19343d2524bac422afe3d580c32c1a57a2404c4d110d21d44395924b2c321eac06195e900ce01a42a495cb225e2afc404897d0d864f32925c72b24964accb0d524b8e561eac06186a32496211c2ef8817100e067441689e513ba269461989432b9601ac20a82c10f16209c4288f3f084e53aa925c75d25661cac41689dd1866492cb0b52b38e5620b44ee8c330f56030c42688510f92109c959960d27a94ace413878b07aa211a925c82d13ba30cc428884d0fae33dc4f389910d4627944d295cf13be32bc6708f4f1622353c43682b91f3e2c4c32686512495134626893e109a221a432e87ab0eba)) (q (ReplayFast.packedGroup 6 0x400e14793309ec35284663d4310bbd1866041886301be1cac3ae86190cba1a1c34094cb105a277c4f289dd13ce319c65889a519ae26447cf94030f0e26fc4c98981006625f4491801f13aa131c6a2839f08061c148a786a321be1c342e0833f03d23d8230cc8630fc6237c94495ff054e400c14a878b0f1a383c350854f084e112c2278e51295a20b493a907d12c22a0c9ae80132302277c4f289dd13d2331c20189bf12be25f465789a51762221c67a8da124b2119417191a880034afc3ae80df01061cac431882d13be27744f38c671962335c4c8959d0c3248dc32e86870d023e7ca65953b21be568401b80010f0e55bc05291052a3e501c1fa88430f42193c574839f180e4e4c87c510596de55645a147878d86154495046198106205c06187e310b6572c38c8619220a532a30cc08310b61cac06f875d257e218c40c8719102e030cae5882d13be56744f48887196232bc20f95790f0e55bc047942105de114427386390d4252b4078816f1e8e01ac0f08c2d059e18641078269029a547ca2b8b6718062d0aa2bcc071e894afe041886301061f8ca2b94851d8a55240b892bf053648dc34286872806005c9eb5485889a113c42d94cb2bfe51a4ab74e6582f2399432b54578fc6400c14a8bbb0f161e342a78263089a113c00993d7ac02394295fc78b104e0faa3c3c719246e55bc8fa8d2484c7268c91b40df9022037c06195ab0eba030c041826300d25522131c7e300d65634ac7868127f9037e408808310c61f8c39592bf04c6019c03293630f0e1e2c3ae882d13ba335c06f94cb0d0e4416a50863881bf55bc06f94fb2ade0c8c31c80c50cba1a04079953b200217bc8828b3c8f0f4afc131806526c6020c43187e3104e1b145d5956f01be05bc31c863d018a1a1c340878700260c0c42d82f926a6096cacb812684c7030ca90872b0106218caa3882d13ba335c5d892bf0fc6400cabd86a10d862eacab7875d04520c146e18621290a56f491b865d0d0e004c14782f926a608cc993945727ae54ec7a1864f0622098aaded56f054e109cabc801305a21144a4d83ed2b7a3bfc56855bd905a279c653932720b2277466b89e5134a34b4a9c959d2a76141cae78e1719ea55640d9858d202155ee3f1900310c655eaabcc68723e9551e95f808310c655e4aa3806b0846209c2a494c3283555e643187e3200608a4acb923b0f161e24a6c82c12af1565e1d986c32766036cab7557ba4761e2c3c494d905820afcabcc5512ade5814009956d8d0e18e295fc08310c61f8c18f956d00ce01940b8939d23e6487422792bf053a51a42a8956fac022752ab6d58d2a93030ca90d60d00d553e62279425002e004c4ec54eb96a241fc58a54b3822200fa9fac0e701254f860658496a7ab530c2ef5339925a0502986c6a31802125c36a4fb78b6a3eda96cc5db0bae4ace84d93ba9f6f3e647db525182f20222925c6130bad491e2a4930ea35b1a8c6e04d1d9c46347457d51538f6e211a87bc39f15e1419e114806aa07b278c46f502f932e2c3a7e6c8db04312afe1ca86d092871b1410647818332066c1ad45cf995e300c10b8abe8107020c3ae8b3510d2173c32e875116f62dc43958fcd248a0fb44088817018620b44ee8cd70f022be4a888c4910460c2c6a28b2316a64c3cae589428f0321a47e692451022030c2ef88190eba173c041878106aa56ecaf0958f01d20d4ca61867f0d060134135854526d608fc0204fcd81061d7459a875116d22dc43518b7b151a293c562872b168a1254436882d13be27946578d2d1a9e194432682b91ab6225c4478fcd15f208547f2802d0196033c9284fcd8ea2020c5b48b710d461d7459a8b7b168a1cac434882d13be32bc6a7864d10da0ae45278ac50ca2225c46d8d5b118e245c31183310f020864591924719d91e063c088689bfb1f345ed4be78b0257924aec6131a41223625d8cd290171f3c81747858f5a580a2e7c0830ea22da45b886a30f0a202c59183ed16f61cac2e78af92a220c2c417912113be031c6578cb113fa4bec2ef8b2315f21caca88882f13be32c46b18a8d149e2b145a2864d157d173e04185cf0f0a202c1f68b7b0e56003420c841b0f7e4b640619339111a18e42ef8f4701d250c41a98ae1249e20b41d181dd13d2221c2338387204122363c285cf001a020c3a88b6916e2202c3df80c3102e15e420d8b7b0e562d143ae8b35153612545f3888d0c71202e2e78785082e105496c8083179e274498786390c6e0f641e981770a82201c40c952f26d51e1692285ce8f03204450a45cf81061d445b48b7b16e22df42e789f510160fb46ca8b7712ba4fcc6fe841f10861e4c38c863701864ce49fe85df2b761f243c2878101d20d544e88ae1041a0e8c7c0c2332789338e19594b292bb20445be83ed1b2a2ddc38c8bcf13a20a7436296129017173c4fa89291232020c5be875116d22dec5278ac50e56257459183f5233a36543c98f4d0f3e1e846fe85c90c72055c32a8d5b112e2f0447388b111e6202c57c9511061644849cb90670511202e31b85490c721c6406193fd10161e142ef95bb1b46338c4e84dfd8106505a6c9c64f168933b6002831703d6541a514c3cf085a058a4aec08312ba1d4404185cf13ea2df47a68843032210145bb83bd136e2da45b886a316f6293c562872b0c6e14bc5f787751b82) (ReplayFast.packedGroup 6 0x4222689c08300022dcc3f18b6d16ca204468989a120061a1c340885b1d2a532c5a7881910221cac3ae8b31098e334c11982f9051e4d8c7b0500380022dcc40880830186205c8824e17924e242c855830b15ba18247ec85fd161603cc6cc4d139022030c40b87e3163e2de41fa89170f0e572c6898e170d0e216c74a94cb1ec3205c40880c32b961d74ac7841f2005385e3c380c30fc63d8431c4d138d023b5c31c93fd084e568a385c311126e16fc2e08bdb173a19ac75d4507956a141c55045cf802a005c4be451786123122000c5cf0002020c43185170cba1a14343868110b61c2c4e2875d1a25381e6fb8d950f2a3594014856707da064415b83e31ab609dc4aa876f23da1dd2689c72b105a277466b89e5134a277c6338caf27ca556c7038d1324c654ea703d5211655344e18f83311b2a5674a9d83ed22aa44dc64849c581061a0440880c325111c2e041851710b61a0434386850cba218c4088819100e205c2e780011c0e1d744f3899113ba335c4f289a513be319c9f280830e563e7c4e28e1725a2570c3858a3b16562d245828cf5098e437c75d87cd17b61c32385c72b13ce26447cf92d1295a277c63380c3077a1c2c29785790c7a344caaf52d193ba335c5d889e5134a292c5b78b3315ee2d4458694c521fa131c90c90df0b821f34899cb9d0e19344e3958d950f2a0fb4a2c8d129c2f279c4c88f9f13ba335c4f289a513be319c9f28b6316d62dd45798a8114862cbc5848b4d098e453c86f8d450e1a1704a5f49c5864a44dc6d8916707ca0fac779842505da18f403393090036155228bc75d0106173c403933d10c62044061881900024f9439589c50662145c70393db13be27944ee8caf18ce269466b91332b22385cace953b24c645566fb8d951aca3d0c6d08029092a064415b8b3d154a225c26388db22aa1c3270bccd716c22cac59d8b49160a131c2da8e1723b71c341b588faa2672f5c76b86390c6e11341ef8a830a8247ca28bc0830a2e563a4e2c0830b9e201c99e886310320ef400093e50e5652b44e295910a2e18dc297870b2aa1145e5e7933d17ae3b5c31c8637089a0f7454d8517150620a42fd81212b1605140a18201040e09aa4e2c08310c61cac2e78807267a52b441789dd176227944d289df18ce2f3c1de800127ca18e431b81770a5e2a6c8ed89c50e1628ec5588a7916c22cac5b38b4915de2c1467a9219174619543e787cd113e194c3ce8d5a8e1720bc4f289a513be26d46338caf0e162bc45738af7152a287c5758da11b2a1e5432a84c7080a1dd46ad85890e191c2e41789dd176227944d289df18ce1c2c5258a8915822dbc5998b51161a554c263830924323c543e6870d126e2e6411b9132938b218c9f288490e562d8c5b58b7515e62ae45218b2f08060e7c41689df13ca27a46578c671a5a26944438da1229e2d3432a9553098e356c5e0870d138a23cc1718e730fba248496851db8a2e17ec99e91daaa931f3c44f554796922c149508ad6aa6b2c345a892a115bd522ea458b4caa432d8459d9559169153ee58d8b15162250346a2534f8f921fc44b080150026005c9ae89bf2aa625f287accb106160e7c1f78fff126e48d4a9a4bb98d02071c0e185170c7d173e00093e501061cac43185cf0d022ee441689df13ca27746578c67134a335ca42953b29f62dd25dcc0830b9e1a0432e800110c6204406193e51c0e277c63390f516ea4a245a88b2116ce2b045448a4b196232bc3958af706160e7c1f78d631b6e24dc1a082150b7e17040c7875d10e62ee43cb8896a1eb020c2e786810cba00044318811018643d4944c75d2b1d43d6395875d105a277c4f289dd13ce27a430c8cb1134a335c4c88887108215ac7cf934f21ea28ec53c8b6116322d245778b63073e3ffc32a90fd0f3a2f043e687cf173143d63ca87a116d62bcc5408a43163a2d346a28d6321f2437c94445cf8002020c43193e50e5643d470389df13ca27746578c67134a335ca428b750b9e54eca7dc75d24c72dbc5a185b5182a2d9c6c78ac11512292c5999263298a131c67a84950f3219ac38682e329e22f0a2e7c0010106218c87a8e0713be319ca428caf0b9e4f9431c8637246e145c0e180bf28620d343ae8b4316ce1cac5998a9b180617ec107862107660d8287ac5cf0106204406195ab0c7256ec87a817aa9172b6c58492a183ba018a2e7c08310c62044061800127ca1cac70389df195e319c950948514962a245608b6716422bdc5ba8b431b1e173c3ae8b32a90b547ca03919d0f2a5552a2bcb2115ee4e4e1f7839f06163122950c6390bbe50c487ac1c3246d037e8ce80de8a2f145c87a400190220002689ce51105a277c6338d12a35311347628086977320b44ef89dd13ce32bc6588cd713223e7c30c8a4b15122dbc5b38b2116662bdca628b510d463704978839f06164bec2df85c1042a124c5dc461993be319c8ce89df18ce037e5d18ae48003000406180df01061f8c3958863102e186420f875d2352197434286870d02216ca65882d13be27744f38c671962335c4c88f9f0f0e572c80192a11ca1400e043900300d64afe07085dea0072064801828f29154a8600992c720fa25849ae89bf006625f4491839f180e437c6a2914f21f24a2610a85c110d546a630c88170002030c04191058fc61c6431c95cb1ec132760b18c9d05f9))) (q (q (ReplayFast.packedGroup 6 0x386456f838f13d536ce25c8b4316a216d45b78a8914962c843118af7061621945be93ed29463d3c5018a0112f224c448b865100b61ab43578dd5015e409a25cd53d2cae21946d98c172b92596425c8b15164619a4a408c1329f512e6ae48c171b66595cb2c88650c463fb41d5883d0c9e01ee59b8b45164a0fd421786692902343c25c8a01104627bc48b86550ca60ff403d4fed8c9e3fb2b2cc6b70f521bb4377945d045e089c964565790ca547cae486232c920ee441e864f07ea2cdc5a28ae9085e19a432a865300f6332c81582af1402245cad456558d6e1ea4b29c6ed0dde517411582212591594618e929097ef089c5fb54e3a9c62a5c3c7564b87560d446634db3ab92592c3278db2ac9f1adcb26c7a922c136ceb2686171b65593658996390756331ab25d51f10ca5724b24861723493fb67f68b36ac93193cb23cb37168a2ba4568842f1f7f42b47df8ccaac8b0edc4f556438d6e394ab20c32913b158fe79e885eac7b067c0de81e2ac770ee44f55639a9e62bfc5688397166e2bfc5689637a0fe58d66508d9aac430c441c896209b370c441cb8d9aa40f377489e8cd3041e481ab0cd4f32c322bfab19c64f1679305e4328c169f6f2cec5f78b3e9c032df45a893ed1f6d305ea9e8e01182e2c845a18b7d29460ed457b962da11a0ee456f4c17ac5a3804b19864f182e2d12b19c3ab076e57fc31c860b152617f2b16ce012c5a54f2b18c931031558b6b168b2116862d9c5be8b5127da1a8c2da8f4f140628044988f9906222bdc1d58b0cac5b0ed4327962cac43062c4868d98a7430e7406790d3a1a6062a700ce012a7942de1c88c5a9c0342dcb1095c91c022c845a18b7d29462bdc8468d1515bd38066c996210c9e305e5898a2f154a29b459d8ae9061610bc31c8157182e4e8448b879f0f4228047008f4ea16f54f4b1090b716422d0c5b38b7d16a24fb457b86a32c5f16d47a78f99140158b66c98b13166e2ba418583f5085e332c5008917202d58ae5898b3b166e0fd433486550ca640ac3d0807aac4354f4b1095c9107a183c3058cc72bfd588631190b71642292c5448ac116862d9c5be8b5127da528c35185b51e9e280c50089791262245c326805b0bd20c4418b83190ca203cc26484cb161a31d4604887710e60bcc466889708b641e41f881a1079a09ec45150b7ab92188ca8f953b280e193c32a8653168a19a41fa902b0f4201ec41e4fed8c72055c7f6407b945e2a9402c8967113623dc6ad88c7168a54ec3348f4f1412221c50389911402245c5018979085e42dc277861715a2077434f84690b5601ec17e50b7aa765674a7e84c7104642dc2f74cc7863a18e4414961b27660d6c1148cc69fdb193c7a18b4529e60c4468283f51fd9586e05d819501dd39265be94a31c9153a6a748adeac330e5c83f5617a7da5312b09c5b51a1d584659f90331699583650189991801581610a88eca60b055c9825603802625f2affc6390c6e2a6ca3155fd85e6094aa70cc3329c157965908b4316fa577656f8af72bb3528c84646918d761a42a70d4e116d1573624a8b34a2ef31d407991768b9f004c2e7544d841e031ca2655c98eb600020fdc1fb00815206a5a87cb29014ad695a8cf4ab83006c0905177a2ee17b41198977070a0c1c49b4be197c22c4aadec5fb153618daad1cb530f962d32ad0d19115f1565e59787cb166955eea008b68aaf32cfc3e58b4497d72c6c5b08b6b16de1e545f78beb2339557e5ed8cd2aab722fc73455218e32511c31c54bf980a2492a56c42921194f8606893e0a3df03fc06591eea8bf2c2c886c31107ea4674214910c9ff73fec5a7545991d64472a01cb1315ca39a456653fd884e36c2875cc6d108e1bcc164841c9cb3396487580670aa94f6e5a68bcb15b54dfe0ee8adaa66308b4a3b532381b602128f6c41923d94c861cc8b08a5a32bec58a92a115993cf60468f3ca58b114442f5289a0fa358c963504ba09641e2476c46508ce0b4c0d188eca4c7159caec51ed845254328aac2bf1775278e2a789e2a26f0c449625105837a071c0a9508996422d0c5a88b0d0b6a0c4447d5053979e021270bc6b72475064e0dc819320a5331e0cb8422977341f41fd92c680031d4400049c58c72177c0e194309033331c31c42638d6e50843c58a970de5000604188630002020c40c8e171d2a098c16886810cba2de45dc89c52ae12ee65bc8b6516e61e545b6872b15ea55d45d1956713ea26644bc8ddd1771098e408829b0fe211348e482630f1940f674a87f1089a500c9bf4e178106385c91b4e07995e319c4da8e06a007153c81e4e178106000440c844d089e41c45e786390c6e562c0b883d307be1504035821d2661206604188631031344e2e0866b1739206600094331a261cac0008b7916ca2c7c1fa8d9513ea26646ee89792a9a1e545b68083100e206476b92370cba3a541688bb9969e2af45428a470e561d7459884c71bf212346a28cd30bde1f342e08da511c32f6c47048199a261cac0008b7916ca2c7c1fa8d9513ea26646b2820f13f6221c4f7891518ce553424587610106216c40c842716f2122c58f83f50eba18e4ac795a29033020c42d8427103220445bc8b1f1772385c57a93ad15ba41fc1c7839716161144a86944d0eba4fcc990943128be013431f826b2b124c8a7b0c3f518ce245c8ce83c90f26) (ReplayFast.packedGroup 6 0xe4418488249f273944327967484f7154414e808483ef1d5461e408386223e4a03dc07b03ee2bd458f8b6d168242ec041827b0d461aac3278b6516e656e45bc427b969e2deca8d8b6d168216d42178f4f1402280c4bc85e92066194450488870c4609ea8ccc7b923314b5e3dc92d7108d46661169503108d09ee2648917168216d45428abd148e193449b8319062e21ac4398d5b11960fc483c83cd055209ec23481d51b013fb61168feca17701ec85d962e9b1b07741cb8d9b1b1a018a85dc07b2ae104fe35b90ba80f73c24b42813f03ee12e432e88652332219c03d86a329d21d3435586a122c21e4c3d48b7520562ddaa74c64f16cd4666574917790ce596209fc4b90cba07dc09f8b3d16962c6c57885b52d022a1c5b88ead1e9e280c5008979206603cc63a94ed160d3c26433953c827f04fcb4249eb9f8640ca09fc1f7027e27aa6e9c9971ba6366a724c8ad01a535267928ad2827f12e44328867150e3ab432e96591c9231d407981c91de616542d0813f16a22df4a518d4900b504fe63a914b063a0eaca7b85b51e12567426391770e561cbc41e95510c3604fc8b8c22d28e53c262da80f30eb220f430b85eb1c7e25dc633919d04aa45c2724c65d1e1239241db91989c9350ac7248b5116fa584c5994e49a9ee39241888f429e13193c5a88b7d29d22c324f5c1f715d22194433807b8972188cb158b3b0e9a593c3a68b432c720eac41e807b13d63c241168521001e3a72b1ccb432c720edc777807b12e958ae5a18b450c461b24b15966f876a3422b32c45126a507de0fb8b41163e193c31183312cca58be4318b78a11f423c8e14e498b6a24cc49b8935140255647244f979a862b82724cf4f166907deb37865d0c4658bc40f88211c9229f459e8a3f16962c6cb4383ef10c22dc4a538f4f0ca2280c5008979122e40cc2f483cb079211e4827907903ee3e5ab43d53d1c933924b42c8672a3d5a0e3d8902d2cab2a5c3c54e4990ca1aac351881f10ce0cc4b41875b1c923bbcaa896552c93193c5ba4e4986625924724568396262cdc5a29647085e3bbc6878b24ad032cf4327886116dd40be8178ae0aceb004c00b96749ddf185c025875f1ef21a540e481bf1ddd59fe0098017002a26fab3ec3912cf70e745655675802a27627d2c391158e0d0410a8fa4ac5f59bcb3a962f2cf3219c59056778d6e1ea4a10562facde59dcb3a865d10ca219c5a8962f16f959deb3a8867168559d641f951f10ca193c185865d0c462d145528b37145e3d3c815842f0ad619545018a011262319c48b85c128260ff40ab8d5b0c7a231c2cc816303421a52b39cd5b112e21ac46d80cb04360d12b38c42d1ba959be25c8b410c9e12e41988b790c4612e458f88632cc94e8620193a0912b1f4c44a51b5809646d2a21c6832885248604b8920943b114450e4f3183963cc296bc74f25ad39669cf8e58aaa71cbcaa940b7861e02da951c32925454f3e1b7810101fe4f3a87ac03921e948361ce920c9ffb57ac7fe4c8f8b1a323a6c4cf9f1b113eae3e88faaa72f0e749cb508f8072423a936c09924d9401e1ce9006929708b44a5503f899640fa8d9c0272365561618f95849243008c4904a1d8ffe287267ec6c119f91c4e77987129e63022c7985333863e4ccab36c72d1105458e18f91629cb30c9472c55738d0218da09ec30b027936661848d98a3030e7c8c040b78b7602da8bfc3bd22fd46a63fd91a8a99f0c2ca6753f186424fc28c7c2cd231d266e360899aaa171cb44194f638d763d8a80cc25120313d7e3628f5ea8570ef4ab952a78b3a50aa8f5c08f254d15762ae91ea9a531ad4694536987ae542a42ec85d26d14a6618f92989d6711fc7595217885a075490b566b812e0264236502d8f6240b2468c93511a217a4333853cacd310dc3eb8852accf1a8c8ef8daaaccb291c5428b6d16822d3c57a8b7b2a3616d418583ef085e3d3c5018a0112f224c448b90330d5a1abca30865120f2413c7cb56638f9e08e438456618cd23b8ab2fc2fd08d159762e08bc713be32c46b189e9110e32bc1f7830b073e4bec10a8d9f115a23c4ab580d49c2f1ea470b565b81520a22b2cc64f15ed594e185864f07de380c5bc564b95ce42b4567562d87de2b1aadcc6b70f6256e437756218d6e1ec4b294fe9885e388c7f48dd4aa072114790800ca04b540c58344b990ce12e2776caff15c640945654cc7918e058a60bceed166d12e660b83b5182e12e466388392b795776a0b96330c9e2c4c5688b3f07ea10bc0ee9338998f12e43058c1710ca331c5908b4315ee2df4a51962c998f305c25c85fd01e60ebca0b864f162628bc5528a6d15d22bfc5f09620982f572460b84b9107a183c77c95dd198e01348134f0996262cf45688b452af20fd42178e2303ba28244438469045a3c22aeec4b92b9220f4307964b10ca502c32795dd1641595e17a8272ac9712e460b95c9107a183c77c8b4316262cf45748ad107ea07741ce8865168a59542179339167d5206116950c9b3f17046cf5293844e4a4a813c22d076a3fb69498e1984ea09c418182529b670e441cb8ac88973305c25c8b2116de2d0c5a885b510ca2df49f694a31e9e343c5018b33121a25e42f484c9099636cc70c8b0c9b6712e44328b6f16a22df45a185b52946343c5998db32c96305a70cc5b515822a2452583111c3e)) (q (ReplayFast.packedGroup 6 0x3ee43cc8797140628044bc89b5206617a432880b10992225c6ad88ab12aa07d46bb51f3862a21ca763c35507d10436415807b0ba21e14432810c8f0b0c7c362829d29ee4f2c3f2801502ee0fa43c292949ccb05e47328ec70c7d04362e88867105601ec18f958d293605e40868a87053618fc2a491f2821b20ac03d85d1063e219ca4d9469105601ec2e8831f10ce585ca0c949b02f20ed43ad883d2b1a0434b00861b1c324a5c2d885210f5a572aa0cc6c310ce20ac03d831f283259342239352ac9b51a4224811918e9585e2e8882b1c5a01eab00c179063e0434b0083551e3e237ab00c179018a3d545e7410d81b6043406254f78fce0a6c9e554ed83ba2b82a4dca732833345c04380851f25414e83d8015284a53b2763c54925292f4634390528f8b1eec7634227844e1f14a0c875517a1506611685d097a320ac03d85d117a205e418f83b5179e1a14343885b00260fac17382ed04d92f4635d86b9007a01041da82708f8b1744415960100f5089e415807b0ba21f1418f8bd10e9a53dcb409617044e1aecb2681792832459c3de822f081e493ca4d9468ac9b1aec35c956ea8330c7c5e781791eaa56141a980c4844f5a24b26801d044e2fe4033841102e247cc648829708ba02342aa9418ac9b5a24b269686ad1301941178bf8ad0f4a5403581712b09585eb4085d10e9a20ac03d9617107959363dd964cad0b08b437a5681905601ec2e8874d076e2f44a7b831f107a1d341169027028e2adab26c6ed0ade1294897956ea9ef1d34415807b075620f4a7b96178c3608b4b0b56398b62149ab0bd2970f7612ac74e54f7ac021ae411694f70f761d341d5929328e63a7406d8a7b28cd580618f94dc97a32f442e854f7876e45daa6ec755076a4a428bbc31f252a4a5c1ad822f01ca01aa5e8c6b70e9a59323e2c86122ee53742098a1518da1f0c3e2817123e6320c8b1829717a21172a6ed17708260eac3aa9293142a31b40b89162a2ef1ec450a4eef8de6030c37745d18ba239ee433953a9c3f0a1c2b045d19e1221942e8473780fe005c7799275251639ea2e8d6010c9e20ac03d85d10e6e219c3e496010b6a2bdc5be93ed0e9a51143d986b72c5e1ea470b91c9172a39442588e672bf22c3477783091c3e2b7a4d7d16705411cde39b8a032c02219443389af0c9e21345be50cd90ce2df24d7c64f27d924fe19283848e6f58048bb886529ee58042e8864f12e216d463e96170d9220ac433897912e216d49f694dd1a8a43343268737093624fc4d7561790ce25e44869616ac5f1d3409f54f7ac0245dc43285d12c0258e4b17508f86120e4484794f6ac73219c4b88c7d12f224342da864f2c2f2b045be93ed2c2e17a41a884cb099256e4586562fac0221942e8882b00f6219c327875512f225c402d93ed15be537407980fd09162c3409f862504664f8ab00c5d1105601ec59e8ae910ce2d0c4328b450cd258bc4fa8a03174634146d6879315fe55e43c386b72aaa42d4b00562f90ca219c5a184030e9a2404b1795790d6e1ea4377820f158e399c57f562f90ce2d0c4328b451b5a280463386530caa2e8c480874d0d9258bcb1c879308060ae43ce8ac7167e2bfc35b8787216a1bbc11089d8ac7337744bc866914da2a94517882b1782226c6ad89ad13821cdc3d184c71a8a32942f78d9f046603cc11b862515fd58be4338b4310ca2d146d68a0118ce194c32a8ba3136a3774480866908062a9451786c9077a188cb1782b90f3a2b1c59f8aff2c631adc733562f9136016447789c112b61e8c3558881197a57d48b284c91aed58ae0ea869e8c4b0c94312560383ba427c6c455b9861210d41c893ceaaef374485a55719182240490654f9889e53b290ed4f929da173c83dd07b065a05e490e54ed82ee3caca7654f9889a509422780172c0553b604586872352414a30bc617234b1d7c8d251a98aa255da83dc7fb053646a43618c818aa21e42412c44d29f11746433907b0ba221946408b6716862d449f686510b6a2dbc3518ac11512292c5be857b011e0234415807b0c462094192864d28d2345ca228b75109a3ee45018a01061a0c3c4bc89b529d93206a9d864f1901345e2a787e514e62fd40444c8190ca364c2e8882b00f62cf459d86a31a2e55c42a787e5064a2fd4539912f0111174683d882b00f621942e886950392072c64095b916fa2dbc5b386a31049584e1968f1f22ce395c06255b99b2654ec3278b3d16761a8c6409571880629b45528a2f15fe0c24682843529ee04b432a8a030b7e17044808fa48ba3174483dd65915d11746432907b16ce2d0c5a893ed0ca22dbc3518b7d105601ec4128325179e1744501966116ea555453989d48ba32f3c5a1864d064a1a8c5a885b515822a245258971120225e48a8893100b617a418780f3099221ac6ad82a72b2a2754a4a8387071e0ec48c985d129b941ee327907aaaab214442684270f923b12a7bc309086a0e44b18507b90ca364c415807b166e2cf459d8d1720f60c9453994f71402319c5d18793179e5804a65829d0892555aa7bcccb1b5a109c3e48bcf1d8a276283dcb370cd22bfc21a907b179e1c643c996012bf2532a83dd07b174553b62f484c910e6256444b85390f321db268bd579167e100c6d68d171b2942eeaaa86370f9614bc5f6482596a22dbc5a18b0d14962a2456093ed086a) (ReplayFast.packedGroup 6 0x12e622d9528821b0c0c122827281df32045f088670662043407784b90cba1d6c61e8e65076a182c0268fed282e3cfc77c8a0314024f944cc8ddd18ce5214ace8b4316de2c845449445161a2d9c28f8d1701061cbc1f88ee723653be679f8a09110e3be45688b432c322c4a77cc04d1fda3cfcace8a03133229fc70c820f0c9e345e5b78b670d46345a640cbe1021a03bc25c86830cfe1d6c61e85f52c3d2f8608680ef09721974640886717c239963ad91a697c3505caf28f3f1412221c3278be0990303bc0868c8110ce1d6c7324c81821a03bc25c86830cfe1d6c1d78c8110793b76413838c9ccb469caf2864f2bba2b441ce8ae89c671aec71944d189a20fa2535c3ed2771094e35c86bb13b103be077811b968a219ca0540ef8236094c086875b01de182c61e91a71bda20f4449886723fa0e3c32e867f0d0612741958015047e20a4181820104de0114535864f167a2bfcb4a8435291d2a0e3ca8af294d72dbcb489694844f047c779411b84a604343ad80ef0c1630f427791a72222230c433811b044e1974341849d2bee109c428864f291e3d0a24ecf5702423b72113d49b179e4fe208dcb4316de292c56f8af716ce2c345608a89061210d4ab89007131a280c1f683ff0802046c32e966910a61f54b01411b8bfa526c9fc811b2bee51a4177865681df219ca0b875b10ce094c086849d044e0c7c61e83b5234e20a453588931d5208a410f96870d8e019c243848501de0d6c1f6851f1506197473289ef1d8f30ccb4d4e65908656443ca94069507518c31f451f96de2b7c5868b7503ba0e5c28f4a6b809a0c7c4148a7f14e638645358a830cfe1a0c2fa864f13b259d40bc80c505363b1a68bc72f18052a0e18f8a7314fe20a47328d17010e02145414a6b93aa57dc0bc8e6518e61a0c0408e51060609ca113c49d04a6089a28fc4352671089e3ad8867021a469c28f875b10ce04348d38a6b145e2a945368b3b15a22bfc5928b4315d25a3435184350e5e523c0c5884f227a26643eb82171b42089a535c10d0eb6469c43396930cba19fc341864f009a2b7c57b8b0d073a29ac68848c38656429a25ac2311c311276129810d1df20ebc192875b1cce444441e8dd12c02230c301849d1c7e08a410f9595007d1276433953d021a399c3ad83af107a44441298dd12c02230c30180f310ce3be425a8a031402230424e87cb204e2cecac98b42a04f193c56f8e6915ed230e1d78e752c2d12d60868e670eb60ebc41e911104a63744b0088671df2180c07984b516762d0c85d8ae8896b193ca228adf15ee2d9c5998b75109e39a43978427118612d449f4ef9875e0c949e5904484a7219ca0b810d0eb6469c433968f04a6182c64b8ef9204e47f432e867f0d065a64b4dd695289e2142b4cc38f0eb629ac022969194062304b4b8435291e193c56f8af703ba57fe067813a94d7280cb4b843514d6523e5688b4315d24e86201812c94d72434480864f15be2bdc728830924b20c0c6f1823314d547f6b2685fca04f182cb178ce50942523a129c10d0eb6469c433968f009a409c129851f947e29f455a8b3d289e2c1c56c8af127422dba129c10d0eb6469c433968f009a409c28f82532bfe280c5008a071412264444396910cba24348fe56919072510aaffc51f2d21510e2fd85fd1536510a28fc6b72c5e1ea4a2e851f0c79094e086968f04a65a446f095fea7430c249d055ff90ce0434b4782530eb6469c02690272d22280c5008a071412264444395ff0cba47f67cf959d2b225a5c21a91fd15a22d0c57484031e7147f64608db320b210d4355864f23562b7c57b81dd06124964831900923fa2e72b4bcf4316195a5677193faad23219cb48865d2d2757fc08656919dc65642129c75b234e013435b962f0f523394a2e91c906561e24129880f04e55a3e19283af1cce39d435c86bb1cf6295c224946897c32f845688ae921562c4ab46cad1072e2bfab45c755204d5a063688ae8ac3f31040408c74990317d4b0f83890716209c193832908b60bbc17b8c81010d59365498638ac2f19fc34185f500fe1892b00c60b0bee370c24286250482022273ac325088e39d2ae5d46f197953de4238579261d1b461c886d099871a7c6618ee2997f32fc73454e995c639a4565549b8bf617f42419443952618faa0cc2cd08494f2e08b8cc0a08b183c8228fc7088e510a967d30f0a9244ba888c3251cce0ebc53986c51cf6295c0bc811d089231cc04083889cf700fc02083889b23129437648ab884e4b322e8d1111dc504360868e7a844f576c688410d844e1744433810d27ca20ac03d831f10ca22ac59e8a2f154a2cec5a29579167e2d0c6d687951406280432986551332377463389b52aa6210c0088fb707da225c9f7893d041e2acc36d48ab90ce54f42e88867021a4f2c113882b00f60ef431193e51156193c2da8a4b16fa4fb45448b75161a3414a22903f1f72280c5008979136a19342f4876d099214e46c88958915753a4455864f0b6a292c5be93ed15822a245ba8d051f721e643cb8a03140225e42f4865109924b3a9e5c8672a7a188c415807b077a1744113810d10ce0d8c43288ab27ca0cc432785b514962df49f68a8916ea51147dc9661140628044bc89b5206617a43b780b1099207d418d48aba9d24f94198864f0b6a292c5be93ed15822dd4a22903f109a)))) (q (q (q (ReplayFast.packedGroup 6 0x31fe9f28b6f14962d445998b7516ce2c3426387311d7633d486f8dfd19a512d634088652b1e093400088630d0e1a142ef85d70c3e4e340738149028e31fc25a85b300d60c14b2b9719860a09d4165881c896b01a479b84b5284b0cac00a8297284a0f8a948c3b325215bee57883fb16dd5a7634386852dbe0054363564d964242ac57b424d849a1a04b2686b50fd21ce476b85032dd65a62b1fc681011e138cb1f92b92d395936b26824d0fd23b5c340863721da2712b26c24d0fd21a04b5096fb17ae1c4c27186030bf61824b26570d8fe61af4b86855109ca291417688110f155c3635e8a76849b0934b8687452e321ad441487e910be5bac390837f2e395c7e9938830ae3b217cb1f971d0d7e5a62b8ec85f08aa58fc17984e50e4d5c6e42f971b08a2092497985970e4d5c6e22a963f2e1156bead78830ae335c34126863721da2714b8bc7e910bd0cbeb8a832f010956bead7873329315c5635f86c101095c4e31b808f011635c440c57119b2a2c72b87c9c510bd5c363f486870d0a1d14b8492f2ae17030c9dd917902f55c263ff82470e425ba6b748726ae0f319c48b8ba32e0b375459057038d0a1a1c0f7424d8e8a09325cfc6bf173e005a1a4c32b06915c066cf90f8adbb1954b6e424d849a5be487694a50d0a1a1c7db94490fd24bcc53396ffa25e021ab7cc6b5094e38ccb7c8828849b0934b5087e910be113c97996fd8c6e2f3cb7b559f8d7e567ab7dd6a106c64cf43fe95f90e6d5be61968040adef5774360958a849b21943428687049a1fa497985df0bae187c06e80870d7e309ab7acb7316ca1e545bc54df96ce3d24a6f56f3848e3e8a7b8ce5120fa100c7b856f1a776175ab77c6370aaa18e40338f46881f0c7c952840f057e0fa2b76c1dd15ad5bae8fa885eac7f1ff4b1f56e98d7e1392b73c6bf011152be22894aeadcb0c9c9ee569d8c6e5624b4e960aadc7119c0ee8accadc30ebc4ba55298d0a1a1c42d9529048a0e2c1c2832914dd5b7e3428687002d5b766cf8d5aadb703f425f80fd22d62e746ff5251818e176a8afccaf22bd400e34287f90a9e400c31f86c324a15b660098017007931c60f081990bb52f4683d8bd1132641f40bc8c70adaf356c10a8d9eadab33cc4d0409f93ea319c4bc809f1ed95b4e876863cada303f465056cf809a5a2a64bc611192d58d6b1a8f24ad9b486c7a251a3a3463d12b64d0ed2d921e32b65c9f32b76021ab64d0ed0dc21e42b63c3b52c1d32861b78ca126ed5b1656b8b05163236345a456c395b22d2c58d8d8d160d49de92983e698e31a1463847f78fee49dab60c249075e5afe7218ec0ad7b1fdc3c8556d82ee55b2b5dc86526f55ae63f492f2849b1b041958015284a1ffc12656b78ffe021c26a8a668f031e040f056a1889a4992b48c6c104865662acfc7fd09be1c7a9bdc0ef2d2236e435f86c10d7a4dec0bb81cb27994deeacf886701de1d046dc96912d4219fcab78013088e4deab50c6950b3a1684b4f559f90ce03bc3a08db90d7a1b0435f88272d2255bc0bc96a1011e1fb454384d12b3e5adc39380812c255ade2fc85f3018a0d4c41e559f9e6e567ab5ac90d0da15a8622e89aeac270bb467453cd8116021419689ae9f6f34e400a4db9ad2203bc3a088672d663edc00e832b1a7200540bb81cb1e3e3cac7168f371b713ede07796910e825acc4338e2d1f6e1f8473696a3279a05c4b50961300825ab62a890a0ad5710d458656a1ad325ab49794fb781de1d0471688672d225aac0bb961300823edc24190a09f6f03bcb4896ab02ee3cc443387411c5a197438f87250f9208cc31e852f1fde5a84a0b884d1406280448689b52d2e5abc3278fb6ad5f36bc57b56ab8e825accb4c96af0082004cb558ce8ad5f1d04b59801b2d5d5ace2ce85a10e3d5ac631a8488ad5f1a549be9600ac2707240e59612935f26bc1f556ad8fee0a6c3c88ce90aa2010ab55c2ed05e21c82b54caef2d4f2d245828dbf15ad5a965a98af9161e36fc57056a3852a1ebc3c54f3780ce3cdab50c74110061bb2b4fc2490e4d5a762cd859713355a66b00808117d21c82adac76d2b6a213ab48c867179e03bc3a0956f2d221facacc871f09be090c0445693966e341457f522da7da2d44586922d0bd155be35f86c12add5a4607787412d2234e4afc8014ad232f3c07787412d21010602080430e495a4631b863902ee58042418042973f137c5cf568f802e0054640568d8d7e1b0464055579b66555ab3dc08f011a562431b561f95de0c245825557886a3cb2126c721049a080caab92f2ac2f0ebc79d560396762d245b493eb218d580639282f50e3d57762cd85970e3d5666390859f0e49565e6d9967aaaf318fc0bc83dd277220a28f8c4c723e1444673a9110aacb565c59651119de6444273ac3af1ce9526e195959907c60fac1639564a91f50641f154638d561dbaa05c5450af13e461848f90a7f31ae435d8086a7731ae435d808899d30cb46744eeb9dd621429d1c4351ed547261658230a3531ea435b91c8a2230c941d7862501020e1a85dd0450dda15c403542db85b62c02853ce33064a399c35c957d2745411637882cb0dd9409e8138177179e3cac0425027811602348d45007877225d2077c86501dd3d5eabc8b3c9df3290c5408ab91785345e51d8a7915622f0a640c043007e180a5f0c3931bc5) (ReplayFast.packedGroup 6 0x64c31b8639179e14bc0b88177044a2604ac78b652dea2bd425a872f174641c45cb89f513ee15ec3f7958b121a37744dc933d03ce33d43ba8b0b0f9e0a1c90c8ff28e17112c385500f809a08a6182822904e93f6e5c28b069ee308a4952470b86c60c9499e91670fe21fbc0bb873683f72dbc5a88b3316ea46e46fc40df8326093431b863915361c2c06f95bd0c06182405f81c11de62a4c9ab958b267a206485290ec81bf21940fd80df032618dc8768d710b2215bc23f84b7049a000431c94d51e7a396485288292b161b840b7881d060a01aa7b7d707108211927a5d70515ed31e68ce8e09180d2fae5868af7164210a45c140df83f6064c4e280de97075c148078bc681bf2194431958f049a00040fd896b032618dc29786391032177c2eb80c721360524a2b954917d62e0474c883113be319c6588b8301bd2fae9f2938310be08cc3e48beb1b561cb463c4b8390823f6a0fdc24d10ca00040c986390c6e05c40fd8225a1da519cab08ce70d76089437741fb832618dc385863902ee56240b88bcf049a219400088632b1e3d2c67385df0bae42ec37a80c721360524413957d27721aecabf81fb07122584b3f907d1ca21c145c187312b4d3d2e43288632b1e064c31b870b0c7205dcac48171179e09340008f6f267a3d2c1ee8f710a82562c0358305043a43d28dcc72d0e622caa87ac5df0bae20a484d8207028e09ba405cd950f2a2fbc3ba819110153dc600a8f709edf1f243f7934f002a173c72889a12b2627227a5c19310bd2ed64188429176931fe636806b108e0b24377470b832618dc0478d710116206425ac7f1089a217a0c9c4b510c61a1c34286810cba09344328001032641c45bc8b1f05a20fd438589812776129c25781570b663d2c3c98ce702de274c852945e8e172db45a78b3116ca2384397958f0916559a0c9c24d10ca000425a88630d0231fc4b593e72776129c25785db0c3e04ac34386850d0219747b7896126ba004cb3f80151de64b1cb6c8e5103263aec26387311392248c019895f02960fd441686ab071e277c4f289dd242e269466b90fb0e1a35143e687cf0e1617047404f6f8d0a16cc340865d1e961e4c67386eb02de021c7b7819706420d7a7b7c2d113261864418838f047e0c0c1364f4b8fe22074180806b02de4fe4750808693272dbc5258ac116a22ccc5ba8b2115ee131c39886ab12fb2f1c4ef89e513ba27a44d290fb110e25f4386496bab1e177c2eb94c30c3e039c06e90bb0d721aec4b59393132531fe25a886310ca1a0434386850cba093463f82d12dbe25840098015258e39442e78dab13920fd47b74c7fa372122c9f393bb02ae3d2c2ed861f18fe43d45b08b4916562d8c58c84c70e620fd441689df13ba319c48b8cd721f646746a2876510460f3a87ad3e521ea2dac5218a8115722d345978b1d1b561cb426389df13ca27747188caf1a5a2ec466b90fb041e140486f858128e644dca5550f58f2a43d4a6fcdab23132f7c97850f5965a2c6c1fa87332a9931fe9f28b6f15822d9c6d5872d13ca277471889a519ae083ca398c7e9e974f947a59501004a46245b58ab9169a2cbc58e8b6315e636ac39684c7073e277c4f289dd13d23aac69690fb110e43d42c08500a313537c5b08b4916562bbc58c84c70e620e7c5e3918913be277448b90fb0eca533a8dcd3e50b92563c7a591b906c6540401280c70bb2187c095965716d62a045a68b2f163a2d8c57984c72cba0c2c6e75657804a537c5b08ab116922cac5778b191e923aec1cf80a72312485c081879d116a43e2a80d54929be2dac58e8af30e5a5402aa4cb6116562bbc58c87312a030c2c1cf95a6a9bf1e5430c8dab105a1ccc59651b9ab1e4f942e48e99170220c44ef89e70c3232c449b89912a023e7c2b588411fb6031c0c780ad0bb2187c09580d5116621ec3d0879d16c53f6e5c094df06822a0a7a5d3e516de292c5608b5116662dd45b38b2115ee1cc42638dab073e277c4ee89e91d5643ec443897d8f9a43d225ac8630d0e1a14340865d049a219431184b520e20b44226897d0d0e219434284b520e2093400086811c6626047f784a72dfd26062ef85d70c3e039c06e8ce725ce1bb24becb7916e62d3c5988b652dea23845988b6d0e5e2d3c26386ab157a291c18f958f1c0e122c4bb89a11fb6437c2f7870d0f9a03cc1198bdb071a2c2a470cb6d16ca1cbcb7a84c716e61aac5bc8abd150a291c57a95751746559c4fa89ef091a26644bc8ddd21f635946a285ef0e1a1f340f485c111c112d643186810d0e1a1432e824d096a3fbc9dd912f02e225f425384af1c66257c03580871392007c4df8923006626044ea82a70e6e1cc42638ebb170a04044ee90fb21f21f34aa4497d849a2194000897d063e20a4b4e8e4b0dc21fc42b9820492fb05c434086870d0a25f42258f4a92fb122c12688650002218c34086870d0a19745c0883113be27944ee89e7195e319c4d28cd713224d3c7cf8c7f12fa16cc03584b32dbe0c0440e87932b864bc48dc55c3ab862daa4bec48b09463cdca12897d139226fc3998df6896b0934432800110c61a1c34286812b1e12d471985df0bae031c30f80e70292037467386ed0dea209c35c93f92afe27544df8981132639ec39b8b830e620c24ad3534f8fe24d3c2e7872d12c137f63428171033a18f426896df0aa9)) (q (ReplayFast.packedGroup 6 0x4b960338545010a05ea950d24b21d14a260ee839700c53b3645f8c67136a1dbc13b8ecd07c549de9ae925b0e6e0e6c0ee8b851952018a918c6b5105125aeb8f89e7194e277c6588b810eae09b4139820f008a25ac1a18aeb159203f409b4d3799d234da8e2cd8d16152fee5598bfb0ab943d694a94249a6f175c2ef8613213649da4ffc9ff1a6d425eaf0800d25c9400e2418f529c832c841b38af699d72dd43528b66891313542444cd5960a50fcb534c79a13a39025e6c0670952263a5dcc82913ff1afc3608086937f03742ecc6130bb1263e2eb91c50bbd26063a5826c92d733ac565494b80be2d2c9508b068c33252c37744ebad46237a126cb3316a233545b3412f8e3218dc31c854902d63c74a5040df81be1f8c1268865000213ac4a68619025e5baa4a6c6b70f52385c2ba86ef0f16252e40e8303152d1866275812f294a2062282c7a92caa1bba275c24d10ca000406f812f0fc6237c23080690f5e16cc87a44618ff2153c5fa9002844b367c49b412f90ca037c34287e3049a00040978e9516da141481e8b1f10c62de434086870cba0894ac7848b0c321e1ca6589d308c21adc7134461a1da12cc3c6857325cd08960008b6d0a0a2cc45a784c7163e13ac57a846104491416598872f16ca0c0c35b87a90aea2072230c48b163e2bd41858b6d1662000430c87871296240c4c789f70a0a140434f894d12d61adc63c84611ec125ae25985732675252e69693568c331e4c3d4942d16ca2f3435186d4844b0c2c5988b4f098e2af45428a4713e626045b286a30e5e373c9188793044a50b45e68da0844b1e4c78e942d03062f3436b82172dad04be12680df10ca1a04342800112d6122c09786870cba27fc4a588e1105a279430c8d2d002659fc03f80151de64d742838923044a49d418e885b07192386b2791b88c332ee44ef8c6701be197434086850d0e2194126886312d6122c097894b212e27fc30c8b11233a1e4ca6588e1137d2ee643286810cba279c4c88f9f13be319c65780df0d0a1a1c126886312d6122c097894b212e27fc30c8bb9233a4bc45138b151632089435b8e5315f5425e5258ac116662d447288731098e3aec112882d01e62c344f29643063a11444d28b67071a08cc669494b825e037c1268b2d212e20b4399894b16c1425e431824d16de037c43286810d0a25ac245861916361a1c4b089ff025e277c633919d17731e4ca65808711c30c8c07185db11c2187a4ffc24d01be1a04431868512d6122c30c812f09d615443c389ff0c7a1e4c0ab8a73063a28ac8dc882d13be32bc9788b67163244345824a2b96de2c6c8868b068c331a1c34286810cba41ec82994692dbe59fc4b0935d12be248c1128736825f25ac24580df0d0a0934432800110c61a0427586870cba425c9a79289025e186496380132cfe00549ae907d1772257c4918731098e2f1c1cf89f113be27944f48cb11a5a221c32a8d630a02194c15c869d1c7118663b0862305a251945158aa1164e2b9c5888bc7073e0fbc18589df13ba186490b86551962245c66b8d630682194c15c9069113621ec47788cd223a058ca6754658e6220b44f28d2d0a0e27a444389df19621864168865328ca28cc5388b1515d619546b1839f05723ffc5e08b990b4e131428054658f261cc441689e51a5a131c9abc5010a0b169499d412f94962b045448b3316a239445908af7044a1cc42638ebb05a22f1c1cf83ef061644844f29217014e34b428085050b4e04bc74052898c4628fc53e8ab5165a2d2c5788b6f16365bec4b09289178e1e4c4ef89dd0caa532c658891719ae021c6b190df0ca6029415c8d5b118e33b4435534f8f0e27fc3c99289237220b44ef8619195e4bc45b3528995e22dbc30c8bc6a12f1a1c34286810cba41ecb6f909692d7037c342824d10ca218c34084eb0d0e19744f9958f212e13ac4f9800112d644cc8dc882d25122cccb3f86190f2648c6a659230a51300044b59133237220b44f28d2d0a0e277466b89df1962319c27589f328ae18643c994cb2462004c9ae907d0b9e4a2432a8653124600cc6a2914f2dad48c69188086a5cf0b9c40e513395e24e4c58d5097a0f6414c009967f12c24d7483e8e510e0a257c49180330e62131c5e3839f0806277c4f289dd1962269466b833f1a8a207c4f8870d057207a4b8048e181d2506c55b93f3045a12ca2c0c3a9070d0896398882d13ba335c4f289a51a5a131c75d90df1a8a140487d80b30202207c2c09132832710cc5ce40df844a219406f886316f2064c4708b1f07ea425a8b8c22f0f7a1bd284bc865049a56f43048add0c6e18e454d81570c062a4c0e080bf28624d5c1a68ed7084e0dec1c0835b1fe72bd4a3090971e7123861128193049a18dc31c8bcf2b7a2a6c0bb86090c062a4c9ab933c844b0894470819310ca18dcac7971327ce43b46b885db011a187ca6a917108a9238643280df044a2c7c4318b79049a00045a78b31032618dc31c81570ca6195447089810ade35c425b85911fe601ac67390f5860a20727f9c865049a037c5988863169e089458f81930c72055c5bc86530caa238400089810c6e05bc9739453214a2c2c88687931d41238657a8b7916da2dcc55e8a85148e2d94b7a872f28ca2e5c2158bc120ee2382112c3bd01be2194126886300022d3c5b98b7916da1aac5988abd150a) (ReplayFast.packedGroup 6 0x13bc2e483bd063e519cab0933d252a5bf474f81e704460a44153835f06b20f8c06385d5071e0c14213852b103a097c3c98ce305962dcc5b28b79169e2b745858b6d01fa4a2445f88bd2b26457c5d886ff06e504f604980df12ba018c31c863710ca081443195bb2b56177c86c80c7005e04f43f487f10fde45644e282cd21761aec35c92e52c150b364e4831d1ca60e3424382070d8d04f6031970f0126037c86c95ab2b76018c31c863710ca081418f8177027a42ec9dc92310d761ae49fc84ed2db258e4b05413d80c64cf4049831f077a177c06380df21b256acadd863912ba3a3431b852f06622194102886309de172474f813d2cf61504b7e808900d64a540f3822305220a9c83a8305059e0e3c3c982cb148e2af45b98b6516f22d3c56e8b0b16da4a2445f8c67136a194c40542cb9062277c4f38caf136a329ca9a948b2a8e252cac987750e5a1f3c1438d651f9a23aa09ed33d0c7205dc2ef80c701be43644ae886510be1134979925b0b9e41c49ae927512c236ac6549288812704f40319303027a0b2c43180df093e12b4245886500c6081431b86391ae2055c04685af237a024c01782cd1cb25354213898f13fe28944df89df13d232bc63388872b8629548bc816f103a022417d824107120e3c7b78af315de1cb46fb4a55895a4af24c7cb8316f10b36031813d0c6e35c41658f3d29a9024e06f813d05964f9c04942cb827a018c9818063267a037c09e84ad0916219443182050c6e18e45e78d710b2e5bdc2d791bd14aa426c1668427131e2bd45bc8b4f15ba2c2ca1d82ca931f4f945c0971f13be27744f38caf18ce2ec465396a92912570c39694ab1bee38c4579948b06764f6a166d56128ce0a4419580df07c60b34163898e94ab184c025852a937f20c487b89bf1b562bba512c24925ed27feaba8ff315b926fe6d58d4d15ad25ae1508aaa8597077418496d083bf184c89d413d80c64a8406f406381be018c3428687002604f43f88fef03be12a49dd912f2a8605bc035830105963dca1cdc24705ff012c13742058e8600020efc6850d0e018c00980df027a12a49dd816f00d60c0408384ad1fde1fc4aa18f730586216c17c82471bdd04f603195bb00c604f434286870026037c3a787f10036041c2ef80e12986339c2aa85b1040904f603195bb0d0a018c3438013020e219434080df00c626fc34286870026218c2ef80c7017202f44e494af2aed041e00d886302f244bc196844d07ca3cdc2aa40638d0e1a1443180df10ca018c24584ad093e04f474a807f1ca2005408385cf00861cb46108960827b018c09e86850d0e037c254849f010e43d419093bb043e0bfa031c13d0d0e1a1406f88652b56077cb6f807f002a010cb6c892312be308400085270b6201ac8b886850d0e258406f8b8724b61a049ae88651d2a19742e7969d1ca636ac93a89dd13ce0e6c5d88cd7194e018a0efc13d2b56037c0ef93f919ce38a20efc13d0bbe031cad5868701be2e1c0ef868114de219432e886309de1724311896b29862724729824b090e021a4e4d6c51b1a5c7c99389df13ce319c653948b2a6a3d04968496b818e0cc4226831f1d3e2ee44b58387071a0d4c17683e292d725ac55e8b7316ca2de45a796f516162b745b69289117e22f47668e0719ae1bf47b6496bae3e4c9c4ef89e7194e2644aa3948b2a6a3e7c703872d129504f6343868510c6037c432813d091612b44b58e951ca2041c2e7872b0e5a5ae44b0496b827a4eec0ab80df093e021c3f884ad0916219443186870d0225ac53789c92e1627fc1258a25163e2de4b7a945e8497114412583270719289674c8beb2e3e277c4ee8caf18ce245c5d895c315861cb451c8df7295621047ba49c9a776426c3f880df0d0e1a14431942502e250642128301131f3dcc2ed496b827a037c24f80871fde184caa187f10d0a218c2268297047e526a09ec6870d0a218c06f8865027a3a54b6f8e51002a272402196d912d6173c3a785270b62155431e9099131d25ae00a96d9008641f43ca875d0a52184c512925a827b037c09e874f27f2414466f87c5208a184c3c98ce70bbe494c34285df213618f42aa801d018e2194431868112d60a946c28e9914aa3334a2b4d858fe24d3a666cb812e3e27c44f383f5194e4b424b5c3032136031c43288630d02037c2268ccd1bfa0f9c1dd830705da25ac52a4d37875a012c0864c79831e21ec6c48d84979b09b44ed82f8827b1fc4342868110c6037c43285d7131e2f342ef861300ca031c92981950c7a155400e8487090608c469b82a518f24d5c57a8b1f16f25bd456e839d02794d5e3f88df5269f1144899c3032ac537d689993570e5a5b1269bc0df0bae184c3f88865089a34dc66682e705da357c1dd800104d90b2e16682cb1be94c7653f8086a313012c8b64d7b9af62b3266ac3bb04e12b0e66a8aee94734624416450f8d0e1a1435e87f315865c0c51c850f13fd4b065b38cd916dd118623094f9002549de1dd826ca2b321940bb927720e12e76a1d9158932f1d5c98e45e788a24e520e9ce9917024d3c96892c12a69018e2eb85df0c26031c92d89971eda018c2e084770bce132c0e98b9ca6af4d5c6c6cb1f16162d3c6c68adca6af20b44f38ca717024b449c9934f95922b8c9448aea94ab2bd45bc957528762952973d4d5287211525c1cb8315ed))) (q (q (ReplayFast.packedGroup 6 0xc7c01988630d02018c32e8623168228bc5528b37167e503c59e8b2516861cc475d84c7105a03cc4ef89e513ba381c4d28bb119ae43ec59d870d29fa437c3e68291029a2bfa06fc68100c600cc168865d01be01ec1cd88630c9e264a1cdca2f154a2cdc59f940f167a2c4c5928ae90e62131c4be40df80c61a0432e8033089a037c43194290066218c34086852a76041c34087f1073620c413e8b80873700cc431865d0d02018c22680df13ba335c1cd44ed820e4fe21cdc6810cba16d4166c64f298909f619282452611037e5a08a2f154a2cdc59f940f167a2c9457487311d76131c5e380f313ca27744d28bb119ae43ec3868d4521be1f34119829101bd018e03186b5184d018e01986810cba018c43182cd09de081469c96b706461184276839b169216d413e439b89da50a43f8839a8a1f277466b90c72a750e6e04984bb2cca143c5a68b1516022d441cc839a8a1f431c4bb893518ce279ca42883107322c32276cb4116262d0c1fa8301071e0e649a38afe88c31fc4226817919d2324417392950b6220742b8912e87370fd4793430196822cfc59d8f271685018e34282cd040a34e4b5b810700c50b3e4318b6680c734e43f88303048e024c167839b04de26041dd851508a244cc031881c859f1fc44ed885b05f10b3634086850e8a5c22161cb41167e2cec5748b43073e1e548fb42918b82208c1cc8193279d084e1098dc084fb1ffc5958b19048e024c39084bb0d42373c1888b0508a24d82111c3250bcd07e60fc8d81173209f47f3414d864a053441441f98996486407f8d81173207e41088fe6829b4fe4b09838c81bf39bc57f40938e964702031c2c3054900f635e88888067018c04987e3025e05345d580df007a257492d8d25002a1c6443290711de6010c616935d10c639444af8033124608141d1829103ba20c44ef89e918ce221c11192c7233a195483f86530a4a0a665e0842b20ed088e06f803d12ba018c04987e3025e05346928bab002a1c647798043185a18e4af788df22b2031c7b8403d80c62eac0a680930fc604bc83e88631ca22194838863902ae2f1c4ef8917007a4b1c73f9412807b018c5d58865029a024c3f1812f20e2218c728907d073e100c6928719002a1c147798bc713be32c41a080c7067e083c01e807f01be081431c88df0e1605c48da8cd4829b024c03187e320f6022c06f95ef0e3218e4a18814d1032176c111816f26390536031907b0116024c31c943101be0a640a682cb8c0a176a14cc0930c72055c03187190fc64b1483d808b01be218c4328b1f16f22c2c21482cd13fd053606f814d10ca218c049863900c61c643f192c5040a074c83d84ad0916022ca1881572bde0b342ed971f0446277c4ee816f195e2ec40438ac329961e4c9788a2a83a7022c04793b50d7a5a620a6c06320f6022c40c80938d0e1a14340865d10ca037c10280630fc6218c04981d31d2a5b7c9798ef31ca20054b6c8f530522496c074861318e20532148c0152db24bcc4b083a303ba20c44ef89e713d232bc4c888870d3e1694293916d091612b42e792f10f2621047b982fb08d9074e04980df10ca018c10295ef0fc629fc0e9849f010e038c71385db0a36088c0b7863d0efa4cea147d2f1233a2d9a111cf1d00d60c047b941d394fe41ec34080df0bbe56ecb6594c32d6e400a049c1d301be024c24f84ad0916219443186870d0a1a0410280630fc63a5483e92f30026394400a935d12c2173c3828723124600cc4af8bc70d4628e471889df0f3e1e8410a96dd126d078e40a82e70f15074e42d88630446107c06f8093093e1a1c342868100c61f8c4328299059a078c0e98b1f169e0a3c165829113a50a3e06f849f059a219456e95ef0fc63c7403594cb1ee6536404385db104e031c05c85e72389074e34380df00c6024c24f82cd03c6218c111841f0532216c256868110ca08143f1828f0596143c04386c52152074a147c68101be018c3438093093e0b344318223083e12b424595ef0fc63c7403594cb1ee60a3ca6c80870bb60b3c35088270d7a031c05c820f0bce5b14b61872d1c610b3694793f51012021a14cd5ef102a0c04a65806b010e4fd40f182ca8447037c049849f095a122c34386850d021974432820500c61f8c3b088630c4640f483d905308c248745e8873725e639449ae8961124600cc4af93370e461a8c3828399080627744f38a3922422edc66b879f0f42063c83482151ab625544358d9f0992234209ec2bd04dd024e04988650d0e1a1409e8e9520fa4e4c963413d90b6024c34080df00c657bc3f18865044604f478e806b051e536435e86b70bbe44cc0638df51b1904f6343806301be57bc09e885b0531074e1dd841f137e277c4f38cb1194e074c063819f0c6a1e441768bcc859705bc842429980c6024c34386850fc6177ca6180e10aa2021c148c2992a5d088e92580de827b205418094cb0f0e01ac95f808681271a1c342865d10ca037c1028063207a41ec82984612dbe1cdcb6c8043073220c4293852913ce169430989911ad6496a031c09300c6037c31b8639027a12b46b8808d011e088c9f3829129aa37bc22a9453069a0c74729820106bd0a4631c80df12ba18dc6b891bd005e023c66292e68447219404980df12ba018c31b813d1ae246f42cb85af10c612b425b84a90c723a342978331040a) (ReplayFast.packedGroup 6 0xe641e3886d126e49ac0f491b29013193c59044b58e32021a13ec0630066178c13e8809096a01ea404c27d0066218c03186230e16572446887f1258a54f4327880892bf20b4418971f0e620e3c5c08b8515fa252e0258fec901316d42f182d11582292c5448b21161a0c441cc84291062277c4ee89e9122e2ec466b88871d4a0dbc34391d9046e03fc6c088090cce248e44f88990c9a23346ad9079078d23869488ade91a3178c5178aa514da2cf45a18b130fe24b14a798aff170a0fd41cc926f0e461aac109480b9b5620c41cc8b048fff0e6493747f7a86218e2385c06309691c166c78db70ca22f02342c82d13be30fc63e81911ab60aec15b8dc086d72fe4115806a85232bfc5c289dd19ae2ec44f289a513be319c1cc8aa5145e1a145748291126e0c4c18a86871b0247ec1b5870c8d0f19ac8f4429195fe0e645528a2f0b7e52c41489291099645ac568468588062e8c7048bb68d031c2c18f82c284fb00cc43185e30116023c03192652d421ffc22882f305d2118413e86870d021a14a194687a4ca0bcc04786bd03a62dfcb864685905a20c4b8f872b071e386cb8e468193be2774633948519d6422231acb4316262bfc1fa8399170a0c4418089df0d7a3d82287c20104610f1e1f8846505520f1a276c3f11781118635f8729059b120c31b427d8d6a4c4a031c6870d0a018c00a96df002600cc43193d6847f310483e4107806e3a02031c063020e00cc07781f98d7a1d243fb410780661a04431953b00661a040fc886300c641ec03d8001020e54f411f882d10621cc41cf84ed11c22b9a11fc0330cba1a04031907b03f201ec43180010c461c14083953d2a3e16d44ee89e713d2143c1668cd71322221c01d84bb0996400411f872d0c9e0d8c5b384612c86594c57b423f81e6092c7cf845104fa193c9a980f306c60b4457b86352ca63ffc74041078c4600cc32e868100c641ec03d870508a20b443438a2f154a29b459b8b3d16862c4c11f882d020e277c4f384cb098e319c6588991233a194c3c9878729962764052880b26a62ba2405c3f506160e7c8908c07057231e211fc7310e5a2c9459d87a91a6e4d4c99d8ad115d216946a681dd26e9041e019806320f61a0459b84510d0e197441689e513ba041c4d28cd70f2617a4a65881f0f0e590411f47058ec21c8ca9d951f2a7a202401d84cb09921c144168831170213b4470470593be27744f38c3f1762264463e8f9f0e092026287882d1062360c39883992b3a3d0c2304723966e2d0c5898aff07ea53cc1cc8b850622574c4ef89dd13d2319c48b8bb119ae221c1fe83c907963e0c0f8904f11d91c1689b96968c6b0e3c9c7427d8b6a20b44ee8cd7014a41a4043802d091627ca11fc5ef14a21c320fcc0630d7a309a083c9df0a1e319c5a1919d1625037e1cc8f8280c72194340803300c6218ca9d406380c61a04019810700f6037c000865d0c46218c0fc823f04fa13b64188d830732193c230cadf1a6e2c3213ec9df13ba279c2878cd7132254f48008f9f2c9230fc63e85b50d5624dc32780b1060e03cc1688b2121120c5c2288d81070e03ec1d48ade847f28bc5528a6d167e503c59e8b131686084c4188b8507462bfc69b8ad084270fd44ef89dd18ce245c66b8655233a1e743cd8d5b042624dc2f48319062e18d2109c8c7104617046cf82852a0d07e6019886300c61a04083807b01be000432e85cf0b6a07e4094c9dd2a7a5924355864f1c81041e0198863286600cc43186812a7600cc431844d01be1a0403180010fe21a1c32e8623020e0c7c2308705042620c41c7830304fa5c7c094804b1c3608a413a82ed047e5a1c1f1806706aa460a109c44d063e1c2c2da93e513be27744f38caf187e335c4c88c7d218e40048808f9f042654e4ac88f9f09da501a109c0f327ca0b445ba8b6f16ce19443968d8f0426179c58642138e5a132c07f8101173236045e0879904251c2e5528b3f281e2cf45a18b3b1b5613b44ef470588c21a1c34293f90f8a5a2487a968689db1cb4703410781be1a040318001020e07e6418838f170234dca9441078066197403188630b9e193c0318863006619742e789df187e31f44ee8cd7218e16d488089e713223e7c80080f309762ec465780df09de0b445ba8af716de1aac32884cb09921c145b3870b020e2c3407f810117b607e2083c68509da1134192824b020e0e3404382ed09425ac41f5470b8992132c187830d1b0221ac0ea89630c9a4aa2382c72d1b1e36dc02c8bc112ce2e642d5962a8b9f28bc5528a6d167e503c59e8ae91686100c1cf8bc713e2277c4ee89e90f3a1e6c6588cd7110e195443d889b1ab622cc47b85cf11f617a4187830d0c6b132443545cf904617041a0814d81aa077473940df80661a04431953b0c4600cc32e868100c6218c06f807b029a16d4166882d2a721cc43278b32859b277466b959d1a8a54f20a6ca2f154a2cdc59f8b3d16262c945a183f50e623aec263882d13be2774633891719ae43ec32a884329fa1d943ce8823079e443c87c40df90c60534a14803310c61a04a9d814d01be0c7c22688630d02018c00086850cba16d42e782cd10620e3c949863519d20f8c9fc8087252a15d43dd84a5281518d617682e718710b362da82cc8b9f0b344168529a372146e596839b8e662d82166c9dd19ae0b320a6c44d01be)) (q (ReplayFast.packedGroup 6 0x114c4be971b1751084e4318205005a00cc3118a2f154a29b459b8b43167e2c4c14895c9167a503c32986550562084c1d18253873e2b44574831d04a5084e1fa883113e2084c3ce829924dd0ac65a1948508aa2cea129c22d252251cc06d8252852300cc5a18b1307ea074c03187e910be109c2298eff2cea2b443a282910d6a57745d4429185863314667810f26990816016836303a6018c99e87ef2ada1cda016c03310c6188c102802d2a760ac4a9e864f05210ac658994f3078d0a465a18b2116ea274c586402d8066218ca9d803310c65a5c431820500020a44158864f073220c44ee8bb1077a018c3118b7516de10340168681084e2f3cac593b903ce0cac2e7823924b20dcc57b80fd11c1173e1cc883113ba335c4c78ac10d5616d4343895f13be30fc63e89e9110e279c6538bb1136a2e642e788e912ae3f9ca9a85d30aba25bc38292910ee22bdc37f92588b9f0e6441889e9110e47644ee8cd70b6a1a1c4af8b99115e173a016c6ab073220c44ee8cd70b6a1a1c4af8ac1131e277c61f8c7d13d2221c4f289a5136a0ef403186232cc62e6447489570d02109c342802d1fce15745e7958b12de079c3ba870597fa0ab42324685873220c44f4888723b2277466b895f0b6a1a1c4f289a52cc62e6445786ab0b9f20c44ef8c3f18fa277466b85b5260246ac18983091b024f42158c2b10c9e2c3222acc691b550ac632783991062277466b898f13be30fc63e89e9110e27944d28caf2a724f942da83bd00c62b045ba8b6712be1a1c3968d8f2cc62e6444f87050d0a10343f7885f084e47642328ffd05621e646e0440d83a655b47284291800200cc0318b3d15fe0e645c289e7194e10341488731164a11543408427179e562c129832b0442173c57492910f8a2b4495280c72511173e5a18331080649bc2e746818fde217a148c033167a503c22a8b3f16862bfc5c289e5134a598c0318bcf0522562a22ac03303a655b4b3a429184a60cac148440d80662e144ee8cd713be26d46578399167a188c59d868106021cb4412819113fd08160e98063040a1fa442f96eb08a9081601988632a76018c3f4885f089e109c43181d31442081439592f32b3e23447d1891f170220c44ee8bb1081923460e987e900c6217c227872b25e6193c39580630fd2217c2138033161a2d9c484873315be2ccc02584d90b5e39e429342058066218c51088d12b2220b44ee8bb11442018c3f4885f089e109c0e982050e723e8c979959f081b193c206491f8d6a38b2206c2330d6a2c34484925915be2bdc94c9290840b018c3f4885f089e0ef40e9864f105a277c61f8c7d13d2221c4ee8cd7176232bc2da8427158233ac5868b671ca20e643438d8f0af647641028e311da600b415c8fe710f62e6448f8a2b1e06119419e840c9457226c46e831306120862102ce51161a109c3f4848b092a2ccc10284d90b5e2424293804b15bd288603187e910be109c0198b4315fe20941cc8b852ba6277c4ee8caf136a2ec466b8a21167627fc3998b25179e562c121938694431fa401986b51f4608cc92c8e2d15d127fe2bd8033167e2d0c5368aa5145e188c59d83010f2a1a9476984050ca62f3cac58bc100b2356c0f3895b1b3e15743438bef222a1dd24e2c9dd19ae19ac4e295590b5527ce11695032a190afe15f82a093b308b41d9835893a71aac18883992601257e265895e93930fb477f4581863a16024e2c9e71322277466b866b2002069434f499384923e8a2c0c1130b01263e01d8037248229c24bec249270d258644f886b01fe28824afc667218d234601d803723f229c23f8c2870ee91c2e24a873310da00b410780c7238d144e24a802c896b0c249804461966212545b241d390ca074c13ec03310c650ca0f4cb3d15fe2cec396941483a707a43fd803304fa218c03192c52a763b5cb3b81d32a7a202c4ef8c6700c61c2c431803303d21fec13e953b1dae074ca9e95c905d2022c04784610a2646743c994cb1912207425a90811a5602fc31c451393ba2ec44ef8caf0ff63b5c0e995c90e320ba41798427258a023c5868b6706221a8c396839906de03cc61685fd09ce1464289826f2676083caea44618066547a166c9171011074e35e81d3102250820f4c03310c61c2c13e80632a761fc49628ed7084e07a4ae4953d08c2257c38588630066018c13e953b0fe24b1476b842703d2118417482f313ba2ec4a8f82cd1e861c2c03181e90fe200cc13e88632a763b5c17492c5084e547c4ef82f308c227745d882cd122e0c44404c3f5202d0b36ae4808f161a0c441cc836f01e630b42fe82cd09ce1464306827304de08b41dd4461806654f4405803300c6023c23093e50c460f1ca9e89df13ca277463389a5176252145608a4b16ea2c345b3831107321cb449b926b06de03cc61685fd09760b34273860d0e0e2b7c3e680f925f911865908afb241652121e3ca2f154a2d0c5898b3f15fe0fd45c283110732277c4ee95d313e2245c5d8879b0f3a0f2c825836e83d300cc031827d0e16218ca9d87f11dae0ba41798427258a023c04584612dde18e461685fd02ae50c426d86211f4618d40f4872b1a725a649be882702de0f1c4fa8c9f106256bc1c7941b268609b21e3d4852b3a1ccc5b341e9901220b44ef89dd13d2319c48b8bb1110e5214ace8a89161a2d9cb828ceb0622) (q (ReplayFast.packedGroup 6 0x453c21c843703ba1954329906317852eae063892912022e1c4928c3306822ea62019434970f2be4587901b16f92e0e74c8b8312522dfc4808ae31fa22bea5c1cf3f140624045c094a329392e0674c91a296ff24946198929121a3cfc7f192de944328849694ac387de40146b44349a61e0d241f24a6f9d324b7c52acae3159642b457d4a51a0ea01aa51cc39d1fa128ae303913117fd288604681c919f64caa509cb690236284c5bd49ff845e01aa4f1c7b91c510d26196834893a7083c1a344c58b9218548b48d30898313042628b9a8f033c2c4b446b38c822d0a134c6b3126d096e20190d282ab0c741d880e90c2a2e2c41e825b04d20e140aa91050f012746a2685d2938b2c048868b148aab57742aa49bf83921a3a267c87d129216d480085e91d02001c267497da47e48f24b4cb430c822d724b0c72d1b5630bc669468f8d1e00b434a49238b6e16d45a3491f96aa29245a44909843e090413848e187420c3c6e248d18d6a1cf43764857841e538c35086d8904b58d458747ff90460c5418985ed0d0e36023fbc8c102691ef65af937b01c638b4a1786bf13a11dc640188468e6f2be4b528ae1121a24a479c4723873a10d45188705921a062a37fcafb1b9a2b8a373c5bd23191a1642b88590399069e8aa9362834b069c0d2836e8d031ac449b463593c23b8a2f2cb452b9a2da22c8c461168116061cc91848a970e5c56e423f9de601fc11f45058ff64b12161d3b508a20b0a1a6c73f22c109f63cd879d112d099e676821a83a723ac4ac85e482f724dc68d836c82870fb414283c8805b2194016407b92022b1a031c48309c900ce49a85ec805b09f4016806300f64b5476b8505006618d46169587070220a206fc7bd103900ce0a18063005a01ec96a8ed70a0a218c79a854b2b92109c019808d03a639e42e78c2d2ae64de408b837b0b22037c293863902ae50c41a6817b22f220741338361137e277c2aecc67122e52147a5454b811a58fc2a095728a0b018c016807b0a0a050e03d806302861fbc99e4143805a050c03d854b0fde3b5a2a5c0632af238cc2a5855c828701ec01681430ff2153c639923917ea05c40bc83df01123c745dd4143805a018c34085fb185a01ec0468581112604840a281430002562c19588290402081c138468180f618d603185cf8b2e18da2c0c033005a018c73c807b011a074c27187fd173e33f42aec063179e0222282d2d51e7a3b5a23dd68115fd037e01986212b7901ee016806303a6037c03d91f51c1d1156119896908d50ac61219222853304548ea41bd876609b203dc02d00c6074c06f807b2316316203dc03300c600b40e980df23ea218c76b81bd00f6200cae487c909760a6415884d32dde18e42fe81750a1a010c11086f4856312ec14c8dc319f61bb214cd53d27ca0a443969550852330c441641ef86c638420dec02d00c6074c06f91f52e2d037e009968e80f700b40e98063179e55b4b47402d806600b414880df00f61fcc0de802d0522018c01980df00f62d040e994290d7a0b0c9da907103861c6421387f3163e00cc5a0863f0a5e0ac4a3f8af516160c4435e8b4f0b6a50ec1f7865103de47bc14c42b185622d9214cc3ef19620cfc1a086bd157a2a14523864d042e08549f08d5b2a4221ac8cf82431a3e11ea0f7c31112160a6206fc02d00c63cd406f41bd8a9e1af45f889e314ee2a7c39040df80c6074c0168455005a037c35b803310c60a443b080630c4654ec0de85052b9254f438c951f0066188c0f7838f17020e6494995ac8a0b00b414880df0d6e074c3f987390a09037e03181d3005a037c22ac03310c6383c2298f9281bf188c019802d0ec20a4443180df2a761154a9e44b58622599a22ac1bd2a3e07bc1cc969683df16d441889df13ba27a461f89171762335c4438c7d2d2e263c4af8687062210a475295eb23b20dbc11c8922837b2d0c3918b1315fe53cc1fa87fe81bf00cc4318291005a074c03193b50fe61af40f784270e323d6c0de86350e8a39b439084e504661154a8f80df10625c7c1c7824326463bda06fc9dd1762037cb4b44559d322e0441889dd1762193c935440d95d242ac56843f7841e58b21e3d31510610b0e9da87f30d7a114c0f742b18f62098c373968285333a9411993190e510a460168bab0522113c019886303a63e4a148c0631c1e00b2147c3950969084e44b8d5b10e6258407f9142840b21ac4398d5b119609fc1fb81fb82c60f3a016c03310c600b4a19412981b64cc2016c2130c9e0a44016886316de07ec0948dab1b062f1c5b38adf15ee394c99880db277104a601680630c46218c019821305222d441028b2103f615ec0468b7516de16d4094864d0ca20a3c3fb9330851f16d435589df126e0c5c18c89dd06ce319c6578a8914962b045b3872d05320a3c718879929e90a664ef89b509220a64005896713890a66248800b10de256c5cc855d05061f3c5f241fb90c600b40e98e5108a607ec6c18bc715be160457b41fb80c6074c4318033005a084c1488b51040a3944229885f101a200c3e485b52b92279409489a50b0218740fd8d710c6d07eeb428b7516de1aac5b381fb0e5a303c291429190c60814016803305320ac40e987e900c6217c229829125e50ac6395882d13be319c39c94848533218c102802d0e8a074c03187e910be114c728829190be) (ReplayFast.packedGroup 6 0x144417d8829040209ba704c30907222df421a8ac11512292c5ae8fe118b624dc0968fdf07fe100432188969c0f1bdc5868af706120e4421a8dfd02420fb423389291202417c1a04dfd88b21a0c81341219a7a37dc4618e510536195c2eb849d024228aa6fbc59d09ae510a6facb0d15ee0e4448f80f515be2df421a96af121a24a45018f391fc205041f68b5d16ea1d6c46180ed1a7a134c4ea86572bee0a6c22c845c9a7b17ec2ff86830cfe2a4c7798d3d09a137be3a0838f161a0ed457b8dc50c0e37bc43285dd16fa03d46fa96f901d937d660d8e6301e619745c14def8e820ed46f7838f10ca03d43038829292202f493985d7094e03b207acb0d15ee0c2407a4def876a1afc36086b529ce371460d886501d93716432891e9b1b18548d2491f923e2d426c2d26b16420c445864d398e3e48bcb464d2f8bf20724b004d258e920c74662936f2d81347e1da8de686f304549b3437786f20ddc48b8cb1084e358c1f7830b041e0f241a08277018e51c4360820c844f1c5c27082490e7e1ad4acc8993254601041938ebd1ec6089a68dcb1506e624347994d0d8a6a1f343b64ce3894e177a668caad005a2b12666c6690cbe2c3c0168b0298e72fbc0168bea89db0fcc2764c7187e249c262fc6bd1c5929ee97c8ef2930f03cc662491f95be333458647139ed22df2166cb510c8a2d1a00fc01f07560b342b18a11009a1d04677860710ce219418e8bbb26c25b041248c9b021a08a48618427038e1af49a680f3017e116c150936728d20fa43938f8507da12ec3898f51123e21447b4491f940628044bc8c671b2a247a389cb5125ea304c2f742cd803e0eac433831d0e8233bc3c096c119360b3405f934c859b326c31c863d0bea16644df401f97761d0461e8867003e469c30387812d76547c1668713290a39b42708c728e2727ec4438c5e859b0ed44338741187a007c30396970f025aeca8f831110ca30b48d3860b009a08a45608a4b15122b7c5a18b7d072e07743268651130e34444278f130cba1f243898233153e0db448682cd16ea31cc2a88bf08e27219c3a082731afa1c9c181956f09c64a14389498794062824486888724d63b6c23542cd9252280c6de884f07e2569200fc8670e8230f44328bbb003e18543c096bb2a3e5a5c1668b7d28fa48b49f684bb18e10b3643288670e8230f400f86150f025aeca8f8c2d2a762eec3278b452d260fd43348a011dd6319c3c98cd12909007e43288671776007c5808b0f161a19a47a18645192e2c0c1668afb20561e4c6688bf4859b0c7c41493a92b7643b4897401f8e8221944338a7b059a007c3ded6bb0f01007e1da8c972d8e0134861801f0f7a2b7c3228ad52b2a2f3c4c3401f96a219145a39595179e007a3decccd0c8a33a43de8b5f2ac2177a666cb7d27da3332166ca7b10ca30b44338865059a2df45a98ae12c6a2c8a166cce315a62b7c5668d050c8a0c4450082cd15a9338e6718b1519d319a4666cccd1a09338e1cb831119c62d44a758645124e0b345a34ce39a0a37846cd4a7b9eaa1d0443283b510ce338c5be8b5315c2193c1cb8b45192e01348618a7b185a58dc5914ce38cba34444328a870d1a19743a083b510ce2eec5008c6719c62b5c56f864f15a2325c02690c314f62b341fa902b1b2a1e4c56d8cd18f0e31ca53dc68d063e20a435f8cd114f5338e5048887140625e448684350cba0e5c0ee8c7908ce53ac1f6831f27e23c7c414868f28d25b9a66acc331fc13336501890d12f231e24e2cb4d0f2a2712654c32127b931e677d8a3098e71d0473686bd14fe389c0214c719cda33ac0414c5f8c9e58645684c399a222c02618c6691a1930be811802d1799305e57f8b37168a305c59c83571826213a5e6cbcd12462cda616d0212856534a607cb192e222c825facf6b16190dce7c1947506e52fbe7a68b7c97d72d545ae879516b12f6e599849516cd2f4621a8b0297772eec19086b529b92eee5dd8bd108fa38925e8c6b50e8234ba5e6c9231d912efea158f8297771ad43a08041064653725d5c5d528e12b0e1848ac29753459c72b83e48373066c0dc81e09707344421a96b5140529be74c8b830cba2ffc0798e97217e031c5378b7f1703198c5814a6f94de317c5c04b838c0e49445c140f596fa2b7c5868af716422dfc85640ed8c0e176c30380f50cba4cac5ff80b90bae03b423e8067096503d6303883d071e219c5d58bbb11fa30cc07a8b7d15be2c3457b81dd086a2ea423340f5977624044fa8905132223f461988670c0e20f41c78bab01ea293c5468ac516d22cd45708af9161e100c0ee8f390ca61a7c21984310b4e195444f80111ab503d606388670c0e20f41c780f52ad2453c6888ba314462a64565879f0caa2efc9cb4bbb90ce181c41e838f018e2eac5c380f5009a178c5dd840315be2c340ee8309086a0d0c235820f05f609bc11991c3121a280c5d44bbbacd60d041a383092c3e0c3c10b8a6115fa2b2c0ee8f391ce610e421b88f1116a227c0859063211604d207aca5d143e2a545778ae715ee2b2457181dd086a34442338a03140e101420389991182264409d81350d3e427c27e80f509fe21046ad919f0da92eae0638929124a24046198b8717562ee66888ae29757031c4948901170e24ac4c889251866249c6338bab0612587c4288a6114462a645868afd1596))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c31c830b07de2d7c1a088fd06ce16f42db8b531cc62d12132ca13203e272408783af16f60e3c5b48af9166a1ccc41989df04ca11241bb8b2284cb2da44e48a13203e043c1d68ae1075e2dec59a838f0e6620cc4f48887009a1b0421382490e8a3a04393826521e609ba132c7450462472413280691d72207427185b2821f09243a28ec11936071c7219367269a1b04393811d021e26049a4804d2e3208c4138498184921d1439392f900260c0c08689810a2a472440e49c99426407c1248745074e33149b0801f084e390c5bd934d021e02e457089c906b5284e12487450d7e284c1d3831d1c864d82509c74504921afc39284e109aa2cd43908e8108fa309c00e8a1716d22be471c874504921afc3908e8116d21c9426a8f5508922c8c59a8a1710ce0ebc41e8b7d17de203c8ce8d3b13ea013430a8a129eab2be43a282490d7e1c9427084d5166a1c84740847d184e007450b8f5115c238e413d811a9c732dec3998e389ea30eb49c04e3996ee1a941cf883313be27746588e3916460c2c1b383ef185e436c1a04e39864a3adc1c681c1135d253600e86c1263509ee3ad839d0256219c99483af16fa2cd4026840303ba25345b48e3916e21cbc13d4e9d8e5e481a71cca171a762ddc17d8d95241e11b24a6c1dd10ce2df420185c90eb60ebc41e8d3102564ca4026810d166a0e744a6914104ea09c45b882fb102a0c14120846d1d3a1bbc49484af094e1adc4bc806b010a410c5af816f277525365be9329166a088432a865303ba2df42018ac5151a293c7b48f55120a32c44808991124e27d49028f3908da109c16b894d16463ffc6e6889f0a4a356a4a6c325214e2f3c6728f3128d109ee4338b7d0caa194c7b481dd080617243ad83af107a34c43039329166a0e7471c8f511eaa240c47e8cb1134a335c493846d05f609cc69d823316e236a4263881f0d5617a43878b770cba1f2413d894c9eab083c60383471646031c7338f538dca177a7a8c3af0eb6450413a827105f62054119846d0dde24a43508ddd1b5138e60ee8403075e2b145468a4f16d238e48a0827504e22dc417d8233098e11b4a5f8cd29c7307742018331041e44f44948f39084e294c11882a71c71035e09c813b014e035a3f3c7e50fce004a7a6c4d3171d14ee046853a891f21bc2478bc085ff1d7417f4f4b863e0fa27a0c31106122c842088af69e6b1e2c2cd878e9e6720e42fe4f279f22344277dc447244d3bce27196b326553b6e5d38c9a9daf379c0264ecd884e3cea764c3e907c6070c22e4ea5889e113400940e181c202125f0c30917c1385e38c8bcf010903c60788ba889f30a7427c427b8d6e385c3d491a90f121e2c0098bcf04f53a563eb843d109d265e3568fd2843b12b44cb413d843a04f4a6d4e9389aa148e24f85229a1717fc69785fa845f1bbc376822f095e01aa3bcd6b32c0115c635e857125621de25dac6030bfa136c310408983963a4a043c5bd1a1502160428089010e004a3bcc7790e3d010e3a287e10d7a21a43d5878b0f1239ec38f82430906010c5da80692a962a7a5dac74510d21eac35e87e10f161e2473d871f0486309caee80131d2a08cc50b8b0f16f60e64035851f16460c445da4e958906010c033806502ce4ac454f92cf0c720cb478f4e8d82d618f24edc9db04dd3a063f687eb002539fe26c8d5e9cf71af489a4e7996362c1c6cd8ad89cdf1af47ae4e598d121a2c26d809300250bfe17f92769ca3310c5474e4187523f1a70fc7e9206d386e6218f3e9bb31ee46804c13a492304c1ab4d0b8ce6342c924418d842a00140dd833f031a3e82693c86f206211c42e94a2588a2114c512801280830ecc0258757045a4a449498fed1a660c8c250804097d3012c7eb81171bb206fc69342279326089c124871717d2071c1c484e1273d3846399882c9c131a2c34480129c0f00dc01c8dff14c137de42682e510a1336e1d78b0893af114c009453b811e117225cc3ab06b508fe2eb85db0aee368a03fc73f1bed004e009807f1ca1004e009886326d504863d58a1480ff004c9b5802d19b5005e2de86731f1a17a423a853a802b0e7c0c54013897241c411f89dd18662124090950f002e00540098ef300fe344442889d7251635fa090c017002a004c32e8669024137f635591de9bef1ad43924df5926a279c6d54def86ae19cc7e14c818cba2a3a25cc013002a005c640945526ba37bc92d886526d612e467492748e470c243914def990234f630a89d49903005400b801310ce4f5a340c7411cd912e643283af002e00540098e7b064a12e212dc43507220c2412d423f802e00540098831170a0e7c11f89d68a3f019414a92da840316fc340412199024d7207ac0f50f0203bc9bd92872bc903d6b378201123e2b7c0ee8b0d072e2df421a8ac114962bdc07a8309077a1d3441e8def16de048448696af0da208dc11c80f317fe197469e8b75288a147cb4a86ab18b60ffc2008a09136a221c23582fd11e223cc4738e1f178134f6b179051145504865b78af715be2c3421a892914063ce47f0814107da2d745ba8dfd024108061008b6f1c7a0ee46f74201840227561dc8d0884032d9c35186f7161a2bdc184839116fa10d456f891f03ba03d46fa8233046e38247038b750a3e224c0a08c5b07da175c5048caf1a7a11f44fe88871bee2754273846b0656) (ReplayFast.packedGroup 6 0xdca285c749075e3f3204fc175041a02fc11982490c22181c433802d1b66027c285865705f22be232bc02d10ce181c48f86111b66027c285860710ce00b432b890b121a319c5018403065e210c68884352b021e549f54657861237fc8e184c48a1736cc5868b0f17ea288c5308a9916122b2c5718b0515fa2c040ff86a50fa61f440ee8ba3080627d44fd8eeb120225e4443843925d2437c329846d2402228c32a8d5b10e6085c154830d114d0dce1398271129a3f0a04fc867005a181c1b98b0d17ea2b8c0ff809f17450dce303802d10ce0dcc26f850b16fa0cbc26286dc8a170c24aab44df886a2be21b9c25f1e5a0c2417ccac919d22baa12fcaf916fa100c39b41ff999a2c020bac20d05f207fc3f687eb02e907fe17c820d0e9238f41d792870fd63a040ff89c504be3914392425f86e6097a197caf917de2e8a04fc9ef186621345708b53013e2c3a12fc24304be4a0c31f94530bad097e0bb832e83ff0be43a48e3d101a07fc12f871d0a5507fe3a4820d05f22034749880f1d021c9426f8829250602142eb851103fd137e10682f91d020dce0e296f085f3083471e83af071e4a1c3a480bf09be0be44ed81750e8e1c8438f82330486097426a8085005a219c07a8a0d0a1620743c9917928323c6432b8c2d06e6467437f8d1b16450dce61689f513f6243444383732d49283604291b70bb9276e26c872704be16bc295417582ea004a17cc4df041a1d2471e83af250e00b41238093269635f47c98a8706062f3c22b85d705f214444ed44df8e9208344e284df011e091cb748d7c938b38f41d79287017e1d2401680ec89bf08343a484df1f26175c876912f2a8505d67c986c1104e05d494181cb1eaa26bc9f385d689bf1c8438f824309be023472244df80265accaee84df010a2f3ca25455d877238f2106c0ef17420ee45068ba1077203bc3a4802d26f63324106855d18b6333c22d88271d8108363a4808f048e35f439386bf041a13922aecd8701de1d24016937b10ce004c00f8e990aba1974b59867f0d42505c79f8a03140224c4633948528f91576016937b01de2e8400f8867041a4054a0b8c2d0aba28044e28f5c9b0f00b40778ba11b0e1d249bd8867003e505c197865d1e7e280463394852d2e33ac590947d0105271679f8ccb138a4fb2197c08d25063e4c748832e99932e84077802d26f6219c3e4801f0fda3a0462d8cc91b0f183c08a8d869993505c68e8a0118ce52147004c5b805a09247a88ead23e91d1e3a38cc8974303bc7de8fd318b62e849a586831d01316e016937b01de3e847de8de7185a219c0268c5b05f63f441c795e5290a27ec44396cc98b701347e98fa101de3ef46f3874904e60e3c016937b185a3a6443394172bca52147768c671072316a7e9c02d26f603bc7d08fbd1bce30b474c88671fa53f46016937b01de3e847de8de7185a3a643a488671fa209c47e9c233282e5794a4289f513f624344438a5524ae3d127e8c30501de3e8411882550d82203c6be4de78e920ebc6f396e5009a3f368a08d3b1f870b141184fbd90ce3e84016937b2bca193cb238b12920f2e8c2019597120d38066758b431642380457b4fa1803e03ba7cbc3af1c793e4e35f86c101093e3e2708a669f070674164835508393dd61f484d105413dc63a68f709b6736ccacb8ae28ff72b7c5868af7168652b459047f98ff21fec009449d803a006c6f3860b09a60ebc2fd85ff039212727b8c6bb275d3b5e3aa91a72d160ed476b4b8d84862e32499c30b12653dbe26391751a893dae3318b389ec72d2c4408b4c9ec310bc58b4f5d99962d227add24915d5031606280849eab428cb8a4eed9d323bb457d411996460c2c57c403f823200fa1b9c37314a91d1e305874709b62e842d08d0a8f8b1d3c3e24e39a29649546044e138ce63d3a6e9caeb1f1e19a45fbc02d15f1284e35b965093ff007435d8bf693931ad4116834d18da2114ad843238d6a384a190c321064602124c0c0e507520d6a481c50b27a5235e25d871690bb168434748338cc6330a34ac9ff06b1146633480f31aa50cb635b87a91f790a8e32f8dd284cb4c3c848420d8e92469a09ec32d010902fe1dc8562817316740e4801280671d145b48a1704922ddc3528a13203e272457c810f071e0ebc09e838d01e608349a6811d023202fc5a993670e4e12ec05c8b23061600cc2de8b5f0c72167434a40b984921d14509901f027a0e3450b89c9021e0e3c1d783ad041a4d3408c93670e4e12ec5bd811d16a602fc05c86c101e626bc8b3830324f208c413785190a22177461791fa841b407c1c680f316f61c9439084bb1d02047c0e081c916a647ec2de8980806700cc499413d9426407c4e4810f075e2dec1d6838f16d22be450b8b770d4a09243a2842704ca1c943909599184e5a643e48eb710ba070c591830b07de0ddc41988d71ac60d047cb820f018e2d14a38820d054604f402685190a22175a46bc4bb16ee1a945628a8d149e240c47e89b9122a0f2c1e4828504fe0a0c46b89818c722d7a46bcfc50b8618bc31888d702b615943b6483387de0c2c213893111f6246447e83c91ac60d0413b820f018e0834a384377871e0dda132c4271426407c4e4810f075e2dec1d68ae1071e2da457c8a1716ee1a9412486c104ca4be44198013088e51ac5914833a8e211240e181cb018e)) (q (ReplayFast.packedGroup 6 0x39c46524f5d8c0e2c54591866916362c4426387471a32339458e4d199dc6280c4bc8ddd0bde34646524f51aca24cc49498d8d8d7202123a3c8650e8e3d445918ef31eba2c4457d8b151b1a33a45664f5d9ea22c5459186690e8e2bec58d8b190d46289c54e872f098e39847ae89791bba17bc86f955e9ebb2c8c7a88b150cd254fc3a3cf51162a219c5908b1b16463bcc58c86a3144e2a745328efb0c2a18445668b11009a19a439784c7256a39843eb801112f237742f78cd301e608cc6048ae50eb60ebc74e401193ea00445018746941f19a45018655141e2eb46fb8bc29ea33bcc7a88f558c0e3bea7a8c86716422c8c7798a6f8c0e219c732966f1b6629ba77dc75b1bd53bce58980ef0c822c5a776c64f2cf13b0e30a883c9d530ee427a80ee9d27478c0774133842a04cc8a64e91849206041c64e878b1a0b6444f493b86420d7a24dc49b127616aa737c86516452f7e3998e1117be3b4a723d5d12cda2f0a722c1dd1971390632e85f91d0e213271ec02d10d138e61d68be98c1a2fa2715c30f01960d0a099c81f104604ca247d0350dae1b5410a848e9c4f1afc36094e69c0300fc0b380c49bb71a8c7b74c8f9ff2323a5bfc36316fd1c161c88704920f0cc44834dd1909248b251cc30b147132861848ca098b7178c62d4db981c653226d4cce91ed12b0e1c88ac2977f0d8c5df4d0d803a3dc23f9c6ab1a190bae016811a807b1fcc01e41e385d6078a6d0c3272795361e0b993cc93030c744c04a578fc239ba348c3251df51a2e18e8e4086531fcc6ed4181a716038e1938180810b038c042416d82da02120b3c167010905ce0b98084823b047404240d981b2021206ec0dd0109036e06d808482f305e404240bd817a0212060c0c1010902ee05d808483030ca404240a5814a021200dc01b030105f600d817c803300640be41238032048a094c31d02521a2c344808114ad04a618e81290d22295e1c38a572afa394a348c453010104a6094831d0d22135c95c822d1d511a46348811d2772394a348c1290bfa21943104129863a390408b845308a24e1434881290109354e110826b04da1d5c0264505811e022c34785049727012c5c94d1b96ba197c5a84d0bad562df266dc4df15c533360ee8ade9993351459441259c56049262dd02529fe17ac6a280fd159d30ee7138a7301092f3e85a90a901092f2e52b8a53010905be0b780849743154425393d4941b16d461d883093f304f467249d38b6a321a09ec32b0279271642386f507da274a3fac0130fea2222453d09f2551224e0749472907316f48f8480d818e096a382c70524b107861c3815302a2441407381e0822304449a647ff9b723bcca4884e11a1513ce82f825a898b175c2ed93bb0952368a197d6d52aa5097e0168b3516ee2dc435580ef0b922c3c4338b7d23c60134b458b690e5e59bc69884c504be33d472389a10cba564a12fc0ef23c60134b45802d03262dc20dbc6111c19064e37b802d2af64f9407788670eb613cc30386150c22568cab2804d0e5e1bfc5bb8b7d15c2097c1da822903262c3c18e8cf31342229c6d44193876a07740168b770f9a1f3c4338bef16fa2a34527862319a21bdcabd93e501de03f40c98d95233a194c32a83ed080a2c8c5e093f12b0a0c7c5cc815719e619ac21981b684bf1bdc077802d10ce13cc30886072b4655ecab2872f0dfe18545708b7d149e188c66884c72b420cbc13d839d080627d4587825f120224344bc8433227e5b6a279c867005a1bdc077957b0c4634241c783b9076a0ebc07a95a109e633445bb8a8d17de0cbc5708b0f0f9e1f344fd81dd0612100c44389071e7211b410b84f788663b0c17e44f38dee56843e58a811572290c66d8adb04b633a40638e971699064e1cb80fd16ee1f343e78a4f0dee27d44868979192e1ffcab2893117960dc425f85c10325101e016809f2af6219ca2287950f961d6c10684071696181c1b9883d23220e3c1d78ba3160e513c63395fa880f027c4339445005a55ec3e987d10f961d6c10689c52aca20e46e3809f0cd21e548158b1b0bc64f9456c8ce903ba2c1c44983af064a13cc4068af12c1e38e41209687010a156c2a29519070e109c7758d53080a101c07d8d3489e71e5427b84f30d3e26344c5899918ce1b6c6ca8ba3041e0fb41ac8af0938b4ca45838d8d19d22b6241cc09f0f9600b44338669288a55ec3ca902b16361f4c3e8820d107227148c88b9708062e8c775954d13f210e424984f1132234d44edc1db0d3d271633483b523c60c7c56c8cf303ba262c500869f0ca6332c32a84f1087234d4202954c907319a43ca902b1636203457883b523c60c7c56c8cf319d225dc5008b070bde4934665480da0562c6c2018ba31dd627d4213944f12f20ebc19290d08dff00b404f956510ce55eca22875b27ca08343e587d50fae1bfc8c888391b8e2b6a37fc02d013e559426387d70faa1f2c433957b288a4f9410691e315b61bfc67480111612203438688a7846638e46e88e26901b2694502880c9073131c33486ff0caa453c4068a03133225e46d085ef01f63be2406ca4315722a043a3d62519951bfe33489f513de25e46ee8c330bde3db43868ccb01e62c2466d82332c4d1b765b58b2f256a2d321b9c6072cdd027e00f820d017e05d4308804d0c0e027c41c83728caf3a0439343738e92) (ReplayFast.packedGroup 6 0x2fbc7f18ce926522fd233ac83f0a465bd41bb85c91fe5173e2de867501f617aa291c83f0ef236fc29189dd186635542e7883b255e1e7a291c5230c9e3f4a291c0c31fa220c41d1839f1f9a257454144d389a6148a171c70d05c61c1a061c83f01863ccc43444f5875245ea1d5c3b322f5030e41f867b0756030c7f183771eaa03ba1d5c37701de00b40618fe309de03b63ad83731cca03b2061cdbf107e030c5fa83ab17d600b45f793a30dba280c6ee8ce903263f34aa984f48dbb20fc0168bef181e21421d5c83f01862fd46df84c70dba3b544bc8a031a222862061c83f0cf620fc36e80c315060eac18e8dbf098e0ddc9f2802d17de34645b1872f03264ad236ec6690cbe31ca061cdbf0dba1cbc5b183af098e178c41f80c310ca3be43a38bef064a346236ecdbf0bc613bc1bb93e5107e400c3ca886517de1b7437f867aa00736fc1bb93e5107e21945f7957b2569303e41f8865181d3ae6269849f03bd36fe1bb8dbe9cbf16f48f04377907e19ec41f8377013e5bd26b3c17901891c7617e846a86ef20fc1bb8bf50732173c5c289dd18662ec438e8eb91e662fbc9d18d051e263444ae9884f19263f8c32e8e5f05a20b8c0098df309c6359a38ec83f06ee2fd45c289dd18660e6438e87789d7320fc1bb8bf51d723f8c5c289dd18663fe45f786451a222fac32e95f89ff31fa45eb4eb9970a2774619883f1a0a1de63bc8bee8e3b20fc1bb8bf50e3a0c4421d883113ba2ec48e58c9310a2173c337879f8caa397a38ecb1d0f2a2c622e7c79f0f362d8a229c59d0b9d0dde79984531fc61c741bb84ef0f261d140188edd104e1afc75c84e52006007c1d7810e9e6720fc3bcc02d0cf5114e2298ff909c2038c7999019071a1d143bc4f339ff213840718453023e3572229cff9107e138c799801308a6112480288689e673fe427080e3107e094422890150e8a1de41c48f3310d140567fc883f08a22fbc2238251084e1384071865d0bf20e241c7883f19165bd4802c01f0e8e030c5414ff98e3a3b72774c99b023a0e0c35f87289dbb1d14b4f4d7f904e466a62cc2511dba427238ece811dd23f8c08f871d198a2a0a38ec83f1ff25bd43f48bef1d023ba47f1811f0f920e7c322883117d6277462c8c3309c21c7442780e31afd3ba67748ff9803e2a0c41f87ed1d02030c3a38325089219145f58177285e26ba774c83f0fd22fbc2f18e810f920ddcb7a8ff90e663ba2801c83f0fd62fbc018883f2dea400c41889e9110e277466b82fb0d7e1b0441387eb107e0924393859d200a03cca9183570c722faa802c249198a0e3454184272435400e3f583a3073e5a440188fcd15063ff635f95b319890dde1bb8fd0981f19a45f7467b8c8a2faa1bbc793107e09240c08ffd06ee3f8c08f84db01120e321bbc3770fd220fc5f787c90f263ff40d08093075e5bd41d38a83075a3f341c7883113ba279c2b58c33194e213c4268427086e19ec7488e5f01e607621bbc83f0f263ff404983a71506100c1d796f5071e060412480310d821afc01f8831071a277c2248c6706ee303a7fec093075e092497c80131d024d2c434868f263d024e12492f903021d0c7608c9b038e004c74082e9021a024c28a881c9ff33fe44188ffd022633141cf8a829ffb0e8c7e64ff993ba30cc9f5884c873746e41cd4deb8d0619fc0094dbf96c21e545b540c3907e0ef43ad886517de030c7f18ff917d608342dfc6071bd629ba061c3fb061620fc33486450c9e19545f5809f27ca3ff45fa843b01062a3c2e085bf140624044868dbf01861e545408a431f493ff63278fd3107e19145f5809f0eb60ef41d78ec31f9a42bc3744ff98eb620fc1de86491fa6181c432883d17de0ebc5374de19bc2304227ac3b909ea501a7f9c0ef0c922faa50cc86517dd030e41f802d17de2ac451d8a791f9a1e4ca0386150bae176c69080c3018e2a0c12d8a1910793be63348f9d005a2fba3bcc4e109c6047c7db811c84d30c4c13445fb875a3be2088c5ff0bf6045408887789df3045c76d8c9b09c2038a72fce5f16c61e8477c4e5f8f3a1e5468b467d8cfa397a7f1cb4d0f2a2d227e9cb3f0f2a2cea7e8cb2f0f2a2caa541ca8315dd3f3656d879515ad3f0e51a88309f7b3ef40e080189f7b548c0e0817c9f2702b48704f7199ee1f549084f6d892a1ccc40f8e311a9e085c10a8fe50ad6356a7aec73f00013bce21a80148cf319e49564de789763b52692cd251bcd3bb61d782269d53182c6f5450989161422738c3ab063a0e1460481c724d12e9e0e38122901b29fc04247479dda2c4c3a38867003e2c843228b17005a2e9c40686071ce120365d38afb10ce2c843228b17005a2c8c7768b130e8e007c5728a27153a299440685da9ce32c5457d8b2315ca219c5908a27153a299430a872315992e9e7768b130e8e219c5908645162e2e9c4338b210c8a2c5c3a386b50d7a027a5d3c74110522e9c0714e6f8bbe175c30a8364974f39bc2418ba69cdf42849ea863708fa1de24f6c66f2c551d1e7798e710e8e2c544338b2110ca29bc59147479ce21d1c1dc8acd15f633a473747479ce22bec3a38755163627b45888c63162a21945918c2d19d2343c56685bd1d522c5a738c7470eaa2c6cb7083af265230643038b11009a2c542638865164619a47ae882701c6129c37687a9163a3b8c5018ddd102a))) (q (q (ReplayFast.packedGroup 6 0x4d9482242eb85d608947b442eb844a0bac016883d0e9232c41fd830b104a295241ec83d044a00b45b48cb1195e0fec1858b7101de1a8c41285d713fa2952412c2250c2a2b842e48d3104f6209241ecce1005a089441e855516a620fca0b861515c22094016827a99c3089441f88650e2520f66588c6707f620fc1858755107a0e3c6e68c0706821e4c10780c70dde1ad42ed8c7981de1e025e1c6ef041e26ca404c4c71a3116fe03b8162844b245c633830b174610bc3c995a9282609dc7ae86c90186193c6718225167a03bc351904b16710896217891718ce2e8c7ae86c90186089418588090cba504c0ab91870c461e4cad4827719c6061c2b583fd06ee32c465783fb06620ef43ad85bf1e9e28244438a550c221854347964b2822068439786a319c224dc6ad80b5198d295641e85db071e3bf2112c3bd044a16fe3ad85be844b1d6c1858c6717461e4c48b842f2b5209dc7ae86c90186338ca0981870ad60ff44248377195e20fc19883bd1f0a0b347a78a03141225e46ee8887044a36fc99494112c96131c3978f670d460b8c2f78e6119c229d456a80fb178508967a78a03121a3d746338917085e504c0c38ba30ad656a418583fd06ee32c41fd8a55071e3074603925f1c0e356c0f5822494ab3d3c5048887140625e448688c118ce2e8c48b842f2b523d7432783fb1b2a504c0c3856b06160ff41bb8cb106620ef4761967d14aa416463c904f031a19144764ce38d7a338a7aecc6717460c2c48b842f07fa15ac1bb9413030e32c47da8c1d1136301cad488dd1eb93ed66338ba30f26193c1ce8391071e245c2179413030e15acad4830b07fa0ddc1fd883f0eb6414c7da8ec315fd3ed668a86171d862cec3c08fb501dd414e565926714b22b4456b8a1b2dc227046ad905d0f460a1488987671b3e24c27dac717132618ec23e8fb49ebb07ac10d437786ee191466843778c9e2a947ae8abd0132025c65883fb061610bc23489251866414c063834115860e7454c83771521414e74b8ccb15513d76029804f00de01c4028806d1eba345c04c80971962319c1fd8dcd073e358c23686cf267d412e31589369ebb20ac3278aa500e201bc0368053009e01446588c6707f60c2c1de8645155a37343c98f5d2096177c245839f095a20c46038aa113ca083c6968eef22561ad43988d34a097031c1a2820f1dde1bd435b93e6a08b1b2c88d503d805a29d2813c49f06ca1772807c75b23c6403a812c3af17763d440775023875a00ba810c17907d1407e23e8a66a02f519c7f7863ca02b4a4c35c80daa00b1aa418b88fa97b3209c1838bd89d1b067474685510189400eaa09531070d3fce06e85dc9fc70b240ce806a9fa7038c4144fd182f218f49238bd29e2f3c5c59b4fcd952e023c759459b8d6e40b43d894e30dda3acc25584a1011e2a5c2cd46818976131c3408b709f5f176c2eb80e70f6e1b7a7d0c6bd29211de6303932b0bfe07243bc4f5381ba176a7a1c4a713f1166e3c5878f0b36154a799c3e30892111c0094ef981f603dc5cd4e9d944a4d826dfc3b11d853636042835a9a9739647314d25a15e23fa686c6bf0d8202124e8ccaf187e274436c4915922a2652639c32514e631ca3c2cb810f0a109c6308e1698e7399c8548e1702f21a4431e91870026493c4d1463b8e763eba2aac6070c16183c78596bb0e8e03bc41f94170e9231cc7a1843b1f4204bc04f86b51a1a140c2ba85550f922e9450488870c9e10322aac12f013e1ad461387490a06004c6f58fa31f1e352ca2382550c7620743dd8554825f1d2435e81f90fc2140c6f5812f0025338e3f0878a98e73bb46924c6d89221b62607c82b0e5a010c5b84bd397a6134431c863d0b32004a5e9c17717a52fd633c889f240244a25f6d09b1751286650c835c972f0354002965a97034e743c285490f5a18f43c38178950704f491844b9863a12e250ccce3064127ee35d8d8c93ef129c37949ab863e285463687c301d64a947a988288fe304f4414479f8d7204723bcd2d32b8212cc2ee46ff833a0f9a36ec2f7290519d656a80cf1671123e3a48cce88e71afc08e41758cea0e3c0ba8563159629845118a9916122c1406183b515c6100c35281dd172e2e8c4fa89f713f62664480915b1372221c36a92e9042a3ce4739846d11e223cc16b88e710d6123c2398d6d0fe119d60ba8b0516121a942b18acb14c2288c54c80c30eb61b74583883d0c0e18445808afd009a19d42638ae317463a744fa467595fa2c1c5848645160619d412f417582ea1cac37f861110791bfe37f8b0482eb2c140ba86ff95fa1cbc58386dd813e19ee3228b0282eb158c4328611161e030c1da8ae3174627ec44389ef186613bc2018acb16123ce40ba96611dc62c0432e91fd170105d621b843914c22a645848b0510562c1c39a817513562c0c900889f0a6a2fb22b1c61707720ddc57e8b0516121a942b18b070e5e219458787cb256a399458046758f964ad21bbc61507623422061c83f0a465bd41bb8fcd0186185c7e8437781863f4441f85232dea19d47e99329107e148cb7a80c31fa219d47e9886517de04ac0ee867b06ee198c5f5865d0c2247f21bbc0c31fa220fc29196f50c221d6441e838f10ca2fbc1bb88410c8a3a5c9408beb0dba4e8c496969a8dbb184467792b28cf720fc29196f50cea3f4c0618fd110ca) (ReplayFast.packedGroup 6 0xd6c2df950b13d2221c19e463b874e1d5c7a845bf873e2a541cc8a9907462a4431d8ac50b7e2ad41249361198a1d145128cdd2446253435f95b28b7f0e6454c863b158a00b41cf8a9507462a442df8aa90d16337422893a710c63f643c045bf8c7633441cf8a9507322a641d18a91071e025c04d865f0d3e26344bc8c9f208636ac4168aa115621cac2df9015266118ee1cf8a9507322a64038806f00da014c04b804f0136014431d8aa90cd21a7c4c68989193e30cc3408d35105a1cac32c468190fe4d8232cc097013618ec55486690d3e2624619898d193e0e7c54a839915320e3cb308dab1572284c558463b873e2a541cc8a9907462a441c7807100de01b4029804f00a233741248d350c761cc45f48aa08c7701b4037805100e2013c029839915320e8c548839f152a33741248d35071e368412282330d16109c42480970136308c4d28da7157220b44ee89e71866264462e869f155a197470b94370c71189e62380e28b7f1d5cb2844f7887e038a25fc4032cd510fe24f85d6883f5aec556433d87da59aa197cac51f3e19a42aa8aa884f71ea4671425fa05a1ec437694e30ade57820fdcb7d288a4b020dbd5b30189064e398882c82371af48df40b5932a27bc36b8843041e0fb49f7406190ce505c03089d500c259bc03080b525b2219c38940b590ce1c4c03085db018e02d459195430a92154408d8ae103ba06dc57c80eb032601aa0dbc27b15862c3a0c9c3b5036e403a08dc86723c6545c06e841f1e3a01ac1829606816b018405a89d515c102d663980610bb62c3c03083970256031c4338b7d2cde230c57c909b1c2e100c31e8b870aa232c43f889270c4e268a030c11b0b9218543088d3115c22cd4030874903262be4433827b16fa2c3c05a96351b522c8c04f942f1c2e39ec340865d04663c1a0c9c01f00c3046c30a8ae103262be413d80608327219c08d86110c2a2dc45be864516be0ed4026875b03f60c748128909032631cc5398829010a29042ef93f31c95064e08d8611166a2da439783b50b9234c45bb8193065d07ee3ad811b0c22185402683b5045217246988ae10c8a2d7c3038b0f04be58d459188df17022a1c64a406196e22b845878a4f158a172430386111a622cd40308989124a23f445e81fb136643320fdcb0f15c20e4c1988a8d158a07749448875240a0cf439b846d086213da064c5510279018626380fd07262ec466b8dff133e12fcb1180611a2502d66c98615161e17246988607016a2cd4198875508061cdc2198ae1161e36a4b1a8b2308060e4c184883f0662293c562843d16e203245c38ac7018e083c2ef81fb094e4eec0b881790d762fe2064c4c7072623f44828bb119ae329cb6d80c9251110f635a96f90c761bc43c9820f120d0fee35a871713260dde7e981ad8906200c23e8714816b20fc3089416815b06b4056802706ee245c63383fb061619146e682b90ad621ec41288cd126e10f405a800503d628a2133c4c119a506b613381ad05d62dec65883312a223c3a21ec0ad122e56a4a0981eb087906b66338dcd0ad602b415c802706ee245c185842f2b52504c0f58187113627040d68937087b18ac05a41ad85721b2c3b387a2816b02b46338dcd05720fec2b58377004e226c477889711b621ec46689170616086c6ca8289016a058c03b81ad173507ee3d485be815b32c418583fb068a009473e8377122e319c6e6856b031e07ec36480ad087a21ec93088cd116610fc1d089370ece0f241e781ad015219640b1443f86ee319c1fd8dcd0ad632c41858345004a07ec364818f087a4984056826705d6245c5bd86ad161624dc21d843e8d5b099c1758b7b150a0ddc63383fb1b9a15ac658830b068a00940fd86c9031e10f49308d5b015a1e4c73e838f122e10bcad494131fea0a140548b6d013a1d444358093044e1ad4237931a887f1d9cad4443d9962358c185891718ce0ff413382eb085e2dea056c1fb19620c2c1fd834518ce063c6e68e7d05d60ddc48b83bd0b9a02b421e879d055e0ff41e781ad0c56058c46588b101aa0e841c98b7316822d6c58586b717422f3a21ec0ad0b9a063c2b5802510f622cc88f41fb99620c2c1fd8345031e009473e81fb0b9a02b488f8c6707f637342b5826706ee245c18588ad1166231c43d914f055e0ff45b483cf087e18ac0b141fb99620c2c1fd834518ce063c6e6856b004a39f41758377126e07ec1d080c9150a2d948cf960883f70c2c49b8c671b9a030c3b08cb107f60d140c7856b004a39f413382eb06ee245c198843d16ca29e45b4926129320abc1fe8a17079e2d8405486af0d5a21dc43c88cd116623bc0fd86598c92035221ecc6707f6063c6e6856b004a0ddc48b830b229e453443d889b119a22cc4778b970512192421e45bf8d6e3bba21ecc670cb2373448b830b0b9a032c49b8163035a16fa0fdc43d087e2a9c0fd45bfab52504c2df8aa697374474ad449fd950a291c5cd48f98d6e521a41ec0c70b92312405684ad0bb60354095861f0bc623e4004821a84cf191401682eb1efa0e7c016883d18ce195451b83fb1b9a15ac1bb8cb1180e0ae46ad88c71136237448b8266907b00b41758377122e32c463383fb061619145ad8a370caa37348a78d950ad6193c5e0889b112e23cc47788b1073e358c1a086cf172e20bc64c939685d7219417548258572)) (q (ReplayFast.packedGroup 6 0x141c53a8a61006e218454686f10cc62e0c52e43938a0e29d45308393071e1bc452e8e07121632c4324901b20be29b2378c3b50725141e1c983b510ce2a241c9838f14ba381c48582eb0e8e141cb5d4393826e29f41c98bbb14b90e4e09b8a7d0e76318c38a8a752d76299468a8a5914da033c18586f1007200d401b839324051c5609b8a7d0e76318c3208a6c8de33bb45304659826e3bb453e441f806a00dc0ee865886e30eb46d041f78f763c8209bc6f114ba07dc542803900760dc4544813714c20e647558a79083e1cac398919914d1107e0fb8a85026e29841cc8736826f107c53886f114ba1c5453c837115121e1452c9331018e07dc3ac8a85006a00dc09b8ca713ce360a3c2d331074e368406d86b91ca51d66542838f074629646d0933101b61ae46ec471583ee2a1401c803b12c10dc61b88a6d0e2a07dc85e473783ee2a1401c8037105e27944ee89a517624b84ae74715805a192453a437183ee2a1441f86f114ba107c5388039006e00ec38a8eab14f21cdc4f289dd134a2ec43ac8a6111420dc453288210e1a38b439889fb14d21d9e30290ce8eb307dc542803b00723aac53c873713ce329c3788a5d063a00d401b822d26622e2c063813714b11c5654283a307322964530868b283e3f62378c6f1151a00b453a88630e291cde0fb906c8de307dc542839f0de21c4662a8e068de321240fb803b00722a141cf8eab14f221a43dc883113be279465889a5194a2a0435b87510dde083c7338d6314c907de378886503ee29e44338a89151a107c538803900761c4466989a9122236bc2aa8efb14c11c4620f8a71006e1cac3978a691bca185c1d78a5914c2077421a87a28de3219454681f714f2107c53880390076297437887cb15021c44669872f1a3e29a2388c86715122a3420f8a710dee00e401b89a9134a2444502871114ca23fc8968a750aaa2984ae48cee8e230c7c20f8a71118620a4361878514ea198c7f0885114c2109c08e8c748de3219c54486a3007200ec38889a1134a2814711884f109a1d1c213865d0cc629d4ac98b81150112fe6ee8cd283ef107c5388867151212fc3788a5d0aaa07da378c41f14e2141c2f8ca6d10ce193c544450790ce2a243aa860718c65b841c78a611c0e0c2448584031962295225fc867151200b43228a74883f141c53a8715083e218c546441f883e141c53a85bd097e00e401b803b0ce617c44bd8935134a279c6528a810e6e2a143968a790d6e1ea437847378a0e29d44338714883f141c53a841f0e2b1914544441f883e219c542441f8a0e29d42de841e8a0f141c542802d151a00ec01b86690bde24d44f38dab14f200e44bd89a5194a2a043d486b7097e1bc68b08bc714b9141e37b80ef005a2a3425f8039007619a4283897b12fe25e44d289111406329454086ad14b2332c21386f114c23d3c63987468de300b45468039006e00ec783912d14ba2e043a346ad9b7e34145304507805a2a343348037007617ba25fc039006e00ec395850714f2334c4d38935097e29d40168a8d0cd217ba25fc4bf150a1d64534803b00721cac2838a7919a6269c49a90428a0f12fc3a68a84897f1bdc415800114ea16f4395841f975e44021dcc6bb0d723fca197c31323e508960278cd7200203fc61989d310a237dc1b49108813705bc0624097863a09249b083a7198a390c713835a812b0a7414a817302d2151c0354071811602347998ec880df219c5ad406da8fa3742029c01f15d9014670490e28047013c0118e84809f025455e8225083e2ab40778cd1065e0ee4554806d00de0144038804f00a634d404b809b0de23e7c6618715131a2ae44a78ce9085e2a6454e9329064a2a842838ce50e5e345a20fc7370d590cbe04a8abd044a2a441978737158219141128095157a2ab47498a950c2a107c77d8a98883f494439b8ac108060e44b358cbb20350ee604a8abd0772219c56043b9812a2af420f83b5152a0ebc54c830907722a441c78403097e24a448083411a86031c74b8aa4883f025455e841f0e271d6c631441f844a025455e832f954a03bc3208aac844b025455e8225003e2a52112c095157a107c54c8f970ece2aa438987371582212419787151316109c11296171539107e389876715521cdc5608095157a025c21a839126ee1e8c493892501fa08946198a91153a492405f841e8f470e4465047678e6e2b0404a8abd0e921d9c7cb8c3d15322a541848391097e100c49489010c9e295455247679582025455e86070c9e2a9239bc09510ce2af238ac09701361bc44e78cca812b0254389ccd1158a218c356c645158116fe2ef84af094e003449d4095812a2a642df84350d591b2e4fd85de8d5b2f8caf5433d82da01aa04cc38520460e3204ac33d152a16fc04c8095012e20c435689e713d219743788ca7110e2aa4b35846b097e0fb41f7842715822a7419283e525d6426c5488139027603cc0678aa50bbe176c42388290c06143437046ad8b7e424a19ec33d0b7e1ab418e8099012e026c4f389e91322221c34f966b08d60fb421384f50d162a9455486410d951bc632f86cb8cd23342356c5bf10610cf654885bf012a025c19e8ab12662031c655433d952216fc04a8097067a03cc32cccb502710cf6548831d074e16fc04a807100de01b40298097009e01446628d352a16279c653813b018e) (ReplayFast.packedGroup 6 0x405a554c6b90d76036a553c325154e004a0fbc22d074e07dc94b47bb8f761bd2550c0b302092a765278a3f0f96290a3e0c08b02ee2a8400e8aa90f820c7c4d781cb0c7e121c41447c195522a8400e8177155a428431c90170a8a2a7498787c1108d2ab65548aa1003a05dc55690170bad2ab6afc8e3d0c2a42845548aa1011a35c42ef8a9d00ca0d92554d6ad15412a9e22489ae954305dc5508638954b2dec5b493c516e12a86552813d0396072455090a0954b04f4afc81cb02ee0fac7358d86954305dc1f291670a923cac746806a953b007404582a12142177c8dd8545261e395a4fcce3313f2361a4a1c4a713f24eea455c389070e08cc455429d853a250a54cc1790c791e6e3ce879b07252a565a7951b0cbe00b45ad4a918c66228c3238442951b52cc2fe4a8983b60754543ccc707252a164ee8cd713ca2694540d1db0bd929f66648b5694f339e45a54a7586aa0d4c13a4137826e2c9a538c40123ad29b657585bd15d90cbe388839284cf19641c94035806a0cba112c0350449013e01a804f04cd27f602789fc94d3013c9304a65806a013c7b64a61806a013c7794a5d806a013c77c4a59806a013c5fa4a55809e00d47434011809e00d40084a29809e00d47234a0f809e00d45074705806a013c38244f3806a013c2794a25806a349a276c04f09d90636027818c898300d402784c0802b013c01a8014802f013c01a8016899f00d402784ce942700d4027919684b700d4027825a8e47013c01a8722840b013c01a82049417013ca7a4213806a013c109427d809e09f24f7c04f279d041e027810693ab00d46cf49cf806a013cb3949a9806a3e924d3c0351f35268e0278fdc933f013cadc498f809e55c24c5c035009e423a4bfc04f006a4c324bdc04f2419258601a91b2929f00d46c4494d809e00d4aed493b809e00d46a0415b806a013c0ad418b809e00d40c54911806a467a483c035009e48020acc04f006a0562482c04f25f9238e02788e2918b00d40278f8c914700d47ef489f806a49b224bc035009e125a44dc035009e44f244cc04f006a457244bc04f181922560278d8090fb013c8a4487b806a40c243cc0351fc921de0278fe690e7013c01a8faa90df00d481a486b809e00d46474825806a013c80847a3809e00d47d44785806a013c7ca400b806a002a3acc03510ed1cee01a886e8e6f00d40278fc48e2b00d44394711806a21aa378c035009e2e62356c035009e228a32cc04f006a227a2fdc035009e21f22f8c035009e226203ec035009e01f2283c04f10f51366027889a80b3013c02c4443809e225a20fc04f17810e4e0278d5a8637013c01a8894855b377caa9422f8e5e2b6209bcce9159d04be6ee89792c46554c56b40758e9a339c1174073806a0c6a028c389174e0e1201dd4ef163d00e658f8b15141a2c4a01bc04f006a245c1888ba5151e10ec7dd91cb088616347ca807d016602bc47789371d7e0f441569048806b01cc542803b14c20e642f88073150a00ec530839900a2297401b8a8d005a29d401a8075029e29c201bc073150a00ec5308039006e10d49108df280a301cc542803b14c20e64388403b80762a3409b8a7d006a01cc542812f14b201441c7839f14ba092418e889318824e249a3821f002656cc283959e80a30144538803b151a00b453a80758b7a01cc03a8a84825f00ec546802d14ea014453885bd00e62a141d18075a22e4402028c03b151a01cc542812f026e29f401a86091fb22874028403b826e29f403a89930f921cfc01d8a59006a0eb47a88a5d00e62a141cf86b5106227746198e231cce299203ac073150a04dc53e803514f20e4c534873309b201d45388df114b20e8c41a841f13ba29746198cc526c2109c71a8ee880eb01cc5428a79072629a4399807489b301cc5428a79006a04dc53e84d9198a29741cf841f14b20eb464d8307064a038c532847d07de312220fc073150a0e7c20f44d980e62a141c98a690e6604bc0398a85022e29c403ac82d13ba335c03a4393826e29f4124874b03020e4c26c84d50bf600ec52c83ad200656cc3608e42807701cc01d8a848bf704dc53e818100e62a1464d838f075a17c21c9c13714fa1d2c1248073150a1c9446287270d7e1f241c98cc51d223b6c52e8427075a213c7978a58872701cc54295b3025d00d60398a85006a04be52c803b8746107a01ac65907262a345368073150a04dc53e8039006e27944ee8d2d1762335c4c7811114d200d453c873f0bf6298421a8df2806b01cc5428035007604ba32cc073150a04dc53e87450cb229a4418882d071e1ccc53c86b5073e0e6452e965114c119660398a85106204dc53e874500e62a141cf839914ba29841248cc51a6e4be4a9845f1883e2962283c1370e8a29f2088c74b09b61834088439394da00b43208a74825f1ccc81c4075806e00ec2f78a490cd20e4a039c07310ca2a32039c04f025e29c42f8813714fa219c544874100ea01cc01b8a0b007619a42f7897712f2319c50186530d5a36b452c850714f2007c32a8a5d229e2f0420189c71b2a1f6a283c867151204bc538813714fa00e401d86b5177629741758f070e8e399c5304393a07a2a32097c867025e181c544864f14d904be1c9813714fa219400f8a8d14ba141c53a812f013d141e09b8a7d006e198c5c18f9714c10e4e32c83931512)))) (q (q (q (ReplayFast.packedGroup 6 0x1574118c96901eb093469e860710ca08c407a424d846234f46e2423184623d545a8423194222dbc1a88efb0c2221945be85e32b3634f4026875b046208cc1264231875e178c02882c504e208c4604914b084e1462126ca1116de0d445b38efb0c222ccc397886516fa19a42f186a327c609347b789a50b7a28145ae8ccb18e6528a562c9070725284669e8351003e142c508457f8afe290632c95d6942334f44328ba10c0e247a3a9cca901091d366f08fba8e4b1b84414460b839602021a8c60b16a20d444328b7d27da1c9448f8a1116de566c3a6832519ca2dd41d78d188e9b182c3a988650e4a247c56f874d27da2df43a394a31e9e28244438ac52c99284639288650c16247c56f93ed16fa1ad4733874729463d3c5048887003e59323a9c8650c161c9448f8adf0e9a0d4430d8cef15ee1d4c3c047258e9a1c945868dbf18f206b635a96c1199e1c5c0d680e28e4b21943a6860b27da2df45a8835116660d8c21a8a1115ee371ca3e8d1100da343c7938a0309762dbc350890d1bae1c92508c8650c162d441a88b3316fa478ca3e8bbb1a1e2dba3a9c86516fa30145a1460b8e9a39943058753075e318c63c47539742181c63c460b9cca2eec7768ba10c0e1ef43fd435186a21d4c75483510c16185c5d0435186a22194b1d891e86a30ebc4328a4106a22b7c5be8a1116862eec57b8781180b5aecaec874694832904308896981de25a2520cded0c2e3712485d37329212066045844f135d123e35c847f0dd910f60cb8fbc880f049c4328f8486ef032c068832e824f00b403081270e8e0ddc0ff875b087a007c6e982eb121628046d7951d04661f2473d8fa3080e323a21ec75b06ee07fc093874701de371c21e8dd305d6249c6028d48887b1d6c0778dc706ee049c3a3865d192e0134b45843d14fe1c6431c94a5288e206221ec02d00c2323c061840721950dde0168061024e1d1c217875b087a03bc50b8249013e32ac6be83770e4910f61d7883f005a1d6c03081270e8e10bc1fa865d1b8e4ca4026810d087a42a424788270d6e1b0ca528c511ba608a4ad5808508462902628c75b1b8e0cc4874448fa1521d1c01680610cba20a47e9831d18a215446e981571eb21f247f4443d8eb6371c994804d005a01846478cab091e4fa40a08a0118ce02b46ca843c891f0ebc3ad848f1a7532ae647802d00c232ac9f486b5013d32ae3ad802d00c219743e58141140202b4ac9843d9ba640949f54127824e5aec73387c10cba1d6c6e391110c7200bc31282072cf605e2093c02d00c25aec65a81ff024e4fa43a0801f1ba60c246e3843d013d049e016806103fe10d4b5d8cb5191e1f0432e87cb02822804ac993eb0e9a38cc65591e3063e38b409386b913f6359a655cdc7195532d632e88c31c2d32ae0ff8435180a374c9d08ad2994330145a54c8f969a3016334865f00c200b40294bd3acc622524f7c9df13ba265c5d889ee8193454c0b8916f01922f4a4cec4dd1d950ee625683b91c51254e1d695b3071124fe2178e3a8e47136447b469791721ab2279c403068e455c06385e10db10b1613882c504e5054e7bc89bf0d1e06fc0a944bf8cc619747c38b3915aa3f645814373880a14944f8406f832e1a42029c82b00de1e040298d3d15a9014e3918aed003e014c3918aed076a32842798b5516ae1a8c3978373168e131c25f9477041e177c24586d9132a26746028cd712a6334c28082330d2e382c60444bf96ae1c8c576812b192e01341da8ca100a60dcc5a38c8f16ba131c2798b550e5e1a8c51b875b10ca24240308f85010a4ad47308e710fae12fa029c72315da325c0958053127e2d1c510d28114423a5a029c0530e4704ac279833119562d1c3918b570a1624fe581886710ca36a45ae450badca142a391ccab168e13cc5aa86a3146e219c4328b5d00c23e14391840316063f041d78427086e3d84650893f0e5e131c73084bf846612fc0084cab946e219c3038e9716ba031c43280611df6096c5814ca190562ca47458e0c99334b2c4274c8f905601ba5ccc60f200d13ce279886500c11d5611987c91f4513ce2798b3910ce193c5ae44f3991e2ca43aa886716ba212460c8ad509e60ebc5628c6315da2d1c7c284031f82109c7b0832519ca2d6479d880916ad13ce6478c19009a219c5ae84f315da2e64b4544f395aa2c0c51b872309e62d1a647c86716ba28dc30b8c7515da323c581825b018e439433a4c8f90ce2d74994864f167131d64338c970f013156047808b0d1d2c9e3568c2504752a064118c0519ae2a023f5d0371cc6306c3a187eb1a5d28ae57e8acf2c6a2c9a510ca2114550c9e4a386ac80a30c9c028495592aa0e4a623d1bb0d2530f6071838c9847087ca3b4c0d863a13d2603c0850bb52fd66748ad697d3545c3db450b8a164ca40264bcf894e04f217cc2f915c5122635f848897831efcaf64baf8cba198c31b8b5a943303a41d9822d143117de2fb80c48f7712bc3dd4ba78f92264a5d2cb812d152e8643280f4891f203c247437d81c60df40624b9b80ca037c1628bf8973308b494383b51c4a175450c4b978c462d4468d94c51daa1fa45c3c4bb27612e063a88ac5874e3d424ebc45113ad2b0e7c186f29583140c740909500252af63a79054957340a457c419f81ce067a55ac46b0566238a558c1dd0746485441a4aad82f2) (ReplayFast.packedGroup 6 0x1dca2cbc85b058709246048b170fd2218c7d18b5d16aa27d41fa87ff13be319c6ca919d16b21e4c1618a450b2e0ca2604c7e926792fe68c985d30ace12441c98715061e3fda229c42907de0c244ef89dd1962245c5d88ff71b323a9c1a092350796032c0d58163126e232c2dc8714887f10fc229422b8eae08aa5f6c7f1162d2f662098096979f10fc6034ba19652014c5ad8b5714fa3aec39884c7103e03cc3868233074e0e2a3b9d36115d91c167d780dc8d630c94799843d887a0faa11ec4030e0a0c2411e45a18b8224da2c2c2f703961684009433d8612472a16ec2dd0b0905d60ba8ce4812b0a6c14a80950026150c8f5833c8b0b1dbc3b986b10abe16144aa8538955b27d43ff4a2998de301a4facf0b00a62d6c4fa8399160527d64fa831d00a62d6c5148b29071e2e045aa8e110e66277c6798b59142e2d5c35183a315aa03a45c5820f1b2e38c2514c9f500a62d6c4ae83a315a9283e3518f71145127d60298b5b073e2bb2020c757045a27fcb288040929703e432c443388661bc2189cda506260db2162c3b30eae252a0d7c43d07c502a61f7830b077a014c5ad839f13ea2d7c7b081a31c463d3c64980a908ce11940d48a55115a06144ef8cb1122e0d044358dd503b60774839418580a62f1c5ad40a987de0c2c49489271202245c1a083c91baa0b7c0d780a9030a0b120d1c3ef06160e7c5018a011412240448b888706820f246ea84671aea11940c482d3034602a464e49f580a62d6c1cf883113be02b44318b5c919f23c417e489b88960c943f7885d137e07145d0480583ba2b5229ec9dd19ae27944d28c15099214f446747ff80a620c45ad47878ba62ce239ecb71005a2d5a10ec5d329e2034a050c4db0c0501fe39e86b519be339c10e807f09aa0384050407f8e7a12b469986b519be4ec403f88051e5119ee32e92a11f0913961c18e42843b1aec10e44538bae176c25480e100d511163e08787027a05e41f591870536004a064c0c907b704f47e8432d8b7e17544fd86f284c701f422242098e6237e20fcc7451cd90306414885f0f160f6c3c5878904c6082454d84a70182180a0bacbcf17b103b63518cd305c62c9a008cbf9159600443a480ed1602219c00f8b0d15c6193c57f864500a600b40ba87c11d0207e404f90c11f665be4b798453173e13920fcc74903f21af473687f108fa2e7a0bacb0f15f630b47df40c9819221143c340ed81da219458740ed909200443a48867161a193c57f860714de03b435a87ff0cf503b64338b0d0c9e2bfc00880ed023605d2008cbed17f2004464b861115c6219c6028b0c8023219c6048b01160e2bf42638bf9009a2b2c0ff8bed14462c3432286530caa014c0168b0f0eb60cb41da8fed160a05d4351872f14fe398495a8e190fae083c008899912f21b5c2f787a101f6099a196cafd160e2c340168b0f17f22b2c0ee8a2315c636cc2018fc1185a226c582832d125227d4507852517450cb6719890112f2316c411833f0682083c063832d0bbe129c556489b88063f0421c84370d461cbc73086f10022107c10b889a98132fb45fc886714422fb43038b0d17f2325c5718c0590ca0baa5fcc75b1b8e2fb657f864f10ce2c325ddc31d17910ee630983b8881712bc2054ba19e62372c1c64b9189b63082554c38f2ca24c9a546c23908620db20d2c9e9110e27745d88433034a119a4ffcaa9276500065dd8b6d17422e4441889dd186631745ab85c91e9e19749f4953900021ee44ff92d70c1a1aec35c8a8c93ff27fc31b848f153652cc301469b8b521a6c27684669777478c7844ba1a89e529c5d08b6f17762db48f196329777513ca5384270d162e845b783a922ee20ac3278b3d1a4212bc309958e97430ea48bb87c314292e465c88a192a792e4650c8b3d172219045ab4b91943203bc5b68399160e376455fcaa9266127161cc830913be32c41a089e9110e27745d88d75157e3ce422180a7217125d61cc8435188649bc68849438612450a3afc07d11ed17762ef80c71389158e0728aa917f11476396896f1af246b21d8c0ef0ac618541d88974898b20ec3e88b6a88b30c3c0b042eb80c2100c3278efb093a11641758a21080d0bae17587470c9e100c030849d066219142ed85d700a6426c4a196d2893b03bc5688aff1ed62e4222ccefb1a120e3c0308459080e0bac3a38403066220fc2ed85d7018e127c09e8bed084e2144501890120362b2c7e08b0088b320fc77d806108060cc4537851500c220fc77d875f14de127409e8a1d084e14ec22c851d098a47f432e8eeb0f26030c115c22b20a9147634985fd25a6176a28ac49d027a3bec86088c3143a57f429d845900261f9c181829b17421d7c976918f04de207428a851d299a17725d0d02109a2311ca9185fc943b2fb42ed42eb80c20ef41758efb14023cfa12dd25104b5284621a8704940b19e433b865892d31c544ac4063abba018a1b7c0a706dd1fee1848435216d1e7e50e8e088abb138c77486028a331e7c73343518faa0832162c16311921bc214ecfe115f909c6433806c849b06640f2423182e60f92106c6791bee1bc207ac241053901b603680f50f0101b603680f506a203bc50b820c80db03d43c080f500da08c4b5d801f0ff501b607a8c79049a183c3a480f510ca2df41388e6d097601b2138c0f506a2027c3c0424d9742)) (q (ReplayFast.packedGroup 6 0x2ad44ba40ab81560dba1f8c781004605345e88b5d029e1dca0a6c3a906c604ac0548b17063e008c0298b5b029a2d744fa883113ca27744d28c3319ae1e042e4895d097e2144213868b1d822e845a3414d875202a49998b168153008c424805316b602a4576814d16ba0fc41c7839907462c0c56a831d113e232446a89e513ba26946198f4f0cba3e1408b8cdd0c063314119880519ca12ec5ab8ca516b1235618e947700a62d6c416872b11aa27fc94848d580a62d6c5aa8dab1c223a245ab8093165123260298b5b01522bb43cf8067045a2d544028dab1c222d5c5948cad0125227e0298b5b01522bb418e89d916aa20144168dab0e56025c5ab480596aa014c5ad80a915da21244f289dd134a30cc7a7865d1f0a045c66e8e390c0633141198b2909762d5c1cd8cd28f3f0c74006898114a1118e217889f08c6232420f82a921051a561d4831d001a260434a403799260c4401b80050f090fc60298b5b004610bc645805316b605d41f8842f0cde1a6441889dd13d230cc4438e2308d60b6413eca55119d05d62178c4324de3d3a0a6c023085e014c5ad89f507ea49bc6454023829a2bb40118b5502ea09f43c0879f13f6394a3cfc14d15da008c5aa933104fb1e7c13e8b0302ea2d744fa802316aa0534576805316b6201450c8ad4900b2f8c792479f829a2bb458b8e2d02ea2d740118b55029a2bb43c08aad13d2221c58189fb14322b547928b170bbe1b2e4fd86e52879148e25786ca8a130c4421489df13ba27a448b8bb1110e22841e483cb08ce119415480af15110b0e2218a1311620872011c02304fb3c2c13e4023829a2bb40ba8b5d00a62d6c1618b570e5a142458b831f148a27a444389e71322329c3cf89f50caa194c291848b100a177c06380e915aa077409d83730045148e0298b5b0e5a29144ef8caf25e21e84291480580a613bc24585df2b1e031c07488d5010a20a456a80f3090a077409d860309fa33c2291ca370caa194c20f88f300a62d6c3968509162e0c7c52289e9110e277c65786a313ea4bc436c8841041e39cc5c588048a1329144f4888713ca34b44ef8c6713ea28dc32a919d07ea194c3d0841f11e639cc0ee89210d3a2b54074895d0bbe142459442c382ea2d744fa805316b605345af8a3705862c0c46d8e110e66277c4ee89e9195e319c48b8bb1110e148c58b8429062219547bb83fd1e060bf432987228a4705d45ae814d15da1b2418f8c5f1052148c6868d9691b727d457685c900a62d6c51b8b2912ba2b540ee883113ce27a4653888706e619543298443004622c406b479f96be014c5ad879f0e5a2d5c158c6c105611e7e36481750f3e2fac5ac814d03ce2d7451b8a450ca6277c32a8caf18ce359442182b71415235606380e91b3a2b5241ec321010a0d7c80980c48feb1c448d847d98ace126229ec84707da3122279c6b913ed11364b48538829b053413ecb5d02eb218c5af414d80a62d6c1cf8b5f08063c2c2e4814d02ea27c432a865304fa014c5ad839f02ea20c44ee8cd713ca26944ef8cb1080627c43c986530caa2d6441f80a9162e0cc43f1853d09e6023c14d844d19f21e343c58f3712e514f65ac87e300a62d6c1cf88310ca619542018f0b0b9202a458b8a37267a2c0c4e284271c1d13ce0298b5b0e621bdc277839f146e19747048b4714fa437c263881f10461704386833f246a0ae4197427d80a62d6c1cf883113be32c43c98c9f16b2100c0548b1716be28dc5ab82c306520084581852f061226cc4e281a50572109c21884d9083e383c37889cb0cba38242d38b4709861f6446a41759e162d64201883f00a62d6c0548b17073e0cc45948aad13be319c6588ba30f2605d43f1827d16ae1af43a18e7f065200843fa871f089e13549588f37155d09f60298b5b1e162d645948aad13be319c32a8a370ca62d548a7805912b6136447b844307260e7c5d1879313d2221c6588caf0f3e09f435193970eba2b5430984f3042a1b4c29e8b471d723d4a29ec9d50a7a47343cdc30f0e2909f60298b5b0e5a311a0a6caad08062d7c5e18b5718d22d54785805316b60e7c51b89df13d2319c4438ba30caa194c3c9879d09b223dc0a68731165239cc1dc8804829b014c5ad89df18ce194c51b865517461e7426c88f704fa22c4785840316be2f0c5ab89e9110e32c42e4839f0f360cfc1a3830f02991e6e51b89df18ce19545d1827d11b622c43ce879b13ba100c63486ab107a0c3410d483d96aa3c2c201805316b60e7c47d883d224131a60298b5b0e5a36546348a4497871d84201883f00a62d6c1cf82c316062f0c5f589f097871ce435a840300a62d6c1cf883113e2277c3c98cb117850c6e18d866d0de10c6e4ef89dd18ce30cc18d884c831306241a04aaf9dbe04f41f283e302e60a6c5574c5b96b21aac5af866d16b21f2c42785610eee32f438482e108ea14e44ab889698a3184c21f4c4796aa308635b8e289813275446c4bed8bae1e02522c05316b627d441744e389c6195a40ccaab267a0a6c70447ff96b2241c42642dd85ca0b723cfc6c5003a29fc57680a917d91dce4fa805316b632345a34019832e0062394c66f13ba30cc5d891cb1275165e0e288188a47014c5ad8b5516b2148c76942c385861e7c62a859704921dcc58b8325071a072405c9345148a266c39489af0d7e548a3b9c5970152) (ReplayFast.packedGroup 6 0x10e423346759052120473745c7891615e22dfc747163d15a64fd80a88a6301845bd44778a6e14c419743438c86110a18dc83113ba30cc4ef8917004e085c10a8343063630b462e8b23008637545bb8fd506a3190c0ad434393ba30cc1a188fb0d462dc4a538c5c868727a444389dd1866277c65885b71146170c2e288f50e761d64459834316460fbc739834103ba076c06a43438cc631744268351294d0c6e4ee8c3313be1b2450b82490e8a00cc3318c5d1bee2134213949f0f921a943e88721126e209c36086bf0b7a228c1c686ad023a3c4458a428b8e0a176a0c5c39f23a106164d187a514e2076c4e08439086e418c03e414da13e0e4c0c78401068102ce4ed88048153177c2df84af0dd65782029c41f1b15013e201839f106227c432a865313ba327c3ce8c330316107c95784370635008e02780231092014c434404f80a62d6c0a68aed073e02a458b8023030a277c4ee8caf196230cc95780b316ae20ec6aa86f111d20d0c35186750ec215a49e287c90f5611c4027830d042a227497d828a88e31b1467f404f8046014c5ad814d15da06144ee8bb10ad236bc5818a3713be30cc95780b316ae35541a186a3073e3aac2d08b4701522c5c19284bb0cea1cb441d86f113ca269461f8caf08ee23ec187873b009e11bc2388b29023a1b64605833b0f0d11de51b84770e7629cc05245a1912a0c3c2d045698cea1d840298b5b01662d5c1a18023029a2bb40c289dd18664abc6aa883b13be32c4657883f146e171c6888b270e5a1a8c1cf830d037608546d292fb031e38c42b489a28b8f014c5ad80b316ae0d0c3968023029a2bb40c289dd18664abc6aa883b0de2277c1cf86690ffe0014004914d0266171a3ffc02300a62d6c0598b5706861cb4351814d15da06144ee8c33255e355441d86f10cb227a444389e5134a277c6588caf073e28dc3d987ff14e2201693183928fff0534576818513ba30cc01180b316ae355441d92af086a2c9a3d9c72d0d460e7c97d851d042e0c3c4258e310e7611c466c467580a62d6c0598b5706861cb4011814d15da06144ee8c33255e355441d86f111d227944d289df136a32bc054884916b23b8c6db8da722ca316a1a1c05316b6008c0a68aed030a277461992af01662d5c6aa883b0d5a309437889570cb2222c4f38ca713ca26944ef89b5073e02a458b884916aa1ecc32e8f850686213c2138bd1086a0c94b188b590d564bac56a81dd0476369c652873109762ca4024958713c619d409d423b847607c40048d768687008c5aa87b30cd2014c5ad814d15da06144ee8c33255e02cc5ab8d5510761ab445c865911e223644f488871762277c65880a9162e0e7c42587cb16b21adc7338b03061236bc3688d75046e0bf410d846b0686077486b47b381662d5c0a68aed030a277461980a9162e008c428884d1dc6109c5e887c916b20c94aaa87ab0d6e1e2c8d0809507ca4c3c25fc7510f6502ce0a68aed030a27746198023109202cc5e884bf1f0a21343e487ff13262d523ffc023109212fc7c28b47016610d421b805316b60534576818513ba30cc95789df196230fc1cf8a370ffe446449189d3229a19643568bf91172032c06781028fff008c0298b5b029a2bb40c289dd1866212425f8f85109a2d1c0548b1701662f441928437084e4abc4f3899119ae277c6588caf107e28dc59c8e6717921b0435f8b590ffe02943e8896313061bc42808b290ee6156c1a495231d211dce2d589db0cb514061cf90df0e661cec6db81bb042a063c43944bf804602cc5e880a9162e0c9421384bf25d62b5225fc5e3004602cc21a8437029a2bb40c289dd18664abc4f38991194e277c6588a3703ba32e437886ad11720df40a68aed030a277c65889e7194e008c4ee8c33255e02cc21a85e3086e26440ee8cb90d5a22e41f8865913062f4421380a9162e20fc159865d213e196a1f8c40103b24ba4085437d9cd221dc08583ff25d10ace1928e6717921b0435f8d87023a4d6c1c640b380a62d6c011814d15da06144ee8c33255e27a444389e7194e279469680a9162e0e7c51b8a71199621444278b470cba02cc581837315aa077479c846b07fe29541c9837d05664dbc733437d80a60dbc59c4373822e0c947eb860309c24db47e3838d1d7a05241be817320310dbe0958e6901e62ed2059c05316b6008c0a68aed030a277461988510cba332c5a38c9313d2221c1cf8a71255e2ec44f28d2d13be32c40548b17146e0c2419e86d11aea1964079839301662ed4159c05316b6398c3018b29097613842d4813d2462159c5aa87330a0102ce011805316b60534576818513ba2ec46d7823313d2221c1cf89df19620c246ba86d118660cf46658b47109e1f2464992af01522c5c51b812b0f0a02cc412893716721a84304890a829b014c5ad814d15aa0e8c629814d15aa07740298b5b0746008c51b8c33255e0acc21b83f116ba20c44f389e91322221c65c83730cb20dbc32a909f07250fc661982b3084e02a458b8c830826008c5e8814d063e0e9c1ad83872c36070492e42b380464abc0a68ad510a20acc427436f8ca62532159c1dd00a62d6c1d1883113d2221c235846705b2295415988ce829b02a458b831f0662008c0a68b0317a20fc441f84130756014c5ad83990152008c51b8b39170a27744f48c33110e344432886990c9a))) (q (q (ReplayFast.packedGroup 6 0x18400f803500da54cc3a38efb2652181c203809f143e2bc45648ae715d62ae42178d0f098e280432288230b82355c633891701f619541fe83cb0ca62a1a04fc035026e1d1a00fc01f10ce31e48f1809f10ce2194b37855500d9027e077804d013e007c01a874710ca01840aa88672cde01b430d8ba5018640aa0aac40704e104be016802281df31d400f8c9701dd027e00f809f020303bc10d409f992e219c1da871310ca018403681550202027c1148010820300d43a3806d10ca018400f840702aa01345d2823d1402245c6338a03121a10bc114801114560c4451886530caa0ff450d841f14f225e4263812f0bde1f543eb81010de108a601a874700da2194030801f080e05540268ba5076a1d6c1148909205619143c9802326c602142ef84b927e612ca11ec0351e9e1d1a0aad1e302aa2184117c02d0f01055601a8061003e3a4c011866302aa3cfc501897910ce018400f8e930046198c30b83b700da3424327860f0c2a1e1a0aac01f1d26055410dc8670f0107f63218a90826f3d3c0568a00824f09fc4e740c98cda398205ac4c7010d027e5698397006a1d1c1fa8407297901d60fe82be806b219c3de882b026e086c1d88d3d10ce01b420380c9006a1b240618075013e3a3c09380110e5e21940308435045e321418f80b48437032401a8075024e004469e821b0e5e131c4328061086a572c6748ada843720ac09bc8731a7a0ec4433806d080e032401a86c90186049c0088435026e3bac64b840305f101d6064809f16d600d4433806d0f2a0ec45a58127002232844328061086a3bac674840315b2478c5784035905621cc1388127002210d403a8a03141224044868979110e00d41f3840507c20c241c8840324b230744d98d75047a04b411b898b0436096c604905c87c303241f080c2880b01d4501890d12f200d41f38c97024e01d4501890d12f200d41f380c90186478c04f96ce87cf0324061864f024e004421a88490762027cb5d8a2f167a2f3478b898b15d253f4064809f1eae5aec1d881272c8a305a01ac03500e90f8609383b118320be203ac09f024e0ec406484072d3500d65008c670c9e049c00884351092027c1d880c91086064420280752d763d5c59c8a2f167e2cdca0795b50c9614dc71d8035088501d65008c67108610140c883ed174626d45018ddd024e004421a83b107ce0c7c8be83b506b60f8407589fb00e90f9e424809f076203241de95a115e22bcc5778aeb143e1aaca3190c12b6a2b9c2af84c70726162465243e197ea2d221d8c3e1013e0ec43ce80c910ce01b4061860727ca049c0088d3d2cde219457995a100c2137c32295b5004614bc862863c87c31e74433806d0c0e027c69e8c0487bb23bc8b243b197320ec404f81271056219c76b806d0c9e2ba4201849d10e50f56a5993c28763181c8268e330c0e0ec4a7385da8763181c04f8bff0bfe167482884e6875f0c244d4422f95d62fcc569409f8e921e74064890b0f82027cb7c86b5184e20a45cf813c83331af414d80210ae25af20b4d2c30209032643380c90f79049641387fe819308bc46180c9024a05cc3f34125819229cc36183e1024a1e3c23f9099019229cc1f086c3024a1e3c23f831f1cdd049678e822f019205a43f340c9845e200c064822f0a7629cc09281990bbe128c22e806a83330324117853b024a29cc18f83650c2a066414a8c6f00d50666361878f08fe175a092c0c9045e14ec36188c307ba049c1d780e70332111409283e6875f0324117853b075e11fc2ef43af819208bc29d86c311861e3c1d8802314e60f5442383ae87cf0f9c34681cd0fcd0f9e34287f887bb08bc064812711860f741f3816d0a750f9e30385d700ce127c253847d2a2e1de21eec3e7118608bc06483dd00d63a5c27d85150a7704f43c187f08a2b3a5c539831f1cca0d9227dc0bb14e61b0c2a38e5c87bb0f9c461860701920a542eb8e9707ba1176413813d08fe525a1f3c607045e03243bd918f07ce3c74032823e85df2e542eb422f90ce08bc0648ec505de0ec614d82950f82237c0098599230e2a641f08a72845f0324762822f07620f7653980bb07d50ec611780c9104e0c7c09e879108fe175c30a836521361bfa117c5db0bbe18447a196c88193049c06483df07ba29cc4618179017605b40e1822f1e3a1e341d88eb30bbd0ec6432853a875f191403640c990ce0324177c8c900d908be3fc921e8193049c01687c108ba03241778f4b252a152431e40c9918600b4093853b0c7218f42a887f112421af446180c90f8200b4093868f1442181c28a4127921631cc1d884270f3a4ca41d7890b0eb6318c0168061064a1f048888dbf12d6326c6428989132a20a4312820710ce01b4093857b0d42188c2e4918702e205e41e986b90cea030ca86820f12e608bc4048b48845f1b5c27d822e90132d844048b6289f71b5c36d84fb1ad525ceab28b2b165e56d45fd86da92d700bc8c343b19cea0ebc48583250f3a20a43e083632c2e294c1c389af02f2121480583b1005d25a64d78fbd00ca065c4b54923840610f477a49218c2a3d4a485c8c904e1236e1928a731186047246cc5a3002523561e980c491931914011450b8e8236fc285489f864a2f22439c8650a612016aa28b3c8fff1b0c3bf87a582da0fa23cec8670f791e1e5e694fc8e0b19dc10646eb83aa) (ReplayFast.packedGroup 6 0x109c2258ea5173a19142bd883114962d445868b6f1e8227ba05cc01d1e3a060c3c98863018200b401182bf017219145258b6716a22c345b794df0b7a0e64351872d1b562a148d691cd13ba27a426481ed062a335c44387111492159c1b4851d07250bc65c28b051b562c1a05cc2bf003a218c060802d00460bc432288630f2600743f1933d0a0a02e4409881101822d9c5b794df2b36122c293804b04510bc63228b6716a22dbc6fa8ed48173112c19280b90b3a0e1c009838f075a3c7c8ee8228857f007443187e3005a008c408871f09760afc752885f0cba285c00882cd0b7a17a462f8935173a32ca15fc7e3005a204438f84bb003a218c06080231cfe191415ecb5116663b5449a89e71c222d9a150c64516f106660cc8503002501be99e881900de3822115c22b052f19145b7422b8456092e52d8b6684571a8c39691cd06121914586421396de2c3425a8b6684071a9c354821283c71d748c4414580224c9c2a58b0a827f00445a78b3115ea20e45b240c18182051414d87e30f521adc3c4813f089e004c2a687f0827f078c3a8813e83c71f8c3d486b70f1200b4759859926a9030635b87e30f521e240a2802d01821d3c3778fcd027d030635b87e30f521e240a291450c321cac3f186b70f521e240608203003a218c0f1882d13ba335c111c02d00460b342de86452989078e01680230c8a346a060c7e30d6e05140f1885f28da1f8c0f1885f2cee1ea435b8789028a2a5c37786f31fe21d3c060945c83c71ea43f186b70f1200b4704868903c63acc111874f027d088e8a292aa84074ec439c8062835f078c95541458f5223e200ec01110c6088a00cc01d08960c940168019011605141c6824b05da09441f183eb1b76065c0be41458032023c225802d0d620bc414b933d028a047473385f509022fb20a2c019005a023c22586b105e208aa00cc325005a112c10181451cd600620a2c9af028a06ba101c325089600741c383a7071a090415e825d1b620a847988e091136080c34742bda2f23c64a4742a1864a112c1c68249003a00b4011933d0c8a0a365b382bf16dd09e60088223805a048e7be8b78803b048c192844b071a007477a8aab05da3c64150806900ca0af4192844b1b620dac35c89f900261fbc99e82038b2a207200ec3250896048c1c6801d04060bb41ec89ae803b0c9422583eb0246088c00e422b98aa4cf2111c011032e339c192844b070e0e342f38249074e36c41d682570dea109411182790456187c50e4279805a3c2a111ce090bfa4cf4301850d0fde33ea091c44b064a00b4091843d07c5048e091844b064a00b40a282f1267a146462a4145935e0a840328fbc8247112c192802d00320a5c0914019a7920062091c01d02464cf40a2811f05f1051600e8325005a112c4918d59071e051441889dd19ae0b34079802d1492008a0a2c011005a3df2091c011064a00b422589231ab20e3c079865d1c123df401680231062277466b8f8b059900762258325005a00741c8933d028a006414b82031c120e346ac83ad024505162258325028a0e341118a2d135d088e0a28223064a112c0a28391267a00740098595051a0f8c0cb8ce704f10a361c8933d003a004c2ca83250896051478c8278828b112c192802d12d200440798391267a197400e8b7908960c94016808f0d620bb41468d59071e0e5c7ba95231f7a019c2ab83b116a249a488c8145209a2d0a1d8c02d004617e455186b2872f00b4225808f0d620a341c8933d072e109472986b9023a31521cbc391005a023c99e80670aae00b462a811d0bf22a8c3c04391803a112c1928391072e0ec44d782f107d50ec60168fbd00ca065c75a8aaa872f112c192838d0fde0bd21c8c01d08960c94016839100330f8c00c83ea8723007417882f98fde004a175c30f08ed0076225802d011a022c00e81c903821ac499e8aa700ea082c40188070ddd00762258325071a007499e8f31038a372a00ec32508960e3400e82411b0d0076192801d0b2e112c1c3838d0116200c91b83ad04ae08a437a847d268108c609e8230857f00443e48b79070e0e341c78f80812b1e2c04a878884f30e1c1c68db104ba2072138c7dd04b717ec4e6423d8536111c8994235999a229a114c01116f22b7c1d18b51149600b401185bd199a346c41889dd13ce27a432386430c82335c6538991110e173c2f58eb11daa1a7c07b84bb04362dbc6a284c900a616ac43a896312ca259c32c8711115e2244357823504f22274024830d01ad086e3f48edc840f1cac25d852709564c420d6c61320a1055612481810d6a5afa09bc39f22e50406733832501de03140bc81730026111c1c682510d2647942fe409f95c2182404f8b0f1fb237c408b8e670b3a12147a980ef864a081ca4a838c813f2df457085310732027c57c8309017e277c65880ef018e039c1a08cad110903be86a8ae0817f20c4298409f863e104c1d540798e5e376a036c07902c5018626385bd1b9d00d62178fc0803f056c0fe401190ca0184433806d0c9e00d43a3801f00222ba4056842f124e280420690ad1e9e332c32e840720ae183c3fd401180221d0400f809f035a142a04fc011017e018401a886700da29bc0774011806a219c036801f020221940308d3d013e004474c8db301de181c5bf82eb1e8903be00f80350e8e101c09b82f8813f)) (q (ReplayFast.packedGroup 6 0x92476e8fa3199e1214413810e89cf2bdc1cf82cc85eb167c17a880105ee0e3226fc6030b2634ac27344d5822e395225cc8270d82094435f849c896b1ae435d811c812307741d1869f012211b224ec11d071909b6075826c86370fbca68401180220c6a1b7c01106dd120e008906488ff00445ce446180222a9222ec0111529113e0088bae8077004401d444580222ed221ec01113f900e60088038884b004485840438022010a203c0110b21101600884608603004418043fd80225bd21fac0112be10f9e0088ffa87c30044aa743df8022563a1ddc01128750ede0089460813b004404e43b5802241821d8c0111a7d0e5e0088a468723004430e436180222dca194c01107750bfe0088b0a85f3004443442cd80222de215fc01116610af6008861e854300445a7428980221882125c011168108ae0088af48447004456e421380222db20efc01116c9048e35e8dc281830e6472840b9a55e37dc32c406f9bee041a01ec02d10c61e0401e80b900de218c06087e3005a008c09186c32a561e2424182790c8a00b4166802316de08c4109875d03bd048e01680230182218c01e80b9052e048c150812503c3084c5a84123802200b44318123044600b401180c110c600f405c8297045e277466b82cd0b7a08f40928231149208ac025861301e6038c1d681e0847b191457b422f906236ac1cf8aee844700b401180c110c600f405c829706420a8411780e912ba2e2c8dc820f105a277c4ee8caf19ae088a118d59b0579088e01682230bbe3e742458c28845f00b40118863018202e401e829705420b343228213805a008c2de8b671a3608a456f8dab23ce2c3205cc0b901cb218c11740b98172039418f87e300de11c45eb80c114e620341098c070bbe12cc87696c90ae60a6c704801310be168c1ef85f6842711c43028bce81cb02e4072801d007a218c060802d00461d840928011173a292c5b38b6f161a2bdc39686a3061220bc4ef89e9195e32c449b8997110e4bec0f6840102da190c4d141ed8b8a16dc1848bb7042a228c47a8e7303b607744d440b98022007401e8863018200b40118761017207b474c8b9d024a292c5908b6716de2c34a608af707de1cb4351882f176e277c4ee8215122e24dc5d888a307922a34a2c41ed824a0304431803d003a02e40168023049607e44ef8caf052e1cb468186a313d2221c4ee8bb116422c34a60831107320db449b8a8d046e16dc4518b4311ea053c0f68ccd12de1c720fccdab1fb5059e7088afc817300b43b0816701721e020b3c02d004604945258b2116ce2dbc57b830b07de1cb4351839f224220bc4ef89e9195e32c448b8937132e221c97d8d630b6e171410a88a30e2223ac47a88ad051239cc0ee910a81cb1f8c99e823d1c1102e653f802d074e0c74539811d101a03141c3835b03864eaa01ec7e3005a039401e8bd70e8a02e201ec06f0fc61af4194803d0e8a059a01ec06f01ca00843f1847106521af4431802d1cfe1d0c6af803d09aa3a94958813d046230ec79b416780c61c7a072c06f06521f8c35e878b005a039454f8069256207e2072c6bd244501be01687af00de039440885711cf62a7c5f840e580de218c060802d0046059c10980e50c8a08a2072c011005a008c06088630f2601bc0b38f1d01ca048a0cdc10309921d6445d40e5842619145908b6716a2346c5b78dab0b7a1cb435189dd235a473466b820f06162924a628af701e60ea40728ef703360d82109c2a10c8a2c845a885bd04250a86008812282cf00440378f1d0f26218c060802d0046059c15f82a10256060c016802305f219145258b2116ce2dbc58682ff042636aca6f85c90b8a170c4ef848b062232c49d68af707de26a217fcb21168616dc10942f9805a045c41480e30f0218240738f7e857f00440b3806f0f26218c06081ed05f204945bc8b2115be360c72982be85f301bc431802d00460be43228b2085f300443f1842710be3824168865d0182218c3c98f1d030600b4011842d024a292c5bc8b6716de333456f872d0d460e8c6d591ad0c8627944f389e9134a2644443869f10ea0e4c5f3865883db00b401181ed0c8a53020f6c14503325c7c4ef89dd13ce27a45d88ca7110e191482c8b2116ce2dbc5868ccd1b0a147439686a3046e0c446b481ed23590afe4ef89e918ce221c8ce949c84db176c2ef86052485066600882a082cf1f8c4318f1d00de209c36286c302ce1df4016881303321a2442f85a31e7a135c08e86e10bfa09b42ef878084db004407080d90c41059e016914702ce031407087808333004440a88110efe1b0c36286a100de3c743c9886301821f8c0168023002604945bc8b2116ce2dbc396934f161a0e642148311282a277c4ee8caf122e24dc5d892f10dae16dc6c288a10916083c5a1823301e6038441e826d24520eea092c02d119101be01680230c8a01ba05cc6bd033101be05c88110fc63c740378bd7003a060c3c98863018200b45b38b0d024a0afc0cc8b6e857f292c016802302da38b457b41ed926e265c2e287f482db0e64396882f13be32bc35186d70612085410b893711460d0a092c011017220543f18f1d00de1eb406088270d8a1b0c35e877f024a05b41f59295033a4bb4afe80c505fe52cca8240b9802200743d68f1d10c600b401180b9104e1b1436186bd0efe04940b683eb252a) (q (ReplayFast.packedGroup 6 0x8a601e823d0b0a2164018885910b6275c35a85890aba030c11445898d823ff22c2d361047915c65a882cd141a2d0a2b3c6ab24664efa2afc6ab0f9a30aa11ec863047a04ba0aad1230025025e418822a81271d0c18e8389070a4be41bd81c71c4e004c1ad84470126025c3df93f2812f0e9c50b815501264b7403587c70836025a289c7330a25138e3a2824909c50bce66e82f30d15080e40f820280070c340014559828a551a2abc82115010e060349096812b11c404a437b86f60e022aac6230d25006e311801a82fb188c0be45538c46154a2a8c6230ab105fe311817e8a9f188c34640238c7a008a2a6c6370045152e31c80228a93511c011417982f2008a0b7c16f004505ae0b5802282e305c4011417782ee008a2a2c5450045150634180228a77153c011452d8cfe008a295c54100450e562a88022840b152401142039042080a0c6c30b0409000e001818c846308c4166433d872a0cf2272c6230f0107a60f4824a86d71d441b54381870213921bbc72d2359009601283768a33038c4a941f78e9e07da28ac0e31c01142e4548a5c8a0b0ecc4e440298052284a013c0271415103e034840e89f700a44d3432b87521e7a07ac32b01e913ae361899c89bb1d2c74e425f8d6e097a269c6bf26e5126e1928f3288a3181426943db874e24221cdc3a72ca10dfe3ae8d36810f0eb40434041876601021a6c7e91f4508868378396840f13bc1cd41e3981e14c20d3c6c11719010e01e804282a71ad41a64151a1ee084a089d32106c10436a88853081e34c941b040d988fa240a069c0f31f150226124804b01b100b61cf802c810f045c0694073a5d6182c26a402d88fe0e3c1d18ac901122bac6e9808700c600b4573804b00e603660c0874b1936043453d402d81122bac043802c81130e8c564847f071e045c71c8ae701a643dc39880890466091408987c901b24bac0a8832501c62694572870f097603c49a0842f2a21044e23f8089048a2b9c1d18ac902264bac071815315f23dec42f415388fe0e8c5648ae7071e045c1b880d321ee02240898151134a4bac1928ae5048a08cc398842f1b4e03c45798a9b1eb105464f28192822711fc119838f07462b2408b80d321ee1cc4213837f01e212ec0c989e5134a3a7c38640f188fe09141c7811701a643dc30193a71bd6064ca888a35004502261c7847f07462b2408b80d321ee2b9c26a838b064a038c06c80f10c06022432e819313ba30cc55c8451270903c6213847f01c60c944138ae7071e0e8c564811706e2034c87b87310976137454d89d72a22572c5798ef11eb10366213838f08fe0e8c564811701a643dc3e485850c06167c0c989d713ba3134a8840d38492326c1c5882701c613849b985850c0500b623f838f0bc6374c03180d315e200b44ee8e1115de3a044c9402d8bc611fc1c78c3319ae00b42f485eb097603cc1c58c9b064a038c6bf8ab90ffa4e42016c47f071e29b4016951115723b3442840d38bc6064c75d89dd01e630cc66b838b1a8a109c5368ccb17ed021e2f18dd308fe08cc12490f7010e2b9c39884c7105a27944ee89a51a0d021e23f8249010d018e23f839f07462b24089838f27060e2c03190f7073e11fc2248ab91406327c282839f010f0e8c0398ac880c7178c23f839f07462b24089838f0492326c9c1838b104e0c940c09511084e070c0e58ab915ce280c64f8e1115de1c5c39f84bb00c6021c04dc63f004502363988193098e277466b90fb20d61f543eb869680e70e3c23f80f121ee026c431951100961d7471c8dd315d6054c0698073045e27746198cd72cc22bcc3d580d915d205440f1852d011a1f9424f90c908e256ca0a8c5b1262103662e48641218e008c25d87191c9d01ce50f81ad01b22ba457985b51dc617447dc8a0301e602c44bc8c9f218e01cc41640d39c722bac6e9804b0eba2b9455c842f1406281c4bc8c9f132236ac57781ad15d230c480084bb01e614ac5c985a51da1026e04d886315f1026e3068aeb0c262ba42da8dd3143e04ac277847f06c60e3c04d8af31dc617447dc903f1406281c07980b112e225e464f8991218e20b41178dab0ca213240398ae5062e1cec38888b7115a040c06989ed0ba6193424d40738f721324183875d1a6e0d8c1de807303ce054437687c50dde1284987836b00ea1e920a8c7b900961ae47d38953089202042d7820681371834575861315d2374c23f875d1a6e0e3c04d80d9045e19044ee802319ae400407981510d8a1b0c1ed4151864a1eac91d801308920e1a06cc7ab0d6e1f14988409b8f5621243068aeb0c262ba42da8dd30eba2b9455c842f140630c44bc8c9f200220b411780f30dfa1bec35b902d20b61f142cd8221034e0c1c1b580d9013503c627380f10c2613aa078c50b09f600f4a8880f115ca054447f80228a1713ec27390f71406327c11787a9077213ae3278ae881e313ec01e951100961d7423f838f1c722bac0a98dad19961f2421380f10d8608f4275802282a300b423f8151157219747eb8dd282a3139c87b8a03193e193c117905115d103c623f80e3071e3b14ad9815101ba03c227dc4fb047a008a282c19315cd13ee57984e707462b2487b847f005a5444ad084fb15d659843278a0315d2377464f8209045e06b457344fb822e38e45738731105a27944ee89a518663c1465e410f8e8a) (ReplayFast.packedGroup 6 0x245c21786510726211c0a187108b2b0d842ca85918a62120c185822b062e0ef401d831910460c1c7118a0312e21b241cb88290ca20e4c01487110ba611bc06385908b2b0c2c1158317077a00ec18c83070b9214c435286111402281c5048991110e185c2ca858910511656298842f061608ac18b83bd00760c644118307072e088c32881dd09b200a434f88f7108e16941f68dbd08d20e3c17d89d10b2a1cac66294090dba207230bc65d08ba20a4654834b8d7e0d2a308c42f1e9e388c9578c930cba11743e9843d08de20a4654834b8b12047422241c3923a0f42002c6c907fa092c1b084cb0f321e5c3c98005108e17dc0e481c30bbe176c25b854d004607140cb8e8306964da46dd41c38a6216fc21783610426050450488871402245c24183ed0c1e182c2eb81c30a9619742cc86110c1218142fa8223057e36f4856872f071e0514115834f1155184632e8531085e0d8410981411412221c1508c55055a200415f8613044607742348cc305f616946b041c3833a16fc1f6815728623d1c75f83cb076e070c17f830706a60e1a0e4c5310b7e10bc42383ed0d92181c0ce860f0c16175c0e4854b02ae50c47a381c30c2a0a846658a011412245c44383b701d2184230ac6090c06426c2708752839316fc1f685310cba16640e48e810d1e18242f982231dba3cfc0a294ba8393067406385310b7e10bc1f685410392072c1508ccb1406282448088870c2203a40a381491d3617843a28d3a8c230fb411180351b7a08ac1c78145069e0e1a307c54d296e008a305cfef1ae220dc2a546078a62211c1f685df0bb612dc01181971e8e008c0ab844f0b7e10bc303885105fe280448b8cc5076d12de7f7856f21da12dc2a595e11ee6065c74d46078046113c0ab930710a117de42383ed0a621b241b08a15261e01dc111859b054211742cf82bf055a17bc2ef85db21da128c2a68023254e05dc0bc87450486195a2f7c531018e179c73383e118ca17822f3c6c10d7e03722f0c22b05fe11fc7c442ad86c2084c24182ad2cc1167e3098ca28b3714c435286c9072e182489c90d50bae0afc87684a30a9a113c06e852d0a82004c16884d5042633ec771872f1be2282473083e108fe221c133846689ab1b04a4840778a6204ac03b8427087210dc1f0801f09aa280a00fc36109ea0efc109801f1dc513d61928361054259842cd821289ab0c94115839d025624046ee92e909aa0a8427a859b9cce1b0435f81790b2726bc62a854a89eb0d84352821309065984aa98a01057e26d45e084a90a5e177c3bb909b1d9d13561cb9139057e0efc10984830e5e48f466c923509810efe73382b30d8212e435f852d02f22a9a03bc22b025614c479c89251866214400fc65d089e152c2b790e6800b1b241fe824b06c2132c3cc87970f26007c1df807700091166aa9872f054248f411984d4868b0c9420984f485d70bfc3318397045611fc793800314e2228c22140778a62198c21b8853140226d44978a030b7e0d841cb8647142a141c221822b119a191c35280770c524544175893080ef01dc3bb8281114607f422c8930800b0efc36483fd0496007c2df84cb0a62198c1b087990f2e1a941cb87930b2614d44268a03140224044da87770c8e211c50a850709b20fb411588b311de0a1c002830d03d60cfc88f83448b270efc12584cb0a62198c36483fd06c21e643cb87930b26084c7718a09110e165a133c1db03aa099a2cbc3970c8e211c26c841f07da23dc378843903aa597a2c9c6c907fa007c2df84cb0a620d843cc87970f26164a2a8c3250aa11656739838f1d81164e33183970c8e211c50a841f07da1bc40d0843903aa3a0442983c5125915465c781171712399a1dfc361099614c43e984830fa21f2436483fd0496007c2df87990f2e0e5c1df8439120e12f63238392877f14c4331879310a228244438a15072e08ac1df83c584560e3c08783ba877f29c420f86f1110a1baa00fc4cb0a62164c2658531085e1b241fe83610f26245c00f87690c5a211c1f683cc803f132c298842f0cc60e5c1b087970f32165c4298a03136a24bc48b83bd0d920ff435287930eee0a0c1428647003e07f4423841f08de05741e283bf0de2165425e857b001a0afc2a88bc08b2f24bc48b86630fa21f4c3b287630c8e107c378815d0c66208c1e844bd8f2e1e64221841f0d4a0f241e5876905060a140ae815b11461bc424684bd11a5165629885bf085e1a94115830b0b2a245c1e48dd50eca18ac82d45958a6216fc2c9ca0111fd132e364886307f90b3e061930b01860b3c061812f0996164c9ac886316ea1acc097889301d2083c11893d90c261782265c0c30996164e39693588997030c41689df195e340c265886315bd132e41689e71322277466b89e5134a277c0978a491daa03dc2c987970f324d6432f8647072616f482184cb099243fc4a787cf0e2207cc91e459390c62dd22c8cc230d8d0a36114823d063a00f443180c300320ff45b38b7514962c845b7872d0f321e5c2c885931c120a347ec87ef15be217c1d18427199a20d455889e513d213b44d2888711e611ac17e87cf05aa48f22c9d6650479164609788630d650a3670489d70026217c08f828c8b0b2aec1c3455d8cbe1572114c8630451157635285bd1c221ccc4ef89dd239a24bc66b90050632191c86f8477003d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc4b7852f071e008c0ab83cd0b7e104c1e98fc708fd12ae21392eb07c111be13b930f07c50ff61438335907e0be2143c641025d01be095864f00de08ac00282cd0f2628540ef803b157e0b346ec81de80df0014166845d0542208c0ef879306120bfc1438963137a218c298856b0f4e01bc1fe8a03141225c44bc88870bd215f42d584f10ba61a7419a852487fb21343e48993090501be184830f061616fc17f88630a6201bc22e82a10c8227b4423930f07fa25e45018ccb084e13d21fec30f061a0c2441183970bd217ac08188b70e76437c26482bf042612ac468406f8542208c4c6898912f230cc643867d00dd0a1e184845d0542194418782cd104600141b0828707fe0ad41fe845990c614c21fec339124a0ff421c81d508d10ff645a8103120e27aa19ccc33190e02e2143c397050315ac02cc05913861e9a037c8230542117403785ea81a313cc042406d88de1c42004c1790d7220a2002c009104601b42df800506c2132c29886c907fa1e643cb86a5072e1e4c143828106120c3418782ff08b2280c5008a0912e225e46ee89b5110e133419c833b066a034406780250dd61194233850709b20e4c0148223120e22ec477927b02062ff439590330eee0a8429b853308ea1654133821324663292266c6510052174a22cc39710ee0dd2140c7930d920ff403682810b7d0dd642787d300eb4abc64986f080e3022c03a8070850f16fc298836105020e5c186830f087210dc41287d10cda213450089b50ca213641c988ef0e220a1c2998be483a7104c641961b10e1002636483fd00da16fc0028361099614c43cc8797072e1e4c3108213001216ec2da82a103a6109c1f08435086e10e419292eb04460a040ee862d073a033c45f8a01026a20ec34b810a83a7074c17f8361099614c431082130282280c4b889011bba01b42df8325000a00242da82a1099614c4310848304260dd471c8459057d0dd600286c907fa01b42df83610f321e5c1cb87930446188c140ca150455074e0028009099614c43108483042601b42df83610d920ff43cc87970f260d8c0e9866d10aa280c486828106da285423f428184260e5c11b861083a716d415085b90b761a9431c8799072e0a043378855140226d41ba82370e2a074a1bac66f10aa280c48681a1259a0dd41b6872f01e603e41c782bf0446183402590c8850318e41cb890528de16d42dc87970d4a32946d3872f0d9e13344a2894912ae21ec2fd853905022f9445289ba8013132c2988621042601b400283610f321a944988a03028214c41b0821309063ee4336866f0cd21a9449b89a1126226dc31c8435086e1bc435688e9128e18f414381f1001232946d3872f099918f637889570d4a2f946bb800908ea2c9c65246398cc616dc7dc4621800a190431046378e86407411180cf17b208aa310c00506c2132c29887990f2e1a941cb8621054211742da893114062eb43288ac51099188636483fd00da16fc2658793142a188421383bf07c1188600284cb0a620d843cc8797045618844948a03078918b661f8cb10c450f161158397109e324c31287c90fa6099c1c983c52b8918969578907109d18863cc8797072e25c448086210446188e067839d1fee378c0dd83930da621e42e946218d4a0e5c3288393010e0eea2cac3730c3e111c3f684b921290eee48083bb126217340dd887887a317241118445038703cc734406d8d9200141b084cb0a620ff43cc87970d4a0e5c3c9859500da1974331866f0cda1884115842f07a2240431188770de20a0c49886a50b7616e431280590a0e256c4668d7702c6070c4dd46258b7216ec35283f9208e0f2410a891b001626e44ad8d768c47240435287d3126240242dd862287a308ac1b08397123226dc31283c907a20fe4562462586c20e5c141882487a30f443bb81570a5e026a311c3970de210f420f8215208d1886298866d0cde198c2ca83610d4a0e5c21786170426120c0a08a03140224c48048917136a16ec3108283050a10f2310c3c91aee0fcc4aa46178a6210bc22e86630cda19bc32e85c901060bfc30b832109c2180c079861b0f923a0442781151406051448688a08c3713843a28a668c2f0bfc654842f0b920e5c41486bf0286111430180db018a055c2a4935f05a21bc432c826709da23c475f8917124e597a0a1c8290d7e32a4a91854a81070c7430b406d8f260d843cb87990d920ff426580050b2a0ef43528143010601b4115861b26c233143a282492812047c36e8fb709a6047230fc5410a5a004a30ec25107063ab4222461b8a620a842da842f12625012036c0830a621e643cb86a5072e187403687d10fa6186415085b5126224cc48c89350ca2400420f87a30de206ac1e84619885e186a036c61d0a621e643cb86a5072e10bc320861f0b7616e430c8855042a280c5008901122e26d482383d100b2141c4ad88cd00da35da30fc5310d4a416a30ec531085e0a143b285310f321e5c35286188c37423404382228107020c298431b85fe10ec1de831b1e7d01ee03d8a0281070bfc3cc87970d4a1e4c041828508762a3c500891702b322141e4408385fe10ec30c87d10fa61d9404183970b7616e443c8715072605641f994d68c330e5c82d861190f219441c941438d920ff41b08799099600143c987970b2a084c29883971f723b8c2dd85b91402) (ReplayFast.packedGroup 6 0xe644318b0e8d0705140a7838f0cfe257433a8689071e051433f814f054216fc8bf8c350d051a260b3839913ba2c0457d8c3322fd1a1622e839903fd1a0e1c781450cfe053c4ae80e90cea059c0ef82ff08ba0a8415f8d111402245c2df868322f6209c19085df108e2044401847d0f561c7c156468387da003475f81570bbe128c190835d043e031233fc41324fd059e1cc8167160919d650c81448c972fbc5d18b7c830b06d472d40d5965e290c0c240ab81560352219c6650de110c621884328c7f0e7c4f4888714e2271231cc44309b2228c47b88fb066e39ca316c3ef2241188e03585db033a211a04cc09907c9188688183cb1629122624f84888c23196c28389848b2b14ec2a6458f8ea25a122bec6a107621e2a2b7c32114be02122b6c8270d8a1b0c6c6456582e211047af817888830e543618788847311043eb8239193115863608e368a674c1401144f58cba1532279c789040a01aa278c6b50a05135e39993de833f05c40cf44cd840a1532265c7c925b513060b88022864f16f48ff8df70cfa4a346e4832687430a841d08ad2891f2c3400c8b2088d34c3c1f2444b8b6e153221dcba901890ed60bc854a866b1cbc15f42bb9bee296215ac6b50e722b02140c1df0ea202bc37788270d72031212ac75105690366423806f9f06177a030c45d057e01841504005800a007429840599be254947ec4057800a112c298403f84aa2072002c057000a077c3c9815304561cfc35a8397007e203c01882ff0e4208cc12a8a1121660b3201fc793000a077c02c805702a608ac39f86b50496212403780d90f923a0417c90b3015e1bb4107828104921c5c23e80e3007e14641c68223084e3adc84685be8503077c3c9883f02a608ac424839707c211fc4278a0312020aec19f40d98e7e1ad440e86ed01b24ec2123c73f0d6a1fb412383030e4e207406c86ec80af0164125884900de00140ef83610f26084c241828100ae061c17c82f78d561d4405781630cba187c7718303140226d4157884700464c3c297848f0ada1ddc09e881d04ee0bdc1f542af82f2211c35c8d91261d058e3a880af0a9605e405ec48f0a99015e002806f00b20a04241821304960d840b185bf05fe1aac1cb8793017a388c41f8a03140228248048931122e221c442843b00ad058e2df800503be01bc02c828106c2084c355848304960e5c711842f1406280450490091262245c44380bd107e015c1f683ef290208aa02bc5bb07920f2c14182af050a21e438a88f1137a232c17e87a708d2015c0ea816285030d841098639049500261928e671c6600242688aa70c3e561c04d84d71535061e150845d2a1102f632782cc815f1aec750407b8d72129c3764059800a0d840378335017a01ec1098483099a28244438a071322280448b8a031bba243411182cd03be1e4c0578363076a01642df832507720afc423930f095e3f3c15084c7194a4e341198e5480b310bc16683970f26211c1f683cb07920abc1408565030e0162140c9db050102be0ef8849072e1e4c17f83e1099616fc50c822b08fe3fa492c86d114e20fbc546896f1ffe02bc11b846507921da41dc805905fa0afc2b288f109821964336858e899721241f082cd03be0e5c3c989ab045611fc538896f00b211be2ad931080f702f41118335059a00140ef87930d6a01ec39c96f90dd901ee2df8a1904560fbc21786b50f26211c75790b30e72083c7f186ed21aa129c15093a5199601ec17f4351857e0e5c15090df06a10cb62ad846f0ac10aee2b5832c817b00140378335057608ac1ce856b03ba0b340ef83970f260cb405e805905724cb429240bd84560e740ee812b06c221240c18187108e132c98784af1a52177c109909b06ca449c62580bd2672109c1f09395135d132e11585bf215a10bc4938917076d0aee2b582cd03be26ac2df842f09960aec0c3819128a10aee1cb84f105760162278c42f03be0e5c26580591b7a0abc94d433590920cd2266c1411dc610d41da44cb82562e040a244a587da100c42382cc865b0ffc2008058856b08b468086cb0de901be037801d066901be00e806f000a077c3c982cd056a007e00f85bf00760c2c115822d2a1a0cb49a8800c803f14c44d5822b06120bfc111822b073a1d440ee8361108e0fb498784af1a52177410988fd267230cc2138ee5003d0ad600282cd00de088c0ee81df072e1e4c12582b504560c2c1ce80cf0b7e1294107884707da4c3c1a3855b1962249c328852500b1129612593110c821d4437a86ef094a15bc35d84ab82f2008a15ac06f04960014166801d0a62088c0ee81df072e1e4c0a9822d090628542df803b085e388ca868a0907da003444384690ab60ad43288058889704bc13cc641049506662b48e5280df00140ef806f049609e4265812f03320c1c255844b10521ae435d95b31a45132e13c800503be01bc1258307099a132c3048117278620a2266c06f049600140ef87930771132e150812b04f20d8c037824b0a620ed4411800503be0d8415f82f9079a084c1fe84ab8b7e0c2c115840b88161a521fec6b51ccd0f36a9b966084f301bc125800503be0bfc01d8309045626ac13c82f8858b0b1423f406f90420c1c00281df06c20e5c3c9806f050e14c41fe82cd0ad6190432888472462084c241805909560abc1f681411402282448b89b5110e)) (q (ReplayFast.packedGroup 6 0x31740818b0f0dce2d4a0cacb2b1692410c5b0409dabce218c04e41318cc61ba204ec131063a211c392809c826302a407f88470f2604c45b48b3516ee2f7c245809c826309cc0548847195a03ac0988803102203fc00d83df038e43b40ca431385aa27745d889df195e0d0c45183130f2e1c8c17e42e9985a3f0a139c0ff0152006c4238793013a32b43df88111006122c87684b31f1e08fc0cac195185a20c44ee8c330dd2317427a4195832a130211fcb6929be2dc20cac66318865a6a04ec09d0bbd03fe00d80ff063a065411f83ed08260034136884504e612a4539880d0bbd02d607480b484e7218c2df8531085e09cc1508ccb1412221c6de8223112603a46658a0313320afc0ef8bbb0bbe084c24590ed0e5e215a139c531063a053c539880d0bbe088c8768dbd089e57ca136c00d08261f0c257852304d72b0c2ef419581fe09ac0748345181a102c86a800d054202d415f81df0b7e03fc43187bf0a620ab43038987032909ae1b088630a62088c0ee801b047e0fb4209800d0b7e1efc2178dbd267224941098c331a52077c47f81c8847f03fc18e8847195a03ac438415b840a183a07fc15b0ec2006c43187ab0a620f8411f80e905fe2854af0884721aa00ec2df80b507da0a8422e917f0e9a280c5008a0901fe24344bc8917110e0db475f83c908ce11940f881db05520d44476423f90c60f84298815b0f56006c11182ff142a5784423803b0b7e0fb46de8927124a245c61983cb1fc2055c102802283333434414415b88b20bfc0cc82a119d2088c054815b1022200c4ae82a103be0afc15681c781d2177c80f924282b70d8417f8199054234145008917140625e44868ce9044603a422e8435109202a40ef839700362854af08847007616fc2ad80b507da470c15f8ebf07920ab486f81f104fe056c0e44199838e02a400d814f05fe10d41b0819910a23f840a0844f0a96084c5498c1b0bfa43b430a85de838f0bfc21a865d10a2212405481df00360664150854f18aa33a411180e912ba177c15f90ed055a008c0e28013038e204437096b2838f285430341999412221c5018999000a0d840ef814f0446077423383ed108e49143b88cad102609b407584511f1e177c15f821309161cbc76940a98f7257840548569108e019c03483551ec9006e431801a82ff0e8c56b4103a62e2b82038c3a3159d00be033831d0701006e0818071005e006c89c804d0cea0e3c033831d04e620a42b482e90f7e01441c0405f8fce4bba028c31d06aa071c1358085090e15e440b881b14e900be03880672b8d006e1c78675005e040c18e807102fe014411f863b09de019c0f283310b92017c21381990716539412080851782019c2a2853f0036153c0e680128333019c0798f470332183c29589bf0a9508fe18e8ec1193634343a5837a80bf0e8c5708ad315ae017c334872d27bd06661d18acd15a62b840cac42f1825014615e8051145105fe1c18131857a176a081c0710cea0c741c7889301d2303410f85df094656cc06281b90296096428c40b589521762038c675063a0e3c006835b06b203ac833402f80e203a433a8c0d11264354150841b001a0d140958199005e03cc18e83630662257410f83a50bbe244c25188b5014a031408181a102fe04bc11f40718cea0c741c791ed00e2003403580eb06b501c61c78675063a02d41ad83830bb6104c2df8071025e15dc15e40b5816a211c0338cac816b19d40cc802f01e60c741c78e89016a17546608a28816b19d4111838f0826066401780f3198a084c098831d016a3e9c1c48245048202145398485090e0d8430785790b4a20cc29889d7268216b41ef40b59ca619d2038c6750332077c298842f00e214c415f8675033200bc0798cc5042602d411f402f871e19d40ca88630a6247b44ae831d070603ac035913905420144042802f0a8a2f021c1c35b0bbe12a4006419590c60652028c24100a106560ef819500e30a8403882e98cea0c741c7814f009a09cc209800d05d2177c61190ed094604742a68389048a187a174c31d1f06183c0e38545010909ce33a831d071e0d6c0bec847013b03ac65640718cea0afc18e838f0aee03ac074804d013a104c50a8a6306b2454c2b7916300e205f204ec5310cea15dc075831d071e0e0c1ac91530ade083c1b080050cc619fc08f809d070a502422d86dd05d2134c13982130dd21cacb06409d846613ac04e467f863a33141c48213046613ae3978880870719d42bb8531063a0e3c0068f8304d6198c0e38085070633141c4821304661cbc4408a7306c10e0e298831d023e0e0c1c2935304660274009872f110213ac1b04383870651ec22d41c78482071c529426b863a17542518a29179609040e3c38904d6071c174845a8aef0c741c7835b0826003420d83818bb6177c2518c23179604745d5817f018906562988675071e08fc017c5e3063a37bc6098427085e16fc209834519220d6c0178195198a454c241423f8bc60e3c1c080e9057a0f7c876860f0046583c11f8a148703178c29882bf03be19d418e838f06b60e042ef8413001a43b42bb80230a9a071442e8c55266a181c1564675871e051433a80e9029e257433f85df21da1a2417f82a10b7e1a4c21488630a621a0c60993c700451a260a2814f071e19fc4ae86750d121a32349c0f30d06116407986830d1b) (ReplayFast.packedGroup 6 0x4e340a4834306c606946428427071608cc1aa808d8a5220c44ee8cd7186627944d289df196232bc68193ff1ec63f2c6fb84c5175a5594ad0808d0de231245b5830f0a010d5684393eb27d2212c103923c8687175c0a481470256031c016883113ba0d0c1a9872b1bd2206c4078579220e151406e8243848646e4a278c848487090c39343539062277466b8c3313be32c49fd93df1f9637dc3e88cdb0682208c184830f160210e41a7c1070bd50d0e6e9851703fd0ba615e909b06f6175a0adc17106f6177c2eb80e7057904de09b815a84db2bbc5738aeb15ca1ccc3398c7a84b320c44ee8c330dd219cc58a8b4b2b46388a101caf315ce2bac57885bd0ce635ba0f8c53104560a842df8425061624fa0e3c673162a40341f7842f06ce18bc310417d95d619cc55c4137826e20c44ee8cd71866277c65885bd02fa49243398357190e54b4a5490df1bee2ae40dd850a834b179c733415ba2062bac1d0862d1629052e0ce8197026b177c87680228207211c20b930f21361754893869129ee150c0098449039903fe2cf8be9262103de8768e4b0f1d02d6877854c813b336c7ad40858bb6426c042819d082a312c21f4085a2a613e4032843e805f426c1bd401b833a065c00bc37b0bbd0036431809d001a03fc00b814f016a1064209801b005e0c741d4883113ba30cc66b80f7010a04d462e8b3516a6410c50b8b7081ef006c07f809d001a09b400b80b5029e00bc41889dd19ae30cc449820f07520c742ad841301ee040c09ac42704e616145a98f4f1629040e4ef89dd13d232bc619888718ba293c5b48b23166a2d4c5bb855d0e661a94aef40f7802e00bc1d48893013a00340a780e904da106c209815b0bbe1efc25b837b0a9a06e47a38c551d5a052c12c838a805f0274006801701fe053c136855b0832104c1f6801b185a00bc042883113be27744f4891718662ec466b888718ba11945278b69161e2c8c5a981e3062206941e485bd0c8e47341548202810b1ed4102854d004631540e287e7266900be04e8413185a003400b80b501fe053c136801b005e3f0c5b48b0f16462cd45a98b7706221ccc2de91ce805f0274006801701fe03a4136855b08260fb400d815b0bbe1efc25b854d0cba20c44ee8c331e7e293c58785091645005e4318085013a0034017913909de09b42ad841307da03fc00d883113be27744f389e9038e24bc6198cd71322221c0be80f70ec2005c5918b530856485c2de827303ba3ac4520869e81ef30cc89c80f716d22c8c5a98b770d4a16f45e0827311f614bc1e1863281ef37ec1aa87c910961d0c3df8090810b0274006802f227212a4081826d08260fb407f801b0bbe031c1a9860f040a151404281e7195220c44f289dd13ce07c44d28c33194e109c82c82a516d22b845918b5316ee1cf4215921703ba1cb409a80f301ee0e2c44a823329250a9621795130dd107c64ee89e91866221c233937f29da034ea4686e8805f040c06981f1009a00ba028c5a70cc21a7a017c09d001a104c3df831d10520e9c028802e83e30274209800d0832040c18e80d305d2006c07f826d106227a444389e71322277461989e5134a277c4da83630ab60fb42e4883f054a109c1a181f116d22b845918b3516ee1cf439981dd085a10ac2af846d0cb223c44c182fd00aa196a0f8c439086e10bca9694a9293e2b346bd873303ba32e403e88ef2a4e529c6d3863d03e22ff21a1c413001a106418e82e91052056c3df826d069e12e42ef861f096e1532174c8290f7e08143628a730a9a04742a0861f00be3224a5c42a593be27744f389e9122e30cc653888720b2119423394ed035207740ed84631599034e081809d001a156c20983ed01fe006c15e8a2903ce056c41880d30ec2277466b8c3313be24bc0e3817d054a005e6fd842f002e162c7868b1481a7277466b8c3303ce071c0be80d3054b2c8c59a8b530856197c76a8a4921be130c28540d3884e37ec1aa842f10963af40698b14838f27744f48c33110e35440be415b84ae056c2ed417d95a62b347098ae0802f10e421b842f0de22c544ab835701ee005a081c863013a003420980ff0036040c0e39139178205f410241c7820602742098c2d04da0fb407f81c7054a2da457081e315610a966168a352e3d05f6616883113ba30cc5d88c5d02f9071e081809d001a1ed42098c2d07da03fc00d82050c1e153401185df0bb619740e281570ae60af402f861f04ee4cec395883113d2221c1af94d72dc505f6570817d161d040e04e8413185a00341f680ff0036040c89c883113ba27a46198887038e3bfc57041c7999635445694103813a104c616826d07da03fc00d81c702060ba41a141039562040a0e3c01b01fe0274209800d04da071c3df84570ab610641f6825706b632a4152834f0bbe12dc1bd84a30a9a152430f8e8106062ef21a7c34f03310d6e294883113ce329c82c89e9110e277461989df122e30b41ad835f95622b821add69b109e19bcadf846508ce076c23141c7985a0af441889dd1866335c12b8c5d038e0d0e59a873316d1095e1a185da82fb2c8c6cd8b52813b579c04e40a9884e4a7c616409d813a05f40548771248a176c2ef849f0a1a0c841af835b043e095c3938dba86f7008c7f7854a86ab1ba4a8a8c5c868b32b442343438c1e182c2eb42738cbe198c5a941c7985a))) (q (q (ReplayFast.packedGroup 6 0x28c2ed85df0bea43b41bd84c1068a32b420a83d70dbe20a408081790a1e509cb4d40a380c2003403b865d0c3e00b441889dd1866028c05a86091f9e039c1a2930f0946037426a80592d3502d600680770cba00b441889dd18662144213861f05a2178c84d837b0bae17d408780b52ad1043e1929394816b0034016883113ba30cc9fd80b51a222bf205ac00d005a20c44ee8c33109a1f4435289e7194e41644c889df196232bc2e4883f0e6636dc39992af1a2202e43568acb130602cc45c85a907e2196a051c02d15de2b9c3998fcb27be56842138cdb00f312e47334077816a152c2a68609213643b42ef4061801a018403b807915f214c4086811916462da45e383ef13be0044051407980ee018400680790f56043c11582a103be16fc22e830b07de10bc7a78e3b140238842be410f80f21eac03b8061001a00b4136883113be27746588c3319ae37ec62e952d2952212c08780111ced043e183882322060c2c5e494c680f30184006807703e200b441889dd186609b44ef8dfb0f92245c0e38f3f04b201e42ed82bd01ef0eb4087407980c201dc00681f1005a20c44ee8c3318ba52a4a96873304b209b44ef8917038e3cfc6fd87c9018e04dc2f3803080ef0184006807900ee2be42988a4f021a04645918b7716d22cd45a98bc707de1a94399921713be31248e69121195e32c448b8201091617046b186d5042a1e5c0c7818c80f3018400687ab108e3abc0a5841d1d360b0416480f70bbe175c30782bd072a051c0a480dd0d8a2f14403827480ef01840068257057a01dc15f822b0542077c2df845d07de10bc7a782ad1402072448b8cad076e039c0ab801680ef018412b82bd001a00b441889dd186601dc2ef90ed06f615340e2865d0d1e21743748f3f0b3a3b7203bc00d005a095c2ea80e7195a01dc3748ab90bce3a8c29e40779ba6544c185853c80c3003403b87ab108e0fb4987841702e6055415f85310542077c22e85bd00f2031c2ef90ed14ae084c687813f00c101e615085bd08ba003415f819506c60c945e482131a1e0186351903f00f2018421c843703e62c9a0cac5e105fe335447e415582e6153c016883113ba335c0aa8b3516a609cc82185bd16e21f8444f8a5708e2069481790ed01ba177a0aac02d10622774619817318ba37ec21387c91d8a069409e81950bb6177c15e90ed0ae65b2452b829b07b213a406285a302a9065676280dd0329069636185470f11065615e824d21360d9489385d7039a43b42b996c914ae0a6c27488d882e70814011808d8aca05dc3f34077801a023415f853104560a840ef842508ba0ab403b854f0b7a3c9c17f83251cce1afc360815b0bb6177c15e90ed1c961b84ad98573108e03141e981731d020d4a0adce670d821afc19281a51c4e038405d8223195a12947e08427071a09444d74077811a14c415082bf03be0ab422e8425001a08ac002815b195a0d14252930f0ab601dc2fb8223042e17bc2ed85df091643b41bd86df0db615340bb8179254e265442e899b05d10236006802d1062277c4f289dd195e32c44d28cd7011a2be45278b7716d22cd45a986a50e6636dc10182730c8629242de8e5f21be02c48a68715088610040c78194840702345bb800d15f200b441889df195e2da459a87331b6e1a945a98a4f13ba335c4f289a5196217240ad834507da4c3c2ad8195018e176c2ef82bd21da04ac2a680030cba437c0c79069065d06565b481bb0682208c1848b0f00662dc46a284c7182a19ac076408d801a00b441889e9110e279c4c889dd19ae30cc4ef8caf107e090c2a78dfb18ba1f244258427011a176c2ef82bd091643b409582e706c60d0c42383ed261e156c251857306a606549f28203098a55941a782070db21b5415c833b01aa397c7728b4a86a70c9473386c11b0e56cc1c682510e3623621a1c6e11ccd0b9e006802d106227746198c5d1bf6212c4ef8caf013a4fecab486a5053a1ccc36c8ed30f26211c1f683430676397c61c408d801a00b441889dd1866090c62e8dfb109620fc06382e70256039c1a283ed261e156c046848b06860d8c0d284c5069d0d0e41889dd1866277c658809d2ad20d4c1a18340811b04ac063802d106227746198c5d084e37ec42585d7271a05241aa8363034a0e2c119808c86ab20c44ee8c33013a55a41a98c4906871ccc1848afc85cf031c006802d10622774619824318ba109c6fd884b05ca1f244f4888713ce264466b89df125e32c465783bd107e0af484d85d709160d0c19283e507d60fb49878417108a156c25185731896449c4d780a5011e0b9ca24881d18b21cac0ca93e50406131436c86d5042e03541a08763104623121a1c02d1062279c653905913ba30cc62e8dfb1096277c658809d0ab24fec8c982bb0c8612f2121c00d005a20c44ee815b195a0d1412185db0bbe0af4876837b0dbe15341e9817702f24a9c32e885d05d20eb452942e9986633f4b4d424382b60d14987855b082a0fb4656800d107e031c174812b0686122c876837b0dbe15340bb80dd0cba3154009885d0af616741218363034a0d3e29493e5005a20c44f4888713ce26444ee8cd7186627944d289df196232bc9ff86d91f9637dc36a82b92b4203541a08ee310460c3c5a5867d069d090e016883113ba0d4c395824286870ba4095802d106227944d289dd0bae) (ReplayFast.packedGroup 6 0x2b343048b8f1fae16740918555011642a43138828813f20c44ee8c3311fe289c4f389910c8627a444389df19620354187801111c1024601686631c3501e602f8061001a172441f80770cba04b403c8223072e08ac0ef85bf073a07741f790ad125224ac48089911ada39f410b80b480f30034016806100be20c44f4888713ce26444ee8c3300ee01e404f865d0a8204b47a78091159904b686a8fcf21da183a048d0a903ba1f9c3d58441108e038c08e83ed08ce4ff4048409f801a00b430f865d04ae17d42f9883113ba30cc3748851109a109c3e48c5880f3003403080770cba017c23f8e99185a01e411585bf05fe0fbc7a7812d1406088c4808efd21a901e6006847f00c201dc32e805f00f22c147288b1880f3017c616800d00c201dc32e807915ce2c440d18f4e80f3003402f806100ee197461684d680bf0184006883f077a017c03c8af90a62043404f8b69166a35340ee873313ca279c4f489a51322221c028813716ee1eac0a38363064a399c44f88db0d422dc40a4884707da3ce4236842705ae3e9c1c6826304c206843f3809082931974332860309761c1c1718270828f2ddc2988b3503ba35344f3899100a227745d889df19622da45278b0f0612062c0218b71151a190c0a3814d129622620a3c6650de2191c20f413780f214c4030883f013e017c59a81dd001a2be46a689e9110e277c65789dd16d21ccc0868a4f0d4a36dc323864309b223dc09b8793108e0fb473941379b82085431c410f85c2118207cca4f08d629c41c98a550cb20b5423040ef9cce1b04087408f8d4a277418488fb13be32bc6db89e9110e2ec42358a710626496203cc05f00c201e407781df011e03e4733889f0d86016207cc061001a017c03c80ef03be023c304812b0f560f84237847f04560bfc7f08a09110e29c41848a03120235d41cb85c905d60e4c1d8891108e20bbc052408f8cc6003411582bf0f56178c111839d011e07741928e67113e236c35086c30d8a084c052872f1cc203e45018a07141226646ee8991110e190c34f85a5094a3ce42368427086e0bec1c683870b2e08cc130821712f903e6192836303ba198c3d58df710a2213433c86ad084e1f2445c8847071a0e1c085930f04c2097440e85a50ae61a7c2ef898d018e1fda077c0790f56017c030800d005a03bc304866301f21cac8dc851b0fc23e3c7d040f99f961f24238828a81df003401680790f56017c1de80611062277c4ee89e7196224bc6198ca71322416409b8df710a22134aaa84270f92211c1f6930f0ab6069409e80a501de236c1c6838704c2097440e86470b4a15cc34f85df2dda06a4063903b037636d410b85070726233432c81610b0e07f2077c02d10622774619885113ce329c82c8cdb2ad20a740778fe1159503be41889e9110e279c4c889dd18660356323873303ba418c05c820d072621bc10b85251b8101e602f8061001a172403c81df084a0354095860901f2399c7ec8b8f022e1674242855501de0fd46c340f9845611fc17f83e11fc20c245018a091202221c6ba864305d5035602f80790cc610941b0800503be003411582bf00c2088c1ce81dd011e399c06a8a03140e28244cc88c11322221c321869f20c6040409d80c70bbe122c37086db094a085c79c84370b2d035673383611dca084c360810f1e62138c2aa408f83ba0e74331839705fe0f847f08309170603e40968a03140e28241ff8901121a26444439063029a11ac781865880f300340168c4300c201e4304813710a2109c0478e671fb22e3c2a893c0811f04dc42687c900c201e4b4d90d50c12179c30d949080f304dc006802d00be018441889dd13ce30cc4c88851109a109c0a38e6700f2023c84d81c50aaa15ec0a480d509c655ea0a4cb2f159e0aec0ee896301af190c95440d5801a00b441889e7194e277461989e9110e26444ef8caf0b921ccc32180d71cce0c94006802d106227746198851084e279c65390590bb603542fa8d5c811f0c941f5820b1e6226bc047855481af190c82c8af315920aec32381dd115a0e4c06b869f0a4a040203cc061001a017c09b802d10622774619884d10a2109c0a38e67064a279c653905905665684ab294010e66190c03c80d5801a00b441889dd18662134a0086a110a2109c4f4888713ce26444ef892f195e20fc2ef848b090238c436a86c7042a085c06a8763041638140fe4079864a426c03c83eb041626ba0a3c02d1062279c653905913ba30cc42889df195e4fec66d9569053a1ccc321813f9b6e0aec25e41378cc6017a087ce6705661afc2238449023a4d7c30140a38a6e1cea03cc3252136023c22384d10972370c20b91270c05017e1de8061001a172441f80770cba150430f82d100be01e45bb8af90a62293c086809f16d22cd46a681dd0e66277c4f389e9195e329c4c888871b6e1a7c05a85a7031e0764538819103624484184826280f3018400680770a82187c02f865d107e028c1cb82bf0456077c0028361084a01e45018a07133223044c88137021e088a09bc00d045643547e780e709160d1436d83ed261e085c2ad859a821f17241ce81dd0d3e040409d80c7031e177c05a848b042e1b6a080c4ff09fa3b4a03cc84d10a2120c213807907c1017e14d805f0f56081498840b5a13e1842051c00d005a018403b852d0a82197441889dd1866)) (q (ReplayFast.packedGroup 6 0x17c04e86050bb601840538a031202327c006802d105e031c02f90d9093e01846c180971c3a2c64566872d01ba069c58d40a78c3e197486c849f0c0a095c4288f3f084e36e427b85f92729028e02f809d0c0a176c030800d0a9650c414c909a813b0034016806100be13bc41889df13ba32c46198cd7013a05f462e8dfb183e52a4172884b125e3d3c33c8b151daa16f46e4914d000e0354193409d801a00b441889df196201844ee8c33122e019455c8c1f00be335c4f38991014627944d2883f10a2213479f94a90f920d8c05394a70e5a1a8c3d5844110a237dc27785c91e9e10e458a95f5013a1ab40958613117241ac2ed85a103ce0372053cbc901c60e5424440a389de00342e4883f04ae52d43098065109a1f4404ecf4f01722b344b1898303ba427c3b940658cba374ca89854b085e58a2030c0650a62018402f9139261e181486c88470bb60d14245849f0f26038426a823e805f01dc0174061801a01940868b69017e27a444389e71322329c4ee8cd713be32c457c805f09de17245a980610b7a3b54139809d16ee028c44f8b710ce21324351800d021a02fc4f3899113be27745278af909de453447d830f014e1cec570896503ba035a051c27316a616f4817861301fd02762988ed50b7a32bc5b48a4f0d4a453449b8309061e2c3c0198b710e5a19c42648db70e761c444b2893901661f642d58797047d01865a98531149e003457c85c9107e01840538ae103ba027458783250116109c8c080ab1e7102760ee830901fa062c0ec80b480cb017c04e9139261e579c02f809d22724c3c3028065001a00141b08425005e198c0518a0314022824480890d136a221c06683251cce4dc4241876f04ee38e41f4909b0bb503363318361000a08ac1cb847f07c20bfc5388309170636bc7938d7501e6171460d8213090608dc23b95b48147344477182ff04264dc4733402f8c0a0034053802e813b01940ef800d04560e5c02f82a108ba027403b854f0b7a1eac0518a03140228244bc9151110e033417f889f04261a8c05384a50446173c79c8f0d086e1682066c7ab19d23c9c11186a10762184c28f8471087d028e3d5800d10a2555421383e1064a211c78d930f082e3144081843e813b019422e82a103be003411583bd00be00141b08425013a280c500892f136a028c2de915112620c3c06684370872048c29b85350879048e46287d10ed90336006822b013a280c1b082a1014616f4498830f060e117479382ff22a228244438a01136a26640028397077a13bc2e480cd09061dbc3b685370e2a1c44475893917fa2acc36d833706661192066c09d1406003411582a1014616f48a88a01125e25e422e84ef1cce1b0435f86f70b7a0e5c78683570b0603cc319815702b60312051ca09110e281c4c8845d0542003411583970b9220fc0538223073a33a40ee82ff064a022c2138f3914e202aa04ec36108ba0a84006822b072e0ef46fb8851109a4abc21383e10f92120c3e886f1064a399c35f86c1011602942de80a312ee0216786807989763b72032c00d005a310c03c866300be0274302800d18ba213421387c900ca029c0424065a2724c3c302800d019a0c9473383e3041610fc03281230d8e3d34813412388e6306a066d1392d361fac60d927d0d7e2a4c1a4409d80f20034016805f09de153c41889dd186631746fd809d019a029c04287ab108e4c3c20b8103895216c40f281030bbd0336172884b1062279c4c889dd19ae30cc4ef892f19620ef4066812314662d345a495a30cf20aec3e88b4b0de21ab473386bf0d82029405188231146062c10a814d08be0cfa051c92f229a028c462412385ca212c66b8c33125e16f47868185190e1ab44a38007251a1bdc3809401153a45342d04007800e11d446240cd85ca212c5758af32cc21f44066409d801a00b441889dd186631746fd82e51096335c4ef892f077a017c277809d044255a461c85bd1e1a06148a68c8700fa272c091876101aa1f6a091d69527f603362de8327000e033206ac6a30b41033629b88c480f3017c0068077014e01e4302802fa1b200bc2ed407980be01dc006802d00c220c44ee8c3300f20c9443f808a81570ffc05a40a78c26167c2ed930f01ce0d12045c077001a022c98784170952167c2ef909b1896164a045c34502e20f9203cc00d005a20c44f3899113ba30cc02f84ef109a4fec3e885c9107e344405c896313061dcc2ad909f261e073c0ee8345033e2b2a03bc7ab108e05cc9874061801a19742a58171068a4c3c254867a80bf0034030805f00f22be4298810d02322c8c5b48b3507de02fc39989df13ce448465889911ac6062c0088a4f15f2172441f812d00ee2b8432e81dd019a02d203cc05f00c2003403c808b057e08ac0ef85bf014e0e3c23f839d0446021c3048b8f022e3f5c10984bb0b3a155447f872f0d46072c50186e30715029e15f85c9001a178c04f85bf06c6198c217822b0616172469288ff0446280c5048609171e021c4808ddd110e12ec1098d750c863ffc39786a31cc2000c076409f8cc616fc217822b07de3cfc17f81951a4a280c5048b83121a191c44380a701563ffc0b4408b801a017c03c802d01162c44048cc4311fd022e030800d00be01e4048802d0cc620c44ef89dd195e30cc47f8ab9109a190c5138b190f921ccc09f8b1d013e) (ReplayFast.packedGroup 6 0x27ca045c413290101fe591825f205a0fdc57c401b8f6e006c03495e080f721ac711406f800a109c00683e080b30014213800d2ab900d624286c6801b0c7c006402f995e30fc49b961d1805007e1cc8ea680371edc279401184b61f6a006c68b03a500164318011000a00bc00d836100360044002807f042612b4298800d04561ee43a783b9044643741ce82a12cc2280c48085dc800b006c298800d0456004400287b10d6e007c2df830b07de10bc01a88ff1402245c1e482770f1e1e2c79a880700f61bb42578552806b003400d801f0022001435b87b1013a42441098eaf04d6129c01a86b70f621d441b5902d015e05bca71854b228a4cec30f40358a6216fc217822b07de1adc3d882bf0542131c01a8ccb1aae088c5018a0101e6240448b83b70ea20dac0ab902d015e039c10780c51cfa038c23f401f8022001435b87b10ea21bb42578264800b006c298800d045600141b0801f0b7e0c2c21780590426120c71186ab1fd256d4501893102ae14bc318802280b3006c00f85bf0a62003400886b500b201bc045838f044e11fa045c6630d6a08ac3dc8d2921661ce410785030b6610bc1f7830b067e4cbc47e82fb1866474c40e406f813a004202cc01b0a62007c2df842f001a08ac1f7830b06c20044150845d199600d45018a01044625e448b83b70792055c13f828506a20dec2ef80e721d5007e00d8531057e003411580110f72029c109848300de1d4400f807b08fe0e7402c8222803f006c2988011014e120c002836104261aac15f87b901163b9450089b50eda198c037800d04561d4403d80af014a024402c801f0c523ee2048c5311dca28244438a03121a24041cb83e105fe49645388309046e35d423b408b8022006c109848300de0bdc1b0406f86c21aac00282a108ba59841e68a03140216f46ee89b519ea1db4395852f00f602bc255406586160fe40c4405f8852017a017c7b11841006e43180110f7201bc00d84ad01b22af200dc06f005e00443dc809f001a00b42e4801b00ca293c59a8b2302322dc439883ef0ea202bc0c9912100f602944ef89e513d232c448b8997134a221c6b18097041e40b45bb90ff0ace157c356807d11621c5447b8061042246ba032c00d005a314c00680110cc61ee40168c3302623cfc672830701c6129c29e401b80de00bc00887b9013e003401686c9108e0fb4757883113be27944f480651962245c4d28887166a2c8c08c8b710e62358c7ff87510a7a083c816801b06f62ddc03581570ace157c15383cf0d5a07ac9124065801a027c017806f00221ee442383ed00ca3abc4ee8c33011619742a0861f0a5a1ba43f385b30d6e06ba045c54b0a9a065cb0a4065805a20c44ef89e513ba27a46588917134a30cc5d88cd7110e307c03286eb1e9e2c6c5888b152cd21cc475d84c71a8a43f486f881f0b821f544cf870d020e48d42854077861a1e6a037c02f00221ee4006802d108e0fb498784af0bbe031c6da820f0ea21eea017c00d005a2be40178ae5012200bc008800d0f72027c42383ed00ee12b40378abc80ef2be4572842f15e200b45738731106a2ac44ee8ac918662ae432e8dd30a96153430490d52862070454d8600805f004400687b915f2027c016802f0cc601dc5738e290d6e5684820407795f2198c5788731106a27746198fe1109a2b8cb1895a0805f004400687b9013e2bc457c802d00ee211cad08af307da02ac5738e29077200bc413903b0116109c99c40ab8d562be4398883513ca27744d28c3304121c1c427884d15d612ec66d865d2b0e399a04fc00d005a004403f87b91a5242cc107809f014e02741e387390d6a00b4591866310622774619884d0f921c8438f8fad007d029e00887b91a524c4204fc0110f7234a4006802d15f24c44572842f1f86027639c87b900f642cc69486b500fe211c63f82c90036065c3118ce30fc2152c9538a9f0e4d00464318010812f0574b38406183b63e4a02fc3ef1062190c31f401180be018404b8b69001a04640868af916460fbc05f89df19620d0406382cb001a04640868af916460fbc05f89df19620d0406385310316358c4f4888713ce26445a980111ffe0fbc52785c9107e176c3098ae103ba42ac6b680b51ce610ac333875e812f018402f800d0b92025c11585bf085e02742f180a70cc621445048887215a088c71c847f013d029e02f809d0c0a003404b822b00c216fc1f7842f04ae176c063860f0a76029c32e88511406240451c85e1044613dc03940a7a1b2127c30285db04ae44e42a58157286202ec6d1816b1fd21b1414984ca813b003404b822b00c216fc1f7842f0616077c1cb805f0b9211741508f4f1f82280c50082231202245c1db8157013a07c471d864702be1a8c3538213075e0bfc051c18117910276309800d045616fc1f782570046152c2ed853b0d1e26fc06381bf1726178204bc00d00be018404e80970cc6028c01685c9014e280c5008a091202327c48b8887183e20bc6c180ab061610bc1f78d631baa3c041a083c903d6057c169910b115a239c3888fd5223902ae58c8acd0e5a044458d40a7801a017c030809d012e198c051802d10a2213479f8f4f1a224abca5487c9014e04c458d86770e5a20bc4ef89e51962269430290d90bb6127c0638db9037612ec07640a789b64dc46af40a3805a310c55c40978146)))) (q (q (q (ReplayFast.packedGroup 6 0x11e21383be806b001459d858115fe00d47088831164a0e3c0aa802c806b001459b8b3b0b022bfc41f89df13ba279c4f48caf1866335c4c888871e9e21346fb8bad19962c4c3e889070be2109c4b1898311764d84023802d0069011e192883f0e661dcc2ad8249261e026201acae9120e23c43e48aff145e36dc01a807920d500d60ee80b5032239ca018c663008e4f94018866f0cda19740028035005a02a441889df13ca27744f389b5134a30cc653810301562d8cabd8b6115de213c6aa8427295201f42fd86ad064a23944ad888f021a081c975804915ae5bb4aff410d86c608ec38440ab800a011c01a802d0cba19b433780310152040c41889e9110e277461989e5134a277c9f280ab025a290c579810d16d504b641889dd18660d8c4ef89b5109e10dc03e85fb11ca256c096823b278904b621b86ad084e20c44ef89b5196228fca538af1064a1944196815b1a6902ae0168103106227a444393e50cde2a7442580ab1062277461987cb0fa6241c09b8374820720c44ee8c3302062d8c5b08d731609040e07f883113d2221c4ee8c3313ca26944ef810302fa513c66d810d8e5a0432081c0ff106227a444381490157040c5b540a9805a2cfc59d8b3d1eae02ac57493c50e5a0ef4726882f15fe277c4f2812d195e26d44d284371b6e01f41ee863c806b011c018866f0cda00140a58035015206040c189dd1866388c4278b19084e00320c1cd83105a2b5c71c8528830319b43378047000a1974018814b006a02a41b193e50302109c2178437001a1a2c03e85fb16362c7456688e512b636ac1d189df278a26d411d4181825a2dac61b8daa825b213c0968a03193e360c7088ad921e22cb2054c17d2aba10dc21a944f01522c146d5827713be27944da89a50c7905f60be8c57160905f661b81f882cf01f413388f7256d00d6337866d0cba2a74abd884b02ce0c74414803516d61f5c3968dab0de227944f489a5110e05ac078815e82d7337408b8233111a180a01ad3e50f961f4c48386f1026e0e8c56c811706e200d4301413791e220c44ef89e9195e221c09b85291c724fdc95b4167909619bc336814902262dac41887d713d21bc4443815f8a3a21da0a4c84b0cde1f2c3e98907160e23c41cc81491709052e59f8b3b167a3d5c3968e4d15fe04b4213842f001a2c4a023c0310cde19a432e8005008e2d8c0a5802d10622774619815f1c46213c58c843501de2c120afcb3b1062279c6538aef0cde19b432e884b0fa60dbc56b80871062277c5778cb113d2221c51d961f02bb35d4412414b800a043c0918b1929522c141cc8b8513ba0574a704047806219bc336865d000a011c0a5802d02be20c44ee89e71866329c711816902ce55744274167805a20c44ee8c33109e10dc21a865902cd05a60778087088a03cca014167805a20c44f38ca713be32bc07f8cdb0ca2059c0888afd0e66029e6c780a682cf53a4079844482bf00140af89dd1866213cadb843501de2bfa0a5c005021e048c68e8a03193e20c4b8f811102cd011e37b80310cde19b4334865d000a212c023802d02d220c44ee89e713d230cc5d88ca7110e052c0088af305b20cf41b78f0116122b6c1b98b1c82d32cfc35287d30be222ec0af89e902c205a44438b13010e10320b4c0ef02c327745d889df15d211ec57f80f30612111449b812b1541011e002810f0246011c58e8b09022605745c24047800a048c0b087c9120e222c0b483a3073205140238745022234e40b38afd09762794399849512a105a63e986f10d4a001409181610f9220c44ef89e9195e221c0b5815d144604dc39587331f1e05a457e416b906227a444389df195e1a9451381370e561ccc7c78b1102d30c840a180a082c32c4c57f839902ba057e6c18e1115a20444592415d93be27746198bb11f7600dc079812b088900c6337866d0cd22d345a4900d00624fa43e5872d1b56393414889df13ca27744da89a518661c240a08d5502a3225c03e895711ca08ea018c6691466001459b8b490cde19b4018802d1ba620c44ef89dd196226d4619865102a2388c4279513084e10dc21a86ad0cb207fc192832d0726056e0c58799104601dc24880cc82a300b40a54031800a19a459b8b4902a2544c0188e231406327c7088b851062421c0ff838f02a900c633487c902b60e8c342803115a5056e337890711e219b43e986f1085e19a4519883113be27744f48caf18662ec444381370e66421c95b81dd15a600dc1d981ff02ab09240494151800a0c7c0a8883102962774619884f084e10d40ff81d30b12399a0a8c6850e8a2f620a5c66f0fa6241c478884b106205264f48887028f1a6495b413790ee04c63cc8d790dad04b64f08140824732a418e834b1051043e6548a15082632b40b8916280631624018410d8d460a446588caf0266213c6aa88970f661944326887c82071f5c3ea866f1096147441240ff8442287a06ecc7d146503661f0884e81af19a43cc83390725035610b89a2819b32bc61f89372c3a1b6a062c18504c60b9408740bf86160fbc8928d62800f1ab4378892f196232bc8a6872d03161ecc076800700ed02e643c839281671e4c65686d5030600a2055cb3b167a2ba47ab872d073e38bcadb40a79b6e0e4a052c831045e054204fcb1315d23d5c21781a32b6d02763aa836c812f293459140918eae) (ReplayFast.packedGroup 6 0x2ddc3528a4f001a00b457c81330ca236dc053805990f224dc18780290ba60cec9ec400d80222ddc022805916d22dc4396865d13ca269400683a307322b840b58b0e801b00445bb804500b2178c4ef8caf000a2d145b48b710e5a363c32e89dd176227944d28a4f001a16ec0528b2301522b840b58b0f114214240d9810509da22da054c00500222ddc5b4804516e21cb40ee808900b2003405289df195e2d146c7865d149e02a418e88290ca20e4c43c81e70d8e121c22540a9964627a444389e5134a293c5878c2d2cc6142495b84ed11e502960028085077a0cc45a2883f16d22dc439681dd0112277c6578d8f13d2221c527865100f102264f4888713be32bc052407991c613649cc400d93be32bc5a28b7716d22dc43968d8f0cba27a444389e5134a1a945278937011205ac57081dd0ca2003459183a7062e0c644da86a513a21534014852f0f3209fc3ba400d866220fc1de800d084e01e2044cb690d4a277c49b8b71161e46ac13483111646021439689e9110e277c65786a503ba0224052c79910ea3002044ccaf0166285202cc9df195e00145a28b6916e21cb46c789e9110e277466b86a5149e30bc5a9866b12be01640368063005a374c0628db70d3203e2031cb23000a2d144ee8cd716e2257c41f833100c60e8c042c05315c101b6352872d00b2277466b895f13be24dc4f289a5136a0c6418b80ed0992225438a82830f9e25646bb406393be32bc5b48b710e5a363c4f4888713ba335c4f289a5149e031428e91d911c60e4c2b3865880b3277c49b89e5134a27742ab91ab04d22f4a01acb4516d2193452793610e1600d42248447166a2b8474087430b122222022c0110066011201ac33113d2221c41f83bd26c2109c8ec8034808b19744f38ca713be32bc0028011168a2da45bb86a5149e2c3c8d58045009224dc02c8af90ca2299459a84db0222180c0e18ae080b3178c58783990cba27a444389dd176227946968005168a293c0878b23185a228407981b30c06111405084bb02562cd490981050d3622da024c30906222be40878b22808b00140088b4516d22ddc35289df161e46ac1cc8c2f16a609a4147809715f21c2c59a8743166a2d4c61789e7194e277466b8a4f00a62b841c881dd01fa04e42f68045009212ec727806d1115014e1d99332806b077455a8efe8063277c61f89e9110e47643268caf0d4a04c44718eff05850046008800500b2014c00280310022190401a8d831c2216045688b2515fe021c1d68249166e0224418809300c5014e008800500a601663208b3a80a70044018800500a6190459f40538c822774619884d1dc6344442884270f92335c0028a2f167a2bfc9b08ae900a601640ee80a880b327746198df714b2258c42687d113ce26444ef8caf0d3e427c2d58733027d014e57f8085166d004600893e50062001401a805300b2360c418882d014a0e3c1cf872b040e14a4055872d14762d8c0c18ad71dc62d241958a030b6a17442ad87bf12e225e44988a15218e02c43288b1909920c5c27d87111c92174a055c00515b238e4195804b16961efc2d88a15108e529c3748c31140612ec4bc8527100a10841bd80f30c1e06e477b4059802200c44ee8c3300b22d8c7718b6080f31474471846680b3035c2f189dd186600c4008800527ca00d402986e900f22dacb34872d148619447a789e5134a27a44ef836310a24abc7b880590be21ab4378802d15e6233445d80ab026605940848825016e085c38a80f7892238c206bc9dd186600c4008800527ca00d402986e900f22dacb3489e71322335c4ef8363169a58442da895f2ab2193404cd2af126e15fc058869f03ba041a03cc9e713220c944ee8c3313be0d8c7718851109a37dc9578a3f084e1f442f886f1117601e42f1800d15e202ac9758ad880f330cc42687d11dc628fc9578df70ca2335c6578b4b100a16d404c405385e23b1c4ee4035967e2cec31a8b3c802300c4008803500a6360c4188ad7005a162472940538062004401a800513ba30cc7a78851109a2c6421387c9077e277466b80792c0500d6ab48d471609004601a803100a600446c18e1110620e3c016831d105216240aa8ace802300c401a805313ba279c6198ca71e9e0044018800510a2213421387c9016a05a430f82510972134c7208c3c816b0c7409188290972187a008c03113ba1bdc05a8b4d186621346fb92af13a6004205ac9dd186621444268df7255e109c3e487d10be21bc445d936101ee277c61f80dd13ba335c1b180b515d602ac56940b580f2431a029c053016a38445c2971f02222bf205ac9dd18664fec32889dd1866277c65780530bc61a944288d11109a37dc79f92af14461f4408785f10de2336c45d80ab1596044457e873314ca21b4289833b239902ae4f38ca713be32c41be40538dee00140558d831c2220c44168b852e3e0e3c016839f02262c0451182db0d4a4ccc6168afb1e7e30c45018a0712e225e449889910c9a0c6418b86510b06014cada87990d9a110c4a085d280a740cc3e887d3099e27b40d58c7100a502ae4ee8c3327f6279c4c8865113be30fc06e89dd19ae30cc65786a5109a37dc68892af18721f4416d9033013324dc32680b101ae041c6a781dd0afe1a7a01ac031000a2cfc2c08aff006a02645018c9f1b0602a60438ad0813300147a788511626)) (q (ReplayFast.packedGroup 6 0xcc402985bf04fe0a144b085cb0db500ce17f8823072e088c0a281dd1e5a2a3495b823710f623ca014c00d0a620044241821303be10941b0800500ae092c01485e3006608ac023836300b2088c031865d0a5a3ee4183807280c7045c7eb86030c1a12ec7d882be80b30e5c03680591dc6280c50088c11202018c066406d819e24dc47d88bf12da23f42e98063892a25ea02cc66f0cda197402c84372b6a14bc2a64059861a0c3c356843d1172124408580cd2ab5011e29882ff1f220362019c00d0a620d840028057084a0044241824b03be084c0148035140226d43b6852f140624c4a3182770c9a00cc2a6852d008e16fc13f8590808f104c24d40358a62388c427806f0b7d00ce29880d91406280449889b5060e00eca31841304ee0fa40b895c680530e5c150845d030e1744b30903f0162280c5008979136a193486394630eda13240fa844c802300342128361000a015c12580110b6a0a840148033006a16fc077852d07ea0efa01ac22b0c3214c2019c22b049616d415088230a62077c1cb83e108fe00cc4288a03140e28244cc89011322221c3288d75006a088c08884050c9a1b6c1c9821510f100d6480839703ba0eec0a6403385fe0f8412585b5054216ec41181df0a621974336866f006604ac0888405006a085436d899518662ec43c280d8806b16ec2da85b9072e21ec21e88b706ea0414501890d128500ce12583d1088a22f40798bb10da100a60068005049600442da82a10dee077c212836100ae14c40878029195216fc01a80331406281c50489991182264444380590222101476986db0e56083c1d980470d7e13847c78c271d02187c08a860280b30e5c111814503ba36f434f909f0b9a172c276813b1da626b40808734806b0f84002824b0b6a0a8465488230a62077c1cb865d006a280406c83750f9221ec14287451f1e0c840a1844501420ecc06d8405008e506c10783ed0db624541e440358cba001412585b5054232a40ef8caf136a00d408884051da61b6c395820f0766011c2708f8f06f2180a023c32101b60d7201ac65d000a092c2da82a1088a050c54983210136186c29792088053048c05a831d195220a429685410d7e02040314011802200342128361000a015c125853100b201b41158035005228047a78851008e16fa014c1df049632c449b914d1f3203340438651061e16fc2038029044618dc1ce919280db0034002805706c2109400880590a6200cc0878ca9140624c4183803b105202d404386bf0c3a018e08e8c4080b31bdc29881df000a092c1508059045600d403189771402431c42684bb0f923b72031c651072e32bc49b914d019a0c3c2488495092e002c36b89b10e6901661508531000a092c0198a0312f224c481980f3198a001412582ff007648ac02982228023003422e865d084a0d84002824b0a620044115803501de18642df4035845614c41f082ff08fe0c2449b88fb124e280447e8d750c9a0f12008c00d08ba19742988361084a001412583970022048c0878a0107c200ec2df837512622464326861709da09fc1e440339a221a0417f40118106043c01d8936801b00445b4800d170a36ac019400d800a00445a28641001900ce587803316e100c63cc88750dad00364ef800500222d145b48b77149e1944006802d15f200c45b8872d006901164f38ca713be32c4067851312f500d665780a71b6e30fc352813300b100c6008800d15f200145a289df16d200c402289e70ca2329c4ef8cb1195e293c5328b35022225ec57040318022003457c8005168a2ddc5a98b690d4a0a3c01a400d801a00445b48b770d4a00c4024c9dd19ae27944d289df000a2d145b4838f07460e645708b0f00660cac5b8872d014a30bc5a989d1218e122c2f284bb0eba012cb1c4031800a00445a2800d0ca227a444389dd176227944d289df195e2da45bb8a4f00622dc43968d8f0092018c591806d01522b840528b0f185a2efc28e8237017102a64ef8caf0e5a363c328891703ba02242e5839325e24f6446388790f2602a2036c72d13ca26944ee89df0d4a293c49b900506220c64587806d15c202960b5808585e6187a036c9df195e1cb46c783310ca2077404484d90052237410c93d880c7018c0ee808480c70ef44ef8caf168a2da43968d8f066219444f48887149e20fc04480788093277c6578005168a2da45b8872d1b1e0cc43288c3f13ba1a945278c2f16a624dc88c80b100922c8c036900503aa03ec04482c2809300145a29119077a02144ee8cd7000a2d1491580fb00c500c600689dd176200140088b6916ee1a94018872b0e6600cc59a8b0f0092043c26d8111164622845df80f3046611142a0865680932c3c4ee8cd7168a30bc5a9902f00a6025a018c331168a19444ef8917195e2da45bb86a5149e363c018810f164601245708111166a17944368d4f0f261e641c98507118e22cc05288790153221467640a5987e24dc18c821c8093043c59189df195e2d145bb8b691b1e0cc432889e9110e245c52781dd0092172c9ec8ed310ea1e4c1c98961108e231c1f68cec8093277c022cb7716d21a9449b8049006900c65a28b7716d21a946178b53223200c404b803580662c3a018cb690d4a277c49b80b106622d14527883f077a00d4587826906d200c2006c01116d201145b8872d13be30fc6578005168a) (ReplayFast.packedGroup 6 0x1459f8b77001a1ee45a683fd0cd22dac50a802d141a131c02c8b2e802300045bb955d1612044c5c289df13ba27a46198bb1110e332c0088b1d1a3a324c95783111e2a00de01b865903ba00e647892b6802300045848b8513be32c40068011005300343dc8a14802301bc5794001801a00a435086ab0072010400080871ca62dc458d8af1294e068c63080908003010401c80290d561a84008800d00c62dc49f48b1b294e01cc9ef8a0303461cac64f8af11062000455440638d421ee48598e53041e00b441889df13ba32c4619884707da455c57c8dd32051010601c80290d42399a01cc0290d56208440f800d007201046168063161e2dc41cc8b850e72020c4ef89dd0a822ec4740817a80c7010401c80290d560034031802d1062277c4ee89171866347479f876b0cba020c5788a8b07de2c6a041c7b90e720c8c2788d710a99018e3508dd8808300a4355800d0f722854016883113be32c40208b7100c62be2020c00d0f7200440148a15005a20c44f4888713ba2ec461989df196203fc01c86ab10420104b4d8b0715e2513c957866d23960572020c7392462018c09e8cdb1c6a3e3a01cc0290d56004400687b90072293c5878b7107322e1485989df041e32c4326884707da455c28493bd15f100e6014800d000a010401c808310625c7c282802c810730b441087b913be277448b8c331a3a3cfc3b581592a2500e63dc8a15005a20c44ef89dd196230cc01c80638f7242cc107888522ad00e66e98bb88053004400680290072018c01a8b23010600b457c8119012220c41f787510c3e277c7018303048a32c45708d63075a3b62031c039005200440068b5300c6020404e406380720044014809f16e22d4c006808b005a20c44ee8cd700c6556459a80598e9e1ee405780591e620abc34785990045027e5a9800d0d6a0ff4729809d823200b498040398052003401c8087001200b441889dd186600d437480978cba024600687b90ea2024405e80e2812300343dc854b0ea2021c01a90a510521ae425a958709be05bc2a482f5103a3a6c4234035a14a0c9473386b9096a05e41da861f088e4e6a004c00d010e001418e8e53096a002401a865d0c3e1ba45018c9f10620e3c12283888013104c0044087a4620ad40718541023e31aa01cc02906c6004400680050072020c016883113ba30cc039883113be30fc06e89dd19ae30cc0318df71dc621349578b4b100a2bc43e89301141a02c408386f1061a033c51240838052003402380818f724cc42c7860b0c1d01ce15280d2808f022c0064039800a42cc35a8e53041e00b441889df13ba32c461983fd008e21347a780390f922e1a023cdd31ac6544a014c011001a00a45278b0f07322e140238af900e6114c5914073961e2e144ef8cb100df1ee43a8806d815e0abc42383ed158e0dec7e440638cba0162023cb0f170a27745d88399001a1ee40238063161e1ee430f8a1516463a9c4508751045a163c181823301e609bc0de804d0a4214442ff4063961e2e144ef8917001a1ee40318b23185a0c443a88d01045a02bc2a586b902ae02ec53583ca80c7003402cc7b902c5011e5878b53142a025a014c0050052011c016883113ba30ccb4d866f0cda03fc006801100821ee402c8b070f960bdc68e4059906227a444389dd1866277c65884351ae6213c57887d306120572023c029001a014c4ee8c33008e5a6a029c831170a5c7c1628b0703262bf2023c029001a011c4188b852e3e0b1458381932881011e0028029001a004402085e30f72011c58387cb142a3472023c9e9110e27745d889df0cde19b421a83992356213c31287d311e2011c41192bb0f09011e4ef893706222854adf404180825a6c5018979193e20c45c2971f058a2c0416d94fe808307fc9f48399188635ca014c011001a1ee485987390646083c2458029005a20c44ef89dd18662ec466b804109e235c42a685410c3e3a04b794041996230fc01692af008234444268df718722b8c3e8903318ee38ac0834041a55e32c4334866d03fe374c21a91ab06122f843c2884e80531ee40a94011801a00145a2802915fe004421a83991042503c41889dd18662ec404e884e805300145a2800d00523d5c59e8041005a027c41889dd18663b8c32e8e67214a1ae41da4041808e21345018c9f1b06064c56880411649011e32e8669166e00d67298abf096a17f404882888053001485986b5041e394c0168ae91062277c6588d631cce2c4a008c005168a003457f8435073220c44ee8c3328f234449578d05109e324c39c865d166e1f243e985f124623e3c45d832102c1003600680050496190400685310022120c10981df084a0d840028057049600a441185b90b6a16ec0c3804706c600d411580530446018c32e8ee314062664328897f1c720cd2029c39703ba0e74067805900a63b8c6618a0313322304480813b020225ea029c66d0cde014a02cc39d03ba10dc0a09339140610044cc898f0e5e25fa029c0cf073a17c421e88bb0376042c65f4035801a14c41b0800500ae109400884830426092c0148823030e00d450089b528c6280c4cc833103be172c36d81eb05562582023c005049616ec2da88230a620e5c1f082ff01b2280c5008a09133224344da888728c600cc0958047045611fc3689259151a08dc43d88b711e604140ea92b6808f))) (q (q (ReplayFast.packedGroup 6 0x3417f802904560c2423f83e103be00141258531072e000432e845d0cda19bc01082130d4600cc2df83ef003624644948a030792119471182df055209f2019c7ab011a152a010c0010f561f8435e802102361e2c3c491450e8a309c2b0881d060a0a7a014c00d05fe0f8429880010f5604842df8027040a211c1f6802910a214cc50040298cba1332013c7ab2bc1006e4868931120a2efa006c001001a007c3b08005107e009c5278b4516d22c8c0f18a17105a2dc44ef8caf1962006c016811915f2062c7fb83ef0682032c014401b804e0014000800d142e010c01984270f565784031820500fa1eacaf0820500d2007c00d933505da4bba021c02716d200040068a1716e21a8c0f1882d008e0122019cb6903c620b44f4888713be32bc5b8801f164600d428e8b69149e1eac3b0883f2bc2156c10289a325e2122caf185e4804f0004006801f000a009c21794a9086e10e45138b13006600b45728a17163600de351872d1062277461989e5134a277c6578f7101021ab44128077042e31b2019c01f085e2c4c3d58bbb16361cb43518dab13be27944ee89a519ae00cc1c783a3159a0cac0528205281a544ca7d89d10b62171a019c42f003e2eec58d8427006600da00dd5e1040a01a4033831d0882006c99a86c5093a315201bc72d063a007c3d58fcb0f921104af0803700ce01a4102801b266a4bbc3628c5505da1272019c31d084e212ca8993c5046629fc414806d0719009e000800d003e009c0218033005a08bc4ee89e91866221c0258f4f1e223a5464980728097012c117403380861bdc0138001001a007c3d58033074601ec56b832b00d20814031865d27be14a41bf933500fb1f9c0e2802280f700043d5872d00764f7a019c01f0f5620c44ee8c330066012e0258b1880db1b0c08e404b93d2221c28e8a2713ba30cc64992af1aaa2092021c0270002003400f8043005a20c44ef89dd1962245c6198a1715e22c6c1f7807b1e9d010e000800d003e1eac0028bbb1636010c1c783a315b20cac034820500c619749ef88510e5614a45018e3906fe012c4bc88051d5a0f6c0798fa72591018e3d58036808720c44ee8c33006700ec7a740278002003400f87ab000a2cec5898a17167a1cb43b08dab13be27749ef8cb1122e30cc32e866d0cde355403e88ef017e1334af08ae8803f1eac04681730d220c9498783e507d2112414a801300d614ec260400d80021d84002883f001a293c5a28b69161e0e645c289dd13d22ec4443801f16e21a8c0198c2d164614745df8237006a114c3268026806b076c1f98466804f009c4d183768067078c5278761107e048457c839906122e144ef8caf19624bec32886a3235600a64bf856b1345007e0218000801b00043b08005001a018c0368c2d005200b474c883113ba2ec461989df122e32c407f8d1d255e324c01987d70de200d4474801f017e24dc571890506d90206351872d1062277461989df107604cc8e6887b0de101d6336866f00e701f447b814680db00043d5808d00c60014006802d1062277461989df01fe4abc0368073289e10dc21a8cdb10761ab43788b050e5a1a8c099887b104a24dc10b80f700ed01ce3d5884f10a21f2432e844108e20ed2036c83113ba30cc57f8d110cba152a031c00d005a20c44f4888713ba2ec461980010ec21bdc0108c2d1d3200b468e92af12763c5416c8afb1e022b8a010c0010f561f8435e8789040a1104046802108e204f498783e5192a0ed202bc66d0cde059a006c00d0002048461687610066202c4ee8c331e7e0004023c7ab0077197401bc4cd2bc1007e35187030df22c1400f8bb3105900d657d8b19144e0e645c2872d13ba27a411c8c33110e057c03a403396c22c1c58d81f907320c443948e5080532bfc59e81e9086a0e644ef89dd13d230cc5d88887162656dc5478c111d2a3c442c68036801b00043d587e10d7a4684004c2052bc1000600080050496190400083610a6200141258397001a1b2400480290b7e10bc040822b06160fbc01982130282280c50089012012245c1e486510c9a0a1409340338a62021c15088d7186100a6004800106c214c4002805704960e5c006802904560ff41098483006a1aac150845d030e59842da8a03140240fc4bc89b50bd21db4264807712b2193429c4029808e0026000800d0f721b241f082ff0012280c5008901121a245c01485bf007600cc115847f07de37546cc833f0682055c079820f018e0a02019c0010a6200141258009140600a401d800d0ea22824443890d14020f843dc8153045a340410984830d42209c49b80330ac62ada014c00d00020bfc0048a030ea22404014822b0f7201b2004c00105fe14c400680d91a0a344424182a10cba020a000c001000a0104031800900020034002806f8c822c4c331842f11fe4f7c501872b193e20c46c1825280c700040028041000219040008009001a001433180631eae2cf4770884d0e62280c5928c9f03ee00b441840638002198c004800d0f722854016883113ba30cc5d3884c801300040028009008201663208aff1626198c06040098002001400480418c822d12004c001001227746198005002319047f08afe801320c4b8f838f266600b2000c00d00022ddc0088041293e0164a5a88510012025a02ccb1d0346020457940418022003401a80110002) (ReplayFast.packedGroup 6 0x1a4414d8b0f07d6109c4e2402980021cb441789dd186627944d289df18ce32bc351804115ee00a49578655141d0106020872d105e277461989e5134a220c3518f71255e196447889e9110e0154200956a80831cb441789dd186627944d288830d463dc495786f1115e27a444389df196232bc2e4804107fe085c97d919300ba0c3c870852480831cb441789dd186627944d288830d463dc495786f113be32bc931841e80771eb40b940378c3e14ec04d40098012007c3484033947e4fa45a5883113be27746338c330caa194c8a78df70066208c41889df19621954633914f0ca60e4c4ea8215067e21048fb403399ae30cc33e9582805f00045b78f710d5a30942fd895b16ea5114772823b1b4d00b639192b680531e8442182b70dad009e45188f4802b004401e8015002208f46228c67001900860008020802b0054012c125002100560008011047a04bc00587e9007a33ac00a87331666352c5a885bd106200864ef89dd126e0d9c184848e802b000400a803d16ea1fa4525812f105e277c4ee89e9195e32c444386d50dae36dc10a80211642006458683091faa24dc2de88a303da2d442008d4b0886124c599402180021fa4525812f06ce16f44518b5111ea352c599849307de110c0328e72802b000401e87e9025e172400a87330d9e2ccc1e38b2100322c341848d4b16a216f48ef8bc6802b000401e8b750f321e5c525812f105e277c4f389e9195e32c44c88887002a2c8400c8b0d06123f5449b81ed0802141c221841f116624f4451821503761b640308499011e01442184015800220bc4f4888713be32c44ee803d16ea1e64525812f06160d9c1f78fd50b7a07b45a881ef1619004600082f88017000400582cd0c9e092a005c02d000200845748b431676002c5928e1113be02b45898c670caa453c4ee8c331962327c3998a2f002200f45a28653083e2e8c4208a61255e005492f8aff086e1bc4064889f1679008601680012aa2002c010864f000220c44ef8cb1195e292c5998bdb0e6619440998a650a26193401788210d4e062c012400b805a00040058b4316762ba451788310022277c4ee8c9f007a319c6198b45229e194c32a841f14c24abc00a8aff086e028c4a686f119ee2cf2005c0012aa20a1c010800b0c9e000441889dd1866292c5be8b6f1aaa4abc01b400b8c9e000437b883113ce329c4ef8cb1004213bc5258027001604444bd8ade804f0004525883113ce26444ef89dd09de208441183090c9a2c34013901d008a2b7a013c00116fa335c61993ed16a2016c6fb89d30131002e0008b7d1062277466b8c3313be4fb4a3e8b5100b615c46fb914d126e002c4e9867d08f2142c26740218002596200fc1711e3a0232008c0010021006e7a489f080232d0c2018300801b00045b380c31745001e2e185c50e761cdc23b800703f9002630f8008801716d46198f13044900262ca854b02ee004a000c8630001001e3308432800b2a4ca73840f2b09000e1d3822d02523374a2d4001800a002413c8009000a0104002800d005a20c44ee8c330016002400087ab00061adc3318c5d109a109c3e484bf00de0c9404a8468800700b441889dd1866190459d8ae9145e198c4f3899113be24bc65886470c86001c411862b0c52062c0fe841f0006391410640078c86191c41889dd186623fc3208b3b15d228bc33c86631bee31744f4888713ca26944ef8363142e2cf433b8705000e107a006c009000a09e400480050082002c0048001000a19043d5800d196e285c59d8dab167900364ee8c3311fe2854589400b80120014006800b04f201041de8058801b09e4020847f1062277461980108017002400282790012002c6168b2315f6351c62e400b82420002004c00100160024672801f0d6e1eac0718441072a538c403902c8013000400586b70f5600140108009001a08ac23f853105fe16fc1f78751015e588481686ed0f8a083c250836b1cfa05bc47e854b18663202006c00500021eac0058021001200343a8902d003602bcb1086b70dda12843e2836b02de152c32e8027161e01fc5ee8052804f00b48ca401b84f6091c54b400d805a3a64616800116462bec5c289dd18662ec48e18233001a2c6c5468d11170a27a44438074801b1f847d140098d6e1eac12f800914ed002e0008761000a20fc00683970a62092c0ef801b003e16fc217800b04560c2c8468223004e285c10988510d46280c1f389991c720afc202864d0e5e194436c80d50da9009e00685310002006c00f85bf085e0014125800b04564234111865d08ba045c7eb86030c1a285c54d854c80170034000801b003e16fc1b181df0a621eac002831d1776084c3518033071e00ec01380670ab6081400584cd004620a430f8f4719123e9a005c42f10a2281c4c88a030426092c1cb82a107ce16d46188d0f207e0c6418b84c90016259c2d589ed0d3e07740144033801a077c000801b1776084c3518531003e16fc21783630f56001402388511412221c42383ed1b7a1bac1118063010a00a64288a0312f2084c125839705420f9c2da8c310bd60c6418b819a804f009c000401b801a077c002824b0a6200043d5876107c20bfc014822b08fe0c2400d80210b7e0fbc428831b1406280450482771202245c443857d158e3fdc6ba8ebf23565812010c0010f5605ccaf480008037)) (q (ReplayFast.packedGroup 6 0x3b5434384bb003a009c072800101d21fa418f895d17160eac3a292950e4e4b8c033803e803b1cb45e9400f8002004403d812e801b00041d9822d13fe016a004c001043e03d2001c00100060e3c0088009028a00d411693312902003c0ce800d058e00740248001266252040ce929d009e08b400787510b1e017c258404981a2000201ac0350012000c1d18032806b0004008803d0186000c004817f01e21a940a2831d071e00d4038873300dd00d600080030012004401e80f10d4a051418e838f09ba00d4396806e801300040048a1900060e3c008812f00920154324941d000500260018009004a0152004c011025e01a40008011007a01d44498c0d0012083c1f6804f07be12cc23e821b0a524f941678e151b82002a03ac011025e009403b406f800238545ea8dc080cf00042b983de80ab0e64021404980020c7455f805a806b0e8c56c4009829e0002001c025006a005402a8011025e16f40018009069a08cc1fd8049121e24d403340558022009401a80150012000c41889dd19ae1ad409787e91bce357a01ac0030022002400087e90e723e3c1909230801300940048003002201540218311001604bc01e805900ea006c3998e5f105e0004097803d00b20024021831113be24dc2db802913d2221c4ee8bb1195e005402287e90016011c3a282b11f1e0124603806f0262182401a831300c611aa03ac03d00b24bfc3f4812f0b6e16f40148d4b0029015600380010016015400d8733105e277409789df195e27a444381ef002a16f48028cd7136a08a442480470dee00f402280591da6353c72f86d7092612340148319041e1cec38a8893138e00cc03a8d7908860fcc0eb846680eb0f043b782e51b921f7a02ac4dd00010136000831d26e220a2016c00104920e9c0494003800200940138011025e01f4031802d045a1d4402a801b009a1cc441a89dd13d22ec466b888720860054001806f08aa012202ac751006600f40228009025e017c021831100aa437400a85bd054501560148d830b6e37f2016c0070002009403e80630066004401e80450012009c097800b00ea20c439689df13ca27a43218089195e26d44d28887005a0c7414683a718021fcc107835907da01542b3875f1ce500b60048047008601bcb318035005901f60008025002204bc03e8a1900a501f60008025004e0044097807700e601ee0a7806880ef00044ae805280bf000418e822d0c760e6c9989481074e38fc027819d1f4e01ac4eb83050fde16bc06f400380022e04001405ba76e000202ac42d03a100867298000800f0cc4000c011025e001c3228000803b09046a9400780220074008812f000e00843f493b10976015441889dd19ae049476a801480ab001c0088021069a08cc39c86b50fd204bc70f85031f1e20c44ee8bb1004a19040148d290aea2a0c5cd804900d60ad4127807a80a719040144021802208f401e812f00a620c4322812f002a011401385bd0d560082029c011047a00f4097800700a60094023804500c6009c01986ab106200844ef88230b6e32c401480550652010c02f80091c664374026805b0ea2386202dc20f147a129c37287f080ab04bc41880450d5600842db802913d2221c4f289a513be32c44118019001201541f78fff1ac610ac1a0846d10ea031c3b3801b0e62157c32c88ce80a7004411e803d025e001c0128045004e1aac02980290b6e00844184053835a18247e784af094e01dc07390d480571124015404b90760054029805b009634148639559109a1934380809880f7038428a40778ea2339c1b580af07a9001e00380250081000600084e680eb00040f04073800208c2037c00129810066000801880db000411a406980021392033c001172d019600081fa80c7000466640618002247a02ec0011a15016e000947c80b30004675405580025932007c001001d014e00093ec80a30004a22404f80024fca025c00100b501260008d84808f0004525404580022dd2021c0011619010600082cc8067000456f402980022d0a013c00116dd008e0008b7c80370004599401580022d42006c0010845002e0008b668013000459040078002001c5b38009007a030c00d40098002001c5b386450002001c5b38f4916d200545b08aef147600245a4822f009e27c432a8f2313be27a4005865302ea25d43c98a6905721f24658888716322c14292834708e2110400f813d2dda031c0db400996d23114633800d00022d9c0568b1912ea0024582400b80022da45b38b6113ba30cc41d89df18ce19544da8a3b2af62d8c061884d109e194c204866f05ba345a003c001002a002c09782970002002c01e86a30e5a08f40978015105e277c4f289e9195e32c44d288871a0619145ba80211b6e208c003840103b6159c19f846d042a009c17e4007800204bc396882f0d4600f4010882313be32bc5ba8db713d2221c4f289a5136a24bc65889dd000e2c8400c8b0d02da1e5c22188a3042a08dc77387651139001e39683ef1ac6159c10a800711461fcc3cb84428017000400a800b16de2bc45b88033188a00045b7840318ce02b45d18b1b0c8a25d40618009160d002e000801500161724396882f13be32bc6338d0300522df457c80ad0caa194c3258b230c8a007c011854b072a14ec09e80410c3e004c4df81cb1e5610ea020c00113be2df40568b230806) (q (ReplayFast.packedGroup 5 0x335c373801517223964050823310be03cc2138df2801b0014007800d0005003e00280250002002c399801b005a005c011800700660e8c0318061023620c402289dd13d230cc4438625001e00e2002c003002600440978025000a014a009c0250002002c3968026801b01249184001804a00040148287002100060018005000100260018005806a1d4403d87bb19ce013c0334001804a00040148287004a000401480070066360c4ee8c33000a011400589df195e363c02c89e9110e0e8c031800900620032007c4371fd5003600380330746008c0238017109e21443e98056801300940058005008a016400380331b06277c01189dd18664abc4f289a5136a009c4418d73005d00160018761004a000401480070066360c4f4888713ba30cc1d1802300c61904957801f000a009c004842700aa016c01f820514ad00264278c4f127500160128023000200a400380331b06279c4c889dd1866018c65c92af0c8227a44438cd713ca26944ef83a30016000c441804b0cb223c4009805d256d0006012800b000e00cc0018049077a00240228059001e00341d1801d0fd2006403180432846277c4ee89e713d232bc66b8991110e1b9c00a88291ff201bc35f8031000a1974b50885f26be109c301846707da0002002c0470c8e427c002401d804a00340038033074620bc00789dd1866008c62e8017884e017c02e400d801e0094004800d025e001c001801700c1003e01280030012003c0138045000e00cc1d1882f13d2221c0058047077a018c32180890c8e0012007c025004e002402c80450016001c019812f004601441d18e4d105e3f2c9e289df13ca27744da89a51866220c0328f71028206d40a84009800601245e4800f004a00f4011800b000e00cc01386a3074620bc4f289dd13ce2694619899111063dc45028963007a009c0078023000e000c3318c5d00da0174277800900e500360018007003a01bc006804d183644e435f805b0001005e010806f00e21afc0bc8016803b0124006807d00de1afc0bc81348027012400e802b0d2200dc0094009809200740048e6711b61b0c03b838700ea2352007c003000e0124034803b003e016c03583e5009e58f2006c0491051001e0018049001a003a002c00700f10006002800080fb0664000407b84aa000203bc56d000101d6406800080e33434000406f99520002034d58d0001019e952800080bf4d84000405ba52a000202acc910001013e075800080930c7c000403f8822000201ac22d000100761d38000801f000c008803d003204bc01280470016011402a804300b2003c00a88310b7a277c4f289dd126e09a44d28cd7062a) (ReplayFast.packedGroup 1 0x940208025001a04bc000800900a500060128003001a00f400c8043000a001c3f4812f00660e8c000800b10621ccc4ee801b1762))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448728 : (runProg 6 (evenMask 217) (s2448728,get4 s2448728 0) p2448728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448728 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z828 65),Z3882,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1493 32),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z302 71),Z3333,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1017,Z3969,Z1017,Z1017⟩,(R u65 Z1676 65),Z2420⟩,⟨⟨Z493,Z3566,Z493,Z493⟩,⟨(R u120 Z1193 120),Z4067,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1820 u44 44),Z2606⟩,⟨⟨(R Z631 u69 69),Z3735,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1360,(R u7 Z1968 7),Z2738⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨(R u84 Z875 84),Z3908,(R u84 Z875 84),(R u84 Z875 84)⟩,(R Z1530 u96 96),(R Z2275 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3991,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1722,Z2488⟩,⟨⟨Z521,Z3611,Z521,Z521⟩,⟨(R u121 Z1251 121),Z4088,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1840,(R Z2642 u123 123)⟩,⟨⟨Z686,Z3786,Z686,Z686⟩,Z1391,(R u71 Z2004 71),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u46 Z3178 46),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z926 84),Z3928,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1552,(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨(R u65 Z408 65),Z3434,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4011,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨(R Z1292 u58 58),Z4120,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1880,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z723 71),Z3816,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1439,(R u57 Z2080 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 Z3291 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z986 84),Z3949,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u32 Z1593 32),(R u48 Z2384 48)⟩,⟨⟨Z454,Z3500,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4031,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,Z2573⟩,⟨⟨(R Z601 u5 5),Z3686,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1321 u122 122),Z4147,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1915 6),Z2700⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3860,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1471,(R (R Z2169 u110 110) u122 122),(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2891 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3886,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1499,Z2253⟩,⟨⟨(R u71 Z310 71),Z3341,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3975,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1687 u105 105),Z2425⟩,⟨⟨Z499,Z3572,Z499,Z499⟩,⟨(R u57 Z1220 57),Z4072,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1825 u44 44),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1372 u123 123),(R u7 Z1976 7),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z882 84),Z3912,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u32 Z1535 32),(R u46 Z2281 46)⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3995,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1730,(R u57 Z2497 57)⟩,⟨⟨Z526,Z3616,Z526,Z526⟩,⟨(R u121 Z1258 121),Z4104,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1849,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3792,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,(R u48 Z2022 48),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3211,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z933 84),Z3934,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1572,(R u46 Z2335 46)⟩,⟨⟨Z424,Z3443,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4016,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2541⟩,⟨⟨Z569,Z3651,Z569,Z569⟩,⟨Z1296,Z4125,Z1296,Z1296⟩,Z1886,(R u84 Z2682 84)⟩,⟨⟨(R u71 Z730 71),Z3823,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u61 61),Z2117,Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z993 84),Z3955,(R u84 Z993 84),(R u84 Z993 84)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2388 48)⟩,⟨⟨Z463,Z3519,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4052,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1796,Z2583⟩,⟨⟨Z609,Z3697,Z609,Z609⟩,⟨Z1334,Z4152,Z1334,Z1334⟩,(R u6 Z1924 6),Z2710⟩,⟨⟨(R u1 Z795 1),Z3864,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1479 u125 125),(R (R Z2191 u44 44) u59 59),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u120 Z2896 120) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z3898,Z850,Z850⟩,Z1513,Z2263⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3359,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3979,Z1035,Z1035⟩,Z1701,(R Z2431 u112 112)⟩,⟨⟨Z504,Z3579,Z504,Z504⟩,⟨(R u57 Z1229 57),Z4078,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1829,(R Z2620 u59 59)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3762,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1376 32),(R u71 Z1988 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3918,Z896,Z896⟩,(R u32 Z1539 32),Z2294⟩,⟨⟨(R u1 Z382 1),Z3415,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4001,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1741,(R u57 Z2505 57)⟩,⟨⟨Z533,Z3621,Z533,Z533⟩,⟨Z1269,Z4110,Z1269,Z1269⟩,Z1860,Z2655⟩,⟨⟨(R u7 Z703 7),Z3800,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,(R u120 Z2049 120),Z2784⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3938,Z942,Z942⟩,Z1578,(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨Z440,Z3477,Z440,Z440⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,Z1772,Z2557⟩,⟨⟨Z577,Z3656,Z577,Z577⟩,⟨Z1303,Z4130,Z1303,Z1303⟩,Z1895,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u32 Z745 32),Z3833,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1454 u61 61),(R u46 Z2135 46),Z2820⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z1001 84),Z3959,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨Z472,Z3545,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4057,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,(R Z2591 u122 122)⟩,⟨⟨Z616,Z3710,Z616,Z616⟩,⟨(R Z1346 u59 59),Z4157,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1941 70),Z2723⟩,⟨⟨(R u1 Z804 1),Z3874,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1483 32),(R Z2196 u59 59),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R u120 Z2903 120) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z866 u20 20),Z3902,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1525,(R Z2270 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,Z1715,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨Z512,Z3593,Z512,Z512⟩,⟨(R u57 Z1235 57),Z4083,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1834,Z2633⟩,⟨⟨(R u70 Z670 70),Z3778,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1382 32),(R u71 Z1999 71),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3097 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3922,Z916,Z916⟩,(R u32 Z1544 32),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4005,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1745,(R u121 Z2522 121)⟩,⟨⟨(R Z552 u44 44),Z3632,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1275,Z4114,Z1275,Z1275⟩,(R Z1874 u5 5),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z714 71),Z3806,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u84 Z1421 84),(R u57 Z2072 57),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z3246 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z980 84),Z3943,(R u84 Z980 84),(R u84 Z980 84)⟩,(R Z1583 u96 96),(R u46 Z2348 46)⟩,⟨⟨Z448,Z3488,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4026,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,(R Z2565 u58 58)⟩,⟨⟨Z583,Z3665,Z583,Z583⟩,⟨(R Z1317 u122 122),Z4135,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1904 u69 69),(R u120 Z2690 120)⟩,⟨⟨(R u48 Z752 48),Z3841,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1462,(R (R Z2165 u105 105) u110 110),(R Z2828 u56 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3325,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1005,Z3965,Z1005,Z1005⟩,(R u1 Z1656 1),Z2398⟩,⟨⟨Z480,Z3557,Z480,Z480⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,Z1806,Z2595⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,⟨Z1353,Z4165,Z1353,Z1353⟩,(R Z1952 u110 110),Z2729⟩,⟨⟨Z814,Z3878,Z814,Z814⟩,Z1487,Z2214,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R u120 Z2887 120) 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3883,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1494 32),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z303 71),Z3335,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3970,Z1019,Z1019⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨Z495,Z3568,Z495,Z495⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4068,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,(R Z1821 u44 44),Z2607⟩,⟨⟨Z633,Z3742,Z633,Z633⟩,Z1365,(R u7 Z1971 7),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3909,Z876,Z876⟩,(R Z1531 u96 96),Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3992,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1724,(R u57 Z2490 57)⟩,⟨⟨Z522,Z3613,Z522,Z522⟩,⟨(R u121 Z1252 121),Z4089,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1846,Z2643⟩,⟨⟨(R u7 Z688 7),Z3787,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1394 32),Z2005,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z928 84),Z3929,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1553,(R u48 (R u46 Z2331 46) 48)⟩,⟨⟨(R u65 Z411 65),Z3436,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4012,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,(R u121 Z2531 121)⟩,⟨⟨Z562,Z3642,Z562,Z562⟩,⟨(R Z1293 u58 58),Z4121,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1881,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z726 71),Z3817,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,(R u57 Z2081 57),Z2796⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 (R u120 Z3292 120) 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z987 84),Z3950,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u32 Z1601 32),(R u48 Z2385 48)⟩,⟨⟨Z457,Z3501,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4048,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,Z2574⟩,⟨⟨(R Z602 u5 5),Z3689,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1322,Z4148,Z1322,Z1322⟩,(R u46 (R u6 Z1920 6) 46),Z2703⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3861,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1476 u125 125),Z2170,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2892 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3895,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1500,Z2257⟩,⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z3976,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,Z2427⟩,⟨⟨Z500,Z3574,Z500,Z500⟩,⟨(R u57 Z1223 57),Z4074,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1826,Z2617⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3759,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1373 u123 123),(R u7 Z1977 7),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z884 84),Z3915,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u32 Z1536 32),(R u46 Z2283 46)⟩,⟨⟨(R u1 Z376 1),Z3410,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3996,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,(R u57 Z2499 57)⟩,⟨⟨Z527,Z3618,Z527,Z527⟩,⟨(R u121 Z1260 121),Z4106,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1850,Z2647⟩,⟨⟨(R u7 Z697 7),Z3793,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,(R Z2034 u56 56),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3231,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z935,Z3935,Z935,Z935⟩,Z1573,(R u46 Z2337 46)⟩,⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u70 Z1102 70),Z4017,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,Z2548⟩,⟨⟨Z574,Z3652,Z574,Z574⟩,⟨Z1298,Z4126,Z1298,Z1298⟩,Z1889,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z732 71),Z3824,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u61 61),(R u46 Z2122 46),Z2817⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z998 84),Z3956,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2389 48)⟩,⟨⟨Z466,Z3521,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4053,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1797,Z2586⟩,⟨⟨Z610,Z3699,Z610,Z610⟩,⟨Z1336,Z4153,Z1336,Z1336⟩,(R u46 (R u6 Z1925 6) 46),Z2713⟩,⟨⟨(R u1 Z798 1),Z3866,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1480 u125 125),(R (R Z2193 u44 44) u59 59),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u120 Z2899 120) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z3899,Z852,Z852⟩,Z1514,Z2264⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨Z1037,Z3980,Z1037,Z1037⟩,Z1705,(R Z2432 u112 112)⟩,⟨⟨Z506,Z3581,Z506,Z506⟩,⟨(R u57 Z1231 57),Z4079,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1830,Z2623⟩,⟨⟨(R u70 Z661 70),Z3763,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1378,(R u71 Z1991 71),Z2753⟩⟩,⟨⟨⟨Z88,(R (R (R Z3076 u44 44) u58 58) u59 59),Z88,Z88⟩,⟨Z898,Z3919,Z898,Z898⟩,(R u32 Z1540 32),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3417,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4002,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,(R u57 Z2506 57)⟩,⟨⟨(R Z549 u44 44),Z3623,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1271,Z4111,Z1271,Z1271⟩,Z1864,Z2661⟩,⟨⟨(R u7 Z704 7),Z3801,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u84 Z1415 84),(R Z2059 u112 112),Z2785⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3236 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z3940,Z950,Z950⟩,Z1579,(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨Z442,Z3479,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4022,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,Z2560⟩,⟨⟨Z578,Z3658,Z578,Z578⟩,⟨Z1307,Z4131,Z1307,Z1307⟩,(R Z1900 u69 69),Z2687⟩,⟨⟨(R u48 Z746 48),Z3835,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1457,(R (R Z2141 u44 44) u58 58),Z2821⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3321,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u84 Z1002 84),Z3960,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4058,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1802,(R Z2592 u122 122)⟩,⟨⟨Z618,Z3712,Z618,Z618⟩,⟨(R Z1347 u59 59),Z4159,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3875,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1484 32),Z2201,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R u120 Z2905 120) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z868 u20 20),Z3903,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1526,(R Z2271 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3986,Z1045,Z1045⟩,Z1716,(R u48 Z2444 48)⟩,⟨⟨Z513,Z3594,Z513,Z513⟩,⟨Z1237,Z4084,Z1237,Z1237⟩,Z1836,Z2636⟩,⟨⟨(R u70 Z673 70),Z3780,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1385,(R u71 Z2000 71),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z919 u20 20),Z3925,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1547,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4006,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R u121 Z2523 121)⟩,⟨⟨(R Z553 u44 44),Z3633,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1277,Z4116,Z1277,Z1277⟩,(R Z1875 u5 5),Z2675⟩,⟨⟨(R u71 Z717 71),Z3809,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1424 u96 96),(R u57 Z2074 57),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3247 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z981 84),Z3944,(R u84 Z981 84),(R u84 Z981 84)⟩,(R Z1584 u96 96),(R u46 Z2354 46)⟩,⟨⟨Z450,Z3491,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4027,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1780,(R Z2566 u58 58)⟩,⟨⟨Z590,Z3670,Z590,Z590⟩,⟨(R Z1318 u122 122),Z4137,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1905,(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3854,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1465,(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1006,Z3966,Z1006,Z1006⟩,Z1661,Z2399⟩,⟨⟨Z481,Z3559,Z481,Z481⟩,⟨Z1163,Z4063,Z1163,Z1163⟩,Z1811,Z2597⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1354,Z4166,Z1354,Z1354⟩,Z1958,Z2730⟩,⟨⟨(R u65 Z821 65),Z3879,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R (R Z2217 u105 105) u123 123),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2888 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3884,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1496 32),Z2251⟩,⟨⟨(R u71 Z308 71),Z3337,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3973,Z1022,Z1022⟩,(R u65 Z1682 65),Z2422⟩,⟨⟨Z496,Z3569,Z496,Z496⟩,⟨(R u120 (R u84 Z1202 84) 120),Z4070,(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,(R Z1823 u44 44),Z2613⟩,⟨⟨(R u6 Z638 6),Z3746,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1370 u123 123),(R u7 Z1973 7),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3910,Z878,Z878⟩,(R Z1533 u96 96),(R u46 Z2278 46)⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨(R Z1055 u69 69),Z3993,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨Z524,Z3614,Z524,Z524⟩,⟨(R u121 Z1255 121),Z4102,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1847,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3789,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1399 u20 20),Z2011,(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z141,(R u128 Z3199 128),Z141,Z141⟩,⟨(R u84 Z929 84),Z3930,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1560,(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨(R Z417 u105 105),Z3437,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4013,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,(R u121 Z2532 121)⟩,⟨⟨Z563,Z3644,Z563,Z563⟩,⟨(R Z1294 u58 58),Z4122,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1883,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u71 Z727 71),Z3818,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1445,(R u57 Z2083 57),Z2797⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R u120 Z3295 120) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z988 84),Z3951,(R u84 Z988 84),(R u84 Z988 84)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2386 48)⟩,⟨⟨Z459,Z3505,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4049,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,Z2577⟩,⟨⟨(R Z604 u5 5),Z3690,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1328,Z4150,Z1328,Z1328⟩,(R u6 Z1921 6),Z2704⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3862,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1477 u125 125),Z2181,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u120 Z2893 120) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3896,Z840,Z840⟩,Z1506,Z2258⟩,⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3977,Z1032,Z1032⟩,Z1696,(R Z2429 u112 112)⟩,⟨⟨Z501,Z3575,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4075,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1827,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3760,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1374 u123 123),(R u7 Z1978 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z886 84),Z3916,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u32 Z1537 32),(R u46 Z2285 46)⟩,⟨⟨(R u1 Z377 1),Z3412,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z3997,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1733,(R u57 Z2502 57)⟩,⟨⟨Z528,Z3619,Z528,Z528⟩,⟨(R u121 Z1261 121),Z4107,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1851,Z2649⟩,⟨⟨(R u7 Z700 7),Z3794,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u84 Z1409 84),Z2038,(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3232 u59 59) u61 61) u64 64),Z189,Z189⟩,⟨Z937,Z3936,Z937,Z937⟩,Z1575,(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4018,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1768,Z2553⟩,⟨⟨Z575,Z3653,Z575,Z575⟩,⟨Z1300,Z4127,Z1300,Z1300⟩,Z1890,(R u120 Z2684 120)⟩,⟨⟨Z735,Z3825,Z735,Z735⟩,(R Z1452 u61 61),(R u46 Z2124 46),Z2818⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z999 84),Z3957,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2390 48)⟩,⟨⟨Z468,Z3522,Z468,Z468⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,(R Z2588 u122 122)⟩,⟨⟨Z612,Z3707,Z612,Z612⟩,⟨(R Z1344 u59 59),Z4155,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1935 70),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3868,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,(R (R Z2194 u44 44) u59 59),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u120 Z2900 120) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3900,Z854,Z854⟩,Z1516,Z2265⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3983,Z1039,Z1039⟩,Z1707,(R Z2433 u112 112)⟩,⟨⟨Z507,Z3589,Z507,Z507⟩,⟨(R u57 Z1232 57),Z4080,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1832,Z2626⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1379,(R u71 Z1993 71),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z3920,Z911,Z911⟩,(R u32 Z1541 32),Z2317⟩,⟨⟨(R u1 Z386 1),Z3422,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z4003,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1743,(R u121 Z2516 121)⟩,⟨⟨(R Z550 u44 44),Z3625,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1272,Z4112,Z1272,Z1272⟩,Z1866,(R (R Z2672 u20 20) u56 56)⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u84 Z1416 84),(R u57 Z2067 57),Z2787⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3237 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z978 84),Z3941,(R u84 Z978 84),(R u84 Z978 84)⟩,(R Z1581 u96 96),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨Z443,Z3481,Z443,Z443⟩,⟨(R u7 Z1116 7),Z4023,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,(R Z2562 u58 58)⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,⟨Z1312,Z4133,Z1312,Z1312⟩,(R Z1901 u69 69),(R u84 Z2688 84)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3837,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1459,Z2158,Z2823⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3322,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u84 Z1003 84),Z3961,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z477,Z3547,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1803,(R Z2593 u122 122)⟩,⟨⟨Z619,Z3716,Z619,Z619⟩,⟨(R Z1348 u59 59),Z4160,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1947 70),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3876,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1485 32),Z2203,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2908 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z872 84),Z3904,(R u84 Z872 84),(R u84 Z872 84)⟩,(R Z1528 u96 96),(R Z2272 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3987,Z1048,Z1048⟩,Z1720,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z516,Z3596,Z516,Z516⟩,⟨(R u121 Z1246 121),Z4085,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1838,Z2639⟩,⟨⟨(R u70 Z676 70),Z3782,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1387 32),(R u71 Z2002 71),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z921 u20 20),Z3926,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1549,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3432,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4009,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1747,(R u121 Z2525 121)⟩,⟨⟨Z556,Z3635,Z556,Z556⟩,⟨Z1286,Z4117,Z1286,Z1286⟩,(R Z1876 u5 5),Z2676⟩,⟨⟨(R u71 Z720 71),Z3810,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R u57 Z2076 57),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3257,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z982 84),Z3947,(R u84 Z982 84),(R u84 Z982 84)⟩,(R Z1585 u96 96),Z2382⟩,⟨⟨Z451,Z3495,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4029,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,(R Z2567 u58 58)⟩,⟨⟨Z596,Z3682,Z596,Z596⟩,⟨(R Z1319 u122 122),Z4138,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1912 6),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3858,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1466,(R (R Z2167 u105 105) u122 122),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1011,Z3967,Z1011,Z1011⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z484,Z3563,Z484,Z484⟩,⟨(R (R Z1186 u20 20) u56 56),Z4065,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1812,Z2600⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1356,Z4167,Z1356,Z1356⟩,(R u7 Z1965 7),Z2732⟩,⟨⟨(R u65 Z824 65),Z3880,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R (R Z2219 u105 105) u123 123),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u120 Z2890 120) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3885,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1497 32),Z2252⟩,⟨⟨(R u71 Z309 71),Z3339,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3974,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),Z2424⟩,⟨⟨Z498,Z3570,Z498,Z498⟩,⟨Z1216,Z4071,Z1216,Z1216⟩,(R Z1824 u44 44),(R Z2615 u59 59)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3756,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1371 u123 123),(R u7 Z1974 7),Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3911,Z880,Z880⟩,Z1534,(R u46 Z2280 46)⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3994,Z1057,Z1057⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨Z525,Z3615,Z525,Z525⟩,⟨(R u121 Z1257 121),Z4103,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1848,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3791,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u84 Z1403 84),(R u48 Z2016 48),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z931 84),Z3933,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1571,(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨Z421,Z3441,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4014,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2537⟩,⟨⟨Z568,Z3645,Z568,Z568⟩,⟨(R Z1295 u58 58),Z4123,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1884,Z2681⟩,⟨⟨(R u71 Z729 71),Z3820,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1449,Z2086,Z2804⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 (R u120 Z3301 120) 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z989 84),Z3952,(R u84 Z989 84),(R u84 Z989 84)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2387 48)⟩,⟨⟨Z460,Z3517,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4051,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,Z2579⟩,⟨⟨Z607,Z3696,Z607,Z607⟩,⟨Z1330,Z4151,Z1330,Z1330⟩,(R u46 (R u6 Z1923 6) 46),Z2707⟩,⟨⟨Z792,Z3863,Z792,Z792⟩,(R Z1478 u125 125),Z2185,(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u120 Z2894 120) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3897,Z845,Z845⟩,Z1512,Z2259⟩,⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3978,Z1034,Z1034⟩,Z1699,(R Z2430 u112 112)⟩,⟨⟨Z503,Z3578,Z503,Z503⟩,⟨(R u57 Z1226 57),Z4076,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1828,(R Z2619 u59 59)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3761,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1375,Z1979,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3917,Z889,Z889⟩,(R u32 Z1538 32),Z2289⟩,⟨⟨(R u1 Z379 1),Z3413,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3998,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1736,(R u57 Z2503 57)⟩,⟨⟨Z529,Z3620,Z529,Z529⟩,⟨Z1263,Z4108,Z1263,Z1263⟩,Z1852,Z2650⟩,⟨⟨(R u7 Z701 7),Z3799,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u84 Z1410 84),(R u120 Z2043 120),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3937,Z939,Z939⟩,Z1576,(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨Z437,Z3462,Z437,Z437⟩,⟨Z1105,Z4020,Z1105,Z1105⟩,Z1769,Z2554⟩,⟨⟨Z576,Z3654,Z576,Z576⟩,⟨Z1301,Z4129,Z1301,Z1301⟩,Z1892,(R u120 Z2685 120)⟩,⟨⟨Z739,Z3830,Z739,Z739⟩,(R Z1453 u61 61),Z2126,Z2819⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z1000 84),Z3958,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1640,(R u48 Z2392 48)⟩,⟨⟨Z469,Z3524,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4056,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,(R Z2589 u122 122)⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,⟨(R Z1345 u59 59),Z4156,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1938 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3873,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1482 32),(R (R Z2195 u44 44) u59 59),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u120 Z2902 120) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3901,Z863,Z863⟩,Z1517,Z2269⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,Z1710,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨Z510,Z3591,Z510,Z510⟩,⟨(R u57 Z1234 57),Z4081,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1833,Z2632⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1381 32),(R u71 Z1997 71),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3095 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3921,Z913,Z913⟩,(R u32 Z1543 32),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z391,Z3424,Z391,Z391⟩,⟨(R u6 Z1074 6),Z4004,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1744,(R u121 Z2519 121)⟩,⟨⟨(R Z551 u44 44),Z3629,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1274,Z4113,Z1274,Z1274⟩,Z1869,(R (R Z2673 u20 20) u56 56)⟩,⟨⟨Z709,Z3805,Z709,Z709⟩,Z1417,(R u57 Z2070 57),Z2788⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3245 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z979 84),Z3942,(R u84 Z979 84),(R u84 Z979 84)⟩,(R Z1582 u96 96),(R u46 Z2346 46)⟩,⟨⟨Z446,Z3486,Z446,Z446⟩,⟨(R u7 Z1118 7),Z4025,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,(R Z2563 u58 58)⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,⟨Z1316,Z4134,Z1316,Z1316⟩,(R Z1902 u69 69),(R u84 Z2689 84)⟩,⟨⟨(R u32 Z751 32),Z3840,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1460,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2824⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3962,Z1004,Z1004⟩,(R u1 Z1655 1),Z2396⟩,⟨⟨Z478,Z3550,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1805,Z2594⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,⟨Z1349,Z4161,Z1349,Z1349⟩,(R u70 Z1950 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3877,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1486,Z2205,Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z873 84),Z3907,(R u84 Z873 84),(R u84 Z873 84)⟩,(R Z1529 u96 96),(R Z2274 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1721,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z519,Z3602,Z519,Z519⟩,⟨(R u121 Z1249 121),Z4087,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1839,(R Z2641 u123 123)⟩,⟨⟨(R Z682 u110 110),Z3784,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1388 32),(R u71 Z2003 71),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z925 84),Z3927,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1550,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3433,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4010,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,(R u121 Z2528 121)⟩,⟨⟨Z557,Z3639,Z557,Z557⟩,⟨(R Z1291 u58 58),Z4118,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1879,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z721 71),Z3811,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1436,(R u57 Z2078 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3263 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z985 84),Z3948,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u32 Z1590 32),(R u48 Z2383 48)⟩,⟨⟨Z453,Z3498,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4030,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1784,Z2570⟩,⟨⟨Z599,Z3683,Z599,Z599⟩,⟨(R Z1320 u122 122),Z4139,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u46 (R u6 Z1914 6) 46),(R u84 Z2693 84)⟩,⟨⟨(R Z787 u112 112),Z3859,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1468,(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3331,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3968,Z1013,Z1013⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨Z490,Z3564,Z490,Z490⟩,⟨(R u84 Z1190 84),Z4066,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1818,Z2601⟩,⟨⟨(R Z630 u69 69),Z3724,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1359,(R u7 Z1967 7),Z2733⟩,⟨⟨(R u65 Z826 65),Z3881,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1492 32),(R (R Z2220 u105 105) u123 123),Z2850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448728 ok2448728)
