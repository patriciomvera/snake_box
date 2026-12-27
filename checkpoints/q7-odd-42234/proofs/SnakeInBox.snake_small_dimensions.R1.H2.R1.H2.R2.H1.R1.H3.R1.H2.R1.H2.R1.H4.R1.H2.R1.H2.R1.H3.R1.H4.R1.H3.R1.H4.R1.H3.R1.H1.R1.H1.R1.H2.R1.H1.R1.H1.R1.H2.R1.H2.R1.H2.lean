import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2447684 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900137643) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 3318163) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091053) (lf 138553766936676) (lf 16980091053) (lf 16980091053)) (lf 52232775720983)) (node (node (lf 647175) (lf 679987) (lf 647175) (lf 647175)) (node (lf 1053937981860438178) (lf 1187973) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161600707) (lf 52232909905995)) (node (node (lf 30238247673875) (lf 3326221) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840787) (lf 17046757502) (lf 3959840787) (lf 3959840787)) (lf 58829174317131) (lf 69825364451415)) (node (node (lf 14832345243) (lf 3178809) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119913) (lf 123157382692916) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 811075))) (node (node (node (lf 1597587) (lf 68726792429645) (lf 1597587) (lf 1597587)) (node (lf 25841275035683) (lf 3228009) (lf 25841275035683) (lf 25841275035683)) (lf 12819325103) (lf 119311441649815)) (node (node (lf 139273) (lf 68726792364093) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 14362386518) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 53332555817037)) (node (node (lf 963870386419851398) (lf 3277079) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 33538661834773) (lf 14362484822) (lf 33538661834773) (lf 33538661834773)) (lf 129207314800843) (lf 122610245099727)) (node (node (lf 4228112407) (lf 3547567) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 139650191573046) (lf 1531963) (lf 1531963)) (lf 5839167571) (lf 7315693637))) (node (node (node (lf 581639) (lf 16980484269) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 3539315) (lf 1384489) (lf 1384489)) (lf 12819341497) (lf 48934106505241)) (node (node (lf 3422773267) (lf 1720444884026638398) (lf 3422773267) (lf 3422773267)) (node (lf 11879702699) (lf 1187847) (lf 11879702699) (lf 11879702699)) (lf 5839052867) (lf 105181121531399715726917660)) (node (node (lf 84628054252200188107194376) (lf 3457315) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163571364) (lf 12080021528) (lf 846777897163571364) (lf 846777897163571364)) (lf 100344827939109294114947140) (lf 53332690051105)) (node (node (lf 53328528777241) (lf 3244363) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276715) (lf 128656283091016) (lf 105015911276715) (lf 105015911276715)) (lf 14430134419) (lf 909383))) (node (node (node (lf 630813) (lf 17114718383) (lf 630813) (lf 630813)) (node (lf 58827026554915) (lf 3506557) (lf 58827026554915) (lf 58827026554915)) (lf 1597507) (lf 136904298930391)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702697) (lf 14228185172) (lf 11879702697) (lf 11879702697)) (lf 5973286983) (lf 139103053717661)) (node (node (lf 837756402579759250) (lf 3359023) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579116744491030) (lf 109962437656616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449747535) (lf 123709890961617)) (node (node (lf 11476967587) (lf 3490133) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 136353804124246) (lf 68723570810925) (lf 68723570810925)) (lf 12544200348022960848916) (lf 1925227)))) (node (node (node (node (lf 548871) (lf 129207851638955) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 3440993) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298010295745849426076) (lf 139653681234026) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 47834326425623)) (node (node (lf 9961593105864873607174) (lf 1728691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 11275378728) (lf 4094009387) (lf 4094009387)) (lf 8338874188302428700867) (lf 12765561280206010400794)) (node (node (lf 47832447000599) (lf 3260687) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 11275477032) (lf 12148170899) (lf 12148170899)) (lf 58829979639883) (lf 69825364418639)) (node (node (lf 12684861589) (lf 3359035) (lf 12684861589) (lf 12684861589)) (node (lf 11511308765289616048152) (lf 138550545711156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 53331750412361) (lf 15772459235))) (node (node (node (lf 73733) (lf 16980484331) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 3457387) (lf 3154452519) (lf 3154452519)) (lf 12819292319) (lf 972895731106496662)) (node (node (lf 1187977) (lf 1711436585126035516) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 15033475168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 68725718605909)) (node (node (lf 48929945346069) (lf 3490073) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638464533) (lf 15033573472) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398212802) (lf 140202699612319)) (node (node (lf 10805829783) (lf 3195205) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115755) (lf 119859250413626) (lf 34638576115755) (lf 34638576115755)) (lf 6107619411) (lf 13134568224772871192612))) (node (node (node (lf 1630343) (lf 1957999) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 3424633) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819308705) (lf 53332287332377)) (node (node (lf 10403094675) (lf 17114579134) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 1105944) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 123709890977949)) (node (node (lf 50031738707987) (lf 3309861) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 14227767320) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 12986944728738600517712)) (node (node (lf 15100813471) (lf 3178833) (lf 15100813471) (lf 15100813471)) (node (lf 7010609527555859234970) (lf 117661971955796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1744981) (lf 1612349146315407398))) (node (node (node (lf 1679505) (lf 16040960209) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 3408255) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644342851) (lf 136903762026697)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 14630838362) (lf 11879686313) (lf 11879686313)) (lf 114912455614661) (lf 9298167940976811278492)) (node (node (lf 1946378261) (lf 3309873) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552530070) (lf 123156577386536) (lf 855785096552530070) (lf 855785096552530070)) (lf 6375989319) (lf 1013431976714764496)) (node (node (lf 15235080355) (lf 3424599) (lf 15235080355) (lf 15235080355)) (node (lf 12685107381) (lf 125358956118106) (lf 12685107381) (lf 12685107381)) (lf 121510599237829) (lf 59930565173291)))) (node (node (node (node (lf 9518817198302440767492) (lf 1062978719843958954) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 3391845) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 12617996333166656897046)) (node (node (lf 1302663) (lf 206716306915384) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 12214902838) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 121510733373595)) (node (node (lf 84023517438318590189256710) (lf 3178773) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 12215001142) (lf 12550824099) (lf 12550824099)) (lf 113813212455107) (lf 123710025195727)) (node (node (lf 1302559) (lf 3522875) (lf 1302559) (lf 1302559)) (node (lf 12416639145) (lf 116560447045686) (lf 12416639145) (lf 12416639145)) (lf 14027448521) (lf 15772442787))) (node (node (node (lf 1122437) (lf 130307900350669) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 3342701) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 53332287348821)) (node (node (lf 1204243) (lf 16980345020) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 15704563818) (lf 7449485359) (lf 7449485359)) (lf 7822338331541218279556) (lf 53332555767885)) (node (node (lf 31338296188949) (lf 3244315) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363446580124630417428) (lf 15704662122) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 8265145767599913156766)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455804051482) (lf 136351925076026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107586579) (lf 130307497435301))) (node (node (node (lf 79791760605864921497911300) (lf 69826438324303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792726454291169416) (lf 3539321) (lf 792726454291169416) (lf 792726454291169416)) (lf 12685025441) (lf 66526963769417)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 12080701492) (lf 16040452263) (lf 16040452263)) (lf 963880284776317062) (lf 139103053766861)) (node (node (lf 120407194837147) (lf 3457321) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680295) (lf 15301640216) (lf 34638307680295) (lf 34638307680295)) (lf 14832738501) (lf 12986944728738332016672)) (node (node (lf 2617548835) (lf 3162451) (lf 2617548835) (lf 2617548835)) (node (lf 846779546229620890) (lf 128657088397396) (lf 846779546229620890) (lf 846779546229620890)) (lf 51132995625029) (lf 991305))) (node (node (node (lf 1417373) (lf 15973843152) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 3539327) (lf 102815948431523) (lf 102815948431523)) (lf 5570650179) (lf 1117012018962530504)) (node (node (lf 117108525670547) (lf 3211529) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 15301927012) (lf 3691421747) (lf 3691421747)) (lf 119311039013061) (lf 53332690034775)) (node (node (lf 4093911069) (lf 3473717) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 138549740404776) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 1013431976446263456)) (node (node (lf 1351717) (lf 3359067) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 139652607492186) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573217476) (lf 13355938164705535475786)))) (node (node (node (node (lf 1204359) (lf 59930565189709) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 3408231) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 122610110882003)) (node (node (lf 1695903) (lf 16711876792) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 13422862408) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 990912328639266970)) (node (node (lf 118209782210711) (lf 3326229) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538930286643) (lf 13422960712) (lf 33538930286643) (lf 33538930286643)) (lf 129206375243971) (lf 140202833862871)) (node (node (lf 6375612447) (lf 3162431) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 125356540198966) (lf 16711622837) (lf 16711622837)) (lf 15101206733) (lf 6778806309))) (node (node (node (lf 1105927) (lf 16980484325) (lf 1105927) (lf 1105927)) (node (lf 783718705347707014) (lf 3391859) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866527) (lf 53332287348809)) (node (node (lf 5570207763) (lf 69826438225983) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 16912523388) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 68725987057693)) (node (node (lf 84628054144109948558278664) (lf 3277089) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916265447589) (lf 16912621692) (lf 103916265447589) (lf 103916265447589)) (lf 7315529805) (lf 9371950412022486253726)) (node (node (lf 14966841503) (lf 3424585) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559963) (lf 117661166649416) (lf 105016045559963) (lf 105016045559963)) (lf 14295916739) (lf 1062975421309026468))) (node (node (node (lf 368657) (lf 17114718443) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 3391869) (lf 1400875) (lf 1400875)) (lf 104466222612640) (lf 123709622509781)) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 12483354682) (lf 26941189365801) (lf 26941189365801)) (lf 44535120453701) (lf 123709890928797)) (node (node (lf 102815008776339) (lf 3260715) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947558) (lf 17046683672) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1695823) (lf 123710025212065)) (node (node (lf 3422904355) (lf 3375445) (lf 3422904355) (lf 3422904355)) (node (lf 33539064504349) (lf 119861129461846) (lf 33539064504349) (lf 33539064504349)) (lf 51132995510293) (lf 8120999977))) (node (node (node (lf 253969) (lf 15973613744) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 1106053) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 52233044189259)) (node (node (lf 954848892909928580) (lf 3195149) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 16644104312) (lf 3959873587) (lf 3959873587)) (lf 972888033719779464) (lf 69825498701911)) (node (node (lf 6241624093) (lf 3408183) (lf 6241624093) (lf 6241624093)) (node (lf 31339772715033) (lf 109963242962996) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 7181475939)) (node (node (lf 29140078370853) (lf 3178845) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (lf 990909030104334484) (lf 13355938164155175485482))))) (node (node (node (node (node (lf 286725) (lf 131407411962059) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 3342687) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091037) (lf 139653278580836) (lf 16980091037) (lf 16980091037)) (lf 48934106488855)) (node (node (lf 385055) (lf 203416228479026) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 196613) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235342531) (lf 12765570287955625001034)) (node (node (lf 47830433718291) (lf 3162383) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282405043) (lf 196625) (lf 12282405043) (lf 12282405043)) (lf 58829040083011) (lf 52232909938719)) (node (node (lf 10805813397) (lf 3211577) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119897) (lf 125356405981236) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 811043))) (node (node (node (lf 1597603) (lf 68726792429613) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 3359083) (lf 30239321546787) (lf 30239321546787)) (lf 12819325087) (lf 122609976631447)) (node (node (lf 270353) (lf 208915598770268) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 14630469637) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 68725987057755)) (node (node (lf 7896026205551422750854) (lf 3375385) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 14630469649) (lf 29140480991253) (lf 29140480991253)) (lf 129207314768067) (lf 140202699612375)) (node (node (lf 6375596055) (lf 3424579) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399027) (lf 109963645616186) (lf 34638710399027) (lf 34638710399027)) (lf 6107603027) (lf 7315693605))) (node (node (node (lf 1122439) (lf 139104127590605) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 3252619) (lf 2751782949) (lf 2751782949)) (lf 12819341489) (lf 66526426882073)) (node (node (lf 5570256915) (lf 140203773386943) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 1105937) (lf 11879702695) (lf 11879702695)) (lf 5839118407) (lf 123709890978005)) (node (node (lf 1269787) (lf 3522851) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 12214255640) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 53332689952801)) (node (node (lf 10625473221738958618640) (lf 3342667) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911276699) (lf 136352864600136) (lf 105015911276699) (lf 105015911276699)) (lf 14698569923) (lf 909351))) (node (node (node (lf 9887797121271134814212) (lf 140203773485263) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 3539325) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 136903762043081)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702697) (lf 14362001415) (lf 11879702697) (lf 11879702697)) (lf 5436416069) (lf 9298167940976811344076)) (node (node (lf 981871590655615122) (lf 3440943) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107957911) (lf 116559507521576) (lf 101717107957911) (lf 101717107957911)) (lf 5302214727) (lf 123709890961569)) (node (node (lf 12013838499) (lf 3539285) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810909) (lf 138552827412566) (lf 68723570810909) (lf 68723570810909)) (lf 12544200349672429617172) (lf 61030211084363)))) (node (node (node (node (lf 286739) (lf 1071986469458690250) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 3490145) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (lf 52232641372183)) (node (node (lf 1302673) (lf 15168323762) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 12080021509) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 12765570287405265141786)) (node (node (lf 47832446984211) (lf 3293455) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 12080021521) (lf 12550856883) (lf 12550856883)) (lf 58829979607107) (lf 69825364418591)) (node (node (lf 14832345237) (lf 3391803) (lf 14832345237) (lf 14832345237)) (node (lf 12416639157) (lf 139650057355316) (lf 12416639157) (lf 12416639157)) (lf 53331750395977) (lf 15369789635))) (node (node (node (lf 172037) (lf 15906726093) (lf 172037) (lf 172037)) (node (lf 3691323431) (lf 3178861) (lf 3691323431) (lf 3691323431)) (lf 17114325175) (lf 999917878962077846)) (node (node (lf 1319057) (lf 139104127525053) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 15301640197) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 51133398294557)) (node (node (lf 31338296188951) (lf 3522841) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538661720085) (lf 15301640209) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 140202699579599)) (node (node (lf 12819112095) (lf 3227973) (lf 12819112095) (lf 12819112095)) (node (lf 34638576115739) (lf 123157785346106) (lf 34638576115739) (lf 34638576115739)) (lf 5839151171) (lf 130307497681093))) (node (node (node (lf 1122313) (lf 8523735147) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (lf 12819243169) (lf 66526426865737)) (node (node (lf 12013707411) (lf 140203706269886) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 11274616839) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 121510733455565)) (node (node (lf 10404224882845128286226) (lf 3211559) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 14362001432) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 106389051217826615441096736)) (node (node (lf 15100813469) (lf 3211601) (lf 15100813469) (lf 15100813469)) (node (lf 855787295844221098) (lf 119860995244116) (lf 855787295844221098) (lf 855787295844221098)) (lf 51133264076883) (lf 991333))) (node (node (node (lf 1286277) (lf 16040960177) (lf 1286277) (lf 1286277)) (node (lf 10994736881380318609451) (lf 3441023) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033746499) (lf 136904298930377)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450157) (lf 15033171975) (lf 1450157) (lf 1450157)) (lf 119310502125765) (lf 9298154428528259072156)) (node (node (lf 4093878299) (lf 3375413) (lf 4093878299) (lf 4093878299)) (node (lf 828762948696850582) (lf 125355600674856) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449731143) (lf 8302034753247350751392)) (node (node (lf 12013887651) (lf 3473751) (lf 12013887651) (lf 12013887651)) (node (lf 12685107373) (lf 128657491050586) (lf 12685107373) (lf 12685107373)) (lf 121510599237781) (lf 59930564976683)))) (node (node (node (node (lf 1204357) (lf 1071985919098699946) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 3424613) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 12617969311018801217558)) (node (node (lf 1433735) (lf 2040024) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 12482723845) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734412161093) (lf 999920078253867210)) (node (node (lf 84023517546408279781031942) (lf 3195157) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 12482723857) (lf 12550824083) (lf 12550824083)) (lf 120410416455883) (lf 140202833862875)) (node (node (lf 2214846491) (lf 3178813) (lf 2214846491) (lf 2214846491)) (node (lf 16711622839) (lf 117659958689846) (lf 16711622839) (lf 16711622839)) (lf 15101206735) (lf 1053967672365564066))) (node (node (node (lf 1220741) (lf 130307900350637) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 3285391) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 48934106603593)) (node (node (lf 1543675923) (lf 139104060407996) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 16643981317) (lf 3154468903) (lf 3154468903)) (lf 8412634141899923931268) (lf 68725987057749)) (node (node (lf 48930482233365) (lf 3277083) (lf 48930482233365) (lf 48930482233365)) (node (lf 11363464594523139899412) (lf 16643981329) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 9371954918371161194654)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (node (lf 11584825526706189451290) (lf 138550948364346) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 102157552558725185994768402) (lf 129757741859012))) (node (node (node (lf 756683911430455428) (lf 69826438324271) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828755251310133384) (lf 3187075) (lf 828755251310133384) (lf 828755251310133384)) (lf 12416589985) (lf 53332287234073)) (node (node (lf 14161207443) (lf 3195139) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 12214255623) (lf 16040583343) (lf 16040583343)) (lf 963883583378350214) (lf 139103053766813)) (node (node (lf 102814874558611) (lf 3162411) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680279) (lf 15704342552) (lf 34638307680279) (lf 34638307680279)) (lf 15906480325) (lf 12986944727638820388896)) (node (node (lf 2885984291) (lf 3227987) (lf 2885984291) (lf 2885984291)) (node (lf 855786745484361882) (lf 136353669906516) (lf 855786745484361882) (lf 855786745484361882)) (lf 51132995624981) (lf 991273))) (node (node (node (lf 1679517) (lf 15973843120) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 57349) (lf 129204227498147) (lf 129204227498147)) (lf 6644392003) (lf 1117015867454570696)) (node (node (lf 117110136283283) (lf 3227913) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 15704342535) (lf 3959857203) (lf 3959857203)) (lf 972891882211819716) (lf 69825498701915)) (node (node (lf 6241394717) (lf 3506485) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 139649252048936) (lf 31339772813353) (lf 31339772813353)) (lf 14027448519) (lf 1013430876934635680)) (node (node (lf 29139809902627) (lf 3391835) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665309) (lf 125359358771296) (lf 103916399665309) (lf 103916399665309)) (lf 8117540287063797563540) (lf 13355938164705535475754)))) (node (node (node (node (lf 1335431) (lf 59930565189677) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 3424615) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11732412989545260630046) (lf 119311441748119)) (node (node (lf 1695919) (lf 16711876792) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 14227767301) (lf 15906218155) (lf 15906218155)) (lf 97926681079912863791333380) (lf 999919527894007962)) (node (node (lf 819742003734659206) (lf 3162391) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339638579237) (lf 14227767313) (lf 31339638579237) (lf 31339638579237)) (lf 129207314784459) (lf 123710025162911)) (node (node (lf 2080595991) (lf 3244351) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 128655075131446) (lf 136901614280873) (lf 136901614280873)) (lf 15101206729) (lf 59930162520133))) (node (node (node (lf 73735) (lf 15906676941) (lf 73735) (lf 73735)) (node (lf 819747502366670982) (lf 3424627) (lf 819747502366670982) (lf 819747502366670982)) (lf 140200551833775) (lf 66526963769431)) (node (node (lf 1812127763) (lf 210015244632158) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 17046683653) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 68725718556749)) (node (node (lf 84628054252200188107210772) (lf 3359011) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 17046683665) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 1843297)) (node (node (lf 8191210140627843104918) (lf 3457353) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399648939) (lf 119860189937736) (lf 103916399648939) (lf 103916399648939)) (lf 14295916691) (lf 129757741613220))) (node (node (node (lf 630801) (lf 16040943823) (lf 630801) (lf 630801)) (node (lf 58827026571307) (lf 3416479) (lf 58827026571307) (lf 58827026571307)) (lf 104466222547104) (lf 119311441764553)) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 13422362631) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 4899528773) (lf 139103322218701)) (node (node (lf 120407194820755) (lf 3309867) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 98967321215016) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465227) (lf 123710025179345)) (node (node (lf 6644129827) (lf 3391829) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860085) (lf 123159664394326) (lf 68723570860085) (lf 68723570860085)) (lf 12544200349672429731908) (lf 6778593321))) (node (node (node (lf 385041) (lf 15839396016) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 139269) (lf 129205167055019) (lf 129205167055019)) (lf 14161584323) (lf 52233044189211)) (node (node (lf 954862087049461892) (lf 3244301) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691405347) (lf 16912449543) (lf 3691405347) (lf 3691405347)) (lf 972891882211819656) (lf 53332690001951)) (node (node (lf 10805813403) (lf 3424567) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136297) (lf 116560312827956) (lf 66524279136297) (lf 66524279136297)) (lf 14966972619) (lf 6778806339)) (node (node (lf 55528357437477) (lf 3195229) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685058221) (lf 139653010145376) (lf 12685058221) (lf 12685058221)) (lf 990910679573102740) (lf 131407546245323))))) (node (node (node (node (node (lf 155655) (lf 131407411962027) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 3375457) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 136355146301546) (lf 139100905971885) (lf 139100905971885)) (lf 52232641470535)) (node (node (lf 647199) (lf 1859795) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 1089560) (lf 1417261) (lf 1417261)) (lf 14161633475) (lf 12765570287955625000986)) (node (node (lf 30238650343447) (lf 3211535) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550840499) (lf 1187864) (lf 12550840499) (lf 12550840499)) (lf 58829979623499) (lf 69825364451407)) (node (node (lf 12684894365) (lf 3227961) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 128654940913716) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 7181459523))) (node (node (node (lf 873787397950718084) (lf 13429720636300764741676) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 3391851) (lf 2751782947) (lf 2751782947)) (lf 17114325179) (lf 999917878962176198)) (node (node (lf 401425) (lf 208915598770236) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 14630821978) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 53332555816989)) (node (node (lf 18143619768341) (lf 3408153) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538930286629) (lf 14630920282) (lf 33538930286629) (lf 33538930286629)) (lf 981897982156300482) (lf 122610245099679)) (node (node (lf 6375858207) (lf 3490115) (lf 6375858207) (lf 6375858207)) (node (lf 34638710399003) (lf 116560715481146) (lf 34638710399003) (lf 34638710399003)) (lf 5704933443) (lf 6778560549))) (node (node (node (lf 1237127) (lf 139104127590573) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 3375481) (lf 3825541157) (lf 3825541157)) (lf 12819341473) (lf 53332287332425)) (node (node (lf 82814444134824463330082835) (lf 17114710238) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 1187975) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 123709890977997)) (node (node (lf 50031738724379) (lf 3195173) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 12482723864) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 53332555800609)) (node (node (lf 10625756950164884652048) (lf 3457357) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911211163) (lf 138551887888456) (lf 105015911211163) (lf 105015911211163)) (lf 14698569875) (lf 581671))) (node (node (node (lf 1286289) (lf 140203773485231) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 3359103) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 123709622493385)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450159) (lf 14362402902) (lf 1450159) (lf 1450159)) (lf 44535120437257) (lf 8265136760400524181660)) (node (node (lf 1286173) (lf 3457327) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 117659019165736) (lf 105015642742935) (lf 105015642742935)) (lf 6375989323) (lf 123709890896033)) (node (node (lf 11476983971) (lf 3359063) (lf 11476983971) (lf 11476983971)) (node (lf 11658617006051033448476) (lf 139652339056726) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 119311307530437) (lf 61030211084331)))) (node (node (node (node (lf 548883) (lf 1071986469458690218) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 3514795) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576148527) (lf 139654620758136) (lf 34638576148527) (lf 34638576148527)) (lf 12617996333166656897094)) (node (node (lf 1433745) (lf 2039929) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 12080685108) (lf 4094009381) (lf 4094009381)) (lf 46734143692867) (lf 122610379350171)) (node (node (lf 47832447049751) (lf 3326223) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 12080783412) (lf 12282388643) (lf 12282388643)) (lf 12175256455500821782594) (lf 105784551419033653416149022)) (node (node (lf 14832607389) (lf 3440955) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974313) (lf 102266795671606) (lf 101717107974313) (lf 101717107974313)) (lf 12396576851988690042896) (lf 15369789603))) (node (node (node (lf 303109) (lf 15906726061) (lf 303109) (lf 303109)) (node (lf 3691307043) (lf 3195245) (lf 3691307043) (lf 3691307043)) (lf 17114325167) (lf 999917328870719638)) (node (node (lf 1450129) (lf 16980476124) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 15301910628) (lf 3288719399) (lf 3288719399)) (lf 125908377215173) (lf 68725718605901)) (node (node (lf 48930482233367) (lf 3162395) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363464596172608782372) (lf 15302008932) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 140202699579551)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (node (lf 32439015923739) (lf 125356808634426) (lf 32439015923739) (lf 32439015923739)) (lf 5839151123) (lf 130307497681061))) (node (node (node (lf 40134926082057) (lf 7449960527) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 3473785) (lf 97318121808009) (lf 97318121808009)) (lf 12685090993) (lf 48933972287513)) (node (node (lf 14161191059) (lf 140203706269886) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 11275395112) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 139103053766869)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930775) (lf 14630469656) (lf 34638441930775) (lf 34638441930775)) (lf 14832771277) (lf 12986944728738600517664)) (node (node (lf 1008894837821505680) (lf 3260753) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 855787295844221082) (lf 123159530176596) (lf 855787295844221082) (lf 855787295844221082)) (lf 48933972369477) (lf 827465))) (node (node (node (lf 1417349) (lf 16040730801) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 3473791) (lf 102816082665643) (lf 102816082665643)) (lf 5570617411) (lf 1008925627905638600)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450153) (lf 15033491552) (lf 1450153) (lf 1450153)) (lf 119311039013063) (lf 9298167940976408625308)) (node (node (lf 6241361947) (lf 3391797) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552431766) (lf 128654135607336) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 1013431976714764448)) (node (node (lf 15235113123) (lf 3490135) (lf 15235113123) (lf 15235113123)) (node (lf 12685107357) (lf 136354072559706) (lf 12685107357) (lf 12685107357)) (lf 119311307415701) (lf 61030076801099)))) (node (node (node (node (lf 1335429) (lf 1941613) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 3457381) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 12617996333166656798742)) (node (node (lf 1695879) (lf 2039992) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 12483338298) (lf 11879686315) (lf 11879686315)) (lf 55531042054213) (lf 999920078253867162)) (node (node (lf 100615985488019) (lf 3227925) (lf 100615985488019) (lf 100615985488019)) (node (lf 6863008549520194945170) (lf 12483436602) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206509478091) (lf 123710025195679)) (node (node (lf 2214846487) (lf 3277117) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297257) (lf 119858981978166) (lf 136901614297257) (lf 136901614297257)) (lf 123709085556937) (lf 1876069))) (node (node (node (lf 1351813) (lf 139104127639757) (lf 1351813) (lf 1351813)) (node (lf 100617059377319) (lf 3482023) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 66526426882133)) (node (node (lf 1812111379) (lf 139104060407996) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 16644087928) (lf 4228243499) (lf 4228243499)) (lf 8412670172895966150788) (lf 53332555767837)) (node (node (lf 48932092846101) (lf 3178785) (lf 48932092846101) (lf 48932092846101)) (node (lf 11363464596172608667668) (lf 16644186232) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 9371954918371161129118)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (node (lf 11584834533905444192282) (lf 139650460008506) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14430150867) (lf 129757741858980))) (node (node (node (lf 900799099506311300) (lf 8523735119) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 828759099802173576) (lf 3219847) (lf 828759099802173576) (lf 828759099802173576)) (lf 855787295642878112) (lf 66526963769369)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 12214919222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963883583311200390) (lf 123709890928845)) (node (node (lf 120407060603027) (lf 3195179) (lf 120407060603027) (lf 120407060603027)) (node (lf 30239992635415) (lf 16643981336) (lf 30239992635415) (lf 30239992635415)) (lf 15906611405) (lf 123710025212121)) (node (node (lf 6644080675) (lf 3277139) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 138552693194836) (lf 1548349) (lf 1548349)) (lf 51133264076821) (lf 598057))) (node (node (node (lf 1679533) (lf 130857723101360) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 1105925) (lf 129205167038635) (lf 129205167038635)) (lf 97322144410151951708749891) (lf 1117015867454554312)) (node (node (lf 117110136348821) (lf 3326217) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187619) (lf 15704580202) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 53332690034719)) (node (node (lf 4093878293) (lf 3522869) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 1859683)) (node (node (lf 55528088969251) (lf 3440987) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021045) (lf 128657893703776) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573217428) (lf 13355938164705535279146)))) (node (node (node (node (lf 1597575) (lf 68726792478797) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 3457383) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11732696719070832476190) (lf 122610110881991)) (node (node (lf 927837191354318982) (lf 16711876792) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 14228168788) (lf 11879686309) (lf 11879686309)) (lf 97926681115943859833552900) (lf 1810525)) (node (node (lf 963857191810515078) (lf 3211543) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638579221) (lf 14228267092) (lf 31339638579221) (lf 31339638579221)) (lf 120410416439491) (lf 140202833862863)) (node (node (lf 4228112411) (lf 3277119) (lf 4228112411) (lf 4228112411)) (node (lf 16711622825) (lf 136351656640566) (lf 16711622825) (lf 16711622825)) (lf 8265082710607389065360) (lf 59930162520101))) (node (node (node (lf 188423) (lf 15906676909) (lf 188423) (lf 188423)) (node (lf 819750800968704134) (lf 3473779) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551833759) (lf 53332287348761)) (node (node (lf 3422740499) (lf 210015244632126) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 17046741118) (lf 7449600047) (lf 7449600047)) (lf 47834058006599) (lf 68725718556701)) (node (node (lf 84628054252196339615170568) (lf 3391779) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973625493) (lf 17046839422) (lf 101716973625493) (lf 101716973625493)) (lf 7315497029) (lf 53332690051161)) (node (node (lf 1318945) (lf 3162443) (lf 1318945) (lf 1318945)) (node (lf 103916399648923) (lf 123158724870216) (lf 103916399648923) (lf 103916399648923)) (lf 14698602707) (lf 909411))) (node (node (node (lf 237573) (lf 16040943791) (lf 237573) (lf 237573)) (node (lf 58826892337187) (lf 3441021) (lf 58826892337187) (lf 58826892337187)) (lf 104465954111648) (lf 136903762043093)) (node (node (lf 29138736029715) (lf 3293443) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 13422878792) (lf 11879702701) (lf 11879702701)) (lf 40136939708425) (lf 139103322218653)) (node (node (lf 120409073901723) (lf 3457325) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437233557518980268054) (lf 100066832859176) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436465223) (lf 123710025179297)) (node (node (lf 87650737709102135901454371) (lf 3424597) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860077) (lf 125358687682646) (lf 68723570860077) (lf 68723570860077)) (lf 12544200349672429731860) (lf 8120770601))) (node (node (node (lf 647185) (lf 811091) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 1187845) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 51133398278219)) (node (node (lf 954862087519248516) (lf 3260685) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691405331) (lf 16912539772) (lf 3691405331) (lf 3691405331)) (lf 972891882211803272) (lf 69825498701903)) (node (node (lf 10537361557) (lf 3506487) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136281) (lf 117659824472116) (lf 66524279136281) (lf 66524279136281)) (lf 16040714443) (lf 6778806307)) (node (node (lf 55528894308389) (lf 3277149) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685058205) (lf 128658162139236) (lf 12685058205) (lf 12685058205)) (lf 1761367) (lf 131407546245291))))) (node (node (node (node (node (lf 286727) (lf 131407411765419) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 3408225) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971869) (lf 138554169589866) (lf 139100905971869) (lf 139100905971869)) (lf 52232641470487)) (node (node (lf 647215) (lf 1859763) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 11274616837) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 12765570287955624935450)) (node (node (lf 47830836387863) (lf 3244303) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 11274616849) (lf 12148170915) (lf 12148170915)) (lf 58829174300739) (lf 69825364451359)) (node (node (lf 14832378013) (lf 3309881) (lf 14832378013) (lf 14832378013)) (node (lf 11511308765289750265880) (lf 136351522422836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1712209) (lf 7181459491))) (node (node (node (lf 1089541) (lf 15906726117) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 3441003) (lf 30239724216359) (lf 30239724216359)) (lf 12819292335) (lf 999917878962176150)) (node (node (lf 663569) (lf 208915598639164) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 15033171973) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 51133398294605)) (node (node (lf 31337759301653) (lf 3424537) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538930286613) (lf 15033171985) (lf 33538930286613) (lf 33538930286613)) (lf 1053955576194228418) (lf 140202699612367)) (node (node (lf 10805829787) (lf 3178821) (lf 10805829787) (lf 10805829787)) (node (lf 33539064487963) (lf 117660227125306) (lf 33539064487963) (lf 33539064487963)) (lf 5704933395) (lf 59930162274341))) (node (node (node (lf 1368199) (lf 9298226494919463764140) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 3408249) (lf 2751766537) (lf 2751766537)) (lf 12819308721) (lf 66526963769429)) (node (node (lf 10134659219) (lf 17114710206) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 196615) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 139103322218715)) (node (node (lf 50031738740763) (lf 3227941) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 13422362648) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 53332555735073)) (node (node (lf 10805829789) (lf 3457359) (lf 10805829789) (lf 10805829789)) (node (lf 102816351084699) (lf 139651399532616) (lf 102816351084699) (lf 102816351084699)) (lf 8043744303020015894674) (lf 7449894983))) (node (node (node (lf 1417361) (lf 1144045712696787118) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 3383707) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570601027) (lf 136904298930389)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686313) (lf 14630469639) (lf 11879686313) (lf 11879686313)) (lf 99135164195684672269221896) (lf 9298167940976811344028)) (node (node (lf 2214830107) (lf 3178801) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552530086) (lf 119858042454056) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449731147) (lf 123709622460577)) (node (node (lf 12013854883) (lf 3408215) (lf 12013854883) (lf 12013854883)) (node (lf 11658900734477227884572) (lf 123159932829786) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 121510330785989) (lf 59930565173323)))) (node (node (node (node (lf 548899) (lf 1071986469458493610) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 3375461) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 139654889193596) (lf 34638576148511) (lf 34638576148511)) (lf 103366625961301253300994070)) (node (node (lf 1695889) (lf 8120901689) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 12214255621) (lf 7315234853) (lf 7315234853)) (lf 46734412128323) (lf 121510733439131)) (node (node (lf 84022336846697872777953286) (lf 3490067) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 12214255633) (lf 12282388627) (lf 12282388627)) (lf 12175328513094859710530) (lf 123710025195735)) (node (node (lf 8117414157133615939732) (lf 3506491) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297269) (lf 109963377180726) (lf 136901614297269) (lf 136901614297269)) (lf 14027448525) (lf 15772442819))) (node (node (node (lf 565253) (lf 139104127639781) (lf 565253) (lf 565253)) (node (lf 3691372583) (lf 3309933) (lf 3691372583) (lf 3691372583)) (lf 17114325151) (lf 1777753)) (node (node (lf 1712273) (lf 16980476092) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 15704342533) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 68725718605853)) (node (node (lf 48932092846103) (lf 3195163) (lf 48932092846103) (lf 48932092846103)) (node (lf 11363464596172608782356) (lf 15704342545) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 9371954918371161194702)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (node (lf 11584834534455804051498) (lf 128655343566906) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107586627) (lf 125909316706469))) (node (node (node (lf 79791760533807327459983364) (lf 7449960495) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099802173604) (lf 3506553) (lf 828759099802173604) (lf 828759099802173604)) (lf 12685090977) (lf 66526426865689)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 12080021511) (lf 12819226791) (lf 12819226791)) (lf 927851487757353094) (lf 121510733455517)) (node (node (lf 102815008792731) (lf 3424553) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772698647) (lf 15033171992) (lf 31339772698647) (lf 31339772698647)) (lf 15906513101) (lf 12986944728738600452128)) (node (node (lf 1335331) (lf 3342673) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972369429) (lf 827433))) (node (node (node (lf 1679493) (lf 15906513073) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 3506559) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 1117015867454570708)) (node (node (lf 99516339626131) (lf 3178761) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 15301640199) (lf 1466419) (lf 1466419)) (lf 119310502125705) (lf 1826911)) (node (node (lf 2214830101) (lf 3424565) (lf 2214830101) (lf 2214830101)) (node (lf 855784546461073558) (lf 136350717116456) (lf 855784546461073558) (lf 855784546461073558)) (lf 100949364644900102929465414) (lf 1013431976714698912)) (node (node (lf 8338730055520019054755) (lf 3539287) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091067) (lf 138553095848026) (lf 16980091067) (lf 16980091067)) (lf 121510330671253) (lf 61030076801067)))) (node (node (node (node (lf 1597573) (lf 68726792478821) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3359079) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 12617996332616565440534)) (node (node (lf 1433759) (lf 16711876792) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 13422362629) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 999920078253801626)) (node (node (lf 118209782145171) (lf 3277077) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 13422362641) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 123710025162959)) (node (node (lf 4228128799) (lf 3309885) (lf 4228128799) (lf 4228128799)) (node (lf 12416622761) (lf 123157516910646) (lf 12416622761) (lf 12416622761)) (lf 14027432137) (lf 6778806341))) (node (node (node (lf 1613957) (lf 139104127639725) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 3359091) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 48934106603545)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 16912449541) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 68725987057741)) (node (node (lf 84626873552489231146975240) (lf 3211553) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 99517816152213) (lf 16912449553) (lf 99517816152213) (lf 99517816152213)) (lf 6241787981) (lf 9371954918370892693662)) (node (node (lf 14966579351) (lf 3408201) (lf 14966579351) (lf 14966579351)) (node (lf 105016045559979) (lf 116561655005256) (lf 105016045559979) (lf 105016045559979)) (lf 14698586323) (lf 125909249589412))) (node (node (node (lf 237585) (lf 8523735087) (lf 237585) (lf 237585)) (node (lf 828759099802157192) (lf 3375485) (lf 828759099802157192) (lf 828759099802157192)) (lf 104466222612656) (lf 66526426767385)) (node (node (lf 14161240211) (lf 3227907) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 12482723847) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 139103322218709)) (node (node (lf 120409073885339) (lf 3244331) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 16912449560) (lf 34638307581975) (lf 34638307581975)) (lf 8707854109071898132676) (lf 123710025212113)) (node (node (lf 2886000675) (lf 3342675) (lf 2886000675) (lf 2886000675)) (node (lf 33539064504365) (lf 139652204838996) (lf 33539064504365) (lf 33539064504365)) (lf 48933972254741) (lf 8121000009))) (node (node (node (lf 918828892453732484) (lf 130857723101360) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 1089543) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 1794139)) (node (node (lf 810733704834072708) (lf 3178765) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187603) (lf 16643981319) (lf 3557187603) (lf 3557187603)) (lf 936859236700815496) (lf 53332690001999)) (node (node (lf 6241361941) (lf 3359031) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136309) (lf 102266661453876) (lf 66524279136309) (lf 66524279136309)) (lf 16040730831) (lf 827491)) (node (node (lf 55528894275619) (lf 3490139) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021037) (lf 136354475212896) (lf 139100906021037) (lf 139100906021037)) (lf 972894631594852500) (lf 13355929156955920744490)))) (node (node (node (node (lf 1335443) (lf 68726792478765) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 3211625) (lf 1368103) (lf 1368103)) (lf 12819325111) (lf 122610110881943)) (node (node (lf 1187857) (lf 2072701) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 14362001413) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 53332555817045)) (node (node (lf 963870385950048390) (lf 3227927) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33538661834789) (lf 14362001425) (lf 33538661834789) (lf 33538661834789)) (lf 129206509461699) (lf 140202833862815)) (node (node (lf 6375596059) (lf 3350935) (lf 6375596059) (lf 6375596059)) (node (lf 1116994424628740264) (lf 138550679928886) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1728595) (lf 55531981545509))) (node (node (node (lf 319495) (lf 16980484301) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 3506547) (lf 819750800901554310) (lf 819750800901554310)) (lf 9371806279240076607646) (lf 66526426882121)) (node (node (lf 5570224147) (lf 210015244501054) (lf 5570224147) (lf 5570224147)) (node (lf 91277957943850287122169894) (lf 139271) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5839069255) (lf 105180088500219139439820828)) (node (node (lf 84628054252200188107210760) (lf 3424547) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103915996881045) (lf 11274616856) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 53332690051153)) (node (node (lf 53328528793625) (lf 3195211) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399583387) (lf 125357748158536) (lf 103916399583387) (lf 103916399583387)) (lf 14430134467) (lf 811047))) (node (node (node (lf 368669) (lf 17114718415) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 3473789) (lf 58827831877675) (lf 58827831877675)) (lf 103366442483872) (lf 123709622509769)) (node (node (lf 46730922074131) (lf 3326211) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702701) (lf 14227767303) (lf 11879702701) (lf 11879702701)) (lf 5436416071) (lf 139103053717709)) (node (node (lf 120409073868947) (lf 3522861) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835849238) (lf 102265856147496) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6376005711) (lf 123710025113761)) (node (node (lf 11208532131) (lf 3473749) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 128657222615126) (lf 68723570860061) (lf 68723570860061)) (lf 12544182333624451366932) (lf 1621361843262521384))) (node (node (node (lf 253959) (lf 811059) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 1089553) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 51133398278171)) (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 17046683655) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 69825498701855)) (node (node (lf 12684861595) (lf 3522871) (lf 12684861595) (lf 12684861595)) (node (lf 31339638497305) (lf 119858847760436) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 876643)) (node (node (lf 55528894341157) (lf 3342685) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091061) (lf 136354743648356) (lf 16980091061) (lf 16980091061)) (lf 48934106587207) (lf 130307900334251))))))
set_option maxRecDepth 524288 in
private def p2447684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c2158abb1ab232f26afc669113135766aa896a9ab31be46ae4d51951e32f4547802d005600a44488a47149a238c473896d12a23564545833507aa116422d839105ae35426acc38b08ba1f4c1768a869aa70fbc1e64d3f951e06f402e8a7b00021cec0e2893511a224b40a5814d1aa610ac55d87011abe2acc6ac8ab7005a34fc6a58c8515153566016802b1ab22a2c1798d3f0661357e2158abb081635764488cc9117d356653a842707fe0c0c1c5845f06820dac0ef824b0471354e547802d0056354c55983931a86116454583d51a7e0cd26a9cd531ab22ada6adc60d0ad622ea6acca8f005a344c5458ceb1909355e52287011aab23b453288be9aa72a3c016802b1aa62a2c1798cec9aa70ffc1c584589aa309245434d4f86160da269fc97311d2278469f8d4d805e00ac6a24d4b871e22526a4c2130f69351e25780769a8b16842ef4d4386060e3c1b44d4191ce254269fccbb153534f6441896b14ce28da69dc38d1a1534e639085210d3534de25185f09a3b211403b4cef953e34746774d358d66178a699ca8b066233c64b588ed14ca22ea662ca97198a2aaa677ccef19e134c6176845a99df2acc205812d025603fc016802b0fa62a1c6778a8f0722344c1b48a8b05de33b2677c12b025a2acc3e98a8706a62acc016802b1a5a33ba697c6df115934b62058397037a3432695ca471a53296c52c4d2791c629644534d25998e25aa678ca9f19e234745594d1f9a02347a691c65d112d34861c788989a3f06f453a839308560da41b6845d061a0b0c11c497590aa25d2647c02f0056323a68eccfb150e1f5464c8a969a3720dc4b54d19884a30b2687c661112533c6001812d0256066c0008a7319e22a3c089891f11b2241c6874d178de622fa68ac6ef0c4d344e181838b06d134462da86590e32189a687cd0b037a0e446848abb08563436176845c99e333c4685c7d3150d342653d8a73112229144768a65117e22f42b6897499e333c417782f105f22a2c682ca93072e0fa43e58aab19eb084c1a04cf186b232d66828976994b0bb422f4003825a04ac0cd80ff196a33c408480031949252e2db8cf480072a3c543821f00ba000c0008a7308160ae4118894b11aa24bc0a583ab074a0db41ca8ab3005a337c5458ceb0659329665a8cf102122a3c5438ca5156634061ca8894994b03fc0cd812b025a32d46788109151e2a1c68082ef043e017453d800114e6337c1b78a8b05e62a4c0a58ca5086a24bc2ac8abb11aa24144488089148a0aec683c8ed14ca22f2680c12b025a32d467881091a0134164768d03948a2242680ca8f150e087c07f802d0056337c6774cf58d861a524bac857011123ae475897499e332d4543821f025a04ac0cd80ff00ba00045398cf5151e044c48e8cdf11aa2a2c497814b05e633c465e4cf5996a2a1c096812b06aa33d467d8ab299ff0e7467ec2ed04a933ee1ce889499f31cb4430809c99ef33a44ed4cf599e22a1a679c83910f533c610f802d00561f2c55582ed199633be5458ced866233ae4b68ce991c6339e523889099cb100403b4ce394fa29d4013865f0b3621e43b8877310f61c5c38d883b107a027403b82d3031a116a670ccc91121337e181838d06d533762ef8cdb91d2278266cc5df142a28d44ef4cd78bbe33561988cd393c233465068972999f296c4ed4ccd98aa25c2665c3970426093a664ca45198f299c5324cc594ea009c1098341110e0c2418387b709420092661ca1714893306391862c997f1a8c4534cbd99622aca65dc667112532e653a8027196f0c3c1868024996b1f4c559822b19672a3c658c393112932be44a839906622a2a656cca3151532ae179833099530ebc653c8ed13113296185836f14fa29d421984310139328e1798ca1805a00ac1984c9f895a13f264ec82f115d326e33488929933198c4494c9793d232565258a6a99270e6444a49b3948626ca648c77f1105323e2d185de991b16d432d86289917197c38c877098cf319c4b64c8987fe117a643c3ff115d25665198958990b0bcc1ed832c942f299c50b4c838b46220a637c54718dd32062da865d0c4d31fe232852f0a1a126c63ec9bd14a6269a63dc7b70f6a154c41e807698f31edc3da8553096131c62c08c7098ef09f44094c758ef2205c3f84c7394ce288a638c2d3013931be2a488ac98db10e421b809c98d71e344454c6990be2312633ca5b148d3196086810b184d318e5a780e71701287651a8a1c98c3036c2ee4c5f83e21ee262ec0d11115316e1978c5981ce2d3a62bc15f0d2931564738a1498a704241ad4c5184560d62627c0e7189b18442ee8c4998922792625c8e312da0cba624c8ed13b130d600881ff1869311e3688076988b0fe441a4c4386220c4c0124c41901a204c153854900ed30fe4828c3d80c6235447c48cf919e004261dc78f0a46204261cc78f0f22009261bc011186b018c4678a5311ed30ce52988ce9863291441bca6712ed20d641b883500ed30be29087270d2530b618283e9079930ae20888bc98531f2c5f94c27845a08bc612c0110112234c52a8904984724140444c219146307e4728a5c983b11f423c880a983716fc2e080249833084c3db4c178c7618fc5de4c1597ba18ec5f94c13982630545e4863b17993056323863517b5304e5e98be10c622fda608c033019205f40b0808b00ed) (q (ReplayFast.packedGroup 6 0x1ed23a1c8e51566000c54780ff15162a7c689842b1576102c46a805d14f600ac014800114e622445228a47149a293c47688e311ce23a453289db137624a445f814103461d0c08981c51a13246c5298934997b157c65e4989860634242058d3a800723544728ab31516000c4c44cd7872e34324c4c02900560df46bf81411122291447689890fa6335c6968a8699af06f43e98cd7150e32941ea83e907622a4a652c3971949347e017802b1a69341618283e90681335e3e98a8705de0be46824a03872e0bb422a4743805e00ac01486ef0e861d0437985e315462a6c2de86270c5a196c25b8d78921b280c470c08911c22432659c40b11b132be1ed83b0995b168466b48e59966239250ac5a90de21a124dbc5bd1aa123966c58a9f11aa000c07f88930cc219745538a9b11ca102c4db89e111d225cc6578a8f0726337c6a18cad152526de53e802f005a00ac01385e30d3a1acc55b88b1115a0f541ff8403080220545458077066a210c2ef8971155621f44738a150f5124be44085de91cb197454d8661154e26dc55d802f005624bc47285e313c223a44b98caf1a3e2a3a657c895195e0e641788a8a936f1984553865d1536198c54b802f005600a449788e50bc627644ed88ed11c629944db88bf0dde1d0c37984e7154612dc2de862c91cb00b4015869d0d662adc45883d507fe0fbc5458a93066a0bcc4b783b111ca2632497c02f005600a40a0892511c6276c2f1869d0d662adc45883d507fe24ba6d5c2f1066136a637788be99c711dc26748d591aa338a6d3c3f51165338e54f8d6b19c62aca6d2c83b00ed368e45d884910f1338e07f8655154e195c54b864f153618bc6714da187fe22c2671ca7d14ea16d43138c8d0afe1c6c04e80270b360b943e5887b155620ec41e8ce3039601da6cfc8551175253e525894e9acf18bc44c4cb9983e229a1a7ca6511da25ac1984003800603fc1a78109151e23546b38cb91565367641c8d9b895a1eca65cccb91b330dc41c28383150e2a2c53e8a751a26109c2148cc50139365e41f887a998b29f401387d10f96331454b8aab07f60ff4221859100ee365641d887a9b2720fc6be4d818856344a6b3c34f196704246594c1f983e25ba6a7cc1f13b9337e20f8d4e99570c2c21a83cc925f363454548d98df222fa46ac62f0c86224c559434f8006066c07f805d000229cc54f834f0696044c48e891f11aa23644978907029a36046558d6714fa29d453d8a7319720e141c18a871516337c11a8d13085610a455d809d0ab2022442b88bd14ca23b44ec8c8f15361f4454b84cb191935e62738a969acf102c6b3837107060da41818a8a9acf000402e819b14e60d2c089891d11aa24bc0a583a50816000c07f8d8d15160c0c69dcd3b06d133163e887cb198932e601580291af132ae6c0800100ba066c539834f0696044c48e88d5125e052c48f88d9120e2a7c07f8a7d14ea29ec317812f0c9e195432b8d6715362a9c54b8abb0b6a3234313857f09921c6c65c809d0556022442a8cab08160da4685c3911a1532ae53e8a750c5e193c54d85b50c4e195c54b8c8d0afe1954553871b013a1bbc6b38abb005a00ac4608a6511da25ac2138d1319562a2a6c8c8bb1b1f331c5024d8d805a00ac0148141066a360e1aa892499f3231c67c88c89b032acc02e819b000229cc1a7834b0226247446a892f029a052c54f80031b02360c6c5c37111293626167809c9b0f23945044d8593c2229c4748a609b0700bc015802902822494471896d13b6328c5458d210cc219745538a9b0d3e178a6c0cab3069e25d631783c98726225a1a7ca9f0006066c07f802b00522a3c1a7834d06a625d455983c91af135fe49488e9149e22426b6c6fd1a671d4465ec56111750f26205814300ba29ec0008a730c9e195432b8d6715362a9c54b8abb082e1044549814b125e235448280890ab216d43178a7d14ea00b40158c8d0c4e1324377871b013a21546998a75004e310c1f483c904ee009407980d892eb00ac0148d6b02822494471896d195d226e1cc889686ab296c4b6434f800603fc015802912ea0d3c1aa889b0282249449488e311d225b45278cbd195f00b40158cae9aa31c3c313489b9ada087c44d8ab30caa195c5538a9704562a1c6bf8d071aa135fe4248d698b360bb443c4d5192d60bb4016802b06621f2c5458ccb1555226e317889b073a35a24bac003028603fc4ba8d5106e20df444a8ab29423296c5084d51805600a40a0892311da25dc1ac82f105f22a2c5498d511a322aea4bac19b01fe18bc09788931566193c54d89751ace2aea4bac62f12e935f6420807692eb16d44ba4d7b873a22626bcc8910282293c6b1ca0d12513546017802b005205044918925125223b447188e912ee29944ed8a4f1ac5325664a88bc92eb017400086270c521bbc25b88bf14d623944bd8a1b06b221fc17c89751aa2052a4baca7b14e625d43e44d6d9ada2aea6bbc4ad0f6d35d642587c89ae712a42f84d718f962aaa6b7c8e5149124b6529892c9adb359c5598d6b8c5e224a6b4c22b150d359e3278655153634445534d65917e15b445e4d63917e0d6444886ef11022acc2ef8c811535358618283cc9aa702240a68d51920a33be52a892e997b22445594003833603fc095812d000633bc0848cbc9a7f0c2c6a94cbd951e06f469f8aa71aa2) (ReplayFast.packedGroup 6 0x168470689d911da27947378e629cf327b4506897c8f27007c01087929cd7279c52d8a389c9f168425f84950c1a31242ed4e47815e02a40478ac500d22a047274c4d8f9e22545848e6b0736313472347558eaa39e273dc87b1072381a73ccb1d1642224c59a86ef0d3a2c1473c8b210c6a02b4054889106e20e0c1c28b0d1612095c1098e069cf318d42d080ad0156291452388ed11c627944ed8a591cde397458880e7161a0e2c22f83d507fe229c59c4123963a2c844498b350c6a048c2d086ef0d3a023c0458737160a37dc4488a45148e23b447189e513b639bc72e8b1101ce39de6c08b0c9bef02b4055837106fa37da6c3cd87149134861ea88a691cb239472e4c4f93ca23b4502874c989b2c340738b0482472c7434e86ef02462c3407f8b210b422c1431b8c4e8247022c5628123189a2cd46908120989b03fc59085a101162b1431a861113ca23b44ec85db0242122c6268309004239dc73c8b19092a2cb41a282130fba2c2273cc0af0152023c56284d509e939de05780a9071a2c243ee8e7589fa2c62626c08b158a0472091c0ff1642022c56280db018e048c6908b350c6a16846264e7380ba2912738c7b3165939be08486109cdb276408488ed13ca1842732ce65065d39ae05780ad10b220a443b4e69892a176a733c84910e939462d085da9c8f2c147238e511cce1bbc44a88c906e2102c3e78b09072a0e6c5888b0d02120bc41988d1b06b5399e7208669163a16845828e470c5e22541b887cf16120e541cd8b11161a042417883310c22399602e896a9ca3023c05780ad011a3942731c393162139861ca836a9cbf0e6c44a4e5d8b42177272dc1bf0ea1396636388b09caf212c45d4e558a4e1a6a729c7931115394643388789c9f12d426a84f69c9b19a47204e4b8df222ea66cccd90f5139266a788a89c8f1f2c59a8e47073a0e6458481fd1619391e3e58895166939160848b049c870be41ad4e418f9a2c6271fc40b0822116c1f78b149c5716ac4674e1d9c3a2c2471587d9166938f62d285a7186d38ee1838309004938d60328a8106820d2418480f89c57387458481fd161a296451c89db03e21e9471a8e2b1642198c71d4e2b8c5e2cc47158b1d0cd238ee3ed8b189c7304fc71bc97714ce248a715c7790b4238ac2ef80db068938d61c78b110fb62c643348663163a2c842d08b310ef218bc2ef8e2b01b60d1c1ea8e2d162a0fd459c8e33902e2292718cac114fa027c06f80e5186d38be115835c9c5b0be44414e2b85de220a714c6630cba2c6424a8b1c89bb184c26e813c91a729544694c3f987e0222713c10906b93896178835a9c3b276c70e4e238ff21fcc299850c9c430e6c12b4e1f81c60cba70ec1f10c5e02b405487cb0f9a1e9412b8b3516320e6c3348663161a2c745908b051a8b039c6a24e1b8dde1a5247bc8f700c538663e58b349c2f02bc0568e15902a21ea709c8a71a562242708cc211491383e3e88b349c1b18bc3318b21160a382e2d08e0981ce1772703c7cb165938161c188909c07122c27b48d18fa22c62467c8d1119d380620583d508b537fe47689e51bfb12fc3064dfb902e228a6fbcdf7162137e61b883d508bd37de215845c9beb039c1974df389ee2c6269cc5bd1a7137c612f82650d0a1a0c0a281490a16141461b49bd94a626f26f7c4790a8a12d26f6c5b70d2934be6f58ce5107e34ba6f5c8b1115e1b846c94de9914e295c4768a65185536562cc8d949bcf034408d4ce5880633926f2c54f0a961eca6f1c5bd0b6a1baa6f0c39106cd376e6ed8ddf8db6210c4564ddb9a3a376a6eec1cb0dba1db26edc8ad115e1b746724dd98aaa01dc36e88469baf15442584dd597e619845ee4dd39ba62ef43308bb89ba7198c3358bda9ba3154425a4dcf815602bc5908b290cc21dc26e4c045009218b45724dc59b8a210c4228dc89b9b1f5454c4dcb9b8a210441f8dc9988e01dc6e3c4031161371645688af0802311a6e1c37f009a05026e0cbe50cba2f5a6dfc7cd0f9e2d826dec5bd0d361a4c31680cf0da60582276c62709da18b26ddc1a9036a116a623c6d3188d288e2be857110f11a064548a5711da288c51b87f10d02220a6dcc85f0b2221e26dbc42b119136d61ff83429b670f5444383429b631c5c3b44d7d830e15546be4daf85da115a6d6c4a10f6d366631a8d4c9aff21ec1638870937728d44dd4d79895a354640a87b29a87104446c4d3b955e205c5554d0b999e291a676c2a300ed29ee0018a82933b23b44f2860c9313228c4b6ccc714ad254642c88c491d3325c30648e7949627a2472cc490c19017653389e4800703fc4728ab3000604245478d9900b92356044841b121228cc4ce405d8006042454788e51566041c46a80ff00ba2aec448842b1a262a2c016802b0052291c5268a4f11c6239c474896d12a224a4198833502820bbc1ea81bd06d20dbc1c8821f150e092416b845a80bb00ac0148891148e293c47188e912da24a40a0805d19da2a2a02ec891148a23b4532805d14f6344c20588d9038a24d44688903131133a62cd8c9e998b1e24445400381fe23544728ab300063314547838319d225b4676cca31526342c66f4cc591ca2acc1c188d50e8700b401582f119d9000e4728ab300062a3c07f8a8b1a2629f453a8429084e02741c58743070a33145434d35842634b63c48d0d904e))) (q (q (ReplayFast.packedGroup 6 0x19a464f4803949627723aac30b11150e3e5258a1286c72c847738b3510060d8c4bf8b2c86c72b14045812319122c841c785bd124e222c3aa862d1bce32dc1858dbd08f20d8c05680ab0f6622ac22f497f8cc63902493cb2102463b9c59a8c890eaa200c3318b191b9e25fc3c589269b9f2c847738b351006198c58c8789124d25fe2de862d0cc62c640458ac5011e01a4771811b1dca249e3e68b2c8eab2c847738b351006198c562808f0eaa322459085bd0246222c493869b1dba0f0c1de80ad0156116a493cb211dce2cd44018663158a023c23f84ce9133292c49348039dce224c59a438f871e3b9c59a8b2100ca01a432e86610dd90e3e1c78b1116722c847738b35191216f4091806700ca1a7431380ff11323bc4586880312fe2c54204897714ba292c4bd8dcf167a3acc20588c89d670bc41ad8ea786e2225a6e7cb1512ee2974525897b16220bc405680ab011a022c45b8411087e0d6c1b8845492ff32240918b210b7a189c3128a81158a310c23b8ea70bed200e34e8c8916720e3c0918b211de22c4458682f10b7a189c07f808d0116019c5408ac5011e01a4582811b06ea033c4018b3d1b9e0d6c4bc897f14b6268452c8a7112ee228c45388bd162a20541ea88491d663b7c75f4dcf811e01a46e748038b7a189c067888b1dc61a6c40188c49de33b9c44d8b349b9f102c2088b151d660f4c44588090d35226609180af0156019403487710dd90e3e7738b3502460e3c39d8dce871f2c847738b35191216f4091806500d21bb432e8c810c4a045c44c806515022b14047838f072a03dc58485f719c6327c3e78b2c9373292c4dc4eef99122c1432a864f16521b0c58e4eed948e296c52c8e159c2a228a775c9a112fd3afe445880b101a148c0f58ebe9dcf2c8473d8ee69dd3121c2934ee79dce048c05780ab0ee2197c4684ee780ca01a477086ec9dcb2a045628025196e31aa771c021019e3952770c7cb0fa22cb458c865b1d913b7e34d880907a13b76045806501ab03540b04edb81ce178a76cc39108bd32de5408ac5196d3b1e181888a991332247634ed7815e02a4562808f09f613f424f84d49dab332445d4e63899e00840118483062a222a644cc89112538fe05680ab081638fc731845c9c3b02bc056887b011a023c41488671c393b4e05780ad109221dc414884b166138fe05680ab1c7d3b1e59a8ec71c0d3b467648b349d9f212445e4ecd88160d9a765c30519893b2664f88d09d8f048c0578c89015601940348ebb0ee21ba2762c2131619327e05780a9193d3b0e23c87b29d7f310c13f4d0b9a16176a75dc8391d153ad62da86249913048c75d873b19122c846e7865f1d6933464f08cd1065d37fe73c835a99133afc59a806900ca3aec33386eb0cd62c645828b1d164a16a4317869d1d862cf43808dff19122c326ffc0e71cba37fc4ec4ec39d763afc59a8b0500d2019433386eb163a18bc091869d1192102c7218b1119122c341ba8ec2991302b405583991911171e00f80230b8d3b0e08480e705e239741ad8ec1906e276275fc06500d23afc73d86ea98cb0d6c6328358920f241c0444ebf9d763af633288d09d77019403486e50dd239ec59a866919e72c6405780ad0f9a33ca75cc839115d39ee05780ad1cf53ade6c7874c9d6b383c58c4a0b941a282a759c02102be3952758c1f10f6d3abe25387b29d5b22242918c3b078e1a6a74bc5a91cdd3a362cf888a9c8b0dc4722835a9c8702b4055842b07261172709c0ad0156117a4bbc3db114d230e40588870799048e0918e971d1a2c8434e88c291db10d446348e380ba2812461cb39015e02b40558e1316223ab447188c308b9238e05680ab06e20e6459a8b0511c6190c08488a711220f54522845b11da102c21289771c862c52756c0af015a3ab4461c8c310f13ab67098b11161a0bc459c80ad0156117422d837107aa229c52b88e311da2cd44bb839d16122c14755c1091c5d238e1b886ef14ae296447688e31d56291c59288910e2618ec5944e13967202b4055842b08ba116c1b8839307aa2cd458286431c253aae2d48eab13e228dc342888302860bc417c8b0d1a322c52755ce1d10b21dfc5984ea991c6296445141239d1a048c047808b0d9a1b5c3984c33802230cc49a4e8d9d1a3a5e74b8b39167a1bbc34e8ea3815e02b47514ea781162b14063811a9d4b25b44534ea390f621e440a88491d43228c74fc96d11753a765968e75815e02a43eb8e749d371d344538e999a52281a74bc123011e022c36686d70e693a560a186849d270c2c1e54e918816231a746c0af015a21ec03280690e321c8c3748839165a38640918e178cba224a3aac483099d048e034806502461d5438c87230dc91d563aa81230dde3a3470b4e8f900a0f4a746c8291d1702bc056887a9c532c24586821304ad385e5988b3d1c2e395a70ec0af015a21e270bc7e1015e02b45328a6911da238c5078e8b166a33cc3bc87e11c2e224c70e8e290f513a2e70380af015a023c046883910ce21d2744c66311313a1e07383309d0b0d64741ca6b1d03292c4bd4a1b9496286a73fc7d3161133ce6798b2c9cfb193c0738cf799ee1772706c8910c9e2c123aac12300d20194376870f0dd5048e3aa81230dde19bc34e8e0d1129078e0338a8103c6085a706cb1d16422ca43188b050cda38341cc8b0c9c1b) (ReplayFast.packedGroup 6 0x32442cf85a917961a4c3778583035a22ec04e886117ad26ae7898ae1163a2a747b98bd30f960bb45e7845b1e3626ac443845b1daa26ac1e78311059a310c3fe8f5a9ee70e746d74f6f8422095a621c7b30f6a310c255821100ed3c4e7898bb7163a2a743e887cd17a62f3c1768873073a36941f684569e270bb47b78f129ee333847254f1385da3db422b839d17a6115c1b8845b0f9624a44398bcf179a209c5e8877f1ee1310e3d987b50942081c6218f1300493cfe1b883771e7d25be525896e9ee32c7454e88151b4a05ec5a483cf0caa096444887f3148e289652d8a249edb0bb44248f6d1edf0fb458e8a9d07d6153c03b4f6d88ae0e745e98849118e3d4e5eb89059092212c3e5887317a2209c5e748f99eae2144044890514aa23e47a9881f103a018a7b5c8910caa2d227b4c4a10911296652c8a469ecf06cc1e64f658b522f227b1c5990edd3d8606e813a9afb22bc6be88b09ebf20ac41680769ebb09d41e54903920602227adc29b05013d6638c88c89eaf1ae47aac3e3114d3d4e45288a307c60f8435b80629ea30af415d83589e9f10647a6c6ff117d3d2e07183e3065d3d260bb832e9e8f22041ae48ff80c6280447f4f458b5218327a1c6a317953d063b3887a8a9f21cc2a788789e7f3c7c5bd4f3d835a117279dc2f102120dd41ae8e790c293ca60e5845a91a7234c00849ab9e52116a157ca4313550ab615782ad06b13ce64e589a994aa26a279bc3ef115d27a652589e90c213cd60f381e507953cce44387890f1a0a041e54f318d46228a797cc971cdd296652d8a5911493cb616483d29e5720543dd49b7936e189c2e081629e533b541e64f2784fa0f2a792c4c90c513c8e32a813e9e4312843d94f1f8426341278ec21f04a93c5e26486249e2b1c8c4664f118b7a222a76ac1a702f6073260dc1c902ba06ea025c391009622545e9404b87220c2c1b38233046a337c0258c1b18732f243218b48983718bc5708b1d153a306c08c8117169202740128655099a2f3438b8624809730e40258bc915c22c741c8830b06ce08d466f8119013a2a741198117004a133460d87cb05da2f3c3c584a114461222025c04b18731f445db404b80962f5c1c8830b06ce08d466f8ae1163a0bb422e8db9035202724f2c5a91795012e1c8830b06ce08cc11a8cdf15c22c7454e8ed51092212c5e882ed18722dec3e88bb71e3a2a7458e8ae106160e4466f8367046a08cc76a884910962f441768c3916f617f444680ff169224a45e6866f0706012a494c59b10f1012e5278a0d1252291453389e51492292c50486f90c2a12dc22e81bd027e1d44025858709f530e61f48c2d08aa0f2c06781af02f609d461c809d1e2a01dc415880a9dab0e443e587d105da2f3c5db8f1716f63c4476a8f1d9c0a2d22788cb1d153a1be47888bcd1e37072c2cd8f199b4a21ea78bc39106160fa467a4f158a2a147c03b802507da3c4e0a983cc9e232c7454e86ef0df21c045e68bcb08b20fb41f580770b321b143b74f0f89561eca620c3d3079605fc6204f0d8c160d726d2c83d1b4926be52989ae9e170be420883b09e1316dc36688b11bda3c1e34982a702fe31bc03b4f05836a06e46404f0394ba282435c88a702e21d32780c1090c82184a77fc2cd05013bf637086df00ed3bd636d86dd00ed3b963188e509d7f0d141a0818901f131e663c8cf9806e1eda636c54f0b3925fe4bf8c6d15a2397c5668c990faa2b724bfcef912fe33e477c8c9912fe3afc43082c5118a1c647724ee79472220a75fc97f1df210bc04e4e63840e1ed26e4c8950736320e6df8bbf0faa2daa636cef9193225fc2fe831719061c8c2de88c9118a37246368861013a10f40da8e629907326477a8c8315e220e477388ae99073be44bf8cf919063bd477c8c9912fe31b44498ee70c5e197445888af0d3a20e45f48bfd175a2f3c5a885a30efe0bcc07389e10bb936260238d88990720a442c8ebf115d27864f08c83141a28fa77dc861086e231a77accfb1de93be63958c689def0b8c43088789deb32646df4ef3806600dc2fb4ef1974a2e8c5d58ba91cd319142d18e689dcf33ec75f886110be25fc773872d013a2b743ea8acc9dcf232422088949d7f25fc46288c70e561cb475f4ee590e621e441f859c9b07360c1974ee385e60bc45c64edf8b6a19742fa4edd8a9a22b275fc42d0802100c221809d14f2364c03b88ad0a9a21da4bfcebb165a25fc4494eb395f20272731ce630c59121634a8697090a149a735c17f0d3138b67168e6b1cdd240e52989029d4711e42934e4197da19a45dd4e3b806606246c94e1d910639ac3064dcf806600dc2fc4dbd8112043c4848a331241327e179832c989b10d41b74c21824a39720eccc8903b21b3458e83631d762cb46108c4d1125308670e81d89427297445441d9991207643618b2906c6048c34e88930cd22c1458c8b3914262cf437c8ea294272ce405780ad1192225443d840b102a30841b8897b0faa2c241ca839b16222c341788c5293bb37ec59849db902a228a0eccb3906c6048c05780ab00ca01a434e8b1d0dda1dc4317866b160a2c642d084bf0f9a2cb405780ad10f621e440a882710922cc43bf889503b2296c4f3861302121f545888395161107664ed8a59144a28e42ed85dd11521fcc4418493091a07641448e30924f2a045628e3a9157)) (q (ReplayFast.packedGroup 6 0x2fc27bccc030fb22dca7bbc1ad03993dd66d28077095e1ee27b9c27d1ebe20327b6cf5f10153c7e04d857b1e37204c52d827e9dcf012402286289daf2d1457c8b429dab15fc26a4e4f97ea1a8c5f54d3f9812205c6014cf983660582580c08f01161cda57ec03519f12be620888be95eb00d401983448e671e44183888a8e5f1ccc04c872e95e316e43c7888a95db06dc08e4ae99cf20d72570cae115cb2b943288657169d2b965de8655168d2b865fb8b550ca62f0a53acac314e92b762db8789094e148c2fc880b14b61a644188c1095b32fcc32a8b5095ab2fcc3518be8958b2d340848b9495872b0c5ed8643169d294e5298ac511452b462fb818b0be12b3618485bb11152b2608b8368958b22941ed8b810d462dfa561c63b0caa2d2a55cca3b0c76009253cc9f30d4628ea53acbf717c218f45aa4315862a0114023836c8c1318241ae4a5583c229520f5c789101a1ed40f58a5494cf07f46424a5394a6228a52dc80b0536204a52ac297042d294e5d586a31751292e3198e4e804b2a840124a41953a290251fca91147d28f655c8a3c94772aa451d4a37956a28da51acabd146928ce5588a32945b2a645164a21951a2882506ca85141928065568a0093f72a244fd49f7952a27da4f9caa513e5290e20f8d3e813b2a0404e49f1950227c24f6ca7f13d9010e0188042807329dc01c499f804e267a029c03100a501560188054809f0284027405181420142027c03b009d014601d8050813b29e404e401d803a027200dc01b0139006600c809c804b2b940124a4195c2009251fcad5004928f657e802494772bb40124a3795f2009251acb01004928ce57a8024945b2b740124a2195a20092506cac900492806578802493f72b3401249f795b200924f9cae9004927c6562802493db2b0c012409381260092048c091004901260248024808f011c01240438086009201cc0390049267e53a8024812b02540124045808a0092031c99f00c500464cf801091eb267c47a4919933e2462044ca010111237650088dc91fb28cc47e48df9466237a46dca3311b5273651989cc9287290c4a148d79486235a4ebca43144126165218984928f290c4a3491f9486247a48aca43122923ce52188f293ab295451649d394aa27ea4dfca55137d255652a8954928b29544a2491394aa244a4afca5312bd2666529899892a7294c4a9491b94a6246a4b2ca4b12c911d652584749217292c48549d194b63b9a487ca5b121d271e52d89f29317296c4c5496394ce258a49fca67127d240653389009343299c4f8429393420a4a484c9a1121126464d08990925726844954941941a2502062ca0d0189271650689f6934b28344f6456f946a15ba2a0ca350a810afe51a82be927728d449d41dd946a0772441ca411105268e51f888292cb28ec4414963946e220a4b0ca3d110516ce4ea85b292bf27442d9495d93ae16ca4a1c9d30b6515be4e3856e8a8327142a04475934611d24a0c9a508e90afe4b282be927f258415f493d92c60afa149c95f052524ee4ae829283bb25040ee490f927a0772485c93f03b924264a181dc920324ec0ee40c5921e0312044c90b011123f6484808880c7240403148fb91f6018a46fc8fd00c5004646f801091bb237400848db91b6004246bc8d7002131de3c88c76984f00fc6134d7d815635f26bac6691dad1d0e3bf8d7485b70ddc3a14111807a0442052c0a505b5070e05181c2838b028c0e240ed805603b2100c02d0401080e0168202822700f4089410f807a043a118c03f0461131602084c4893700bc24d4c7f805e31fa24cc02f09311276017849c809f00a4027458d814e1632028c02900a103ae01580ea9d470e646824def872e3c7a636c0af18d9338e0248ce29baf00dc6eb4dd1806e37426f3c0451bcd135602484d489a3012426844d38092134a267c049099d1676057859c81ef00cc07b40fb806603ea07cc03301f1014e021805280ab010c02a41cd81560732638c04918e1046e022811a823b011408e4121808a048208fc045023d08f6023823c896300dc25840fd806603f211dc047047508fe023823e8473011c11c44b5806e12d2259c0370965087601a821c843300d410c421b806a086a10bc035042d32560558ed4992315147514c43806e37ba524c6431cdd28e6290869292f719c43b4490594b628e4648404b8096107c5c8842517ae2b8458e8421084602742058c43179a164c67d8bd31eda3c6c224839716922dec1788905192a25ec524835b112204243178bc90e2e1dc2482c2ed12093c6e5708b1d00961084211809d05da3c6c58e8a9d0f963c4c6d28bce9edb012c20f8f6b97220df45a44f1b87da072c22f4c43809610945eb840b18860dc41ce8bd3169219544488a49149629ac78d4f53905222ba78dcf1b11793cfe1f78d7d08bd310e025841f172210945eb840b112a2f4c78d88bd14d6292c5248c43179e3cfc7b54f1b97a60bb402584251ea53c662c1857510f13c4e439857710f5310e3e58bd294cb0dd4629404b80962edc3e88cfb17a528a651a8a2894b3296444849ab830e1b92025cf131eda012c5c88b1d153a26ac1ea83e907de0fb41f58b7b17aa01dc5328bd30f960bb42cb8f19179d29961788ae1163a0e747448bc905da165c22e887b107615242aa882b179e2f447198a5d14ae292c5338a3b14ca) (ReplayFast.packedGroup 6 0x3f3e34e88ad116220541ea87a90bb20cca3cbc7971f9d3f5617989d09f9f3e445d58ba5176a2a4c56b8bad16ee2ea45d3869f0c6222fc7e785a314d6333c4e388e71dca3974342849101d203847ea47979f223f645eb8bcf17962f245bd88bf0b521e5a7e1cfc314d53f667c88fd917ba2f945ec8b7d117e168c3cb4fd98b423f645f88be717d22a8c5738b2316ce2dfc45f863103fa29a47da837f16993f662d08fd915562bbc5f98b8318061a7c31882f3117e29ac5348a6f1006239c4b289c71416176c72e860d08de1a0c3a4852f09b203847eb4fd99f923f647edc7cf16b53f667ec88bf17f63ef45b94fd98b421e5e7dd8a68862b1e5c46483149f3326846398df10fe50c567c8831517562e945da8a9315ae2c4c5d68b7717522e9c34f85a30c623f3c66789c70bb639743428683092203a40708fd5134a01745378a05117e22ec3a681970ace0af47cc814a9fab18443bb819b13a2052c17a88d712613f3e5d28bab0c622ea42d1869f16262b5c4f38a0714d2183430887490e9a22fc45d855d032a0af447088fd139e24cc0b3868513ea200c77885db09ae125c2c64167832a02ec0b3814a8c1f05140a389e7140e1d243a681bd0a5a156c0e18d09126a24dc307845908ba26f44818c3d08d60f5416b850f04c624ee40d893a862b0c547bccb5b13571f3c5c1431585e63e444d58bd7179e2f345e48bd5062a18f45a44315979616a47bc83149b7b22b4458840310690c565e585a9153a2c744f38a690c1a184457c84b701fe0c545c849ab85e63e444d58aab15de2cac5f98c0317ba2fa434f85a90c623f3c66789c713a2176c72e86850d0611a407380e1028e14bc7ea8dbd1faf126c4d38783119d3f564d2805d14de281445f8fd388263e726dec60d0c22158c26c8749140a331c45f8af9082636f27e8c91f120d3f3e5348af91f7332c45cc49ab85e63e447dc85a313562dcc7bc8b6916ca18c434f85a313ce281c53486110e9a2be407f81bd16ba0e4c22e836d06d20b0c7e6c30d047126ae4d58fc917b63f2e3248b4a9f9318dc3188b4e9f8f1ddc7e2caf91f27274453449ab8b463e447c98fbd17f62fe45548b291f76279c534860d0c222be425b80ff172e0c561c98369110e2224186830f062a3f1467288b1135611627e2cc6f0912154c2a888ac9f830bcc1988c9f01d203841ea83d711ae22c447d869d1f613ef62d182f30d3e3ef44f38a070c221d243a68a7b032a3f041b9837f1a121a144fa8fc38eee2592684c195028a05240e18d09021d3f063bb80a703fa168c17989651346220c4fa8cdb11d61a143418e5d193e051429680e707ae3efe0e188df12713ef62d18fba9f2707f42d18aa117ca2f8c5908b1f15c62f6c34f8fbb140e29a457c88bf1726105420983931f3a0dfc7c94fbb85e63de27dccf9117e22f9c5b38bd91b1616840fe863116462b9c5518fb514d22be47dbccb117293ed61798ccf06aa27441988c9f0ef61df407480e107ae233c47b8fb38d623ec624b85da9f5f2dbc7d6c7cf17fd1e5e46487969f570e042d48fa785e63e9a7d4c50f11ae27027d3c8911ef2291a7d1c7d916c93e7e5c08f9b96fe1bc45be4f97979a2f2c3788bc89ef31ddc4e8479798263e447bc879717a62acc5fb8b6f15ee2ffc5f68bb118162f845c3869f0b460bcc7cb8a6b14d229bc4018965138e282c7d18e5c9f2f2ec4179869f03fa2ccc57b8b35156a2acc7cf837116aa039c1988cd31cb91e5e7cd8f791f22304c3cb83711f2d3e965638b03169e3e745a64f799ef230323cbcc130f2e2f4c5598ab5166a2fdc5b78af716662ffc5f68bb118162f845c3869f0b460bcc7cf8a6b14d229bc4018965138e282c2ee8fa38ef61df4342874d016a05a407388cf028e3e8649a81c29f3f0bcc2d1869f03fa22fc45d841508263e4c1bf8f9d1412281c40188e712ca271c2ee860d0ef61df434280b50ad630927cec5a30d3e1d243a68cbd11fa24e40e1816702de1a142ee880313e93e4e45f8f9d1412281c4b789c71f26327a7cec8bf0826105417987490e9a32f40de8c2308b226fc1ea8ce5193e14ac4b589a112c61a0c3bd87790a1d1e5e3cb8f9b96be1f645d64f9999de308a3cbcf971f322da45b88b6b16c62d6c5b28b6705e616a434f8f9b0f2e29aa7cdc69f15122c2445d88491f3628243cbc80312ca1e5c2ed4f9b8e921d342c381bd10e211642018d929f330e043ec8b829f2f22445238a45149e333c1aa89c700ba331c50588bf117610542098f9905e6328c7cb8b6916d62d8c5838acb16ca2d9c2d4860d0d3e1a0c30889d10ad6176c2ee846501661df46124f9996f62e045678b0b16fe2df434f85a30c1a17743a686850c2215ac0b780b5024a308c48980ea9f2f22445228cc7117e104c20a88bb149e282c02e8a47138e0bcc3ec8bcf15de2cac5f98bdd17d216a4306869f13a21a0c2b5874908e61fb42968c23137e143a7cac5a90c2135b63a68d6d0d6230fa7c9c3a50d093e467c88f9317ce1c045ed4f938de61be45ec4f9197f62f943788bf09f1f0be41ac4f8d84de203a7c5cbf70d462fb27c4c5750afe13ea620c27d188130564488c150fb22da431d8b649f0f13c443a4f8581ea0ff41a14f838212185276bced716b13e067c08b5d070a2d0a7c0c37d06f62cfa7bfcb9b102e2e627becb690ca22d827bdcbfb0d46)))) (q (q (ReplayFast.packedGroup 6 0xb5a4e6c38118291e5e5238a45149e0d544e3805d198e282c30686111de222fa16bcab5166a0eb460242218b923e441108aa117ca2f8c5b28a9f16422c7c5718bd916fa2f6c0fe82f3075a2f7c3bc8e5714d629bc4b78e8112ca282c2d885af19622e4c208837306b20d6c64f833104460f641eb88d7119e23ec48886a101da0494094874c844317241108bf115462b9c5528b67164a2dfc5f781fd05e60eb45f587791cae29ac4b78e8112ca16ac2d68cb1172a10441b9835906b6327c198822302120f6407688db122d08862d482210c5e0b5c5c48c0f05e60f247e38b9e85af0b5c5c0863d16810b5e31785a905ae18f45ac82f307921e5c5358fcf12c91e5e45f88bb1096273216bc2f317f62aa459483ad17ea1de415fc9d114d2395a110c5a90f2e088420582bf1712303c17982d6857f102c2d48fe317162d6c46c8fc314d629a45368a6f11ce25944e38a0b0c1a184417782ff05f20c045ba8fe50d061d24342852d028a0afa7f2c6a50d420afe07f8b0b159e2c345458a8d075a0e4c5c2889706d62d04334821f020e2de425d84bd11ae241c47d82d910a6098c15f4fe3881616a4179877713a229a445f8fd98f9e2dca7e7c7791fb108862d4822117162e247e18fcf11b229ac47389650c220bbc17c80ff16ea0e4c1b44fcf961a2a342088b7507260eb45c28e5714d6239c4b2861105de03fc1b44fc3961a2a343bc83ad170924f60a48c36844308845b88b090c1f2a24697422185e616a43078fcf0442303c16bcfc311b1088617985a90eee258c4d189d112ca387450289a5138a25e4534898d008224ec3a4874d0c221a1434188bf0aba14b40de819514f605140a4846b1f2e37c41d783d507ae116422d88f706e20e4c16b8903119e2e847a8822112793f3e17985a90b921ddc4b189a313a228144b589a514d224ec30888bf1f9d2476469891d021d3f665a98b05150a0eb2307c1fd05e616a42e4877712c6268c4e889611c3a28144b589a5138a29a4020893b0c2229ec7788fcf127607f417985a90d0a1a0c3a683a50666327c092837106e6183a7e7ca7b03fa0bcc2d486a50d4232c45d083731cde042c64f833101da0f5c48a88fa9de3068449d8041082622ec2b588fd1206245c49c8fcf0d0a1d340a28ef09f9f0bcc35286a111ee0f5c1998c9f01660dfc0764f97957a2cf41d68c08939b10444e68b9a9de30e940e1837f193d27365488b11075924ee05380a30ea11e5e5fd8bf915522ca45c082f3075a2fd43bc89d11c3a29a43cb8af9172d1e5e1c988970cd212fc5de43ad9b7a1b8436f8315906a33944574167862a102c3cb83ad175a2ddc5d58ba5174e18c45d485a30d3e059c66785dd1237039c5a241678eee2ea45d58ba70de22e9431885a30d3e279c503860d0c221d243a681671b6e3b8a0b3c55d174a2ea42d18bab0d3e258c4d189d9138a3bc42ed868509ae125c0b38933139a16321d6c3ad1f2e3f0449d8c1312353e7e7f58b6692373e7c48d8be717b216847f2491b8b46246c3788be116ca2a7c58f8ae31fc53f065f98bdd0de22fa249dcf9f05e635ac49d8bd917b6168c7e0493b85e6102c2d08fcf0de22a8c5738b2316ce2fbc0fe893a9f9f0bcc2058aeb17f22a9c5938b691f7607f44bc877712c6283c4ec896b1f9e176c21584911fb13fae3ec8bec9f4f2c9400e8019003627ca1d6c3ad18263e9c5e78bff15562dac5778bf317062f745f48fbd87020bcc2d0869f1122291c5228a4f199e274402e8fab941618347eb87489f4f304c7d38b6317962f245bd8fab17a53e9e7d38be116ca2a7c58f8ae317b22df45ed838103fa168c7de4fa78b42246c7d38fe996b61f645c34fa78b423e9c7f2caa315ce2c8c5b38bed1fc707f41c08fbd91223ed45234fa785e6168434f8fbd16de1ddc4b189a3140a29144d289c50e9a305470286110d0a0ddc684491b96d22fdc5c083811f4d0eb66b583ad179e2aac5b58aef17e62e0c5ee8be90d3e0bcc2d0891b199e271c4e885dd0bb61a0c23980e10a5e3f94306805d140a1d242ad8fe29fcf126c00889ac9fcb1a7c2ed852f0bba03842398aef1556158c7f1491b8b420bcc34f8b2b15de2aac4f38a070c1a18443a4874d0aba06547f28963134625844ec89c50bba176c34180e701c2118c26c85350936269c48d89bd1206233c087850f044e07cc13081dc9fcb1a7c3a4855d15de2aac2378fd713b226843428683029214b47f1c7830efe3ea27ebc46f0bba176c07084d90a6a3f5a1d6c40b075a2d8c5e58bc916f616a4179877713a225e42158b911fc30dcc62843ad875a2f645be8bdb0b460bcc7e0c69f1f8227647eec77712c53f062ee80e716950eb620585a1075a2a8c5738b2316ce2dfc5f781fd05e624ee3bb89631106283c4ec896b1f9e176c2158491172a0dcc7e082231dd60d621d6c5a11fba3f845ad8777075a274417c8db716e90eb65858acf15161a7c2d089e7140e183430887490e9a15740ca8fe313b2277c66d89a10d0a1a0c0a2814908d614b44d182ff074e0eb446988d71846270447d850f05b207ec49d4fe38bba04945a04fe18d3e16841798fbd0eee268c66d85a10bba3f7e0738b3e9fbb16842058aeb17f22a9c5938b69170207f41798fbb12f2279c3068777134625844418cdb138a31544758fcf0d0610ac2358fd9972e0dcc1ac82231f81) (q (ReplayFast.packedGroup 6 0x282c535896f05e6224c3178663169a2eec1bf80e706620cbc0f981f907b240c447b82bf206f16942d388cea0631ac4804502f9126198c3ed8bba986729ac4019031186640bc2d1869f1c122d4c7f78b50a06b0f247cb8b42a05f2f3c7f78bd0986740bc3318d8b14d6200c817862f14d20bcc8108a6f1416271c4b78ca1206a168c34f89650d0a38243a68787028a05240a38ac71866070a81ac7d5176d40be1798897205e40ce2d182bea06329a4179877713a2168c3ed88930cc62eda817c3931f2e2e42815d02b16e140b66b78e05167d40ae5b386f316c61a7c2d18acb150e2c1c179902b16da40b44ec89a1198e258c3428683117e22ec0a4814708e6104c42485671fd2241c5b5877d11ad40b659f8e098c923822815c2f3057d40a62d888d6a04f0e4c5ba84111f9f08ac7c7460f8c1e059c8138b6b1c2e3f3a813c60f02ce1f4c70b8faca04b1f643ee8bbea0471f4c5f650218f0a407e2d789d0a03b070c3a9422984520894612501b981a40663e98b72a02f2da47cec7d317ed183e7ce81670c1e40565b890138fa6302a808cb5b20171f4c5c3460f8c1e2dbc59a8ab52016403e3ea8bc2a01716d4256865b2015403642288ae8d431a84804500b8be23bf442287bb054622ba7bec7d31ef9183e3e98ee10c1d40262c58748a00f06f422d500583e21ed2801c7b70f660a9410b5001907221c27facde50b393f4e1eb81f906593e7670b816689b30e4c5c7422192ca1a0c34282bf0f0214b42ad81450a1e26f447b41679f22059c3ca822109b22f545f78bf917122bec59b8ab717c62dc460785a10d3e18c41798fab117e2be420a8413173e32c460583811122291c5278ccf141617740738f9c9f5718c42d08a6b14de200c4738fab12c93ef657c8d0999622e7a26cc7951f2213646098d09181a2fec55d8aff16e62f945eb8bf11f7a2e2a684c4d918263e446848bc917c22d9458f8ae317b22df45ed85a30d3e0e044488a47148a293c66789c7198e282c2ee8685117e039c0a38fd29a1313646098f911fde3fd45bd8b5b17022e1c5bf8b850b421a7c72b8a6b14d229bc4738d6f138e282c30888910d0a1d341c2837b1a113fd67c884d91fde3fd417985a9057e2db43e98c049fff0e04448499d933a29127f8cb8510923fa63c4882f101622b44578c6f1fd113667c884d917f62f945eb8bf1171618c434f85a105e63fbc604877f13a2258c4f38a0713b218443a685dd024a2d6248cc98d13ea37c41d744d99f2213645e48bd916fa168c1798fef057e2f7a26cc7951f223fbc7f88b8516f62e045bf85a10c621a7c7fe8a6b14d229bc40188e7138e282c2ee85db0c1a184434186850e921d3405984630a0a051426c8125093603ac48c89ac9ffb2be47fdccb116e93fc67f78f911fe23fd27fccaf91fef32c45cb4ff585e62f2c5f58ff38b420afa7f8c2f31fde3e442d482bf16da3e5c6588b9a9fdf1e2441788ad115e1ecc2a88fe9831a1b9253dcc97117508860b38f91044229ec5c48b71181e3f866588b9f1f2f2be4208837304563fa253dcf9114f62f945f88d6b0b5232c47cb8ba10efe38b45ac4a7b9f2229ec5bf8fe116f93fa67418f8e9fc316a45868a8d075a2e146588b7505f20afa53dcf9105e629ec5f38bdb0b522ca455483ad1de30afc5fa4a7b9ad629ea60bc41118a129ee7c88a7b16ca305c5358e8105e632c45c984111fc129ee53d8b25154a0eb45f58e5714d6286c7784fc388220d6a778cb67111a3bc43a1822b0faa2e5472083c89de32c9444684b7097e2eec7208fc294f70bcc2d48a7b15122c241d68b6d057f1dfc15f4a7b94f61dd4778877f14f53bc641c87b3095a129c26887d51de219a44558fc3895a014c27c4ef197822a6458c83ac94f716a417985c91c3a27444b189a313ce281c534896b138a184445f88bb14f63bc40f8884b10721eec3da84bf095a1e245e0422182ce3e441108bef17f22e246058be316e2303c2d482f3070218ec4488a47148a27446638fc2844308845468b0d1a5d08861108c0d17ca3fa45f84fed895a2f1a7f4c5a905e62dcc1c08bfb0c76224452389d10efe3e5a110c22117c236763e98b64982f2c8455088bb075a30564258bde84433e4460a822115122c241d6877f16d908867c88c150eea08845358d6f1fd22fdc1c088911b3a305a7f4ca6b1ade3fa41c0863b11213fae4a988cf0f0a09a27f4c77f05ad27362dc84a7091108864e689c706aa08847f48aa5164a0eb43bf8bea9fd30e0465188bf0826105445d887d1f862bac5938aa916520eb45fa87850f0e1fb4428868b120e052446b4fc3870222ec43e863b1122291402e8fa38f8e183260ac2f3182a2da45b78b670c7616a470e89d114d21f0445d4c1585e627344e885a917ce2a945928bed0c760e044488a45198e22ec1d6884b17d5273653487d30443305445d41679f221cbc1d08167044230045c18c0317ba2fa417985a9139a29ac4b28aad165a0eb47cfc77f17f927365568b2d11760eb43cbc84b17f9088639783a102ce17247c882211f3e2fbc5fc8b8918162adc5f18b71181e16a431d89cd03fa1e5a7cfcf9f1f462f827cfcfe91f221ddc7e18f9e9fcb10547f1c413187d3f0e17985a912c629147e18c0d139a2dca7e1cfc31f9f1f2c5b74fc7910e0da27e1c2f30b52274453488bb12c629144e68c159096) (ReplayFast.packedGroup 6 0x534498903b1582076459688d7115a40544178b30a06b18bc81a4f979c3622ec535896f05e622c40ec903b0662039c65887cf207e3e5c548503f9b8a2d4281ec93b1f7e1d3281dca6b1d0207f4815c24319623e3c80ecb991522371280ac5a50f0a2592805c79104e620327fcc5a10c21386e5448e1a9fe316844b24e6b85e60f64074832e8527059c1498e6b20293f8e0d6845a9fc3007400c80469f770cbc0b483b09f6b1fcc29987f89f5333bc4aa826907663c2605a814c9e0f1e2441987b89cd739ac5e98ef18fa62d8a735ce6b0d9a22b477887d9107216dc3668dcf165a372a778c5b70d9a373c59a8dca8c1f100c6728c6f0aa61a6430785f89cd71b342db8dcf1c372c246e54b0192de35bc197889101b618bc2fa429382ce0a4c5ea8c0f16021be470b8be296033f845b8429387420a4c59e834f17ad0a4e1498b009abb0adc6a94c11916222b4783869496032a7458e8dca862b36f436886d3062920d641a88ae85270bcc1d085b70d9a22c445682a7069e01a45808edf0526304470d434f8d9a22c445682a70b6e373c784834f105e210c03b817f03121a642fc8c338af63242580c6cd11620f545908b011bda38fc0a188d918660ec21a7c6cd116222b415385b71b9e3c241a7818900ee31bc34c860f819233e21a7c2a70b6e1b346e785f50bf219a42a984b300ee11e47354293854e0f546e7865d1dbe17c444b80db0312154c1b88077065e38fc6ae416782ce183c1498b8b16b62e248058b8116f63bc45bd8b8116fe1a7c2d1834f17063ed47d482f91ff53ed65c08b7f0de6395c7f888ba9f5329ac40189650bb61dd424588390f650d3e34f85a30de62c2c567834f0bba276466789a1198e281c34286831cae22fc45d8749028e159c20983ab0a5a23844b189c30ef6143a778c64916810d3e34f85a30de62b3c545834f05f22dd477888bf07561a141c989f5112e200c33185db092a2de2778c30105fe1a7c2d18a6b14d229bc40189c71416176c34187490922125c24a855b119e3ac64e4858c869f1a7c2d186f316162b3c545834f117e2be445d841508262dd41c988970cc62d045bc80df092a176c4ec89a112c61a0c3bd877d0ace30921a7c69f0b4629ac5348a6f100625944e38a0b0bb61dec3be87790d0a1a0c3a484970292156c7d4429385260d3c80b4cd58f021e0c6124c598fa62da2592c5a31122291c5228ccf138e331c2ed86850d0622fc45d81470a5e159c7f1434f8c1e0a4c5e68be70b462da45fc8bfb05e6059c37a834f164a2fcc5a780e71ad633544b5897312c6336c2ee869d18b21dfc5fa4cd58b460bcc19783d5193a2fd466a85dd13b2374e3bf896299ab0bcc19783d90e0e1c14353867b164e2a9c57582f306620cbc0fc83d5187a32746118bf50826098c42983b5117a30ce4c88a70964b2da41798c33164931665948aa91b792c960fe86f505e6316419846f586fe2d3a1a7cbf905e60d3c5f98b4f01ce3fe4535896f065e0f5464e8ef0869f2da417981fd0dea18bc44b8393169e2e5c073834f15f11bd65948bf916d22aa417982bf17ea36f434e81fd0bfa3eec5348af9172e0e4c44b8dd3169e12540738cd50bb50a4e179860f02ce0a4c55d8aff16762dcc6078bd717e2168c34f8b25181a0e043238891148e293c6678355138e27445058e090bba176c818877501d20384234902b0dea3ed46018eb1193e0f5464e8c090f0e236c4678939203a23da758c48b1d613ed60fe8fb4a05711a434187490a5e156c47b89bd119e1e1c2874b2597ae1a7c2d18b7316762bfc55d82f3164a300c5ac864906fe039c7f78e09205607c44ec89e30dde258c49587751126198c5e3804d027a03fc3db8c790b7e11dc316502b8d3e168c17986491fde38240f981f913b2333c4d08963140e1a143418749028a0524239852d186d2c9617981fd205e2d62149c60f02ce40ac5928292a03b14d480e50398d6a1ac461e503187023f4e1798fd2964b1f4c81543a58fb22f3a149c29317aa2fbc3798b25117e0e945ab4b258d3e168c53588031c122d5a149c293164a1bcc5f688930cc63fa63ea8bba9f4b07cc0fc8e3c98673f744b54b2585e62be445d884918662f2c5528b2517da2e541c98e57112e2fac31786631fd236f45a68bbb17d21a741bf80e703fa12541988ed799a6178a619c8bf18662f4c1d28b54986722ec42488bf0826105417983a11866168c34f8ed7074a40d43178b511f4a3fa45048a0716a625944e387ed0d050e9634f85a305e60dfc0738e0913b2278c4d088eb0d0a0e941974ed783fa3b5c3178663205e3e945a38a09092a200c2ed502f86fe3fba76bc89706e23fbc1e48ed69fdf039c66a8e0898672be416cccb117210a4e5378a0b14d2271c535880305e60e846198bd315662bdc5998bed0b461a7c37989651c121a143418775028a05240a384ff1fde2ffc1498c051fd220bc45788ad1022063414c82cd0dca09fc2a881e10f710a4e2398a69138e29c46f887870a0a14243f388d3119e23dc61183d703f20b641494fef88e61de43be88d3002224dc4e181c30e9e14b42ad850e986729ac61986f317962c8c5738aa312de226440182f311262254317866306e22d345dd80e706620cbc6e181f303f20f643a08e090bc640dc24988f6986730cc5e5902f17d240c47f78beaa0632c8c5738aa314de))) (q (q (ReplayFast.packedGroup 6 0x415e47e8c231266415a816c8031fbe22fc37f88bd056e25bc1798c9f1cd63f4c19781f301ce40b282dc6fd0dfe1acc4bb8a5d1ade416c5b782bb1c35416e33b905b0c8e19245aa505f85e639ac197905d81c2053282dc6b312ee29744b7880305e60f6c68f8ed307022bdc5998c2319de3f7c82bc14d01d20ccc2ee81f320813f7e2d380e10bb93b4e359897714ba200c68f8a611416295c6638d6f12de0bcc1ed8e1b193e39ac7e9832f15ee2ccc0f980e1135525d603f84111da625d47fb4d5b8e12356a474c70911d2367a4bac4130822105433b83db0d6625dc52e8a5714c2200c44c896f194e331c505905716ba3f7c4ba8b5d07262b2c5438b07111a0bcc24789031846241c4c08cef123e0e1c0738e090666178c72e85a720822d9408981d30766053474481c116c21d4c27281389fbf0bcc7ef832ea0af415c1bf841119622d0a82bc6b312ee29845058a57198e29744b788030826104420a82f307b6328464f8e6b1fa60cbc0f980e101ce40b482ac62f20a70f245a1502d96062b1c4d54ed39da62da45b786b30c8e25dc8168a5c9da73e74769904787020dfc5aa45618e9a22ec3a481bd0ac2116422e8903053e24d4204816503853b4e359897714ba35bc4b782f307b60cbc0738e1b16a926ae0b3848f8dfa3b4a0b3c903091e308a03fc16700fe26aa307c6cd115a22c42db860f182126ae5c48b5b13562c345468dc4a05f10447fd448f91ee123c4694fbd85160eca149c6f91ff101fe0b3807f05262fe2797c84b17e90a4e5948aa91b9501fe0b3829300fe2dc46078b57208e302c073837f156e2cdc57d82f30cee3cbc197896b12e6329c6638cdb205e07cc0fc8fbd0dfe1bf48298c2308260ebc15b88bca0a740e470490418b4a169c469502f81ce0bcc1bf8677208e302c797832f12e6358c4b58cc7194e192459b8afb20820ec41d788d9117e22f40cf82b717c61bbc37e85bd184633bc8178dc302762f1407f86630c4d40be0cf81c10e8205342d3902ea09702ec0894f2f81ce0dfc32483d920a641046588b9f20962f8c37c85a11e5e2362825c1fd180207c455b8b3715f60bcc4498663178a412c82a88bd14d6200c4b285df0eea122c3db5055909634b4603504b85e616942d38fa520961ac424989d90bc5414e1bf80e705e60cc44b98cdb12d6331c41b83d707b2192455b8b3715f6410445f88bd0dfe1bf46588b9f06b60d647a881010446240c611890711ae23dc81c848ea08f039c1bf8649156e2cdc57d82f30cee38145238a4506aa331c7358fd3066207cc823504f83ca09fa826c97914d20d6c45f8d1581fe3452825c837194e331c1ac88bf117a3d3c11186fd209541062088d0880ff0a4c03f816692cf1e243da407f80fe259a7f5c5a117c9350619887791a79259e59e8abd1b950ac63ee8bc680ff01fc158904c85770e0c59f42b1856201fc1c0904e856301fc1798677209a414c82786471122291c5268a45149e0d546a08cc7141632847358fd30662038407387d920aa415c158841508260aec37e90411206308c00788ef126a259c47b903903861d4c2c5804f014a08a41244d6d993a2ac46e2836311610aee3238feb038635b2158c2f30c8e224452383550662039c0708fd31cd632845278a0b148a331c5268d41131622f445f86ff0dfa0ac48208903184623bc49a896711ee33bc81c81c3029a1d4c1da858b03ae013c052824885630ac415b82bb04920ed40a687dd126223cc0275059856e30fa827c7cf209d414e33b802d03fa07cc0fc904f0c8e22445238a4506aa331c735905520ae411e8239053117210542098d9f2083191c4488a47199e410282bca771582371457750538c8e22445228cc7117e1bf437f88bd148e0d54735898b199e07cc01682f320a607e4016903910ae308a82aca7f013e37145955053a076412c2d285db20a311a44e8504b91b6235c4998907029a412a827cab5166a37145ff504d96122a245b78dc50f962daa825c2b7076941264818c2311ee40e424b85e2a08f191c4488a4706aa39ac5228cc7199e22ec45e86ff0dfa104c820c903120e308c47b9039091e235c81dc5a701c233da247c5a5091e176a7e8c35b1ea23f440884feb926a24dc48190391da732f43a44e1b8c8e224203fcd8b1c3601fc81d90410df23b4c7f55041a08e41048155047915e22b41ea840103b2327c623896b198e2be4822ccb1152141063e78e1aa07707c40fe903b205740747698dcaa03b20e4556407f9c3601fc37c901d205622f46159040a0871de45ef503f87262d0a815ca6b12de327c1ea88b103b23fae7f58dcaa03b386c0fe901d117a30ac71f903ea03b386c03f86f90dde0bcc534898b1fd6372c0ec8b21116216f41ea8695028638fc1d84feb954232646e64f9781ce2a1203fce1b05e622ec535896f1f2e01fc64f833107aa039c45881d90f9e2d445428dc480ff105445d808300fe01e4535896f1fa639ac1798ca114de282c534898b1d0207f40f9902b11620f5419783b1075e03840c9819b06b63fac3a6862f07922c4480e4feb8d62174c47b8feb12c940ae0fe88bb14d63a040ec902aa07722b40ec903a9f2f386c7cb8411208338fc3e7903f9962407281dc8af115a100462380370f762ab27cbc6771c3622ec5358a69131625bc73582f319423e5c1ea8c9f065e0ec40fe81f301c2) (ReplayFast.packedGroup 6 0x2b4c56d83931abd1d16317841120a504de33b898d14ba29ac834897712d625cc34e873d0e8a358c82d863d20fe1ef401e803b15be2b8c09b80db1dbd41fe0158029000604da82dca83158e1ef2699c4111a6632c45874d33882219dc82d8d33048e1d1e6588ad2848f0f6c179896f065e03747a58c9f03e63f4c6508413082a091c52f8a5714c228a46538cc71416140c45d874720ca23dc1d9895320f2240a3a3c8bb0826105417983db0d6e123c2b7cc2310963ea2281c413082a0bcc1ed86fd1172241c61188d7187a3ea4281881d0f0a1fc2123c3db05e625bc19780dd1e96299c7e98c9f1942104c208841512ee229435b906511ee23fc8378903145e1bf412383b3132229c445d88f91049091e4b78ca11e961adc47b89030dfa254c46f892103e6226482f826912ca23e43f585ab08da22ec0898a6d0ade1d1c123813e9d132e445e48bb707263a22699c96f07b60bcc19784110cee34cc5308a0b158e41fc35c816f0e9a1be45a49053210319745a5507f9a6629845058a57198e329c4b78fd305e63284209841520fe1bf42478cbd0d6e3efc3a8507f87b625bc64f81f305e60cbc7e988fd1846245c7d480ed017241de3bf89649a670f6c4b78c9f03e60bcc1978fd31942104c20a89771eae229435b906511ee30f446f8953126e245c0e180ed000a02e448189650dfa417c1d9898f1322282c5388d32a0bf1fa4134505b8cee263452e8a6b12ee1a74834896b12e601746b1905b20be010401e803b15be04f409f80db0e823b7c30a8ae2a0bf412c4bb86b707b622947ab86771ec21ef2825c02b0052000c09e47bd917619dc6cf8413082a23f461189330f793d862098411082a0bcc37e86f90e8223f46118d8d1266248461e828b076605348258f60a0b72b1c33b906912d629744bb86b70d3a0f6c4528f5714d62634209841520be41dc82d88bb15061ef64bb86b707b622947ab841505e630f414583b3029a030c3de8962a0ef104c20a82f307b61bbc37e8c2316922a0c83b506994ba25dc35b869d07b622947ab8a6b131a104c20a82f31942327c7e9832f20d241940f988f701b62b7c1d989531dbe09a457187e51c952b7656e90758fa62cca56ec3db05e62b7452e896f065e036c5338a611416295c6638ca714be28a46b789b920ea1f4c83d507d895a1eea83dc62f17a62ffc2db85f7095a2b8283cc85104d141d6179889120ea3d2c5aa507591220f6c64f81f305e60cbc7e98ca10cee41e434e86b720e941e657b8413082a0bcc1ed848f120e308c61e8fa9103a395c57b88b916aa037446b87850a061fc256ec2f307b625dc7ab869d0d6e2b9456e896f137235bc19780db20ea18bc3e98bd30b6e17d283acae505e632847e983db065e036c61e8a67082610544488bd315ee2ffc2db8c230bf2122c2568bc30b122d5406e804d20de12e42734ae585e60f6c5998b1b0fb216dc5958ae50c5e19448388b1695cb22445238355065e036c2fc84ad0fba2c5a56ec2f315ca2b7401580291566000c650865520e725cc6b1813c95bb2b94535898d12ee1adc1ed88a51eae104c20a867705e62b7401e800700762bdc32a8891148e293c1aa8d631fa6419409f88ff07661d044ad88bb0fca09a256ecae514d60f6c4bb8f570826105456e86b70d3a229431786550e7a29d45708bd30b7a41d256ec67720d223ac5288a6b131a0f6c452881512ee1adc34e8f570826104420a83a111222f4c55a8b9d0b6e41e445d884911f23014839828510462ffc3c48add11162034186830f012609fa839ca6b0826105483950798826105417983db0dde1bf46119077987a0a2c1d981431bd941a6535898d12ee1adc7ab8413082a0bcc1ed8c9f1fa641940f98c3d11fe0ecc611895b0dfa09a447c88ba95cb25dc35b869d1eae2d545a48ac715061f642db8b5120d218bc8388ae4a0d3104c20a9068a0eb41c45ff882320e730f46cf8c22a0e312b42f8506f993e3f4c836c1f3186d41ae2d680bb0c2141a64488a4706aa3f4c61e8c230dfa416a833c4a70be141961798fd3065e237c05a89330299418e005800f0b65416e5358a09126e416c611503199d640c282fca6b141224cc49688fd126a1bf482dccbd03861d422e7c07f0b9e2fec5b98ff79fee40b61bf8b58a02f065c3a64ff78d6625dc52e896f05e60f6c197897581ce2d622e7c07f12ea173c5b48ff70dea0bcc1ed9017117e316c535501785e60f6c0cf83b1131a316e4b78c5a9fef2da433b8ff70dea2c9c55382f307b6215c81688bc9fef405c5b4867715d62a9c593905b06e63fda82dc2f307b63a9c6b2902d94d629a44b78d29131639ac7e9897707621aec82f892d11ed3a9e17983db11fa240c4998ea712ee229435d86bd11ee32a67e9828b195225aa753c2f314ba295c4b78ca720be0ec22e7c67705e60f6c359897714ba295c4b78ca7198e0ec41d788bd117e0adc37f86fd20b640b431785cf160e2b2c47e89331d4e417a2e7c62f14ba19dc1ed8ea7056e25bc1798c9f1fa60cbc82f81f30b9e24cc4b2895920af1fbc134502d8d6625dc52b8cc7117e1bf437f88bd07b60bcc65383af056e0ec45308a0b14ba25bc40186771a3e3f7c8168b07159623f46118933029a03a419985dd03a64102816c8031fbe22fc37e86ff117a0adc4b7867705e640b41bf8b03158e415a830c0e90665)) (q (ReplayFast.packedGroup 6 0x66c0c980ed1ac6013409f449d8b9e04dc5eb85b716e62fec179807f07b60ac4606849d14ba25bc39fc32f14ce1cfc60149bb9c2e2f9239fc0db17ae1cfc33489408e7f27f42fb449d97ae2dcc2db82b1181a19dc1ed89771eae229435b88150e7e25c44b58973137601746b1849d103e208c6048c030f121ecc4fec4ad128112765eb8b3b15fe2aec61e88fb055e2d643f5862f1b8219a45e3804d1aa612742068cb1174112764fe8c23097a32a430687a108ce12726a9c1a1032e04fa654c589097a139a4fec1a50dee308a3f5c69d0fd625063ea8bc68fd741c43e78c028e7f1a7459d8aff15760bcc64f8fd3065e07cc47f80db12b63b7c2fa85f917ca18bc334848b16b22f1c06e804d20de16ac25d87eb12820ecc4c689b911ce139c39f860c9283067483247eb856a09a482f87eb1282268a158cbd705e60f6c3ec8c03056229744b78d6f065e224406d89598c5e19447f685f685631f646018bd712ee1a7415888eb14a2224437ac62f0ca241c45e342b187b62f5c3ec8c0305e60cbc06d85f9095a0ac209bc5cf0cee01fc09b8b690e8a1bd45938aa715d60bcc1ed895914ba295c4b78ca7198e0cbc1d888bd117e35940b480b510ae067c6a9495985e60f6c4bb88a50a7e32a439e816d02ee0ec4197896f13191d162088b970fa632c45fb473d8d7e237c4fe41378b9e19dc179807f07b604dc3a28b63160e2a1c39e837112b222fc5358a6912de239c694898b12ee3d5c45283b1075e1adc14588fb11be24544a389331b1a2dbc44b862f0cba19a45b28b6120d605340cd84bf0c2936361c18d8c9e47006c4fd4d8d85163c8c076833303a63632791c00b016a0ccc6c6c7a3040525661b886f916ca0aec6918b6e8e7b2a1c58382f307b61fbc39e88bf14d629a44b78d291316327c197897707620ebc14381d3016a1adc47d88ff11be251c4ad893304060534719808304d11cf63f78acb160e0bcc1ed86ff0dfa1cf452e8a5712de329c663832f07620ebc45e80b51ab91cf637c8b650dfa1bfc3f78acb150e2c1c1ed8977114a1adc39e89591122385c5b7495985e6291c52283551316331c64f83af117a0a3c82c474585e60f6c83f874506e20dcc1c0837f12b222fc5358a6914de25bc473898b14160ec41d78d290cee0bcc1ed89771eae229435b828b16aa2b1c829862f210224ec54188fb11be245449990829b07006c51b49598df22d5484088968e8b41fc2db867705e60f6c3f787450e82297452b896f194e331c64f8fd3065e0ec41d788bd117e07cc05a82b70dfe05344998959109609a23a0c7ef05e60f6c4bb88a50d3a1adc6548741117e29ac5348a6f113225bc4c58a0b19420cbc1d880db016a17d4317893b187a23ec83289cb122a02140cd8193210e03b23a0c9770e821cf437c86ef0d3a0bcc1ed8d8d1e46028458f8edf19022c0c06d80ff1b0604fa791c9770e821cf437f83db114a32a435b87ef05e628bc46f8005007a00ec499814d158e0ec409f889913191fbe17983db1f751d1633b82f307b63c8c3a28a5d14ae25bc6b78ca7198e328464f8fd3065e0ec41d788d9117a22fc0f980b5056e1bfc0a68931126624544ac80ed04d21fbc4b28943001240245998ae58caa38123a2c67705e60f6c4bb88a50d3a1adc6548ae50e8a22fc5358a6914de22644b78e811316282c650832f076230f447d80b520ca272c48a80850336064c076835b173a1954843474592ee1d1439e8ab305b70b6c5474f238cee0bcc1ed834b20f6297452b889912de329c6638ca1193e3f4c19783b1075e236445e88bf03e602d415b86ff029a24c44998915123e2564076811304d21fbc4b289430012402405180a11e462cca83dc67705e60f6c4bb88a50d3a1adc6548ae5210a22fc5358a6914de22644b7898b141632841978a67076230f446f80db016a41944e58917010a066c0c980ed210e195483d50878ea204fc026858ca10b25dc1ed873d0e821d146c6cd8d15051d164bb873d0e8a28bc4488af6a0ff3d8483f837305b1420e83580ed029a0ccc0cd81f30c2a184423688d6a0ff0bcc1ed8cb1172241fc7ddcf5714ba295c4b78ca71f7541fe58d8a9b0cee0bcc1ed907f117e29ac534896f1d0234a44c5835b12ee0ec40cd86b720c941fe56f8b1b153619dc8048b48a0b73d5c60f8f4aa0131bf437f82f307b628bc52e8a5712de329c663832f07620ebc45e80dd1ab928be37e86ff05e60f6c4bb88a50d6e32a461e88ff184628bc80488bd14d629a44b7898b20ca0ec2804c2f307b6214c15b83af104a26344b78a6699530bcc6544f618fa62f4a3a2c2f307b6291c5228d2906aa262c66389771eae0ec445f86b70dfe419209bc07f082204dc5ae874519622dba744ca6114161d32699c6b720111d1633b82bb15962a1c5838413082a0bcc1ed8b3f0caa22445238a45149e34a41aa898b198e358c4bb8f57114a327c19786b7051e03747b088df11ee23fc45d893312a628bc47c814d104a0ecc0fb8268826f173c03f81371b161d1256ec0b30b5a18423a2c07f0b9e411c09b456f9096301209bc41115ba34cc317813707922c3a09bcadd1a6618bc2098411082a19dc17983db026e25bc6508c9f1fa60cbc0f980db0e8a3d2c31e86530266037474485b70bea1a744bb8a5f14ae29845148ca7198e282c3de85030e9e22ec65e856e8f7b) (ReplayFast.packedGroup 6 0x15e4267422785e60f6470f4137870222446338e6a82670e04818407f80fe04cc5c58b5b170204dc5bd822716fe1a8c80882d914d629a45378e8114161d02113c13300fe2e2c09b8b7b16162b3c5458b8116b619dc2b0874514d629a45378e811a52262c5128a0b0e821adc35c8cb116ea0be420887eb187a23dc496895316820de41ad8f8f020a04044ac8223044e0ec41da88cf18462284134878510a2141c3f847eb87ba229414583ae8f7b10542098c228e8334a445383d50e822d043de8b7d0c7a1d340de87eb19622dd417c837918a51fae205841108b20e4c5ba47bd8cba225c1b890268e8b04cc03f8b8b026e2dec2b08b811ffa1be470b8b7c8e831bbc37c8b7d0cba320444b80ff06e20e4c5ba873f85f23f0a2b0c1332021156e45f8413082a229c4518749091e0f7429c8c3e88e71f445bc413796162a2c5c08b5b07421acc09b8b7f0de6168c3e98b8705b229ac5348a6f1a52271c5058a53114e1a1434182910a660f7c0a383a700c6237c4b289c3127211cc3f3850f0ab61d243a7864903850b665bf8b810de63ff209bc2b1170e2d6c09b8b4106f23fea158c7d316b5091e2a1859c826f2e043598b0b159e2a2c5ad87d3170e40bc09b8a5d14ae34a44018e81198e236445e88bf1aca2df437f85bd168219246588b7505f20d6c7c7904d1ea2040411186631846241c82088d716f212342ed413797022d6c3e98b87205e1acc5858acf1516229c45183dd07be2d043248137117e29ac53788031d02282c3a687490a7223dc6588b7505f20d6c7c78125044640dc2ee41eb961a006400e801b144104de5c08b5b0fa62e1c5a086490d66229c1ef83dd114640bc5858acf15161bfc37e8cb116ea0be409b88bd14d6200c740835b1f1e0404111822702cd04de5c086f916fa16f437e86ff102a2c2c5678a8b1092215c6118c3d104220745c18b850f1207ac445413380fe04dc0998b73205a2dcc1238bd71ef625dc52e8d6f11ce2fc45fd82b1181a0b645ac8cb11742158431e89ba8ac3385c74b8be485632f5c15888910b6a18ec5f242479fee2fea099c137074201fc44f813306e2091c5b48b0715962d9c35186f30a0625dc20584150822104c52e8a5714c2200c47389a1198e282c2b08b6305762dbc59f88970c5e19743a68b6502563e522b0c6f311760dc42d18e090d0615842b38647120626041c3467b9a5225da123c13306e22254823813284431acc7a14133826e0bcc03f83db02662da45838a8715962d9c35186f30a0625dc20a84110826297452b8a6116ba25bc4738d6f1342331c5058c9f065e22ec1108b6f0726091c5b18897167e18bc32e874d16ca04947ca42478b4603844b2868303aa1272110cb691122195459f4133826e0bcc03f83db02662f9c3a2822112d623ac6538cc714c60ec445f867b12ed08863a28f9d04422f3417983db193e3f4c19781f301b6091c52b8cc7117e0b6670b8f90848f2f9c5938aa715d60bcc1ed83a114a625dc29f869d0d5e23ec76f8f9117b622fc2d48a6b14d225944c583b102921e0446b422197ce0bcc1ed86a912ee316c52e416f948e29144c58cc7076219ec45f4133826e01fc09987ef0a062a8c5738b230fa62fb40b7896b11d6331c5318a2f117d05be2818b2315ce2a8c3f782d90b920bcc1ed83a1193e3f4c0f98b4d201222fc5358a691a52262c52989770e820ec41d7853f0b3e23fc832896512b6020c82f413388221fac09988eb14c625dc3518fb682670b643f584130822105417983db1942327c7e9832f03e6091c35186f312ee297452b8a6111ce26846638a0b02de416c06e873f0ca604cc3de874f014e32f461188d30b5e088239fc6f312761d3439f81250082185470b8ae282df25dc5308a0b14ae331c56390551276123c3a6890302de3e82123c4110b922b9c5918b9520d20e4c5a688970c5e091a3f5c413082a0b6417983db20461a8c4bb8a5d14ae29844b789a1198e282c6508c9f1fa60cbc53381f301b61f4c57b8b3317fe2d5482d80dd0e7e18bc5708a75095a16d42fb473f8de6123c3a48c23187a234c29685af0d05173e32a8b4c85b30bcc1ed82d90a062a8c5738b2317961acc4bb8a57194e331c1d788bd117e359415b86ff1d4d140e35186f312ee25b445f42d98822173c16c841105e60f6c359897714ba295c530896f1342331c5058ca1193e39ac7e9832f03e6038407385030de6168c45d868312ca159c3f684730dea14b482a87488deb143c4e18063157e0042281c0e701c21acc4bb8a611416295c6638ca714be28a452e8803082610545738b230a0640d44d545cf9ec2104c20a82f307b61acc76989770c8e297452b8bed15662bdc599896f1342331c37985a3193e0cbc45d868312ca07cc070849d8ace11cc6124137826e2dcc81685cf026e2f5c2db8b7316762aec5fd867705e601fc1ed849d0fde1bd4606873f12d625cc4758ca71ac6298c1d883af12ee229414586b711be24cc4ac8b590fd618bc3348bc7009a04fc09e81bf1e1125660cd80bb02991cfe37a8c0d05e60f6c39f46f597ae1f64601895911d6298c528897711221a7437a495997ae0f6c3ec8c0305e60cbc06d89fd12ee29746b78959112127f61ed82f3065e036c7e98bd70fb2300c3f78b3b15761a7435b8b010bea17e447d898d0c5e12b448a83b111222f1c83280b5149e))))) (q (q (q (ReplayFast.packedGroup 6 0x12e44b58973194e01746b181731b8604fc07183c90a7e1afc39e89f9051624b44ac83b282e705cc0e28935126e240c4e98709097a3d1435f44b987b622944bb837f05e60cbc11380dd097104de09b8c89026e04cc03f8b25121904de656807f0266048c1ed8413082a0bcc39d837f00a633a463380e71bea2bdc599896b12e623ac02e8d6314c625dc09b869d0d521af45e18bed0c9a370c0de81c50eda24d4377870f12062f8425e8fba99d301fc3e98ce899e31c146cf43c98b520f22674c12300a62f4c674900e826f0f6c03f8977114a1a7440a813688d3331c5998af70f2a18bc26b859b0cbe2f8443885a11092177c4b188bb08d2126c38489a90f792c961ed82f306fe319c6fa8ab315ee2ccc5ff896b11d62c946638a630b3625dc452869d0d761af441187691fca1bbc6cf4cad8fa62d521d2c3a50cca2c9225ccfd316662bdc559853f0e7a41bc7f285a9097223a2644cb510fb22d52486c07f02660e944868b25a04a430c5e1490d921a2c9434e8a5d12ed0e961d28bd2964b0dfc4b78a670fa62ffa486c59b02460f6c3b487730dde072c0e4890d12d623ac6638a6311762294424881510e124363778aa506fe0f6c1798a67065e036c48685f5110a167c2da87390b0615ec7b682bf17f92a9601980370bf51d8e2c98db08c1f18a42bf8ce289b3195c3208be0826f048c2cd84fb0ee621ec43881370b02072417282eb0036085a1e4c7011bf904de43d88710f6a0b942c0878910cd04ce208807f026604dc68441678cce0f2209bc411026e38fc822816685af1ddc55641678806100477a8d93115904de20882f3026e224c33586610c5e102c71f8eb902ce2ab45428aa1153207f465641678cd6059c3b188b482cf3ae46c981cb08b20e4c26c87db173104de0b386670cc22c7454e8bc91b9636f45e5813717a1059e091908f1bd642b2099c2f300fe33c46a083d50266302c1c090b717aa319c5ab413387aa0bcc099816705ae3eb2237cdf512d63f742d087db17c2197c5e142d797a62cd455a8dc521022fb460285a316aa37d46e9896a82cf2cd455a82f30742196416b860f17c22fb409bc5a90e020afa099c3d50c5e0bcc1c08fff0fb2291c1aa832f08de039c5a8862f08de20e41c082f307aa3ffc5238355065e038409b832d03e6328466781330826105420088ad0d3a1b1c6448ef514ee29fc5528b250e0a059a237c3d507020bcc3178fff148e0d5419681f319422914663805d0fb20e848098bcf15de2ab45958b2d0cb2183c5ee8b5117d2430423788baa02742f436b86db0d8e322454e8ce49a83350480950b78cca42da6a0c2f30fa643146a08bd2a18b199436b8bc3116a20e4861c7db17fd1d8e3b1845b05d63bd2860cbcf17d2196483fc70117b933c6179807f20fe1f4c55a8b35181635041ea8ce50db6166441f87690ee61bbc228887716aa21246788df49a832d54073837f166a2ad46e58dbd17da30142d18eb917fe07f46a050bf8b321dca85ec839115942ee175845aa173168c342507fa0fe2ad459a8c0b1a5e2f4a83fc40b00fe1f6485c8bd5163a2a745e7883920fe22d477a82eb08b61d9443d50b980fe42ec3ec8c01167242e285dd08f024634ba85cc05319d242de3ee8bc48ad70bac43b446f8c8616a4308860d08de15ac3de4c678c9e039c7028c67065d42d631a8ff8a167074c1438268a0bb0ccc82e83b2a163075410150af81ce04f2856c3c9172142ae06380f6a14f263453590a6a1531e044b250a7875e1f9445e50a58d3a25da087c5a101c2175408750a394ae268434150a19322298a84fc5df213b336c4d1509b86ea2cfa84cc5a116c524362db86c30be91c36486870ca12f1b744584cad86fe039c24a8caca12b420441781d91159422633388969b7b36f436e9088a1271c6c38b8fe0a12302ac05783630edd34764218d1ca10b42045f58ab11b8942068408789105e00d401b87b88247048c842508f806600dc54e86d70bf5048e05580af02461dca846c5b50be9422e3bc8962a11336f441a84011de9421605580af0ee137766ee8013154a1b1c2de90850d2a07240b05087808200f430950858d8e1c3c3b6508380c6273a830c2f307b24182840cc9d20ff100c6ed507b87aa1162834c5b520e1419607385dea0bf199436185b720e1416e35c905987be229a4fec30d13f941565048f031a6623da610c8e7100630847fc5053851e2292087c10f0c21413623c85450965411e4dd85f89d333a643a750358f1a082c3da4e899d1225da818c8f311f540be3ba87b4a05b168c2ed502789763fb2808c5b50cb617c20edc1db20bd402660f89769beb0dfc6fa4ffd983e0cba7fdc5b50b6e3e427fbc4ad0bed3fb62d5860c9f87338c2fb4fbb8b4218327d0c9a114093e7633490709ec315e42934abf957e1a4a7a4c4ad1e87209c3d94f0991a61ef2769c38105753a9e3598e1b1a5625da70fc7b91b8329544084b018d4a2c026c6cc050ef22ffa6aec7d3167d32a61868c5b8f22222a580c1450d092afe0d9869894a7070c47e893894a3070c3a885370e9928be07f813c88df040c46985ab13a211bc30649fd846e0d9a4ddc17d019203da3a0c741112126ae0be85f88fdf196c31347ed8fa62dc2283c2f30a0d1d16179832f07620ebc070819f1ab91d065278a0b1275158641788b28a0f0f647a442d988fe) (q (ReplayFast.packedGroup 6 0x540098035068a05b41cb888513f61edc88a416d8c5e005c00a80131de6442454e40b38e762af420882f914fe29dc00b8015004e004c1ed9121142628dc3a280b3065e25ac4b78cc7106e329c52e88bd15f235941ad8f5107621fac4bb88a50346240c29f816d11ed02ce1ed841105f229fc53b85d512ee37a452e8a571d02331c653835b15f235941d880b30252066c3008fd08bab18bc00b801500261a742ea8aa514811d161ed841105f229fc53b802714b222445238a451a520d544c58cc712ee1fac45e8af91aca05bc283853f0e8a1cf2509d12107b62af420882f9002e005400988930cc2199c5508a9d141a04240738db0856f027455e8a951522104417c8a7f14ee005c00a80131552284c510850307b627cc74889771bd2297452b896f1d02331c6538f4f1aca0ec41d782b7184633bc890832f06b605a44ac4e91802e005400986b321d216dc5204a13813a2af454a8a9108220be457e8a7f14ee00cc00b8015004e004c01a9103068a0d1c51b837107aa283432a8891148e2914694898b198e20dc453905b0fd60ebc7a78d6506b21adc47b82b3120502765488afd00da00cc00b8015002600d488091231d2228f486d840b084a10b4217827f013a284c546834508820d1a509c013002e005439389f30e562a842d4871d14f215ec54a82f90dde0f6c83b8a331e3e203c3ba881512ca284a83bc2f914fe29dc0139077123144a61bb8ea6a24f119428650dba202231a748c01315223a4400a8017220a44845104e919522440489190db1542004c3778017002a441451082f1224e28dc748859f118e102c216842f013a1c7455c8a0d1bff04246ff8e6ea24f00540098017220a288417890db15421bbc463840b084a10b4217809d0e3a2aa454291258c7a430a748ca91224644047489124a197432c4f95125802a004c00b910514420bc43778afd1116231c3ba842d085e027439587270e3a2a844f98ab90b52220c70e8eeb0f8a0d62891d101118944861ba8a84a223168c888511f8c922a1280bc6fb202d44760868610a227291441b835ca20f237c4ca83e4a203005c00a80131522441c8809113146e025c0188035047e1f4c88dca8905da094288cc4bf1e01445e38f88c8a22b1f645565113885e005c00a801311921bbc38f872d15522a84506863d1cde27bc77581090062005c00a8013006a440c51082f106ea0d7410f822b15120e74129511181ce26e2881cafd006600d48815101a20e4404887c42f1191440600b801500261ca43969100a20f2184883510d806e00d43dd510b92c62912884c64f1419441e42f809ca20b2bf4019803507fe0d1a57acafd06e20ddc57a8a8ca2070e641a2510193e616a455050ff87d20f2a7a6c4151e9943f61c18c66a1f7005c00a80130d3a1b1c4f985a30bb943e631a8e5c8a6f14d429b8e50a1ef05e40ba8e5ca1eb1c4c46450f387b62962878c235084e0db2877cc3d184643b620b8f51117943ae13d880ca1d3005c00a80130d3a1acc6e78a40a1971b342fc4afd802e005400990cb146e221c57e87cb15591e6e694879b114517662ec83308f37333c4e8879b0bb5439e19887a70bc543962c681c10ea54366018803521b1438e554859b09f943860dc81b3079d437e330889a8efb1dec3be88cea1bb29fc53b8027066239ac7d250db918e1cb4395842d013943661768256a0e741cc19850d79346269478050cba1962252732c5a10c6e039c7328e6ea1970054009801721962ab41ce87cf13f543563358892a1a708ac4fd50d1884a2322754cea9140d433e15e8c3ea19b125c2488c36a197221c57e50c992c6295a863c6310b4239bc6248e08a18b15ec34c4dcd9b9a27ea861ca81002e0054009810906b625f44d28e6f1ff216a4520834f13e54306267862ca16f0e14448508d8cb24232856c833106201da840c07300e2211a240c4810ae61352837c4c109863092832c405080e01da676c8af115a1ed40c68ceca08b184c812c9d113cd404e2d1869f1c113ffe2d0863720c93f4e4b28a5d11493ef641388709f5b168431b80e719a2177a7d4c59b09f53db623b84d49e37166c3b94f098c7a1bdc7c14e3f93a225e26dec6371c1536c61ad8c4b989625e26a3c3cd05320f4a6a0c2b303ae099a684cd6107a20b2c7ad4ce990fe0cb2656c435079532262978498986b2ca400d801914752c960fb8c3494c70f8441188a493f31df417a89d089cf010461e84e693a720dc4b1835b06b21e040808105184d26e61ed86a9121b0cbc66985dc8d7f06bc08d44e78ad2069461144bb86b60ae41ae44b98b5612ec309447581ba0bdc197446f8bea17dc0c68d46874b221c78d41738952404209bc69d0dde1da2099c13300fe04dc0b98c890fa62ffc1ed82f308de0e920b9c7d302e62d52234c01b003a01120b9cb33156618bc1ed841505e61cec1bf817301ce37d44b5897311d6329c66d8d6314c625dc45286a90d761af440a8469178601346e1813d038a24d449b892d187a25647de417386fe2ccc57b8ab30c5e0f6c209841505e61cec5e986650cb22f0c5f0804d02e6297452b896f1372239c6538cc7190a3f4c197822703e6036c06e83c917da16dc36185f9091612e42738cbd0f7a3f947d488d30a5a16ac3c28474897312ec25e8f0882e701341bf8b3315ee2acc1ed8413082a0bcc4bb88a50a7e) (ReplayFast.packedGroup 6 0x25ac19881fd07cd00de2d186371c161c04736403380be004c00a8017004e28f40188ab5013a2af45488893155200540098017006600943318994806718bc1f788b10d3a00540098017006a3a8c5108a850df20bc457e8017002a004c1ba8109127e29042a089f30b5218444f389ef1dd60d6c4e382ac804f0054009801700622ad40138a41002a004c00b889f197600cc3348994806701ac01b803300de17dc55285b70dd1009e013858b154218dc542458b802e004c00a89df145a2834324858b1551277e3268a84804f00c455a802713be2aa2509c13d1c6e0d724efd0d5002e0054009899599f63732280c22b00db12fc79d4027802a004c00b803500be00c455a8ea3144228340738a9106ea140455685c9113e027455e806b00de1cec35986ed127e00940368027193228b2036c09d157a2bf400b801500de004c37786f313e616f43498cc50d2a149c35f85790c59009e35980150026005c01a8ea314420bc457e8a7f14ee009c4ca8cc7106e3d3c45d88bf1ea22124205806d1412281c4018d290bba23e42cf8cc5146501b626b85c900da005c01a87490b0e21e463c8895089a0b9479949958d6600dc01a8a571e56228a49fc6f9218d1406018850115691d167fe88a48a031f3c280403180be2bf4019803500622a341f483468063005c00a8013006217ce3e989fa89cb214448143e7a03a22ba0cdc41906b6068c45f40319522066c272805f07ce2a6400b80150026283432b82ed00621f5c556403186ee2244522883705e22bf40368031002a00d4886882704a2205410f8a5906b20f5420583cb05920a02082c419020a0d6a2eac8911ce6184a1f3c69d06ee0bc401b80330062005c00a8013006a0bb4128821f141a0f9c522883706ba0424012858b155229e435985bd1482196c2f9458b806e00c42cd865f09f913960cd809d157a2a440188017002a004c01a82ed09ca2aa43e88a2d04a224a4168823e89cb139432a8a8489cb0ddc1788a7f14ee009c4488a47148a293c6948cc7106e282c45388a31eae3d3c24783e1102a4434556882121dd0f9e01b803111222b9431790e283372a441bb82f100be0e8404e8abd002e00540098a3d07de2834176858b153a193c07385d511621a743638aa915ca319c67b8a47148a293c6678355198e358c50585e306623d3c247828d0336264c4e483e700c205c43a9814109ca16322eaca9d01ce193c2ea46019346220c66d88eb0bbe1e9419845d5953a004c00b801513e6168c035806f116222bc37290fb105220e44ec8ab121162ab22c5c017002a004c2a088b113e61a7436b8aa90caa2b943798a45149e331c50588bf0e9a102c8034541806e00cc366849d8b6e17e21a7c6f3117e0ab6342840b02860f320cdc83714fe29dc0139037120607440e98417055a3d4449f40b387ce237c4ca405f9522027454a80b300be066c54242b78c6a22420cdc017002a004c51b8a3d157a104417c837d056e29040cd8aa9211e1b5c32c8dcf1542167c2db810913e60d6c380897d134a292215bcabd0026005400b8a3d146e0df420882f9006e00d43278cb506b20adc55688390f750ade0188035043e1f6488d419b957a1cec01b8033002e0054009910514422b945228cc715f21bcc7fd90ca80bf004c00a8017016628f454a809d157a2a448828a2103362aa402f8a8506ea0adc012834f148219742da8ef2869f0dd4379841105f229fc53b80270d3e168c7048fef13b2331c41b89a112c623041ad868303aa3d4408281010939017e5488013002a005c0598a3d220a28848908013002a005c0598a3d1522027455e819b150227cc1a78a9d220a288454a85411f2e017a2a0c0150026005c0598a3d220a2a4404e8abd03362a5444b839d00fd0ade54a841105f21be4892405f95522af4542911f002a004c00b9105144227cc20882f915fa017c19783d5116222bc34e8815056e38244ec883712c60d6c3ba81091e22009215bc2f9065e0f5c1988e6b002e005400985a1004a198c54c82b712f2333c2f1849321ba140667d8a88856f169c2d282f914fe29dc013835b06b204140e89041206e236c46e88f71266256c249858b12b2178c4ec89df194e15041da82b321661404611405fa23e00540098017220a28844f9841105f22bf453f8a77004e25c44b589731452331c41b8ca719b60d6c1ac81050212040401286630b7a2a64445877512c6169402f83d507ae0f6445888af0d3a20542f18493092a23ec556902b11ae35b40eb87f280bf169453f8a77004e0ec41d781d70566410446d88dd184624cc4ad86fd12b2230402f9078833700540098017220a288454a841105f244840b6819b0baa198415b8aa1141a27cc08480e71cb20d6c1ea8c4a8bab00540098017220a288489082d713a225e41ac8897073a434a16bc0150026005c3bf8a33212a0b5a15bca9508220be400b8015002618bc3308aa1141a1c04861419b82da005c00a80130b42168c01289f30cc21c3c6ee416d802e00540098a410cce423a059ca95013a2a4415b80b3151a05b48818ab482db2a4404e80b3151a2af457a841105f229fc53b816d1122291c5228d6f1a52262c6638837117a2be46b2835b06b23d440d1808912b60be420887eb15fa00cc00b8015002600d41a28347072e0f544fd88a5075e088c853826882db2bf401b8033002e))) (q (q (ReplayFast.packedGroup 6 0x2cd4443888500d217d458289dd06e20e0c1c28b0d16120d141098cc3965a12d473a49dd960a187405580af00ce1dac59488850bea2c743598d75166a191c046808b011e01a44ee8b210b420adc5238ccf0bb6330c74e87891cfe149c8804e9d80ce122c6ba8e9d1669330e24580af01521e2c2418b2d09ea125458c49dd9aea2cd430e80ab015e019c3b58b29110a17d458e864719ce187403388850c4a120c3138b05015602bc3b58b290bea2c743598d75166a191c046808b011e333c69489dd13e2033c34a8fa70b4639fc45185db0f422cb24eec78d0f222774596406780ce2c12598ccc31121019e76a8d75166a02b40548e290116023404788850c3a01a476a87890f16149c3498fa722122c842d48d75166a1e344f8806705022cc43178887112239fc5238b1d120a44342fc80c901e607ac17882f316222c5420f83d2a21b35d459a84ad11a14426045808d011e221430e80691daa1e243c585270d263e9c6ba8b350f1a27c403382810c5e221c5829109112239fc5238b1d1a52196432d8b29099e1a8c31688a7018e033c1ea85f907a21ebc58a834712ee07aa884cd75166a02b40548e2986e20e0c1c28e289cff168c3548d75166a221c4488cf7148e036c0738d29161a12f41ea8347042639fa882c88707220da276acb2d1c1f35d470c461d9aea2cd47458e0f1632381c05780a90f161eac27b84fd0c3a3b52707cd751c1d420e841858ca207272c2c64ebb811a022c04786b30d522ca43898fa69c9b04c43a64e478d52228a6bac0af015a21e47238b2d0f123aec59c808d011e35d44334e47912639343ca8893015e02a403484b50f9a2c643318e47090613da25ac47d096944063498fa6a1f7057c34c509188fa12ca748c47d1d213ba633081229c8b2c8438c90909c872744709c97918a535d66ba8c93161935d644f80ad0156019c03283171aea2c847218e1308ba10942044e4399322c641ce87d5161135d67218b1121f60764442808d0116023c03485fd1c8a16842d48b1d1f4e35d458c8b05097e190479d86ef12a23ba434950fb815a02a410f822b161243a61ce82549c8b390c58882f10eea391446488c710b22c14598890521d21bbc877c9e71cdd43a631781230c7a2ca2722ce4316220bc418b889f015a02ac033806508161094204845f13a225e47224f938b523e4c53b4c5d81a63172871c0af0152023c3e88b1921bb13ec7b684fc906320c4252880b0b02122286dc41f21b205f461650d987160d0a869c2ed10e518264408608802b00541b550cb804203e2862c27d1021429e1a283410312429a861c3f107e601da856c3070f1a0d141a087b50f6e06242a990a7854e01da84ac311062628fa849c399207e36f45ba508f938a29ba83cc5b520f1422e3c687b8a0f319742f850778aaa063403b50298b5e40a2836c3f90dba3bd46c983f7115d0fe645888ad07f2364a832c59b0cca1da2815d02b08b2071c03b502b85d6115a699cd330e921d342c48171187d4076396910ea0132c4400d8019003a28fa803c2ed10f53fee0318a3110493fb62db90c51bd92836582801b003a00645064fe191120d9c1b581b50239120627e848109f13f3e06680fa9f5b3f3c5d34f97868a033475f4f7588c63fb2009c01320c93dce009909288d3004c2344d1d802634727afc013215920d60098834875b004c1d64ced802633b2237c01308dd30460098c10862b004c18a4f3f80263f82795c0131ee93c7e0098f729883004c62040938026024a048c013012101160098044812b004c04a40478026011a773c0131dcd012600980489afb004c6be4f1180263cfa77ec0131df936960098da49deb004c77a4ef380263d7a75fc0131d7d37ae0098dea9bb3004c6ec4d938026364a697c0131a5d37160098dc49bb7004c6ed4ce5802633926e5c0131b95311e0098c4698f7004c63d4077802601da622c01318893a8e0c68181079d3a462a984b29ce71c0445d4e6d8a8a149272cc6d7115938de14b827e9bd30ffc0c388b09bbb21044574dcf8306116a6e6c187039936c637c8748964b125c2488b2483f7184c2b4861083eb07ec0fa8c369adb004c023804505de0bc41798a3f189a27da668c1f705ea0cc257ec42b15eb0e441b64abd821204ea00ac01506d12ad608c8368956310ac7ac4aada0123212554c1af02392a96434876e954312fc54ec5a90de2183254cc3e301c60cd254ac7091b3d0ab611c82d105592a262d48a889523212c45e4a8d8b021352544c7010c212a1626a84f6950321244064a7f8cd6227253cc0ff08160da253bc701117d28862d486f10c21277e2d0861283331a4c2c1880a832f1c9c4664027832e066445f401781ce0f9a00ac2cf0471004e0098ab51962009a009c017002a004c2f98027072243624cac42b118d24fe17e85a713a1157e3a9855f0b19162e2468c368a831a743b444dd8c6e39ba25ec6a9114d0f9e2d186a90bb90b5e3598976855b0b2440641f984f6204a0b6c1f920d9027638484bd0c1901be24888d680d722fc6b2870c80bf1bc45244035859a0f4a019c5a10c6e039c7d6832f12d625cc02e8d6309b900c6073863719a2382a013ca91002e00540098035013a2af402f8031156a3a8c51082f1004e28f41f788b10d3a00cc890816d1cb227cc50685a301ce00dc0128661112e0b5c1ce896313f6) (ReplayFast.packedGroup 6 0x22e1818ebf18ce007c00a40659672022c0328b348117324c04540679c0e392a032c08b0152019458e809f16521acc70c8b2d00ce191c0468a5d100635bc706808f01b6178c24587b7067e35d2047c3711c322cb41a2821316120e14582408b8116200c52e808d80ca2c7404f8e0b1651022e047808d011607ac0548065163a027c59486b300ce2c147468e0883c7191c3598e0e815302a459a8b0500ca2c7404f8b290c8e1acc0f18b0d06062c441be8e0e83c7019458e809f1652191c35983831c1d07661ed874481530bbc0328b1d013e2ca4359808d0116023c054831306120c3c58a81eb16220f6c4548a5d12de2c14056c0e706ea0cba054cc930152027c5948065163a1acc70c8b2d00ce0234045808f03d6078c582864901ce1edc2458ed700ce02a40f18e19165a2c245828065163a023c046808b03d61edc1778df507b62c5418889f109421f5458c40a980ca2c7404f8b290d6602b4054808d0116023c59e81eb073a095c0f888a314ba25bc58282ef01ce3a1c199837507b62c441858b1480cb38645968927166a076403288ab1b4617e42fa808d00ce02b4054888b0bca37dc11f90e89bef386459680ad0152081c0f382509b4716e42dd89f1073a37da032c927166a22ac59e806700ca03dc2dd80cb11152cf670c8b2d015a02a47104927813e2ca4046808b00ca023c49381eb160a19547028eed148e29146948cc71e623e9c76280f71376032c4528ee907aa2c546d183cd0dde102c21288bf16793b1604f8e19165a023c046808b124e07ac5828eed165219547028a471a523cc47d385b70bf212b444685f51dc219ca60cc6fd1b3d249e70c8b2d1d92027c5948b050caa30644938e19165a22ac1098ec50bda0d141a3837107aa2962762ce19165a22ac10980670f6d306670c8b2d094e22ac0338c191c322cb425385b91d8a17e4010806501ed3b1670c8b2d094e22ac03387b7160a3b14776c09f16523bb452e8d6f15c93bb634e88a29c43084c7104ee987b62292455cb091c322cb43e987d5166a22ac58c4ed58c1239ba768c63b14413b3e0f082189d7b09f44064cc18b7a330275dc23306cd3a762618f089cff216473dc425118d39de00f81df1d7d38c6178835c9c3338c470c4a6585e22992738c02101ed38c644a839d0f9e2c22708cea51179382e35988a29c0714fc29c8752852718c41494df994d6239c7fc4df7815a02a412b81df04a932de41488ac8bcb019c2f284a7196e222a6d1c15f1bd9048e00f8160813f027c58e81230cce3af459a4cc3917e29f60d086108c3b1af445343638d76124c2ed40af86d23f341b640ab8d06228c27f8e10813f330c59e8b0506c618dc04f80ab166a37dc44840ab99862cf409183630b422c1431b861d167202bc05581d90cd61dbc58c86ef1d7629f44f38dfc94fb168431b8067199e34a42ed88a30916125440a8e70813f02bc0558da30dde1dbc0ec861d1672330c59e8a471a52368c37780af01561dbc34e8db716220d8c2d08ccf160a18dc2ed8a4500ba382c5868df90c26118c2ee80e5024617f42e4809f14fa19c426b88a7114614f414880631c6226b417d879b8f36126a6fcc0ff021236045884da3948a01745238ccf19862cf41b185a1160a18dc05780ab1cde184458880ff1bf21dbc34e8da29bf3333c6618b3d160a0d8c31b861d16723aec6d1ce0b1ced330e05780ad015637e43b786ef1b460d8c05780ab1bf21dbc37781230b422c1431b8a6b1006239c6b786110c1a12dc701866b1985380e2d08b050c6e17f42e480af01522cd43388891024e380c2ef4df98c3a2ce41b18b050c6e02b4055869d03b22cd473d8a6b14d235bc69488911bf2229a73dc1d90c3a2ce473d85c902460d8c2fe8671166a2c1431b80ad015622441b8845d1252102c7674e7b8d3a02bc0568eec9ceb07941e94e458b86222a71ac417117938a6083870b0c21356e02e8cc71ab5315e2e28c569c2b08341a34b2190ae22f21b1cb2106c63ba459a4e11902a202a703ca6b14d2200c69485db1aa3228c2458d509583353c1f343639c0e2c142e48e111aea193c1b18b210c3a2ce456080af0156027c046808b14fa023c091876f1c8a197c377870f167a2c647d386a90b46224467b8a47148a03946678d29138e331c2ed84bd114642e434188bb117e124c148819d0ace433a708ce1106c62c8430e8b39015e02b4055808d0116023c1ea876f1c8a1bbc3878b3d1f4e12f452b8cc71cce22ea708cb05102a38441ea864f0c3a2ce405680a91c522962708c815160a193c1b18b210c3a2ce42e480af01560234045808f1aea1dbc3878fa70d52383e70888909be722242e080f9068d35d6582837107060e145868b09042638d2679c5230d251876679861c88f711ec4454cf3824619ac6794cc39bfa2c62633c345018e3afa497c38318ce039c49749dd837e1d32468c483099d019e0338b391aea187673d8b3480cf35d459a80af0152023c033869d06c617f4777861d163a3b543c584d511a229744018e5109161f446f948d180ce1a7405780ad1c2918766ba8b3511a2019c1b185fd011e383c596878b09aa02bc05484ad09ed01a60af83d080cf019c6ba8b3500d22c747038d751da101a64ee80670c3a35d459a888500d21e2c3c689f1018e189c871406980ce17246ba8b3500d2330a4eec0671aea)) (q (ReplayFast.packedGroup 6 0x28d600d8a34a3c7152c2a8877285c30b84213845c9bbb10146ee4ed593ce25e476a51e18b6e3fb46488698a3bf17e42f880db0c5e33ac19751dd9ca2176c2d18bd8a3b716a4378863b0c1947661808962a3af081c63c51d5841e0d2249ec1451279474e396872b165947460d9830b07a63d9c14c8280a1430f6c77490a10761473e496814aa39b218446351cb8cb6450a8e4c5f715a203da8e3c64f0c962d1a8e2c41f0799470e1628876a383060c0e651bf89fe122251ac019003a28d28dec1170b8218b28ddc429166a0c0c1c5842720de0daa8dcc58710f146de4a388faa36b007400c801b004946ce1fe81cca36323bc028446990c2217c23451af80a613ea8d6c303071a3f5a8d5c077095e17c28d4cd291e61469e265862aa34b10d446651498e2a45226c8cd910e9d02ce8638e871c1e1acc35a86b103fe02ca8d1c5a11c394686407880b03da09fa272c85309c9467e3278e04a33b1aa4344519b87fa0fec03b51999dbe41e40c4855300ed46568ca8694a32f16dc6f691958d26055c28d8076a327197475a4f5d87ee3d727f0cfe10466011a8c5cdeb231622bc45686df0025464644285b90b7612b401282070f6d463e36c8ef2a31b08141a0518b907e004a8c4c39d1f5b2e4c7d68b64a30f12bc8c2c20d0f7105be5238d2907b60bcc0b78976a30708343da5181a302218442f801b222f10bc88b427984f2006a8c0c8c5118e06e438e842d003545fe1f683eb00ed45f61788904a2f7141461f517987ee3bf28bbc5b50b7616e401288850fa21f4c3e58bb916ca2f746bbc2071aed45d620f8366a0571f2c3e98b6a80cb0194815507780ca41da853c065214d41b6032906c87f301941fc50ad80ca42b2009c06500253dce0328f7288d301942344d1d80ca3472842c06521093d7e0328f5e906b019441a43ad80ca0eb2676c06519d911be032846e982301946084f2b80ca3caa78fc0651e3d31060328c408037019400d401980ca006200ec06500393c460328f109dfb019477e4da580ca369277ac0651de93bce0328ef29c77019471d4deb80ca37aa6ecc0651bb1364e0328d929a5f01946974dc580ca37126edc0651bb533960328ce49b9701946e54c4780ca311a63dc06518f5014e032805280ab019402a4c7180ca31c203bc06500ed31160328c44a2e70a44883510b8b42442c15b51718b4a169c613516f80ca1b3c3658076a2db0a8c10e4d8380ca00746c14eb380ca1c9c3948eb2a2d701941098d490f6e154c853516984562e5a8b3c0650e323d64462843918e2189431585c10235430e03290c2a2cb0a9c15283489bf71acc6fd4f2380ca00747915163a2c2189c2da85c101f14586063811a9ecf06e47b3515f8bea17e433284b2a2bb019436a86d900ed456e31c8dfca2b31b2c34c51579022202c166827ea2ab1f4c5af515380ca006c00c801d13ed4546405880f0f220b2c13f431580ca0c5229bca6b14121be472586b31e9e2a5442b87491e06229c4518c230a6e0a4461e514f80ca20e47878ceca29b019425690710f661edc5688555054a01da8a5c0230a3e0a028a4c0650a3601dc36481510d29451e010811ca16f06bc85b514582ae0f428a1c4cb0c4945061be8b74a27f1f2c5c1513d885e10b40f5513b80ca21cc43882eb0b323bd467288b4a27306d406c50838d661be452586310b4229ac5348a6f1006239c6948a0b1ca2397430688a3114e36c424b81750986208c8414ea990f221cc2c388151d521d22123c571048d44de5348c2aa26b104417c8360a26701fc5bb513180ca1d7c0e58ef310ed44be11a8de0a25b03040a5512b84b21fca892c66305b1448e3308624a243104488fc9d114d2230274fce9f1bf5446e15183caa22b2e2c888c84b170944363e68b78a21301942cd866b113a1da41ce805309fa13ec23b8dd0a2032ddc17c8b74a1e3151c29350e98b42438e86488a2a19f2eb40fe8b5ea18b01c437650b7819e0582837c065003211a2110c221179a1aa45f3504f8aa21bb27ebc23506cd3f361ca83d303ca08e2632c5a10c62387444184c309823bac6324fa588763bba79fc72b1e13218c4624eef90ca231a625cc4b18a53bb63e68bc49dc3019400d801d003228f276bc7cf16e13b2624584f89d8b2f7475fc7cf16c93a461688b2c9d1b04643134b2d80ca2cb2745c87d1fad04ce18b81329373168c4dc4e21862e3882418c78f106137ce2da8df29c1f0bc47074ac9861e2b22373c06502fa01da371c6e300e61b9a087c0e7021d04ce1208132925f193c49741f5805a07d2592c02d16493996020906e93730bcc4dc4c218c6e308271bc02d1f49388645b807e845300fc11448318a2220c270cc2f32221383e1ba8e6494a7028c5294e0d8c8642da6fbc7912189368e1c890f0991311946444cad861632b20edc28b03b527363c589cc9b130b248274d758f563a4259ec1e11c6d1afe06786be967313e42b984fc9553033c5544b3580ca3622596c01b1e7d2ca65ea8c0f05262f8a58ec2170f7124ae49589e280cf1acc0334b1983e22c5624587ba962312b42fc4b0d917e102c6894b0985f20d72582c38b08560d9a4f8c2f91209249e2088f8e91571acc7724745803e083475f45e58622222a032c0651d1502a62da888a813f1bcc3518748811f0c2c21a8366811b007c07b40659c322cb440a883900c9) (ReplayFast.packedGroup 6 0x229a99ec565224d3ed67da846b098a143499dc9bf136118162b4860508da131299cc3ef11694cde2cd865f0ed14cd66a087f8a6671b0c83253138616107c98951c7a38e2d2432b8bb6a66346ec1b4456190962eba009c013042a311c2b04013854620bc3c4820d0026146c8ab448581321c54242532f945229b262fc3551a523ba4642881518bd411e98f916f208d4cb65bd837717214c662db80f526314cae4c68a6b075e22f4540c25915014ca61ed82f3075d4c9e1c0838516814c9638588c0a6472d7c1bd8b8ca32b45fc8e24801a32a1a5c444880107a14c861f5829b0795471618591c4a63f45bc6f653098faa2d6a90cd30924314c763938c68a63700741e1851d0d35498642f88769aab331c6aa8a9124c101a618980689313262445e5319a2de17e298bc5c30d2a1a4c0ab851700ed4c560af8c571a8e0f3434d916f24b606342a386eca62709641e552ff94aa4bfc10b4d838032360a84ac30b212943ae42e90eaa4b71b1492d511ba236085a860c01d20de4302988c52110b6202a987c9bb07a54b9621092e4a61b0f8445353038ce617c28ded1bd26054c2e6a3916e920307cc17a822512014c2628e8094a60f147400e50c580ea4312982c78b0f1a024c7995303a5fa18b2980cd6107a20b2c1404a378ad601da2f9c5f3146d4bfe15183cea5fb1e2c3c68044a5f7170c00e815d0d3542ee85d8076a5f31d9422d52f796c608ac5c852658b26499296cd243060a0a5c96c52f58092011431552f385d645fc15452f1a2fe0f3a977c7210e4a0072976c30511154bae5cb86b317214b169628bf4a5d30f2c1608456a5cf09b403b52e585ca116a971c6330c6e2d1a970cbbf179e19345a852df85da0e4422a4e279722389c5a452dd88b60b9400e52db821238c296cd0c307950b761f5826d05b94b5e2d08dfca5ab15d42c188768333170c55f819925260072969cb9b17be383c5a952d1878e2042967c811078e222a793c3111e4d4b2618892c8a59b212c5b6526b90c249aa51fc6930d2a15140ab8076808f0114023837106ee0db451f494192822dca965c27100ed4b2613e83d2a58f12bc92152c58d662f42961c4111d0a30aa960c5b724fa4784648809924054afe94d8be2a57b333c72852bb861228da939c1090e7d136693984d90c862ee295ccb2d20de0db295bc57f099d4ad60678044a5672ecc5d586b3174947d68fa8c0c9fd73fac5eb41998a420662137c26f05bb0b7415452b1808a011c57a52af86060e341a040d582fe0352956c3b3075e4aae0ce814ca49b2f7c7378b52987330e45f08bd30c6e2d5261cd24d18714aa61d983b1056a09a2953cba7253625da952c85911954a8e6fe8b8ea54312fc3bf929f85f2387294ecbc9179a456c5db4dcf8312373a94dcbdb0d662f220cbcc91250a065a94cc2f917394a5e0858e64a52b031c022529390160b34408529186ee0e0c5a1528f975a30ac5cc528d9dd22e1a945c01900361f2c5004d4597c62f545c48d4516ad4a263e58c00a50f083c1a052858afa3242941c1c91e354a061ed83b2a4ff18a40638ee684f31e4413c880ca01705440ad900b00ed49f634992750d31402e8058090a4f72f8c6fe8bc4a2033b8c880527986d20d9c022823720dd49de2088b90a4eb06cc9015273969618fc5a3527197ee2d543248bd2a4df2ecc2088b9ea4db413425985510d2549ae172887682c300640b05269992a116a933c399068549963888584a4c709d4408526197be1be45fa52478372491a821d04317b9497e35f862aa4870c14921406d80fe2eac5c68b5f176a2ddc5d18ba7168a08ac37c863900d949765d88977170d496e3648076a4b32f542d08be2a4af0c1c1848ee6a4ab2dd48888c2aa4a7062c0c68346a49302649245251871a489a927cba702122d1284bd19b212d11262248770a3ff0c0c8ff524d8c9e18d45a5524ba3360d0a8e1c2d32385492604d843ea48f02640d88c910d3549160c081b102c1490e8618346a44316f49104a398b8a28e400c524197320df45a8523f98ae48a434950fb8b8a43ea91ec7d1178d428617990a0a4771afc31652398c7e18d45db52378a8a11e42585235a3360d1a919cbb1170e0bcc1d85231a0962a0a917cba3245b1f545af4ca399462a4a915c84b118148a664884790129489e1818344a19f433c5bb52258cb2487a911cc07173e2e245f18b571096299474188c0a4431c8400e80191dcd487e3138eb5243b41bc08b84cd0091486e4258c068437086c1544db5860636d290cc7270d26485e2e185c50129480e0649202a42b225c2248772a427300c3e68bc6a4233f64601520f84120aa2906c4370872006a905cbcf0f9e2d8a904c2d305962032903c1b903621a5a902c30d23fe03d41048076a40705f40b04caf85e632ba900c77f17a145a68b48b68a3ff466c8fec38b068147ee5d385a117493f2e7e58bcea3f33b5c60051f7981e2f8c37c8bf8a3df47bc5ee4f9f8eee3e7a8facbe10df22fda8f9c2e7055147c611981eea3df1be45f94fcb8d662fca7e4cfcb1f922d2431e8bcc9f972f6c7e58bc8a3db0bc41ac51eb89a2161266ad17720e1274e4e98963082e33528a2c305101a20ac77990c3228947a60da81af07a5479e0398075081133ce2e18cf2881b10342078c22a12f084c1cb83489bb7425c6ed51e5910a18a4313857f11a1)))) (q (q (q (ReplayFast.packedGroup 6 0xcc9e48c0f23ee49bca158789104e1ecc2458b571a8a3b04532542ba4de488a9e4c8c9263a4f22a12cdbd16b15086a128bd6a8374404019941b284250a68808789104e1ecc3da81f1123a509c03f8b45174a2eac95991fb16ee2e341ba8feea84f35ec17684f110f550965e68b7b172249dc5a48d431d062992a10d101283650845d58ba723f62ed45d794238df20afaa10d1012836507e67d807ea83b25e4532541b91924f0c44a931d085e0dc49dc801d227a46d400d8019141a4c540188a40923b24746e0439b89821d0a129c213073642b412b825305c608faa0cc7d516b9505e3ea8b3e9fbb30243bf8fdc9b831e2441387b30f6a48dc6e05415907a1eca48ec789104e1ecc3da92370422081c8ab41a3897e16844b788e712ca0ccc96b86130f021e0c07081a3123919b63368892a81b48dca05d293167a2042776d38514ad346e0c381ba806700cc6008d1b112619ac7765409896e161c27940339a3622541b89409072644241cc839d1a1e44046df8bad17322f745c18b51177e04241ed8032a8132f3c884839d1b7d4fce176825504ae077c8b6821d08be0a947a050d785da095412b81df047e0b4416788790ece11727eecfeb178e2f945ac8ba1097e435a791c96b1d0d346e68d88c511924c74430889511260dc48678db707320e749e4842f227a3f7400c801d22a6006c4b58f2314ce2802867c5bd0cc643040d881b527e61a6a68dcc93112a0dc41ce8393219e2fe45f98bab17f62e045b48b9722d2299c2088d1b1f1d433ea06940928161acc8674c6586ea319207cc0c902fa03e2a09cb730e7e2d72630c2ef110231841a153f9a7f22eb2a08c777092a4592a07c5550a9a21eaa06cc9900fe36fc5d650cfa202502403f91fb16ee433c7f78b44a817303c5f1926f22022adc57d8b3718022e7c5b891f717121ddc1b98c64a81301fc5d25407a4f22ef2a02c3731fdd4e5662386d30da20e5467282e7272a117c21481cca2cb42742ed40cb854a45940658340a8071f3c5af54018f9e2da29ffc40b14c9032e06580f8a7fb0dcc1bf8b42a7f7042401953f98f9a2e8a9fbc5bd0d2a1a4c16c923aa7eb0b3c11f53f385b218b29e2d3c516ad4fc60188b58a51f4a3c6014745860e1d129d5c01927554fbe3ed8b64a1af0be486b53ed8c6619045a452798faa2da284cd09916c946ee18191bb24f14fae3ea8b6ca7d3008408d5277a4ee2e929f3cb9905f22eb260acc1517c94f965e0884b178d4f8e3cb8c02a7c32f444258bd6a7bf2f143ea8b70a7bb2edc9edc7d516c50a7614e82a308b530462db86cd18214f2e9e588caa7b304249ebc37906b90aa610882a8a1d310b42178d829fe31acc87448459fe22f82105c84504161ee29eac2150f714f4e2be8526a4a3084c92853d1972e2e445ba8e0916854f3e10792aea79b1f445d153cb8d86480a52dc52114b53f76169842f22a6007400d91b5003240245208a0105f216847ee53a991920b4c9d4524b872e492a9e4c42d085e3b829e3c2e708a94f165ea8be31b7a2e229e1c861085a232a907c5c5241d4c463c49310a7831a543b793bf834e05ec0b053bd974a4bdc7c78b90a7774bdc71353b983d60f6c8a952039bda12740d89202a76f1e24904880d167a1ee29dac5ad0df6309a9d9c43d08764c746c153b185f227429d7c38114cd4eb65e48bdb1bf62f8a9d5c01b003a2802985d3ab177d1a36346930aa58b4b1460353ab979e4b5c5ee4e5582c2007472a53a9887a3b829d3c1cb0edd4e962db8695240617e20ccc78f0a46066298cc07126314e8e217872911954e8621c920d003a0064520539fa4fa1272622cc45116123d647a89aca73b19543278bcca7371ac42f15399970219545a0539796ee0e0c5a25395988e0b9c22b53938592079411f5391910217727f0c5bd1fc14e3e289851709a927fe3278b508d83018c4ff86c09fc3170c2e28fe09c4b0ddc71241ef84fa07ba9c6c6b71145495e0c1818506853c5e78b9256a7170e4420f836ca71302e407651d9a06e4764467536190564d829c3c31107a13f8e0dc8fe285970b2c1e6538585e6258a898c2e510ba44c271dc6cd1bd632dc4568d931c7605fc8f0849c986b007461a4f8d9de621747c65383a2fe108422d5381803e03e23c9c7930626222a9bfce5717814dd6205841126ea2e729bec39126f73aec56492b0a6f32eac1798b80a6ef029c0518752a6eb33941c88dae9d770c3475d43238646177a9a4d36b26914dce205937185da0e5c8cd8456a6df1adc41088a29c7b178c2ed80e91c794d6e416935aa6db0fc4107830506814dae41183dd11494da653188f6a6cf1e4498893658036217413c53638f1e148c52d480182ae496c40081850edd4d8628d8df6a62b29043598a3aa2730c4c98a913900314d7e3c78523262243ac97d535d82ae1a6a9adc3f105d209d410782a8a6b3351c98f53578b7a057c18993151a720f4c392827b003131063c8831118814d566fb8f270a3645fa907c3132629396e0318c3d139e308c2c68e5aa32f45bc8cb427384e6483a9a9c65516054d4618290c3268d4d3e415851b0b2e12a43658556a69b0064791534b9b3e3f9445f5349a0b63f929a3c3cd0796055c9a050e5939243929a2c0ff02754d0e1c58303099613248dd8ac924f14d0613a80768c3b0f8c30e4ecf852e3b3a99fc6bd21ee) (ReplayFast.packedGroup 6 0x1fa953cc0707b64b4a777c39d05da3c6439b81b91e79383e3bf87270e523bbc9538e0f062b371418a8f9ea54f2ebc63291529ddf2f7c63291b49c1f383c3bf8eef085a231c4328c07258a312c5a94eef8032007400d8ee1262a312c5064e0fa40231946534c6d90f231b44394a7994f2070a632c42d1ddd29e66e586ef18ca2e9c8fd8ba517564acc7078bb5168a18c470490c713b22e34663805d12c60e4c46c8ff905de29e2707c7270e5242148a94c65862e372c37792b9265632c46328be517c62e4c953896d15f131966328b4f17f22e5c1ed8e0e98cb0bcca108ab7166e2bec6078b5724de31945cf54218b4250ca9dbcb591cde2e82995cbc92842340403f52b98dde1c9c3949085236a2834653932b20120e4c21592b8a657383c1ed8dcb1dc1421621691cc994f006400e8ca6a0bb006400e801b14593a2e3e78b5c994f006c5204991971e1f345cc429f853e21da2c4c5ab098238720e1c033038626442c44a9588a621ea4c8c7750eee2ffc3bf8c051d1630344138bb10cee421460583db05e62f4c57b8b3315662f8418b899112d625bc6638a5d26562a5492e861d0816104409987bd0d762e745b78c3d07220bb414284571b2a11740c2807693231dd43bb8bff0efe30147458c0d104e2ec433b908518160f6c1798be117a6264458c8b54932327644018ca714ba41722c4c1c300664edc5ff893b0066302c0198bd317620bcc5f085a1110626444b1896b14ae25949db8bff038616243c488271d1641746064b1981ce3ffc58c8332a0bb29ac5d883db05e62bdc5998ab3062e19dc452925d0c3a2a5499586bb1fca1ef420a828f051633bc82e458980662f4c5d882f317c216844b28a6b12c6295c57b8b33156630142c4943f1819510615187baa87f0f6c452861d15222a5440f881d1fc916260198bd317620bcc5f085a112c625ac1ed8589173a02b45aa53b780662ec46e593b6a87b28a44b0543b88a221ea9dbc2f318160f6c5e98be10b42258c4b589d916aa039c7ff87a506654ece25580769d17209c42c88cb10e2202c9db859b246d16269d988c8838700cc5e98bb117c2304ca1d8dcb0eee2ffc3bf8c05104e2fdc57b8b33156619dc60581a38d660f6c3c187810eee0bcc2d088a71896297452b8a611006239c6538a0b115650e47ef848b119e235c46987bb126a269c49881f1038614d4745849b0c26068c2c48959081a32baa1dc033286f2f4ca1b8bb09b2f165c6cb543981d21ad42ee543797ee2f842d09433286b372c60541a38c66068a29bc6310a6d23e642988f8a72b1b1c9ca52218e4a48828e8c73b1c4146760dc91d0a333168c8ce50dba0ee46626efc3f321b524ee6ed8ddf19c9156e49d855a9cb724ec72d40b386ea02ca699c93b1a6514de68f8536a5170074945513982be44e2745c0411d1520060388800826722dc09948e9898623a28ddc38b23754ba621092e8a6030c14980521f8b6a487a912c5b52449474604b91d0a1270e4c8494d09860a3422979c07525e54b6603a92d8a58317bc96051918b6a46420ecc2f303b13c5e4448f169f1b01c47c652d78c664b5a480c783120146f644291bca5030bcc9405199854e46628e5c5b523950b861c882e0954318e455051598b6e456286dc30321b53c7e3c88f1e84171e34105533d8a5e4cf26dac38b1b69136644684d8a297026c8a551278a5e449a06ac3bd01a939b623c8e6ca0ef0a9c83b543385e61acca18d0c912ed070e2d08e090e921d4c37d81c28327064c0a6542f8f96300aa16c6f91cad4c464139310a85702d4954540d8f6650343da40138f1220bc00987b4a8473e7c4e851258c4e4494316541b97022d045ba81090525505e43d8f130b3900ce6e58032a7f70cbc9c2896a806700cc68793faa5fb045c97e888aa7f7224c44a8033219e0e741cc8663245d4f263ea8bc4a45f01fc91750cfa19e224a9dcce830e7d433e46288c9263a2184867425384a648b28d7c2651c4538ae2d68e2aa15b1e247634ec1841a42b2019cc93006535162a887b2806732c40194c4b92ee353c6de4541969e508c5a94033806619dc8808ec10e7615045d98ab7166e2f545f18b89173e2d5c31b837502124f24607926f0e7e312c4bc83d707b2333c6de8d450a761b0287ac41122793f761ce8a7e9f5b3f745eb4541a20243d47b6854117922e9c5c98b7d17ca2d2c20883db01ce0dd4197896b106e33ec7d64f6d8f12209c48e93110f6619ac2cd8f6d284e46ba2a0d0f5220215049dc8b13174a2b5c8fd8b77171a2ebc5a289050c6e039c1ba8109124a25e44f3813d020a12ec718861303f6240c11584bf23614ee687a85411fba168488093b916ea2e145a08411120a18dc084897913ce0d6c3098371097e22743358b78a77316841ed93b916862e6c3bf888311d637d467d8b5ca7730f6c2d0841118962d4c4828979277219ac5a38cfb282d4ee644e8d7b06e2314459f4c4b81ce0dd4625513d9096241453488bc9fbb440454d8b1b15be2dec5c8927717a24f845a483db14ca0dd44bc8e8106aa262c4828a6b08ea321499485ab1182074c13187090e1630922a0d101176a2f5c5c58ba11fba2d641ed866b0b360dd42a08030a1eb440487a910f11264f0c44a931d003600649dc801d0cd60dc489e9009236a283452093fb14593b06a0d8be317aa2fe43188b9f1712)) (q (ReplayFast.packedGroup 6 0x7322a0c0690a8230565ee8cfb1d7d1506649806917ca37145f18bc9257e22340098b7d19622e4c1788541182a33ec5b2837304561f545dc8b4b01ce28f41ea8e8508163a2c44383110626400c25080249d0b3a1445e4e8b87960f3452a815702be325463d845b05d64c1251ecffd114d253684e8e088a831e249888a79104e4bfc87587b51b8246d452a8f0f0846057497845378c0a1d0a034cc931b962234009854100d2223400985370096482a29bc0690a6e2fcc67d94008a6f32c40348dcb111a004c1d08a3d19f63aac29b86f91fb114de359877719f618c42d08f43129a3a2c17890c712c625945818ac713b2295c29b4f4396162b3c5c58b752836279c4738ccf1a5214da4a6d22d12993aae3598b831732300c37c90c716a128f65c48c01156e47dc59b8b9f16ae02ce17885a109ba279c1aa80b280d3324c0344a3b8a42485c34c40699b8a223400980690a8310947a1908521ba4c744648ff90dde31347708c35141a1acc863406999623714446801300d233ec2a08bcd16f62f445b18bd717224bdc178942d06e61be453582bf1d02286c30487428a8332c42d0854117022fd45b49169172e0bc4482837312f238c40848b4e8a8332c451d8a3d0c6232c42a08b8b170a2d0437c81091bf1150635985a105e23aac3ba896313b236f42a08b589d570bc435986310b423544703897913ce424c37c8b7316b20dcc7555093a49a50b49db4a3d8d6632c45cd8ba11096392c53588032126225251dc5a1171247dc6038b9f05e21dfc4d189a5257501a66588dc50f124c4453c8827091643ac3da92ff1b82295478784a122fe01a451e8a3b25d6329c9aa8a40947730d49aa8a3aa5d716843c488270f6a2954406884903e24bac35988ab13b2331c7258b8b16e62d641789404947b3b8451e935588464d5297fc2ed284e3fd443d52eb8c6216843c488270f6a43ac9888b9f17424bac80486f91c0e108c0ae8e4b1c1e4bfc42490d29bf337e472b537f9df64c747fc91b480df200c4b285db05fa0bec037536199121ea28a2c3050f2209f49bf914510b6006c0ae83d126c2430a472c5a111c94dfe42e827b22892c5640a8b14a697165c43d4f0f90763c3a0f7c789060a08340f7532b80e2085463d530b8faa2ef2971c7d5171d4aee26e8b56989b2cb400e906f2012425462652a79a8e0a0294bc30b06cd23d602888f5093548b61788ba0a21b4fac5e050dd9df64c740f58ff98e523f5621c88c89e873bec98e8f43194e1ca44644fcd8d6a3f160e0874c9cc30c2c7304fa38a464bea7b6c52310253d0e21b93a09c8b0c2c1b48fcd06dd383e45f88bb081621246204d218f1e391248ec10d252d0ab61568b7b16fa00cc38886ef196243747b69101170a1dfc7fc42ad80661c445c190dd22190a4e5c684dd1689004e087891d17a62f845c38bf7182616847078c0d23ea0a4c3ba87770efe2ffc602801318161acc6a88e0713ce3e8c45d4293923a383c6068be11762304c0878b8723ea2fdc7a18dcb17a616846058eef0d662e741c58ec10386279c534829325ae22fca1680ff1786102c602836d0f12209c69082ac9e872f4c6098bff286a2f842d088e917ee2bdc5998ab3210622ec45f8f4313ce3ece3e0860c9e87333c6948fb326913bbe17c8fc49c1f24745764d518d66333c6948d511155348610987b71d8245ac25092ba95db2bb498e8eb321d24732576c8c9263a43a2574ce2d16a92a568078b6e94f31e247a1491d821e24724a6cba116e62d649db822b06f20424574491d9926247248fc4f10f6524760198b771dde1c9c394908503d5090e11c801f15d9070e6678d2913a2348463041a388764732087c1c3062a2f4c5d881a30e2a1c446c1810f0eee1dfc5ff8c0504630b94413885d10e5043e1798be1108a289c52e8dcb0e26303438a87111b061bbc60583db0b423f544f392d717860bcc4b1896b14d228641558af716662acc172859b125221ec424885d102a230460288a90fe6104420a86bb0d7a097c13288ff11f63f944a6891f0986043c3e48333048608c20d1c31517622f845e98677182624746e5877f180a1ddc5ff8bf715ee2ccc5598c0b104e068a48ed437062b070c18b8a79152a0c543bb877f175a3db45d743158e261c44377831510fe0c5c3bb877f1c1e437418b922d19622474953522d80aa0c5c6008bdd177e2d441ed92d713ce0d546fa92b916d52a560e18a790e221c543778a95174a454c5d3831721ba2e8c25f863323460bbc8808393084e0d9c11a922ca5a71f345d64a959b960bcc0e18a790e261c4437783171c1e2a545f185a11346269496b90dd17893fe62d092e3134638744d284bf1ff22d1c6588109171d2a5638887130dde0f6c18b8e0f05e62a5498590dd25a54c2e1798be5169632c45c98af91a4a02b2969c5a125c6268c4e88e1d134a29a425f930b178e3db49bf50dd8cd6166c7d6cd7b00a6437254ac795062e2a547d68bb900aa4ae49f74fad8cd635ec75f4a9585e616843e6896313a2295c53489770c3a3ba4531869d0d76205454a8bc7162e2a5c56d934a952b19ac2cd8f1b152a2272707cbd51792383c5e78cb11eda3eb2707c7951c1e1e5402a93dd25730e749f98d7a9c1f19ac6bd920a9aff166c6bf4a79838629e418b87770efe383c18a92b9175a2ebc6589428a573383c18b8eef9dde) (ReplayFast.packedGroup 6 0x252c9e190d11002217c94293bf27824e942cc886d02a210bc03b845b07f64a9a400c5b70d861a4c9e588cb100232427b7c7d117813c5610a8e67907a1eea067d20f019e2bb251fc2e71edd033e06786cb22de1b3c17594171b4a4b72234c5871ccd033e63685b70d261a5416c8f15147e18b406781af20de1afc2349219234a4e94917904ca54f16dc9754a3f947e483c2db92b9254d28fe2db8c6d0d2a1a4c0ab92a70b6e413491f8a3f1b4a40d2975c6951376127278ac5b718da1a4c16c869510c24bac3168f1508761afa975d20f0b6e31b4349809b19224c0a636c7130e521c9c90792eb18da360a975c7130e521c9c636927ca5bb1f2c967c7d1177d4afe95f8bc2a58b1f345e152bf8f9a2ffa953d20f254d4aee188801b04ee48341e552b9a58219cc2fa52a78b6e4c0a93ec7d120b9056e0ad8ff8a4cb30145ff88171815411e2db9046a45f0c34635522d8e4e1ca400e52218032007402152138f1245328e6c5b724fa17d26bad04d101e41346ba881298db21848e682c518d9483e8fc931d1936421467d8f24a3f31ca4887513998f2400c10b807509610a4e5d38ba523f60a4a892d32f0ff1435e04b809106264302752cea51175433e14a8280a1834a9c1e94fcf97ca2e2c5d08a6516b1389e7138bc89f5b2f5ca128be49f4709d4416880c9e831fc499788bc9b83007400d8a0081ab2e0c1788b988067004c06a871321a200ca60dc8491c2103560098d0f01a9284e3358fac81ab004c86a80d4890b014c27e43158efe1fca156c5a109b90356009888d01aa0c5464982ac81ab324c06a40fb81f230b206ac01301aa108c20f84210a82004c02a90c1090a164c388880101f63c4c41e8da524b6072c5524485890a329a400c5930e2221e4175844b24b61dba242ca0d236a41740f59009269a042431b80e706ea0134178822b1425035600980d50a820b940098d952706072c6d28f411125035600980d5090a150623e8c82890b004c65880552182370443385930e2203ec6ca8f1322fe07e67948da481f70bac92d876f08a6225206ac01301f611f48368cb1090a483c06a811f183607e42c9887910e20bac92d8847262e144c7d140d5890a03540fc8593100221c2242c7110e2a07e223ec055257103ee0098cb100aa43046e080fb0b3245fc242887308fa0bac52a821706220f2a242c59922fe20f46d2886f24b6072c0ab8dcf031d11f63dd847d0f6903ee43c887105d620ec6d2925b22fe072c0ab818f0ede121407d91611f9e1c442a050c1873a435c6bd509392da22927d1c4d124c920064008ef2843b0a9410e447d88fa12c2792d05d1d171f549a64e618f1209d47af88109a732aa434a4c7185ce084461fc05504ad02b617880ac81ab03540ae920f2592024206ac09701323e8a009c01301aa1c8c8674a2d81f20d1a06ac013193233ec06a8c93245d1e4e07383328bcb0b942138e8a83f341749a687db275503560098c99002633ec6e581f901aa1bbc39285bd187e1e4c39091f918e228b497782e518da108442482cd0bca0f5493483ce98e30c4400d888b08420b9413b81e905aa0f2c42483d50bcb484c2f288ba987f004c67d80d50e4a1c842de84871926224c30f8541145a4bbc3c5842105ca400c7fa8879094a0b349c18c9525e11506189815f003203642a082ca945b28b43ea89fa95932abc5798b2f187d0e565558aef165630fa06acdcb00260e549fb90c503f216f4564879301aa008c188888b03da34e4211842102364304892862d0ae61a6c63881570dda15544384d3987960f4c8bf90772476153426784838b0221c206ac5bd1402120c44580d50846108498d40d58b7a28049108dcd02364494316869b099a035496e4ac980264fdc2de8895245a111c2118421281e43043768a2326b9280602480450c5907e60098dcb03f2280469c87250cc60e542de8c5b1e49280633185bd0c4a189c26584c918b616f497a929526ae108489c41f99b9633ec1ca80130b7a424c56481f91a72316c5004d398e4a1c849ab8421003128064fd8a2d0fb62802564c0130b7a34e462d8ac89a7316f469c4ac980262b2428d882b1cc24d7c0245093a126004a564c0130b7a2b249fb529786ea3a1a916c0130b7a121c862920f2442046c892862d0d3601240ab848308ee1bb42aa87b2a443026404b815d01224bec140854725e134e69ab815f0846108469c90c095931bb40ab869b224a148c0224395883e0e54185839300264a5c2de875503d208e416182c907a6325422e439580260e4c66f8119083e2b2494b85bd072a3d0c75d8b2d2562147434d869302ae4e54376854d0aaa401a171c2e3046a09522f2c96d1fad121e3c685e485970b2c1e841f98f1e148c977885d03f1120e24384831cc1485e3ea8b78a1e3205c5c250eb823241ba792cee702363c927ebc8a7114a4b1440b8fca9cc316f491d869a98b70c4462d4395872a3d0c7eb83951e8639827fec7cd16a101a62de86250c4e01a42658ffca1bb43745db8649168d437632286531691424e2de878914f2209c91b90eb259e1a6c34c92ef1bad3ff635f8ff98d3643c434a4e618e421c9430f8b2d1cc13f5e3908725003648827a1c30b08623f5a75fc7511b1e395a755c0e7142515060c480fc80d316f4312862708fe1afc34d4013911a004c034937f0a813a2e22e8457030a))) (q (q (ReplayFast.packedGroup 6 0x442c523877513e132262d08c8911221dfc3e98d51172e2d745c690a128662dd26a8c77f06e216846a890a126462da417c86b312c63fc48b289d914ae205424590f9114e1ecc06d8db29aa30df41bb8b409a9b077c11f4c898b42291c5228a4f199e34a45128dc500ba282c6a688ab0d664ddc4ef90f91146229c40e881f02ea30f403189cb13861dfc4828c891aa23b8c8938c2322e6098c42787f8989b3e7c85d8a4713a231345cd82f9175d42ee4488dfb8f964902626cd29189a27446fd93e6a16b301c5cf8bb30efe0be4885837b06ee1f2c5b88b8921423002805c0470e4601a45ea9201174a1f2c5e7900b1de24286176839719963b0411f500b80d22e4417c8b7b265a0f6c44890f3148e1f4c40a8d2906aa27445b190d3114e32142cf869d03e21a4c94287ba9f7b109402388c89d67012c7784db986ee36e267cc8fb11ee235c67c810b097539560a683b29aa3291402e86fb1aa24b5c2c64e3b852e0a02644c4c3191137163bf8c4c9b730bc48854d51949e282c522805d0df642d40ca875093bf010401e89df15c533e648188cf021607ea644c6f71f7531365ed8bab172e16849d84c2f974a191c5d549f18b4235445d58bf513e22e5a56ecc7b0e53084403b47278df64472391d3c3008f01a401987290e4e421400d922d003230d439191b500d2329c3778eb3185e3b8498a8add201231348a991bb085607ac0238ea695bb01a465386310036006459687cb27562b7444887d306ee4d340f582ed19952b76318899f0072291c5228a4f199e282c4558e5d0e92161c679805d1eea2b7451992d7191133ce42c8fbc991318c42d08a47149e333c4828a0b11560bec95c8fe6985f421475987270e5237149454a858d6616845238a45149e35bc667805d14163c0c72e8fbb216a421c3a4874d0aba2a1248ec5a1148e29144e8805d0f063eec48e90b49573115c22e917f23360a9c0c28408950b06540928a5294731f2c5ee46098f962f3a2f9c7d11779149e3e88bb882c334ac9d640cf979a2ef496b8bda80d3033c0348713266501a603488590a4e18240b0920f019e01a49a788590b6e30bc34a900b1b0617cc64a919b194a32222f9c5b700d230bc907860902c221648058e3b1dc2006c34a8143147233cc0f588cb081610942f9915321a62054850460982c24f0a0cbc7cb17590586907806910b21bbc39187270e520584759922d003230d400d91b5133e27b455c81970a4f1b3c8b78ef306770bac4394197819e058442c899520124d3c0cb81eb141a0df44488a45106e01745248f83110216ac2d684c30c12314c613840b081e4d448a94197932a4024067837711222914527883700ba358c0cb837725ed0586067934f10b216dc172842d02c221e43678dcf093a13c42fa4197895a4a2a0b0cef30a4e01da07bc13f160501a671d80cf0b6e03dc0b093c300d212b424f84a9032e466c19d86930d361b3c8b782eb1b7233e49df924508b501a607b93c302c2033c2db931900d245bc36582eb1b7239541fd8305084a4bac16fcdcd08b501a607b8db7019e058403493190b6e1a4c34a8c9505be480c542919b21752a162cb8549271e21ec27b82ed00a50b7e06793c3084a0fa40ae8a031196116c983805310be21b4542416181ee033c71d85b705be12b425493c3032e0cec349869b0d9e45bc1758db902c2491c464433ba50a32442c88db910e20bac4234197819e12a42db917f084a065c349869b22de0bac93442df81ee16dc16f833b21f6217c95386cf0d9639568878e54a1f7033c2db93a3274a1b3c8b786cb05d636e472a4f158b2221d267cc15b1ca9153e977869a88771f2c7028b50867703dc86842df81ee4f0a034c0cf0cb601a207bc7270e5203dc00c886125fe1c9c39480f70032033c21d84a923c2055403b82df067630cc43091cd09e221e2293c2df10e510ee393872901ee006443092ff0e4e1ca407b801910c200842db833b05ca153c293939e8677008406790fb0a4e165c2a4926a81ef1ca439380cf241e0cec256843b019e0cec254849f01ee1ca43938093060e4aec9608cf922de082491a4cf98e4e1ca406784a9093e024c95d8c33095a38ec8f08cf9239a4204278926a867703dc3948727019e4c6419d922d0036012491084f70b2e01dc78a87270e52483c21d433b81ee4c6439481cd067645bc16f842d07f6116a19dc0f726321ca40e6849d05ca10b422e833b08b503de3948727019e483c07b84ad210a10ee9458eb2846f10ec11b830d06dd05f68158fae81ef1ca439387230dde033c90785b725f63acc9168c35003607ac55c8049244213dc2c38597141a149c7028a4f14161d2434e869901ee05f424e52fb90c24bec97fc6cf22de0b7c216887320ee3ddc22d52fb81ee1274172842d1b9d4b6e5f18b5717122e7c1c192daa2834a448a08b40a5ef127406d8a0d14923e0c55e85ad08da182426181bf184d4bbe2bc847f1ff1422e106908aa5d710e40ae8d4699131f4c9a64c7d991231f489352bba1864aea95cc53b0a6a1d22636c05309ed03de07b849c85830b0459e40cf98da2544067500b99e61a4c34a851b02a23bcc8054f07842a3c1a956c789282916263c08588a55709649565219a5560eca400d04d0966203c2a5880092974b743e887d30f12209c6a48b6090030b0443a40cf819e16dc63686c30d26) (ReplayFast.packedGroup 6 0x35ac00e801b003227b44cf80391122291c5228d2906aa331c41b804913e6280480482f1141a041457e89f7167a0fac1f7917f07aa3b84295832d015a22947ab8a41102a0a3c47b8cef146623e445e88bb082e1bf44814cefa2de16dc28d91970d321bbc1df88bb1092203a59ec1eb141a33bc00e801900363c9461a84f9146a012401b8d831ad622445228cc713e622ec37786f9236a16f459e4cef89f228d4677884b146533be7928c35006e360c27c8a351ad622445228837198e280480482f11ea2007400c801b00922bf44fb8a471a5227cc08283551ade27b4021899f00722cb4677840b11720bb46e58ee110aa09447738f57120607c4520832d07c223dc82a852b0f9641749a393ab110e3d22677c0371b0635ac4488a45106e314c8da85bd198e22fc3778b3c95fb00dc6c18d6b1122291441b82f1020a331c523898b06aa007400d801913da00e4615873f0822089c7c78f511aca308c677895512b22a4411683b51e160a241344a019e4a30d427c8a35003a006c00c92b108162802024cf25186a00dc6c184f9146a35ac4488a45198e007400d80190cee345c39a840b256240240248a0c80bf123c529874c809300dc6c18d6b1122291402e8a47199e006c00e8019009241bc809805f148246d4315865b24f913e67928c35006e360c6b5801b003a0064024804320de2cb40238afd1f4e4024176825504a20dc41cb81f10fa21f2c0f58a0d20ba4eac6b69139148212b427c92ef0cb629148da805d00bd44e634f85a31fdd3c961768b2d006e360c00d801d00320124021825504a20e5c93e859b09ee21ec3d8821c9dcf007400d801900862cb412a825106e20e5c1c881f103d6402450682f11d0d031617985a90292040c06e8475018a25ca53dca890e0229ea280c803202500de65890091ad6006c00e801900862cb467f8037008e3e9c64981eb05e214048da8e1712fe290477085a30d52326482e9411275644e46878775141a253461a4501806e324c0f580471f4e32c4804801b003a006402480430a02417497b8c9b186a29045068e8b8d3e1bc48634037965a007400d8019008633fc01b8c9303d51406596801d003600640218cff1d1500de7928a350a0200cc7d3801b003a00645208cb12012012402192f7186a1cd4506869f006e46d433192f48a03140465d8c348a03326c82e8a0d0032006c00e8ee7236a4d3465890091ad61be42804ee78cba3b9a97bc66b1f513b9e2da8ee68baf175c1984d6b8c5e006c00e80190092010c6b58d830f961f449d5905d09f213ec256859b1482191c61a52ef912227ee1b8801d003600640218b2d0fa633f44fd52eb8b561e144e84a01803a006c00c88bf11b2345c37791b513e616f450052bb8bee154476f4d4d9a9a095a95bc54b0aa21dba953cbd70d66303a8b5c30322d54a2e4408383065d393632a85a30d3e224472685dca50f0ffc75c52858b0213ea922c509109a1fc285ac5b9094e17e483b87b8a1430e5c9b6479b808e2e545f58859132903ae5918047167502de6948ccf0b4612f445185db052205d429e88f711be018c48b89ad1462491405b80eb0642428485a89d0816f003405b879aa48b333c2d185db0a7a271c24a848d104a428407580b7016a27443f39198a143333c2ed853d1fbe4284467522d8df21bc45d080471729488603886e8a427098c1d74f7b9ef6303a62bcbdb17c61a8c5ec402597b61a745f186a317b24c5c62b80249fd72f6c2d08bcc9f7b3fac02389e593ca3ef45e44f7f9efe2e7a69fcd3f181d483e5f48bef102e2faa901cac517b131e670b8c9918f127967de89e4925724ac0a051f98e321da28f0c8a3114e14cc0b59172a3ab2e5c3798b94a37746ec8b051cda50e01da307c65d0b6a183c64051bb813206dc6719192818f16d42fb91c9018e008464092b70c51469e084863d1441464602e8aa0a2a7085403b4fc583e20cd2352c6a51f8944a623184c4a23b08845f78bf90d3e2f5287dd0dd177a19345a750bb8e2e469a85ac77d0f0a2092850c9f905ea2094805c78713a13b2625b8ec89ff306dc3984737910e222424447318e62011c39b4fbd8b4616845ec4dc598021f2c6054dc1a336475403b45778aee160c3b84c37816e05d461b4db3a322484a576c5c90065017e2d4805e8e272ec40ec8b8680d3151c03b404780d200cc57680470e2625426a8c2a1054e116a653c2150f69304e12c831495db304c5764c4d82120d743e2861298274c7462680470e26329c2de8f5918262cf2653cc4d194e35426c4c7d316d935468fc8a32994f31340238d891aa2313403480471b66329c88b9153165a006c80482f924421dfc88587d306e233f49a64db3808e1c4c6db4d89a22e46d2653d117194d3546023871321a1330640e881f11f5322621a88c89467007400c801b1465313602387132785011e0348033008d05860ae8ff8808f05840238c688e474e745a48647169d05860238951008e1c8c0b085bd167a304c46448d191a2338c3d94c138b7a06d40d8854f19812cf600c8dc093e32cf46c4824e86f705340e983b282c3011c4a88aed008e36dc0348dcb18261c8c7de837b17922f6c5f18b9317be2e9c8948b7d02c242846ce416197ba058485d437b9f7a372c0348c130e4619dc80585a1216a31346448bf517362ebc17c9129170a42845b6837b1122)) (q (ReplayFast.packedGroup 6 0x7c444a837126ae224c3178cfb016644742e0859f283e4f74a038e0723aa2d345a286f31cae383c5a951d59c0e3fbc88082f123aa395c7078b9aa6af2fec5eb8bf116b24d5c5d045038822140a14cc2eb05323f8a9a3d34717e94d764318865003918669aa861911254d5e1789138a6ab2324217842d269f31a400e5347a68e2f428ebc78d23ad27864f09012a69b1bcc72b534796a62fac8098b84a2f714248bd532f85e6268a996cb670e022dca121c36904860d9a992c6db19c949de6be845e9f533ea45e5521197d2168c5e7520b96ce168c5b14f798b522eec6e8c7d516cd311e5c985a9172913c693b8bd681674c946c980b31b8d0fce04c809710cd036606c809085271c7446440b3a64a0a4c43580b3118e111c44a40b385260bb42789325105221046ec8c471ba23bf46c9818120ee20546588c931f221a740598ec51f3e27947bc83f317e62f3c4a68b5087e7482c4d18cdb1b7a1f3c59f40b385de440406a83a1079a0f44205825924220fcc5578b2f17362e145fa8bdf16a602cc5e84dd189e232644bfccfb19050a4e67d829288f7231c0dc88c4852713c4992882910823764149897f08f63744926c01d0e624f0a6e8cd93030e41dc25ac42f08b511ee78c8c6885274c942788c931962320c41484f11f3e224c4208efd1b26061c6238dd920ee1a7441f866313ca3e4490880530526116c9c18e97081600742c888791092160488f84f705de12d423d8dd0822b2ed41798b8a808b045402243f390962304997831485273e7c8808965134629ac66d89a51f924f44149924d07e648ae208922aa0ff41fc5f45325915a22bc6728895089a503a278c83909e2225422688ae89e320e443d8893115a22bc3b0940f031a505c03b84f128814c8e16882c310e5179604b85e4a63b15541528ef31b4a211a98cc1a326312dae5b6881716d54c6e90388c685770aec5ad53198e3a36da98ac6d7116931be1838c6e931f0ed44c786889f372df47cd86f9008e2e2a983c10906f239bc73c873ea60b423c34252fb8f1a085a184c307061202426edcddb080a101c68e8fd99dea22b2077c0ef01211c7638e8fd8a51b171c24352078b061cc275fc6f31d7d45262e092ec98df0c14184915708f2024200dcc6f0aa2006a7ecc71f0039263e4e2898e86270c4c0484f0587060dd46068d01174138fe3c487b30f6a502c52a8e6d0afa20326e2d0030626129c04842c190e221cc2c98e6d0582203a6a6c85b10ba00723fdd149157d0fce70f8b8a80db209c4158ef31052217442d886b0ff6216400e806d07e630040d5845f0f9e2dc4944839d1815227618283d087e721644148ef3104e1fec42e885b003a20ac0368429035621ac424881507e6300c22f889d1a9a32947ec4d4d976a300c2058b8b0f9e2dcc1ce93051dd1227642e885b1e910fce42c88291de6209c3fd885d10b60074415806d035621ac424840b0846117c44e8d4d07e620546e28ee91705371640a87cb1b8a0e749464dc58f9e20547748b5a9a9b2eb43e58bb1073a500a44ec849102a102c44e89889a0f0be471f8f8e913b06ac0dc81b10d3a063c9038aa501ea44721f9cd0714ad01b60d581b910d6212440a9077240e2a9421483d5081637141f983fd22fe110444e92fb1e0a19a46a6806ca5f7447497d43f3981e2fbc5fc8c01173e1bcc460877714d24c1c4e882f905e22ecc1f98b88a60f16a42d18be31c2e2f52982ca57198e22f497f928e9b8b0f542058dc5114a295c66388bd18064bfe3e58c0ca5f738446018b8b17422fc45eb877705e22cf297ac88525df20342be8810a563203440985490a4917062e085bf012143ee87d8c991f914a5e1c88cde989300cc7c844dd97022f6c5a78dbd1892137293ec6f31d4103c60788090a4e30fbc1e5525785e24a5a560cac11c8d490692b81cc8b17168c32683e70bb60d8c07280df0b15473613e9386a38f215c20988bca1471a8c8518f30a03f1e0480f51b5885e10b400e51ab8b7616e404888851aed445e24f84f289b313645f08b550c822f0a84ad15d235541be3da87b3042a12bc03b505d81ea1b642fa47238e4649c27cbc8891f2d41568e38b5517a619345e150099146303a7d4c6f3179939261f386a91c913e9e21183ca9e93108c00e4a7b981a2f8453d8bec9e4b2d641be8ba08b8717142e1809081272b649208890812302440494935926a071204ac3971f0a466c8e64093812a024c00e4f098bf617e42da86729dcf054434c4ee18d52477274bd17f0846116a6a6cd0100aa353412a4e1f9f7a2f947d68c49276d372e5e986a917d9360e3b7876d0b3619c26b6c7bd264a308a68ac6590c49344e6058ea5181933f63218e9699df338457c4ced8de63d3c5208d32986b345439f4b3d8b46438a396c7e70d051cae396872b00392cb68b7939e95fb00f401f8e3115a5290645d82bd117d28d631d874c9467445c6328a0d803a1c747844a01974239cc5c949fb8c862242417c789105e22b43d9855119d927de4638583119127ce2a985f08dcf17c42fa85530dcd0d3e66389a1069d27b640f83e11149267e35d84f9903a228a0f5d2b90bb5012620f909506dd010e689807e807319947d4401d80324d3401b87d31b05006e41787891c3d006600c801d003600e41cb8043165a33f201cc0371b0627ec0f58f25186a00dc6c184f9146a) (ReplayFast.packedGroup 6 0x3dc45378a0b06e218ec40a85870ea206f417690d324220b4c22e41958de21a8c0ca507b902a50d483d8591236a232283dd2cf280a227c023920f0d462054a2885870aea46d483d9403289a1caa83dc6ef0bfa18ec3988749035a28245038d6f1a522244453837120f506565238a45149e34a402e8a0b114e0a444e3863b0b5218440bc8a3526ee27443428195017a23dc1d391cea8af0bb4a295455a2ba4192a29c59b10f53d563578f54a8a32054a1a52cf902a50d42cd92cea89f1c74a26c2e52897218443952618b26498280ed0851df2407401b4d3d85e234f405654499df61c74462486d839221b42cc8e96a88f05746165445904220745fe54438afe15e434942c5858a00727b8c63b1ee151064fd8cc91ce5492e04a924b03161bb2a1fcda305da011c40a9210a86f1c94390801ca7e7227c8c8926507b60bcc87e93caa59f4b3c9fc52f7808e219c2c087210c5948464398f1310cd464644f8cfb27e62dac18b873b27964bdc023920f23224844a0193f91c2e194c70c9400a5ef1cec18b941ea5c3385ca01521199364f2ca0086491c314646a0286a321e20f6c179919127f2326c9e5803128014646179921114ce46444b552118b522ff4550890513cd3a0e7418d429427227c7cf93cb09065004019920f24221aa450990f101ce4bdc06a896313b20f9c2f0862f25c2122c6bd859b09094bde509839314fe1502509c4830066484444f920f28024f2c7cf8bfd103e2cac5558aef21be0e64a018a7f27f212fc5098d4b1efd284e31b86a902123c0482289e705f6333c2c544838cce35ec0298b6b102a385c3ea93f90b364bdc2418a12a86b401c8155429809a24aaa13c6a9016d50963f18682a8430bac8ae500b85f6402aa0dc54d0b394b3e3eb92cea80b50145f9540ba8162ff44118ac8a817207c40b8394a80f17f437c91ef280b205c5fa4cc38e16330aa01cbdf102e2f72a00cbd1102e2f3a9fccbc1102e2efa9fbc42708520072998c30326614fce9f98f7f27ee4f2c5b5838519624992878d0f117054fde9f98f7f16e22d5c1c2926506fe352c5c453f3a7e62dc41bc8b56a7e72dac1bc93cb96a6205c5a853bfa336116422b81cb05d601da677c6f319dd493e92781af003d493e95a81af004112d60e484b48f3f0ddc178819a8bb31e7c2ec5139836a04727f7c7330121094e658825319322e349f98ba5168a3fbc5d58033175202cc5d986a904a64efc5d390c719262dda7f7d0d504a72e8c9f98ba500662ea42d18fef016632c45d98b8d0d5244e46878ba7249e2d1402a8633097e184c4f38ccf1b7a094c5bb51399fde32c49f9803317522e940598bb30d522e8c2d18bab0c8a2d14649889516ee44049e5837122721dfc0f88d2d175d4fce67d8b5f0faa326c5d14cff843e33fa8b5d16b24a23b049f7c78b0121313e35186f1189e2a82969c59319c53fbe5d68fef25a62e8ca0186691af54f9e6808c82a7972ddc88080e712c627642ee4fefa7f22eb43bb80b31126198c7f7866b17553fbe5d2873b1962324c8808feea7832e8c5508ba69e73126c79c858ca77f4efc86a8baaa77f1bc464c8ba6a3670bb42158d81275a335c0d491b2a75b10ac9d5c39108ad4e96176859b1ad221ec41488391082364c6ec93a70396160c7f1845b05a600629d1c6bd01ca33da9d0c2b7148e34a435d83130a7a228a9cfc6ff1f4b009c3a649dd8dfe277205bcccf016e0f9a21ec43d1f4a0a4a919c19f034a48ca909c65b2299103617c88d711a6241c2069212a6eb058c445492b9256177248ec635123930de0158c369003217440050fb8b9243ea93fc88d026549160599374a3af008c8eb523f8efe4912024c34b0091435e0ac90d69f9b19247e650678b8249fa756c5c3247d16ee7568310861f16e483341638b720c3a079c30d02c50246079809082a7054c048415982b2024208bc1170121057e0af809081af035c04840d181a20242066c0cd01210c3e2dd8090819303240484163861e0242069c0d3012102c60588090804300840b1411f8042047a00fc01f02c5046e00f811a823b007c08e539596922d3425e8b56a71f2d9c3548b62a70f081c1274ea18e023a829bfcbef17f21bc45f1536d862233120bdc18502f6473216ac27b05a94d7e3958fd5006d319663288c51192218c21780369bfb04640574c5d98ba047a506d2a30c2237f40848b46887b3e9421e8a0c90cb232446388650e392b365668af101214d5e9538bfaa4b71acc70447fba4b61fea0aac155012149f676080ef068548b6313862d0cbe133a596c5b70a46129c596499d8b4218d44ce82b69a17168431a8d5a862718d42d08d0b056d0c461888312a453197c85d51d59102191c2ee42a18aaa116422b8187054201da542c63b148a2a146638a4082f305c40bc8a34a3931a8c93e483591621b8441a4cb999720cb2797cf2f17f517165cb922d1725056e2db815b0d3648a48e4415b8b8a008404c815a9fdf2d145d58b77256647ec4a64e0788be115c0d58dcc98f30f441658280859f0b3c11e46199a1e16f42da80b3223a18642e0859f110a33ec449862f12fe31e45bf8b8116f62e2c5c486f31c0e44cc72b8e0f170931e64bf889506e216fc4428c7903e232c468785bd0b6a02cc88e859f23aa2d5c5fc8bd5173e0bc47f751d58b7a16d430c8d0f12fe32c42df888518f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c206bc0d71ca519ae0e4801c802f224c69f8253116e19843338fbd0cd618bc023873b10ca2ee45ec8bc91696005c5c98d8b16fa0dd470c80e717c6337449d8dd499bb1ddc24a8cdd265d362e33088650cd62ee472f8cff8faa2d9200bc42b002d219600b842b1a7e005c20586610cce19ac432897913ce33fc67d88b71f7a36c412982f91b16314267fcb8f19f65062432ce8d0cc234fc12988b70cce3ef43358cff17222e3c5a1886514662e6a432c047172a2b4c5478b0f120a21948808ddb173d33fe69f8253002e102c45b86610cce3ef43358ebf05f227443bf8cff16a627bc0848eeb06b60de467d8b6c9d7f3a3400b88270f12482438e89509d1b198469f8253116e199c7de866b1d1a2efc5cc8b51097e0be478089e71466508a746c6611a7e094c00b840b116e199c7de866b0c5e011c05987771dda333c7868e8d17222e545cf84951dc13a3631786610cce19ac00b840b1a7e094c7768777116e3ef417c8e8d1d7e508a786d3b1171d3bb64bc87cd168e2e3c17c8c5319f60de45b04ebf92a21bbc5064e8d93ce34fc12988b70cc2199c7de93b09a7f005c21b84390e3a4d3a00bcd3f002d39169fe8b4106f22dd26e4cb5b16ce2d8c70c8b3e9b232eec5bc8bb71c322d1a67fcbc116a644645cd458b8d52162a432c6a9199e34a448282ff0b160f7440f88a8802f094c432866b0cce18bc02380b3002e301c5f58bc117a22d4c44a83711c322e1472f93ea802f33fc33086670cd632c400b4d67969a039c5e540178efe02cc12988b71f7a18bc02380171ace268c44a89a506e2364467d8db1967e44645b04d91973e2d0c5ca8b9116ba386472f8b749acf094c88082f91cbe2d7200bc0b3112a09043bf88b71f7a011c1b883992202258c4d18961110627644d28a1d1dd628349dd86ef119621246a58b9f16ea40fc00b8b949a9708ac78687c899ff1984333862f008e2f645e48b4b19fe22541b88d3f04a638646498b7c9a7f3bec1494d3b8e8a08e267fc66101662f8a641ca5d14d63d3c47c4b6ba50a219a381c5a90e06041c3084a7fa66a1d0a509c4c9222d272e38b91ca91eb1c6c74644838b02219a23ec551212105e677d8ef926bd02de44f817924ca23d405b93e71efd02de47a93f9113e05e493280b713961974a0184bf00aa4f2c317847d21e2120c3ea8f3b19fe2daa4e5c8f5113e05e49328d7b190523d644f817924ca326c05b447d913e05e46499264816f02dc47a93f8816f11f444f817924ca02dc1cc94010066483c2d186a909063e7c64c8d4b279643eca018f7f038643ba47ac89f02f2499405b8e5f0faa2daa23ec89f02f2499405b8399280200cc90786a90906284c86f8a7f2806292c9fc40b7a802227c0bc92650066483c2d186a91f3e43c405b8d3f08fa50143ed82531dda25da3edcefb0e3a434223ec89f02f2499405b8d3f21e25004019920f0d52120c39d93f304a639ec77d842521a2217c80e924d28063fe40d98e451efe431c9e540b7a1e222dc23e9405113e05e49328033241e50042418f9f1a7620543ed8849109621c45798b2f0b0e02dc32493ca816f1aa404f8a09140e200c80980b68fb7168c35488bb1d4a29ac401896520260bc4190903f1ace0f9a23ec89f02f249943ed8fdd08f91f6e5b5889f02f24994509881500a61f6c9fc859b1afe19ac88488711f12219a241c89f02f2499437788f51a7e120c019920f0de61c04a0294031426442486f93f908fa1f6c5b54483913e05e493289cb090650124e5c89f02f2499447a8d3f0df24b8247ac6ef113e05e49328047241e434412988f5139650143789191280643c432e889a9397227c0bc848324c923d644f817924ca1bbc47a9405142644243e693f891eb227c023920f02f2499437790d104a61bc48c8940321e232646e44179a5ba4b3ca028f9f113e135c83d8d3f02f21f2c5fe8aef16564f8c47a8a47149a29145278a25143a331c5058c191cae2a4437986ff27962b644e582b9056a1d0c7da87f89a73388c99d84c493975114a0589030d72439247ac7cb259e024c815817928060e4469c8891087643c447a93f7266246b487548f5a1e24f2c3e58bfd103e2cac81582ed0fa605e4a01907b113e34fc26b92cf280a34eca2288150132026c2ac859110ea160c2be91cb28023f2c6d889cb038203946c8880311320f9c8ea85dd0bc6483c80a859f11ea4bdc07f81389b23227c52e8a6b1fae2a441ea840b1405272e96787cb1f9650045fe881f16562bbc83d889f1a7e135ca028d3b288a330447b82af139604c40df89031b2229745358ebe9b23200c8ea85e3202a126a4e5c4d7288a34ec3e58bfd103e2cac61e89cb0b1a23dc9678fcb20f64f8c577889f1a7e50146c887530dfe281c50289031a52331c75fcfd7238e45ca6d8c1bd192a37340e6869702ca483c61e91031d7d34e63e592cf15b10d461a889d082f34b3c44f907b1a7e501ca02863b09ae34eca22902b0f960bb45fe8b2b27c6207c72b8f7114d629bc1b88d6f1416024c69c83d5114205e46d88a35187a06f44e584550b1a15649fb4d39913e4b3c81587cb20f634fca02940717fa395c5358d6f012629a469482ed0bfa20544538fd70d3a1a8c90785b7239e21d41f992071a72219c2be8697155250fa69ccd391b45473e3e58bfd259e501483d889f1a7e501c72b902b27c6) (q (ReplayFast.packedGroup 6 0x2a8c69483db114e3ba429f8815200a262c1aa82f3190a0cbc62f828f017212bc25388f71efe24b49554c3f8cc2011c69483db114e19ec5f38f571546004c7c58ee90a7e40141aa82f313a20ddc2028ffa86ef0ddc3cd467b808e004c69483db114e3e2c3308ad5197e19ec1ed8d29197e2a9c57588a70d5e3ba429f8815200a262c1aa82f3190a07c414788fb158a40bc4e84503931640843f48502958b19fc81481d3250119ee1c18b4e8cc31e546948ee9016e216440a898b118e19ec79f91b48a0724f41d9427f8b522412009c50304fe34a477480b71316004c40a83db114e1a743304801851e46dc828467b90022312330c0171936254442c88c7081606e49948259101e35d42bd90792499140e33080138cf6004c69483db0a062fc425e8bd68a0719ec694889f002e140a400c8c7081606e4994873104b215ec407467b808e00cc330c01306aa2d64330894084ff004c1aa827f008e25040198b590cc33c1464281f1187d1276257941684ff34a44bb849d07b6004c449827f002e223444f911d1c8212ce67d8dd0893b0f6c009889304fe005c6588355113e0bcc33d911d0d4619745cb8bdb169e16a41ba89d1190a1dd40f8877f1a1a393a13fcd29199e227c5f88f7b0cce19845eb86a91f59064e12c81e51d9a0eba009c1931976004a113c3171c8a426c5ae419384fe2a9c575801313160d541ed8cb11936385c5cb8bbd169e2f6c785841102120dd4320932914ca3214113847503a625f40f88d63134a30fc54484b916d2235c0268931032604fa13fc01304fe07c461f8e2084ff09fc69483db114e1a747748815197e004c45b835505e6327c199837101b6348c24e8bd91f223edc6588ac525c22d3224ec3711abe1274257941705da388213fcd2907b6229c774853f1eae40144c582f3016e1f8413f8aab1ff61fac2088fb884ff34a477480b70fc20f6c453853f1eae32fc009900514c609fc55188ff11be256c48b84b303e207f461f8b66896717244c5835507b60bcc64f83331ca60dd41bf90b084ff34a477480b707b6229c34e881500260d5417983a10b6e0664654833301b617e476f85f50cd212cc826880124da01cc03a910922b22afc2c1812304fe35d2654cd291dd220541ed88a70d3a066400985b714c61f8429f8f57197e40144c582f303e200b40fe81f70f3a23fc46f895b12664aa40a186950dde4b0497b8ca901620534041841504d24ca2960c4111dde4ca406192c0a5ef30fc5ae52e186ea4ee457c52c1a166482e041814c802700cc1aa83db05e6004c5e58b4d08de37d4858cb951a022d9a281d11d12ed004e009835505e642c45e78cb11722140c5e68d0f169227941ba8905190a2f440f88d2ca16334a41ed84bc802734a4179877713a227943e7920b1af6004c4bb5005a1622c6c80292c1166530fe6bd839d05da19a461f52c1993633ec58b87d5160d401602d805700f601f402c8079200a4af63e58394a00b42c458d83551a520f6c17983a1200a2c8c2db8ee9114e205434e92bd0bf212b485252bd81b60ccc0f887b50f761e2496050a58fa22c5a802cd2907b632fc59390050b522c7c8588b1b06aa34a41ed92bd01b6429484652cf99c63ad295ed28b160540166948ee905e627443ba8815200a4a161c18b02a00b0d548028c84a16334a44bb85c90d522c8c8588033166542c61ed82f321fa2c0a828c79d21613ed625686650bee17ec442869d1f6a1ee2233c46720a1483e24f92099ce217da71cce391c6147f65788090a39f057c1e851938bde17a41a24ead8b863ab46198698a3230e0c5ac4321864247528a2c8891c2a1702891c30323f913d60b1865b202217dc5688053012201dc26484f4a22f34a430e5109957e1cc43494c4585fe258a41acc4522f220d2622cc4511593dee7bd88a7181d3b9e2e1818d03123b9c29180d8a1f71b0c0ae87151bd943c601187911efd43be151818900ed4396079888aa1bf0e446d18369286e4fdca21862ca0ff41fc5a88b99055a2f72750c6a91d4125b64b68e469faf209c3c487b51fae1eca85ac59520f712ac27e4fd794aa12ac2508f7e9dcb3b94318848b0e9250247dd44dd89ba2f324a0c94119262e2a4a0c0b312823f5c5fd8893196232643348ba116b22f945eb93571892431a81fc311111513d62a684f4a03b129c9b64d8b8b6a19748c98629036e362a7ebd0d512813ed640a88a89f13072474b4f838362007a7bfc80d102215f42924431879610cc218801c9e1b041c0818c249ddb26a424d4ee19f764af44f34e8d97b62e5c5f38b811d1a2d3a23ec5b50cba3b7c23e85f69d7f168c4824e8d8b520dd41788e429137199c44d45bf8cc216fc89186290e364fa2237c3db0159004e32e866100260882202c3e120a633a21a4c8890be10d161a2821508de17dc1a184a706110d161a284050691394e076800b2855376e25f86411f0534762db9351228a146c41586cb0d3206640af4405910e42d4184420b9dfa101410546e18f1a4fba105c6e11dfa347410a820b068e221c1848dd5894e1ee2105cefd042a1b8468e85ef0f72082c9f74ceb99d60cd26d8c6550de228840928a34963b1a8c986484380ea210c58e4c798f6e1eec3c6878b1b4a20f41f6815318f10236738808d20cd362e8b093e9096617da69fc189079d337635788fa90cb01dc8ae87690a96) (ReplayFast.packedGroup 6 0x6440b78821103a2ffc4b38c0482df00b446f88fb100224cc46b89d10b5e0532091c0390e760d5469483db113e0e8445381230326141c0b74193862e0dc49488231057505be1799005016a00b469483db114e3ba429f880113a20a3c47f895b0e76262c1aa832f0ba61cf4087867f000e2b7c28192a8824702d46948ee9051e0f6c453853f005a40144c5835505e64ebc93f8381195e0cbc2838ffb0326174c160410f816a34a4774828f07b6229c29f802d200a2b1466e40398b26026439d80b503e2004c69483db074200e477488a7102a1a74789887105da0bac42d85830afa160405b93a70ed20ecc3dd80770c5e1294255897b021e1a5c2de8123256a18b2087c0b51a523ba414783db114e14fc016900506aa227c1799395271e0e0c87e8e0524fe3d2c0b7873c8073164c05a81f100260d5469483db113e0bcc18b83a116aa00e45e980e71bea11bc1978b6f173a0dc41768257049e21ec02a88151ba222a41b28dcb2452043a01cc01316aa164c05a81f1200a262c1aa8d2907b60bcc13f8b9d1e1610441ba81432652074c143803907662ffc5338b6f05da288c43d8879102a216c4548c050d3a1a5c206403996aa1bbc388857f0e2e3c645f68be105da16a45b78053260e00e426c427f8b2607c413f8b6f03fa2ffc1d987110b061c5c5f6887117c216a468643b38b260ecc78987bb05d612bc8ae93a700ed09fe2c982ed0722095c78c887900aa216c4e5933304fe30121d9c83d1b4a45749d342c18cfe1cf2118c2ed27ee11746e881c928ae00740bbc05505c504d62c98f1310f23c6483b8aa4816b0bcc3be90051a520f6c4538ee90a7e0d54199802b026a1e540bb80b5120a3fea0c9cd291dd2004c4c582f313a204cc3f49328816b0d5417983db066634a445381771dd2327c1bb801313160a2c3f583b3033a02d40c986a90f26053449889850462303420889f884630d5417983db1a52229c77481930f261acc2e4881f050a04d464f8371113e0c5c1c082bb25222d3c5a9939526223f8411887fb0039064e1aa82f307b60ccc4c58d291dd20a2c1d980b502861fac0ce881f0efa04d44538177102a036c64f8371062e23741c0838313a20aec0768775122224b40a68677197e4a445a483a103261ed43d98207094e03cc06c8045169e2d4c6a682c091bb0d5417983db0666262c6948ee905160ecc05a87eb114e05dc64f8377002630345e9841111ba03b4489898313f304cc1c348dd9a523ba440a81350026207c60287891b360bcc4c587eb06ee30342088b9d08260d541ed833305160ecc05a8143033a1df406d8c9f06e240141bf805516de19840c982070f660b8c25389d10f061e040798c2501b2156446dc04500391df609a835505e60f6c1998d29114e05dc7748c9f06ee004c802898b0742167c2e980b90efa0a1440f828b0fd60ecc0ce867f029a24c448a80ed07060dd46028bd317da2e743c48b2d21c91df605c85d30b3e1e540bb869d0a7e205406d802b06e2237c7fd89170fc203b41c1837506fe2f4c5ce8b6f05da17e425681db80aa0b8c908413586aa0bcc1ed83331a52229c0bb869d1dd214fc40a80db0056327c1bb8013200a262c05b87e103b6174c05c877d01da0e0c1ba8135024e0dfc57b8c0d17fe2f4c5ce8b6f14c623fc4ad801907624a049548fe5001e075c42a88db0cee3e2c8468a7a91b7215447b887d0e7a257c60c84c314d6286c3e4401991be24cc5e9859f0d3a050c33f873d029a2fb439d819103321a547f693670e62006408b8da28efb34a41ed88a71dd214fc1bb900513160bcc4888917125a237c531828b0fd6300c1d984150cfe05320edc35505e60f6c1998d29114e05dc774853f0056327c009900513a2076c1c180dd15ee2ffc3be936883b70bcc4e88d291dd202dc3f0835507b60ccc45381770a7e00ac1bb9005131627e45778c031ff60a2c3f583b3016a1e0c3c088db11ba24cc48b895b03b612f407649f99a520f6c45381771dd214fc015900513160bcc53189f911be23fc499891712b6394c95486a91941064e442888902c6081c0c991f0994334a430e83db114e3ba44c582f30ba603844e8814d033a32820edc413082a076c72a4ca1a65232bc90581da958b34a41ed88a70d5e3ba429f900513160bcc5628ca09c8342cc9944ca190022742281cd291dd2172440f83db1c66229c29f873b200a0d541798ca1190a141c39e8cc1128e140c00387d30405140e29f900513160f6c1798503158a27421bbcd291dd220541bb45038f0e207c2814dd188ae479c55c4d5fa302058a686c27f180a2744413877717fd32a638c86590b6a41948fc862525a617c2149c8610525309657b8ab318491036512898b15ee2acc5f68b9d2042051c0a4893d081a207491f4c5f919646d4930859305d6112c8ae876e84ff09fc5f64ad587062d4a1bbc37715aa10bc216801d0b26217c4384ad59192513c1bb427f84fe2f8233dc2ed0f763c4c43d84af095a1672330c2ed0722095a1bbc661008e004c80283551a520f6c44f82f31dd2229c29f869d223a2b547c5867b15462f9c7ab83771982207c4a388f718be3214197890501b617242cf91df017212b42fa8bbb0ce617f44af800f0faa080a62fc047187f0e0c5a643779a52011c33d8be71eae004c1ed88a71f16198456a889f223a2fac61f83770f12))) (q (q (ReplayFast.packedGroup 6 0x1cf639e88909223515c9d2883f19c9200632b8b028e7b193c581453f82a601da281c0f7161e1dec05080a30a0503de07b8b1f0a7e1cf459387fb92221d063bd87408e7b174c58387fb214a0e444a08b3705da3654a2b8947157114fe07b8b1f0c862c0a07bc801164e4d4c2e98b0707221cf4585877b0142028c29f8b37125e22445898a4f19be358c07f80f68a7f2004593877b112214fc527492f8ef6401467348018ba62c1c1c8873d16161dec4a08b37128e24bc400830b15622c4c59d801919cd20062e98b071d7617041b48367022e046411a8f73003a13344008624925f174c583839112822cdc4a38931125d251e3fd873d1616174c583840b083e10ac9fb8b13167600645348a9105da3c4c4138b2e92831fec2e98b070fa22c5c41c9456926303cc444873d0c5e2c0c327865716362c5c24f8ad1241d24be2e98b0706d20d9c75d8b03023208d47b9864f244a2c6a3fdc05900b601e403d807d00ae4af229fcb031416358c39e8b0b0ef6028405180a70caa05043a880e70dde2c6c6db8c110a7d1cf63fd85d3160e1dec05080a316061cf459387cb1656494406d81411ac6293c1c68e1b1635244637886f901d523766338625040a1702400c65f21490e361c6916a8ff7174c583862f1606195432786570c862c9c58d8b17163e45dc47a89cb003a4fdc8d6477b8ef64a14585479d8146029c37986a31d32229a3bec3ff1afa32923bdc5d3160e0dc43bd8b0306fa2c3c3be8b3706062c9c9a9807d00f601e402d805700b21e743598b1b22d64af23cec77b164e0dc42e98b0726ee281c69487cb114e2cac1ea8cf48efb0bb46da83ff1b5e117c21491c08ef71dec587837d16051dee581838316161cf62e98b0705da1f2c59582131b2a47fa1a4c0f3093e0d2238cc30b22e9174e2e990748cff293c50593768cf72ccc32b86430c9e2c5c58f8b1b0b36344438c91cb19164f0c0d48d6a8c9b0c0c582463781ce19346e145d399262c2c31b85d30142028c64c8cb116064ff458f8b0f021208ac71c46378ba632645818b1f0c6e326c58d45d38faa2c5a2afc49f0be114fe59186f31675141e14e82168a07042409f440d95ce39cc57143b38f12329a1c0c30321b10dee184809486cb157c3a642c183921d9413fcd4d10ed08c65fd864717ad07f60b78c02832709d41e84191872e34120b7c0c325fd043e03b915d1ae5030e67d8940816b12fc0848375106e01747188f010972376c74e93b480730ddc00c80390026406a01cc16f021e09041bb8019016a00b4802898b1a520f6c1798bfb197e3ba4453828f0a7e237c400893313a2030c01c800b03a648620b7c3770032004c606919106ee00641aa83db05e60cbc05a81f11a52004c606923d01b62d640738bd71f6a50ba091c6651e35043e1bb8019002630341aa8d2907b6229c8c88506818734a41ed88a7016a262c9948caf03a619fc01c40838e36007201cc0b51a523ba414783db114e14fc802802d11fe256c47d894711be24cc4c582f3040638cc95480c3029a020c0ce8e40803334a41ed803900323884120816f024632fc575810e824734a41ed889f114e44742e48e2104823ba429f80b5051e00b4802898b06aa0bcc5a68be707063d2c23a8ae511be23ec0918a451266251c71981fc82df00e400c8e211a520f6c4538ee9102a02d40f88ccf0cee05bc3ca87bb0916064c33d8e21048234a477483db114e14fc05a828f005a40144c5835505e62f345a481911eae0e0c23a8ae51982237c5228947126607f666382031e9a0dea0b7c677003234a41ed8039114e3ba405a8ccf016e1f840b78fcb0f4e06440c9c6b3125e2d3a0c8c35507b62d241c18475024505be69480391dd202dc3f086770032388412083db114e14fc05a828f005a40144c5835505e617240b79291065e141c46f88ff1002245c4ad89d11ca602e4091416f8b6e172469480391dd220541ed88a70d3a02dc0cc87e10032388433b82ed0a7e02d4147802d03e24014179839101e6093c11980b102462b1c5a78b511eae07dc3ce88fb11ae27442d58b4b022e437a091cd291dd20f6c453853f016a0a3c016900513160d5417983831e96237c47f873d1ff624cc4ad8ae503ee4aa4522814d198e3d3200ccd290026227c01c8ee907b6229c29f869d016a0a3c40a802d03e20ddc802898b05e62d547c58bf70cee0b5c7ab8bd311fe256c0918b6f10020bb44e8816f173a0e4412b824f00aa08cc83e8bff24ca07dc7198199255202c400c416f816a00b46948ee907b6229c29f828f200a237c499801313160c5c1d08f0b018605344ac923325c1048e18b824100fd00e605a801307b60bcc091803916aa34a40f881fd17fe0d546fa8bd306fe0cbc06d8fb5201d00e6009812316aa00e444f831707422dbc0c88b9d06ea05ba0c8c391046105be091801316aa0d541ed82f3065e039c23a8f4b15ee00e439d80b5005a40144c58d29173a3c2c208932903a60a1c0b788a9032223ec39e894711ae19fc101877b13a1064669483db05e6401400980b50072048c1aa8b551e9611d419780e717a6262c5ce8f0b08224ca40e9828702de22a434e80db062e0e8429586ad17da06444988957029a020c919810521663a04535922a832316dc57b802d128e235c10184610f2a457a0b7cb6f05da2bdc0f8881521a6515c02a82511d22) (ReplayFast.packedGroup 6 0x1bbc575945515bd002657b87cb15de140c57387d31596001c4138af30efe20ec2d489e7134a241452782ef00120204567400995ee084c853837113f62b1a003c00715f61f2c57787d315961f4456d850315ce002456f8d9b20fa12b48d587750426084456780810b52010484391db0c5e2bac56890948103140c573800715f6001457f85a9007e01044f389eb13a200e450e82f115ae1f24569884911d900262fe863513be1aa44f38ccf1ca2122c3dd8213159e36f456340078f962bbc3e98acb0fa22b6c0028aff0bfa00fc0208839115a453c3ba800715be18d44ef89eb143a1f2442488c52002231c439847b0aea0b12003d07d04223bf2002c50315ce16a401f803d00821c0430b89e713d6333c6948a1d0e862bcc0028af70fa21f4c3e58adb15962bbc3c488271a92366c5678adf000e029c57d40078c6a16a401e80410d5217541f38327114d0016020803f0a062b9c2d4803d0e02185c4f58a1d0e86279c4e38d2901020024003800514e6103457580b315f61a8c34186850ef63cc44538823104205ac37a477b8a062b9c2d4803d00821c0430b89eb143a103457580b315f600fc3a189e7138e34a45398746881b01042818ae70b5200f4380861711ce29ac2fe840d008200fc2818ae70b5200f4380861713d628743a18af310921dec57787cd0f9e2b6c7ee8aca8ef71e244138a7910e2164c736880a8e8f015c3518f31114e1a0c34282910a6605ac7fd467f8e021bc4061801715d5140e2818af70cfe2bac31d804715fe010401e86f90c2a269452787cb15de00fc4f58a1d0e862bcc41387890fa62b2c6a48acf15ca2b1a3a0c7d115b519fe2818af7008e2bfc2fe803f00821f4456d867f15be18d44ef87d30f9627ac5658aef143a1d0c579873d904e515a33fc50315ee1f4456d905f0ba71f2c57745038a0632ec01945038066011c57f803f00822bac37c850313d627bc4738a1d1dd629ac3a18af3158e236431e840b0e8e011c57f803f007a010479d9135159e34741294503808e2bfc57586f9007a010430a863d158d0a4e91c8bb90c962f2209fcf9b170103de13e827502b2053c28c807681d720a409f80f701d622ba09fc0b3105e2ffa07bc0b3258903ae67288290166165c0538bff0f9e401c5b740a78f12453a050c0b317d901f661585c5117501ee4bb83db14ba25bc3c940798c7a3cea02dc6bb1f6100a602b80292062014202cc639189d015e2e98b0700ae33ec599405780fa01ec03c805b00ae016495e813f0ba62c1c05382ed01d62cec050926121a63a4421782928143174c583813f01d62cec09b8b1701422c6c1768d95014e087c07b8b0f0ef620f4400915d160632a458f85030212248c41b8e3106be4dcc58540eb827e028458d85d3160e0bb46ca80a3166e029c10f80f7161e1dec0758815107a36948ae81cb02462c5c400889114b229141ea8837194a116c585840b23d915ce5238a451a52331c4528e01117913b64248869154a1dcc377862f19c222ea075c5d3160e0bb4053821f01ee2c3c3bd90d31e2621ec4248e9110da2c4c17c92c2814720e4672931481431dec39e85d3160e029c10f80f7161e1dec05080a3148a293c41b8d6301d6249c5898def16162c0c073864f028103ae09f85d3160e0bb46ca8a47199e2cec075813712762c5c59b864b07ce036c84b8b0b01ce2c0a09fc5d3160e0bb4593877b0fde2cdc09f8b1f0ff613b440a8da50cfe2c6c3ce8b170ca222443a08a59148e29141ea8d29198e3cc44518b2301d61a742b986ef10f2212445e840b24d237b22b9c5d3160e0bb42ce82471e3215cc4e6837b161600e458981571bd91e7632d84ad23562b4233fc77b0c8e1acc33f8e1a89db2c9c2e98b0705da1fbc59b87fb027e2c7c0538f1321a64c8c43d94171d221e742768941910a1704497c1df0f691e768e994371fc62cec59183d50f3913b62768dbb1606466c8bf8655161624bc58947fb8ba62c1c05380f710764c8c43d854b0f76081c11f47ef8ba62c1c33dc839200e3b7467288ae8c87164c78c8768814f029c85244038daa42fa09fc63b0ff504de2cd8ef70e3a35a4a2b82ed10be00740e484b520ee1dba094d1ab20e1029e0948b130ef6174c58380a10146029c5818137166e0fbc69793a516362c9c9ce8891149e358c50581410ea6039c34e8da1161504de2e98b0716061dec09b89fb112218bc9a9864f0f962c9c58d8b2b28ae45dc41e915d20e104de2e98b07160604a4589877b111a02840518a47148a293c6948cc71ac6282c2018b0b0c8603fc09f862f26a62c9c6b494570b3619ec42488151676228c09b88ba8c872c0c05180a70c862c9c9a987510ea6140c37786a30d662c7c5918b1b0b7a1fba321cb030ba62c1c4468d690b3621244a3862f0c9e190c33d8b1b163e2cec5099177217625024a3cb0301ee1dec05080a30a06050458f80e70cbe42ec8b38b1b1676284c8bb894191761bbc91644038ba62c1c0948b1300fa01ec03c805b00ae01646f792bc8253100c59b89410ba62c1c2018b3705da03dc587877b111a22449a987cb164e2caca2b8ccb102a2c2c58181d9200a19ec09489790e7e2cea4a0c5d3160e0bb403e807b00f2016c02b8059148e00e45858ccb2579100e4a08ce50806174c58382ed1b264d2a4a0c8af0f9620e4595493184260d044438dad0611)) (q (ReplayFast.packedGroup 6 0x1a36257868c984b1e244054c238faa2ee2608cbc517f2194433b937f24f52cee8a991fe966f03d437093d500ed2cce442918502c52cc63e98b60962312bc2ab4abf836e379a366d1ab16211a3641d87ba8a9f08140c84199a1860b2a0b0c7cb0125056e0b08023033243ec0ae85b7008e108ca23868d166237b498f854f0d3a1b3436583eb25e20a6c14a8abf0352056c31684570c5e06f41b88b330cd2505a599cb3303da29745308d6f141622445fb8a670e992cce60591f717c62fe44488d8714692afe211815d166237b436592f1157e4c7a598c68d0846511c0b0802302ba16dc5998ead0bf22cc40388e70966706b4211815d22de1b2c9788abf852a3a5a346c42302c205742db8523157e45648b7827525e107b605b88a282c305740b08311263e108c6a3416182c20c442db81b9036e1a345998abe82c316dc188809902c206e40ae83d321ae07b444541b5981638cc5ff41998b6e06d40cc85ee966705741e68d470a364b24773807683332ccc4138c3b033209d48b74b33894e1e2c0ae9415263e2cc601180970b6e45bc1408abf21c2145c8bf45ef890e4db486b41b582ba06e498f85b70bde2cc40ae81b9263e06d42db9247094e209c188903501b117be0ae81b91bda4c7c2db85ef16630264a0a92ad0f160582597c78b0f1a473a596c5c302be1a62595c8e3117d2c9e21588ca964b15b44b14afb903e207447b4a6797ee2f848fa86f1008e2fb248acb0115f91a865058ee4845f194c1ba82f114d629a45378e811a52282c0828b1d114e299c20b8f51045e3a121a6c5c90cd22d1c5a78a830d4618e41a689e711ce34a45048a6b114e2c7457d434d85e21a8c31c8b250b52409c04e8a210e4e0d345348a6f1a52282c7ab8b1d0d4240f21a6c10b05e22364520805f069a241c4b7891511ae0754674833107c603b202fca0900bd2c962d48f9313a2259420c89e7140e29a48d3805e96472df42d48b7e8dbf1b7c77e8ce520192c7e67f8bb895d727d452e8a6b0d0a1a0c57c8aea9637233c47b4b17920623da589cb65265a2d6c59f8b6114ca39e46ed4b0f9ef21f5425f8b3f16da0424320877f2089180e8bf8456816b08ac25f8a0d168e180c9eb405780ae02d2585c05718492c1e02b8ffa960b015c7df4005800a015ca134b03800a015c786406b800a015c0354aff800a015c6414afd80ae00148bd48d5800a015c46a4afb800a33b257bc057000a35b20b6c057000a05b22c5c00500ae162a579c00500ae30da577c00500ae4332575c05723c1247602b891c95cf001402b8cf895c7015c6604adf800a38aa56dc0051fcd01be002806e95af00148ec4ad380ae00149a446c180ae1b02567c057220d2b2e0028e5a8e1b015c002870c958f015c0028e3c927b001402b893c89cb001402b84e493a7001402b89d2958b015c8414ab180ae45ca552c05722e129ee00280571f3129ce002902894cf001469941f5800a015c0fa4a53800a015c59249f980ae3992273c05709cd277e00290409397001481b498580ae40e24bdc057000a41223dec00500ae1ef24b3c00500ae38da4acc057000a3f924a3c00514a5156e002855a9263001402b8fd08023001400848d3800a234a48cc057000a246246bc00511ad233e00288ce9247001402b8c22920f001402b89069207015c002890291c3001402b88e091fb001402b88fc8113001402b808891bf015c46f48ff80ae23fa031c05700c523ee02b88fa91f3015c61e48f780ae23da471c0051f5508a602b82289003015c00288f88ff7001402b8df08fdf015c613479391ce376c7fe477b81662e7a3a0ccc311c6405a37ac4bf0c66239233fc3e91f4d185e6fb854721e117561b5913906cd174e0d992068adb4a645d84503981a2ec45ff8b9d0eee3bba206c8130af64ac201dcef900750d7e92786288177015c002898b05f230ac57c84110e7e43b40cd856d1fa2022405f80bb12b6274478583b50512415a02fc00514823c0c02f403f80ae18d46cc803e8107160c4384041875e0ed40b58958807f43dc8b9403d8e2e020a01dd3c30039001e184927c800b001457180071c2e2b7c01f803b007a326444a889315b60dc431787d5158e2b2c6808e5f15a62b3c1788eaa800f2b1c57b800715fe0014571804106be3be48da435f800a3d645714041800a2b8c0038aff081a2bcc3bf8503007e00f457586550fa62b2c2e98ad306be01043958efb15ae0be488988908083001c57f803f0082232c4248b310f910d7e01f803d081632d41af440d90b210322e9c00715fe001457183910bca1cac6db450386fa0e0c1c28ad3159e2b2c23dd3192365103679f91b5118d0c9e1f4830521a24ba43954007800e2b1c0028ae3064e2b3c3e5840d15de18bc32a86570c9e2bac56d8adf22ee1e7425690950422399a206c383007e00ec01e80410f9638145778a4d149e28746b18743027a2bcc0738789104e2b7c6cd8740864f174c162c213072e0bb412b80a712620152053c39704260bb412b919b10761eec255805481031e2c76340098cb63fda003c7d3159500162818ae70b5200f402080070cfe185c4f78eeb13ce333c0028aff002e2bac0048acb0faa2b6c64d8ac715be404c6498ace801322541b88d011cbe2bf456740078a062b9c2d4803d00822bdc3e887cb15b62bbc003883d0012421c30b91db0c6a) (ReplayFast.packedGroup 6 0x33ec7ed4169816a17247e48cb10026047c02380a10b46088435980e72026276402e89a10d061a1427f814319f6089c70c82531cf610948688d01240e09741568b5d02d21f3c5cc4169808e1724946816884bb2e4c178894d0efe21645ef4169808e02842d182ad11ca4a8c25b84dd2182435c2508d10816b33ec5a58cb10b923f24009811f04421acc59f87cf16a202d43bf8b5309ba19b205ac0470142168c5a18a8316822cfc3e78b5104560bc42c489d1110625944b18e1d22ca25e44f389f513b212fc05a87270d063f7ca1c84dd0a5e2b6c0b68b531212098412e8afc823f32c4032406f8de6331c4d088bf14823064342819d11a901962e48d7304421acc061811f14d234a445186f30b46271c3418533114e0a44342816b14de282c037879500ca00bc2328063135a126c32284e3013d019608f8a6b100608842d180650b921acc86e85da823f088406186f30b4619dc03780650b921acc08f81690bb6122c53c8c931cae4d1a0b4c5c921b9047e06186f30b461acc4ec88031342297445188a701a30a44342816b102a1a0c29984ff117e22ec520819d10921f8c2b38c25159101be0328aed0142264411080c30de6168c359806f14d629a44018d29138e228c0f688a70d061a1429987e102d60a440688e69152e23fc3bb899712ca3bbc17883e480df088406186f30b461acc45f88bb15f2102c424825300de276440189a114ba1a0c34288a302d207b2037c0c304421bcc57c82531176212445f840b0b461acc08f806f13ea29743418685114605a645384ff028620541ea88c280df088435980c30de622ec08f87e11e9e29042d1806f177e19141b18c190bb6248c24689bf13aa143c34190a3138a20945308291114d01be7a786f31482168c2e48e69152e1ddc60c890721ba01ba08fd3e51cd21e5a068caab160d019644a85c900663264397822119f6030c05086f30d66324c03f8fc904a605a445d88bf1092102c75482eb05ca047c45184bd102a0f5443880d10b2e164422980650039047e3798a410b923f242d18a5d14c2200c4738a0b27a2323c83f848f0eee3d3c037890681a3228c0f688151e4e21c42cb859100ee00740a781bb079a047c06841698de6168c3598a6b14d205a440188e71a52323c2ee907f114612f49b78dc4912b326411080c30b9200cc05086f30b46227c37186b31126324ca0f88950c5e094c48f8a6b14d205a44018d2923ba323c2ee88a3097a14f46e2cab11583039c002491f8c5e1bcc2d186b3117622fc424840b1d520bac1728453089a3ccc7878077123e20547988ac114ae036c4d08e95031d247e48f8870992f325c15644dd808e3f5a110cdc51932172401982211fd6004c6498cb109b937165de8dc399f649e26b9c0330141137626e8b969ad70f7c4ac4d4b8de63adc57c4d458166198a4abc8d712ad198e3318c0119f63b5a350ca6b0d4229ba65ec159079905a653489c714d6200c35585dd02d21a12650ccbd12063ac2624ce830e7d23168ae85fa8cc733ec5b893c9193232c45cf8be30cc62d5c86a8bf923ee224c334803317aa231462446639962198c5cf48c58d3a44743348ca08cc7011c462801717f2224c331866926fe2f8c88e8bd516ae31268638c931711232e0ef8238918b33ec9ef483b812e10e486045bb8f163b0a1c9c3071c2907a641d8d448027004c0f488b7189107a6009829f1ad61bbc0618fbd008e16ec11082530efe324c658813f220250c2009cc93027e1bbc0f48f9121a2094c0098a1912f20bcc14f8d6b19f6326c4628cb10b8a089c3bf8c510816232c4248d4b184507a667d88c5027e011c03f825303d217141b982f1053e16dc0618d6b0dde212c1158e8508161f3c8f78487072637149ba4393910e35ca0f4c5b70dde0e4c20f875506161c640f4823905920f4c1e5815f07d645bc98b429f8dde3194061829f04a622dc6dacc93283d0a7e45b8f910dde00cc64d829e9b5b25544914d8782fe493a6bec0e101d22c6a6b9c78b02be4d626b6c90315f523165b488c516c935ae5fa8bdf118b1be437880c3008e02822ddc8c9118a10e442f924c853f056c2db919718b63534416827526c616ec40791cf048e0a7a699c8850be9174e2cb84fc873308fc9c9885d10190c9e1cc80171a32434419385d31cf5347643b85930b323e2400e421b80ea0bac13a90f104351a8640188e70d41183e3079078911b1e2441387b50f66081c253831126e91eae52a911a89671e2c3c688851b4a1eac07881530bf241dc1e640a199f62d9c7f484b319f6223464d8c99169a2f646498cb116fe2e5411380a105e22f2c00b8be717de447401890c707b61bbc8688252896722340508c931f6e2dfc25990d51a3912ce4468bbb09662fb268ecbe7193632645e5911d169a2f647c890c69a231cdc1884d0d860a43fa680c09b012e1cc2203c18b080e0d0a67fc37918a133e634289c713cd1a965808fa10d4933d667288b499db33948f94ce984c6097c57e4cdfa28e0242653cca7141a18e45a3460f9dbe46ec3074cdd8afe458a2eac06313590c3618685d4999716042694cc181e6045c00a4cb58d721d32613cc270a1d32a64de88f6994f18f45064ca1895a3e7424091ab00a5284e32d8a12993f16d47634c8380ea4882627c0910be930f61ee8b04986f364c45a8efd05d6381a613c9bf1245)))) (q (q (q (ReplayFast.packedGroup 6 0x21a4435881501422fb44518a5d1ade224431787d70ee615dc3b890771fc6116c169801c8faf195c0508bed0396356a32bc0a117da195c5dd945715f91cf67b18cf48a7f0bb46ca442d8e7e041408087ee83f310b429f87d703f21cf23ecc59b10e11e1615a87848faf2fa40508bed0fae1f645dd8d6916cd14fe29f859b1141195e05087d117d914fe1ea891f17de0df40508bed1ace2dfc438881520ee14fc5f48da503960fb43b98ba90c5e43ca29fc91f17de0df40508bed0f9e2d9c6b48b4d1776195c52c40f784f609d407b801d0a2a452c29f47858fe61fd43c285310aca32a4286442d81422fb46b38b7f187e102c6b38b7f0e7602845f6842d17e2247c5f788790b26166c9fb842f17762e545d48ee3007225e45238a690f3e43b4448863f00d521e66bb8878923f35dc43c80a117da166c5dd8997227510be2108f48885b35dc217842d123e00726bbc2ed0e7935ce5ec8b9501422fb45a692031e8e29226b3c0a117da2bf40508bed058a311a6adcda5188d34de176839708ad335641088f8991f03e48e24c8387160c0c9fb8455248206a404b88cb06d931a69138c4f03be0c321a0c303012a1b5432290bf0ed20d042228ebb189f058c69b872c91e3081419f81630be90d06181809505da115c1a093f7040a4b540b189f286fb1cf40508bed11e20df45ca48f191e22bb45f48213014e4aba1bec37d169928be4e78364926b325496f48f181422fb461f8b7e914302845978bec8e7b30945b346bb82ea2b3a2eccd870795159e29c88f889272b945a64467932a1cec64482af886a0c2c42f92071ff206cc2ec41d5948e34a430e85c9063e0cac39e86bb0ace23c45a68aa301422fb45238d290c3a23ec15788ff12920cac18f8a4f1ac6333c24985df08ce0752249c039175217244b3849316ce014451792968e7b291c694861d06aa333c2e48aa3114617742f190e70b4a14f447d8b4d055e124c24d4357948e0d5466785c906ae22846b39391066115a63c188d686af291c1aa85c91ace0cd2088ca4706aa34a41788c4f022204ee1f0905306590446088822d154602845f68bf1148a331c41b879f05e2291c694861d149e358c2e487c30f7e22f44b18357154a272c6b38b4d0276306449a4111954602845f68bf10fa62d9c5228cc7106e0bc4876879f148e34a430e8a4d143a333c71881111b3e30642b487cb0fa22f9c3a18be917761cf45f541118b92240c49188fd11ee159c49093a1114640ec29e8edb0221313e0508bed0c9e2d32623c7cb17d130960509022965f1f445dd4afd8fa62d9a576c0a10f962fb2566cbe9008e300a564c891148a356c9d08b16952f02d433149d58dde411c7c849918f1a35da3eec1630be217d425480f100ed1cb60b18c4e8b8b293c505866d091e235202fcd6f0cda017a1fccb9b008e311c2e28b9f07f2258c3ba8779229e2e622e2cb9717261dec5ce8047172a26842e28c4716862a3c35186830a0a06547068e0516ba1f745ba43f9a31644041fc8dea832b291c4e38d290d463cc4396819492330c24566477b8ef633ec5ae8c9b25c51dee5c880b50ef5040e17b810301ba41ca3fbca3d01b63fda3eec2c502c1156e5048a5d14d63c0c3a488a3114e156c29c8ab08c9721f43ba80ab9a52271c0554439a63636da21bc96512310fe68bc83f8876f10e421b801d10be20a4634857b101e0edc45745d9a33a39d41b741699df23bec00e872b1fa9003675f8bd28003003400081688acf159c35686a9153623e22b3caa317961aec47c41d58c9e039c1c18355199e177435d85df063e27442ec81d509361f741014493944a0d545e580a117da039c3eb8be9070621f444085a50b4e4a2c7a5833107c2124c66780a117da0e0c5e5864b13222242249c1f11546122c24987bb11f6018c40a882711ae270c5f581d30fe61fdc2b391269323291441b835501422fb41c18bcb01ce192c44f8aa30bbe178c44085a50b4e4a2c34e911d0d761af419883d507c205b447d8b6711ae07441aa80e701422fb41c1833103e21f5c5f484d700aa19841768b951b2a09441ac89910816164c22d81f903923a424c8c039175202845f6899105da21ec6d281cb274e3a5c9c18f190039265e41c89918fae2fa248fc59310f12396a2b867089770bc425d48c38f1a221c52a8217165e320a44ac4ad0cca166c24284fd0422014a242c4ad0cca166c8ae812909091a9e28286a70d0519b65278a0b148a331c9cf4645871616642c993f7277d17564fa89c7100635bc5038e4c8a83196c66a41f985da07e486944f99cae2db2271c21120f9123635b84f8859f290446a425d970a039c5a9423d92da29da05acc93016903460c58772816b02d4068823d0a81034605a8d0f19622bb405086a90b4608f405a80170186224c317825d0e0228344f388e71a52271c53584bd01a2228a12ec23d19f62c7a11ed0d5016908ee11d823d059e0b4462042278f12452413e81ef101a0b4411e411f805e00ac2f040b5992602d408f8c9904432de467d9308823f047c67d8cb1016a089c64c82210b924374023817904a637243ea8d9082d3175424d40b59962004c08f80470142168c11086b30b923f2405a816916ea2a2c5be82ad0212279c4f78ccf138e3bac2ee85db0d06037c232852f04ba1e5467d8b5b0faa0de41158adb05f60d7212ec1691706) (ReplayFast.packedGroup 6 0x32ec374406d9a6617e43348d7480d303341e1806d15e2057c0b18cc502a603241e283b9085e499c42d8c9b19f63bcc6ba821b101e01a42fc406d819a0f0c57883c518b61e442db8f8300e63dfc0368c5b0b6a10942db80c3019a3e0c1e1842f030205ec054859f0f222bc41e2814318ee103427f85710ed63e4434589c714d2383a066c0cd18b609f41e092f5085d0f0606691cd07da3bca0dcc27d20ee185a066c163019a06e402b840b19620eb42178423084a198c06183c1207e11f43ba83d522fe110428a88971a460484333872f1d1a163c3518c1a878310bc578878f0a3e0f0442d881288fb32c421281b9084610bc0b1831126da40fc1e882750ffe2024402879b01b2048464d847c90f3058c090886b8cba4aea3cdc0f1252a01dc2c785750afe1e6c8ae85eb0fef419c397479b8aae17b483392150e5d163e6408c9b0b1e47aa066c30515e20fa493391cd019a3fba3b5c6670ed515162a285f8837316dc62d85b7085e28ec29086cb22de1a6c8bf827503720f444438a5a8f0b31f43d4472783ca1f5c79a46fb8f9e2f3a37bce710bf11b7e1298bb08c77030c60645058a16141458d436b86060dac73b80148c0f23e488145cf8f223af22b3ce03271902ee6b282f90176002c49844938dc21ebc96343b79dda248a054c0a902c50df6008895c857b4ae424c42af8f1637520fcc859076e231a0eac2f711ad06a65238a451a52331c40088ba81430fbc21288c9118e481c7f1886b1e6d015e0508bed188e228402b8bef01422fb43e98b6710720bb44578d9719c9044636f90bc80af359c5bf81f917ce02845f6837d00ae2ea4179803907b63a9c5238bcb057a0754317865115861f2c34e8bbb0b6a1fdc5f4405781422fb46238057014204445e581a903aa29146638bed055e2cba183c2b911a9091e405824710e90abe5f881f9095a29e48088beb1f22395a0eac0a103f22f9c5f682bd0ca22b0c31d87cb177615045f441a9814207e46b38b7f17ce2fb4249805717e207e45f3869d03aa1bf437f8111179602845f68d6716fe2a8c5238a451a52331c7ab88a3102a1f2c5f481a9172a0f944818afb17d61e246cd8b2e835302845f681f90d3a291c69488a707aa107c3e98b6725be4a5c0d48dcc83ab015c5f883a103f2359c5bf8be703aa0abc5228cc7117e0c1c1abca410b890abe05081f91ace2dfc5f3849317d907565f881f906fa2f9c17881d51e9e29ac74081051699075605081f906fa2f9c5f68aa30b9e22445238a45149e35bc6948cc714163c0c45188a7183229043a483e10ace248a02bc0a103f20df45f68d6716fe2f9c551803b17b22b0c4488a45149e20dc6b181d5055e015c2d685ab0dee1bec30387ef1c61015e5ec85ad0b560d2c02e883701422fb40fc8ac317ce2a8c5a68d7314ca3a7402b822b045a0cae3f78adf2362354a157cd6716fe0754178834b014207e45f6837d00762b0c4488a4500ba291c5ec8425120a2fac95286ef240618420eac03b03f22e543cd899519121f841574111865602845f681f917ce359c5bf837d1c36291c66786b31a521c9c32385c91546228c45383e10f0a279401d811106ae07545ca432b81422fb41be81f917ce386c5238d29199e1acc3238d6716fe228c453853d0bc60cac1abc0a117da0df40fc8be71c36191c6b3835716fd1e1666789d10bba1e0c3c08d7c8e4f0c8445344958202274a1f2c417164105c61488993139228ac1f2806102ea05c424a882484330fa4182834706860e5c10c44958bc612541b244ed903e0f7452c403b80764214395403ba21e00ea233c3ff1ea50d9e1c5830306cd0dde2e0827d25e90af60508bed06fa2242085c2bd0f0902a627680a90dde4d52054c4ed01422fb40fc85b5158634bc5f7837d1122291402e8a47015245dc2cf8beb039e2f9c551861110f22dfc1bb8ba90216119c5ca410b9122291402e86111ade3c0c5278a0b106e291c1aa8d290e4e292408582f112c64bac20288d315ce24dc528487981fe13b42da8d81240513b60508bed03f216d4561837d11222914054917717d62fc40fc8be7198e50b2054c3ad060e02845f6837d01522242183c1f917ce02842e78bec81532fbc0508bed060e311c5f7887909da247c5d4842b0151247e13e920d104e4bd2183c87909da2bb45f4922f015210945d440a9972a291441b8a4706fa21e4276840b0f220ddc17c8b7f06b60c1c054920290f313b4205879103f22f9c0508bed17e221e413e837d123e252c5228cc7117a21244068827188d252e1be81f917ce02845f688910c5e19443e58bbb229a2fa248fc5b522ee2b0c6ac487981422fb45d48879188d13b60508bed188e1e44011887917523c9c964817f1ebe13b42578a7890f321e46978bee90f30e840fc8be701422fb41be894b148e22443e8891f0c5e18ec41388791c7d252e01c8b7f123f02845f68c250f96252c5b3899117d121e66d98bba90d33c9c96481b3107705fc00f47dd836620ea2afc1630abe1f7241ec83d20f91cb60b1855f0e591fd618584310faf361c1e94657944a1fe2276d3411efd07e60fc865710d21b745f787f50d3a13b43eb876e89db07e42768bf110c21c72276c1f90cae1b745f787f50d3a0df40508bed0fae13b236ec86910d620fc6c98ce50dba072c22d876f03730b4c0dc858300391fd61be81f90cae)) (q (ReplayFast.packedGroup 6 0x1e664d80790faa2d1a03ccc9b19621dec11580c706e6033401b806d0166198c0098cfb05e2009431e810900f21f541ae8ed517823a044828a6b1ef2011c06193e51c9503360598663016a33ec0368bcd16d2326c985406d9a8a02d4036804b073a4222036ccbb00d9032665d8b7a818f02cc33180b519f6324c5bd8b5b1936485a054c1e11c7501a66d68266806f385c01b804b00cb02cc54b40379c2e32c468780b302f23264331806527b900960348025006e01b66a280b521aa4f72034cd45016a00940254037804a02cc33180b500962d8c37d80b30cc602d4012804b0f12209c03480c3006e212440685cf04ea324c10b8d2c80d302cc33180b5004a012c19384dd27b900de0598663016a009401987e11f5222ec5348d29138e01a40598663016a009402588271962089c01980371fae18642434069816a3ea43ca8bcd1536015c4f28746806f02cc33180b5004a012c41387890f661ed465885c1044e33140668216804b20d40638069006e058c96485b71e4e050c1ea88690152167c03680250cc60a7c63280c3024203246fb4121902a424c70740c981860a7c42484ff029e1a2a063c069006e058c96485b71e4e05fc00f81a7037221a4333876c806f009462d8037018e05646a640c7806e01a4578878f078e03244088479018e3a8c4d540c7806e2bc41e3878f0192204423c851918b6031c18281210dee20d4374414fa11e22ea090c03715e20f1c3c780c9102211e41828667241103267798025006e053c6a64037804a01a41a68af1060a00dc3fe83cf20ee032425192f0819317e40c48e70806f01a4012834d15e2316c01b80c902b617dc2fc88350cce04820adc4a3019a01da090c669018e01b457880250bd21ba428c8ccb1a2103260348025069a00dc0bd40c782b630ea01bc069004a00dc0c483cf100e04840348025069a2bc40368d1115a216040c1403780d200941a6803708f2201c75185f8806f01a4012834d15e21e3c03688110776224c334803726ba218c26987370bd2071c0c7403780da32c40348025069a1e3c4498c5d0cce316c408815b15e20eec949872f006e063c0e38d4c806f17a40c38d110376160401b406d804a01a465885b518b601b406381530699031e2da865d15a201cc1dc406d80da16d462d802500d2031c03b886b0192086c1a6c3111d1e40fa10dc5b5018e01dc435817b95e20c1473840c981922bc43c7851925a1031e03685b518b619740348275018e17c476f821b019b221c188847924c5031e03485b50cba01b406383f704ea01d465880cd1a8e221c1889263187611fc2df86e8819b01a42da865d00da031c1fb827500ea316c1de817b0199031e13a83cb079e221c1889263187611fc1af406d8b6a197401280690ffa436c1e78ef300e23a8c373402580d232c4620816300da09d406388870622009432e834d075a01dc56883b9893e129c23b8d8a875b15544f9434d9016307428c8ad100ed060e33484d2824317b4449402580da031c1e38311060a221c0348c4102b609ec6588e7b19761cbc449866918ba009473881830376007428f81211015009665880c7110e01a4620816300da09d40ad83111976317473d872f078e09ec01285f9069a202c28c851f00ee346c01b434d912619a4090c82712fd00960348c4100da09d40ad80c706220eec1828cbb112619a43178e7b0e5e0eb4331829f1962030c1e382ef00ae09ec3bd84a30bd211e423b8c1d00ee33ec0c781c7003a16142c3886f08ae0dc401285a9141a0d344f788e71dd628241ae809f22d100960128ea917b5031e0348c4100da056c13d827502c632c45789375198a20241dc83cd018e04842f885f50abe42442a592950c1e134473d83c30782478c39743c18b0a06ec01b41218166199c32e8663053e01a4620806d02b6015c9ba8cb115e20ee43ba8163198a1dec09080d91fde39ec06183c1182a0d363338109069a2d021e0c6670cba198c14f8057196218bc1e0877a8243199c32e8663053e01a4620806d02b6015c9ba8cb10c5e0ee43ba8163198a1dec07f8121036e233461683c188821a8c62b8b8105e21032063c06907720f3462093750eea058c6628af100da056c13a869d031a3bf48ae80770aa20f0406380d910d617dc07f8ff90c5e2334220c0c30cc60a7c658805700d21dec6168cfb08822a2c5be8b2313d22baa220c2f11d8a10362d490250c21031e036827b078200dc0348c4102b609d41dc83cd031a01dc2a8915d02c62bc47f792950bd639ec1e181bb0e5e326c06343c3889e225a1e0c069188201b40ad827507720f340c6807722ba4dd44048af1196202641e092950bd639ec2c7857f0fed0f060b1887901b10ee6036806918824dd4404816315e2056c13d827502a603240ac8077003a21ac1e0915d0aa215342fb866907710f060348c4126ea058c57880c900da09d40a9807710d609ec0ac801d1012056c69985f90cce19a42a583b989a21614463872e82b709ec13a815b232e45bc00e857b1fda2cb41e38d2080db01a4620806d02f6221c7b6831082f72bc40af83d280db01a4620806d02f6086e57880c907a505ee0368069060a0c4473889bb1a7d01b60bd806d0aaa151c407406d80d205ec751806c82f701a462081630bea17e4334901d1ae901b603b8fa300d201dc6208163110e1e247ae806d019b) (ReplayFast.packedGroup 6 0x2be400c8a688027004c2b744a380262392006c013001911f60098a66836b004c0da447980262c92220c0131e1110d60098a9487ef004c2b643c780262c2a1e1c0130a050f060098d8c877f004c6c143bd8026344a1ddc01309b10ee60099054874f004c389439f802649921cec01310890dce00990e886bf004c981434d802630e219cc01324b904ce0098132864f004c57042c980262dba161c01317ed0a7e0098ab28533004c33742958026301213bc013073d099e0098b9c84a7004c605423780262f0a113c0130ce508860098be08437004c33841f9802619d20f0c01317a506e60098b86835f004c5aa41a780262ffa021cda3084e010a0bec01302f9067e3418689033e44b20c7cb890d462e020c4c8212352428c503852d0e91060e7ca85a9017a41ac4d189c50d0905fe2d490e282f31f2c5a840c180261c8a023c013018205e45198859008e015c0b38c0b17fe265401d8be10b521ddc0bf88151cf6004c7c5856d21c505fe00980c102f2059c5ff8777008e015c01d8be10b5228cc5338859132a2fdc73f856d02fe27444d1856b13ce27148ad808f178613fc2c88f8d12a2203c14c801c82ff004c060817902ce2ffc3bb804700ae00ec5f085a910b22654519856d1346271404784ff12a205ee68091a082f321640fc8829196e22bc2008ce5118e151c8a841679cfe03045198c290182065c01d80c1008e015c0b385a91471059e519803b0182011c94481670f963f020b3ca3300762b0c42c80c1008e015c3518167140e40ac3a482ed2371059e4e386851a52192c65f83a713a105660098b9d17c22ba45d840d7a5ba032600992be806f00dc5fc40c18f122164413880b008e33cc2a185710b761492047c013008e015c5f085a914ce302c7c58682806b00d421a830b008e023c04b80c106de08dc16483cb07a6035c0bf80208183023c023809b086a1fd41668994811f004c18584350182011c04780c9006a3ebc1858047086a030404780c9006a40aa064c4350616011c3938de0811f430404785d881834a5c009803502f902d62ca84f6806b00d4185843506de02d479a8cad05923d6c140807500e20a54185843506de08e456e88850f1617bc00e885f234a15d443a40b5861610d401a836f016a079416483bf218102d6185843507a605fc01a836f008e369494b80b5018208e4395802303be05643dd8099128218b431384eb099d030601a929702fe36943ed830b086a0da41b7809b046e0b4416185c1019221d43dd854b01821674274862881930ce43d540c18a963e1c2ce40b58fb60c2c21a836f016a08e41688d01234902d6185843506de1e344974035886a0c2c02380350fae0f2a01ac035086a0c2c023808f059a4694a248d01022e188c3c58754811f43041408071249d00d621a830b008e023c13b8034811f47a40ac403584b21f6c05a91a5006a04640644035806a02d48d280f70616011c21a8727011e0dc40e780ff018222445238a451a52289402e817918ae059a0bcc84901fe011c02b8f9514422fd40b386790efe1fe20b3c8a707aa32ac42f81af00390306009804700ae2acc6028be11f16299c5fb85a91f2a279c47389c723521a14341881f0fce274478180c10a0903de0098a74816b06dc395811c806b23b405a8435061603dc0b38179006a43020bcc047249e01c40bf8eff1959059e21a830b06de217c74840f7816a10d4185804701ee05661e5883b07a503de05a82cd0193217c00e40c385ee141205ac099016a06dc9d491a4816b10d4185836f016a46948ce81b31ce902d6009830b086a0dbc60580b521ae08cc3f640b581320c2c01187dd275102ce1888cbc80cb203407b880a806f004c6058be315862882019c861003900960098ab3176230140a481450a09004e6498012802f381c45a40139126004c0198cfb008e0094129866700fd004e0328013016a33ec9ed4013816632c405a84d7006e385c02b80170cc61cec00980b509ae009412985a9194e279c01c8220802f019400b8d0f179a197405a8d7b24f1005e03280c3002e0322061cdc30169005e02b8017018601940ac802504a6351401c89e7016a0f249f680b5002e030c01282531a8a00e44f3805700ca05641e4862f12f20bcc26b8167112e1dec1b8839d082231445894159804a094c6a2803912f2005c0618bc902ce199c5a5877b112e10441ba9188816b02d40ac8065176d02d60bd81591932005c64988b71f7a32c43bd8d451f92009412980b500262f245a48b7b02f239ba0bdc02504a643546da4159993600dc012825302b2326c5de80171a8a059c44d866701861dec44b8b4722022de420883710072384a0acccb119361dec67d802504a60be45b08159168e04241bc817b00ae28844f78eeb1c5d05ee0128253008e312406141798072279a0acc63902b1041e2d4840d12ca041c513807882b7011c02b41598c7a2d1a0a7c3091e2e132455f8c8c819b239c2ad40c7866e47f203cc7f319d21fc2036c78f22ad00de70b803719f62d9201bce171845009601b8cfb0166198c05a802517922d9464d8c22804b033401b806d0166198c00980c7016a33ec658877b05e2009403c8b6d16c62a1c64d8b61167e2c3c6ed80470186239c090ca6b15fe392a03cc0c719621dec1b980b30cc602d41788037004a08ac03c803313ca48044e889791c4d))) (q (q (ReplayFast.packedGroup 6 0x1d142e082990e8a170440a88851a92014c164836b0faa034c11b84a109011c8e40a82ef0e461c541c5887f053e0b1416480530a0a07843a280810e4e2cec8cd81651bbe0e046308afb0dbe03bc4ec82ff08c22b5a040c08119811c9e14c87d5046e1c962cb907a8a0b0e2c282472387160b0c35186b303c216dc282cf85167612bc2fc85f10dc2366c64f8226859f1b8c129887f05de00940d382c3052a06e417986df006a107c31d85050e2a0b3c35186b303c216dc390805707a61a2427f82590dde004c8928e568e2b18bc060832720d203da167c5050dc606e417986df006a18ec20f8253069606bc4408025034e0b0c14a82cf0e2a38240f085b70e42471434483d50dde004c75247218b6e26ec2fc84a702be1e343aa471585e61b7c43f82ef05860a7c4ec8ccf1006331c6398a0714ba2774453880107aa22ec1e586ef08fa09642de87f909fe1a2a282c6e303720bcc36f80350c76107c12981af11020bbc01281a705860a5414f88150d3a14140f080c124b627646678803198e281c52e848f13ba229c30e83d515f647141e5890303020aac37680a90e2715443dd45058d3a06e417986df083e0d2c0d782ef0586205414b82cf064e03dc6cd907d0f1a134488287aa852f107c33f867922fe465403b83cb052e09c4157815e859f18ec17b82f505e6094c40f8881053e1bcc38985050d06271c5038a6913ba123c16788be8e27094c4408f5507c6295c1de89a128491b8e40a8f370dc61b7a388c8810de64c1445d467182be19c43c5888a8e1f107c1e5871925d2115c79a90ce8df719bc03b46f7913a0b2c05445e18f421782374c09701523e9a012c795073e009440a8f370dbd05b616186f3206505a627288bc804b1e540b48295004a0e7c40d8819102a1b8c0b68c8703720b0c31d86f30dfa1bfc14a86f714d62a44374807e8def0a543bc896f12ca40542d386f705561f3c16482ed24211bde14f8923078e23e40fb90608cd319a430c801c8dd722bc456866f19c905b640a82950f2a0e7c01281690dc618ec009816d190e1baa373c2650dcd1bae1338779245629ac4b78411223e29c440d8819053e06e437589cb11ee1e8c83046eb8ef209940fb86e7845a24220b6c795073e0a7c14a82c30ef2206c012863b02d2205437180130dca321c0dc816d223e1ba4318464986fe06ba0b6c34b053e0b0c3bc881b0dca206440a85a50dce05b44ef89cb130623dc35a87cf05921ba44608a6b100625bc8308e6b0f4e0e1c32485e28dcf18c413286e9118229a44c586e68dd3491433788ac8dcf0ebc1ea88ae8dcb168c34f8965223e27d42098415122a1a0a371c2f3190e06e20b4c79502d20e7a369c3f722411b46345927500ad1b3e8608d010d111b2e3e68236804b1e541cf802502d334bc0f040258b920304161815b0d3e168c14a8779004a0884174816907ee1e848b246318f9e0b22012c7950586056c34f86310b520a541cf881b0ef217f423e87a11ca245944ec89a10d0642e405086df05fe0092364c4c109223b82363c0df005d0ba66db81a30e550a0e0d6847283cf0ba481a887303ce08448f941e7859a0a0a0d6c895107a12120cfc9c72016241417e8505033d02ae35485a3015504fe09f81e7037200ec5619355035a224209fc15b03ce011c5c286c7171200ec5c081b915162df409f81948d8f293c5058a4500ba291c66781e7170206e40ad8d2f00762dec7e48b7d0d3e39746d88b4083cf06e40f38b5b026e11ca0f3c7d3037106b60dc83712282340421586c70e623fe40d6836d06d211740f382ed04711b1e21589f6832b16a45238195103a46a2362c85f164d1b0e18b83830a3200e45ab46a78b46432425e469b85e64fea2e7c65f007a007426588dc833f22040cf414f8df22a12065c65b029d01c603880ca80cb173c03240a18076028234cc0711cc119de33b87388d2f19dc37446958cee1cd2349c6770dd51a4633b86e4803f19dc00f40218cee0082347c6770dc5171e33b85c68a4b19dc29245298cee14a202bc69900ad1a2e34980568d131a5402b415f82be015a0aac15500ad147628e80568cff1b2c02b46798d9e015a33ac6d300ad19ce348805682a3054402b415782ae015a0aec15d00ad19c634780568a2f145c02b466f8da2015a334c72500ad199e38a80568cc71c4402b465d8e1e015a325c6c900ad18f636380568c531b1402b46238d86015a290c52100ad186639080568a27144c02b45238a46015a28dc51b00ad170e2e180568b7b16f402b45b78b6e015a0c4c6b70311185e53c8c788c1f0d3470f45f3a6de2b4a2f6c3dd1ad510e6215843886830e5c1a044b3910e12ca03dc2f300f516e62dc920e854f193c9d140938126069a065c2a7019517ae96d82528bcf35c414f410f8cca043a29ac5351e7117662d186a68b7f01d4676416d805635f2001c003160500b6016816c805f00bc577459d805e2b6a2cac03d2449163e213912e8a8317f42a040a1a0da02822bfc5e7232515c6182867e8adf16d49094431861610c22b6c38b26610a8683b82a08abf221c637454b872e3702004c5b500110b6e16d829e876720cc1d945439b264c72296c5f30585147e61786de8a334e5c36f4503a73206e2275cad9034d0aee15d82c889d3366414f44dd808e00d226cc69700ad134e34d805689a31e2c3c681168033) (ReplayFast.packedGroup 6 0x1f5411b824504ce03340f484170832102c115800f03c20a54161829f102a03ec0dc863904a61acc147804f01d20f8c51e404f903a207c57d8ae311fe240c47989690dfa306402780a5057e29ac4b3894f049118e60b686ea851f039c3bf881d0d6628f44a683e30b4e169457d802d12063a1c6928c1881f71b7c14a877f001e07840668025034e0a7c40a831707d20c1407d8393068e08546868d61250e3bfc1298871103a165c03b816502ae2ac4353424584ce082c16441e98592099c11580130449070e16482950efe004c00781e1019a0b0c14f881503d2070c133841104561bac12986b3227a38446158e8507be29c41228afb0dce272a0e1c295019a003c0f08025034e22dc03f838b038507a63bf829f0b461bcc34f89651106447c37289f5082a104c147828b21721a0c0a4850b0a1208a448483c683870c0c3bf82c303d229ac9a68e5708fa16f40e141e986060e744b2859f038731ac040400f819a00940d38295102a34bc129881f103a003c36f80130386094c0f482c5037200e45348e57152230ac23e840b04ce134488241e9916e0b2403f81e904ce104411582259d0a082e1bc81ae83d3221c44281e90a09070e12982c31b361ecc11b84af09ea0a7c1628add0372059401c88f914d22a4460c87bc801f34bc1298025034e03341618295102a004c10585b7001e088423e942d14d63a041128def038606bc16485ff060a141413345ff84564f62112d42d14d234a45358a1b11ce207440f829f03723d5c97582bf15f62b8c56f89d7044a0b243ef84bf0c721d0c30a821f045a03fc9c58266844b16b4a168a6f141629ac50d8a690efe0a7c3ea802d044a243c3a182610bfe130c56581ae801f094c40a85fd001e0b243ea8237095a366c83e865b0012014c59c88870f1a1b84236c42f0f55003e3bf83a10b920a7c40a82c5037216ec188800f045e02c40af865314d629a423689648ca716dc45d8a910dde102c34483cd0cfe45fa236c77f103a207c6948a251eae2bec46f89530b6611c42368a7e845f1e34731400f8372207440f85c9053e205450c8d29120a3d5c1178afb0016003c4af422f943a29b445d86ff18322a4450c8a250efe0e84117806908e21fe2117c5b70efe0e8414f8a19143a34a45128a6d11762a4460c86ef0dfe01a43fc8e2309fe270c345806303863d5c0dc4069856a01a2105c253034e0b0c40a86a3269a29a469488a7120a0f542cf85a9044208bc16481c1095a366c83e865b0416230c2f8422f8d464d345348d29114e0f540d3829f058a06e47ab8ae313ae194c11781ae8ca709043ef45bb8f163aba117ca6f14161a8c379829f0ca608bc3a68267037a15fe20f92de89eb1f5416444818dc2366a1c6c2131a92124c3dd42fb8dbe0bec1fb42fd8cea1bea17dc2f3071a06e2105c5b50cb612b4808908b15a2082c27a80750d2d0b3e3c58f2083831f5411b40d385e21b7c01a8266819b22041778025034e0b0c40a81af01a6099c1fb82f103720fa406681c10d3a070c17d82cf0ded0bee40a8025034e034c1fb826705e206e406681c10416070c17792530d2e205401281a701a60fdc13382f1037203340e081c30d3a0fa40d78881058601d42a8908b26020b3e0a182cf044211f424041c38cfe19e403b821525e609c492182af012107060668025034e034c1fb826705e206e41f482fd05f606bc17782c3052a0a7c40a87151b4e094c0e1815b0b6e18ec2dd81c10d722bec46784610afe0f3402b86890af610ba2bfc1570afd16ee2db86ef0d121a2c0ab85bb0aff41bc3c6815e83830a5440e82f105f20b0c14f80131cae3a945378ab11416070465a41c381a6099c17881b907ee20546d38253035e220416186a3038600ec68c822108fa050c240ccf9234d070e14a8025034e034c13383f705e206e438a88151b4e094c16186a3103a0be40d78881053e18ec379855b11ce39bc11082cf00263a940b58ab0819b078416180d304ce0bc40dc83f7102a15fc6d382530d6600940d38def05920fa40d7888105de03340e18723068e1bdc0a182cf044211f467c82ac859f0b0c01d863b00261c420e1c1e105860bc40dc88151b4e094c3598295103a207c060802505fa0bec17c81af034e0a7c0ad863b002608ac0e182cf0dde1bfc37e8a910d12105c24040cd83c20b0c12986b3018206bc06681e10586094c35982f103720fa40d7888105de1c8c8a28347044211f437b82ad028633e2391c1e10586094c35980c10372220414f80db01f2177468c88030c761b8e379855a8d1f4e041c940cd82b616f4066863a8aff034c1338025034e0fdc17881b91bde0b241f488150afe321c129457f8d3a03040f0802505e206e417e82fb05f206bc0d382c3052a0a7c44f881f103a1a3c0ad863b002608ac0e186ff0dfa0b3c548840b082e3584240c3c701f211841c9815e859f22045358a691006286c69485dd0bb61d0c453846315e5070e40e8e571d4a29bc5588a0b1f99033617882c3053e088423e80cd0559034e440887f05de00940d38295102a1b8c12982cf0716120434e81e90d1e0784060874501a6056c31d82c503860204534847d1cad07a61c5838d1f0a15fc59d854d1666422c04081e9068b2ccc1c6805307161e2c370834510e2089c54684f689030e2c12982ef102a1c8c44280d31f0a058c8c38b3a81a7)) (q (ReplayFast.packedGroup 6 0x99c07e80730c961a2c0a2923a81fb1b7c20880fd216e06e431382c50cbe10d2124c1e10b4208842cf86df0822094c1ea824902860ec44c68e8101fa06e405381af19fe0b22124c65d0dbe104412984d30d1218a48cd8145037200e44bc862d01fe06bc1ba835a828b11fc7b040fd8dbe050c657898d12de031623781ae8147003c40a88af08023f62047c5a3202a25943c387e90fce24f44c7402d931a29ac1d883af028e05143f2826311ee23043828902804b023c0078815018a03f4012807300ea166436a90950ed2155c18785b70af614a2012c0fd052a205404780c5004a003c0518253103a00b43dd82a321de2312016c267035e00b411085b50bee2b4459b90ab23ca1eca016c237052a1904016823881fb205404780c5004a08dc133800f052a18bc32c8221035e03f498a8253103a08e40d8802c847312fc3ea8f010592279c162917d037107ce3bf84bf208900b698a82530b3e22042d485ab0b5a056c31185f901b600b459b81b8805b042411b8375005a25ac4b988371ac6314c09e8abd081601340de8d31059100b67a5833103e200b40f482c881fb06bc32c822101fa16a40ad86eb0c76094c0d8917f23361b7c0dc84110072507207ec0fd03631f5429f82c881fb06bc32c8221014645fc8cd82530dbe06e401c89e7223103160478025046e099c007829f102a12bc051825301fa18bc32c8221035e04240d883d522fe466c36f83f7037200e41ba897913ce49cc6298b09097218ec207815b0b5203140fd87ee836308dc0d78659044217a413381b103a70bb427a41b1821218bc789887310f632443ad876708b6117c1b9842f05a60dc431d86df003a49cc0d8897d09b2269454440fd811e12bc0078025102a03f40e9863b03e6498425a944b003907ce17582e522ba01dc38e81cb0ed9074e11b88b703a613d40f4c2ed21a6015490882d104a1074e45b84af0f5e13d417690d315ba48441698f2881fb003c047802504ce03f425780a304a6466c0dc917f0dbe00e4534829502b616dc311863b0bea48ac37787690b2626ec64884d881fb08dc133881501fa18ec0e9871d10c2068e3ea81a283a712bc05182531abe466c0dc917f0dbe00e44f38237035e074c31282210b5244620e9cce310be317a07ec4af0146094c8cd81b922fe1b7c01c8a6912f208dc133881515f21bbc380822101fa03fc3158ce30faa16040d1d0d3059103f60dc82670e7e03361ba81ae811f003c40a808e804b003c40a8025011f39641cf4025835a003e161800f0c76056c04781e10d3e168c14a8025019a1dfc0d380fd03460b140dc81b3929a06ba0d1c77f0586056c0f0869f0b460304029803b044211f405282991d92387207ec00f0c76023c01281a7102a08dc27a82ed058a434c8eb887b1e26505c43091b5003a3fd403988c9036e06cc44288870f1603f406c4045910e1e2c3c6803b0872068c11c8044811f003c31d808f007611f2047c00f0c76056c04781cf8b5200ec11041c39b360bb424e87b282d705140a38d6c811f003c31d8025034e04441298295103a207c066803b02b60b0c12986a30efe0a7c11089631346295c50289a5138a229c550808f0d0a05ac284860701ee1d220b6c6831f421d32052cfc922c90116022836e809f0b0c14f822108fa2caa008c87b242221cc16982cd079e0f2c0ab88871bca2b72007c815004a069c066800f0022013c0b682950efe004c0f080a50b7a070c1f788b30cea19bc03b821105ba16fc334825904e2073c20583c51522134c53484ff0cad073e3da88870ce20f320e1c025034e03340078011009e0a540f080a50b7a05b46f781b90482004c16182530386099c185841f07220da47a18ebb09a2046408b86692182007428e8157099a1a2c827848883871dfc14f81c314d22a4460c8f4f082e2384481892313862bec30e83e301d2297452f896f202a2594514833313be074c71141c38d66207440f829f199e34a4482861d15f62b8c47c89cb13ae070c5488c191e9e105c49141c3845a0a7c5358a6f1436282c3a187df09c2137c26d85e30e921d4c07386ff160905b636f8025034e03340078011009e0a543bf801303c20b0c0b682530d660b140dc833928660f6c52f85a70b4a3a947088a290dfe1bf407dc41301f505b640a86ea81f723841e389c3235d013e14a816d03c100460e186df05920a543bf8013001e07840668025034e0b0c027834b083e0c2c05285fd035e030407d85a30b4a004472b8a6b14d2286c51281f30e861f540f48087039e34e20f9c59f034e087c97e836e83d30a5472b8a6f141629a45128a6b14361dfc009829f102a1d0c0f4855d0e921a74359933904a507a626289b1136a26fc4708e2313ba0a2c4c2401183c216942d3834b0dbe0b0c14f86ff0dfa08a400888d5120e2a444d98a6b14361d0c3ea8604802307842d3829f05861bf42d286ff045202940d7830b083e0aac0e787d50021073e12c82b524e20f2c12983d50d663842008c2370dde168c2d285a70b3e1dfc14f81e90e86286451287f91c4613fc4e184d3002205740e7801d02be132c3c58f6883d31bbc2d285a70b3e0a7c25b8605237a26c497688d30372240432481f31e4503ee3bf82bf12ca1bbc37986ff0dfa289c53585bd1522235415a87d50ff213fc63f868b0d3a4592052c22108fa3fca027c1c30592) (ReplayFast.packedGroup 6 0x2be36f81af052a1dfc16483d50136164c9d3876f0ed211142278451015e21dc85b84d10c3615f426c85a3058e3b1c0dc42c781ce0dfc34d42ab8106003c40a839f19ca1cf4147c599287509c6041800f102a0a3c2c98271102a003c147818d0493164c789887105da0bac2c082c900ee1544124428f852a075e3bf80a78442029c2d081d6814f003c0f0828f07fe0fec1cf8485014e10d2147c1e1051e1b7c007802504424c6431d81b905561b5c0f242ab8372078414786df102a003c0128221263218ec1558cf503c90aae72c91e6851f003c8bf86d5003d0796012800f052a0e7c12981ad007208dc50c84bf0faa1d0c164821f07220bb402a825483af00940079319004a003c40a81d703720ffc322919b03ca0e7a138d43b0edd07966ca887105ca219a0ebc22107aa003c40a81d70dbe45fc1f7839f0a7e0b240d7801f01ce0dfc34e85511b7a278c4758fc50f75075e11083d50106003c40a82f3270a27644b581d7073e2c640d741d78b920f5467285990db61da425181af1bea0b220dbd3f708b503f61f986768107009440a800f010603f400e82e510f6166c3af823705c213d2041c593010503f638f83f321a61f6421a404d809a4fdc2c9876f08963c4a047c5930afa4e9c51b404d809a00742c993a700ee0bac789404d83924b7c3b782c9005b166c0e0401f801e009440a830b083e007c01681d7238a0f2c0ab804d00ee0bac13682711a3a00742e185830afa1a2a026c41f061600b41e591c503ae01d42cc816b0502007479a86630a260dbc3b4868b0c362aa2016d339006a107c185917f0b3203f41e9815d005a2aa432e85bd03ca1a2c1218513003900b62cc836906de11342278243036e1dba00fc815267200941cf800f003e4ce401a830b005a0bb42c79210805b45fc2cc9339005a06e412981af05920dfc04781e5048600f43b78769037a18bc32f8659046e078402680e70b461aa4495424385ca0b4443b41e5a2fe166420f830b0e320dbc22790bf0c3e1dba047d17f051e45fc2cc9339006a07943b781c908a2023a0f2d17f083e0c2c0db844d048506de2cc887725aa219a07ed17f0b320fac20f830b02d60a0407e81e5061a0dbc227811d036e1dba0b5c2e5059a21da07ec3eb050200f40f2876f089e1c6200fc00f004a205499c839f005a107c18591c50796007c17682eb05ca295479987b4803f107c22d81cb0392007c20f845b0392072c047887301360c2c74882cd06de0f3c01092b4811f3c4c00e402d883e0e2c1f48d0508ae085410682e505023432012c00f102a0094016808f01fa05ac1f482ab033f18a4325819e85570a2c155859b0fb221ec163801d0cc607442be84530d163b042e142ab9bde10d20b5c00f005a023c40a816b0c52192c8bf819f80ee0bac789887b085e4be20b5c2670372023c0ad863b001e00b407e893b04a6004c14a881f074200940f0829f033e06bc0568971143a28a43bf8d3d0b3e1684110865d0d1205ac35f8743096e18b2147c2e51b290a2e0ae866703921a242de83be83a3164c331876e833f023c0ad863b04ce067c20c8417081606e4007802d01fa24ec1298295053e20541ea83e315f6240c2ac81d083af057433383cd11121a220e8c1d1003a03140e4827708b107460ad82e508ae004413b419f801e00b407e808f1276094c145826703720bc40ad863b00260a5440f802503c20a7c0cf81d707c622f47428afb14d63a0480a835b035e495c08081d1119d0a2e0dc80cd04cd075e178893b04a6207c0cf80ad035d067e0ad863b07420a7c4b8896b1452331c41b88c106b21bbc6e9816b8b3e21f42d385a50d1613fc3fc8d4103ae255a07ec08f005a003c40a839f0c7a4ce2047c02d011e094c40a8f3681474b9400e408f804a07842d1802d0742099c0078295053e205405b881f0d52023c31d80a3059203f457d892d02d6072c115819f14321d0c3ea84b7046e166c43d8c6d05d64eca0b5c295004a00b40f0881f011e028c07e829f15f624b4007881502d5091620b890282d70a5413383a10b461aa431d82c9053e0a2c115819f22fe286497287430faa08dc12287d910ce15dc317865f035e08843808ed481fb023c00780a3059200940f086a9016e168c0168267102a059407e807702d60a2e2cc82c910f621c417283f3003a160c2c092b7049331b40e0416b8b320b240f081bd039206bc029837901ca05ac25587d910f602d41728581003903f60f085a300ea0bac07e81bd035e0de4072945302d706bc0f08237077250a207ed3832421031617681c91b2a3a5a051c0b7011e00b4007881505da515c6ca921122fe4b940f481cb0e51023e01687db001d00b601281e104ce003c14a829f102a1b7c1fb80a3073e094c016815b0d52168c3bf800d12c6268c50c896b138a023c07e82c5018a06e207ec1e102b6168c164822b0f921f5425b82370b361f64636926b10be122c00e91650392322c1a6408f909a213c3f1816b233100b614a80a304a6207440f83f70dbe00940f08267053e18ec20880fd0d52023c535802d07be30ac57c8d6515f6214c383890281fb03f436f82670c76104414a83f7227903f6007802503c2099c31d80a304a60e7c1fb881504921684110865d0b3e03f426986890c52192c03b814505d618b43128dbb0ec24fa49e9856a81fb1684110865d0b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac435a85df24ae07fc5298029020204f238ccbf3173233bc5d646eb8dd621046c982fd1b8d0fbe1f78715885e116a388c131124d1c161c883ef083e290c1858f431d7649c464a93c705010006000859c8e07123c3a4874d194201844a34699870642ba1b9c78906e6148434c46fb96920e0c5bd46e78dde1bcc2de86248dcb0c44990443f8b7a19a421f434f8b461a7c1a7443f887e1a240ae801c8db716f4345868905b2497a36bd0fd16851b4e06580948d8b4c9c15d46ab96f616845be46978b463d9233bd43d0fe519d607381ae8ce708b4135890e8ad3407c2b489d08c374b5c7ba859c87eb36841fa83050c36364c92981810ded19c634f86f30b46291c5228a4f0cda333c4e38cc7141607ac2ed8683148233c42328c268cdf0f5416541eb8d6207aa32bc07f22a919063e98b5c8c7b13044fc88d704c6213c4e08e228c73395c5fa4351954a0d4231bcda11bba0bf230fc2db151513a62748a9e8c370fd445743239422333c4e883230f5118165ee93e31ce517a642487d927c9174e0ae86670d1116fe1a688908b5716f432e8624860f168445e8cc31b720c1a2aecd57056d14a6333801c8a13055434444e184fa02ca26fc5bd0d15136e9c080f91a1105962e1816489732b0c67084a283ab0bd40ea44b58a36015c1d8c3b102ba3532251ce7311761bcc5ed449d80ae30cc34444998e92121637886f317c911fe28e81e688df345c53b8bda88d312dc6364453989e01da228c5b502c60c36119830c889f145c048444d834a29f204cc09919b9093632d85b520e212b43ce8da520fa138c03b85d3049a503a114c29f120e08a44d987c90faa13121d5c88107561a12221c1e10b461f84007829f12c2259488f8a2913ea10543f980790d561fea0d8c2670da61b7a016c443046e06c477a932510821f340d3906d0059111617986de836308dc0648839036233d2221c911059224ec3e781a6887f148434544198046026c418828081a301dc1a1821b01a10b06314827123360bac41682c108bd103e184918d01210fee444918d02c50f4e28d881087931aa459e43c580ca30b21d8c157075e3c7c0af43af8a461e3c405439f888a492421f88b52836470a1bac039226d0dce13a9263085e19cc97843698a4210ba173ca732152235a154c2e707d609d4154428f8a421a646fb828e86b745fc05943298dde1a2a0b8c8e11462240c3598e0b052205c4412905b128e380a192c80b1f46146c03b42e18b6e16ec117816485bb22ec2348748859b1acc7058a5d071e200c2ed85e310fa0ca43d442c78d5207420bfc17f0441074e8d48a68819b074c8a080cd03710aae7f88a111a52274453188a526de3d5c2d58063064a26b424c87a885470544344403385da434c7898032851f09c42e182498a42079e331868a83cb0fac1f6909480bf291466386f30d46017a0ebc69d0d15074e8a08266837734a436188a3171106de21783cc831b06b40e0416582be1a22053c22107760f22041c631034d00b60f384f4804b311456b401f91961ee2007c025001e020c01681e1003e1b5c1cf8165014e06b436c86d516761b5c6f186590c4e01348558fc2814f0594007802d03c2007c8ae82eb004a1b5c1cf86d9102a06dc15180a70eea31ea0b2c00f005a078400f915d05d62054789404d8daa1b6436b8de31a29007e01681e10106003c012881502ca007c21393f7088a112c2c9931510ee0e7c2be8b110099007e0078165102a007c67a828f1169007e007802d03c2020c832839f003e196475a8769061e164c267401f831a003c0b281c9005a078400f86df004a08840dd801d26320b9431d845703ca0e2c0dc41bb84420634007839f02ca072401681e10106007c36f802501361b1431d81e503720e2c8918d370702232c1068cdf06d9063640a816508a221ec14a800f073e05943bf802d03c2020c83285930ece029c18784cf1d69059601681e10106003c0128295102a1dbc3b685930cb2075c3b7859327ee166422d82e5009900b6041800f004a20542e4802d02ca22d4129818d0ede1db432285990b2618bc0dc93f708b6116417582e506e201dc00e81af003e0efc36f81191c3205440dd418d805a20540078165116a0e7c012801f0dbe06342158427089648420c6c5c9031a06e469b82cc831b0a543bf81af039606f445a825300720f6c49282ab059218dc11b818d044216841634165805a003c012881502ca3bd417581b790f63c4c3b281b682cb00b40078025102a059411b824903a509c6314864b00ed09262c9876527ee4b7c27a41d383a621ea0b2c5c90106003c0128295102a166c3ec887b05ca0634110834d02ca4c644334165835e212440a94570b361dfc129881d103e1a7414f85590d8a160431d8c6d0492122c0b2864b1ca22bec47c870113b224b4663805d13422304381818321721ef40a5418d8b3621ec172945700a61f6498c865f16d500b6041800f004a2054138802d264a0e7c0c6859b0cbe21ec2288770831b063421a82ab8722515c29f80af80aa28fc03b402d801e009440a9319015e00b41c882ed03b7515c0ed40af884e110c908402d804a09c40078815005a21c4439859305ca11346fe801c805b2054007802505924c641f980af05ca00b443d40af855609c40418025001e205400e801f015d0b360dc838b0c8a022c1b382431195) (q (ReplayFast.packedGroup 6 0x9c416486df06960dc4129841f1ad20bb4145838708ba35340de829510920d2c0748899027203fc94b40e99046289c5358c75062a449c99e825b010a106c460402f802e1f3c164877704a600bc40a9456805f03a452e88a90d7a00bc66c40e9871e200c3d480eb0bb9018600b8001034e1ddc0f081b904a60184074882307c207fc196897112d625bc62a896314ba1ea42e888a881d3018400081a70f9e0b2431d877703c206e407482230b46005c32e825328ae35a499b8815109206bc34e827101ce228c4c4882d03b2297452f829512de28a474f8c75062a33440d2856500d1088e00b81e104a60506a2b88150792438c32e869d266d03a600b8253058e18ec26b8777053e08841ce85a111d229ac4e88963124a279c50c89d91986016c47c80291246215c52088bd05721f240d7860b215d018600b8001034e07840dc825300c20f840ff8a6314ba25bc33a833480c3005c00081b9034e07843e7877704a60a7c0a082f51102018430e86bd01d2088c1534141802e0bd417b802f05e2099c17986df11020b2426b945705da107c1c888151572117419181af0a5606f449280e700520502163c3e30d7a03a451e422387c61af411185dc854f353c563428d87c61af4074890c8447278c40188eb14ba0cd43d388a88003000430441fb902a0f541d891c48003005c000815b008e3e7c3e58c01016e0f240fac017027e035417980351759000600092dc8357055c77983b080031f2c4ff8001227e1f2c601902b002e30045a8843b01ce291c6678d2907ce077434e81ab03d9000689f87cb2056135c00b8bdd0c6a16846008b5108760e0c1538a47148a4e846678d2906aa01747ff81f50f021e0c00041f5802e300401c8bad16a22f746678fff0c6a0e0c2d080e719ee1aa434e93a11b7227445cc82f505ee167423084631eea184c37780ff02ca08cc9c541dd8cba4cda000c4050001071e32f859b266e1dcc898803c8357515c1768d69102a3bcc4248d4d038e15ca0c3c963141e25ac2eb87a882df1a74163415d9122291402e8cc719862b220a4c8910c3e001452341478cba16f4313411187da1c52075c6bd005d02860ae828b1a8e09c200bc017127607ea00dc42f003a072422c40179a5e0444943818701d6061c0f0801b0782005c0ad803b0142168c23e81aa802f061c1e08295034e18ec0c381e10586005c164801b04ce0a7c08886eb02de1a7c2d186f307ee1b7c0d8896512c2214c42889f50bb22c043fd86830d0a142c0a48147078e07d411181dc830f005c08883ff1d7240aa0b7c46707e90446088816f030e044641c8017217a3ae467284010aa21ecc97d87ba8037006c181838b022218dc6d08c87080e1554348411187fe3e1461b401b9a5e044416181fb0dd607840dc88391e6e1b7c179801b052a1dfc4f081ae83fb0a54009877f088504460fd88391e6e005c088813f226504460fd811103f60b7c0fe88391e6e1bac00b828d085642f475c804519ca154442185c7245d0b7e0fd88391e6e005c174913303fa07ec17488391e6e005c146401b802e327465b801b19c90a3680c91d122a907f600b8c5883f705bc0c3c017205505be00b8082805b14044fa40178cf61ad400b828d005a1df40b78be517b62e4c5be815b1a5e011c1788bc9208627845a5416f805a05bc0c3813f1a5e07ec3e58bf3179e2e647458b50830f0a340fd8ac3005a005c0b781870b52300c5fd8ba118122e2c24282f10ef2268c4d293b683f7005c016816f030e16a4146863b08fa0f040508d2f03573f240ac4187851a34bc233804717ae2e2c5fd869f090a183a0b7c01702b605bc566402d802e0a34176839103fa36dc2158f3d0871005e00b891125ba00b200bc8b705be061c17683ff072e329469b8de91e2206ac6c98017073d061e37581871f3e00b41468ac305be03344488a471a5e1a5c4e887cb01a9061e01681fb1a5e20a423382df005a0bb41468ac30dd60bf499c92dd1b2e3c4c348818707dd0bf606687cb0e31005e1768d9719ca005a16fc39105da49dc672883f281e22b20fdc91125b900b607581a7078234bc16f828d044207842d080eb052a003c425802d08fa06c41fa81fa85bf34bc0f080eb0782069c1c8828d04421684075829505da212c3e6802d046e11f46cb8ce51b5e117c205841f27ee447c36f8f1305e6364c6f481b883f7099c0dc80cd044206bc08482f103c20d3407385a113a2220c721867713ce23ac226841103f63344197828900d10a36176803b0efa0a3441c882f200e0bf416f8839282e153485e42fd905e20e436e90d2851b34bc01d81fd00761ad406b872305be21041768d9719ca111417e88b0815b0bc40738ccf06aa02b41988cd1051a1e944e5939b11ed0b7e1768d9719ca434c90888b507e60b4c16f444581ae1c8c1768d9719ca1ad406084450c123e7c35a82ed0b461ac41c8870508be36bc0de840b0c021bcc34f8eb71a2d18065f98b8126f22d3c63183830c011ac67cf913f0f962fcc5a880d513c1111606b87231f3e1ad40dc81e1058606bc35889e10e0a1112391c2ed1b2e33947a9471f95aa2e1235ac9110d6a4b7401646dd85da1b74908900705a6166467292f919e91ad648886b48e3b0724214845c8d6b4b7407546b1837207841e08267058606bc17889e0827b039c17889a31106253466d8d6311d6) (ReplayFast.packedGroup 6 0x5c5b84335802e2eca0cec6f3198e22fc4d0882110461a8c03181f51386248c7a7819d07de01ba18ec5b501da06ac2178619066907d64118cd482770f6c17986b901c628f205cc0170f96300405c8047016e3e7c0fa815b02762f742d4896514ba07ec815813725b907ee00b8c011e622fca09dc03b0173005c3e58c0118062e0c555813b03f602e49f18f9f17fa181413a8a68817302e4000902b25ba0b36a2b918f054d07ee00b813b01721f2c6008c0317062aac000865903f64f8c7cf8bfd20564b746b494570b360fcc8408a1304ea29a45488e5708161bbc9be906528aa4a3c36a907705360a2a13ac0b71a5228947aa81ed13da1fc435688fb0a1619f40ea89d083f702e4000902b038e4b7209dc0b90f96300c0008623020a2f7481592dd054e41945a88bfd0dde27ec6648e56821716dc0d580ed06d2015a082c6230cb20b3432e876d0ed241940e5859319c6133c73885fa8173005c3e58bf31802300c5c18aab000202e456191ef17ba22447b88a47148a1e5c4258d29138e00e46638bad117e383c205816301da16a43a340ed876206ac8bf92f1079a09d418880770a4619e402b40b9802e1f2c5f98c01180640ac17684eb112202e406ac6f303f502e600b87cb180630045f9800109d622445228cc718322e0c5238039175a20dc5a887d30b6a17f455580d501720ffc43e887f0f7e2e64082849506b9035600b8c03180229146638c19148e34a47ab8a2515564f8c5fe81ed016e22ec45e848d13da1bfc08583948173005c3e58bf318022e0c00085c91a520d5401c8bad076206ac1ff917f173203544e880930276005c6008f57148a293c6638837141630641f2819b124623f41ca8913128a418c35b8203114636ac05c80ed0b6619542308e030622049418e83cc87ff0ec40d5919487eb0bc43bb88fb11fe29cc4ad81f70ce50fbe2d786a30a1e1a1a1d8c67f105612d21cfc6a300dd0e1e37784d2867706ac1e682cb085e19a419ac52109a50c8e1c8841f0dce13249bd431f8cd2134a18ec40b1c490c6e00b82f305e22ecc5cf843d00690bf626081d485bf005c00086650b3635a4a2b84f30bf616048408e7109a90b3632c85aa838f071c8c79456854f19946b492831a990a8e6a6887110e6164c056425b867601da11fc837198e104461a88be844707dc034421d83ee1e6418f8adf13a107ee5278a0b148a331c5238d291e621a8c40a82dc82cf02cc00e41478cce0a8a09ec40b1e51046e0e58110819309ec21f40ad85ca0072017c5a30ad1000600b80ad019a00bc12981e100020b0c35981b90192056c02384dd0b46003c36f83db115229744018166819300bc0d386cb005e000431d80ad019a0d2c16181e10372069c06080c9002e17f426b81a70eee18ec066834b06e2094c35981b9035e0dfc16482ed028e27844a685bd027a046c00b85a50b4e06bc3bb82530d660a7c01c807b140e286453481f103ee2774247824f13be0f1c10f89b110ae06ce26287c8827b005c0d387770c76094c359800f052a07b400982cd14be3a7c4c48a290dfe1bf43f987a5056a01ec46a40c9802e1ddc12982c30d660a7c23e82210b422b144749433117e29043a088d4815b00bc064802f03c20004060801704a60b0c35981b9034e1ddc056815b008e168c03081b2815b135c0dc81a70f9e07ec13381af002e094c17882c70c76069c3bb82c30d660a7c073813d147a169c2d283e1015a25e45038a69020a123c5528359082e0f1c4bd8cd319a107ee0d381b9058618ec3e782c9028e06bc00b825305861acc0738a3d07aa0f6c36f8187883e24d48e24147802e094c35981b911020bcc36f814702cf496c0d7414786962764401806f14ba07b445381fb1145046e36f8755083e1e3c9bd402f805e1f2c5c1838316a103ae359831d063236148ea402f8c12005c000913f0f962aac6008fcb17e63a9c70d8647175a291c5228a4f199e34a488b8cc71416229c0f688a307aa0f843f08167102a2c1c29c8c030a7a380c04f866d091e178c1d880e7238a251c1f28b98800300040d386cb0002069c31880eb019a0dc4017862f28ae35a4176834d02721c7410e82a51a9a3aec6ec864327ed03ae00081a70d9600bc00081a70eee07840dc80eb0f9e0b24a2b811b102a17343d281868237005c00081a70f9e0b242cd802f0c5e1ddc0f081b904a6515c1768815069a06bc073814703e204e411185a30b9619743b487710aaa41dc138864b03920a6c12d83db0dbe0a2c224842f0842093c914811b047d0a2e1e592f11bce26da12dc32f183e22a2111c7cf05921ddc111413985da35a41c8871d0272093a0a3c331199a1ea209cc23504663a4401e85c1228503ae00081a7005e1f3c16481b905e2099c17986df05de18bc069c41f28ae35a417683911bc20a8438e86431d2100be00081a70d9600040d381e1037200bc3bb8675002e011c030815b0b46094c84e83e680c3005c17980d2805f00040f081b9034e01841b880cd005e03ac2cf85a10b46088432f88f50b56051c26484cb022e007421389fc81d703341b881e10372005c3bb896312d6094c3e782c90cea427c3d2833307aa0f6c176845701d3107c36f402f802e18ec26b877703c2094c14f888105e60bd417b831b063a0c643e7802f1046336424881d5119e266c4e088ef130239240288017050a))) (q (q (ReplayFast.packedGroup 6 0x45fa0a5cac31122035479784b8825346ac2568d9b0f6e222c6d281f105de19e419880db0d9902664c891ab0cb615bc2a0879d00121e2c6d290ab20ce138c313809900ee10bc33f85ef0d29040e1768103279a00e452388910a5a19445e381bf171d04864f688f682073b8c2568a7902062b0c16d8891148e35bc01c8bab176a2e345d78121174d040e8d5865b0a821e740818da507b6138c5d58bb5168a01dc32a8ae501aa19fa05cc2ed00060e4409480b9083e0c2c0e7821d03be2b0c25691ab1322224430b8a4f0422358c4ea923102962fec6048be5032a09ae122878b1e86057c86042459b363c3c6d281572329077e10e81cf083e0e441768055044e0954171866103be02a40b182230f5e12bc253917f15ba054c1e742238bee2b446d290ab220a1eca10ec789104e29e411785bb095e2b740a99194839f0c2c20f83910b6a4dec7a18ebb198a16ec7ad8da507da4b7c64a83ce82972914663830b069622fc52086390b8a035434e87210d9d02e605c812985e60f6c01c8a47112218bc56185b5064e040e7fb812901b61a7451e40b987222eac5da87d1174612b453c8b45175e15845728f71148a2e9c663856f152213442058fc6810b1e2441381c2800702e40d387cf059202e40428003034e04dc36541019d220402042c0b904a606e431d821d04ce06fc36f82f1000600040d387cd046e19943e782c90eee0a7c6b494571092021414a810307e6135413a8a6911762a4473986ef081608840a594550daa073a042d457102a094c04281c7054e1a740bf421d8006000405c81a70f9a08dc33287cf059218ec0dc821d0dbe034e185866501a508762cd8253007229a46b494570722212445d88bd0dde102c150876883bb19642da86230cba16ac34581dd05b1073e14d83eb1aa21d64145414b8ec61db43b481cb0392166400e917f00ee09b41454123879e26ec846409b8136216c68e410382060004311812320ca515c16f81cb0cc6127c2548077085e1b92081c10500010406176839127ee093c1b684570e3a04748b640ed883e3a4a042c6230215016638388be800702e400180470782056c16182530d46011c00781b900c2438c0e7815a8053298c9b78f5711f1000e05c810103720004110847d0c760b0c0d38253053e17243bb87cd0006003c14a8013285a3a7c5358a690d6e1ae41c78d29144a06d45318c7511ee018c10e89ad26c1000e00186df0f9e1f343bb822108fa18ec1618253053e17240ff882310421e8c02c8a6b14d229bc4b78e811a52271c5058f5711be00a448b808504ce0bc44e883310b3e16a49c493ff01d9021614f88f7125a1b7c110847d0586094c0ce81af01ee1a8c04281030296285202cc8bf1c1e102c0b1805901da3d5c1f186b90b52295c1118cb88007088423e863b0586094c14f82f30072279c5348c19117e290445d85f30f8206bc07b8a5d0c2a16244b7800303ee32120ffc3a103fe295c66388bf1c1e102c0b180ed0d4616a4871822385e201ba0ffc8a31e621a74085419d8b6e0ffa02cc821104623dc40b83a118322904707890302c6009c07680590339040605c81a70202000209dc4e51c6a240a096cf4f100222ec45e86fd0489040631d82c30372094c2e487770f9a1f3c11b82c90cb604040078295002604ec8e483a1025a297452f8a57071e28a4663831518ea306472b8a9118fa1bfc3d481ff044504b61d082370bfa094c14f8a6326de3d5c47f806311f2256c4da812d14d629a450d8a25062a31d46a087430ac611ac262412d9832395c54886ff0646248c20b8266820306bc3e782c90f9a08dc3bb81b904a60a7c3f0812d02760e8418e86f31e6247248d48a5d10aa215c3e1897914d225bc45f840b06fa099c178819b06ba241c491810105ce25540fb890b065a0a24135437d83764df42c88a12827706bc3e782c905da1f3411b87770372094c14f86df074e0bcc01c8ee901ba29a452e8c191e9a25bc4b28c8503e207dc0df82670722093c11a813b0de616bc52083c6827717f42e4837d0cd2118409d41bf807225e41ba87c3124d04ee9be91cb27ed0066129803914d222fc00c840b26fa099a096c7e10f9e0b243e68253053e1e8c09d86df063a04b452e8a5712de331c54c819c825b1bcc12986a3053e04ec36f882110461ddc7ab88a703ea0f543058e81033a29a45378a0b025a156404381bb04ce0bc41fa896483770c2c94b858f21d504b614f82530d461bcc04286071246027c3a781bd025a12ec2bf8266810b02140df86070e9d06760fa86f30d4620844118c191482181c0ce8923140a06ea305ca0914d630645208607124606ee013874e827720844118039027629a40fa8c191e9a25645908922802f005c0dd4605802e1a4a300c0170d8517ee00b9288831f005c0c74035802e00d201bc017006d06d600b81b48bd7005c60845dd802e492a2ebc01720110ef600b83bc8ba3005c92c45cd802e4a9a2e5c0171571171e00b85ea8b67005c9e24581802e43122b4c01723ed159600b921a8aa3005c959454d802e49ba285c0172445140600b91e689bb005c59444d5802e4202233c017156d113600b8c068893005c5cf4253802e094a222c0171711110e00b8b56887b005c5ea443b802e2fe221cc017181d106e00b8bc48813005c5f14407802e1bb2200c01708110fbe00b884686d3) (ReplayFast.packedGroup 6 0x333c68f8a25222e0c84028877f10962a44482812d024223542d289bd056a388a028c6471a3e1acc5838b9b0a7a380c1f285e301ce251a020c1ab09a6148c2908311036d002e024804100163f24448805100d22dec222814f16f901a67e48891148a017466382f3013e10242b4843d1f7622ec3e3910a80a32e9419a814f174d01065c0843b013e2eaa005c04900061e54020800b15162dec2228b77170a386c359864703c6291c5228d6f0ab613b440e8d29198e1bf482d89591521002e028809f089a10f43238891148e29145278355198e358c60c8f4d238e2a4404488fd120e15343e88949124223cc005841a80a32e942a883350a3e2a4c5d78e1b0cda1dfc5238a4d148a06a46678d29143a331c37e8121114e2a444d7890306421f4415c853713a10106176800300921e543f08789104e01045458b7b088a2ddc2818e1b0d66078c06a8a47148a293c3368ccf1a52262c66388371416416c4538c19238e0f541ee808911fa2c1c4ad89330a7a380c11185db037a22042d392df029a102c9fb83b504b24bba020c003104e1e243f082ed0f2a01a4179809f087a191c4488a47148a293c33883551316331c41b8d630b7a30647a691c7011223f448389491266248447980410016091c42d885d1a9a19a408c88d10c59002e12084d700a2002a020c4490a9a1cfc6158a810081002e17985fd04820d2c22190fd0d323a1c1eb81130016080a04fc039148e0266060889080d3000c5d285510a3e386c53c8a470916333c48d85e28093012400181b900d201fc36f82c9058618ec1298099001e004c8e4809f0381026616480858f12209c6cd81c080d30904161863b053e094c3ca8099074201a4110888d052a003c009942d0efe29ac5348a1b1a5228947ab848d13da04843f988f912a6287c6a08743097e1f7a034c09907420b0c14f82530b9217f40e78267010a0bc414a800f00261dfc8e4806914d629a474089651a5228947ab848d13da04843f987f100c6254c2388d4112ba02fc1ae4069a3921dfc1788c191e9e2a4409d841711fa048452e8a5f12de259451490630fe601a414383e1065904867ab848d024104b65238a451a52331c7ab812c81330bb416182530dbe00e45348099044202e6a168e4b052a212410e40998dbe094c01c8a691e9a30641ed82fb0b9217f40328295001e004c3bf934d15223ba41ba840b0826297413381af11c225bc4b2937d08ea11844ae40658b6a1e244138a79045e16ec257801915ba1bbc37986790a11012604c9019013201fc0248c5900062b0c4489155148a331c0328ac31122291466387d316da50b45b24065904e01942db810b07620dcc33c8076813f12b42db84872006221c3c5861702be295410b83eb07a1012604c82b10132406404c807f009202363e983688093000c8aa808d0a5a000c8aa808d009209d45238a451efa027c6948cc705b620547ab8a591146306432083e10d6e3d3c1f28b16813f000c8aa808d00920a2c3ca8a47148a293c6948cc714163df460c86411e9e0f944818a2b04d202e47988b1d013e4d3429c8824817329146638003011a02e43c5878d02be077c886412d93da123409688f68173000c2da87b30f6a16ec257829b14aa45fc03b83d1206a057a024c5b500060d2c20f8327112202e402484b30ea902e65228cc70171012620f830b0b6a1d5491782970f1613440b2872100923cb4334428b8006023418e852d000601945358d6f04eb3df444840658de6209c3c48d171176383c20588491f46019410b82af1e560c441f683cc811b16d4256865b001215bc5688487011a221c265846d0c2d09a62dd8310847f15a472b844c8173345c37986a306ad026600182ed01722e2c5c0809916fa3dc44249111043b1e244138d9b048d026605c821d013211ca111cb75088a2ddc88092550822249c39f87e10fd60104116826881332dd42da8b8b0006026432d850316ee08fc681421d8006052e23981038b6a12b432d879d0012088c04684cb27ed02e600180b90872040c2b48ac3112229146638e57089a1e244138d9b0251040e05c84390006040c0a5854d013204a20a5c43b029629e422684431522332457241038876040c0a5c4ad02531f4420d41038b6a29e4226844315ca29146638a9108161f44111865b083502e617680030172040c0948275043a12bc2538311051648f4153814b1b4a16dc14d428b904e33141178162843b09d45618891148a02e4094800302060bb453c923d029635542db840b044e087425985f10cfe0a9a13ac129000602e42da808504ea48f41938891095e040c17682a71b4a0a2c14dc15705350a9e1769416853719e424e4275825248f40948003064e224405c8103010a0bb410e88870f161e3430b81f104221eb413a828b81aa14b213ac15f04ea19e433f807684eb0c9c22082e101b619a43378cea843b0c9c4488a45198e291c1aa8d2900061ecc3db881503e2228c34e844101b626ec6d58331172e2e6c17780d503bf212c3294129800602e4081824109ae12b453c809915860b6c4488a47148a293c41b805d1ac604a45fd8b5918122f945d08fcf0efe042474e82f106ba2744975822d0b5a0caa094c0030172040c04c8ac3112229146638a4706aa12b453c899105da052c09488870f16185c0af82110f5a275445f88bb081621241e688750b2e)) (q (ReplayFast.packedGroup 6 0x4cdca2982eb04e101463e987d116c1013e0028003035a041403780510dbe094c0dc863b046e088401c897909ea013c1339273035d01460018005035a0144094406f8c46042c008808e80a300140828003035a01440478473035a01bc057408f8c4616dc2e9808f003a0b9408d842f1b4a0354243827708ba115c0f2917f0ece1d7425785570a2e059206ac08f0c4616dc2e9801d05ca046c20f830b1b4a03542cc84af02d64c3c2fc40d5a2fe01dc1368430811f188c2db85930cc64e9c3458da50a26023a057c891163e18fc59840ab877601fe037889080a300140828623000606b4027805100fe2244523801101562ed401c8b8a81572914663806f24aa2dda008c2ed0a7e45fc0088da503960744088407f835a0eea037ca4700724f32034d0f30ac215ca028c53f0c4616dc3c4802f028e2b72027c2ed0a7e188c0d683910092072c057404983a24fdc22e402f904e0a8a016c121148d00160018049000a01fc01781b90c76078416182530d660b24060802d052a003c009877f1c16262452e8a5f14ae200c50d8a29198e3f7c18a8c19285a395c15a86ff11aa08a41789014805b0b0c12986b30dbe0a7c3ca802d14d629a453788031a52445c5058e0b114e0f541f080d4805b1b7c41387890586094c35987951832014413382f11e9e0b1c01680410442013c0558e4a805b168c37988bb1482212440584ff02da1a0c0168946808316f40d5804107da45fc192851b10ba0c7a020c5bd00820382028cc19069604ec2d186f300de22fc5208a051f4a2352020c04105ca19a2017c0052032001462c8005011a0124002807f1de2191c448800303c6195c1588a471a521acc45383d50522191c6678d1f149e282c3ca8f5701aa291c6678d290d66229c1908f570522191c5228cc7149e282c247866d0f2a00bc0348ebf00a100be5238d290d66229c1ea8647199e03b452a8b150bc6002e0738d5c800b0124005863b03c20b0c12986b30372000c060802f0742001414a800f00261dfc70589892392297452f8a571452331c3f987f11832392c72b82b509fe088437786ff11aa248c2de84d30d160bc44df81570b02405403b852b0a19001617682c304a61acc14f87950f12209c05f826705e2001407d822108fa013c47188bb0157102c4248112800b02ac5358a691006404c00240ab8de61acc45d82dd109202ac50340fb904e1e242de80e107aa45fc65c84b503e21c4a070c5bd035601048e686190cd20e64217885d05a902fe413878905da0b0c12986b3053e1e5404f822108fa16840438a6b14de238c40188e714160bd417b88ab03d6186a043c34b074202fc16e839f140900be16182530d6606e400186df06720bcc1ed8039155a297452f8a3d14d207c451480e11e9a3064696829500261dfc9a68a91202a03ea005c04900061e540058bd708722fec55d85cd171608c47538e1b20762ed45238a45149e333c6948a25222e20dc50585d7114e0a441ea832101aa30243bf8afb15c624144cc89bd139600bc2d28187174208b41ac8e3103421074043884f04c2388a06ac7e1160e14e429e87490bb61bbc2cf85a30081022621e80391749002e024800300160e8402580891f9222445238a4d148a333c6948a1d198e017427480d5170210ec5ed8feb0c3a4e846858121025a2e5c09d8f2f17ea1dfc4f68905060e23ec1cd81d482771e2441380be825b2244522805d198e330c5238d290c3a0d541f28db9080a2b22090cccf0d5236f400240bf883e02fa06ac04901123f244488a45198e002c02583a105da000c3ca8121025a08fc0a780d500d22df2096cfc91122291c66784e9149e282c522805d198e34a43f088270ce204b4204856909ba112446c8a4106a62472096c1ab0d66229c16e83d50dde47342e1804082430124005804b01123f244488a47199e13a45278a0b148a331c6948003083e048411f86b303c6053c453829116fa2f7c1ea83e3091a4b7c03187d1037a28ba090c41f148a331c3f08789104e19c405fc113035621248ca92c91176146c2e18386811301240448a6b1ade0262044c00b0092012c04480bf17ea3cbc553843b170218e445e81a5018222445238a4d149e34a450e8d630c3a267c4f688df11ee24e40e28121172e0bc41f2890509ce272c116874282434a5c5a78c63268902fe0258089154e10ec5c080030f12209c0608891148a331c41b809f172e0bc41f2879f017e1aa42d1814919e240ec4e940bf8bfa16f40d5806b0816044c42e8669087e02fc020411383564b24406880b064a0ebc13d852107da059a04fc82705521e2420f81bb030e4df41bb92ef083245fa044c5fd05da000c3ca86471122291c5268a45143a331c41b808908ce111460c809f089a1dfc72b934d15221bfc20580c908920bc4876835113a223843a185a5136a1f4426240c98b7a4a5c0dd818726fa13448bf851d099a1294244409f949e282c5228cc70c8e1f843c488270ce216f40d5809f0dde010434480bf89a6151c8bf409f91760b74424869d01922032044ca4f141629146638a4d143a291c6948ccf0c8e17f41d082ed01aa382c3598d1f0b7a205433688a7091e0b741ea82910dde01040c38069170a2dd43bf8a91091a0f941a88acf11c21d0c0ba89b50fa244a42f14069948e34a470586b3114e0a443238a45198e293c505848f0cda) (ReplayFast.packedGroup 6 0x2f9435493f0805b01a40088005005a2a2c2228b7700d62dec0448b7d08e602760e4859b013902262d186a90c6a4e8415b855d11d2291c2f68d2680d70a0c001402d80d200140088003005a02240558129011202ac0e4859b013a01ac06ac82728ae0232055c0d5077207242cd809d069902260d680890251023e6d28add0f124842044c1ad01aa18bc1dd83db035a0bcc0e4871b0eda1a7451e80db011d00b60e48335152602249e68ba50b3602745d38635005a0ada04ec71b0cbe1dc2044c003035a4f32034c0690dbe000c00280110372094c1ed82f30c76027404440a383c2094c0d783b91c3102760018005002206e404e823704a600e44f3863b014e001400180110372027431d804d0cb216d412983db05e642342f8830f0ec6036c2578525065e028c4b8896b12de0a540078013145229743bf93850fe219f4454409d84a60f6c179863b035a02260f086a9005e0a54007801303fa1dfc3404069811201a4094404da2ba0bac36c8da50b7621ec7898757099e0132034c08908e60224034869d00220014001809d279a0bcc06a8977155a0a4c52b81f10fa21b645dc8c7b0b521dd44b1409d811201a4002869d00064f3417980d507b628f431780db0772023e2da86d922ba17dc6d282eb10f63c4c3ab92ce811300440028003035a022404e808f088902760088005000606b4044869709ae01a434e8795013a2e2c5bb8b7d16f61c049d0855d0c6a0c4c4ce8413082a23a426083b6813b02240028003002206b4047c02f00d502260028003035a01a434e8011011210e45c58bb5022a2f5c1ed8aad0d4e07c43bf8d2d181102260028003002202242228335035a10f42d182f3005e11344828a470139022600280690d3a00440448003035a2dec2d1802f170a1dfc3e98b5b0a7e0bb4a2b81410c0a41dc88081cb1db102260448aad03e2000c0d683db05e6197c3e981bf011e04e45b190fd167d023e36b8b908113000c0d68ba5011e291c0448d2913b6515a034c06901f611cc055812881f701a42398069247a01a4094800500d203ec2da8659211a17c43b180db19c6007417293cd00720764534881510e6212416988bb1b9e1bbc855862a814700743c48827252501a60348005000606b4008802f00d62e2c5be911528822d02035c34d00d610e45da8b591c322f5a035c34d0d2e01ac17980d508ce1024221843d0aca113438080e70efe468c34d8965223e130c1ec83d713ea17644ac406b968a2e9c2b0944080d30014001804f8cbe166c78d8769039600f46d28d7e8083192c1f681d10145004602780410c7606e40348005000601ac0098011059207040f082c9021608842d0806b052a1dfc007879509ae166c0d78053022625e44f38a190242099c09984f7096e04b2099c4ab094245fc8ca80ed02ae4b2c0af412d883e0c2c1a686130f9203fc10f836e82430bc42ff41138b421dfc6678a25120a3ffc6de87f105ea0bdc29d84650b39042e03781c0808301a40028003008201ac0089018808301a40028003008201ac00882b0813b467c221407f856e3672020c003000a01a4035801100a201a4001800500d600440468003000a01a40358011009e01041a684d707423bc43ca8111199e289400587d3112229146638ef109d213e49668b6521322db43858709117a04b42ef877f11aa31fc15a87f880d71e2441381ab051e10bc08992c91a9a170c2e9862906e609c2020c069000a000c037804100a2004629f801122fe192c6d2819e808316f432e8789104e06ac02091950c521a22034c04f000a000c0348b8b176a2f5c31d84390fa22f1c1ed806f020a3ef4604877f12ea1a6a034c04f000a000c0348253053e06e40f086df05e600e44f38a1914d201fc11b806b0442168431984bf013a0a340858295001e004c3bf87430cee258c159825f13b22bdc1b188f881c30bb4070410b8006209c0dc81e100fe08dc129803914d2042c45e88490345042e208813304ce0b24176839101c31c74017406b83c217f400181b90dbe01fc12983db05e61cec0358267035e039c1d38a3d102a003c34e80e080d700e4534897905e610441ba819b1ea201aa03fc25307b601bc0828221052a16843bf86750d3501a60278069021604a4239829300fd042e034804f000a1cec001810b08ce111421e85d1066a0bcc0828565089a1dfc9c2896113b225ac5148e6b0fa60da4a2b88150fe61fc412f85b30a621b02082c59b104e00bca2981c90cce0bac082410b8006166c0888ccf1a52042c5458b7b16ee2df435582b70c6a4cfc5228cc700ba330c8e38ac9050a13b41388b85005e0724333876e821700e40854111948e16fa085d1fb15262e9c5d282b70c6a04b45228b8d198e042c2b08089117a14fc17694570722102c2e5410b8b361e24413802f0f6a07243338429053a0416138876e81f74f3401c8a4701f5023e8cf8b4480d30014001806f08e6000c002806f0252000c002806f011e19740278069011203ee1dc88908113291c01c915480d3001400182ed011220546d2864b03961db431780691121022617690d324220b441dc8055112209541288a47072207c41aa8089007244047438b4480df197499b806f0c963692070c5bd0cba092434582d90a4618b408c9365022d023e0278003000a209c037808e81ab00e4673408f904e1e24a06406f8cba)))) (q (q (q (ReplayFast.packedGroup 6 0x19a4312862702324872018c003019a1b1405985bd06e20bb406280610062134408c811701f614742f2801c818b08cc9c340318b7a00c4334862c8187000c362814b0199023e00180cd006a1b14059838316b22d3c02680c1011e1bea059c41f0191023e001838308861acc0758a830b7a1b1417680cd0a32180416b8a6914ba297c3e88c19238e3d344018a29168e241c49180431fbe26fc37780610c5a1b9c08c808f16a6209c6a68f870f760ebc1038116811f212c3bf90151c46099446b40618992132c9fb937c809b000c1c186c5019a040c03f4043807229a45038e89004f009c381403782321a5201ad13f0067000c1c18178806303346d180431da62dda002c6a31799000e002813f000600c408380330442099c01a815b0b52011c14a8061120a25e40d78239024208dc09b82c8806b056c12982c30d46011c007829500c21dfc0bf4033820e00c4002813f006600d4204844902b616a418d8047089a24144bc87d1083604dc1b48121088500d60838031000a04fc023815b009a00d434b8d890efe367432082f10fa635744d18b6301ce336c35490f8806b013401981070062001409f804702b604dc3ed8037006901360198003035a041c0188005008e056c7b787db006f440401b85a90a4d00de1dd890512f2279c3e88bb9171e31345a34033820e00c4002813f02b600cc01b8409087a112421d869f0de2431c221403780061e54002815b008e04fc083803700661a5c5618031009a187c448808f01562f32047c6a91cfa0522019c107158600140ad8033081210ec3788005027e00c422482f102b6041c20485a9008e11343bf89051c3a25e43e285c68067000c002815b027e041c059808f00a200cc40a8ac31122291c6948f310a5900ce2128047038600cc11788870fba2322059c00502b6011c09f81070186000c3ca800502b6011c09f8107006e2b0c0188891148e291405983f905e224142d48d9c81672644212804702b6291c5228d2907f20bc448285a917b61a8c79888a7102a0f5401985bb016500de5618bf5155e2f7c35186f10b5222445238d6f1a52271c8d48f03163a1a0c2998b06806b2f445a9864f175e2f4412e89b88063001409f804702b600d406a8107006e094c11080610dbe07841ed8030806f00140ad80d5020e1a5c2158047006a04fc00180c5066a1134179877f13a21f4c4f3836905da0e4498c845708ba00dc280818501fe3f1c56e40c5a6320312083c03b000903ee2648f6881ab00140238035027e056c01d80d504a608840308295001e1b7c2d4877f07b63f4a06ac003000a04fc01d8047006a035419a82f32632056c20485a9008e11343bf896513ea27444f38035066a119c2158ac3087617ac3e986f1153a3b4458083690f8203fc2218391020e3f1c6bc40d5800a4c64002813f00760316023803502b6030e5618891148e0d5401c8ca317562ebc5d380ab8de20652047cac31122291c522803900ba4f045d5404d8d2e08842048b7d16962f243548e7c805b369412d4011940239cc6158ba6801710cc55a4005801618ec0dc8253005a00440028003009a0884380808f03c21aa405582370cea1bd2055c25303c21aa431d82210e0206e40d7834d01ce36f404b89d9104e00bc4d09457039242e40a18423104e4b2428387bb095612841ad40a792da22ea047c00b005a001400181ad046e029c0d68237011e13d2026c005001618ec0dc802d0022000c0348237009a07840d783b901ce025c01780a7818a13d204bc25307ce276463985a3053e0a5400780130efe39244b187f107c20f8c17a80c2809b000c0028011005a01a402686590b6a079404b87630be2007421784af05ca046c973812280ff1f445a3406b88c61d0a005c02d00220014001800b171601ac03f80c5203101fe91e8be50b5210e40d6802f17ae3024354877f1f5a27643e9896316e60bc429f82ed174245fc20f93aa80d7002c0168011000a000c034923c801700b400880050006002c22287d100d62de2005c02d000a01fc0058003018a0142005c01100fe00b4053800b0251029e03f802d000a000c028808f8a7e223417680a70db2072c9c1808e814f14fc6d28077042207a2047c2ed0a7e007404785931e324e9a051cccf15820f9a04bc71b03921964201876d28423a5a005c3b9012e22445238ccf1d66002c1f3409780961aa42d183b9112233dc523802b158101fe002802d0022000c03f80d5000601a42048701011a14fca2b82ed22fe36940e5845f08b60e44205850a80d30274034407f800a000c016801100d701ac002809d0846000c06281c9012e01fc5238d29097a391c1ea881508b61f6417583f31e4e02cc10b84a10f75025e0d68ef080d701a401781ad09ae3acc354806b00fe291c5228d29198e391c40a85e91ce63672035c53f28ae0bb46b4917f102a3694424813d131101a60348053009e197c0d6859b09f642d42658605003a0b9408d4069809e197c0d6853f05da35a430281cb0aee046a016c02d0dbe094c0dc803913ce18ec0348011000a000c0358237014e094c01c897905e6028c38d81c90c76025c2da865911ea100c3b682670db2457460b82eb011e0b22035c6df04a606e41ed82f3000606b404e81e1044200c63548031035d00b60348011000a000c016843917162ed408a83db247a10e40d6809d17ae) (ReplayFast.packedGroup 6 0x163c32f8061013a173c01e862a810f0004322838b0e3a01fe40a827f016d01ee00085bd0cbe23d49a185aa80cb17ec8158001060600cc2c792dd05da03040308891149e358c9188a471a5235bc96e80330f962fcc5e78fcb006e078c0f685bd0cd2205431681191a9a3c5400e40598a421612019c0332055015600085b50cb2417447a805527ee109c38b8763243e219436a820923fd01560008645071616d432c905d06ce4efc03a83ad10ca090c01e404d8002083c102915d08a5012e00082ed072e19642da93711a6e335c2cc86d5075a23c40e4876310ee3a441274033800216d4019865920ba4b74087859b00ea284c1bd4043804a1f2c6788b99251e0be420889270176407c2164033a05600cc02187cb180613ac38c4043800200cc96e86d3007319fc0b94033806640aa01bc02918062fcc27580358d461b8a019d2dd0002196c181809500c200c42548c8d1d6a046434a857509e500c6000865b0606163c03086691d6900a618b8000804f102c4c44025882a016200ccf3111461aa45e640178ba6092400e40038e16105445f4001802e000400193190199005e0018001027e005c15d8ed30c91005e00180cd06e210ac17693ad08ba06147bb8db68003000c0668371004a005c0dc81af06fe0b24176800101c214fc0ed8da50b96072c9fb813508bd00060128017003218ec0d387770d9600040dc8003035e0dfc16482ed04420a7c12980cd06e20b346b494570cca034c14a851905e60f6c01386430d3a188c15085a90e02102c21b402780060dc406682ed0e3a040200bc025000603341b8802917161b14176803101c214fc38f8027002e2a44205845d08ae172c0e5840128ae31c200bc00306e2033436282ed0a7e009c2228a690fa22de40d694570df620546d285cb002e072c0b793f6806344fc014c02500060e0c5ac800307063b4c17680cd06e200cc070853f0e3e009c3008a690fa22a445a3840b0b96515a013c41f0c05009600c8003019a009412981b90c760b0c110847d035e03dc1bf82c9004e00a40f080e70d66397462589d90dbe331c05f942d052900a6176863b04a600a46948a2500721b7c4468295001e004c452831507aa4c4a014c221058618ec53480b8804f06e400180cd0002069c3e681a70eee172414f825300521b7c0138295001e50b45348d2905560c640da40298eee0bcc01c83db0b12281c53488bf1b3e1ef42f989a914ba0af41c7896f12ca16b446981f70f520ccc07181f4804f1ddc1a5819d03fe1a8c2d4839f1042208c52b8f570052229c305831912c90096012847300060dc40668019004a2e2c3e58b830d8a0bb40628b4116fa2e047cd844515162b0c01384ad14f21c7c88a942d14d629bc4738a0b00620c2c20f8035144209aa01ac003019a107c5c080ff0256441451a818f048900c600186c5095a29e438f942d14d228945358a1b0a3200c42d480350cf219fc6d284e300ed00d63bf91ab00060dc406682ed018a41c436689bb006e00d425b84ef1e3a1f2201bc78b0da21a2494a857b27ee441201ac4ad1b3620546d287f1237e03c2018d42d14de282c5348a2514d6239c3bf88e9057e18443068e29017a0bfc095863d0d4628d2013cb7d17023e6c2228a8b15861aac14c86fb0d66156c35088e71f66392a012c0191586000c1c1803316962d3c5ac807f0df2000c1b880cd1da60bb406283831506110c012871f285a29ac534896f11ce34a43008f5713da123446f88fb122e009c2d480310b421bea018c88106161724256861703e24e2412283330f160f540af91c4804f0afc17e860c804b135c37c800307062a0c2218ed30f2a0bb40668789104e366c37d85a101d61acc4718a41010e010c28c4019803200c431d81b9000603341b881af06fe0b24176871d006a038429f80c5004e009402a83b903c20b8c51f80e7007a007403b80970b2609c49d34035834e000c06681b9035e0dfc1648001006a1b2a018c019000603343628031227e009c23940358cb2166c0e3945700c204e42798553054a0fba018c003003203343628383006601fc013c59b0cbe515c03081390f6213ca012c1ad02ee165200cc003019a00940dc863b003206bc1bf82c9004e00c40e7804b013e030407380968063009431d82c30032009c37982530d4606e400181af06fe0b2428c833907b629741de88030026404c03281e0804f000c1b880cd037206bc1bf82c905da03142e082c304a602cc28c802703c21acc03d81f1049e095c11a80550cd2018431691bd0232045c00e851d01f5009e129803914d23d3460c83db05e606bc2fe85c900ca093414a800f00aa1dfc54888a50cc2102c2098a5d03e24df4483896f12ca0ccc23080dd1285006601282c30c7606e400180cd0002069c0d7837f0592009c37980190d96018432d8a13191a3ad42c8803680334df400c80e8804f06e400181af06fe0b2406686cb00c2196c75a86690b1e03cc1a486790b71009600180cd069600d43ca86c50062009c5458b8b088a2e045a08503031e1bcc2ad87d110062de408186fb0baa168c1f386830bb604c406f852f08ca16743a6849b0f0628144d38025073d009e0188003006a0e0c5ac8b4f08862a0c37986a3009a030437d80a30fa2281c534874d1482009a018c00306e2033401a86c505da03142de808f018600c402a81f905c6)) (q (ReplayFast.packedGroup 6 0xc000802d0bf5024e00082c505d2022e04b806e800700040458003008e056c16280bd00a2024c98c81ad0b3600ec1a68d5d0d2e1f4c5b68b5d16c62d943bf82f90d524594084848b08d24112049c7d30002022c1628003008e056c5b48a8716da2cfc32a8891015600ec5b2408d87be22a2045d02b0006022c02380b702b64b743e5813703f634ac049408ba05601ce23d8000802300044138789075e0c2444591830b85000e001801100e501f62de8789006501ce000802d858a0232008c0010022000c1629018804b022c061804e802b41bc00040118002005405f80030f2a0b1403e80b5005a1a5c05680cd015e0a4c5238a45199e34a4663883700e6009400880c90d52019472384bd0bb60f7429e8b0710a20362066c001000602fc00a807d016a00b405682c5069a22445238a451a52331c41b80110192212472388150fb102b600080b5058a014c028407389d22a6a029c0010c8a0e2c1628053015a01cc1fe8007277e12849fb84c709ed02b600082c500a619146d28b3b0fb2514c25582e509ee29e4241402d8002000c16281ad015e291466380ad00222124016807307fa03d436c839302c617e42538309246a1ebc445402d819a12bc01640cd8002369459980cd0dc217e42fb915d0ec215aa066c0011b4a2ccc3dc821522ba17e419b888a815b0004181838b0c8a3e146d28b3b095e1b54599908b0bf2155c37080910a221ee49fb833f08b2115c0e480ac816b00041628ac31122291c5228d6f199e331c02e846f0946104445c80b5019a025c02840cd80020b140378697019e4a7468f8034816b2e5c5478034812f0004181838b1f0a2cec2578da51b36165c1a2407d8002000c1628015017e014403e873b035a04140888d2900be0d344488a45149e331c41b80971ac603249d0923100ca342c06680b480bf026402f407d8002000c1628051158622445228cc7106e034c037807d0fa61f0c4938b5c81a700041628051009e12b403e8a79019b1f4c96640b5917a30ac4ac84ed17350266000838b00e6072c32593bf03a24fda02fc001058a014c02f86451b4a2ceca2987d90c5212ac17280b50aae15e4433408b800219141c583030b6e3e143118da5167612bc8458557089e17e2037c29900a61c9400080530716466c59d91ff000e1e2c25084fd167203343d9405f80020e2c76085c32159013e000838b060616dc7c28da5167612bc33f85f909020d7a00ac001002a02fc00182c500a20024029805f0cbe013c2cd802f216a13f406f860509421ec40c583092469017e02f8098802b00042de80bf00061e54162805100de005400480c11122291c5228a4f199e34a466388371ac6282c064923100ca022c07f80d318b23d340f186b3114e123c06c899f0a7a159c5a981250bc503661ee88f7160e17b40b440d380021e2441383b314f23c3c3da84a10abe034c10680ef02aa0362045c7d328250026000856f0dc2002200ac00100de0b1400a808a81bf197c2cd94530fb213ec1728482819313c49de403d800200bc413919b00ee08541758f0704de09cc6f99237096211dc01e90cb246a0e943168dbb1a9900be04e802e81770004162830307161d141b585c125f9017e00082c5149e358c5228837148e34a46678d6f0bfa037c060805f2096032202fca45198e009402f80bb172d037e00082c51de212f41ea838101b603041f340dd8002008c10683930612494c07c868881ab3d7c06e80d503f2101c36d40dd80023d7c06f84ab2116037206fc001076601da06ec0750f123d7c28d91568177291441b8cc7148e104405d8c2a81ab000403a85bd0f12146c94991570cd2008c8458dd70d15034e0008da5233601dc203821507664cac3dd8887145a1272045c00107160b142de8ec100a6022c1b58cc109a2128426480fb1e1e1ecc27b851d233603364378c82819300d45cb9169124d00d60148034818b000416285b506060e2c7c28b3b1b4a12bc8458080802b0004181838b1f0a3b0459d8cc1002a19fc18785170c422732061c0010b6a0c0c1c58f851b4a2cec33f8504817f000c05ec0010fa60b145af40339d8e0002001c5fb0066000c3e58c03175a2f745cc8b5113f630c49394097812e2e4a044c0010cca1cb2001c00100660e2c3e58c03175a2f745558003179e0adc0a780890c6a16845238a4517e634a46638065238e057414283dd09da09c44528bfd0c8a205404382e5017a4efc03b93f70cc64e9a05ec2710a3646846a680b98cce07241df4003800200cc3e58c0300061f445df80b90cca0d0481540b980522f743808aab17e62b0c35188911ade156a001c00107160c0c7c287cb0b6e000c81580b3a5ba027e3328340800700a4555803317ba2eb46018bf3158647bc7b888911092215442b8797148a35bc7798cc71e06156c001869d0d6e0e5414280770a3605ec34540658d7a4162021c001072e197499b945700e209c2019c5fb00ca00cc2fe809f0e761f2c6018bad15562e645e780b3148e291466388370086025a059c9ff1121025e20882f9198e20dc57c90ed1aca025a051c029097a1aec1f3409f8052019401980c11122291c5228a4f199e34a4663883714161f2c6018bf3175a2aac5cc928f179e3f2c8e38f4f18320be4493873f1096229c0b88aa50929025e0cd870c80cb0194019808f80020e2c181902b25ba) (ReplayFast.packedGroup 6 0x4cc06381428143108c050412d81920b2c03f868881db02fc096842309c1026e05f80ed1d9e04c200dc0ef05da006c0e58ef3013505ce210827b027905c600180a7026602fc20f91c515522bd4125845682df3254698416d8cfe19e408380b500ed034606485b711150006068800082d7136c000416987f600020b3c6f7000105761c6800082af0b040004155878a00020a8c40f0001053e48c8000818f031c000414ba48200020a4cd350001051e2498000828b34dc000414384320002014c0290ab505067658000827f153c000413d9a1a000209dc381000104e61c98000807f00a401f4007800e000209ac2c5000104ce0c880008263448c000412d8ae20002094cc2d000104961d9800082471b8400041219a320002048c0910001025604a8000823b4284000411b8a960002038c071000104660f78000822f00a45674115a6b60002089d3010001044696c8000820f490c0004103a3360002080c029156103fe633800081fb377c00040fb9f0a000207ac733000103ce6f7800081e3341400040ef994a0002075c38b000103a607a800081cf0c0c00040e380520e22070c0290401037e1a3800081b30d0c00040c9860a0002062c3f1000102fe1f48000817b0cf400040b5842a0002059c2130001029e1cb8000809f000402785c31d95005e1388001060a06ac02785c300ae005c28d8198813f197426f404f800206ac13e91cd0f22430c41583d2808b000417683e91a3210949344005800216f41f483050675000e0028003009e3e0498c8003009e0dc40028f81013e000432685e51a76007e000864d08560c0c7c28b3b1b4a12bc022801e813f40ac027c001058a013c000847b000b0004001800508860e141b482c50bf501260008303012a1b541a0845100aa0bb438e80490eba027c6d1801d0a261a2a04fc11d1552451c94a854509b1009e04f8000800b009c0018f81004e0144013800500a640aa04cc0010c4616dc33280890be217d4254920480ff198c29440278002000c16280271bf50136176859b1ad219941668043281e190c07e8768808700048cd9371194a4924169866a8047188c2db80010cca515c04483ad00460dea013c001058a010c0028027285e000416282ed010e013496e892910921f2c5e78ea117b9013600082c50165009e0008005004e0b14a1740278002000c1b882c505da021c02692dd1ad2515c424807f0d3a009c150407f800235a44249457015601bc2a4807f1a6e079c9fb407f81560f544528a57198e0ca445d406f813201ba026c00100060dc4162808125b9010e00180431f02010c0028055017640aa021c001000a000c1b882c5016a010c792804b1ed64b7435482ed0b3635a404e945700fe212405389890dde102c15093368097000417685b50cb24174026804b049e49249fa8b3500460724201837a808700140ee804300020b1496e40b580020b140028055011d01be000919b279e01da036c00105820922018c0010b9e48a2002c00500623e04001403180020014018404f9bf6000a002c005009e40ac0458050809f0004162942f000200a4002804f058a2b0c0018c29090a1a8c03685e70ab628e40bc880311ce2a2409383e70c1101b60008303012a000c1b88f85000a013c16284850d4628e496e85a90b2e01b47cf80b703da438c8e491a914ae158453489a1075611ba036c0010d460bb477980cd27ee21d442484a31d4a29bc1ea8a0b140606f451a404f80da001405a804f00de014205ad02b00db00041628c2900020b14a178001058a4b740008005058a000c1b880b5053202f451c80bf0a3601b205fc6f901b2297452b8a611006239c6638a0b1c964f843598ee480db01d4176882b019a0c3403680c4817b000400282c500060dc405a829905da2b0c8cd80bf01b2295c5308cc7141603240a28c4309e6161c2c893f7017a1152064c0b501560bb4064869d0b02101c0c083ef09a61bbc16e40d983da034e3e58fca819302ac00080570d162aa43778b0c817f00048cd82c5016a02fc29093f71a6d031600083030b1e0c3446d856c817f00048cd80ab017e1b441c040bf80020c0c2ee40bd837a1d443a986f9253502d6000830308a2025433f8081044e0d7c634904d0da102060008303012a19fc22882ed095217e405a833f049e08cc0408090816b00042288303012a19fc25485f9081e020628b86d0800b000c0028f8100020014018c003058a37ea002c00100060dc4002902b018a1d142e08080800b000405f80b500060b1496e80010606163c06782c505da0dc40308031017a001461480c91f3e02dc0f68a57198e2684a178d1723921bcc1d583c927c10326066881503a60322067c00121d615b2066c59110b621d2064c001102a3bcc79883fd14c2282ca178d170de6102c3a681bd08b102f6000865b017900c6000806109ae0b14181858f06e216f401886690c5a046400e85590b22016406488490afa033452b81d703d903366148f9f285e000450b8cc70bfa3d3445e840b08264dec1b380cb920e118410f89b303650326000805905da21d42c284d50a9214742a593812529016642d80588187032c00040bf911e000a05ec0950b2e12a427940b5817a065a046c6af011900163548004815f0ebc0a8827902a902b63478000815700042e182051f2d025e1728928805b22440048ac28007))) (q (q (ReplayFast.packedGroup 6 0x1bcc0188241003a099c1fb83c308222be42d885af14d629a47408d2923524dbc82d936b03ea23dc4c188cf045a3e3c1b080e3025604bc6a5401d80061b7c073801d012a14ac01140318006002431d829500263a7a011c0030012002c31d82c30de61a8c0d38777044203dc2d4803511d2239c4b28f450306456c17f84c1119e234c4e487bd0b1a23646c78498803b039c04a882b00ea029c176858f019e216c28a89f1101d005e00181a7003a008c01886310006005c05f80c9034e029c17680ef028a4ba40e580ab085e01fc3e6823728ae288c0b5868b0c52046a01bc017017e0324075870e8063000c0d38631000618ec36f803104ce10441fb802303c2069c3bb8241006e0a540078013007208841ce85a1144e29ac23c8677223e1fc4507825f04ca098c3848af7128a26fc07091270f5100e60018031003a069c365865d1ad24cdc3148042806f000c053803107ee099c01181e1003a069c3bb8157006e08842d081af069a02e40848d4d208a35a425f8236806f029c0ab85bd0cba027c03686890a461afc91640318006008c00e81a70c62000c07581a7015600c43e6823728ae00dc03785490072368c5548056807303ac055807f0d1500dea2b80eb00e209c2018c003034e01ec3654023800600740d38023026218c2011c003003a077411081af0c4618ec36f803104ce0fdc01b8295007248ac5358e810f2617fc11b8023059100e600181a70dde419436540378006007431185b7034e03d404486ca8063000c0d380eb009202646df401d8016000c00481a70c760b0c00e803103c21acc01b8a69158a34a4110800503d900de00180bf006e06ac00281291966088201bc0030012032414a800f002607b45488a5f081628a460983ca8063000c0d386310006007401882670b6e172405f80c9034e1ddc31d80a70266025406c81f10762054414a800f00261ba40a581071a621bbc205842f117e3d042ac861914d608841c787930f0900c605f841f238a05bc04d401d800618ec36f801d04ce0fdc01880d70006002400582c303c21acc0d3877709ae06bc060803914d629a453788031d0225946948a0b00ca382c9b7936b006e018c3d089cb139e178c116871106c900e600180090d6610440d38f4d183222f442b87c311c2240c4e7803714ba29844018e811416249c89a81270256178c24b8364806f000c00481a726de000c004800b034e01949b588f68063000c0d386310012002c001801d07ee099c36f82c3034e18ec1208031044203dc23e8d430b120f0c5358a690b5a3a04694936f26d6416c47b88ff119e261c1168927226a042407140318006069c36580c30072025200ec003034e18c4001801d0dbe069c36580030016002416181e10d66069c3bb863b018206bc018822108fa1684562802912ca22fc61083a31d3500c6001800909ae03ac07382c3034e1ddc31d85fd00c2163c33480cf0ab2164402c8295001e004c0f68e9f1312297437f840b0826286c9bd80cb1bc1007600181a70c62000c0d386cb01d60202005c003053d00261298003803a002402380510006002c06480bf0242109401d813d006203e406f8139022202a477f82e5278624a46804031800606b4015cc9502d9007600180f300150026005800300121f4c079836880130024005800301e6014400e803100d20d3477886a90b4605741d0889119ee291c6ae802b01ca333c694902d114e04044514031800602fc06480a1005a369405682cf033e170c0af812c805b072c020401d8016002409d801d000603cc778805102ba0e8462c80c111221acc5238a4f1aba333c6948d632096229c4518291102a0b3c016902d0a7a028a016c003017e0324016813901be057c05a8112805b000c05f80c901f200b40b380f0805b000c06480db017a178c2458616803b002c00180f300a202fc3c48173024a08ec4138f0f02323c8403b800701da054c00e8129088e0332010c5b70189005607481231b4a0052004c00b000603cc02881ad00123164561808b028e3e040168a4f1aba358c825805c803300c400e400ba5ba40ac001800b026e0112005d02b05da029c00180bf0bf6008430492dd003202dc0058a39027600dc49481451092102c21785830afa50bc11e89890156075a005c0192056029c00180bf25ba03240058037013a0514217922922c2036201bc5fb0042034c0f68d2b02c1002e81580a7000602fc01080c901fa107c005808f039a34c200cc5fb0042182481580030742006c06980c1003228e409d8161148e333c6948e51114e228c29e803e803317ec01080032056006c060860901a602fc00281870b4605845238d6f199e34a408f902d00321e8401b4021a056045400192dd0192029c07d811d027e058c0878045012a165c0a18091142605c40b08a45198e04cc05f81130dd232540108d31020e50bc2058da882db02fc064845b25ca0bac79980a901be03a4795415d800603cc09d8f80820f19fc28b868a81a316dc06884870f160592059c0b302ba1a346d280e9020d04ee00180bf191e04ea080c53d02010176522805d1ade00d42428be519fa2e820a3c5b701a2051c09180c582da17e2019c1730f1200cc1bb80ce802f005c0628176803705cc05f80a7003505de06481ab0326005a098c0bf0b6e188c096813f028a057c23f842e822b000c063c115027e) (ReplayFast.packedGroup 6 0x2c0238295001a0052005c0030319002600180070f2a0004023800f052a056c00280110026005c00480c9017e0484212813d01f202a406f40098006002400582671f92078411085a908fa0b0c351877f0dbe0fdc23c92a11c5a4a7c0528965081a162452b8a05098614d44fa810d011a22a43a585d91879005e0018001000e04d416480930381004e0018001000a004400381350592011c14a801304ce005c1fb8121084a00ac09e401782b6000c11085a9120a00564bc85ff035d004e075801e802334049e140078006069c3188003000a088400080072632099c0d7810902b616a40238295026e08dc1dd81f307ee02fc2128144800f000c0d386310006001423e800102b608842d48047052a1dfc022807301ee0562002c03b0003000c00b8135059207040048003000a18ec00382210e020004007801323920b0c14a877f002e04d4164801103c21aa42d1879509ae014c133822b035e0d3415689e713d6333c4e3900b127e28742ed85d900d61672003c003001218ec0028001001e004c8e482c3002e04d4164800700d20702000c007017e00440648005002e1e244138015003200046a680ed039221b47b38f2104361dc2000c173104e1e2405f80c910163e8c0aa8d1d0fb210bc22584470b2614540004019802e001c4138135006608ec08c85c10281001e004800300221b7c00280170c7604d4164801904421c04003800f002607f48e483f70586014c0e040078006005c09a82c90382000c00b80050022006400a88270f1218ec110870103c2168c36f80531e1e0b3c092826707ee040c03b8411000e0dc40d7834d1bfd005600180150c75006600180090016001400881e10b461b7c00b863b00320a5400780130efe02ec1fb84790362259452b8707144e023403c40198006005c09a82c9000a00440f086df0c76006405d802f04ce0fdc11b80030016002411584110b4606bc1bc8cff1a0e25e43c18ccf1a52262c3f5858a8033000c31d8017000a004400ac0030012002c16181e10d5229e424580c1007240b2008c0090006006c00280170c7604d400882c9001e47240c682c28023006400b40058006001400a8011002e18ec09a82c9003a008414a800f00061dfc05f802705860704001803704ce02fc0f080c9044206bc050834d021200b46fc8da5015a1bbc167819f02c90086008804f002d00760018011002e18ec0278012802b000c008801701660b240e084ad002a008200cc0030031006e001863b002e004c00cc789104e05246cd84348023000c0028221003207842d08011052a18ec009800f0dbe0074161801b04ce0fdc87a401b8006005c09a82c900be070200cc0030c7600440098017026a0b2436f802504ce0fdc208822b1d0a000c1054011800600444248019002e1e2409a82c9000a18ec00d81050381006e0048003044207842d082c31f92019a008c011002d006600b88270f1216dc07a814f094e148c9569156800b000c00c8017026a0b2431d801b017e001414a800f00261dfc01180278006002406481e10d66382c4c48a5f081628a489583ca8037000c00c8017026a0b2431d86df00360a540078013003a008e08582c2803b000c00580090efe07843598e0b1312297c52b8a29198e1fcc60c826507521ef44ef90e28037000c36f8017026a0b2431d807d04ce0fdc1158411044a000c00b88270f12006409a82c90b7a18ec424885510ae203440583af04b2148428d801b0cba00f432580af0d11006e001800b0012040c36f807d04ce10441fb81e10b7a0b0c35981af018233fc4bc897d1d0234a44c58a0b0052416c1da89dd0dde23f406a893301ba02c40a640198006077416181af0006002400b80250c7600640278295001e004c3bf801b1312228c2058a5f027a28a4895401b8012002c3bf83a10d3a1ae435b801b14d234a451288a50fe60a2408b401b9cae1bbc06840198006005c09a82c904ce0de4115863b0dbe0fdc2088e85010a004a00bc003034e005c00e80190c62000c05f80c90c76006c07781450026072c0d7840b083e10bc133802303c200c401382210e02325c460403180061b2a013c717014e515c91493370a8603fa011c003014e02fc08e8169021e1b2a00cc003034e18c4001800b0012005c01181e10b461aa436f801d034e1ddc31d80a705da006411087011496009c11b80870e3a35a41a688491a9a1b2414a81fd14f60c0417f89d914ae235c02d88a9011a0f7447d40198012000c0f085a30d52069c31d801907ee009c37780311ad2515c99b8555008500c600181e1046e0ee4a0840278006168c0d38777036221246b486ca8033000c17680a7034e039c38e858f00321b2a011c17d0006005c31d802304421c042d4801d034e1ddc0138159009a0eea013c003004e1b2a011c003003a069c3188055014e012a00ec0090016000c00b81a70c760b0c35186f3006200741d080c9017e008c0f085a3069e276452b8e0b26de12f4411811702ea1782011c003034e031c318401d800600240d3801705861a8c31d86f300621f8436f801d03c2168c1e180830006002c004863b0586078407385a30de61a8c0d38777018200d40c481af1006259401186a507ce40b418082ff09221b1c46b858f1046270406790a30ab2143a01cc8030069007600180830012002c00186df034e005c16186a30c76)) (q (ReplayFast.packedGroup 1 0x11c00381350592002498c800b000a0fdc05f8121084a04f421a80f90272044477f8097050100160018007026a0b2400480012632099c002822102b6) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447684 : (runProg 6 (evenMask 217) (s2447684,get4 s2447684 0) p2447684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h51 h52 h58 h59 h61 h64 h76 h96 h115 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2447684 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2736,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z866,Z3756,Z866,Z866⟩,⟨(R u96 Z1522 96),Z4151,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2177⟩,⟨⟨(R u7 Z294 7),(R u57 Z2928 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1053 u69 69),Z3902,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1681 65),Z2287⟩,⟨⟨Z477,Z3380,Z477,Z477⟩,⟨(R u57 Z1235 57),Z3978,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1855,Z2394⟩,⟨⟨(R u70 Z668 70),Z3581,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1390,Z4055,Z1390,Z1390⟩,(R u71 Z2003 71),(R u57 (R u51 Z2502 51) 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z3795,Z899,Z899⟩,(R u96 Z1562 96),Z2205⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3178,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z3920,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,Z2331⟩,⟨⟨(R Z525 u76 76),Z3427,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1275,Z3996,Z1275,Z1275⟩,Z1892,Z2419⟩,⟨⟨(R u7 Z703 7),Z3620,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4076,Z1428,Z1428⟩,(R u57 Z2067 57),(R u52 Z2553 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2794 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3841,Z951,Z951⟩,(R u96 Z1614 96),Z2232⟩,⟨⟨(R u1 Z385 1),(R (R Z3237 u59 59) u61 61),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1139 71),Z3940,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u51 Z1760 51),Z2353⟩,⟨⟨Z553,Z3483,Z553,Z553⟩,⟨(R Z1317 u122 122),(R Z4016 u76 76),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1926,Z2439⟩,⟨⟨Z752,Z3665,Z752,Z752⟩,⟨Z1465,Z4108,Z1465,Z1465⟩,(R u121 Z2106 121),(R u52 (R u51 Z2600 51) 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2841 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1017,Z3878,Z1017,Z1017⟩,Z1640,Z2255⟩,⟨⟨Z431,Z3328,Z431,Z431⟩,⟨(R u96 Z1194 96),Z3958,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u52 Z1807 52),Z2374⟩,⟨⟨(R Z627 u69 69),Z3536,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1348 u59 59),Z4036,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1968 7),Z2472⟩,⟨⟨(R u65 Z824 65),Z3713,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1499,Z4129,Z1499,Z1499⟩,(R Z2142 u58 58),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2745,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z876,Z3760,Z876,Z876⟩,⟨Z1532,Z4161,Z1532,Z1532⟩,Z2185⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2944 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z3906,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1687,(R Z2301 u61 61)⟩,⟨⟨Z484,Z3386,Z484,Z484⟩,⟨(R u121 Z1252 121),Z3982,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1866,Z2399⟩,⟨⟨(R u70 Z676 70),Z3589,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1401 u32 32),Z4061,(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2016,(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2781 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z905 51),Z3806,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u96 Z1566 96),(R Z2220 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z3924,Z1105,Z1105⟩,Z1730,Z2335⟩,⟨⟨Z531,Z3437,Z531,Z531⟩,⟨Z1283,Z4000,Z1283,Z1283⟩,(R Z1904 u69 69),Z2424⟩,⟨⟨(R u71 Z717 71),Z3633,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1439,Z4081,Z1439,Z1439⟩,(R u57 Z2076 57),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3860,Z972,Z972⟩,(R u96 Z1619 96),Z2236⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),(R Z3944 u76 76),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2359⟩,⟨⟨Z599,Z3495,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z4021 u76 76),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),(R Z2456 u64 64)⟩,⟨⟨(R u96 Z775 96),Z3689,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1475,Z4113,Z1475,Z1475⟩,Z2117,(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2888 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z3882,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1650 1),Z2263⟩,⟨⟨Z440,Z3337,Z440,Z440⟩,⟨(R u120 Z1202 120),Z3962,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1826,Z2379⟩,⟨⟨(R u6 Z638 6),Z3550,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1371 u123 123),Z4040,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1976 7),(R Z2482 u128 128)⟩,⟨⟨(R u65 Z834 65),Z3719,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u96 Z1508 96),Z4133,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2154,Z2707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2751 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3776,Z884,Z884⟩,Z1547,(R Z2193 u59 59)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z3910,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,Z2311⟩,⟨⟨Z496,Z3412,Z496,Z496⟩,⟨(R u121 Z1260 121),Z3986,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1879,Z2410⟩,⟨⟨Z686,Z3596,Z686,Z686⟩,⟨(R u96 Z1406 96),Z4066,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u120 Z2043 120),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2785,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3817,Z919,Z919⟩,Z1571,Z2224⟩,⟨⟨Z368,(R (R (R Z3207 u122 122) u125 125) u128 128),Z368,Z368⟩,⟨(R u7 Z1120 7),Z3930,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1741,Z2340⟩,⟨⟨Z539,Z3445,Z539,Z539⟩,⟨(R Z1293 u58 58),Z4006,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),Z2430⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1451 u61 61),Z4087,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2083 57),Z2586⟩⟩,⟨⟨⟨Z164,Z2820,Z164,Z164⟩,⟨(R Z1000 u116 116),Z3864,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u96 Z1627 96),Z2240⟩,⟨⟨(R u65 Z408 65),Z3318,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1155 71),Z3948,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1796 u115 115),Z2363⟩,⟨⟨Z610,Z3512,Z610,Z610⟩,⟨Z1333,(R Z4025 u76 76),Z1333,Z1333⟩,(R u70 Z1949 70),(R Z2460 u64 64)⟩,⟨⟨(R u1 Z795 1),Z3697,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1479 u125 125),Z4118,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2122,(R u52 (R u51 Z2655 51) 52)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3886,Z1035,Z1035⟩,(R u1 Z1658 1),(R Z2273 u76 76)⟩,⟨⟨Z454,Z3352,Z454,Z454⟩,⟨(R u57 Z1220 57),Z3966,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1836,Z2383⟩,⟨⟨(R u6 Z647 6),Z3568,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,Z4046,Z1375,Z1375⟩,(R u71 Z1988 71),(R Z2486 u128 128)⟩,⟨⟨Z845,Z3733,Z845,Z845⟩,⟨Z1512,Z4139,Z1512,Z1512⟩,(R Z2164 u122 122),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3786,Z894,Z894⟩,Z1553,Z2197⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z3916,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,(R Z2327 u125 125)⟩,⟨⟨Z519,Z3420,Z519,Z519⟩,⟨Z1270,Z3992,Z1270,Z1270⟩,Z1884,Z2414⟩,⟨⟨(R u7 Z695 7),Z3606,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1414 96),Z4070,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u120 Z2051 120),(R u52 Z2545 52)⟩⟩,⟨⟨⟨Z88,(R u120 Z2790 120),Z88,Z88⟩,⟨(R Z947 u115 115),Z3835,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1576,Z2228⟩,⟨⟨(R u1 Z377 1),Z3231,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1127 7),Z3936,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,Z2345⟩,⟨⟨Z549,Z3472,Z549,Z549⟩,⟨Z1306,Z4012,Z1306,Z1306⟩,(R u6 Z1921 6),Z2434⟩,⟨⟨(R u71 Z732 71),Z3654,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1457,Z4103,Z1457,Z1457⟩,(R u121 Z2098 121),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2834 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z3874,Z1004,Z1004⟩,(R (R u96 Z1636 96) u128 128),Z2250⟩,⟨⟨Z417,Z3322,Z417,Z417⟩,⟨Z1164,Z3952,Z1164,Z1164⟩,Z1800,Z2368⟩,⟨⟨Z618,Z3522,Z618,Z618⟩,⟨(R Z1344 u59 59),(R Z4031 u76 76),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1958,Z2465⟩,⟨⟨(R u1 Z809 1),Z3707,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1487,Z4123,Z1487,Z1487⟩,Z2135,(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z3898,Z1043,Z1043⟩,(R u65 Z1673 65),Z2278⟩,⟨⟨(R Z469 u76 76),Z3373,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1229 57),Z3974,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1849 u116 116),Z2388⟩,⟨⟨(R u6 Z653 6),Z3574,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1383,Z4051,Z1383,Z1383⟩,(R u71 Z1997 71),(R u57 Z2493 57)⟩,⟨⟨Z856,Z3742,Z856,Z856⟩,⟨Z1517,Z4145,Z1517,Z1517⟩,(R Z2168 u122 122),(R Z2726 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z3757,Z868,Z868⟩,⟨(R u96 Z1523 96),Z4152,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2179⟩,⟨⟨(R u7 Z295 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),(R Z3903 u76 76),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1682 65),(R Z2297 u61 61)⟩,⟨⟨Z478,Z3382,Z478,Z478⟩,⟨(R u121 Z1246 121),(R Z3979 u76 76),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1858,Z2395⟩,⟨⟨(R u70 Z670 70),Z3582,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1391,Z4056,Z1391,Z1391⟩,(R u71 Z2004 71),(R u57 (R u51 Z2503 51) 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3801,Z900,Z900⟩,(R u96 Z1563 96),Z2209⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z3921,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2332⟩,⟨⟨Z526,Z3432,Z526,Z526⟩,⟨Z1277,Z3997,Z1277,Z1277⟩,Z1895,Z2420⟩,⟨⟨(R u7 Z704 7),Z3625,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1429,Z4078,Z1429,Z1429⟩,(R u57 Z2070 57),(R u52 Z2554 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2796,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z955 52),Z3854,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u96 Z1615 96),Z2233⟩,⟨⟨(R u1 Z386 1),Z3257,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1142 71),Z3941,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u51 Z1763 51),Z2356⟩,⟨⟨Z580,Z3486,Z580,Z580⟩,⟨(R Z1318 u122 122),(R Z4017 u76 76),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),Z2444⟩,⟨⟨(R Z760 u32 32),Z3670,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1466,Z4110,Z1466,Z1466⟩,(R u121 Z2107 121),(R u52 (R u51 Z2601 51) 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2846,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z3879,Z1019,Z1019⟩,(R u1 Z1644 1),Z2257⟩,⟨⟨Z433,Z3331,Z433,Z433⟩,⟨(R u120 Z1196 120),Z3959,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u52 Z1811 52),Z2376⟩,⟨⟨(R Z628 u69 69),Z3539,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1351,Z4037,Z1351,Z1351⟩,(R u7 Z1971 7),Z2474⟩,⟨⟨(R u65 Z826 65),Z3715,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1500,Z4130,Z1500,Z1500⟩,(R Z2143 u58 58),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2747 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z3762,Z878,Z878⟩,⟨Z1534,Z4165,Z1534,Z1534⟩,Z2188⟩,⟨⟨(R u71 Z301 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z3907,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,(R Z2302 u61 61)⟩,⟨⟨Z490,Z3388,Z490,Z490⟩,⟨(R u121 Z1255 121),Z3983,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1869,Z2401⟩,⟨⟨(R u70 Z677 70),Z3591,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1402 96),Z4062,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2022,(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2782 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z907 51),Z3810,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u96 Z1567 96),(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3204,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3925,Z1110,Z1110⟩,Z1731,Z2336⟩,⟨⟨Z533,Z3439,Z533,Z533⟩,⟨Z1286,Z4001,Z1286,Z1286⟩,Z1905,Z2425⟩,⟨⟨(R u71 Z720 71),Z3635,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1440,Z4082,Z1440,Z1440⟩,(R u57 Z2078 57),Z2573⟩⟩,⟨⟨⟨Z141,(R u51 Z2817 51),Z141,Z141⟩,⟨Z978,Z3861,Z978,Z978⟩,(R u96 Z1621 96),Z2237⟩,⟨⟨(R u65 Z402 65),(R (R Z3261 u125 125) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1150 71),Z3945,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,Z2360⟩,⟨⟨(R Z601 u5 5),Z3500,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,(R Z4022 u76 76),Z1322,Z1322⟩,(R u70 Z1944 70),Z2457⟩,⟨⟨(R u96 Z781 96),Z3690,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R Z1476 u125 125),Z4114,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2118,(R u52 (R u51 Z2649 51) 52)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2889 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1028 u5 5),Z3883,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1653 1),Z2266⟩,⟨⟨Z442,Z3339,Z442,Z442⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3963,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1827,Z2380⟩,⟨⟨(R u6 Z641 6),Z3563,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1372 u123 123),Z4041,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1977 7),Z2483⟩,⟨⟨(R u65 Z835 65),Z3721,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u96 Z1509 96),Z4135,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2156,Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2752 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z3778,Z886,Z886⟩,Z1549,(R Z2194 u59 59)⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1079,Z3911,Z1079,Z1079⟩,Z1704,(R Z2323 u125 125)⟩,⟨⟨Z500,Z3413,Z500,Z500⟩,⟨(R u121 Z1261 121),Z3987,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1880,Z2411⟩,⟨⟨(R u7 Z688 7),Z3598,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u96 Z1408 96),Z4067,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u120 Z2045 120),(R Z2537 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2786,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z3823,Z926,Z926⟩,Z1572,Z2225⟩,⟨⟨(R u1 Z370 1),(R (R Z3209 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z3933,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1742,Z2341⟩,⟨⟨Z540,Z3446,Z540,Z540⟩,⟨(R Z1294 u58 58),Z4009,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),Z2431⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1453 u61 61),Z4088,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2086,(R (R Z2588 u116 116) u122 122)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z2821,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1001 u116 116),Z3866,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u96 Z1630 96),Z2241⟩,⟨⟨(R u65 Z409 65),Z3319,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1156 71),Z3949,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1797 u115 115),Z2365⟩,⟨⟨Z612,Z3517,Z612,Z612⟩,⟨Z1334,(R Z4027 u76 76),Z1334,Z1334⟩,(R u70 Z1950 70),(R Z2461 u64 64)⟩,⟨⟨(R u1 Z798 1),Z3701,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1480 u125 125),Z4120,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2124,(R u52 (R u51 Z2656 51) 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z3895,Z1037,Z1037⟩,(R u1 Z1659 1),(R Z2274 u76 76)⟩,⟨⟨Z457,Z3353,Z457,Z457⟩,⟨(R u57 Z1223 57),Z3969,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1846 u116 116),Z2385⟩,⟨⟨(R u6 Z648 6),Z3569,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,Z4047,Z1377,Z1377⟩,(R u71 Z1991 71),(R Z2487 u128 128)⟩,⟨⟨Z847,Z3735,Z847,Z847⟩,⟨Z1513,Z4140,Z1513,Z1513⟩,Z2165,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z3787,Z895,Z895⟩,(R Z1555 u32 32),Z2200⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3103 u116 116) u123 123) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z3917,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1716,(R Z2328 u125 125)⟩,⟨⟨(R Z521 u76 76),Z3422,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1271,Z3993,Z1271,Z1271⟩,Z1886,Z2415⟩,⟨⟨(R u7 Z697 7),Z3609,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z4072,Z1416,Z1416⟩,(R u120 Z2054 120),Z2547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2791 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z948 u115 115),Z3837,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1578,Z2229⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z3937,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,Z2346⟩,⟨⟨Z550,Z3477,Z550,Z550⟩,⟨Z1307,Z4013,Z1307,Z1307⟩,(R u6 Z1923 6),Z2435⟩,⟨⟨Z735,Z3656,Z735,Z735⟩,⟨Z1459,Z4104,Z1459,Z1459⟩,(R u121 Z2100 121),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2835 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1008,Z3875,Z1008,Z1008⟩,(R (R u96 Z1637 96) u128 128),Z2251⟩,⟨⟨Z421,Z3323,Z421,Z421⟩,⟨(R (R Z1187 u32 32) u56 56),Z3955,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u52 Z1802 52),Z2369⟩,⟨⟨Z619,Z3524,Z619,Z619⟩,⟨(R Z1345 u59 59),Z4032,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1962 7),Z2466⟩,⟨⟨(R u1 Z811 1),Z3708,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1488,Z4124,Z1488,Z1488⟩,(R Z2138 u58 58),(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z3899,Z1045,Z1045⟩,(R u65 Z1675 65),Z2280⟩,⟨⟨(R Z471 u76 76),Z3375,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1231 57),Z3975,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1850 u116 116),Z2389⟩,⟨⟨(R u70 Z661 70),Z3575,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1384,Z4052,Z1384,Z1384⟩,(R u71 Z1999 71),(R u57 Z2496 57)⟩,⟨⟨Z858,Z3743,Z858,Z858⟩,⟨(R u96 Z1518 96),Z4146,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R Z2169 u122 122),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,Z3758,Z873,Z873⟩,⟨Z1525,Z4159,Z1525,Z1525⟩,Z2181⟩,⟨⟨(R u7 Z296 7),(R u121 Z2942 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,(R Z3904 u76 76),Z1057,Z1057⟩,(R u65 Z1684 65),(R Z2299 u61 61)⟩,⟨⟨Z480,Z3384,Z480,Z480⟩,⟨(R u121 Z1249 121),(R Z3980 u76 76),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1860,Z2396⟩,⟨⟨(R u70 Z673 70),Z3583,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,Z4058,Z1395,Z1395⟩,Z2005,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2776 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z902 51),Z3803,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u96 Z1564 96),(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z3922,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2333⟩,⟨⟨Z528,Z3433,Z528,Z528⟩,⟨Z1280,Z3998,Z1280,Z1280⟩,(R Z1900 u69 69),Z2421⟩,⟨⟨(R u7 Z706 7),Z3629,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1431,Z4079,Z1431,Z1431⟩,(R u57 Z2072 57),(R u52 Z2557 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z966 52),Z3858,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u96 Z1616 96),Z2234⟩,⟨⟨Z391,(R (R (R Z3258 u123 123) u125 125) u128 128),Z391,Z391⟩,⟨(R u71 Z1144 71),Z3942,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,Z2357⟩,⟨⟨Z590,Z3489,Z590,Z590⟩,⟨(R Z1319 u122 122),(R Z4018 u76 76),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),Z2448⟩,⟨⟨(R Z763 u32 32),Z3675,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1468,Z4111,Z1468,Z1468⟩,(R u121 Z2109 121),(R u52 (R u51 Z2604 51) 52)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2847,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z3880,Z1022,Z1022⟩,(R u1 Z1647 1),Z2260⟩,⟨⟨Z434,Z3333,Z434,Z434⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3960,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1812,Z2377⟩,⟨⟨Z633,Z3540,Z633,Z633⟩,⟨Z1365,Z4038,Z1365,Z1365⟩,(R u7 Z1973 7),Z2476⟩,⟨⟨(R u65 Z830 65),Z3716,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1502 u32 32),Z4131,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2145,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2748 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z3763,Z880,Z880⟩,⟨Z1545,Z4166,Z1545,Z1545⟩,(R Z2191 u59 59)⟩,⟨⟨(R u71 Z302 71),Z3052,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z3908,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1695,Z2306⟩,⟨⟨Z493,Z3390,Z493,Z493⟩,⟨(R u121 Z1257 121),Z3984,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1874 u5 5),Z2404⟩,⟨⟨(R u70 Z679 70),Z3593,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1403,Z4063,Z1403,Z1403⟩,(R Z2034 u56 56),(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2783 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z913 51),Z3811,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u96 Z1569 96),(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z3926,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1733,Z2337⟩,⟨⟨Z534,Z3441,Z534,Z534⟩,⟨(R Z1291 u58 58),Z4002,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),Z2427⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1445,Z4083,Z1445,Z1445⟩,(R u57 Z2080 57),Z2574⟩⟩,⟨⟨⟨Z161,(R u51 Z2818 51),Z161,Z161⟩,⟨Z989,Z3862,Z989,Z989⟩,(R u96 Z1624 96),Z2238⟩,⟨⟨(R u65 Z403 65),(R (R Z3263 u123 123) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1152 71),Z3946,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2361⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1328,(R Z4023 u76 76),Z1328,Z1328⟩,(R u70 Z1946 70),(R Z2458 u64 64)⟩,⟨⟨(R Z787 u76 76),Z3692,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨(R Z1477 u125 125),Z4115,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2119,(R u52 (R u51 Z2650 51) 52)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2895 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z3884,Z1032,Z1032⟩,(R u1 Z1655 1),(R Z2271 u76 76)⟩,⟨⟨Z443,Z3341,Z443,Z443⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3964,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1830,Z2381⟩,⟨⟨(R u6 Z642 6),Z3564,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1373 u123 123),Z4043,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1978 7),(R Z2484 u128 128)⟩,⟨⟨(R u65 Z837 65),Z3722,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u96 Z1510 96),Z4137,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2158,Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z3780,Z889,Z889⟩,Z1550,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z3912,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1707,(R Z2325 u125 125)⟩,⟨⟨Z512,Z3415,Z512,Z512⟩,⟨Z1263,Z3988,Z1263,Z1263⟩,Z1881,Z2412⟩,⟨⟨(R u7 Z691 7),Z3602,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1410,Z4068,Z1410,Z1410⟩,Z2048,Z2541⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2787,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z929,Z3830,Z929,Z929⟩,Z1573,Z2226⟩,⟨⟨(R u1 Z373 1),(R (R Z3210 u122 122) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z3934,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1744,Z2342⟩,⟨⟨Z543,Z3469,Z543,Z543⟩,⟨(R Z1295 u58 58),Z4010,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),Z2432⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1454 u61 61),Z4089,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2093 121),(R (R Z2589 u116 116) u122 122)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u51 Z2823 51),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1002 u116 116),Z3868,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u96 Z1634 96),Z2242⟩,⟨⟨(R u65 Z411 65),Z3320,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1158,Z3950,Z1158,Z1158⟩,(R Z1798 u115 115),Z2366⟩,⟨⟨Z613,Z3519,Z613,Z613⟩,⟨Z1336,(R Z4029 u76 76),Z1336,Z1336⟩,(R u70 Z1951 70),Z2462⟩,⟨⟨(R u1 Z802 1),Z3703,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4121,Z1481,Z1481⟩,Z2130,(R u52 (R u51 Z2657 51) 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 (R Z2908 u116 116) 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z3896,Z1039,Z1039⟩,Z1661,(R Z2275 u76 76)⟩,⟨⟨Z466,Z3359,Z466,Z466⟩,⟨(R u57 Z1225 57),Z3970,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,Z2386⟩,⟨⟨(R u6 Z650 6),Z3570,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4048,Z1378,Z1378⟩,(R u71 Z1993 71),Z2488⟩,⟨⟨Z849,Z3737,Z849,Z849⟩,⟨Z1514,Z4142,Z1514,Z1514⟩,(R Z2166 u122 122),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3789,Z896,Z896⟩,(R Z1558 u32 32),Z2201⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3104 u116 116) u122 122) u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z3918,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1718,Z2329⟩,⟨⟨(R Z522 u76 76),Z3424,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1272,Z3994,Z1272,Z1272⟩,Z1889,Z2416⟩,⟨⟨(R u7 Z700 7),Z3610,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 Z1419 96),Z4074,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2059,Z2548⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2792 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z949 u115 115),Z3839,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1579,Z2230⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1130 7),Z3938,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1751,Z2348⟩,⟨⟨Z551,Z3479,Z551,Z551⟩,⟨Z1309,Z4014,Z1309,Z1309⟩,(R u6 Z1924 6),Z2436⟩,⟨⟨Z739,Z3661,Z739,Z739⟩,⟨Z1460,Z4105,Z1460,Z1460⟩,(R u121 Z2102 121),(R u52 (R u51 Z2595 51) 52)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2836 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1011,Z3876,Z1011,Z1011⟩,(R (R u96 Z1638 96) u128 128),Z2252⟩,⟨⟨Z424,Z3325,Z424,Z424⟩,⟨(R u96 Z1191 96),Z3956,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1803,Z2371⟩,⟨⟨Z622,Z3531,Z622,Z622⟩,⟨(R Z1346 u59 59),Z4033,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1965 7),Z2468⟩,⟨⟨Z814,Z3710,Z814,Z814⟩,⟨Z1490,Z4125,Z1490,Z1490⟩,(R Z2140 u58 58),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2926 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z3900,Z1048,Z1048⟩,(R u65 Z1676 65),Z2281⟩,⟨⟨(R Z473 u76 76),Z3376,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1232 57),Z3976,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1851 u116 116),Z2390⟩,⟨⟨(R u70 Z664 70),Z3578,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1385,Z4053,Z1385,Z1385⟩,(R u71 Z2000 71),(R u57 Z2497 57)⟩,⟨⟨Z860,Z3746,Z860,Z860⟩,⟨(R u96 Z1519 96),Z4148,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2170,Z2730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2742,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z3759,Z875,Z875⟩,⟨Z1526,Z4160,Z1526,Z1526⟩,Z2183⟩,⟨⟨(R u7 Z297 7),(R u121 Z2943 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z3905,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),(R Z2300 u61 61)⟩,⟨⟨Z481,Z3385,Z481,Z481⟩,⟨(R u121 Z1251 121),Z3981,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1864,Z2398⟩,⟨⟨(R u70 Z674 70),Z3586,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1400 u32 32),Z4060,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2011,(R u57 Z2506 57)⟩⟩,⟨⟨⟨Z35,(R u120 Z2780 120),Z35,Z35⟩,⟨Z903,Z3805,Z903,Z903⟩,(R u96 Z1565 96),(R Z2219 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z3923,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2334⟩,⟨⟨Z530,Z3434,Z530,Z530⟩,⟨Z1281,Z3999,Z1281,Z1281⟩,(R Z1901 u69 69),Z2422⟩,⟨⟨(R u71 Z714 71),Z3632,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1434,Z4080,Z1434,Z1434⟩,(R u57 Z2074 57),Z2560⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2804,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z967 52),Z3859,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u96 Z1618 96),Z2235⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),(R Z3943 u76 76),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,Z2358⟩,⟨⟨Z596,Z3491,Z596,Z596⟩,⟨(R Z1320 u122 122),(R Z4020 u76 76),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),Z2450⟩,⟨⟨(R u96 Z768 96),Z3684,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1471,Z4112,Z1471,Z1471⟩,Z2112,(R u51 Z2606 51)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2858 u115 115),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z3881,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1649 1),Z2261⟩,⟨⟨Z437,Z3335,Z437,Z437⟩,⟨(R u96 Z1200 96),Z3961,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1821,Z2378⟩,⟨⟨(R u6 Z635 6),Z3545,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1370 u123 123),Z4039,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1974 7),Z2479⟩,⟨⟨(R u65 Z832 65),Z3718,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1505 u32 32),Z4132,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2148,Z2706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2750 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z3775,Z882,Z882⟩,⟨Z1546,Z4167,Z1546,Z1546⟩,Z2192⟩,⟨⟨(R u71 Z303 71),(R u52 Z3072 52),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z3909,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1698,Z2309⟩,⟨⟨Z495,Z3408,Z495,Z495⟩,⟨(R u121 Z1258 121),Z3985,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1875 u5 5),Z2409⟩,⟨⟨Z682,Z3595,Z682,Z682⟩,⟨Z1405,Z4065,Z1405,Z1405⟩,(R u120 Z2040 120),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2784,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z916 51),Z3816,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1570 96),Z2223⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z3929,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,Z2339⟩,⟨⟨Z537,Z3443,Z537,Z537⟩,⟨(R Z1292 u58 58),Z4005,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),Z2429⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1450 u61 61),Z4085,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2081 57),Z2577⟩⟩,⟨⟨⟨Z163,(R u51 Z2819 51),Z163,Z163⟩,⟨(R Z999 u116 116),Z3863,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u96 Z1625 96),Z2239⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z3947,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1795 u115 115),Z2362⟩,⟨⟨Z609,Z3510,Z609,Z609⟩,⟨Z1330,(R Z4024 u76 76),Z1330,Z1330⟩,(R u70 Z1947 70),(R Z2459 u64 64)⟩,⟨⟨Z792,Z3696,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4116,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2121,(R u52 (R u51 Z2651 51) 52)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2901 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z3885,Z1034,Z1034⟩,(R u1 Z1656 1),(R Z2272 u76 76)⟩,⟨⟨Z453,Z3351,Z453,Z453⟩,⟨Z1216,Z3965,Z1216,Z1216⟩,Z1834,Z2382⟩,⟨⟨(R u6 Z644 6),Z3566,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1374 u123 123),Z4045,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1979,(R Z2485 u128 128)⟩,⟨⟨Z840,Z3724,Z840,Z840⟩,⟨(R u96 Z1511 96),Z4138,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2161,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3784,Z892,Z892⟩,Z1552,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z3915,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R Z2326 u125 125)⟩,⟨⟨Z516,Z3417,Z516,Z516⟩,⟨Z1269,Z3991,Z1269,Z1269⟩,Z1883,Z2413⟩,⟨⟨(R u7 Z694 7),Z3603,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1412 96),Z4069,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u120 Z2049 120),(R u52 Z2544 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2788,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z3833,Z935,Z935⟩,Z1575,Z2227⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z3935,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,Z2343⟩,⟨⟨Z548,Z3470,Z548,Z548⟩,⟨Z1303,Z4011,Z1303,Z1303⟩,(R u6 Z1920 6),Z2433⟩,⟨⟨(R u71 Z730 71),Z3653,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1456,Z4102,Z1456,Z1456⟩,(R u121 Z2096 121),(R (R Z2591 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u51 Z2824 51),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1003 u116 116),Z3873,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R (R u96 Z1635 96) u128 128),Z2243⟩,⟨⟨(R u65 Z412 65),Z3321,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1163,Z3951,Z1163,Z1163⟩,Z1799,Z2367⟩,⟨⟨Z616,Z3521,Z616,Z616⟩,⟨Z1339,(R Z4030 u76 76),Z1339,Z1339⟩,Z1952,Z2463⟩,⟨⟨(R u1 Z804 1),Z3706,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1486,Z4122,Z1486,Z1486⟩,Z2132,(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u120 Z2909 120) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z3897,Z1041,Z1041⟩,(R u65 Z1670 65),Z2276⟩,⟨⟨(R Z468 u76 76),Z3372,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1226 57),Z3973,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1848 u116 116),Z2387⟩,⟨⟨(R u6 Z651 6),Z3572,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1379,Z4049,Z1379,Z1379⟩,(R u71 Z1994 71),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z854,Z3739,Z854,Z854⟩,⟨Z1516,Z4144,Z1516,Z1516⟩,(R Z2167 u122 122),(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3794,Z898,Z898⟩,(R u96 Z1561 96),Z2203⟩,⟨⟨Z315,Z3158,Z315,Z315⟩,⟨(R u70 Z1097 70),Z3919,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2330⟩,⟨⟨(R Z524 u76 76),Z3425,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1274,Z3995,Z1274,Z1274⟩,Z1890,Z2418⟩,⟨⟨(R u7 Z701 7),Z3613,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1425 u76 76),Z4075,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2064,Z2551⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2793 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u115 115),Z3840,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1586,Z2231⟩,⟨⟨(R u1 Z383 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1132,Z3939,Z1132,Z1132⟩,(R u51 Z1754 51),Z2351⟩,⟨⟨Z552,Z3481,Z552,Z552⟩,⟨Z1312,(R Z4015 u76 76),Z1312,Z1312⟩,(R u6 Z1925 6),Z2437⟩,⟨⟨Z746,Z3663,Z746,Z746⟩,⟨Z1462,Z4106,Z1462,Z1462⟩,(R u121 Z2104 121),(R u52 (R u51 Z2598 51) 52)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2840 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z3877,Z1013,Z1013⟩,(R (R u96 Z1639 96) u128 128),Z2254⟩,⟨⟨Z425,Z3327,Z425,Z425⟩,⟨(R u120 Z1193 120),Z3957,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u52 Z1805 52),Z2372⟩,⟨⟨Z625,Z3534,Z625,Z625⟩,⟨(R Z1347 u59 59),Z4034,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1967 7),Z2470⟩,⟨⟨(R u65 Z821 65),Z3712,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1491,Z4127,Z1491,Z1491⟩,(R Z2141 u58 58),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2927 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),Z3901,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2283⟩,⟨⟨Z474,Z3378,Z474,Z474⟩,⟨(R u57 Z1234 57),Z3977,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2392⟩,⟨⟨(R u70 Z667 70),Z3579,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1389,Z4054,Z1389,Z1389⟩,(R u71 Z2002 71),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z863,Z3749,Z863,Z863⟩,⟨(R u96 Z1520 96),Z4150,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2172,Z2733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447684 ok2447684)
