import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2458048 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15906676909) (lf 155653) (lf 155653)) (node (lf 8264866511433774596240) (lf 3514795) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971885) (lf 122610110882003)) (node (node (lf 918828892453732484) (lf 8523833435) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 12483338298) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734143692867) (lf 68725718605901)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702697) (lf 12483436602) (lf 11879702697) (lf 11879702697)) (lf 972891882211803272) (lf 9371954918371161194702)) (node (node (lf 120409073885339) (lf 3522869) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119897) (lf 117660227125306) (lf 66524279119897) (lf 66524279119897)) (lf 12396644407632502292496) (lf 130307497681061))) (node (node (node (lf 1335443) (lf 16040911023) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 3211631) (lf 15235113123) (lf 15235113123)) (lf 140200551866543) (lf 119311441764505)) (node (node (lf 1695879) (lf 1153060608667254972) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 1917061) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 139103053766869)) (node (node (lf 5838725143) (lf 3293453) (lf 5838725143) (lf 5838725143)) (node (lf 3959840787) (lf 1917073) (lf 3959840787) (lf 3959840787)) (lf 1053962173398212802) (lf 123710025212113)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (node (lf 33539064487963) (lf 136352864600136) (lf 33539064487963) (lf 33539064487963)) (lf 5839151171) (lf 13208364209366475784230))) (node (node (node (lf 319495) (lf 16040730801) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (lf 12685025441) (lf 136903761928345)) (node (node (lf 1812111379) (lf 140754603065566) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 12080701492) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 9298167940976408625308)) (node (node (lf 10330428896601853558792) (lf 3408153) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464594523139899412) (lf 126454038577176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 9445746397715736690848)) (node (node (lf 2214846487) (lf 3342667) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 15705227350) (lf 105015911211163) (lf 105015911211163)) (lf 51132995625029) (lf 8121000009))) (node (node (node (lf 630801) (lf 1666398938913718322) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 3539327) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 122610379350219)) (node (node (lf 7748434236364146507923) (lf 17249050873) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 15436144742) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 123710025195735)) (node (node (lf 7969714099905612644488) (lf 3227941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3422871575) (lf 138549740404776) (lf 3422871575) (lf 3422871575)) (lf 7449862223) (lf 15772442819)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (node (lf 11658617006051033448476) (lf 139653010145376) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510330671253) (lf 1071985919098699946)))) (node (node (node (node (lf 286727) (lf 139104127590573) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 3309923) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 119311441649815)) (node (node (lf 253959) (lf 68726792364093) (lf 253959) (lf 253959)) (node (lf 828759099802173576) (lf 14228168788) (lf 828759099802173576) (lf 828759099802173576)) (lf 55530505183301) (lf 53332555767837)) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686313) (lf 14228267092) (lf 11879686313) (lf 11879686313)) (lf 129206509478091) (lf 9371954918370892693662)) (node (node (lf 120409073868947) (lf 3506487) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 126456320278586) (lf 12416622745) (lf 12416622745)) (lf 15101206735) (lf 129757741858980))) (node (node (node (lf 1089541) (lf 131407411994831) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 3482023) (lf 29140078338083) (lf 29140078338083)) (lf 12819341489) (lf 136903762043081)) (node (node (lf 927837191354318982) (lf 69827243663423) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 16912523388) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 123709890928845)) (node (node (lf 118208171548823) (lf 3244303) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 16912621692) (lf 12550824099) (lf 12550824099)) (lf 7315497035) (lf 123710025179297)) (node (node (lf 10537361557) (lf 3342661) (lf 10537361557) (lf 10537361557)) (node (lf 94905178124558541550665754) (lf 119860995244116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 102157552558725185994768402) (lf 130857387704518))) (node (node (node (lf 1368199) (lf 140753462198480) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 3219847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248493745) (lf 9150562459341049888920)) (node (node (lf 3422740499) (lf 1153061708313116862) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 13422878792) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 53332690001999)) (node (node (lf 84122774184073) (lf 3162395) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996995733) (lf 139648178307096) (lf 103915996995733) (lf 103915996995733)) (lf 15906611405) (lf 6778806339)) (node (node (lf 4228112411) (lf 3342673) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221082) (lf 123159932829786) (lf 855787295844221082) (lf 855787295844221082)) (lf 1531274456545771588) (lf 131407546245323))) (node (node (node (lf 368669) (lf 15168323762) (lf 368669) (lf 368669)) (node (lf 1035920284480454790) (lf 1106053) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6644392003) (lf 999920078253867210)) (node (node (lf 46732801122323) (lf 2105597) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 16644104312) (lf 16040468655) (lf 16040468655)) (lf 4899528713) (lf 123710025162959)) (node (node (lf 7969822190145161560200) (lf 3457321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396146674166186006) (lf 116560312827956) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 16040730831) (lf 7315693667)) (node (node (lf 1318945) (lf 3440987) (lf 1318945) (lf 1318945)) (node (lf 12685107357) (lf 138553766936676) (lf 12685107357) (lf 12685107357)) (lf 972894631594852500) (lf 1639370194458083372)))) (node (node (node (node (lf 548899) (lf 69826438291503) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 999917878962176198)) (node (node (lf 647199) (lf 14020088513050138345532) (lf 647199) (lf 647199)) (node (lf 1342104577880981547) (lf 14630821978) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 97926681079912863791333380) (lf 68725718556701)) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434227) (lf 14630920282) (lf 434227) (lf 434227)) (lf 120410416439491) (lf 53332690051105)) (node (node (lf 981886983818403986) (lf 3359035) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614280857) (lf 139650460008506) (lf 136901614280857) (lf 136901614280857)) (lf 15101206729) (lf 1892455))) (node (node (node (lf 565253) (lf 140203773452495) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (lf 12819308705) (lf 136904298930389)) (node (node (lf 401425) (lf 1720444884832075838) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 1187847) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 139103322218653)) (node (node (lf 963857191877664902) (lf 3178773) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661834789) (lf 98966247473176) (lf 33538661834789) (lf 33538661834789)) (lf 6241755205) (lf 141302345474265)) (node (node (lf 12684894365) (lf 3375433) (lf 12684894365) (lf 12684894365)) (node (lf 105016045559987) (lf 15705210964) (lf 105016045559987) (lf 105016045559987)) (lf 14295916691) (lf 130857387475110))) (node (node (node (lf 79791760533807327459983364) (lf 140753461969072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (lf 1153025970829459616) (lf 52233044189211)) (node (node (lf 10403094675) (lf 141304359002337) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 14362402902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 69825498701855)) (node (node (lf 119307817394327) (lf 3178785) (lf 119307817394327) (lf 119307817394327)) (node (lf 846777897163571364) (lf 116559507521576) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436465223) (lf 13060754226330580041762)) (node (node (lf 6375858207) (lf 3424597) (lf 6375858207) (lf 6375858207)) (node (lf 1548349) (lf 136354072559706) (lf 1548349) (lf 1548349)) (lf 1531274456545656852) (lf 131407411962059))) (node (node (node (lf 1417361) (lf 17181909208) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 1187973) (lf 22542605918217) (lf 22542605918217)) (lf 15235326147) (lf 999919527894007962)) (node (node (lf 46732801187861) (lf 17249018081) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 17046757502) (lf 12819226791) (lf 12819226791)) (lf 119311039013063) (lf 140202833862815)) (node (node (lf 50031738707987) (lf 3260715) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825639465) (lf 125356405981236) (lf 3825639465) (lf 3825639465)) (lf 14966972615) (lf 59930162520101)) (node (node (lf 10625756950164884652048) (lf 3342685) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 139100906021045) (lf 138553901154406) (lf 139100906021045) (lf 139100906021045)) (lf 47834326425623) (lf 15906726061)))) (node (node (node (node (lf 1597573) (lf 16040943823) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 3178861) (lf 11476983971) (lf 11476983971)) (lf 12819325087) (lf 999917328870719638)) (node (node (lf 1433745) (lf 139104127525053) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 15301910628) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 123709890977997)) (node (node (lf 47830433718291) (lf 3178765) (lf 47830433718291) (lf 47830433718291)) (node (lf 483379) (lf 15302008932) (lf 483379) (lf 483379)) (lf 981897982156300482) (lf 12986944728738600452128)) (node (node (lf 4093878299) (lf 3178813) (lf 4093878299) (lf 4093878299)) (node (lf 136901614182553) (lf 123158724870216) (lf 136901614182553) (lf 136901614182553)) (lf 6107603027) (lf 6912794663))) (node (node (node (lf 1613957) (lf 16040960209) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 3375481) (lf 125905424130211) (lf 125905424130211)) (lf 17248542881) (lf 136903762026649)) (node (node (lf 1450129) (lf 141304358887647) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 10201653272) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 8265136760400524181660)) (node (node (lf 31337759301653) (lf 3211543) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538661720085) (lf 117657945423896) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 9445746397716005191888)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (node (lf 103916399648923) (lf 119861129461846) (lf 103916399648923) (lf 103916399648923)) (lf 14698569923) (lf 6913040425))) (node (node (node (lf 7379382255801213173892) (lf 1007667) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912532515) (lf 3383707) (lf 6912532515) (lf 6912532515)) (lf 1597507) (lf 104576584825608357357895706)) (node (node (lf 12013723795) (lf 17249067257) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 15033491552) (lf 4228243499) (lf 4228243499)) (lf 8486466154191170060422) (lf 69825364418639)) (node (node (lf 101715094446217) (lf 3424547) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163456660) (lf 125355600674856) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989323) (lf 15369789603)) (node (node (lf 14966595743) (lf 3359063) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860077) (lf 126458870415456) (lf 68723570860077) (lf 68723570860077)) (lf 121510330785989) (lf 1071986469458690250))) (node (node (node (lf 1679493) (lf 140754200232120) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 11275378728) (lf 97318121824421) (lf 97318121824421)) (lf 14161633475) (lf 68725987057755)) (node (node (lf 99516071190675) (lf 3195139) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 11275477032) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 140202699612367)) (node (node (lf 102815008792731) (lf 3391797) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 138550545711156) (lf 8120639529) (lf 8120639529)) (lf 1712209) (lf 6778560549)) (node (node (lf 10805813401) (lf 3375457) (lf 10805813401) (lf 10805813401)) (node (lf 12685058205) (lf 17047568510) (lf 12685058205) (lf 12685058205)) (lf 1540282755446358038) (lf 139104127639757))))) (node (node (node (node (node (lf 286725) (lf 16980484301) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 3195235) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 119311441748167)) (node (node (lf 253969) (lf 8523833403) (lf 253969) (lf 253969)) (node (lf 828759099802173604) (lf 13422362629) (lf 828759099802173604) (lf 828759099802173604)) (lf 46734412128323) (lf 68725718605853)) (node (node (lf 99516339658901) (lf 3293443) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702697) (lf 13422362641) (lf 11879702697) (lf 11879702697)) (lf 1663051) (lf 8265145767599913156766)) (node (node (lf 102815008776339) (lf 3359031) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279021593) (lf 119859250413626) (lf 66524279021593) (lf 66524279021593)) (lf 114912858317001) (lf 125909316706469))) (node (node (node (lf 1597587) (lf 17114718415) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 3285391) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866527) (lf 123709622509769)) (node (node (lf 1433759) (lf 139104060407996) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 16643981317) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 121510733455517)) (node (node (lf 84023517438318590189256710) (lf 3326221) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 16643981329) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 141302345490653)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 34638576115739) (lf 138551887888456) (lf 34638576115739) (lf 34638576115739)) (lf 5839151123) (lf 131407143526599))) (node (node (node (lf 581639) (lf 17248919761) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 3506553) (lf 125905692598437) (lf 125905692598437)) (lf 17248526513) (lf 9150593986187843240136)) (node (node (lf 3422724115) (lf 140754603065534) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 12482723847) (lf 15906218155) (lf 15906218155)) (lf 118210990497987) (lf 1826911)) (node (node (lf 10330428900450345598984) (lf 3424537) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363464596172608667668) (lf 15704719384) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 9445746396616225063072)) (node (node (lf 4228128799) (lf 3178833) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 136353804124246) (lf 102816351084699) (lf 102816351084699)) (lf 51132995624981) (lf 8120999977))) (node (node (node (lf 237573) (lf 1859795) (lf 237573) (lf 237573)) (node (lf 127005338443943) (lf 57349) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 122610379350171)) (node (node (lf 1220629) (lf 141304224751841) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 1916935) (lf 11879702699) (lf 11879702699)) (lf 4899528773) (lf 123710025195727)) (node (node (lf 7969822190145161576596) (lf 3211559) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228177943) (lf 139649252048936) (lf 4228177943) (lf 4228177943)) (lf 14027448523) (lf 15772442787)) (node (node (lf 14966579351) (lf 3539287) (lf 14966579351) (lf 14966579351)) (node (lf 11658900734477227884572) (lf 126459138850916) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 990910679573217476) (lf 1941613)))) (node (node (node (node (lf 548871) (lf 9298226494919463764140) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 122609976631495)) (node (node (lf 385031) (lf 1711436586065690716) (lf 385031) (lf 385031)) (node (lf 828759099802157192) (lf 14362001413) (lf 828759099802157192) (lf 828759099802157192)) (lf 55531042054213) (lf 68725987057741)) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450157) (lf 14362001425) (lf 1450157) (lf 1450157)) (lf 120410282221763) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3522871) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 15704997946) (lf 16711622837) (lf 16711622837)) (lf 123709085556937) (lf 125909249589412))) (node (node (node (lf 73733) (lf 131407411994799) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 3359091) (lf 55528894275619) (lf 55528894275619)) (lf 12819341473) (lf 119311441666201)) (node (node (lf 1187857) (lf 69827243532351) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 17046683653) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412634141899923931268) (lf 139103322218709)) (node (node (lf 118208171532435) (lf 3260687) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 17046683665) (lf 12550824083) (lf 12550824083)) (lf 5436448837) (lf 123710025113761)) (node (node (lf 12684861595) (lf 3162439) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550600218) (lf 123159530176596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14430150867) (lf 130857387704486))) (node (node (node (lf 1630343) (lf 140753462198448) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 3375485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248493729) (lf 9150593986187843141784)) (node (node (lf 5570224147) (lf 140203706269886) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 14227767303) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 69825498701911)) (node (node (lf 101715094462613) (lf 3195163) (lf 101715094462613) (lf 101715094462613)) (node (lf 99517816152213) (lf 98967321215016) (lf 99517816152213) (lf 99517816152213)) (lf 8707854109071898132676) (lf 6778806307)) (node (node (lf 6375596059) (lf 3277139) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844155546) (lf 125358956118106) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545771540) (lf 131407546245291))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 139269) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13356277955) (lf 999920078253867162)) (node (node (lf 29139004497941) (lf 17249050849) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 16912449543) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 140202833862871)) (node (node (lf 1269787) (lf 3162411) (lf 1269787) (lf 1269787)) (node (lf 1396149973103722518) (lf 117659824472116) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 13893198023) (lf 6778806341)) (node (node (lf 53328528793625) (lf 3490139) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980091067) (lf 139653278580836) (lf 16980091067) (lf 16980091067)) (lf 990909030104334484) (lf 15906726117)))) (node (node (node (node (lf 9518817198302440767492) (lf 1648378493358686254) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3408231) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 999917878962176150)) (node (node (lf 647215) (lf 1711436585126035516) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 15033171973) (lf 102816082665643) (lf 102816082665643)) (lf 97926681115943859833552900) (lf 105180088500219139439820828)) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 15033171985) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 53332689952801)) (node (node (lf 1286173) (lf 3391803) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 116561655005256) (lf 12416524441) (lf 12416524441)) (lf 8265082710607389065360) (lf 6913024039))) (node (node (node (lf 1122437) (lf 140203773452463) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 3506547) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17248542905) (lf 123709622493337)) (node (node (lf 663569) (lf 1720444884831944766) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 1105937) (lf 4094009387) (lf 4094009387)) (lf 47833655337027) (lf 139103053717709)) (node (node (lf 963857191810515078) (lf 3195157) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538661834773) (lf 102264782405656) (lf 33538661834773) (lf 33538661834773)) (lf 7315497029) (lf 123709890961569)) (node (node (lf 14832378013) (lf 3408201) (lf 14832378013) (lf 14832378013)) (node (lf 105016045559979) (lf 136353669906516) (lf 105016045559979) (lf 105016045559979)) (lf 14698602707) (lf 1071983720075411622))) (node (node (node (lf 79791760605864921497911300) (lf 140753327751344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782947) (lf 3506557) (lf 2751782947) (lf 2751782947)) (lf 1153025970829394080) (lf 51133398278171)) (node (node (lf 12013707411) (lf 17249067261) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 14630469639) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 69825364451415)) (node (node (lf 119309428007063) (lf 3211553) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163571348) (lf 117659019165736) (lf 846777897163571348) (lf 846777897163571348)) (lf 6376005711) (lf 15504023779)) (node (node (lf 10805829787) (lf 3473749) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504365) (lf 138553095848026) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237843) (lf 131407411962027))) (node (node (node (lf 1679505) (lf 17181909176) (lf 1679505) (lf 1679505)) (node (lf 2751782949) (lf 10200743941) (lf 2751782949) (lf 2751782949)) (lf 13624729795) (lf 1810525)) (node (node (lf 83417800140907063963435012) (lf 2105569) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 10200743953) (lf 16040452263) (lf 16040452263)) (lf 114912455614601) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3309867) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825639449) (lf 126455917625396) (lf 3825639449) (lf 3825639449)) (lf 16040714439) (lf 55531981545509)) (node (node (lf 10805829789) (lf 3162463) (lf 10805829789) (lf 10805829789)) (node (lf 139100906021037) (lf 139653412798566) (lf 139100906021037) (lf 139100906021037)) (lf 52232641372183) (lf 139104127639781)))) (node (node (node (node (lf 1204359) (lf 16040943791) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 3195245) (lf 12013854883) (lf 12013854883)) (lf 17114325179) (lf 123709622509781)) (node (node (lf 1695889) (lf 140754468831452) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 15435874309) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 139103322218715)) (node (node (lf 2080579607) (lf 3195149) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 15435874321) (lf 417827) (lf 417827)) (lf 1053955576194228418) (lf 1585320401457250336)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (node (lf 1116994424494424216) (lf 125357748158536) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 5704933443) (lf 61029808365639))) (node (node (node (lf 1105927) (lf 16040960177) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 3408249) (lf 99517413499043) (lf 99517413499043)) (lf 12685090993) (lf 136904298930377)) (node (node (lf 1712273) (lf 141304358887615) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 11274616839) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 9298167940976811344028)) (node (node (lf 31338296188951) (lf 3227927) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608782372) (lf 119856968712216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 8302034753247350751392)) (node (node (lf 8117414157133615939732) (lf 3195211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (lf 14698569875) (lf 8121016393))) (node (node (node (lf 7379454313395251101828) (lf 811091) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912598055) (lf 3408255) (lf 6912598055) (lf 6912598055)) (lf 4765294659) (lf 104576584816600607743361050)) (node (node (lf 14161207443) (lf 17249067233) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 15301640199) (lf 7449468971) (lf 7449468971)) (lf 8486466157489772093574) (lf 69825364418591)) (node (node (lf 119309428007061) (lf 3457315) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228325399) (lf 126455112319016) (lf 4228325399) (lf 4228325399)) (lf 7449731147) (lf 15772475619)) (node (node (lf 10671579287) (lf 3408215) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860061) (lf 15705309280) (lf 68723570860061) (lf 68723570860061)) (lf 121510599237829) (lf 1071986469458690218))) (node (node (node (lf 1417373) (lf 8523849851) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 12080021509) (lf 101716168335525) (lf 101716168335525)) (lf 15235375299) (lf 53332555816989)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369121227842879504) (lf 12080021521) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 936859236700815496) (lf 140202699612319)) (node (node (lf 120407194837147) (lf 3424565) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 139650057355316) (lf 8120639513) (lf 8120639513)) (lf 53331750412361) (lf 59930162274341)) (node (node (lf 123705863938201) (lf 3408225) (lf 123705863938201) (lf 123705863938201)) (node (lf 16980091061) (lf 138555109113976) (lf 16980091061) (lf 16980091061)) (lf 1540278906820018198) (lf 139104127639725))))) (node (node (node (node (node (lf 548869) (lf 16980484269) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 3228003) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 122610110881991)) (node (node (lf 385041) (lf 8255135803) (lf 385041) (lf 385041)) (node (lf 792726454291169416) (lf 13422862408) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042021443) (lf 53332555767885)) (node (node (lf 117108525703317) (lf 3326211) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450159) (lf 13422960712) (lf 1450159) (lf 1450159)) (lf 1486230763086635074) (lf 9371954918371161194654)) (node (node (lf 120407194820755) (lf 3408183) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511308765289616048152) (lf 123157785346106) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14027448525) (lf 130307497435301))) (node (node (node (lf 1597603) (lf 17114718383) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (lf 1144019321196232862) (lf 136904298930391)) (node (node (lf 1695903) (lf 1153060608667254972) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 16644087928) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 139103053766861)) (node (node (lf 87421443301523) (lf 3162383) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 16644186232) (lf 12148170915) (lf 12148170915)) (lf 5436448843) (lf 123710025179345)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (node (lf 67624193450011) (lf 139651399532616) (lf 67624193450011) (lf 67624193450011)) (lf 6107586627) (lf 131407143526567))) (node (node (node (lf 1122439) (lf 17248919729) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (lf 17248526497) (lf 8265118743802991411352)) (node (node (lf 5570207763) (lf 140754602934462) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 12483354682) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 53332690034775)) (node (node (lf 10330428900450345582600) (lf 3490073) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916265447603) (lf 136349643374616) (lf 103916265447603) (lf 103916265447603)) (lf 14832738501) (lf 1859683)) (node (node (lf 6375612447) (lf 3211601) (lf 6375612447) (lf 6375612447)) (node (lf 7010609527555859234970) (lf 138552827412566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 46734814781461) (lf 6778593321))) (node (node (node (lf 368645) (lf 1859763) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 1105925) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 121510733373595)) (node (node (lf 29138736029715) (lf 17249050873) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 1917063) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 140202833862875)) (node (node (lf 7969822186296669536392) (lf 3227943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973103820838) (lf 102266661453876) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14027448519) (lf 8634112179769926238370)) (node (node (lf 14966841503) (lf 3359067) (lf 14966841503) (lf 14966841503)) (node (lf 12685107381) (lf 15705342052) (lf 12685107381) (lf 12685107381)) (lf 8117540287063797563540) (lf 68726792429645)))) (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3391845) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 118211661586583)) (node (node (lf 647175) (lf 1711436586065690684) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 14362386518) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 68725987057693)) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450153) (lf 14362484822) (lf 1450153) (lf 1450153)) (lf 129206375243971) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3211577) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973658265) (lf 136351925076026) (lf 101716973658265) (lf 101716973658265)) (lf 14027432137) (lf 1062975421309026468))) (node (node (node (lf 172037) (lf 140203773485263) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 3391859) (lf 29140078370853) (lf 29140078370853)) (lf 17248542909) (lf 136903762043033)) (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 17046741118) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 123709890928797)) (node (node (lf 711652314142883974) (lf 3293455) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 17046839422) (lf 837768498751226002) (lf 837768498751226002)) (lf 6241787981) (lf 141302345490593)) (node (node (lf 14832345243) (lf 3227975) (lf 14832345243) (lf 14832345243)) (node (lf 94905178115550791936065562) (lf 125358553464916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14698586323) (lf 1071983720075411622))) (node (node (node (lf 1122313) (lf 130857723101360) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 3391869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 855787295642878112) (lf 9150593986187708924056)) (node (node (lf 5570256915) (lf 141304359002361) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 14228185172) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 53332690001951)) (node (node (lf 119307280507029) (lf 3244315) (lf 119307280507029) (lf 119307280507029)) (node (lf 101716973625493) (lf 102265856147496) (lf 101716973625493) (lf 101716973625493)) (lf 1695823) (lf 6913024067)) (node (node (lf 4228112407) (lf 3375445) (lf 4228112407) (lf 4228112407)) (node (lf 846779546229620890) (lf 126458467762266) (lf 846779546229620890) (lf 846779546229620890)) (lf 1531270608053633044) (lf 130307900334251))) (node (node (node (lf 9887797121271134814212) (lf 25233924152) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583015338118) (lf 1187845) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624713411) (lf 999920078253801626)) (node (node (lf 46731190542357) (lf 17249018081) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 16912539772) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 123710025162911)) (node (node (lf 50031738724379) (lf 3195179) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396149972701069334) (lf 119858847760436) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14966972619) (lf 6778806309)) (node (node (lf 53328528777241) (lf 3178845) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 15705358438) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573102740) (lf 16980484331)))) (node (node (node (node (lf 1204357) (lf 16040943847) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 3424615) (lf 12013838499) (lf 12013838499)) (lf 8523341855) (lf 972895731106496662)) (node (node (lf 9961593105864873607174) (lf 141304224653533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 15033475168) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 105181121531399715726917660)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 15033573472) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 1585320401457348688)) (node (node (lf 2214830107) (lf 3440955) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 117661166649416) (lf 16711622825) (lf 16711622825)) (lf 1728595) (lf 7449927751))) (node (node (node (lf 1220741) (lf 9372022478413690945710) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 3539315) (lf 95119098552483) (lf 95119098552483)) (lf 12819243169) (lf 136903762026697)) (node (node (lf 1187977) (lf 1720444884026638398) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 1187975) (lf 7315234859) (lf 7315234859)) (lf 47834058006599) (lf 139103053717661)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 109961363914776) (lf 33538930286613) (lf 33538930286613)) (lf 7315628109) (lf 123709890896033)) (node (node (lf 12684861589) (lf 3424585) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559963) (lf 138552693194836) (lf 105016045559963) (lf 105016045559963)) (lf 14430134467) (lf 8121016421))) (node (node (node (lf 110512261243017) (lf 1007715) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154452519) (lf 3539325) (lf 3154452519) (lf 3154452519)) (lf 1153025970560958624) (lf 104576584825608357357961290)) (node (node (lf 14161191059) (lf 17249067257) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 14630838362) (lf 7449485359) (lf 7449485359)) (lf 7896134315035445444742) (lf 69825364451407)) (node (node (lf 88520954912905) (lf 3277089) (lf 88520954912905) (lf 88520954912905)) (node (lf 828761849185206420) (lf 119858042454056) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449747535) (lf 15772459235)) (node (node (lf 10805829783) (lf 3490133) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504349) (lf 139652607492186) (lf 33539064504349) (lf 33539064504349)) (lf 119311307530437) (lf 131407411765419))) (node (node (node (lf 1286277) (lf 140754200232120) (lf 1286277) (lf 1286277)) (node (lf 2751782921) (lf 10201636888) (lf 2751782921) (lf 2751782921)) (lf 14161600707) (lf 53332555817045)) (node (node (lf 83418980732527781374738436) (lf 3162371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 10201735192) (lf 16040583343) (lf 16040583343)) (lf 119311039013061) (lf 140202699612375)) (node (node (lf 10404368998033204142098) (lf 3178801) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639541) (lf 15704948788) (lf 8120639541) (lf 8120639541)) (lf 16040845519) (lf 7315693637)) (node (node (lf 10805829785) (lf 3318163) (lf 10805829785) (lf 10805829785)) (node (lf 139100906021021) (lf 16644915320) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755446358086) (lf 130307900350669)))) (node (node (node (node (lf 1335431) (lf 17114718439) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 3309933) (lf 15235080355) (lf 15235080355)) (lf 17114325167) (lf 119311441764553)) (node (node (lf 1302663) (lf 140754468831420) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 15436128358) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 123709890977949)) (node (node (lf 5838675991) (lf 3244301) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 15436226662) (lf 417811) (lf 417811)) (lf 1053962173398221003) (lf 1585320401323032608)) (node (node (lf 2214830101) (lf 3309885) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 126457259802696) (lf 1531963) (lf 1531963)) (lf 5704933395) (lf 61029808365607))) (node (node (node (lf 73735) (lf 17248936145) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 3424633) (lf 125905692565667) (lf 125905692565667)) (lf 12685090977) (lf 123709622395033)) (node (node (lf 1204243) (lf 141304358756543) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 11275395112) (lf 11879686315) (lf 11879686315)) (lf 98531217785703672605851654) (lf 9298167940976811278492)) (node (node (lf 31338296188949) (lf 3277079) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363464596172608782356) (lf 123155503644696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 9445746397716005191840)) (node (node (lf 1302559) (lf 3244363) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 125358687682646) (lf 105015911276715) (lf 105015911276715)) (lf 8043744303020015894674) (lf 8121016361))) (node (node (node (lf 237585) (lf 811059) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 3441023) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033730115) (lf 104576584825607806998102042)) (node (node (lf 12013756563) (lf 2105599) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 15301927012) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 105784551419033653416149022)) (node (node (lf 119309428072601) (lf 3522851) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825524759) (lf 15704850472) (lf 3825524759) (lf 3825524759)) (lf 6375989319) (lf 15504007363)) (node (node (lf 12819095707) (lf 3424599) (lf 12819095707) (lf 12819095707)) (node (lf 68723570810925) (lf 136354475212896) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237781) (lf 1071986469458493610))) (node (node (node (lf 1679517) (lf 8389615707) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 12080685108) (lf 92919941079177) (lf 92919941079177)) (lf 8338874188302428700867) (lf 68725718605909)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 12080783412) (lf 11879702701) (lf 11879702701)) (lf 972888033719779464) (lf 140202699579599)) (node (node (lf 102814874558611) (lf 3473717) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638497305) (lf 109963645616186) (lf 31339638497305) (lf 31339638497305)) (lf 53331750395977) (lf 13134568224772871192612)) (node (node (lf 15100813469) (lf 3440993) (lf 15100813469) (lf 15100813469)) (node (lf 16980091053) (lf 139654620758136) (lf 16980091053) (lf 16980091053)) (lf 1540282755446259734) (lf 16980484325))))) (node (node (node (node (node (lf 155655) (lf 139104127590605) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 3260771) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 122610110881943)) (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 828755251310133384) (lf 14227767301) (lf 828755251310133384) (lf 828755251310133384)) (lf 46734412161093) (lf 68725987057749)) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686313) (lf 14227767313) (lf 11879686313) (lf 11879686313)) (lf 120410416455883) (lf 9371954918371161129118)) (node (node (lf 120409073901723) (lf 3424567) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 125356808634426) (lf 12416622761) (lf 12416622761)) (lf 14027448521) (lf 129757741859012))) (node (node (node (lf 873787397950718084) (lf 140203773485287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (lf 12819341497) (lf 123709622509721)) (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 16912449541) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 139103053766813)) (node (node (lf 118207768879251) (lf 3211535) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 16912449553) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 141302345490649)) (node (node (lf 10805813403) (lf 3227973) (lf 10805813403) (lf 10805813403)) (node (lf 94905178124558541550665770) (lf 117661971955796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6107586579) (lf 131407143297191))) (node (node (node (lf 1237127) (lf 15906513073) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (lf 12416589985) (lf 9150593986187843240088)) (node (node (lf 1812127763) (lf 1153061708313116862) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 13422362631) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 69825498701915)) (node (node (lf 88520954929301) (lf 3522841) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996995749) (lf 138548666662936) (lf 103915996995749) (lf 103915996995749)) (lf 15906480325) (lf 6913040483)) (node (node (lf 2080595991) (lf 3260753) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221098) (lf 139652339056726) (lf 855787295844221098) (lf 855787295844221098)) (lf 51132995510293) (lf 8120770601))) (node (node (node (lf 630789) (lf 1728691) (lf 630789) (lf 630789)) (node (lf 783718705347707014) (lf 1089543) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644359235) (lf 120410684874907)) (node (node (lf 46730922074131) (lf 17249050849) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 16643981319) (lf 12819243183) (lf 12819243183)) (lf 5436416071) (lf 123710025195679)) (node (node (lf 7969822190145161576584) (lf 3408169) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396149973103820822) (lf 109963242962996) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14966989007) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3391835) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107373) (lf 136354743648356) (lf 12685107373) (lf 12685107373)) (lf 990910679573217428) (lf 68726792429613)))) (node (node (node (node (lf 548883) (lf 69826438291535) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3424613) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705583) (lf 122609976533143)) (node (node (lf 385055) (lf 1711436586065559612) (lf 385055) (lf 385055)) (node (lf 1342097980676988962) (lf 14630469637) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 97926090784102505085681668) (lf 68725718556749)) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 14630469649) (lf 1466419) (lf 1466419)) (lf 129207314784459) (lf 53332690051153)) (node (node (lf 981886983952629915) (lf 3309881) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136901614280873) (lf 138550948364346) (lf 136901614280873) (lf 136901614280873)) (lf 15101206733) (lf 129757741613220))) (node (node (node (lf 303109) (lf 140203773485231) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (lf 12819308721) (lf 123709622493385)) (node (node (lf 270353) (lf 1720444884832075870) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 139271) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 139103322218701)) (node (node (lf 963853893275631750) (lf 3326223) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482805) (lf 92369177608216) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 123709890961617)) (node (node (lf 10805813397) (lf 3342663) (lf 10805813397) (lf 10805813397)) (node (lf 94905178124557991190806554) (lf 126458065109076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14295916739) (lf 127008761233574))) (node (node (node (lf 40134926082057) (lf 1153052362329948336) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1153025970829459632) (lf 1794139)) (node (node (lf 10134659219) (lf 17249067261) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 14362001415) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 69825498701903)) (node (node (lf 88520954929289) (lf 3277083) (lf 88520954929289) (lf 88520954929289)) (node (lf 103915996881045) (lf 109962437656616) (lf 103915996881045) (lf 103915996881045)) (lf 5436465227) (lf 6913024035)) (node (node (lf 6375596055) (lf 3391829) (lf 6375596055) (lf 6375596055)) (node (lf 855786745484361882) (lf 15705260122) (lf 855786745484361882) (lf 855786745484361882)) (lf 12544200348022960848916) (lf 130307900137643))) (node (node (node (lf 1286289) (lf 141303956054201) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 1089553) (lf 1384489) (lf 1384489)) (lf 14161584323) (lf 990912328639266970)) (node (node (lf 46732801155093) (lf 2105593) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 17046683655) (lf 16040452267) (lf 16040452267)) (lf 119310502125765) (lf 140202833862863)) (node (node (lf 50031738740763) (lf 3244331) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 59930162520133)) (node (node (lf 10625473221738958618640) (lf 3277149) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399665309) (lf 136354877866086) (lf 103916399665309) (lf 103916399665309)) (lf 1761367) (lf 15906726093)))) (node (node (node (node (lf 1335429) (lf 17114718443) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 3457383) (lf 15235063971) (lf 15235063971)) (lf 12819325103) (lf 999917878962077846)) (node (node (lf 1302673) (lf 141304224522429) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 15301640197) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 123709890978005)) (node (node (lf 1677910035) (lf 3227913) (lf 1677910035) (lf 1677910035)) (node (lf 3557187603) (lf 15301640209) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 1585320401457348640)) (node (node (lf 1946378261) (lf 3522875) (lf 1946378261) (lf 1946378261)) (node (lf 16711622809) (lf 119860189937736) (lf 16711622809) (lf 16711622809)) (lf 5839167571) (lf 7449927719))) (node (node (node (lf 1351813) (lf 17248936173) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 3252619) (lf 99517145063587) (lf 99517145063587)) (lf 17248542897) (lf 119311307448473)) (node (node (lf 1319057) (lf 14093884496544365527102) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 10200743943) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 9298167940976811344076)) (node (node (lf 18143619768341) (lf 3277077) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339638464533) (lf 116558433779736) (lf 31339638464533) (lf 31339638464533)) (lf 14027432139) (lf 123709622460577)) (node (node (lf 14832345237) (lf 3457353) (lf 14832345237) (lf 14832345237)) (node (lf 103916399648939) (lf 139652204838996) (lf 103916399648939) (lf 103916399648939)) (lf 14430134419) (lf 6913040457))) (node (node (node (lf 6198790635083801870468) (lf 1007699) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912548903) (lf 3359103) (lf 6912548903) (lf 6912548903)) (lf 1153024871049330848) (lf 104576584825608357357961242)) (node (node (lf 10403111059) (lf 141304358969569) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 15033171975) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 69825364451359)) (node (node (lf 101715631349909) (lf 3391779) (lf 101715631349909) (lf 101715631349909)) (node (lf 846776247694688404) (lf 123156577386536) (lf 846776247694688404) (lf 846776247694688404)) (lf 5302214727) (lf 15369789635)) (node (node (lf 12819112095) (lf 3539285) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860085) (lf 125359358771296) (lf 68723570860085) (lf 68723570860085)) (lf 119311307530389) (lf 129207851638955))) (node (node (node (lf 1417349) (lf 16711876792) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 11274616837) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235342531) (lf 53332555817037)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 11274616849) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972891882211819716) (lf 122610245099679)) (node (node (lf 87421711769747) (lf 3375413) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825541145) (lf 136351522422836) (lf 3825541145) (lf 3825541145)) (lf 8781650092566125297862) (lf 7315693605)) (node (node (lf 15100813471) (lf 3342687) (lf 15100813471) (lf 15100813471)) (node (lf 12685058221) (lf 16913350780) (lf 12685058221) (lf 12685058221)) (lf 12617996332616565440534) (lf 130307900350637)))) (node (node (node (node (lf 1597575) (lf 16040911055) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 3342701) (lf 12013887651) (lf 12013887651)) (lf 17114325151) (lf 136903762043093)) (node (node (lf 1433735) (lf 140754468700348) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 1916933) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 121510733455565)) (node (node (lf 5838659603) (lf 3260685) (lf 5838659603) (lf 5838659603)) (node (lf 3959840803) (lf 1916945) (lf 3959840803) (lf 3959840803)) (lf 1053962173263995074) (lf 123710025212121)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 34638710399003) (lf 15705112648) (lf 34638710399003) (lf 34638710399003)) (lf 6107619411) (lf 61029808136231))) (node (node (node (lf 188423) (lf 17248936113) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (lf 17248526521) (lf 136904298930329)) (node (node (lf 1543675923) (lf 140203773386943) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 12080021511) (lf 11611234469) (lf 11611234469)) (lf 98531217821735768159698950) (lf 9298154428528259072156)) (node (node (lf 10330428900450345598996) (lf 3375385) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363446580124630417428) (lf 125354526933016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 9445746397716005126304)) (node (node (lf 2214846491) (lf 3260747) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 126458199326806) (lf 105015911276699) (lf 105015911276699)) (lf 1744981) (lf 6912811049))) (node (node (node (lf 368657) (lf 679987) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 3506559) (lf 96218610196643) (lf 96218610196643)) (lf 5570601027) (lf 122610379350227)) (node (node (lf 14161240211) (lf 17249067233) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 15435874311) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 105785658228184424664121374)) (node (node (lf 6789122479188201341064) (lf 3195173) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228276247) (lf 136350717116456) (lf 4228276247) (lf 4228276247)) (lf 7449731143) (lf 15504007331)) (node (node (lf 14966579355) (lf 3473751) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810909) (lf 138553498501216) (lf 68723570810909) (lf 68723570810909)) (lf 119311307415701) (lf 1062978719843958954))) (node (node (node (lf 1679533) (lf 8389615675) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 12482723845) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 51133398294557)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 12482723857) (lf 11879702701) (lf 11879702701)) (lf 972891882211819656) (lf 140202699579551)) (node (node (lf 120407060603027) (lf 3506485) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279119913) (lf 116560715481146) (lf 66524279119913) (lf 66524279119913)) (lf 12396576851988690042896) (lf 130307497681093)) (node (node (lf 15100813465) (lf 3490145) (lf 15100813465) (lf 15100813465)) (node (lf 16980091037) (lf 139654889193596) (lf 16980091037) (lf 16980091037)) (lf 12617996332616565440534) (lf 15906676941))))))
set_option maxRecDepth 524288 in
private def p2458048 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33361898ccb805e00b419f4cc9899632b2663c4a50a0133161c5833f14f5330e3f9889c998318d44384cbf8bea22dc65ec9dd147e297265dc38b197323bc4394cb78f861f1c54b8a830ea632d626587ae996724a44d6ca37135932c604a892711f625b41474caf8b321732656c5ab0c3a1852655c81d10a131ee63d897899530fec22b4971929e24044b8828e994f1894652c8ed10e1328e4698ca187f6227264fc4cb0c521ebc4318614993b288c4b84c9b86260f5c19d4c99894e177c1ab83f907ee0202640c53b1901325e2d5861f0c2532563c587890a8e20040404c938f161e242a384a8991715cc6454c9185461f82647c81f0151323640a87e099170bd40544c8991aa2302643c75f004d0a5e0c08189030e321c0138297053a020428380a8990f06040c3850b0a22020414980a8990b145c1518026917b22f45ed4c838bf2047459e4c818a7a226a63fc5c9096211fc23e4c7d904631ca63dca4f147531e6090811f182931de59e80ef16dd285e5148a1698e3038c2e548bd917a31c45f04c758b92316623f8786986b03644344c3388461bfc4654c2b8b6221a245ecc5917be22f461582a105460a6c58a8ad9152a220461a8bc90a2e14542878c33004e02a4040818906561a9c6374c7198b22f7c61588bd0faa0a8458a8ad918e2108c054856d18e7233c4604c71985622f462c8bdf0faa233c4614c59917a30ac15082a305362c5456c8a9510f621f45f08bc90a2e14542878c33004e02a40408c5903120cac21181b9079131be1e481e50cd5316645e8c2b05420a8c58a8ad9152a21ec43e8be11792145c62c802718b706243354c4188320f2245ecc2b05462b6454a88bd10c630cc5e4887d17be310462d4c6d921a2842635c11d06cd31a624585c898cf095c1b24c65823a318e0778c5f8bf2172c62ecc4d13b1310654a8ad918560a8c45e8c3318b922f661582a105362c5456c8a95117a31045f0887b11022f7c5e48187031206040548c270ff202043ec86a50aea19a2620c8bd18560a8414d8b1515b22a546208bdf10fa2f240c38189030231646188c27010219a4624c5490fb131066208c49117a2c5454a81ad0ff231046304c3f896e2e6245ecc5f1856310445e8671179222045f0887d17be30fc63188951181318e62088bd0ce22f244408be110fa2f7c630c8cf1139317e45e867118bb2f24440881717c130fe61f88a30f96232a61fc3bd11461f3443448bd98560a6c15182a1187e2f2443e8bdf188222045f088bd18a6316e3f687d898a71f2c45c889c917b21943e6889d117a0f2261fcb1515b22a543378c5917c221ec5ef8c3f0d4e0202620cc2b05420a8c58a8ad9152a0eec6208be118a62f7c43e8bc9186619c462cc6fb0df202a2629cc4117c230ac1d98c5298af24244bc833c98ab1d6c4344c53919e314640b88c2989f03a42e54c4d92262732625c91313b217d2611c0130462308a620cc2b07760a8c14d8b1515b22a5443d888117be2f241fa8081187f1a943378c338b7616e40134c2b962a2a546158c3310c621941e68c3f18822f8443d888117be2f241fa83f30cde310e3528080988330fc6158c3310ca0f341e78863162a2b6454a8423084230c405487dd188a2f7c43e8bc90df219c261fcc2b186621941e683cf162a2b6454a8c3517c2108c21080a90a12145461f4c3398562c5456c8a9518662f846258c310fc231041e683cb06520cac621802698832b6458a8c3317c2312c61887e10fb630ac54a8c4518822f7c43e8bc90a2a02a42108c37079d312e6198be118562c5456c8a9508460f2c1e7886706520cac0138c410fbe31145ef887d17921bec3384c4587ea1fe2620cb15152a145c2868c3f979221f45ef83f507e60202619cc2b162a2b6454a887b11022f7c5e48c330a2e30d41e68c3786520cac0134c3590f62f7c1fa8c3698671f7c3fc83f50d4e0f34433866e98572c5456c8a95186606ac61581870312309c61d8c3117c221ec61b8bdf0ff230d261dc7db0fc20b3c29e8080985730cc0d58b15152a2f2461d887d185530ce619818906562f241e3888108362f82619cb1515b22a546138c45030e0604619802706520f1c61f87db0fc21fe428a8bdf015221ec6204c45988a06340d68bc910fa2f7c624c7ed1145311e3158614988b2f2443e8bdf11022f8454a8ad9184e2c540bc87f9187930ce58a8ad9152a061c0c08c290a2e1fe43f08bdf10f630ca621cb1515b2145c2898bc901522204620c42117c130fe0ee8b1515b22a5417a80a9105a15bc5f08c3510f622045ef8bc903021fe261dcbc910fa2f7c61a8b15152a06ac1f980810a7630ea61ec8170fb530ee5e4887d17be22045f08c39919e226a61bcb15152a21ec4408bdf17920fcc2878080986b2c5456c8a950fbe1f743b08763004e06240c18bc9110230ce5f08c31905e20b40544c2f924e30b603688fb123530ae3fc8bde91eb23d40094c298ec2145c3ef4c278ec21d8c0134c258026308e03688f5148e2462610ca390ff729644c147f98ff61fe40404c1f8a2a1be43344c1d86460f941e44c1b881a22c260cc4cb0c21305e3da8bd6982b096412d8c138026025447c8a49124d30464938094981f222c606c90b14a1302e238846d0fb130262da85b7004d301e13087ae980b041c2f44c03848a1e2a600c03501a206a40c580970101) (ReplayFast.packedGroup 6 0x200c6c14c0d981a25ea6cecc0d13a1366e65b8a869b331b2c4594d978ae621426cac6fd1b2720c44604d9189d62a0a6c7c4cb0f51338e3dd87b519c5363667289f89aef153c2824d6185e202a2485c90b13f931366268a5686c32a2c032802d00560d841ad835f1aee35826c5c945121e290c4364d898d9e1c6c2aac555115d35f61c588749aef00b401588ef1afa2a8a6b3ca4f12f10d86032802d005635dc6b3835d06c235860a28941128a242448789791486334c6b04d0f87f6343a669c02f005a334a6c3c5cd195e16545478d858dc2184a662c02f005a331443a4d679aee01940b581151ace0dbc1bd8873154528365278a0c9acf00b40158145127e244c4c1836506220c6453d8a7f1ace34b45554d83900a02026bbc065038e00b40158d7706ba051449f89451226243c52b8a431b062a4c6c28aab11b235826c2c06314d6000453188b311621b3c36382df1ac5360e4788d609b030e5443b4d7780ca0454016802b1aee2aac46c8d7f95460dec6bec86d028a35ee5218d79940225126bbcd6706f635d64778aa29acf00c4016802b028a24fc4a0894512262424487898314ae273c5218d669ae712943c54d718996185a6b7c4a10bc535b64858a3c9293291c4a44d6b916615844584d698ce60f4444f4d6791660d9443686c310be2a8c2e68c97150d359619183c89ac702540ba8927129729244a54d6190da2a8a032c11d00c9357e31a88769aaf355c4bb4d5d8d96356e4368ce7116535662fa855f115d355e4898a57116534c613b8a76996f00c401688fa98a709143c44c31894e020247dc5970b990e96486896880cb07a40e3816b022a29b4532806314d600a40008a63151601946188407074a29fc0b9894b11f6249c6298aab10f622042098aa7151e2a7c04a83eb0b6615341e483cb06560a8464280a90dee19c2618c065151632dc09d81e902d604545368a651a6230c45558883110229fc5478a9f0832105c2d980a91a9f1bcc28a8670986329b4532841b083a107c53f80a910fe1bf45538a9f11a630c44604d3198a62aac4418a7f183a34c453d4c539a9e2a3c442887d14fe2a9c54f83eb11a60f2c4628c53118534fe24d85e29a1f29b401488d3113e227435986b51a0f202404040659a1e2a2c6838407196e04ec0e3816b022a01940318a6b005e00b4015800106be34fc555840d082629fc0b98c1d129229ec47b833f12ea25e4484896711de348c53b82fb04ed355634385d09a7f07a4017802d11b2353c5478d3914f60cfc4bf890f13aa32bc69f4d4591b2348a671ca8319c62a5a691c39510e5341e6878a8b0276351454d8aa3080e07a40e3816b022a29b4532835f1a0e29dc69189130f861f1c52b8a9715061d4c26587a9101a208440f881d01522aac0f386c3115d354e40e88c29a8b04ec55187bd14ee04540e3835f1a0f2a8c017802d1a8a341a6a8c6b311353516551840702d60e1c6a28d53155610346a84d53880e07a40b58d4f151e351c1cf8d51983a29fa6a7ca6d14ca16cc37a866b0ce218640f388cb08e614ec2b58c310a35351e1c381e91a8e353618684549a9728ec6a4ca4f1499351e469886d154e28ec33c8909149a223a6a2c40703d205ac5368a6500c629ac0008a63152607c44a888f7124a25240b9840d08122aac04a86eb11be15340f38455060202a269dcce512ed343e6878aa3196e04ec69d4d438c3e21da6a0c61f10e932be018802d195d34fe5438d3d8c3e21c269dcd31197629ea69cc8d91a6f0e2c4394d3591aa34ce31488709a6300bc0168311067e0d94697c7fb12ed34b620d8c1c9a571894694c8d710e1343e5458cb7027604546874d278d8e22ca692c6c30c2534662d5861b0dd6184a687cd0f14ee348c4898a570f7a1f0c3e38a9b152e2a0c3a984cb0f52203440e8d189a4729b45328031005a27343de87c30f8e2a6c54b8a830ea6132c65687a9150e208440f85cd0b3202a42ca8a8f1a3f1bdc30c498194d6298c4368a391226295c45988b10ac22602687c031005a347c187885f06220c6453d8a7f1a422a6c1c383e51a1e2994014835106a6091411b8101152e009c26887c1195a2a0a690c38707ca1ed454b824506a1347e1b28d179a2e260a68ec30d08ad23265368a6511921bf437f80a8919329b4532861909a61e9c054841f1191346e681833a9a3322c45554d179226345651c886c99ab145c338498190220252488c911130132de65b8a7702760d8466a8d091545344e1ca8d0b861a0a22684c3951971335653b82511a122a6c6858cd49a231bd44624d0f950e1734686cd01139d342e3ad8a9e9a1300bc01687b5152e0c346748d0794f6341619f8d0392f234064848cff947621b267ec3fd010133ee5368a650052188c2c888f310a21d043a188530dd21bb43ff88010152020417a81b908a533e6673886c99ef243c4ea4cf590e6336646c88e519b133ce19f8cf193aa33be500897e99db293c4e74ceb871e21da674c387048a0a0a673ca3919cb296452b4ce394ca00a4122835110ca0c9c192878b0932009a670c6f50c31337e4b8817499bb19e44474cdb91ee25ac1474cb7823a32da66ccaab10f62a9a66bc63110e1259651b8964996f2a2c1288cb71546045412b8a9b193e2a0c3e28a970ea633563d58815153d334e6628872996f1ef465b8a9a99a30e9c667c9131321)) (q (ReplayFast.packedGroup 6 0x30bc04a4e53823a17ea728c80b1099393e08e83689c9b0c441b34e4b871e0a2a724c0eb067923ee07788fa9c8f0e1c57e4cab817602e44678caa9c8b1b0c3354e43923201b2720c0bb0172214a71fc6c30e7d303e6078a3c9c7b106c2294e3b8c5219045868af51c73165c71bc0ef0b9523de258847f09f523d647b88f49c6b101c1e884529c6712dc2fa4e3181de0cf2717c4fb1609353e2d98d4e9c5b22c445985610da238ae04a8813125a27d45124e29948e26e2713c46d0a7212b2712c5ad0cd535464748e2319fa200c6a84e23913e227435a8d9e9c431d1c5f7881517e9387e43d888f1496244c52b8c1a9c3b0cfc1a08e1b86de0f4422b4da18b1e368270cc0d9025933f61ff8cfc9c2f150c29f87869c2b16cc2d586be9c27208413287aa9c1f383c708c6af100e226a707cd07113622743588cfc9c1b320428c4e0b9182231420f8c8a9b7b134c6de4e098a920204358880a9c0f15142544e05804a13443d487af1042099a701c5450959380641088509bff02dc05d8b0d162a18943a04dfd80e201cc05d880b10a537c66f68807101237c26fdcdf71be602e405d8b0510a61f146fcc7fd163137de01b8039150a1efc3e28a9d153237d63a9878a9be737b440288031be3310c0408def87fe227a6f6c89b113a0ff46214deb86fa013c0a24de9978e187c5db4de79bca2e743e28b5a9bcb1edc3dc8b4e9bc71b1c5e84de18c2613c430c4ddf83aa07842294c438d4e310a6eec56f0ac621426edc8230b0e21426ecc39303fe059a6ebc63d0e8137561fd83529ba713243d44dd1860a10926e7c6e90e71323e4108c8e9b0706cc2a48d829b9b0c342274dcb89321e2a6e4c85305d221226e3c3070515371611b8dc384be0a1a6e0c21106a136fe3a98c02936f28a44db4dbd903e1ea26ddc7e30f0d36e61918c549b6f09443d94db18d8a1c5a6cdc4b10f65362e25285ec9b0f20743d54d75881a36626a3cced147534c616580809a431d1412887aa9a3b0e4443a4d19872221ca688c75b0f51271e55189c71aea334a687c88b19eb339452549c7954635d44e38a7b000a29cc67a8a8b005e00b4188833f12fe243c4ea88710c72366a682c817191133d60028a7319c718b44384a6b9226295c6cc4a118d9636644fbccbd0be927ce51f89dc938f001453983911971264662e85f4930329644ec49458c5a21da002c11d000916063aa8868800b2844551837b000a04545088aa310da2a2c42c8857026a00c4017802d005628ec5218909121e25e44e78945067e17340a28a7b150e16ac4c08aab132223742c049918f7a1ed453b8a97070e09146da8a7f10fe343c553498194ca00a4441888114fe2a3c54f832310d2309c080896983120382002c00514222a8c1c0890d805e00b4480c3111a091c4e12285558eaa019e3f5878880cb154c2aa4005822a28445518a7b13ee0dec0328135005a00ac0028aab00ce2a9c1fd889f0ce6362c0a28713006200b44368a3b1212273c2c08db08e270fec671406786f62a2c016802b1b1605140f4806715261c4c43648c9870e3532389cd19150e1bac018802d005628ec5208909121a273c4db8db71b0d019e015802d06f62a2c6c5814503d204d44368a391476244c4848991139e355454385810f7a019c53b8407070e11441e88d471a21160654585ab03d229b453280291536332454187c700b229dc1c3830d08aa0a2420e88c880cf07a43de8d2114ee018c1e883e5075229fa002ca7b13ee0012031c3871a390016015802d14222a8c1bd8a8b022a046c6c5814503d2019c0318a6b00620014531886d147228ec52089131212243452b89cf12d226dc69888b1116615843898a9303e225444aa88f7120224944d589f3138e260425f86dd0b0232bc2758a871506186c67a4d31805e00ac2038363081a29fc1f2845308a20be41c38d3099c71ef46718a769b6f188c2e685d11506165433986190e7e12c42bc84ea93ef2a2c4fb88dd15553556018802d1aa936d619183e506a134863de8a77061e0c646908a7e93ef27dc53d4ce3870e338a4fbc9f711e62a4a4fbc02b005a2844551837b10da290c4878945028a07a4520890d136e28ec48489cf1472244c52b81150e2622cc4578407081a203453f83e51b2229dc3de89f715361f0c3d48753152d36461c3830d089927de3de8a9b0f8e132c5414713806200b401586c30e261c4436385d1151e2a1c2d986130c3218742588d90925f27dc483c095120e24ba6c3cd191b0e2a1a508c11d142136ce1eb83a89b6317445434daf90ca1f6a6c2c5b31b09284650888ef19a70dbc4394a11951623bc6d586250c3e2a4c5438cd314da00c4017802d005217443398687154e227c44d83d107f60ffc1fe87e314f602041a188070b9a25f454b885b121a28443be4dad90be1732669c9d5121e25fc4398cd307160c4453d4d119a222a3a6d5c8ef10e136a623584d69b4f0c4419f4d87806200b46c34d7f8ffe020267dc3fb113d33d65368a650b56184c65685710dda02a42658a9b0052164418287b510a62a5c3ff880119f607f40404cd98fd62132662c80f115d0d86606888e80cb0474032802d005635fc1b08a8b00ca33141b78cf4998b216442b8031005a00ac0a28941121225e44e785cd150e187c66c8cc486c304741b04da5894a1e1a6d1c80310a536863ff88529b3f) (ReplayFast.packedGroup 6 0xd9a4ffca0113fd3c6e2d58c189e2f106c78b4f198046062473b4f1781be2c8478ac81711953c4e08a83669e23219c28b8c29078619c2787c49f0f0d3c363f1884c9e17167c74e4f098b2a21a2783c8570bf139be1b783971cde0d9a782c7e30f113c0e43f83d7111d3bfe1ba8afc81bf037c46e8efe9e031f6443283c89dff037c773c913017602e44284d019a022932484c909149a222a489c8171641037e48980df0136025c38486970e15244e4898ee71dc62ca459686c30ce63bd643d80bb01723bd252bc097156a052c067812c9227244c4778b2492273b9c04d80970e461c1c33186611dc62ca459680df0d8619cc77e8eff086610fc436887b013201c451c8a3b1226242452b8a4d115e22cc445880d081a1f8c58083c90796219419487d9054d3bfe06f8efd1dce3b8c5948b2d0d8619cc436887b017202dc51c8a3b1226242452b8a4d1166223c20383d108993bf605b80b506de0dd41bd8afd15ea188477dc10702d13be643d80b9016e115422b840707a222cc77bccf5111d3bd642988510fc62034779c88b19ea22ba62fc0bb016a1f0462f4ef19a9227ea648c76319213bbe188833a9ddb05ac32b4eeb880e230a774c10106ad3b9e03780730dd61bd435e8ee5919e3a3a06fc0df1dc73b7c5904ee18fa60f3a76fc7ed017602e447488529dbb09141454895817602e4428889510993b6e05d80b911c2214276cc80d115d32ce65980949daf02ec05a84cb0c5213fa76ac62910ed3b4e077833e9da321c45924ecf86ca3b3652e8ecb947e261a50aca3f14293b1e52f8cf70b913b161ba886c9d731fb441a4d1981de31fe68685ca91ef1d6c3ec471f8fda2c8232fc0b9016e0dbc65440df81be01cc03786c10dc21afa06fc09b012e037c38f870881bf01cc03780df0d821b9435f40df812e026c38f87030cc22c24586865f01be1b0c3398ab514e23ae44328d19164a190c3238ec511ee0c9c013813318fe21b405c80b7016a0dbc0af834911a6115a63fc597147228ec489890913b2273c63f85f491ef2c9457e83750d8619cc47b4ec58e3e197c5848b250c862c343618673064a2bf41ba88f790da165c05d80b5147228ec489890913b2273c2fa88f70b91346633988cd1a3238ee46688729a3321945848b0d01322ad471d86411a320e645828ec31d8a099c7638b191d931ff43c44ec78b2e3aec2458b1d0b921ebc4e684b118953b165828865161a2c2404d8ab514e2009410d84d519261ebc58c8ebb16393b0e0388a71042a092271dcb09161a2bd43228e3b07162bf271dc5971d2a38ea75ec9e11402262275cc0df10d23af475c875516413b060ad815301c13ae658e8b09161a1b0c3398eb88ecb008401187649d7f276c5278a2c9d7b31545904eb996323aec75c8b049d77165c25b848b0bea31742e44eb9817602d475a8eb788ee11c427d4eb5817602d404d8ab500e629c426e84ad09f53ace4668e8f9d1e2c82613cc271641321e55a8a710eba321a38fc71f0cbd3ac674e8af49d5f059c57a4ead90a23aae429881d0ffa3aa658e8ea18f6a2c6268ecd1d1d270dec4364d1d8b2e3a4a32fcb09161a3474592865f0b2e1b0c3398ea115ea3a9e1bd8e9310d93a9644c84529d43165c05d80b7016a059c0b0839301c62be473e89cd122627642fa84b10f8e3a6a74cc86d0e2e242e4858a3c9d230f444474d1d9a3a1c8c4384e41867e25fc487c90f13aa39f24c8c9911cf9347604d809700e601bc38486c1119a21c2631c9d9122627e438b48d18b2e319232fc11516122c342cb86c30ce602dc05a88d115fa318c59285f90cbe276407180ef12262bd451c8e6902d1318e58486730d86234457e8115161a165c68e8c6315e9347605b80b5012e2ad409980cf072e05a2468c0b7016a025c55a88d11a3a2c94098839102d1347608a8b0d0b2e02ec05b80b5012e2ad42fc89d9122627342e4847f026205a41c68af90f8e317e2808b0491a3045458680e30cbf165c62f40df961a026c04b8ab500e601bc32f86bf0e161ae474888d10e3e037c7208e991a393a5e4c08a389a3b3a8405d80b7016a2ad45388ea515ea058406a8e97004e34741c6847508de2c9457c84f90f8e2c12752cea1017202dc75284529d273a4c51c4ea586de219c361809900e2101c75289e1121e262408e83671d1e0c6415383cd16013a965848ea38b2e3a72750c0b9016e115a720c65f00e601bc35c86bf012e026c38588d11132390274fc7871631037e04b806f01be063274ec11d0bf13a6e27f8b049d33036c0994e9780de29c406a81109d2b2734749c11d122627642fc4e859d0a0cf2748c0250042197c039806f0d721bac2de4e8f817602e440b87ed109d3a36406884c9d170f4419d4e898dca1cfa743c5970b9134be69783669d0b26044bb4e838b76062a740c4b109f539fe1c788729cfb165c2e54e7b83d61c6a717c0bb016a1f147174e798d36227a73bc51b0ce139d605c80b50f860a2c57c4e738a3619ba738c6cb115d39be08e8af49cdb0c641b34e6b880e103422983eb160139a61b7886c9ccf168447a4e658b3616746124e63864a0c9c0134e6180de29c41a88359064e043272fc8e110e539760a18e5b9306296449f4e5981c60d5272bcab114da02ac07380ed1849391e1b783690622391a272c5fb09ca050247cca4911f139560f6813e985f))) (q (q (ReplayFast.packedGroup 6 0x35c3e88b2d10f63cac1b389851316293c4d08a4d14c23c0c445888f11622c043f183d1101a3c647b58f3e9e57026c0398f2a8fa316cc30980d710d23ddc33887d119113dfe4c18f7d16493cae203840d1e562c027bec8ef1af93cae78c83cf10d21f5c3384f1b81be260c59280bb016e01bc0398f4f0d8133be42f85ca936b28fc4da4983961a260c6774efd8c3a3c6a677cf2b165a2ca43398cef1dfa21b47bdc87b017602e405b8a3b147a293c51f8a4d14ba222c44787e307a2213c40688b1080e114a77eccef01be02ec05b806f00e63bf41bd86c115ea189c3a04e2d817602e43f18f7a99df2ca47168cef1e562cb4436887b0ce628ec5278a4d1ea6222a789c4071e253a060cf87169c5b01bc0398efd11e61b02677cb1d00de01cc4798f730d8132a608083529307197c34d8b15161a3cac59685b301be02e405b8f7f0c22186408a8cef1efa260c1b7837515fa23a465449838f222ac4055886d147a28e451f8a5914ba260c740836b06ce0b7c42c8e2c9efb3cac7be4f819342262a7bfcf2b112a3df64748eb89e7f21a43ec87db0a2e087c79f48958cbe16cc06f809900e229c455a809b00e6134444a8869186e3d94338851b0fda20543ed821f054922563d188949ef72c8440a884e9ef33cc444a4f2b9dca3caa7bac1150c313cae7ba80df11b63caa7bbc02301ae39da7bac06f00e61b047b98f7116393dce3da87bb16322c1430e8f449ee3037c7b7c81d1edb23744604f6b8ce21f5c1e64f698eb62c82677c407017202dc2068b0107d611340a98cee9ecf09141404f65812e01bc7b1c0dd03153d8607785d09ebf20343ed4f5d891617427abca71156a398c4344f5587261132757c36f06f63aba740c36710b222c2677c097156a04b470c8cab81ae0f22613cc2710d1197e06f80bb016e01bc039865f19561ae474086be995733bc58c8f55164a197c06f8a7100e63d5c6558b0d0e62134426584ab18bd3d1e117833e9d37233c40e88c099573d545928f470d562c5458886c50b3e3d5c6778b190cbe02ec05a8895195620345968881115e297451f89dd0bea12c43e08e9a9eb702ec05a8ab5013613fc280849709b93d6667388ae9eaf3d545928b1d19de3a827aacf550cbe21c275cc0bb0172026404d88951d72214a79ac0bb01723cd2735c0b9016e39aa7aac8e11e8f037c05d865f016e01bc0398f469ea702ec05c87e31e6221327a8c2610f553d163dd8f449e9f23b43a04f4d901a22c27a5c3230b013d2646d8b2c99df037c05d865f016e01bc0398cef1e8f1af447987409e8b331c5824f438b3e38ca7a0c24515f9331e05d80b5198d33be6778b21013601cc3f987550fb2146423687869e7f30dc1524f3d82d22bd2796c2250f1133be32f80df017602dc03780730ffa2c8440a8755163a37fc5928e8119de1ae2740c8e70e8137fe3fe80bb017223844294cef8f761e1c2528b048e6316ac308465f81be01bc0398e810e1a1cc432f8b0d1bfe186c3118b250d7e3cb458249d593aa33bc19e4ef98fe62c82632cebd06cd197e32f8b2500e601bc74086310d7e18fc57a8b091622167c39886731df22cb43698c651e762bf277cce810cbe2c9431f8af500e601bc31886bf16121cc406f8673118a101c79d8afd06e63be279dc0b9016e0e2c6544f39804200942de4ef9823a03bc1888e7d06ce31e63fd89cc939f0d9c63c8364925324a404a465f9622197c3698b2d1d021cc47734919896e394a32fce811622167c3988ab1015619cc32f8b2d110224644368a3b147a28e45278a3f14b2273c4f38a5d13b2195445788b30bea17e4170855f039a118c04a8927149226ec77c8b090d563bd45944ef98b92149c28249198cbe2cb47408731162219cc48c86ab16120dec57a863d160a0dbc440859f017202dc77c8a3f14ba22cc20384549df327444ee85c909c617d248cc36f1d021cc43398ef91651197e740806f00e6246432f86bf0c663a961bd8af48cbf1cc41ba865f15f924667408b110b3e21b448c8f390c7a3a9279cca3914b2276475849199622167c51c8a5913b217d451d8a4f13ce29340558a6d0ce62ca443e888b111e195432b852903320aec2ab846300da24644dcca4713721412740cb1100de01cc35c86bd1d0218e45928637160a23a47964f378bea139e27387149e6b203479b4f2d817602e442987fd0f822c62740cb1501be3a0459286350c3e2c14586859f0d8a3cb459688811e66238405d80b9163a12dc2fa89e11402297c79a8f378e3e213a79aced916593cce76d8f31902a2c82797c9fd147e277474e4f2d919a3caa756c7fd18c13aae05d80b91d593a067408eab16593cae48988c09e5329644ec8f238b3e1b1474e4eab919e02ec05c8eab11293a967918b049d032bd42ed8b150ce61b1c4408e810c3a2c147528a3f147a3c9c57e80b711d20fec03187c715f13a9605d80b9016e297445788b3101a101c4748ea49d032c54363886b15ea2c34325859f1d0228fc4fe8a5d1e513a0605d80b513ba3a042fa4f299102366436388af05c2167c55880ab0e2e1c540f58065012a249c52489bb1e5228ec51c8a4f14b2279c4ec86550bea149423185049e53366420380b9016e3c9c57e83fb11d2114a752cea5109d36366c687169e4f0e044364f25904e2c82791c7bb19562c72790c6371e3f1eec5824f1d9a2e) (ReplayFast.packedGroup 6 0xcf281ec413185d3f9e7f3878ea077068c19e5033815230dc819503984260f1a81bc12b03cd40ce81983c8924301b44fa8920a06b1b4c2cf85f4a067060c01350318cf22ea2817c73710a540b6425854310a140ae7f08b68a053076422a5027862204741b983691d7a17f2812cd4913b5408e1b1813ea04304541b44f759eea0da280fc1fd08a5407643d888ca0371d1c5d648f991f2004a7f9cff308a53f964068acd16122a245d887550fd61f6c14d884d054216342c38081015205e47f283c89b5f36bc1e349a7946e269a4d2ca49134940661f5889c93bb28fc4ee85f89b3720344568d9aa02f03440d481109b37366c2fe50158426093a809c05502bd404610d8219078d403e43287550eb20a9c1e3500d89621ea2805c0550c82059a804c87d0cf2222a803ccbd1d39401661b9003898a1ea2800ca4f149a22327ffc64110ed3ff641388ca9ff71d6c5d84ff99a222ec27fbc81517613fd63f1878e9fe73f541e44ff185360f2a7f7c2a3078d3fb626186149fd70c8c1e34fe987a23f9e112833a9fcb30dc7f1c4990f0d3f861228db499570cac6554fdf898618427eec6f511953f6e2d988689fb30dd45b44fd78b2207f47834fd583a6069c1004fd383ee061c0f34fd187a222327e7c59f17513f364798fcb8b2221427e4cb091512115422688e907a20fa41f38bb5111a02043f1858d10993f1e3f787d89e0f35fc42949d9947229644ec8a3d147e297478388ae9f8b05f41e44fc389461e1a7e0c3cf078e06ac61d4fbf86de0dd45b483e5089935fe4008d7e9357291c4d54fbd975e209c5d84fbb863210341d44fb98b5a1a8444f8e250cd20b3c0d58c8101013ede3a984c90f5d3ed60f081e5192d3a0652889fd0d1a3a044474fb3882a1b6c4594fb189aa15942b9884c9f5f216468d4fad8d6a1acc0404fab8d5e1ac40404fa98d921c6c2a885f49f4f0d541a881b50219324e6498fa580721e2a604c8630f0e1e2401c823918113e8e2a18592945b28b44304fa189c21c527cdc48b172d3e2e11c87889d673e2c7cd8eb318c21ff45f24d61809235827c5c7ed102e3e2c6304f9f904a10844614f9b91aa348c7cd4f9d860620944284f9b9e9e23546998de7103a3a6c46186051f331ea43d8875f1f2f012417882669f2b00d401c85e89f272dfc5be8b831f2316646344eb39f16209441188171d663e4437f8ae501513e4646a88c5084e21ca7c5ceb311aa230446186fd0dfe3e2a7c7c5ab0c3e179a7c6c54111353e2e20e83fd07fe10a40548a691b3e020444d8541109d3e2657480a89f0f078430c44798cd619b423c851a9f0b1d1c5f64f83835619ba7bfc7b7173d249652389249ef311b428d4f7197a218d45cb4ef5806a06d46cf4ebf90c23afc2fa4c5f806a00e42f549d1963a27447b88b2c93a32c747508b2912262c9458c87d10cbe19cc43d8ef5162a1a5c58485970f822c147a9888b14a228fc4e88a3d0b9221b423f837b18be18f457a4ef59d42244c58e8b190fa217bc03780730ce61c343608b2910f62c9405b80b5012e2ad43e08b051ea6222c5288a3f147a21b41b7837b15ea18dc77a4ea19d423de458e4f6989623da2750c9131d422c927bbc31306753da608a85fa9deb059c0b480cf02653ae61cb88729d1f19047584a0f919a2302489c91311c23a3c48988e1141e3ae276fca511121244e32f8edf0d2e2c543e880df0ce62ca44898b2d11de1b2c77a4f4f91aa21c2489c913191139c643d8e709e3721ec4454edf941e037c05d80b700de01cc36088ed0e8218ec76f8b04921f03bc4878a529dbf2c743db8b19017602e44298ed18fd62c82507cb211dbe283a737ca5913b217ea731ca71156a398a507ca0f162a2c843ad865f0fa2037c0378a71156a01cc59486c10b5a21a41878f1b186e2c0443f8f4f0c6a21dc7688b2d1aea103452e8ecb1cdd3d3e3ad85ef156a026c26a8f3f902a1ea278dc75b0a2e19c47b283c31919336659080bb0172205466c4ed19642037c4138c88990f18d46634a0f81be02ec05b8a0f160a18ec7a74a0f8fa2037c590865f0bde02640388ab50136137c40a8a0e984f28fc4e84a0f8eb61ea426a80250b72145c3f08671054a262e1e188689307209c4604895947e283a3e8c65f161a260c592898b0c5a16cc44a8869156a037c3e88619012e386244acb2101be197c58685b313062c943e88619112a2c744c58629160a1d543db8b18912b026c0398c870eb63dda3e8cb0d13062c944c58629156a026c3e884771ed2135a3e8c7d10cbe2c342d980df14e22ad443488950ce23d941e18c3716421fb46144895961a1f444c18b25131618a455a809b08e6225426b4943947e250a4c5c983164a1f4447089831da1261e47288708fa31f444c18b25161a01bc039861f0c4a1b023e8cb29161a260c592865f0b66037c038806f0ce6184c08a8f1b1efe2bf43e8898b160210147818a51147e261c6138b2d1e7e101c7b5c8d911893cfe188836706de3cae46c8874984f2c047818a51147e261c18880b9016e026404b88a7081a10941b3836f0899262e32f80df161a16cc3098611017202dc5388ab5186e11cc23586710bd20ee41df8a5708991f46339865f13062c9459480df161a16cc3098f7f14e22ad43e88127184d1f4657e83110b66184c08a8099012e01c45388ab5013601cc57a812d06e6)) (q (ReplayFast.packedGroup 6 0xafc80a501791ca4062802c38b1b693f861c38fe09e77239479d4fa381763e8a6d4c04b1b51381e01c8e069c0700e47014e19808e386226ec04b09b9135602584d489b3012c26c44db8096136a26bc04b09ad016e022805a8b2702ec2c9410b806a042a087c035021d043601a810c822300d40884057808a015a02cc04500b1080605b82009917012c645412d808e04b2098c047026104be023812e84d7012413542678092099a099c047026512a601c84a8822700d40894269809209a2136c04904d912b601c84ac895700e425544af807212ba127c037049d092e01b824a849b00dc1264249806e09227eac0b71fa93fe601a90169ef314e47bc4e278072389a6aec8e92009323e02a8166947b14543344297852e2b345848417083202a46ae8a3d061a323c42885651ff140ae26987b29e0f1cfc39c81ff0c9128f66ae82971e0e0dbc1ca8427176621b451e8a3f14ba40ac5da8bb1206f1fb444e502b852e106c5db840710f640ac4584f07861a35745848a891e0e2ed4802c3eb1b06115a7dfc5150fb13c1e5d78d5d052e106c5db840710f640145d9902b1162297451f8a3d1e0e2eb47df886ca06707e422b502b97660c3482e50059aba21ca7fdc5750ace21427e4c84b0ad2214a6aecd5d1ff62eb26aec29708362edc4748bb510f623cc5d58fc911de2ecc5668b09082e106405484070ea63efc6de8d5d174d3fee14b8fc916122b3420c8c8f11de2ecc20b80a91ff61ea426490018f822e4a7fbc5150eb620a43ec4fe78eb61eca7e4c29708362edc5668b09082e10640548407175e23bc5d98fe7175a3efc7e48ff38f762e4a7e4c8e9176a21ec4798bab1766161c67c8fc89fcf23bc5d987b5175d3f5e02a84fe9f9322c46cc88b3101a2e9c36186c71762131c5d485150aed3c1e3da8bb292f30dcc635429792f22e4c7838297175d3c1e3dd8d091765346e800886c990b09f427d497992f20a5e7fb8296986f01540b44c0989621eba4bccb0915122ebc4bc8c0907d20f9c0408d2317661ed4186858d1e0e2eb2604c979175e0a5c5668b09151230245d987b5061a2eb42298fd7089e0e4c7f98865089e0e4c2298fd51fe60f2c19482ef186e1f2c8284c09872a37324bccbaf052e2c2454488ef17661ed441b8bad1f7e25e41e883e507d20f9c5b480810622128c68d497992f223bc5d988e9176a23cc46e8bb7175e1ed45d68fbf1f920a5c41b8acd16122a246048c3710ca1d643aa8757078e009c1778cab106a15d42b98618986f1e1c3c48c370946090c040429792f22c245448297190a2e4c7f38baf11862edc6918bb30f822eb4186884b0ea63efc42887fd1afe2ed41f4845303fa3f246de8fa29fcf2c2454487bb0f6e2ecc5d6830d10960e546bf83e9089d32161868c8507ce2c2454483e901020a5c8164fc997562ecc5d38fc599f239c2642c30d052e2b345848a89089e0e541c98bb31fce40148354297861a0a5a61bc7870f12126411c8c371f8a009a14bc979159a2c2454488ef17660a5c5c987c10f762eb45d788dd11d223cc3a98bb7176a2eac43d8fbf10da28f451f8a5d115e39c436186c7174e2ea46de87ab0f523214131826109a211140548027030e40da7dfc36f06ea40aa642c87b159a2c2454488af1ce21b1c5d38ba91b7a1eac3d4826309a202a461b818707910a5e4778bb311ba2edc14b83eb087e11145da8fbf10f632124bdca3f12f532165d98d011f91293651f8a3d10d90a5e14b8acd16122a245d8875b0f56098c81949278ea6246e1218788852f23745db88ef176625e45668b07150e2b2c5848a89175e1ed447488f3175a2ed45d5887b20de0dbc1c38b6910da28ec51e8a4f147e293452e88b1115e410c20986cf0d8e02545d489271492246c82387e317621d546d787d9190a0a5c19583c8a0df2ebc3da8bad089a2b345848a8917621fac3aa8daf0fb22134150829b0ac6163405481f30101346e3c782251a3525e61868978a0db069c2284fe58d96409a4bcc979101a2c245448fe507d20f9c81680809fcb25e4406844f072a2ecc8368b930f823f92836ca89159a20344bc844f072a2ecc1c9905d200a2c24835cfcd1fe5401643290049b3709446cd505d901a3f9e5d787b51fcb212c5d887eb175925e64068b0915120c344778bb31fca0f441f283e9088a0f9c5b48fbf01020c4482e8b930f822eb44368d7f14762134527853f12f23f9a82ec80d16122a242c6905d10993f964778bb311e60c344068b091fca137c3dd87c1175e2eb43a98bb10fd61f6442685630a6e164a834d0451c553f965c98bb111ba2edc4748bb510f623bc5d988f317560c344068acd16122a247f28baf20d61f8c82d906906de0e4c1c3844b10da28ec5278a4d111619cc33c8ba903020f240dd832b021d41a63ad844d034e41a41e5506b8eb636bc834c2a120653f964778bb3061a1ed47f28baca0671eac3d4901109921314819506789461e3a832c7f50fb214e43c35001a00228ea831c1df079141862cf8ba6a0bf163c39f505da0b62ec26c1c89d1b06227a82dc7ef0fe2020282cc7f91139415e14d83c6a0ab134c2bb4925924a0252829c5090fb1414616182a6a09f1bac462479f8f3e0d92826c1e90e39412e346904987be223a823c88d11160f7c1ee868b00d9411617082df06c9410e20a90418da222ca81fc0eb07be) (q (ReplayFast.packedGroup 6 0x44160f7890512a9440e33a8599062633b44f289e7195e172473e86570caa1d1c3a4874b0916123407880ef01d205bc88085f5130227e438a87170a9e26fe0f78505137e2552880c0430aae43fe25e8013135d43f61178599178e2eec87a90fb959e2c2c54590f999a643ca87bd0bd17aa2f245aa8bb906e2165c1178b0f15a62a3c87990f594b641f2879c31319da359c4f3833f1eee1d243a580f101d20f4c47a8e4321e31a14877c48d0b9143b63dc8beea19b43345a549bd8a0a23f44de5097918a425a875cb6f21d32db43628b6aa1cf28ec86150e597562ea43628ba6a1c71d1c86486c521b32f644138bdaa1932f044138bbea12f42f486e90bf21922ecc5518bdd15ce2f9c5e88b8d17862ddc33a85990626425c52e8a5b14be309c50089e513fe436473e4e4181de3902864d0c921c32d3486fc7c3170d432686e90bf217a432286ed09f17f9436e1e98c24a1b31d243a586570e2e03040cb80ef11ea05bc86bc95103dd43562cc86750e2a1c5c032891f12aa07bc0ca819d0cae172c61389e8a1a7252c608476b8cea29e457c88af101a434c4fe8c2714021dac2e450d38e2a1c5c2bc81e9109211441ff8d9ea1a319d451d8a4319da27944f389ff0b96195c32a87490e961c54060854f1825433e1bf90cd8f862dc2865c7171b121a1461750c9a0fa431e52e90c59ada430e43690c186f20dd45a550bf910622045c150bda17a42fc5e486d3177542fe36386cb177142f65f08bc70d8a2f5285dc31906c942e614a87dca16f2f7433c8bd0a16b1bf437f801ea167159c2b884fea163422c23b8614a15f0a8c7e050ad8bf204745a150ab89ea2132854c10907f20d4a853c11d0bf942961bd8379165d428e236866ea1432f8433c8bd4a13f2fac84ec7c316c5426e6bf8081094e1e3284cc2650f65425e5c6907d17f94256151905b0fb5424e82d87d8a123029c2b6908f8fc22acc152508d90fe2e2a845c04b008e1852844c1e30261421e2b884dca10b21f45e7508397b619e45e7508183be062a83fc09b012e1c227d2c0371f4941f620688b2a0f7028c3845079806e00d41aa47058ec60c9443447018e0a0294380507781420274384507590fe21ec5c850738b5e1d84434507190ae21642fc906f9d7a0da280ac1e30265383e3ae87a89c0b0c94434821706a130ae1a98359064a092a02dc0b500b52bc600a801706592bb65eb867917952ba608e8b3a95bb009410f85190fc129a656c8a6915ba222a572c5e9036e178a570c32718552b7644683d716de19e45b64ad990fa21fc5c14ad5857a1f6a568ca090cf228fa566c037006a0d62564c04b00921eca2f8c5f106d12aa61098aa8958b1d543ed8789043e2aa2560c22f19352af61aa83530596092a534ca69170621f44454ab98eaa16b424f8ab58a2e11f2559c7d905861f82554c2bf049129a65c28679170529963ae8e0494b323ac7074027951a009a524ca891491291e5548a46947f2a5451f4a37954a28da51acaad146928ce5508a3294632a145184a2f94fa28ba516ca75145928ae54e8a2a94532a645144a2394f2288a50dca81143528265488a08815329c40544a0794e2281a4faca6f13e9011601980448077299c01d499f8052267a527c0372029016e019805a80af00cc02b405980660162028c0ad00a1014e056805280a300f40284053807a014a054ca690151007e00f80a8803b0074054401b803602a2013cad1004d29265668026948f2bb40134a3f95b2009a51bcae9004d28d6578802694672b940134a319592009a517cac1004d28b655c802694572b840134a2995ba009a511cabd004d286e562802694132b540134a07956a009a4facab3004d027e04f8026813b0274013404b8096009a024c049004d01160228026807700ec013499f94ca009a050c0a1004d011e023802680db267c0364013933e004a04ac9f50129240e4fa890292b7288c4ad491f9446247a482ca23120923fe51188fe937f288c4df4959946e256247eca3711f9258651b8960927728dc49d4935946e24d248bca37122d1d4652487509407292450d49bb949226ea4b6ca4912d9257e524895e92672924499496b948e25aa500ca3f140524ae51f892a93cf293c516492d949e24b24f2ca4f13cd264e5278992939729644e549a194b22792491c9a11245265e4d08996928f26844a349eb940227aa4f0ca0113c1083e514820e90c328d44304a0594662182501ca2f10c1272e515886092bb28c4430475194061d424adca070ea12566502875092af28243a845a9939616a2107c95b041d24b64ab820e92572564107492392ba083a04ac92d0129247e495809480db248c036491d923a01b2482c91f00d9004e48280129207240c00948ff91fe004a47ec8fd0025326601c8c989c0b007c7024dfb91d237ea60ac041182941ae4368bdc9b0702dc6c14fb180963ec278cc5bb1e31382e0258e0a9be723a46f950658eaa41926fec0b91bf935d64418d74a0170e648054eab919e3aaa709c75f1c2524361ba890c824700fc09142fb81620bea646c75b191907be05781ee83e302bc0f840f5805a03d260dc883183508ce017823284bb010412e44bf808612fa25ec043097912460188490891f00c424744938062124a82ec75f180d014601580508aff02cc2bf40538056014a079c02d01e5411e43d88b0a02b) (ReplayFast.packedGroup 6 0x1f0c5e84fbd9622007c00d801d1411118e2318fbd175a2f9c54b8b5915b62f5c5b88bbd17960dfc18985970cea21b451d8a39148633b44f38981220727fc2fa90fba1921c527ded0fb16a22ea45d38b691766167c189837f10da28ec4f38fbd118143ee87d8bc316a62a2c5858acf17722dac5dd837f045e166488150fb8b2e155c87d911796961f0c5bb50fb8b2e43ec889ca8f15a62c3c5aa8bd1222308bc1bf910390da43cc51d50fb8626165c8818b5f21f6272c51c8ec4a1f7440c87d88c0a2071f0c881510797de26e63e18b5a8aaf2d5c5ee8b6f06fe0c4c4368a3b13ce433c460446388c62eb45f48a9715b62f5c5b88bbd1796283c33a83130b2e26e467689e513ce172c2e4865508d203a429385570bea26044fc87150a9e441a884c491002626a22abc6750b92149c2e580e908d22b6c54b8557220d26e62cb83130cea276c4fd85f50e2a154488489cb140a27344f585c90caa116c270852b092226e44d151098cea1c542a88adb152e119c86489cd1342195c32a81710a4a441e883874f1379441e5f1882717c9432623385510b96172407484e10a564442231c40708c62d445d48ba716d22ed42cf8313141e3ef44f3898506e20d9412b8e9b175d3ef63a38fbc88c7118c5e28bb916d62eec5078599062619d487b89cd13961d1c86450f78b961724077848b167243745ca4463880e165c2318a8f15a62c3c5aa8b6d17a608bc189895d941e25744e58861141627344bb90d30b9212141b8910704a63e041b2495d8e8e2f344138bce88c7165c4ae90f716f2283c88984630632279a231cabf14f619d42cb89db13f617d42fc87150e2e154488489cd19ee268432b865502e2118c29291171409444e3a38b73104e2dd2884c5cb0b9204dc2458b3121ba2d9a87bc6750b2e21ac189910316c2283c87d8a0519ee43da87dc74716b6209c5ae50f78b2e172c2e480ef09162cbc5a790dd8c8221c24aec597080e2b5c5ef8a9316262d5c5b78a0f045e0c4c84b898513b617d48678a0512ba218467b89eb18da2444869865508c643661b8836504a6441a869c6731136227c3f183d10efa171c1a050cf8e8e43627c9d0bd1f26445486990dd1166297452d8c2713e635b487b90fb222644642cf85f50bf244245a890cf176544264f28caf0cea172c32a85c9017e118c293848b221144665e190cf16a5444e5f390cf16b144260219118a2030c4c4f350fb96aa2f44867d0cf10d943de5ab8bdd219e41aa7c9d0bd170a2dfc5c88a7f15862e1c5b28b83170219d485f88b321ee166452e8ced13ca27cc7c98e871cfa195c32a84df090a03c40749100a1a742f488a90d316122edc5448bad16a22a1c5d48ba716d22ed4459859f0626297452d89f3140227943a387490e962ec487e86730cae19540b8910f0be9434e88a90bd21a62ef45e38b5317722dac5dd88b3045e166487d8a5aa1ff0e5c43a50d3a22a165c8698bd517922f2c5478ad3161e2d545b688b3045e296c1b890f2a1a7165c8698a9715b62f5c5b88beb0cea0c4c4598a5d14b6297c61389f3140227944ff85c91cfa17d423386550e2a149c27080e92225434e2cb90d316f62dbc53d8abf116619d452e8a5b184e27cc4f285c91cfa17d42fc86550916123424280bf2231434e43590d311662f848818b62a1a70c4c2cb8a5d14b6309c4f98a0113ca32bc2fa90970cea19542ab90fea12f2f7c5ab822f22110e8e84b88c5217a0e8c5c28b7f172229fc5618aff170e2d945c18b810cea42fc2cc90f719da27947c985c91cfa195c32a84df090a03c4074910113c2260452f89f9116622bc38b81c30ab60b848698172a20317d42fc9101038e279c0b9831511fa253287bcb7f170a2e0c2cc90bf0cea2bfc56189db13f6296c2fa85f90e2a1c5c45988af0aa207041708907123e27244a790f50cae27a46138f930b92137c246857ea1eb0704063819502e50e8e88a90bd21ee2dec5b48b6f16e229ec55f8afb16da2dac33a859921ea33b44f285c90cae1954245848d090a05bc0b891190bea278452f88b3115e103c1d1855b1822279c3a588f8a233155c88089e7222f0c7c4de51018e8e1d2c8805115910622145ea50f7862642f487b8bb7175a2d445d38bb51752167c5658b07150e2a2458490f513ca279c3a387490e962ec487e86730cae19540b7817111f2443c2fa89e114be22cc457840f0ab63042887c7c5220143f644d889f07fe1fe287bc313217a43dc54b8adb162e2f5c5f58bbd179619d42cf90f519da27944f385c91cfa195c32a846101de03a40b78527221e17d487e91138aae444624889a3135623d43a784bca21f27844c08a5f13f222cc20790d4a1fb17d4270871513f2339483e50f9927624a287bc313217a43dc2cc90fd16ae2d8c57b8a77157619d487a8ced13ce17243b990f8a21b41f4885c9e714b543f61178599217a21ac87e910317c22f7c87a910996262a4c56b831319da359c4f387490e96334c883c313067e3ddc07880e907a20f4c47e889f123a19cc87751038b3219d488189db13f617d42fc87150e2e271c0e0837101661544021822f0b32441c3a4874b21fe27344eb89a11222195c32a8f7702da05c429290daa1ff1d2c3a487470086172473e848b01d243fa883c0b3045e16641898a01140a21844f48cf71222195c32a8e7d1eee05b429280ef07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x20342ad8ec912522d643a588fca1d7444c43a839721d5444e31690eb8b96438e0778b2e9c1b1b0c08a8c969bff169c47e495992b204648758dff0f86444a6ffd1130f8a38348718d3d1bfd4436673907c9c1b34f45fd4dff8b5618747ca8b251aa12c4658d8adf185d2a463e38b9a92b337fc8868e0d0d8e2a44588895917a544d62d289e6a21b4434706caad165a38345ff4dff97be2a546ff510da26a046488a914116f22d845fd910d0ea61f1c8a18ba2a28f19dc8a2c57d0e2945068998a5d1ada45028a1cefd1992363c2ba81e30e0d45068618e8aa27f1e2c3c3913d859a092289dc7fd109144e670b8592a26f0f4c116833aa26b34f408c4e0d90122fe26ffcb1510122f6a4accbcf10131fcc4048fad113520264048755113a0b2c160878d0fb61f7c24f856f1c19046688a90bd02321d9c4ac8dff176a2f4c5ef8b7915d62a9c5e28bff0cea0c4c83e91038b2e297452f8c2713e6440c5005133a22a41f2625cc4b147144c6521912f93fe1c52896cb75101a3b22895c80d179e3b263aa87f30fb2226c44e8c811d9137fe6ff912917f137fe6ff9129178137fe8948b7522522f3c6ff8bda9f27173419f847f044a37d26ffd129217a44546ff8f9316b944a63aa87f3113622743c385451d9306e435c4dffa17a445489487671bfe1d4c2cf85f5096243643d782f304ce1d4c1088ec89bff167c54d907d1bfe27da894c9e114be41f288fc267004a08446494dff80860c4c5d786751bfe41f2887ccbd115d43ee07790e78cea172a6ffca5d14be309c50089ff21f5256608c90bd222a25646ff8bd3178a2ffc2cf90e6a21b3e4c5f850e7a0fa29744f98e9d10e218e45a34f93a0fa10341b882571f2537fe6ff8b2d155a2fe43aa87f30f12226c44e82cb1f5937fe6ff910e9f273b3485d4dff9bfe3e4a84bc40d18cd37fe85e910d222a37fc84b50db881a0d9a6ffd0db1bfe1d14873511b8ae61352873c7fd0f0e21c42ed889aa1c72e7c5428b0512b937fe2cf831310d616fc75f89e7139628144ed89fb14b625dc4f585f91166271c87182251bfd43663a987a89bff1ff46ff878f007235424acc5bf02321d9c85e911521b22f4c5ef8b7917f62f145b08bff0b3e0c4c1bf886d147628e46b389e513ce33944ac50d9a21e436488690db217a439c88f911aa24f1ff43c3511f94ba35b488f5125820a17b2891c5af093e11f288dd115223627946b387671d16425c2df8f9312b30dfc66688b3081e1044457885b10da28e4521898113fe17d42fc90cf0086119c3cd855f21c624a41138958a1cf0c4c88a912316be2d542cf89e721cd448e18991152236279c2cf9096a23728ec88f51178ea61e1a1d1c5650b250466380839d07460464889cbe9153232ce58c895d17c90466380839d074616fc85e9115023232cc5e98bdf16f22fec5538bc516c22ffc2cf911d045e446a659ccb3221b2a348894cb3a22e42f488a8cb3221a425a890c411081e30ba886c3130b3e272c51c910d17fa44745b1510d8626167c886511f9d1644761bf886c99673e4c85e911521b232cc84bca911622425a659ccb321b529ae5358a38a23728ec51c8a431ace27944c08ce513fe17d42fc90e3116532ce745837f10da339c6594e8b954a2c944ae8bf4996722cc203822f10b60c4c2df911d1966359c4f2911b12ba02dc05c8b2508a60dfc745511b916600a4552837f10da28e488d8a42996722cc20887490e8e216c4ed89fb0bea433c3e28cb2a23b22cc5fa8a9f06fe21b451d8a391486359c4f2911b930227fc2fa90e30bf1046685e8119151a2f14889cb0d12ba2f0208cc11915222c445e9909792ba2f3a08cd0970232443c5bc511194ba0c64500510f95fa29f44ae8b7482330464875cb6121b729e4869caf912ba2d7208cc3130b3e21ac88a90eb0232436c5ff8d9914ba434c50050db8626167c88789e714b6436a887c86b21a6436e45990d8a1a71d2c3a487470b3e297452d89f313ca17d42fc86570caa271c0b8910e82330c4c2cf85bf0232272c50289f912ee278486791110bf1046633b867b0ce608bc2cf87490e96434c5758b27154e2ffc6cc8a5d21fe25ec4f98b470bf20df408c90db1eed434e88990d2a2331fb444d5113845e366452e897b113e0f4488950ff8c7243fa889c3711eed444643589c7045e0c4c2cf867b0cee0dc474e811f1eee0cfc07a83d321ef24d448e50e3839a433c021840f115e157c48f8925126e255487b86570e2e05b487150f7862619ec33b8e4307a60d047bb80bf06fa03d2875d0eb081a2ffa875c40d21b1438e1cf81ef06fa3dda86ccaad165a25745fc50d3955a2cb487e8bf89967010c20788af0abe32cc25e50cf816602bc38d509797be3e4e54a8b1517b6257687e86b50d66118e3fc8cfd11390e8e1d184071f26118c5a68b8712ba1f0c5c6495d9a0a2e2a2abc31113cd118e23190e5141625742ab888522322d522abd0eb0aae2f245dc85972225155e2cc85570d8a2f0c5a98a8b16162b3c888495d92ba22146828bce94172f5c5de86c517952576875831312ba2f145dc8bbb141e166433a90e31396273487b495d8626101c2cb8a0b0d8a2a3c5698b0f16aa2f4c117895c94170c4c2038ad717be2a4c5898b57212e283c1178985219e272c50589cd12ee434c2e4848521b1118e231888517962d545e78d052233) (ReplayFast.packedGroup 6 0x165c2fc50818b2e2802745c46316b9256618983d501e20cf20b7c119073a05bc4418b2d16c62ffc5db8bf90d4205c444d8bfd0fe61f0c5f5416f823205bc4ac8e8b17fd3fa60ec84529f73007c00d80489d172fec5b08bb51d161b0c3658a6194c22f127c1c33d032e0ea277cc86d1472339460d4e8b96c22fec1bf910d10d939163c58787042244f26abc75300cd32ce3a9878894c31ef43e38bf11dfa2e8a4acc95914c21a8444d85ad18be3a2c3e18cb31df237c2659c5ad0d42317c6594a618d4216b462f90d282df04640b78bb517fe29843658d3d178929865b0837120fa2ed41898a5d1d9634f45e2840d06ce43fc08e8b4682df0e740b78b2d02e22eda0b7c16f12b1274e16d8d6292b32a245848bb108c743f435286a708c505be189839d0b5a1a8444f889b059e05c403989591f1e05bc6008e4482e31a8444f889b059e16b462f8fb902e21fcc4038081035606d433785eb137b15b47bc49598d42227c1e88b0d20fe3894735816b1b3229841d441718d42227c44d82cf0b5a317c7dc8171036a0204640866f01a242020b8c2cf0b5a1a8462f85e70bd618d42a384ab010211b47c1416f859e0f4462f861f1f1e178c43a80e3036a151c1b78081067a39ac6ab4119a22a256408c8b7b16f22da45b78b6d0cea16640b78b71137a0c640b849bd96de2db4363912d115d05c652e8c27140217243a2847f224d05be18c86c7157e29ec83e86750b32297452d8a5f184e28044f289ff0b921d243a586570caa1c5424681710a9e26f208cc95902de2f7c5ab811917ba0dfc681911522562f245d58b570f862f5c1bf859913a53b263a6874f1825274e189886d147633b44f385c90e8a11fc5ed87f319863fa43c6411992b205bc5d58bc90b322d5c5ef81191d9243cc5eb8ce3167a03bc4e9897f19ee172c895c67322322f6a4e9c31313a529864cb8a60a1e72d5c879897f19ee2f6c88c86731c6e4352879c22f1d920c4c19f90eb81de43566718b3c9d930dbc1be88750c5a2cf24e9c33d07a2330c5ed446788fe17320b7c31312b2046488a816f15562bbc5958b6317fe2edc5ea85990cea119c5fe837f10da28ec6768d6713ce17243a2876b17d6274c7bb83d119862fe24e9c47f044a1e343f98bf88ed708bc8794467976e19d42cc8b6316562bbc555831308ce2fac6718b4906fa03bc6798e370ed608944e689d70d86272c4a3874510e218a45d2804f028204543c58c930b6a11ac30c476b8cea16641898cf31c6e089c11689cd19da26844e589fb0cae195438a816d02e211a42928c2488cf0c4c1178d7719c62d220b7c959023244543b5816f08ce1b1c5e987c3228126fe3448685185926961bf84bf862644da233c76b06fe119c4368a3b1472290c67289ff115e12fc3e18bcb22562f4a25fc8b3081e104486789e519da166433a839f21aa19542e485cb0e2e002c046852701e226fa233c76b06fe2ed44368a3919ca22bc23387c31759119e4068ec9176105be88a816f176a2f4c5fd86c720fa19d42cc8a5d184e38dc6718b4682df0c4c2f7911502de44cc36386d10d9e2ea45478ad3161e2f448758bcb229630444948925134a26b46718b3b06fa03bc8a4914d1aee38dc11689cd13a6275c4e589b712220cf41ea8e4310e218a45cb804f090e15f427587bf08ce12fa8a6c0ef06fa0c4c38886890d0a390c1e9822d068625dc4bf89cb19ee35e42e68deb08c212428a4c6d10d8e0c4c2cd859d22922b4c54788f9044e252c587831306fa03bc19f887112ee25fc3148ccf19ee35e45cb85d11bd6121c0f68c2d02ea0f4c7dd514b881e44ac4585149961e2b4c54787110b861a243428e652296453a732c227045a3992875c6c7062608bc87591491aee453a8a4d0eb0d8e1c448a7822f161e2b4c547837d01de43cc4a09148a1d71b1c189914d229e08bc1be80ef067e25fc67b85d1091643aa8a6c7110b8645348a7cce316754536117914b86fa0cfc4bf8d79229337ac875cd33172d431e67885d0873f19d42cc831306fa03bc71b89cd13ae26844888657073e0cf26bbc37d19e703bc6798e3682df297c4ff8a5b13ca29746138313073a431c5d98aa315ce2f442cc86750d8e280471b86570caa1d140b6817102de140c6bb8be717ea3b243f9889d11361f7c0dc82c105de1ae4152854504261e326bbc4690e9623e40098953138207bc38c85251aed431e52e90c70d8e2ea45878ad3151e25ec4a18c27062621c4439862d0c520dbc59d8b9701de0cfc19e8deb044e08b41ea87111c6e174488984871c85431e86390eb22832f2c8948bcea227166c2ce88f4a1d721c431490d18f8a2e5a863ca5d184e431c86885990cea38dc438862d168644a459f50d1975a44a45d850c794ba309c863836f06fa21d43168629166e2cd4634c5990cea31a2863c22f14b60c4c86389e70b321f1443886291725431e52e897b1eee0f4c1ea8313067e332c52f89ff14b6216c3a5874910e218b431490cf21a203bc86350d1a19e2c245448acb17622cdc5c990fd01ca19cc47e87150afa2472863cab721e51dae1898b6116a22d5436390eb16be431c457880d0ed62d647648b5c8ed71b1c459840f0822101c2cc8abb14ee2bdc8688e690ed543ae5aa86c716a219d42cc8abb14ee2bdc1898b5d21d627344d08ce51396195c32a88b3115e05c40b78469081e)) (q (ReplayFast.packedGroup 6 0x3c0c1d4868f22c62524721516786260f5c48f8925129e459c781888d0d1e1a447218cd1897e0ad46688976a2cf0c4c5288a4b12f6333c8b183a8a2cb2d5c18983d717ba0dfc3e18bd720d628ec51c8d491326339444683a711621f8c146880d0b8a1f6c5ed49718d0e3c0c5258ce511661b3c36888b107ae0c4c66783a705b60ea4528897b184e193c6aa8c4f12e22bdc55d891f1822253c0ba80f10682172c103915492e30dc445986d111620b6c4bd864f1eee12fc8b1822712e139ae36786d10d0e3c0c5288d6d1cd6430c5af4e6b8c9e39aa8b1c31312b20cf48b0c0e902e939ae3438f0314a225ec613831307ae3554735837f15ce2c8c608894b189e05d407883410b96089c8aa4c4f8b3a313a735c6871e0629446138d5514a627fc5258ce51ada25ec18983d710da3ddc4ac84bf067a2b9c591822701d239aa6acc6d91ab1457e2af85f4a2bb1b644fb8cc4a2a70dfc18983d7147635246b389931e0622344d28f7712b20cf429a822701d2390c4a4896b02ea0a3c1d64e6b82de120e3678e6a82df24942418c10823304640b78b7915fa29f46f9514d924a30444df914d22aa31fa8a6c0ed01ce120e721848311f11dae3a5874911f108b636590d282df04640b7822d17bd17163aa8bda845b2c5454a846317b505be08c816f0b8a2d845ff876b168e03bc1be8883154e2c9c575831322a60cf44bb897f199e339467b914d044e08b483e86d10d9e4574608840f074e0b6c458515d937e38dc8aac59b0b3a23e28a6c0ef06260df4327914d17f6454c19e897f1af225dc6728ccf11062c9c575840d07520e9c6cc88b31162072c16d8bc50d861b3c2d98c11129645546f5813f174604543148612a2ab072c0f6871102ea16746bb5153a2a608bc5f4822522a945663a2915788fe1e2a8aac55517ed454e1be80ef06260cfc4bf8cf712ee33943fd83d307aa220c5538b2715d6103445988b10da21b3c1b38365208a045c1298925182224a447e8e43137e120a8a6c0ef06fa220c5938aeb0626193c7938a3b1ace0cfc2069150a2970864152476b96c20dc43b5512d8b6618b4895476b8c9e2d843b58eb917f544ae4c28a5b06ce22cc692c1151a491dae5538b2711062bac09a876b12eb21b451d8d67097e256452189ff14723394441822722a244b4208840f115a0bea2e2c16f023217144418974a1971fcc79ac7550f1117162e289749d17165c5e34df993aa39f24bacb2d155a45046f687f917f1171674585c51bf20dfc4ba4e558c56132c30a4975964a2a948a08ded0ff22fd2450c48b0b9917166fc864f1d16455c2e287c322a645543b5c40d05a90e966618aa11be21f4444f42fb9e6a07bc86542d5862621b451d8d67067e03bc07484bf12b2332c52189ff1472339452083a5132622c445986d10d9e0b548958925182224544a889751c86252c4df81ef02ea1c741d7857d0416014417d827685ab0b5416d82df04ee0ebc0ba87c7129a245c02845c5881a455c8ac88b31162366436186cf0da22f0c2d98b25154a0c4c45085c512ee333c3b582af07a6310c1d4816b0cd51dae8a685c512fa25fc67b87c5174235e44bb8ccf0ff62f0c2d98b2315ce2a8c189864f0f722fbc265876b0c2218642e5862b022a216c2cd859d168a395489e82db05be083c8a5476b96462b9c07480ef21f117165918ae706260cfc07480ef0b8a261487c45c5a29a2c8c5738b25154a2a8c50685c50ed522865918ae715460c4c33986890d0a19ac0b588a112ee333c1d483af07a6456e16d8c2e914319cc7bb83d111421fb45fa5159a29a2c8c5738b25154a2a8c1898a5d14b622544bd876b0b8a0cfa8abc3130c9e00bc1178227045a45344368a3b1472290c6768d6719ca27fc4ac915322aa44b48a888ad0822103c8658f3503de03bc8958065198a1c543428e651242255e4f385cd08c2255a895c86d147633b4895515594ce2ac46f88adaa2a321b451c8ce511661b3c36888b11476359c4ac899319da089c017831322a2264c676822d044e08bc01783130d0a26fc73289211822279c40882db12ae11841d383390b99454e53780ab1be22c5a8a8d10d2296166c2e4914f88c2279a8a5c8ff11fa253c4948175229545365528b251be22f9a2e2c85b0b8a1df43f18deca2970b6c1d7514990da28ec6768c7f0ba2444c2468e42a27b24946088e43137e12342e8512d90da28ec6b389591472339467688af11621b44367840f225724944948c111c8626fc24188fd221b16740748c7e8907166c24185c8a1f30d9c82290f902453cd64a88953124a26fc735c0650e2937e674583711bf137ee270871a9bf33a2c8868df91bf61b2c79a913c9bf737ec4898e6b113e22cc1e88a5d12f63dda6fdce8b20fa0c4c52e897b1bf537e6112822f1bf2227444d83fd1226310c01c878f153137e68958df9228237c4896513da27a37ca886cc1b1d16443436586c30626296c4c9913d1be6244c586889f0b660f44335816b1cd60ea28a0c6a71bdd44f65468d331bed44de5468ce314e944ce59f8ce31779336e66d8e42a25b1fe45f2510d881a4432895ca990fe62a82886ce8b115e29744bd912b07a244347bb512b9d1622bc52e897b0626227c489910d1bf70cfc0778dfb1be6437453a5127a19e441438b510d94ba3b2c13990baa1e71d8c14c87da9d1729e457c8e8aa1a7) (ReplayFast.packedGroup 6 0x2cac5778aab1e0619cc3458f8f0bce17ac5e386390c6a11fc5a48ba501ca013c8b885a109661c3c25f892112e63ddc113831307520e9c8c7916c8afb340c2be89b59a023c0a2bec3d706260cf407184bf176e1f0c5f5839d20ea3e0c5958aab0ce61a2c52685eb123a26542528935075221b45d2916d0182290c0e381bf01ea35e40278142892725c44e38bb70b5a2d8c5f0864f062604641eb839d20ea358c5fe849314a2292c529897b1d96333c4ff8f77067a43fc5a48273231215f2139c68b04e515f6189897b16c63ddc11384bf16562aac7828921075a25cc16c4273976e21c431a8ba50afa1c7409b827306d1124e5db8b630b5a358c5fe864f07ae0e7483a8f032096223434587e3136a25f44bb897f136e26046bc84930fce2fe45f587550f121e1c55484a50fb62e948adc8151bd31efc5f94493976e2cac5778aab185a24744d390ff169221c46f48635174a013c8c6840922b6304425a91750bea1dd422f8492a31b07340e18142a2eb15ec25a84eaa2b707443648c10936b19cc5958aef15560c4c7bb84bf067a089c49080e312e63e3c2f385eb178e18e431a847f16922e94072804f22e2168425982d91e0a0eb4387c995136a27cc275870f0be93c160e4916c9ac7340478186731a060f5c5db87c317d60c4c19e80e30bd61294668c7c717490b6616c828e938f25c4327839d023241d44e38b57081a0dc44f7cb1315262b5c18983d713de2944525897b199e339419e83a9116222cc6b5819701823c140e58d6293df0c4c1eb8f03111a14d466886930336068c1d4833d12f62652349c693120a27ba4adcd0107ae1f0c5898a9306263c0c4468a4d132a256c0d189ed9a060cf24adc53506260f5c34989ed13e227bc4a4806d097e0ad44bb83ad02ea003400780cd0f7a256c4e549c792e2193c189811907ae0e7483a840d138e2d4457b8a7722b60dbc8ba88b314ba296c4bd8d4913263c0c825888d07520e9c34582b5123a24d44b0918d16be464c8cac373165d464e31c8874a31b0e048c65191803a288a8c6c2b5232203d41a082072319464600680c1068246363bb8232a2eb0dbc3658b53218235045af515b94ee2bdc18983d71f06456c4598a5d14b625ec6a489931eee0cf478183a9074e0ac410380c10d1624844828973129e463c0ba515b9f062aec57b831307ae1b44367915b14a2292c4bd8ccf19ca0cf41d483a7116203044e9515b8d962d4c36786d11f062aec53b8af707ae3c0c446868b225a21b469e8b5ea25b0c4c51d8a391ace264c6728f77074e22c415c915a938f0e7483a8371138d337e00e8a36938f44b42d6864f06260f5c7c1896b19be3e0c18983d71e0622343458cd1138e22cc52e8a5b14be25ec4c989ff19963ddc1d483a7044e433c697c9212321271e781867310d60c4c1eb86cb138e45d4585861f1f1e44ac0718c56938f271c6978ccaa2eb1b441eb888d19a23c0c3458f83062646144828007007e253c1b38175130a264c1d44f8386260f5c7c1496b8c9e0c4c1eb8cdf0c9e0c4c1eb8f03111a19cc3458cd122ea46344b55191a2da25cc8c7518da31a24345514cdf94a2292c4bd8ccf19ca3ddc25f833d07520e9c45888b3044e030416d86d119bd25ae4598a5d14b625ec4c98ccb1eee0ea41d38e43044e45b44b5918f811e0a3a8c6d181230a462e4368ae6a25b460c1b8831307ae44b47c1d04b14a2292c4bd8ccf1f0544b65838a870c9e0c4c1eb912d1166297452d897b1d9635244c983671e060ea40e3868b22d944b65658b07150e193c18986cb230a461c5d38d49225a2cda8c4d04b181a40fa8c3c6cf0da20c4c1eb918514a2292c4bd8ccf19ca0cf41d483a7116203944e951858d9e1b4418983d71e0622343458cd1185a24846088a1d230a22c452e8a5b12f6264c8b683a8a30b0c4c1eb82db074e1fa44ca897b158133461898cd0a1ef43dc07a5183960e2a1c3278bb306fe21b48c0c31307ae28ec51c8d491ace264c6728f0320960ea4459868b0da245b28a2c68b228945fe10382b1051d45ee616917b182145f61858852a2f71b3c24180650d16441438d4005805a00ac0028140a2f3143c2c95177894a1e3a8bac31307ae2c8c58387c30b5a2c5c4368a3b1ace0cf407185eb094a1f1c581516b932a3c0c345904b081e104418983d71eee12fc8b68227124245ac1d65173894a178a8b8cf77097e089c612516f893e178a8b6c313097e0cf448280c1129e05d28b4c00d002216a28b1cd03134925c608c897117c22d8c875c37121d545660e18716a1d71a1c7818a511ada25ec613831307ae0e7483a886d1eee0cf45608bfd044a03bc5f58b4919c62f1c2cb8e8722b2280266dc7450f1525c6189811907ae0e7483a840d12e22a4c5898b5722ca458c04790eb06fa2cf46718bbb0b2e1b6c66d88b2a1d70c4c1eb90eb1166297452d897b13e635244c9833d1e060ea407785c3038e2cf42fc8ce3177543ae18983d703961b6c1d48bbb132a25ec875833ca2c72d5c327916906e22c4c549831307ae3c148b188b09e0b0c4c1eb881105b62f6c5ec83a70eb626544cb897b14aa3ddc560888d044a3c145eb516996ae193c8b44cdb94ba296c5008d4913263c0c44683a70d1e1a4410682b519b545ae4b9828ea2d32b5c5498b1306e20c4c1eb91671ad6458e52e8a5b12f635244c98959097e))) (q (q (ReplayFast.packedGroup 6 0x22c6b39151067d194605980af015a1c740a2894313f90c86077837d06263c9c1398a3b148633b46b38d79199a0cfc113914d007e00f40a042fb910622cc207841106fe09cc190911d1476290c6b389ff199a0bec4748aea88d302cc0578b230e3a242c88e42d586fe220c4ba82d486430dfc4368c7b12b109ce1bf916282df23a45a34119873a046483a827316f62d2c0b78b69064211a486d865088d305bc5b48b4b073a2ddc3288a5b1a9211a4534432184e604641ce907516f605bc5b48b4b064240c486dca5d1d96436a8b6c28f075d45ae1ec888d056a0e9a875c411081e304286dd0db1a7a2dac206831906ee31aa86dd0ff166140c61398119073a41d45bd816f16d20c845b7907d0d9634f45b5454f8632436a190c27302320e7483a8b7b02de2da45a58b770642297452d8d6d1a92153c3399031166243561c1886ca0632ddc2d68b4b0f861f1c818454f96ee43545a5432184e62ddc08c839d20ea2dec0b78b6916de153c190907c875722cc2078411111e222c38a848307b214bc617432196960e0c4368a3b132635243278afb157e29ec36186d10d9e1b2c5b590eb0d161a3420688b122d630444a58c2d07b2223415a83a707560c840ba516b90222dcc3e38efd16cd43ae5a5838310da28ec6a490d5911611a63f18468a0632dc45b3863722e5153e5988b7702de2da42d68b6f20fa1b0c3658b6b0c42430418c840d10da28e43fd8367022a184a234c7c30f7a1f1c5b88b7321ae2d9a0b7cafb14f62dbc1ce868702de2db436385990ca2297452d8a5f1a9227944ff8a69111e195c32a82bb0a520f6c1d0806d1402270423485050a9e1c52328cb6d16de1b1c83e416f969605bc1bb903116ee2dbc3438afb14f62cc486a8a5d14b6297c61389f31a9227fc447888b07b20f6c6718b6b0d96165c32850d596de40c42068b3116ee36646718b6aa06343040b742038a6e164a0b7cb6f0d0e2bec55f8a7b1696080c5bb840d02de29445258d49184e3b2c6728d99116222cc6b58b6b0da216cc8188b3106320d9c85d912b208a045c1298629182224a48aa88fd16ce12042e450318b6618b418c912a82df2dbc5a5820316ee10343438afb157e29ec447888b07b20f6c86a816f1166297452f8c271d9627fc38b87150a5e390c18c8367217604dc12991130b952b1657e801b003e0074517416f96de2d2c1018b7721aa1a1c44783db07b2222c2068afb157e29ec36886cf06322b144588a5d184e3b2c1b390bb022e094c12a816e958b2dbc3658b6b0b661b3c36887e315f62afc53d880d2062304461687e516e22dd43aa8ac510d140c64069030a1ab2cc4343888f07b60f64445840d15f629ec6718b6b0d96165c6cc8a5d14be309c4f989ff0ca33a1c2fc87170a6624144aa81c103dd080e5b7868715f62afc4368a3b1472290c6768d4919ca27fc447888b09060f441ec83db0fc6080c6cc88b111662dac40686d10ca240c64088b7316ea1d6c3ec88491b7a363c8bc4651812a28943de881284071f8c3438afb157e29ec1ce84070822103c6088c2d0fca14bc2998b7116ea1c742e4875503d24554229820306160c1415287db102a17163de8b7284e7046413985c516c60dc45b18651176e42847818a511ada27cc5ea886d17fa45ac87f8b491a7a3c2c5e34651a1d62f822e2c273073a046483a865106e21712782cd491e0526de34390308b8b09cc08c839d20ea1714328cb5716aa10344b845c584e60c4c08c83d7073a41d44db8bc9081a17144bb8911199e339452a83a91166194478145c5881a17147828bab06260f5c1ce90751eee0cf4560822501c62f5c86a8a4b19ca22cc8b5cd3d217943565e48313073a41d45348f030fc619cc7c790bd177622cc2cf8a5d14021d143c44f0597920c4c1eb839d20ea19f47818a51149625ec672833d116603bc86a90bc8b8b2f241ce907517ba1f0c5eb916b1496339445888b30f7a1f1c40685c51e0a42f28b5c3d706263c0c4369167947628e44c98ce5075219444594f059732363c5ec4d2f97920e745ee87c317ae34bc782891114aa29a43f187bd0f8e2f645cc90d78ea63692782c3d717ba1f0c5eb8bc91a5e3ddc11287bd0f8e2f645cc84a51be934be5d5867d1e0629446b6906a936f09cc1ce811920ea10347c18971151e2b4c587918110da2f444db89771222339452a9185116526de4b88b0f15a62a3c7c189b706260f5c1ce8f77097e089c87f8b3b230e22cc52d8d49132629a478183a9074e14d46974de3a19e120c38b819d924a067486b4a4da31203945264aaf8b5617a2526c6c709061c546088c2d11f214942d28654938f2f446808b0f151e340c526916a936f0c4c1eb840d12e22a3c5698b0f17521a1c7818a4b199e33941d388b1116635ac16d86d122cd25c633c86c71e0633d4459470f8d0e3c0c5288a4b1ada33944368de3116515f628289c100da2abc00944938ab611a46094273938e2d8c1b88971138e2edc2d68b6316562aac5f0864f062604641eb839d20ea124c7c1827312ee24443fd8ccf14aa0ea41d38f03111a0ad43458905129e0d9c0e3c1c7018e05d2139cbb70afa2ff41ce90751f062cac555831307ae3ddc25f833d044e1c3c5288a4b14a63b2c66789ff07520e9c4db82731a5d26de06080f5126225241b381c702e91c3e1eb8313067a038c1ce90751f06) (ReplayFast.packedGroup 6 0x3bc0a051c191e243fa8dfc74d140146f629a8a1d924228728ddcf3517e946e652589a10ca929564cb8a54a36f33dc50251b583fe1cf28d9c59716a146be8d78c10a36316b434b85e6914303bc45046dd925e1b728d7c76b139546b6239856b09a946ae358889ea35323c48d0c63b10e143f687e86b12341469623f80e30b99341e05b80bb0fa21cfa403c8071a0d46668cc8bcf154237c28ccd1990eaa1fcc01b80390f19467e8d2919ea34f00d401c8a890d5617b28d2c0b70176037c3a151a38b56179a8d0d0fd20b20ff47d5519f816e02ec3a0519d808600fc2fd519b80da27228ccccc307fe29628cbc7531b1d463e0fb84529e8f03bc7a3518d8c5e1a5c2d691729833188c60c49b5823223bc4da51898d1a0f6c447518793fa3a048a28e42a30727cc61390d3026e39f2861c47f1d0d26d68c1832116f62dbc5a58b77081a430c3658b6b136a2ddc5a587c30f7a2dc45b990c10ea6363c4068cf9208d430e2068883116629746b690c316ed289e15c888c85ab289c40940bf86320d9c87c859d017e031c16a8c7ea30b095c85d5183864204644748b78a30321b451c917999ca1d428bac46d0a7212aa8b8c66b14d217aa4dac7c716cd0c8608c808b136a0c826b1cef10e3108f63ac823d0f1126d65b189b511de2ff24dac37f136a2f841bf89c7176e42842d68d62922f245c48e516d88fe45962cc85c88643022c1908bfea2c712cc8355153894a45462d5861d0bc5453631085e6841b08341474c0d981a3c0a718c37d1c6144b6606833ca1b716ac2d690bca18b12942f4506b8b4217d2818cf031de21c527c1c921045e287650e87e89cd70e5c7ff4d2f822a434a658c5970be929364d089f88117022c477811893df18e44b5c39710ed256e3618e248e2318d48b9470f8ad6146a113ccb10cd1022e045895b16be0dc411344bf8fd61e1a113cbdd07ae220c1898227081a2ecc38786871e06292c6678ce507520e9c4588e6b1165089e5918ae715462f745af83d711060c4c3888bd1216e1b1c4b88f030822103c5288a4b14a625ec4d08ce513fe326c19e84bf044e29346f1495b8116220c4b58a9316262d5c1bf8d2f0c9e256c5d5906b22ca1044207915292b716fc1bf88830c9e27bc208895a9cd70b6c735496ba18233e4045896b157629dc57b8883081a22cc6b586d110da220c7c183d714763524781888d0d1644b24b5c08b138e220c4b5840d12e2460c5d449c78d0e26d24b5c08b11061d443638711138e21b45478b0f23011c46441840d1f0616fc441840d12d519463c6846995521f7a0b6c67b02d9022e0458a5d1ada0c845b0911d17f509ce2068c6a8117022c3888bdf16ae2f743a886c3206209cc85e90c5229909ce59e8b5717be193c13986210f8e11a2139c5ad0d862f7c350866b02d62d5c1bf8b1315ae220c1898bbb0db61b64139911d147628e44c987fb0ca140c63618bdd206242f486d914d8f7a2f6286dcbdd218b3bf46bd503b8ec621a2818c13517ba16b4350866b14d217ac3e18bd7094a35ee3e38b9882db05b432b471191061c4483e4ccd83be0382658c1df0cdd30060f7891f12a929a60d480d102152986658886c8e230464388903093a706a42f549bf8c3a184a388c6cb0d86022c1908a6116c111a6361888306fe1ef42068469217a2e5c77e8bcc88d30c4c1ce85ad0d4211a462f8e250cd2178c2f3897702d614e40d48ccf075230041e880711b3e228a234c5ad0d42317c2f185e71c4a19a407181a901a2062c2368539067a029404b83d10a361fe4451439f862626fa045c08b17be0c86474811885f70c4c19e83a9074e03a40e589d281170464045846905f623a45b042fb85f61c4444188b3073e29a45e886890d0a0c8217dc7112062447417d8cb1948627fc86744698d8e23a45e9408b823211a4045875092af1fcc451432181de0df444188b3081e10441898f2704e628ec5218ced1ace27fc666833f219e08bc1138321124202346628e6512ad26fe1ea903a8ea3220c83e408b8ce60c4c36186cb01162d7c5a88b530b6619ac0b58abb14ee2bdc36786d11106103445882d5218a265216ac3af07520acc16d89bf1821022e16a808b0e2323a45da408b86fa1c44077808b015a2c8c0a28d7b2239022e327808a85ab1b2c36786d10d8619cc441831305aa2c1c5658bb3174e0dfc139911d0b6628ec51c866b13261fec0b58651881a306c85d9045075e094c65842d58c9e0b544748b2688d3220c08c907d06261b4436786cb08d22bdc53b8abb16be2d44860886d081a306c8868a3b147233b46b387fb21f242ec82280ef1c6e304419f820522a911a636786d10c9e220c189846906fa19445838acb17663c9c139840d183628ec51c8d6713261fec48583672176411408b82531822252c4b6817522d919461be864f01de1944045d0310d9e1b44190840f011511a636586cf0da2220c1898469160e2b2c5d9837f081a306c4368a3b1472359c3fd90f906ce42ec822800d001e02fc065825718220cfc4f3822f0ea111a6234864f05ab40c4189911d14721fec20682d5007e01041b642d586fe447451d8d67199a0b52534c8831166103c2088a69206323a45fd4e49844e0cfa534c37d01de19444418f270642290c4ff848292eb1fcc3c6490b86260f54724408b81de0df436786d111060c4c79383211476)) (q (ReplayFast.packedGroup 6 0x70c617524f8ce6006400b80150c361a5c5468a090b3e1952926c8671f2a006400b80151166492e925861b0d2e2a343698a08a497219401c80370f1a2a644338f950032005c00a815d146e2a5436580270c3a1f045424af188362bc2550c7eb15414916019803707613e9600c8017002a057451b8865006600dc7d28a990f864912924c1e503be0f2a923c40706cd49161d88a78a487006400b801502ba28dc187811d06f63c720aec8ef02b949063128d7d91e235f291ec7a924771ebc41082669bef1d243a588f482bb057443888730c5237dc1ca8a789ccb29bc5338029067e2564732522fa45e2272915c89d207b1fb45504e73873221d271dc8c30dfe1bf420e80a8941f18b44b543b1861a0a2a0aec30f0032005c00a8a8d02ba0ec471d8a890b2e40f4517922b145a03bc7398a9911da21c4439863b150a122c2e689d712220e54507833ea457057431f887111da057281ec15d1d0b23b469b4e3b90ce18c47ca43b1802a005c00c815d076229f44788d7d0c7e28b41bb8e7f14f10ec61b7815d06e629d431f8876871f18fc43843458b2e03bc7428e9c82bb057400a8017003248ec72f8a4682bb2a341a28aad152a005400b80192476291c81e83b1061e219c432815d0d423e5431a8639141228b4440859f1f4a0e2c54c8a2f1d3a276c4f189e71f021d1c54e8a33071e12c426a88290f560944813438f86de0c3c43287af04a2393a0aec8e1152a2a2481e86730032005c00a815d145a0e3c1c5832c941f08bc51148bf93ce0e464ed8e9c871f006400b8015064623445174345951a2a5400a8017003240f41d88673068a0c8c517838f07222a24468839714e90e461c7836f151a0ec400a8017003248ec5238a0f119a2a5481e830f10ce21943508f950c6a18e45048a85145a167c7d2811d1d3a2a644f18f8106d20d9c1288407118615d426a87af24790e3e00a8017003248ec71d8a46868b005400b80192476291c46683451186207400a8017003248ec5238a8d0762283c54a903d061e219c03a807914560e4437d8a090d72167c7ca86350c722a145168e3313c63e045788e3b023a0dbc1c7836904ae288a1c8c019002a005c91d8a47141e23341a288c30aea02a44178aa0868b2a3400a8017003248ec5238a0f119a2a5481e830f00ee101c0f288bf0e062bc41a28391245628b41b7922c917f22fc432801721222a82507ca0f247f205c550503d8032005c00a86c30d961b14556903d141148ee1d88a95151a01d403c88870d7a48ec36186cb155a40f646a903c9ed7106c7b5523b876201d403c88870d7a219c3608f950c6a006400a80170c7228b45428e73153248ec91ec7b7145548ee00c8017002a48ec40a8a32a4772a34433886500ea006400b80150f561ea412884b109aa02942b8856b0ce2062c1919027145d48d61708c2ea07b219c00c80791912341446288251046146c05481dd0ce13096246848518490576438815302ba48ca739c8651f490ec647783b11a6e29f2697c9cb14950ec654a886718be2a2400a8017003248d4523923b07a21a1c546832f065a0ee41d88d2f155a231473986c3072e23445164d2f8d0e21ec365888f11a2294453a89f31a5e40f2739c86718be2a2454680350066006403c8015118a230c36190150aea234453a815f03ea02a4381882f1ce548ee3438a8d006a00cc00c8017002a48f4517832d24762ab420d88c511861b0c80a857511a229d41cb815f089e07d417480a8a47b0e2c566523b951a1b2c3438017002a0cbc19688d114ea0e5c81e813303aa1064228503d8d9621ec343859714de299c01a803300520e5c43a815f0c8207a4542871713fa27ec4fc8c2713e6352467285c90bea223c445904b1b32410c24384b5057640f291ac8e5246948e633a81e90e2d48de2b6866ea46b48bc44f5233806a00cc00c8017002a05840af8641073248c66fb8a22868b2bc41a28e3aa45f005c00a83fb07d60cb2916ca710032005c00a811d06ce26244f08e9d21a6167c524817114110e461c883fb24572b3444f89131885468e30d91a28feb1fdc3fa8080a453095c3a68369023e23f2913c10706a5489603e807b1015488e23a856509b9488625c84bb1825487e2008403010134c644e889b0f1206e4698521d8b3243ea90dc7eb109148662cb80ef13aa173290bc59109fd485623584dca4271b2485352118f722d8a907c1ad079948361b38c5798ae2612905c3c905820f3a904c85d0675481e12287f70fea0d441aa81b5010122f645e8b84a40b2c5400e801b147d308e1158c229e7f1d6c79f520387ba1f9c44652018e960c544f351f1808630b48f851ff8ff6272c1b383650e9a045c08d8c14a3fb0f5c33e833d19e2172a8fdc3891b6947e646c8ce2a3ef237c82751f583b604b28f9c75d0ebe28ca8f8c55d03a230428f7c36705ba0da2259c5a1096617ea8f6c0e5062e0cf2618c5e70bd206e461851eb80aa13f2847c865211d45462509150a3d3007400f8046a3cf07fc0b451e58daa33128f1c8150f55478601a80390bd9477e18582489b9f16246e751dd8c2a15c46d451db894e1e1a8ecc7fd1135475e3698bbca3ab163c3a151d38616114a8e8c5990cad473e067810aa39b0c2c4274c7b81de3c9c63d833ca39712f42fd5161868245841d651c9841208ca8e3c5970bf2471674b886ca387) (q (ReplayFast.packedGroup 6 0xf4c19f89590032005c00a8597004e18a45428205130a33b42e884871cca174a102c59d0b360c645378a6700520d9c1b28205222623fc4818e43129e25cc24381c70ba2273466783af05ae45fa034c8e5002e005400c8a091106103418c815d12ee25fc3fd8ccf19ee0d9c1b2811d022e009c31485b3150a21a43a289cb00d20f4444f86730ba2122c1d28a9880d3166c4418a6700520ea41d3820b05ae23fc481894f12e6071c034828e8b7b005c00a801924be28bc4728a81081a0c642de8321130e189431f8c5f151a28b4504811d01de39e41b383d118ad317e540840d0632006400b80150c4a18fc5468a2d0da648b23ccc3970f310c8600c8017002a292431891a685f72a04054832105f629f462f92591549317e05482fb14fa2ab483c8883081a0c645378a6710da28ec51c8d49132633943fd904720fa35ac1b38365208a073c04a897311060c64206916b02ba00d400c8017002a00dc1aa8357070e0f4451183a704a60a3a17dc70d155a006400b80150b7a317c51b83d71106103418c8a6f14ce00a468d886d147628e46a48d6713263394781916b208e41f46b59167073e14d417d869298bf16f41eb8aad081a0c6400c8017002a329431286310c7e2a345448a2d023a03bc9064799806a00cc8f345bd806a00cc1b7837306ea29d4552863f23cd0c860548aad1502220c206831914de299c00c8017002a2a542de8a2f12e20f5c1908a090f323c0c70f8a51149625ec7658ce5199e410c6cc8d6b07520e9c01382db1822252c62f8aa5072a3b7c1b9894514e93b7e19e8367032e071a62fd07918bd1e6600c8017002a1a1c81e85ad149116f60548aad1502220c206831902ba29bc53380350032005c0148015006e49641aa8357146e0dbc1e8886d147628e46a4899319ca1fec447918922d60e9c8218d6b06ca1a2c72182d7124902a60ae8077006a006400b8015006e48fc93985bd148e1e6420d841d083e0a940548edf14fa0d5421383569dbf005400c80170df2282437e8a8d0b3e1bbc568856d150221fc18c83d7146642443ee87450fc6280476f4e3b86ea271a3ccc8dd247e230a2dec5bd20f22a94469925d0ba7348c53c45bda47e49cc71d8a8d002a405446986c30032005c92f8a2f06221e642ca88c3080e107420f80a90df216f42e98a2d18cb04746328e9c8ba700d40198eeb113e174c0b2843102c13bae01a80330856109c0af4e3b91a638ea3ccc8d324e648fc7758017002a006492f8a2f0622234c361815d10d2230c3a2841b083a107c54080a90dfa15c437c8a8d141222142cf88611d7e3e041b282510f321ec454e5273a47e3db2932c59924c9317e3868d0118bd45663669158a4e304842fc4c5f952a006400b8015138e3c0c524867315a216b462f526f8ff60da2936c90513360f82935ca79061a0a12934cdf51539499e37888c4a4cb03bc8fe525982ba00d401b9258a4c723744625261939628e292fc15d006a00dc1fd8356a0f305741b7837520f149760ae836f06e241e683c8a7ca4b30e2c1aa524f87ca0f1a820c88308224102926c38118f5492e01a803303fe18f40b0452d8a5614b47435243834a068473e51498c56184a7d2c26306020bda578c6e511892b361eb8d1a82bb006400b801515e205744748a4682bb2bc40ae88f3152905760ae924d06de3e920aed14924862ab443d830f14de299c0148a3b1472290c6b68d4919ca1fec4ff888f1116493c1e882bb15321f94241924b0da2057454083d7231229f4616912118222b34458836f208905769218aad229235b451c8ce5148627fc43d8a3b1a92222c44782bb249e2a643f2924b0da2120c3fd8019002e00540ae8a37061e29bc5338029064628bc1ba904b24af30b4608925188264114458524b90f6120c45788b310f629bc5338029115a0b8474092510e2d490e46e8af0a45f0a843ed514990ce40f600c8017002a19cc3438c5f14912bc67d2903d155a48fc00c8017002a230446181e5080e2bc420e8389015228b437e9243151940f67d2836f0032005c00a815d146e0c3c433886514de299c01c8029006e492c9178c5f151240f4523886d147628e46768d491ace49643c68a9924ba29e41c38393145e28b490180ef207e0cfc92b822b0d1e452292eca990032005c00a815d0f8628da92dcd490ede222a92cd25915422a6292cc019002e00540ae8a37148e0dbc3f18d1b10da28ec6a4888b034a1a3c51c8d6719da0c3c92b87c31445495e1b78a6f14ce006400b8029002a0e1c1c98a2f145a480c0778e43067e08ac88989cb0ee617322e3c5c7067d40f6917903d113548be917924b8032005c00a887b110628cc5238a1b0fda4062917c6730032005c00a8fa506de0c3c9268a3b147235249258a89249e2a649178a47111628cc3b78597004e006400b801502ba28dc43287b50f822a745189255902a363a3b7cced13ce1dbc2e45253867e1dec2e8524f90ca00e400c8017002a00dc3c687e30ffa222c523524d8032005c00a815d10da28da925c019002e00549258a47245f40f4917524b99ca219c7ca86730032005c00a815d146e3e941b78865007200dc4368a3b148635b46a489ff1116223c3f182bb0f1a2a643f28a33249a493c92588aea49f268467288671f2a19cc4328a6f14ce00a440688ad05c21f64281924f152a1c5c2418e8124a3) (ReplayFast.packedGroup 6 0x29f62bc904c94cf0f7c07583428db31b646624a2f8b3e1b4c2fc49d58b1221224c3c85f1c6d25fe44086d3116525d62cf86c50bf1255646c88728f331a1c74345d38b2e17ea0e2c6690aea1f620e1c1c3038a22ca2a9c75512e9139638e85530afd124e0f48e3e874b19f443e888e8643166433e85ca82e3098c3d8415d8c422aba054c961046501e615087e080eb0a8421083ce80d31b6425a85f4806f121447e4035916635ac36e4029919e231200cc0ef0b2e486419e897712fe26046bc84e4802f03bc4ea8e38802b006400b8015006e02a455680690ba62a948028a2f0052291c1f588e5113e19cc01a83211cf21e645048a2d0072009c31289868073166471c86d31d2900d60348015002e00640148a470ba62a9447280a9155a21c454a88e5002e005400c8035004e18a44aa403587d6239444f8673002e005400c8037200a28bc1d286cb0622057400c8017002a0dcc08e8a671492124c50488810b3e17e44ed89e31f020d9c4f281708053005c00a80190ba62a940148a49002e005400c888714ea00d431a8a7d246100d603a8039006a01e42f491e10b5a1af253ac631194900a62e98aa5005229d454a4a798282396c1b44a7591e2468400c8017002a2556691923080ef095c019c4b7204d00a600b8015003200dc03485d3154a40145178029145a03bc4aa8a990b7e221c0548aad00ea00e401980790e1a1a1c3608a67004e29d403b8a310c521e3c280884310e129d60548aad02ba006400b8079002a1b0c3638a090b6619a42c0866b0a3647d42b5861880ef1a1c00b8015003221ec0ae8a7519ca22bc459880d080e01dc4fe8c270b9616542c08a3280ef137c2df8077003200dc38a857911de2144649887308760c148074a758d0e00e401b8a4b1fea222a533c6cb11a100a64aa8a99002e005400c803700d2174c5529005145e02a4556887b0622299c01481350f322a543438a750c5a2a342cb86cb2206410c6cc841314f227344fc8de30b9529e601c803719b6272a53ac5d312d62a924aac5d3154a255453a83971cd62a143e2924514f11e6631f879894df23bc43c4955802e005400c803700d2174c5529005145e02a45568a89153a29f451189550fc628cc40a875b15021f6a4aac31106e603bc117833f12ee1fec538897b14a225fc6bc8ce510f629bc533802915a2480c550888b04aa0f7c343868f120a30b44aa8c1103e2408c6b54ad18032005c00a897712f61fec52883691116045408e86870cfa009c54a8a090c4a3612550d12d11192a263dc8a7914fb0e5492245d380d2057401a80370ba629f41f2835695030a8440a895984ce1eaa2e9c019002e00542e98a230f862a6401c80370f7a49a2481c8e91139179620a8367039e22ca2e9c0a9155a174c4ac80690bca2a1443d830d12061f0454c490386ea21b451c87fb0622057403b8033002e00dc48187eb050a1f8c1288d1b06ca0f4420383c705d60a9a538c41502360d9a535c86d1d2e17ea4cdcd9b06d117963398375062200e401a80330032005c00a8037061a4914142839304a228b44368a390ff60da408e802713362a5456886870b66292430e85e4933700e401985910c4614024acc5d301522ab401c80330032005c00a8037061a266c54a8959146216441428fcd09f60bcc3d3826c933721ec1ba831114de299c014886d147628e45218d4919ca1fec4ff888f1116412c821848307ba1f8c4818a990fca495a4acc7c115322a84481c039006e1e3a2e9c0690032005c00a8a4707d623a491545bd940a218467b89110b9a1de419f4493807200d435082fb8b5a17aa102c6c7110222cc0b8c657080e05ac1e4411987c624144cd40bf91d23732034c0a915020bec034811914ea2ab400c8017002a28dc523925f145e0dd40b880bf152a345c0ff8017002a006492f8a2f06ea103418c803500660d9c08a815f24960e4c91840bf910610345378a67005221b451d8a39132633943fd8d99208222c46b580be82e3005c00a801924be28bc1ba8aad1106103418c8035006629240b88a9501160e4c68b8367022a0594310886d14d62a320b8c0150032005c5248633234d04665568015002e00645238a3706f6103418c8039006e345c1b2811915321ff43c74119806600dc12887c324d501a600a801700320bec5238a8101522ab4472925f145e16f454a806902320dcc102802702e2292430f85ab1f2905c61b986c71106103418c8a6f14ce00a433a85991c6e33cc4e68ce50ff626844e588b706ce195410490450236045c2494119802a005c00c82fb148e23941d24069802a005c00c82fb148e497c51788e500d20dc42e94069802a005c00c82fb148e23940548aad0b7a29c450481711512497c5178a81023201a407783a59d7229d216bc7471d7d046600b801500320bec523925f11ca02a455685bd150221d41ca8118840b2a0420683190d9648b2034c8e5002e005400c925f145e0c64556806914ea44dc3208597150a08144c28ced1ace172c6b4833c840b2ab454a839711ca497c441840d063200cc01b836706ca04541289233040a11041408118840b165c36588e5113e19cc73e89cd1302272c71985f50e8a302454e406991ca005c00a801924be28bc5048883081a0c640ae8069067a0f4444f8673040a38dc4e687fb13960d9c3a2811d1fb6009a102c319067a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc7528afd0fa22c3438f8b29156202ec05b80ab0132025c536809b253a188c39d86c30dd61b845968fbd0cfa16644368c7f147628e40768ced1a92279467285c9074a222c8e88655115e22cc2939234a53b2bd42df8ea515fa3b445828b0d253e4a8404b809901363ef42df929c9ecb38bc335886906463d92950c71f1652166433e8e2f10da28ec6768c74a53f1c7c5948ab10156026404b8a6d01361b0c37586e1165a4a7c7de4d078fa22c3438f8b29156202ec05b80ab0132025c536809b233e1cfc68386230d861b845968b051f7a21ec94fc67d0b3221b463f8a3b147203b46768d4913ca33942e483a51116474432a88af1166121c91ac2bb0392156c91a4ea587a23b443e88b0d0e3e2ca42df80bb016e026404b809b1d4a21b451d8d49074a3ef4370873b0c464a7658685b30fa238bc0398b210cd2145c2548786a5373b7457c4c0f981e21b206ec0dd1eca39861948a0695fb2bd41b7838107062bf457c82451cc14a664ab8b208e3f239c38f52978a2e19a294ac6230f822c126d6c46f10d11c7e38f889b0d36197a63dc38118f603bc6d6529391d233ea945c47709b949de350865ea33702ec05a84a509f541ae0c483cc984702e405a809904da0de41ba8af918462bf2089c15b02253aa67388b2c9c5f2c847178b250eb61d547544edba33615fa4e2c9c50afd3ad604c809701361a1c33e8b150dca3ef2717ce2f2515394636186c524ed38be3b38dab00e6394431a8b05251a1edc7178b1c9ca31d9c6d580bb016a01cc9488e2f163a1edc58286291d6938be3b38dab017202d43ad875f1ca21e943d18e2f15f241ac43782889ca302ec05c807100e63b6c7284eb59d6a11dc27d529188e212b2947c1890cdd4a3623884aa9c7b02e405b8e3ca5172c843aa8b18a51311c472d506b80e239fc127906aa50f18948cf4d07961a1bac683528593ce4a0e4c28c6aa503115420d8404a217167c885897ea4ff40441334c3581b630d2724c3151c9149f62d7916ea4f709443d74dbb88fe36ec44549d193a22c1493d8b1d1e7b1f04757ccd91631274693d8eaf13a249f458c85ef017602d403984ff0a0212c423584ad1e7a21b451d8a391ace26042fa85fd10be045493f90a715e949fe05b80b50132025c04d816102ce038c0838ac5067e08bc1c98af8a4fb02ec05b86c30d961cec58a4f3d816e02d404b836f06f62bd40b38169019e04ca757c0bb016e02d466384ff0a022c24258847f0b2e3abc4ed89e119da290c2e6886d01c60dbc1bd8f3c9d5f165c05d80b7016a17d42fd86c30d96045458a873b0ce617246768a3b1d5e21b293dc5ef0f2202ec05a809b0f7649ac58252799c4a3ef293bc6691f7949d608385e6a4e70984142526b89fe485428048ab861a212a2f8c85f0be11b7e45586dea15f352467688570d0e172462780f1215e224a934c0230219497e15187dea4970d541a881b524954976191835124b30fb41f78080a4af0c943ac835506a21e243c581b50a8e492e1678080a48b1b2c45785f50abe12f291fc9eb14bd48ce2d59232a46f1d643c652338c3e178a918c549037202026ffc5a51bfd48b64f288810caa4744459855b039203040cb82e1123e24a4608894f11fa1dac0b9831f13cd488e91186b11ece367c915c3f31139488e44f889b07ea367a201c7f90806227a90fc5910c5e1ce2906c2630f55481e477920708a207cc040520791de0c2c2275145a28a1c5438b857b033e30ba8f4c6ff23cf107c46251e191a6469e4199185883a230a89bc8e9061a214a87ec3270eb60c945648323211e11cc3d450b18b2223cc3a150af857230242998a1ca137103460d8db786ca20346db50958b5a48dc712509395ea007400f801b14590b5e18882d6a123140491184fca11703540875079a0ee0d941b38257023a2d0283bcbbf230a2e0274bc35501aa3a5a835c0b9016a0a12546c2311519416e22d906aa0b31f8c3ed8b20802b005490f504d802a47a2403c015100d1fd600a87f4a07b005482c495d802a2572811c015240d34c600a8d30986300546184463802a118a6f6c0151bd93ee600a8fb8a02b005484d4809802a20227fac01521293f0600a90ae813f005404f4faf802a41da7d6c0152125027600a809c808f005402340a1802a0282024c01500913eae00a908a809700540254ac9802a2b227d3c0152161360e00a8d829abb00546ae4f95802a3eb26bfc0151afd3d9e00a8faa9dd700547e04edf802a416a74bc0151f4d388e00a8e229c1300547044d9f802a367a6a8c0151aa137c600a8df094b3005452c4cfd802a33f26f9c0151be5310e00a8c42992b005464a4081802a020261dc01518751fe600a87f8988b00546224e89817602dc74440df90ce19bc06f86709d2b11cc38680df012e026c43384d10e0619bc7b283c3191a2c82732c1b9035a0f2a72dc5470955378e44086d3115d373631b81609b3714e428c4d69857e0a9266dc3fb0366227a4ecc11d13b1317e0d78452840306cc1004c23870e3d9a557c015155d082e105825c981b1b2c38a4c09891a121461147ad8eb620543d64ad18b2213ea2aec5fb0aba17e2249c5f9092604fa557c8eb21f92ab61158315067d2a9608e813e953b303464d4a998eb620ac9174a95904e230a546d20307ba3eba544c8390e7d2a1625b859f0d8a17d2540c4d70c31) (ReplayFast.packedGroup 6 0x2c2473a836706d2101c206825116020a141278a4f1e630ca41e34e75822a04746648b0c9c8f416457a819d164a1f0458287b5163a1f0c57c915914721fec71780b9016a089473a828504a2391c08e8b0d1e62363a558c4e3162a21ec8258381156202ac5368f1b0d1630b41888a711822411494a51598136026404b8ea1158a06745928f2715ea4166750819d164a1d9c03887c315f20e4c9538e749d43067459280b7016a41645848ea1147624244368b0506de0dec57a81070c6e05a2750cb2120b22c2404b809901363a8459484e3162a456433c8fbd0b5a06745928e2f0f6a2c7440a90fd10d145666a48ea116523c6c0ce8b250f6a4a1a82ccea11652067459284e3162a1a1c82c8a5b1a921ed49438f1aa0b3067459284e3162a3a84594868700e601bc2df86c1016e45641f290591b221f0c57c5059833a2c942718b1510f638bc04c80970136101c8238d991166203458686c30d8e3ef42d9866b0782460c71790591e3545667508b2909c62c540ce8b251602410443d8687114e38bc05c80b70132025c60d8d7520fa10944068b0d0d9e45641b7844d07a2223c8c1ca511ada24243da8b051b1e2c728acc40d0632138c58a8687033a2c9443d8ab1015629b44368a3b147235244c987fb1e3646248b590450fca30ba750c7671d424a4a0cec8ef033a2c1469187c515f125e618889789ea7008c0854f3399c604b20cec19d16123b5e31a8daa833b138c58a8ab101564ab458e8f33165221ec7a986871e3629445258a53112a309c67289ff25622c1476b8b0d0d9636647388e7d0e2e120c8ac82e123060672958c0b9016a122c2e4885b0efa08943e28af9072a0a2a799d2ad1e662c72956c099012e4ab459488e5114e02e405b92b308aa115c1f58424a55b4ab42718b150d0e23bc95892b3872a1ee457c52b190f602e405b845508ae101c1e892af9dee22c2956c0bb017220344778850a5571a1c78d4ef19de23c6a812c6cb0b2e1a1c2fa90251e354aa629a852f0e394a9e8cf824ea54b16b47de52a389c626d2950c5bb0b72281a8cfc0b9016a0a2c10882889fa30a2c1448211049d3dee23984d69dcf034c4344ed1864621a2753c6c319f222ba716c59f0da638ca38fc1891c49138e47984e28dbf00840c544e38dbe138c584871f165202ec05c80b7233e1cfc318862f0d862c945828e2d0dca2cb443d8909147628e46a48ce5115e22cc4068407109e114c3f18fd09c5b138c584919f0c362c343188b250c662bd405d80b70dbe1cfc3618099012e026c7de859f1d4d1b7e2718b090d2e197a271c4e30dbe02ec05b8099012e026c2cb8599161a1f447de86270dc21cea271c6df1da218fc31e8b25160a242451d8ced09c619cc7164e89916607360e685f89c5b1c7c59486df1da218fc592863d160a3a245968909147226046728627161a21ec2df80bb017202dc4798f070d8622cc7198407163a114c22a8e2d07a20dbc68d4909817202d404c8097013621b43e087c706de2c6457c828b048a1c9e1ba8ac489c73a2459686df1da218fc592863d160a189c586871f165202ec05c80b7016a026404b809b00e639f42e480e309162c6427189090da63ef44798f7b0e4e21b2484c5c909c61b7c768863d160a122c58c8627161a39f40718e89165a1b7c31f8b250c7a189c38f8b290b7e02ec05c80b7016a026404b809b00e623cc7738f0710da197c393c36f10a611540af87eb084a3c6409944e39d122cb436f8ed10c7a2c143138b0d0e3e2ca443d80bb01721b0c39384e310a617d43f1890913b53b9e43d80b9016e28ec51c8d4919ca223c71a88b29da323cc8cf4eb58d22223a758c68f090e172274fc0b7016a01bc0b48167019e0442744c8db1dcd395e32a888b1c37140c3f187d89a0f3b4458c46df95ea1b7c6838e931649341e70d8b2d11e6467c683859715ea1c7c59480bb016e026404b809b122618ec39f8e89160a1b0c75a8fbd072221f42cb8e2f19da35242e4888b08fe122c3f18e9e8dbf23cc05d80b71d621b0c39f89130e3e2ca44798a3b1a923ac436180bb016e1cfc339865f1a0e165c6768af50b9228e44c0811d0bf6116c2e580ed0c9e1fec8cf85ef0b7e1c340558a6d164a192426f837b0dbe223c4458533057601b472b89a906363d3692d84909d6328e44c08d070b2e3ac270dc8f30e3e2ca405d80b9016e21ec70d873f0d863d3494fc8af101a21427a6cd07017602dc4798e1b0e7e1b0c2cb900715e9386e38f8b2910f623cc05c80b70ce6244c5928f4d14ba296c6b68d4910da386c4474f4d91e6244c38f8b29253e16fc479919f1a0e17bc3248b250e3e2ca443d80b9016e21b41b784551f9a101c7a6529f8ce63dea94ec5b910d14a562099046a2bf15848af4d59930233946ac4c5b8b76316a497c23f06ad1b7e42c8ab10156047474e91ef18d615740e8892f0dbd4a1e7a98b1c9d4b20448234d07961a341c7528b24a46b297452d8c271a9236ec2e44f499b3a0c82752c8ed250d341e57a8d0716320dec586871f16522ac40558099012e29b404d8f491d4a1b0c37586e1165a3ef433e859910da31fc51d8a3919da33942e488af090a48b2752c7d1161a02ec05b8ea49e931f44586871f165202ec05b8099012e026c43e8fbd0dc23a9694a873a9a0f2bd42df871f16523a9457e8d07246a21ec7a4523595ea)) (q (ReplayFast.packedGroup 6 0xf5c55040df861e037458484e3162a1a1c04c80970136037c010802301a60cac06c832716022b1443f83d7112229444bd895b15ea295e07783730679256e0ce8b191c5e02dc05a807102be05841cc86410492324a06fccbb01be138c58a80dd16121a1c0ce8b191c5e026404b809b158a3b0c4ad8af501de1e2c23f90c71c5e037c761819d16322be44ad8af501ba2c2404d8099012e2b143c5830f1c620f5c5808329140e099c24c846b160a1ebc3df8b1c92b70374480c3970e3f01bc08880b7016a025c48040df81ba2c242718b150d0e01cc03788870d8202e405a8099012e026c38f895b158a281c06f8395051608944458a5112f6308c52b8af498470c3c601c3731da52ac638f88d9072a4a0252bc06f0e3e044405b80b5012e0e64480ce9f2582057a06fc09b0132025c38f8ac510ce138c58a86871c5e21ec43e887f165a2c847de8b010a2e037c33483c30d861bd43f08b0d11722344439839915e9197e24f85ea81bb197c5928eaf01ba240404c8e2f017202d4434895b04da0e54144495b833a2c6405c80b50472086c14249018b5e16c45038395233d1c7e0ce8b19017202d4725465f89c62c5404c809700de026c52b8ac50cbe2bd4793895b070228ec51c8d491ace33948048fbd1202042c53480d31562223482e83d116021c7c1e486c3080e106c4598b2c956301bc08580d310f64a9c596490189c6197c0ce8b1901ba2c7404d8099012e295c5628af512b62c547938a3b1a9240247de85ad0bd6129443585e70c9636a451c87fb19ca24040968ce1165a21ec44683dd156225a63678cc49203025c04c809b09c62c5432f8af514ae2b147938a3b1a9240247de8a390ff60e040ce8b1912b621ac2d885eb0bce1294325890110f621fc5968b010dea1c7a480c311012e026404d84e3162a40247de888d20ba0f44580832b12d204549238caa8cbf197c06e8eaf033a2c646018239140e16c407d8c231201300e06e8b1d1d5e02e405a8c030516067458c815b1e89300e06e8b1d016e02d404b8c0306de24042d885ab02661eec6e68b049203340404d8099012e295c56280dd163a067458c89010bd6129478f4c039d5e02e405a828a9573041c1c6835494af067458c80dd163a3d1432f8e2f14ae17547ab4a57833a2c6475782451c5e1e2a32fc0dd163a3dcc0ce8b19093e3abc7178c03033a2c6424f85af0cbe17ac2f1802301ba2c740378f210215197e0ce8b19093e03747578e2f0cbe1e2c7ad863715ea3d044adc90114ae2942480c6731e363c0c5968f171601197e32f80dd033a2c6404d84db15722c8206eceaf033a2c647178cc701ba39844ad8023093e16bc6df8ceb120221a478b832c92032c9404d8099012e067458c8dbf158a38bc3c582250bd6038c4804ceb922648cc675495b81ba331c717809b12b6135479287a892b73abc6638e61140e256c71785ef0fa23b9c79b8b249dcf3b9c7c74f37998e3cf45824e61833a2c6405c80b5047249ca4adce2f013616c42d58a0709aa301a06eccc7165a03742ca92a50b563cda06ecb2d1d5e026404b809b23364b2456280dd004600944ad832c94af35b4793495b833a2c64596919b0136026404b8eaf25922b1406e849f0046331c4ad83b9077e41fc5288e611ada295c7628b24a0ff3abc05c80b700de3c6c339844d0bd60e4c085495b833a2c64596919b0136026404b8eaf25922b1406e849f0046138c58a8cc700de256c7308f1b0ce619e42f185eb1f7a042c335862120fd3986011887b160a38bc5288a4b1ada3394457880d0f52134467589091649256e2718b150132025c04d86c30d961b1c3e8927881bb03744ad8b01065639824adc87b09c62c5404c8097013641742068a4b12e233947de8d9911661f444ad52c9833a2c64731849f1b7d392e1228e4aa0bb0f5c446490186ea2402675c19d1632026c4898ceb0bd6127c50384d520b933ae0ce8b1900de33ac31c85df1b7e042a675c06f10ee33ac1cc810aa33738bc4344f3789c62c5458686cb160a21ec4458a5114a627cc4ff8f36998f3abc0ce8b191c5e026404b809b190e331c252919b164a18dc3c58dbf098a2bd41128239158a0dec5038f270b6228ec6b38c9b16024b1e195886899b3336458e4eaf95f24b1c58e819d1d5d295e48984e3162a1b0c3658b0d1f1e187c43b8a57192d4b1e0ce8b190f7a1efc5928c8716094b1610d8266a587086c43451838422099a755d18309a937f646c90fe833b06745968eab11aa37f2772c39910ed37f66fe819d1dca2cb2960c62d02654afe109824aa57b0a8c3ed4eab9d56067446e8b2c9d572c940ce8b2d1d5637f295dc5b319c14a0605c80b700e201bc9408456a573008408852b7871a18dc0838c36a54b138c58a8099012e026c3438679254a2c2295ac3e51c794ace40b92b191ba4ab620d88c2a54f21fc58088590136026404b8ac501c629a419e83d1252b106c1e44dfd833a2cb43b380bb0172214440b8dfca527234c67d4e51961a165c25884e3162a026404b809b161a13742fa847508e63942943c5b70b6a281a8c1c02504cd456601284aca0b30c441b44ea19a2e0da273aca511d960da2723c9770ff642ea0cec767017202d404c809700e2026c0ce8b251d422b148ac8a3b1472359c3fd87c30f6a1f0482c8af9163a2c1457a837b0622391c19d8ed307a2) (ReplayFast.packedGroup 6 0x28e46768d6719ca1fec4c3822505160a143c4878b07260944484847f1ef22bd41b28c7b01de101c1e882b70b9a114c49088570b2a234c4ce8669165a0f8c361907c930f026c04c809700de2b14188819d16320cec1e892988fa3067458c809b0132025c0378ac51c5e02e405a886d147628e467687fb0fa20894145878b072611fc7b08af48fa3359c04d8099012e01bc562831115622c1405c80b70fa20cfc19d8af501c60f441c990131e261132393c4e3162a2ac4582809b0132025c0378ac5017202dc05a80dd0d0e1f8c4c38a3b147233b46b387fb0e4e0c445038af507260a2c144822504a20cfc07190212025281e04d8099012e01bc562819d163203bc76985d113a3089423f878e8e4f026c04c809700de1c9a4c3c09b0132025c0378ec5158902ee77180bb16511f466b38ced0136026404b806f158a261c76940bb89c62c5406e87e301762c24343806f04de067458c8e2f0f121e1c761847f0fa228ec6768f090b911f4604d8099012e01bc88e8ac481772ac4582819d163238bc6d24073894a17aa037ccbb164a01bc58e806f06de067458c80b9016a3b72037c19d16322ac458284e3162a38bc0378c871e760e2c5848b291daa2c3462c8597139a33944c080730bea02ec25887a910e6203446c8ea88177067458c8ab1160a01bc1c58ed5161a3cec5948c59139a26046438b0900e638bc06e87e30f0e165c05d80b50136485474784fe80e7067458c8ab1160a01bc7178f3b165203743f18789047e0e2c76a8b0d12262c82037cb2515622c140ce8b1909c61f44586806f165a274467084a509322c2456686471cc6165c503838910da08fc6a38e5080df2c940ce8b191c5e32ac3e88b0d00de4a4c72c406f833a2c645588b05094a11fc271806f00e637343604acd964a2c2458684e3162a02dc05a89d110da191c51c838901f22604566815e8fa3067458c8ab1160a38bc73084991cc621a4730847f0fa22c242718b150132025c04d85950b663ef433a8d0d9a1a1722730cab1160a38bc05d80b51cc11f462f787d115622c140ce915316313a7e20690ba9d2b038c1a94e618a0213ec30184c31ead396672c8b28998f331c5844e5990da28ec6768c5981ba1f8c5588b05033a2c64717878718b212945844cc7833a2c645588b05094a331a728c19d163238bc3c591a506a931660ce8b1909c62c5471780dd0d0e1f8c62c8e8699b30ca44344ab19562336405d80b911de214a725c5ab10d138f636386790e29373633987d124ee21b45848a3b1a0f33b47434ceb86ea0cf266ccb25033a2c643dd8cd899c3067458c8cc79c5e32ae5588786984717ac1a588689643138c58a8099012e026c36186c51f7a4a847b24909833a2c643f187f312112bf6010810a95630674683490981ba2ca2449c02303150e6634380df9a023c6a06ec0df161a2ac459284e3162a0374584859707321a1c05d80b7016a2bf459688dd256a2c0443f888b14a2309c4f98d6d1d0e172c436890908fe038c1b7837b160a224c57a4afd89c62c545588b2501ba2c2406f8b0d0d0e02ec05a8f1b204a274452884b10c86309c86184fa956332ec1cc490190f648d473840df81ba2c242718b1515fa2c941cc838b01be1a1c717890114a2309c558886895fb0e6406f80dd1612138c58a8687033a2c6471780bb016a24045288c271ada21b459080e30ba211fc4848b050a021e2c315834f15f92c861b7819d16320d541228b1d86f22be2558c19d1632165494385cb047e3962480c0df09c62c547178099012e026c8048fdb1f790e661cc890106de037458484e3162a1a1c4438ab11e362cb446c92809563294c4ff8a51184e24041b7809b0132025c56280dd1612138c58a8687110e0dcc1b88af515f23a7c320862d15622c145868b2d1d0e1b2c7d09024959b045411649018136026404b8ac506ea2c92449c15f1ed213ea1ccc893164a2b3458083990136026404b8ac501ba2c242718b150d0e221c4eb8c271222294478d8b2d1562236457c8e3d25020c441e883971c622bd21ccc893164a026c04c8097158a037c06e8b0909c62c5434388871c5e0e645288f1b165a236443492810b2a0e5c71b8af48733224c592809b0132025c56280df01ba2c242718b150d0e38bc4f98b1d161a38e473e8e8715ea038c23f839910d216ec4804399961a067458c84e3162a38bc05b80b50132025c04d8fbd12ea04540af8399227e3ce44344b1d8136026404b8ac501be037458484e3162a1a1c7178b1d1e1238da58ec893164a037457a862d072e3a7a566c09b0132025c56280df01ba2c242718b150d0e38bc43f83d711222944613897b1e12326c11284e3162a1a1c0ce8b191c5e455c2e448938136026404b8ac511262c04550c87f1599224e06e8b0909c62c543438c0f09c62c5406f80dd16121a1c0ce8b190132025c04d887b10fa21b45968b211f7a28ec6a4889307a2106c1e382a32542160206fc0dd1612138c58a868700e601bc44386c11c5e026404b809b10ce037c5928aa1158a2c7458083290656281c1ba886d147628e46768d491302222c8048f1b10ae3ef459685c91642145c334847f08fa1bd474a8e50963b026c04c809701be2c945508ac510fe3bfc5664aa181ba2c242718b150d0e067458c80b9016a0c8c580887f111629446b6886d06de0de494d495b90fe))) (q (q (ReplayFast.packedGroup 6 0x466603791988feb01bc3fa503d80de40f24aec06f12b9408e03790229a6301bc6984c3180de30c2231c06f08c537b60378deca02b01bc80a480980de20227fac06f1fe93f060378fc09f5b01bc7d6401d80de007200dc06f0035007e037801ea16b01bc85a4d5d80de35727cac06f1f2935fe0378d7e9ecf01bc7b34eeb80de3baa76fc06f1dbd3bd60378ef49c4701bc7114e0980de38226cfc06f1b3d35460378d509be301bc6f84a5980de2962705c06f1c1533f60378cfc9be701bc6f94c4380de310a64cc06f193132560378c9480af01bc02b405980de0162645c06f191502060378080987701bc61d47f980de1fe2622c06f18894a9615d926ca4c3165c930886ca547166c2ce8c14a543207c26487b0a5372f4c4bf8bfea53301bc04c801b003e007402587b0a51301bc351869f01014a1e165824e99bf01bc00f8cde9f1301bc37c86fb1f114a062a385490bd549e6037824518a61e2c2a3924aa4ef183c844527384ae2f62827c06f0dd6413c46084231916184430b85b7025949964768d32a4b301bc92c525f859e0b341ac4c2b82060e24615524780de13ec27b864100ad2a2641b8a88a32301bc00f9190a44315bc2d98671257619a40d68e62a3fb47d430985ab0b6e04328fac0cf0259418e0f29062a3e721943d78e0f05e6099a8f2c023004212b403f824ea3b7179c2f5862f0955469603786a90d5a02028cfc69f0cdd466e8c48bff10fa2f528c4c87b11022f4a864c7ed219145ee3ef87d905de0a928abc12f03cd43260379157113a0fc420190c9217e2e4420080150a7606e48a9516b8f7a2d328b3c06f003a006c00f8a1aa2971f648a587dca2af01bc20190c9073a445481b84010372226400a853b22a701bc40b8fad0fba230c8a5c76322470bb415250c980de1a9435380152079100e03784031135431e03788e508c5430e52e89fd0d9621ec738868720861b6440887151d02223c78d8c110a5a0aec61650af80de1ff47e18d30a13701bc25291730f0e1e2c5728549059a0202666c86510c6078c66650998ad611cc28c507f804a144c1534e6383b6398a83ec73d10861cea82ec67d1e3541360c083cca0431ed45b94fff861a3f327ddc8f311553ee60ff87409f4f208c4604fa1883e10745624f7b8616115a7b9c06f10962124185858f1ece33f44524f69825602727b2c1e101c13b6e34386cb1d76165c43d8a5d14b6297c61389f31a9227fc7438e7d0bea3c6c4478c0d091a068425d87e71db53bc6428884b0af21f8c77887148407158c1014f5b94b6306a7abc40d06320db27a2c12501393bce43d8ef29e8326d45b24f3d80de1cac0fe8edf109d3cee314871e9e6f09841434f258c4a1842790c40d1e3f279c52d88b69e2f15c404d4f1385960f1a784cce5134222cc457865505c2156c7154eff8a2a145c26a4ee780de164431d8a6f0e720e5c1ca80570a0213fc2358e029dc70c645b24edd8a76146a76ac6c50e293b0e2cb8eaf9a5e222a754cb87045e2d32747c07b0d81398e06b818a9cc32dfc0778b329cbf01bc00d904c936f26dc5d5867d1791273e2cb8ebf10c212ec25c8f81139d396637e8e51905a2302717c82f1185124e1888597023a03bc1b98c6b130a26246768d7913c2172c339849298af315c6354dcd80de007400f801b148d35a626e8d6189fa13fc29f84ac9a8f08bc6794ce1977a331e3dc8b52995701541454c8780aa0a2262cc2f3013301bc04c4c09936e222a592c82f17d90ce619c8b2498030c6484d4b2d90b6432258ac5991629022e197808a868b0c441a246bb80de06a404046b78d6e01f435d4b2990f645ea592c02d215d2c864419166963b00bc6044b198086488258ac31323f92c4643f916a92e321fc4b8408b914e022a586c31324c90d161b98344961302bc6004add90ca2b72582ca9b16212c0643f918895f31ffc8ed416d910a05b257ac8631f4d2b3643f905c956320849064a6d91024792503c75f2131261e4418fba92271d8c92f4909904e3f9a106c2b504191f463ab91228e4f0bac8a5471f8ad63dea271c77f25110f8e1098d68833b035c8fa40dd8eb647ca05dc47f09ed02e6037801d0036007c51540b59ba602ae037801b003e0074564409b80de358204cc01d1f71025e5da8bff045a2f12038c94713ad01be04d8099012e01bc562807101560dcc57a40ab80e20dbc5588b0501563ffc59240718136026404b806f158a067458c8ab1160a02ac5928c871612138c58a8e2f00e20e5c57a831101de02d459480dd0d0e1f8c3c48787044a11fc8638ed2816b026c04c809700de2b140558b2500e20c441cb8af5016a067458c8ab1160a321c584891311ca02dc58080b907a2109c05d88c510e21b0c3148345161902ee03792a2817302ac59288e51226227a05bc3eb113d01c605a80ab164a01c472f8b2880e3026c04c809700de2b14188819d16322ac45828ed5161a321c5848e2f00e2037462c87e313ae1e24488822504923b4c010871f15e902d60ce8b1915622c140558b25190e2c241ca8ed5161a165c05c80b50516089404d8099012e01bc56284e3162a0c4469188e51ffe2ca457a868719e502ae663809b0132025c0378ac506ea138c58a819d163202ec57c87271652026c04c809700de2b1471780b9016e02d40558a6d0fa219cc33a86850d123ef4188886d1476) (ReplayFast.packedGroup 6 0x50ee3438bd8a8730e1c1aa54378fb20bbc3ef543598362e1aa19ca5b0ea150c63a88b88a85f2b345bb542d978a2ed45bc88fb168d50ae6728d74a85320bc14a87daa84f061404e542597d2508e3da8bf0a84309041a8541f959a2dbaa0ec56f1ef1506e1608356a83307dc858541787ae0eb2a0ac615019e3eaaa09c763053e1f6aa07c17b030a503c04054118cd25034337540fa1e60272771c3111dc550360ef9390a81710345c75409a2ea12ac2a28668a80f0c1442754058036062aa01cfd508a550061c58352a7ff1b8c2bb53fd86ea2dc29fdc29b0fbd4fe63658bdaa7ab07949ea53f790d20cac1948faaa7eb2f145bc8979168d4f3619193cca7e7078472f4033936a2e145a68b9116ca2df45c48b811666095c3658032a7e326d48b353ef971a3c0c5bb53d18b72008c28b93d09be323946f853ed8d3a02029f5c6f300394fa65da859717894f9e19283271f554f961c48350a7c706dc0dc8356a7a702949e953e19702047459953dfa5d246aa9eec8d31be14f6e9748352a63f0bd498f53d9911e2fda9ebcbdb0d962f029d3c01f003a4e9a9eac0a503ba3de433853d3814e10929d2c30b27494f4633893cf835a07740c543f592ae0fcc1fa83b3010214e43ef53cda4b20d5a51ec5bb147a006a9e5c37b167d4ebe62d93af18b64edc334528f8b764a3a774c3271dd14f263438bb094ab0c4c52a53c78c321844316819ca78b14e423684a8a0ef41dc5a953c3a5d20d5a9e0cb8d16ee0c4c1d453bf85a202029dec00514e54eee9c48b811d3a2cca9dcc9b517214ede7bc846d01413aa67548b64a76b0dd45bd53b388d613529d8c38d06a5093612682d0a70f33944c088b310ae2e7c9c38beca75f16e451953ad8b7216ec05053ab896e4bca9d4c01f274f006c51953a591d2213a9d1cbf911062e2a9c8c0d1272142368468bf6a74316e42dd809e886321d42188742a73f181426a539d8842108c00e5397a6ee4e5a9cdd07511062e3a9ccc2f505da1f6a9cbd38517fd4e56479884ea72707940ee866ca72306a40c54db3862636ca961d2c30f654e3e0b28167035e0442939d27316ad4e364da8b8aa71733f445153899702165c5bf53879c662f029b7d36f17594e1643d8bf6a44f0e2491353838d0e17229c0cbe917e21ee45b0537f97fe2f143658bdea6e34dc45de537d97b21b2c5df537b8ebe21a29bcc4b7173d3e167c28be4a6eb4dd45e3537790f62fe29bacbe10f322eda9b9cbc30d962f729b8c6cb17ad4dbe3438bd6a6db0c441b2536b8a7e12a28ffcd7322e53b268ff89cb08263b22727c2571c9d4da615d8c2ea6cf02042878faca09b0c8c3ed87ef1dbe4964826536583b6035c099536397e219f45e6536180fa01fc2024fb991e63ee294bc5b9252d1026204840b182146ae122838706b1296647591ab14b14d7e37686e9263b007498e51d591e647529aec53f0a8a1d0a200c401100a22729adc5ad212a3de433752f5a5ea0d5a4f6c5eb01c627b29acce870b9216645dc5357892a13ec29b847ca6ab020497492ea9e6f08dc79b53538a8a4ba26ebc5911bad4d46317932ea69f21a4192832700954d364328354a6971d6c4138d8ea6931d4c9a3c23919254d16193832526514d0e1208358a683184430984d30252397a99fcd73267b188493a533b820e057299cc1270c314cde3a987aaa66b132c3d853338dfe1bf404c53318ea602d2997c753213529561eb8acd14aa0ea2996c61d21354cae4a48172987330e444f83ff100d042e2f48ae502154ca6268804aa64f31643d753258ebe1ecc40f882100394c8e26887b2a64320545fc531f85ce213a98ec01b003e28d298dc57503ca0bd400e5319903e208472f53178af2214298ac96112394c4e40e88dd118d4c4628b917aa61f1344269801b00954c3600f801b003a009a985c05709fd4c2633993079ae6179a982c081094e178a981c75f0eba011a980cd4920114bfe2b284d4a5fb18cc8d285e6a5f708fc1aa524b848e492c3c652f9898e185a97bc39303fe058a97ac327064a28d208cc8d11da60d1434386890d0a08c408c52f38b2e3afa978c54911ca4bc4229844f03660e5c04082c307960f1c7ea81d306561a6c0c652f18a920b2404081ad1cca0f2417183290fda0a9a977c7dd0fb2088415252ed883e230a975c10306a5196e33e865aa5d30fe41fb8080a5cf166433a8c7ea5cb3e3c91981b50a8e0202970d2e10cd54b8e2d68e2525c319a40c0850f01014b7e43187e125bb2acc39352db91de34ca398c61f0e61415e1f99056a5b318d47a742a985820aa296bc8e512b94b263568edea2371eac88d87aea58308fc3c64b21947635241eb831316423c0a6b9c5ab25822efc4318d7325921eaa96ac23f0f11499e46e92d3104a208c00e841f24cd0a7e14f801ca5a7230446181e50dde107400e52d19066230a967c3e907ce0202966c3f507e60202965c7b5177d488e4739222a59320545e04d738b564b045df85b10b5e009c431821104c22d4c3e187c7177a35cc5ca52c18b5616c42d7802710c61eec3de87b5172a2d4c5de92b5847235ca715c8b11ad638aa66ec64f15b23372953c9b916b21ef45f149b98f6a26e2903cbe90f862d82037c06f240d48c60379230a49701bc925525d80de4972911c06f2445495e0379256955f01bc557401580de0052403c06f100d)) (q (ReplayFast.packedGroup 6 0x7749c855938eaa4e643ed83e30f1948ae621880524554f9e28a93e6ab23233cabe558f86fe2b02ac5c01d003e28a24f6c31113d9532eac58b9a8cc7198ca65558da7922fdaac5cbe3175a52645de558997122e045be93891c6539dea02801f1ced561e0fe873eab0b0e4c22a558388423f0404f55818b5a19ac9c885eaaaff55f437c8592a2a701f403f9152aafb205c46041c58ec2145c0e2557b8e2a54caa6ec07b29b9454e8a98080aaf3107c37d88c6956b16e455a557788464e7400f801b149155d60938046a2a7143c8a955738d0a1742ab8c2eb043209b2ab7cc1b170155b60c480a0a203220c880556b8c6e178aab4c7f91145559e283850b09b94f9e55992e293e318ac99d89f1092e4f9a4f8d33b2aba4d4c913469580da27c434a4281949e0a02726c3751c9955961518222aac71a2c78d4fdf9fbe4f9aab0c0c501e9557e47488a508ae07e46cf555d8c6e49d2aadc37b169155660fe9534aa5b1fbca96555786520f327f4c1e51fd13cf617683c89deb0c1440d8f3c9d0719a4741866c9c471a8471191191136367c77a81ab26b60beaaaac80507fa2292902c01f240942e676f881b2171554e967841708a55546010810ca58f0e1c12082808ecb1d94963554f970a0c4c5b7554d972a1b2c5cc554b816602bc38e5549896e429aaa3d2cf2a19544ea9e9512aa8b101caa1c30d070e23cc974844eaa831a2c3f28f1aaa4b1fc4a92553f87da09041918350aa7b1f9c1ec901caa77222c566945eaa73480c72155378ec6534ca9b801ca62300943b09310aa6f206ca09553591e6018aa99cb851e062dba11ac23505320b42a98c39303fe115aa97c7610a2e2acaa75c18127da53ac0d8873eaa5b143c489552b8a1e06dc04054d994921a1c51f4f65865653647b2801aaa531d8428b94d3245e52faa93c1810ce154961f683090536548e12082d0aa4316cc0c4832b29b2353c1e786f70542006a7e0c76306523f02a8fc9131fde143c967551d8656536273dc06d185a2724608857f1cf54b8e94492e2aa371f0c5a655198fde143c2c684a10d3e152aa8bc01b2321005600a88a2aa2b1e6c2fa4cc5998a4484459551396024482a88c9c30afd543e92c83232a1b0f241e381812a1522f644188bc956b1d8455a550b85360202a84c6990a953ad61ef8eb4a57f0afc95f55078d22490c447550591e6375e0ff8dd6aa070fac452550191ce2292a7fc5910c461ce290fc697243d53f608a8142a9f7130c025524b80fe492aa7cc58f0101255ea7c82471886255aa7cc2cb0fe61d5411f80150a1e45eaa7bc37b166111e605286e708f153d633881ad0fe9301631b8c04a04709143aa90230f1953ce0818358980b16b460254f186ea2d9aa6ec5ad021253728dec1a3237926564ca8a5d074e22c47afc28d1ebd53be1eb8313074d48a63a79228a9db2e2c1eb8b74a9d74b8433688670f9e0f32a74c37516f1539e9448e2499bf108c210801b19bd53965c986871731337e21084230172337c3de9190a9c71be47d354e1803e0efc2888670a9bf208c427506b865641aa9c3d3d7270d343e68788b0a9bb4a242f554db8b7219ac33481810a160202a6cc18918b6482c1e4867125124fb40dc853b0d81530e55494c304914d561c49354a9af006c66f522f903648ba9f6c69927d953563138fb89e273c4c1244a81803e397c54054d38a2a20643ec54d1882e528aa67c3dd111d53362f185eb020e192aa65d20b25115326288801e9d1f01fc74754c79aca0f3417682a6a98b47340404a379ab22c12515ca2b146e1ef451154c385960f2aa60c671030e4e9aa5fc5b9003e061c33851d3a3a60202a5ec73508a552ee12b8b50a7ff16249ff54b9902e302aa5bc04b008e185aa5ac2c10fbd52ce96783caa96322bc5fe54af8de61bdc00f54ad8dc61b9c00f54ab97462d843e28be8a7934f245ed54a9878e0b8c22754a797ca2e7ca52c7c516b9528e1828452a7572e6c5d68bbd27562f8aa50cbb30b2e2f0aa4fc453060a007aa4ecb69045e2d42a4dc11d20b152662cb8e32838b16e411381c5286e007aa4bc8d51f3d52565e083451685524e1e187de9317262c3ef4fef86523fbaa40c329290152463fd9058a80f209446e9406a91f19a4335853903020202a46c187079d522e3af8cd8a91315c42ba87b2a90f099400e5485a4222faaa41c8f31e0d520615183cea8ff0c8c1f29226a8fb129c9e6547b970e2d343dc8b88a8f30c645c5507b814e41eaa3bca5d1d96153aa08c5ad28224d6c7bc80a5272151d63dc8b50a8e750ec5d75471a8922f12a1dd43b17e12bc646b8af0a8df41d4447546d901a306aa35c6c30ea151a63199274a8cf15c426b5465959a2dcaa31c37516e93d663618f5881af035c0235461936a2e1268fc5b31a3d517e5c78b850d0e2dfa9b9d37317f93a2e7458bb6a8bb1cac229545b8dce19b40e9873ea8b3041497e41c58a2a0712a2bcb850d962e02a2ac2c70809514e0d58f62a8a307240ba544f977e3a745a050ada15a2f0216cc3ad05b20ea2a0bc87f282d51365c094491e0550a600d817f28520202665cccb14f541b60d5906ca8972fdc5e08bdb0f322ec262fc1b518bd51265dd8687174d511e227845307263f52a22cf79283a1be446354438156281c5644b19823e2c62a20cbc7176e3a8c5a4543f819e011aa1ec7511715) (q (ReplayFast.packedGroup 6 0x3d9c67d4a5991d629647088cfca98f209c46b88c10dca1d6c37788c303ca026c3d980ab05da1f849cc853d21310eae86783aaa45b00b49164e7ba19e39ea08cc37302313c264408f08a28b433c8a250c39aaa430a4cac883132952a647995ee9ecb06247b24b2d80862cb2a08c07b29d5457625d915ca5e3105ca5452c38646531a77ac75f2585226644c92f0985701ec615472d8e5a3bd29a4c5e1282147ce01293489a4f2204693465b90fa196a894c02523e53b5633a8ed49ee723cc7b9495b8626256a404c80922513f7e4338fdea17301ec85c49f18b5627c2ac1c82f2b05505e37895a6a58f0c1c96353a5900a4e929e8c313282d4cfe9e892969b6721fc6d952d391be4b4a972c2cf25c9467e2f7933e9c9316b48cf4cdb86fe392221cc43919b5466647591989feb1d8c7fa555591d25552abfc8dd2afd4e7e2b8939ea6bf1bac9af52fb864a4bea83fc0a720fd2be63a98af8a8a70ee4a29539b914e4e6a6cdc46d1b3548c616792309a5f0c4c343887f1a5e3c0a655c3931955581e2cb8e370e2a1c7436681ee837f06fc0ba560197e61ed45f554d38fd6534aafcc0c105b157863aa87f32ba71e1cafc878892af1d543f989570f113cee3098f3b0c3150a65b78b31023a08b29c6d5e117d50f4e4298fc90b2500666f983d3194e36ac65c801907a657241ca838b0b6618a49c687552852573c4348c931d1e085412455cbabfa4e32ae4c8d910e2230446294e3104a572aa16c90f048a57fa92bd5b5175d399e2d18e66921f08fc92b40bb896202ea1e9ccbb07a51a562a2878687ab51cc5a0890f1e050f4e00c864f1dc6580438695e52ba62e3c5538b27176a2f145bc8b4706e60474ae48bff2816153c62b898507a60f546768e39285a14c434a55d3abca23c477195d3242a581c5d38b8116d62f1c59c840d07ae03bc1b9833d12ee1fec6919076a42b57943aa87eb2bfa534c3c3863b0b224854b04930aac0f2e2cae98bf917623b8c5ba83d72bca10345a18c5781de0dcc62b55d3abca23c47718af12b4e3d3cabf887329c6007400d9595003e18ec1b78fa1261a424c52495d314615806b008bc516f20064b038bff28162fdc3aa87eb2bfa1e1c735847f168e50b463c8978ac0f23bc46294e32b395816b038bb6ac033b8c00c96012c0a582e77187550fd61e1c3c482252bfa39acb0489b516662dfca2f938916ca0dcc679560991de360418684f510a5581e5d58b692b7a2cdc6ba8ecd12f158165c58ee32c02580e68489b4ac0323bc462957f10e6538c20f836f072e565400f8fa1261a007400d909329b2005c52455fdabfa11a2739c63f1ce557fe1458287060609b2234c7550fd61e1c3c493c508d157f63aa87eb0f0e1e249e28243047245eaafdc23f192557e69e295f3a86e0f8c3ef4e478366079a00cc01917d22fc472395f11dcf23c477355e591e20e3a90cc31907ae0dcc90c40199c8e23b4af2836f2be63b9c1c58395072e329c7718de7170e2ef45b88b3f173604741eb8018abef2d343e28b7cabeb214c42887f1106957ce47688710c76568aae8d5d1171157be186828905160844943824f08ae0b3481755e996b62f8c3e28b9cabcf0c34144828b042209b417982f110a21cdc22a55e59c8e578e4768872ab4757bc5d75191973a19045a04e479c8e235464488c529c620944398f4f06de572c1c583952b3a107c7d095a30036007c8b3801d12ee46445608a28ab9716cc3148a8103ba0784ae586709c8f23bc65d8cb906de0e541cb95df2bc62f7c5eb8b8517c22dbc5ab92731582103472355e3abd2578caf286872bcd273e1b989ce821b03440d4810c9dcb18b477255f18f6e2e8a638c30f10be31c41a955ef975a1edc5c955d1aba22e1aaf6c74709165772af5c5490a82214aaf4cd331bcb26d46f28b86abcf3b8caf189b527122d947548cf3166557965ff8bc528163b8c5538aeb164e2fa45ff8b6126fe2de43a3939b06e2273aaf1c9b516fd3fe67fc815eab83137427d545b8f7e2d628a0d5c117313a0e0778b429cf339e434d914119fa32042a1945b1d0557865d287c516c5577e4da8b88abbb46dc2e455db8f722d32aecc7b916ad575e2038978ab9357245fb55d589b215daae9c11d003157463db8b7cab9f16cc33586690e3e4f1aae6c2f104d9572e38f86189e570e2c7955435a86a2faaae4c8d9118a2304416959cab17006cac555c78f8a2d4aae2c9e11409570e1088048942312dc50855c18f7e2d5a8d9d1b316a556fe011812cab7b10345bf55bb973e56e63df8b5cab6f2e8c3df8b60ab6b2e4c3df8b50ab670b141658452ab63163c97455af86e22ddaad6c11d06ee0da2ad5c41d083e535a761c6871d8542068408bc28a232f046358b42831702940118511031619c2231c8d308c556a65b8874716e5569e46f91e69f7f20b47df52218ae64882a14d2971d1e50a2a7ac2bf185150a628b929729ea4c42a09d4132852027a811c3872045569628a8ab2ab470bd420f91670172007c00e930d003621fc5248a290632165c3a389caab43075c0f08166ab3f0e1c9ed4c498a1e3122acec41d083e3732acdc3070899295643f8a54aaff209420e88c6aa3b16eca8e54d38eaa534a8a9c8170fd6454cabf8848ab33074c0d39404ab2f14ec33854bb96fe52ec85d5595958a0f5c8b354ef90fe53ba9c8ce2505f6) (ReplayFast.packedGroup 6 0x13d43c34d2f8c822cfa662c01916ca40a437c86fb2b262b1245fcced1a92279c7488c708af744443a84543863222fa204c57b07aa2ecc5f78b8d08121b9c37194d70a861d1c5f38bf513a323cc18287eb1036212a2a1cbc317de1b945fe86e70dc6535c36185972202276ca4c8ba1060a3f3440d8bf488130f545c68bef17862ecc32785431be610224e7c82f11ba0c143f5884a8a8753ac1eac57b065e0f542a189cf17121d1c5c392151715273e37186e70d86273c6628bf107ae2efc5d786c313a133164e7885d065e1d1c6e48cc5065e579471895fd1a5d38c602c832f17d22ef45cd8b3f07ae52644ed8d671c62402c5ac5257872a21e2818c345169109fe31d88ed10f216444cb88530f120074162827f0491150e2bd83d50d86150c81895ef17e140c65d78bbf17120f5c4e8d5e5068a2d022a1c57b07aa1b9437186c30a862e44ac48b7f17020cbc9cd8cc516fa12dc77192f28a8715ec1ea86e50d860c4c4e8869b11c6226c44f90c719fa4e8c2a18bb1206218ec3a1843d10f1454e47191a0a0632f042cb8a0513c252645cf49d1862615ec1ea86e50dc61b9c361832f1b9227445e28bff0b2e220c50289e1293233145d14d3ba81622da662d5e51989274637386e30dca1b0c43f83d7065e372418995e513a234ec66290309a770c4c5e38b390ea234ec52b50318b2e281475f89e1096e532c90a8b9e998b18ec2c88d8100ae49aa4e8c767065e27446628b9500b2402cae34cc58c76360466349d190fe0c4c2cb87b71396279c5258a5b1e063ad456692030ce61a3c3f189d1174a2c0c5418ac719892746478863b0b2242c44e88a6e9b9345846e48bad242a2ec26e4cdc92bca1d9c02c925720170e54a548d809b930c147e6881b1761265e47689958b2237221eac57b132e273c4ca8bbf175e2f645c4885b0d860cbca1d8bf122a6577c1ea90311e06402c5288b9d184e27cc3cc84e10be9454e5f88baf177e236475c83d4932b0cbc3a38995139e454c5c3960b1715454e4ca832f205328b44da4d2f97ee0f5ca4a4a2d91de0e541868ffb0e12079481449958e8e1be437d88d9132a454a4e7cdf1218e3e124cac6fb0df21b0c6f99593139e006c00f930d003a37344ca8d2f14593e8e4288b259f46212a4cac8d50036007c00e8a33132a28a24cbc57b0d86265c56f8bd9175e2a6c5df8b890b2e0c4c5928bf3110644045008a0513f6296c5288cf72bc257bca1d83ab17e157be8638bec964b1be437d80b911b2107459288c2932f265c2bd5589a18e2e2aa26cd9d11154e3e20e88c3105e2f6a94fc39712a938be20e8e2ea2a7458420e88c3105e2ec24cbcdf30d86265c5c08b8f27122dfca2f89cf20ea23445998e6b2b12155e2ab89da939f1be437d959322cd265e1978df311de1b0c18989cf289a4e3c735929f0626265c5ff915317454e3ea2683971be61b0c37c86fb2b26006c72f801f261a00746e680450b2e21fc9c78ebf0c8212dc972544d872e23bca2689b5061a3fec38481e52b4d513637c86fb2b2645824e7c32f1be61b0caf789cf2c094a7e5e38bbb178a51c4441944d206226d45258579061a339494f560d9c722d224e7c9cf178e2f14a268cf50ea1273e4e78b3d17be34be1eb8344939f0c4c6978aa7164e2bac5ff8b472816220c4e74d2f8b2e34bab03ce9d16915816b028ba6abdf1b0c37c86fb2b264c348499161068a0f5c6f98dccab271074ac951618036007c8b0559391aa4e2e41288c2a017190402a90b30e12078c0ec900aa5cb006c00f801d1461458600e8a48a2a712dc44192f2a1d719147a74fbf8f722d726f6c2c7109d30fe3208f4e865b008c012832c932f21fc18985971a5e30fc75f4995a1ba454a25cc5a109723afa2bdc01917de15ec4ca899693a3111c42949958e8a1d1c5f38bf525ca2ff43f58b8d0c9e46645fd83d7062627444bd840d132927463a2874717ce2fd49728bfd0fd623cc5c6864f23322fec1eb831317862ecc1978ded13a22d146eb95fc9bdb27346138ccf14a243aa4cbc57b003237b45f38a59003237b45f3857b171a0c4c5e18bb30b2e2fbc5fd887f07ae272c4308a01149625dc4cb8bf50eaa3efc5fe888d0fc643aa7dfc755171a0c4c2cb887f1396292c1eb8fbea2430c1c1218caa9f7f237c5c6887f111a1f8c7df95ab1189274607788fb13a20d02875ca5d171a0f5c43f831315ce2c8c551832f0c9e22349f78eb50db22654347912121d6104415c82b51296458273cc2cb0f1d37b62bd8019171a4e2c4758e791bd94e2e1898bef17f621fc1eb8bb31786165c4e58977139a23cc3db8ba11bae2d1407788fb0ef20d027ebc63d0b223f5a972c7eb11b6205c46388490fb2564c2c893c48af700645d98b8d17de2f0c197864f2bde1d143a38be717ea102444393dd0fe6432c97289b50f0e128c1218c43271510265ee8ae716462a8c5fd868707ae1d3c3a6874710aa165c4478a511496294c61389f3199e27fc3cc95e1189e23d447e88f912a2268c4a696070a562cb424885fb0af6071c2048db2abdf0064a75cbb329d62e326d1c58d1b45578607886890b95569e0fa8454a9d72f745e185971a5e37cc5fd52e597f657845f3522d8b3248b21fac7f307e9442e440910a98af0c4462b50178e1a022a44cc899202d30ae1fc8c2a8cb7166432d4e11a4624b92200c8e70802))))) (q (q (q (ReplayFast.packedGroup 6 0x105c40682ef1bba0f44a0183ca9e770ca400e8869082e0c1414e821d05ee0f1c40683d11bbb4e5c5fc8c2fabe222ba540c22d1a1201e423b88ef19c61bdc37985b319b232ec43988710c0e044c51994af0eae105c182913f2272214424e82ef2aa63f54a5941138656062400d80e11e7a06d40894a31953e2b8c58f8c2e899b2a5c56d8b17185d11de4778df1045a573c74780790b66338c518876508ee009419488690442133420c8417025a2a0479d86190aca19c464581810d82152442444cd91de0f1c1e792cf24624f1c2a084d70ae6212223bc8ef19c616cc4c5847710d2133420c841729c113362d9898b11de52fc100812d1e76186433884cd28a6527a518c22d11de338cae785b310e658542178419082e57ac54086c11bba549a4c5c04b008e186203cc22d1be201e44c58a310dee18a42d9903b1cd63fb24c5c6290b66184430984c7098640ec2d994b7287e548420b8f6480f337c4684822d0b66262c8638079146240ec5144a318dee1bcca908417003528a65118a310f8a28a2863c22d0b664eac81d90c6a75716ccb0950c7845a431c28787ef2b0654a4025498b931608b2863c22d0b665824ae74df1845a16cc47290c71be2226467187650832105cb0e86291fda4fac9d5561d9be2431cb0dcbe51efe2fb2b0cc41705420f2ab0bc26d0511585611685b319b23a3ca8e94bf025a3cec30c86710096060423b846b0d8215243c354bf814a028c0c3809d297e0a9c29d94b2ac2754840c48419082e353c54056098d8206043388f3b0a2e011a44cc8e5113202daaf8ccf52b1133663ac8cd89e7b3cf41e640798ec2145ca57881b00f111de23d84772b0557663df8b669fdb3eac0968fecab13563444755838b664f1c338557786060a2281dc329207550a60778144895f16cc3088613095e131ca14498b8b661d5425f87eb278a48bc4c586710cde52bc703551f9afe1e1aa4ac7c5169950a60ce8edd8ce23b7433553ab8b66184c257819d025a19c433580a51db94a7627e84711ac148a6121878ea25b013c861c0ef14f141a6235913e92371a9c6218807123512be2d986110c2611cc0ce867085af151c257422d845a2efc16b8cc7977a342466342d7997608b4435840905ae2f02767cecf11613a46896888e947f46dc71b42d78eaa534c25f87eb2c1248bc3c48469261a2aa4afe8419030e52ca116ccbb1be623bc51f886b081208b420d929d2b26538c46295832aee02e46e686c32b1648143438ebb11a24b947359588845b28fc6f982d715be2c6c5d78bd916e62f8c5f98bf128e6165c43d831124b626144ed89fb14b608b42418e71208636641ad906885af28fc435840905ae0a5ca3a42d7947e0b5c5eb8d092bb10b5e51f8df310d610241ce94951a1248a416b86cb24210b5e3438ebb0e8e34242cb82d71cd64eac748887b062223444e58a0115e62adc4e68a4b21854eae57d8abf16f650a44ed89f319da35248614e9186223a4216bcb67174a2c0c541887b05ad48a63438597152e2b6c58b8b7117d62d64188887b0d960dc48ae910311a239c47d98b3f102224a473594cb2756278c7c09228a92b2de45f48aa726fe525473595f0a92b2c9c08c8b469a8f2d8c6a38b4882330c442cb8e9d13b6359c08c4a3f997628fa9d6c87b0d0e1b2c4598c4d1cf9393e28a93ad0cdd28fe6f8886b081223bc51f841b253a564cac1895529c62314abb83970d86373490290930d0e234251fcdf110d6102451f8d0917622f6c5f68bf7272e23bc6bb8e6b16ea1a1c2cb83111c9e1d144e589cd2929393e188859720de26144ed90ad0d962d8c5a483711c9d35de4398871072e191251fcdf10eaa534c25f87eb08fe48bc3c4960908d22aa473595fd09324b3c8359613147e35dc8b0951f149128fe902951f147d35de2cb87550fd61e2455487db101a08943438799139a33947388b7b16c62d241888d76ac273734523951f8832547ab04c8ef061a582489c8852ac2320344554037984e28042e4831d063600dab05c8d51cfd54b618e88fca90b52145f9504d86461d8c151960b209a206400e8187079a54b492c560f975e51d6a3a8bac9323165c4c8560b90360a8482656058b1a214aafec7ff1f8555963aa8323047e5592af7c07b048e3252947d259010206049614a35a51e28d2ae3c58d09f5419e3ff9066a4bb0c8c92c925d06a6091c0818080ab57235446155a9a4160a9aac4d49711aa538cabb9092ab07525c46a94e3158a55de37d842311895456108826ca53b525c46a94e3253a458437d88c4a9d71a240f6c1ed0e2d525671c8b4280eb5254195818900e952a628b94bea92b20bc15095830ec24e2e28b87e0a53b1084abb522b91c248ac05b4795916622bc203880d1f810b5e76d8e710d96165c3ca82d6a42b1d8494e51118c7621e258cc12116313316662921516e9331600c86e516f61b0cad4888316d22dac2cb95e50a862cc24abc87f11062ffa204c409198a2ecc5e18bef171a2ddc5ee859722222ff49b9888327161d143a38be717ea255c5fd868720de48d44ed9515115d4e2e662911117fa2e349b98bc31766165c2bdc8830af544466629028a0df1a1c6768d491b761e62814c8dd2052538c7c495ab271540a646e88c529c656aa25fc755097d33162048cc49d232d8c5a4960704ae0ddc718c11d20dd331665d8cc49b93) (ReplayFast.packedGroup 6 0x4f9ea4f9516a4572074644520d8df21bec00f508b8b5a1be4416851527ce19c43b0956ca063006c00f80449f5f3efc5f244e3a2ea1f748ba84e30fc13daeadd8bec9ce739cc46c94e325b2564c684951725ca564c30387bf017139ce46c86fb23cd20ae415920c993f13546624c2f992644fc124807f095128b65788473198928a641587e0831719c433481ad0315256605a89590df63daa4acc0b500322354a4b94e30c0f207494c44798f8a2eb21a2c0990096044e4848a32816b006405a83450eba1d7c3ad8113030e0794a5f411380320d143af8863016a11e44778d09197621cc438839712b228a43798607022528a6384907b0c8a099c95049598ea61d7c3ae93031f5e012464f8a2888f300641a28753016a23b4438863b1a124fac23c4345816a39cc37380190dee28b40f2818701460d1440a948112b10d1600c8e73014602d437386f7030e079451694ad197608b491586c3272e52fc194908b20c60f3c40683d104321ebc26a8e6b206230bc1a28bb4a97f028c04e832b274152b6477802504ce1ebc2628d76a953384c00e4e73803223bc05a822d198a39cc384860510e139ce11693eb003a39ca9f5c821060a3804816872b2aa53bde43d8ef7115d4ea61339488a74356a41e74e738dce52b400d948c9bcb0ba417287aa88530bac17787aa845b15c42ba87a8816b006405a822d1bca218c3ae875f0eb61d4c47688710c7634247398429013e0274a544e738142207c805951c9bcb02d400c8de511da207c2c48e7310a141ae5b88bbd12f22cfa7e9cbc716f625e45a44f19976e58345e34de5816a00644768de51e3200941948e13003a061c76e85b310e621c431d84d50f5e08641e68427079d3c6600c80b51bca23b49d48429291a4e849f58699259e0c2c78c801f0832377c7e94f1991da0bfc700872f10e1379647688151e7e3fe46f293eb0b663c627fcc29b0fe21f6a78cc8710c761352564c2190f5502d600c922b016a218c3af875b01ba062462d84290ce23a3c053850720d510a60c48f1918b502d600c8ac92b06008401283291c2652fc052881f1b7a124c05a87a904c2084410c92ff00b604cc80288ef10a210d4217842910f20f347fc8644ab2f1e9c426558380324ea4a5f881f15e21ea433884cf2ad952fe56480190832455a835c6c1054e06e48354e839d062dd278cd5971e314ea62dc85bb2919455e662809b19161eaa564c019245654748ab85b3288636f4a458ac8a2af48aca8e801901ba455c40f84930f52133c2b280a1202223bc428843b10e5455e915951d003223bc56483291c2600740c383c910e60e5c21e9156959323bc915951d00322b24a4685b927423a3ca5f8cc5003e131418288211f454e86334866b030e3314239804a9593547434d93a9102a3b7c0558ac903024e8466a552991ca348a1a2d37f178a2d1c1a28b78aa4f2ec45ed8bc1204a2fdaa46c04900961ebaa2dc8e5016d514e00f801d1315510e3ae875f1315504605380a50b72532433453ff86222dc29d4d51d0d362a6400f801d00964c9e9939442a2231314894508b8f56099410c948d253140be5d68bbd17d64dc46584cc58f5e31643d44af18ade15ac3d444938f5615cc3d7401980f2043c372801911ae2bc4211842129c634149ce93a888d32034957410f80f2329c08743d591e20e2c888410f80f246a403c886b021e0f5465d8cc4821f32ec03c88ed021e101c20c841708d211c4af294a92b46162424988192015124e5ba8bc109262d0a234c07911da579402c952708d21624371900b1ce63f244008d7f27da07f4544446988d24582805c5890dc62144185843527da1cfa234d093261a4b9405c8ac52a2e04740778373009e0c4412b8a78821f01e4087846908e2379e6f3900a88d30c1403c88ed1b42554c0fe8d7f205e21c2087c0792446043c234847108f2514ca548819294d402ea2d8b9a88d301e447695e500b2549c23488350b121b8c7398da11f924b3c798d01f1afd39ce476830b27da1cfc2238872821f01e40878471244623b4af284792a3a39cc0978fd329521624428884906164fb440594db0a0e4ffa739c4790d3652a42c49411109111e637186e7295111c6476900b1ce60162087c07911da579402c952708d2043c2c792cf08f2212c238830b15523cc412444798b1e4b3c4008d7f108e4fb40fe818118be06ea238c78f08e21e22087c85110920c2c3ff8d7f27da4b3c0fe818103761cfc3a1845108f2043c8fa908b0dc6044aa93c8ed072a579c6c0545ba8b62f8aa90c87b1166538667a901ca7ff13649ff5411a8223b7aa57c7c516c152a6a8b958b293f1f1497252af90f64abaa29c0a50d3620d2a01c2cd049d4fae9f694daa78f009489f5031976e2f1c8188b7aa7571fac3aa922ea703316c14e829329b6027a970c7bf2a2d11c623884a8998b33145b250c785fa554a7f6c75505361fd43ef4f6591e2348a79dc059051537c643d8d0e94af0c4452b4de5a7da4b826eec78b059a1e1a471d5b717e11a6e34d81872a3a520404e469b81460294a54422d91c61a6c05b4079845a01e437a95c89503106c4624765821a0d5a03cc22d25b601e468487651a1201e465d95ca8ecb32ec6f295de88ef03bc1a04079845a4b6c1168d091be201e423b86c311de338c37b85b315021d9437993811e7628cca5783051f46)) (q (ReplayFast.packedGroup 6 0x3e2437c86fb27ba30121a2c075241a1bec37c801b003a0d12231c75b105501d654880750dea062cad1840908c62efc4e78a558f6a2ef2231ce73152201d437a818b2b461024231841d105e0b4c36185971cee2374182902d10962144202857906de21b451c8a43130227fc65890d3233a1c543438a54947b1a1c2cb8a3b1472290c6b68ced130227fc7408e7d1962434c8ce87150e2e154451e4e77952201d437a818b2b4610245ec87b5139e2f5a58cc597147628e44f389810e9e32c458c90d29ce7062c54880752b462ebc37a8409139e388e3da8bac983f11fc55a4a9183162a4400c88d9234d2a465fa818b083a1b0c6f9882511ba0c14816884b10a215e4202836f10da290c4ff8bdb2b1a1c52202c44f08aa4b3c97482cf0362101252ac59717e22f7c25d87150e363a740908689161128f60e08137161128ae5ec87bb173112beb0f908a85f70bec5f3840b95222d6217dd51d17e907ae5d8818b831607ac37288db243d07ae257881703d61a8c9448edf11ba0bfa0f5c2fb03d639cc0c584af2a32205c2d68c1f0cd6503c94c94d70172102caae8fd511ba4ba403187bd2a2d102e2d684af183e39cc17d81eb102e503c7118dcd003a19ac0b59299147a4a5c56288dd118e101c20d8a2b22ce22ac3f18a5485f755fc0f5ce73095e205c36186f50df21bec46e82fb1f12483400d9205003a4c344cf89f503d61a8c9448edf05ff0c2c42541eb83160bec40b9299017254642d681eb158a5574849837b10da28e43fd89811d3a429c42f85a10b4612ec2f88c6b182a101c205950f22cd07ae0c5929901720dd44368a3914861fec4c08d791cee0dd494c80b903d6062a17dc8dd0316546440b85ad060a107417f88510d46317c17d84f50bcd39de2528c058f6a562a17fcedf01020bfc4254a7d82862bca0abc45302ae113a257ce23031616b4ab58a7d2afe237425784a5092e1284a2292e9283a19a433886a325120c2c6ed963b2b324f3c22944afaad62374abf8a7d1ce6062c2d694dd180a12bc33992890d3e0c2c1fb8ddb267e55e473b881d083e114c22781e903a60dbc1c3867100ae504c27d857917ea21b452189ff0e3a4e465ec87bd16ad4cfe1fb832308364cfc8e9c20108a512beab588dd031629f460284af29ba55fc2d686690cd63f54a02957927222074a6092e923a553062c6853d2ace214c27d830d00ad50160c58c0511ba55fc20d83e5030e364498988c708a6532402b88231082570253ed56b1ce6062c71185ad2a661294250957f11ba5114846941d0cd219c433986a325120c2c6ed940527aa4c4c53e541d91ba50747bc85871bb62124185880aa88b2374abf85ad0836231ca228823298154ceab585ad2b5258b446e957910465604351869f23ce39da53ecbf5284a29f443693fd06ea408253eca3b148635244ff888b111e54cc3f183d110a629f422955818b5a5894335557991ba062c2d695792b021a8c944869f0616376c73b563b830a39dab1cd4130ce158de3da8f27167d58b6ab5961d91ba2a02257c18b0c3a12baad4d56b2afd47ae31b91eaaadb20743d8556b8df61be4a7b93a6a1db4a9c5f390ed16bd53de41288dd2309526e02a926a954b2f145a38b790702526a232c37529ed07ae2d685e305f618dc07190931d3a429c55285a308ca17c425d81eb182952e61218282a8371d4c6ee54138ad611cc76e4c8f8726323a8b8c5ad2ad645c291bc23f246d4cfe21181872415423e3a98868a05311cc843452b8a6214ac38a4ee98ebe1eaa66fc4c508f9062e73990292c3a58b40c5881711b62302163c7b7170d062eb0e962d102e337cb1b82c703161d543f594d3097e57bc83287890fb652e4a73941307c50b1e2d680a5281e1a8c944869f1dbe43cc2c9884d057a0b1c1628c291dd202720c5d63719be58b440b961d2ada1a8c9448edf267e43cc2d680a70a2a062c05087dd211e04041f1941aa67f337cad4933f2c19503e94b86690cd6143c0bd8edf281d58deb16881719be58dc3aa87eb29a644e43c487db109a0f8c1818aa8ac6f587cb1b533fac5a205cb0e933f119555b62d692972812560299fc5ad267e0b9ca0493910d461a7c76f956cac6f56a4845cb9d0f822f8a66fd5a91ce658b4b0e881725c6422c03f87f10b2621341848cdf1195588e3aa8ddca11720b428a8c91211545c62d69170ac3b1b9437c8e732c4658747c444b98e9a12e2b11c6e52b521bec37c9622ac6b234c4ae5451a8a20eb2b18d17509561f7429f9630ac67587c3dd87bd0eaa1fac6298b4eac630b8c426562f8f7602e28dac633236958b67398bf52b5258ae5f687bb173d58a6184824105153a362bc8e8cac4f016c0af5625ac4a0774ac0562591ba388c2d6866b118e208cacc958105f6178c0bd8a6902b65152b0fc7b52c3d588eb0e9614ac43041c1ac561f8f762e6ab0ec82511ba0c147d1561581721eec97256138f6a2f92b06d58b0f6a02e2b04c30905160b34426545588a2515422a4185830a3b72af8cb9f2bcf1f045f240ab883e02aaad4c81d2b523db2ae7c7c127f9572e183844d04f60b42ae4c75d0ebe0272ad4c81d0df61be494c95a391ba469a711c8cf1c45507ea0f8b84ab071d4c24f8cd910d20caca464f5583ea3d52ab6c593109954763e087c3169d538e1319336a95b040406e549fabee2e1a9f5c75d10d1) (ReplayFast.packedGroup 6 0x2fca180cdd91b860c040538d689bb304941c9810303f2404a6e1c0a31ad30c3461bc39300aa504c14443018726015461b80f900364d0c180828918b21634ac24c3780aa0e4c6e1856987260154b14808107260154186858d190e13ec24a8048898304941c9805502ca15a464780f903ea30dc2608dc31ad2376494e8dd90982049464781f500aa0e4c0b281070dea55dc00f8d60a53b49ac27e853f2c5202026ecc125191e01541c9816501f215a461b84c103ea370c6b4804b098a49acaff82411b8b16340404d698c2e130ca5b44c1824a01541c9816501f20e4c02a830d0b0e0a2465584ff042213040244c3780aa42cc0928c8f03ea01541c9816501f237643818dc329f601541c98125191e07d46e18dd90e0630dc6b44dc3846e370c00e4d6980aa0e4c092816501f2041c57a8049196a50b46b04c378e0616d430a470989861304381c70300ea1c224c5c241060e32aa306c5490d7115a61c9810303f230da26ed2c7010105362cc859717710496092814d0726015426e80a5025207d4a1692b70ad200946b44569829a0e4c26e81f5186e049402a81e12bfe0d3c6c844dd824a05341c980550ad2546426e8e5f098e04cc010826d1a1513760a69519024a0e4c02a830119560a2411b84dd024e130c306860f131515a6092814d0726015408380f90206051c6e2943f0ad213f426181329b8b009411b890f1b86007409984c71ac115a6a1f849525d202041839566824b05341c980551e6e55dc0928e5f0992546427f84fd020e03e4a1f856909324a746c78132824b0e4c02a8f37029a04940f081f5013a30dc262810309fe13f429f8151a5d2566c040414d872601546e28f37029a02940a892e92b3256a20a6c05507263714abb814d0c5618dc72f95c12aee397c26495910266008c256858709f557066e280552b32160aabbc2632aed56a6092809d098a571a0a8c14d1b8a0e4c02a8f3702a20d64a998e5f024a078404e9303089a1314ad3c2790f5d160e264858309f556660a68dc50726015479b84950a8e011ca6c830d263242aaac8d3df094636faac2c4fb2b03151c426557997e22fa43da8bfaaad723740314dc582a20e4c02a830d190e32ac108956725d20e4c02a858d1b8a08dc27d8547061a213414482f304d9559eb0b9533814e028c180828901361132a8cc39300aa30dc27f84fd03f214fc9a1d2e9268602026e2c39300aa546409384c7098604a40238dc51cbd54661c98055061a0a24655821109bb09b405380a309ba53d60118132a9bb078421254d9824a07d480954c98ad215d43a054c18f0e3f2442984f5227151e62cc8bd4a8a7049c98193290f6551163aa8bf895bb0b34040495b843e219456e87db0a7a1f8245dcb8d12b62dda45cc8b91176079aa0ec82d104e135aa02c53b01014c46a7a9310a79f09443d8534f9f66215c1a2533f99f250f2805c07517f139de3e08b9e95ab39dc5d949ed87a227b2372c22f17c9062e3f88ad5109501d603a86e52016062cabe52bb848e1e228b0c17505b1402e03a86e503164584411900b118d45868b08075282e4e9a931c7bd16b9488634e93ed22cf090c64a4d2193ce34841b2516180ea1b94abf51498fc6346a818c83311813f763a9934e8317236c03a40ab83ea561203ac0750156062c91580189edb11cc26a4edd8c8a21c2548c9e10bf510260c38edc815701d40558409152248847b64a918156102420d88231fb9102603a80ab08122a442d9941d03d53e865f88f0316e530161308d868e2704a48a44409815601d454885b303d6498c2d981e103ba58e495d41eb8036514a055c18b03d64f3c3898409104e1d6c0558515180902ae0f593cf00ea062c38984090eb62a4405547138e2607ac03a882d1ed93016ad287e10e4e1eaa389c1eb152201d4389941d26191c4e0c58075152207ac9e78c05280a1d5405591610e26511499f841f22ce007490290311c761ef47d09517070e50b2a22c0752b3a3c52389c75517b22fc45c4887f1c762dcc8378a3b10da0de43898b5aa2c34584a0ec41f1e2902ae7fe8827015550165489405267e107cb06540583d62a4403a8ffd104e1d6c05553dd8432099a9e7c41b267d312662486c0a67f01d478a81ea980b01d4ac881eb97ea2f0499f93cf1be6423454881eb0b2e2fdca028bdb17160c6471d8b7527ba2d741bc886d24c228ec3a28c04a82754546555405a11a3e145f69405147651e44f3540591ba21b41b792a7061a1ed4b0f8ddb06f6562c59f841f2b4d4f76186838719d2243c13653cf80ea587299fc0751edd49c6436906f147548361ba920ca117247472188fd2116047c8f74c17982e2f6255ec75f1579486e15f82a68d9309141c68350897712ec364520d862249822e9c043007e174c567508b924a23d408f855c8d931b246584f898ebe09842494e779742122c5f34e738f6a2e1a711c47f097e2e2a602d06f17b52a4603a957e946721fc4e7c31924b51bee3da8be88df3388c5d746cd992a090c04043458d9a49c2089c217049d01d60c586f90df601d490680990036007402583450226006237ac75319890d1637d86f900ea0074906801b240a062c3618f89068a1bd46e694d90172007400d809911ba1ed4ac589cf10da1ef41ba9517158a0c3467449cf948627fc38a85791466205c90d46f580ea1be437d83450172))) (q (q (ReplayFast.packedGroup 6 0x1b0c18688f30b222b4490f88530a8e12b2970c045061a23cc2c88289050a57d41c3824ea31b02d403b94d7144628e4672887b231a3ef436988af101a3ffa8c6c07729ae288c51d8d67003e007400d918d14920c347d55101809602643d740b5816a44028efc7530f5d02d600e801f003602d2887c6d3110201dca6b801d003e006c0258099144628e46729649115d440697280b900ee1eeca6b4fab803e007400d804501320a24142836f070e0e4c1128ac521260c447694607945e1b4c887427f984e487205ac04b04fd01de00e801f0036011404c88ef1a2601dc03a86071f7a02e465d8ac5062202d49868d3d1d6629246e685990cfa21f496d92e52bda562c6178ce30e8a28fc84940b580ee32ec56280751f7a007400f801b0096011405a92e52c964b6473592051492424c087c6750d8a234205ac0770c0e02e404c801f003a006c0228d1325c101de04c801f003a006c0228d1300ee32ec5624077865e4c7400e801f00ee02d49f3958b274e1d5461740b5821e4c7403b80b51f7a007400f801b1492012c022964b1cd6481438390930cea00e49868629296d335e75e905880ef23bc03b8cd7240901de76b92e511de43fc849801b003a007c7d5930d2a2e012c365807704fe02e2087d51706e20c44197931d11de007400f801b143610340878fab21fe4c348498979023a26144c48d6713c228bc5048df31b9a565419e80e323624fc2087c01d003e006c50d804b021e09fe79f93a6821f007400f801b14924c74206951706e20c4419788ef0172043c12b8fbd06ca16644c291010e8a1d1cac593a70fd621c4617878904fe477ca604fab8c3e3eaab25c63b242d3eae2d58faa83f704140fd816095eb2bd43d74a2390da0dbc00f801d0036011404c83791a16288ab24c80d0f61386e70d8654a06f23a481b5647948e2abc9d356458bd215147c75515aa2a0a2a6b8c6231ae1590e29f85450e7d45be319916eac832edc3438bfeac7f53ec8b28bd2a8870c645c740478252049ca548046a6731ea4431933928852c967008de510422c92b1ec60f03c63312b1dc22d198a078c30a522d910248b4457531980ae140272ace551b1e04a498c562d90be0e0419e490387f61ff4481553f91e2495e31d9256a96b48c40dc87610a8a11b4a5a80809fcb16bc24f85eb24621e327a6c3872a7d28d60e28a348cb72c3c03a8b2a81873524676887d0b320e9444585c9057606842998e43120a01b449b89a9143e196c06180f306663f944f340c3801e030c7a6465b99da16642e4853309161fa22acc87d001e030432d91d10ab214128d8c631236158965d8961d9a7a2f02acbcbd72b2e2d5ab0bc3d11ded58367918b3eabff42643ec4d079a0e276aae5c9e914a2297432a86570756504a850d0a117fd571e5dd8bc50cf22ee2013c0271775570643185b90b765234130911aa9b7256483d40278ce62f1433c8bb929b6316c01355998eba5662ad4c32526f55666235923ca1a32f2c8688b54ab2f1f145cc55919776165c5d54e8b9d1601d47e7558594ba3b2c288558184ce1ec27e7cfcf029a2e9aabdd0bb27c20daaab3cae91771546619085cd29f72e8c2458be8a9b319f45d854739a7a34cc6494fcf829a3f3aa33c267092538066f28e00a4771d4c91d90d8a85b436440f86f4878b0fbc1e254218dd61ce2a09c87b1e36223c29492f983324a9294ed29d23e94b1e4408bcea56f508404051dd8c3e16ac8ee8c96a53b02940f18da90e61033e2d585e90216033c0118c9728ce18528f2c25120b14236108911a8cf71ff46d241ed8cf607b283dc9b717a62f7c33a8bb4a0271ba497c4fe59bee1fa27e1c4ef095213542ef91a29bb32e445c08b8516ca3f945994dc388e636c6578851a9ad3078c381498b97fa4ed44364807898a126427d45698102201c7e1412580aa0e4cabb8049061a342c6558261013207d4092856900f60b3415f82cb0486572c22b95a103c2106420f88e911e618dc315815f022203548f2898b0f4e13c4b04498b80463b8c0f2840709f615e441e87a91e7e1d145fc963b211a42f44598a5d14b6297c5008d4913fe05345da89b72af515a602a8049061a0e4c6858cab04c204940fa8081049e15a4ae184c5093213ec4c580ab08ae07840da815e9317210c88b4569872603dca6c412580fa01fc2c6824f094635fcacb84fa80930e4c02a81251bb20124abb8f37131602041868d0b1956130404c81f502be03e42b484c52b8513062c68583103e5602180c86510ce11f2024c04907f6376426086370c7a0e4c1868df31b3e557c89b85410d7101261c9830101c60124193830d190e35a41a946fb976a2f145e986751b6101261c9830101c6015437d82371a16012426086410c7a04941c9830101c6404c0fa86fb04f2370c0f48dd926860154a1686370c5630dc179907b0ad21634426847508e61f8c3f785490cd22fd49cb90bd2af226dc4458a5313fe1c5c60b4dc3898218ac31e8c37014e0bcc1788703119535a618080e30df609e40928393202637649a18445186e0bcc81646fb824a0e4c8098359088232aa180c4c10c5618dc31e86410726015418084b109e250b418686fb11ba3e7461b46fb8df62f0c52aca55177d1bee37d8bb317f62f749b9868713211bee37c8c170b2e35a44ed8ced0b9651cc34386fa9ad340bc65887b50d96) (ReplayFast.packedGroup 6 0xf22601c3111805316e94b8c5b01393d267a4905c99ab16e466a55578546555a207c811081e22c2b17c67923724022ac3c8f32b0d44d63a691348097107c20e804aac2b16c42d7809d10c64ad2afac4c52b2b125c27b558b8eba134430886e92adb1854b1e8610a60b4694982555d8f121e1c12384a70101545e08486ad0bcd4ea69d4801aaa2b0b3412554d7845a331274bc8671d2d52de99484d300360f9420c81831ac9371e3ad853d2132371aa46c88b17fd4fc63638baaa7d72fac5eb86c717954f9e1808350a24710641e342eda2460bb49d3c41900354c362dd85b901394b9630c8613099619327c3c1e51f0d4b869e5886c9a3b1d4c93c4a2d96922f1c68e8bb693ef239469b40a18b3e27da04fc0a1050e151c2a48a2d070e027c95bc261046e4a061868282945b04042d885ea876301641d8409f945a027604e809e945b02842d793ea905725440f84287870e42a497492b681430e1c4328325064e52341438d510142127c2a392252686041c1a5882a81430c9c1928865291a219c1c3830d014214f42a48cdf0bd6041c1a58f3a814335441438dbf061a4894193832510ca5234433838725d24d0c04081072c5201642628cdf0f5228b441b9280813f028404f801aa503115c0eb8404a00f2ff45a28bd1171a2f0c369859f200e1d4287ed19b147628e46a48ce511164a6c5e24287a5020d2c19288670212041c080875b070e5234415828701020c1c1458059098a337c6e3c7c90f5120ae2a38497010201646e342878eb620ac433853d21fa11f466f87a700b20a1a940c75b25ca20ac94092e0a5cb219c2d885af287208dca4652e1ab3e205487e526f8bda17ac2d5864aa42f34048045205a42e1fac5f58bfd240a20543ad87a90962424c1288bfd1ba649ba90bc30d25ba485c40a875b17fa213497082510f5212c42b2859324df04946c78b49178e0dec08e886d14d628e442f926ea5c30c3440a884d25ba1d6c3d685650b261f6c27984ed1a160a1425f8387149d4b7640a875b0fde213429b87d8a42f23cc90b529982f619ba94ac2512125485e1869216a43f1fbc2c78848a42f20545fe884b10a216443f58beb240b1f045d251e9a59e106422951e38c720164a8a828898bb3a2c5e38f1918ba581a8c3cbb70cfa2f52880c821103e006a87bc73f0e7a164432449838eb6207c46e8983256615b4a4492dd1919424e3ad91e29f572fec77b8bfc9cbf237c8d34e5182e2006a717c3191701373608480809a9b1b1c821899f228934c640e8d8e9a4b34942a74ac58b323aba524c97f197a28ba4fbc6d313ee25fa523d2892ab9288e115800d155a0cec0d090f691f323e48aa845b0b99286e4d08a4a94131bfc37e804a93eb00fc0209058933f22bc17088b291530e241fd84508d770e4c6a64651a82e235c717801b0dde39421ddc7550fe6226c3c385451a61081644f86b1207907ae2a385e2817f178c2f385470d7502e667289a1040902d646c8e2f1cb200768f4807680374e9c00e801b003e012c05c875b2201026629585c8809700eca8b80770f7a535a022c7f30eaa194201dc01b003e007401d83871cbd00ee03b94d7158a0dd4562807729ae288c98e801f003a006c4368a3b147235246b38ce5017e28248499217143600ec1f383eb259e0f446e68a57203a21ec52487e3274e4a242d6850f25c619bc36183bb115e20343ee403b803e006c00e8ac5017e424c504803b00ee535c4368a3919ca288c98e801f003a006c0228a47115d0116511931d016a481436186cb261a16cc0f5403ba74e02d4902807729ae288c98e886d14721fec1889045003e006c00e80bf242e286c51d8d49141229c46b38d6d009627d4022899f0076026490f8407115222b418687ad1be602e46e6880f050a3eac8258925044a292419d83dd1c86461c29187b525ca5434ac588650fd6369290fc01f003a006c90f8a4790f637cc523521f80ee535c4368a390ff631ac98685b319ca22cc36181eaa42f01dca6b886d14721fec1888a7119ca28ec4c98d67003e007400d89f50076220c60d854f081a242c85d880d208a35ac6089299129625b405c81c704b246361d7898705660a3a849d0930726007c00e801b1cbf011404c8d0a817f02d4902807729ae288c98e886d14721fec672801f003a006c01d864f11021b1c6938707115e101c17083110bca1d4450d8e5f21260e4c8c68a4707d602fa8c6c6c71102290c4ff8a3919ca28ec6a486792096443e2418f2996121c5a72fc07729ae21b451c8ce511021b1c457880d130228ec676801d003e006c0258e5f243a3c8c524930d0c2e4a6430e9614944702d4902807729ae007400f801b0096011404c80751f7a0c34ab68289050a02e41b78387072608943dd87b5158a424c972958b06222bd452484a509fa288c30e8a391e524c3257ac6750b3233ca568c867252902d605a930d15a24b9403b94d72c5e23cc18680b5261a007400f801b0096011472f80991a162bd49938285070e218c3a9824f03d60b34392885295a3007400f801b009601143119216816b0c3405a931d0132237c03b94d7003a007c00d804b008a0a24142838715a24b943dd956d01712b462c884fb10a61e14a0140b5803e007400d9647016a229c03b94d7003a007c00d804b008a026443d8a23147233948c692e1221e1ec4504880d115e)) (q (ReplayFast.packedGroup 6 0x98465a4327864e4ca491e4dad96aa1b4c5b148a191422cba399c7331ef5351e3578cfc9a5f4fc45d44d2196aa16645a84ccd80fe01ec35c955491c31efc5e644f5ab7a2eda196cf852d06279a195c0a5014620d2070c0e1013904ce66695c88257238409596811bde367a095d68111c20cac41d812b118610bc439412b86560c3427a96810fda20147048c4302563e541958d9f036e06cc0d6923111c20cb465d90bd0ce604cc4388bc1217a2fe47c28fcf258e2dd44f389db1a422eb4a658a3f1a5d3486b078a0519ee38e4aee848b1a421ee48c84d21965e19045a74133861e3b8c9ff839d1e7a0f241e6842f08320a9c43c80210266589c3208a9f163e2dd45ed8bc1168604645d8432d89ea5a043f688051c12310c0958f95065620ec33988e110e632ec1b790bd1f9e10bc1cb88991dc65a0c5e08d2117d60cb45db4d219dc62d0c74e89db13c633b47c08b751c7256f4690451f89624f3a095d6810656211c41d8d9f036606b44028c4309ea1fb440188e11a6621cc4388d09060a10bc6f38a6502564e7c10ec7b10f520874133412b94ca147c82a801b03ce182409593030f510cae684832a989b1b1c5ed432b91c213d4b4087ed100a38241958eb3189a351c6cbc01b0e0620946444d479b3e06cc9188cbf883e114a626cffb18f913c60d68e650792087c153432bad0213d41958cbb1bce1fb427a8f8511c221c44028f951b3e06cc6218e092462200c31486411f9e42f4a428057215a4b1c229955323d2101c00d858710a220342b98f1f09f60c3c9488dad1c0511d65c8831316f50cb66a38b7a865732ec470887306de21c4b408d9f036606b44028f95188613d43f68e09246219cc1958453080e0cb42f786291d6611d4406910108323b8cb41938d176213c42cc90d089e313c45b893eb226622dc6268e3689e32dd45ae822f19e62d0a23acfa3014e134c6de87b10ebe099a196c645065a21442788f98865b101c406881d220242f420c8ee32d063ed4ac288b6865721c4439862d21ba054c7e7847510ca219c187832d29160cac91e809d0962133c7d1880d103a440485e870103ce101c5fc8cbf258e3c7a65fc855197e2f0223acd97004a1d7443484752479365e6cb8f3910c61d7c760809c9e7321a479c923c865b21941968d9722361ea417992c4ad072e2c4428bcea8f351e45db50ad9f0a4e8c7718a0513c239ac8565627ac4e19128ebd1d717955a06470889b113a33f447088731cf310ecaf544f591c21ff427a88730876227227ac7fd11c2214c438889b113a1cbcaf581b907a6020427a8e7885cb0bcc172884aacff23649564d95a34e3654968841f003559f60ff88f308ad59ee2a482cd1dbe35fc4055679860a107422a5677920630ac6cf4443909a110c4244f7b9ece0ff47bd567583fe23a41c483fb00c6115c615830b1b3e3d9cb37567383fe18f43a156718d565402aedc3252bb553ce1c694f2acdf0feca80460d913e183444e50e996d643a4365807516f559b608e83771d3a3af42a74fdd89a23f72afdc0250eb257eaad3c1e50e0553063a98cb3222e21c48d084ef29821ebcad382c523720922b35c75904914dae1928327013903f607e809c8de313b49b546ef8dde1bc2b34c2510925599e2ba87029917322c30b566588d648ea768d6571da1598675e8f22abb70c8c193917b08da0272022cc810a8a0112378c6f1003555e6195809c9b2f135497f8d96a8cb15c40f1801a95232a44502542f804a1d7c88d53c797e648145fc53938fd6484615187550f0e597c6cd89128927124c3d7911b27664f1a8dcc0250042570c3c451079032206c00d4fb598ba2dea3e4d657211d0fbe8dc888a80671fac3f78edf0fda206c40c8815106e20ec3e48817003600cc1f78bf117d2075c22b87b916c250941ca8bfa9a1f0c8c1e643ef902e20543f68edf0fd61f2440d881900361fbc01981d7107620dc40687e307de2fac5f984571a1e3ed403192109f6b2e445f98beb080e2dec3dc8b63072a41d4b328acc9a1f206c40c93a687df205c40a87ed1dbe1fac3e4881b1032006c3f780331f6a075c41d8837101a101c20c84571a1e441c1f787e327262b345b853938fc61ed49c98395285d4e4e3dc87e3159a2d2a883cb870f6a2e341ca95da9a1f21ec40687e3080e343c0eb81e503ba19cc0dd93931512042483d4fb583ae20ec41b880d080e2f8c20c845707de3ed4031838b220d3ed65c487e328c90fbe5258ce5208d00ce0eb81e5107620dc40687e324624e4c54483d1080e55e41f783f9259e109c43c96611f6a18e431a91e3006559868cd907b2cc10fbe8cd8bff17a62f7c5f48bf10d8e22dc3a38a5b2cce279c18c8311171e0fbc5bc56678b3e16645e28d3d176959965258ce511625994a1a5579a3360f442039579111a292c67288b117d659965fe96638f6a2fcab30d2af17d62dec5f98bd5176e1d1c1888ac4acbf218cb2ec7db0ade1f7a815c8292055596e3ed87e10a7a1462b2cc56b0fc1595e2db85b50139595646088c31f3e594e0f2801a95d317d42fd86c515d1594653483c8ac7f15142f452f9820a06e42f351898b3246244fe89fb184e35244f2963f1f2232bc7588f1b074a195c58b92f8ac9f0eec5e752d19b2a2314968964d8dfe006ab25c7ed179d59264ac95290d6d591e3638ef281ff03fc04e5297a59e) (q (ReplayFast.packedGroup 6 0x17bc771811d16ca0dcc5be82c71a462d34a4f804f0ea659a453c42c7858e39ac16392db21f62dfc5998019170604ac5c7867d058e34d45c088d119762d92163cb7d21f62dfc00c8b830b320b1c5c4812b171e19f457a8ca72bca2e049f084b70bf6276c6768e231d0d2bd616390fb00322e0c5bf88ef170a58c45998cbb10e62d94771836f15ea08942aa8b8aa8f7089460150fb971234245a688ef0f7e33045be4c638eae0272542c6790d8a318c54242c7a1f60b1c5be947b0c6a3602163c2c717113aa67548c02a1f757445c48b870e8e04ac6d586410c5243ec31d8b84a1f74d3c5bf870d19763b8c87d5631872e32e22acc559171d589e46a8d3ca7474e8cb41534f971e255c03a8ad8a4cb2604672934e9c53134c3084e0983420cd4952455994fe166433a85cb10fa223c0d085c9111614cc57f82bb1c8638a44a4865508ba02462cc887d0cae19542ac81730122141269acd35170a499431d8b811e9e1b4c5c84d358d8e1b145c88d35170100ee18685911ffe214c3f687fd100a367c704958703fa15d47f4845305ea00eab07cda10ffa33f465988a504863d9aaf4cc9507f253caae5c6ed025235c2ae4c6912b8703b463f55c181c60382adec86d147635243478d0d0a663c6a496c2911259566636881c30e2d030e67680c306414e8e03a93a2ab2f1bbc46253c18eba1d7ca1f41cb839607449e0558b83ee1cfaac4c6330bce49f407d558589c21722ac0c10110d10eae43d83aaaaf34e14ac4544f8bde513a51ac075146955b640d9630aaab0094acc50b58b6a42d27ccc0251f3109ce18c8272881f220c20754bf8b665702a0ac183297d4a46b2b94149e2316b49484a478b6a562a2d8c5ad148d0f1619183c482233c449a341018b5e044204ec101013905f60be809c82ef05dc04e41838306027207bc0f7013903ee07d809c81f303e404e418983120272069c0d30139036606c809c81ab035404e41118b620272068c0d10139036e06d809c817b02f404e4023804604420c8c02303210636011818c825f008c097402180420632096c02102594f6651d8d4927b153ae59b8b3b074a2d1aa65cb550cfa2d428a0c3872281362e08286ad1b1552ae5b58bb9178e52ac59c41b197a62f7c3628bc4834f06c40d39556a95703bc7a44ec19d822eba01cc67d007142d685a861085ef0a8417b4c35986a04baa27d44f0bf238cc08e8b34905f235c46288c3105e1bbaa42cad911152b86570907301394d8e9b18baea8e72ffc5c78bc516c259b45a3542bac822f829f8d42b16d54fae3438e3682ff05fc04e53b7921e03f41a9495792ae41d45c745c58b8a2d2a9cfc6130c32188c26b4c4b8b2e312c436531ba9024c6c6485393a68e16029c7c5971ab134362cb8d0ca68f0ca4abc53298c46404a993c3eb016e22742a48451089e06cc1648080a607104c82288b48aa332c474387170e2a416c0f7855112a226ac25e4a3d947228f4672899ea5bf067c0d28716a5a7027c6295291820a1a8c2f34c458cf2591a35ac6b507e631147ca889a8d6b227c35a903ca477023c04888129e531b2c4e68ced184e33946ac89fb1d023ecc4cf8f28a3ef106c2284127824e4c0a1b0c361067546de268956ca3230094268923aa2830fe4226513383ca455a88dc3951b0223bc186863523c6029c7d14ca98c6221da06ec86519520372127d1010f610616a01824f00fe0f4a085c5ad030a19c49db810a8b77161c27f41858b76008c0528184a1f72ccc5b2945f271228fa856c0a72b0141564328327864a0c9a100c457089e075c100503189a2383a808d01100ea04ac9cb5011825636527dacbc1168659842884d93918a364c8188f2f8846006a730cf2f0e3536568428bf698f30f3479e82a694374b1c5fc42f185e209aa301c6eb1181180664892df0f5516de65385b30b5604ac83d86012336595c2ca88631a12286c2db8b6d16de2da45bd8b790d8e48d47a0879516e916de4778a1b10e60dbc2da886328e6089465385b30b5604ac83d85950b6e2d1c6798bb48b6f16cc2d58601194e286c47785b510c651cc112887306de31e46d586030b6e570c3d78d09025641ec8cd96570b2a580c7308d95246a33cc59d8b330d8e1e545a14e6196fe4e4c5d84cf3862233ca63ccbe1176e2f5463c8b489b2b45045ec4a1b8b56329c0958d0929561654300938d0b6641ec8cd90d114362bec55f8a7b16622dbc5b48b6716e21b1c4da8f912312309ca7595ca943716cc68485ab21a2329c09594ab0c024e3483d919b143636541b88b4d16ae25c62068970943716cc68485ab21a2329c09594ab0b2a18049c68dab0c0641ec8cd85b70b6a595c43388631cc257a46de8f3f264e1ebc20c821920220f3c1e8816b2b2e1b1cac48a1b0cad3cce5ab87c517ad398668487911bcd3656a558d9507ae527a6cacee31e8226d47308e9099170c2c1608fe894131bf47d3482d905a20bc00d460191b2365446c8a090c0221c263cc31115e9282646c88c5083e107400d8e591502101c2d58c8b141216cc5f68ee311b2348c5d88b5d16862f3c5ba837d243a31e46334c8b91b216dcb2b941723ee189437592d31e66322a504c8d917b23ed49c78a089f6b2364462804b1cb22f6a7ccc759268d3dee90e8599236d3ce66138f1f97622f6c5a18bcf243a2dd2760cb41179a2f6487d8b729d67) (ReplayFast.packedGroup 6 0x34ae7868bf50fc623544248d2b17b6364c9c082c69b2723546c985672ca94e067868bf50dca4dde65d8b749a573c345fa88d500ea2f3c53a8cbb1a5646245d88b751dc62f04163867d07ae57944398b4306de005a8c4c8db22633e7c867c6ef11813c368988bdb219e20745fc9377101a3c340529381037a5acc51d8a39231235246728bcf183622bc8238b8b0d9e101c20996b72d0a412c5ba5131a19e20745fc93771e1a1f8c47981f7226252fc18688530b1e21b41b7837508ae4ba45ba54bfad4e2d72898c1f711e620340de96b30fc628ec51c8ced1a92339460d88af208e2e2c361841310821cfc42986730616223c8d293ed17622f3c19086d503425a12420c1f711e621042c791e8a19f1f8c8678bdb11e621242c895f0a19f3c343f190cf17f201d446e9693179e22ac42486c30cf25a042bc913110d9433e3868f0d0fc6229ca9d8bcf297e19cc3438bb10b5a433c5c5968717821bdc77e8b9f2d721dcc11350cf814610640c396b70cd62dd4b5190cf178152fea9d8bcf10f6229c3868f0d297e21b451d8a391a92339444796b507a210640c396b707922dd49a390cf20622f02a5fcf0d014a1f8cb40837b061a2d0c42681250406164c2a094bf044d54ee78680a523124e06436968106f62d0c09295f0a3131b1c33c887b1472290c6b68ce513fe3a0424196aa9e1b1f8c88089d52bee2fe4b5d8b8b2312006c9c08bc1219e579c5ba8b9f0b0e54ec950884d1e1a11248c18db4a703462400d91010fc627545ed95f717f24e045e784d31b7a1ec43af82671e1a15e42b38e3d267227f45a18d6d1d25462688087e313aa2f6c44395f717f25aec5c59381179e1b1c33c8305109a15e471e89fd1ada21b41b7968106f60dd41318b4316ea321ca3f8b9f23122ec2afbc8dd2bee5a3ab5dc7e313aa2f6c9c08bcf22021b1c3a88a5f13fe46045ed87e32d020c3442685791c794e069c095f0ad6b2e2c18c840d17b61e4443696b514715ae63e38b5cad6b1fec92896b4a7031f8c4ea807527022e2cb438bc117f210345ed91010f22132c6c787b10ebe0944b5c968104ce42ec1698ecb14ba5ad2b5cd101061a05c442696a58b0e006ab43cbf927f2433caf3918116ea2e7cb40837b00922d0a9c0c7e322024e0420b801b2bce2e7c2c396a52a754e0603a87e313aa44049c08b75219e2f042d990312d724d1c1e492cf0886163410185410cdd433e1ba937717f22f6cb5993f91f8a24344368a39148635b467287fb130249944ff8e81133e27d486796850abe2f9485387e716514e063f189d522020c8c1f28c1d078e0604b5c9381014e579c5cf92a10b0e5a1c93f538180361c0c1828293270221342a08080ad73440481881890ebe36f4a5456b7830e3072b55d6b320865aaab5ad3a31ad622ccb5986d12d0a01745718e2aad671f945f256b18ae215ac33456af85ce006ab56c6e90dda006ab55c99f2d095aa6880809b0f615a9e3e18be4ad4b10dc4264f0d861a3c32a6fc8dd29bd5a8e37b86f300355a864258fc910691b96684968116ba0f5c189839d27465a845e786790dca0d82b50cd09065e1c34b4fc07513695a761398ecd9d9a35d2b4dc8ef0fc632f4880968f1092212c0538565085e10ec93f87b0997b4ab45fc8bc1023a5a0465d8b75014a106465e8025285e1d7c26a82510f5241644068ecb14ba39c265ec0a304ce50543ae923d0f5612c440690a7197a39c2b4cc0752d2f32ec4ac8d09136a0b1ab4ac30b23492756479910113aa5a3ab49c41f26255a4647986e90dda5a3e880801b060a212ab46cc070c29049e60386150c2204a409394d6980f218c6039656ad1715042c9404789a2134c0235689a2022132b43c30d10995a165f287e714615a065ae968106f22fd2b41c63d21613a2636d8e88ad0332ec5ae837116e959a647992e908a2113c0fe966186160202afbc8dd103a21242b38f6eaa77161c42452ad91ba207495654c1903a32cc46e933705ca460aa4ac6c723013aa675481db00413aa606b81db031938a630d8e28997f07dc65f4dd98a8a12aa69ac3750622179257ad09303161c9a3b9c30d1156213447982028c8307fc47986ba8b8f1dcc2e342c79b560b1c6ec8af50c524e2469a864116662dfc65d8b651c6e275c4888d091d510b1e6ec8af50c524e2469a8641166618ec5bf82c719762d9471b8c2714a223bc095934f171e53043f1953a95eb376457a863f0c5a51ee4778d7695eb51ec3128b8111da32ec6ec8af516fd51ee5998b7d2bee29446ec8b7f058e32ec5b280ef11de04ac9a78b8f2a761f8cb3089d7122251ec5c38b8b102a22aca4a547b858e32ec5b28dd916fe1d4ca3d8788acc337645bf8d35058e17447ae847f222e2e1aafbcdd916fe0b1c65d8b6501de34d4613897b0ba23d7423f8b8728f637d2ae8c8430a01376616395d10ea627bc5998cbb16ca23bc76b8d0910e221cc69e84930c620dbc5c093e104a22e1482c898913c23c8c5c180751bb157465c38ed71a1257da69acd3516fe29d4ae856478e0a0272ae8cd3516fe2e140958cbb171e19e45c180751b56187c6ecc2c70c722e2c79f8dd92125527e31c8f529bb312c41288dd8a1f708441244d358b7e34d4386812b28bd34d665d8d349c474dac43440718b9a01c40a04d35970a34d46538b809a6b46a4652863f11e22bd65b28b3301de))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dfe1aa8f7f06b13efe07a800d2bf13ebe2d6950f209a143c3f7869f0cde07140c44fa7a68e423a7bfc8651fca4daa631c75918c53cbe432936b1a07127c3c643439a060d0a795c679299d3ae637788789ca725641634c798f161e3c3ac87571afe20041f4817d18f12bf67a98afd2521034e06988689a5347d4adf84ab0bd1265ea6c8bce92331d6c9fb48d7836a0f2a417c6831239194617a93f28c7707dc00d432d9a5232ec328832d298e18ec46b8d23294d1946196882f0c4a18c431d88d70ea610746918ee6865b265c16386250c6218fc03a832d17722e9c59c865116d60dcc586812b17891946312832d0c762e5446b8bbf1cfe100e3df8b52865b265c41784070c4a18c431d863f11ae0cb44c289db1a46229c7458403169e2cbc48c8b5a88070b1c18c907919761bd2196c65117da18c43128997058e0c644538e8b00ea19445e6888513ce1d14196882f0fd6100a328c32d132e0b1c4178407114e18943188e8b0c7618fc46b865106323ae45a189e3023a3e041b383771a462d72328c7eb0eaa100e9cc86ef1a090cb63128997058e229c3188e8b0c7618fc03a832d17362f8c59f84b70632394c32889da865b1894318863f0c76265c16388d708063dfc4538e8b00ea0c647958f2f06593dfe4538e8b13b6513c3618d051d71100e09582c7114e3a2c03a8b9d179a2ebc5a09363110a122c18c95dd08063e144ed8f2f9a0a1b0ca274403975e33b4196935911f619cc9b1840316e53cae4ed8997058e229c31286311d1601d418c86518ca20cb24cbc82f0846108400d88d70dde3e9a417c997105d1bd61b88377166109962498ee7014e028c1328c9f20d21bd2773d11f09253afe5e78bb116862dd45ae837d16193ae65cf8919168520be163882f0c7618fc31888d700ea04ac75c8bf717da2f3c5cf8bb1168621cc1b78b0d16ea582cadc4eb991ae354a58fcb3b01de2ea24cbc8d7292e565a43ccf2f118920d633e80c28dcb130caca46d98ae620d21c8c5452519053675c8879173e1bf45fa8391029a187c5e084b70c7201645a186d916ea1b943df902716ba0944689414d90f21bf45fa814d1b02379a43cc6fd17ea0e4475c86351b023eba36cc3910dfa2fd41c586d91abe2e7a36cceb90dfa2fd41c888bf17820e2c37288ef20225acc4cb89f314ba255443c8bf90c623ecc36c899f17b63a04b4249978dfa2fd41c8899713de2d0a4cbceb90dfa2fd41c888bf178212dc37290a6917f187c7be439187222c7c5cf43918dfa2fd44cb838b1762053400c8bcf0b3219f437288ef20223e147358d3316862f0445f8390963f1bf45fa899711de3ae473f95b8932f1bf45fa899717f22dd45d8814d00322f3c2cc867d0dca23bc8088eb91f0a00745e088d106222d0c75f8e6b26f1265e5ba88a7132e2f6c37e8bf5029a00645e78bb10dca23bc8088f85153e1f8c773880d10922b8c58f85790cfa38f44fe89fb184e48740614ee78b3219f44578ef714ba309c50083330641265e37e8bf525be265c62bd53f08e1265e5ae86fd17ea2f940a688ef0fc6015c3e28b9f0b22265c31d8ee7109242cc41a46e58dfa2fd40a686c30dca2fe462b8019179e1b1c3698bdb17822f947739241173e11c4a524c578dfa2fd475c8c5717b62f943188d811f7d315e37e8bf50dca2fe447786cb2c391b9636186fd17ea23bc03a8bcf15020b1c7bf8c5717b61b143728bc116ea187c7954c578dfa315c5fa4f7f8dfa2fd43618eb926562f6c5f28ee71efd4cae03a8bcf0dfa2fd447786c5003a2f0296fc6fd17ea0534735961aa3d7130c24b91ea8dfb584c75c40c98d8a19e451d8a39148635244c089ff111e0aec06441c18dfa5932064c9e50b3e17e496f87172a96279c32b81c10192390c1d0932aa09323cc1868f478b22214a786c68320913ae60a68bec9b270dec5a14ce38dde0c146714d2ba34a46d2671c825109532f62c494de98af18c46c08b5d029a2f943dc8bec8edf3e445f2401dab26282400e414d9e1a2fd40a688ef0ede2d0caf290ff2d311dbe7868bf519762dd4188876f14ba25ec684968116ba315c5d88f4717c9315e7868bf514ea2f6c62b881d17f2440465d88ef1dae26d469e82c717824fe465e476f829a315c40e8bf9101a3c345fa9011183622bc163895911de29d469e93d6829b315c40e8bf9220206f44068f0d17ea4044b598bcf197623bc5ba814d16861dbc5288a5d115e22c46f186d508262f04b428d3d1d6a2ec23b7cf0d17ea23bc4f9876f14ea34f45ed8f2317811dbe4bd8c271e1a2fd465d8b7506e60c445d88be501de19f42cc8ed30ef6173a0a6c8871e1a2fd45e78cbb16ea0c444778c57103a2fe440690112bca43fc6718bb120f62f945e0814d0ede296c6f14c579e1a2fd44778d2b1e1a2fd43f188490af2315c1638d9326ee3c3475c8bf4a6ef2fe47868bf526ee2d0c7868bf52a7634249c0553b910e3c345fa8d3319822f045d8969920f64fe4468538197b63c345fa9381179e256469e887317824fe4b4d53819e1a2fd471e89fd184e27cc90e8f232c49364e7868bf518ae0b1c8088a7519762ec44ac8b75179e0c442cc8d9316860dcc0778321139a275c4e589111da61dc45f24d939e1a57945fa4c579e1a2fd46958bf9081a4e045ed8c572bca2d0a62bcf0d17ea32ec5ba83d714ea2ec462b8ca71781) (ReplayFast.packedGroup 6 0x1f8c3398ceb0bd60dd42528c9b160608943c487530f762c12675c0e3068208943c4878f0eaa4d2264ec467160e359c6a4887f07ae0c4c1ce8c9d0b3e2c2c66e8b13111e19cc8d180e319d532766a48c9d15993cb63f58a30993b21fc18989e70e8a1f8c1ba8d671e5a326a233cd491e06359c3438b1308ce2c8c19395e515e5119e6b383d70626119c2e18cea88cf327418983d70cfa352456687e31ace33b443f89e71f3203a41a082250ee22c5c233878e9f3321fc18989e71a922b34042808300ba264c7cc894d12de05d410693d09f3321fc18989e700be359c1eb89611cba0dd47bb4e5d8ee2472264ecd490cfa196c5668085010601744c98d6710fe0f5c189837f081a0cf4a778db301d2170c0ba89e7129e32741064dbb894a18bc2f485ed10c619cc9eb878c9a5301d4569445f88be453a68fc30511e607fcb3e845524624c7a621cbb717fe19f45958aab15de030a520c07f00f61afa34dc0752441198624b8f530bd112ee72e905888ef41cc04e422983120f32107c075041e37cc5ff420f80ea5114443807502c22fcc23b867304522ff41078b7b10da28ec6a48dbb18a6246a107c07502c208a41078bfc845301d46f48c430031083e19780751a52083c5db8c431a3e4ee2107c075065e34a45f08311110e05845f984770ece19cc5558aef0c9e196c2df8e3b10da44345c88a3b148228e45218ced1a92564c4c089ff1b76402c9d594d3003606f420c869b0d861984b5187150e2e28b43ef8bc71d164dd42968135051a12ec7198c4b20b644248828c15165a08a41074d2988ee19cc03a93ed0d3223cc18588011096214c7e4873510da28ec6a48d291082554c00d491b8f7a2d8a0b0c07502c237cc910807517fa246c3a984770ce62ffcaf7928910da28ec6768d491b761e243c38c53047e11fc9ba8a65247a132c7034dbb80ea459a48dc75300ea4fb412395e682c3246c03a922116f637cc0b08b490ea611dc3398f99176e03bc6dd52219a1237a26ddcbff17fa21b463f8a3b10ae33b46a48dbb0ba13e663a992890d4632541218f98923701d49f688f306162004990884a82c3246c3a98f9927da1a5c34e88f303fe37741858801192a56cc42989d503c21644397805b1c0e008c0b04f9980ea37cc5ff8de917fa1d4c23b86732772347c747886d147635247cc8cb322cf1f8c3f5939711153e6603a8de917fa21b451d8d6727722dec188822504920cec19483d12b7e402a68fd2890d46377440083e7192a127c11e82bf03124d1c1e6491b8ea6246c621d2890d46459a48dc0751a122ff45db875308ee246c5ff8c4322424fb45f0886d240a049451d93971b7a41bc5e34c4380ea2dec684807518863e643a9891b17fe2ff45db9205244236f45588be1003638ec0948d1f172213440c4934708324e82621c0750ea6246c5ff8bfd176e11dc5e39205272e48849388be088ef11dc03a953e88ef01d49a98b7b2a1e19ccafb87890486310c9f6928917fe11dc9d78bfc88ef01d45db8789044a2dec3c3895908fe0b1c23a83d71a522944613897b26ea11dc7728b48abef01d4a22550f9bd22d8c1bf8bfca6a70dbc03a93532a1e09146f48b6306f22ff2a87d34d06b248c43c4535380ea4d4c65d8bfca6a706dc03a9353047e091c122808116c615242a283831692543c3c3535386de01d49a9835110ca579ea9f8788a6a748c49a9878eabc30de45b153af80ea0cbc9da4cefa61a4ebc4de866e86670ccc67754119d1e5042620c187188156fea6993ab00361064831869aab73094c1b4412d9dfa33240f1812cab2b4becaba559399da352475a88572bc154fe3f58bf8aa77089c3818668aa1f1d5c07c431f8e960c7c4e550a1a33642844478bfea5334c340dc81b52532145c07054df8d2e061c3738e24a99f03ec2f44d299a522e42a63c0250ec64de2a52c2cb036a0202a4bc81b0fb60a549b351d7a3ae2cfc7518bbca90f466c4ac8956a7f3378c5e04e538fd6394a9c6ccf520b9394e3aa8e52a2b7162c2518500a1970f8c0538d9a9ca71e243c38aa9094612649bc4df98eaa432c3f995f30f0e366c2518499014e0f8c9bc4de9a71a04ac5ff915b1bd22d8c6d58e6b25b618d41b88b49178e2edca15831101de23446fc90bd07ae394a9fbd34710d14446888936aa2b7456c9c6ccbb16f5456e5fc938d0eaa2d8c1978ba50fd61554554915b0fb54d8e24f9392a0eb4d8c83a53f3820e30c2694cf0316f51cc62d5861f0e6218540f18d289bd329d4476887123522e945b18de916c646a45d2863f1692013c3128e8b178e2edc65d8b7b271a03bc1be87530926391423f811d00e14f5e3f18890a79303ec2f3539983ee47a29c0c1dd00414de63ed87df0ade14629bbd5ff0f514d8e4ac919aa6574cac99b4d079a0e32c2995c635265e129408082111be93f6e5dd8bc916de3f6c59e52df8ea6314a75fcebf058d0e462d5861f1f1e0e442f4528590c6595c3d487ab09a6521a88fc9cd130228ba7edc59f06e60c449424f25823a28ba6bec6311af926de31285b51e4a185437695be864f0f5c52b40798c3e18949e486250c3e34244db8959058e01e44da875b064e3f6a83cc8150fb541a607e80e09fcb1d9c435909f0f6a48145f94c6f98de3cf4335866f0ada006a637c18718dd289e1ee8a27241130c67bf8247186217a41a9849f26d5)) (q (ReplayFast.packedGroup 6 0x359c1b9868306822f9c560820d16bd1a0e5a288f30d861b8c3748ffb17a22f0c186859f2cda2d7a1a0c58911e60d047e4878f0616129c8d2958701010836186820c868320046bf91a52b0d0ad60af81630c7a016a0d1c1ff034659f2106c85110322fd20d1c5891f9221447fd9231151103966b3831307ae0d0401684671a9221fc566888f0a6a068c0728767143a359c1eb8f7706ea3524033831313262c44025840d17f903966b3831307ae0d046a4887f111e068c0168f7701ca170c0628cd31a9221fc1eb888f159a14d4025846713260c4c49889371292241490182b516222fac1d684110ca605d2072cd6706260f5c1a08d4910fe223c0d18acd0a6a00b47bb806708ce279c106838101ca2b9c5f38df72a7108361898d6707ae0d047bb8067065e08349fe8be6841b352443f83d7111e068c5668535005a119c4c98313240648044828921129e24dc4b98fbf05b219f46a4887f1d6a0f5c4478acd13260c4c2e180e913ce05d40e494ef1b66402c10641bf9a9221fc1eb888f0d062b3429a846713260c4c0df8cea9b2f45fca774ceb932e279a671c8df104e2622025cd49159a1f8c0254c57acf21bba301c8db0c06186c41c9420987b499c080460391b6180a609c8db104a565a57acae71546304a576c84910961eac3d485890b22379475549899186107486748c58eaa30f2025c04b11b6231420f841d003616244118848918b012c46d88c50096236c671469b8ada366c3c6428d861a1e3c7e48853094e12942c941bf8ca637fc10393d080970f5c6a4887f111e2b346b381bf1936089403a804b15da1f8c79a9082837f0f5c6a4887f111e01d40338375216d012e46e80750ece35240df8acd029a205c3f189931186101ca77828d0fb61d6c4c48bcd1cb2012a0dfc0750ece019c6b38d4910fe0f5c1ce8acd111e33740a690b7102e563c5ab88dd0fc622aa033c1bf00ce3524566814d132601e43f1887f07ae223c339869a932f0ae498a8e5c93132624460469b865a235496c8d05102e230c20381e529de0a343ee84e30ada48cc6cb41bf837e01e634d80791a920f5c4cb8bd5074a2eda4cbc69b1a92221c1968cea9313230c20381e529de1c0c146856d0fb91a6e03c869a837f36ac03c8d670c722d2457a8de880cf01e46b381bf00ce01d44c4899717f12bd61b98c9b044a3cea4cbc075003218e45a483d70fd61d543c4822515e92626033807500f206fc7828d67110e1d4c4c4863916920dcc64d82252bcd26266f48f65285512ce25383d280cf3524781806707ae01e40df84b3065a21ac443907b1ee223646918b550f7e2f34485cbcf0ea62a546828771845a44ca033c3d710fe01e40df84b3065a359c44383131e0a41ec33c861f0c722eec59e859f06e6279c64d8745044a019c84144b39a9233b44438bd5214218c4312863f176e19f478c41bf9ace352443f83d7062621dc1b78acd111e326c19e87e30ce60894071878910c61d4c3aa85e70032265a03cc1bf14ea01e2255c32f0dea46520dfc4ab11de2a4c56b80791326359c1eb8cc113de34f45cc8b3d1776261c206811d06e653bc4bc8c9b121647b41038989044a35e44f08f3b145e12cc5ab88fd009e25340df8142895701e425582251e76022a255c4ab07ae359c1898341005a1d9c6a4887f111e2b3429a904b08ce264c3b844ab9a9221fc1eb888f159a14d4825846713260c4c2558a970ee328742068b1089573524566887f07ae223c29a904b073a337403c8467240612ac5478921120a25cc49b8771044a08bc79d8b548ee316fc4c98d6710fe0f5c1898f7718ae0d02255cd49159a053443f83d7111e19cc3f180791ace0c4c1ce85ad038a1dc41a080e30bd63e3c2f38635095645d4ab6940900fa01fca9d8e49044e15d436f82a509c51dc66a48acd10fe0f5c447867300f216b4901853520960e7466e846713260c4c017822b0ee224844828973129e0b640b5866b0d8610342bd94ef019a41e2871c37328ee1d4283cd17f2017023c0ba4c5786e63efa57ac3731eed01e662b8079003235241eb8887073a2b343f195790eb620544778af50fb5334e1b980f498af01e400c832f11e2334c62b8bad2352348c7ccc753194e099262bccd31ace0cbc3b395e518ae2cdc83c837d16a1334e03c80191ace578c1eb831306de0e541cb8c9b067a41e411280ef167e1d4c6fa91a921c501e66a48f9900f2359c1eb88f119a65794af1836f072a326c112907920161d4c6fa91a121c7324c0129664a0f30f5c189833d19360cbc56090e32939402e6a483a51759334e4788d672bca0f5c1898b1f19a60cf203ccd671a9201e45d48f992bca0c9c59d4f99910e33ae83d8f0280f301e46b38ceb175a25c45d595e5166e0dcc64d8bb1044a1552675cd4907ae0e9203ccd4907ae01e45d783a5179901e64538d4910fe0c4c3a389e71f9e1ee46908d8100f23c0a64ec75b20f1119e2338b07193a2c8c6b38ceb1f32326a79dcd81072a0c3431c86351e753e661128087010a020c030805d00be342457b822f162e15545184ceb99d62cac805808b1b0218e47cc500babca3e661b98af299d737f46848af306fa2bda64ec06100ba0214043805f010632742668d671a922b341ba8777193532762338b07010e0214041806100ba017c6b38d4910fe0f5c189839d193a2c3c2d68acd111e) (ReplayFast.packedGroup 6 0x3b7c0c08dc6816308bc05880ad04ee0dfc1be87c516462bcc7358b02929b1fac64e482f905e2c5c47483ba905f04ac3e18b228ef71d6c40a87ed0fb2212429b86df99fa40da329c4970bd10e7e5698de3159d05d69108bfd02ea1d541464175873e48840ba8b9116f600bc51d898a873f0a541cf922117fa48146299600852b0e7c9108bfd0ef61d6c40a87db052a2aa43c4909e852b1dec3ad839f102a1f6428787db1fee0d040e2817524422ff49b586df00f643cc14a930d0036509ca0786c303c61b9cb5180e10ca603e451646df8ef61d6c1cf88150fb60d040e2817524422ff49b387270dbe03f484f82130f111b7e40a875b26ce1f6428792e9038a4dac36f9537261a05fc1a9866b01c20e2493b87b28ef72d8c9108bfd0f7a2fca36fc08125d205ec0f981ba8d071d5495d465397224884902875b102a26d43ed949721e654bc97483e3013a4bd22e1d36b050d0d0610783408a6b1d6c92a44e589ca1c5a21fc1f70e6a441c9ca43ad871259f20bac175073f1fac1a0cbeb064f48847f28bfc82eb48840ba8bfc840f1454103922f00350b6648d8bf285630a6c1e64175851a083ca6993ab038a05d498e93470a1e1064aa3428d9fca2faa106c3871b69081e3b08763031221943eb850f03974b3c1e6419ba51254ea0c2c081234a35ba0bac9131469023e1ca88ef061a344c73f828b04220612044cd7f10025162017c067009602245fe808f1ace0f5c189950f067a03945b189a52b1e00bc2338d4910fe2b348de888e811f072c0cd826f00960224072802f08ce264c6a4887f07ae0c4c1ce8be119ba2b3444782b90a6a24144cb894f13ce05d4047800d040e51420e5c04b0112019c5fe832f276a012c0448d6707ae0c4c19e80e5044a21fc6a4806717fa072c5d287bb278d072e071830d20923ffc3f18cab11222d2433980ef176e36ec3178beb28324404b3141bfa09248c40dec62f2161066e025808900ce2ff46b38d4910fe0f5c197888f276a0e7a0bacd4910fe0f5c44780e5132653bc6d982070ca6023a066c6330c4e5282044c089037a039401784671326352443f83d7159a223c15c8535019a1034a7782071f063524566887f07ae223c29a80e5057200bc233891d00ce2b9c1898997037e023c4f340cd80ce264c6b3887f07ae221c189832f073a064c346819b073e2f741d4836f11e607fc20394548113359c6a4887f07ae223c0448375073d02266a48acd10fe0f5c447853501ca0ae4017846713260c4c4828921129e25cc0e5808b04de265c4f38089064e023c0068207074e0eb42088174811f03946a48acd057221fc1eb888f0a6a119c017892112e624144a7899306260b640668175011e07246cb408990fe0e74003808900122b5c66e9160839703940178d49159a21fc1eb888f0a6a0ae42338905129e390c0de899306260cbc38688f303fe0d044cb85c313ce430435d840729de36cc10380cd0ca61a4c0ba8089222506f66a483d7073a06f40e5808b04de0a341068cdd15ae0c9a106cd4910fe0f5c443888f20f616fc6b3820d16750a360de81cb01160c346a4887f07ae223c3398acd0fc603941128ced0c9e0ac43c7847f0dbe1a0c2aa828d22ee127c2538789196601643ac828505164d6c21f826d02fe0bac9df42b18c9e072c6a4887f07ae06f44478acd01ca33b4158936f0ef61a0c36fc68718f62cf2341cd6707ae2cdc106c38123da0832158cd49037a2b3432781cb011609bc43f83d7111e14d407282b9005e119c4c98d67062616fc1ba833d073e24144908997126e25cc4f38fbf018a08366a48acd10fe0f5c447853501ca0ae401784671326359c1898381207e24144908693143a253c4b98f2704560b6451c817519ca41020e5cd4900ce06f4566887f07ae223c29a80e5005e012c2338313168a42dc5ee864f209608344cb89e701ca00bc6a48acd10fe0f5c44785350572119c482894f00ce264c197839d130e03340ba81c70396438a106c32f04de26d20dec0e500ce1a0c0de8225045e2f9c2aa8bf4837b019c3418b4506e61a0c0338b451ace0f5c189833d01de47b481f8ae7041a1c34072802f08ce264c6a4887f130e1034a778207056206f444886df123a1a4c4b088fd0ca608cc3a489e68dbf35241eb887f0626119c03380e5041a1a0c6b38b45207e47b419e80ef1766264c4c3840d29de081c15881bd112219cc07185230d022f4436f894d12de41e236fc5ad15ce00bc4b088fd046611643b391da837b2d7c1868ae711e608943f188ab209201641428c59037a1b7c3f291bb17cd1b7e0178905123a265c4a788fd13ce16940ba46839ace352443f83d7111e0d041ba839f0b8721fc189846701ca00bc6a483d7111e2b3429a899713ce0ae449089730e1a264c6b3833d0b861a4c193865300120b621a0c0e51a922b3415c887f07ae223c29a802f08ce359cac7837f073e2872193c0e51a922b3415c887f07ae223c29a802f08ce06fc417420d8b120294479870d01ca08940338d4910fe0f5c1ce820d159a223c3f186731f92212418588190aea15bc2b9814d2b0e0d043c78081093a128c78383270cda16cc36f80d70c310c9e0728d49159a0ae443f83d7111e14d401784671ace221c18994eb07024934793840d207e2c84349420d80ce359c5a2820d064e2eca106c067168a162447980e5044a))) (q (q (ReplayFast.packedGroup 6 0x21c89b8b5e815f1d548574087825633f42c680af010e2ff2057c3fd19fa0fac47487ed102e501c64092ee810f08bc043812b11d225745d98df3010616641f58b8d06260f4444189cb12ee0dc419d40ad91d21dea043c8e902561d1c5f7877b17e90216627811f223d020e0958bd080c30a241458261250d017e3c5846b192501760e0934080a71a3c877402b807600ac48b8052807702c457b803b1a122c8a01dc143162600ec0588af700be01840418085010e017405984cd0f6a2c6c13087c1160625bc05680af145a2c2cb2b84cb10da28d452186c31af2184430c862b0975050e02f806101060214043805d016613343da8b1b0f822c0c4b780b115ee050c593830d11e626947ff90491656203488087e303ee2a24436414380be01840418085010e017405984cd11ce02c457b87c118f62c0a059c0b301622bdc01d830d11e6119c5958143197a22ac62c841f1825050e0588af7016623cc2338b2b040e2c1c61e830d1b4200ec128896f100202248d28af30c062c2c0a1811d127e1fec82c836b2a8a2bea233c0b3040e2c1c0588af711e60c346d083d5164e00ec128896f10f6119c3f18d7f03fa21b468d8a3907a21feca9a845315f6101c9b64a89947628e46a48ce5203a38d4823465b901a3a9c544446791e602c457b830d007609444b788ab1f92214c4068c5910822bfc18c840d1d9d0f563fe8cfd2ce1081e4b7886d016602c457b803b04a225bc05680af1472290c3fd8d79061a23cc6d082071d3e2bfc7f092cf15f654c4a148af2840f02cc0588af711e60c346d08a3b1a9233b432d8a59164e0c841d280e307a24f7ca988afb01de2bca059cb1308ce23744748b2b164e0f545838a2d1ae600ec128896f010e02140418061015e0174059805f10da28d451c8a430d861b1c3fd89ff161e1c743398e9f15fe389465f81870cd235fc1034467810e0214041806100ba017c7968466997f060471249978c3a1294b0a8ae487ab25bc34383d510d9119e58980b115ee0c3465f8b2719d228b4585803b1f9222ac172885307a631644cb846710c646e4b2b4997a6665a8c7f48b2b161e0f444cb44679bc2377c97492cf15f6119c57f4ce9945a2c2c0588af7007609444b787ff205a0b94429853f0f1e08e4122886d146a595c1368afb14721b0c3d383110ff63dd265fc0b115ee1ff489b8f8d164333f444e4b17805e44aa4dfc6a923a91e7e45988b510b21e7a01dc03b1606021c042808300c2017402f87bb137d00ee02f808700c2021402e8083007626fe58d9093146126962c88f9d0dde3ffc824830d1046006c0fb8cbf24621cfa3cec8db23123e7c4118eb8828b58548b9403b8f3a2bfc4b780b115ee02b405780b314c22bcc4d28b2707d623a46a8803b160e2c4c4368a431af227fc0a2871d01de19cc67d8afa934b25bc43680b115ee2984579879d15fe1e444b780ad015e28e45218ce51af227fc4d28afb29fa02c457b8a6115e602bc0598b1716261c6c38e81430d8619e43438b0b161e2c1c2d989be962f221c0588af711e63ffc2c8880d15e625bc05680af0286051458580ef0c463614809904f160e466c59586e51ae622bc361939e94c30c3459049a581622bdc3ce8aff010e0214041806100ba017c7f08a608f3b1e7459389a501622bdc1868087010a020c030805d00be28ec0178afb19d229823cec8e90f3a33f41ff80b115ee0c346cf96048f3b1e7459588d3113a1ed43fe8b168f3b33ac57d80b115ee0c346a888e91b062c1c22b879d1e4e0e4c5794ceb81622bdc04380850106018402e805f070e0fec5308cd3848a0d444328dcb26d5321e0178cfe8f3b1034441831912de02c457b8a3b1472290c67287fb13fe306c85d880d0f3a3ffc4f38b130b32552c58786871be62c9a63dd0490076200c67e4b218726321a53ec1151c9929be0be808094c31ed4266414392de02b40578142840f081c5184a2d945a28d64b78a6088cf25bc2338cfe945b1b14365865a934b21b44b7c96f06ea2bea4cbc87b015e02cc36386791ac6223a4c5c8dd07f6360cab5496f92de0dec579496f81622bdc0248b0313164ba43e0896f162e0914a79498b81622bdc0248b0300fa25be0588af70f821eec58b8b1b1afe4b7a4b0cab9046e04021eaca4313fe552a058c3d51646020c042805f010e017403080b10f7a2c1225dc11514f90f56041808500be021c02e806101622c141ea8afb12c2020c042805f010e017403080b1160a02b40578e6b25b62bcc1b88b0b023a095c25d43d58106021402f808700ba01840588b0507aa25863df8b0287ab0e2c05780b307aa39ac96d8a6f1a722c4c5798b0b0c6a2cac36580191f9e3982058c087010a020c030805d00be02c4518482f892e178a1c1d5b304910df6660932b106e435a058c0b106fa2c8a058c0b10eb609bc05680af0f861f1c58b8b030fd64444afe85350d064d545858af3070643545218d79028704740a1437d997602c6058875b04de424c21493dc8163205457d882f164e1d6c04380850106018402e805f129a13344b0837d12de4a54058496f92ce119c57f83e91875258602f806101060214043805d129a13344178b271e7e424c646847304a24d1c0588aff005e259a1bec05f00c2020c042808700ba2534266881515f620bc593875b21260944058896708ce2bfc1e68c8d0fb6) (ReplayFast.packedGroup 6 0x3a4c55b4917861a583a2fbc9171596001c56f85f7157628e44c085d30bfe2b1c02e8adb00831fec020405d80121f045734041807e017457780411eae2b0c2fb8abb127e3f8400549178bee2aec0048ae7122e2b1c43687c115b625760038adf0ea600245738375157e251612295e8927f17dc55d805d15de00245738041007e3d5c1ba8ac31fc22afa48bc5f715760024573886d009221de1ba8abe8bef002457385f71a2a002457387c7158e2b2c0038adf1302174c375c53515c502363a99111011917de004837915cd0236afe95ef26a901760048ae700ba2aec04687c7158d02362fb8acf000e2b7c0468adb0ea634c2046c00915ce017402fc7c3157501762fb8acf15960024573800715be010401e803f00be2afc02e8ac70bfe2adc1ba891680bb017456b805f157e17dc567800715be2b2c0048ae7103a1f0456d875329c6436460281c1261e31cc6198aeb1c762b0a02ecacb000e2b7c2fb8acf0dd61dec02f8abf10ee134402e88632cae09843d5941d15c501760038adf10ee13440048ae700ba2adc1c0808c80bb1bac313861300ba55d441982631dd1023601e803f011921de0048ae7000e2b7c375803d007e301c3088627156e0e04046c0ef0282023449f477b8996301c60c45ff899618ac093405f8bee2b3c0038adf00be4d2c571405f800e2b7c0048ae7158e1f0456d8753048a207402f90d88bef01d45698acb00122b9c2f785d313b633b42fb837b06ea0de455b8abf1576012456385ff1d0e19cc33e929315d517fe0038adf08fe122c6df8ada8bef17bc0048ae7238a174a033c03f008617f44ba86cb10ed00262ff8acf000e2b7c01f804302562bac0048aef00ea2554569859f0ef617dc4ed838b255a2afc0338ac2801317fc567800914ea2b5c36589ef156e17fc5678041008632ec8138abe80130024b188ab690ef34a45774009801232ec1b98abe801317fc5678acb0012165c01e803f01de050449f8981233917fe65d8abf062236ac2ff836f008200f401f861f0c5a21bc5658ab714f203bc69b8abe8bff00246a185ff15a625645618945156e2b2c0778313008200f401f837314f117fe43b862515ae251455b8d43159600f401f85ff13ae251c65d8abf01de0dcc0a045ffa43a002665d8abe800f001c56785ff001234f45658041007a00fc699887310e22b1c1b7862d0f7e2adc55d8e7f157e245e18890c28bff17fc573460387ca0c8c54092f1038117fe3018ab7122e1ed456d8ae30fd61d5462985fe8c071e44301837506f22afc55d80490afa587a301c603122f1ef455d460380821ed456d8791007e345c82c857d157d17fe55f8381007a00fc3da8f2715b6290c6bc814115c603bc3aa87eb159636943dd8ac68afb09141c3830d121e0a2c14185572356334cae6805902aa36422abc387048a0c34145890f25d20fe43ff8c950f1e1d5c9a684a301f20162004c009157e23bc57387bb0f7a1ed45638abb15b609141c38cd320ce4ba21cfc61d218900264778ae706ea0024057ca39011b1fec4fa400991de462a003c00715de002446a860315a6167c01f804300121dec2ff89e31f02276c676800715de0cb456b808d15761efc5638c3f25b22adc565921d1a722afa046c87306de39fc005c9f5157d002657387b515b6001c57788dd00121fac571400980122bac3da8adb0f7a2aec3dd8ac7000e2bbc3018ad300162b2c6d291770e8a091455f808d0b3e4672046c60315a60024575887d0b3e155a005c5ef0ba619f44ed8ced1d0e11fc3c78245157e38e40178ab7158622ac186841b14c2208c0558c5880131ed456d87bd15761eec563800715de17bc0208043119e1ff444d90af0e8a002456585d313be285c3d0880d118244ec461884b25da159cb574009a2ee090c7ca40078c062b4c2cf803f00861b4c2ff89db19da3524571800715ce1eec3de87b5158e2aec56d87550fd6314c6d28abf1596002457588e9015d0026440859f007e010c33e8a6b06420cd444740078086180c569859f007e1b4c2ff89db13ca3524440808d001600240038a63073e2b5c0958aeb0cf2195432b89172012223c3f387e5033215f248bc60315a6167c01f80430da617fc1cf8ad702562bac4ed89e51a92298c473439f8086180c569859f007e1b4c2ff89f314ba17bc1cf860315c62034476891715b61edc3dc8ac724ae2aea48bc8ed0eaa1fac25f88490b12366c3ec48e7807621f433c9009111e195432b82bb0a52066450e477b8da61b14910832d15ad180e3018ae70ef62b5c03a8aef008600fc36585fd13c2290c3da8adb15c61fac3aa87bd1576314c7628abe8ef7180c57387bb158e1ef43da8abb15b62b8c3f590488c071e4430195e5003232a41b791b101c6010401e803f00862adc53c814110be39bc49f46038f22006403a8aef15ae1b2c30189e313e63e0452e8ae302562bac4f7887b156e3664203807515de010401f8043204e3d5c55f8faf058d180e03a8aef15ae1b2c01f80430bf912ee43187590eae533a233c31b2a590dae01d898121a6047c672938f1166267c1af91ae840f2dfc5c783a51705050e56c888517a502ce8748b6e81630a8c14d818302f2143404040878fda04ac4748ca116ee02cc05680b1010e2272059c8e902560eec5f340b182562e8409587b717dd021e67e88e90fda04ac2c680af17ce)) (q (ReplayFast.packedGroup 6 0x49442f28a4313fe120c49289a3147633b49308c0d0b2e32dc74386cb08c214b41b584908df733945d38bab176a4994365887b0ca5162e6f98550852b012414a8bf88aa3019c0048135217a15442c586fb17aa1bf46218cfe8dfb01243d146fba17a04d437d88e90df91e8e47489031856183237ec6fd071221b48c08a39148633944ff88b3080e4c9c4548b8316fe48e45c246fda1924b1a37dc0071f9e42f48cd907b10da28ec51c8a431ada279467289ff1166267c20a86fd17a62f145da8bdf23a2356497386fb032e2c2237ec03b000e194c5d58bc9152620d2329c007133e3a04887455997062dfc2ac8b848b170f441f283fb20f621b451d8a391a923394a3790a1178a502c94d4551801201241c48637020e51fc02185d906aa37541e892e9233612842f485ed10c619cc2a4853b2bfa57cc154909f0ea22e3c0a68d1a869318dc2ec416d82da0d143de85508553296c6a4946f240d019e4798066844700ec65b865280cf0e2443b8401127e162c4ae80670dfa59cc29d85490c7a07fc9ae874100fe110c27b94c928ca1c2c0b18223102a4a2c843802522f5088e1a4834f05520cac26287a30f4e088c07c495d87121bf4200893f0b1607fc31e87412ce615241f284510832006c2ba8848927f18f497485d910ee07fc1c485912162019c520832326a921fe4c087fb0a9e28bc5c1487790ee54121d7c3a7075e06640e3487787121b8c37386fd00350b8e20b8feb05c6113237ec63d03fe164468f90b08ca7490c95245d98086489a004c3790011112643d8a3c815f237c0ff8c571bad00fe9b588670c6e00fa004c049001206fc88880af254d06fe9b5886522223f8c95340af8fd62d72056c3fb11a659dc44e40678c7a07fc47990b11f72347c228800b0dde4f4c0f2870a80874dac433803f820e194a005c5911f72347cb564009809200fc03381bf00162d84003838906a208ec0248c2b010237540718b5900122d4453b92a70bee2d4c8d988032cea37cc63080ad015e2d5c85e8b6314362734932836a801706fc0248067007e00242ec844913b6296c00586fd16a9002e0248b51008601d4005887b16c51bf602483890bee2d4c3af93e50422361c5b186eb945e0d6c4bf45f78ebe132c6e087ae801701245ac85d90ebe01d45b1800b1e36292c2fb85b31ca917de0038b5114ee2d4c8d98e8906d61b0c365950516ad002e5ac8b510dfa1dd43b4800b209a46cc5a683192bb911262ec875f00922d645a881351a92112403a8b6310f617dc44586fd24aa41348d989cf169917de0218b508bb301244dc8b58889300ec0038b5114ee20d45aa41bf807e0e241a980f90092019c0df8b5b0eba131491e40af9a422d545a880af0642172c5ab8b610ce659ba0dfc7b516b102be5a88b551a42439a033c03f07120d441a9823f048e03e49aa805f8eae57f201fc009007e4ba402483fb16c20f945a6887f07f20f4402f8a511496339403387f516b9019e25183190f0e1d145008d210b1a01d4221946d16c5017e2518b51111a223c3f186730d0e532c88b8b5703fe162c31e95090e7613dc3709028807f0124974803f16b9010e339868716ae01060ff9682807f4a9c40a858d0fde110a005c535254d002602483890c6e041ca3f922706aa4ba425085e90bda218c2a4853b2be62d72003c00915ce002c003803f06f20dec55d8049156d00fe003800910ee2b9a003c043007e002c49f8acf0bee2bac0048ae7000e2b7c29a86fc807f01040038adf0016010c5678efd0d8624fc56d84cb00122b9c2fb8aeb007e2b5c2ec8a3919ca28ec6a4900915a601d4b518aef10f622bc406817100bd010e01f8ad70bb2019c51c403f8bb228e44c0800b0082001c56f803f008618bc057893f265e16542fd40af815e1bac55d40af80160104317800715be0c3447985911ffe44040fb81bf007b3fa43a0400b80122b9c563800715be002c020803d157e027c3e38aba807b00f405784488bb300248c5444980123b1457340e583f2113201ec00906ea2b9a005cac7001600f202ed57f003500f602e8ada80172b1c0038adf007a010c3a98cb30f0e11fc2ec8ad7001644044ef80e50af244e42758dbd13622b3c033c98100cd0396020800715be1d4c3c3849f19662be40728849109a27d41868449010209242e9d36b276d002e56385d9001601040038adf0ea61e1c24f8cb315f2029489c80e50082277c2e98abb048602040f98a1681cb001c56f80411966089457c85f715d6002457392e9259e110c55f8ac3103a03944da8a3b10da3c9c4ae45d9800e2b7c00580410ea61e1c24f8cb3044a2be456385f715d6002457389d503ee176404089df020203fc50b92fd25d24b3c55b8abf15863c9c0728a3a93bf08e44ef4a1781fe05dc0dd45d983ee23cc0038adf00821d4c004830b059657bc12184571fd246d41cd400b8082001c56f87530f0e17642f085db142e002c5634a1780820024573836f18622afc1bf8381157625764ae8ab680170024573800715be21b42e98a3915761fec96f800a93eb090c4efc5d3157525be1e988a506163e5249fc00915ce01046b98acf000e2b7c3a9932c8dd72b6c00487c315cd17de6a880408ba700243e38ae68083002457385f7156e3a4c0038adf00822b6c5658a39130201742e986eb158d010649f8041147124fe0048ae70bee) (q (ReplayFast.packedGroup 6 0x5240a38207a6d60d420a3c49509f214dc9f3405f815e01fc0248389028e092c02f81bfa6d60c720a7c1f50252058a0a3c0d70712381206bc009008627c4024838910ce595c1a88353047e035c0a3405d91ba282402e41478422051c95384cb2649051e31581290c2e132c95340d7acae08444318147029e035c0f28451089a20fc6c792a6829f53dc0e041478c1616d431581551ac1035e3839489254d02be0218389015e219cb2b835104764d52057c009008618ac057814704aa035c0fa8707029e42ca06bc147008618ac30a8255028e010c00480af015a27c435b862b00920e2409487072166159c0a484f706b206fc04082070376243c24c80d6837f0e241ac8009009201ec162925f057e3aa422681bf079a4f4a12ac147008618ac308414780860024057862b00920e2426584c3098e096c12a81f90102184c0a3957504760d6212ac38904a9096e1c487070c1e07d40f28163089a040cb3040af871202bc0e0841d04b607e404082fd11ba113a12dc1c1083a0e2446e8450840f456412540af8c56184438984c700b9019e75486148013010c31580ad015e019c974825b052616cc0048389052a081c14e801b05a60c3c30a8115060a11342038f1c85a70e24057806725d2010c31580ad04b60a4c14a8207053a006c17185b313e201240798305089a0bd416992eb01010b4e03d8e8f2a5e224c3378f7908f6492c953429d8c5627c43798fdf28224d5214ac04300ce4ba40248389064a243c2fb92a6852704a437b861684b7010c31580490712096a033c0af00cd096e26584c304ab4a9c487820781f205b6aba816280cf01fc02185b30c560e242c6806707ca0c8c62082e302da5a8c27b8545291d019e02480430b66019c079c62b1caa132c53286150ebe55d2033c58d008618ac024838900ce058c07984f70986565495340f380fa398c02185b30a7215143374067a54e01fc03e8d7f2bfa128c033878e818f00ec00389930632306c3a8840d0a9e49442f2856121f202540638973231902be056804300920e2407984cb098602bc02184c326d60e249ed81f50086131c00d830509864dac26581f900920e242c68353088a214c6bf92a681e703cc2d9862b040e163427f814f829e1852103c1f90b6618ac4f8838925d21b04040820706b208ec30a814f1cc655d485184fc840f16cc31581470c2903ce0fa85b302da081cb51801b0b0e03ca103c32307ca0e2420b8f3d1fd60a4c150829d251e0d4c0c4858d02aa3adc9ab416d86460f9426184c70036105c79e8feb053a0622079c62b0c2e053c27f40c3aaea184a057c0f9121e4a9a056cdf307f6010c4f886fc80cf085c07c87570495010e0248067015a0024033804300ea01241c48135065e137c057907b10da28ec6768d4913ca0a5410380c3080e107420f801b01e62e0c5c28b810d8a1562079c007007615344368a4313fe28e44c087fb1f9e137c18c90bb06ce0944950927320ee0d1408f816d124a270c079806b033e1392079c03b000e2494498886d148627fc58480f30e2e31fc169416d84aa096c5ad40c38076001c09a8075040e0f4446e8a4313fe28ec4f28d4919da41ec228844f03d207d4182801b1046231c361855902da1c5c5d58bc91526030a14ac8dd00ea0e241f283231a5a106c14a906d03ea0634010831d81f20d4a169cba90d8a2eaa103ca3b1a9241ec10382d3036205b2169cad9111d05b652189ff1472260451d89e519da41ec7e78bd316c22f145da816d17bd02be1c480ae852b0f948fb404380ea0e2431b810728fe010c1aa85d91baa4ba425085e90bda218c918853b2be6365408383890c6e010c6ea85d925d212842f485ed2462218c1aa947f0a7657cc33983d127b221b2033c55100ce18dc2d883f70bb1019e2a88067001201241c4813509be0a542c582d32b1a4e5c4368a4313fe28e451d8d491ada1bec23083190a5a0f441f2888f171d0b4e4368a4313fe28ec6a48d6d1472137c16983d125d20f94287939b063a1bec447944308c10c769cd886d1476264c339945f063210348c083a90d8605ac33642d390da290c4ff8a3919ca35b426f87a305a62e9c5d58bb50df61b2c6ba887b1166517c203832318821e54a8683c918b60624384849515690b4e003803b09be21b452189ff147226043fd8ce50a5a51c42cb82d310b221ec45e939b26fe1a14344926526060c744928b09138615fc38d431d864631042a68fa9003607a417142d389be1e8c29682d301c60d4c1ac8323064a4dac98887eb2a290b4ea38886d14724e3c6728fb3147633b465b85971302137c2e6847f0a62117c187831928be310416984bf06390b4e1698413133e006c45886c30a2a20346488c5a863b00ec003831d063624a4608846711f21214817445f8076001c4368a39271e33947d98a3b19da32dc2cb89810ff64944930845f124a241c60889a3135e12443b58747023e472a3d1c86d148627fc6b68a390ce61bec296c86d147633b4638846110ae4e6c63f83231d291186003803b10da28e43fd8ce51476352467685e524a211845dd8bdf15264e3cade888f1116541c9b444618076001c4368a3919ca1fec92885e5148627fc51d8483124a24a460889a3127611845458b53178a0e64296859d22aa048cadc452d99da172492d845f0a661242230c03b000e21b451c8ce50ff6) (ReplayFast.packedGroup 6 0x1d4c5aa91a914ea329c5cb8b1f2ace124c027825114f12b1e3a984930f5e0704705489997a22f3ca2d8899082e106400d83eb10124b5c81e8bcb2c9206b45aa95570f72099c5e6875b10521eaa180c301268d2b0e191924e8cf7029c051870287ab1d4c33d83d4957f1d4c84687889577408c2538286956f33f4a80496f9b1e3bf4664881f2c790f563fe88e915f233f41ea896e956b1b0c33690bc94e74a748ee4a638ea238342a74a418ae247f24d4c06d135127660f28f168e2327642824159894a357c38890910bda58540ac4a3d8b56453251ac09d0bcd288e3ad8a22945b041c9f992fb0201288e41487e0943b029c0518c9e943758345e549f5823a335c79149df8eba337a4b0c86712c127664dd84f68fa313443e8438d820e0e341228f7e84c3098408049cf8eaa1f624dccb950f7e2efa0acc15900ad0986130942e936304249e149af90c64b04080486f820a06ea330c1e31c3115663b187de88972d9c5668b7c85871d5c3ac80f880e7585403942bd846e0832113d2591e7908860d2855882df1ed4970415b9a0210220a9c8652005042e11080250bc2537c0c385ad00ea1064b5b89b102b63894a7396390ce61a8434f83e729660b0c15e815303d207d40ea810b0c32089c22788ef02de11945fa42fba8c62fd2113c1e906de112c0b7863507a505be9cb816f081229445298d6d13fe21b45ee895d0e2d05be5fd937f1d322f7a0a9c4192d6e17840c3815b1c4a1a7ca598a4f29ce0af44d880750d424e5c05285ad0ce23de41f386730442009405193a1061e21940f391e9089a04541b7814b021630d430e886f00b20e6c142825102a63a845fd41539cea10220a5c153029617a20adc9b108325adc1108025030e16b40ec816f044e33bc28585eb0bc626bc96794b300f60af47a9815b089905be03a86f7044200944d881d90d8610640c380a327422194b5b85e129be02942d686730d424a24351869f272e0f9ca5982c3057a47a4226836f13720bec96283951eaa19842c9884d101a05bc2048a51149635b4672886d296105be5fd8bc517fe05bc4ec886c93734e5c339886f06de2fd44368a3b1a9210245fb42fb83b211340f185ad137223bc3d784c508d617a47a9839305f526e60528075065623bc2d6884d0b26198464790ec9363106411081870b5a145c1138e492512198e14d94b2881305344454221830e08849a394e70832482a110c221268e16b40f281e30cc626e411342218b5a4d1c052840903ca061c1e79415044221a22f0c5ad0bc226c44d149b9830e0f24905850f29024a6404049b193621fac61481c505364a224d8c49f0eae061c6ee94e7135f009405185ad25120a9c11392490a164b3a4d1ccd9272650522f0c18703ca539c2d685e11346061c0f294e703c216b49ea849f0fd64d1c11e80e08bc3061c0f28e2529ce16b42f089a3814a3774b1187570811264698681890cdd25e617e88b292bb2f745e193730d8a01d45e8493fa18256bc5af4935847e47ea08fc5bf0c6a18e459a8b3d14e6047a47cc2990101047e33c811f13b627cc6a489fd14ba223c79588f8823f0c4433c893b0b3e458c0348975068a047c52d8a5f1a9227fc8258f2b228e449a08fc11f062236644cf865306b611ec4bd893509fa0824904833f07be03d2329c9fd0ca524ee2cf910b13ce280420a89db13f6296c791865292634afc3ed492996d6167c5b64925a0362eba201cbbf08062e5245ec9e914a2297432b86550ea222f2490c4f90639247e233831c923b2d4c6d68b4b165e2d3c4bc8ebd2a910dae3dc8b4a800f001c1b5403b80762bd2483c03b1439241601d9104906b001c01d8834806b001c01d8034920700ec70448ff800e3ca247ec03b144523e60038d4c91eb001c01d922c918f001c01d8c24917b00eca0948a980762c6243bc0070076422a08cc03b023120fe0038e668f4f001c8844037800e00da3d1c03b000e544a3b5c03b24d91c4e0038e7a8dbb00ec00386dc8e1300ec0038e2a8dfb001c6fb46fb800e00ec764469380763b6a307c03b2549182e01d92a28bef001c01d8f088bb3001c6ff45b5800e451219cc00700760ce22d8c00700762c722c5c03b23e115fe00391128ac300ec003913c8ab300ec3494551800e00ec5944539800e2c221d5c007075514de003803b21f1004e00380128a5b001c47f44fd800e23f227cc00711e913de003803b182111ee003803b1251119e01d800712491186003803b120d117e003803b123d0256003803b0129102e01d890487ef00ec490406d807601b21d4c03b12390d5601d8c2c863b00ec72142fd800e440a171c03b18290b4e8838fac858b33845df42bfa23636041ca830d103618d48f142a9871626d214ec4b713210a565b087bf17e10a4e1f2912284b754742054255922614eca63423b8b3e1b4cb36420783be599a0a3c3191719050ea188bf2815f2ff45c68bef17ce1d1c2bd40ad8fc215b4b2d405f9ce62e22021c75d0ebe3da2004c00900860e24005c1ff0c56002c858400980be4ba4024804313e202b400483e507f202bc25186b70c5616346bf84bf2bfa13dc2a58757098e148206bc143269d02be1e8907b0c564a9c265853501e636544318d311b1e0aa440691010252185c36188af17f1017e021838900be02bc2618206815f0e2402f835901ae02bc021862b0c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c1e8884901b216342c3844700de006a577c6c7133e16fc2cc8a5114a6309c4f989ff1d8232bc8eb84830e8e410c01bc03708f5036678d84090fc63fbc424858d0b0e020400d817903ce0f2409780d892ab1b1c2cc868714ba296c4aa8c2713e6352465785cb23ae3c6c1d2954115e91ade96d807909de48842df8019009e1b1c2cc88870d6e521c3438dab197623bcb018cb9058e2bbc52e8a5b12aa309c6a49359195e172c78d83a50a662bd63078af381de20d2577c6c70b321a1c45788b3101a101c778830b060a111c21d900f2bfa020457787e320123d2452580e313423bb40dd4aef9b922122277d2db09dd0ca63ad923d0f521ebc1948219101a20a462c9617224513be2778d0900f2488444385bf290e1a1c65d8e6b136a0b1c4ac8aef1e7e102479c8a5095df12c426484c515de1f8c0a68a9921262054133875b0432596a577d025295513be68480792442221c2df94870d0e1d4c6d58cbb25b62484b0182c712b23f3c91a88af101a1ea43d584ef1c89254e6698dbf09464ba237fcb3116d641bc4ed8ea283e301d4729408f9a8a1bfa03cc08f25b616fc03c804f2b2224845dd808f1cd632ec63b8321139a26040f840798b7e56444908bbb011e256465d82c716de01e44ed81f19cd6320a047d631011e32ec5b741c79a12379a047c0590b7e2cf45cc8aef2442023c0278959058e0f5c03c8941130a0cbc2df804f12b2553c16380ef06e6295c538854f081a42ec4bb8251199e344c4c38b571bd606540e381f11296254a047cb3d01de0c8404789d71222300c112855517b52bbe47785bf1e9e0074322408f80b22e640478f3295d70aec4834ae78d8e36343a848a191422d3a571c625167123d6095815891c33d9453a82648bc327344bb8f92836314d45fb41598362178465d8b7911c22ed40ac8be917fe2a9c73588ef168e34cc5e293e923522f7c9bf8d0916c20466b368118890b276c4f98ced14ba3a1c2e5848511e927d60c183c892ab296c4f28a5d184e19fc2e581970cad238e5da907b1f2123860ac8be917463424a5745e182b22fa46848b610f8a3b5c5d1437d80ca119ca8842959d9a153a0acc159052a0df45e2815917461d4c6848b610bc229d474295e5176a2de424986f5168e0c444aa45e19a122d843a981b10bc223841be8bc502b22f7c65d947b13de2de424986f5168e09444fa45e195c62fc43a988e314ea27bc5a3837d178a05640d8937f17fe342465d8cb916f2124c1b7811d04a241c4813905909623b2c86c942d14ba20342f08d3a95c7056468495b691c70df45e2815917462ed400c89590ea6238c7b288f11d0a57945b0887316f2124c5a3836f1dc62556128811d2259238e1be815928f50df60ac8d0906fa1d4c65d8a0f0b6e36ac8c8861f192630bc10a908e86fb056414acba31a120a520acd2db235232ec5bc815927d22ed45e281b126fe34247358b4728e6536c468415986fa39ac5e281b1168e46a49bf8dab0c6a00645da815911a232ec5bc41598ce641ec31a81588dff01d43ad88270f561ea426484c52cb60bae17593dc8363235437f832d00ea3304699907b176a06c45e2895511c62d1a4aad0dd0dfd238e4688d3916f11bfe6a288d511c648ac6a989552b3a10bc7fd460591aa20744388ae31912282437f86052d512b8e46a8d52925f0c9449746958ffe1a52490cae302231b0c682922102220b1c4538cbb2c05044645390bd0d8625644778ed7022103a607480f112412b8e5ed8bc104531b2c362922100ea013a088c10b0b5a4b8c81d91070fe20a6ca9781110fba08a41018dec95bf0e24b104adba22a42fc5c84acf81f655d40b246b39dfa132c37b94d68d43129425d8da485331acc7ca86a10532531a540c8630bcd226608085e684db09b4ab8881b0fb516ee08a949083b713242dd416783a6076c0b346038f8e2e5a1c5c7c3179508161028bce840f44c48cd4083871623641968d2d1502180c103967e809f22640278d0911c22d545e587c5172e235461f8b3b12aa0dbc96c8d331f9e0cb4435808320f62ea41178cf291c32b3c4708bc895af2abc5e74ad3a72a16242c793990035093603f830b0536531c12648e19a122d540278bcb0f8a2382567cacb17523b5c5cb8d0916aa013c3e28bca959721ac0418acb17721c3485e85bf1f9e2f4c83a907b2442013c5e58cbb16da234459d88ff1cd63e6c3cc4acb9a12013c96d90d094e748cc5398f8e958f101c53cca95179d013e477804e84731d543f587890f0e08e424f93472b01242e5548f128eff1d5c3ac88631afe1dfc07f817d0bd648c41e448e1a3522e5a44cccbb16d9013e6918b5511322e5c470890b009d175669c88710ea6348c8d392d1158e3b9c13392c51c8a17549bd4899809e348c66090dd1a662cec5dc8d3916da12acb27831117520cb45e9907b002e23441eb86c315020b1a027c86b010632ec5b6804f23422262027c86b14f2013c5e64a7997a22e5c69187bf16a9226666090dd1a662ea483d8acb1675013e5e88d2310e634dc1b7839716da2cec02789b5058e226453c8cc11a662ea483d8acb977242f44684a79a336348c9108d3710e60dbc1cb804f16762db43a98a791a7a2ee485e956709260944813905909623b2c86c8a5d1db129e66918d3710e60dbc1cb804f1aee16dc8c89393179d013e5b683111676) (ReplayFast.packedGroup 6 0x45c22ebd101266d085610a91110bad08563a984a51bea44fc10a85d78ea621a40e5c5d72c2a1294a0d8df512aa43ec99b880d1f6e2aa408088670ea636943fe881515f235fc6c394a9135217b431789b5171605e40e549a990ce1f8c33991a5246206b486d89b5079a2e447798b8e8baf5854252941b1bea255487d93370ea636942eb84a51afe20e40829318933b21b451d8ced0ea608fc6fa878908fe1f8c2e68d1b01c60f444974955894a0404470c23f1be90ec61c383b091ab1d6495a48a1902a213243cc1010bc6179c25080ff010121160808a349047042c0e2934703120f3c84a82a100351dbe6b685270ca51bfe186881525ba0a1c0a985c28deb0c3422780631156075c88046b7a6d62b82350d09305d63cfc3ad8dab1dae187c1c78c8c875721ec4fe8a5114ba3a0438a888b111e0eac297860e88472fec7498b468843216c3a28d4913ca386ca42408f8c6e1a82007c4230842006c41187ed18fa15b43ee83b3113900060078001011d0cf6299890684130824340867d150e0d52104ca8f17521a3c1aa4207910e466c84288db102e081a054c6910d1e359c67685cd067e0cf42e3820907ba02a41d444dd8b12163c479954325d2018c0eb81fd013613721d8c24524f21e2c9b5849907610b0e161934c8c7f107420f801b11b6208c4c44625861647a2302c31123dd173e252862f0b220514280824300ad0516252862f0b2246940a293188ab70e4c8194527948627fc51c8ce52b3114169d28f6689df0c34a9844ab889a211422844918c3a47fa240c8f3061a3cc44554471848645da201ce8306410e3e5788f6c86d71d7c3ae80f915790bc69c6897e806f32ec01b426b836e1d0a132c01b0b121ba4a6a406f804655d201bc03711e20e3c037826b006e11c413286f509562d2a132c265009e19f42cc826b00de16fc01b832d08e2221ca43840314a2292c613897b1d960bc41b584811c6e2cfa240c85d19ca166419692210e8e22842f2822f0bee329460186d315c50bc62cc8a0127fe0c44178440380de09ac01b847104ca013c33e88f1110e16fc19694872442102482e87e31bce1d6c65288150c4a2bb21b5cb7105e32d9c3e28b4a84cb09ac03785bf006e11c4478801912b2329431294a70eb620548498f3f03161c9c77f8c8c80df00dc653836b009e19f42cc826b110e16fc01b832d290e48841788265194a18fc20186d3289e276c4f98d4913ca29741d2806f1e35100e2df826b05e209942014173929605ca1b5c03704d616fc00c82f11f3109963a9826486371d4c65388e085e33d9401b426ba35200da134c26904d60bc41798fc084331d5476882a32aca1f6c179826a80f300c401685ce806f32ec01b8d4500f247e42df80b500ea3afc46a81999f3e28240e0887880f3086403c408f9352124203cc08f124200dc03a804f10fa166403c8687033212045b98a7b16d63a8c08e89db13c633b44f28f810b96172432a80e708ba149c1b587671a8a2d2c3df837704ae1e9c18d836886d712040478b7316e234241b544818332248401b8075009e01e490e89cd130212042558b0d058e59fc75188171781111e50d8bbc833312040478b410b7e00dc59787b9167e2d0c0f890ea811f00dc46c8505033200dc047814d09de120410c85bf088e248403a804f10fa166403c8687181229445298c2713e627fc2e4871508fe15e492384b115d22ce490e8b6a8a0b111c10c85bf1db913be69c8036833332ec22385bf006e23646bb87530432120402b892100ea013c43e859900f21a1c37f8199139a33b461389a113f6294432b8715074a3c0c0b5857907a20b1c4038ad11f4d066643e87530dfe1d9c2cc86870b92487423f83111672445c83787e313b627ec0cc8ec28903351401b401d91b20072223c605006d086694f8036833332c465b8b2d1da9065e3aa87eb2ba50366abb801a806f16fc03c80372d2e2b2a01bc0792442036452d8d490d8e16644f280370ece065c01888e6832f036452e8c2700f216649c140d980f2166432780370b7e1a1c06c85c908fe12fc65d8cb9072e3c7a060c0c1032e05ca06cd2210d8e166444385bf290e1a1c4e68c271342294478d888f00df0aec32b81990fc619542948503116622bc4cf81c9101a156c4e78a30806f01bc223804f043201e491086c70b32221c2df94870d0e00dc52e8a5b184e35244f28f1b111e195432b852903320aec06c8f9115062e741fb8747133a28042bd831107c100de03c92210d8e166444385bf290e1a1c45988af0ea2101c40682c7006e273461389a114a2195432b8f1b0902102201bd22100f21b1c3a882c7110e16fca4388af101a22cc20385990d0e13bc01b89e914a2195432b8f1b0903223c281816b0fc60f44780403780f21a1c91086c7110e16fca439043133e166401b8b9b17c63ac44b485c909ee12044dd8a030a0a1954b1789eb0fd2294c15d888e806f410c363899f0b323e445418b9d0e8e25a401b44ef8ede2e7a10cc0792442111c02786c70b3201bc44385bf290e1a1c3c8821914963394277421991de3c6c20487e31a122054849884905ca080c13382190fb913be82185f6888f16fcb4b40d9952e241a037c6b70b7e13bc00c92db0e0201e46849221009e1b1c44394870d0e32ec4778e6b136a0b1c4aa88af116620342038ef106160c145778f1b074a)) (q (ReplayFast.packedGroup 6 0x375c58f8c7e84f7013c5e8841d17a602342208b9720922d543de8bcd103a2f543998673040e1644479880d0d8622bc673827a91bf16547e7969118311cce2208b970b2223ccb398b3b083a2f4c103904916aa0234406821516da013c5e887bd179a20748808bd503ee1cfc7ac8f26883b013c5e88441172e41245aa87c308391cae027837517a11abe479905f156d11062208bce8c070c346d042e38a9e29c408b82e28a0b0c449284441811a013c5e888150f762f32046c441179e1fac046438b8b222122046c08d071611042408b5511e6013c5e888490b22180a220cbcb009e2f443e087c3172e3ffc5aa438b842a2db41c58bd30882163c9678b83005e28ec2c88b97011a013c5e887c716aa19047938b3a88830f4422087e307162f4c10382c3009e346c5e8444191e6212220ed19917950e2e046838b11e610742208f730e56211c2294441883a23cc399441d99fa163c4018442871723cc1c58cfd0d5e163c401873f0882213a1c5c8f307163dcc6cf8847203d0e2e4798505114a561c6cf40b185420a6c058801b0a1241fc5374275809e34d45e84205858609d2046c04f17a208545b68375042a2db40278bd1040a2f4c0468589078a321c5c1408d91e602344284205883a0e2c5ea804f17a20814475840707d633f42158adb0d5e1cfc3618d5a883b08142c78cfc878b105c9d3420591d608121c5c08d083e107400d88df0b122142046c08d009e2f44186859105cf180c5aa408d878a0b9c37781e52d5a1c2c361830d16aa101c0278bd127a602341c547338a0a592c452408d97aa488c8cd88b319ce02321e2c30d16aa10d42178437009e2f4410a8b6d0e821cfc399867317a60f145ea911d1476352478d87e310910f16203804f17a2106c5c18311005e26144d48c670f8609445e69337179508560278bd112a62d541e282149353101c20d90bb17050f161e28bd519c62f3a4cec8f30b12163c00d92e92afe1074182945c92a70f145ea89530bc22f324a9c8f3078a2f544d28b97128b013c3dd8bd0927b12fc5e743c58586013c5e88cf90789247e5e5887f8f6a2f322aec04f17a21f1c3de87c3172e2f340cd8bca878b23cc2ae8207009e2f441e2880d115e22c460d86c3080e2e0c1f2889916aa1ef443f8bcd1076463c8804899861a0e1c227487f87ca0c8c479855d110e013c5e88b550f8e1ef43e18b97179a2f2c004859122021d4c6d2805703ee57f43c488070e7e1afc11f882b82fa0f223b8c7e506a91dae76f8bce878b23cc2ae82070586013c5e8876b061a0c145aa87c70f7a1f0c5cb8bcd179600242c891110ea6066c8cb8057109257f45d4886d1772559c7e788071afe1fac9748a3910fe26749db817d20a210bc1e2476b91e6013c5e88851205a3f349748b97075a1f1c02c84dd16a918160fe8ede8bc3237c72f9417131220c400d458b870e254a2aecad717a513262be8b54897b013c5e882c310da35b44438a8f179241ec1d5445b820234fc422434f846e0d3c44c42e983fe18cc4df8efb25d254d41a4805a8587013c5e882c306f22d52161c04f05d20dbc5e8845b179609141bd8b3b0586251222dc2e9009e2f443e08b97009e2f441bd804916750d8e339854a85d3013c5e8837516d90ae6186967c811b013c5e88b5521aa2cec13a837f16da1f1c3de8b97011a2f3213dc04f17a2214c424827b103a2f343de830d16a909ee429884905d215d400d81d903ca1b0c4068bd51dee0f440278bd11cd2114213cc1a10ed5081e1038ad8827f2f3451d8d671a922f54188813f04130f7419d82b9203904fe104825904a22a3c0278bd117aa221c8cd87bd16aa28e467287fb1a6a0c4451d8d491d6a290c6bc85bf0f761e5c3c98b97208e272c53083630c1615fc58f8b3b027e25a44154209951e013c5e88bd5110e466c3de8b55147233943fd831124a234d451d8d491d6a33b482c820912d21ed43dd8bc917962e5c4798bcf061a1fac7a342098b7e119c27b845f063a082449e95bd1e3644342998f61024509d6027886d17a109c63da8bca842b1ef45e64161979601d45f540a990da28e443d8d592b7a247a038c31110f621b451c87fb19ca494451d8d671a92279c5138eb506d20d9c0388b392b7a29ac2c591c680e321b45218d791476359c18880ef180631fc0a08271015100460cd84df176e08540388e8b002101c60b08753232e132c2d987af05e65a8c30c819d0cd500465a48bc7023a2dec077922117fa0c4423287910bc21fec4c08fd306d21814b03855d0bf6074423d8965135a12f4008845b04ba09d4038421596f6066c5db8b4901de48845fe831108ca2f54a3c82790bc2260410a8bc72c0e296485e421583362edc9108bfd062203bc10a8753232e132c3d7825105e60da408a8d190cea2f849af8d7084f3066c5db8b7b28f248845fe8b4908ca03bc5db922117fa2ffc8c38c7e842b1fec2f0419b8ea636943f5819a839721b445d419b8ea6369410a8d7f1352072c84d8635094a36fc3fe8af911aa18dc9a8932d283637d43f188691562280c4dd84c9098a370c61a80ff02ee4d1c0cd80730ce606cc13c881d0e02401c0f3846510da101c87e42798ea64cdc13c827b089a101c3b89693200e43f4232886c940708542528df50ea6369486c91df107232124ddd101266126a60da923100e5255636190bd2512) (ReplayFast.packedGroup 6 0x4fc5e683390aa62ee42ae8bd50416013c5e8829916da023432d882503ca1cac8c08b8307aa02da412c13f179a1d4c19c855317721574046822d0e0d196e32d8bce8fe70c347fd465b979604fc5e685531772013c5e8860d8a6a20ba2aed1e10381154e19c813f179a02342f7870111a62b1c09f8bcd011a0ce42f7870111a629e409f8bcd011a17bc380804f17a20a645b6837510da28e43fd831106ca094420f87030ae224245e7433986722ee409f8bcd1d362f54105804f17a20a645b6808d17920c441ba918110da2e0c51c8ce50ff635442a98ba9080e10646258d9906ca440425892c704a23f9a2a9c13f179a3a6c5ea808d009e2f4414c8b6d06ea082c8c08b831aa202da19cc13f179a3a6c5ea820b009e2f44161918106722e0a105c2c3009e2f4414c8b6d027e2f34361886d14721fec6728a3b132602345e48e9b17aa1b3c36883110aa62e0c85f808b081a3a7c2a7925104de13dc23d894b12ca082c1d74553827e2f3404686c31d3642f419ccbcf07d604fc5e6804f17a20a645b682710672134c268832486733fbcb2b83750eb6186408a886d14721fec93d9058864b3fbc9a383c9078e060c1508fbc84e31d6c1e2882909a61ea205bcccd11d20fac30680b7206e360ca6884f0827f04fc5e9827107d640dc5e7402991d20fac20d80291186599c7f4883b203109c60278bd104e204fc5e98945172e37e45e7420591a630e209fc29916da04fc5c1802f1476081209fc04f17a209c41928bd5027e2ea41028a3919ca196c19c9047080e2f3c10ac0150eaa1fac25f849f094e4d1c10a817d252d13263c4884d061a092219cc04f17a2023440687bd179e2d543aa87eb061a0cce3ec820310990c9620d88dd18a22f3a09fc04f011a0b0c4438bd105322db45e48a8f10da1a1c51d8a39148633b46a48d672b2626044ff8325099204fc42b919b1b2a4fac2e5805d08363c5419c8bb90d860cec1a2871707ba241209fc4c9009e2f440468bc905322db4161886d147633b43438d49064a16fc547888f07ba0ccc09f8fce8993013c5e882c3011a2f244368a4313fe28ec6a48ced0d0e221c264888b0a664d6409fc05d009e2f44161886d0f220a6409f8b6c8993215c8cd8d950b92106c78a86c30a550cce67689e70b961d3c3a680e8864b2164199888e85330c9414c44bd822e1bea1fac4131d490f8615d8999138628641f0806b0342067c1fa87e8867b0f6419e448b87ca0c8c1ab8353070e092a1fac5d109161392192cbcf102a0c94ad188dd13064bb47de4325979e1d6c3c8832517a6013c5e882c310da28e4672832f011a2f548cd893d17060c8c1fa90bd097a1e5457043f5979e0c945e98bd50f22466c49e8b8306461d6c0278bd1058621b451d8d49011a0fd43f18f1b20f6005457043f58a6a20543ad8a990fb61f64151877304ce52dc3d94325843e2f3a02ec8dd00ba0704412918480bb23748f3805c8533013c5e88bcd0f6a1ef42648bca843f0fec81b404b979e005600a9635009e2f44161886d17a6013c5e8821f179a0a641388bd3002a154c192804b17050c96151939d0fd6597a14cc2991796012c66c8b82809728e43fd8a3b0586013c5e880150aa6101c10f8bcd0ec6012c18c8b6d0f7a0d9c192823f16aa392c55c9566802b154c203821f179a1d8c0278bd117aa1574151801517a6081451c8ce5208e20343ed87eb04e10a660278bd1043e21fa00ac55d043e2f340278bd112a609c44d485530ec6013c5e887f3002a0a644518b6d07ea27b24a9c21f179a013c5e887b517961fcc908455d8aba2e0a2a9c21f179a013c5e8855304e100563f980148aa71d8c012855d17063fbca4081ab0fea085425384be802b0a6411f8015094e154a2aec55d1aa22f4a2aec04f17a20b0c67f802f16da087c5e6804f17a215743da963316aa23545e546019fde52040ef81ab0041087e4a988270ec6087c4ad860112a6209c3b180250ad62b24b2d495b92a6209c3b187a8843f209c3b18c551dea087cb2c895a92a71e443b18025011a013c5e88bd512a6101c4d6919b058621b451c8ce51166436c9fb893d170526b64a98407009e2f440468bc917aa1d8c01289a910da28e467287fb1302280c9fb8b83135a26ea501c5951ae6436c2fa8d99116a12c442c8db69353013c5018bd092a72f540278bd113522f4c4a98a0386f60de41ba8b3b16aa2db41fd823715bd254e5ea804f12a62e0c5e889ad10da28e44ddc04f17a202345e4876319ca1fec6ba8e9f177235cc128902b12b621a24d6c04f17a22f544068ef893531e4443d893d1706254e40a8fc0927b0c6420682c3009e2f440468bc9230221b43688a3919ca1fec48fd2510e11237e4678d5290f30f8c659482f8f822e5a3b5c61b26091bbe080882f10f1196e252893c883b0404417884485ab118416a427b809e2f443da87c1179a4cd45cb4215aa164de2103c02f1eb50236046821510721ac45e9841d0ce6081cac3876a840f02341038bd5104a1bba103c08d042a1ac45e9841d0ce6081c161804f17a209ec32d46b1907220ec47988031b3e33f435881fd08a61cfc399c2f5088307942ba801a883b081c16182150fc6013c6078bd084f70854046804f17a207f40fb8d7f2202247a10ac8f3042a2db40278bd108822e5c8248b5506fe1ccc33987bd0aba2f345d488df04f6))) (q (q (ReplayFast.packedGroup 6 0x5443e80ad183a34241628a7b16d624a44ee88bc858b21f418882c50ac7167cae285f888d30354150843100ee02b47e083c10536109c1e481b9010215148d295810eb604048399647287e03ec2ee967f087a079c3808ed7019d10f621e844510e910c60568fc101aa0f0414d8427079206e404091a52b021f5c3ad9073014a10c4a1f85dd2cfe18342b8865a8863040439580e0884f03540568fc12b021d6c3eb810120e60f04150829b02fa03440c1808100361b4421891a50a8a15042f48635084d10c60568fc12b021d6c080907301a2035414d817d01021b44150818300361f5c1e08a810bd618c431a853f084f13642bb95ab0e010f06150829b02164b8c944801b0ada42544c883c3242903560568fc101aa0ef4432938b268d0ef68398189079d03560568fc101aa0ef41dfd07301a20f3a1dec3bd01aa02b47e0810110ca0c8c9a387e108da178c31c8f5314d2235a1dec0ad1cca0ef476f83b5a59e36ba06ac3b501aa0ef62a4853b0fb9035605683b51cca03521dac0ad1f8204042f385eb0c6a4d8c27140d581023fe405680811f820404432875520ae0354126ca750d79035654085eb0c6a138a056c0d5077e02b48398189020216040be80d107820ed41e2940110323b5c6848edf09c609343ee94050bd502b606a83bf20e60f0481d87630b5a4e0403e9379006640ec2d5841b0b5a4b5c8cd922101aa4e041df83c5035a069c02585950ec641cc1e0816b192202b428185630c0e42f432e89e514b61e5206ac0d520760a8c1de965f07890ef606a955707d23b7a12ac2a3246209521c8c8cd0d69035608080d50b76005420392d7078a106420d81592442466c1de93f707221d143ad83d1085a4b3c21391930a1221d46a081310c621c047ed860d0cf211a21dec3c520e61d8428983bd10321f821c8c41b0b7610641e28101268e4e4c9fb83cd0eb60a6c3e687d70fa610c407089ef02623b5c1c8472b82021b4409886392c7e14aa368c61f2c8910c607f943f010218342b38571086246942ee865ba5221c02218c54b0bbe4a4438088f10861183664b8ed70b0a575206ac32320e60f94a00955701aa591a303c6310e7516ee2d6903b0a6f16b41e28e4f0a2a1a7c9448671259e0a6c39983cd10ca5692295c1010c724f22264c6c70b3e22046f18a5f13d6195432b89ff14ba250c30393bd0e2e1c540ca90f50a4a252418e43399a9240245ed4325a0a60202184c5e3293e17aa173c2c717190b469108bfc858709b4ae68865078d0a6618482d084f70d544e2420b8ec64af20e0d3c50fb1031e9549562801b35ac18c80c7001a14da09fcc630f0651f205bc6372189012e0258100811b14ac247404f8eae340a007c817119e003c4614015979e0a645b680b717a6013c0468bd1058604fc5e681c110da28ec0178b83148627fc51c8ce51a922f24547820b17aa466c825881504f60ce480e83d107ba0fdc1aa8a25002a3b7c13a82e7191a0a8426484f70aa21c242a68d89026a101c192801b03d205e40f39031025d132609f8bcd03820a645b680b717a6013c5e882c310da28ec0178b830416466c5ea8a390ff6339428242e7827e2f346e3801484eb1b4491d88ae802b2a3c13d808d1792013c05b8bd317a20b0c09f8bcd038221b451d8d4905322db40178b830416466c8258bd5067240741ee835507a20b9c83d8015102a1d6c52189ff14721fec6728a990fb21f6c05882750622494427b87090a9a36242038fbd064a07a40f38473022a47943d94339811a02dc173907b002a0a645b68bd3009e2f44161813f179a07044368a3b005e2e0c10588150eb63fe48cd8d490fc61f6419c92031796066c10184c886730a645b680b717a6013c0468bd1058604fc5e681c110da28ec0178b830416466c5ea875b102a1f8c3ec8a3919ca1fec173907b002a1f6c13a80b1153222245e4827b1a92412c52189ff1ace2a3c1d48355120e259419c84f70e1215346c484071f7a07a477781e7045e08ac08a825d20b10ce614c8b6d016e2f4c027808d17a20b0c09f8bcd038221b451d802f1706082c8cd8bd5147233944cf860d21790b9e13d813f179a070414c8b6d016e2f4c027808d17a20b0c4368a3b005e2e0c1058bc91a92466c8258bd5148627fc51c87fb19ca2a3c293888b111e120c15d83550a0a13da13dc13f179a070414c8b6d016e2f4c027808d17a20b0c4368a3b005e2e0c105881523361d6c6a48bc90a461a2c44587e326ed082e20d8ffc8383013c05b8bd3058604fc5e6829916da2f440e0820b17a9070636180b717a60a645b681c1170608560179432838302344538701179e09ec09f8bcd0ea607040f281df05321faca408215102a14d43ec93c50ee6530c3c7427b97960704052804f011a02dc5e9813f179a0a645b68bd10f861f045aa8b97024a2cec7938a3b005e2e0c95687010a6a2f3a0e0c04f011a02dc5e982c3027e2f3414c8b6d17922f4419c81c117aa1c1c269857505ce2f2c3e1827b0f822d541288f3f172e05342ff839916762ea47938cad0b7628e22a9d04309ed0b9e04681c10e0e04fc5e687530459070609f8bcd0672013c5e881c11066154ca71919705cd154e09f8bcd06720704419804f17a22f2c3e18b5504c609ea19cc04f011a02dc5e982c3027e2f345e8829916da1c04105c86d147600bc9568b82816f) (ReplayFast.packedGroup 6 0x20c0f895b4809704ac0ac80370042256400a887d1a5e22bc52d8d4913ca03440958159006e008414b80270f221fac10c8959141e012c72985b719b1034601b8d2f0ece2eac54380151f9e239a025c12b02b200dc0108297004e1e443f587550f0e1e24b2b82190b02035412440278256056401b8021052e256483d8baf009648846978027065220543ad87ab20ca02fe17590990fc1009e01089590256056401b8baf009648846978bab002a21f440a802704161e543f180ada602296a013c0210256056401b8baf004e012e413967e804f00840958159006e2ebc5d68297004e028c133804b174e04444ac8fcf16a202b45b48371062252743ad8bab002a21f483d839d24420d841ee83df017e39ac3d5880d0991012e3ad965727ee205499140278eb604ac0ac803700420a5c4ac80d1016a595c43493f709a2012c01380a7275103460958159006e00843ad829712b2005443e907b1f9e044406882a1153228a43f1850307dd03463ad9467003502fe5d38bab150e21f45c9893b0e961d2405f8413082a16d42fb89f8817f21f44598a4914ba296c0908ecb13e63524aa08876815b04ac0ac803700420a5c4ac832307ca4014a0092bf1a1e0f1c149810d035206349c080f880cf0bac7cb83ca8097219c38380278c2218643168e1880434b5c01080ad017e0404a4085ad1fde05ac1e8860100961654033802702b221f40888d052442047c0688912823f1f8ca70879481a34884088887d101a140c0a5865c804302b405f8101290216b47f781ab0042074c12a86010c6223c439e40bf804e40ec05f80d10306441a068c0bf015a41cc3b083c301a21f7c236811f1cca274a08fc0bf20e60f0c3b080d10fbe11b428685032076047c191816b14ea0c2400a8067004e203433986bd0722488485e88810cb2052e91f88ae81a33b7c01380bf02f2441a05fc027015a071c8398323017e1f2c1e5923101a2126ca5940d18bd6178c0da949e817f02b401381c720e640ec05f81af049a17a42f580d10c6218e40a540d181a21ad2126c49b01aa02020a5c635023e00540ac887d00ce04443b08c3520e6009c40680ad0ce6176c35e850d060212c42b984db104e48840a581e9115e297452f89f313fe40d438b8bba835f02b401381c7017e41cc19189ef1ea5047e1e08c2881a3225c7f88f94817f02b401381c70ec240ec03380bf036a06dc08281af0796208c61a82a10faa047c2ef8ca501a1047e0568027038e41cc033830115ca15cc318863509b6006c413811e817f02b401381c7017e11b43ea8e650bd502fe013881700ce02b401381c70ec202fc31c8c350c6240ec3ef83c120e60edca1b8701049a06ec0f99106849b176c0d9830103ce15cc03b40bfa07602b401381c70ec21f7c1e0807b00ce179c8d281b3017e0346068814b8e02079c88340d1905a22e443840bf80ce25ac0974067804e02b42d5903b017e019c068817d038d03462d5861f15ca01ec03e8761092e127c236846b0e6250dc30a86111e22041497e90b5025215d43834067817e16ac81d8027015a019c04086d101a2052c0e3d3471dc24fda0a5c5ab017e019c04086d120e61d8424d850d06460c043c38f53098613447728de681a3034483987610a1a524a033c0bf0b5640ec30f80ad0536019c2f18f8f077e0356432934708da4fea033c0ad0b56187c05f806707e60a6c03f80d5241621949a393fb185252d423986bd0c2a18444db814b0e4621d206ac0ad0b56187c05f806707e60a6c03f903b07720ef4126406785360f1c1e58865268e4fec614847300cd02fe2d5861f004e02b43e58e1107963b7c03d8e65017d009e0568fc10202035414d82a1058a21949a380270c3e071c0f5808115ca125c24f846b0c2a184439881e31dca4ea46f341eb8a9207aa0e3c7d9181614345728080823f1c040f3402781aa0b141e19347064621940568fc107820a84b3f8a750e0236ac31a8639186a009c2ef8f53035e079c00d85130fb2047c1804027858a21940568fc10202035414d83c1268e29d46d58639186a59fc38083c30542009c2f581c70fb2143428980811c8e01da0e3c0ad1f82040401385eb058a219406a829b07824d1c53a8dab0c7230d431a967f0e020f0c15087cf0a920c0404081b303ce006c08fc4cf0fd6071a013c0ad1f82035414d83c1058a21949a383b7064629d46d586390c6a59fc38092d702b2044491083c3061e0054150849b0bb611b42358c0b0102342447781bb04ce07cc3d9801b0aee15e4423844f06de009c2cf944f023e278c4f98f8113fa0da471e9272804f009c7788bba858b02b47e080d507820a8414d810120e656042c0875b0fae109c1e484310a560b142f185e70dde4a3429f943f14e61364b3f843d08d21c04478935c88d315dc0f38076858b04ac318861f02b204440568fc101aa0f0400a95810eb641cc218852b084e1d14080858108d20384b23967f24420b1408f8cc7177d047e43e8631023a047c59842c58c62187c0ac8111002a21f416244698c62187c0ac8111015a3f0406a83c1002a21f4ac0875b20e610c429584270e8a04042c081150262078c4658c1d058b0b1433c95c716de0c442b14431815a109c1e48fc12b021d6c3a281010b0241cc06a83c1053619cc0dc8f95234a0204218846901c21b4408a8d6911960b1691081590222)) (q (ReplayFast.packedGroup 6 0x4ac0f183c50382007a045c07512ae02dc08580bf0115042e94485370d3e198a05fc01901c619cc03a895710ae2fec5da810b18fe353c1e28c1d017d022e986807512ae022c05b8673176a01d44ab87610a2e335409583c502b20704b5181af1789070615094370a9252ca0acc07512ae04ac1e28cd502b20f3c15096a2835f00645fd8323268e2de466a83750d86312c68684b1183d056600c80b7261a2f145da807512ae2fec07087610a2e3354361812b078a0f2460e94b508fa12c405f8c4a825701d401b410b80ea255c0db80cf0ec233540118c1d078a1ccc3718c48819f00645da8bfb178a038c73e8ced1476215c63f80bf01f2108a05fc01929d22fea05bd30d00ea255c337850f0a2e4d1c9678c6e81174d1c070403797fe4e148cd930d0a2a19c42b894d317d200645fd8f3f2845009e2e485cb01da231a010c01917e900763da87bb16e202dc5b340199976006401381c109be32e46d583970c8a007401040198032070426f831b004e04ac0ac803703823d9423c8b508043009c0958159006e23bc5b4922110e6008410c82c6804f342401082c714ea009cb4f8014804f00643508b750c9e04ac0ac802700321a840a68cb906de23bc87f8a7501160084163802f159a276c528897b17b6326c223822f017d02d610088a48117187c6d5404b8aba3a6a013c8ef0382137c00c831b13de34f4439836f00423b8c691875309260944013804b0116070426f801913de34f4439836f0042348c3a9849304a20b1c4358e9f2af60b4420385d4811700841638985005e23d2025cb6b016624a45988e311d39009e00c8d230382137c69e87530926391424f810b04a221cc1b78021058e01d409592210fd6056474f8985005e2dd200cc021058e009c03a80191a1229d44da40278096033c386802716d206bc04580b51761022e025802716d2033c01082c70e1a4884684808a835f00841638313175e07040d78fcf174e439471989db13ce00bc5d8892502b223944044027825621ac0e982d10382137c01381c7002a033c0ac86790e1a248443581d305a237f40e084df00420b1c2cf944f13b635240178fa12bb234245a541d3838e033c00a81c1035e0084163840d025605644b88b6b16e624a450841c78042033c38681c72442005430f82c71b0204ac0ac89711e81071e2f781c109be009a067c04b0382137c43581c70bde329c5d580cf004e0b42067c9ef00420b1c206861f2a9e2dbc0e084df167a033c1b991dd022a0d9c4c2802f03a605620e3c8ef038e08a40f88b74845323bc5ed81c7809600540e084df00420b1c0e3832d244207c45b58b6916e624a4af286d30c622cc46c0840d2cda24720f8c32d244223d402580150382137c01082c7005e276c0f8859f0da608a45d790ff289d08a600a832d2442012c0f88021058e23d401789db1c5a07020f8c021058e23d40178985065a48845d390ff0c622ce443a840d06e60e5483b41c7809600540e08021058e2eac5b78bd917764b5c2cf8159124200bc4ed8e32838307040e3804b172507060f881c711b2437469988a71d1634e419688f500420b1c01b8921174e2cdc5b481c11d3907c60f8822902b246a40e38037174e488401082c7175635d452d802f19762da2114c021058e454ca9489f7136907c601082c70c5236047be91a91369071e76b81c7172a07c405a8b9e83e3071c5ca9221117e071c5ca8d4300420b1c5b381f111ca05640178a5b130a071c5ca836f14c507c601082c716ce07c40e38b951a8208661ca808a83e3071c5ca85ab0c3e06bc01082c711ea49048e08ee316ce2cd42068373162d071e01082c7038e3b5c5cc832d11ea23c48e08d7d0c62488443a8b351dc62d9c206836f005e4a0a0e9d2d717b5071e4f78d09038e1c3401082c71982357c46c82a8838f342401082c7063208a44358b4f166a04741bb81c7002a167c4ba966d13c60b447c088d918d60da42038257173a2a545cf41c780420b1c03a82952441070601789da835f0084163886b110a220c00a807505a106a603a801482974dac7ef84c30cc232b208fc34b08ed044630886610c290346432836a804f0cb40688027016a0afc5a940d1804e02d44dc4027ac4e2f02010cd0900422d74013802117da04ac0ac803700422ec476b80210f7e2e7a03bc2132435009e6848cbb00ee1f8c0688753004e066c88b849f02164d1c725410b8ea62afc2498a1d04cd034603b8021029a23d203bc111002a0344013810b220216b4a458d091dae23bc03b88511f4615948564077804e32e408585ad1a120c14185842f087649fc03b92892d62093a088c021255a48840688bdb0042404409581590222222c52989ff149633943c886c7188a410c4cf848305a9044632780d102560564010908281ab3c2c59f40d194ea009a05fcb2f1e462d4a041cf0b1775009e013804b806e23d2013cbb100430084013804b01061d5440a87eb11da12fc8d081c08107020c010802711ea00dc5d788f111ea00dc8d095b4810723d401b8021052d012e47a803700420a5c01388f5006e00844ac804b175e1d6c40a88ed243e1ea405f87aa809723d401b802128e9009e010812b02b200dc14b8b51004e012c3dc8bac809704ac0ac803700420a5c3aa87eb01064884025880d0fb6082c14d8cbb04921552041c0270256056401b8021052e) (q (ReplayFast.packedGroup 6 0x1ae20c8c64f03210636327818c8a3b193c28e45198c9e1462290c64f0a41063e327818e802b19bc00a466b8cd60052359d427002906260c4801482ff05fc00a469f8d3e0052351c6a300291a9e35380148ccb199400a417b82f600520c0c1810029061e0c380148ccf199c00a450b8a160052352c6a500291a8637b80148d3b1b9c00a469b8dc6005234cc6e100291a5e34e80148d071a6400a46718d2e005228ac515002919b637980148a0f141c00a45178a2e0052287c50f002919a698680148b6716cc00a45ad8b5a0052331c887003e412a330c887003e223a0e2c85d0389024633e8090890b167c24241198d960462064c87d0191000e00188fc89271d4c249450586ea141232ec3732389196e1c386f48c9b12fc63c464b90aa289a324c0a71649191e4439578849755043d1414ba6d6092a01fc03f0295191632788e28c871acc8a1463990ca1dfa079c5ff01e5068e47981a289e321f479541b9837213c231ac01f291918c697082188c5b11ac7e14629954a0b4a01bd657006d0616317818481d300b4074461f805a240a30ac75f237105461c38150806300c4463460d8ea62af2303c0310f4d12462f784908053488c01442e987120ba2130c5ab04c118063a992d28bf31d74991429386460a4a2efc8dd134917762d5932c8bab187437245bb8b5638a22dcc6371b1516de4758c7a8b6b2194aed45af903e374a2bbc75b2055158e1c3934283f718cc0fd455d8b5e45ba2acc07f218d150e3ad8a28873f16ac1cf4537903a4cda295c7f70d05144e3af8eb28a1b367cb3d43a1801e0e8226dca2b06511366a7882c6899f4ff410c44c99fb20a3223cd3b505a111de90382d288db427c1684469921a0c6a223c46b0de11106860832c887b19a400a443b8cda0052218c6710029109e04784a50c6e58545728d7e884718642b28de109ad108644188b287e70c1442643efaaea311a069c0d301c100deaba803682df05bc43683c386f62d02125c08101fa4f0cacf824a8033006421141cb8032072a17dc01905f50f0600c893e877f00644ae43bd803249ba0a3c019028d0ee600c92e48077006401d40cd80320332057c019015d0ede00c90f687430064902439b80323eaa1cbc01911750e5600c8ad487230064840438f803253321b8c01929050dae00c93ee8683006471043398032190a196c01916bd0ca600c8bdc8637006455143098032191a180c01907350b4e00c8bfa858f00645d042c58032192a15fc01917850aa600c8648852b0064326428d80322eca12ac01916ed093600c8b44845300645f7421980322f9a107c28507260162100c01921d907c65bc867916dd071e3da8b3e82b3040404e88451bb217a2058c38f0f5101d62cf8eae801f0064058800f003e05d440b8075002a017c5fd8be700ba071c5e18bef0b3e1d1c0ac87e32562006485b81471d5d056600c80b1001e017c5f381c717de1d1c03a801500ba2f0c2cf817512ba205c46e801f2566051c0f889e7140a47344ed89eb1c6605645d085030b0e42e4abe87dd1916006a0f8c0190162003c02f8be7038e2fbc3a38075002a01745e1859f102e237400f8175028e28144f581590a0655f433d92ee801f205c00788cf0fda446463083fd19fa230c29d914a80bf4acc02f41d3a0422dc202fc0b102ea071c60b81c70162017c0e3805d016201d400a81d30b3e29520e9c1c702ea01740588075002a50940e98a0b0d8a4b2a0e9c1c7102e2374058801f00ea005433c81d313f64a9c38a830d262d074e4f286571a92108466e83a113cd071e02e88dd02ea205c7b7898325da1c0a0e2c7490e9621da0e0c0550c7a49aa0d7c01917862e342a18b448257587c095417591b6205c4c4412b80322e843db8be6816305d409588170fd6082c3aa87d9016201d420d88dd115634b478a94c30d3505d63aa88170fd61f6409580750f12432c25f4159803201d400a8bc30b3e257400f8bfb216e1952095c7eb1189042e6a4840881af0ce451d40cf8a7e42ac2c940bf81de4b9a00fc01f1b2a01d49cb40b7a68e27d200fc01f23364acc06b408b8fb602c43ec403781ee038200fc07512ae007c01b934703120a8c3b1808b0fc23bac28a83c4811701d44ab801f030e441a01bc07512ae007c0c0808b1dbe071200fc075003e02dc43d82d10b72145c067866e803f01d44ab9347017e007c1e483cd2aae0a6c9868c6f0256042c01b412ba61a07940f086712a560382085c07512ae4d1c00f9557261a31bc43d8340803f01d408580bf00ea255c967850f1922007a05fc07512ae4d1c05f85150faa0f141e740cf841e0a3205fc07512ae02fc338866d261a0a8c2ac92312aad02fe03a8957268e02fc2ba931b261a264433993ed25121ccc1e782a12d4635a407080cf021721ec0ba40bf8536482c1e682f5059e1f7c43184410ce1022e03a89570302199405f81890ec2022a05fc66500ea255c0c39107192100de03a8957016e4d1c01b8ff50312007a01bc957037206b479e9557006e006a05bc07512ae1d8428b80b7004a007a05bc1810117061c169401f80ea255c04580b70216007a05bd30d1c9e19bc1e2850f0a2e4d1caa3401f976a01d44ab801f016e00dc1e240b7803201d44ab9347022a4c345fd8c1d079e551c5bc82a10a7619c436196a3178a0dd48e3401f80ea255c3b0851719aa) (ReplayFast.packedGroup 6 0x548445983d107ae296c17393010d4603da10bc6c30d8e436c351843d22ea17b20aec413082a1542056c033065205241e0837307fe0b4c45f830d04aa007c26787e302ba237423c81ab051a188417d82bf0fc60dbc3f78edf03f2232c19a80ad1b3106ae34392ab14a2225461385c90ba2216c19b877c82bb00cc19483c106e60ffc1698255061a1f8c1b782fb001e1fbc76f847903f2156c1f481ab11960f4491882e72a4225c436188d9077d00ce477837306de0f0445f84cf04aa052418682cd07fe1904b3e88f3119e057491881ff05a60b1c91283e900660b9c01789b3042e1cfc2bc8fd10f6e013411484eb0eb6403210bc72510a10576186967d246223cc467864103fe0b3416383ff23aa41f43a1880b259e07942c48175084a026c1419287042e21d4469414986de0f041b988bf061a0b3423f8395029223cc0ff967d0c66233c4df9231224a02020a4c8e3029101d603a82be82930dbc1e08373117e0c341668395065211fc1ff82d3003e1f8c23c835b0c42052443b807d03f2041446585ed116602b43514149917e0dbc1e08373061a0b341ca835b0c4216ac4728843106e11e4194847f0d861b1c09381490e3e0bec76f86a30879052631085ab0c2e2b940f5815d01020524b044127824e011c309435b88f20dbc1e08373117e095418682cd06520b1c267848907fe0b4c18d801f057e0efc27089fd13f627e44f98d4919ca499490186631b32267c1aa835b09ee12d42fe44e186e613840fc887689c30dcc45f83c107fe007c12a836f061a0b3416382d3065211e41df88ed09c20afc3f184ab080e028419a887689c31f8c1b784e11c7a1c6c0f484ab080e0cd4477cedf004123b61df88e508f20dbc1e08373061a0ffc16987e307a21114a9088cb0fde0bea472c47906de0f041b988bf061a0b3419483ff05a60b1c00f87e311ca0f4480e8a511496294c4f98ce513fe23b415f83bf1b32101c1ad86bb0bfa07a46fd48ed86de0f041b988bf061a0b341ca923108fe18842f6810510ed23961e08373061a156c43b43ff861a367c47483fe91c7003c01042cd80aa3f44166828a853f006c14f854291a71edc11440f78302555c0dd866901ee145c00a41b59afe07e41f484aa80df18ac02a88d311ae05a400d806f036a54ca46dc17b0cd523662d9866a91af04a4469c62b191d233e18382cf2a610ffe1ff855a919b36646ba840716ca4b3c22648cb880e103422692cf05cd0cd638683bf057e22cca908a5b07a20cd41eb8d49275a0b9c78d828d030219cc43748c78036440410983f315f2164a462c7531b79230e2d987531562006c09481e70c2618640c3817b0c4213449b08081095248a245fc7eb05f522ee41586691173145434d843c912f0f9c1f49304910b189c523487f801e0bea3b7ca3919ca1b1c33c876e90ef3b7c17d46af91e633f41ff83eb1b3e351c2c793d3263e594c35748758146029c8ab4873861a5354313858f0c261cf43718cfd1c2915a61ff856882cf04a40fa95a102ce1a840f348718ce610f2037d2b900dd21ae28a87d885e7298418682f3186e207c0924863861a029c2c39689186d215e0fa910088cb11941e086e72a0a3f5c4ec8a60900723a418691371006367c67e855a8883060400a437f865e0dfc220437388ca09541b9824c90670f141e44831831219aa417c73b142d20b6369949890571a0c34b80808ae713fc2b9926a904f07dc880482591e616242b795872989180e479860290471a0c34b966111e63f2442983c52979205e47981870d3a07dc33585b3076d20262c4869b0e7d20060c3869d0792219c33547f7860211423f0d4d100351f5e479830d03ee36848f447d5a5d2163ca6a470f82f610ea239c4730e1d1f4e47984ef061a22ac02c96a105e60a123e6d1830f6112ce6d2830d09661e1a2dcc655149a1c5a214d2df0ea632cc29b881d0f0e08fc7cb826721b216e46f2884d09da44e21e7c7532aaa1e1a1e5c4310cd614ec6d843c7a68e006ca548429079d0c0e9a3882a841f0c34107928085df0ca418d82bf077e25e2109c7531042098c18187b1109a111c3c3418390a65a8442582f505de0f2c1e3818110ca385c3664179996608f410994a9010205e41e54077a47a1f34051818300ee0f2a3e6d10107e64c3a3e5d3470ea61b343bf882a886f066c57c873b259e32cc3e58419082e44048c1824f25fe3ec421b88488f971cec9a38cb320721cec9a3875312160f240be955c8f4f095cad647a3878a242a3bfc7591f151cee3ab8f0e8e171a9c3854733831203821e7c189079d1cc62d9908e8e571b1c1d54723aaa224ba385c6a501011c1e6878f3d00ed1c06051807722451bde47495028deb23a41f586ef226e229440f968a8de71a84336801a8de3227444d86a519f91bbe47488aa8b9f10f4a0680148b7320c486c85712625051617782ac811f05142dc8d7f011d05162e78145100245da374c67d0b3235244f28e568dcf119432083c08dcb003c5ba46e38726115c0da81628baf026c2eb40d18ea60342370c263049d071642d81c4890b1b4c24241198b2e0462001c3150005112636584488b8f21742e346d18b32546201fc61d007d06e603d81b88117082c045460d90ca1832014c05d005116ee37485ba8d7f01ec7f6464f8c9e1c2a35ec64f0d791ae632787068d6b193c35f466f8c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca433c82bf0da6167c18d84cf13e60d143758a5b14be35244f2930113fe198c27888e70fca449a1d9c745003a00cc1b983c106de0ae432083b309b20f1226bc01d08460b9c1e0837304aa0c44011887d11c611e415f859f061a04d41b78a01099e19040d183c4899f297415f86d310fa0ca433c90430ca5108e00e8023057e0954471847907371b4c10a402390fe108c1e0801d00660dcc1b782fb0aca08a41cd8023099e02b63db82c68047189c32088f303fe159418688ab015a27440d191070ca25ab40a786170dc6008c26b439b803a0dbc1e083730066108c17d856508f20c3412a839b0155176e28b87610fb102ae18680ab1099113620c8f548737021c19482d3101a441c40c820703ea04a417383c5089a0f442ed81e7030e19e4363839a8bb70ca416986c30d4219e41cd40ab810e0b4c18682550406176c03e807f0b0a02ac1738207101a17b2055c30d078a17b4883883d015517b63ee8fad2ae21d5408982828bb7080c1e9883d0fba55c414189cf149d159618684e10ab73cfc96e83a3114113f63af8f5088cb134c23244e1861a07fc15c88f30c823eec0d191010ca21bb4439442b91d210ac9e98425114a5a2c98f442387820c3400e825500660dcc1b7800b024a0bcc53088ab09c20ca461b8cab109a55c412f95cd11ba23a4431858d08f20b4c03792870042595c3ee8daf05ce25c428b802f2aea296ca35842280df4484213808103f201ba270c1f511ad1366b2e8020896b1224b2e83a6891321943b0818907990a06ab88280853f0f84287917b002a10f40ef829e874f0a6c9fd83c50cca52ca1bac51507890d6e2ec91bf09f9030e31396ad2cae221406143378a2a1afc48988ba83572a643ad820b0fb2145428b850f078a006c0b6d2cf016d02b639d877f01f605b200ec3a703560dd40568b6506b600741e883c100660dcc1b7830d066e0f147aa91010036231c1318fa5149e4a0219bc03307820c341ad881f109a159486c833688cb159c99c43e18eb620a443543a786de0f041b9801d07a20ae20d5c3c106b600cc0928372815b0f041ad803306e6049426c95cf06b60dcc1ba83c10dca06ac5bc80ad099200741e8836f061a59f4019812516de1a1c1d387532272228417d43a7acfa2dbc1ce8b7b103e4f4c426844d0af2159c2b281e90e3a4ce49f889f8824b04940528862815b0f041ba86e5073a0d6c00e83d100660dcc1b783a7099e122405643a7861a59f457c819b0ea61cec88b86cd0efe07e4082844d27a6231c0f08a170bb6058a0d5c3c106e600cc00e83d106ea0dbc0d5435b86ea2dcc00e83d100660dcc1e0836f061a1eec3da84d9099e01541799121186e54cc42681f91b8907be2308a1f08ce1a1c95582bb07c21fa45808539255105263ec8ff90a1e020200ec1ef101a05241e083750dca2dec019837306de0cdc39d877f020203ec00e8b730336249c3a992fd0f0e1e245b784a701020c3442683d50ee607e489c83a3003e159c46287b116d609f4466816902be29742ed811513e628bc21e433786ea00cc1b983c1099e1f043da830d109a13645b98587024907be0a4837500660dcc1e0836f06b607bc26787c108ca13620f7c63303fe1cec3bf81ef020203ec5bc83370bcd0d6e0a483c106ea00cc1b9835b003e2de41d38d49111e19cc0f885ad096a1cec3bf80fb0bd628f400e84a716e6249c3a980810f1207e40bf866b002a21bc33d89bd259e0f8c64e44b586ea0dcc1e084cf0f821ed426c8b730913015431b81db024910562d6873b0efe20c21d3c37516de0f043728b7b00660dcc52d8c1b115e2d9436180b321b61b1c31083a70e761dfc9a39575031203ec07043a786ea0dcc1e084cf0f6a049c5b9435b9aa2052219bc6e516f646941838673234a387c9578b65080e0f9c226421785e622aa0f7c8eb0d56226a0cacce5271e3ecc27b414989920f041ba86e516f600cc1b9813506de0c340a4967d16de06ac00f8b790d0e223c5258a5319ca27fc24183350d8602cc0ca8b6503de11347aa81e90e3a15e442682f3220213643dd8b7283df0f041ba86e516f60c340198373080e0f1420c92af10c6203426c884d0f76159499c8b72832b223c5258ce52086294c4ff8ccf081a0c6470f8987074e203416d884d08ce15e44a8871d032a07ba0d5c30d2cfa2dbc3728b7b11d2557c22b867303d235743788ae716c905261ba814916f233f447483c106ea0c3401983731006368c29f84d90f821eec267911716e50526264837503562dbc1e086e516f60c34019837306de21ec343888f1496294c67289ff066a02cc36381490b66136407982f3186e22ac053844500dd05261e083750dca2dec443803306e6137c3e087bb099e2dcc3a98149088a10b46de8216866b22bc7468714842f1b0c36388c282930c340a488ab080e02ac88041ab89920dd41e086e516f600cc1b986e711e607fc20386af003e2de40a483a5111e19cc40483c526c20dd423284d911e600cc1e087bb0f8222ac5b984cf22021d4c88b86cd02f61a749e2843a8293292c6729611208d00ce1b983c106de22fc267830d059a00cc056c7c109b100ce43f8033065205241e0837307fe0b4c45f8255099e1f8c23c80ad03561322056c3c106e60ffc0198479015a0ca41698255003e0dbc45f830d059a1f8c17d87ef1dbe07e408288cb042e) (ReplayFast.packedGroup 6 0x227a15bc31101de33b46b38a57067e2ab415b87790afe55cc18e46b1861a23a46d18cfd11565a84452832b05ea474a342c4c90bfe137c3428bb10096080c2cc88811f0a09bc00e81d30d122f5c59f93ff1ef51a263da8bd9017e2d02342c4c9004217fe18688e91b461b7a264c4c90096586a264c04b095e021a101c04b0b6e2abcb0d4171861a23a435896a1226e0bd42c78cfd297a2ada025cd51121a0c34474804b0bfe144c2658da32cae33f40a0910110a205c4b5241419bbe3fa41dc40bf81de0c445028861147e33dc6bc89110d0a1a242e68c03046216c401581170281012e47b8bb1121a240c00e88f7009623a405f83ff10061bd43778203220213245fc8e7712272f5ca4a8b86817f23dc05f86f191d21bc205fc01d1cee2f5c59f80bf16e11bc637888051b3e1c2c6f7490d91ee2f9448185b711ee39da485c3eb12130f1422948fd939a275c3fd89111d3e300c12888fc920723dc01048fd844a083a47bc8e9102a1fb4455413d827a3a7a303c18129650006000860691eb0e240fc810302d123c624f817e91df1a84a6b406b89061c5438b837d00d614e2472ccf911c91afe1c091c2874f1d541d385150d7d228e21994b891074dc48c048558cea117443647f98b661bcc26b475f8b3219d405c40078b2e339482180068107020c59e44d789ae19ac0c3801a8d4f2e1c3e08b7c8d4b2e145c38b7f18d22df225ad45727750c1e44185ef147233948c08c1b081a1b0c4514235846a0fac3af956910aa19a211ac3eb0d4e1a943fc808105360c1c11a84b4822321a4268811091db21b451c89810ff646049f0899b170123ae01f828691cb3134a1e48d98eb6190a46bd3472ca1233e5b4859716d523362cc9060918f22045b48b6b0da6001a461d18118021b0c45fd1ad087922ee9e08a809137096449640e981d21db419f43f199f60fc4191889b1b3e4f8c0d687068e2319d422ec6c70b32220451d8a391486149c67689e519ca17dc4ff80990b9219544cf8a6d08ba1c4245bc94d04260f8a45ac815266d21661e88f3c81331a1404c40c18b3233b4060479f8b32349c33a8ec68b97165c3658d99024222d4625885922be41143cf82d4818327942e580c123a1228e51d8a3919ca1fec2a7800d022a04d41dc446988d229ea44eccb71515226e1f8889c910f2eb443fc7c316a121f6406838b173d21ee2f2891e90ef061c34e866a90eb1b4c8c0451b8a3610ea439c5b3183121ae26581712d5a1dea433c597000d218e34e801a8db705fc33541218db604848e348558302555a418c2a3016d19fe33f95c2905316cc21e48218cd220c23f4cb890f762df23efcba50f762fca3eecbc11e862e7a3cccb730ad71eec5b345198ad614623b0c55f05a91d7e3f688a30e3e4b32392c8152062246238fc50f002a008e0118187220d04160c086e70bd6178c08282c48e372fac1938bf88dd7378c45786c717751b9e00a89bd0cd51b46a56896e8d772e643e08bd68d5f440470746ab8d8a1b1c5e3467b97c219967918bc68cbf349c4bf8bba88df0b14237465388b60202237c3bd0bce11bc72d4637a0e6591c1ab45ed8b564cf22e7c50b013915b60c780e083a307fc31989be839b07440e64511814a290226cc2e7028e3c821f7c4cb0c4620842c8903102e2281c94284ff07de015a26bc5150879133e45988590a21069e2c48025268e3fd464882a3034e0fa42b6920f0e7d11e60128ff5192201f428c43c1ac7618421d9c67d289a1b42135c08126aa0d4c154826a86e71a0c41592e906161fc421f845686bb143c3ef4351848a3cbc55d4345925e0d4c080865f26d50bee1a8886510ce4dac3c685cf09324f12089c015087a077c7b140cd8cfa2b12055c08b183900ce24d830d115623cc42690310b1a15041c740238302176c7fa8188803b007401180cd077e0ca41e0830d04aa00cc1b9836f015604941798a61186e32ac10b884d2ae2097cae688e90af20b4c010826d0eaa044c943959b1b5e07a4173871b005e27ea055c3b3003a008c06683bf068a06a423c82bf058e02ac40682fb010e205400f8229115e12dc1ae8a5c899307d4186885307a61aec2a081e503ba10ea055c0ab05f50d764f98a1506ba17f2055c01d00660f04055822908471dcc47b40ab819a0d140d4801d08f200cc1b983c106de1e4405543b3803a00cc1b983c107661d1409282f314c255c43ed802087670ecc066834503520074163885b10aa008c1df8479057e20344578a5d13e638cc26743b380660f04066830d109a080c3a287d905f50b2e3b987d8858323fc3cc40cd868a06a4011801d057e0954188803306e60f041b781ff20920ae432086af003e0334339882b0d2e19c416582c10992165c1d995dd0e8a00843ef8c3b278a0d043c78218876711fc3c78394819b0f040198fbb003a0dbc1e08373057207fc1a281a90c821abc169825507664b3c173802f14b64f4c00f840711e600cc8248479101a0bd445b801b0d86077439e91b5087603349e284230e8a0d043c382188847203400e836f07820dcc15c81ff068a06a432086af05a609541d992cf05ce00bc509801f006641241638023057e0c4421184cf8452205417d4423896e2a441aec35d0f410ece479868326c220241e24345803a0d14169808705f50d16011801d04aa0dcc09a88e308f2108c17384d70766)) (q (ReplayFast.packedGroup 6 0xbc5c542178052085c5da8b69003a06545d6437f902a118c27e80c2842f0e5c1bf801d042e2054038801f11e6096c27788ab07a245221cbc37f003a085c0388135072d0c9e31e88150eb60c9a1cbc23503150dfe0148be9043e085c40a875b00e218f42c88271064f01547eb8501098a389c7e384ac84e300a423b4217803a085a11ac86d08d220d451d421d8d3216cc309421783ae01c410b825b003e053468d83d107260ae210bc071003e21b451d8d49081219cc020410fab9603cc880928480e301c40078bb103521e7400786e503ae00745a18b0d171501c60148071021e0b4c10c8255051a093407782170eb6205429a82c7003a1f1419688f309fa22ac81896570fc64fdc1cb42178042043e038810f175a2ec429a9000821f00a410b801d00e208743ad8815021e2fa459f93ff01de493443683d714762e1c67682711ff20c847e0882b0d3216cc21e85171041043e038821d0a6a085c11a810f04ff1f0459a410f8eb6007c077801d08d221b451d8ced1a92359c19092031d6a2ab42d98869061e3b4c3b6810f0b3a15fc2d8831d0d1e174211ac0290a6a087e3e08ba2843b01c45fc801d03ae05344368a3b1a92417434c85b3183257c210bc07116e22dd429a82058f822d9a0e2c69910e501c6014801d00e20b4c10c8255051a093415f88f3004220540e2832d061a22ac7ff88511dbe0e542c481fd04064864173420387d224220e2c02906220b4c11787c51c820b1c33e818a80e300a400e820300e22eb45da819590da28ec0178b7f052e21fa038c029040600740ca8a9717d201c45f54195832a07141d0909c838b007c1018195102a0074102846910da28ec51c8d490ff6260475a9203038a03bc10b41c5803e2ce4ade8121038a483210bc01f11e600744368a3b1a92480c75a8a3913021fec6728ced08d22054190818b04b622ac3f187c111162e54347920d1a6a07120c5c8f3102a1d6c2c88fcd243e062c1828081105607f4ac3880910c5081601487c30f822d847ff8ba28407065400e8a7b16e22dec5b48b3116d6233c08e886d0242471c51c88c70d861fec1398b650eb620547fc882b11e606ac30283b6832b2dd45d881d717f2007c0a6801d1a3611a443683dd07be28ec6a484090d1e0c740ca8071967e2ef42cb811d00e106565a1886d1476359c67680ef155a15fc2e685c70329075e0148bf68367061c40b920b1055065600f810f2b920c5418b8030803f00a400f4045879e381c88b402980522964022417597222ccc7928b8080530114557802882e310fc2294029804200a4a5f410f81de16f205ac3c5003607dc22840878f721f14114896f058d01160228087004201160228029043e2d7401480450de2087c05a810f00ba0fec7568ca31b3e30ac8528bdb21be0c6495388df080e3ed2087c045016a087c378802916ba2fe41bc88e4816b087c47483f0808b01140438021008b23a405a87fd203200a402286e51e81011605a87fd005201141028ead19fa0ff42a287872cd61e3a022c045021e02d2022c045016b354405a416192262faa05ac0b50de103065e086cb000d02d601480c1016a4a9c8f08e9b11be207420f87030ae2087205ac02908da058406080b507d640dc0b8416180522f5c3e18b5681830174014909f02c2030402e88e9003a00a44da886d147633b40b887ed0a6a40643524171803a21b43888bb082c300a495340c180ba23a40148b6f17b61fb480c80c0808b01145ed410f808a23a43fe90190052043a022c8e90052330c88c804519f9043e5fc9017171503062369461202e438205ac029136a2d945c08b7f06fe0302025c27f13d100a60148a5900521ff489b88e9061a13246d18b20805300a42db817100962fe42f0961a809716dc043817507421f7a014c171009602d40148bc7001e2f0205ac98b016900a6474804b0366075c01484af1d36237c3f995a6805305c40b0819503ae00a49d186e51aa206cc00e859f061a23a413784df1b46376c67e8203021e085c8f08e9b1fd2006a10bcf85042d043e5eb8bad021e2cfa10bc7b50d122eba101c8e907fe085a0ebc17102c206545fc41b382e20584010819591d2012c6a8821f001e0e843f68bb716f62fac5f08bf30cea1aac62e8ebb042e2e920b0c171035205845fc81a9064d05c60b8922302e2100402581b303ae2f020b8c1b302e2229c02580b5003a1bc4101839d1aa20a5c0ca80c1178106560d98bda81831b4c440867510da149c67c8a3b1472267c060894b0329080e37888a7016a00740b8804b04062eeca4a8b808407229c05a81d7803a05c437881b30da64cfa05ac30d11d20fec1c38063113210e46ae81d71b3e02d421541b382e2087c00e81b3155e012c47b8d51175e2f649be918110da2e24388823483672abc6a888f70fda087c0b8830d11d21bc410186f7095e368c7e4866f0366242a101c01d0f6a244a05ac30d11d2368c10b8cfd016905c60438020809723a4186805d0406012c3fe83bb226e05c4264821707aa1ac2264c8e90ffa0f4c2a091d887ab0174101804b02e21ff43bf9657226e23a41868fc911560f543a99101124e44e42b4814082e323a41dd87fd1156245c0b8420391d20fec6c1806280973544474804b07fe085c264404b80ba13242ff8bf900ba012c10184c90bfe1ac4402830d11d2368c67e86850e16) (ReplayFast.packedGroup 6 0x43345bd8b7116f200040d887c116ce07c406f420599923da488041f1805219cc0f881bd837a209c7ff41e98b12074e0fe8202836300a48668b7114f62de400087e3029a1f9440a8fbb16de1f043b48b6711b22dac064c0c910d90656014801f0ff633945bc87910fc6053440a81ab16ca3b8c206887a82170a843fc40bf8c5e0104a0c80572202076c7e68069860a006a018c01f130233942cf897f1bc63a2403482e105a9004e5798a3a8003007400988e3002600c4163821911a600a4000801305a20ca41468031072a0b4c3438255062202fc08581950b2a06c41c980210eb620548498565206209443f193f71e360b9c5288ecb1d3d06c6014801f05a20b1c169828d06521a1c10c824d052a03bc7ae8c2711fa2944173872508110656014801f04320b4c2e495dd184e1d141a08a5109fa40c41b5965727ed042e014801f05a60ca434382bf032a165c16040bf858e086401dc7c5065900c60098001051a238c014801f006208a426f82d306521a1c12a82190f720cb4186803b049a0bcc0d1805514c20e4c61b8cab109a3f44140825f2b9a089494385792b362a740f482e70e3a36bc08589fa807700a400f82d3062203c416882190e8e0ca4343831b01de02fc748859d0b360f7415b898513f6296c53884830c160d94209803b0ac233c4556403191c60954018832d024a093408c819580520b4c1948687077e234415f412583460492018c029003e0b4c1948687043208bc18880f106c20f7401881198a6a0082018c029003e0c4416882d306521a1c18d83bf057e165c08c88ff24b643c44fd8a5b02ba22ca009c031175a004c8004031803a00a400f8001002600c454b8be926de2f5c5b88b9b10da28ec51c8a4319da3524ac98ce50ff627fc204888f1116003c1ee890717d6121c95485270906174407785050a7100c600080130062096c2578071903a23741868fa310a2159c4604031802600c4257405f8052087a018c01f0002004c4368a3b1a920814018802f0d761f043438ba516fa1024445845d036100c60148013043d00ae014801f17be2ffc6729043154e4dfc4338bc4802700740098bad00522ed40ca8b68802700a400f8001002600ac54b8be926de2f5c4368a3b1472290c6768d492b2633944ff888f0812222c1ee805f120e2facade85332552149c2418bbd0ba214d40778be307ea14e2015c0010026137c015801f00e206a40078f8503ae0534066800f0062075a038c029003e21b451d8a39148633b46a48d6719ca27fc0388a8d1d6a00c466587b517b250ec5f983992a82149c241925304f603bc482871c8063007c014886d1476352475a8a8d19da217c18a831700621ed4a1d85c880570004009802b001e4ab4048c1d700a70e5c67f402b803e00a4000801310da28ec6768d491ace00ac048802f151a014c0e985352b1a1022029c85b0e96014a0e9c029003e352493089e728e22f1c5c085991e3610240d8c7e301d320540d54091805200ac000886d1476359c66581b10052007c5ef8bff10da28e49bf80071789014e3a4805301d100ae0008311002700a43728b7916de2dec1cc886d00522de43728b7b029a11245b5853503a500060008219002600ac46982c680570004471801d0052007c0098001043208a43a3828d04aa0b4c048802b0fce0f74118833b12fa25dc4bd8c6d139629443be85c1112100ae0488001002600ac10c41a3861a0e4c166402b84521ee41968747051a095401581a30b321a64479904929fe20ac3f88020834700a414682d3003e23cc82487e3019a3abc34c867329fd00ae014801f05a603c416884df04521d1c18d82bf0722165c8ae8a5d13ce272c4a089db14262734744805306aa00ac27b8811133e22c436182dd2a0a1e8412685f323850246000809081e3007c1ef869101e23a42048c31104a9000600080130df1000600984af002600042ef92a6810b003c5f64051801e2fda000c013000212ba011c1811dbe008a000c0010c46004c028808517d64a9c2c88be3034600a400f8be9167e58dc0778a3b19da352419082170ce601342044001802601440428beb254e164426f8be3000218f4048400180522ef42cb8be9167e58dc1c095c9147656f46768d491ace23ec13b874d0e9e000213bc01f241a2ef210bc69911e653fa000c64b000102ee00f920c810b004c2578013010a02ec3da87c30c7a16445ad81a380aa3f5c28084c31c06010205dc0850c7a164400992a7012301542b98ffe810b01440098071254e1ed45a08bf31e4e01345f640718052508a030c6230b2253fc3a1872d2d59014600981d2809b23cc824830d1ffe1f8c76f880d220e07cc5444013842e238c10b807100260134196837f0041013608780508027085c16880710776004c1638395003a0144196802904aa0c4440a82d311e607fc18683930c8213bc90f81a3119621441e280610af20b9c026802f130a26cc1b284eb04a212c43d64051858e1f1410c40138776085c12a821900e2014400e8013065901462c88326802700a415f82d1051a0b4c18d8029045e0c442c8863d09be205409a88f3008254140c58fcd243e19cc361808505f21ad40c980bb0e961d2437e80130a5a24544e0894f00a202444b389db04ee147c81a40918b2e33b44f2802f00a6024473e40bb803e165c97980bb2bb90eee10b8020872f))) (q (q (ReplayFast.packedGroup 6 0x2efc4368a3b1472290c6b68a0d1a92359c67289ff1d025504901899f07520c744d3821f10b6217c2d0883f0456000c19d87c10e26123c24188890ef9087e00f898119ca3a2451b40858de610c2026c065009a1ed404241f1880e3932028c02900a106560968a38809b1ed402640c9a72a2b4c2c782a1076901360b9806517e6065406484af009a21b20dec8f309de074496741958f6a01945f6417380520194a11415d803e34d2030c8f300c24b2482440f78c5e3ffca0c910680d323cc88388491096162403440d585fe0202064c065254d02fe128820e807b18bc2c880bf032a469416782c910a244040fb803c80cb032403280d51a0206a4007814d20124ab4a0f40d58bc20192064c02900a20192059c81d11ba22aa046c7fb19ca1034692842080cb019415b909f00cb00a403280b3000202340648be9061a035407b821d042e21b45508a3b170e352478d8673059903de014801f01aa2f5c5f48a970f222ef49b888831f8a21b410f8a3b1472290c6b68d1b1a9233943fd898124ca27fc74083dd1e36366428282d50d1605742af921281ab00042d6867111e605cc014801f000219c40de8be9017a23cc38693ff061a2a5c2df8bbd10da346c5508a3b14720f441ee8b871a921feca988f1b167e41ac110811d080e148c1b4880108a609444ea81fd15ba083a064c08d00ca02cc07b80c900020c340f8821d042e21b4000821d1476352478d86730f82112c06a8b9e83e3007c06480010b5a21b42348a3b1472290c6a4802f19ca1fec4c089ff2406087c78d888d0ce60f7c1609541063a410c282855108ce1b3c6b588af080e157c9098b81178203a43f78edf088206040f842c1819221b451c87fb17761aec1888125167a04741b4929517b5087e00f886d1472339418687e3029a06943ad92dd07c222845c28b8128ae3b8c2c98e711b32049447640f7805202cc032808d0192000407b821f043b25bc77e84cb1992010c37086f281ef007c014800126fe21b48c08a39171e33943fd8981115e203407981d701d21fbc76f92cf0d4607e407b40f380522f145a386290a3e429a064c0c9000219c42d688f3017a03cc0b9c6990b76186c0b98a47043a049c39c819d0b1e146a079c671037a1f045ca886d003e0c44479830d147628e46a487fb111a112c1e884ef166a31ac203845310022e7c0fe8edf13a9032601480010ce206f410f408d8052000403285ad016616fc0468be916b203244da8b87034a096c3e382c104ee03cc16eca511ada18c2160c029003e2f5c5f48a97177a4dc47e2886d1a3628ec51c8a4307ba0f7c6a48d6719ca26044ff8f1b133e1a2c160831d081620fc2d1893719b603d43898d890abe04dc2fe42cd81aa2f92160c01f130233947448d59099906963f180e9029902360468271000221b451d8d4904ee096a06ac0e90ff21fbc76f84170542181a046c0d5136a01940598791000216fc13882c10f82007c4368a3b1a92223478d81a52406290c4ff8a391302339450687c314ee2d4c5ab808d2a820c744d582cd0efa216c3a49244859b007c115876d066220fc4f3408d834a14c411083a90d96269c82d808c85831f8c0a688150356546a06ac0650002032633880bf04b5019601480c900ca2fac5f4830d01aa2f5c36381ed10d908c630e823081ab000406a8bbd1ae6186c0b98be481ab00a400f88f317d202f4369886d1a3628e41e8898109de0352032c0c900ca0ade1d08bf880cb01944364231805216ac29a86431dfa332402193c1150217a488086b90a8a161c35e9225109905ce52388151e7e118c27e930f2d5a3da4309406580ca02cc064817314763524000830d0f8208c413b86bb042e402213bc01f0bde14d44b7861d199210249e093088463007c1868a3913023394375865f115a07b404181251731085e3f1855b029907b600f8a4313fe28e46728a3b1a92402433c87e3066905ce00f8a3b1a92480c51c87fb19ca1f0400f8f0d00020c3447980bd11162234339868107a206f4541844b06aa141469a84f70a9a1b541e288af08a620340fe8fbb1dbe2e7a096c01f130233942cf86d31bc63564744899f05a902f63f1814d102a3eea032c86d0052007c06480b3000228ec51c8a4313ca33943fd898113fe34d428287c1174604945a3823117be1b1c791918103da22bc10b8bc5101a0df40328525206204b433b84f70cb202f40b9423180523ffc102880d1bc62f12117c0b70035081631785912bea144c102886a842f00a45ef8001024a2d1c7918715178a19cc0d8c96f1992187445d40c9800203245f581b100522fa412d8217242e2f5a10bc02917d223cc05f81950ce646949188f1b0616292c7e68ce5101a44046f18ddf19922ef20d8c02917d21e4400087e3029a096c29a81950052007c5de86d30b3e2fa45eb867910da149c2fb8a38819311b400080c904e21f0c12d81b1242e2d5a0d8c8f3017e065433991a524623c6c1858a4b1f9a339440691011bc6377c6648b528193000401487e308ee1f0c12d8769029a1f9453b8535032a2d4c0648b56832b23cc05f859122fa4692059d0cd16f606c405940df8d3a236a059c02916e22de43e0819501be00a400f8b67024a2cc45bc8791000219cc0de8b6f10da28e4672898120862dd429a8b6b0166429c7e2899f0ec106560ca8d1483e31f3ca5941b18052) (ReplayFast.packedGroup 6 0x2fe36b8420809b000c4718003009a0afc1df82d106520954169800103860864114802103920b9c3a382bf077e0b4419482d3063616fc06587e70fca1ddc05f8a5d14b625ec7658d490cc6102c49b831106820cfc2ca859f2ac2575c07a40bf85e6101c05f83df0d1a0c441b041c985a2081c16941c38f22070c173821f018300840608a4b19ca0bcc2258407020203d433c859f0391087e3c8821905a60c6c3f18021034a1d6c40a86790b3e1f6428182f913d227944f589f314b6294c26183170cc60174510915f1025070e168809304a9032e0608a4b19ca0bcc2258407020203d433c859f06220faa060cf1b201219cc0ad40bf8fca1f9c18e851f0986112c2338101038603d454280ca810f0a842a1851727ed0136001800104320134114832905a2030405f82e7010e008210ec2310439021e3ad88151e7e01946de808720620f1423c832d061a118c96e816d261d02fe001825504320b4c000802f130a2b34528897b19362b04112832d12e23a7c10e80be8183086416980210eb614d404380c10659013616883290f221edc3dc82c7065a0154010824d0e8e0954169831b009a087c1ce8065201231149808a51101e20443cb898514b625ec18883cf06d211ec27b811706b625b4115892b06760acc148421f84aa0b4c1738207805e261410382158f2e3a7a049c21505a501363db82d306361ddc02682e700ca024c5288a4b12f6339453380ca81271b1c1698679063601343f287e70e8e198c02e85610196296c52f89ff04f6024c188821f06d509ee18d82d304f638f2065c05d0d8e19e43f287e70a3e130c13d80cb09ee27e426c456193fa297428f84c304f613dc26cc1c30e310136017804d14b6017428f9041081a13dc4088314839326842fb81c905fd019e3ad80670f6615dc2fc930f078a02da060c30d042d007e00f80c080d7007c0354007803e001a066c01f01990ece00f84d8805300a400f83b28abf007c2dc435b803e0d6a19ac01f0669156e00f876e80eb007c03a42ef803e0bba2a9c01f0dd1154601486b4835f007c0d7400d803e00321bec01f06f9149e00f8526803300a400c454d80521912298c01f1179102600f8408863f007c18f43af803e0eba296c01f2a0d149600f9250806b007c01a451f803e25a228dc01f1d11144e014942a86c3007c1b04505803e23fa275c01f2269133600f8a90899300a431a44c3803e267a25ec01f2bd912e601494fa891f00a4b204487803e22a2202c0290809120e01493f488ef007c25c44698052549a22ec01f1d9d116600f906e8897007c3ca443f8052563221cc01f1d6910ae014937e883f00a4a2f44018052502a1ffc02928750ff6014944a87f7007c38443f1803e1bea04bc029012d0fae00f8eae87c3007c93043d5803e48d21e7c01f0bc9070e00f81c28777007c68d43b5803e47421c8c01f24b50e06014922486ff007c6b54375803e120a17ec01f05f90dae00f8a008683007c4f34331803e3a02193c01f1b310c5e00f88ae862b007c45842ff803e195a17cc01f0ca90bce00f88b285a700a416942e180522de2167c029168d0b360148bb4859300a45f842c380522f7a160c02917fd0a6e0148ba2850300a45e2427580521b0212fc029101509760148be88467007c4454221803e2232104c01f112107c60148b6083db00a45c740eb803e410a065c01f19ca01742a940658b5603d401183c50cda032a02ec7e70ee1013600f83d706261a340758e90800700a400f800317d20134007814d00ca3e149ff81a917c601745de859f140229440d192a70bbe587a0d1c02917d240245eb405d80ba01360018be5009a000c0328be300024a9cb0f9049259203da064c8f30191056e2d6802301ea0dd400a404d8052007c0018bd717d22fac5b88a97000201349b88bbd10da28ec51c8be51a9227940178ce5170e22cc3ca8407020203d42cf88e681eb05cc01192cf29660f2414d93470102145c3518014809b00a40018bd717d22fac03292a7061a21b402680c58d8e07b2026c01f00062fac0328be317ae0004953961f00aa21b451c8ce512d228ec3fd8b3f0f7a16ac2f78a9717ca013442d885d0f2629c425e836880ab18741868055072629848f5825e809b00a400f800317ae2fa40328be316e200042df8d491ace00bc5c3817300464b3caab93ff13ce03143188209009903161868055072629840d1828105850136014801f17d2198c51c8a4319ca1fec4ff896907ea179427b845f099a24cc4af91690d1608cc78d8da7018a03d42d4845925524d1c09b81f10791000e014801f00ca013400181a90f6a2fc45ec8679001e056a10fc3110e8e0ea41fb85d912e608ac44d40038f6a000a0b9c69f0fde1c7a091c02307923cf41e286f301971454218400382e601945f98cff19f2007c110885f0006345c9284003803e00042df8065009a2dcc10f85ef1a92480c54d8bd92a82198c20582211ace0ea4953830d000645a401787c306aa28844b1825d04ea21b400f8a4313fe28e43fd8b8915360d5449c840b10be1c245828bed080e008c1b480cb024616a422c8d89268e04dc1e483d12c59000e36385d9000607b47934221800216fc032804d16e6087c1108cfe84bf30dc12f8ace8443007c257861d0bde35246b3831113ce1da43b6888b067e19cc0719306843f007c54d8bd926fa)) (q (ReplayFast.packedGroup 6 0x2e4451d8a4319da3524ac989ff0992198415d83d117f20196483852f0a661c542e486c30b2a166404640358006019414b803510da28ec676889d012e2f645b782c31776564405dc86d14722604672851b1476352421c8d6707ea02ec32580a882b733b433e8e391069025e001803510da019414b830d00021d9c04b81d7089202445b5409790da28ec676889d148627fc51c89810ff633946a487eb0e22056c16482810856025c2e584c306be121a0adc0230d0e198419a83d10d86555c334808c812b11245e0403580ca000c14b809517b60a5c04a8a9305862dbc5ec80010eaa1fac4368a3919ca1fec18883f502ba00d433e8599046a29b488683f0806b17bc2d98023006a101c085881b0de61fe40ad808c8217008ca4087db0fb205242ed82a10a2a0fa41174095861a00043b3886d012a075c52189ff147233943aa87eb0e2216cc011810b0d860234335815b886214ec967410b862e0cd4406867302161f6a04aca4313fe28e46728a3b1a920c3406292ab0d0e16cc3f18661066a0f44361808d16ea024651d8d4925561a1c33082bb1472339452189ff06ea149c676959317da355434389070a664aa41fa85d101de14e2046c0230862145c28a934710650196001808d00ca21b4048809516d20b842248b6a812b21b451c898119ca0c4c64382c9050210ac1668cb1062e1e6c1f0409196fe07b42248b80811b2dbc1618c8717090196032806f81222dd2032c30d000601945b482e116e62d944368687018a28ec51c85271a92264c67287fb0a3e103c04a845f12e6253c046406580021fac3aa80650626321c16482cd10da28ec51c8711132633943fd851f2082103c22f894f0802153c60d8f5f075d019600087eb0eaa2dfc20f886d097e1e243bf8711147611fc1218ced0ba245ec07793c50a2a143c599839300dd000e001800104aa019407bc22900420cb43aa87eb1b4a024e3df82c6809f1fac3aa8317009e0bca032c2d100ca08e40104065861a0ca416982e7005e296c03282bf1ce2008440680f680cb0b9c01085ab0eaa1fac25f877f0e76129c04986cd0d861b1c35186da8007000c16c886d1472339400189b5000206d403282c302b6075a032c003136a01949c8800110da06d451c8ce51ed6056e3f582070b5a056c0b983a70d460202032c001094a12fc5ed8b750002129425f8003136a019443681b514721fec0f4855b16ba2fb418887a7178107a625285ad19b244fc43287570c9a0624554824907ce0f32032c00305b2000c4da81b500ca2fb400081e92b75019600081e900ca136c0008cf9040f1b1c3f587551a4e0c5c027c44b080e20347fc808b0492013c80a934707d20f220f4c5ab094a18741cf80370bba2b9466c8afd10ca131c3d1864c836b45ac5c4412581f60b22030c7bb1749000e000830d00062dec1708b6f00c22dac7e2880d16ea03de3aa87eb1b4a0cca030c00316e601842b5408d96e60b845b28ee3081a3a7c2a78b11075e096414740618b562dec00080f70c3a2d940468d148007000c164800100c2129407dc7bb053501ce3f5833280c312fc0eb4003861a0004030807310da000c253849f268e03ec5fc828903d235fc2d6827a81f71fac2c0877f0201000e001886d147201cc0008061061a12fc5fc81e9270e03ec2d68407058a081c31c85e30eae1a7c14440fb872612fc4368a3900c20c340f493870b5a101c66c81b50e760a2407d869f0bd5000e039800100c216ac001823117f221b424f84a700c20c341448d7f024a09ee0c0827a85134d1c967830d0efe0f4c0928189079a3cf41e4957111460a9a13dc6a30dcd08c6000806100e6000c1188bf8840b21b451d8d671a921e1c3c587e31afe089480486a3040908c60398001006e21b40308003061a081c43287570eb2193411282430f0204940c482310d461a7c0404231877a105407186f310b20d0a103c86d1476359c6a480010f0e1e2c3f18225046619cc102c3bd01c6369a01bc5ab0c4212ec572951e80070c343aa87eb097e000c3bf873b094e09b49a392cf0d9a05f401b83c900b210cc14440738002129425f8bf90002018407b886d14721fec6728a3b1ace129425f88d5084e0c340f4807310ca1d5c326818904861e044aa84cf062e101c40683c9109a163496741e990da04960628bda80e758542528da50f1621a46bf8225061e1a8c19f80e300e503de46a9615084e18742ee8491132e0e7c3ab8d7f239e4a4423886130a2202041e2869f13461ae2030c06100eb321c3f44061894a12fc029404d872e28ea001c7550fd612ca000c00311c6018400182d1009a000c10c800100ea0814001804d11e604940f482be80eb23cc196803d0f8a0b1a030c00305a609541688229040e0b9c188804d000208643db82c70f720cb43a3802120921f8c16980f500c203dc339807484573fe4192421fa34a07fc0e892cf010207ec9b2886e840b0b9c0b88020824b000c1698255005e2614139824d009a000409281c283d3000c1698255005e2614000804d0c3616ac102854f1d3e04541288613041e5ab4b488e1328050726053881915a5070e188830d05a600bc206898506ca0d9c6358251022a0934107863303a254c4a5292f6810f1d6c2d6867110ee22e4043801a82e32054479830d115621440f48ede81eb19c40ad40cb91e6469418583e702e1) (q (ReplayFast.packedGroup 6 0x3cc53280f5030e21dc1e58697102a1fac0a440f58ea6175c1e340f381e61d4c6de85b30d320714558801b030e21dc218869710564f146bf922881e716cc338861b2b06178a054c035000602a4000806916e902a60018035000201a405481d681e319c42d6819b11e607fc8da80890aba5624404869d19661354108824e815333fc000839700d325343f589d110f100d60348035000600040548020818b16440e04069806a000c00080a917da00040018035015201a493140bb91e654140ff80410d361a744158559003502a63aa87eb00460cdc1e2810b2902441c33488770d060e9c41540698c0601a496786971afe208a01ac03505820b445bd8c87172100d601a800301520b9c01080010fd61d5412a80bb11e60b4c0178a5b081a0c5440688ab0fb61f6455493c50f1902ee06f8020815300d406280a9024a1e6443680bb147502a606280350006000405481d701bf23cc2c887eb00263d1c0fb869d0616037a054c8f30002164467f8ced1a9202ec53d8b6916e62d945b588cf10da14b451c8ce51302146c20780a9055e20ac5ba801303ee1a7439f40bb805e4e245c48a7f170202ec5bf40df90561cfa062c0c516ea03140eb80c500a501d6479869929fe01d434b8d7e818b00d400080030fd6065c03ac8f30d3253fc7a3830b1055012e3de87bb169d00d60018001011e012c11482c7006a01363df832c806b00d4010404b8002000c04781250006000402580c50b8a21b403a804c818b23cc33885ad10ee021400d830503a60f146bf8cd92b120c0422a844f112e4b3c39b8729094e152c2858820810b19c42d685890d36561c21e8d7f0a0e209203ac08f01ea01d2025c0030ce2000401a886d00d2012a03bcb91005e2dea034c30d0c0623cc96781831afe07f44048202806b180c33885ad0eaa004c06f86cc80271fac03440038026000c0008095002600d4146807706520b4412a831b05a600040018753061a00843f581e8806b004c0008003006a025203bc01300ee00040018085012b01cc01040858002021401040778002004c0018077136a01cc07882e680ef000401ac19b061a00d4010406599a22d8a009c003000201945f08077002603ca018c15b1475004e54982c316de00c45d5867d0b3221b40098c7e80630b0c5b780010f22066c5cc886d147628e40178b85012a00c45dd409595f24b3c3a986cd061a36f411c8ab10a3a0f1400d87d1012a07cc3e5883723d101de0328001000601dc06280f380e62f6a062c08517b501de0328003000201dc4da807301e22e1203bc00103360c3401a8bda80cb01941608077018a215416640c580ca0b0403b86c70002000c0cd829b10da28e467287fb1302349c18b880d018a03963e381f0818b101c57c8753061a1b3420092cf012a03cc1c980e4812b2be43a986cd206213f4181407780ca00040018077012a01cc0eb4095810a075a048cab10de6024203bc0650582000c000886d1472339403b89b500e603c40f640778b5a00040cd8af90ea60c3436680350d4601dc1408d75020a07b203bcdbd15621bcc46d801a80cb000c3c8807700ca21b451d80ff19da2edc555820716f50196000800300ca031403980770ea605745fc886d012a2ec20aecdbd14ca0f141e380a30d42024203bc0650002000c3a98af9033621b451d8d4900e6031496780f120121f8c21b873b196636f41e2913902f201da07fc679148627fc51c8ce50d8e0c5c261852706ea0b52078c19b0b5a03c421b8d7f0d460412078ca651f4d0316000800300ca01cc436804d1e8101ce4a68aa91aad01960018073056e00044368a4313fe28e4672830d0ea603140428065052e1a1c1cc84490fc6084c19a86c3178202466de85b3078a006c0c384310cd606e429d8274810b20543f581ab116e355a039c30d0002000c3a98af903361b34130886d147628e46a487fb00e62dec1d0802f17224b3c04290090fc61cec3bf934701fe1f2c0be840714fa0382042c19b0ea61a8c13d8105006e0812039c86d0002066c57c8753018a1a8c01a806503021104082866b08e623ba032c86d009701345ba40358ea6205403940038002000c01a89b501220954168828d00420ca4169868705ce0c6c3b3804b14ba296c52f8c271a92564c4ff92ab0cc20f441ee806480970b9c3f5875506520b4c34382290ece147c18880eb01e2012c04282bf05de08bc738404b8b321b1c18b84c3101a1f64281855f05f2012c29c40858b66008c0ae83e9259e0524287881b010905762d9815d011a0c143794091806a0b6401a9391006a024416482318f7a07c2048c003006a06d44368a3b1a9233b46b680010d0e0e646aa84490cc20f44118809107562dac36186c716ea16cc046409194763524343866107a20aec6768d55148627fc3b3866300ca1d9c0484231936a2d343de95de836b2ebc04bc7bd16a100d6001803505a20a3412a8001012e0084186832905a61a1c18d87670eaa1fac18881e9036a0afc1df82ef05fa0c5c117c407101a042a0f4c1e914ba296c6138207a43a20d20f4c6c70d0e0c5c19a880d0aa627ea0dac7eb0eaa16cc0ae83d1259e0d8438f82250a8a1e3a0aec5b300460234aab866d0de609b41e2881b05ed025e19482d30d0e095400082e7153a08942aa8020806b000c0008767006a2edc1608be11556123c5bd89c710da) (ReplayFast.packedGroup 6 0x28ec51c8d670ff6260470e8fd3206a2daa027d1010ea61ea402785710c9d013e31981ff11e63ee4695802f0b12175cad9404d84aa060c17340458b22188c265877b261500be3a98cb3029241f200bc001001600d40018017005e0114026828d049a0b4c12a8b0d05ce1f5c04a404d800600d4027800a808b0134022404f800200bc0cb80170ece013c53d82e116ce2da433e859910da31fc0378a3b034233b46a48eb115d608ca027c001005e1bb40cb81f70146005c47988c5009e0f143eb80f514ca01cc2908301016a0f441f492cf0b1e590c0448d7f06c5022603780e5053501be6808660809f000400b8069006e075a026c7ff0dda065c0518753110a189c7dc80c3095220e46fa87ab09fa460a01bcc8710da29fc01b8b7e808b1bb40cb81f7014623cc31380c30e7a47cc022402f802e23cc462875300363314a548e011562111c89f401791e623143a98af90b56005c880801b22ae1eac1828ab105ca02241808404802f186c2d588f30ea607dc376873d0c2646940a481e12b65002e017822905a209541698017006a000c000800b057e1b4c027828d0cfa01bc163829d01de0934078804c80df0b4c146867d05a20afc36988f304aa025c1268e39004227343f58013134241240fb83b502d601ba04bc8f32a0a07fc078815d03be0084037c4190fd652041c1878f094612640b64061a71a0c5a027c02f0452005c0018001011e0b1c027808f058e08a405b804c8017000c0178229002e00d4000800b058e0084009804f8fae013201bc179147500c65ce87c716b500be00b8003000200bc5f980f30fae246a017c017006a000c000803105c22dcc3dd8b6700c200ba018c017006a000c0188037024a01bc4368a3b147226040278097018a38b4541815b172503165458179174d013e00087d710da28e44c08ce500b603140c384190fae07dc47987eb009e032c0ab8e3e818b07dc47981d10c4a087a037c035006200dc0928017000603244368a3b012e031409a806e812f2a6c5d7815b177d01be092806f046a025a064c035006200dc00b8003000202dc000886d147233944c080c9030f2fb45e086d30fb903263aa87eb220e013c0648ff90fb21b0c8d28509104902de479860304720c3496781870d5a07f4aa980b6830f180c6bf808104861f4a05bc30d0c0623cc00d81b90b123fecac340378062005c01a8003006e106405b80f5024a21b451d8a431af24ef40bc8ff3175d05e66768af30641055e20c81f711e6163c07dd2cf0fed03d637681f711e6189c09494d50e7a079c2c781ad0aa102de37681f711e6186c4df873d2d2a47a201bc031024a00c400b80350006000401b80b7018b000400980c48193441c479801b078a0c140e98d7f019103164368a3b19da100c5d840b791e607fc13283051b42554a037c2970cfa16644368c7f147600b45794037800623cc000806f006e17bc6b9861b112e23cc6e7930700360f14182815701e901be2f78d730c36225c47981bd006e373c93e9307078a235a018c003000200c40e0400b832e002a018c0030002023c00b8035005e065c01880618006106400087d703ee23cc030886d147635241d2905d07a21f8c229838b06160cac7f780b7049212643c74061811e025a018ca9b175e00c45df402f8016004c04784df11e62ec44368a3b14723524672905d0fc621f49fc400b91e60214017806f00ae002c0308e79259d01be0428623011e164447984ff22b6131c2a8801b060a074a030c8f32a0a07fca6896ac805f0214311808f11e6180c1868fff0aa207f4a6481d2802f018417382d304aa00bc4ed822905a201bc01a80030002005c163817903ee23cc169802f130a0c4c11482d10dda03140c1862729aa04a40c3873d0b1e0c343718550818b1bb40fb88f304520b44051861b137e1cf435691a5212e0c2c0dc832c802f0b9c1698255005e26141eb831304520294000808f032e0a3415f867d002e0934062818680c301bc01a8003000203ec5f982c116f62e4423a83d700c20b045f980a50b22023c0cb8bb7178e19f400b8b490f7a18f4a4d8b6281f701bc01a800301f62dcc5b2887516d615ac0cbc1f711e616440d540fb80de000c01a8001032e321c16480fb190e070616481d70fd6412411841b99afe1b343aa96a0832f07dc47981ed14fe065c3f48b7f0b2206ac5c08031806221b20d5c6ed0c461d020cbc001011e1fa2037c06f000205740014187a12e0cb20c1c28d05a62c3412641799c5a0afa0aec013004100de30d91a506161ab46bf801310a6212c7e496a1006e1cd462c82f500b21154ad98285060100de8d28037047a1cec4298fc92aea1c846d4861682931ab464a412f8602115a079c01317f101be0018001002601ba054cb9116922c345db40858c46164447990b10e7207f4b568d7f132900d60018001006a02140548001006a000c0348020817722fc3d840a9800200d400180a9010b03cc04280bb021607dc34e8419030e06cc0f3812f268d042e4799101029207f408540bb91e603cc3a981ff017605240ae86830c4a20aa0aec1870d3a0dc421d8841016105264799101020a042e6bf88491096163cb30410591e61a5c1f488090fc103c64798603259e13ba042c8f301e62be42d6867101e202149678877078a440400d8481060a03d6180844e81e71d4c34c85b31b7a))))) (q (q (q (ReplayFast.packedGroup 6 0xc426f805311e6037c2c8886d1472339460d887d16ba35fc3de86972b0e1b0c0a1405390da28e467287fb1836085402940858b5a19c404280010ce216b40fe83f9021206ec2f5892f11e102160008d7f2aba1cec432875918c621142f58783193101d62a585cf0bd500360008075019600742be80310096002402b800d0c4602142c8801322b61404072855109321e140db936b27850036006886c80eb00042d980cb003a1d9c2be803100ea0024025886d147628e45218ced1a921fec6bc89ff006e4ef4013854f022a03cc5ed83990d0e19840788533018e2d0c09b85d081e700043aa87eb0a5612fcafe8789093216d4073823f01fa05fc070404b80021774631839e8063012c01840f187b2241a072c8f30c4616447a3838b09fe0c1436c4037975e13d4a5d4013832e004a006c0010afa290c6bc8a390ff635b42f7800d000a0392006ca3919ca00dc00640ef8a2e45ea006ca390ff6339451d840d001a306a075c00125d2020413a824700020bec1ac40e7800235fc974808104ea091c29595ef0f1e21943b286e681cb019c9398e9e80cf013c03340d580020e1c1228f7f02121fd41a840cb803a00045c487bd0afa2d32044c00107121884516401d800200740448be317d62e1c5de88830f7a2d6418688f301922cfc17480092a624ba443a91810d06163c36183708113598c044801d0f6a2e245df8baf02420c64206886d147233943fd852507f5022600e80890f6a2e2443a8bbe8113000400e85ad011219c4a3487b517122efc5a080c990da308413940bf800218bc20e4089803a21b451c8ce50f6a014e9be8142804f1a441ed8660803b01542f7801d0e1a009c5f18beb170e2a5c4368a3b147233943fd8089081a0c6467287fb017e1d42013d663003a1c3402985ef0f6a2a6c5c48baf10da28ec51c8ced1a920324a9e8027106903265c4840d063233943fd8143017f14941bf80be818b013c1d28279064102de000869911e607fc1c4862706e61cf200ec04f00a621b451d8a39148633b46a48ce50ff627fc05b8be317d62f5c5c38a97175a4dbc20780eb0a3e0c6474f854f0cc207bc305801c816f598c02987b5153602da05fc3cf0db9009e2cc867d06420c7c0738026816f21b452189ff1472339451d8d4919da29143da8b8917b22ebca9e83990d0e2c0482083752a820d5418e87750eee1da427b824b0b920c5442f857f05b60b7c491405380a64a9a054c001048208dc8d28652812b000418683870c3616acaa188991192163c35481eb069e07dc6e7939518b20a0a029c0010b56014c30d9517095e06142c8807f0baa170a044c0370f6a29b4a1a8319081a3a7c00684eb05c5014e02a8053254d015616487b504b9014e04484af00aa05843da8bf300a605ba044c001095e23ac043c69f22a101de00081070bda1a8c34f856280e7013c5f58bd700cf19e439540538f6a03fc5ec404f865e0002026c087004100e6b0c8066806f104405f4035a01208cc33e8baa805f3554543401d822e0fc2005c8771172006a000c01d0001000e33c8baa8003000c471800300a2002c00185e100060004008c00f17da003c93140018002002c00186e5001e06a43ce80110c7e1902000c00b0002023c001800f2c55002e00580510005005e6bd8b56801700043b380030352003c372800b17b62a7c5e086790d8a167c4368a3b1ada35244f29301066213c417c8529120d00465c58bb11d062c52005c003001e0084001800f03ae000c37288dd0332003c0294003806a005c01788cd0016000401b82c105a22dec5e38bb70cfa000c0088b491e322e9408e865d13ae17ec4a384e90d7d00de017801700161e4401a800300ee0b4c12a824d051a00e415f4003806e00d4017800b0006000407880730042075c09a8235176100de017801700161e4401a8037009a013c03bc86d032a01da01bc0010006002c0348035005e04d401081d7046a00dc5b44077919a0afc1408b6b16722e9c33e8d18809f0b040548b7a805f002c0008af9002e000c479804f03ee00bc03b87d7083203ea03bc001000600d40058017009e00bc04a80b70002000c01a800b002e013c0178095060221b451d8a3919ca1fec04480c5101a01bc03b40c583ee028c05288f315f2025c35680c30fc60eec1e8845708a2211c0f295868187066c39d8cb309aa1f3204bcd7f01a9025600080030016005c027802f11e6066c04b8255012a0b4204bc01710da28ec51c87fb011201dc00b886d14721fec0448ce50002000c005806911e600d4037880d11561f8ca7683ba80df378cab7402f83ee23cc0cd8af90ea618cc017826109de4be4366402f8146066c02d802f2306124a017c6330ea6325401781e303f5013e00188f30002002c57c80170ea600d4027806f012e4b3c21b8d7f0d5a07f4a68812f0036211c1169586812f01bc000800b002e000c01a804f0602025a05bc2d1065a0934173823b057d025e00b800b006a000c000809710da006412a82d105ce0e6c15f409791e628ec51c8d490ff602244ea87e31afe08840fe83d108a2374422b408985821004241406f8002002c0cd8017000600d4027910111e62be43a98261061a1b3445588510d5a07f43f185890036193c0e9826320fa3b8c127820f0c5a12c411285eb01c6317c203806f0111025617381c3057d02260e5801880df) (ReplayFast.packedGroup 6 0x52c3a9869914ca056c06b843b02fe35fa05dc0010ce60364064800d2bf619a451c87fb19ca144c20f8e9f0a9e306c3a88251101a1b0c0e783070175060e00087532bf619a40a581759fba48f206bc7530f0e049447989d50d3a07dc06b96430101052e000875325be0ec4122855729e635fa098c267014619244ce8e00818700040428af925d204940408109125e180439d936b0f924d540ba80c313aa46940fe882e8187000439d936b0f9204040928af90102042416281210bce06b40708131014a028c061880d00de19ea042c00115f24ba40928081021224bc08086010ea6021435185eb068a179c24f838926d605fc16280e10c1248f20a1c125129a1c9c45a40d9830603640d4814b02860032038c5e100e1060e064800d01b2096c0bdc001013e02ca0afc00111e60e241d681ff060a0c2c40484510036078434e815f06e2040ca7c40d98192036412d415b91e629946d8858f0a7a1cfc0fb89d481b30004006838702b6052c0a680c910da0eec51d83d11a92102406c8179a6de1f04a7240d991e60ae4a9a889900b207dc9e980d882b7032412d8001001a032404f815b029605343c88bf910da0eec07f83d10d7623cc32d41278002098404f83872676467c31084e1020e1514093814f251a08b435c415b82f2056a089c0010b5a041c61592270bd645d408941799a0200041c381830b5a052c0a680c9001a1024110867307a205e406e810705d2489c2f5936b22ea1b9c2358113087a1ea40bd966683073404000814b0192102433985ed04b605e600080c900b2052c1c38d0b04a221b451c87fb17f2052c74f8b8a829700040a580c903061f8c3f78edf25d205e412d80012ab2031a0c1c00d019205b412d4179819200340ae825a82ef2edc07f8baa800719f4001415b8192096a0a5c0c904b600040ad80c9001a05843ad8387061a0e8496e92e910da28ec6a4816d0fc63b7c3f8823302ee01646858f370e4e323428b814a82ef000433980c910da28e43fd8ce5061a0034a7983ad046e107c33488c282db20542114161800220542d6815d025e1fbc76f87f125d204243518c2b08de22e42f588f323b607f42718025054a0bb4a51412f80021d6c09787db0bb64afc9b593c3021223e404e415d800220543ad809f0595056e064800d01a6096a0abc319081a14941e783fa81a700042d988150eb62ac427e8f3f20624c3c9b58f690d66034a0a4c0010b6620543ad870520621ada0a1c14d0bc2031a0a0c723000104de0008669046e3a5a097c5ad0eb601fc34f829e824b00043a995ee81af20ac34e870e8193032400685e1000200340648009008a23cc01e859110da28ec51c8ced1a9233943fd80d7024a1d4c2c595ef2bfa015c0408807025e1f8c11986732b0e1b0c09b867d176e13d4267413780021d4caf795fd010207f402288f3007a046c404910100360c147e5412f80021d4caf795fd01024ba42e981fd11e600f41c589d5222e32cc406847f047e0d340bb81bb0ce620ac466806f0b922eda092c001001a032400488f3007a21b451d8d491472339406b8045029a10241dd867307a203ec02b812529b2046a092d10113aa3f341c083050616020400d85470b05046e47981f70d3a0eda07dc0011ffe209ca9a40d7808a23cc01e881503160e2c3f18edf046607f4339867d076e2edca358b7e808b065c02283ef2d5900f6000803d013e4122064c001001a03240d4800f01ae031c3f184290299031e063886c81af0324007800d033605340d480d710d903d623f83fc8193000400680f5001221b451d8a39148633943fd89811af24ef408d80fb024204943a9858b025e2f040648be108b22eda097c815129a355c3f584bf05d60f8c3d884ed07e504964368a3b024a03245f08beb176e123c7458a328237000407a800d10da28ec6a48009099614d408d8753232e162c46295fd0f5e331491e92e90c2a1f8c41b883b006a16cc0a0411b90da28e43fd8a3b1a920034204814d0a26107c01a854f025e16cc08d8306825f2cf49558b3681eb0004006819b001203d44368a39148633943fd89811af24ef407d8121024a032438d412590da28e43fd8ce5147635245e38bbb177a38bca9e90412a822c04206852506aa0dfc27b412196922cf46ba8b3881f72e44599945717020c5c74e90a7101a12c49e785f081eb0004004819b12de14d42d5861d0da206c413b803f0e8a05342f4854514a211fc9e188951ada08943be863081e7166463a40978002243c8048cdd0fc60f4439d81be801b0034007809703ad03c62a6829a812f003400780970f7a2fb204bc001012e15f4006800f16b9032e0048000818f28ec6a48034812f00340078bed254e0004006800f029a06a425787b50bbe002416e81a2803b00043f587550bb64dac43492d50cd10036006801d00a70004164857d04610036000800d17e600742be891a806f5574000400d80020034065801d0ece15f402980c7012e23344368a3b147233b46a487fb01ca00dc33e802720ba0e9419e85c881cb22745434097800200744368a3919ca01bc406809700fa0fe408486ad125e04042f5849f26d64f0c3c18868812f23cc07284a7012d03960008d7f11e626bc0728c630bd617a48d2872f239903960008d7f135e1e3412391a51845031e4368a3919ca103432f4053800200742be800d0196)) (q (ReplayFast.packedGroup 6 0x38c07c820f02aa1d741318e0f0956109405884b1080e07940ee843b00522e9c0508bf8814f0004974830d109a164c05393d3055a36440fc9523010103f6000830d02da3b7c08181f92282058c23194dc81c3000402180f50296007c02f800d06de06ac186809f02ba03f4426880d01c2440202fc05f04b903860008961024e2fe4000814d01c2126c1c786730d3e01bc20440e18002041c9b58f45244e03841e886b3044201be67a806e824f00040a681f5020e4ba42b18f55080e07740dd86731be22fe207ec00112c2041c07e85630b2607e49e9914081fb00042a0853f071d007e00080f50296010c006836f0012556c0d0810f00ea0c2400f881501f9007e006810f0342025434393cb2ab610245288a4b184e039400f40fd824e03f42628f3e81fb000418692dd25d21d6c0d587a9212613cc13e884d06b203f476f412780020c3496e92e90eb6052c68595772c52076c393801b010207cc0318127098a1f6c25695d0824f13fc4218c9c81bb41a40004075800206ac186814b013e1bfc0a6807525d20a1c2e180dd0cb613140a98497107a1ebc27d814504fa0a646e6835880eb0004080858d094221344068c450d3e01d2021c001001a010c07a836f024e243c0ba41278002003402180f1a14a0336004825a80ef0de40f840619d963d5a021c00101ea00341b7814b061a01dc02188f3008a016426e95770516214442996ad102a44041c0850d2b15010e000800d00ee068407a814b27960dbc0d59657061a018402c82171a1655dc14580cf052a0254066801b00865a349a280f08087595c7b48043236d03362698dbd0c221d1437987c1019a0c645be40f1852a595c1dc968d0de61344987802903be5702067c00101e2033c1a38e1903c207546c840f18002595c067886526d60d1c6de84d1003618647c381d91b21033e000809f2cae0c340a58287019e1e9443440cf80020294b2b9031109a02740ac8541019e17aa052c81f0b0a2132030c001001a01dc0d080f50296556c1b781ab2cae0c342658535043a053404a80a510ca4dac5588d8f1b7a33144068f8700c20ee40ea914102a212544ef850b188a2f6a030c6c300c21bca052c001001a025426581a102960dbc0d59657061a03c4052812703c23da40ea8043228232d40a8926926ae09f4a1c40a580020c3405285af254247d49a6959f04fa1302078d65707721b0c29a84cb029a03c409386a11e920184071880d0266363a093d1011ca103c629a814d2cae029440f85870cda40c44268f490702038c2b6407781ea00341b7818300ee0adc000800d06de06ac023814b061a049c0249657031e21949b58ab109a240c400d8f3f1f0e18644068f550d861a841e8831714ba296c6138d490c8e03c412e40478252011c3579574831f0004024800d06de06ac0a5818f0586100416684b90f3e034c0eb41aba56e00020c7c00102960c340248217024e00341b7818f2202006c8188fa308c6098c07c928106a6090421682ab1f49063eb2b818f09a240c430c880d0d861a8462280611755063e000804901f203840b581dd0d663d5401a83d114a2292c6138ccf130e1a92093c001014a207c2698dbd08ca3e2494290311a224ce4432884d2aea03e4070866d0702063a03bc0010092052c09380768347127488b41a186f60b3a0ccd1071dbe213a0afc00105d20c1418580a91056057cad8837081531a6c431409b80024ba4aa1953527a60bd431d409586f62cda012c001061a23cc2d5861b2a2e02a404a828327a6573404d802503ee26fc2e141838002189c0ff86410572060c0f2842525d2163c68f91d4832b15f4257418380021f5415c4167800223cc1b988b881eb000400680f5214a0024018415b86f22d5a0abc00126aa01ec0754143800216cc02d80890c4249d499d8c2b02ce19cc34f9175251a02042049107156503d6000800d0afa03ce07980f4821f0dec59e40f586f6071c5a040f3800215f400484ae81b310c421e81ad1f5903262c38819109900fe01f8000818700041c38d1c80a30ec40004045821e011200bc0010a6e052c09894c12bf608fc10d8d7f0ffe26c2006c01700a2005c16081ed001a1e444368a3919ca1fec0ab40bb91e600f2051c001071218cc516401780020364064800d0286052c00b95fb026202ec03280c301461f8c4368a3b1a92417406bcb930f8e2d42051c001001a032406c80172bf604c40a180bb0296019406187530f0e275405280a3030e4ecc13387b110da203451c8ce500dd030e00080d71afe07f447983f9024a20acafd815b0296016c0af811b1012006c1828453080e0edc361886d147233943fd8981099e065205dc001001a032406c80172bf604c43a9879110da28ec67680bb0006031c0bb87e301e502ee00080c9002e003406c95fb026221b451d8d49018602ec11940c38192005c00680d910da28ec67681430ea61f8c3c3818301e9005e000800d01b204943a98af925d20204084892f0202005c8d285eb093e388a00bc001001a032406c8af925d204940408109125e04c40a5808510da28ec51c8d4919ca260406187e32012005a0cac0012bf604c40a5805b024a20ac0ad8bc71d16035c6bf83f903fa057c1db86c32c0d035e3a98787278a035a098c00102961d4c46e81310a6d061e000814b02eb1d4cb2b817482ff101c179944082b7) (ReplayFast.packedGroup 6 0x2ac10583c503ce03c4115415d83d205720f8c5ad0162025c0ff81f1257e07ea0dec097037a10644184083800e020c5dd86d317c105fe004800700fa025c09b8023011a0354361817e8393018c18680b503fa3b7c0e441d3882e0a840e9411f83b206fc08f81e6840b3f5407a42038b5a0024058817302f104ce34f86a3026601fc04041ff816216b443441fb8ec61222000c26b000107e6383800083eb48dc00041f386e600020f8c637000102ae055800081a30344000415982b200020f7c6b70001047e08f8000827f04fc00041ed913200020f5c4dd000107a637f800083cf122c00041e58cb600020f1c8e10001013e02783aa83c336e400041df85d200020eec04f0a61076615e800083ab56a400041d3958600020e8c92f0001073e56f80008397013c11141c78ba600020e2c57d0001070e1d6800083830d2400041bf841a00020dec293000106e62958000836f318c00041b1a22200020d0d0550001027604e8000832b4dac0004191aa2e00020c7d5fb000105ee6878000813f027c0004179850e00020bacf4d00010126024800082d318340004163ac5200020add565000105564f8800082a754940004151a58600020a2d47f000104ce9e6800082534bec0004127a5d20002091d35500010486027860e821342a400041078e0a0002081cfe1000103f66b2800081f336d400040f59b220002031c063000103ce1fc800081e3042400040e1820e000206dc1030001035660e8000819b013c1c240cb86ae000205cc359000102ce1a9800081630c8c00040a787da000204bc3e5000102561a6800080ff091c000407d870e000203bc389000101c600083230eaa09a4ab28ae0808f000402386691e95005641580010646008c0238669002a002c287822680df1a64414405f90da352c20440478002008c15195570ec649643f7835c803f4dbc3da83fe800f000400383890012497419183e506a624d407c849d0d921ffc06591170061001e00f80010092017c000800907ca0e2415c801728fe012414b832302f21aec25780070b3200bc2048bf90172292a017c0010b3200241f28323074205b405c87e314964172003c00100120f94186844d009251fc1c482b9002e12bc88081ab0d7605e414b81a5046629445258a53184e27cc4ff802f00de2fe4023800726e22e6c273902e800f1f04aa680071729011e0008669064640c402380f90e6501be000830d0646549496e935480870024006802a803f032c12d401780020c341f28d2d08362374a23400d800216cc1f28323024500260068043214a00040218009003e01bc00b803080df00040668043800201c403780430af901be000800d00e24f2c00f81a9034201bc04a867d001e2374186840914a21ed461383c3064202cc40e80e3070240b42b140718002012400f8071032901be000806f071a03546c9800c80df007c0bd80f3001901462d5876a80871d4c028403d8d860bca00fc00101ea00341b78043003e42940688009007a0ba40ff806f024a243c03b881f220201f42c787ff0d2a445c1b8849d03c603e415a407d800207fcb3480810ca2040c15a407791e601dc2c787ff109101de000890f2cd23e5c99b406f8002003400f80f0807b000400f800d214a002402d95e100ee03d41b780d10086056c01e833911ea096c092890f1afe020488b8e17093a03e40df816910ae110a01ec001001a0dbc12d8125121e021457c809725d2020452581bf03f2339439d84ab080e197a00fc001008603d4006836f061a007c47980292ab6068401e805909ba214442991010136027c2a481f70552475201ec001029602f447980fb20923ffc01e83d125d215244069101044201bc08d4029800223cc186804905d2190415c92e90b1e40b4af5910103ca0dc200fc00101ea052c006836f03560c34021801f00be00a4aad810f00b20b14b14828b00660254343807d08123c6c3f1816c80fb0034aad8a51149627cc67284b506f60482019c001029609840ae8159029a00cc4068c4500fa1a7c22d407d80020a1c040834b0d46179a019c00104c2027c186884d00660e8c7074029808603d40a5801f00be0c34006836f01c20ce407e814d17f200a4406910100fa101c7aa83d10c8e292c6728c1b0d4d01f60bc8df0805303d40a5801f01c200341b78043067203f402f814d17f206ac18680a700fa01fc16b853d0a9202c40fa81270eba00a40b1936503c22ad47aa83d12a42103435340b18002029c07a814b003e0384006836f00860ce407e8bf900fe152429e82d7061a40b403e81ab01b61d74a7a802902c6059422280b106b1036e00080a701ea052c00f80e1001a0dbc021833901fa017c0a68bf900fe152429e830d205a06ac9b580f902524d9406d8ab5002a00d452591790d4d04a60008163088a4ec2058c27d0f5501fe053830d01ea213429f85410af2029400f8773001a0dbc0d5804301c20ce407e807f055601f40a5805f029a02c40fa81270eba00a40b193651ad22ad421d8003006a294c89786ba8053017c0a680e3025200d40c8802914962ad427a8ce505e504a602f814d0cd211f42588468824f000407c8f4502c502c600d870304c63e94127840725fe224c55a843b05e633d401a40a7800203d40a58043003e017c006836f01c20ce407e814d03564ba4053838104be158c13a82412c52))) (q (q (ReplayFast.packedGroup 6 0x15fc4e485d104b204f4272401b80060014343840d0432410428f831510221e5c2308467139200645288a53184e3b2c4ff8e9f1eae04e409d85d1091a139200cc003000a0864aa08003000a001c10c80272a7a0c72004c003043208a400480178f720cb2008c003000a038403b82e702aa18840a1805b02ca294408a80608017000c3dc8218801300140038003028e0b9c194821905a208a41378009057e0efc6ba8477015e297452d85a31d963524aa0953d16020c741fb84f9131e096474f8f57023a0332004c00304520864056803f010e05e2003c0030635001616980038006001400481d70016000c0048005255a0b0404b800704e2097400887c1059a0a6c07d82c30e220062005c009000a4ab400180070016082c10789e114860062005c009000a4ab404b8003000e09c412e801100620b3407d8019147200ac02180908007007c0168007002e429400d8005001600241ce92ad00ca21b451d8a4319da35246bc93bd0006042c33e8599106a0c8482e85c9074a03b40ff402d8036005c06b40038012002c00280c3255a025c00d801f031e049400380030cd205440c081891afe068c073401f800a0024956800b000a04943a995fd0102064c00f8003008a006c4668007002e4294004839d10da28ec51c8ced1a922604072802d0cfa172403883a4805b03a45db4003800e005c852801b000a002c3c880c7000621b43f18a3b02ee445c676916c803f002c00281250ea657f4040801b000e005c02b800901621cc408581810612022a00dc00b04160012005c00500124ab400b94bf002e006c4438007000a096c29a800908da429400f886d005a0794005401b802e096c002853508da001c02b8009040642940ed802c802f0024081800500124ab40088009052e006c018867d005e017c1bd8016805f19f4002800902e200bc35d403180fa00c4003807d026e002400280591a1606ac04b80b10eb60034011816d011a03540bd8edf05ae1f3c84489d908fa037200dc009000a004414b8097000e02c407d801b0cfa00f4204805f1496556c3af810e807b19f42cc8005000e0024058839d074214d4016810f0ebe1b1c4e68a4b13f2026419083a50c3e3c6a016c0050f2221b407f8a391302020a00dc009012e001407d807d0022069400d823314a2292c4f98ce5005a00c60048097000e02c407c80b3021a07e2016c17f0011006e003807d026e002414b8687021e21b421f800b9472260451d8d49000a0024006800a802f001c13f8b3e80230294002c0170022001200bc0090206005a002c01700a600f400b8009020600c4002804b036a19f42cc801b041a0e744368c7f1476081c01680ed19da35248b2866100e307fc119404b8012025c00380b10366012c6bf814100aa208c334818903f5012e0fe8104800b005c01e801b0012040c0da8031041a0e749c8886d0d0e28ec521820719da35246bc80050cc208cc15d87e300aa012c8b285330189012e00480970162012c0e880cb031201fc0a8404b8012025c00380b1021a012c0fc80f880ab1d5c7f1404b801202c407180950ba211fc326401b802e00240818031012e1d540e981b904d21facafe815b1fc602040e381bd02fa006c06a842f019100de07881b71afe00da01ec017000e00240818031011e012c9c8813300e242944368a43040e35e4002813e803f001c4368a431af24ef451d8d4919da002400a867d106a45941d2905d014e14cc3ba8aea802f12bc9538009003e177c00b401fa54e0c3403e8009012e015401e86f9095e01cc0a6807914aa007c4798fcd03da203420383c50aea15bcb00800705e237c409b887080f301cc953807d0012025c25780070162007c479819703da0f1499491f50165007e02a803d0df2001c00f84091a9605ba039c055007a1be4953800700120e740e4801f00e629540b78a3b19da35247438661046614cc0e54073800e015401e8009254e072437c801f001a16640b78a3b1ada33b46a4807922ca00d43ba8072807b4a9c0a98009095e02c403e810902ea07640808185002e001c0bc81e7013a05bc51c8ce5037e025c0a887011faa063407a81912c02101c01e41d78186075a107c2cd000e0b3c00480b10e62042c140842b1d45082e0048103012e066c00380b115f20494040820b01e210dc0e880cb0f0a04042f485eb0d5a0b12085c007001202c40d9810a841b002400381032149082e04b812515f2020407881d101621f22074c007174e3c9459b40c38162030c3a9894d0fd6205417584bf01d21f643d89065181614620c8c69f0a1610f2028c5ab0c36064402841ff8a66048209fca39130235b40338664826716b40ff813f036e04cc2f540718012040c0384207800e2d0a053c5990cfd005600a80a7040d024604b80b100fa02440d5875d01f206240fc41c991e6074c04b807d0391081e058802305620052102c407064d054e004811f82a6047a101c009040607c20d9c419036507a67fc81e903ce03c476f41a7834e11e20fdc0b11e7a02a433541e5812e19a415195571fde199c51183c48017002400381d301d21f8c11986730d0e135c00595910d86320ca2441db8eb620547fc91a50c5e02fc0ed8478811703540ed83c480731d6c04b808b041600e20bfc00d02fd02960048097000e02c40bc830d013e02940f283c511e608141e441e99ff2) (ReplayFast.packedGroup 6 0x2c4798009000201dc014801500b6057c0e180f3024e163c34183710d3a009200ac0770b2254140208d1f0151004e001800b004200042d986990eb6205406c8517032a21a2005c003000a001c0d482d100120a34194868700160e5400982bf077e3a1c613804e8027000c00582c7043200ec001800101a60082005c003000a001c004828d06521a1c0d482d10432002c1268011057e0efc75189f3009d004600181190001002e0018007000a0004004828d06521a1c0d482d1026a01dc02480d100160afc1df8597009e14144f98e7d0bea038c258800d012e02e43d782112479003600180050b2e1a1c17381471aea0e4452d400b8c5616cc26583c08013000c000800915f2049404080370336052c0428127065a0744080813105a2002c0518051234a07f412682bf0bd606ec11d849f02fa0b9a005c003000200240cd803715f2049c0e8813105a20404092808102960cb4042800b049a003415f82c5023a08ec2f38a4905ce06b420380fc801b0004004803715f2049c0e881868017000c09181450112065489482e7057e12c420680a08013000c47180030012003400088f3001600843ad8815034e07a2005c00300120004026800c8013000c002800706520b44004824d00160afc00f8003000a002c15f83bf0652003416880010f220694060400b8006002c006c00300220cb400682e705a2002412680010176004c15f823b02c20082009c00d000202ec00485ab0c3607540ac875d022100460068001061a027c4798fbb10a6163c04d400d80060034196832905ce0b44004824d0432051c1bb801300225a7415f4013800a001c1bb840d0d8e1d4452e8a5b1d9635241b28e6d2a8254f45808253022e0c741d485d90dfa15ea008c00300220002006c009001900460a48020801b000c002800106520b4403e830d035601d402c95771a16058c14580cf058a00ca005c0010b56078401040098012003c00d4009800600140a282e703be0ca403b80e100020b440048169001619e4363875114b63524980946f08121f8c1e888151262073a005c003000a00240a282e705a210340ef83290016003415f83bf1aea548452d83d11a92070478d8673022500362d680e1000201dc0b4814512de18840a7801100b605940ea910104a2514a005c00300021f8c0108815025d0026001800102ba0082000c00311c6000c0108015012e002c058800d00121d543f581d3002e23cc0098001220e20640de81f71082418c05a8fe30e8201dc154400191e6074c3f58755012e02c43ec8ff901562b4c1c583c5086a10bc2c485090001005e0018005000e025c146867d0b3202c41ce82d106521b1c3af89cd149627e404c92ab074a1c5c0cf8120802b000c0108005000600341688015057e1b4c004800b051a19f42cc82290eaa1fac00b82c7105a12dc4ed8d0713ca11fc17c962303ea140c8bd401780060024006800b002a1fac3aa82d1057e1b4c146859905ce57f402a81b9028e049c0408195081a071c091836f18ca093200ac0030042004e0018009038a0cb4006800b045200540098092802b000c1688003000a001c194828d0cfa12fc23f801522c900360018021001a011c004400d80060084001801d101a005c0048755038a0cb400682d10452008c06f80928047001400182bf051a165c19486871201007600e8008802f00243f587550b5a041c0f7849f0a2e588c8bd400d8006005c0068020802f000c0108003000a001c173800b051a00240e2832d0ece0b4411487550fd6051c12b840d0046306c22e8a5b06de0ddc6a48993049a009c58880b706524aac483852301d6005c03d80db032a04a407740238012203400e401780ee055a005c0030012071407b400980160024100800303920082004c0030452086400b80030012008c146800b04520b4401682bf0da600aa016c00500060a342cc867d11e60864168814700561b0c0168fff209253fc2a4809a805b000c14684bd058d00ae001859904321d1c1d9880d1ffe02b2011c00300120b4401182bf0da6167c00581df045208643a381ae804b066401040238006002c1148219002e01f4012400b800a001c001800904320b4411483290036002c1ce80b1012e008c146875f139a292c95595410fce0312011c0030432047c00b401f9e4627cc033401980060014003821918d2005661380668017000c114801500160cb200ac005000e000c173821900120ca433c82d10d8e08a41378147015e10343a885a70b4a297452d8ecb1a924c04aa08b012a7a017418e898d09f2096485d836d019a04ec57340098006002400a80030452086400b80030042000c03e814700320a3400488f3045208643a381f3003e0afc2cb8023049a046c08e9107099a3ffc25b82c68047000c02480ac803f23cc03e81f3030616cc34c806f02ce19ac28b819d273d005600a80208033000c0108003001219c42d682290432041c05f80ac8013001c001800504320b441148329001200641468687003e296c3498d49057e0034204401f8006006c011800d01aa081415f401b8006008200cc003001200640f880208033000c00485ad016205e40b980208013000c114821905a20b9c0a380090256005c0018005000e0ca4146868704321d1c26f8049049a006c52e8a5b14be309c765836b1a9227fc01392ab2a8254f400c806d0eea)) (q (ReplayFast.packedGroup 4 0x56141be400d800600141688009051a0ca434380010016052c0d0800d001e4aac5288c2722ca11fc0f187c8801f000c000800b029604943f18021129a205445a80390e4d0036000800b02960684398400b8006004c0028003002a0034004828d001619f410c800f058e0e540089164801f000c010800500060004005800f057e1b4c00a88f300120a3433e8599102a3ffc7e6832d060a005c1268ea30476276c17389e5034e0bfc133816b25420f1406a401791e6000440a838b0fe23ffc0d8921f0245005600188e3000600140078009077e0ca415f800d051a002c33e859904320b441788019090a4c040e684131d4627ec52d806a801f0014001821900120a34005867d0002003c022839522ca00341638011984e294410483d1007623cc000807d061a0ae4031805903ee07ac8808850801f0014001800d00160864004828d0652004400a82c6801b000c00282190002008440a87e3001a23cc1c582c7017a00ea006c003000a001c010800f05a208643f287e700120a34005867d0b3200043c883290d8e00640ee82c7184e14d415f800d025a0e7452580c4802b00d46ce8c688027238c168400b800608640058013002a005c1638059007623cc004800100fa0c340f5816310a220ac08d9100802f000c00580010316008200ac0030026) (q (ReplayFast.packedGroup 1 0x40618068800b000c4718003000e0014004828d06521a1c000800b0ea60b4400682bf077e165c22c804f07aa276c4fd8c270986146c6588c0d0132) (ReplayFast.packedGroup 0 0xc01080050016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458048 : (runProg 6 (evenMask 217) (s2458048,get4 s2458048 0) p2458048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h52 h53 h58 h59 h64 h91 h96 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2458048 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2792 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,Z3763,Z787,Z787⟩,Z1525,Z2197⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3117 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3912,Z998,Z998⟩,Z1695,Z2337⟩,⟨⟨Z457,Z3324,Z457,Z457⟩,⟨(R u96 Z1194 96),Z3988,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1851 u116 116),Z2429⟩,⟨⟨Z616,Z3570,Z616,Z616⟩,⟨Z1391,Z4080,Z1391,Z1391⟩,(R Z2035 u56 56),Z2574⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z2839 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z837 65),Z3820,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1575,Z2253⟩,⟨⟨(R u71 Z310 71),(R Z3208 u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,(R Z3930 u53 53),Z1045,Z1045⟩,Z1730,Z2361⟩,⟨⟨(R u27 Z493 27),Z3378,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 Z1235 57),(R Z4006 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1904 u69 69),Z2463⟩,⟨⟨(R u6 Z650 6),Z3620,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1434,Z4110,Z1434,Z1434⟩,(R u57 Z2078 57),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2895 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3862,Z882,Z882⟩,(R u96 Z1627 96),Z2269⟩,⟨⟨(R u1 Z373 1),(R (R Z3258 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3948,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,Z2381⟩,⟨⟨(R Z551 u44 44),Z3433,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1294 u58 58),Z4026,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2486⟩,⟨⟨(R u7 Z691 7),Z3670,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1468,(R Z4127 u53 53),Z1468,Z1468⟩,Z2122,(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3886,Z928,Z928⟩,(R u1 Z1650 1),Z2304⟩,⟨⟨Z417,(R u120 Z3301 120),Z417,Z417⟩,⟨(R u7 Z1130 7),Z3968,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2409⟩,⟨⟨Z575,Z3491,Z575,Z575⟩,⟨(R u27 Z1336 27),Z4046,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1978 7),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1502 u32 32),Z4146,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2161,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2797,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z3773,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1545 27),Z2205⟩,⟨⟨(R u7 Z292 7),Z3178,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1002 u116 116),Z3918,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1705,Z2342⟩,⟨⟨Z466,Z3331,Z466,Z466⟩,⟨(R u120 Z1202 120),Z3994,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1881,Z2433⟩,⟨⟨Z625,Z3578,Z625,Z625⟩,⟨(R u96 Z1413 96),Z4084,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u120 Z2045 120),(R (R Z2589 u116 116) u122 122)⟩⟩,⟨⟨⟨Z35,Z2844,Z35,Z35⟩,⟨Z850,Z3830,Z850,Z850⟩,(R u96 Z1615 96),Z2257⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3226,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z3936,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,Z2366⟩,⟨⟨Z507,Z3385,Z507,Z507⟩,⟨(R u121 Z1260 121),Z4012,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1915 6),Z2468⟩,⟨⟨(R u70 Z664 70),Z3641,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1451,Z4114,Z1451,Z1451⟩,Z2086,(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 (R Z2906 u116 116) 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3868,Z892,Z892⟩,(R u96 Z1631 96),Z2273⟩,⟨⟨(R u1 Z382 1),(R Z3262 u123 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z3956,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2387⟩,⟨⟨Z555,Z3441,Z555,Z555⟩,⟨Z1301,Z4031,Z1301,Z1301⟩,(R u70 Z1951 70),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z700 7),Z3696,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1477 u125 125),Z4132,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2138 u44 44) u58 58),Z2729⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u91 91),Z3898,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1659 1),(R Z2323 u125 125)⟩,⟨⟨Z431,(R u120 (R u96 Z3305 96) 120),Z431,Z431⟩,⟨(R u71 Z1146 71),Z3974,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u52 Z1809 52),Z2413⟩,⟨⟨Z579,Z3512,Z579,Z579⟩,⟨(R (R u27 Z1346 27) u59 59),Z4052,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z1994 71),(R u52 Z2542 52)⟩,⟨⟨Z739,Z3737,Z739,Z739⟩,⟨(R u96 Z1510 96),Z4151,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2167 u122 122),(R (R Z2776 u53 53) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,(R Z2217 u123 123)⟩,⟨⟨(R u7 Z296 7),(R Z3183 u58 58),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3922,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1716,Z2348⟩,⟨⟨Z472,Z3339,Z472,Z472⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3998,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1889,Z2439⟩,⟨⟨(R Z631 u69 69),Z3589,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1417,Z4089,Z1417,Z1417⟩,(R u120 Z2054 120),Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2849,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3839,Z863,Z863⟩,(R u96 Z1619 96),Z2261⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3233 u59 59) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z3940,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2371⟩,⟨⟨(R Z525 u91 91),Z3412,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1274,Z4016,Z1274,Z1274⟩,(R u6 Z1923 6),Z2473⟩,⟨⟨(R u70 Z673 70),Z3652,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1455,(R Z4118 u53 53),Z1455,Z1455⟩,(R u121 Z2100 121),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨Z163,(R u120 (R Z2910 u116 116) 120),Z163,Z163⟩,⟨Z898,Z3876,Z898,Z898⟩,(R u96 Z1636 96),Z2280⟩,⟨⟨(R u65 Z399 65),Z3293,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3960,Z1105,Z1105⟩,Z1786,Z2392⟩,⟨⟨Z560,Z3469,Z560,Z560⟩,⟨(R Z1317 u122 122),Z4037,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1965 7),(R Z2511 u53 53)⟩,⟨⟨(R u7 Z706 7),Z3710,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1481,Z4137,Z1481,Z1481⟩,(R (R Z2143 u44 44) u58 58),Z2738⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3902,Z954,Z954⟩,(R u65 Z1676 65),(R Z2328 u125 125)⟩,⟨⟨Z440,(R u96 Z3309 96),Z440,Z440⟩,⟨(R u71 Z1153 71),Z3978,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1830,Z2418⟩,⟨⟨Z599,Z3522,Z599,Z599⟩,⟨(R u27 Z1377 27),Z4056,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z2002 71),Z2548⟩,⟨⟨(R Z763 u32 32),Z3749,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1514,Z4156,Z1514,Z1514⟩,Z2185,(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2835 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3810,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1563 96),(R Z2222 u123 123)⟩,⟨⟨(R u71 Z302 71),Z3204,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3926,Z1037,Z1037⟩,Z1722,Z2357⟩,⟨⟨Z478,Z3372,Z478,Z478⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4002,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1900 u69 69),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3598,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1421,Z4105,Z1421,Z1421⟩,(R u57 Z2070 57),(R u52 Z2604 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2888 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3858,Z875,Z875⟩,(R u96 Z1623 96),Z2265⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3245,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z3944,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2377⟩,⟨⟨Z530,Z3424,Z530,Z530⟩,⟨Z1286,Z4022,Z1286,Z1286⟩,(R u70 Z1938 70),Z2482⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1460,Z4123,Z1460,Z1460⟩,(R u121 Z2107 121),(R u52 Z2651 52)⟩⟩,⟨⟨⟨Z189,(R u57 Z2925 57),Z189,Z189⟩,⟨(R u27 Z913 27),Z3881,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1640,Z2300⟩,⟨⟨(R u65 Z408 65),(R u96 Z3297 96),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1124 7),Z3964,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1796,Z2399⟩,⟨⟨Z567,Z3481,Z567,Z567⟩,⟨(R Z1321 u122 122),Z4041,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1973 7),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z721 71),Z3716,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1490,Z4141,Z1490,Z1490⟩,Z2148,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3104 u116 116) u122 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z3906,Z978,Z978⟩,(R u65 Z1684 65),Z2332⟩,⟨⟨Z450,Z3319,Z450,Z450⟩,⟨Z1163,Z3982,Z1163,Z1163⟩,Z1847,Z2422⟩,⟨⟨Z609,Z3564,Z609,Z609⟩,⟨(R u27 Z1384 27),Z4061,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2011,(R u52 Z2557 52)⟩,⟨⟨(R u96 Z777 96),Z3758,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1519 96),(R Z4161 u53 53),(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R (R Z2193 u44 44) u59 59),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2793 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z3767,Z792,Z792⟩,Z1526,Z2198⟩,⟨⟨(R u7 Z285 7),(R u57 Z3118 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z999 u116 116),Z3915,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1698,Z2339⟩,⟨⟨Z459,Z3325,Z459,Z459⟩,⟨(R u120 Z1196 120),Z3991,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1852,Z2430⟩,⟨⟨Z618,Z3572,Z618,Z618⟩,⟨Z1395,Z4081,Z1395,Z1395⟩,Z2038,Z2577⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2840 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z840,Z3823,Z840,Z840⟩,Z1576,Z2254⟩,⟨⟨(R u71 Z311 71),(R (R Z3209 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z3933,Z1048,Z1048⟩,Z1731,Z2362⟩,⟨⟨Z496,Z3380,Z496,Z496⟩,⟨(R u121 Z1249 121),Z4009,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,Z2464⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1440,Z4111,Z1440,Z1440⟩,(R u57 Z2080 57),Z2632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2899 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3863,Z884,Z884⟩,(R u96 Z1628 96),Z2270⟩,⟨⟨(R u1 Z376 1),(R (R Z3259 u123 123) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z3951,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1774,Z2382⟩,⟨⟨(R Z552 u44 44),Z3434,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1295 u58 58),(R Z4027 u53 53),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2487⟩,⟨⟨(R u7 Z694 7),Z3689,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1471,Z4129,Z1471,Z1471⟩,Z2124,(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u121 Z2942 121),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z931,Z3895,Z931,Z931⟩,(R u1 Z1653 1),Z2306⟩,⟨⟨Z421,Z3302,Z421,Z421⟩,⟨(R u71 Z1139 71),(R Z3969 u53 53),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u52 Z1802 52),Z2410⟩,⟨⟨Z576,Z3500,Z576,Z576⟩,⟨(R u27 Z1339 27),Z4047,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1988 71),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z730 71),Z3724,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1505 u32 32),Z4147,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2164 u122 122),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2804,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1546 27),Z2207⟩,⟨⟨(R u7 Z293 7),(R (R Z3179 u58 58) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1003 u116 116),Z3919,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1707,Z2343⟩,⟨⟨Z468,Z3333,Z468,Z468⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3995,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1883,Z2434⟩,⟨⟨(R Z627 u69 69),Z3579,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u96 Z1414 96),(R Z4085 u53 53),(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2048,(R (R Z2591 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2845,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z3833,Z854,Z854⟩,(R u96 Z1616 96),Z2258⟩,⟨⟨Z315,Z3227,Z315,Z315⟩,⟨(R Z1055 u69 69),Z3937,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1742,Z2367⟩,⟨⟨Z513,Z3386,Z513,Z513⟩,⟨(R u121 Z1261 121),Z4013,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1918 6),Z2470⟩,⟨⟨(R u70 Z667 70),Z3642,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1452,Z4115,Z1452,Z1452⟩,(R u121 Z2093 121),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 (R Z2907 u116 116) 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3873,Z894,Z894⟩,(R u96 Z1632 96),Z2274⟩,⟨⟨(R u1 Z383 1),(R (R Z3263 u123 123) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z3957,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2388⟩,⟨⟨Z556,Z3443,Z556,Z556⟩,⟨Z1303,Z4032,Z1303,Z1303⟩,Z1952,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z701 7),Z3703,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1478 u125 125),Z4133,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2140 u44 44) u58 58),Z2730⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u91 91),Z3899,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1670 65),(R Z2325 u125 125)⟩,⟨⟨Z433,(R u96 Z3306 96),Z433,Z433⟩,⟨(R u71 Z1148 71),Z3975,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1821 u44 44),Z2414⟩,⟨⟨Z580,Z3517,Z580,Z580⟩,⟨(R (R u27 Z1347 27) u59 59),Z4053,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z1997 71),(R u52 Z2544 52)⟩,⟨⟨Z746,Z3739,Z746,Z746⟩,⟨(R u96 Z1511 96),Z4152,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R Z2168 u122 122),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2829 u53 53) u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3786,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1552 27),(R Z2219 u123 123)⟩,⟨⟨(R u7 Z297 7),(R (R Z3184 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3923,Z1032,Z1032⟩,Z1718,Z2351⟩,⟨⟨Z473,Z3341,Z473,Z473⟩,⟨(R u57 Z1223 57),Z3999,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2444⟩,⟨⟨Z633,Z3591,Z633,Z633⟩,⟨(R u96 Z1418 96),Z4102,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2059,(R u52 Z2598 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2850,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3840,Z868,Z868⟩,(R u96 Z1620 96),Z2262⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3234 u59 59) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z3941,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1748,Z2372⟩,⟨⟨(R Z526 u91 91),Z3413,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1275,Z4018,Z1275,Z1275⟩,(R u6 Z1924 6),Z2474⟩,⟨⟨(R u70 Z674 70),Z3653,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1456,Z4120,Z1456,Z1456⟩,(R u121 Z2102 121),(R Z2646 u123 123)⟩⟩,⟨⟨⟨Z164,(R u120 (R Z2911 u116 116) 120),Z164,Z164⟩,⟨(R u27 Z900 27),Z3878,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1637 96),Z2283⟩,⟨⟨(R u65 Z402 65),(R u96 Z3294 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z3961,Z1110,Z1110⟩,Z1789,Z2394⟩,⟨⟨Z563,Z3470,Z563,Z563⟩,⟨(R Z1318 u122 122),Z4038,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1967 7),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z714 71),Z3712,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1486,Z4138,Z1486,Z1486⟩,Z2144,Z2739⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u52 Z955 52),Z3903,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u65 Z1679 65),Z2329⟩,⟨⟨Z442,(R u120 (R u96 Z3310 96) 120),Z442,Z442⟩,⟨(R u71 Z1155 71),Z3979,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1832,Z2419⟩,⟨⟨(R Z601 u5 5),Z3524,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1378 27),Z4057,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z2003 71),Z2551⟩,⟨⟨(R u96 Z768 96),Z3750,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1516,Z4157,Z1516,Z1516⟩,Z2188,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2836 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3811,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1564 96),Z2250⟩,⟨⟨(R u71 Z303 71),(R (R Z3205 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z3927,Z1039,Z1039⟩,Z1724,Z2358⟩,⟨⟨(R u27 Z480 27),Z3373,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4003,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1901 u69 69),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1425 u91 91),Z4106,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u57 Z2072 57),Z2606⟩⟩,⟨⟨⟨Z88,(R u120 Z2889 120),Z88,Z88⟩,⟨Z876,Z3859,Z876,Z876⟩,(R u96 Z1624 96),Z2266⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3246,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z3945,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2378⟩,⟨⟨Z533,Z3425,Z533,Z533⟩,⟨(R Z1291 u58 58),Z4023,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),Z2483⟩,⟨⟨Z682,Z3663,Z682,Z682⟩,⟨Z1462,Z4124,Z1462,Z1462⟩,(R u121 Z2109 121),(R u52 Z2655 52)⟩⟩,⟨⟨⟨Z190,(R u57 Z2926 57),Z190,Z190⟩,⟨(R u27 Z916 27),Z3882,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1644 1),Z2301⟩,⟨⟨(R u65 Z409 65),(R u120 Z3298 120),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),Z3965,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1797,Z2401⟩,⟨⟨Z569,Z3483,Z569,Z569⟩,⟨(R u27 Z1328 27),Z4042,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1974 7),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z723 71),Z3718,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1491,(R Z4142 u53 53),Z1491,Z1491⟩,Z2154,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3106 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3907,Z979,Z979⟩,(R u65 Z1685 65),Z2333⟩,⟨⟨Z451,Z3320,Z451,Z451⟩,⟨(R (R Z1187 u32 32) u56 56),Z3983,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1848 u116 116),Z2424⟩,⟨⟨Z610,Z3566,Z610,Z610⟩,⟨(R u27 Z1385 27),Z4062,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2016,Z2560⟩,⟨⟨Z778,Z3759,Z778,Z778⟩,⟨(R u96 Z1520 96),Z4165,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R (R Z2194 u44 44) u59 59),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2794 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z795 1),Z3769,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2201⟩,⟨⟨(R u7 Z286 7),(R u57 Z3124 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1000 u116 116),Z3916,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1701,Z2340⟩,⟨⟨Z460,Z3327,Z460,Z460⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3992,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R (R Z1875 u5 5) u53 53),Z2431⟩,⟨⟨Z619,Z3574,Z619,Z619⟩,⟨(R Z1401 u32 32),Z4082,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u120 Z2040 120),Z2586⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2841 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3824,Z845,Z845⟩,(R Z1586 u91 91),Z2255⟩,⟨⟨(R u71 Z312 71),(R Z3210 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z3934,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2363⟩,⟨⟨Z501,Z3382,Z501,Z501⟩,⟨(R u121 Z1251 121),Z4010,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1909 6),Z2466⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1444,Z4112,Z1444,Z1444⟩,(R u57 Z2081 57),Z2633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2900 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3864,Z886,Z886⟩,(R u96 Z1629 96),Z2271⟩,⟨⟨(R u1 Z377 1),(R (R Z3260 u123 123) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),Z3952,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,Z2383⟩,⟨⟨(R Z553 u44 44),Z3437,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1296,Z4029,Z1296,Z1296⟩,(R u70 Z1949 70),Z2488⟩,⟨⟨(R u7 Z695 7),Z3690,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1475,Z4130,Z1475,Z1475⟩,Z2126,(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z2943 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3896,Z937,Z937⟩,(R u1 Z1655 1),Z2311⟩,⟨⟨Z424,(R u96 Z3303 96),Z424,Z424⟩,⟨(R u71 Z1142 71),(R Z3970 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,Z2411⟩,⟨⟨Z577,Z3501,Z577,Z577⟩,⟨(R (R u27 Z1344 27) u59 59),Z4049,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z1991 71),Z2537⟩,⟨⟨(R u71 Z732 71),Z3733,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1508 96),(R Z4148 u53 53),(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2165,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3776,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1547 27),Z2211⟩,⟨⟨(R u7 Z294 7),(R (R Z3180 u58 58) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z3920,Z1004,Z1004⟩,Z1710,Z2345⟩,⟨⟨Z469,Z3335,Z469,Z469⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3996,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1884,Z2435⟩,⟨⟨(R Z628 u69 69),Z3582,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1415,Z4087,Z1415,Z1415⟩,(R u120 Z2049 120),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2846,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3835,Z856,Z856⟩,(R u96 Z1617 96),Z2259⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z3938,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,Z2368⟩,⟨⟨(R Z521 u91 91),Z3388,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1263 u91 91),Z4014,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1920 6),Z2471⟩,⟨⟨(R u70 Z668 70),Z3645,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1453,Z4116,Z1453,Z1453⟩,(R u121 Z2096 121),(R Z2643 u116 116)⟩⟩,⟨⟨⟨Z141,(R u120 (R Z2908 u116 116) 120),Z141,Z141⟩,⟨Z895,Z3874,Z895,Z895⟩,(R u96 Z1634 96),Z2275⟩,⟨⟨(R u1 Z386 1),Z3291,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3958,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,Z2389⟩,⟨⟨Z557,Z3445,Z557,Z557⟩,⟨Z1309,Z4034,Z1309,Z1309⟩,Z1958,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z703 7),Z3707,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1479 u125 125),Z4134,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2141 u44 44) u58 58),Z2733⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u91 91),Z3900,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1673 65),(R Z2326 u125 125)⟩,⟨⟨Z434,(R u120 Z3307 120),Z434,Z434⟩,⟨(R u71 Z1150 71),Z3976,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,Z2415⟩,⟨⟨Z590,Z3519,Z590,Z590⟩,⟨(R (R u27 Z1348 27) u59 59),Z4054,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z1999 71),(R u52 Z2545 52)⟩,⟨⟨Z752,Z3742,Z752,Z752⟩,⟨Z1512,(R Z4153 u53 53),Z1512,Z1512⟩,(R Z2169 u122 122),(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2833 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3787,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1553 27),(R Z2220 u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3198,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3924,Z1034,Z1034⟩,Z1720,Z2353⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4000,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3593,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u96 Z1419 96),Z4103,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2064,(R u52 Z2600 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3841,Z872,Z872⟩,(R u96 Z1621 96),Z2263⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z3942,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1751,Z2374⟩,⟨⟨Z527,Z3415,Z527,Z527⟩,⟨Z1281,Z4020,Z1281,Z1281⟩,(R u6 Z1925 6),Z2476⟩,⟨⟨(R u70 Z676 70),Z3654,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1457,Z4121,Z1457,Z1457⟩,(R u121 Z2104 121),(R u52 Z2649 52)⟩⟩,⟨⟨⟨Z187,(R u57 Z2923 57),Z187,Z187⟩,⟨(R u27 Z903 27),Z3879,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1638 96),Z2297⟩,⟨⟨(R u65 Z403 65),(R u120 Z3295 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z3962,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1794,Z2396⟩,⟨⟨Z564,Z3472,Z564,Z564⟩,⟨(R Z1319 u122 122),Z4039,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1968 7),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z717 71),Z3713,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1487,Z4139,Z1487,Z1487⟩,Z2145,Z2742⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3101 u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u52 Z961 52),Z3904,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u65 Z1681 65),Z2330⟩,⟨⟨Z443,Z3317,Z443,Z443⟩,⟨(R u71 Z1156 71),Z3980,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1836,Z2420⟩,⟨⟨(R Z602 u5 5),Z3545,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1379 27),(R Z4058 u53 53),(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z2004 71),(R u52 Z2553 52)⟩,⟨⟨(R u96 Z771 96),Z3756,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1517,(R Z4159 u53 53),Z1517,Z1517⟩,(R (R Z2191 u44 44) u59 59),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2837 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3816,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1569 96),Z2251⟩,⟨⟨(R u71 Z308 71),(R (R Z3206 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z3928,Z1041,Z1041⟩,Z1725,Z2359⟩,⟨⟨(R u27 Z484 27),Z3375,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4004,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1902 u69 69),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3603,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1428,Z4107,Z1428,Z1428⟩,(R u57 Z2074 57),Z2607⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2893 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3860,Z878,Z878⟩,(R u96 Z1625 96),Z2267⟩,⟨⟨Z368,Z3247,Z368,Z368⟩,⟨(R u70 Z1086 70),Z3946,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1769,Z2379⟩,⟨⟨Z539,Z3427,Z539,Z539⟩,⟨(R Z1292 u58 58),Z4024,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2484⟩,⟨⟨Z686,Z3665,Z686,Z686⟩,⟨Z1465,Z4125,Z1465,Z1465⟩,Z2112,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2927 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3883,Z921,Z921⟩,(R u1 Z1647 1),Z2302⟩,⟨⟨(R u65 Z411 65),(R u120 (R u96 Z3299 96) 120),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z3966,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,Z2404⟩,⟨⟨Z572,Z3486,Z572,Z572⟩,⟨(R u27 Z1330 27),(R Z4043 u53 53),(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u7 Z1976 7),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z726 71),Z3719,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1499,Z4144,Z1499,Z1499⟩,Z2156,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3111 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3908,Z980,Z980⟩,Z1687,Z2335⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u96 Z1191 96),Z3984,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1849 u116 116),Z2425⟩,⟨⟨Z612,Z3568,Z612,Z612⟩,⟨Z1389,Z4078,Z1389,Z1389⟩,Z2022,(R Z2566 u58 58)⟩,⟨⟨(R u96 Z781 96),Z3760,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1522 96),Z4166,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R (R Z2195 u44 44) u59 59),(R u120 Z2790 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2796,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3771,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2203⟩,⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1001 u116 116),Z3917,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1704,Z2341⟩,⟨⟨Z463,Z3328,Z463,Z463⟩,⟨(R u96 Z1200 96),Z3993,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1880,Z2432⟩,⟨⟨Z622,Z3575,Z622,Z622⟩,⟨(R u96 Z1412 96),Z4083,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u120 Z2043 120),(R (R Z2588 u116 116) u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2843,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3825,Z847,Z847⟩,(R u96 Z1614 96),Z2256⟩,⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z3935,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2365⟩,⟨⟨Z504,Z3384,Z504,Z504⟩,⟨(R u121 Z1252 121),Z4011,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),Z2467⟩,⟨⟨(R u70 Z661 70),Z3635,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1450,Z4113,Z1450,Z1450⟩,(R u57 Z2083 57),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2901 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3866,Z889,Z889⟩,(R u96 Z1630 96),Z2272⟩,⟨⟨(R u1 Z379 1),(R Z3261 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z3955,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2385⟩,⟨⟨Z554,Z3439,Z554,Z554⟩,⟨Z1300,Z4030,Z1300,Z1300⟩,(R u70 Z1950 70),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z697 7),Z3692,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1476 u125 125),Z4131,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2135,(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z2944 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z945 u91 91),Z3897,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1656 1),Z2320⟩,⟨⟨Z425,(R u120 Z3304 120),Z425,Z425⟩,⟨(R u71 Z1144 71),Z3973,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u52 Z1805 52),Z2412⟩,⟨⟨Z578,Z3509,Z578,Z578⟩,⟨(R (R u27 Z1345 27) u59 59),Z4051,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z1993 71),Z2541⟩,⟨⟨Z735,Z3735,Z735,Z735⟩,⟨(R u96 Z1509 96),Z4150,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R Z2166 u122 122),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3778,Z814,Z814⟩,Z1549,Z2214⟩,⟨⟨(R u7 Z295 7),(R (R Z3181 u58 58) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3921,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1715,Z2346⟩,⟨⟨Z471,Z3337,Z471,Z471⟩,⟨Z1216,Z3997,Z1216,Z1216⟩,Z1886,Z2437⟩,⟨⟨(R Z630 u69 69),Z3586,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1416,Z4088,Z1416,Z1416⟩,(R u120 Z2051 120),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2847,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3837,Z860,Z860⟩,(R u96 Z1618 96),Z2260⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3232 u59 59) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z3939,Z1057,Z1057⟩,Z1745,Z2369⟩,⟨⟨(R Z524 u91 91),Z3390,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1269,Z4015,Z1269,Z1269⟩,(R u6 Z1921 6),Z2472⟩,⟨⟨(R u70 Z670 70),Z3651,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1454,Z4117,Z1454,Z1454⟩,(R u121 Z2098 121),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨⟨Z161,(R u120 Z2909 120),Z161,Z161⟩,⟨Z896,Z3875,Z896,Z896⟩,(R u96 Z1635 96),Z2276⟩,⟨⟨(R u65 Z396 65),(R u120 Z3292 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z3959,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,Z2390⟩,⟨⟨Z558,Z3446,Z558,Z558⟩,⟨Z1312,Z4036,Z1312,Z1312⟩,(R u7 Z1962 7),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z704 7),Z3708,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1480 u125 125),(R Z4135 u53 53),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2142 u58 58),Z2736⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3097,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3901,Z951,Z951⟩,(R u65 Z1675 65),(R Z2327 u125 125)⟩,⟨⟨Z437,(R u120 (R u96 Z3308 96) 120),Z437,Z437⟩,⟨(R u71 Z1152 71),Z3977,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1827,Z2416⟩,⟨⟨Z596,Z3521,Z596,Z596⟩,⟨Z1375,Z4055,Z1375,Z1375⟩,(R u71 Z2000 71),Z2547⟩,⟨⟨(R Z760 u32 32),Z3746,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1513,Z4155,Z1513,Z1513⟩,Z2170,(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2834 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3789,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1562 96),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z301 71),Z3200,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3925,Z1035,Z1035⟩,Z1721,Z2356⟩,⟨⟨(R u27 Z477 27),Z3353,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 Z1226 57),Z4001,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3596,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u96 Z1420 96),Z4104,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u57 Z2067 57),(R u52 Z2601 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2887 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3854,Z873,Z873⟩,(R u96 Z1622 96),Z2264⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3237 u59 59),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3943,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2376⟩,⟨⟨Z528,Z3417,Z528,Z528⟩,⟨Z1283,Z4021,Z1283,Z1283⟩,(R u70 Z1935 70),Z2479⟩,⟨⟨(R u70 Z677 70),Z3656,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1459,Z4122,Z1459,Z1459⟩,(R u121 Z2106 121),(R u52 Z2650 52)⟩⟩,⟨⟨⟨Z188,(R u57 Z2924 57),Z188,Z188⟩,⟨(R u27 Z907 27),Z3880,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1639 96),Z2299⟩,⟨⟨(R u65 Z405 65),Z3296,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z3963,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,Z2398⟩,⟨⟨Z565,Z3479,Z565,Z565⟩,⟨(R Z1320 u122 122),Z4040,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1971 7),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z720 71),Z3715,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1488,Z4140,Z1488,Z1488⟩,Z2147,Z2745⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3905,Z972,Z972⟩,(R u65 Z1682 65),Z2331⟩,⟨⟨Z448,Z3318,Z448,Z448⟩,⟨Z1158,Z3981,Z1158,Z1158⟩,(R Z1846 u116 116),Z2421⟩,⟨⟨Z607,Z3563,Z607,Z607⟩,⟨(R u27 Z1383 27),Z4060,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2005,(R u52 Z2554 52)⟩,⟨⟨(R u96 Z775 96),Z3757,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1518 96),(R Z4160 u53 53),(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R Z2192 u44 44),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2838 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3817,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1570 96),Z2252⟩,⟨⟨(R u71 Z309 71),(R (R Z3207 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,(R Z3929 u53 53),Z1043,Z1043⟩,Z1727,Z2360⟩,⟨⟨(R u27 Z490 27),Z3376,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 Z1234 57),(R Z4005 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1903 u69 69),Z2462⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1431,(R Z4108 u53 53),Z1431,Z1431⟩,(R u57 Z2076 57),Z2613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2894 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3861,Z880,Z880⟩,(R u96 Z1626 96),Z2268⟩,⟨⟨(R u1 Z370 1),Z3257,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3947,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1772,Z2380⟩,⟨⟨(R Z550 u44 44),Z3432,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1293 u58 58),Z4025,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2485⟩,⟨⟨(R u7 Z688 7),Z3666,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1466,Z4126,Z1466,Z1466⟩,Z2117,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2928 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3885,Z925,Z925⟩,(R u1 Z1649 1),Z2303⟩,⟨⟨(R u65 Z412 65),(R u96 Z3300 96),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),Z3967,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2406⟩,⟨⟨Z574,Z3489,Z574,Z574⟩,⟨(R u27 Z1334 27),Z4045,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u7 Z1977 7),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z727 71),Z3721,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1500,Z4145,Z1500,Z1500⟩,Z2158,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3112 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3911,Z988,Z988⟩,Z1693,Z2336⟩,⟨⟨Z454,Z3323,Z454,Z454⟩,⟨(R u120 Z1193 120),Z3987,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1850 u116 116),Z2427⟩,⟨⟨Z613,Z3569,Z613,Z613⟩,⟨Z1390,Z4079,Z1390,Z1390⟩,(R Z2034 u56 56),Z2573⟩,⟨⟨(R u96 Z784 96),Z3762,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1523 96),Z4167,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R Z2196 u59 59),(R u120 Z2791 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458048 ok2458048)
