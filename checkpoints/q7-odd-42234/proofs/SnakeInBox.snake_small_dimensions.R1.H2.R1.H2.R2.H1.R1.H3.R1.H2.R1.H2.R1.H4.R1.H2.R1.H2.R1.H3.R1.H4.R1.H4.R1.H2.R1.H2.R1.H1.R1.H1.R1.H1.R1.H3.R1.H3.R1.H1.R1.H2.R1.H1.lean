import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17181909224) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 14630469637) (lf 99517413531813) (lf 99517413531813)) (lf 4094124061) (lf 121510733455565)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 1187912) (lf 129204361732267) (lf 129204361732267)) (lf 1441185969646010400) (lf 13134568226422339960868)) (node (node (lf 12282159251) (lf 3473719) (lf 12282159251) (lf 12282159251)) (node (lf 132503030849709) (lf 12214403126) (lf 132503030849709) (lf 132503030849709)) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 4228128799) (lf 3424615) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552530070) (lf 136354877866086) (lf 855785096552530070) (lf 855785096552530070)) (lf 1744981) (lf 69826438291535))) (node (node (node (lf 1089541) (lf 14020088513050138345532) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 17046683653) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665309) (lf 69825498701903)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 16644186232) (lf 4094042157) (lf 4094042157)) (lf 15235375299) (lf 1892455)) (node (node (lf 828750302635278472) (lf 3522881) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 131407411962059)) (node (node (lf 14966841503) (lf 3539313) (lf 14966841503) (lf 14966841503)) (lf 8120639541) (lf 14899789974) (lf 140203773485263))) (node (node (node (lf 1630343) (lf 1720444884831944766) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 1105992) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228309039) (lf 6510338129)) (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (lf 1026932878448541828) (lf 131407143297191)) (node (node (lf 120409073901723) (lf 3391821) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 119860995244116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5302214727) (lf 68726792429613)) (node (node (lf 3422871587) (lf 3391869) (lf 3422871587) (lf 3422871587)) (lf 136901614280857) (lf 104576584825608357357961290) (lf 13577312605488510992432))) (node (node (node (lf 1417349) (lf 141304291885304) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 16644104312) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866543) (lf 15369789635)) (node (node (lf 6641530511650192507012) (lf 3244331) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 5436416071) (lf 57731273269289)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (node (lf 34638307680295) (lf 139652607492186) (lf 34638307680295) (lf 34638307680295)) (lf 1712209) (lf 139104396091597)) (node (node (lf 55528088969251) (lf 1089553) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559963) (lf 53332555817045) (lf 8892402629997261095088)))) (node (node (node (node (lf 548899) (lf 140754200363192) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 15301640197) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860085) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 14630920282) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 130307497681093)) (node (node (lf 18143619768341) (lf 3391803) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328720) (lf 125356540198966) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 6375596059) (lf 3195245) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 16644915320) (lf 1515577) (lf 1515577)) (lf 12544200348022960848916) (lf 132507192090855))) (node (node (node (lf 565253) (lf 141304224653501) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 1187975) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 12913153249393756454942)) (node (node (lf 5570224147) (lf 3277077) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 17046839422) (lf 7315365933) (lf 7315365933)) (lf 55530505150531) (lf 13208364209916567371846)) (node (node (lf 50031738740763) (lf 3195205) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 138550948364346) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 1071986469458690250)) (node (node (lf 2214830105) (lf 3539315) (lf 2214830105) (lf 2214830105)) (lf 3825541145) (lf 8120868937) (lf 9372026984762366017742))) (node (node (node (lf 6198790635083801870468) (lf 141304358887615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 14630838362) (lf 31338833174565) (lf 31338833174565)) (lf 8523341855) (lf 53332555735073)) (node (node (lf 83417800140907063963435012) (lf 3309861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 98967321215016) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 981886983952629915) (lf 3277139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973740181) (lf 15705210964) (lf 101716973740181) (lf 101716973740181)) (lf 7449731143) (lf 132507057873125)) (node (node (lf 11208532131) (lf 3506557) (lf 11208532131) (lf 11208532131)) (lf 1116994424628740248) (lf 104576584825607806998102042) (lf 132507192107241))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 17046757502) (lf 128105521160357) (lf 128105521160357)) (lf 860289795624386718) (lf 15504007331)) (node (node (lf 7822230220957885309060) (lf 3211569) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 12080185396) (lf 16040583343) (lf 16040583343)) (lf 4899512329) (lf 66527500738633)) (node (node (lf 12684861595) (lf 3473761) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 16107044960) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192777) (lf 9298240007368016167116)) (node (node (lf 29140078370853) (lf 11274616837) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276715) (lf 68725718605909) (lf 1007715)))) (node (node (node (node (lf 1597573) (lf 8523833435) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 1916933) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4094074909) (lf 995415378645057692)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 15302008932) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 130307766132901)) (node (node (lf 3825410069) (lf 3277117) (lf 3825410069) (lf 3825410069)) (node (lf 3691421747) (lf 136351656640566) (lf 3691421747) (lf 3691421747)) (lf 5167996997) (lf 1117020816129425576)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136309) (lf 138554572243056) (lf 66524279136309) (lf 66524279136309)) (lf 14295793812) (lf 140203907735783))) (node (node (node (lf 1613957) (lf 140754468831420) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 11275395112) (lf 127005875314855) (lf 127005875314855)) (lf 1135011022429913244) (lf 140202699612367)) (node (node (lf 12013707411) (lf 3227927) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 13208364209366475784230)) (node (node (lf 87421711769747) (lf 3227975) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824099) (lf 786504) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 1071985919098699946)) (node (node (lf 88521290514576) (lf 3424633) (lf 88521290514576) (lf 88521290514576)) (lf 101717107974313) (lf 6510157849) (lf 9372026984762097385646))) (node (node (node (lf 368657) (lf 140754603065534) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 15301927012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216705583) (lf 6913040483)) (node (node (lf 117108257235091) (lf 3309863) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 13893165251) (lf 66527500755045)) (node (node (lf 2214830107) (lf 3211609) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (lf 14966989007) (lf 139104127639781)) (node (node (lf 11476983971) (lf 3408255) (lf 11476983971) (lf 11476983971)) (lf 94902964506261946789871642) (lf 122610245001371) (lf 141303419363505))) (node (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019320927797406) (lf 1876069)) (node (node (lf 10256524826167014998022) (lf 3375413) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3288719401) (lf 125356405981236) (lf 3288719401) (lf 3288719401)) (lf 1486230763086635074) (lf 66528037642281)) (node (node (lf 14832378013) (lf 3260771) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091763) (lf 126459138850916) (lf 105015777091763) (lf 105015777091763)) (lf 114912791199888) (lf 9298226494919463764140)) (node (node (lf 88253503491431971867082756) (lf 12214255621) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844221098) (lf 53332555767885) (lf 811059)))) (node (node (node (node (lf 1335443) (lf 68727732019261) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 16643981317) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 1826911)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 1917073) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 1062977070778040484)) (node (node (lf 6789122479188201341064) (lf 3408193) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (lf 6241755205) (lf 131407546245323)) (node (node (lf 12819095707) (lf 3408241) (lf 12819095707) (lf 12819095707)) (node (lf 31339772715033) (lf 139654889193596) (lf 31339772715033) (lf 31339772715033)) (lf 1818822) (lf 140203907735727))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 12214919222) (lf 127005875364007) (lf 127005875364007)) (lf 4228341815) (lf 1144036915530023070)) (node (node (lf 801725406134829203) (lf 3195163) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992677) (lf 10201333784) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 131407277777063)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 16107044936) (lf 33538661834789) (lf 33538661834789)) (lf 5436465227) (lf 62129722662957)) (node (node (lf 2885984291) (lf 3539321) (lf 2885984291) (lf 2885984291)) (lf 136901614297257) (lf 1794139) (lf 62129856946225))) (node (node (node (lf 9887797121271134814212) (lf 141304359002361) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678565896) (lf 1917063) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96114251522628260181950494) (lf 6913024035)) (node (node (lf 99516339658901) (lf 3457321) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 1035941177349128326) (lf 62129454243913)) (node (node (lf 2214830101) (lf 3490139) (lf 2214830101) (lf 2214830101)) (node (lf 828761849185206420) (lf 15705260122) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714443) (lf 139104127639725)) (node (node (lf 15235113123) (lf 3539327) (lf 15235113123) (lf 15235113123)) (lf 94905178115550791936065562) (lf 999920078253801626) (lf 141303419314385))) (node (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 4228325425) (lf 59930162274341)) (node (node (lf 100615985504407) (lf 3522869) (lf 100615985504407) (lf 100615985504407)) (node (lf 7583703085) (lf 136351522422836) (lf 7583703085) (lf 7583703085)) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 8117414157133615939732) (lf 3457381) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015642841239) (lf 138553766936676) (lf 105015642841239) (lf 105015642841239)) (lf 5704933395) (lf 62129856897103)) (node (node (lf 125905424130211) (lf 589829) (lf 125905424130211) (lf 125905424130211)) (lf 855786745484361882) (lf 68725718556749) (lf 1851570))))) (node (node (node (node (node (lf 286725) (lf 140754200363192) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 14630821978) (lf 125905692598437) (lf 125905692598437)) (lf 8389107771) (lf 139103053766869)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 14227767313) (lf 102815948431523) (lf 102815948431523)) (lf 1441185969645944864) (lf 130307766132963)) (node (node (lf 12282224791) (lf 3522871) (lf 12282224791) (lf 12282224791)) (node (lf 132503030849705) (lf 116560447045686) (lf 132503030849705) (lf 132503030849705)) (lf 129207314800843) (lf 136905372803301)) (node (node (lf 6375612447) (lf 3457383) (lf 6375612447) (lf 6375612447)) (node (lf 828762948696850582) (lf 138553901154406) (lf 828762948696850582) (lf 828762948696850582)) (lf 51132995624981) (lf 69826438291503))) (node (node (node (lf 73733) (lf 14020088513050138345532) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 17046741118) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021045) (lf 69825498701855)) (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 16912449553) (lf 7315267629) (lf 7315267629)) (lf 1017924579749298371) (lf 57731273482279)) (node (node (lf 828750302635262088) (lf 3547567) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12282405043) (lf 15704997946) (lf 12282405043) (lf 12282405043)) (lf 13758980293) (lf 131407411962027)) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (lf 31339638497305) (lf 6510256201) (lf 140203773485231))) (node (node (node (lf 1122313) (lf 14093884496544365527102) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 14227767303) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228309023) (lf 6510338081)) (node (node (lf 29139004497941) (lf 3391779) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 136349643374616) (lf 3288719403) (lf 3288719403)) (lf 1026937276495052932) (lf 1071984270166999238)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 14227865684) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989323) (lf 13429734148748914294828)) (node (node (lf 6644097059) (lf 3416479) (lf 6644097059) (lf 6644097059)) (lf 136901614182553) (lf 104576584825608357357961242) (lf 111225344864161882050265136))) (node (node (node (lf 1417373) (lf 141304291885296) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 16912449543) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 15369789603)) (node (node (lf 7822122132367603810436) (lf 3260715) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 4899528713) (lf 66528037642341)) (node (node (lf 6241624093) (lf 3342687) (lf 6241624093) (lf 6241624093)) (node (lf 34638307581975) (lf 15301640288) (lf 34638307581975) (lf 34638307581975)) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 29140078338083) (lf 1187973) (lf 29140078338083) (lf 29140078338083)) (lf 103916399648939) (lf 53332555817037) (lf 9445818464107209818288)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523849851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860077) (lf 139103053717709)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 786449) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 130307497681061)) (node (node (lf 1677910037) (lf 3440955) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026295952) (lf 126456051843126) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1053962173398221003) (lf 1117024664621465828)) (node (node (lf 6375596055) (lf 3309933) (lf 6375596055) (lf 6375596055)) (node (lf 3825655861) (lf 16913350780) (lf 3825655861) (lf 3825655861)) (lf 121510330671253) (lf 140203907735787))) (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 10200743943) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 14967070927)) (node (node (lf 5570256915) (lf 3293461) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 13208364209916567371814)) (node (node (lf 50031738707987) (lf 3227973) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550856883) (lf 139650460008506) (lf 12550856883) (lf 12550856883)) (lf 14832771277) (lf 1071986469458690218)) (node (node (lf 6509830173) (lf 3252619) (lf 6509830173) (lf 6509830173)) (lf 8120639529) (lf 5704851481) (lf 9372026984762366017710))) (node (node (node (lf 684626317392527492) (lf 141304358756543) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 786439) (lf 22542605918217) (lf 22542605918217)) (lf 34638576148527) (lf 6510223393)) (node (node (lf 83418980732527781374738436) (lf 3162407) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 100066832859176) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 1071983720075411622)) (node (node (lf 981886983818403986) (lf 3342675) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996995733) (lf 131955623329876) (lf 103915996995733) (lf 103915996995733)) (lf 7449862223) (lf 139104396091627)) (node (node (lf 11476967587) (lf 3539325) (lf 11476967587) (lf 11476967587)) (lf 1116994424628641944) (lf 122610379350219) (lf 141303419363565))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 10200743953) (lf 128104447385737) (lf 128104447385737)) (lf 1144019321196298414) (lf 15772442819)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754491495030974873608) (lf 66527500738601)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 16643981408) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 101553310987325458780586000) (lf 9298240007368016167084)) (node (node (lf 55528357437477) (lf 11275378728) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276699) (lf 51133398294557) (lf 1007699)))) (node (node (node (node (lf 1204359) (lf 8523833403) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1917061) (lf 1368103) (lf 1368103)) (lf 8389107765) (lf 1135028616763703452)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 15435874321) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 128108474179749)) (node (node (lf 2214797321) (lf 3277119) (lf 2214797321) (lf 2214797321)) (node (lf 3959857203) (lf 138550679928886) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 1117024664621465768)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (node (lf 3825655849) (lf 139654083887216) (lf 3825655849) (lf 3825655849)) (lf 120960574849172) (lf 132507192058063))) (node (node (node (lf 73735) (lf 140754468700348) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 12080021511) (lf 100617059360931) (lf 100617059360931)) (lf 1135011022429847708) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 10201137176) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 131407277777123)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 15301640264) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 1941613)) (node (node (lf 88521290481808) (lf 3449251) (lf 88521290481808) (lf 88521290481808)) (lf 101717107974297) (lf 8120967193) (lf 9372022478413690945710))) (node (node (node (lf 630801) (lf 140754602934462) (lf 630801) (lf 630801)) (node (lf 89464347790445215167578120) (lf 15435874311) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216705567) (lf 6778806339)) (node (node (lf 99516339626131) (lf 3375401) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 57731273498697)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 14630518874) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 130307900350669)) (node (node (lf 12013854883) (lf 3441023) (lf 12013854883) (lf 12013854883)) (lf 94905178124558541550665770) (lf 122060556427466) (lf 141303419347177))) (node (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371806279240076607646) (lf 57731139264549)) (node (node (lf 10256632912558071889926) (lf 3391797) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7583703087) (lf 126455917625396) (lf 7583703087) (lf 7583703087)) (lf 113813212455107) (lf 62129453998121)) (node (node (lf 12684861589) (lf 3375461) (lf 12684861589) (lf 12684861589)) (node (lf 101717107957911) (lf 15705342052) (lf 101717107957911) (lf 101717107957911)) (lf 131955422773392) (lf 9298240007367613317292)) (node (node (lf 88255274378863047984037892) (lf 12214902838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844221082) (lf 68725987057749) (lf 679987)))) (node (node (node (node (lf 1597587) (lf 1711436586065690716) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 16644087928) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810909) (lf 53332690034767)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 16107044881) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 1044961022799544484)) (node (node (lf 720660063086346376) (lf 3440961) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405347) (lf 119859250413626) (lf 3691405347) (lf 3691405347)) (lf 7315497029) (lf 131407546245291)) (node (node (lf 14966579355) (lf 3441009) (lf 14966579355) (lf 14966579355)) (lf 66524279136297) (lf 1818774) (lf 140203773485287))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 12482723847) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228341807) (lf 6510338141)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 3195211) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 16643981384) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 68727060930637)) (node (node (lf 3422855203) (lf 3187075) (lf 3422855203) (lf 3422855203)) (lf 136901614297241) (lf 52233044189211) (lf 62129856716849))) (node (node (node (lf 1286289) (lf 141304359002353) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 16107044871) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 13060754226330580041762)) (node (node (lf 117108525703317) (lf 3522857) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 15704850472) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 62129454243881)) (node (node (lf 4093911069) (lf 3178845) (lf 4093911069) (lf 4093911069)) (node (lf 846776247694688404) (lf 131956025983066) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972615) (lf 139104396091621)) (node (node (lf 8338730055520019054755) (lf 57349) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 94905178124557991190806554) (lf 120960977551514) (lf 141303419314353))) (node (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 12482723857) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 4228259873) (lf 13134568226422340206660)) (node (node (lf 10671562903) (lf 3359031) (lf 10671562903) (lf 10671562903)) (node (lf 7583703081) (lf 138550545711156) (lf 7583703081) (lf 7583703081)) (lf 129206375243971) (lf 128108608659625)) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (node (lf 100617327796375) (lf 139653278580836) (lf 100617327796375) (lf 100617327796375)) (lf 6107586627) (lf 62129856897071)) (node (node (lf 99517413499043) (lf 1089608) (lf 99517413499043) (lf 99517413499043)) (lf 1548349) (lf 68725718556701) (lf 2039929))))) (node (node (node (node (node (lf 286739) (lf 17181909176) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 786437) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 121510733455517)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 14228267092) (lf 129204227498147) (lf 129204227498147)) (lf 1441185969377509408) (lf 128108474425541)) (node (node (lf 6715326495144419672198) (lf 3178809) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 119858981978166) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 2080595991) (lf 3539303) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552431766) (lf 139653412798566) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241820741) (lf 13503521126143398363182))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 1187847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021037) (lf 69825364451407)) (node (node (lf 5570207763) (lf 3195157) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 16912621692) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 61029942616103)) (node (node (lf 1269787) (lf 3490115) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 131407411765419)) (node (node (lf 2214846489) (lf 3391859) (lf 2214846489) (lf 2214846489)) (lf 66524279119913) (lf 8120967253) (lf 140203773452495))) (node (node (node (lf 40134926082057) (lf 1720444884026638398) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 14228185172) (lf 1384489) (lf 1384489)) (lf 8523341879) (lf 6510321745)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 138548666662936) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 1071984270166999206)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 125358553464916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 13429788193594314162220)) (node (node (lf 6644129827) (lf 3441021) (lf 6644129827) (lf 6644129827)) (lf 833265998702641304) (lf 104576584825608357357895706) (lf 13577312605488242360368))) (node (node (node (lf 1679517) (lf 141304291852528) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 16912539772) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833775) (lf 15772475619)) (node (node (lf 7822230218758660702340) (lf 3309867) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (lf 5436416069) (lf 62129454227529)) (node (node (lf 10805813403) (lf 3375457) (lf 10805813403) (lf 10805813403)) (node (lf 93694038668630720082395158) (lf 15435874400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62128917192783) (lf 139104127590605)) (node (node (lf 55528357404707) (lf 10200743941) (lf 55528357404707) (lf 55528357404707)) (lf 103916399648923) (lf 68725987057755) (lf 9445818464106941382832)))) (node (node (node (node (lf 1204357) (lf 8389615707) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 15435874309) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860061) (lf 139103053717661)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 1187936) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 125909316706469)) (node (node (lf 2214797333) (lf 3522875) (lf 2214797333) (lf 2214797333)) (node (lf 1080961228892078224) (lf 15704965174) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1679437) (lf 9150666052579048063144)) (node (node (lf 6375858207) (lf 3342701) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813353) (lf 17047568510) (lf 31339772813353) (lf 31339772813353)) (lf 14765695172) (lf 132507192090831))) (node (node (node (lf 1220741) (lf 139104127525053) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 10201653272) (lf 100617059377319) (lf 100617059377319)) (lf 851282596235411612) (lf 17114587355)) (node (node (lf 10134659219) (lf 3162391) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 13208337187768711561254)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282388643) (lf 14227767368) (lf 12282388643) (lf 12282388643)) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 6509830169) (lf 3375481) (lf 6509830169) (lf 6509830169)) (lf 8120639513) (lf 8120868889) (lf 8855513644349823500462))) (node (node (node (lf 756683911430455428) (lf 140203773386943) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128485) (lf 1106016) (lf 57727649128485) (lf 57727649128485)) (lf 34638576148511) (lf 12986944728738600452128)) (node (node (lf 86321931657363) (lf 3211559) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 1908841)) (node (node (lf 981886983952621714) (lf 3424597) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (lf 14027448523) (lf 132507057873101)) (node (node (lf 12013838499) (lf 3359103) (lf 12013838499) (lf 12013838499)) (lf 1116994424494424216) (lf 122610379350171) (lf 141303419363561))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 128105521160329) (lf 10201735192) (lf 128105521160329) (lf 128105521160329)) (lf 1144019321196298398) (lf 15772442787)) (node (node (lf 30238247673875) (lf 3260721) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 57731139051561)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 16912449632) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 101553901283135817486237712) (lf 8855504637150434525356)) (node (node (lf 55528894308389) (lf 12080021509) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 68725718605901) (lf 1007667)))) (node (node (node (node (lf 1335431) (lf 8255135803) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 16107044869) (lf 30239321546787) (lf 30239321546787)) (lf 8389107757) (lf 1135028616763637916)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 15436226662) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97322144410151951708749891) (lf 130307497435301)) (node (node (lf 84626873552489231146975240) (lf 3350935) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187619) (lf 139650191573046) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 1117024664621449384)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (node (lf 3825655833) (lf 138555109113976) (lf 3825655833) (lf 3825655833)) (lf 120960574849172) (lf 132507192058031))) (node (node (node (lf 188423) (lf 139104060407996) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 12080701492) (lf 127005338427555) (lf 127005338427555)) (lf 1135011022027194524) (lf 17114587343)) (node (node (lf 12013723795) (lf 3424537) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 128108608643271)) (node (node (lf 120407194837147) (lf 3408201) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 15435874376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (lf 136901614297269) (lf 8120770585) (lf 1974385))) (node (node (node (lf 368669) (lf 1153061708313116862) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 15436144742) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216672815) (lf 6778806307)) (node (node (lf 117108525670547) (lf 3408169) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 11275075624) (lf 7449600047) (lf 7449600047)) (lf 15503777987) (lf 57731273498665)) (node (node (lf 4093878299) (lf 3391835) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571364) (lf 125358956118106) (lf 846777897163571364) (lf 846777897163571364)) (lf 13893198023) (lf 130307900350637)) (node (node (lf 15235080355) (lf 3473791) (lf 15235080355) (lf 15235080355)) (lf 94905178124558541550665754) (lf 999920078253801626) (lf 132507057856721))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4228358193) (lf 59930162520101)) (node (node (lf 100615582834835) (lf 3424565) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288703017) (lf 15704948788) (lf 3288703017) (lf 3288703017)) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 14832345237) (lf 3391845) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091751) (lf 131956697071716) (lf 105015777091751) (lf 105015777091751)) (lf 6107603027) (lf 1957999)) (node (node (lf 95119098552483) (lf 12482723845) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844155546) (lf 68725987057741) (lf 1666398938913718322)))) (node (node (node (node (lf 1597603) (lf 1711436586065690684) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 16912449541) (lf 56628540153895) (lf 56628540153895)) (lf 95509714816837451367415836) (lf 69825498701915)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 1062975421309026468)) (node (node (lf 828750302635278484) (lf 3473729) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691405331) (lf 12483035194) (lf 3691405331) (lf 3691405331)) (lf 7315628109) (lf 130307900334251)) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (lf 3825639465) (lf 1622166) (lf 131407411994831))) (node (node (node (lf 1237127) (lf 1720444884832075870) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 12483354682) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228341791) (lf 53332690051153)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 131407143526567)) (node (node (lf 102815008776339) (lf 3244363) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 16912449608) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6376005711) (lf 68727060930605)) (node (node (lf 6644080675) (lf 3219847) (lf 6644080675) (lf 6644080675)) (lf 101716973658265) (lf 51133398278171) (lf 62129454063665))) (node (node (node (lf 1417361) (lf 141304358969585) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 16107233392) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309471) (lf 15504023779)) (node (node (lf 117110136316053) (lf 3162411) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 4899528773) (lf 66527500755017)) (node (node (lf 6241394717) (lf 3277149) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163456660) (lf 136354072559706) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 132507057823949)) (node (node (lf 1351717) (lf 1105925) (lf 1351717) (lf 1351717)) (lf 105016045559987) (lf 122060489179290) (lf 9445818464107210014928))) (node (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 1342104577880981547) (lf 12483436602) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 11806195463340117327904) (lf 13134568226422340206628)) (node (node (lf 12282175639) (lf 3408183) (lf 12282175639) (lf 12282175639)) (node (lf 91882494582086001678942224) (lf 139650057355316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314784459) (lf 136905372803303)) (node (node (lf 2214846491) (lf 3359079) (lf 2214846491) (lf 2214846491)) (node (lf 105015642742935) (lf 15705358438) (lf 105015642742935) (lf 105015642742935)) (lf 6107586579) (lf 69826572574799)) (node (node (lf 125905692565667) (lf 14227767301) (lf 125905692565667) (lf 125905692565667)) (lf 4094124085) (lf 105180088500219139439820828) (lf 206716307046456))))) (node (node (node (node (node (lf 548883) (lf 16712007864) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 1089632) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504349) (lf 139103053766861)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 14630469649) (lf 129205167038635) (lf 129205167038635)) (lf 1441184869865881632) (lf 128108474425509)) (node (node (lf 1253401) (lf 3359035) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 12214599734) (lf 797232803100295312) (lf 797232803100295312)) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 4228112411) (lf 3178861) (lf 4228112411) (lf 4228112411)) (node (lf 855784546461073558) (lf 16108044400) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241820693) (lf 13503584177088541343790))) (node (node (node (lf 303109) (lf 141304224653533) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 1105937) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021021) (lf 69825364451359)) (node (node (lf 1812127763) (lf 3227925) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 17046683665) (lf 7315234853) (lf 7315234853)) (lf 55530236715075) (lf 61029808365607)) (node (node (lf 50031738724379) (lf 3178821) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 136351925076026) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 129207851638955)) (node (node (lf 6509830175) (lf 3424627) (lf 6509830175) (lf 6509830175)) (lf 66524279119897) (lf 6510256153) (lf 140203773452463))) (node (node (node (lf 79791760533807327459983364) (lf 141304358887647) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 14630469639) (lf 26940786663461) (lf 26940786663461)) (lf 8523341871) (lf 6510321697)) (node (node (lf 46732801187861) (lf 3227941) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 139648178307096) (lf 4228259887) (lf 4228259887)) (lf 1026937276964839556) (lf 1044962122311188646)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973740197) (lf 126458065109076) (lf 101716973740197) (lf 101716973740197)) (lf 6375989319) (lf 13429788191944442740780)) (node (node (lf 87650737709102135901454371) (lf 3473789) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1116994424628740264) (lf 104576584816600607743361050) (lf 13577312604388730732592))) (node (node (node (lf 1679533) (lf 141304157634800) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 17046683655) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833759) (lf 15504007363)) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 44535120437257) (lf 62129454227497)) (node (node (lf 10537361557) (lf 3408225) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 1917024) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 55528894275619) (lf 10201636888) (lf 55528894275619) (lf 55528894275619)) (lf 103916399583387) (lf 53332555816989) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335429) (lf 8389615675) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 15436128358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4094074925) (lf 1135028616763703500)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 15301640209) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 130307766132933)) (node (node (lf 1677893641) (lf 3195197) (lf 1677893641) (lf 1677893641)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (lf 5436448843) (lf 1080992019110461608)) (node (node (lf 10805829787) (lf 3162479) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813337) (lf 136355548954736) (lf 31339772813337) (lf 31339772813337)) (lf 14765695124) (lf 132507192090799))) (node (node (node (lf 1351813) (lf 140754468831452) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 11274616839) (lf 127005338443943) (lf 127005338443943)) (lf 1135011022429913260) (lf 14967070879)) (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 100065759117336) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 13208364209916567142438)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282388627) (lf 14630469704) (lf 12282388627) (lf 12282388627)) (lf 14832738501) (lf 1062978719843958954)) (node (node (lf 87046200935750735069642768) (lf 3408249) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 94300641405253634983526424) (lf 8120967241) (lf 9372026984762365821102))) (node (node (node (lf 237585) (lf 140754603065566) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 15301640199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216705591) (lf 1859683)) (node (node (lf 99516071190675) (lf 3227943) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 11274879016) (lf 7449468971) (lf 7449468971)) (lf 12027628456416746422278) (lf 62129454243941)) (node (node (lf 1286173) (lf 3178841) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (lf 14027448519) (lf 132507057873069)) (node (node (lf 15235063971) (lf 3383707) (lf 15235063971) (lf 15235063971)) (lf 1531963) (lf 121510733373595) (lf 132507192074417))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 11274616849) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1144019321196232862) (lf 8634112179769926238370)) (node (node (lf 30238650343447) (lf 3309873) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688749) (lf 12080382004) (lf 62125695688749) (lf 62125695688749)) (lf 43435877294147) (lf 66528037642313)) (node (node (lf 12684894365) (lf 3539297) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579116744491030) (lf 17046683744) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 132505178595533) (lf 9298240007368015970476)) (node (node (lf 55528894341157) (lf 12080685108) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 68725718605853) (lf 811091)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 16107217008) (lf 56627600613411) (lf 56627600613411)) (lf 8389107741) (lf 1135028616360984732)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 1916945) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 1062977070778040516)) (node (node (lf 101715094462613) (lf 3375425) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 12482838586) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 131407546245347)) (node (node (lf 10671579287) (lf 3375473) (lf 10671579287) (lf 10671579287)) (node (lf 8120639543) (lf 139654620758136) (lf 8120639543) (lf 8120639543)) (lf 14966907031) (lf 140203907735759))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 12214255623) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 17114587295)) (node (node (lf 12013756563) (lf 3162395) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 131407277777095)) (node (node (lf 102814874558611) (lf 3424585) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 1917000) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 62129722662989)) (node (node (lf 2617548835) (lf 3506553) (lf 2617548835) (lf 2617548835)) (lf 101717107875993) (lf 1549304248150851608) (lf 62129856946257))) (node (node (node (lf 630813) (lf 140203706269886) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582280) (lf 1916935) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216672799) (lf 6913024067)) (node (node (lf 117110136283283) (lf 3424553) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 125355600674856) (lf 11879702699) (lf 11879702699)) (lf 15503843527) (lf 66528037642343)) (node (node (lf 6241361947) (lf 3440987) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571348) (lf 126458467762266) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972619) (lf 139104127639757)) (node (node (lf 12013887651) (lf 3506559) (lf 12013887651) (lf 12013887651)) (lf 94905178124558541550600218) (lf 122060556427418) (lf 141303419347121))) (node (node (node (lf 1302673) (lf 3293443) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4228358177) (lf 59930430971941)) (node (node (lf 10268893331) (lf 3473717) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (lf 129206509478091) (lf 132506789404901)) (node (node (lf 14832607389) (lf 3424613) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091735) (lf 136354743648356) (lf 105015777091735) (lf 105015777091735)) (lf 5704933443) (lf 69826572574823)) (node (node (lf 99517145063587) (lf 12483338298) (lf 99517145063587) (lf 99517145063587)) (lf 846779546229620890) (lf 68725987057693) (lf 1859763)))) (node (node (node (node (lf 873787397950718084) (lf 1711436586065559612) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 16912523388) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665325) (lf 53332690034719)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 15235342531) (lf 1062977070777794724)) (node (node (lf 828746454143238280) (lf 3506497) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 100344827939109294114947140) (lf 130307900137643)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (lf 3825639449) (lf 14899789974) (lf 131407411994799))) (node (node (node (lf 1368199) (lf 1720444884832075838) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 589831) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8523341883) (lf 53332690051105)) (node (node (lf 29139004465171) (lf 3211553) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 15704719384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 954875284410613892) (lf 127008828350631)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 17046683720) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449747535) (lf 68726792429645)) (node (node (lf 2886000675) (lf 3375485) (lf 2886000675) (lf 2886000675)) (lf 136901614280873) (lf 52232909905947) (lf 13577312605488510992464))) (node (node (node (lf 1679505) (lf 141304224751857) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 16643981319) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866551) (lf 15772459235)) (node (node (lf 117110136348821) (lf 3195179) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 40136939708425) (lf 66527500754985)) (node (node (lf 4093878293) (lf 3342685) (lf 4093878293) (lf 4093878293)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 132507057823917)) (node (node (lf 29139809902627) (lf 1187845) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559979) (lf 1810525) (lf 9445818464107210014896))) (node (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 589841) (lf 102816082665643) (lf 102816082665643)) (lf 1441185969646010416) (lf 13134550210374361710628)) (node (node (lf 10671546515) (lf 3424567) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526761) (lf 102266795671606) (lf 97318524526761) (lf 97318524526761)) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552530086) (lf 131956831289446) (lf 855785096552530086) (lf 855785096552530086)) (lf 12470404363979179180050) (lf 69826572574767)) (node (node (lf 125906229436579) (lf 14228168788) (lf 125906229436579) (lf 125906229436579)) (lf 4094124077) (lf 105181121531399715324264476) (lf 141303956185273))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xda407580b902ea01a43058bba983729345468be717fa2fc42ee8b5310222dbc4068b6d0fd21dd438d8bf30f161e6c2318b6916ca0fcc195832510622c1c577885916d60e2c36b8bb3135a22144be86a90992166260ccc19106a1c6c42b4c1987d2305e41a8c158e3a1fe25f8cbfd17ce0a341438bf116a620444068b6f16da305c60c8c151836212c4194c1b97ce0a1c147828d17e22d4c4068b6d17fa20445b78c1718321ca43a58b690ea22d8c39987e9151a293450383f310a20cac192833310b22c1c577801f16d60e2c3718bad135e21f44ba867b094a128c2ad86370111306638d88471061305e3fb871d1062212c1f94c158e52209c4288c0d87d21fe25f8ca8d149a281c2ed8c1116de202c5b68bf10c1201a25fecbe7051a2a3452683e717fa2dbc6068b6d101a2d4c2ee8c118c6618c40444c0d97fa2dbc5f383df07ce0f8c146842315de30445b48c1316ca303442c87f90e462142609c6650ff1304642d8c0f8f162142606cb6b07420fec3f686d70ffa26bc43e88f3067e02ec5468a4d140e1fe43918be110ae02e40cf8c0b8c6a0222604c69d0d2e1c1c1044bff8d9a20025fecbe707ce0a1c5468a07101620445b68b53084e30225f8c6070bb52f9e5468a0717ce2fc43fb83f717fa2ffc5b7880b10222db45a98427084a30262ed8c038c0e01a25ffcbfd17ce2fc43fb83f707f22a345268a0708c611845f980890e5a30045b6880d16a618c42ee4bfd97ce2fc43fb83f707f22a345268a0717ea2dbc2318461011213dc2818bfc97e32f9c5468a4d140e2fc45b78c0917e61cc45ff83f707ea0cc41998c03003d2ffe5268a8d17e22dbc6048bf30e621cac5f38a0718022ffc5b6880d16a6140c044846117f20fe2604cbf116de2f9c5468a4d140e118c1fa83f906620ccc00f8bff0e5e30045b6880d16a618cc2ee4c01884e2f5a5ffca8d140e141427d8bfd96a620345b68427084a01a25f8cbe7151a2934503880b10222db45a98bf10a0a2fd41fb8bf986620ccc00f4bf590162db42138bf897e31cbc5eb86090bb52f9e5468a4d140e2fc40b48be70282050c5f08be917e62dbc4058bf916da2f5c5fa4be98e561cc415e852700d12f9e5f88169151a281c5a98be9101a2f9a5f8ca8d149a281c5f8814301660ccc09b813d16a60fc4408880d16de2db42308bd701122fd42aa85570b412fee252859097e32a345268a0717c22fec0a0813b17e2007c19883f117fa1cac3988bd70a062db4044880b18012fee5ff8b6b140e29345f087ed0fd22d4c408880d16de2db4604801f06620fc421b8bfd08be1cac58387330e961d441cb8b6916c61b8c5d689ad135e221443e88fb12ea0d9c5fd867c981330240a3816b02ce2d4c4068b6d17fe2dac5038a4d17c2302c1f88bfd18061cc2605c7e906560c9441a8b0715de1ccc3a5875107222da45b186e3175a26bc43e89750cf612942c98bcb168530265a9880d16da20445b78a07149a2a3409984630336065c5eb83f117ea0cc400f849d0b41301605d859097ff281c5268be118120cc41f5801f17e22d4c6028811101a066c5b78bff16d92fc65468a4d140e050409d8be30a0a2f5c3988b6d10162fc2604ca07149a2f8454683f103322ff439587310a4e300c00f8c050276140c03480890576301e17281da980b2d4c0a38811101a05ac5b78b6d10b220ca601ca8d149a14142808b5301122044600c46116dd2ff60cc8a8d149a281c17480890f4215645b78bf5101620445b68b5302762f5a5f4cb53101a2db44088b6f17ea2a345268a0707f60f840b483e5084a108c0348aef09f6149427b8be9027a066c00f866d0e561dd43c5879b16d22d945fe8b6b17ff21644294bfd8fda1fa41d086d70ffa26b44d7888510fa25f447986ab067a2fee10981dd03b52fa65a9880d16da20445b787ed151a293404487a30e56197c332882f16c6216c42c8b69173a2dac1d08bad135a26bc4d8888510fa21fc47d897d11e6246c19e833f03da07bc5f48ad497f32a34503880b10222db45a9842517ef13f40344bf5951a2934503872f0e5a19ac336801f028604f45a9881117e32fcc5b74be9940e2a345a9880d16da2d9c5eb881116de29340a380b317d22fc43968bf38f461e840444bf1817614345468a4d1516281429284f70a4602243d182eb05da164c1c3847f090e2d0c583844302b2031402c81af111a26f445f4be9817614343f687e9151a29345458a4b140a084c5f4852509ee148c04482c1045e08b45b28b070d560d9c2c9877908862d0c03a80c717df22645f6c05917d721bc4464be98fd21cbc39686650eea1aac5b24be797ae2db25f2c86900152f8e33585050e5d2f86335866d003d2f7e005805910d226ec4454bdd86ce2f6e4d68bd9939e23ea5ebc7590eae01a25eac50317a718c42e94bd1889e20fa5e7c735179b104c40e4bcb895e2cc25e4c4ff09452f1e10f8221178b002c03a886d137a22625e1c86f1783226403a4bbf90362ef643f89c497772dac5a18bb98b522cc25dbc49b09321ca25dac0fd0b392ece36b87fc976308c43634baf8d7e0e1a5d6c6e30ff92eae06b8590975312ec2c84ba783ee0d625d2c0dd0b212e8e06e835897430eac5654b9f872e0e845724b9d973a2ddc5c086cf171d2e765ce8b710dae2dd25cec6d10dc62dfa5cdc02d015e059c0a2807700d1) (ReplayFast.packedGroup 6 0x288442c862d143a28046a0c41318f134fe2228840999f333c12a4d3d804e008c36d8d3585f60962651c6cd0e0e1c0467d8a09141a0d8c3288777194631da669cc5912e5314666e89e50782201c40280eb13be334c4f88c61042627e46288d351a77288469b8d3a98a3314469dca050b4627f269ac8390d9a009c0118d3513d2095446a887d12ea218c69cc6cd0dfa1c0c698cd311419334e66e89e50782201c40280eb13be334c5108a051a6e27f42d189f89a6f0f0406e859b023a163c31b8171036131461e0880513be277401080dd18a2163a669c4450d9a009c0118cd310be28545028cfb13d20bec12c88d311ae221443f89cd12362104321848499f71b3438387011412283463b877712f220fc44089d499a711143668cdd13ca03ac4ef89dd004e008c0108d3513d2334c50a82fb04b2235c43f891b090a01340d1812099a71b34013802319a61bf43818255141a33ec5044d35907234ce38488629a6331dc5044913913a26444894d2f840a1c1434c490f937a243a696c65f0ff134ae4ee8021102620444fa8a0114220c943fc8be101ae050c05c4d2988262872693c2050e0a197c3a486988a7f14f429f48a1910626e243dc07510f62282692c40907a9348e3fb872a9a43125c26c4d1f86220d0268ec3b5100d346e211883499f733ec63b4d1982860fe268bc75d00d1236e44188da9a2b1d243f04d138f0220f2688c9b311ad343e684881e9a1b096437989f89a1718844224c778052009c63b4ce38ec2338a684cbbd11e9341e3bb8d058ca21aa2681c6510d59340632887770d9e1aaa67fc2310d8933f6195845f07e533ee67288d499f318d467bc7a5109d259641e8c8312c9324e4288c9310a533d6172808899e71c0c4004cf18dfa2002677c4c90d5133b61da880499d733a448c453f8a7e20f2674c9c311e5339e2b48a1499cb270c4ba4ce38ec601a2670cbd911a5321e5d98777190d337e47d89cf122d33764fc85b11409336e43f89b099b3239c45bc9bb116d335e1fd848099ab26c44d9891a99a71bf43848a0d043a27a2668c8410a9620fa44cc075025e226445cc9bd1171333e36680270046087412c8a0d05f61bf450a4ccd8e6a1b3c6294ccb91e222144e688409993108c1f948d991b211fc440891c998f26d4662cc170d55330e25e806899830c8c1da8380997f100c40f4cbd9102236265dc7f511e2273c4d14cb98c56140c2ee4cb7896e163265ac76700d132ce3c888509963207c657c9af195b270c4e04cab985e2732654c6191081329e42e8800994b2f644784ca392ea1aac650c87d12fd327e30e8840993b18642cd4c7598ea236264dc62f0b4132663ba86c4992f14142ee4c95910623e2649c6370f320222648c885139a20fa647c9af138623cc1a04c8d86460ec41c14c8b877e201a644cbfd11ed321e41f8c85935a320e4e789cc990331644d64c7f936226cc4cd4c7d8c5a168263dc875025d31e62f2881e98ef194433f4c75933e26d2639c86b11ba09ea638c32f065a007a467c9ab119d31be1e98907910a241a636c9df13ba117422d808898d70c4c634c027004a0d02633c4c90b39319637c880098c71d444184931935624c2437c075113221bc46f827a983f307c47948e38aea27f243ac8bd10ea238c13d4c6186460ed41c14c5f9322238a62ec31308120cf262dc311071a08741a086ad11e231664e7897c98af14bc0344c55895e19fa629c6510cf9314606e83c110561834305835d00d20804026811f024606440d84c4f82ee185429285330e5d313639d873d00b1312e06b858e985b14946164c49862227344e9888510fe23c448b88ff067e12040848368988f1a6c34c85310ebe01a2622c69b0d3214c425f4c3d8aba30f2621c7a70aba0222620c28f0e6130fe3c48730987b0ba40444c3b90ba213a61cc669003d2f9e5f38b66986f149c2ed4c3587161b3c3f482fb043a07b43558c3384a230c64be8c2f939e234a616c527105d30ae1f285d6985309fc1fa4c2788c611840444c258cc61fe2611c79710b6213a610c975183f270c4d74c1d957203145774c17933e260a5fac33d17e3077434e4be797ea2dbc5f38bf10e4a1c9c146828f151a29345038c110112155428085570b42007c05a87f89823118c31b885697eb30445b68bf117ce0a341478287151a2934503881117ea2d4c282850309fa007c044806902860ccc3048c16983702ec1a04c1197e22f9c146828f050e2a345268a07101620345b78b530a0a140c27e801f011201a460881430666118c60cc17707e5305e1f981a10bad30465f88be7051a0a3c5468a4d140e202c4068b6f16a61414608801f1817050c2eb4bfd910225e25f9c21d06cd2fc65f3828d050e2a345268a0717e22fcc5b7880b10222db45a98141028604ec0448be117ae01a439486070abe174a5f9cbf117ce0a341438a8d149a281c5fe8b6d101a2d4c0a08143027630445f98be100d2174c299872897fb2f9c5f883ef17fa305c5f38bf107de302c39187f898172f9c5468a0702d60fb45eb828d149a1ca45f08857027a302a5f8cc1b17ce2ff45f885dd16a620445b7880d16da306460e8827109d307660d8a4d151a2f9c5fe8bf10bba2d4c4088b6f101a2db460c82870fda281c39488310fee19945f0885b10b2215c5b28b6916d610dc22f8b07072e2ecc4d6888511f6)) (q (ReplayFast.packedGroup 6 0x41400d80ad09821642274c8591002201454e8a8d0c3213a454a8e0d152238144408a7491f703ac6334881950215a4366838910b20bec6d7899713362674442887f110223ec4be88d712d219340d68a6d077629e410e83111b720d9c27184371c0e1aba706c24510b22004338870e9bcf0c4419e4da587f61ccc4184bfb89923692274c85910022a7454686190df213a24bac0bb17f513a6540856910b22004366880505f636bc4cc899b133a21f443f888111e625d446b89690c9a13a40d68de689d30bec5488a8110021b34402838914f2382c5368c6d14ea07b4188833d04b20fec27488310e661a02705c5b11501382621b8e070f8136be42c87c70f8a1ccc3ba8daf1531381e3ba88509c0b2a046368e038b6229b2700c0d706b5373604b809507120e5c1d68dcd14f137fe02d805f0c5a185442d8daa87970f1c06e83ca9bfb07b46294d479a8e23ea6fdc72307f137e604d80990fca209c3f04df78136026442f8df58dfa1f926f6cded151937ce12387c09bdb37b45424df18df21ec26f7c7330cf537b62d18a809bd703141a04de9843a1aaa6f3c3bb14d9328610e87f50d5632844d24de5888a34fc6f1c3671bc3274c47fc9b311fd377e2d58a809bbb274c6edc9b31301376618787f89baf07b419e8c8918a91ece3a587b29bab1ca454c4dd38eee2a5454c8dd18cca1ca26e7c74b153137365368dcb81fa04826e4c65f1531371e00c801b0cdd371610e8a709b5736ac54c4dc397c22a6261cca2913c6199c61c4dc1864636fe32e87f89b7b0fec40f4dbb83da0d126dcc6cd0df21c0c54a8a9d1b6f08746dac2fb04ad36ce1e081229b5f01e402e8851109e20c44178daf07be0a440eb8db183b21fe26d7c07b00be1cb439585cb0942141a6d6c07900ee108c67684689b57026c04c878b0e961f8a6d4c2fb0f81369e1fd833c9b4b1dd43544da38c06174a6d0c3fb1069367e1df88029b3b308433e4d9b846e1b2a6ccc6e91501365e28485d29b2b14242ee4d93887e327a6c8c85b1061363e42d882e9b1b19bc3fc49218902220e44189209b170c641b44bbd977a25da6c4c3b506460d526c3c5690f7d36162b487c69b07177c2c94d8186ce091c23f4d7f895a19ea6bec43906d135ee39988349af308743564d77864e0ca400f486d937a21b26bac1ad090d2fbe5f780749ae70a9414f84869ae30c441b44d6f834e110c2424d6d81860cfa6b5c3fd090135a610986aa9acf0e845f2c31307fa0cf25dfc6190bad222e445805893632efc4d84bc3895e19ea446cbc3111921ae4358be49acb104c40f4d63818a0cfa6b0c0750f0a227c4b089929abf322433e4843887e210a6aec9bb127110c624c8523098910be2188063085d356e41988310c1a338a6acc65117021e245c44d579016207c4df8885139a2f426aac0b50209354e11882749aa314b429486969a9f1e5411a86c49a9b30b42834c5189ae31426a5c52f097d352626a8d450d8616843ca8793020602226a2c01d09aa1b0c36387950475350e29784c49a1b343469e8acf0dce2cca69ec6f30dca2b5a69dc7950fc934de01e80410b4134366868b749a57197434d4d0d96721bb456e4cfb99ba2cd43768ad899bb1b4c36a8ace9807182460148f9936a1ff2450c8f911421ff24edc9f913b60002667c8111a7d328e114838298a31e4c36149e5857201a24edc5af140924d6222883e86c720cc418860917ad000650c8001140a0d8c3f480eb0052009c0118c5113da0e744f489e50d9a1c1c3848a0913f2285433f856912ea21f449a89da93cb28641d783638002286466e89e506c61fb40138025100231b44f6834111e621f440288d507760f0c4f88ccf13d131b61e0880492f30f044014363943200043f687e90052009c01283630d9a31444f6834111e625e447b4c5198a231b44fe497990fa220446a89791a7219fc50a8a090df21c1c5068d3d13d131460008a1919ba279407589df1a6e34ac510436394320d8c403494f8cca1b0a1b1ca1900021fb466e89e5004e009401183c107760f0c4f689f113d20d04479887d11aa24641b18a211016287442f8a1505f63432000ca19129e000423cc389100900064a78a19000211e41d749db98ce13aa23cc6cd073a27a438387010e12282450689f9142a31dc4ba897710fa21fc4cc89c5179e287442c8a21140a1ddc2b487c508f233ea482c0f310350ebe1c4880681e7320c4df40019432253c1c489ed100e3374075800113b631444f880f3198222b44358905075e091466e89e501d6277c4ee8021009a048408f816d032606c2628ccdd13ca03ac4ef839313d21c244fc8a15194634ea4a7ca19129e33744f28c5113da2014013802507760f0c4f889e906220d04479887d11aa333c4004d298f1630ea667c02700461b346674ce78d2e209c2c64363804e008c42e8a1505f6093c1b188591a5211fa4a7c94f18db27e42d18a04929f28140758a190b36351462889ed100e350c0758a190b3633742ce855b09921b3401480230002276c4f880f3115a21ac4a785b718da23cc47b887d110224d44bc84eb1a72339a636c027004a0d04635830f13ea31b41c04d43804e0094188834111e223d4442887f139a27146a14d47939e25ca6a2ccdd13ca31444f680eb004e00941dd89f106220d0447888f5110a21fc4e689c5140a166c6a1c6191a7e) (ReplayFast.packedGroup 6 0x2a3473084e91baa043c554884f1c62213c6778801100a2a0438783c31c051ece72b891c821f39b45468a890c3a204441c8dd51cc22a440878a9d139a33c454a8651107a274c4d989810f66371453c8c1510091ece04d809900f201ec6fc87b30fcd371636687091b8930561dd8e0b14d9273604d80991b9d235e075859a821f2a2430e8811152230541fd810f14f2111469f89cd139e245c4028389090211fc0d682fb14da0f0c538410f99da20144008a7507120eec1dc86cd14da29c40d682fb03da121c48d89b311ae23d412c810f068930563da8a890c3a2044548805d00be20c4399876d1ce210dc222843f14f229f41958c1507e139c67388a950d9e1ddc42089d5133e26743df8e738ad22a02738c80510020e243668701150229c417d8d85132e26744e7899f139a247469f848514f206b472fce0514d937567368a8d1cc22a4454484e900b6278c02f882b104e216442f8aa9153a204430e859b1cbe37542cc84c91cde2a5426a84c10b2202b408b8e23076a0382737c6cf1a0e37744204dd59cbe166440386cd09922a2430e881100f6017c42089d3136626046838a9509aa1adc35a85071ba939b602d805f0c29374e3ba8dd29cd708ac3624e6180b6017c73086149cd332fc65787fc9ccf270c4e08d649ccb1be43624e619cc22a02731cc850ff939866d68e5d1519397e21b807700b6111421f8a7914fa0cac1f981470166166a72ec5af154139562d78a8c9b5b36b472a8a989cb727543e28e57933e26726e2cdc50d55395603c805d13c601ec02f87510cbe1cac3948507003a126414888f3181136b6274807900ba016c4f18a2900f6017c72a8e5b18ce2a8472e8e5f1b5a1ec437c86970d32395c30884bb0a0e1fe43978bf9052136b602e805b10b220c44298dad085a0f743fc4e5f80f201ec3d787ad10b2319272ec07900f6209c3a88c650f59396e03c807b0cbe19743d64e5986521fe272bc07b00be00740e585070e5d39567288e5398ce2a82728c75b0136026442f8e4f8e061f9a726c65d040a1bec34d4e4b887e20fa722c6fb0d2d226e44d80749c871bdc34b4939937624e42784dcf8eea373c3f14e419bee1e2454c4e3f8eb63642677c79b153125ae4b6896a987301dc51480dd01ae041243ec05f00b621f430a4be18cbe23ce19287f890fb1c8c2748a2913c621f43fc8bf907d6391243eca8d0e46117c53c8849086e13a443e8c3b1b5d21f63fb805b00be185c5468aa509d2177c514805d13c62a744338a9917c2197c0a18a910bba1cd439383f707f610d44128e3d138229b443e8395035a246424048858036050c6ca472389d2017c02d8e43110a216442e88570c2a185c54c8aa509d2177c514805f00ba278c39183f1061e0cac5fc832514f2392453a838b0e661dcc20984bb104a271443fc87f11ea301419f47239452278c391871b0ff239245fc488589d2390472184e900f201dc02e805b10ae22141f883f311e6051c00c8e3f0ff123ce0a18c390ff12216550832514ea0cac53c839106660cc451489e317f21fdc18784e910ae1dd454e8e4300f201dc02f805d00b633bc4138e4b0c22051c1fa82930f362a541218bb3135a26bc442887d12fa23cc72684bb0d3a077460283409c9b2a8454e8a950dae026404a805d13c62a4410786510d560874538870b04e1392e51489e317f213a454c8e498a0a2f8c1f785dc99df0c9453a832b14f20e4451489e317f21fdc3ba8a9d09d2177c02f805d00b62a9430b861515321e6c2828a950bba1b5c5d983ef135a26bc5f1888510fa1ccc3b9897d138212ec40d84a30fd233ba723c6970d6e128a721c05d00b620ac7218325086939162ee85051531390e41584e900f6017c02d86151c86217442b87f91872006c0a185dd07f21c942844c3980f601e451489e318722f843d64e439056219c2748e419c62215a71fc723052538f604b80950782385271dc7330d3138e61f1872e9c6f203c204881e997f203c65f4e358fda0d9a719c7330fc638c63c58a98985f1fd412a8c2f134538be3bb883c93632eb439a89b09af319446bc4e2d98b226fa711c0771452045c05681049b9b207c0f68db99396325419e44e99b9a13a46dc86190bbe01ec03b86390b9a388a715c7bf1c532734713c9cf132d388e7118aa49c4b1ec43944e2394f22aa4405807900ee11c469f89cd110a26fc40f83fb0826100c53a8a7d1c3b0c941f94e1581ba048a6e6ce131542373470a4e1b81e6207a70ace1b1c2a2a742748db9154a384c5508aa9101618642ef809b01321ff43668e1d0fce1f9439987751c43206c70fc0f31079387670984e91b72218270dce15153a13a46dc8aa51c262aa440586190bbe026c04c89ad135e221443e89cd138220f440d87750e66386643087e29c2f26c43fe4e1589d236e45528e1315422aa42ef880b1c2a270443e89af1502373437787fc9c2b206c39a8a911532197c6b287f9064629d2633cc671519384e7028e1194da383e7058a8c9c1b0f8c3fc4967995a259a702c097012a37fe07e83bb024136e66f6807b00ee180c31c44e99bfe016c02f862d0c2a2a346f685df09d236be5508c678b5e2a02620c01f18720cb43fc48818cda3102274c07b1452016c4f18859100a20042748a7107861c1c1df83b90e0222042ce8d2109b2164400d80e0910301dc514805f13c6))) (q (q (ReplayFast.packedGroup 6 0xa1c1f8488d90161df43bf8c4d1e26223478b4897912e01d2626c80b1e263c6c6264f1f85620a4a78ecb4d0b5e2cb278dc5f71e33106c40f4f17903a206c20d84190bea016278ac2d505a60d9a789c4571e23188c4204c4d911a3132787c0c308360cfa786c161067d224e02c896111253c2e66d87fc933f2cb42d78b42933b17945a04969933a267c4b44ed99db21efa784c0eb06d53c1e38388069e0b202c40e4f038ca22d12489c91300e921b6436800a97d701645f588e89a47348c1f8492b935624aa780c2c7058a0d9a77fc28d07e13bf61fd8efb81760cfa494c9bd12513be6057816701cd3bde0e981d107e13bd640685e510353bce652836a9383270c4e0881c9de30ab41f84eef81d61672776c21f0cb21aaa775c28f07e13ba619283f09dcf18b442b4ee58e12200a771c7071005389e39a8eda92fb389c4be4ee18b622cb276fc4d10b313b7628084a29db71f0476cc81d1daf32b44cc4ed587f20fc40b48be89a2f1ccc3e3476b8ebe345a3b4c76900ce1daa769c67d0d02194c2594ed184620dfa4c0c9b313021aaa767c6e71b513b3618c844f07a93b2e11b83869d930194031876c9d8f180c4198ec58bae174c15e8169185a01a271ac19d08db06842cd446b88da020c2354e2b9c562f424c1c981130626cc4cf89d3120238d441f4ec395aa2da45b78b1d05f610fc23f4ec188ba30f275bcc1f06793ad6306860b00d13abe032806708593aa60d0846e9d471b443fe8c810d5937561ac835502e6038a622c4031645305662280310d3514b629685708fab37543ea803d007e01f403f8a3518c23a8c60a8d910e962962751c7d510ba21443c58a589b570e4c6adc319192710e41b34c278e12367a3eacea91b5621746498ea910ba36ac751879905b63abc3848ea305b61e6442e8dab1d523abc3ea87e31baa3ab46138a0f15e62d9459a8ce30856356c69bc5a3168d309e42e8dab1d523a8c3cc82db08ca3abc3ea87e30e962c3442e8dab1d52309c751879905b63abc3ea87e30e962c8c42e8dab1d523ab46ea8d37086e3a8c3cc82db1d5e3ad43ea87e30e963a7c18c8eb7043a284c57a8b5919c60e4c40a842b06ce356c47e8b49138615d44d2c9a50fe93ade3a58ada9d6b1c0c3ea87e30e962dca751cdab1d523a8c0444ea783f21a62751c6371d6534de7548dab10ba18b4429884f1a5234dc3cc8089033206742eb85dd0b42181c75b4dd59d5a3aa442e8dab066e3a8c3168853109e34dc61387990112119c0ce8dd49d473a9c7514ead90ba33c267ac03f19e93a9e7548dab10ba1d2c3c58d9110a23ab41ef8c270e5a005c6a64ea39d5221746d58ea71d463ac63cc846110a13a8e52c8ea29d5318d46114ea790ba3ad46c8875b0e961ccc6d58cf110021b3438487c9109e214431a86371d7e3ac42328eab1d4e3aa275fcd5b1d7b00b401885909d4f3a9c1fe8ebb96323ae658b85a316393aa658f83fd06263aa275bc49d0a113ad642e8dab1d5a1e5c3cc878b14b2022431b88531d6706742cd4eb194b20222756c85d1d5a2002757c7df0fca1d842b84ead90ba36ac428884f0c6a18dc36686fd0e061c243ea8ead08ca022401e80410b393ab61fd846905b61f8c399882d0e963a642c78ea91d570c4c1888afe9d532dcc753ce9f15b60e7474e8b471bae2cd23eac7d50ae214ac4174dab90ba36aa751c089184e3a8a752c4671d4718dc4294e9d83da3a746fe4ea194c202226eacdd50b413a7e3288b7c912f26ec44b4e9d99120cf274dc4990a11334e3548cd30cf53a66016817319c53a5e01680310b253a56433884e931f26ec4c74e9386260cf2748c859109d3a3e405881a9d1b084c3564e8b8ad21ccc744c2fb0f8d3a1e367867a9d031d2454c4977936612944bb867a9a2b026c04c87891a2925364d9894c9b870fbc3fc4c418f36213a5fcc6e510362ef433e48b5936625da43ec9b311691c8e73d89d489d3043c27486031bd913a66208a79154a13a42ef859b01d621f453a8dc30e4629f440784391cfd1c8e2ef810f14f213a42cd80eb0b32278c5148bf9093a17741f587231552202c73cc4451cfd370e0878c4109d2166c74089e3145239e407b8dc29cf3166c03b89e3145201ec02f8105015a16442cd801b0ff239e432f84c09d0b0f14403487d821e3a045468c67154213a42cd8c4100f201dc514807b00be38f453681051aaa02cc7428aa90ff239e42ee872110ae213c43e84689d0b166c0598a7900f6017c7438437089e3a1453e4e878b3602cc0758aa514f220e403c807700f6017c23881ad072a3a1453e84030632120466f83689d0b22141fc87f91d071c9c2ee4e8180b6017c30b4e7f862235941c58e7c9883319c55084e900b6017c30b859b0b3204046204e058e06201a620ce0500b6278c514807b188239fa716c80b0e6a341c716881a9cff1364690849f0b22398c0704937936624da73ec9c511fe0da2481c923120539ee60b86a89cf3006c0598d949cef1c9c1fc472389d21c8c4294e7580ee016c738c0b7028931c64f18a2918e139b600d84d5020a1682731c3230ff12f0e32887351785398619587f89c631dd43954c4193c628a426a8c409aef278c5148d770ff1370e6e187f8821f016c02f8611021e394a705cc85107937e673188409bab136400d801d1b9f127c677c3350ff130562118468821f) (ReplayFast.packedGroup 6 0x2fba7d5cad50b5e2b3a7d4c19b028d3e9e5b785e516c13e965bd86eb15c53e8e3b580691f4312f434e4f9f85c60b9c0ed4f9d846a1b2a7cdc28f1e421caa7cccf210e513e5e04385571f2b1cc450f82909f27203c5914f918ab6155c2514f8f808200f42ce4f8d8aa213627c5c1ad0c993e264068b589f0f2d9c2f28b589eff3dfc7c2c43f10813e0e7bd8b0c9f03066c0a24f7f9a7e2bfa7aacf55170d3df65838aaf0b622c027bdc44f10813de658e8f77962e3dd62d88ab09ee72b1c5b78f718b622cfa6bccb7b15c62e146bc8b149edf157c31c8083033e1ec435b859c9edb19b47b5c3270ff13da63e687d30e513d9e407880b16553d9633587f89ec33d847b1cf630b5e16d455c4f63966216cc5594f6196d62b0c2d88b3a9ebf199c3614f5d864e1fe40e783549eb70d5c1ae8327041500ae04a802a9eb300ac0914f579eae2b2c1ca8aaa9eaf0ea41c98aae9eab1cd45b94f5396c63d462d98aba9e9f2d8c2f28b549e9b00740eb85070e613c96335866d003d278676589e11e4a206a7a5cf490c2a16327a4c59102ea16327a3c10107013c9640e840915de17945764ecb901a203c58d4e9d85561caa6a4c499096e2992520c019065229026a2c409101e1cd45288d091039348619a803d007e0e12683c065028929a6020803f0d9529963948a1f0ee5298634e89f7839627da52ec6f10ff9296655683bb15c9295632f872b0d32075c4fb4a5183da3172526c5310a661652524c6cf15b1291658483bb1575290606b8a3d86b20d5c15c820a9473141427e85cb146b13042c649e193c22c6c406881a94630c4c1ce8a2d83da0cf2514c439072611fa513c5050945287e39482b10e6127ee0d683a9090d27de156820893e70c6421c8393043a0d9c4f3ccdf08fd278e5db865f097a141c39449e1963a179458d49dd83d6314a4b4c64d12d21f1a4e7c6d51d39270e3338d48937b199c6a249bb8d9e341a00fca17003d26ce4ff89bc935727cc4dd49a9943e26ca4d3ca071355269650d89a89347288c4d34991942626924c4c9fb134525c64f7899092db279c4c44961941e25c24acca0b12d925564f5896092a727dc4ac494b9406255248ac9e312a502264f0894a8043008448a403b85ae3482015c02b007501260158048809700ac0254023811a00cc0114017802e022200ac0150111004e0098088803f297400f49bd948a007a4ddca39003d26ce532801e9357293400f49a994c2007a4d3ca69003d269652c801e9347290400f4991946a007a4c4ca2d003d25c652a801e92db294400f49619462007a4acca3d003d2556524801e92a728a400f494b944e007a03fc07f003d01f603e801e8083010400f403f807e007a48ac9dd003d0206040801e807b00f400f4059922a0162005c915001501d64b0807490ef258443b48ab92c222aa32dc9910cb522464c8889090f3264443c4873932221ca476c99111d921c64d58870918f26ac46348b1935622c2453c9ab114d22264d58888929326f44c4493b937a24ea46fc9bd11bd22964de88a491bb26ec46e48cb9376232a456c9bb1159227e4d9889e9283270c4d2451f9386147a0e3c9c3038d24964e189549213270c484489d939e2272491c9cf12a52436491890c892b25b424a48c392da25623fac9a90fe9227e4d387f4913b268c3fa465b92e2196a2bfc9490afd22564a5857e8a3f250428f4495924a12520e3c8c3038d01d644f80749123227403a4059912a0162447c88f00b121e64488058801721e4005487790ee002a439c873001521c6438800a9c5b1b3c7164c49871e31226ebc6ed1bad2fe639a8bf899a719446694e478cce391a6a4c0171a91351600b8d44978f00dc5e34bc38db22f0a736c0171cd921a601388689d4719447514ec18cbe3c92421c813108537f60208ec09aab0cb47654cc9864a33226a7c6d51bf9310e3348d4e987f010462140f1806a03c25e8c665187d0bf604882fc835f023c0d740cb804a032a2b5c81317a107c601381f083e7009c0f94225806e0892111c0370445133e01c84ce896b00a425a44b3805212ca023c0930ad5008e01180468adb024c2b640c9804a03226a5c80b1799350e405883e9a4302647a3452d813614b268ac6f71a2930f60208d20806300c46a545738062350a2b8c03d1aa9136604d85728987010426c404d8062130a01dc03b0099038604d8570805b00b407040e5805a0392071c02d01c5039e01680e6860f0264183430b81320c2a186c099061906ce04b81b2809300ec024404b8076012a25fc0411879041601e8104848300fc120423b807e08ea184c031097d03a601680e884230264184402f805e08420d8c097036108fe01f823e848700fc121423d807e08f2262c0310989130601884c0898f00c4263420f805e083a105c02f04150836017820c841300bc1044ef9805a3be274dc5231d3510c6018843090d3194432b8659001607cc43489bb11893d1e15583089e8b0cac7684f43835a0e7c2404f4182ee185c79fc06708693cf6281872e9e7718ac2e94f3989ae1b2a79bce29107d154e3ef85530fcd0d8e1b18b489e6b136c3df4f338a0619943ce87289e631c044034f2f892e1b1a796c55f0aba1682795c71f0bb53ca619e88f5936623d2793c2030d313c963a987290a461a5a791c19b07e53c863a6874f00d13c5e5eb8830989b)) (q (ReplayFast.packedGroup 6 0xabc1718611052214bc0e5869ca083275472b90410c3a413c5aa88010d9a1be43818b5716b62cbc828c777203315a480c504f93a623d45185041a08241365a0904b8b462cba824c5770af221aa820cccb13b2220c4e889251212274c47a8313087e0ff41ce8f4307aa3a4c19f848107a611fc63481270256077c0f4808f05f60bc413d88e511c222ac44980cb0bc615d42e0889f092621c45278a5714b61c0c8074ee18b462aca6fccee115690936568824d0b4a2b7a126cad315a217842ba824c94b3169c5554a458b462b3a126c61d145e27a4189843f07fa21044e989d113b223fc44f8909124a220c1ea83d30b823d0c0958129038a124c555886d115e2014078838907760da456542179fae093410b8b6d15aa2d4c5b18aef148a382c5b54a4586262b545b783cf100a0e245b3843f14620ff466588f119d2241c641891907aa0f4c41f8ec30b7e09e43ba874b113a193c39548d78c32235a10bc24d1fae085c5228ac915e22bec576861d087e21044e989d513b223fc72b888314b22be43758df894b3201440083890d9a41040d68a591f7a08745798cf115d22bdc17d8a2907f620c43998d84a08320141c48a75090a120417d83fb1d7e2bda81bc57d10e137e621f83ab1bf1291610b824d1fae0c4c8208a45074a382c5aa861d087e0ff442089d313b223d466d8883067a40dc3fe4e0b874a1bac70550458e8a01644c64a459fae41145aa8b770c3a3e1440289d313b20e2447a88ff110610fc1fe8f4308fe3a4c5229047848e3ef2822cfd719960c4c30c861d16ba20142cd838901d610fc51883fd11e233a45ec891906d23d0c58283bb156d410e2d88ac4a0830c4c10b824d0b023f5c56b8ad30c3a10fc1fe884113a627444ec88f511fe336c484888307aa0f4c7a181270256410456f8fc70ffa1ba4567504195560ff4189880507120eec23f8e93067e2b2c14f8f0103ce3fd2811ca9314a62fba810c1ed12e9406e37a8b32842f09347eb821716c1261e2d88ac6842f2bf41898b9915c62aa45338a2116f60f3c80d8b97100a28c41fe88f711e233a45fe8c171232137417d8b9319e22e1410b8b3e89bb27ec5148ac707762c5210bc8050712200436681ed0d4219444e7870f113a19fc399851b0f6a3afc2be857b105e05dc216829709ba1d143568987042e21aa4bacce519d219fc4ba8340a0372dec5718fa5074a382e3fe89af19d228c2126c24d1c152a268108698940703f42cd424d849a408c30e8a031512406c5af503f8af6250281ec21b042e2f12126c24d2047288c5549023173140ee1fe833ea04307746b3424d849a382e5b68a07204120de70587fc849b20dc1269031972a40ae2d78b3c849b09344f78a7520262bd2126cfd7049a3e144e98cdb20623eac36f902aa0730e843fe503194362a848098b88a05f3f1c3fe424d9fae40c421f83fd1082274c4ec88f519b6220c814865d205e0e846b387fd08fe09347d5502f87fa2b7c817839d0eb63a4c0ee8698a0530ff45c08ad920520e846b39037849a11fa81ac69b0d2e0aec10450339aa20382818cfd70d9a10fc1fe884113a6276466d888320521bdc815902f95be40145c7502d85f611fa815c7fd074a3eaa814cb8115b20e943fe502781fa0e02812c405201307a419e48379fae200440287030df220dc5af8b6d15f62b845cc8b91170618748048777162620f41dd89d9158a220c1fe901d85f627ea41bcebd106e40745549023a0262e3280ed01d0c3a4086546901316cd4076544901b96b2404e3a890131d6a20ba41bc8010df21c0c3668fd7106e2bf45648aef15ee2bcc5748f850eee15a44ea8e5720330bec3e2483790021c0c4028fd7106e2dbc80c900b1f0920de40086f90e06201441b8ae317262e1459f85b1158e0eec6d6cfdb162920de189880510023af47eb8f8513a623d441b8dad1d6a404c80e901aa03f15f42bd81291789407656d8b37201216c458683bb157d406e37c8b7ca0330e241e7901787fa3b0a80acb870ad22cda809c7670cbe20c415c82af0d3a1cac39784bb0ab2353241bc805071220042c7858d01761a3c19f83fb106d404632f87510e5220bc4188c2d201936061c48313079e0eec5828fc3087e0ff44e989d911ea23fc4418d811d25403e32f8751105e20c434b852f201b05dc308500b91062762804cf7b089e0e3410e8de11f79401e3818698a00b0bec1ce847ea007274c4e889d911ea24244419001867e0f547a1848102a202840be8fff825e032c45388ba9ffb113c1b44ffb8cba1be43614ff985f636127fbc2f11feb032c63988a29fe712ec2514ff18cba1a5a7f7c54f01c13fb6229845117dd3fae3fb83809fd3032c43988a89fcf1bf44014fe5877620127f1c12b17bd3f86453888e9fbf029c2e44fdd9512005c009801512953f6e1fe893985f627ca493c4b51272249a7ecc313128124f649e84f09faf204c40a8b609fab22c444d4fd3865a08f27e8cf7b1f9f25044e84fcd801624ca7e5c6511281331610e8cc4999710fc6658a309f9322e45e04fc787560e845644fc59f8a0e6c1d28ae49f8b2b241c88aca9f873f047bf4a3187fa28c27e0c81310222c6a7dfc8131efd3ef618c83669f770a043964fb98b22125c2ce4fb796d617945ae4fb58c6a18dc00b4fb39f1e127c2ce4fb18872100c23f4faf851e3b527d6c5670aca) (ReplayFast.packedGroup 6 0xd8c2778313079e3b1484a86191076426c62f890b1236018441983fb07aa04942eb4a0b8c861202030ca0b0e661dd418983cf0c0e18241fe847f139e0bec5078a1700c2300a507ca0f19c5426e1e78ec50eea0c4c418882f07f63abc3048e93085a23c467482b5120e24641ea812521361dd4030cf4308fe0bec030509b8fc603842a685dca12b10142778c5f13a63e12509c4af0d0113be27781ed079e3e1430c8ec50c46282c5094ec580b60174274842d1065282e50590950ece300c762509594163b14304909c94270f3c418882f1d5e18242168831056a20bc30484e907f620ec30c81ed0eea0f3c84a8ce912323d0c23f8a1305f6426c030509590620ad4417860909d20fec0f481df03da1dd418985b9079e41ec19f80c1018a284c84d806105f61dfc23f891912120f5463d83d280c3018484a8ac0a1371c0c3ef4a1380c2425455d44ef89de114c50944ef8b7213ba1b1c3631c96274c62fc8f517c90d8e725840521361884311843f13a623d483d81ed0b72317c4ec888307fa120423f808f05f60d8c527875b14b5317e4e988f520f6274448481e903be0c4c2dc883107f60cfc1ea83d3018204bc45e8c5f13b2220c23f82f104f5426e41e89d91106426c229851ea13b2f5c5b94a1393b2220c28f4a0b94161d44509509b8b72101441e84ef93a6274448489d9110613ba507ccf1141d13be47a907b062610fc1fe847f1d260cfc1ea83d305e20bd40ef80c118f5101623c8a7113d6101430c8ec5180618243038313079e13bc3ba883b07fa42545559099818a3d0c84bcceb067d42562cd859901f603dc0a285dd0aaa12742848f8f11db2f5c2f8c66d050a1caa277c9eb14e216e453789e9145e101431186191d8a300c14b843f09de20fa202c43f108211e44ec888313a224244e988f507fa10fc51789e914de16e4749851f080a13ba28fc3fd034e1202202c40506260a6421f83d289df274c47a907b13b2220c4e88909062610fc1fe836308fe0f541e98e93067e01cc05081b9025e22ec45e88c710e223b443c81f309560bf42f884ef0e6e159c28f507b8626101c7e4c0c7067d0d8e4ec888313a224244e988f5062610fc1fe83d507a60cfc23f80a1025e0b0c7e4424d842e0f3c1268813155241ec5cc424d842e0d8c1269030a127005c009803ea1230cfc0a983d4a11f22e446f827b07b2028409750038cba1d24801508d8cbe1d5434e50798cba400e37b8698849b0f3c1268a2315522b8c5a88b970c060e94419882f1d8a0fec15e88a116f61d4483c842c849b09348018b4ca1171cdc2b387bea0072b441d28a431506400c311862120aa26bc4dc8ce91212220c0a8c313087e0ff40a848a183da1bac4508e92a11305cc2c7508783da1a02842c9d3210323d482bc33f20a302ec2c74363842e16e41b18ae117320e7482886191002166c075900121022de438186f91722415c5c15081900a0e74189843f14620ff44788ce917b224641b48f4316260eec562505195c242045bc90511f09420e5c88777170541464ea8e5720a140064ec888313a224244e988f5062610fc1fe9000a0a3200436687030df22e4459e9051170542066658ae0a0fb16c459e4363879e0d8c554907b9d8e2d421b1c3130b72093454289ff15a22a0c52190030c32188c3108ec50c0e300c23c8363168a1d9c21f83fd20f641f441f891b123223d4484833f07aa0f4c050815320ff0b3c44c507b87fa0c4c4e989d113b223d4484888302a30cfc1ea847f1e861204050815105e2032c453889a86c72a144ff90030c323b1460186090c0e0d8c48d89d320f641f641883fb056a10fc23f883f05f61dd45a587e31fde1662762c8331d8a20ba1b1c1ed13fe2a1447a8e9307f60d8a83dcbd71691400e18985b9087e0ff41ce900310813ffe0508ffe849b0f3c3018833049a20ba83cc16902e6176c2c990778aae3a6a763c603106620bc15e8e971d8e41d40b98069185a176c0578f80a0eb180c2c7424d857a163c0b9842c842f085c126907395de2bac80bc5a315d1093610b824d202e2eea838cc95137241be3fe86f5166141b63c486c2a02f085c1268b4316a615d456a8fd7202e2d8c7ed9069a0d22ae27edc801100a1be438183bb16ca2da47ed8b06a0d724344ec501795aa11e418983cf146223c4674889d123219445b28cf1202d41a62d58b30a0cf1be4381905f96ca1ddc5b4424d842e3f5c1268b5116c2417c2d28b96a0cb1d445c6505f96a215d4571905f16f636b4831c5a7158d36b640088050df21c0c1dd8b851b5a2e4a82fc3130b4e2b1c400880507120eec58a843914620ff44788ce9113a2464328847f20232e1417d86fd1725093610b8fd7049a404482f861d0b4a2d02830c3a5204b0c4c812505f8b4a09341d2905520bb26b46418f84a0ab1ff437a8b2ca09f0cbc3fc50119fae40445af8b950c3a3e1430e89d91106332c5bc8801100a1c0c1c4843f07fa11fc17d8b90a0233f5c808904f0c3a2d045ae905520b22d5282dc5a7156d416640086f90e062d5c5ad90578eee392a82ac61d0c320c4c2d38ab7100a166c1c483bb01d62c1421f8369194a28c2829cc890681413e7eb8f84a08316742cd84d509a218e4041823ca023274449289d306260f3c8208b4d16ba15d42f0861d113e170432784ed19962ddc5c490110ea220c4417872f02ee)))) (q (q (q (ReplayFast.packedGroup 6 0x435c6c08804a1eb16bc59750958bca187471b889981e621022c3c89915c60e742c38899154e28845b785b90626018420483cf1ece4254848906f172e43d44788c9517b2241c4e583d507a638dc40e829d0bea21e445e90f706d22c547f29080a1ef0614053812ea1eb2d448378b97079e3d9c848831308120cfc87989c5137e23fc48383d51ee2028456380cb1fca228c58a88b706d2061409750f388120c4c878c33f017643be71b90ed8bbe163a84ac899212a2dba86fc36b162942568379095172d435610e86aea12b4254840cf71158d41c632886d50cfd41be2d78b3e98df0b3413d48998b0e16e41e780611ece435456a843f073a196e5458a0514960c4c204865b16d631bc4e289bf11ea241c641833f07aa20fc4208cd102a6028485e8189113131be18984091c6e207428e8c6f0bfa055c0b083d512bf0cfc47a890a8cb72d0c5458a050626102432d895f137e241c64183d5031221024afc313081238dc40e85df0a3a31bc84085fd1216055c1ea45fd8bfa21e44ae465b8cb6256e4e28cdb20dd196e5a1840911422a2c50283131c6e20742ef90811216196c0b09071067d196e28e8313081217f44ad895f12ba22dc02c9025053a23c464a83d9137204bc3fe8005000e02ac36f865b113943562c385b900c20f3c7b3843f21aa437c1c48fc721c143ae00a8954a1c3201456f50df93d229bc18984092122437c42089d313a223d465689091d260cfc71b83d507a60a640dc80a10bea224c43c88e5117a438409750dfa12228bc53783130812188c31090df138a26fc47a890719060cfc1ea83d3107e028483f50d5879e3d9c1ce90d4a1d300544d250e39622432c56150d5a1aa16e418984092122438c842c313081238dc2ef90df210a2102872c89321c9439e47e890907a9424618984092121439685888e521c1438e4e289bf11ea241c6418e93204a0cfc1ea83d3107e21040ef80a1059e188c63d50e180e209ea86fc63b1c6d43561ce83130812435458190dd21233c6c4e289bf11ea241c84850dd950627f42dc83130812437442089d313a223d447f8cad12120da471b83d5030a17d485850dd94862a0c4fe85b90626435c86dccad213543565218a8313fa16e418990011082435486c8f0f9e36342478750d98c42188c189840921ae27144df88f5120e320c19f83d507a620fc05e907ea1af18843118313081238dc40e85f518de2fb44498bc11316435c41f89d313a223d448490b107a9435e1898409059e1dfc1e98743121623d45284c6f862631ba7f0cfe1019543561af85b9218e18648008840a1a706e414c827aa1a302ec1a150cf8cbe1a72866c0fd070216741c2832d065e163424b803ea197186450150c989fa0382863cb0314062ad2862c53f0c99423e8478bc0a187163c5a650c1953e16bc53f50bf820e3d8285cce93204a42d60ef8bdea16712ec2c650b18626409419f8879014222f4097458780c2161c5b78ae3073a17cc71b89c511ea0c4c20485a5067e29445cb80c516f636b66d68ac68b0f01841e78f67087e42cc56a90b521620e741898409217221044e989d111ea32b419f85871c6d42e6189840903120f544858fdb91ea0cfc5288fdaa16342d456a85b921720e745458a050626102485e90b1107d42f618984090efe1e0c1678b6916ce2d941e986650dfa242c48688f513963a4c528881d03ba38ec5b150b995aa2a2c5028a4b0b720e7485c50bb862627144df88f5113e241c1ea83d3038a09ec02a81e9025e03041a150b98626102485b8cd12163274c4e888f5195a242483d90251c6e0f542fc90b1116e222a85bc3130812224444b88bd216e38dc40e85f90bf6222c637d025053a31bc47850b7862627144df88f5120e42c41ea50b595aa0c4c2048b6b074a22845b190b5135e26b46568909190620741e9883f0e6609e43ba909f0e562d9a85acb6b20de2b52859c313081217cc71b89bf120e320c1ea83d3107e210431185a3159e27142dc8409073a0b3c47a90b2818f031c1a150b39d26409443ad0b103be21d2858c31320f60cfc060812e842f19446eb4061879e085c0308a7515f642c47638aeaa163405c57750af95ee1ddc57950ad906620c43b38c02849b1954329886c80c3085c1e7806116da2a341268ec7168509365b78ad51516292c18985b907fa0e74126896314620cfc7edcb63018a3f6c55c50ab8ea22d9a84fc65f16cd258e1fe843f10260c4c478890719060f541e9883f10820624167854b0c5321ec4b18628849b2ee45b54061849a01845cc909f2153169c56250a78aee15e443650a58cbe1a62851c65d1ff6135460a50a183a20a4284fcae1073a204c57083130b4a2e5421f83fd213a28c45bc8fe510022c4c38186f9172224e45c1509d91e233a464188410c32166c84d80fd1625426e47e89d106d2235c420501191aa0942030c24d042e0184409906310262b8c2d28b97073a3f947ea901080c30184571839d0626426c84e8ac721330ff484c509da1362b8c2d28b9720230ff41898dad1fca20045bd8805162a28c44788ce917b224641b384dd043a404284dc5a5172e169c56390959fca3f5621c8b149d8b0cb419789a29cbf08dc26b909280c3018462fc5a5141d285e046809104b1283e2d18b3a89df0da478a8fd501e110161fd883280c310141ce806086c7397c53c4061880a) (ReplayFast.packedGroup 6 0x5444768b5f0c3a10fc1fe839d1082274c4e889d911ea24244418e93067e40941e983d5225611fc0ef812702563fda476c58111da3a5c4e989d113b223d4441907ca13b10fc802c3fd200941f64848813062610fc1fe839d090211fc19f8e9307aa0f4c81281ab05e202848984e9791da0184039885f10260c4c6c9843f07fa0e7417d884108fe186430e891b156e166c47f8a0301d60da45824d939026364c5ad48ed80c201cc4768d6d93b2220c89548ed8746217c21f88130626210441f8cd10c3a188c5238a8716b60ff4895910b0efe246c44888f5117a35b419f80bd025d05462c085b9087e23b487f81509737068c6e541519546298c2c088130626210466886190c46166c075907d158a280c589838d06d2426c84e8bd91212245c0a848ed887e16e42c0881311da43fc41f48ed8b72160440983cf0eea43fc3018e97108218642e985d70b1e163429184992202036c0688b9b028a0174042807d11da3a6a88acf810bb5415688a85d298bf2d3462f8b6a97771d2434b4a89914e032a039c06100e6205c43040739776274c47a8cdb00e62db456a8b6b074a1ff436686eb0dbe1bc45b18b6515122da2814c69d17b727dc3974073977601cc5ed8f1d941e2d325edc9d319b63c741d285a520a901ce5dd8bdb20522b7c5ae90bf073a204c54f8a5f0b02276444189d11212274c47a8313204a10fc1fe851f02a20f541e98e93067e01cc093812b2263077c7fa512f89922ed2896c6f70cba1d6c34c511b8bce446a895c43f22530ff47a15029a05640a47d551278ab618e2892c8ab11dd40a65dd89d319b60e943fe85af0d9a1bac36f89d319b6276444188f500c22194892843f205144965998a898cba1d6c5444bdb8b7216045dd8bdb15be43fe409839d20012f6e7d585b90b02204c1d2900097770c4c5dd8ad516d60e947c28619217e2ae45018b0721fe166c59880eb0dea0da45ed87fca2470cb4890c66d0ff1447e2eb91010b1d44761968c249af70fec6bd4f8590263e1288dc1270b852eee4098bbb1f0944660cd80b8a22f44042ed51158336176a889c19f0b39444644888c0a21f29ac5018a76a21b280c51b510584660dfa880c167015e00b25ddc58710260c4c1e786190c3a440456f8b9516ba180c2eb8125220a2eec885c31307fa3d0c1ea9109921224625ddc61d16ba1864871838d1776441e674909aa20b186430e8b5d0c06175c22790e31622041c2cd858f0202059c01651018b0e16bc8808b3ca2071b7c10e87fd17b63ef2880c5af0c3a3eac30c8813074a44043fe86f1087e2cbc18983cf0c062eec74b85d70ba616342c788f1024a148c0b3890707aa2e6c1fd805d106a338c59c51018c320c4c1e789af19d22cbc5ddc6031d2e16342c785d70ba602ec0b380af028a1264291833f010a01dc1fd850917ae20d2203c313080d161e2c38bbaa1ff113c87dca03160d41fe189833f07aa0f4c060818920fd43e62d28b5c9e1b1d4441a4407880e3c3287bc51d17d943ce3a8869c9adb0c4c2038d6ca1330c4c84c4f1d8b4a2b422c3cc5f1e3911e613c872a80c30f3c0308f670b0e2bf4577847915da179487990fb13a143ce5778d9315d911e62c38061079e3d9c57e8aef0b7243cc23c89d313a2276447f8cad121243ec87c8ae50bee17d487b50fd8816207414e83d2a1ef113c18c8a7313da200440290fd0712222c2018369116e43dc76650f991063f9487c8aaca1fb102c40e87410e7a2bc43818af6a1f732b465f44798b0e01841e78f6715fa43cc57784790c763e1223ccaef08f22ab465f89cb110643e24eec74113b943e6402838912b53ff618c8ffc92b710fc83344799fca2b942278f7b0ad618644ad8cad08f236b2879c58721c32be486bcaef0b5e2ba25eec6df043a2f743fe495b903e206c205840d12b5432629080e0a0cf100c820c1ad090136b65018ae514ab0c6484d4a1b94ea004c00b801512e1256e57786210c461ccc5398a3313da1dd44ad8bc117da1cfc39d8af115ee2bd4381865f14aa1fe24adc7750f061dfc5798af515ee199437e87290fba3144864458780c2161c4ad8ae3073a2b8c2048fa71c6e272c44189c511ea2dbc5288b7b20de2e5c6d689fb05f633cc5c9495b8b0e0f3c0308f6712b60e2450d8ad515a6425421b844f159643844f58389074e27845554a1b92b6161c030838d074a0e8c50d904120cd427e6568e36a0830f3c7b3909520822d72833cb0716d641667f28ab89437256c1c48805143541065828fdb9fca2ada50dc95b07120e341d283a30b0e10dc1e78a1b16222b0c4f0c0fd070a0e04196832f208234824cec5f31339256e2c38061079e3d9c4ad8ad515a610fc84a495b8b0e0c4c0308409079e3d9c4f08b53087e256c4788c95120e320c4e583d5108216ec71b495b887e256c7ed8b43062610241e78f67067e294405d8b6321de26fc641883f20ce20027edcb53062610242f48e371fb627124adcb53062610241e78f6716d62eec4ad8e3721e623c44838c8307aa16ec4204d81a13e1a624f0c587079e01847b3843f212242545008a47150e43d45ae89e111e2325464189cb21ae21024f0d095150e291c5009091062610241e78e93204a29440ef8b551b022adc86c884113a232b448489e11c6e0f541e9851d21c9360684a8d81137e320c82c4d81a12a2a1c5238a012122)) (q (ReplayFast.packedGroup 6 0x2fc571885f17260bec1ce83fd06260cfc74980bb0c8227a448d88ff126e258c30c8ae30b2212942cc859b167e132407586f309d63dcc1258a0321bd02fe571885f17260bec1ce83fd017e2dec0f68a310dce23dc6748cbd1232096451489fb090e13740218b1517362b1a4b4c6030b1902fe05f896396a2247e2d18b3e817f2b8c42f8b9305f60e741fe80bf19d2246451489fb090e137458a8ac7034600ac6e540bf95c6217c5c982fb073a0ff45538a6714420c4c19f8e930176077c83a8fd716c2163c2ef882713d2246448b891f121224944b589630356049c05f911b0c9a0f542bd8565087610f45e24963873a0ff474981df06260cfc2c08aa714ce28844b1896893d32b8c55489fb090e137456381a31eb125a61ce83fd1d26077c0ee8313067e0bec491889d0b861704327812b09261a6485c88730d9a159c28988a912d225be0d680ca92c716045338a210afa15ec43988a9167e16c4065495f910625ba446d06f172d196e05d85928c7f027c078410d80e604345cb415183ba306a086c073018f41bc5b74073862601844098073018e292c5028a8b15aa05445b6840912be10fc1ce810d168618fc4208cd1107e42f4446865b138a26fc4e588f5120e220c83d83d50902062488881ae8cb7204c545839d0812292c71b881d0bd21ccc4b18a3118ba2d8c0ee87031b0118fe1ce84090626274c4e889d911ea32b4484888320f638dc1ea84810bd217e40be90b0821b0e7421f840910260c4c2c089e90c32196c2cd863f01d638dc73f89c513962c1c47a888314060cfc240810d157127a61ce843f0812204c189908f1081257e063806100e60544431488d88120c4c1d1913311e2325448389cb07aa38dc0c485e9216d21be0e2827a8c7f0c4c2ef85bb0b1e0f5405d895e859f23d419f415195aa2a2c525881306260f3c42f843f07fa0e74761891b1232245c47a89091906409474983d507a62104668883f03be0624167886e818f031c52280c702a2102440b807310260c4c03083cf087e4254569888d15ba10bc4f488410c32166c07589eb1556432c565838b06d239fc5ec863f122e12024f5c107073e419c88f89190bbe427a4f4cad30b0227ac538840910260c4c4e989d1200223d4656890907120e7c71b881d07aa0f4c55585df0e66049413c858f0b1a201c05d80db0fb60d0c0ee82bf00d2148c2ed488d9026425451789e914de0c4c787884119a220fc30c86230efe1ddc2cc859b11362b6c56c84d501d6233c33287f9016a25540da832d044a2b2c1b7888d1fff32b447e4f0f93d229bc204831313a6274447a8cad121238dc78d881d07aa0f4c87e85df0bea1cd444788791126231c45e88e51e1e04bc00280a103e60d0a787c07104f6163c0dc90d0818f0544204881306263ffc21f90951e1e42442f98e37138a26fc4e588ff120e320c44183d51082334441f81890c3242ec06380911452443a848cf0f102642545a0839d2002424442090dd0c32431a85dc035006e28ac1b7910c818f0c4c4df890707a60b3c1ea89c511ea442c03a88911782239445e90bb0af2429c09781df018d4366184869c9e1f204c84a8409062643944208f0f0be644cc684cd091c6d3c3e1d190ff10260c4c787909513fa290c86c50e5874643fc1898f0f0812274c4e888f5195a24248858c5d204a38dc1ea83d303be17d487251338746358a898cd09067d43fe2d38a82a10b290c2d18a3e9fff054420488130626160487f861d0c4610fc898839d212242144e289bf11ea241c19f8fff07a944c640983a3210a0e8c4e5888320cd43fe2c08813087e425487f88408e471e0426687231a25442e0128027068543c62d88a3ea147179471b4fad81263eb284cc98b0e85423e4e989d111ea32b4878507f817643b27fbc6f9100d21d62d88b3882a3054443a8a45948a2b427fac39f2131278608f812111db05b40d8487582a22b841e788750c32187456986030b36175c2c781970166440406d814490eb16040a8807315c210fc4f58813079e21044e989d113b223d4441912b155621d456988ed15960eec50189e101fa167471a912691db0c4c40983fd087e24241ea812b024e0f4c1c58de51d260cfc16581bf05323fd243ac9d9110644ac555831310260ff421f89d112120f5409285810b72180c80085db0bae163c2c6838b0932155c0688e9b1596448c4aa415180e601840a8887511da2d3a6c9c3bb100d23b62d18b3c90eb204c189885f10ea23b421f83fd073a0bec23f891b1232245c47a890919060cfc749902507aa210441f8cd102a6077c0c4861d0efe291c543908e91db204c1898b4b16b6364c30e85750bc210fc1fe89d119962504484892516ea193c1e985c104f22e1c27687510e5d21d62dc88ed1fee274c4e889d91212220c84e8874925f24bc267487591ea204c1898b4b087e0ff41ce851f08fe3a4c1ea83d3204a0bc443a4ff78b72204c1898ff71f0a188c21f83fd073a0bec41f847f0efe246c48c88f51212409419f8e9307aa0f4c050815303be31ea7fbc5b910260c4c5a58a5b15362b0421f83fd073a210441f8cd10c32280c587909b19d2242483d907e91db0e8c4768d6d0746204c21f883f0eea1ddc7fb88f507fa42645188e93168e2d140ee907d8df2428a7fbc91b22553a5e39488270ba523b65a5843f2131054640983130b02) (ReplayFast.packedGroup 6 0x458e3aa875300d1458606e8356a2bf10a4215806898af20c441784290856315a4f2c831105e1a640bb89e4a2bb1094213915c8feb240c3fa515d9d6a01a4298882ea2b73b1c3018833105e1094213853100d1455e15c9156a2b304ec2ed515782d210d28aac3f3055e0fe28a9c3110826273a8a8c403127131fe3df8c7f0ff9453e70e83f705c23c7a8a6c2050d31452e17d86f10f894526209839d03da41b28a2c7f901620cc40204e7d888a0c4473e8d4aa27b3b3c49bcce51331011e0238937128941b645a88f51e6b19f4716c7f10679334e22f83f0932b2f9c40a8b1c928f08143aa875306aa0d640b98068925f203c494cbe71639161654680150026269a272c66520d9138620c8741103912ce32a83151281063640587350ca21b3c3bb8995107a06343548cd31c5a25fc6ed80290a323394656899b18a6207478787bf02c60a9402c853f0c7a251c2728046831b1ddc4058995107a1b3c328873509c2151c0c6899b133222d4656867b1036122c4978519125216142594933876a0dfa0c6c80b0eee265441e854709c200e441f9145031a1b3c32887351e1e1efc44b887b128624cc79a867b17fa271c40d85150c7a011a79ac5470916133a4cac7770d9e1944405873513a627444ea88b51bb632b472b8c530cf631dc68089951036207478782a5036e14640b188931192352c0f844e18eee1b3c328880b0e6a138441e89d313aa22d472b8f350cf513863bb880b22921ddc3678735227a13843df513d80721ddc367865110161cd44cd8999132e22d46568c8318a619ec63b881b103a20fc15284ad02c645145f6913ca2931b3c32887351e1e266c4cc88b5195a19ec5e1881b094a2a0c8a3c5df0b1945163bb86cf0e6a0b441638d0112fa1f028a1c6350f4a215a8a0c197020944fe3338669132144f62a3818d178144ee1b482d106d544e611883b904e544de05e8317067d44d6209839f11ea22d41a2833d018602f43f883150cfa19fc39f8741094e2f7a661c58f0b2205dc6614f958fee3e52899c6eb0ff9444600a80170079443e3128d1291430e94450510d8f121b12885c6f50ff9441e2cd859d0ab630f2882c6df0ff943962ae8c3ca1c316d459650df991241c2721c4bd1c8543762ba85c2a197432c56250d1935e1ff2865c5b5167942f686983d2a177307c19f50b9837a07ca648cc91137d38ee0ee8e3aa16f1cd43e350b18e6a1efa84fc5b51671426628e909591264262848c9bf12461702486c90d1395423e09581270195420637a8b389ac70e7c6b1507b857a10b2823d1070681410624b84c0a04b3f3c41f430d873a0c32800c83d0eee2df27acc1ed04a93c3e04980910f893a5e59b85a9169136b640984510efe20fa65ac76519692fde50b81ed151d27be2da8abe8c8726ec5a345d589621cdc843430d902610fc124900b108109261fe902c817f28c45aa4061879e02fc57e8ac915de204c186864300c210fc12486190c3a2bb42ea8cbf139632b44418dcb155a280c4f745d58bbe17cc575858f0b3616342cc80ad223e03ec06d8117028a3b0c2ea8555187927be6d6839315c9092621f840310262bbc564884113a627444ec88b51bb632b44418cbf103a177c2f985e50e662bac5768ae91b962ab42c6858f094a034406d8bf713de3a5c7618af3100e1c0c1248af093df29d44f786cd0dda1b845788af30cba1a6425d84bd12e207f40344bf7955a177c2c780db01a2163453a89ef0eea2bd45db89710cda1cac394828517ed3b0e37e88069d2f0e246f9c6470901372e1d4895a8493194483886ab048e092423f4da18bee103440f4d81865a4412030c061061a205c4314c1b8b622ab25cdc40b13af1cf440e49959a021cd46f98c52880303f41c243ff932a1e12186c0bf15fa204c5778ac900c20f3c57d864310be2bdc21f82fb07fe186430e8aed15d21bcc2b4830d1cb620fa186c85f15ee2bf43ba877715ea2bcc3328e970ff2140c28285b1155a280c235859b016a03ec4b88a1b03ae074c175872b056e0c321ffcac905f610fc4098aef108227544eb89d91cae25ac4418a23155a0ffc1c4839315ca2ba43798569005636143998b9b0c9a120c2ef8da087ff10fc409884113b2220c4ea8e5715920bec5398a3313da11fc242840107fe069c57486f30ad236143e287330eea1dfc3bb877d15ea2bcc5e086650e562fb44fb873715e21be434c4a23875206b424249eb843a3ef24f4c58d12cf12644b1c523098124de4948bed03d63b4a321c0bf21c1043621f9040817f0184039810d017d13ae2578b3e821b2b8c1ce810c89bb168c5b7424b92ce1932086cae308120f3c7b38b6f021a2dec6a281ed14a22e4c47b8c9517fa272c71b881d171a1ccc8408b6f0be62d442ef8a2321da163406884a520e22e143c486650ff22edc39581d714d1043657180c7172e10241e78f6715522dbc5118313021a23c464a8bd9139638dc40e85df1f4e17cc3998b51167e163c2d8858d158e12ec25e80d101b6268c034866303fa1a6437c8b85171a0a143fc872f1d8a140c58a84c3043a3c242ce410d96de258c57180c7172e31742048313067e02ec59f881716de218c38185b121da2b1c71b8807138a272c1dd88ff11062c544f48439208d02fe0398061173204345b780bf15c6217c5c982fb073a0ff41258ce91232190c243424b96de))) (q (q (ReplayFast.packedGroup 6 0xcfa6a4c4bb1a914aee3d8872aa573105c95bc5fb103d4ad62528588a56746cc69f52b1812e025402d8123024202b407352af872e0db262bc2f318ad4ab639e82f90f813f4e1c08fd307094aae109922ca5531a5c34e82690e253a067408a909beb026c04c87911be94a9e37c8802a54b318423852a38efe11546a14d35808a0ea469a4e759b92175c3fc83251ce94a86405883ca53f02dc73a833112294a764078403103914f629e854b0f7d4a6e28285d2a0bb204c82e4bb18df62ec2704ce0908fd4a6617d8486a52f37243fc529586b202b46ea5293893e130a948c2a308fd4a3e39987b9106a0fec23f4263870e098c1c0410f8c06043a946c14307ed49e639a92790cf54a2e8f08480a51318e42cd52878b462a32942c49b09894a0e36c8d86a4ff050c2ed4dc99b9249fa49bc569095e1efc49b867aa4ff2a34274805f24fd37166e292819bba20fa93fca8124ee49f62c6927b8b462a12719c09b013238ca93ccbfd138e206a93bc49b098149d624d92249a2b2a7468a8a98a4e703742c752718cfe1fc41a0526f893a1ca2936c75309721ca42ae84a2a46b1bec91a4ee988463ba24b1cbb712c549ae1c191e70701442621c8319145244241e95269851e1cba930c35906aa05cc9305267864a0d54932c41f084201a2931c3270cc60d641aa86990d3605cc2989261857a01a2603c66d0e320aec6038ed4a4bf0cc419989aaa4bb11843d18856a4b70a341f882e90e5549663808c8aa4af206c40f873b081a222a3a1c6750e854956331869ca4a718bc09f85d6a4a314cc0bb8068a06f15ec81b524f864a4582926c4251061492e419882f084e338a924cbd7085620ca923c8b511ea38b433f52458dfe490e11786c49aff1cfc6bf524194f200540098017135548fe0cf81049417282c31d881e9417272c4418a0aa47b0c9c91dc3291f1d48e641f8cd103060b245e04c939652324c5895237865219941938a6906460c947ca85270932127436186cb0476393491ac6ff0ee548ce01480270d0148c633a8e2ca2d345a42eb522f94da005400b801312d948b6188922b87160d9a914cac915e62b9457b893915cd315e17c8bee801b003462b515b801a456a8aec00d22b9457e006915ea22300348884cb5801a32d28b1c00d22c53c5e0068f16928f00344a349e5801a2792661c00d198545160069144a15b003485650cd801a433272fc00d1cbd424e00690929f4700347d15013801a404a7cdc00d1f353ebe0068fae80ff003403f4f99801a3e6203ec00d00f900f6006803c9a4300346904081801a020201fc00d007d0106006804094d300345344fb3801a3eca75ac00d1d691dae006876a9dab003476a4f21801a3c826eac00d1ba9338e0068ce2980700346014c47801a311a604c00d181101a6006806897d300345f44bd7801a2f5a600c00d1801489e0bb816b07e9454e1c69152a44b14c426052238a46141a8c5c2af231548861768270a43f05a40a2521d855a0a4290bc00d242d486e0b58146a4330e441888eb79d6e1ff290bc7750eee29a44b0521586ae0d6c1df820a9f1f00347c752138cca1b2a908c413104907860f581e117bd483e0f3831506813b961dc8ee49a13342462e520d8cca1e7c8c1520b8f362142904c85b10a1481e40e87e90cf9481620781ef0689480e317859a9227130c2d0445992261162900c2f503d609428ffc3fd0626273a8fec627108147ee0818386a3f3063400f51f7894e194c33f51398e0244e28fac6570cb221c28f9c5d323e3157c39451ef8f4218c442b41838302060c42051ed86fa16828f5c2db042147a642b87cd10a5479e172823ca3cb0bec2098edaa3c711fc40e91e1995a24628eec2d123b9477e0e081b706794776162847ea1e7197c87951db863a15e44a051d9813e2f7a8ebc1410bad4756211835aa3a7169c4b651d18bd2203440f51cf90be33c28e6c5690f8946ae07591aaa013103c80451cb881e0cf414fc29f08fd47262f98e36a38f046c8b2859a99af220c66b51c58be645fa8e1c6ff0d89470614683f8a37f231c0f951bd8a8e1aa2733ce67123146ee4678224a3730a3439851b785d211c28dac28d08c20fe28d9c413088a0c441c589d313b223d447f8883067a0d9c8d8c247235f104c23f51ad85260fda85ac1e921693f262088fc8a357068c08d4d6b871610e46b551a98e120f128d3c80510021c1c1e251a5a26220728d1c23b0d95468622b8369031621028cfc73f210e146440d519d814204b28cdc2df0525275e20c89d6a333115c0778368a32f16bc4c4491190f224428cac89d1359331e10e839b198e29728c9c4370c32215a28fc43d0a3d464640984531e21342e3be8d0aa31f12140ad847ea31b1df4310883ca14f079c853518b87c60a428c4c2f31e2a1f028c3c1ef081e0cf28c2c4551e2a20fa8c1c28d0e55460622283669c97204c725517f901635928bec6eb03da36766ce87fca2f706840cd83f4940f412446281f093ff1b1c3ca823a89b7194c32a886a8023136c354400f87862012006c011001e00344c489ff140d3af62b88085098527fe75e85a313fd45e6209833ea2ef0bec514517583da1b9c17d906d123611fa0c8c123023e06440d851738e961ca28b8c1990bb945be39a801ea2db22744df516b8362063c8b285d6a2d3155c2ed516790b220128b2c1950361) (ReplayFast.packedGroup 6 0x37dc47a89c51fca394c0458aa910b221745528a9d101e2f3a04bce0f14da025c04a81209223072c105441d922210728e7c0dd0b25454e147872a91f32ff447c4f3784520dfa79ac097012a048a6c5c4391b153bf66728ce91e6938ce0458aa90e6a38cc54e4e8d8e6a454a163c481090e0b1c17e4e75877e2012739c31106d5390625785f324f1384e42c88009beb21746fa4e0d8caa06dc33e4df780f201dc03d83230656286c5188a7c9ba71e0c6a182d1126d37161b58ce104a936666ed8e8c9af7006c0164d779bba21126b4ce1b107d2efe3848806946b17cc747408b8116384c7294a2599d20d124c1ca8d00f201dc03d86190c3a3f744c185d693bf0a8c1548486939b0a8417e49838a0a4b2a49bc6510d5524ce1918932880b0ed476141eb8392082a0a8c3ab2265022e5468a250116277c53c844502a229c41c984e9080a192454a81eb15421bac89989b5135a26e472b8c8317b2220c6b48845146a2a74310862304320bec767908b112e463c487c739111519261c984450ca21b5410e89830d5507ae324815114e207ac37391cf153907ae3248e41153a10140a88a71151a0bec0f5891d1cae39cc3e241eb82a229c417d84050c9213a440b8a79072611145468a250116463c242847f034e0fec41a87330f8235dc4cd89970fd21fb440988b511fe320c33e91811a1607ac0f68219083a243c5e044058c9229e40a88a7107261dd420289d319b644cc55089cd152a37dc54e86e7126d27363bb8a9d10be273249bc649151a29e40a88a71072610144e98cdb22662a844ec888313aa395c3ba84e9088a37dc54e82fb251e35ea202c4e914f201e403b8a8d1b9201ec6678fdd080a1fa469f8a990c32174c2eb8505253e1fe2202c937152a29e43ba84e91b92101454c8d99177e204c4798a7c9b331924274815114e201e441c80771b9201ec50d806103da29f46cc872b1c1a20d26ccca711bee2a7437382fb151a1ccc33e8ce5133235ee6c28a80880b29e432484e902a229c41c9844510722a8437587fd1372220c6bd8a9d10ca0bec202847e9af729e40a88a7107261bac32484e900f201dc03d8d99143607b48be8d7b243136665df881314fa2a64211874b10692efe03b807900f62a346678e751fb928d603b807900f62a346678fdd088a48b48c08a750fda39d249bc07700f201ec5468a79199e3f74324877502a229c41c98445107211c46e48777043a2a7454c89cd0e96217c394872b154214146cc92cb135a2f649168fbd14ea332453e464994f205445388393088a2a3441c809b013201e403b807b154a202c49b86490e6a2a7454c8efd0fc21f8c366886109d21bf43ff8a951502194410e8a350f021e0c5df89d3199e34fc7ee86190ba64b242cc4bbf888a289404b80950116277c47f8ddb23020db4356831b063a03ac265812110e229b4077889a946b1bf46e28a948c932a6403b807900f62a3453c8aa5259a3f7449b880b02a229c41c984451b9228d454e86e709d235dc3ba8dd30e5614149658649177e34fa324c2fb13a227544ec8cad1cae220c7478e890c9212126bbcf371d9d28d603b807900f62a3453c8aa5259a3f740a88a71258e29d449b880b088a372477e87290a0a35da49bcaa50ce2017402f87730ee229e40a88a710e662a34222880b1dfa01dc03c807b259a3f74338805f09d22a042d18a85126e28d2963c39303da0c442098db91a9539d669f86191ce93bf63ba8789107e2a544e986510daa30e610e8980926f13a46e4805b003614142e987310bb6370c7c0415194f219c46e4809b0132025403c805d00be24dc54e8c390eea3bf455087090fca1f8442f87330ee22a940a88a75077e09d49638243246e1fe2966c5e5199e03cc7474151888a05444e28d4aa58f026404a8277039209d277eca8d14f224dc54e8c390eea0e5c6cc89ad19062f644d78ce919ca1114512808b13be13a49638a950ca21b443c0878315322a0477e8aa5101635fc7898d3f112e282c20a841711153bf603b807900f62a3453c8ccf1fba111441c84711b921d2c394872b0a0a4b2c2eb86191a7e1fb4409836914fa03ac1478cc9122a286c19980b91dfa0fca965c07700b64b2c00c828f02894b2e03c805d122a050c1484ccf8c3a333a964c49d09854b1e6e486ff0d8a084c6ec9180987324dc54e8a7918722a841cb8d6913a6336c6cccd990ff935a653c8397088a01e441c807708e2372403d883f1a86211472587e910222a9430c8a9914fa3f74274874b0ba6175c2828143253e24541478ee90e560fc450d878907f62a5436887fd243226d40ee8c171ad2076a61cc937153a29e422284e9187220fc54c880b154a217c958c74b105d30e649b8a9d0e1229e422289d302a2322c53a415191fe23d42748099012a0e2c188922d1872084c542827102a2163a6efc709191530e647f88f5013202541c58311245a084c138827503ba0f0c6f58a6c926f394c3da8a8d107219c46e48099012e025403c805d00f613a461c8a851bbe29b41e18123256231b464588630d9a1c045408a950f621ddc32889370e662a64395883506a6108c850826e9bbf19c461c8ddf150930e62748099012a01e402e805f0b1a163c260801d092e16747118c39100e083c962c701048609ba5f8c73317e14b0e0ae8480a58302ec19f80dd14e94afe20992bd8622)) (q (ReplayFast.packedGroup 6 0xc6465f929d17363ef41ea83d30a3a055c44591dd037e31ca0c4c5c70b8206248ce52f38f2e213a978c213126d4bbe07f807ca5db067405c454d8a9a4322975c9d10ad50dbe227831906dd38864058e20a5d3018457352e790163a3c0798d3ea5cb063457b52e385560c1a970c1a71f594b7e72580f325394b7611c86c4a5b70ae41f852d9a53a4b5e0798f84a5ab2b9c18c8ae4a5a714942844d7d871635f2968d16d10354b3e5928b1f159a2c847468afea59b2c7c0f68acca5970e2c1ce8acaa5932b9c2019228a51f0674234527d8bba174c0b58144a4f7018c30b5275964a1cd458f526d81660512934c05b10a63fcc427524595ca2ab4573921d872a10e483351ff8da61b3c59c518b80b6004c888517da2ea2d1a743c6511d0d45d65b285a7157945064ce8b430bd22d4a89fc4310bba174c0b5852f0c2d446e116837ea21f05cc21a50fd8f162e2a850c3b907f2074411e4249946233ac124503d88ca40f2849c6350f42213a81ec7a310a1408e02d8015002e004c4d450098e661ca47aa4ff3833a12fa7dfc2e701153e76081859a9f2f169c557408b80b6022a7c1c05b0c6e3ed400a8013248200fc01e83869e9b267440d4f47848a3d32039c33700e513ce33584f28f570cbc7a347a980b6059c03446138f52021c3d5460f8c1e019430940478126011a7bdc39d22e93d3641c80609997204c6654e418dca39020f0c02703c1331e36f8cc69d9b0cdc0304e81901e43f2039c83900e539f601b903c9cbb204c7c144f389e649b272ac38b1cf939461d2917c9a93126c6a44e4f8fee3d32721ca0d204538f61e78fbe9c470e748ff4e11873a40226d0c80f1b41379e3ae8e428bab1b9c2ea4b9b901e2e6a6e4c815223536be2af8f9699eb203c6d749dd8daa2772669c795248931c6408910e955319a47ce4aa590263dea550c8131d992a66336926895231e6c9094a8d8656334a437c29d10dd2a163308ff295030b7c8504a7d8aaa4b22344c68924e929e60eb918a94eb072c90e4a7181664502536c665227d260e02d80150026005c4b0491580b6004c00b801514d10d8e56f82311701026e06880b8812b016c67a408b802a424a02dc05b150101ee104869c80f30bec674891913f501de2278fbc80bf00640ff8dd480b7022c548805b1caa2a84381807714f2017c68e8a7480bf3954550805b01162a4438183af012a017c55284131caa2a8402d8e811b92022c54887030d3207744e988f51bb20cf203bce551542016c7408dc901162a44381869903ba017c552807900ee01ec04a89d311ea026c50d810f8826026204dca8d24f639545508e3d1c2102661c58de6812b017c5528e551542016c7408e4f10ba2aa440580990136022c54887030fc21dd46e48e4b107e29f42228e6114f1017e02d808b15222a347288e5c80bb111410e922c80b7017c04a8363150a043c4178865106a022c548927d09762a346e4805d00b616c42c78a6d01a238f448a842d09d30cc43fc436381162a44542805f15520254546807900ee01ec552886310162a642d785b1154229b41b184e918ca38f494784451306286c53891b31081017e546927b01162a4493e84bb012a39545508a99259601ec61e8dc90ff231c4274807b00be163c2ce85990162388c3168915100a211c7a652cba4fa372403c805d0f362edc3958c1303ae245419982909c9f022c548809b0132393a4c1cdc900f201ec55487b10e56260c39440959532022c54887330ea20252963c32b08be0dfa962c32301fa0ecc1c15287803200b2740c08b1d012a169438a84a4fb2a34274927ca5830c8c6ea9295003249aa04ac09515494a7e3818ca6a52f203c20491a49c0703141c7833e9bdb100c8bb4c678782201a04acded151a319c5508a81012a380c947c08b1522481e3838a949ca711146248d3e9c6718846894e0f81ba37de1de83589b73104c6dc4daf8812207268ac58f015a166a54ac3c3100d025653880951b5e2a540458a9115021bcc68a4df5888a48b26d7c6e1150132661958d2c812b2a3404a8dae953b074c11d409594e22a3454080951c05025e1098c98812b13a40458a9100f201dc03d8e3d1436025454e8703194e2aa46a58413073a271447a8807077629e42c783112581025603d807900ee38f450d8a8109d22a342b48413073a3a244cd899911ea32b45e687ed2582163a045d2971ca613a40458aa91bea37dc1a580950e6620d455287351c66217454e4095812e37d41938df7069a0254538832514fa29e40458aa91ca6383c5368c6d10b221745528a9d08064a7479ad1e122ed37de7078a6d1ca637d41e08f349beb37dc72984e901162aa442c883307f620bc399807b00f201dc50d809714f20c3c338805d00b6017c1c5842d06620f74107809514e2273c54a8df524161db26fbce5301162aa4552920710ba2a7439a8df6a40f2a947198df780f601e403b8a1b012e29e41878e5301162aa4338805d0716104c6fb8a7d0662083c04a8a7103da273c19e8a9511ee23d46fa8bfd138a2a743739206812b394c7078a6d0132025403c83c3258a09da6fbc413012e29e41c5830f1ca6383c5368099012a01e494e89c511ea28c419e8a7103ba0f0c13b826f0e02074c12140979ca6383c53686710132025403c807700ba01ec1dd832306560cb450d8a7d041e025c1bd826f14e2) (q (ReplayFast.packedGroup 6 0x4f0626b801527614efe3cf879d23150ade3f287dd056e0c1a9dec8c7111d4eee31b81030d8216829dcc505261d4ede19183b11da14ed63cd8990a7670bec76d53b189aa135c00980409e7308dc33480150f4a3ce29d7c32307624e3a9d6d353122a1ad42d0537d8806419c9be8918a757462c2328fbf10ad4ea613a8273056608429d3c3230762446a9d2c4bd0b194e8e3348667007937566ea80e300c6082a9d0ccad1de94e7e0ff8358a73b08e4232837ea7371e943d3918aa7333ed42d0539788be215a465c78f06061f82165c1b705960a64465496592ca19329cac1d3039a09c29c9c329064e268a9c8ceb110a21e5c8c5538f84620e0a9c6c5e90b8d4e2e3ed87d3057d4e262c7858d02e614c403453878bae174c09d84fd00d1091e20991dd08fe0cf48e582471197089446581f28643202c22286a70cae0c8287bc4131016246c4e289d3235e12046a58d65054648e40ae90f6a70b11fc675833c989b109462653838772201a9c0c3ad072e2aba8ecc3ad157d1d8675f876107af20c4417860b22bd0c86209838b062220fc4e989d113b223d447f8cad11060d9c1b48d65179a472c19f91df02c214748ec431f87b60f5c18f8321081a102c5ef537f88f20f4a9beccad18f14dee17d8a22a6f307dc1aa5377906620bc3b0c76122bd4dd65188651197506fe21c81bea6e70a2c00a53718f4e21429b7c3f70332051a9b6c83526d7109c9b4c42500d14d9e419882f084e32d27d0ccb51f414d9642d93611d7e4d8e2128eb4a6c3216c92543cb86aa0f2c1ad4d61907e33446b0529185524a4214fc2a5053d08561c9831b042a46029afc14700d20664212935d85060fc29adc78d0f1e004a9acd3590cd619b44aa53598e521cbc171878d21d531e62dc8ecb18f14d5e068858ea4cf499c56b86df16e1499e36886eb15b1301e5bc86eb15c1016e02d8c06a4a3016c928526180b64982931c05b24cd492e02d924aa437016c931400d80b600328adc05b22b5457602d915ca2bf016c8af511180b6444265ac05b1969458e02d91629e2f016c78b494780b6251a4f2c05b13c9330e02d8cc2a15b016c8564ec780b63b1a72fc05b1cbd3e8e02d8fa2a027016c8094f9b80b63e6a7d7c05b1f5d3e6602d8f98802b016c00a401380b6004a00bc05b002d3ed602d8fb49d6b016c75a476b80b61daa6fec05b1bf93b5602d8ed49e43016c7904e9980b63a624e1c05b13853afe02d8ebe99c7016c6714c0380b6300a61fc05b187d311e02d8c468093016c024404b80b6012a25fc05b097d01a602d806897d3016c5f44bd780b62f5a600c05b180115e61fb83f10332486a2bbc5770af22f1a9aac6d103de314c154833ca6a7016c0458013002e005402086c8a6a31944368867aa69f1d2c396534d80b618143008068a69703749a4c1710b1d4d1e1d08bb2a32b0c4c1d0919517654cb61d980dd26594d1615c820ea6870edc8135341873e44da99fc05b22be20c499ec2bb06b543a602d801721d13a8602d86310c663a8299dc05b267618dc31a8012a677016c31b8635002a3ed44d2533990a23efc1c3533780b63ad43b7533580b608148a6869b0a624982999c44517254cc662c8bd9260e1fc41b5532f960e08745b241bf872e06fc3fe526580b64992996d16106b24cae15c817708654ca615e82bb06b94c9e4ad9325a3c24a72991c05b17ae1caa875c05b002e43aa7f9c05b07061b1c7f986c4a6433b5c3df531f8ab24c762ee8c7d0ba64c6e0b5926ca633166c791c0ad020932560d08f2288eb0e3410e86d50ca207b433f897312f62f6446d8c9506ce094423a833ca62f1fdc3638f5f262b0b9c11d5313908a4c466ee89369aef1ddc6bb8d00a61718042ed5309888a21127a8cf51173220345b04f51901620445af494b9722202c5c9482d80b6492498593110e661d443a5882d17ae1d640b5817512960c949848e1d07ee2f9c1ad838905c20a3c0ee820b242a0ef49898f51262e4c545c9881116b54c5e5ae8811172d4c563f48d9d8dc63672989c46321264c327a8cf5116ed4c3602d8013002e3e3a4a5c05b24924c445eb860d12964c32988c05b12964924418842908463ad4986cb19261a2c72987c72f0e520b8c148530d8b4a169c5938c6d156143e62d38ab0a0b7016c00a8013002e254a4a5c05b24924c2c40a905b08523ad45a08b53129643e28f5c72926221cb27eec8a5115d252e02d924926160f3c7eb881520b610a40bb882d22be1494989930d1296214c428855f0f4618dc7ee494b80b60fec1e791eb12961cbc39482e3261e1e843cd801516ae119c58289391cea2b4a4a5c05b07f60f3c3fb866d0cd619944a58b57261e1cb417487a10026119c0ce8199160a090c05c893906a60d3c0678ad3009609ba989c05b0f163e643968851262319b4987c2e10521416e02d881524924c2c78b8b530c1a2d042d28b5d100a20541e0905aa61b2c9440a8b5aa617016c303860922be3c5a924c05b249220ba984c05b08463c5c419817506ad4c1e10e86e10d5944663fb819f22314c162aa849d0a0d4c0e00e850105254c0638086c4a5ff04041c352fd83f23e7a97dc333066225c297cc7a710ad49b60cb926ca5ef1bdc36252f58bd23a3a8cec13b07ed31ce2b287be9197232c46242f9882a0be423f41bf9372220c4d68bd9135e2424656880f0806) (ReplayFast.packedGroup 6 0xf3437d8c3d0b39539ea6c94e308de0b9423592c51ec14a5619192950705539674d85d2a9b318b4a6c54e3810a3a6ca4054e186260ff41ea54df95ea01cc59154dd80c22caa635cc6b13e9536e0438468a9b33cec3428e1929ab1fe42eb85d3016e534a79dcf3b1c32509c0a183eb29a9535e43087e30e1553563fc849b1f1d534e74d8499010153461918358a59b4b3457354cf962a0e4457e54cd8b5e2d8aa65c62b261953262cd8599231604042688040a98f0ee440254c5964a4a5c57b54c38b1e529ca1354c1966e52fe5b394bd8b622afaa47d48f1f0952ee1de8356a97314a40704f3b9e76509c0cc94b7a94e163aa58c7012345519e009801e9e77386479d8431290252c42e94f3b9e7610c470c85db02860faca33807ea96b0e841c58b10a8cf126c3fc4f3ba8ce10c4a4094b51e76341aa5ac4310bb552ce58c85a51639341e00b80131a0e1312a58c62b295f005ca56c013132152ae90f8834a9532e344098b22a8cf020c21894670bb5529e057947aa94b3e4c5c5544b9d3e2e3442089d313a222d46568b8b1eaa512aa51cf551039527e5de929ca1f343e458e5495831a2e3aa3fcb4f28e716945b65467809a131c00d8d06a8bb14a43f1545380ca019c2194e19a8a6526c00a947328ba51fc70c545d8cc61a4ca4a4e19a8e6514ca4d801508c2509c1f088351d36174c30c833105b60ba421b84a51c325144a2e8e9f28aa1b34a338709293e2e2aa50c8b50cf5527e7aa8b8d1082274c4e888b5195a19ec40e948d88262bc2a2ed451003a5234a4f945d0e1d527e3f18529098152363ff8f5c9c3351cca1383e1106a514c74d85d30c32526c00a846105b60ba400e8437094a1b34a4f948d098214a470c549fa8e652761989450a8e7514ca4d94730029526e0d081990bad52661bb949790c62012a47d00b1b9551cea39947f8cda521aa39c08328fe0064a399426a8ff514c00e947f291e198c3499495002a05040d085d91d3613f4184549586620b94a49c28903b5524623084630029523e00e804ca91b515474f8b8d16e621044e988b50cf6522e7aa8b8aa8c34e043fe5455a8aa5182a44cf6710262ca2a43c2e905c21caaa42cae3172e2bf41d28ae3170a2e5c5ee8b149a4b24246925461a8c22e62a41cc8320022e32a3fc01d06120194291947f290306840cc85d8a8ff00640a285daa8fb01845958b1f16420634592547b82ce0512a3cc70728d151de3829468a8eb01845945473828a059c2c7547186263492a37c6cb03a61fe2073c11f024205b4073546d96ca2c845799129157951ae5928af716d23fd4560532fa65e2b52a34c0611645512e33d881b28962d12a33cb8d28c221044e988b516e63a7ca32c67f15ea07b456d54639f8a1ff2a30c80b1715517e5cb844d889a2d42a2ec3bf26f1516e1df8354a8b32de45c18ae116262bec23ac31108e93a365718b7b170a2bf47468b14a8af09040ed4e9f9d3e2dcaa20c8b5288151564058b8ca8a745a479d85550ba21662a28c6690ff1513e432882ea89b169c55d544b8be62d8aa24c3e11069511e33184e8a88b0e84a21c31117b9510633d8b72a42f485c3bb8a6d12c150fe19291008a2b14542fe543d827605cc1fb51f9a3f22562a1dc06909fa3e62a1cc3250e561d34790919da4ca4672a1bc19d032e0fe2a1ac6050b1d50ce0918f07005550c60f6839d04a93206368893719021ff2226c5a516dd112e225844d178150be32e942d8b3a166ca15c55b25254f1600a93c4a85310a43b18830a3ab0c948ea5427a2d23a6c2ed54258c0642b44178751196a05a40b99423a2d2176c74d8592a8431e343c7918aa83f1f8c3ee82d705561c14183541d8f36215aa0dc7f9064e0ca402054198fee0d629e6c65d04564f32a0bc65d0d861b2c37d823aa82b197437d941383f23052a08cba501ba163c2978eb522be503e100835ca81b16642cd84d7281703ec8c55409974a2c0a970d2e10909501e07b85a0a80b197437d86c49fc7049c7f15403875640b2a00c16902914ffe172823a811718dc04553fd90b61d829fdc0f70171022e31a808aa7f303d41e653f7865e0cb47c7511183360cac1fc8c95055e0a4a7c1d1e120093ce69cc86370c6a3ce442588471f663e0c3fb89149f6718dc31a8fb3047244443fb832d27ba1b2a888c239070e4f5c2cb8aa89f670cbc009823925fd3ce69cc86350c6e3ce4080832f0026119499c4f39a73218d431b93f710a2119479c91111f6624529fbd3990c6e1e9c3cd8fb51e7226429ccd3f927324fda9fcc01927864fe4232846727614fe69e1832f10ae1b0497f5399a732215c9ed8d5527ba16829ccc46508ce212479c93b127f20204333939906fa1b2a9fcd11127594fde429884f08ce4f6c25f859ea7eb102467a93f3921a0f529f8c32d00f948263cc9208a7df126c2c653ed835a104c5e782c6a7d716447a4802ca7d303f450183b727cf3ed49f2c22d07094f8e657929ca7c3076478f5399802e13449cc51c38f22470a9efc5050e514f7626a8040a7b7040c9cd53d9802e26429ebd1fb070e4bfc9cd93a3279600f29eac5ad0b522aca8fdc46723f54f4e2098480a7a30edc015811aa79f3efc3634bb18cba2ec29e6c6fb0d8d4f2e26a86ca9f23128c7c8850aa79304049d153c785b61f8a9e2c013002e268a17ac29f05ea09629e1c1010b41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec23495392a2d55ee17082db057d46b622d832b235954dea8e849b092e54dcabd870aaa73126c24c872f290e2edc1f685dd034254e2abdd50d0b3155e62308631002d54dea8e849b093211a40b294b7269a55bca9b55778bba55d61f587f8aae72c042d78b06aae32c241c88af0aa6f0594a5b860308d2547424b95132a2a126c73088612a6e11c2ab7c2870e5d55b638284c0aad718ac8c5551d88d254743429568aa270684a8955698ff2559e199954386623e3aa21caf516fa2b6ca218b0ca90b2c5457e8311290954de04394b9278d54ce198820caa631fdc3369532aa3318b4a8a84bf109d54563168598aa230c94a8a54c9a90e0a1c395872f0a061ec279ec3ed0bb936be0ce918a88e7300c21290ac87bb0fa41ee82be88d3059429795110d0a1a4c23494872a6236bca6490d90b164d3479e8e3508e53cf638394872a6e398c3fc8f3d1d8a5464197895300e6286a6d7c01d12c636bc0d08016a993059423495110d0a521caa1934d2992068479e94caaa4f172c394855f0f615326a9884692a221a14a4381650062162c9a694c92a4e11cc0ce81932ace1bec48955678056046c7b054c9a90e54dc79e94c8aac7018482d553188d2544434281652ac654c2ab2ccdf26f54b269648afaaac7172c4268728aac32c9c71b8af8aabf0e6c5ee55538ff23db4194807caa6311a4a888685290e05943fc896300624d342cd819d016a3cf401e4963803614144b14469aa221a14a98955308d155762d88ab4aab7018475c55598b462c5aaabcb6f2aab418c5a855538e0e51a4731846a88d35444234954d8976545aaa5c5a316d554360d0862b012a005c17486ca88d311a4a8886852a62552c37c862b0ff2130ca86859caa9754c4aa584690c56130caa6846aaaa32cf4aa7c5af16d955365da8f60aa97544437b953102ca550c301934d08d2068434986850c560254a7782e905c20b6c36582bf283610baa98c62d08d1547e315801488d30594a8f8468aa5f38dc57a55179d2e2e22a3cc17502ee0d6a234d51102ca550c30184692a2e54c4a979478aa6354c4aa395272a93130c2cc5527810a549aaa3ca031ec155161d894d0aa6311ac37d94690c060c8c9968f60aa2f11a40b295432a221bdc3819516990b321488555178c06166426180850a9e54c2234c1652a221a14aa195170d264d3430186052a2611a404382e105b63a6c15f85dd085e39640a2551788ca545aaa1c03102c955060ed807eaa7f2c645a8807315d554f6191835aaa770ecca685517aa2e54643fc55398abe005aa9bd1232a6d3cf614280150cda3cf2a9bc19d033201f419780b8aa6b0ff4a925533817201f2881cb2916262e0c5ca910315c1548665f8b1e93d723fc66d87fd164e2b7c5c089eb162154460b2852f20821674a9092772a2154c62378861278f0ba49e3552f88d654b64318cecaa5708c43654df19be22e2aa94d0410b31549e04384728b3f167c93685dcaa4318b4a90552596522c4c5c18b9112722b82a91c017002a52b2a90c1652a3a547e00d849912c554760b2951b8a5e1302a8cc32d065e0202606d48b1819545ea898e9b0026258aa89c08503323a6c2ee55118ff254361bc846aa96f059429784c6a88318ac00b489991322e324b1c9630bb93866622881e9be33a7c40d944113893036656881b1715258e0b581990289059670c816512c6544434294871be212eca4d8c0d296e53fc04089892a061c0c37c87b10e560fa46964c0da96e2134606872aa96f175c1f58d2c9be354340d0896302ca5444342948729fe544c70c94ed296e157c00b89891be2540aa8ad26506b554464b1950d2a22059470c949b29fe259ca5b855f002e3e3aa89c62d2a1954464b1816505d2259ca5b4e8d9d1a2e4aa87c80b256554364b181651c32542e94d95099816541e01e80410b3d54161cb87fca96f1cb41f685da92c7258ca4d81650d0a521ca5b846eaa07004ca7154b7a96e526c31694809be31c0c6f854b782ca258c34294871c3252dc0d094caa96f05944b186851c324a6c683d4ed29320c224b1ce1902ca341ca4d948112c63864a4d94caa92b49dc9875481a96e175a4b1c16505d2258c79d528596ee2e5c5ca94951701341e21894811e76341c2e98daf0abe4a1403391ea9a0f10c468385daa933019c9874f3b85d23eec8f541659c323cec0b2949909765406a1381431321538e04089a50b5e1612a4cce191e761a4c0b2949929c653b493f8991002e18aca69cc0b29a6174aa4cc08705c20b6c74d927f0bb601fc1f0813b09725262a7fc0130aae49faa7ed27f132153ee8ef8246a6af4d5c7b154f996fa1ddc5c34e0186523802a7bcb8d108227446568b671716207ca7ac5f3169153cea3194d8a9e30d74a5385daa9df1ebc48a54e7a9ce2ca2a76c52309320c22a75cb210eee2c92a6ccb27172e01cc57c4165a9c63cec34294d908d611bc0438e9b02ca20d42ed8169209e0512a74cb2715f20c4c1ea5499857e01a20b2d4e329b211bc79d81650e061c1ca4c54e780e62beaa4cc2e508d65264630946882cb539ca6c8f3b1716538c23780871d360b6c172846b0d2610dc36694e929d603f41c1832f0bb60514a538165023953ae025826f00c22bd459383a129d553a623584370d9a0e241bb94e9076e2e24a75d4dd00c22bd43fe89f5147629ec66d90f6a9d3) (ReplayFast.packedGroup 6 0x2b64ae6844f073656aa5eecb2315b62f7458654c396462e2c5b38adb1b962afa148c43f162d00861488021298558262cd96038ab6130aabcd4f9294a26b46419578ab2b031c5cb54d5abfe2e5a2ecd4f107121ff44d68c831efe18642ec94d52b29530ea619516a9ab0c9ca6a55ff954e28845958b932bfe2e62afcc56b1619574e592807315ed56ee059803cab3f018458e4fd59faa2caaaa9cb29163a17cc58c54f3887e2c82148c0210521312e0cf8c4aa7e3065c2d04c4b832e1762148c0851d364152010d3f108621a1414883c700421c1462553f188621a1401086f723e6130cadd81970b39312e8f98c4b2b46163cacf8d0780263216a81898898971dd43c7935b002a416c9e290eb21d2262472583ab19090a4621880210d0a53b468387290e5e1e3482a937280431b3421886850d260f1c148960300421bec79995d3189653cca3a94d9135a320c7b38fc700c229ec58e8ae716562bfcaa98413088a282a625cc4b079500861e39603052210c434986850d9a1c4c9f884bd23e657c426195f91896008405a859c80430cd401081d703a6568c16e82bf2bde01a4b03c0db0b1d57e6afc80130b1e574406a959f00d21c9416e82beabf35814afc51f38a0647ca5eec31907362f72b02d3732a81580eb0183c708621a1437d8dc11d89580e1e384310d0a05949f884bd2c0547c628191f0ac07163cacd850314fa570c2eb859d2b160dccace560187422bf2ae1d5c3294d579619183b106a9574ea7690552bc94fc6a7683091a0e1ca439795d100ca0064ae980850f610a469f884310d0a1b3421782911e66312c3fc55539ece3dfc5108b2b2bfe2e4a625c3270652554cafc4291885e514c9f883c708621a4c34286cd06120a4419383292aa60204afc4291885e514caf88c4b052157fe0df8b148523487c8b48290abf301fc01055f1810a570caddc62f0bad3b163fc8ec5065a0cbc4a9807312e10a46aa09373055e0a42aa0c72b1f7e55043d853f1886210bc6e0842f0646514c1e384310d261a1418487132a8a566c0b980d70a0610cc15795bb25750f1e2188685078e20d4af893f12bf257f60b495fb9ce21fe2afcc5d70bb618c474d55f18c5a57c2afbc3d92beb0f4caf9c187025d57c65ea83c7106a05942eb941d02d249b4a7255ef80960f2413742a38f8a0a8c3df55eda5322b62637c3d918de0f52ad4c80f2b510f1e1e386330bae05949f88197283a0214a72c4c318f94fc6319808529c90226009813927e201a2010d0e9002a416c8119241003e008404481be878f0f1c0b288672bc557ae63489ecabc718b442943c7878e1e2c0b28ee6878f530caf14119878e0462af4c06302720a4603f8290abcf2c9c56f8b81171e454458855e5a9da341cae88014abc718b4a7685d283e34ef40f855e188722c3aaefc4391605577617d8ad6abb70c645884aa9922a2aa453450bba1761ff2aecc66d2b49575e72e8b22abab17cc5b255d3828a4dcc2af85d8ab3f574427e95a30e560a04acf55d18e520b8c39755cfab9a1ddc5878aa5164957365908aa5161547e600991f8ab97522441b51f9a046260c00a91f9278956ee14095bb00fd57263d18fbaab77089c0ed53578026408c4c1801512b2007c39a935088634d5cadd84310e15571e0fa81daab8b2ca47258b98ab87020c3d8813eab83020c3d855bf904a207c4079274ab7b2c9471b8af6a7e31e8c140872a898b0cbc9f844319e6619942188967098254e4394930b00ca1e7c0cd9102886319947998573098a10c4033872f20aa4dcc98755bbaa3622640265579aaf220faadcc20106a956de584818d161d56d6a5a8af484d30d5c134835aab670c9ca2848999132509cac6858eab63156474d55af855e0d6aad6c44515fd56ae4f589d2ab5310241ec55a78b3a56960568f8e97bb113c5ee55a38cda4dcc3955357aa364d5aaccc66d050a1cba9abd3572ada148c0269597ab36163a09fc135027e565c03453f9870e0dfc9fc803ca6af56649ab55a1984241c2acfc0690522035403f559d8b3a1fe4080866d0079566e2e9958d0bb556664b387110f123742acbc5f100f95656a53835aab2710e458952d59d564b52ac8c38106fe00f4119918aab1f113c581558d8336529a9abd3572a71562e315862f0b3a1eac8c58d811f1d4d5e4b384c1009a0194297930b1f024d5c5c45589aa3a2102ac3cb6b1586169c5a65585872e52d45725583962e16bc58e557f9652113c5895579961a113c5914295847e0a54175553992ce130429785d2aa6f10fc594551d887e2c8aa89c1ed15f552de3199522a207004c0a24df196522e545708b13073610e488148998ba652040428e9a88d32ca45b68afb22522b121eed24515dd05960b2852f08d2547424c849b2a72544c1ee86931cc255dc6f884710bbe10dcabd83fb07c210942ee94550c322e2c44c881e9be3177c21b8c0300d2515409d81750bba54445c68619108227446568b8b1aca2bd21eec4692a3a54e4a89849b092e126400e953702ca177c25286cd296e180c1ee948b2aee5154abc80171be23984a5887f90abe55faabcd45529161b3417482e50d9637c21eec165296e4d3423495372a3a126ca9c9513092e55ac38482db0ff254cc1ee5577aaf255daac0c331132155ae2cc956b0b3955fe1f585dcaa670c94a99557d8e061302a9bd51d2a6e)) (q (ReplayFast.packedGroup 6 0x3e7c2e883f307ea0ccc146807d29c626227cfd27f20aa1ca49ac89a512e2268c4d487752cc53bc63ed87cf1e1a1a148f9870d0c32596c0108c4b02ca1b34316962b0ba23084b3247cf8d0a1c343ed8021189605943668ef10f9e29e429185d129da30849b586191f3e3f16199832b07c626944d189a91f8a1cac40596449f3f29e42e883f9050e42240344a798bb60f9c39747cf8d0a47cc010878b0c661f3c39595a300fe29e46964ef1acb61c4a610c3311de12ece0cf80b88f9f18cc1998143236a53fa386c7db2cb600846258165094a302c2e985d7270e59ac291850302820a1ca8090410e1a55b45d983f106624bec4d2807f12c2007cb3687ce97670a1c0a08c0b18560ae4a8a95410cda58a23e7d35718422eca386d50118961f6c0109387050e175c0a085d30a06596c0b284a50d9a1c347cf83f11a4654cc3e782be9f3f302c61582b92b4219b47d78f9f002956864d2897112b225844aa902f03da5682a8fc78b10ad540601087db270e0a1c60581652a020fc41989506aa031f6c0108c2b1a591f6eb3b95012ca600840b2967f20ee176c82a96812cf2013441a915d07ce1f343ed951f044f089c1755681804259fc83b90552a020cc40b2967d2cee59e4ab6806718960084b3f90770bb604ec21a567faca654e2b3ec3f10512547ab3dd4f9107959e6b29965b0e2159deb29965b0e1559d62e985d70a4604ec0345673ac8e20faa80d501004159c683b94fcacdb00f401f838907220e144d5565b80420594b2d8f33241a59b4198828f002a59be0a083f8acdb596c33280212cce3e3ab35c021270e59a62128834accb5994b33c3330ff159964d28971003e268c4aa89a9242e598e4059661874a20daa87c61929fe286c9e292412046543c875565fa42e58d2b2ecb8916e62bd456d8b0d03da4862b2dc021284e050ca4e8990acb3156c2af86caacaf0cc4b2ac669292608d400a565380421a14a1381432b021fe2b28c3312c9911d65bd8ae315fa11d458a564f84be0baaa89d51315c1593603f808100fa53bab25d333161d59062228b0aac632e1c94c8ada9de30a3c1fc4c4b804205941929631189614bc2c5934d24ca3bc4a884c4b804258c4192858f01ae312cb17c7f928a219944c84c4bac62163c06b927300425904b17832502ca259c2609539261618ac2618c4b14e21672b24c6850ff1591e2228b0cac8b1dd441b5643897a5442b20d63124e63d82b1fc9ad2c7b320cb1dcd3f161958c6b18804cac7300541199492ac6f374c5f74c4b99820ed46259590a927524c00a5635901620dab19c78b287558c6010962f8d0a23cab16ca99010258ae39495d10f61588658f8acd164211d457f493592ce565a010c93500425882b14c07f010201f48fc561f97062de45c88ae11626583e3bb8648ab87063458f5483ac3e2e62914c23906fd45aead2926a926b0084026443197162e1ca519483137d0086b0780210d0a1c0c37c8707005624d42188603284a20d425e87f90ffe0fec8af830f0b1e589c0b980b123e601a48b58f8f005a570c090832d0be2175c07592292c521dd430c962b159a2c8457f821d261211146f0922cac5710fc72589d313b223fc4418d7d161e4014565562996562e145c98ae312722c5249ac0210d0a583ca6a89349d8b3dd458e49358e061c1c37c8ec525925374a448073159a2ca45908b2515fe1ddc8d989349d8b1c1c7625627ab36509c74d8085294d5896261859cac472c345be893915b53896ae891f31c49587e5958b8517262b8c8a88b14ac1f0084b0786f912ce1304b0f804ca59f4b3c573562192ce1304b0fc52f2b2d584e5b88ad914622bca86fc1ed21be28c27ffcfff197d575619183b529a21fe40e78a3ca65b10e458544318d0a00c4a76869321b2019421887f89f0757545c14dbd86b60d541e080e28863176c82a8e70804300842188603006110c601084310d0a36f437b86fb265a584c5c78b97164e2b7c5ca85df087e5354ab08f8315f158764419004ac274cb42188dbd00421a14b095197a32e269ab09c6fb0bbe1b34b0994d5a47a1fe2996c1651b7a545435b8ee69b7b583c01085df08621a4c3668dbd0e0a00c42c5932d164e2e045b58adf172e2e5465f92d7138a272c47f88831b56372c87152d7a5ae32fa996c6050bbe4cb403094d5165226bc6569610a65b177c91e835b06b20fec1c487fd135e26e465688832c362ca45cc8b6d1be24cb40868ac4ac373d9c40f4dbdac1e00846de8b81172e2e3c3bb8b95164e177cae256198b96585e53e8598ac2b48f41aa55c5997e03cc7254dbdac1e00842ef84310d261a1436680310e2618142c5934d1b7a53544d789ad195a320cb088b2917322e0c5c895798eee392aa6ac7fd1ec20e24ac280fd1406459408e4dbdaa8a5354a44923d06b637dc157946119b655e44e289d30e5636f43ba95c4ac273f1c3fe89af195a51d4b08cf67103e100c595917f15cd583e0b295fc9b5708746d5560d903e100c6b28ae6abfb5454773855d09853da6201841315cd0f1e8058e4a80430f1c7b48431004220bc41a95fd097a457ca3b8864abfb1a14a7685db20aa57f27b4cf6908621bdc1e3944f0041582e9fb87f89ed310c41e38021105e3da438288649ed320bc41a86930d0a1c4c3e68f690e5653b41578fa302e641d25eecbdd16f956ae5ee8b211616) (ReplayFast.packedGroup 6 0x510624c905528815196a7a8b66a8bf3e049b4d63b17193e06a4589d3116a2dcc294cf8115e910c624d8497097612dc03493690e020bfc309852907f610c29b4c27f0e1e1fe41f29533057e0b74a7e4f81a10e2b6a4cfc70d0932267c180801b1f014456318863310a21e6400b4f818e06565c26380652229267e180899f10be20ba4cfc3010e061c3424c9055133e126c39086fd0e1218642528b8d1cc223cc3668b7328aa3a7ca32963d12e5267e318935d002d0c0638684990602174a200c88317162d9c55f8af5188a54747a143018e1a126400d83010802176c82a94aa8f9f1f3c4cf44018c5a10022ecc439163d10060b2870d0602126424d87210bb6006c7c0840100ca22642634401803612642ed9055243e126c366869326d2100437d8b8d294a4154a6f8dc10bb22e22200c6190d9a1c4c3158017171a2e24a7c95cb071253c4ac28f61045a10029b4c4bb0d26006c24c85db20aa487cacd86190d9a1bdc382945f294a4da45938b95169a2dac2f992d6a6d356244e98cdb205e54f4ad5535995d607b45684c2b906a12dc9b443018e1a126424d872118561c3424c85db02760c049b48834860318b4386849909361c842ed90550602538c9ac9516aa0349941f85359a6b21c5430c8b8b2916515424d84972a020fec40e8b8d137e320c41e963b0eea54aaa80c13b096e01a49ac871528aa05943668b8d171218643158017045e09fc17f82eb07e21dd41958837064a56d29acd4550c32126c36686930df612e47309501064a49941aa8389171a4d645c45501971a2e24a2a86192c7e518aa71c3010e161c3424c849b0e425532180c86106014d162228b10989734fc5844bb9845a0baa3e7c5a5177114a613f964f057d0c06386849909361c842ed813b20aa125c0b287cf0dfe0c041928c4b24ca107c294950126892e861cb8ba0a68b005c183945c9897126c1f8934505ae312a9a2c01d268a0a4a180c7cf0e1a126482a86cd0bb604ec24d87212a9a1bfc0b2830107f6126c730965c86030074106849b092e0c0403485291cc2538ca80c7950fc653f616c86caa9c7007400b94b984765962180c49b268a0c0462582bea68b005ca2e82ab07e20cac54e96588f9f1c3424c85db20aa126c390954d02761f3c19281650e2218ac00b830318960fc49328c2ba9c62e223e7c70d0932176c82a849b0e425534a2a8619003a05943668711171a1f3c9a28b890c56005ca5c83030fc61dd47df8837071209bc0258c2b29c712dc74b4c2b898e4334a2b47cf8d9a55345c6871128aa04ec30c849b02ca30ac03485290c56398400b83030f9e1f8a615c619060a517400b827f07e20afc1958c2aa8bb15442af87e2a8af2e345c494552b0a4d66b1f87fc989709fc171945d00d130ae366825f05d61f3e3ba8b892b0a20da390d05523e6574400b470d8e1a008439087cf1896174c2eb94d32cea30ac74d83e728a20ae404395390d0a1c1c9ac4c4b8f9e1c84386802102ca1b3430c907724fe176c82a83e507ce312c41788590ffe217c3fc8f8f28a20754309837f0c56005417582ed1cb62f9c5c68b0d202a2e1ca7c87c51c524c2272dcb8d16ce40545c394f91cb620f2625c62d18954d7642e8eb0989700843e7872120ee176c1f283fb2ce2514430c8c4b2c9210c6a2a843098971c840108c4b0e1a1f3c83b85db02763cfcabe53599cc2515a778c02d0b1d1f3e390802102ca1f3ca69967506624d723e7d07720aa53f4198967c8e431c3401081651de21f3c60585d30bae4e1cb358c2b02820f9c15c935910ae1c843fc53598a4655f4281802126b219b4b2a9604a6b3148cabe850300fe4d5c39586852a011f3e778802102ca4bec3e78427084a01a42918a79a4fe3e3a3e7c16500424bec3e78ef10c5a059401092fb26b2538c93f8a792a031994b1454e392ce4d660b2802125f61c3434286f923e63e7c69647cf9de21c34010870312ce01342ed83e70e5a1e2c3e6915b0f9d3bc601081651dd620d47789508a6af1ec437c89669de318b477852bb87de1cba778cef102ca008477592bb12ce49fc2ed96290cca370e6e1872ea5773bc40b280211dd61c3434286f91c4a17441f9908986663e3a778c16500423bac38688350f9e1f6e42e8c0e8f9f1c34381802112ce49fc4ac870912aa1bf44b084a5189625c40f6907112e6320c4d4808100fe00f401f95390c324154abe806700ca059484487f7070e543a386d65b0f9e1c2c0b280210fb61c3497d861918961b3495d8ef12ada148c93f85db134a25c41f3966d0e5a1dd43c587cd134620bc41b880b13514bee54c85d1184139de3fb85d11ced4aee38686190fb6008462581650d9a3bac778956d00ca019c291927f20aa20d44d28971007e00f403f89a9010259b43fe89ad190642243fb838713564a8431689a2a543202c69f5089ac6650ec9e2877525413bae1988eea9de3596c38887cf8e1a1f6cb2d8c4b0042059436686850d2647cc3e787051de229e4291936b0c5a2ece53c85d1184247cc30c8f9f07f20a1c146806902e642245d994fea11326944b88961003e268c4d4966d0eee58d27cfc33307c601fc95d4ef19e1a3e7c31689898c3258ac2e883f306664bec4d2801f134626a4b36965e8f9f1a4c342870d0fb6008462581650d9a1f3c7868ef113123e7e198828f1dee076a4c4c62d0c32))) (q (q (ReplayFast.packedGroup 6 0x2982642c33325192ece68d82071805298601089710d3a1c1410482b9106a262630187ce92e300843668a612a56197c6428bb312e259b44d18333028659548f8962b09fa2624a4381a127892ece5d991f12c5613f42e88505134a0ccc8678989931249941f950cfa90e0684b2f4c858cbe0cc454c828f2cca13f4281872b03fa01a43d8813b290e30825d9d66d2caa26924b8d52b17c254ac32f8a610d9a25c48f8962b0b9614144c49487034253fc00a8c84931347c4b1585050ba2172c27e8c21176626224b8d52b14c2008436690cf136a25c460b87e91296202c5c187770d56084c32f966d2caa58b44d484fd0a060cc4147967103b5433e53086cd2a56197c010966d2caa433ca8381f91cc2518a4b8d52b0cbe298401089ad1906433cb36965512e226a4b168b8317220a3c0fe84fd0eee4e1c034883f086e489a4b8c02114c254ac86789af195a197cb3696552c5a25c427e8503051e59c60fe872b270e01a43d89487244d595619981432a92302c2ee94c9290e13f428180692caa004a4b8c0212cda25c4040807f0f621cac14393870bbe3592b36c50509461ca4b35c55d2c55599654c828f03b6140c39582e70f612416482883eacc74d342c95581864a050cac08c0aaa570084a9586610cc62e243e7942f2b4a1642a95d52b00422e243e7858d0d3a080c9a656618bae174c09d84f900d155260a18c0b22aa0fcc2ee934d02ee149430b552b94c21c4a7e2d34d0b1929860108705222a29845f0865f2ca6460c9e281412a5630847e2552b886e1174a424a61a22a197c8c196532a922984317965e9f8b1a74683c9f72a560822530d549222a197c38280210d9a298434e81ff0c5e197c8c19653002e341a530c65f2306594c530861917c61cac39787750ba259840d0917b18423f141fc56618c32005481180131436202cb308954aa93445438280212a922f84b315655833a5952b31c65f2ca6460cb2f869d0282197c4fb8be30e5e598c27e938713ee598c1048069066205dc1fb5663857207f41fb83331349597e00990e8aa93445432f80212a921a74103965da70e596e9a687ceacab05d405c5549aa92445292fc32b24bd552632f870500422984b298be32a91460e3c79182a5b74b6c1044913802e462c48956538a061e34394564f88b6004ab22c783112d58fe19280190286302c06b95810c0258d61039510ac671804a885605a786564aae5d155269956d627f8080ab5713fc00b527b80ce49eaad0c6610cc62642ac9c3010b4154ce5c48fc7205e336ca9955818bba1494932957d9c3a0fdc1708292aadb10dc5c48fc70ffa336c5c6953395ea2a5c52b8a1121ee2e2a4d5c971135625844d2944512a954ae15c83f486031984331803c82cb005c0a085dc80430c042978021208205942cc40218d0a54ac25d9569004154ae0b283010a5e54ac184470d8e1a0c042979533098d556e2098af8aa9b10fc7ea411980560462aa0cb972b8a2c9aa9ecb430ad22cb2a99c6930d0a1c340b283010a5e4364a95c4970b3154a6a7c8b8caa1f32b4a80550995a208745815501971a45fc57a54fdaa220c941569500a9ef564c594545f8f162eda7cfd56f050e173c281921f22aa3e7c1fa470d86020594297870d2a5144565c48db3966e30362d78b668e1b0c049a681650d0a12ec01096172ade1c341999648933f1be42634573855e1cba0b2cc0d0c5e18ac31685731b660c042e685cb0c3214bc0b284c706121a1437c8707002e58ac4cf8c031852517c7319114a9eb37e45a1545f971a52a4b1d89d311fe53c4a25cb671f03168c5a4499f8df2512ca2a8b8d0bbe59ec4e88cad171635944cf4c0d8602180c2b9862f0c5a36cc2e586190a5e177c25286cd29ea410426092771f02167400d87f92ba23034380886328aa20141b981050782517a606cb8d28aa186460654f586024d3431585730b9a059437c9649097630f40108f81243e0ccc03f5115aab654fa606d67b181a27426d9c573060217342e5852f0bbe059425286cd0e061c2437e957d208249dc263802b003618142c5934d0c064454317956b1f721fe4ae894f528d2575408291651b6553d6a2a8e6104fe0c94a2c83f507f62dcc40f8af5138a2b6c586838d03da491a88ac85d222953c658b8acf166a36ac58054ab85c60b7c3654c29884a30a22b9c5732956545aa2bcb350b522d1a2b9d4570602180c2b994ab092e18642ef9515171a2e24a52958913a232b470c954f166d515e0b283010b9a4d348aa832b064a180c2b994ab092e1864366951528ad538e8a489c4a95715cc24d83010b965744a2045738602059401085730a5e0c242e6934d243e45541998990a43f0cc414183f88e1b5604b2445738602059401092fb211217341fc9649050e4d342b943018e1a006c24c849b11320c042e94899906a176c82a87f907ca487a180c62d06021864386849909361c8444c944b971a52945c58b23087e3114a7b54418c5618bc00b4f818c5e55aa72dc55f0f5d0c063168300933f23cc57a4431969e42a45b643018e1a12642ed813b133e186424d87210602059425286cd288210c472d8f810e02512c19583b92235512ea2a8b8d2896592cb208b8b031a2dca7c0c619093612943668b8d28aa39843fc83251f0258ea72dd4550936007436686f90e0e59247308613047e0fbc17582ed1cb5) (ReplayFast.packedGroup 6 0x14f463f8b2700e6398c57c53b38a7a2e224d1c40327650dbe29e8b810b522e3c3bb8c7f164e2e54a4494770d9a2c44227856b13a627446ed8cad12123bb41b789a3040a2e2432f869d0e664a724d1cb27172a2e3c54f8a1917122be4ab08b9b0cbe33d4a38956d0a3a1ccc0ab82790e561cbc449850311ca1ec4160827a86df14f45888b810b522e3c3bb86cd18fe2c9c2b589d31bb623fc56f821d06de23ec357453d8a7a268c9f1ce63285e4e4e3308663255304047c74947840a197c4a3869c81eb03d401e508386461a741ac86610cc645aa75bc65f1cc538c606c835c934714f463f85a928ee1b3438982051c62197c846869d22c657a4a59947f040a197c34e8eb70ffa0e5c4d14eb78e664f8a718cb231d6e38c244ac00b11293ade399869d0cc61984a7c8b0d0ad6274c66d87fd07125064ad2942e9c632e2c59194f9134615ac4e88cad1d1e177c2c687ce93472c04a0495b48a7b14f44d185a917e351dc32f87f9065a0cbc7c787cf2cda3d248b1499182d6177232dcce9195a33d45f88c5c8a7b16a44d18c7f0d9a14f496a865f2912264421f89ad190620fc8579083135e32b466d840919ea1ccc718453d98fe4b5457f85a90d9a31fc57383910ffa26bc674948916422c943bb88370c321c4c4d1865f28ee14f458c865b0d3a42343a9934d290a27ae3d485928cb707741018341269a196a29ecc7f164216a4592877729121b3457383910ffa26b46418bd923422ca495189b51cae26bc656883714f628ec4d185b913d61ccc29e8a350c5127ae2d486cd07221ff44d78ce90e26197c63f94772cda4aa434e81dd03f209ac1a08deb12a602ec55880f7023d268eaa88c7f0b525224366947713462c8caa386192cf61f3c4e8858d195a177ca9749a396462644a7c89ad190657e24c8cb9f0ff916a663f94770d9a1c144c8865f0e9216a45958ae3167e27ac34e81dd040e07fc98784fd0a0a01a49c989a30272034c05c8e6301d62e5c5c28b15063208741cd80f71b8a011456349eb97322cac38287490cbe51dc57e831308121a745cb8ae315fa0e9436681dd1d6d16a64c887490cbe1c1463f94770d9a54cc34e81dd040e07fc98784fd0a0a01a42d48adf16762c9c4d283290272034c05c8e6301d62e045888319043a03dc5618045073237122d4d4772a6626443a4865f0d3a081c63f81ff0e0a398c366930f09fa01a4af489eb15a216a456749eb87564c3c27e80690a0a0774a8b843f13d557a606f966293d74c3c27e80690a0a52244f589d3107e21043ba86190e5657a4b2d85d6ab6b16d45575517962e2c84566895315fe545c194813901a608743fe80b9136a32f407b8255008a2ac2a99cc7f0e0a54cca6c509982c24262718c90b13a60f4c41f82791c6154ce63f87052a6555b6204831307a554ce0309582aa57041c078499193222e32a21c1a917dd2646a218c7f0e0a54ac73186610cc62644080942eaa572f745c45409960216a4a045517959a0e6c57f54778d1e1c32a21d47718ff25c43418691222a1d4c8b194431cc231faa21c13b064a4994a3c8c919e560fda63fc971222a1d54a21868f0e6631fc5c08b8f172e2e5457c8777172e202c9a28c911a9531fe36687332b0a31fca8b858d0899545e399958518fe1ff44d68c832a2a18649c35515a9fe252c4058b8316261ddc98454ff908220f4b2587772c8131fe3fe89af195a177c63f8b9924222bf263fc7fd135e32b47478b83167a2e445b6877718fd518ea7c883e98ff15a463f536999064da2a21c9710d221a3c3a487050ebe1d743b586cd2886544406f9516a88704ec39994430656518cab683f2a8c749440b985932a2d510ea2a9463268a3f1c3fe9443135e2e6457e94ad995a2f329a2d345172d52169a685d6a8c754cca424f9fa3d2198c33087f71f3e050c8aa94630b1a545a530ca611679518e9a695169f3f18cc3188f9ea88b198c3308705288a260c31894629307118c22f84610026260aa31c0810286177453e9514a88b47a431886330cc21fdca22814322aa0fcc21a806502ee142493f54458cc619847cfc07f27b1298659685f3166115be47980210d3a15bc3828a610e0a27dc4b882b903fa321454692411f3e260e21b846108c6260a920d5b517a5260e920898321d243aca228a1a9f3f18b48f449ab8c624bca2b7c97100421a742b788f30e0a26ac530c4e9041126ae38289f7057207f45308c85151a10dc425846108c626ac3fc801717670fac27f85dc8adf2e24010869d0ade081cb2d456f8e0a25c44fb8bb304124d347a0833107ee0fc409d8461292201a418387970ade1f8a5d9c70513ee25c415982b903fa49ec6428a8d14c210dc23084631356005c3cb84ff0fc6153c5424a619a0e17348f44971804225c4530865f0d3a2ecc239928d2cda3e7c6018f0d084e01a427e927f2c593e7e32f82b929923e7c786528d8cbe1c143e691f193ee1caa239c473105d29865c48a6112e22624a27519b88ba116c00a4a61971a2e244b88a611312346a530ca610d0e198c33087f712e21c1401091f10c564a3441788350fb2109c21280690a6a17444c8944323361174b27519b87f2466c9fc54439f8e591ca21528d980617342129155192a55eca5651f18cc619848f8928d18162642946c607110a56828f8c0811312302a530cb89288e25c4010869d1766)) (q (ReplayFast.packedGroup 6 0x2cc479e89af135a32b46f78c8309c23c6c74b4f3da0722ba274bc9f914fe222c59e880b147e344c41e88410f06112444b49ef99224d344a2874d2c9d25169a691f3233a01a41f695e9128a1c3243fcf85164d167e0f38c6e85175a34a0442278b3e2e242cf8b9510161864b2a8e972bf22be443f8b27062627bc9a694852536174c09284fd0a0601a409a81392cbe26943c783030516089cb1b84370e664fd24f7cb2715f20dbc5bb8b810ca21b3414b80630e9e00845b589ef138a376cb0d863b137e241c5b5840910162cec2d88f6121c6113c6ab8aa12ada1dd409282790be21cac4d287f71a4b03449fd49ef8c422be4593831310162a7c52f8a190c3255842ef85f50bae50244f781251a4a274243fcaf9172a2a7c52f8a190c324e1c3a7830500423cf4ae381f516220fec1889345296a21fc87b55f99d2e18641b79645269a4a6c2e9953909fa57e2b22ce970e9e5a12a69c5f50e7e3a3a168c93705a220fa74bc59f18bd32463a78c9093df202c31086231b4250244459645107d07d61438c8503ea26924f5d65b0bb9167e1b789eb16e627ac5c58e9713d60dbcb2a89ef0b3e4d342c6870d0a621dc22cfc36f1d3e186403380632d1e1c3491290411222259c399801d17fa271c74785df29a6167ab47c6cd0c325a0caa355b5883e0804192835493df515474f89af19ca244436689ef135e32b459195b52d1b1d042058f04ab6b1b34ada568ba53a2c8aadac9ad190626d460b89af195a2a5c52b8a1116fa2c8c6f78dd316ce18843118da117dd27be4d68c83136a305c4d78cad152e295c5088b7d1bde374cb45934d13de2bd427095b493df27bc2c9568bad160a5c4d68c83136a305c4d78cad152e295c5088b7d15ea37bc6e995b596ce188431195b4ad17019c100951113df03744f78b369d2f27ac74b5689810214224f5c9eb1e421d3c30c836f0f9e4d34a4285d302ce465e4b3859293d7465c01086190f9e4d34a4285d309fa27aab3ec4e1111558de33696532c6e00529dcc01d0cd64ee2b1bc78f2b45465e1b794cd232e5542b0dc66b0a0a128c5fd8f98a32f1f3c010858d0c32465c3e7829729121b342ef96852a8e26bc4da89ad195a305c641961b1d1e1cfcb4386210c4659f471b840d15e629cc4f68a332c6d59f64fa967cad0f2c7471b8aeeacfb2b9c51d8a7b2cfa2c82aa3c7fd2a8e2e7ab42c0212d072e947b05681a4da29f42d041f583ea0a1415f567f8cd6141450f5679819e37dab2eccbf164157be65f8b1692a732fc4a951978c32465c3a7965ca32f0dbc8cb94cda99a2ccaaa4c4fd1531465eb2a87cf232e4d6e59a85af16c9465e30c938719220a1cb3c8619270e3244182828700ce571c8cb81430666552464285dd0572140c43080e10fc64f1c9ad92ed08ba034412195eeacfb3c6cb1b52ed866655249768012ab8f19ac2829653230605928cec325233a01a2978c5f12b8e1dd497856798cda07d419885f103b61dd410982292b0a3202648c41f060a0a1c10082be928b0c949328c908adb25142b64f3d86563cf4b3893df0f1a1e3cb2f814122aa52129efcfaf134a19ac9ef4f3d88ba116cb2f85030f1a3cf4396567782860cccaa48cb907f259d6317828d00253ebe33683311f5d59c61999548a017402c7c2566588ba116cb2f456d978215b4b31c1a70c99596e54c814313492ef64ee8bbd27c559561b78710a70f4d349c3564f80421632b0ec0df0b1d57fe2d98abcabf357a403455f180460962adacf1b17dd56462d98ab0aa67023c0488484a8f7175c94d8bdd0b2604fca3d50eb802643aaa97c53b0d5151a68af8834a81336847f64943928615b28f9d265064a0fcc1f8813b23e524a64098928a7c71d0420a8f04944f19ac51353b3901618843118bc117da17dc20b881ea587086c3c18936a56f147433d51f3850e01a2870c9b9110626bc65684172586207a6f7ccad19ca1cfc9a885191d1d31fe01c80370d59307e27e853492e3106c95b49118d9a12946f7870c8bf70ab448845478a8e124426745a9a7aa438455a43ad87560eb4555436f8b522e5c5c2836f28ee17ec5c98c7f0cbe1d444b8869d165607742fc8afd268e307c6b34c7f8b522e325eec0d70b2517ee2d4836f28ee1c143ad897129ba17ec5c645f9a7664f8a2d4c36f28ee16a45ee91f30cbe1d4434e8c7f17022e3c3bb940915be2c9c5c785f91c9610fc9d989d92c3a2be2a04c2031806513a9f1c20718063c329d9c2b90ea2197c0ff915f09fa4c3a8f9cc7f171140564b487ce9a432e1c5b390150f7d31fe2d4836f10ca50943e74bf1863253846be8185014e2f1a5eec5a906de25c465a84270bf3219485645a986de51dc3ad89710b5217e42fdc65f0d3a081c0ff8c03261e3c3427e915e8bf32e241b7875b12e216a438293e317b916a61b7875b12e21c14a3b94690eb6197c34e928d105e42b415c8c0286df16a41b78b97171a2fc42d4836f18fe2e5c36695fe8a7b17ec2fc888a86df51dc1b793b3281214f419183b1128d14f629e93b30cbe2e042d48b8f0eee31fc5938b9528ee2be469083891c96196c4e84d2186de14f457c93b30cbe31fc5938b950b5251dca9789d1195a33d4ab087330bbe59b471291f309fa57c4b2f94871b021eac6909590aa5f14f45c085a9171e1ddc63f8e4b164d545e2ee816b22c550261b793b30cbe) (ReplayFast.packedGroup 6 0x15fc5d2961b269a2b0c4d290671cb20ca406b83892832080451e5585923223f489483131586280c2cd8b1101d635f22c3cb27172a32b465f85df0b0d4e461959390ab030e94528539188be4e4499c4cd98c5a3362aa3c5cd2b955486605951fa4f65602881d6170ba50f461e88db29b2b440c00b8d94aa331194428538ba4d2166a66cd1e92a32307e3168eb297cb5294a328e1892a71b34aa3481988c23ebc03f43d180121e2caf783d08fb35a4c2eb43d180121e2cb2d80090c5a5a443ec87cf004200243c583d12536175c60f969487a31b34b4896850012551c4da8c17135e33a46568711048a216c21787cf00421e2c3da85b90bbe18149a682970be220645f2951f17062de45948afb16da19441fe83a10626359cb0d81dd12a64e2c04e827923d205ec4dc8883135a2f644d78909086e119c23f848107a22c4c78081ab025e336417e551f8d9a0024b42885b2d22177caa389af195a59542d7968697cb551c4d78cad17ca140c2ee94a70b212f96009801712a520663e7934d0bbe1b34b4896850012551c4d78ce910b610bcb4b81dd2a3e1194ac2881916522f9457d4819995a3394b2e95212c1a314c407881915ce486457f569785024e2ab4ac13f2d27529c2c9569180121f3c316878b270e4974143872d2a3e140c23189128e4319ac2828720ad1f2de462a8b4e9d07050c7418c849cef39dc8f456858f9e5a1479086052c395a16b4287ceabd3018caf4434986923d924a9c953135157be3e9965a94c32cf453095eeacb718b44275655abde2cf2b27c0f70079591665f8b1c858b305c72b877b126e0b143e055ff82fe06baafcd59b0b253f367e684ceaaf32f5c3049561980220caaa7c58f0b1a4404a13554b850e3212aa4c60726d620c2a81cddd1375535e0a180809fb3204c7ec549b8c0e20baa49c2b9056a09ba8cecbd710690bfe5b485a5169500ee3ac803b05fe4c8c39785590f613cae09d8f2b233951865fe89b528c151ee1918a03258a409c315862f0129508e50f93869a4b050c1998d24a6534ca49a65409abfe2d929fdc18d16d14fd61c88d7086df0a3c0ed400980120dbc38553df8e7617d474752f182da05bc1ab5253956255e456051d7969606345a7400980125652874c0a5019543263f190c90e59433e3a6954883f70a0c0fd938aa14f084c6405015851a321274bc33107ed324616b87e2944b19fc644809893130b841f9427f84fe0fc243fc6031d7e4ac44178ce31d3205a4a114585944a26ba148c0170b09026e790878f1f75002604d8b8906de026c004829116e6186474f887f29521f3c30193f52b1121fe3e786032496161e3e9964e852300241b789890f9e27a42e9409b80120dbc366874b00423a5c2c38b8116ee2cec3288291202a2c9c4098c9110fe274c4e889d911ea376c4848883214e2be4189954b169a20d4757882f0b260fec21f94e10f9a02ec0b9812516d60cfc034961b225652d42f889a515865694197809aa14f1d2c010946924921f6460f487fa02a21fa648c603192140563a580211e7a405460f87d9105d40563a58f3d26d90a462c380090522317a79ecc030b96173479bc425050e55bc3fb83f69d2f161c0048b3b0c320a44648d54b169925166728941214e19fa2c3c587001118a61fe83a108fd161e3a5802120290a463a580210c06175c2e98835253620bc2c984fd0f9a1ea409f8425294d0a2e58e831315dd07d65458628801300240fa8b88844f057416341f59b66002614881f5164e2dac36696551676089c5ca880b17020dbc5bb86510e462a7c52f8a190b0e16042dc89451f0a274c4e888b51bb632b4484828b122235fcb468da1112621e4472800915f2164c5ee80df2b36586c27e80691e422694142866d064e4bc22bfcbdd19221e343c7949b21d1002645e831328e255b444f80ab025e15fc038800904f532462c98bdd01be566c790961b09fa140ca3d89a50cda433a4f7c32d1e6d0a2e6728cad1afe0a2a4a2cb270e1b177c96b41f58d9a161c1488b8106de2ddc328870d13a6376c45a89111e7a07d4b3b89a5281227ba0fad65506de161c1488b9510161c344e88cad0d9a2e045bb865113a6376c45a89111e7a07d44a2878d0f1e597c0d091d6928b59541b7858705222e54405870d13a232b43668b8116ee19444e98ddb116a244479e81f516764fec4d2814324a649fc65c950309fa0384181894529ae2be43998d4a83eb177c9a6881f0e9e0c141fd81f48e1b0a445ca880b0b0e089c1b7883d10821dd421b89ef02860ccc8aa870c93df3ebc9ef89a50e9e3c84282934d22b10a461b794cd0b0e0a444f78c9113a6274445a8cad0b5e2db45b2865112223a5c8a39686992327bc1138f852b0527be14886cd13de32444e98cdb0ffa16bc1d08aee99230a44648954ea81330843e481412c6d4fee336828f11020cc47cd872b0a06018c399938718a618bc0ee809529253cf6282961b027618142ed4c918522161c113880b107a21043ba84371f5e16bcb3b89a70cd614143988a1f051a51049c349ef8b0e59541b78c910e1b4d342c6870d12ce4564790494599222512148c587044e1b3459e89ef1e7a2ba414889d319b640e2148c80b05214fd64e988b51222163279ec80b166a194474b89d305230a444204e97916a2444b4149efacaa2cf44058b350b0e089c36689ef15d2)))) (q (q (q (ReplayFast.packedGroup 6 0x154c070495b997e47844ad5299969e4a6457d440188022d22b74c59b0cbe1d243fc8699016a0734a8356e78b4e2afab63d6c70dc21b6456e56c796721b6c567440188022c74b638ab888035b9c2f996110802272ab73d06316dd5b966b18ab8adc70814af2521b83fe486ab70c52f0d2d5b7e1e18808adbb27dc5f156db87160e5455656d985661f9ab6bc8db13415b560ff8c14ada753b4b68d5d114ea1cbab63c28b080628145258a8b15de5b1c5b751d3a3a6269ab67c4ff10ad5b363308696ad9710e455756c9876a200ab63c43f2d795496b2a937aa5332e445b68b2907fa4a6456283c30776549294cc3fd06260e240d68ff5018a10e419f8b1319d20ee448c929915c15b164e5888324395b0e55d85a716c55b0618c9067155d4fee5b68b6316ca4fec5b751d7a3ae2d12b5fc89f21ed5af61cf80c5059f0b3c87b56bb8716426a73fc0eb1cfd5ae67ec89d0ad6f02bc0b380e2ad6b1b8456b56b383da4e12a35d46b16955ac6080926aad5f1d443b15521ad5e54844158c1ead5f42b4a4d915ead5b2c6457595df156a392cb55c3fd18915aa65a5964b28d55a9e58f8af116f62d145b18abb087e3fd2b52c06116415a8e5b18b6f15aa583c583537790be50a46019376ad431c1c1da86831cc55a7eb4d8b64ad3b2d1cb4dc5a31669279e4f3922cad33462c00980e697e310e45f85535aa6a2ca2b4bd29b0ba61fe453e866d0b424f0c01e5695aba62e4ab49c2e504855a465c887771731570604295c0a9272ca45a78b9916da2b1457d95371fe9420e29987729ed7198c7b54687864e3d743fc81d529251a0e343868321055a1e0b58e70a2a32b548a88b06a8cf0054a33405f864e017a3b1c65f0d3a59b410381ff261e140c3b18e5900fd1d8e3d88762ad0b168c5b4549f8e6a06345a8949f167d4c86990881aab87570c595549fa93e2f0aae1d5c316495a0e59f84dd16a1597e59e85a316d9595666f8daaaca737841b6563f839200faae5d5cb0b3558de1da8f6d064657543fc926b0cd65692b0dcb492c2f2cdc2d18b66abdf271478255e980360412ac7d58f1631572e2cc8a7d2635526e3b2949aa637174c98d85dca7e70c644078403253a10e49f94e2785e61dec71355c791c2434aab6c76703fa1a72a90cc03104e545e103869ca9b72c946d48acc98f731ec59154af8ab21422a22d31f1645502e5bf8b0f1b562b7298fcb7d161a36ac56d4295803a0a54ad552b796ce06b455f528d840a55128f4c42923d131ee21c8b0c89ff0214a6d4145810a006c27f81450bb90b0e0b4806882fb11fc24082c302fa31ea28cc519256d4976578865115e547a610095e4a2e30ff457b516f810a020c3d64fc5855a2f8a7cfc5052536545c9dc4e778406423260fc7f70d0e0d523b1c65f0ec50226ad1808900fd254eb2d895310a526ae2818a6492a70ba460f859b097e4c7c8c5485597d20abc219484d8326067409047c99036207c20192748ebf502c2cd456f802600548b7895888e714cc2e943d180121f2442a8e7700120f4442a84730f921d7c4a9856f08e6197c3c587491099254e1e887c9001221544d5875f801211cc3e987cd0ebe3e7c32f884da4ba571c395965f051e4f623afc7d3001211cc426875e90ab002431687c9001257a40048cd910aa1f245ca8b4d164e0f443828adf00122dac2f98cbf138a23fc4d28fc512a526964d28b809f8b1f241e887d31f062e2242ac7c900120f44a3b88551711254e4a991e908ce597a4a9c46523d1215632f878b0e9227ac34e88551f8a4a323e4c3d10012254c239862d0f9111ce3ad84728f930f444a9800922e251147cf856fa95e15bc3e4884ea95f3e7c00486610cc63ac49ec94ae9f3f0024a3b87d30ade19843318f9f27b21184a57544580120f444a991712a411d7e3af9445001154863af800919b251163e9856f0cc2198ca229521010145c63c5874924ba3e0c8b853d988c659c403e51719822244a3afc0090ebe45c4239c85b08e545c6004875f22e251dc2b78663288a3e7cab6963f08c2118c9ec475f8ebe1dac09d9484aadb00248b886610cc65114b1f8080a2e3197c3c587490e560a1c9c34f838cbe594a6cacb471f0659724a9c0090c5a0f44a3b800912a61d6c42d95cb1b1e36446118c030c0e182415a82b901c21a743f186610f3247a46ca850922e1254e004895323d13f161038fc4a94f14942ee54a5963254247de8b0293d71e2c3a489ea92a7002466c89530f9d508e407956c92a71f343e983d128ee27aca528b8b07a251dc75085df2d06254c657960c9d43175c2c98199294d27ae32f94870ec71cac53a869c8aff300c3b1924c87a315fc1e8800913d639de7508b891cee1f4c7584e77851a1e6423091831cee1cb24f5c00923d20f44004857f08c2118cb2f89eb13552646281958513222f52904c503284527ae00483d10afe1184231965f0fa621345c441fb883e07ea426c5032b8e27aa2bfc3d1001215fc42695e924123a82426c3d1001215fc42d95ef1d4221345c482e1269e172c95855ef801257a65c495cb90b61e2c42755859e42594a2bfc3d10afe317a4d2cdab162115fe004857f19b1161e201880f195a242494e83d30e6611e22bfc0090c5a0f445c485870fa62dac5ca897f12320084004878b07a22c9c5c08b770ca21b347738437183e58dcac28af92bd2) (ReplayFast.packedGroup 6 0x328e07e8ca2898f14c4263495589e65d7c4aa93fb2c3e42a44b0c32b140603f41dd90270c56466c935495592aa2566aa487f712b2050cbb58cb907ee59d474149598cda19ac7c74955aed255243fc8e612a965bbc8318f3d06660cc492f895512c2256490b8648aed355248ac87f91eca19b47c780f702865dac2cd8cb92cea3212bafc4f32ebe55e485493faaaf35da4aa4d5792a915da6bb397690fee19ac3368f8f02865dac6428e8307e60a343178470aed720ac9b584fd24fd5da68ac87f8aecf0cac73083b91eca19b4bb187ab0286040422e8cb92ecb02541c15763807a00fc1c1575faebe2cf42d193faaebf003c8ac87f91eca19b47c780f70286167465c84c2a2b30cc41998f8f1e7b141479e8bd7104e456279ec7211e7a3922a64d2930b3913ce27988630cbe3984baf91a71a5a0ccc198865f005620047c794770a0a128cb3694c922c605c409d81750bba165c08d575f89e6218c32f8e612e26469aa64c65f1c4a5d7c2ed44f389e6197c3a8936b299220d22e7c5cf2add378e6f1883eaec344c440f575f8276458a490c44510163c4c69f8bc127662fb44e581ab082e2482b18d1e113f54ade95b9630aebb117c4f7575b863a21c2bacc35307ed552e5b296a316d150e6a7c8844a19f0c94336828f2a9650e43c6801502820fdc8679264aeab050c74197550bb95d5e5c18b7917322b843248b12aa971e3c1469438a54b17ec10582b919093cae19284231e56552c626803f00fe01f401e92a49e57300c68d87571e55475e8eb8b46ac3f587c5cc575589fa499261bc773210630daa93c5051c4a59b4ae89527227d5d4e03280630edd5d4632f832503fe0dbaba7c063040e311ab16c3c12e9d13ce32f875309fa5744b158e252a4e13cc2ee81432c595d3e192926524c60d5c10380d900d15d3634e80210d31532660182872ade53242e7c5cf07e9473636c91ccae97103c7d65749a2aa0a4aba3c41320390bce22082f309095d0e2b49742ae8b5bac925574398ae1f12ba0c3b91e0d5c763818bbaad7f0c441c5971d2d7d5cfe319973d88c6214aa4dcad1073a2c0ca848311230142b642c90ad29364daa89ed13d1a9d5cee17987c0aa935524417573988c65cda40cc8190666050c8da5737828230849ecc0830c664f64b9ac50502c920663d1828d103219acb99c5050e612f4e31891ef0a061e845e985dd24f6420c1f6872cae6349ec841457f90be15fc925572f8a061e347b2888101015cb61998c9522aa443c05c50a186560e048508386ae57210441e84370eea3ebab5fc80b062211141c596beae53020c0a085d70bba14947a0927b0c2e0fdc0ba92392e52142400e8292ae531414147807cab6f56dc58951d7a3ae2d42b93c39323015c96383914cae47203c4098b989fa3204c18c8fd084ef081490d82768bf31d442fc96f728ee1a7213bc27704e60b641214bbb8cbe2eeab90c3bf1e0d1e662328798ae3f0b9c42853e5876e4f92832d06516f55c761909180adbf1c24b6f571b9ac62aeab8cc7e50a5b14b43ef571793a23e12b88c013002e5c423ccc85d0f322142b5cd6b91f095c562c1833eae270f0c7715711802a26ca7f4c38b01320cfc0f38fe8ae1f0ff41898d6314622aaab86c85f19e55af600d801d06695ac621e94e0ad431ce40f78c52aca3104cb5e52579736495a9bec3cf26f94eae08193aaab17562c2cc414b8032052aabbc0192d611a0e3428682aa630cccb2854cb8c5e532a7d9c4651f6544460d0911080b70cc402d4f378eb23cdaa86c4d52a1954a63359530a8230ef4a08538d8aea4e32a12c7b52a514e269289388a5ff0cbc97f5013a84a404a9f6c79b2cb619949058cf9109e18dc04a86cb122a0b8439894870a4e4c12976c39f27d9011e9198046863f203c18f5257901e495a795cf2b00d148e60a192ec864300dc1904f93812248e2769d2331da537066e096a093cf0e2c4f349a3901e268a70ccf931c314d7e231957682974d7c0a54e2b902638aa835c81320d55ac619796b09c4f1b3c71346838cba1a0a162c6cf058907d652581f4940f009c50356518fee59429abc55926ad55f6192957ca3f3005c8fc4fb38f4e3ecaa37c66928dd4eb68c593aca223020c888533f80ce4cfa998c21d2661016e147805a9ba71b446e9514f864a453a7a3c3371e8d15be00b856e932318c44c852c38daa4b0aa7ec06729f9589e2c59626aa1b199ca865639865a58e2a0ac01d2829327e4088c9ea7a34f4408e538d901a4e3298bc01d262d4c76316931ca52f0c4c94b4d7d862235f2807d013201d5c2e3029606a8f70ecca3d409b80c6026a40cc7a3103154a63509528ab530c4cad4496392c64a6aa38c80f28e14e2615e93889b3719a46cd53378a664cda97ec66325f9397e11c8e5e9f3719b47cd554d879e5532ab6c6632ad94e7e193939ea607021c9814de78cba379aa44c8392911488e24c9222a4a30af49285709811e024424350a58ea24292b83c9ef045211949d457058ef6477435557038ef22f02b80c4470f0621127c1c7491f055bfe0508c6eadfb45b4b0656fb96622ba48958ab2adf3197c3a886972da61a62b7ad6f516495bde32f87510bf21a62835c43f1c9641aca7056f5887e51aab79caeb25965292b78cac71fea2bf2b77c5a715815bb642f92b12dd7181c3048c0319c620c415a85538fce)) (q (ReplayFast.packedGroup 6 0x27644418e3d0eee3974a3b8e3b1dc61ccc3b194449dc7536c3df856922a22db272ec80110c65bdca224e3d96ca53cc56c937b157938eea3b96af288938aeb4a959f1c565d7cb6387772ddd35dea058b248c27563c5a295091aed17e65848dab15ad11ae5668b1f0c922bfa0bec401191a13cc0be948329ba2e341e088070e1e0a5632f85f882fb100464684f32b9618642dc82950e1e319caa5849113a623fcb1c96951c5605f4b524295991a13cc20095cb0c3212444e988ff29e2275472b963900563e34235862f1c7631b41e08863100e51dc7b596af2a422e1c30994f916ce15a43df87c50e660bb441a9469085610a429a81b1052a048cad281209c77323427984012b96186424889d311fe53c4acf85a31c572d1cac796f29b8f11141b44a07ab1e2ad45759129163115de46281f28923573c71e95ad1089100664684f32b9618642dc85770922012c2008a070aee16e427995cb0c323234248804b0802475c9fd951513a232b42d18a608803218c38382771dc6555c1c492992912545420089d313a2276432f88f5195a220cb0683dd2aa6317471d8bcc8923218c1e1971318da20249fd86cd0922281e5958b8517262e64a4f8b7a912b2ad41ca8b0284ef1c1c1df82768aef281c64684f32b9618bc30c8577112a45d4264859d020a15c46e387f8912b3c1c1df8895163a2dbc5838ab915de397421f96aa912b59d4aeb89d911065b9c55a8b0315d62c640d68d6a8aef281c64684f32b9618649898895163a2d945a18a0515162d8c5b48b6f160e2ae459888131c7a10fc8ff8651072a0c6484d87231282274c6bb857711fe466244ac4f32626281cae58245191a18642dc8895191655546fc969b298e1b3419b85a70eee2ac49298a2b155e2aec55996cb1c55225644a967596563f54b788b50912b5aa444a8b4716061ddcb564895ad4e5d7c8ff8894a6271c1cb7c4a0789e6572c64686190786201c7838a072c3541ae6b88aea940f1b3412285b9112a0cdc7b696830d9a41ac58e8b651686292c5b18b69160e2cc471e843f0ca235dc25789d31fa2087c45a867f0cf61ce45034e2b895e15a49898e2b0ca2274c10f87391fa222d4503867ea0d75a74366906b2b1e2d145a58b032a7a2c643bb8e2b10261ccc73780210992167451380f7136541ae83594c78b462ce2835d559102638f421f89d3116a25143288e6f0992167407b803d1222289a4a2c5a316652256b418491163a2d945028a8b16c624a45b48b0716622bbc71e843f0ca235dc73789d313a21c8c26588ff12122fc2248c945168e27f4521958f168a2d2c5818aeb163219446bb877710265ae410f906b1cde12440558894928b5a6c96a817d164a2dd4af091711536296c50a8b0f16722bdc4098e3d0ca20e2c257872313a627444ec894511fe220c916851f23ba2f020bed2d52ab238f44e989d113b223d447f8ddb1212220c80b843f10261ddc1fe906b07a628d46b58d7d01323bb41c581ab014e0a7c0be4c8da98e00ac646886309e633b4ac5d6752b15531e6468863298d5bd63878806addf0184b61cb1720322b32b3ad47b01fa0eecabb80e6991b586c2799675191a58dc3878d932b1701847bc4c8d877213ccb3a95cb0c561864a1c8807045a5b0cac58f6d064632347b281012ec5562eb5395572dea5d9cb778b651252562abb3cb471632204cac556efaebe5bbcac5575fa9e62af45798ff51641562e36687770ca220f44e988b51bb6244435484c9144e1674ace83792b155bbe4099558ad8703f49f2859d05c20ba453e92930e6159d6ae5862b1d6e197c3a896f90ff258aca3b832d0b961a7460482b91e193a367468b48ac735b1c5bf8ad90de62cd2a8fd51f220558a614983f4ac3f0ee477152d38bba4b4c2eb5175971a40544e98ddb22ea2d1c5a289bb169545d6b61917513765bbc5b455798d522df2a65d4bd166d50e6315862f002a532a88dc32b08b6446a97dc38b07262b2290bc8350a6a4daa6b8c38b1ae147e6101869ea153050c4b0810108b602e41f9817301d14056b23943889e713cc5a484f32c2d3a362d18b36986f395c4804a358b462c0244cc899106a13e49b549598c12300c65a8f2692ab29c42ee44f389e60c947b68d2d0ff23d9479596292cee050cbaa8cb90c5e47e400991b7051a3214932841f09fa30dc39644f389e625545a38b451696475c5a887772af22b444ac86491cc22c0a4aac4f312aa205c9fd85f3215228d4335866d2c5259dc0a18cb923f23a3480a8e831e82302a80ac14319721864317961f00260fec80a51f988b611748fc4f3d857200ba51ac4f321521c3c4aa881710c64fec40492fb242e3cf43999731146a440c315862f2c72549e15d802e946b3a3451a9102a5f742a42798955102e4feca9392fb0e665cc41dd929b1d1a28d630c8a34a153255440b886309e64fec854866b0cda58a40a18cb92526050c65c97670be6003c2cc859d0c3218bc8c5828d190a0fec831961f902e202c70d9514a1532554279881721524bec27496672c514bee40b93fb0a0a549c39997312536176c30c944102760a3439882e924be0fc41958a3520c5497e15e8434a42f58a4b3b81431972130c2cc859d0c5e462c1469487190a466e15e8c36a153255440b8863001d28d640b8a35137e320ca8a4f3d851e2a64395850314fa1ec417492fb0b31) (ReplayFast.packedGroup 6 0x87460b86ab0fd2378a929c7e7190a0cc403f522f8db647927e7c3111f9d47feba9925e9a330ccc68c51db843a1ddc6f14cfb99f6476c59951ef84f20baa8edd6b516e1474e405884101e63c126b4c80b1ad145d658f8b2116562c940c68b28a2a3197c14391630e5d42b63878800a1533adc34b852700d1418e03385271811241640589049c070c447014f97957a2b040c68aba9df3060c2404eb78d360aec34b4e83962a56dc5854e3d86220e2cbb04cd997a60504b388c2100f92f4e04180852e69085e018821710ba26ce66c8800842f085c018862d2b9626cc71e8bd32c3538f6018862d2b9626cc71d82171226118440c8ee729163a7c5b9877516fa47fc2cc84c90d52376c4cd8d209c77021460884632e6e45ba6cac0852e5126ce31688591d22214cb9f84bf0b31085e018862d2b9642b4a23910324f6365471d82171c7a4f644894217806218b4ae590ad220649ec71d8989052626ccad082171e82321271ecd2d23de0fac65c4e3ba15a18b423088192ce22624ad089b29b2b00c431695cb1b2a1c1c54a86129b2b511c856862d08be3984b3896050cc20102677caf315fa2bec9728af099bb0194031877299af284452b8a9717dd29865048a4f151e2fba4d9d4470ff20c94104869928ee30224c4c5330edd13ce1c78dea82fb03f41dd9765204d00c601895cb0c3205f42799377131226ccb4194891efe274c4e888ff195a53c45308d9517052986a448f7f13a623fc52c85a32b1e2b4458183932949296658e8b071b562b52503cb2915c236ac58949b382fa377c279498982fa13cc9bb80312b9618641da8ddf131252a44d98e9f28f64b040ee88070d9a281cac48b8c940f274c4e888b5195a2f94b478a6093670ed4702498982fa377c4b0ceb72c6d13ce01895cb0c5618640be896109e65c3442f89891366181c3048c032dd60384671870910620ad43f1877529ba01842358b20936720cc4178eaf19c605a42ed8509003600742508cee89e713cc4d3947529ba01847b392e9159a2bfc8d98f7e934f1c2454a44f3aaae524ca4484f31efe27444ec8cad110658442f98a06931300c4ae5862f0c5605f442f96ed25621c2460185cb0136558a4b0c17d1c5600c4015958a92ab0c943fc8e5d0082050cbaa862f0b2e004c05c834f0fcf26241fb405d97062bec570805d162500c6018896112d90a463f387dd05ba0c1a10bc6630cc2547c0209592806325844aa821705220c940be857f006239747b28e3b0c3218ac31789a72d06202c4d48b43156a2c0c44a9711136606b42228d3f051a276466b8c84935326a43b185ab157126a63b18b30934f5d5c4d490230eea0a3464292650e9a13f4396496192aa085c0be83c1100e1c0cb0d83251cba3d9451e8401819e3e3a148c3250ff225841da95772582073cbb186612baa17ecb5b9758842f05f42bf895505222d445b78ae315fa085c4b09062842f2e642098b85167e0e745a88b150622085c5bd803117190a46200829112db2d24218d6e716cd10061488b4905222d9c4aa817d0afe0a444b08b8b28aa17cc20086191c7a58ea200c95502fa15fc1488961171617cca2a802b220616642cd927b099229f407580f701f6177409d8ef9036201a409185330a5e0e242188e9f2a02100477189bf15e62b249988ae888631c0c1808696852325540be803122a245d4218829112da2d1c4fe8a8314862d1455a8b03165a2bac9ac889519ba111489a90f692db00c48a8829109e610c47ab944d1f2e405c18885a70826296455e821715650a462188e5d06563d941488b4713fa2a0c5218b45156a2b445968aeb26b226cc66e83a9226a59dc21b90f685230cac7b28e5d1d0618ac317896d0b4e0a4485489a692db18bc315832b245e42a44b64e8386563d947308e5d2d2e3d0474191d2a2eb05f48a880311cba2554015896122ea202c92986190c5618bc94c93130712476c5688b0325662baa989ce5d100e2014b4c87d3051a460c5f192931f1e4b9e07b859ca533202c5838ad525662bba8edc5f3101610042228d3f25ce274c4e889d9116a376c656888322fe4ae4a998a3315e62b24578925d15d2337439f91db260e315426581e0880317cc5848b0115962b942008cfb095e07b420992471389494e88185990b3649ec53e80f701f6508401e85dd0cd604eca1d5175969e2de459e84af28b1454642f9548a243040c8c5495582fa1c244aa8b6f16a22a54831495582fa1c2464589549c770c947b28f6d0ff25d54b97807f00fa244a4aace3b12aa05f27c6c44506220e2c86d4ee38622104c222838b213632b467489412e2a207a71ed50f13a125563848a951c7a255272ec331224138f642f97449c7705f4715c3b9177d370e4e28d64991b104c624495589e61d8e3b18b2d0b4e2aca3b1c5a32ab9184e2cc859b14fa2552018c65f2e3a1d24a7691831b8617742ed9441006113ce5a18a0514962a2c5b68b0715722bbc22283112ca112463b5869688032c4c14acd6515c905f62798c8d080205f414a954b09222cac7ea8b8517262c545719525158d12462008c8d052a552c0be84f32b96186424889d313b223fc4418d771c7a184c2d194f0852b100464684f30ec6520ca6e829517191d8e2008c8d09e6572c30c849113a623fc6bb8c8d09e6572c30c849113a623fc20094f12c7205f44ea8e571c56))) (q (q (ReplayFast.packedGroup 6 0x527e24b9538a9232dfcb1c8e8915b14d2645a8ccca41318c43d085032412177433594d682db06c40b69348a7b302149ec5483a2624842a2ccb0716022b945848acb0ad21cd48a4899b1d11511631695ca866b006c00e83351ec94ca60688590936749cc06e83c126520f045d28021100d254e4a989b310325cfc316884f0f42244a8cdd2d5138a272c47a888323360f729e2c3c51009254e3168952a76b259c39689670d121cc24d9c9b3010a021c3188853109e12fcab55243877e56d24bec97d203126ce92189b30f5a52dc4275369ac262c82978c6890041490eb2d82e92bc548e68ad8968a35b12ec9f5519b88260cf2724c6fd1c9145663cf924293571e744d54309982a40d41048067061144fe11883b91fe63b42875cb17164a1bcc5664f3f8e024e0a4cfc217133e00826eacdd5147933663cf8730828b17742e9816b0289004e10b801f002618cc231973f283a2164a4e814108c618cc04182dd064a175c66c927b2c5139263c893528027007c3168012990b2cf48218b6c910b19a4198801529221e9ca224013803e085c68c8013190a52744424e1b93323a226cbd2f10361221610b86f9002629b40098217003e34644428017276a2452442c01f042e1e940408bc91d2244fa009c217003e346400c81431816004c2ee87a50a0613d474888849a33118497c4c85990a005410b8669003e1e9426b86c2990b007c10b8a6d007e310c7df92f9002d310e3d284d30d8530a647f8d70943711c416e401f842e007c332961a9133020c03e833305b9182662180148adf202c70d883c87db17ec1fb401f87da085c00f86fd09d215bc621862f002917462228b128adf085c1f6801f0c5e1bf42748fbf0ade00fc00986171a3115be37e84e900363922274c55b0abe1b0a00fc4e9003e18241f6862f0ff215bc8ac95488adf085c1f696671c925934a7793dd2a1a52ac2e88c2907ea300c2b7936a8ba3085cb3385cd0ba22264251899f8a62267a2b7c4f90bb5007e10b949d042e23cc30483ed192e1b3438086f9190a15bc00f81411b2e01f428290552e621ca401086b7144d007e0098017003d15be906879f051a1cc42e885052336494a00fca1b122a4f1481190eb003e1dd4405856f23c932161f68217192e1be447986191cc22bd45c59455190a522c5e64e49a7ba502a6cbc19f03425cb26cac81f0e6a523216ed74907f10b6616e82d90d8932169b489be8c2f0b7c17186c48c130fb410b80872cb2156c2af86c30e021fe47308a9c8aff0e34586452b850e1d3c39543ed842e0fb42bf852b0cd2199453681431816173c2ee927b010e13d430b45cf8286173c605452b842e0fb437e8c51190a14ac1f6857f0662085c37e86091f7d33667a085d69937019479f4c85842e0fb437e8c850f264c4c36185dd09a6535a642c3ed0afe14ac10b86fd1f7e06740a086090bba0ccc03e849d1935221693d86178c2e0a4c0bb8c8487db0fb444282170cd2199c04081430bba155404380850a564f0c238488589d222125d9c5590aaa366a141c28307ed221629583ed2cce1fe45d9808087db085c1f6866519b2520c0a185cfa94e22121f6c5cf042e365437c870107da3924198801d042e23cc3049657005e019c93d8d969c93085c6ca86f90e020fb42e78331042e23cc30480152cae549c9064d958b9e325e43188008c1323ccb9443ed8a5655d410b88f30a56325c1f686090b9e17742eb852524f63d0428491ad093a3924a2c43ed842e1be42e7852b1b2a050c1f6950725365cc45f14d95842e1be42e7852b0bba175c29285052e62185ca4381752472541a64bc5cf0a56085c7df8c972a02050410b88f31b2a177424e9530992f050464b4fbfa816025425f86c4992f085c47985d70bba3d0429285050c2e00fc0ba83330fce48e22e7c217294a14ac10b84e90b9d182617487ae8b9f599c2e787f91cc20fac2eb85dd0c12325cb26849d28b20ba4724c2e50d95325e1f48e49264601f48db45cf807e1fe49bb83eb0c121774724849d2a0114ae10b85cf0dfa15fcb38952118a252742bf9671042e1bf464b803f26ee3efc24e81650bba1e5409d86c50c2e0b64299852b0fc100fe01f80410d8d4dde2e985d70282502c24e8040992f59c4a8787891e4229a409d8c969f7f15fc93d82170dfa1b1c36187951f7e0a4c0a088f31e820fd25e4c4d31791336653682168b9f085c9bb954b0b9e59c4b98913f2a423364799949e99b3085c2e796712a424ddc89f954b2e623364a4fc4e924f659349ee84a30a4a185c91394ab05253366b388cd9241a005c00a95068b9f085caa585cf0c0f135c2cc45cf8c0e173c332949e8b9f181c2e788852a3d552e605951f2a43199c3349506aa3f1fe41989330aa2b2bc41888b08aa1f59c466c920d002e00540208aa8aa031b1c36182e70f5d4f3e380822f0d8d2aa69e78aa8a94b1994a418607293f22145365483842e302c53654598f5e52c2a26c4451bc55116362823503a259bc9a945cf8c0e4dac601860917ae0a1c2e754218eb220d27a2c3b91e8939265eb8e48a8171b1c7df86c2a6ef085c32e94470ff20ccc998d3dd0b314c4e2ac85550d854b96362855d0d8d4b061dc911a9f2f3e5c56252b38db636a294ccb8517262c5457e8ae308260bec10e89e680bb2e0c5cc8b9116262bec02e8ae12d224bec18889010db6) (ReplayFast.packedGroup 6 0xc0c5dc45f98bf22c7a5cfc09520821b2a53ac73515ed260e58e8d751561258ea5a8b9f15f1244e0588f8e903317c42cc47d9ac4e41d22f8c555093a4b4a1e8d16f0332215a1e5c46104fd092664787fc828b51a48af933c816f3abc41a407f8cce19a403f408994622b7a03ec62d179202dc12488190f160f441e5896300fa051432f87491f062eecba78ec10d321caca2f9485011229d203ec085027e18149a686011e4217c407087e105560ad41598be31c0201f20a2c96310320f2c05b824907a22f243c5862d0fb218149a68f21122617c40438503028a02043968f9501ae29d4ad7496390320f2c05b824907a22f243c5862d1d2a3b9c4b189830986244c0ce8c7c93071e2c5ea85030c0a4d3498e8f210a9e41ea489cbc90c5a1e2c77380b71306244a09fd29b0ba6175c27e81351e4204fa74ac65f0e923e0c81986990e561f8453a830313ed1f6694d95390fb1260e4b182db2a723a8430286011e4249a21e5c0b704920f445e4862d0f164e1c74a939700ce1d3c29580e10fc21fdc15a82b3060a215c1e58982a11b081c8464e958f42140c4409208903318b405b95cb179218b49c3921f103202dc74a87a12e72462c00b94e49d2b09245e4862d270e3a5490fc6030eb259a240cc0b70c5a2f2440c95caa34709e4afb515dabe60f6288ac7f307a942a655486dd0dbe197c3a4914d159d41ee39682ab0fc130fe36b86dd16712f26124911483fb198c0fe869895531b4436e8b328d671b5c3594a69996a01a441a82b90d3126461d08a68910b11949f246b38dde2cd2318cec920f505968ae8832816f18b405b941d0c62258c0b286b30dee5ba2359c0b702ca19944c8862d283a18c44b1879b2a721acc3028f21290e3acc9d646b39d4250720b2c0b70c6218b40b29593283a19945ea85d71d420664aa58fbe82cb02dc316941d0c62258ca9c95a0816f18b40b2865d016e1e4437b8ee718a255d47df40b782ca18b444287a50f4e1acc05b860315523a6c98d859a955322143169530816f19743fc85d30bae56c4a5780b70fb24f749f846b38cba1fe431694470666541c25d93370d66180ca24488582ca18b444290a91dce19743fc862d0ba6175caa48ea1033202dc9d6954b248122163168249298a3a5430186b282cb18b40b287911dce221404195750dfe468a442c62d110a05943c88aa90c022ecc5e486670c0d2ece316808709ae527c9e18bb297933b9c04a86050c5a1b2c26a95fb25a52aa60b288850f223b9c31685d312ce3a82442c1650f2218b468c8c112b55173e5bc8afb1ca22b820b2c1650b9e18b43d2859909aa181ea87859a8b9f0594a40862d0c0e18b4aba8249275a550c301954882cb52043168d1902ca53143d285cf2a4222149a68aa908c6050490f933095531e945e48c3f155122162eb937702822212a62c62d1a3209246088e9526a6180ca6254818c5a5204a9886030492219cb2d55ab8c0e4eb2a98c6b70b31520631685d30bae259c35995310d6e4fc4a4055318c5a54c2359c62d0bae174c1248d1918160504ad595070d6600543d28e94ab43507475095938f3642a642782490c06219a74dc65d26263a6c34b97532151562e3778b32aaeb0214a5b55638dca2ddaaaac6670cd201f2a57c01d039a52bc293869caa971a3c01055498ba6021c0418e9b0fb1468e042819908ce4b4c2ee801d0cce12748d155438f4e3a52a98cea110ad549e3d99176aa3f2c048bb8aceaa1b356c5834bc98cce2f2400b54498492005c433973e8d67550c3fc86690d665a2442b8527289153be5778af71b0a2ba29ecc65d0976511c9ec87f882cb3464a9c896728b20592a62c5d318164902a2cc66718854cde32e94470d2e3adc3fc93372cc24f66199803ea4834c4c3349240a4d303843f04e1b8dd21bac5674a69882642ea117c22f2809184e2d78b368b0f5b2c5584379a84e1632124c6130c5a166c2cc84d709aa49a442c885d14d2543c332879b18265074187923d016a3e3c21b8e3506f202547df95a302da041498086f90ffe5204399802b0246177c05d858717222c4c97d82488b0f161c58792fb2989161e366945925f64f64a8694ef15ce2b242b485871c35543e98d850925a601949364a698c2618b42cc84d509ae527453485cf1f1d29a6309863198261e6c3328e5d10320ccc9048a690c625cd28adc7ff0042456c3b4550d960e4f64577550183561202a77cb0127b22ba2a6bc0d714d9107e1929511083e0ab41fb54b790ae066496985dd093a3d7aa52c08310ae066496985dd003a199c24e94b0a93f1e94b67548390ba3f9aa22c791187529065208a6ca7b30c442099482a6bf11949b85103865a51425d9cbb324f9408e6868d20976756ac5d996888c2718b42cc86132b96117c730849f2bf909265708b791652092457d4e7b83da0ff418993849c770cacaa34d2595de254e55685b115d118ce1ce8aaa8c6318c431980168c27254c42c94450c26349440c8e5d27b248248114d2592a621645c58613a88a18b42cd895310b2217471d94b70b321324309910314fa26cc69285df293e511c90383011f1e1fe425d935f061e164477380bb0eea58e45be8af508264b2c19f976111ee1fa473d549f8b32527c2c880bb294952de40c8e5d2412462aa52d48b2949529e2098e3ca94b2c3457a913188264844188838b2261)) (q (ReplayFast.packedGroup 6 0x35f4054851f0ef213ba01dc7012cd21ffc38386cd10b258a4778858d2bfa25a475a882b104e490c10095b92bca1fdc01d859b0b3a18647b784c914fa1ca474f94a90d0e2e34a7c96768d0f2b1c55e8abb15822ac4aa68e6e80773bc42c68eb50e0257f4b3487ff105656e43fb82012bca012c343924312d23d2438386cd10b258a42b88083033e090c2cc826f099200ec74f8abf29522e34a7c9677263a392c4e98ddb0d522d5c30e8b64acef3dfc4e98ddb0d5259be5b296598b622cd2778c7012cd21ffc38391072cb23bc4191966f1d6a20acadc566facd2216438387ff0e02441c08081032cde1664191858f01be59dc8af95b900d159de1918531096e008468d97630c7227bc0438ea8acdf410424b8c3d0082182c298808713de346c2374ef18e02441c3839659020259bc2cc904100ca182c778566f8e0e259c88b8701220e596408196690ffe2164b1486191ede18e4043966f0b1e182c41384c124ee2edc73094a9171a2afcac489d9110659c4b7d967722562d9ab3bc5b115dd59d61cf903aace32c742d88b16acdf0404025802d00ca018c260927704220074107826f06f61fe288bd0750c06445ab34c801100a003c3838701077e59861dc965babfa441cb2cd6512caf02140cf8c3d0b31594679181050b1e006cb26c60b098158a6384960590be2002afec59127d602b400d8bfb8b36580c2ce4a27944e2fecb3f490f8e6e243aafdcb15170a087473955f7840e01a2af9c1ed0dce1cd483655f1899613345e2525796de16cc92b4e2f96d22d945a989951c5e2dbaaf1cb4516aa17845b155d7a2822d7c5b685e1169d4f9e42593e6859f104c16743d7a4a20f5aae7c7011005510e7148e4a8a134c4c28442f188fe1204178944289471fdc25155bf8a661842adbc6350b31002603e8008ab634504adf55af967e568456385b116dd56ae0bb858eab43481c015934b81be0f049a5812298670e4c10e8c331bd1564e2ba8b60ab170f0c798549fa93e55d67988216a93f0f0caab54678cbe2e32a0dcb510b1a201c7fb94768d6f197c3a896f92836157435b87b114fa5742a0dc65f0e521cac24e8a7d29da1bec34e941b13ed03ce7bf80f32c21399e20982fb1cce11fa8d8c413088a45fc87b89cb11ea23fc441833d23624602a2cc8ff21ed24d649a858ca773074c3fb92e50d8a1e7c38c905500294eb6593929715f1462e2cc859d0c6a18dc05a803d23161e8c727533d8f421e6c26153378cbe458c34e820703fe4c3c2928068a63b180c58d928f8c3a2c727e2cfc5277105fe0c0817f06d149ee2d78b38a4af49cc56344eb96a213ac5bd4e9d83da2dca63ec395158526ae3a78e9d0fbd26261038698802f005ca3349158df64532316c203188d181e22f885289eb1e9c42744738cba506a03ec07d0c5a181c99e8217002613d4a0e847318fa24544c44473a67a18b403e821709ea5074a22931d0026181c2398989a51e166a239c665122a140c7998473135513d6316933d00fa085ca22931d002613d437c865d1d361fe42e985dd13125a1a827cb4f16322c0c5a58ad1080637b48f0882098fb01f410b865d0df251649728c7d182a413cb1f498980fa4cf410b931d09ea1be474d865d0c5a174c2ee927b131204d4b70806898fb01f4009949f042d13d603e933d042e18b427a8c7d266e495c03e933d042e18b427a93370f224c740098b23275a049440c4ecf9d9e2c7aa91c7011b3d52dea3c8dbca94b10e41c58364a75b522c58693f317154cde42b8467010a01f410b94a5296d13d603e933d0026085c303862d266e548c42484f52759548e99e807d042e181c3168cf72a454cde99e807d042e181c316933710ad4c7603e933d042e18b442c8e9110a61e6c63e807d267a085c3168e910f36216467b86072a453b3e7678acca5a74eec8fd497d92fa37a25d9c14125a513d604284d7176613d498e55638cba1bdc361554b966a406456c55498aba1662835d06b1605550e11591c2aa0f577ca83553da65a51b252cca5916c93ce61af8f3898fb06740cc85f118f9495e9ed93bb18fa355497f93dc97372c1c9bb83688a7b2e6c29e9256a9031deca40550f83a208eaa83cb4315d644a455a4915a83a1e6c33284671229539610e8256a98b04bc1ec52e1a31e4b82a57c2ad052552061108936a89308c4a0253f1a00a0b2c1e945d98bb22c229f2c6ef0de22b3a99bc7a52a4549f6334822b25c949b65e58b8f16ea1ba459c4bcba66e558c59d477396862f2c5b146078c5a01f499e821700264be43d382e118763a4430386651d2a521c39886f92e62149c3b9859b0bae018c9364607a67a18b403e821701061e9c00992f905ca49f40438606903320642ee53c3893a166299ed33d16d601f478e45a5a78616945b28b07273a2d8a9e1cb4716062d149cec6d12a094bde32e92f6a6ef2c7421c8b06a67b01f43e753378dc6562a998cc47040601a293ec01b0cce1b2c24e927ca6370becaf84f3588063cd28acc6650e02456294dd29d163149a65b286dd16614906554921f966a48263748b70a3df0ed4191939ca0f7543458e4f9585da47ba773d53d169518c64198631105d3a8661f8b350dde2dfa74ac083010e50743328fbe9aeb05b408d4c8fa4ce1ff22f8c5f10bb92fde1498a8c84671194119832d070d2f565398bf714dd2f263688b7c9773) (q (ReplayFast.packedGroup 6 0x10637e804105e2329c5b742f581c2019c18342f180820bc47568f7085e33b0c1e080411d5a2b1a03fc0630c29010676183bf076a24a440583c107123c544ff86fd008201fc9528a0514962a2c5b18b0715aa2ae45988b53088a4e5402286ed138a26fc4e58cad116a344447f8c8311060bd469f8cd10c32189c2cd80eb21360db43f882191afe2f04178841717d94a9676180410782532c52ac66511e507d62d88b3680ff0c9440588f328a201fc4e88cad103e0fec53692a51c0101fe4798665064a514440596470cce210441f86190eea54e403f80d7254a58cc5ee40419d860efc1da880b07820e2478a86fd14aa16e40fa80412b723dda020cf150dfa206c70c873309ca19943c4926f008156e641c8fd51016272c65688832d8256e484d8aaeab7320e47ea906683eb2c740fa8ab894ab20e476183b51faa202c1e083891e2a56e4b228b1d160e32b452a55b9ab722adc55895c58c3a4b5aadcc5b112b62c5aad6c9bf19063dfa040cb990c3a2d7a03fc6692aaa01fc04093529e2b1bf468e8f14aa9b3e9c5cc4dd5947a02b46ea4f158dfa322c78a51999906333a78ac5df12521bf44de923d0b1e035cb174929aa9a1bf4633876280831bf427286651eda396402041f5960e0c641ca8929272a4b5cae289c50a9623fc8cc8f1503e9553637e8c6727d726a45a15395ac8a206c3998b670cca1e2490686c52a1e1caa950c32510be492c211883119c651e41f6c16b07d949f61fb83f1033246da7eacfd52a9a56b28a6c5e91691309e2228b0493ff33c44ff81ff20f21bf432e8c47064e51e43e5961d20f927fe37e8d1d229a135432e86fd2ac6309c4ff51799e9201a269dc2d91a7527fe32e89ff2ac5453637e865d1cb200fa88bc4031041309e61387cb2299443e5749297162d3cbe8838c3d010a3c8a6e3c55b1c6a5d9266fc3112b7132967a88b992d2220f2625d155221e0fca614cd3f088a084661489d281ff202c96a82110c32166c0758c4b2c22177c2c7911f017603fc68a8687960e187458240ff8d0e329407f4c4b938a57944e542119016084405d858f0bbe03ca016c02d17d7163c2c8852f0982006c24b8fb9020a11a60cf8598805b11a430c85990b3602b49f5802d092e01942604469900e0e24058846917d62e645b68ac516262bec0d6844519be12025f5cdc711ea27144788c830162201c1c484691ee60914692880b1896202c2708d3f1a9635944f88a77155e2c1c39f85f717d64bb26e3c0b1100e0e2405d8d2519be3cbc19f44698176246c48b88f5190611a46e38afb25422b926e3cdc71e5f0c447be4dc78176246c47a833f19bf104c642446995fa2c5495f8b9884234b54a4482111236345447a8ae520762bfa108d4891efe274c47a80ff2a6e11a207fd2d522f20f72058d66910b200ec4038a9519160e241dc80ff19be08443058603105602c43fb86650cce19a493b859101765694ad3859b09ae186431c8c9525aa3dcca548dc72c76274c47a8f2f155a40ec5584f2face25bec2d8967515dd02c63fc8f2f09d218e40cf859d09aa13042c880b127d53cbe2cc859b09aa02d426093ea9b8f3f047be8d15922e320c48d88ff1efe235c6e3421199be00ec54a966910b2201c1dc80ff0096322cb14858d0b1e259c88b8f2f23f2125c26b84c100ca019c0168d15016218e4041821104e21afc3fc51f98b3a16640cf96509e5f09748fc84c124ee3cba8fcc06500ce00b400c820e99bf00ec54a966910b2201c1dc80ff0096322cb1491f90cba12f425d927d0b1e337c2cd859d0ab64e5410181f900d255e606a8f8ea72b12ec32e90a50d3241dc65a8767222e03546df86391f1e4e540418210a4fb3ad44138f2699bf569479181f924fa08ac04190a50f5e501207fc03b100e0ee41c48c8b152a59a442c96292af247e425d910701fe163cb2b8f2281ff29c40758eb51056209c10181fd0d3242947c787f701fe337c3f38a1a99bf52a4b308b6f158e2bf458a8b2b035a35ac66f8d7cacc353e46e789d313b2579647f88830d0d47e601d96690b1a3ad441391f8ab730ff484b8d6aaaf300ec54a8c8b2cc2201a98ecb25163e26ec59040b7816e2c1a343d2d50d0d40563f384709f53067c7914dcf9c9656b441f4687a486371c05bcae5155e44ac57f403bacd22164b1487070ffe1c0401d9411016e03f45018bb5220e156c7a4896922ca18e46ff8e3504ca0e1205bc6cd10b21a1c75a858d0b1e441c06d80d101d601a429884b71f1e02dc6e78b8c816f397405b4dcf9d3e3ea4a7c890111fe305c4e990150c32166426495788d0f2164343859d0b3203ac07b80fb0c32373c5c6901513a623fc7d4524395de2c1c2228d709f532bd458696471ae1373e0318bd71b9e39be01089689b9f018c5eb8fa90c72155c79b8e6e8d0f019c42c81070d9a132453e9041265216442c689690176209c34392431b9e2e32921d5992ade127c7c74dcf9d3e53e46e796731de320445ac4dcf93a6376cabc428386620a0a343c06720821634413896914fa132442c86cd0d0e3f0473794f91b9e0074261855b0b3603ac74f8ef113a623fc6ed86a92c822bcc6b88b0a9de320f4725931c9b9f373c7c74e6f866a56647c74687a5aa299c5538b9316de2dec5c28afd16562d847ea8b150ca20ff440a838b067e23dc4788ce9182e2f6444e89190d52) (ReplayFast.packedGroup 6 0x2caab73c6f9048a5b9c5838323076a1a0c3fc56e7848a23fc1af8a5917c22d9a74bc28f1d2d5b862f290911de940fe32b903eaa8355045ca479f802a08d49b9879f05d52eae2608bab1f1d59c62ce96710b315b3e34c8697040e12f403444698cba36fc72c8468a97352e400a55b58576082aa05c4e928154cd637d933488d311a4ada45a98b52561aabec6650a4e4c14abe56cd8c3a2a92b65c61d16855b1e598861d167d5b065bd8b630c3a2d52b5cd23314115ad6765881cad5b1e743cf8014ab0b4f743659585012957e636292e50f5d56d619393dd0b394cd632e9334ab3714c4299858cab0b06842cc557d8e321b0aa7ec1350bb552de6288014a87f08c437f910ca6df2d342f48b5c8f271e543c980149e6732e4281862b0ba605ac3ce86651e66287cac28bd721054436332910ca67f1bfc11d52fd972a15bc5cb528996aa1b9c569527fa3d6215a8eac58d0b1e1fe44b3959b287e176a8bec3b3204d3f8655288d71ff93cae0e4823a9d93164470ec52f02ee1852344c00d0d12398a700c1e7000a483c19e815f1fc1346e1d895b51d6a346a664c923137d1316a24803f04622ec425f819d070613542624c0b8c6e18d400a49e5a69a57e23b6c035006e39cc51b45f9907a0b5442042b18ad21794990425f8cbe1d4441786970a5e27920e7cadb07722c320d9c7b9090d05e62338014829b0cdc1fe833d029a5c3c9ac40bf817e2b4a0a6d71b1689051647f889f0ca217e2071c14d036605e2056c76d181602b2067c08708e102b63b681cf267e038c42c80cf064a108c0a296b7015a1f9c12f8471192a166a12fc423019e038c1568cc90eda051405680192d6e0ac419286a1076a3184b1b835504be322a6dec84523aa21023b6c3250eda0ab407180190ff234b415880b3285d0ac6192842307ee55f403182b09993033c19287f919921db432e917c99930c9407187f9055a0064067842318160514b5b80d307ee0ac4abe866522f90ac603382b10c22346a0a2c2ad01c600641928423242a019c03186110289302e0e780e3055a4cfc42c83250846035c70080b11c6a57542fd847107ee021c059928897bb0ed41ab476d81c6108c06b8e01040e1a2e75a858e855b038c00d8019267e216400f96af181649fc5ee8f2b20ed073e0718019064a108c66480af29fa4852071d33f10be2164067832508460ab468d876d0d16073c1ab80e32d6e3b241fb87e71c3a1c747308471192a3aca0e7d33f0d161db400982ad1a36217c42c832508460efc1da81cf1b7a019403192fd0ff14756408877716b5073e1928423057617ec1058ee907ee49f49b7801d039e06640328ec908e21cc404385068d171a2c1568d1b0ece1d44211876d267e033cb5b957d003a198c02f81ff0ffe3052345c325055a346c8ea868b0ff11db61568d1b0eda32d406f91d50d2a16523b6d4b7055a4cfc68d885f2d5a1db4298858cad5b58745eb56ab81be2f5a3d4c58d0b1e14c43d454b7855a346c192806700c60ac43b3936f12d215e693b87f8855b4cfc42c80cf064a108c41396af0af20ab475a828729810ab6a5b81cb055a3e3cb5596ad0cc21fe2b55cf8f01c601a41ab92150a5e1ffcb66533f884620cc99f96ab00fa5abe301801ea67f108c41888330a6638c419280192d5a3c5c034914f015e4cfab56c06302ea4852b55c423106220cc2998e31064a15e41588eb500d252dc0ba81cb2429033e19284230782493c1aa835700260364067936f055a01a4b5588310a6620cab55c32508460f041ab80d9249e004c067936f06aa072c15688592d565ab4041829317ae3e3c3358069010a217c27d87290f623cc47fb85faad5b0c940a387e708e238729b7c32508464dbab55c32508460f041aa8c67032609ac015536fa6de3ba2b54c5fb06a938c61928423106220cc6318cb50ece05aca3c81ff2af91a463488e30ad4f1cd477a426598ce064c962826500555a9630e8f84ad330e6c10e80769cfb1fc418a831710e239f444d87830d5540a63a8865f20515a5e0f3903712810f6e1d090f6853706a4163427b87b62a8414d827a9873087441f8de313a61fc461c537586264dd2b4ac89d137e3592986c44507160c441674015802a4c32b47c75b1b1d5a26031828726455a1e9df9732acef35bc179974b090d34ce6998804aceb0f0c0078d339a66201ab39d1070b2154862c8852f0b1d501e19193349927324c594831916250bd6b8c82f5056d00f607d80f70c1200f269dc6c3280e5482296cd3b05b21e5429656718b2e067ca05511389d2444ca054dd59d9256fa11bc2371ba911a619183270ae24f742345661878259469a5963381ba06420c9c3c1064637fc81381931b2d58be0208b5ea64b4c947d853e18cba3fec98ad3150d8d4bf63fb92652a221ea41fb87e70e3a4f8201fcbb109aa08c437d865d25ca512497f803f065a355497e9120996332c43fe4573a4a205dc3358572ac5349440bb866b0d3a15ce29784990ae601a29c6c4bb0b26494434e4543950e01f45534007901a001c050938d21ba150c2785611901a2c5403e8b04abdf163c2c884bd0c29579672c8f6b11e63e3c25d9337216556e62c6858f220e3cbc79195398c5e1662a65cb0b162a1ddc30e881110794e569a589b3174a49cc952c52f0c293dc683695ee85e33fec26a865d0df241f40e4825d0611))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x333c5b144eb90be5c34b0287090dfa1f546a384eb15e62b645c28d3719962c82459c445042a35c44028873078a22cca954d37ac0a1bf48348d3716c913ae3ea8da520e2194442f970d2c0a1c2437e8d4709d62c54b74974b15fd5ba6b02870920d22c1c2d1949a89d7581438492cb0dfa1f54b8697572dd241a42758474aeaf0c443ea844517e621fcb02870915a620440308fcf159a15d48348ad0a0e3217cb8696050e121bf46a38ac915ca36ac573906915de168c5754da58faa21fc47f89d31b4a2bf45768ae5199e2bba6d2c8fd19ca194442f970d2c0a1b3438486fd0faa351c8388da515964b540f6906918aa2c0a6d2c8fd19d2339442f970d2c0a1c2437e87d51a8e4b2c8388acb145a36946a7507191fe274c3ea887f2c0a1c243668da715a62b8c6678ad49b4f240460b8cbd11fa3394328821d260e07b4a1884df20e1351e5998ae9159e2c0459a8b3f062207b41c6821d088a46046a388fd0e6633a46d38830aeab2d0440a9754a6eb2ccc5748b17159e4dd459a5755968a2c645688b4726ea2baa43fd6050dfa217c43f8216a0d3217c8348ebeae972b945658ccb16295d265978ab70b562d02ba2caed0aea2baaaaac43f163502e605c8f8ea2334464aaa573f816e2c52b9cc61d16cd5cde42881a1109d5cd6591881516b1564eac98b50ae632c345b38ccf16b1051696a88f5028a4da2516cae5161228b456554ef85f61ed457486f329dd58a69f68adaab7f01cc5665315a62a1b0a86cc3272c5140f641995bf10613a96849903d1d4a00527f9cff321b137766ee8de88d231a448b1572f96de392c58e447389aa11ca929c6f324a55b5600e86632da95cb66d58b56a6275b4498992229b3f1c1c6cf500d905e40344185729860e1f82b7dd0a5169138c647f96fa98c703641d98356801b38c43a8924918c600340bb933681a7034c7c749898ece262280cc6f320315c9e1e08ff6abef2b4458195092e4d34d6afb835491b31bcc1d482fb080610fc46c8d34ac530c94194930f09323e3a803c65f0e92401a86cc65f0ea2318c417817700d20ae4b1490d8a887197c39796d113ee4dac48f8f0ca7934dac7865253a8864062844c6650df25be48528751015a4dac34b883529da247c5ed4ff38eae20bc616852f20513e9e92987e703ae4222783c2310dfe3b449c793c91fe53b368f08486871f2cac7668b2b0cbe1604ba08b151e0e1a5c34c84bd0976077410181f900d23e3c06a858f0bbe18345cc97231a123e9c1c74f07965619c43999065173233d44e588831e0d0e3e1c78ac69e0f2e649038f07158e2cac1dc8b15243a2dbab8ec65f0d2e1a64b6889f72e37488c2ac872a86670cdc5bd83332de146b619b96f086670cdc5bd92071cba34b419991ad1f1d5bc632f8e5d1a5a40d419984bb1f1d5bb69ec90348f1b1e343c78014aa5f1b3c3bc952f0f7d56d632886550449033e04280ce895321b42548bec9a8f0c446a78d4717e54c6619283f68feb0c643fa8fbc92ab1cac2ac872e88db0c944aa8c1308d92556192828d0fce0fc422d82e914e24c641ad895506ad149e39587310a4e141a4aac087064a39743fc859d041656d4335895500ce141c7dd5319864a1f9c0578f651cba3e3a236c32508da0d541ab85fb07e20fdc0cc9319002911b619283b52dda17ec147835b0ff219ac7c795a5015e0fccb78846d00295bc604295fb08e15bb61f883f72e2a066453880152bf718d42cd5319815e059c0a3862b2c6e4c62ad7c5ab16853f3e7e78d3eab57213c4288eb103420052a0dd265069e54829b8c52f0b21470622d91c0a497036cad5507385f61b9c1285069a6d6217c305924a9f9b135c27485989f4f2d44ad78afd1e922c54188817102ea19c4209838b1aca27144e588f511fe220c04c920715c600ac0ef811b01d657ec35093d916563f5412394a49c5f177ca0d8fa69c4b0214043846e899738942918a6912cd0cee12286510aea227c18788b50d9e31dc6ed8c7f095e315433d87390e6e132c717833b0b462bba265c1bb0bc217ac5458b6f03e2223c4dd8317099621c2717c8b5129a19fc2c481dd017637da6dec839202e02b443196f092cb2ce459e8b33031a2cd248fc0130c1e02b48398965123e177c009860f26e2217c42c8b53132a15d46de861920d22dbc5b483c3100e2cc47838f310d9a2d8c3b98b650eee194419d89d3107e111487d4dbd92ca004c48f8b530aea183c9b88859132a217c2ef8dbd0786201c5988f071e621b345b1877316ca194471789d3067722d44a6889f18aa0cec2c44dbd9352259248fc76312ca004c307937110b2217c2ef83c31e0e3cc46de891f0c3a412a6dec013123e412c4088fcd2d3636f4b3d94ff086e5cac19596ec9f9b531c2ba881113a224942e089d31bb6168c51f89f916662cd432889bb0966227c2a0848f062e3f324b2c0130c1e4dc442c885f0bbe290c54189fd16862d045a58b5110221874a7a83c3100e2cb47738f071e621b345a28b470ca21ddc3918965107a069c0d589d51cae422cba1571587ee0fc40cc8470ae23149498256fb93a6333a9b8d6f12df533e667c93712e1f118c2308014a6e333e442993710c6e0052b7dc00f29e95bce3d18c0aade3003c4d44e218c3a3882b77c605042d13ce18884f2addb1eacb75cf651f1d32966528b82add32e1458a8ae31b56) (ReplayFast.packedGroup 6 0xe748294ef1897a32d49b64cf7a472004a61ac3c32b9d10c6b9a8ef1186a315421844f590a633dc27a8f8988c6005261acf89171510c67789735028a02b442c80b316fa2c3461a8431048646a2218cef116fa0514b9a885901662c340568af5170e2dcc3d68adb1de22df40a2973510b202cc5868c351692003c2184c35ae6a02b457a8ef1028a2e1c42c82e316e61eb4b348ada8f5b0bec10e86db07161fb40f68c3504a21dd4469885117b210dc5f9476787ee1f9c14942e3a6ce3ad43b3924c81670cac22f860710a2157c8b787ad26720b8c54683f9084e02cc0a34ef19de22e328d4c1450d42085c5c38b49166e168c8d4523f966e406456d5157843a455a8fcc2e5048146c603095592a7d46a61af87b50d422d4c577932f132a0c441c58b67235221648ab8b6ea35320047f9870ea2af1ddca264c398d422b2457e90af088a30e2872c31121130e748d8507190b24fb2834c311088a4e12831c39d179e104caf989c4a053077460a4f97820a2d9a7b7cb490b562afa736c9192139396e7cb8ac68c67396c3198aac9cb70e7c1d48ac89c63455c1fc4deb80e62ac26ead129200a2aaa6c0cabb166616c45b14d51900246a44024d478c6a4bca69bcecb2c192f6e2d38b4085632034158487f8f421e8c00a485f8c62375464443478ec64faa082c243028a197c3a8825d0df2041410b83471fe621643eac6b70ea2197c53e902921ca1ca235bc5990b3a067c7b786390aae1ca21a3c1050cbe0514056800d10b21adc6968e630b321674194923e820b097437c8751028a404c6968859020a1634afe8f49015a4cda082c6f90cbe12ec88380b51f1e0cb40eb81050e5e1cac041935684bb1d4412190a504ba1ebc4038d2d068e0734489956720ea5c723d7c65f0ea21a5c85296f929da02b45ed425d8cbe1d4434b90a5097612e424c96f9015a510a121c0b10e0e2a543d782430cc2012c43f825d0ea2429434b84b90932510a12ec70704ee0efca03424384861f5438380b10cbe4294b1f96672df1090e12e87070162090c3319412848720e43d797410faa02c410b8243010e020c26186390b3109763d797410faa02c43838b8d10b2200c12e8c150cc6090cb49971e8fab1c1c3ea8a95028a0ee4025827527520b6c6c092ff1f1d1f563838a950f5e30bc3ea885f01625be42184c2f8e0e2a54025827690bf1c1c54a80b1112a217c0ee96fa8fab02c43838a950faa197c4b647d581621c1c54a96671f1e07e4852896c8f5f02c432e8c2f2cce1ebca0a8f8e8f5f30bc62a80ad01621c1c48f865d152a051400e84d51ebe398436393cf0faa1eba62ac85919f11f5632e90890ea212e46a890630a691ebe3ea87af010a39b2617c70701625be443fcb6701621c1c54a876290bf2bac58c83fd2a0e33ac74947d58116396a3b0c32306524f7498a41458ec2217c67687d510be1d847f2814518aa21fcb0286fd0e125c34617880523f257f2665c061159930bebaa8b188fab217c3b08fe5028a41a4a7a4761a0e230bc3b081452c0a1c24366970d10be2d145968ad116061f546368b5115d6369ca4d4c2f828a581437e9071168d1d8666596050dfa217c61781450ec22d1a665cc2f10be1d8461780ad028a315443f96050e125c345a28b4115a22c0c55a8b192a1219441cc88150fea1f546654c2f828a315443f96050dfa1c243668d37185e41a45968b4115a22d1c5818ab515d64d64a84865107460114188825511aa25043ea88112aad30be0a296050dfa5c34617965b168d30be96a8d37028a315443f96050e121b343288d47165a2d045688ab515d62c649ac95090746011440a8c2e9a8f581437e970d2cb534de0a296050dfa5c34b2d8b44991320c4757900c935310e43fa41458faa16040a289a89167320cb524145ac0a21fc0a28b2f167e204437e970d0e12315442f88b325423f946a348b398da4dd20a2c14509d716044d44145828a217c636414590be05147f285ab08eb168c55c4145ae1a581436687090dfa21fc64484eb18aa217c23a8a0d15e62dc45298b0b15b22e14b208311095e34dc0f688110c4e58840a2936907fa242c4788a2507aa2f64329812b116511d6b8696050d9a1c2437e887f191213acb60887f08ea1a1c58a447588ea2bf430e8aee88eb581438484af0d9a5c3423a8ae30c3a2b5223ac31125f608746d3918108e932265aa8ad3160a2d5c5b08aed062208747184c5590fe581437e87090d9a5c3442f87f32a561f54ac996e92e965d5cbac8c55191215d4582821d1bd631b4ba28e318726369c8c04deb991215d443f952b2e91322662a96050dfa21fca9597590faa1c245a095930fe62d0c5818e312bed315643f952b10be3154676974498ab21fca95885f1fca563cb0297572e1a5d2c38496e90fe61fbc36683a303da5d8c62a8c891bd55d8ea95885f1fca53d2bafcfe329c15b2eb658b40aeb32d5c2ba8b46aeaf2cbc2ba8b2cae972d542ba8b44add32b4c2ba8ad0ab1f2ad42ba8ab6aa5741c442f970d2c0a1bf47f28ced2bfa41a440291f9a20e0dcc75f87f91d5e49da838d0712e1a217c636880509d618642cd8599022e163c2c8860b208141c642f96050dfa5c343b0965a9b4b16642ce91f9033e3c8c2c84ccbab1e2d42275c87f2c0a1bf4384970d0faa13ac5788ad716122d545b88b7b043a111491688ff13a6)) (q (ReplayFast.packedGroup 6 0x2b72265c01716b65c2c03e8bab0a6241d4156860317ae034479284ca81ef148c5344017802e2e9c57b803b161e0e2c5d583110a622dfc8838807152a200408b8add25e6163c10e8b911296177c8238dc2802f35dc5c980f70e0e003c42c894b002e2e1a07bcd77172616e45d585310e1e12f425d868f0d0a2e1c07b8f8f0ff2462c0eb933d0e55411e47f8e7301d6441a6bbcbab174e00ec29888111072441c0759047180b18745b44bab980a2e444b48b5b174e2bdc01d8b0f17562b741c683110a6235dc40292f390b22da45c988110c3a4bca6bbcc0517222eac5d38af7007614c46bb88fd19d24cda6bbcb0f15ba2dfc10e8d77245a4ccc42c82e321594cde6028b91174e2bdc01d8b0f17562b741c683111e92164405d833f068245c40ee81ed164a2dd41718cb50ffe1a7a602c81712962e9c57b803b161e4e8c99b8c05294d4e8e5d58add174e2bdc01d8b0f1536296c50a8b932746177c87253a3974e2bdc01d8b0f1536296c50a8595265302ec9864bab8b1a164405d85df175602c45c84bab902e2eac4a5cb91101a252c03e8b5a97572e9c57b803b294e2c3a5d3c0dd0b224dd45d580dd07822e9c193927319163e3c297932906ba15cc5c35329840209ac9a58068974f03741e08e0f22c22e9c1008f8f096e492c0344bab8032006c19493292cf249cc102852f17554dd6015966080774dd47f283bb0a6203f45018bb51e92156c261803b27ce45940158dfe80774dd47a48fe514060eec403916510c637fc01d802aa6eb14c471e536781ba54ea71ec0fd220d005e5c88531002e2e942c6859115ee177c05d84131c7a2c3c1dd8fe514062ed44038863109618d438793e90985005e29880f71e4a2dd488380fd01f62c3c912877526ce1e843d18016a6cf14c45bf8b9310c619240078adca44b259c91240f781ee441c9944e218bca3882912cd49244a1ca235bc6150a4a14cc394966b0d6d4d5e1888651071a1b548104f59843a0e3436a8f58a67323ac163533780fa2d6c980c5e516d133de1c98cf6a5ff51649164db987260c446dc4bdf8b8617040a9848d17bd4bce5c98b7f161e592ca7f8de117e5213607e83bb065600ac42652e79e2e10946008eb5105d3c5e419860d1e2d466e4088fce885710ac7ad484d8702048408f884d01b606c26e6c2ad0c0641d406d919c9b7307b47944cf788260c446e64531897e2c3c67b807d16b614c437c870114da2dd456e802b23362e444068b69072617946dc8b250f92271447a94c714622d2cb308af69b7301f45ad880d0ff223cc1878af703da36e28cdccf710b2466a298ccf71c262a546338af7097e2c3c1888b9119ee01f45ad880d07162da42f284131a1e077471e80bb25ce2b7401581ed16ea46a434c869b182a14c47e6858f2bde05c4ba9811b18261e6c727964ea5cf12fc5878c6715ee0c4467b807d16b6199432e958b100e20042188b7515ba0e2442c8b6903da2e442f28db8a45703dc9d14cf7967233dc92c802b2cc25a145a54d0f9a1e0cf267bccf7172612fcac588072ba6527453696672ad24f742cc859d0c32067c07594b9208e021ca5584312d0e18e2536ca6d0d6a4b9a67bc4bf161e2bdc1c5933306222e4c54d8a5b142a0f0c56e8cf70fee199432e866914da2dd407b81ed0b36167479484d717220ab4a6f86390106066c0d082dc99ef0f0c25f922b142a296c54d8b9315ee12fc587831126660e2c1e18add18ca2dd40f68f2917222e4cae9956919ee13545ad85990b3a204430c80eb208d3ca687b84131e5148ae3ff922aa5430974156524d9f9a55a426a9670a4572e4cae987f92ad2135498b52039aca41fc98651a9803a13549f04db99b7235928cdd3ed170d12fe1dd8a03176a135c8cd81a1097e1fdc0be519b8f56466a25fcbb509ae280c0d0817d097e0cb41979584a3374f742cb8d54a27306847df4f33a40e085c05b801f1e66456400a510f8162325a7f3c807055a01f4402870310c5354e00f870e8fa3269c6ef95fc803f083c00f82ad0ed2354c366802100fa0ab4a4584310fa216342ef881b138e395c5c6948b29f234826a9c2ad00fa325a3e8c2ad17150f763c986c884eb5b6c557839f15c909ce2228afc841f007c79883b924b2562c380807d005902de07d9202803f007c1e19574803f01f400f821723520acc7ea82ad009602dc176820f0712524c5f289cb110646bc1ee40b7809602dc03e801f2352085c1598701055a09d4138838903ba524c8cd8be4816f01f400f821723520acc7ea92d5055a02da107c07d003e085c8d482b31faa4b5438082ad041e09cc05bc2132aae524c5f289c5139623fc44180b724560f72107d10f060a085c8d4820f04b619a498087d11fcd0ace38083b92206012c89c8d530566083a887c2ad291646a403e801f17162bd45a48abf018a16ac1cf910ea353496410b516f8fee1d861938760a0a701f4a4f504797262c3c6148af69ebf2dbc5718ff9167d0ab6156961a974f0efc5d34ef189aa3d7a156c2ad12d11f660b982b906a610b2156c7d90c060ab403e843115ea2e348b7858d20ea02ec06d8ef116e602c456d839d03da414c58696470622411a8b7c2ad0c06553a829c3bb1cc24bc44034431886201f4a2a94a92d5e02b400981450b1a41d42529427017604ec77880b115ea1fb43f48b8716e62b6c0f686e70cfe) (ReplayFast.packedGroup 6 0xe2c8344f258ca254ba76fc07d2cd93af69fb959c9b4f1bb46d34e67a4ae2e5a6e8c39d1ccd337e1c58cde87a3066c1e84d539aa60022651c80f222d318e18994a4865b0cb465148998202226261fd0a9187d0c9e36796a083b70c9c0ed47ab8646318a180c6cf2901051e19591c082870c8c8be413d8f36374206bc0d71f1d04de09b8f8e826304c47c74101827a3e3a066c0cd1f1d03460688f8e815f050c7c7409d815e3e3a04ac09d1f1d006e00d8146803300640a3405f8646017c31b8635012a0e043d583011cc5017e02f810106464eac1c0410188ce025202fc08b00be166c0808edf1f1d022e191917d01fa4b14232808b0b35396643388509c5338a46c34e55a0622db2652c081194902d63a980b51c9f1c1c54a83469b87559c6964753816a1c1c0b780310ea61d2432f8a952bfa5d0425d9107221e1fe475e918a99732cbc522c5b1156d0e3e2d88aae86670ccc1c7482195da01cc58d444d907a3e14a7540b58e921d448b180b5089a01743a880b502de197c4108e6128e92086115803102de1d24399882115ee2bb457990af15922bac97a89c71cae4aca410c22b0ea200c405a8f510e921cccb1c882116962d1c5228ad090431d2402e8751016a208264ec017158120864108107068d2086410847588ea2aca410c8631fc908ae05a816f04565a0a26ec4dd167d08ae8b1822b15fa46b41c740e395a6476c5ab405d8ea200c405a8f5102de1d24399963900ba592c13985d101c62f344e38e571ebd038e3a880b50e661d24018816f2c7201742e882732c963d44071405d9ea2017494c8821142a296c54d8b7f002e2bdc56e8b0f0c66087497f4821a53220845728acb161629163bb91e490434bec4108c3915e5208672a841301d632748e945d18ba22e62071c0e32c8109ce1398ae483bf027c73940e38eee11149178aca816b077c0718751006202d40b787490e66575c9648bab2a6a3da441089c5139623fc4418a59068e005c4a5c5a31295077e0718751006202d40b79163029e1d24399865f1b861fe4187956709121b34aeb8347002e3b640ef8a451cb227144e389cb11ea23fc72b88831c9e4becaf594ef0eda0bec744864b2ced077e5a98a4b132a2bbc5028a8b16ca2c1c56a8b4319720e3420991311cce1de43bd8d0f0182110c0ef8bc49db3597c5a74e59a4223bd45764dc38cbe370c3fc4e4f95963fe45804dc382de038c05a865f0662559c81a84971b8637ae7da85989b8700c43a9865f010e1e8c7278309206a5af424c91b8885f302cb9e8014865f0bec76b8d8481cb2db40d68ac481c73a943a88031016a183c0b791630cbe39843fc9123085e0cbc7c78dc3206a1ffc01d80e501c6020c23381031fa5370e3478497100e0dcc2ce4d77938a34446da4cb996d22bbc5d4d1e515a902d601891630ea6197c3fc8f49220e12ec05a8f8f2316075c982933d0e6120867658f6910411a4606d811a865302ec6c1416fae4234b419383291f1e458c0b780df175105be65c802b0782458c06c8807024605bc3484cb98ea200c4aeb8d2d064a0c8c3a487331eae27947be8bab1eae32e46bb8b2917062db45628a07087255926bbc2fb264a43e265cccb91599355e21c937c99732b8456a8ad3155710e49be8aaa97572d3c765904e93cb2e445b48b25158257849be8b5a9297547c58b41db83fe076a404cecb10351d5672c96ea8e3f1b6c744444d90c62004115c68f1e9107e630e8b568063458c03e81f90456113401896ef2c3908ae0fc865f1cc608aa320d29d2aa508ae0fc874910121d54399844d0c8208ac3e7464180fa2e045c78b97164e2dac58887770ad6275472b9283167508ae32f894b045511360fc88090eaa197c22685051f3e1354a2094ab19b1113632f822b8ff23dac91d41f99756202403e822b163a07e4030422b8c82458cb85807d101207e4a6e89e50b6653620fcc7550c824d3422688090ea61d4432f923519724ee40fc822b03b61c7cacb4cb98eaa2024320894b269a458c06acf8f01aa163a320c7cf0c82561c5d5c75100fa1d242268a0f90c63192320c07d10121904acf8641101201f48d846418f9e1d243208f3316d519063a486411e662d32320ca0f0e923cca226c07d0ea21d244049163018a2eac17f9457089a51fc5d387330eee1b5c7b4881d1db226fc641883d0c825cba5d5d70b1ec5031603e8749101203145c98b8f164a2bdc01880730e0e443a062c07d0ea220248b180c52e16085c5a68b95172e2e045b587770be65502062c8090eaa458c062934d1296565c53e8baa818b01f43a888090eaa1ccc10b8b4d172a2e5c5938b8116d6536457c8ac30eee17cc06284090ade35a46ab93ad0c3210dc58883891f3e1eac4f78f8e975750d4adc91232b4d04e609c8f8e974f5c8c7b38b2893cb37ac556494b8a0a12ec4f2438f871e2bf2404c94b1012004a4a5c80918be1f3c404d16302761d549a685db0a0a1c7cab383f7287a330a342ccb90029132e9e6941681cf1fdc1c181d524d5005e00b8b4b2d0a2ce201dc0fd077600acabb819301cd005e2988b7f1536296c50a803b161e2e9c57b8bab0716005c5ad807d2e162e4cb2584cb004251dc5ba8d530ca224445eb88b521ee2e42265c03b161e14c45bf8ba715ee005c5ad807d2c962e4c1c58a9b14b628542658b9110c64bfc404821d0786))) (q (q (ReplayFast.packedGroup 6 0x177c04d856904561a24762958b159a00ac87596c31d121dd43998b230cca056c224841d1236163425f966111fe2bfc57392d525f634549168fc104260084362415b81361ed487596c3164619942b48acd1d121ccc3bf877513ea29ec51d815b17822c7c5f686f91fee399434c82970782072410446899342220c20ecb1d10723ae458c809b1ef2191cac58acd005612fcb3082fb15fe3f5497d848484571ed458e809b0c421df4115841d21d65b0c58f899719064c2457f8f7907763fda20ec77d0c42026c37296c30b62265c5588c83261212fc57f422b9d9e026a0adc6e50ad2315cba187c70efe225c48740c58db62fcc3f88de881372c7458b809b0b462c6204dc0c5163a026c0ad802b272a3de204dc22b0646056c04d81451a5a0ab420e8b2b10b25b243448dc0818b056c015822b159a026c573839d10122c9417d80c500fa2c6c4c18b2910b23f9488e95fd09760f5a4c1cb1d1ed231e44e588831306121c662c1a31bfd03160ad8acd10122c9417d8ae7073a2c8458b86e1163a08ac04d8b2b0eee0314b618b2910c626847b48fe51106260a404c09b0e0608ac40383bb1ef10f5e95491068457056c1eb8b2102b62b3457f8809164a2b9c1158b2b18b31ddc36d8cc48457056c5668aff15ce0e344048b251642087403e8b1b045621645948459163a3da417d85e518f2529c4e289cb017623fc4418e731306121c01591aa8457316404d883902b62c8c1159093066a130c2cc859d226218dcb2787a32b4531668d3809a9013026c3818ca702b620241eb8ae6901305145948b2102b62b3457f821d16562bfc4fa8a7b14763f547cf446ba80e4a3490d817d8cc2035a04dc09b02b72c5c58e817d1ee9026e58e8acd013601f458d8b1f02b6051442e8b2908b217947bb8fe518da2bfc67b8ae682b72b3404d8ebb16421c3c400885902b62ca496783d7a6ea3de219dcf1707ae492204dc33b028a2c8404d8b1b08d620245668a39877234ca404cb29163a2cac30e8b1f0daa2ef440482651ef120261228b29163a179458f845914f628ec57392cd1ed258343db839d1a1e27144df873f0fe60c5c18a88f5248e248c5ef834488d72c7c19d814516522cac75d8b2101fe2b3436a846a81ff05144d38ddf04ea03fa235c09b16362cac9478b2115fe087419d814508b22cac58f846b01d616742648d03182e27547bf446b8676051422c8b2115fe08745958fd51efe0e4cb29409b9d760cecae5862b0c5e416c5918a392b2e026c9a6433b96563aec5908b1f0ca22c94ae186cf0eee2ca419d8b1b055a180c23580b10b1a462cacb84a5259a141433f8ebd12e6132462c931c88d73aec59080b108d50cee5958b212b862ca458e85b9164a1ddc85789d31bb64c742648f7906762ed4235417d87862efc1e1817d22ce0cea0becb1d235a2c6c59484590bca05f44e2880882fb46b458e8b29164a2c8445a9207163e49d40be8ae71d0e2c5c25285a3174a2c62404d60d101238643e482050e66197c8d8c7070d310cee1218b21165646b458d8b1d028a42bc4e98b251f822c7c0588b1706762c628d6c3c300fa085c6999193ae160ab46e6860312d241d4acb8bd70fb200848528966a27b26cc10b40c5818a2c7420ecb1b16422c9456686db0eee42bc20e89d4818b1fec15680c50c061c849fb8d2c998b0e741888445043a2fcc6f189010fd23312857cfc10c3a11320becb210ce22ca493a8b2508b22f3c4e288b51d0e12944e38e572b861b3c58b8bc316322c7422c8b291636361c2f28775164616c4558858d0b223d2430a80bb00ce14cc29294a70e5249fc57f87f70c6a18dc0be4ecfab163de23dbd4e317991cde857973488b32ca45d3807d1d950dfe4098b1d1f82522440988392952180c3fd85b320ea2ac406d8bd7289d086e91e835a82b701f458f8b250d9e091417d815b08b22b9c10d8b2924ea3b2c7678edb13360fec45a8cdb199a05440ee8d89164d086e5738323164a0bec12286cf13ea28ec42c8b1d164e05441d58c81136a26e4109821b1cae220ca6d87c50e724b8421b91b106fd11665928245163e1b3c89e92751652216458e8b2702a226d420ece572d85056e03e8b1b10720d7c5928b1f0ca227d453d8a3b0ef21dec8d68b2702a226dc4dc896b110611641fd815b0822104c728890f16521ccc3db8897106a2c742ef861f2cc5056e59287790ef646b458f865115ce28ec53d8b2506be20e459381511372220c22c83fb136e25ac4d78cad07561dd417d807d163627d458e88672d4e46e46ce87330e6e1ce43db8835083a177c0ad918f232619328dcc323147629ec1af883902a226e4441845907f607741aa91b18766564222cc3ab05f6500c243818108b146b6591824500fa1a8458f885916523b2c831963715cd462eb1b82aca26318d431b905a9ba71e0c8984bef9bde374c5f7517d8efe44c6223883ea22f0e845d68caf179d43e6b538b24a15f01f4a5450a9849a19f433d81e7095141a637382fb1ade463c9708897121e3a22827d1632d9d411e4869422a063067c9df4131826202e27e9cb71166a2e0c5a38e4116c93ed642c88509ecf2db42b48b9097bf00945ef4d1586be3452079cf6701e500ee25f803a9f3f0e2c97f4641902e1902059c07d01653e3e03e918a9ed754f45904be5902e2f927b1c83929fd3d7e9fb93f89e67) (ReplayFast.packedGroup 6 0x2b6c022810319f60dcc586839503b22d647aa87f30af615f40f08b8d0fa2026c21c937d16cd07865868d5515b608742338b732302240452b8a97197a078412a40ef86e62c346aa8adb043a12bc55f839503b22d6421881031d3e119c7aa8b730e821fd43e88b8d0c92591c3c1878119ae189c07796531a7d1fd6218809b18f61fd23e8c85d26ba351c21746799ede12be7aa84af15ea377c9ba944a895f35540818b730da60dcc5868e9f1eaa23b425284af0cf22d2408787d10b2223dc56d80bb197a316c26f8f5891db104c6aa810316e61b4c1b98b0d1d3e3d5451281ed134e2b6a1b9c10306e638f4a5f43739eaa0dcc4d3811f94060eec07e802b0242047c0ca88ec86e70dcc0818abf2bfa16ac5a443739eaa377c0158b67032652f20ecc10300fa085c5b381d906e6397c0818f550fa20184afe884d01ed0dde1dd83b52bf90dce081821703b216349a682971d3a2d9c03e8b8d1aaa10c450884672c8e23ecb1d883f138a295c54b8783276507663998b6700fa2e346aa84311d3a38cc50884670042201c1c481d9161a591c47d883f1236295c54b8783252224820ecc1030e6600844039107102e01f451c8d1d06e60ddc03080f71cc2126c93b92a9193607641f84e9d93a623ec0818b671d3a38f4a5e4e9d8206085c4e988fb16ce274465684310b1a177c6b28af51cbf51eca5e48fb8206085c03e8f55005a01f45c69647161a376c47f8d5502063a7c56d8eb9043a4c1c47d836c805b1c246ef89a70059366e2f78f189aab040c5be4cbb862232ec701410382062c347aa8d550f222e343ba8db3171210c4222883f1b362bd420991b318922b6cac58abe9b373d546d98041171135566d98b890862040c5868f551aaa2e345b38e5f16b2179466789d1195a35946cd4e5f9eaa36cc5c486fd0206397c403820f00820f1272fcdb317123d545b38d55171a040cb238b0d0dfa10c4ac5880715b60f0457a8061236603dc667884116b218647788599293a02bc2f841f583ea2d9a6cdc04115e935567aa8db317121bf4399807d10ba2d643ee8b6709ea026c74e8af5290625e46aa8abe89eb217427a85512b5535561c481031aae2c32360c2fd0909119e39f8b7282072cdc7aa873302062e345b384670b5e2e22081c6c109aa366c72f81031aaa3de47674f9d8b622d9a7bcc43f11322c8a72fcd9b0d8213549fb8b371cbe3d52767cd9b0d8213549fb8b371eaa3e7472fce5f070e3b3c07e86fd1ef22afa7cec6c109aa4fdc6cd8103070e1afc7aa8f9d080a2bd45b38e9d1cc203da7cec6c109aa4fdc6cd8103070e08c456d83810712202c59b8b89221626b464188410c323e726cdc6c109ae366c00a81a11f39366e22d8b67166e3d542d78b89080a026c74e8af486fb366c954837d0cce1b2a360c6c11b362cdc7aa859d01fa4aa455f8ef10dfa3de62da8b888d832d9c360861317111b067aa87930206101457a8b671d3a03dc195845d070e1b042ce4f759552482274ecf751d722b6c2048313079e1cdc7bc8b590bca3a746874f799eea0cdc03e80609eef4e0c07f4f75966e52f44d38f549c93217403044678dfa21749af8791288a32cc3ee84670aa2392278ac06101ed3b3e26a8ec789ae040c30492a89d8b16742cc80fb2456502a01ec4d509ae00f275dc4d527ed3ae656d8eb907560e4c1ce8b89161a2bd401581929d732b6c1d48abe9d173a2c0cb80189d1756ec0cb801a9c2b02944b74d139a261e048de4dc18df6002258dc3910622468220ec44507b50ce63138449108108ae3288ce5195a250466683391039056e20991d081ef03dc75d409b82b6026c4fa8a7b14761bf40a28b29083a27fc5738ca704562cac5588b1b240e4394566441d828a2ca404d841d00822b9a20ec09b04562ac458d8b1f028a1164594815b19ee107258dc09b0dfa364c57f498385e23992115cb1d01ee169c58c40f79ef2026c25f8b170136562c566898315ce2bfc1c692d502b627d453d8a3b163a03dc594845919ee3da48728d0f1aca2c7c59581dd138e1be432e8ca70d32395c59290eb1d1503de04d80f7165621649f68b2281ef05145928b1d162e026cac5898304562c8c3328b1b0df242943a8971d2da21a5c301970b01ed2c6e57f84450136562c5668145164a0bec4c18ae7071a4b544fa8a7b14762c7c9668f3307f6103c6e68b1b1f82333c30e89d513b2379472b8883043241a24c1c09b1ef206c6ac5937481f30ed4ac580dd0056047c9a58e1501f206c2404c32322061fe433380d68d130c8c609441dab162b32104cf6d01ad056e1048aff163a056c59281451652179458d807d16563ae458c809b1e2a2b9c2ef89f514f628ec994858e84132c740ad8b25028a2ca42f28b1b01363c5437e8eb91632177c2c7858d097e447ca1c8239221a589a0adcb1d04122cac20e815b0bc62c6c75c8b190bea2ca47638689105237341568031013619942ef91d48d133ae458c809b163a0824595841d02b617d459485e316360ab433287f90a3a14343da85df0e4220d4a3493f707f62b9c7ea8689159a3dec58f86f904b91a2604d8701221d10762ef809b029e17dc2f3815d02c605845948b1b055a19945eb87f90e420c3c9fb923d15fe3f54573838b212e1202104ceb916322c7403e8b1b0bca2ca442c85df105e4e24419415b962e2c743da8eb91632)) (q (ReplayFast.packedGroup 6 0x1f45ac8b67298212fc1e183c115b62bd47098b8b1f0e165c63d8dd083eb0cb45c38e4103ea06d47098b8a83eb2df45c3832d1c822d9c03e8f87036a10c40fa8af51ada2afc40383c31ef107d60da81f518ce2afa5fccded23c2328a35fcf871ac9165e7328775036a3bc42cb86c90d86075435f8c0b1a762afa35fd56708c20b7c1fc95bb0b39165e3ba81b518223bc42188af50bca35944e38e571cca2e1c26b80151a323ecc2cb8f2f0c9e197433486bf100e522c5fc958b0056343433c87691f012fe655d8ab300960f145fc86e51b0a07749104f2f836a1dd4777cef12ad139962f28b87086235b657a8d65073e27244e5896b11061dd420981ad27a6121c21b87bb10ae18643264c5b864a36fa5fecd6d2d490cb65c394f908620cb45c594c12b162b6c62d906317fa2dca62dc1b518ce2bd25fed4c1036a0cb45c58a971422295ca7c87750cba5c9c7328d9315ea084c58696471f3d29b632e8e60945333846da46318de60bdc39e8d84865b53041568b5929f206d45b3861d0efa1dfc3ba8431100e562c1c483bb07822b6c5868af514520c445b98de50cba316a0dacb67036a53e4380961b065a0ab45ac802b0c3a5304b308af50c62537a514c39d03da0bec54b8a1114ae5cc4586964713aa27647998e571106103c8344631886212fc5368b0d2ad230a426a8eee8aff1ad4ab441b5836a15fc1968775171a3ed421b88591fe603dc31882431e5e2e1c5fe8a289e5f06d45be4631836a2e34196877510b23fcc07b857f0c62005c0078bfd98da2e7e57a83fd2c4528a65b38adb157e54945864631865a06d4387852981620d1a0dacb37065a2e3442c857f036a3cbc37c8c6d1b4a0d1a0dac32d0eea2e347da8e9118160b9442c8ff30c6a1c0401586f90afe5cdc96a86311f3a3f4c305880507120f1453686cb173e13542cb85910ed202ec0da8b0d15ea0cb442c86311fa63ad414b80f70eea3ed421b82ad0d9a10c45b383fd1452401423f8ad30f7214a2514c0f7123623d481d4529945240ec47b88f117fa395c65e89072d7214a45ea84a7095a3fe4517975e94532b5caee83fd1b0a1ecc5144fd390b20ab442f4f9d802e4f123b4c16d01a2046a2bfcb8d065a1dd474888592a32302a197c3fd27090cb65b3832f065a1be45b98b8b0e022cdc3b48021291615fc2ef858d28c915fea5e8431170e168c5a4881b138a23d403e8b8d15b626cc57a859103da02ec5fc94df0c9e1fc4730857f06810cbe19686f929161c043668b8717162dcc59b8adb16b22d9c19796a6865b53e45c58b87166e0cb43838e4100fa2d9c5be802b08623e1c2d88abf1ef22bd47ce8f809ef32b6c17d8d6508260e744e389cb1cae220c24381ab034e3de27cec3c12b4258ca720d42517090cb65c386cd0e1e354c74f8b37171610c47ce8fd3284a2dcc55f83c316ce3e1c72092791692129419688049fa753e45c58b371f3a3a7c2188b8516e22d5c55e83c316ce3f4c2f2880524f21294196c591174a02ec57a94a7161a0cb407e8a0327ce0342867d5fd0b1a3d240ee8d8928a61852404c8092ba93af695496091d7942beb488b82995342bc86784371952542a549ca531526283458596411b71442e37c91a89fe31be47f8413f8e0219948ac878918a250e409f8014933f19943fc923d0ec2141426a899f0945440e3c4872a998744046254875993a21d45b44207a0b6081c661859106ae12ec91e505b86b2416c1ae50eb81960014b7f50e790221df43128836a15f47cc86784fd0e9a18042ed8721015d425eab38dbe97bb0c8c5ee505b8fee4e3491e4ffb9d6a10a47fd417d8cc605f27fdc60d1d6a32d41038ffb06b61fdc91e904789761a727fdceb5040e183465a858b0d3a55b40be4d7595964064580407b80ce1d9403d48478b5e2bba11ac2f101f6593c9cd8e651ff608d49e042f198ca3fdc32e859b0c6e302c4238e651b7e0bc411a89131ae93fce427885108c2302a61ccaf3159220e457b86db18713ea62d38c9c9ef32b6c36d82fb166e48fc6c287790ef61cec39e8cd69edf2e645bd8b9320c62b8a797c6b51e5d3d5679195e909821642797c4d529a93c668a68b589e230c44405844521b62f3277cc6652ad130e65798ae525f630e2767caf315922b9497d91569d73153c2cc4e9d8ef65c0a6d7c2e91b5d397e39a929c9aa317a465f400d801a3fca65dc4972069316e1098e64981b548cb6a93149243411c71b48fb8cca3982476cce5195a19ec40d84a5228d1fd658683bb100e1c24015965115ea026c5b984310776201c36687b715b519e65998acf0f6e2ba2176c48705da1f8a324d64f238d12be2248f1086e7105c2fb8cb081372cdc04d8c0d171107869c5859883b314bc93b41a98d5a0b4c354410388923be2077c3b322c1026e7aa843103b22d641b98b0d095e2afc1ca809b15ea104c18880ef0aea2d243248d51035221745c640ef961a2bd41888413157e10c40818e9f1976227c5a489c50c92359204dc373161a12bc55f839503b22d642188d551eaa377c56d86790c9203bc3f981e1082e06a45c687d1013636ac21c812721cd06a6586964721b6207a077c373095e19e43248b0d1aaa2b6c10e8abf072a10c40818e9f1eaa03bc20b81a90fea1f445c696470f034a2c40f46498206119e2ef82558b1e163479791071f5216620f0c4af157e) (ReplayFast.packedGroup 6 0x172e2dd807d0666414c2dd807d0666244438085cb19d210241898efa922338dc2dd807d16f6172c6748ce508120c4c5c282170ca216344888efa89d313a489c4f1996d2428c5ad4e379c6e32b440784090b765d04199881f0bbe205c03e95d721664fdc6968f869c6f33a4656880f08120c4c71b8807071233d440f8c5d067e1ccc2ef81dd01761a6432e865f0b1e085c78c4e378b7633a4656840906261c1c37c80091c6e4b2c19f4e37901e207c40b907f2bad3816038812e98d33fc4b69974c9087575c71b45bb921232b440783131a9610fc8bf8733284651c413c85bb108619c404d8c69177e38145a382170ca242e45a04e05908633a45188839066e0f3c7028cca9df7201c2c783891df538162dd83cf0e1220e47bb4c69995a10242c091c923a22d4c10b8bbf8cca440a421c5bb0f6a32b48bf8909087e51c40ab8d4b0a3a0c4c7408d8319d2210c6349094908716ec1c4839d1086381456b48438b760e245df45bb995a45fc484843f28e2055c6a5851d28460c4c7408d8319d2203c2048f59004a0284449888f1116232447288a7116e45344218bcf0b763a4c1cf80cb1aa2160c097807110de25022ddc1b90b7607ca421cb4b1ac632722ddd17f02ae10fc19b83cf048a574c80290d3122e01c43bf8c83025e16ec421514d995a352c8bf851d121210fca38815706263a046c18409101e33a4a11907f1eb30cfc1a1839d073e009c0dc8c9d11262f3c8a64d8399d232b440784090626360c5418f59153e47046a5917f237a1ccc2ef8a9b179e2a3c54b858f0cbe02ec19f8343073a07748d88a6ea383150c8518a8aa37b360c5418f59153e023c6748cad102e20e48bf85df237a29bc2c780bb19be28e453b51bd80de01b40358053009e0144518839d151e31740ee91a9a00e335a7accce908120c4c7ac80bb07420cfa877c8e118dd42e62de89409eb332b46c190ef150538aea2f84c09bff02ec1a181dd2e9a1a7c32f96269b0732b471b85f315152e9e33a90b8944f360c6b249598bde32c2401c323258a479c81345cb92b201f41998803003e46a4715860317262decac58b8517321cd47ac88b51d0e12946ed86cf0ca24d3451390650cda2dbc72e8b3f2b962e9c2b485cb1bfd3d6603e895916f6200c5c98333235238acac58b850d9e26cc3018b990e6a2dbc9a6801f0bbe266c4e28f59050e397459f8d870eea59fc7b9d3b520c938ae03e8f72900701f4199880320a5261e9a6954722aa29c42cd480380fa2564401802d0665200e03e83331c5601f4199895916f62e4c00f88030d9a1c0410b8b3f0c062e645b787350ad2261c3fb832b27ee2e9c2828dfe930f01f44ac833310061c0410b8601003e3d94260859100fa0ccc4ac801f10061c0410b9123167e2dbc0688986a37308041918359235b3d9406b4803900646a603e90530665200e03e83330772180c4318802a34f100c658400980fa00248d6833292b301f4a33807d12b246a48d38217171a4d3401882032e9946a603e91a892b301f4aca807d06661974383895920a618b69a686050c59256603e83330cba1c1c4ac8a0ea35b1c1c00451ab86662b8c1d28b96a3530cccaca51a780fa56528c5d64f01713ade24684f08edf1a5c75b876ea2cb123425a51579ff6473a2b9c58f0b2215cc260514d919207ca5fac7f7061e2fd28a3d561105d22264478889263544c67a8954d103e2e6288fc17702e653f428280b8a0cb03442c84f599eb22caa81dc01d0cda31ea808c2b902e601a27e2c65f2e9a3f147fcc07d0ff2073448990750b22218c01088008f1f1e3c395828128753f4ead687c89f3b4b0c3c1844725013de67a88013174d30166028b5a9cdf3ea45b44e3d8cbe42943a889f70d2e5c6c3974131a5de04c2717d6a7269227126ffc5df0c024c843ba8a649857163c2c680db17ae30aa3d7c6f90f5d137606e8206866700ac7b984dd16a20ccc3eac4bf09bf38f46ff8a031e924592199cb1500563dcc26e8b512cc22bf459f8ae309be2e640a28b93171a1bcc17d8333170a165c5bd906504ba39bc3ea4597843a0e340f6935720210cce571814517260bec5c6966115fa2c54188838d066607b409180f71faa0cba091c66525ce55a472e84d50b32167498a819f0ffe05b4a5c8123241a036c5eb44df80563dcc26e8b512cc2537426f802b1ee613745a8966115fa165c32e910b2ad1357e05d81950235165e40b8b151abe1bf44de8ef91719137e0158f7309ba2d44b308afd15c62c5459f8b850dc2165c5bd81ed0ca2137a2cbc81700563dcc26e8b512cc253745718b85043a2bf41c68f790b2e177c717858d0b1e3e0608b91069ef310c47a887530cbe370cb6e974c8b2f0c44a538d65017627142c888ff0b2d1f5612e86f90cbe1d440a287d49eb338dc57e4f558b3216740cf8f54944b4d5c4bf44df88264d5c51288d512fe3d6426f8d7886672bf45bd86f906653dbe068858e9e5f0abc3964f09878211b2732c19900313906192866d2836035c1ad4d6d864a1d541478be91d2d357e5c98b9915c62dec7b781ed0e6a1b9c3f48d5f021d31ee395872f0ab2141a55fc3f108ba116c00a45979e12441a0fac0d706ad06d60fa81b5100d0d9636184d70b36215c0ce8fbe83b3163c0ec8590865b0bec21c831906ca23fc48d8fb126f62db20fac1f5170e0cb40da8431171a)))) (q (q (q (ReplayFast.packedGroup 6 0x84c88642d78e561f7c4d582d7060d0e8e22883a3153d11461d584508747114433283a314e60e4c7318a76874711441c683a314ee12fc5354451848a19dc54f8a7f00561b2c228488d9b1229da43bca8b0b4616c4541939514d51b2e54585a30b622a0cb308a6a88a3091433b8a9f005629fc37e8a9b00a2014c035806d00de013c2288a610d9a29cc5ea88d51a2233a44cd86cb1546091454585a30b622a0c53584bf024628c453d46cb8122024c85b46778d9626d465e86768e874b1453546cb80a2014c035806d00de013c228913314c119de22886cd048a02440468bd504ae084c259cc13247a114e33284d50d961664818859c88a31be454f840794fe16bc54543a799764c5a1a1c071074a4342199c0d70b1d0a765b7812f1119061e0c385ef0bda224a0c3c81f1036105c39f8892825f2dbc1999683167e02c42d8812e82af0f0c06e916124e626cc2c8924b254904beb3a8ac682231c1c23540ab9252218ca9140a5893a1f2c24b8e4680e3172c32d80ab172e01c46748409062646ac19f80a515c64184ac08027059a360c656880f19ea426440f4071825e091432d80ab014a009c6c18909195a203c2048313079e2dbc63c8cf5103e0a9c28e88791eee22f44a0811100e200140dc915c825f196c05585cb172e33a4656880f08120cdc40f9601080d0446656880f0812207c0528909284651c40dc8110815732b467a880f0812207c28e80a5054e009c1668d8312120c4c21f942328e206e40ab8893131602ac4a081118b7a01c2055c2a70e8501c60528cad19ea0a9c4078409103e14746c180271126239443c88bd12120c4c63780ab025e01c40c38c5c814b33a41898409068600941668d83195a203c67a881f0a3a05840528671212a33a46b38cad0b960c4c4848e810cb610fc5cb40a599d20c4c2048343195a203c40f8161004a3a4c1d38583014a0a7408880ca853b32b44078409103e33d428e865b1b06242418988a3115222dc43c84e1053a3a045bd83d908a616f409743a799d20c4c2048343195a203c40f816119ea14740128e930b96360c4a08451074e02f452f8b7709b659f2228c80f062625046568cf5013633a42048343103e058428e8677004a3a4c166865b0b96360c484833709662ddc5278b7b212a55c414e8e811f8e50fc1ec8b710142196432b887310ee22f445488e508a2474406544b3995a203c204881f02c233d428e80251b06242418984e1096621e444988bd115223948758c6f0bd22f1233bc2cd19d2172c6b38b8e859b360c4848ce9195a203c204831319ea207c4eb851d0cee16044b885ef059a3a4c1a1802510f2224c45488e5022243aa166c971121232b4204865b101e275c40f8cf50a3a360c2f780271126239416685bd119219dc2ef8ce9062625045d382451e8e46ac82b49718cb60cdc4b8824500c125c64b88b61195a33d439a880f0812207c4eb89091da125c61e78337195a172c32d8cf50e661cd44078409103e177c33b858119d20c4c5ae8b7729b237046ff90c28cef32b46c185cb1c0a286432d8b4d0a7a237445b880f12e22e5c33b8409103e33d44848ce906263d1c66a83430b0603045e2894108a20f52702c677195a196c67a8735101e275c204881f12122d847028b511e8e3b4666a81572b520b340dc91bf11c133560138cad19ea1cd44078409103e14744eb8d8312120c4c43c88931eee22f446488e5128207cc16680ab19a938165b08027195a33d439a880f0812207c28e89d71b062424674831312e214f444988b711ba23241668bc5067e0e940f9800519ab06e4afa4bc5995a203c4b88409103e33d448483130b0603044a0812f030e2f125b0ccad101e102432d881f0bbe33d428e873313ae360c4848ce906260cdc749834307120e9c01281611f8e21e4449888f117a22a447290eb0b0603044a08bc5086e11445338b8d16c2533c39093f71da247d45c2445188a2114c43794c4978b508ca388e0510dd19de656880f0812172c32d881f19ea14744eb8d83121233a418985b923a217bc9b78b5113fa290c43c8893111e22a44728f470cee3a4c1a183a721d519de656880f0812207c2f78cf50a3a360c48483130cee2f1262ed0d328450b36407840906260f54ad482cd21a52f167bb89409223297c50c8bc491d3197c3c5872a8cef16f481b81b92b51196e20483cf195a196c63c8a05101e207c67a851d0bde360c674867718ba0a9c44788a711262394189833f102e01f4aeb85810b96242485f90ea8cef1024656880f103e01f42e583a11f6d196e03e8cad101e102440f85cb1f6e0e84656880f00fa2d4c78d8a01102e102440f95d70cee3d3c2c08cf50a3a1ccc6c1890919d20c4c62e833f054e224c447888b11ca229c45b8b5921d6197c89b865b097a12ec8d18c7a8cef01f42e58d83121233a4656880f08120c4c4888b5d14022d4cac08f1b19ea207c270851d0be62fb4449888f11d2239445383a11ace0cfc33b90eb0ffa3354976491180fa172c6c18cad101e10241e78cf5103e138463c851d1f6e17bc5258a05111e33a4407840906260e846b392312d2d172e4888e37195a33d404d85cb1212210c4078409103e177c7ac8f190e6a2d8c8518b549eef0a9c9de8ba69eb321743c58851086e508c13c93b50b1924462e585bb195a102440b91309087172c65688171085) (ReplayFast.packedGroup 6 0x359234dc59709be28cc41c8a2f0d420e7434d8a5b0e06018407b8a57016a2eec80389f70cbe1cbc24c8dc28d3700dc01980390eee1b6c3578c311b69165e52585970cef43c4515459789be292c51f802b2cc2168c52145438486298c4058707006a201cba08389146e1db41888e7911fa104c2ef8ce91df5137e3838a9508fb28ac8788a4a82231c1c54a8c2f077e0814088805f25291146a188a2e880f198c3309064875f0c6cbad43a39d9620545af436596d22b549978db482670a3c1438101026613ec03442538106021455f9714822b2d6c0a28b5c81234c14532408d927e13c2037cd951d1d01b634d84971829014e380915900a501ae21b941c80a719943cd8c0b06c90146605940c809f101c54f808d14de013c1e18a6b00a22a8c05890ff151501460468a6f080e2a7c02783bf14e60ee453b8311078629ac1c48413022a246c48c88f5195a0cfc6b180bb1506163c2ef881f22fe094a027c407153e0234537809100de01b40358053009e014454583a3100e02c436687070e122a8c6998a7f14c22a6c41c87350a86361476b8ef487472a2c54185a314fd0e6e3349064860f3464a06421b9ff6164c25e84bb22be086a12fc17d0b25025e0be869a812704dc034408f8cd623ca046ca8b218229fc0468a830b462a2a046ca8b14fe0914046937501250236539825f048a00ac035806d00a201bc0278053012e390c0478aa3028a2a6c36d80910faa29dc62c8597011a2a9c54788d310b22f641718dab14f50aee0ca816c84bf29fc049c5b114d5023e0478a73102e0aea047c08f153601ac036805100de013c02980971c861b6c048809304be266c4e287c50eee150c4068d411515097e122808f153601ac036805100de013c02980971c861b6c688808d14ee097c01d806b00da0144037804f00a6025c721808f15361b6c688808d14ee097c122802b09bd097e53f8a6b0b622a2a08ac4132e110236035806d00a201bc0278053012e390c048808d071a5392047c097048a0244047825f14e604541c483a9072629ac53b802b2ca22a0c10b8a87060e47444e58883090610dc0a14307872629dc1d48a6b0712025c12283fb1b12200c127c1c92589045612f8a73012e091408a97092a660fec201843714f6093c53b84450fa22a9a127c3251b1224cc0e4823d010e0b7c55f411584be29cc035806d00a201bc0278053012e390c048808d1236344408a86cd0daa2a3c1838d1d03ba29dc10e824e860f01ac036805100de013c02991a8822b344443e8a7300d601b4028806f009e014c04b8e43012202340478a1704ae0774109821d14ee0c8c1da8c6106b203ac05d81150e85097e035806d00a201bc0278053012e390c1228337073a104cb84891b1a22097c53086d517a9097e54b8413073a5c2448d8d1100d601b4028806f009e014c04b8e43200e077450b86e114fd025e037806d00d6014c0278051012e335a0a8c1cd0419025e1d18665012e2a7c1d58151151e097c54d874920f207741d786f514fd097e04880930de20e6c52e81dd136a1a6472b8d1682a3025c54f825f1546024404981510dd626d472b8307216e2a6a183c091012e2a7c1d5808d0dd60e8c2288150812f097c04b82bb848a29fc015887684a720342a1409784a62a6c539825f154602440478413073a121c04b86f314fd094e15d825320062a3a129c30714e60e8c3328245221a185c0e8823b04be2a8c1d1910d0426094c46a8d8311f629ea183c78914e6097c55183a30cca01bc036806b00a6013c02886cb14c21b1c33b847d060e094a23ec3fb0122023c46a8cbd1b06247453d8ed5086e0e7423e46c780a2014c035806d00de013c1d186cb14c2097c55184e5221a2f4424e82132ace094c53d807111a919de028805300d601b4037804f07461b2c530878914e6097c55186650cee084c12988d51b0629ec1fb8bd10e563c8409d957c84a707b4048808d04a61bb453f46778746443215dca730cca0914037806d00d6014c027805113ee19dc530820d005e072415d86c722062a6a363c25f15460e8c332809101261cd437386c50eea1f0c8a4899a8cef09144fb81dd04be2a8c53983a30cca0244046808f08260e743658a9b0cee121c54f891b1232344447a85cb049e043c19e8a7b042629dc18786c525ca1b1c55f8dfd1c611b2e3a48bbe8cef0e941cdc6f1073629721d7c7fd073731d450b425f87362a3c33283a30ea21a5c12f898921b236fa12fc24507460e6c54783af04be19943a890a51c7a27dc03e872b0f1221921d7c751214a19940a283af1c7a27dc5f18ff90f5d0ebe33287510d2e429405696f726250e6e1d1839b153e0ebc1cd8a9f0cee2a6c3738091011e1b2c0568a7b1516025c2429709087e0fec3ef8542812f0e8c3328091011a246c48e8d111cae025a3efc0ad14f6024404780930fbe1ccc3e3899b134234444418a17090a077421c888c8fbf02b453d808f012620d441885df10b204bc30e843f0c9a257ca9946cb874619dc54d86e70ce219941228091012629cc5ea88d5197a3444674891d133628c4b8487c71e1e29ec1fd87330eea5a2441a86c30e52300cb88439b8cca1b2c1cd83a514ee398c53946cb8cee2a6c37383a30cca024404687fd136a395c65e80979e1e025c12b4677828a2a7c37583ab0746024404687fd08a326d465e8257060f)) (q (ReplayFast.packedGroup 6 0x551c0a08378951705041f9915509fa308488f80689133511c6e18898910b03f4442933a8ef71decb9d4a878f461e847c44a838732227253fd2ef017129ee2e485c51136179c4014a77ad521caa2a0d35711f9123e4928cad2bae206c40f85c30b821cf439d8155091e150402c808c94e721c443d4a6f97e61db2535c4112a01003680787070019299e7818b4693130e2c45e88ff131126065ba814516f1137e43c87c2875f137c5b8418793a61fc44c0403380660eba027c04f030d2446027891094cb013c7bb4a63809e4252444c04f11111076019804f08391456027851494c300cc0278e9c94bf013c01990a894bb013c019906894b7013c0198bee94af00cc0278bde94a7013c0198db8949f00cc0278f9e9497013c0198f28948f00cc02790e4948700cc0279202921f013c48744a9809e00cc2544a3f809e380251dc04f006642d251bc033009e57c2519c04f006639f21edc04f00660f6a517c033009e4c32167c033009e0b3a515c033009e42220f8c04f03e1285e01992e08a7b013c29e49ab80663fa24c5c04f20892626019804f2d7d2616019804f18ad25c60278bf08adb00cc027856c9207013c01993b28643013c19048db809e00cc6b0431f809e00cc18f444b809e00cc22548d38066013c7f148bd809e00cc87b44db8066136a0dfc04f037d226e0199036912f00cc7c948938066013c89a489180664122126c0330499223e02780331fd917f602785fc911b00cc7d644ef8066013c277400b8066002a439c03310e521b6019886c911700cc027901e90e300cc438486b806621aa43ec033009e2f0243dc033009e226a43cc04f0066225a43bc033009e21ea434c033009e224203ac033009e01d242ac04f10f1213e027889280b3013c02c4803809e223a3efc04f17d91f0e027888a8edb00cc4344743809e2f1a37ac60328d25aac83a46c7802e19de6908b7d0db22cda320d1932e7d16ee027803315d22cf44fc8acf21ca2c022a1c04f00662bc4584951514122b5c8448b7889bf2bcc56c8a93170511f6320881a88b3386c80d8ad6874f2e848d343a39532149481d4399abb62c9a196d5cd170909ee39885570a4d083e1d18458827f3a2c2ce40398802593c08e4037809e00cc48483190ad62a942278ffd230a46842a584ef00ea029c472827a806b202cb0840338d8e11f401c8a53027e28fc1968a4f006e00cc01a84bf18da28dc5198311186a28bc1c686ed03da371209fc32d149e00e45298037006600d409f814514b6083c52382ad0cca1fe41878a3f0dca11f425f958b146e28bc1c98db519c20daa107ca3f027e2164533814514b6292c1968a4f0072294c01b80330dca0e9c51584bf2b1628dc5178393199e32ac6da413f865a298c01c8a53006a0e6452d885d0082299c519880b0a86291c26f8a2f1e7e083c51b813f0bbe39e226fc32d149e137c42e8a67065a293c01c8a53008228cc40586fd006e00cca1887b711aa35542dd87890cca3bbc07b45439016292c1968a4f0072294c01b8033006a179430e917f1852271451b8d111e7e28bca1884df8dda28fa1ccc7b5073228bc26f8a47147e298c525803914a61c041968a4f0e6a1ed437282b1036a014c64b44df80fa218a1d3c5b114950e661968a4f0dce298c39a87b514960bec431807d148e3bd44e38e571b0a28fa196ca4b065a00e452984bf0ced0cb601c8a5318ca0cb45318a4b074e291c51b803510b2299c40884df0c3a30a4519432d874e291c51b839907120cb4519876d11fa32b4674880d1aca056c95f85df20a2290a196c81707320e2401c8a53006e00d44ff83c1077e296c5158a2f18b60cb451d44df87320efc517803914a627fc52d8389006e00cc01a844506da240465e8db50de628fa1d3c3990072294c37c865d074e0efc3b087f8874f00e452986f90cba4a84531807d14ce0e641c48a330eda23f42e580f70ff2004cab383310a860e9a1ccc0391fee294a01cc6c709be2ffc36384df0d4200dc01c83990c9e194452b8a4f016a1bd4357877508a2299c3bb8cf314b51146428884f290e302a1ccc037006631fc4c288db0dea293c1cc8451073231fc4c289030d8e1d0c1c483b90ed91d0e36384df10090e6636384df146639d43638a3318fe261426f8a2f073233b451b439989be1b1c6368a2b1206236c01b8033006a0e641b5836d063203dc6da844514b61f4453346f5930a236c36384df006e00cc40088050e061c1c1c48a5b1b6a28ba363ca5f0d8e292a26fca4b09be297c363c5af147d137e01b803309be293c3638a670dea1d0c52d818d0d9e3404531898511b6292ca188a2f016242123a1c6f50d8e137c527814514ce00dc01980390f86340c4c288db120650c46fa8a2f147228da37ac6c709be293c01b803914661bd452d8a4b14ae1d0c68187c38da628fa3a1ca670d42305c4ea874314763e14b5286192b96291a3a1c325028a298c40586a11cba1fe43358743148e18746678841146e10dc9548cc08e87085c65480af01ae180420f934c8deb1b1c53384df149e00dc0c687771a02298c60b80ad13aa392c51d46c789be293c01b803900fa216442e8a4714c6292c52d86cf2d4e27146ed8d028d372fa414788548b2f156c9f384c289bf00dc01984df145e165c519869b14ce01f442c885d148e298c5258a5b101a179436d839d1aee) (ReplayFast.packedGroup 6 0x33946418bd911062664685918914b9031659780c516a6268455b8a950e122d6cac58b57030e2d5435f812f031a25f235fc9a1156e2a543848b5b030e2d54ac58b570ca21b34597800f0d7e177c42c8b5f0e6a1ebc6c3899b12ee16323d7c9a1156e2a543848187001e216435f958b0bbe1dd40da87ad8b1a163c88392251a92576235fcb531aaa1eb457686bf028a1c2442e8b5f025e2d4c209917f1396220c54a8ab71e8628e461346bf8d7e2d043d7897d81622d7a3d7cb530f5e2d5cac58cb88f5f2d6c0c38b550e6a1eb457686bf168248444e289c7116a395c74384a5165e2d6c0c38b5516a61b3c39a88171b0e16c45ac8775156e16347a5807f21061494394866d0cd641923d6c6bf16820efc59780b1100e2d4c2d88ab72cc22e9406e927304d614bc30a817706b91afe8258b528d6f4c4441f4691a09a2d4a323c49d0f590aee32f86f91b8642cc25d86b702ea16420c3cb2f16a602fc57680c509ba2912062cb410b462d4a05fcb53209a345c0c38431017e03140978859041e1fb43f48b5f08260cdc42e8b5b16a6481c56982fb073a5bc436686f90ffe2d5c64c8b2f00562c144be821d0eea279c21b86470576215a323d433024202ec0758ef3257d061e062812f16a602fc42c885d13422adc0c38b0516be2d6c1c5920715a60bec32394a70176374421c80f7082635944e58883090e068c82692070b2257bca23802b0976593c34846478826575c3238ecd04ef104c40f86bf179a177c32f87330b1a163c85987f9097a31ec0eb8912830f345c08fd741023d03165008839018a3d445af827715a6345c0c38b5b0e06290c3d789ff15da31046c98b04988346cc527883f04261dd497b47af830e2d6c3818d1704ee2b4c0628b5f16ae319c4038aed07761eba521cd93184d061e05f80c510721ed443140e396ae1ddc56986db160a309c10e80e3030e20fa4d0cd1916a520b64fb92da8f5f28045828c27043a293a13bd2072e925d04903804b018a2d7c41c8f510f5e2bb492c82768f5f2adc5828395184e280418890db1485031606280ad01ee05143fd811504862b4c597882d036a1ebc26e8104905b494c5a947af828a1fec08a81b50eee1ebc5ab40c596a61fec08a8aed04862b4c0628b2f20322684441909d01ee511c4168b5718b22c147308661255250ba416c65d048603145698aed16a61fec08a8b2f20321fe44d08883213a03dc730910b2acd03160a287fb022a06d43bb8b570df238f205fc4e9025e31046328b57018a090c05f40c599e613a40978b5f1ea231945ab8c41105a2adc1ca84450eee20fc4e988ff1bb603145698d9f191a2bb2416c82d18ca2d5a416d71315a613a40978c41088a280410e80bf16be293c6368aec817f1a84569839306be1fec08a8145017e20b462c80f7015a30e2620cb052c3e13a40978ced104232645ac44e989d22d623ccc45f10a2157c3cc9391033e066c85044e99d4a13a405a8b5716a600345af865f160a114484987a30f162cbc2178b5b01ee100c2d88d6089d3197c37c84e91881358649c8ab72e262b4a274c4e9241533ce6798b5a9a2f32e45a9482d8632113c07147ad89a258aa05fcb5d08622d4c3d68b05017e4b9c5a085a71fb502fe5ae87ad160a10c47e08ea5025d01e61fe8ad300f202fa3d6cb5d086220b4576838b022a28043f687e916a600343d68b55228e4b9c5a0891f15a64a240f682fb1a2e0fec207841110621ccc33e897312f633945ec8883133235bc8c4888d1d11345e1c587ed0fd2375c59747ad96ba10c40068b5516a60d7c4168aed022a3f0407b812f0872345c3998d010cca2d5c3d68ad31aab003c65c4d198b622cba68bcb5d086220b457683fd001a2d5408a8b531ef62b4c68b8b411fea003c55b4d1781622d72680c82f106205dc757842d055e0cd463d400da026003267ac4a32acd338643d88cf0445335e7f782b699ab316cba08cbb0cc212ec73195fc99774fdc954926a9957595c8834ca98a5e41047aa47db843a2fcc8c084370fb604ba63fc4dd01a2198460444dd8782137263ac7750eee3ed40974c619e5e47aa62ed17b0c71316e62d84bb06ed316e1bb911d07ad315e6ba8b0e9863037475a882b17dd305610e8b6081eb198407a80e69807021c3cb972880ff019c03f4bff8cbe413a3d9cb3322ee1ecc80c4bf183ee5512077c32301dd2fbe1de940e97db59842344be981623a125efc8272c0e2f5a5eac835057e3ad25e9c0870ff22a749724a299eae2da4598950d15722b540228a2884ff55ec13f4bc78976559a5e2cb6b0c3218746d18b5c94932f143738a48978b2b7436a8b7e950b13545424bc181ba0ef4102905a8ebb12f43ae456d8eea5122287cf8b0a1e14e42d887df0ad92e9e5d38b3097672cc456a86f316d12e9e3708b6496c3333c6f09180840f03741d9820688d71c141d8846a82f311940bc4aa781be05f4a8b8068954b197cb68869c95471f6434e4a9f98a21e4c96e80148ae3067c2b84a9b834e261254bc01d04152a4e0da8b88951f0cac54780148ebb1d7434f41e983d2106490c481982c617f22f8d43910310de61bc8141010650e42f8953886f30de45e985050cd641549a682872ade0af48bd4a8f88ba0b72545c09b10350de60a08379290a559c71a915486f30de4ab381a1033e551c545905486f3559c0428bb30342))) (q (q (ReplayFast.packedGroup 6 0x1dd403e87ad00fe420c4d089a38a5e1494afe85910e523db433580d6934306d43ba807d12f73d2c93b922492e71e9c4008c0b2a6108d659e8b6d12e62e2c11a897b0ebf1d7c0ec866b0cda03423afc75f244a32ac43f475f80fa3d2c2c680670a4a420c39495d10f42302c3af497b846a01f4444811f09ba197c05a8afb0ff254d4ab38331097642cc03f8c08846b2e4459e8f671db2562c11a8ae100562de469e966115f6544c5c586650f3648944bd8e890e6604f42c6807d12fb14947a4861492f72e445c58665073a266c68888f520e628c41098b29279655a211ac97b0df21974444802b1f9a59c426a8235190925ee59e8b6d1db21374821497796da25ce2d18b4e91132db459e8707152a410a426c84d13462b22426c2cd133219145d444d3803a134ca0b48258106118c16e48218cc223ca3edd49d0cba1be4b76475782d23a2a35fd29d27e627142df889e8d2300c47e246459b52361c56741f9a0be07e460245d58b622b0a0fcc77703f116167eb8fc11655157698284c30aba1ca2279c2872ade31ec982850118ba16621d2c4d11db90e8e2c287fc850b183467142838c1a41940a5c60b1d6a180c9b5814b050509263058eb50c060a1481d418f874a063a0cbc84f11dd063e37581ed0491061e0c781970241054620983451c5a0cf405d867f0fda129451340c594c2452a03ccb590d7e2d6c0628ad305f605445a9864516be21640c38b5507460cec9738f1715da03dc1fd81ed073a01e41899385156e10e47f28b0487471afc5ad80c515a60bec0a88b530c8a2d7c42c81870d2220c4419903d0eb205d41d18aed015a2f747ad80f7160a0f0421c8ab71446246c47f93ed2e590e8e3228b5f02a221643488833207a05ac0a788310e662d0435f8b5b018a2b4c17d83a3030e2d5450081ed073a1f6c1fe840f01ee33f45828757116a344447a85d5142613cc44447578c8a2d7c0a888590d22061c5aa83a30d7e2d6c0628ad305f620c439981ed073a1f6c1fe80f7133636a43ba8ff28d231afc5ad80c515a60bec0a8864516be21641d1818716aa0fec34887330eae457c57681ed073a1f6e836891b13363822348c3fb0d7e2d6c0628ad305f605443228b5f10b24034616813d16ae1a4457680ad01ee27cc7528b048d23061c5aa81510c8a2d7c42c900d185a04f45ab865107f61afc5ad83a3018a2b4c0f68691160a3f94ba44691873a0bec1888c33270a10dc63a464596b21afc40b8b5b16a60314569818705f620841078691156e1914ba389fb14462bb41fd8437064a0fcc1f88eeb0bf60d6c8d696b68c8b1a4455b8b5317b61afc5ad80c515a60bec5a983a3030e2d5439a891d1cae361474485671b521dd4410891b116a45245768919195a205c1078b5914021f6c32288248d230e8c0628ad30d7e2d6c0c38b550e6a1a444cd8b5305f6361459746918d22205c410820f0fd21afc5ad818716aa1cd41d180c515a622d48a4867d15da077419283c1174520865a9882120991a6e336869a90430314569818716aa1afc5ad906315da4dd40628ad3030e2d5435f8b5b20c62bb417d8b590e6a2d4c55b882107f6100c23680f6904358c440e47db864a3d942c083fb082a105c401892b1da607741aa835b1c82037c06b8d6d1cca3baa35fcb59018a2b4c35f8aed073a061c5aa81ed028a2d7c0a8885d16a61e2c69488510f5e03dc75895ab08be154458282b70622043c37e88f116ae2f643ed47af873a07b45288d0911e2177c4ce89071eb11afe0a8885d0d7e33b458246bf8f5e03dc35f8b57028a2d7c0a8885d16a60314569873918da2ada3d7c7d102a11ce6b2a921c8d7f0514b1743a3830e03145698b550dda2cba185c169028d059e39a82fb23c505460718b52822b0c941ab83550bf64c6412996b702ce006400d840081c704bc0628ad3030e2d543fd904b1682038c7a8811502a22d5cb078b05197205143878d9282a33f04056814508624b9c062818711f61afc75a882710560a1c90683a3061608345ea40e3818a054407b806120962d0406280e326ea2ada071c12f030e2d543fd80e3022a2d7c5ad804116ae054407b80c515a62804a478bbd1f3a0ea44ad86210c4617d42fb84de82a304bc3fd80e3022a2d7c3d78aed0e72061c5aa80c515a628045828c2714a5038e8258b41018a2b4c0c38b5501c62d7c8318aed02a22cba3d7cb2f018a412c5a08151a6ea291207cc77d10f9038e8258b4101c62c140a880f90e7332e48258b41018a21320a8c0c515a60ea41ce8ab726ea2bb207cc12f2aaa03dc0718b05018a2b4c17d818725122d5450080f916ae1ddc7ce8e4b13aa276472b888325661f1439c8a1681f304bcaaa80f7018a2b4c17d818716aa03e473d8aec81f3412c5a080f91971038e062812f06be2b4c1c980e3030e11145ac866505f61ed48258b410f5e3ad43ac897326f611fc55b83fb26ea2084b448287241a49f4185815117a925ce22280c515a60e4c48d891711fe320c41f87751fc25a2407b47af818a04bc1af8ad30726038c2228b590cca412c5a087af1236245c47f8c83108218642c6858f1fc2166424b914501ed1ebe0628ad316b20bec8258b4126f611fc55b83fb2c0e467235fc7fb022a061c0629289160a2b4c5aa8a010fd21fb47e080ad15da309c0f6838d05f63ccc1fd840f106a1ccc33e897312f6) (ReplayFast.packedGroup 6 0x123c02c87930f333ecc605479380b24e6424742378f4a1e9c9ed8015277647ec75d85a080bf47bc605805f02f21e943c7405f876a0c8c79f8cc11266017c11b478f82f20df626b837d0b4119d62468926896b203477a881f1aca29d4a46448f88ea016407e83bb0b023f9401d8bb50b2e280a23ac0ab00b90aa642e87990c0d016602c88170b0201742d185a7147200ec5594155865634b457a40ab8b4e11d202cc5810156017402c904b042e1be4009815501ed00c610b865d006105563b1920718ce018202cc0ab102e01643c78a0e80b301742f9812f0cea27446568e8f102e16047bc861d0aea24942e08513103e0aa42e18155015619c42478029091a016449684b4891f1e3c33a89d31bb625344e8805d025e18742ba85b90156205c2c08f790be616242d18763004a481c5808b3516722b3cb1c8777091e43523c7c0ab025e01742f98581102e1c0c2d18763240e319c2dd46758cea017225ac5a309691dce0508153025913ae0da8e1f15150c8680b805c815701742c085f30642412c2758cad0d72004c7ea80f7042e04bc40b8f7916020c6484d839307162b3c0558ae88d73168c02e4321864219d609785a3199e2c02190c5f313a232b4275832100f113ae40b85811ef2207c10b80131ed224a43e44321902e16047bc85f3025e2744656881f0c3a25142d196a71672104c96b8ae901ee24a440b85811ef217cc09789d1195a16e440f83fb0b46259420985a715d22acc4d380be822b150432640bf87820452018c013006231a202ec581068e160405f8aef00ba2da4190885d1d5a5b7c01d87d101ee296442188fc8643160440b812f06422c1c51c803a864302fc577892f140a1114188838b1dc6293c5258f11064219d45b28b63017e01745b48aef125e281427586b9025e047cac58b0715aa111462046b990ba319205fcb310b02205c05f877313fe496437c865d16d22b543c9807900fa004c097886301ee25e435c8ab900da077446c4773817e160410b80790f262da438181a398ce0d1a05fc92f0b02205c5b180bf042e2d9403c91410ca215d43c98b690ee604bc27583c118da269c633803b15aa1f345b38b07265e11141c989a901ee04541fd84210d361e040d180388ee72da4166c58110ba31b41a340bf817e01f403c87931d5a2da205fc581102e24a40558b690f2601e44cf8b6680bb1ed4598892f0b02205c577841300ba2d8c3b990630dca2f3c39a8ad5138a22d447a87cb0cf6218c9fd87f1186a5b9202ecaef0f6a28142c0881700ba222405f807d002604bc43180f7254e0b3448c909d15aa0f0c1dc8c1d145e2c1a02ecaef0826160410b8b6500f21e3c275815b16de271447a88ff023e481c5838b672596017456a831117e6197c577811f0ff24ddcab38bf529da125cae88dea91131e3c5b7879315de056c4e288b50f9613ac2f4892f0cba481c56a8dd1023e442cab493768f972cc44978b6316ce418c5e18ad500a62d923c9c4eb0bd215d4598892f0b020f043c98b630ee61b9439a92791036194440389c513962d9438088b5129a220c25f8ad500561a042c48b0705f6077405d83931f620d740c8842101ed1e4e27585e92e422b541e0892f18ce5b9c4e2881f2c8a0fec60f88f28f1f16041a3878f15de205c41c87b510c617a4497879327f62d8c8318c3515a91e4e40b88390f6a218c502971315aa291c08f8b068f1f205c41c87b510c631b42754769930a11fa35cd6c918191a1643888e08c130ce42fc887c871b0e340d74081967a02044bb42198efe08646f145418a7e21e44a1438d90d22302040c0811909093e05781470d0908d63288a251bd1038e5018bb50c321324a81883c8103020454a8709001e08d4431408181c602041c6832b049d0e3611a9474849f038c1dd8a03176a03f46e390268103038c1dd8081064603749b3824f1479038e071937515c22c4c5c1821d046a2e640408b7915f637d46d38b3c81c72c4c9ba8afb06222b841c680e30dfa2e440408b792a2608d45cc8b8b29ce1994ab4854111aa41cc10984528a831bf46748341017616446a486b908a50c2605085c281c72c4c570808116f208d440385d107120f0457d9513167a1bb40408b7901c62e0c188823517320c2484d843129121994926430981022de467489751462193c9268b2881c70c442a08bf2814b197489f8cff176202949fb4081990a268c3c789ff15f62224015870316da08d45cc84bf100e33c4589838906220c240718f510102333c5b08c2913a6084c07588f525ee1e4c3e5907903ba0d046af859a861312fc88587030cba31444ff802b016e59c4304803d0ed20c223c7c88915c2268c3818b6d046a2e645c18c8518ce201c57d838907762c4c1888c1517162d7c32f87491f06085cb8580b70f1e005215dc7f92ace12ec37c82bb00623b7a4d1cb91167a08d45cc8b6d10c620046328707215e2b8492990191652265c6418b8b194a197c6e1803100423b7a4bdd5a50b35023e16f950e8073023c01c41c9839208f23d6c45f1f5d08d611a90fd046a3ab45c1885d167a2db461d8d4710a23fcc605817905b62c4cb8c87090e062b845038b791b4e2bec6369042846b2cf45b6823520851e8603e873329161eb43d087a3002a302c65585990b1a57f453e929300fe3db4479930e8f5b522c399807d0f5a268c4bd49a1836a)) (q (ReplayFast.packedGroup 6 0x404cb1c8fe5164206d458583fd2a4e552a255c4dd15e6481c56c839d16fe2d9403e8b57170620342f28d65082627144e389cb11ea395c44195ed0c962cd4a4890190e6606d432f82e717ea1fe2247cb7100462d1c402800f0fea0f0456c8cf715e5078e097917f138a23d440b880b1a7e0cdc183806101ee18cc209807909562d9c097880b142240048bf89c912d6210422485f90046123c0f1805703561934a5e85408957210421b863308160c3c1958a2d06423d8a0f1c80b0c12229445c917f139225ac4df8923138a23d442084490bf2104c2338005062a04b419f833d0b8a032c0f1850e891f38cc5be4467a2fe26fc491880b108211242fc84130c1221ec45c889b0b861dcc233440b9986163c205859088cf5d8418b812c860f04bc405881708260cdc0118a390906119c30c85990b3657f412a849701d614bc2ef8e7909821a1c3838307192d119e0118413025e202c241848f13a232b4233917e891f04bc4058d3f1ef9120e10b8ab516065b2c7294475802a18e42cd8f2314e2163c2c88e1d0fcd102e297861502d63062190c7032de10c1e25d8709152a012c09780ff04aa441cab38dc30c5a4d3453889870d1a0c142f882e504e10b9e25e84bb00fa1d4c32f87f90aba3e3a162c28f1dd6326c81d423f8826202c19b881722fe16ec2a189c5195a22d402e8d39159607b411f429b9c6e39b2120c445149d08fe1ce8651138a26fc45a88f51bb6320c8fb833d1a260ce451941e58826271447a9341073e22d46a786511396220c369867b112635fc25381ef03ce21ac473829b0f8506ee04f836883471cac97187e282231cec5c3405d86221114b5d4059847e09048fc82e71f5d008e02e82c51f52008c183848f00b201f403c805d034604442d181bb1665068e35c81e50c320b1401183070b020c8438781a2864302d432f8be10ff248f42cc8a7d092e2a92177c1ff273e4954166c0bb25690b2601480250b11079602e85a700ba3b8402e8307091e016403e80790b4607940ddc9f92d3606ec58041e59666008c1e081e5064a016402e8307091e01f403c880d0aea17cc617962d104200ac0328191080207fc1aa83fb0b46207c4df8923166e170405a84ed153106ee32881ba83cb0174011833700b201f403c880d0be603dc2d185a703ca1cd439e873b1aa215d44e289bf129a248c4fc85c10b8637240958855100622a449580c922ca16220f2c05d0b021d8c02c807d00f203dc406857500ba17cc2c08f4d137e248c2e18129025637244e38e57138a2534b7085a70b46008c19b8c670d9a27e417782c9059a07944c287c6859317cc17785110ace162499087c701920b24453887a85df14e42a29320859b008c63386cd00b201f403c880d00ba16047a689c5129a0cdc18385750be619d42c480c9114622a4452887910aa0bbc2058edb14c22cd20f2c05d0c96016403e80790aea2034b7085390ace03dc2f985811e9a26fc49185c3025204ac6e489c5116a169c91981e50f86357426d8eb724f1079602c807d00f2203402e85811e9a271445a92331396220c4a68023066e0c1c24785750be6102c16688a30192162424681e518a62614996848283cb0794438893c859b48cc26d92790cfa12340f2886a858b0164166802386420b1402c929f09560b14183805900fa01e402e8475020e005c903963909620e2c40685f31aca0c444068575138a344447a889f2bd6195c32c880d0be6529c060886d110e168c56780231b6d12c62478a3500b90b1602e83072d36017402c807d00f2123c1838321058a12c440685750be62dc45048b092a2a12d41c594a70b4e27144df89cb018223fc44f89231106195c32c886d10e222bc45d86170b8619e40bf844327a519e60788d7d0ee5185e457861b0c3e21f4078913a8963203432884b1138a5a9ca6344b18aea227c1888a3489570c1cb4d805c858b0c84183848f00b201f403c857500ba17cc25582c50fa23aaa255c85d00fa01e4406864f1d3e34a43c5861918163fcc228885105c23da43998731104613b484842c580b201f403c880d0aea01742f99694837720342ba85f32d4e1cd43678e2f138a271c96892790376376c72b82c5063a12ac258800b10da3c9449f887d0c3e13c4b70430788ea01641838ead002d0c1e02e87b5060e123c02c807d00f220342ba85f30f96185c36686f90e021ffc3c9879b0cca50744268619137e248c51a85c10b4613b4567900917f219e447980f68c2f0164183807d10921e6c332941d1de2302c30b827a90932a543da81b500b2017403e8079101a16044248c67100e235432e8982909301643d3805100b11b1642e8cb2860f0c1c54a830700b21f2c42e801710962124247807d00f2203402e85f3111206d446c86c50cba34345458ed71085236602c87cb10ba1604247884910960c1c44481b5002e01f403c880d00ba0b94795907d18ce2356686809b056219e2444c6651d2a1b149ff8a9d28a10c1e02c87cb10ba005c4258849091e01f403c880d00ba17cc37c87010ffe1e4c332884d1396220c18380f70806252a426c80d0be6474440d87c9096a0fec399832514ed210e32287351666406456b47938e021be40da8a8b1dae1b3437c87928f9701647568c3500b233e400b807d00f2203407b93ed18da319404d81b51a1a213235cc6b9166d1e4e04d8644891f) (q (ReplayFast.packedGroup 6 0x1a56208833e830307b4728818f067a057c48740c585f61b5cb828487030206ac44680c48437164c10d84bd0d2a51a23f1d6f310a51f2e36b877918e51eae3a4865f0e561ca42a6941e8c7719b48a940a9815213ba0ddc0a303750ece1d9832322be1eac69a403799a20c6401b800509dd14e621f85390c763e123dcc17d0d1a590a12fcffb097a097a12cc6f104b11ebe06e94ba8f2719a4aa147578cc2411a353c6570d4e21ac3df85670f851c8697388270e411d4e41a87219a460a1c75a44638f16216c23188508e3f0c5c43846f38bbe1634aeb43dd89ae0f72373ca8d272e0a34605414b8c1a052a372c751049207fca3484bd21e51ae63668c3e8d0f05a400c46758abe570431c4641833620922b1c5630ef21efa197c32f2bfd18c610991fa8c5b026c94e4569978211a229ec0d101ae0f320a8c1ed02a10ffe43b83fe89ef26e444189ad17b226bc484843909ed14c661580d089ef0c642018d5b1f620f4c1098f9489e70cac55f84e98eae0fe2233d05d0ff90e3e2098a4f062253ea1b7c065097a164c6bd910112260fca1a9c2e90342157c00a413386224612049c28d050e04cc00a84f72606024a1a8c73f0fbd0cbe42a88c0864332dc199430d86a6163a15dcdad10f214f214dc6511a26296a14ad1bb10f509fe706831b06cd08fe7068224841b1d5c1f8407996a601e487a8b5c83532d5403e8b7a82470cc41b740b7a47a1d5204bcbc717e9010e3288d030352338201ac8072bfa16441a880968043535c3fc4009960e2c041c7800900422b92004c20d26ea083426e8b0901ba002402187ff0d9a1c247988b0f1616194493985910bbe30c42528b13006a49e2010c043041a0084383870916122c3c583862d01622c4a010c00900861ffc10680210e063fdc5878b0b160e02dc42c8b150eee35d44cb8c83299601e4a3b8968816f2c3c5808b070ad24b2c56589f11626218c01a841300fa2c142f28d65138e272c72b888318ae18c438f81b30b761cec0d587de80432b2c19b80430d9a00241068b09016e2c4c01a87b7047e1ccc5868b0f10ba1bf458a8b0700422c2a021c20d0086201a05bcacb001205145848b0d066e4b2c58782fb10b207b405b820d0056048c387423f806a418a004c20d18da003c4008009162648e411f8b0d25ce199478b93891a0108fe0a2870f20262c32004cb07041a31b4572800f1596200440b827f047e1c0c5878b0d0cbe002441c829b057603da004c703161e00d45658b15001213a42f28d651ba2271c21b8e571c0e315a11fc27f160e08344008c6d15ca003c5658b090e1e1fd411f8b1500fa1ebc21780f6847f2c2410688010d9a31b4572800f159600d43db873304fe1c3c3fa8b0b160e20e4010c06101ee397411f8079004219d45f19064847f1b342f2823e84ff00d46368ae5001e2b2c40086fd0a621be48318b08841b2c0c2338b00816f2b9457f8fd525aa0cba021c8010086083403e8863016e0f0403e83c300c203dc1908b0c841b0f0c56583c115ca010c5898035052a2c3c8318b09160a104c58385e5103e271c72b8acb161e0bec5808d750de636140da87332de25c72021c801041a1ae4021420d8c061902021c80116122c345ef820d100220ac1fd8145161e0f0c56586e707822b940f68e13162a0e242c7858d017612941a2924711ee246c4e98cbd213a010c07b420d9c262c543438b0507822b941e18acb028a2c245868b0f0dce07b45838389106a3ad4124820d09e62c2ca65830d0ca2274407b8975050e0c3c13f971489e720d4124860b1d6a384c33287f909e65af426090648d732c147098b1510221a1c14a8b0f160e0f0c1e087fb1c7a2a4c6ba963d132d19e6859858f0b1a034406d84bd0cc629a205bc0b7161119062c7807d07860f041c48145055a37345ef83fb0e42034472e92d50c821a446758a2c88cf168c583430d828a2c3c6338e1315ca0c3458a4043828a2c3c17d8b05160e20e4a6582450dce0964586804302450a560a28b13134e2b2c582803513e2201c653838907822c545728b070d0e179414a89c5137e23d4641892308ce19e40f68b088cf307748038b0c88cf104c6878d09068a1fcc18a85c30b8215bc0a9854508cd02de58081451626201c1e08ae508262c1c6538b150712269c565803503da1bb47b887410e7e02dc58286870bca0a5468789c5137e1fcc18a831711ea491c4918a57068902de0a28b1300462c0c6538b15100e0e241e08ae508262c044d38acb0dda07b47b887330ce22c3403080f7016e39743c6867517c63dca33ac28d050e50e49c3462d8ce22c040118b03102e1ed439a86e50c5a3a0c03e8b05056206d42d8875f155d18b6580838f00462c0c01a958b26ea2b2c8318ae4894312f48ab4285850a303c5c442859d6a0abc15a82850c1a18b403e867509fe2e243c58c61264612846a6467582f2192ea2e8c228c5b4d8c9b0446388c6118400a87970e96308c2ab872d07be20c2217cd471d6210ba304c8e311351106110844106cd16ee3dc8a61030311fc0c084868b4f4ab43558803036e46fa2aecb6509ba5a722a0c397062226bc674833f1372220c4d68bd923964fd47a18803013e2a2229cc9d9110637ca287cb4700462e0c42c84ab001e12d63878e1289572d94b4e84ab096359bc55e44ab8956481c56c84dd15e62dfc5b2885905c6) (ReplayFast.packedGroup 6 0x2ac7d78f65013a163a0aac28d050e0de49c3934d002a155c8b48a7907de3d92048c0ab1f5e024406787f72e66559a067cf65015e0fe2048c0ab1f5e033c04880f59eca02741fc409181221fdcab3873109321632048c0cf0156489c07a806902aa0af45eb8f2122c60fc41fa87f71d1602442ce41559f5e348c395926526d61fdc335809d1895033e2c780cf01eb14cc292872c819f02ac2c7922700d2033cab493230a5635242c840cf815601a43fb8c4d0c2a163a059c507244614942c940ab81560fac72e87f91eca34b404e81d881573974055801901663d9433583e91c6a03d4398849d0a021664b8786388167559cab480cf0e4e0fdc05992e726d620ac291858c8167559cab480cf0e4e0fdc05980ab03f6326c2308c0b260a1662067d5691b86033c0aa884b12f607620aac0cf02aa3fca067c1552ad2559c00c80cf03f63cdc75a824f002a0674a94957917ae46741ef872c849f0b843f38c010e5907ee00c80cf2ace02cc05581fb1c6a11d20fdd567003203447b780b900fe067421a901482ab006471a80f481670c947b280191cba23cc5f082090172067405980f502aa0a1c1ef921482ab4c643968a4d24c903d643f91b681671c9c98c92650a4a148c2c940ab9cba0de403e801908e246dc05585db0a0a55a47b7866500320952055d34d2cfe55a47d3866524a258647dd4019865602ac00c837901663d94891824e81670064156832b01561fe407a80b307760ed40aa8cc303b1055605983b5003203d41dd832b01561fe422d85f12202076207ac0b3065602ac3fc865d18b502ce059832b003202ac3fc8807100a4bc42c685911e924d3407a8155093e1ad4949855b1976354c50181fb250d0556055801906f255ac2cc845b1c7503d6331865d01ea3352059c0190772201c38387090e02354a00cc32b02aa117c00c83b925825d741c080b305ba3a2c031816917ed02ce059815508be0cac00c83b9070202acbae8f652b76569467e8ec90b1d02ce0aa845f00323d14055885925ce02ca00cc15508be02ac19582c500320aa442c8fb50c0e3ad4973855f0c8210941e5801485530064162815508be0cac03f82a902ee10d44998cc11d160fe416f823d18260b72154c45f06562a3467e816b1d160e1c16f823d18260a4a00cc2c502aa0aa422f80ab0656052c03f8375080a102c21a8cfd07a205ac00c443582ee10d2205c15508be0cac49984e919810dd6775866d051e313a162c15508be0cac1ba84eb08161eb47758c21051e21fc0b494371982497c162440b8156055419584eb1eca0dd422f8f6f182634b4b1b840a89d702ac19584eb0ff219bc9f792a88cdf0554055832b06ea117c66083810776102a275c1550552117c195840509d60e1c1198ef7214205a41e8801889d705541ba845f01560cac27492c712660eec661858e89d307442748ef6880b0caca28437588be21647da897311b10aceac582b282ab055447d832b06ea1fe433392a90b361674888912682ab055404080ab016205540408375080a05143878d9311c602ac19587f9015a19bc24d95fc880b0cac05583750ff2197408f8cd486eb0cac612837487c3406459b4375a93a02ac0aa808101620dd4055832b02aa02040a580ad025e01e42028b670c3a0f82202c1231e7a508401743e186ea055404080ad025e01e440881450cee101479e812307c213ac56d41238cda048a202c9d51cae02ac195814b015a20d420287590cda00bc09143e18656109c1f08e8b070d19deb95967a89d70dd40aa8081015a13ac3368e971e7a048a275c155010202b40a28079025e2044195967b16ce27544ec8e57110610141fd84eb07f210dc57a8f43073a40b464e44eb865636c2202c0ab0656052c33b4375865607543fc41e381020514524898116e21b6c56b415586ea055440b81e310c6200451c870e83c70554055835f03c61fd4a6043d7995a3bd45b341e386ea0cac7b28e610cda0f5c05581e31cc219b41958f6506ea4194afe41e382aa3984055832b1eca08240ec41559932055440b88631fca53020aacb67025e01e42f287031b26204468e815513a232b46b2895282ab1c0c68e812f00f218742f280ab1b260dd40f1815486eb29b4202881706ea13aa1eecef5103a104c577437581561bf46c9832b08161bf4403845d08b60dd41ee801489d704bc03c881111f62d9c2f2861d09d5101640b83b5080a525a154c45f0d8a0aa2497c08100462d22042c08501062a3a303c8590c0d24b682f877712533ea45a549279cde2d2a47bc66b0e3a04dc1fb40ab8156235601d8346909b21345c340ab91aa247c79f88d9002602ac471ce611cba19ac75e48d990b2451c05948d587720cac46a8f0711aa0ee41548d3291ab02040119741168a2d2c39a801300f220341dc95d7103627146ed88d510c6573c8eb48d58102008cba08b4508be3d145a386510d9e0ee422f8f45168e4b1c10992c10d561dd4460cc0b272d02aeba08b67169204bc03c8145036a20445be8fa90b4602ac449c0e31665222650486cf18ed221e0d38449090121de0128027068919de0a281b5106a1ccc33b8b868167051442c80b2909b275472b864516cd0bce4c2838b090e0bcc20784de909303dc5934825825e2e5a298c5310b1d156692d872f0e565c542ac8abe90470e848c342bf860a0afa410d5670505)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a408b8437030a186430d885710f621f43ba88c7126222e43b981c303f21fbc2bd86090e863bb435886d90a8d07e644f85c7037a124c43841c391fe0e2c188880d000a15f404f889f1ce61944351821d255a07ca0c2c1850afa0c220c2c38b038606147c581ad0ace15941794185830a032a0e1c1ab02a6193424385c30aca1eec3de87ef0af61d0c35541859146229443c895114c215942db864d08f6473208bcaeb071641ac53581bb1e86032c07acfdd01e103a60bf84430f01014e0ee80530f364d6483e8b44817f033c04080230122004caeb8079101a0064004812f2d9634fc4e88cad1aca2bac40f83fb01d22f846ef8091002602fc23640e98102008c4068d6515d62d0c4318c6d1bf1033e048801300f2070c09788110032002408b8e5d019e02b40a280f501d220d448f81fb13a607e4ab48375241a06121bac013028a02b447f8079025e204400c8009079e1fec61c832f80f200046fa85752a125d620fcc8ff00f22044327866518720c4444f857529365d62074c0f50122004c03c81c3025e204400c81171cba033c056814507f6109c0fc832f2ad219941ba80e91ec50dd6b27942c81d3274449289d3002601e4408801901d2049486e848315d503a647f9567003203a405c80eb2486004c03c8811003200242228c291b7a41aa197d36b0cd613ec71c87f883f30fec07a8091002601e40e1812f1022006408b8e5d019e02b40a281f903f73d8c41e8665241a1dd4ab4823b279507e6009801900120f3c3fd89d91106249c03c844525f611fc17d8ac92dd200020e1c85902ab3fcc54387e281eb1fec30c815501ea20920aace5d019e02b40a28091002601e400c8009180a18745778155106a247c56a8c5916ca19949069569030b08ec229415580320024048801300f2187422280ad15de0e2c1888a050c4e18940a28c052d9620441fd936b0a1a055441f89d313b223d44418fc90ed1055621381450122004c0aa4117819e02b40a28091002601e400c80090bbe20d48a383fb084e4dac42c850d025e20442228117108220fc0aac77503f219943fc83e32645045e22289d313b223d447f8883022e2d0c5778a052486380c2f583110716472c1978480822f276444189d311fe23d422285e70bc227f4575906b06220e2c8e58c49067e221c3ef88af0c7d00064088311071634fc614919b1bca274c4e88001038623d449285c30b82029c0c2849310e222ec3b98695025903d67488859150e214a067ce5d18022f5c0bd87f917ae033c8a3816b0ea230040a280f50e360fd41748a87075e1c64ab3809107961ec207ad567003239746008091019e451c48f8bd702d6045c0bd93cb01e9045e04793ff07e903d604880cf228e247c3a881452159033e72e8c0117ae05ec0a787510e6602b40a28091002601e400c800910b204bc4088375061e559c0aa80f5010e07ec268862708ae033c7b189d313a227544ec859d11fe249472b888301d6045c835415586ea559c1878091002601e442c812f102200640048bd7029e1d446008733015a05143ba87190e360ebc62e83cb02aa166431384c9107a274c4e889d513b2376c4928e571106249c08b864316890f2e26a84c709450ebe2af954886eb39746008bd7058b1fe40bdc7f711ed03d65eb814f0ea21ccc72e809101ea0a3400a817b2ad207ee42c80ad028a004c00c87f9061e055426a80ce82ab01e409788110012055430e81f92d965b045b28575088a1944812415580f220440048f6313a627444ea89d9116a23fc4928e571106249c08b89fd16862bac5a28b47071611043678327125a22343df4117924e23d445a8079102215d444f925d2d3e01e44088659111219445b195e3088a30a41c58de50b86472c05386a30d4d03d6048801310b230042938c5d27861cc2067d4b10d8502ae2c78591096e1852048c0910156006472e8117019e03d409b819e81eb3d24032866b0976126424b8f552ba216742cc970b1bd603ec2af8638819f045c72e80910156033c034952101ea05540cfd5671bf655a20aace5d022e033c034952101ea02443ba80191eca19ac25b84fb064a163467a83a5181257449858d7b0bbe3ad426484d5002a01e404080fb101a166c30c96f3025e19d441e89a713a633ec6ed85431a0a0eba07ac09d1eca19ac27d92ba819f045c72e80ab050e033c2c6858f01ea1fdcab384992add033e0558117027e10941438067019e4554ab38be30c29033e0558117027e109414380671cba0f940678614827f0a1c1f883f50fee559cab78be3093a04fa08bc0910156006400487172b361c6c38c93890ff223ccab483f502aa01a45eb8f2122c6020408b85df033e33d42c884d5017644043af812f19de202ca53419f892e16642e6807e822f16342c78497220216742cc81172de6525a0aac063244e1ea2048c0ab00323ebc0488287051a055403c81fb0fee0c94ab382a90e66566c0348f490976125c2ce85991bd63d540cf812f01b6163c2ef8eb5094a02044069225134e0f74a5c83af138a150c67d865129410aa63948bb709f645e2127c58d1e9614cc292872883f702ac7d780191eca1fe433281fb1ede09520fdc0ab03f60fcc048828702ee01a42978591012202ac7d7828703f60fcc0bb80690a5e1fe43328f6504120344afe41fb812202ac7d78f65050e04dc04e806926e2) (ReplayFast.packedGroup 6 0x6474f84310012087436a964711da0e4c47e89d106da235cb1d401380f600b401c81b50022007c04080ad0002078c009801900122df456d823515e901ee016803916e5007e01c802d16e600e42188001005a3a7c00980111492026c4768999036a292404d8d20802700e4008801900262d240118081015a0f145b3880510b2007a009c039125e00e45a480110032000401c8431015a004c03c857516ce00b440b81e3036a3a7c004801f0a1e2bd41888ca115b5007e00980790aea0004008802d015a00e474f8431003200240978c390c3a466a008c039012206d403d8001005a01bc058808101363a7c2188019003e2da45b18b6515de1b3c476832512fe26640ab825516621efc2ef801124f1007e03780b1010202440168039003e01e403d809b1dea2bd44e38e57005a01bc0588091007202040da809b19161b34690409180f600e46ef8af480f701bc0588081000201ec4d387d1060d01ee0168039003e01e40da806f0162020400c800906220cdc000809b08620f741c58413138e469472b80bb0d8e2faa037c0910072585a016c06f005a00e44b6406f80de02fc04081850972559ca23807b0ff101be037806501d20616b169207005a061400081452c72005c01c81b5002601e400c8009079e1fec0c38b4716ca2bccaa585e10a1e266c09788ff0c3a0cba0c3cb6707c2087436d82fb0726266c6888ddb04ae1abc2718b36830b00e49038ada80df01bc074c02d007224ba05fc02d00460242037d207005a511c037866100f7593ca17406f996a02b40098c0900f610943088834805b00e4016801d0cc212ec8598f490b2202ec05f84dd240e40d4381802b01d201bc15682e3196a1fe442c87ff0d3a0c3c0978185030e38d468341858002006401c8431002e3b3c00e80090036278468380eb086e0844a3140e98b22019cacd8c7e80df481c26e85df0102185403e806f025d02fe01684bb0b223d2433088f31af500b6a23802c80df000401c843100320024a538c38805b00b4ab3803900de56942c780bf00c605dc3b340bf80de5694a9080692c6a01bcad2952100d202fc2c8964f2ace006407496491d0903a605895ee817f01bcb2795a50096163c2c89521005a559c0008039003251dc7f389870be21fe420f969305b61a3413883c480df00045fd402d8002511c04e95bb2ce500060378733005a19740008ff1097655a2024cfcd1c6a3efa016c001007201bc04d8081017e1ccc41a860b0c1a20c40168019293a01242c880e90ffe32a4015819081d316440ec84c1092e4c52024c001293a02fc0378733106a182c01c82ad009200642c580e92ace0a0c0c28be881d3199c26a8f910b3102fe0378001007202fc04d808126d6182c074858d2a42527425b81858afe569a074c03900de02fc04d80810e6600049b5860b105e006442c812f086205140da82ad00f201245b3861d107a274c47a8af507f600241888efa817f01bc39980490002197437c8ff10d3212f480882b926d610d42c7406f80de0004024802d0fb501be03780e900f21bf44038019005a01bc37e89bd003200b402483c500020de401c86fd017e52740c28015028a559c0578fa720ca1fe464d9276830b021c5e987f70cce02bc50d40e9807210c40378145010203a440d89bf190616e437e8019194e5cc409740e98b7201bc0a2808100723e1a067c311135501be067807900fa00e41568049010204bc0da802d000210c400c8863204620144008999078a456c65680170b1a177c03740cf807206d4024802d0862033c62a808107ba271c72b9022819f04bc01c81b5005a10c46868b670c3a213441e4049805a0064000937500920c945f687f929ae2faa016d259019e03a4000870110020064431802d0cba4932074c0010e02200406780812b16006413a80390862002403e8079017e5274074809b07ba271447a8d2517d602ec95f40e98cba033c38080012b1600e4431909727b2310c7f8876f2e1e14cc8ff836e819f02c4000c0010122008c62a8080800302440118081003200240978039015a004c03c8575079e1fec06785e10c3a000457a40cf80722d9a05fc6fd0f22511442e935d2b5613d415b94830fca156c13086c8812300e45a440538cca0a34906957d19b100e6067808100460244029803914aa2d1a01cc03907f6014c1928091019e020401180bf0fa22d2c5a1801300f22f845a28e2f03ba0d54a2d8f088073014c1928091019e020401180bf0fa22d2c5a1801300f22034aeb8019103e271c72b818517c22d1c5a287350d9e38bc0ee80e9071222541aa8421165a361c3ba8c110d36365c01c40e9819e0204011809100a602fc00c818517c22d145a38009002601e440695d7103e271c72b87d1169627146ed87351e4a22d47438b431c5e1b3c18089fd01d20c6c18e81c308860d8443d8d03091600ca0e1c81f1396220c3c0829f034e06ac254887c830b295402940e98122004c03c80cf0102203401195d7103e271c72b89c51bb623fc02980bf0fa22d2c5a189fd003200242208be101d22d1432887350d9e227c792857b0afa21ec3a188b11262340c1b584cf0b6203c2029c091019e020401180bf0fa22d2c5a189fd002601e440695d7003200241e787fb15d60c446b284130716529c4e289c7137e27244e58d0f11fe376c72b892312d6220c0298b470882)) (q (ReplayFast.packedGroup 6 0x407b80810046100c5a188071e621b343848b650f422da400f86512d6a00244e288b50cf6333425290ce830f041c2944109817e041c0848529010104261dc800100462d0c0848709194e03fc0974109800203dc1df8aef00e2246447e83b900120e240c28b63017e2da439a8d6b02124a5a0c2c0bf000203dc3fd82430e0e0204407802308062d0c403974119160e24004937705162bbc03888fd1232426c6b5882500fa09dc4e288f5067e04260848d7c82eb01c44e84121a2ce020205fc0bf02ea051455c800101ee562c058800f04862d9410b8b4310b22d8c03c8585025e19442ba905f1c96274c44f83190516099400440bf82ea000407b8ad5030a04841458aef07fa0e740e1807d10b202fc39981cd26ee061c5b28b67139e00345b141cd82ea070c42c9058838704840008f14824306140ba8145193a2b5417d8ab9000203dc1e081c3005607340978813087e064c0048319072608645b3899f00f2073c47f8b9b01d604844f081950b35073e48d89d3231e12146688339071907360ba81c310b24fb45b341c382ea2ae40e181cb90b231b20e1cab902ea070c5b28ad5028a327400080f7025e1ddc72589d32dce319a0e1c175028a32745b28ab918da216413296a2830b2ae49ba8ab915aa05d40a28c9d000203dc3fd8aef030a2d9403d882510b23f9400f800880f701ec84e418580022ae40ba818526ee061e56a8175028a327400080f7030e2d8c37c8e1300c1061e577839d000203dc1fe828b05f65aca0c2c00101ee3f9442c806082eb2ae400080f70102008c5a1818715aa05d40c2891916ca4dd4577839d038600241dd8ec31fee32746a28b6283872b5400080f71bda2da437e8ca700c1061e55c808100462d0c00080f70786481c4d3958b1a662d8c64e8b651cbe1cd44e288b51d0e12945d2802316862cc49038b630e6a562c5b2800101ee397c4e288b51d0e129c2528a950d9a19446bf8ccd137e241c03e8079001e0f0c4078a0515de0c9c0f388d329c210dc9bb89ef20ca280c07e93e6830b2ae4040802316861a84000817511fa296401587d482eb2ae40118b43000203dc038937515dd03a63198039003e0024016807f10e902d601683890c66047cb7a407f805623543ea80b510b201fc69240bf8002322203fc00101ee020420195fd094a00b4b1c85cb1232266495b82e71342210c03f40b5805a20144008c5b0e1d02463bb9252807300b40158b6516fe2cd401c80b5017e024457940bf95b22d9400080f707fa0e7480e95ed198a2af205ac039005a2dfc5b29639000203dc48d8919123a23d472b954b036a02d4579936900e2047c0828080816b00e459a8b65005602460c980b480732cd40168b7f15b22d9400080f70ff64cb401c882509561c3c048891b11ea584c63380b58b622af2048c2fb000203dc8028a2315e6319c55e403995b200241c9800101ee4cb40168b7f05f62d9401c909d14462bcc55e855d0e1e319a01cc00101ee204c18c8d14805b00ac00080f7028a0204407802301221c0c0168b65168e2b645068807253e0e2409794f3016a002401c83190bbe3454515921d15e64e5455e40b5800203dc08f8d1d15e651b40388918805b051404080ad01221c0c00080f7253e201c03083b5005902b6011800101ee2d0c5688217133a32fc4e288ff1b5623540044091828a0204011802b000203dc0488b4315a2085c5a38b2d168a267465f89c511ea23fc5188dab15d600240c9955c812305140158091272a12c40a2802b01224e5400080b5100a217409780bf015a24644b094c2815b33ec0409637000203dc40780ac817f02d4402885d005b00b400440b581220ed4004801f005902b604d8b731d3e23b2048c00101222bbc57992e9003e217400488050776254a048c00101ee024472488048123000407b8145010201c44e888fd101e1fec1c4809100120f1401c8fe10bbe209400f885d0032123a048c00101ee0eec1bb84a500fe02b40489659157902b655d85b1166502461af800101ee437c66581cf10ba3a9203fcb6515aa437c5b1407b8eee0f1a01acc9d07522b72016c35f000203dc01680351ead00b600080f7025e00b401ad37500c100b600080f710260c64227909b195a0d7c12a85df028a02040008cbf01ed007e1af802d003301f40008019003e02c403d825500fe00d45f5908302ea162c30a95fd0a4a3db4104866b261d00d638382e7006901ee05892070ebd00b6009802d166d01be4028801001e0efc01c8707195257f2016c02d01622b6a01cc58f0b1a3e0412a402d805a01f403c8b670102000407b88150bca02040da800101ee2b6c03d8ca300de272c36c8883007101ee00080f7087202041af948b185e481cafe8af51cfe441a037c00101ee328c4e389cb1cae220c6c38039a43a3272016cca70e122b6a009c24506be004c00fc001003e197c05a82e70ff23d242c8869d039a579419a8912803f00643878e13100e1d7c5f583c50692082200ccd2910ba1e2c84987ab10a2302c17082db276a43247a48f208027004c0408145170e051412281b5000203dc1af8b67263e2cdc61b901880272d9c009800101ee01f403c8dab080623f449c93a1193a4a7c04d401380021ce407b4011839652ba000c039005a2dcc01c800116fa004401c80130fa204bc0008adb00de00b40a280810136) (ReplayFast.packedGroup 6 0x1c448c89d122563e1430c805d218d00c601686fd003200c415980a51dc900c60978001028a03fc040402d800203dc0a28081101e00640098031025e00b44d38a3900124b5413a8d15060e491202fc0712e2d00c6653870900590066009801900623a32022c1b50102522c01182b1165900c601883c12cc2201c06e89b3005609ac0c9815706ba48f492580aa8083061c0c2403580fa01e2018d4c1003300640188184803300c401a8019028a02c40828f6d0e1e58dc5f588070692035a00cc019000200c401a8805100233b41df802d0e1e1a440894019806a00644318041030e00b2020c035077e00b200cc03500820ed400c404190ba00d40208001100e0114387820103ee017c2c8858f12ce14bc841949480bf0d348d6404580fa00040b7865f0d265b444be858c808300d40008041008a362400c404581be01f40009453069610cc7b29261055e40ec06b4041a0b60112018c001078200c40209661100e037426e880510b200ac135804586ba514c2b940418062072c00080f700fa01e440a803500260204aeb8023168e27f45968403197e27144e389bf139222d472b890712d6319c05686cd0e125c8400b8ee7168a299c6668e2721621cd493c8d7f0eea1de46c284a70082193430c861f10ae21f44c2843711be049c869831e808306ac54d40318026000407b812f0082137401880790c3a0114020865f006a05bcb92812f09ba004c00080f7028a005c02f8b470eee070a02fc00101ee004c01a812f0082137432f816f2e4a00c40a2801700be204c03c861d089a274449289d311fe25341e085e10b460bbc2e094f109da52641d9405faeae5ba404897588083000407b812f102600d40098041227a01e430e826500123dfc4e989d113aa376c4928e5700be051400b819318ce1b340d88fd10af615f42ba97572e965d644fe8ee70eee0c0477687230546422c445800b011a04220d8ca670b465a6c3288b328327003c618927280bf0f0469940458102575c96b4041806a319c016870e806b004c0008041028a00d43ba81b50cca0114380805f0df20f0463681b1097e21640c98fd5025e01e42c2861d1f86274448481cd2646036603180d90855073600080f700120c6413c808f0bf60f4c9e583fb2c29017e0208035028a06d4082805f030901163ba8145036a199477894d4806b010401a86f918ce01140c241c3839a2d2a084ca7b0bc6171201ac041028a004c08481c3016200d40f18b8680bf02c402f41e383c601e4259866506761a2410987f910b200241878b61025d078e15686030dea56cc19041c3821201040a289268327267c15641098082004c00080f70212064c6338c6d2b1612fc3668859001204bc2b589d313a227544a689251cae1914746899f00f207342f081c2839b2cb49298ad08387187440985750b4643747e882c91b922ccc09584db121d064e08481858ec6004a090c5990ae21672084c041016206c402fc05f0966199434487f91b4a1aec3b0405f83625302020c1210e021be4015810903260104404805e80830104a96810982421be43808041000203dc040880f021204bc4318c6d1eae06140e187c90bbe07344cf8be4839b1be400089348387002400080f7034b27144df88ff19063f820c2c12f000203dc407801300f2179430e8fd282130484380802b0df2010404080230026000403e80790bca0424b308017168a1cd45d5410980fa01e4090870100820422090cd1d1916319c0208c9700fa044e03c81098102004c2f28f570012000407b89e515563cd465f40bf80fa355c03c40458df219747fd87f9043648f41a684bb1a55004e00080f70ff6044c577810915aa01145b4812116ca01ec4128013017e041c1e283a900fd048608480bf020e044c5778ad5008a2da400080f7024204bc84e891b123223d40388a3101023e5c5b141218026042405f810702260f143cc82370f1e50745b341138002004c1da937702122b540228b6905f602fc1d4812116ca296436d890111fe32f448d836502261212090c013076a000402280bf020e042407b8bb31452084c2598b66808b0424016800101ee04240a28081008a04bc21f8013017e2b5408386fd02420a2c57783c500e227440c288450c32270c2cc8ec70b35061637e800101ee1dd477893f7030a23d45188dbf16c5061600080f7087e05140408403101e242c4e283d31a9609e43998bbf16cd04860a2804180820202022cead0059004e0908ff702122b5405f812116620114009812f0752000407b8b65005a2e9c5b4905f00f6392c57789d31a225b9c68e83648243000407b8013025e10fc40980bf02122b541d48a0516c604845b286d51f3a00b45b4905f05f6392c4e989d513b2376c72b888313764acc3e28485231e243c29d81a510f104865b1800101ee004c097843f017e042456a83a902420a2c57783fd03da4e1417d8ec316d1048600080f7021202fc0838ec317660484514821316ce06145f5845304110616ad78b3082431a245b34013817e042456a83a9000203dc03e8079102a201442e885916d20204201801316c6418c0b38b6715de4ddc344963680270484403810915aa02fc08386f916ca03a40098009030a2d9a090cb43004604820c2c8072c6e1a0c7314109830a02fc083810927d6061e0588d32830b02fc0c3807d021206145b180bf020e))) (q (q (ReplayFast.packedGroup 6 0xb72011c23107a2008c796801480ff0cac22f83f900ba01fc605859a80ff01740b4832b08be0e1c03e8087010608e400d962480f708f43c895630dee4e5c2ad911126a5017602e92a90cc23982037c2dd0526018c7454045a86e011202ec32b1849012603e8079002e2d3caeb90dc808b0fc434383f8808300043ba8b9507020e1c1c490a680771cac049872880731554adb4031819a02e2016d3b1282d008e0008e58803f0004433920a802f000400b8079101a2e54107902b17cd005e000807d2b2a202c00b40198dd22cf200bc0011ca9004e146845b1771003e0008b88801b2e9429787af1c1e5044932932a801300042c785910c16183425d95670296593ca1780b9020205b408e811b023209b499840018032000407b8009001a0182004c009003e393a006c009003e00c435082170032000401d802d002603dc056808110b2003449486a1173d002601886a1005a005c00484b50012005c007801f0309002600080f7003e00c4350821700f2205401d8009005a006400980812bae008c7b495b12bbe2bac4e289cb0716529c47f88830a3e045a007c859001d005e00080f7003e00c4350821700f2205401d800900324b540168013025e0614030861d002e3dfc3bb89d313a22a5445a88ff1bb6242481f86cd03621aac44f86a92eae5d2cba284cd18ee25c2018c01f00265a7400f802d0072012400b805d00fa01e401886f91c260102018c039005a343400f807d00f200c49f6885900830104040403180fa01e400f802d0032004c00080310089012600c803900763494319801f00024b54004802d002603dc21c83fd28d6375448d88f5029a026437c865d221640a201cc01f0026562c3b1403190b2217a00fc03b001200b401c86a1003e00c4058886300dd00c600080f70076002401c86a1003e00c201cc03b0012000407b843900f6012401c920701690126024807b0ce200ec00c8c650df219747e6967109aa01fc03c8091010202c45f48ce70cf200ac2c58eb50c1a209c0fe86488123000407b8815007600241c583fd0872006496a802d002601c42f28d570f0223f448c94a71a1e248464e81a722ee0be40dc82cb03e6318c46288ad0c7d01fe016807d2542218a024c07b005a006457b8ae915e6319437c807f159201240168013000203dc12e8859036a494c097404980321be403f8d25005619747e6967109aa0124632802d10c60144178808305b2593c3cf8af480ff006457480132b16306a03dc03b001200b400c8013000203dc03f8af300f602c4380958b0102443c13a80bf155901ee00c8af115d200b457b803b0012000407b92fb1a4a2b24048808100f645dc1fd80a50cca1fe419a80ab01b62f5c8ce82491225029600c8af480f700ec004802d0026000407b87fb1236247448b88ff1cae320c80c8fe100f5024601d8009000203dc21c8019101e3da40b3407f8032000401d92d5001203dc1fe838b00fe0244052803915ae038c19f80bb0155038e01d8009000203dc3fd88f111ea320c5ec89c51fc2397c412808110b258a2055c03b003200040ec95210b221304b5e87f8814b004c01d80090716000407b83fd0872160400c92d50ff602c4040880f00e2246484d906714d6209403e80790bca31e4a5389c5137e009405d88f5120e54842c88beb28e21304ac5812b091226ac5b840918076002401680130002024407b407f807600240168013000203dc122803900fe024600b8c9d17d606b405d8cde80ff00ec004838b000203dc1fe8439005a004c3fd90051236246448b88f511fe01c46418a3101023f843d9807b904a41c40da40418076002400080f70872205401680190026008c2f28b4b15d63744568403b80f61604009804100761d8a020c07b00261604052821700f2000407b88150046020401682430082005c048812f2d361ddc2d18892808301ec01180810772459c020407b802601ec03f8b47097e1d8a03fc0e31e72038c03f807b005a0064009800101ee2bcc25583fd01d22af40d6839f01fe0ee44038b350d9a02aa07fd5ed19d64da2074c02d1b26024438740e380f600b4000812f014a53cc05a8d93023e0eec0c3870e816b0064579800101ee51b448c8071010202c401c40a5897e5304046c6651826582c26a845306f6167203fc02d10e901ee01680190026000407b86a100f601fc046807d00f202440528c9d15ee45c450a8b4b01625d0404087a116ea079463c40a5811a01fc03d86a10db20294055c09100fa01e4016801301625d0404087a113420ac2052c0130d4201fc046876301230ee407e8bb51406165c402408d80fe0ee400c86a1005a004c00080f7025e061c4098b4b15d6085c3bb807917fa2ad408f80e3168901fe00c800101ee01843508019016a00b403f801701d22d2a03dc6a1005a0064009800101ee2cb403d8081101e3da40468091077234cc5748b3913f22ccc03e8079062601c45e786511c4e38bc39a85e52dfa25fc4cc89bf03ce07bc792889b120e222c8774091803201ec350808d00020204016947d005a006459c80b500fd023600c800101ee5d0408f80e900c101ee350802d0032000407b80b1011a047c0748ae916722b3c03d812e811b02c4350802d096a017600080f700630064030402d805a3ab400080f70032018409781450102008c00080f7101e0064009803115d6) (ReplayFast.packedGroup 6 0x2c9c56f8fff1349045e93383a72b05040600080b1010e02043c580832b4601f423094871e7619ac91185070a4a14849e3884b0b361634b2785a881631e2c605885701620404759801482030004029808100721e2c2aa854f0e221cb43f082ab180502c6605859880a702043c5807d016218ec9068c1118164ec40299397267e2a42058c081027a1e2c332872b00fa02c454082df03a2019c98284e50dfe040411d4105995a01f403c8f6918f22c7432d8aee8203302c8f6885681630004040813d0cca02ac01c807d1522470c8868967093a1b340588b9516ee2c9c7db8adf197e271447a8a3129aa2be2058c07d00f2554405889af195a33a4a6a8f691a6e31e47a78b1d15aa560457740b1800240bc7b08ba50f9d020603e874f010202c49f687d32afa44345408bd0816300040408f21029e1ccc0558039002e1e2c03e80790f6a02c402e810116d62e545bb8b2717023edc07184030ca227144df89cb11ea241c441810507322c4454184390aea03341e98b4d02272e9413c93b4820b0004040806f164d040608080fd0b3a1f3c50180db0c6a4f4461e81710b29040600b81010b4a26bc656847d28fd04060a7801700fa01e4aa880e3138a26fc66d810115fe2c7c9ce8b20820300044838cdb11ea22d42018101020a4b544b1889d0ffa2aa492e8b710ce638b2082d273174a1fe42ef830f25a24ed413c83d30bb21944996410188061fcc0808ba5094a4ed413c83d30bb24d449964101800201f403c857b0afa1fcc2018581020e258caf587fd15522dc458589ab15e503fe06d8fb881d3000403e807901d24ddc2c394f7274216cc48c8b27243a2c42074c07f01fe3d4c86580e3138a336c3fe86d1281102c6000878b0162214421b8ea501560204336866b0e9a1ccc01c807d00f203a4b27807f01fe16a47a584a528123d4c368946126a103fe0008b6b172a2c9c9be8ac281d302c484994c881631e2c040866d0cd603a4058863510ae13fc07bd2a90b3503a697786370b3502c600087d70e3a19ac33687f70c9e02043a78f210e6602ac01c80170f1601f403c801501622e545948b7917061b440748b13063254144d78ce512824d442ba84a5169e55e42c840e980022e5423292a917720bac0f580e90b9d02c600080150fae1c74335866d0fee02043a7874d1e421ccc0558039002e1e2c03e80790f6a038c4e28cdb016211949548bb91fd60bac0f58389191e2ddc5c08adf0daa1edc57c80e981a60d6c0b480b88163000403e80790e66038c4e58883138a23d44df866b0cda1fdc327814f002e02c45b58b77164e2a0c7db8b11019a4fcc90e80d3024a462c56140e3a53a3bd458e40b180fa1f3c38e93b51e950206790878b00fa02c4608842f0fa6014c071970f002a02047d7828d0fee19ac09b83f881c7000431a85990b363d8453e84d11102593a040c78b182202ac03e970f002a215c146827b0e62126404040538cca014a05fc3970da21ff44d78ce526a2194433e89b9110626b45ec8925062239440f381ef128240fc220857d113621b445d88eb10060bf42f185b30a2235bc30b812d0b8902c6000803916ee1ed43c580ab002e3c843a68b6b172a01f47db80790e663bd44e288f51396220c05880bf0ca22e043278c11085e1f4c029c053296d02c60a7807d00f202c407180cd064a3db416240cd80022c442bd857d0aea1fcc50c955b0199038e0008b110af615f42ba87f314320fec93280cd95f2258c67b810f1356079c0f781ad11364ce205fc00101562e5403e80790e662dac77a89bf12463edc3a68f21002e1e2c968830f01622c441888af924ca02fc147871d0ea902fe1fb81250b8e13b4440817b0e6102d6605884b1dfd02c69cb86e70616302a056c5a3169902ae3a58d9110b64ac4055874b08c61e2c03e8177085a0ad4157864b264619ac6a6934e81571d2c42d84630f1650a4418924922be214429291ea814b13b42e24093801a49ca03fc001270231f458840398072197c3c587490e5201f4228885b00ba01fc04392230103093c3e7407f8f161d2403f865f0e52020403e8c0b10ae024c91189ea81271e2c42b874900fe197c39480810aaa2ed427f4081982218ec146801518160202048c5b32c8900e60008b6b0cbe1e2c3a4872900fa2cec2a680910b462d34127803913c5024603f87490f16216ca0f40818a021554b2785a080ff1d24474406f80023a9407e859d1406302c3cc8635109622145c0929314fa050c56f95d115f21ccc3a48e2316ed01760008f60808b000403e8017195a3edc40f404181360f72011c02308be0cac03e8041010601141c3823305be08e41f883f91b1a05a400d40458082021c011845f065601f400b84f305be0a24963838925524f5c07e8e610936003c37990cb1516271466d807e80830cac03e845f008201746d8804480bb0b74037820c80830174605832b08be0e041db83b1070e08c41c4802300fa01e400b93970082026c1ee89c519b6003c03fc7fd1ea601ee368935a80832de40208b8280bb0cac22f83870ff2075411e86bd1181008e22f832b00ba0e1c03f8ef7151a0b7c0118dbf0479008e02e832b08be0e1c03f8ef7151a0b7c78f829300ce018c155807b004633f203dc32b08be0e1c03d82632662198444c80150f2e4e5c2a887e080ff0cac22f805d070e01fc0e882df07ce)) (q (ReplayFast.packedGroup 6 0x76636b86aa83ab4aa41c34031ac9e00c2000c0010a7907460008284839b00044b141cb80022f120e1c001150506d60008398836300044884199800255020c9c00125f9061e000926c830b0004733417b80024eb20bbc001179505c6000966482df00044d2416d80024d120b3c0012ab5055e00094b4829f0004942414d800253a20a2c0011be104be00095e6825b00047af411f80020d8a08cc00121c5045e0008d58822700041e6410980022b7a080c00116d503a60008a1881cb000443240cd80020f2205fc001162102ce0008b8e815b000443040ab80022e5204ec00110cd02660008b3a812300045a6408980022be2040c001158501f6000871280f700045c0406f80021c2a029c00116ed01360008714809300045ce4045895e17e443c403995f61794577403381ae01ea009c0010066004c0668f60802700cc3c5808100de004c217804500a602ac01c8049009a19aca2f83a4809301f4aeb83251822005cb87801510ae46d430c8125013a01245bc895719b602b2026c6351d721e2c040806f0066022403e80ab0c1e18d431d80392b6e166c2aa95a5009a14d493283252a220d5c13482670fc101ee199951b0b2100ce000806f00260f3c0228089048a014c0558039002e01f403c87b512c601ec01989af0ffa2aa4029935b008900ce000896300fa01e4656809100662d946a08af281232b946a08b06806701f403c8cad07ba33a441c8033103e17942f785ed1e9e2814577874124620c44027880313260242019ccad19ca01f403c88390826523420b841513da497439f86d1009e200c4c98091063600cc0f891f715d1024636887fd135a2f644da8c171282110444d821f1dda3a8c2a4878680f700044b18017143a2db45bc8b8316262bec368865106221ff44d789ad137233946748925128240fc5ec888326aa15f4220807b082202fc4c585b30a26146c33f81e7113621b445d88eb0c2e0bf40848d6f025901ee2be8575062248640f3889b11d60b1c0d581ad135501be00080450112014c0558039002e01f403c87b500de01ec96a8963012228745948b7917062c4ca7b8afb07fa1b4432887fd243226bc4d681e7121225045ec889b07a61104ae340918002258c048807d00f217942d78b350002258c00b8f69013102465b68b6316ca041436890d080f71ed401c80ab00a60224022806f048a005c03e807900f602b44d789ad137233946568bd9110602cc3688d3101ca038c0488741163a4ddc583804f08060c641cb88ef08fe110417e40e5807202ac0298089008a1ed4037807d00f201ec05689af19ca32b405986d11a6219444dc8883135a2f64122801716522c4ca7b8319072e0d9c4a08441043e15d444d8b4f11d6033407480e525221b02048c0390156014c04480450f6a01bc03e807900f602b44d78cad0bca32fca5980390156014c04480450f6a01bc03e807900f602b44d78cad0bca32fc066809115610336040803924e62e942978e2a81672d945c185e52cb902b69ad86d12a0a55ca03dc01716f22c7c5b88b091e9e100c1cb809880df01bc05887ce80df091400b807d00f201bc50e8b2916da2de45c18afb06260ff43688651074242ec3fe89af137233946748909128240fc44193551ace15d42be81e7113621ac47088eb114631bc16381ad211d01be03e80791ed204144d7806f0bca3d3c5b28aef0da240e2037c07b16c601bc577407b80f62dc457883a101332aa4658407b8b5e2ba4037c3a100f632c2022c0010112091402980ab0072005c03e80790f6a2dac5ca8b771f6e02b4aad8045123202640098b2700de017204cc0012ab6207c4e288f515f22e043288a191622258c1888099113e079c0f780cd113606ac99c401381121e2c9cb8013181502b6000807d01562e547db803916d6022400b878b015a2c9c65f8403137e272c48388831676168c5a680b107322c4421c921d07a6044c56140b19eda01f41d883231eca4aa410480b907020d5c0cc9400815b000459d800116d602b400080ab172a01f400b808916d63edc3c580b30c324e5c42b843701620fec19287af0ba902c600083250162040403f40b380021e2c0408325085e01f40558b951f6e2dac0448017013a4e5c059807f167604062d18093169902ce000878b0156005c0408b9500fa3edc2178325013a215c21b80b3011102d60008c5e81670004192807d1f6e2dac05883fb1e3a00043d78f60816300041928781035a2b0c1de8b3b0b462d34707800d061a493a04ec07d00f2302c05a828d236a0fec3968125103e13b466485c4811300040298081015600e400b878b00fa01e405880870106568c08088570c3202241468d230e561cb41fd87f70cd613b428391b500ce326c092809d041602cca0c95d7071217144ab88c319b62724647881f17290226000810100fa01e43c580390156014c0588117023202240a18f608113000400b808915f22bec57392671f8e469a044c001023634dc4e288f519b6047c5bb8089164d047e933902e823700045ca8b2916f2382c5704119800201f403c878b007202ac02980b10202045c08c811b0bca2e545948b7915c2382c57d411b80022dac5b68b1d15aa2bbc9338342823302ac03e95d70bbe02c404380810f16020cad183231eca0cca08bc001002e37c408b8fb70bca2e846478b1d09ee2c1a08bc1170002) (q (ReplayFast.packedGroup 6 0xc8c9398f650412164c0408967021a072c80540f7829203da077c0a5013203bc04085b1020105f68af84230eca12f412f80d99546164a052c0a5001e0cec06c80e500ba49cc75a860b104e039e5d289670982125cae48dea814b003c19d80d9017e4ff43a58101104a017406e92730bbe0be475a882b18622044667861d0212274c4e888ff124a0294424816f0cca1e24394896717490296192828704c649f409280a5269d03667fd800f1e1a1b94190915e8023004402e406f864607dc114401b8f1a4d3a008c0110c1649ca008c01107de0c8c1c4915f01de0d5c1aa80df00d208041d6401187de00441bd80810752042494682052dc605f406f8fa122bd004600d810928220fbc008801b02124ff4191838900960d741fa806f2e0e09ba00dc389048a0ea4015808101ba03640c8401187de0c8c1c480110ff2006c084823d01ce0ea407e808080370be41f7832307125044025801b0846457c16d859317e2259c25b92a906160e0c11682ea85b70c8c3ec837704520bcc06b401b87de0c8c3fc838906ae4fbc1ef401187de0c8c1c483f501be0374040804b075204248f48eb505b6108c68d8f5d06aa46741ef914f0022006a16dc3ef07ea037c1f883ef07ea037404083a902120c8c1c487d9045209be06b8f65001d08a611489ef070609bc0ce82db08dd0fd6191838929a20d5c15c868a87e3467400743ef80fe50441a443eb88522fba1cbc3972ae50fa6408861d106d0e8e34b869d0d9a07741d1437f8376032a0b9c0691d6a163c0b9883482cb327c0b242c393d20c2a15ec85512b9059617c883901ca0af430c884106fe05942c642bd905e20cc15e830b061230b416143e785de0c2a1f2d1130b310f8632781170e550f7e91e937901ad07d63fb866d0cd607d20cdc0790616066c73843dd82760f447cd80ae87a30b9c3358728844311543c182210d6d0f363348e6a8787135c1e143cb80e24baa11cc3b705c24c3c03c830b033608e21e4c65d1c890f1e14687a30e550f1677686ab0d52088451b40f98efe03e2125c2c90bee092a1e1c5511a750ede332879d076d0f06394852b05c201a21dfc38d0df63ad433c403d9d8a00f42cd43bb8026003a11cc01526e608e21dcc5a3020104d609a8308845f1e9c11743b785de1ca21dac6db0dae04221c0d22922420e021d9c6f72db241e21d7c65d0dee2a7a1c5c705071500069fb800122d50e9e34e8e6104063ad441a87d90b2507fe5d284bb247a2e94939852f063e51e40b581ff00610e965da960314050d8e42d968f03a238fa1aec17906b90b6617180350c1a182c415909704da1d5c25d970f063627dc1fa8e470036066c42b423b8a4a0c6a11bc2330cba1bdc83c82370f2207fc11d836305b240cc3f0439b83ca0c242928508856b0ad44e182f1153d0e6611895f8872b042441c80bf02da087405f83491bc50e4e3318ea68723198425d8696871b197437d8f268717081469787b90d3d0df605780b886f712841d9425381ba1fe43dc8590810712bc668887c8023020c008825285d70bc4175801486f302040f5810886ef0c2cac6807886eb19a433380d086df022405f81cd25790db63349568800702fc30e80e9011207347e7800314d60d3e44d8802834f06ac0d384de83c70cac5da80fd175e39820abc0890712055c1ce81e302110b7e49289091b92049c88a414988ca4e9c0418087064600d43d195a30ff219ac9548cbb070e0b7c774872d061a01942928149106a0d3c05c40f798160c8c89187f90cd603da1b1c7a506c6558a1b2d3e521022b721b1c54f06c50d861b0817982f21e943cc837c86c708cc37b974f18050d861a6832306bb1e648a1885725f24b4c00a435b94fa1ca21a9c01315e90d36574884701110d2e2ba916d23a10d265d080bf0726042219cc7c10a2e1f12172d2c505ca050a154c66b05510cce1d891b8809f20340274003862a000a155c4d5055500ee31d803a84db1e9413643318cce0e6a134c22f04d10cbe0319150863f16e430a431d8b7218e200dc5b900350c6e2dc850a861b16e428341498b72052203cc5db00f10c2e2e980788613175c03c40af815e01e209cc13900f10c1e30080788603181403c4135826a01e209dc13b00f105060a0807885f3180c03c42f389f201e2178c62f00f10bbe281807885d718ac03c42e78a0a01e2170c4fd00f10b7640b8017179d0b2640b80171e350b1640b801713610ade40b80171ac90ad6333801d09aa4c52159c0270b4d0ac622289888007000c51f42af901a0f72099c3910265086622a8218855b1fc453742ab8cd6191a151d23314bd001e2f480068527021c296428f8e6e5622144c5e52b890a161ca8d5685070e4c60a427b8b9e02aa13bc20b1af109d6382933084e31b642b1426d810e134a135c811067109a6a2484ca84cf00a42544265804e28ea0f8c02703e1098e033841e84bb19ac1d242578cce4f2a12ac38b257d093e0138a6484870cac55f423d8cba290211cc66519b107ae1db81ea846f1e4497b414b8662052a0edc66303b508d6009829c8467197448a421ba4d2040210bcdb3001d0846ac18848841f4764007420d980e02aa105cfa5104907f67d5810883d703f40f541fb8742435a0fcd589107a1dd48b941eb84624e3c1c287f727ee13549e583530b4107962ee807883c71bfc67f87f71e0d) (ReplayFast.packedGroup 6 0x2c00740c5801604cc03d801100060d3407d88490202014c01a8581039a02fc08b80b3001e0cd406288fd1b1603ac2ce95fb0985031642484390ca20ff4189881501d23394674890912820c9c19e814d03ce031208bc85b1d7e07446c78e990b1d033e1819718818b049c095843907fa15ec2df85bd11a6033c2b3912912be3e2a005c0fb0022000c1a680350b02205c0fd8133022e2d8c58f8b71102a0c4c1fe8165002601245ba87fd217626bc4da89ad137233a4484903f1cae305c5ec88831ace147c0bb80c500160a7c6b982a7053210ec0d687cb07b221a4454908e8017193c6b380bb07fa28243fc93f700164d0455d80fd1f71002e0de876d001621b417d898d14c21f0419c8746818b2d8c28f83fd102a28248ca97050afa07dc44d80c510f60a9c3e541f7836e1ab42648bb51b010316436886b018a15da0bbcb1f19d2359c1898a090bb22c2409f91cb03760ab20b2c11716e504fe1fe8313102a33a4484903f1282359c19f94e107a615f409381b90b6621cc45490e8822f045c1af8133002207ec07d8003069a00d40b2801300921ff44d78ce51a6205dc0fb8815027e19449ad41f78022000c01a834d01f607ec099811706be059400980490ffa26bc6728d3102ee078e2d78b1682ef1ff44dc8883136a305c4d7890919d20a2c4ca8b1d16ca2da441183fd1462359c328903f2e0a46540f3857d113621b447088cd18de088c0948a61190105961a687371d3e2d9c0fb89af19d231ac591813f869a0ff44508313006a160467489411046359c19f857d0af6079c44d8873115205dc0fb88eb01760ff44db89b912d6220c28f82c7090210ec43d85650c3643b4326411781f6004496a813303f6000c1a680350b02059400980490ffa26bc4d689b919ca33a44848bd9110634c441181e3022e08843f5857d0af604fc10841178fd219443298b2116163dac99683fd020e29ac08b4221806a250440a821083c7265458e8b0716ca4ddc5b4907b07fa359c220865107a6465410f90d3113623820b2c0fb00224b5409981fb00060d345b3816503ee26bc6748c6b03c507de3fe85af0da22cd20f1cce9006a15ec2be85811372220c59183fd1ace0cfc0f38873115205dc6b58b0c82ef06ac70a41659d3e1cdc4a089af17921ff2099c0031e7204ca09fc3fd1ace42ec0f3889b10d623844518c6f0b66423a099c217002203ec00183350cca1fe409989130b2259342c74133982619943cd803503ae51bc991873100ca15541864117a9c204ac06740fb8006017410b92e71cba2f7c2988eb50c1a182c4158287027e0594b87825d20c9027e208890e812b210441e84370eea1d4a00dc2f925ce03943a5883503964daa001c29d0006004404a801b0132022402988490202027c1c481cd073a0e7c084808103d62ed407e8a0300f613242ad831d2d4a1b4c32881a113a636641c2409f80220224424831307fa04042c0809f00ba2ed407e8a030ab60c740ca93d101760cfc45988f081eb07ac040409f8c3a212421f808907fa20447bf80bf03ee2ff44e989d113b230a447f82df1106027c1bf851f01e9006e2c080110006025408b81fb01f6006c0998ae9162e01cc5fe96a51566274c0f58cdb26b62aa43fe41338022000c04a81fb01f616bc00d411783f603ec00d881125aa3f547bf89d313a2276447a88ff19b6242444185b30ffa08442d7817708b22ba45998b01048a208c1fe94e10c520cfc8478f01224a0bf207dc1fb10221874502828b16c62c74577810d04020ff43fe89af135a26e44848c8311060f543148481025616fc44b824d1fb1025600182f90b1e16344b3837680372c74100846680070a740f1805d0006398447d866b0749000e008801b03c603ec029805d020e0404044809925ce03943a581cd017e05b4667831116c2274410980030a1a4dac0b98835050e0f840b2882108a60254369807a812b40844ba810903ba0afa001c1cd011202fc66789d9110629ac18889d311ea472c07488110b02000c3e1864f022e136c295863b0552025207dc1e325ce03943a5801b102200440fd805d01f604cc3668aa9243e1e247788ef884032d8c3748b3082674b9c3fe8837135a1dd4641863b108214c421b882b0e4103ee40886190c3a5b1c3128627140608a45028b6315de3dd45838b650ffa0c443288221135e26b44ba889d10f6079c44d40ed95de20449218b0701da0c4422281331bea03ec46d41e3801e006c00881fb00ba2d9c0f189d319b61ff42d786cd15522cd41148ec509aa135cab4831d06ea44620f1c05d0402006c4088841086e08b47308a03176a078ca15422d80362044100963a845316642cd84d506da593a100d73900370be416182f105d6085c17c92e7051a039400d874b05c24db20fbc36f017e466447841cb85c201e40c8c3dd02821e320bec59312ce01e20b2c96724ee1cba0a4c58d0cf212f4347936c821b2dbc21f8b1c81f740fc3a140e791f21a02052c07920ee0c22015c165053900460528eb50c163fec00887590056039c02e40f78fda1fcc2e3402b814a3ad4008833b1ff6182c30680e500ba03741f5802b174a130407b80fb238d03de335878d1f324c8c2808281002900466d9801081df5ce414740a5a4e60172008c011014a003c19d80ef07f6108c415817d105204341918c1301ed04364248101104a))))) (q (q (q (ReplayFast.packedGroup 6 0xe208ac5f90b5e04520fcc003002e2bc457d82030e6a2eb44d78cad103a07e47b44047802e0b1439a8bad135e32b440e8163135a320c37190e72d4e17b402387c322fa09ac43c4047975a26d465e8e57135e339437182a505ee1a043e3825909ce011a101caf7040650fc57a4203a5d207e647d8af48073000c00b87fd135a320c57784af136e25ac57d80390c3a0fa464f8cb10bf20ffc23b90c483ef058c33e8519054a17f20f9c39d073e0de2081c0170205078e20c81ef20d903e600b887d01f214fc85841d7802e0a6a0e8c7cf0169073e00b878305a1072600b841b1962058485d41bd80262e2a0c8c13b1e4206420c0c00328e505de00180bf104a02ac074816d14a505ce0018b8a802f000c00b41658dda026209ec13d0ff105365e087ce82970b940e492c4829349ec5b4413d809a45ba09cc2eb022d049e17381e4822f0f9c1848141002903be5878af716fe0c447e54003800603bc05a41138cbe1e6c09e82330e56023c548849d003503662228811135e26b44a0865101b103ee310862301f503d60448825020210fc0308ff501e903ee03a81a711de027a014c029004a009c93889ec81df000c3e740ed86260ff485e8d6681cb0eac88240d999062f64135918511b5035637f81a2818b044c1c0409f890a273424040958382088a039cbad135e33a4672887903023384706809f23bd01ae4088c8317b233448be826b052a37d2015c77507a1006e91e8dbe8023261448787c08017093407c40098cba1beca24803f05d20e62001c0090006006c1b18011042e1d4432f802b00d61fe40058003042e197c00d87f9002200241b1802b00d61d4419a805d00e6182c1248f8f2c9e5822039c0090022006c0018363042e00ac02e83350cbe1fe403587511e1a163c75780d102e63e3c53e959880d7197c3a8879b0e563ce46df81d7066a0174489858f00a20a0475a402b8cbe1d44015956909760e4412e807d09b201cc90b8f0d09f64daa015c65f078e1e6c608863b1e7200b200dc009104a040400880890006085c3a890130cbe039400d884906260ff4409843f00565a944e8890907a609e4397872b12aa1f341c88697097a0c32015c0110012022400d884907fa0c4c00182172026039432f8751104a0be40158f0d1d5e036425d806b2c16042403d843f102605bc1ca88fd0eea24249bf406b8cbe1d443828275214a0e4c09c96d10612153446582ea8037000c10b901301ca197c3a88009104a04040088089022e01ec00d8e61017e0c4414181090e0a429434b8203097a3ad49e4400ba7ee12ec1c883a700f90026005801100120d340fd80031b661d4432f8095018a01ac35987fd135e33a43fc81e307fa2fd425d84bd1f1e4cf41ad406b812a000c6d987510012004c0058011069a07ec06a80ed07fa3ce46df833500d626bc3fe805d077e0d92035c65f19d224245fa84bd00d503b600581e3012903561a6831303c5031604a8db30012004c93d406b806a20543cd813d0e560c3413c855700d60f4a04ac0031b66197c3a880090026002c008834d006a07ec502828b132a2c745988b6907fa1bbc3fe90bb135e26d44d689b919d2242460b8bd911060cf407d81dd0eae02545b2903f0ff24fdc9bb907b160e472c4b881bb0ef20ab41e24095800607743a887570012004c5b48035132a0044005828b0cbe0d340fd86710d42582c58e83fd26ee4fc483d400b80060044004834d03f6002c04a879b0189025632f96891d6a0252005c613001200440fd800300162d9c062d365069a0254039807d2de1025632f8751106a0fec9b584bd0b2602ec1d140738cbe1d4401a8eb50c160a1c1978e7712aa12ec186400b8cba42ac84b800b09761d5c3cd83c923e1002e5369097097616341e482d880130024062800b01aa025406380030eb600440fd80ed11e226b43fe821100ba1b340398d6707220e4c0ee964f285e1a62076c011000603b430e881119065a940778f7f0cbe07e453e8bb52b2103b60fd828b163a086c1fe80730ffa1c144d789ad19d2320c19e80ef03ba429204ac009018a000c005801103f603b44d7809519d22caca6e8d670e0a07748528b8c81db0be43fe805d0d9a19e204ac01101aa002417c800300161d6c41a8eaf135a320c04a861905e20bac147878d0cbe1cac1408172812b0c2418581692d010026076906f0022000c0fd80d50016049c0768009135a320c3ad88110c3a210441e8217086e1dd432f80952e561cac295936b084e0f8c0a640098eb61ff402e86cd02920e440a583a501a200220a6cfa31d821c144164133862a1c7a076c127018a002c3da80d5002207ec0018a0516de26545b2821b0ffa26bc4d689b919b633a46418bd9110631c41358dd300ea23bc5b3865f1cc22c1c0768311088a557c0e791cb05f9049e001800b0eb60be441a93a526d5035600880030cba002c3ad8de70dee0e4408b821100c20e341c982751d6a035208bc0030dee1d6c1c89096818b00441a6402b8eb644b46f382f9106a0ae40b9400b802207ec00186710b020a74072901305c61cdc591843f00160c4c1fe8f4716ce00ac4e989d113b223d448488831ace0cfc8e585b329c20f4c53581b903e6028446488ab0195002e00890d6800704cc062800300163a9402e8a03176a0e945ef96f3093e29f450f82a881f7205409496b08017) (ReplayFast.packedGroup 6 0x1ff44d78ce9083632c404f81ed009d046e36887fd135e32b43288ce5008226b464189b5182e336c0eb844907b5045e00b873f0bea385a08ac3070e9a072a07cc2eb05de0792077c01701de1cd411540f7802e2702068c0170ca21ff44d78cad09c2339439a82c50456333440e851903ce058c1a78818813f005c36887fd135a320c4da8c17039e26bc6f7865119ca32b402089b9110603440c1844921c2065c04f40d1802e1b443288d13039e075c03a841711de089c6584041802e1d0440e82a50cf900e600b86d10ffa26b464189b5182e26bc01c840d12b100e600b8cad2d1a1b443288d131bde296c44791fc8033533400b834d007203e402086cd030e00640e887910f263bc402e805101a2334c198951b0b1d010607b8019069a00d43fe89af195a01045b485e5056d010600b80350026010207cc459002e03dc00c834d03a21ff44d78ce5195a33a45e6809b0026054456e40f7800600640de8b908073445c073402980062cf200cc0190072039c01494cc81cf000caa840cf802e1cec2f68e168053005c88b4019818e05240018029003202b437f805d1d8a00f426b82eb0f2a033a023cb07088a22f2017cc83002e111469f883f19a2062c27740298006005c01c802916f22dd4017804717990286222838e805f000c5bc80ad01b100a6001803903a200a46868b91005e2b72014c00303a2006401c80ad014200a406cc733013619943c4872b0e52153464881a28143000c00c806103a200e41068ae12a262ca43fe89af19ca33a4073827b210e1fc45c584a50682028406c40e78006018459481d10e662e2c06cc6650f1248341e083010271031600b844f00ee334413f82948053116400b85810ffa385c4d78ce5195a48cc270881d0052106c0fe85fd100607b42d7892b1da5028605d8f210602164a014c01729a6467c56a4019a99a00645c98235171900660148039003202843fe86e9002e2cc402e85e503d60adc7c68b008143000c00b8019005200e44d789ad19b632b40388c8301421bfc05682af00821ccc332878901471f742a687288143005c2708d9b142a2c942098d4b117a09aca5187330e7e10dc223964b241a1f7c43e8231065614dc890838680b71074580403b81360f5a00cc003005200ec00c87fc8077000c5c889ad1906006400186ff16da333cb528c9f07d22c4c59484370eea0cac1188ef1079a0752014c003007200a45bc8b7b0076352c023c9c519b611643fe403b88b2000c5ba8b7901361e24332873315ae28240e887fd068626bc66d8b1f195a00ec39482b7117a10742ef843716120cac6259196805300e40e880290416000c5cc8ae3005f44cc4d78cad19ca33a40a84029807200a40178459002e1ff4a5689ae805f000c0148039143a0834570951304f61ff407387ef0fe2195432989af031e33a477e83fb02be00bc08d80d910462c4c3e1832b10d602f45628a03176a135c64a831c805f000c2568b3c805300e40178459002e1cfc3a087fd135e26b44dc8cdb19ca32b4674892500e2320c4418d9b0052213c3ef87c311de22fc45b8413117a0adc135841d086e111c2f2887d0a6e189441b8545008e2b2c56682c7065606bc08380c4808f005c0f68dbb067a1dcc3f985c8805f000c00b803903a2160450e8b91041a2b84a8987fd023626bc4da89ad136e26e41e78ce519d2249465e8c8312d6220c13580a1005e016c02381ab009e187408a402f80064a4401785d08143005c02b851b0a3a144c33f92710fde195432981890b8e22ec0508870805f000c570820d0e660a5c9489201005e2e2c21b8213024619943c4921324de04b2023c003002e1ff44d68c8304d626e444189af124a33a46728a1d008e016c20892311b760cf433f80a302a605643f9831501ee12042e1848d088e1894539405b800628744c5404780062874023804f82c2058c1a24047857a17fa01cc003002e2bec4f68af115fa07e45728039048a011c39a82c5175a177c4d789ad195a320c40e804f088a34fc57a8f69107e1864332877506160c2408b82e105ce04ec057803b00b601a2027c017058a1cd45d689af195a20740b189ad19064a8c4da8e570dc6439c2f6804f0fbe09ac07c404f802e0b142f68bad135a320c9518bd9136a395c4d789250e6a1b8c15282a11b3a1f043f787f10ca6468407c887b1276093446784f12b6a0d9c1b5883b1fbd011e01c824503f22bf4578804f04e6011c001801715ee2b9457889ed15f61ff44d789ad21c233946568c8317b24f8c69f883f19a218643ba82031c2e09fc94e85df15ce0c2409d82210a3207c433e404f807209140fc8af1008e000c00b827315ca2bf44f68afb0d421ff44d789ad195a320c5ec93e31a7e20fc027861911a2166c07592af06d20b4c0e08224808f1ba457440398006005c0fc8ae515fa2bc44f68afb03a2160456486eb226626bc4da89ad195a395c64180390e6a0b14023881d02c64f8c7448d3f0c7a145201cc003002e2bc45649133135a320c4d78cad19ca1bac0fc8ae515fa27b457d81d10b022bdc01c827327c634fc41f8cd121c218643ba82031c2e20742ef8f69061204ec110851903ee1f7c0418af5058204e2110c64f15ea3c8401d4203802e1dd40e88bd919061a84399809b0e7e19943e1898f0f0a0b048c292d507820c0408b403995e22b243758afd0d42)) (q (ReplayFast.packedGroup 6 0x3b618981ab1136222c47081d881ab00141dd8011800a014c008814f030e02ac0b38089016602ac412873505ba27144df8c83049a04044e58883110e271c72b88b5048604240c680e90132361c3be887b119e08fc12080bf03d60172008c00500a6004406a88250112003c35086cd015603a488681650426047c12080be81ab03b403d4011815a001441281010112004406a89d101f5035602980ab00e2035207dc005020202b400888250112014c02280d59092003c05580e901aa1ccc11e81090dfe50fc88680bf0426090206ac7890cca483439480a30a9a0352022c259015603a418980711c9610fc7c288fd1232152c89482cf023206ec2774011800a209402981d10b0201ec008800f0156059c412808901d2160402289d313a2276447a88ff195a220c0af94d305920adc42a85df0bca22a409c8191028e02fc0b6836f1e860dfa022c7b5104a02ac12f8259008a08f40ac8f71021227144e581ef1bb6220c0e7887911ce0bf416391af035a10dc0b6808106564d0a022c7b5104a02ac07487410e7e011430c861d022a064418481e50bbe0c0417382ef22fe01a4ab389c5139645546ed8883086e05c40e7817701f5011639f87410e66096412f970101de01140d3887d0eea1f0c0ff824b1396158444182ec83ff057ca6982c90fbd03b6369809880ef01c447e83cb0d4a01da00bc01701d9020e00b80828007000c0ff428f802e0d2a146c003063d0a2e0019174808b005c0224281800653da011c0030045007e001801e806f005c01b4219802e086213fc00319b9070e00b81c284fb005c35f427b802e385a137c017190d09ae00b918484cf005c3c0425f802e38ca12ec0171f39096600b84ae849b005c8be424980064892121c01720c508f600b87b6846b000c2e8422d802e40fa0ccc0030331064e00181928457000c4b24229802e32c2113c0171b9d089600b94a68447005c6f1422180063a6a106c00329cd082e00193fa8407005c71341f9802e1f220fbc01721c107c600b963a829f000c0a741ed8006554a0a2c00302890786001957e83b3005c63741d5802e528a0e5c0032985071e00195368383000ca2941bd800651d20d7c017231906ae00b92d08347000c91b4197802e44220c7c0172571062e0018c928313005c5054183802e225a0bdc0172341058e00b89d682bf005c2704159802e2f320a9c01719a1054600b909a827f005c44e4133802e3dfa096c0031e81048e00b8f128237000c50e40ef802e20f2068c017107d032e00b83d48187005c42040ad800602b205ec003162502ae00180aa813b000c04e40a980062b1204ac003169d021e0018b9080f3000c5c1407580062db2039c0031731015e00b83d280ab000c219404f80061dc2021c00316f1010600b881a8077005c40e401980062ca2008c003002e194404480ab01d221241898071081225fc4e88d13039e464443d807510fa229c4728011003220740bd8f71138a26fc869889f120e56a40a990e88033005c20483130e82006416485f7137e5d84687890702a6167a008c003002e02ac0448849081203a40088019103a05ec7b889c5017a07bc45a82a280331d041a84011802e102418985f701865d82002d4cd0006005c00c8005006a00445c18b650bca0b145bf80130136490470b4011800600141a6801903a21b4432880110ffa26bc6728d3100762db40b9809d000600d42c08ea503c25bcc7f98b2929ee04fa01dc6d1003200443fe89af19ca34c4002834d006a07442c0803b008203445b44041802e0d3401a86d10ffa26bc6568d9b0ca233940208071135a2f644da8c170bca045cb5395bd103e200c42783fb11ca010c0778b0f0fe6226c0f3821f1dda0d9c0e382d504f9010e19586e70eea21fc31889368023000c00280130da200d43fe89af00762e2a002c003002e0064002829d00924fec67787fd135e26b46568c8317b200445c18b7f022e01c427082c90e6a0b14b53918d22ea20742ef83fb16fa04e400b808705820a34721824316362c2a008c0170006006400280490ffa26bc6728d311372220c4d68c83136a305c72b8cef27f60a743288d13039e12bc43c887b119e010cb488b91106e422c41f81d9002218642e8844500e610445018095203a396a021c017195a13841648a5a800b00649ad8003003207442c086d10ffa26bc6728cad1a6200145cc8afd16de01c41648117056e2e3459585df0bca064403c830905ce559c1758003135e2e640388b2b0826051c1468b1507f210dc2a040058006005c36887fd135a320c4da8c17135e32b46728651000a2bec5778041095e0dcc0eb400580061ed40278b6d000a005c36887fd135a320c4da8c17039e194468984af10f2239c43e89491372220c4d78ce500aa015c20881ab058e1d146a74005802e1b443fe89ad190626d460b81cf0ca2344c257887d114a26e444189af19d233942c08005081e07bc9aa92051dfa0c5c4b789de800b005c36887fd135a320c4da8c17039e194468984af10fa22944d78ce90b0216cc02180050196483a021c003002e2b1436887fd135a320c4da8c17039e1944689887d114a21ec5ec89b7135e160408d87f321d2063c0218445107e02a49fa404380062c4c89780428237005c00187df19ca2504188831702662c4c1518267176a144c2648494809f1ed408d80170da2) (ReplayFast.packedGroup 6 0x5c1fe8019028205ca00bc0d5039a00ec05e8079069a0c4400080870dae42ec0b980d5039a00ec05e807900b60d341888001010e4d1c4d68bd9088200d44d7822d121233a408d814100320a040c580170376087c342403b80761acc1a680d5012e2c2c1888413039a051a052c24f0565025e06a81cd014a001402d834d082600ec9a389af19d232b40ac8733012e009c4dc88830dae08a401a80cf02c6017c4da8c171cae17bc33881410ff22c343279219198e0aca01dc0011d42016c1a6800101aa2c3c1888a15082607340028671006a541411481c9135e17b465681590076298a052c0d5014a05445068b0b16421acc0df4151814a035496a834d0826073436b8147845241fc4c840a581aa0734052834c8283000409dc09d02a904163288e5f027e26fa06ac0d50002016c04e80fd9d4a003a06ac05b01aa00040b9809d1d4903d65a385e90d6608a206ac05b069a0e84002802301aa03f406a805b069a0e840028023268e04144d740d580b60d341d08005004602960008b2500e226bc05240bb883a28bc2d688f511fe03040508d71005e245a052cea10ff9017e0d985bb02ba1f7a02dc001053a016c05580e90112059c059807b0eee017c05f816d056228bc6b480bb0b06177c2c7809080bf000414e805b029e0d7c055808900620e7c08c805f014900c608080890062029606a884880b70a740fd80a500b6000411a80f480b70a740fd80a500b60004579827304de2bda02dc0a500020a740fd8ea10ffa26bc6748cdb004e011c2d7805a825b592c45e40a5814a0172079c6fb025a08840794137993205ca09ac0350f9e0144117836503fa0d0c1089097150a12ec8598f490a4a0a32096cdc305ce2a12093d20d0271047e0b182c9035e21f49ef87de823b0c44038844f02a1043687380cf09bd009e01280271a3e27c207fcc99171903f65908071135e1acc3fe40fb80020bfa07cd09f1581008e64c80228077106490c82a7007503d603c80e584de021a06dcb1f21f22c72052c0a5042e000407e87cf176a0e9407f916305550296000829d041616bc11540018002036c05281570f12003a06dc00101b6004c1a983a1001d036e0528089000207340e8805d071203f45018bb50ab6039418e8195034204748669027070a3fac06d832b03a629f414680672b364c3c00740e594062ed42ad835f104a041c08c80ab07120bac1ce8109223630f42c6870d1091030e6568da12322075a052c1fb0001028e65691d1014500060008013042d028e0518aea812b27f420e8b02810b02a42da802880c304ac53940458302025200ec6df0dba2b3a000c045016a01140808825003a187405585e5011203a400880010dee197435086711bce059c05682b7032627144e5877511ea220c05080f9017d00760228101104a022407480ab00021a84008867100c202442f982b7138a272c47a8883014202fc07a801d109101860228101104a022407480ab0022000437b865d0062212453680bf02da0c4452581dd200634ac0528c46808b1f3c072800100220214008800100c202b402280e516de281403a8aef00021a840088671163a043403888bd1232274447a80c30142017430c90fa81cb1f3c83780e5023d03e6a2492dd19ae558a072c0110002379c03080ad0dee1974628829301c2039417a87751c421ccc1d9829081cb179430e80ad0dee197407280458dee379c32e8c51008a0c6c079ca85212d03967b480f30ade1dd467f40778f120b5a00ec6f70cba01dc1d782f100390186008800101ca018407c821081cb1f3c00080111bce197413a83010dee314466982eb026a0052042c0e516cd00760a08085003a0e6a07cc6f70cba0ad484b40e58d9627dc80140778322051c07c80e48003000403b80b481cb0cac0a38139002a04b422e83f2814702540388b1880ef1f3c000c011000202ac0748089104a01ec03b810900c2212405180bf01ab0cac696800e814708741204077820220940188849015a003c022c7050e922eec1c884bd014500c6055807113a20112000c0110f6a00c403b8b8500e62dbc57e8ae329ba104c07286df045217dc2f285f500e626bc6568159170a2b8c36f8a210ce2000458a81e914c501de018806101aa004403b8b6515de01d45028ad501ca336c023832b1a5a2d9a03bc03100c203540088077015a26b464180fb042d00061958e61288e19849c9800106f903ee3d5877501de034430c861d086e0644093819e81ab004433887b515ce00647b489f516422c7456686df01ca08a44d785f70bea33a407b8b2314c6197c6ec8e10818f0c0403440778ffa16bc0fe86df166900c686b80e7018e004405680d500ee084407d8031140a011c10d8f0a806312f425d80a300621ccc3b580a50c3a4e844e881f0806312f425d95670e0a0e4c2a9830500d204dc018805c8147559c382865f0e92028c13a83930f1a04dcabc8a7e81ab0044382805d176a0e9424b80d4823f16bc01440a582760c0405240fb8e0a035402e40ed86020c1c03440d5880e3d24248407780e226bc3fe821b0b5e2cfc59a8077160103160bd80c4802303540c380050202014c00880350156035405996a7138a1cd404481e302ce41b40f3800f013a02cc07693ed00f503b6080803501565a9c4df8907138e395c4e28ddb0e6a1794074865104063c9407681551091))) (q (q (ReplayFast.packedGroup 6 0x8c5be40258012008c01286dd166d009600486712a3a009a00ec7cf0002002400e8b8516562dbc0128b151faa0c642d9955f158e2f04571402580022cac2358ae30dbe39a400085df0309007600e8001004a1b7435c8b36803b009400e8fd5015a002433887fd135a320c06887750f56009e5918a11002d009659094f316ca100c29c818925ad0076000800908d600040048207004600743fe89b91106072a011c65f0033398c000401784de1ff473489af1372005c6568883253a4a4428e8a62802f10fc0fb40098f9e005c00c8009191e499c4d68c83004a008c57f8b2b199e2c72012d267191e26bc6728d31135a2f644da8c17195a00940138b85162a2dbc0d48ae304ee194418c81171b4227746f48bf30fbe15242254027a4ce323c4d78ce51a6226b45ec8c83136a305c0138b7115ae5a645844027995a5a340138b6516160cb408b8da123220c64135862109bd009e656968d01862b54b4c8b06804b499c64789af19ca34c44d68c83136a305c5908aff16562b3458e8b1f13ba048c12f8a5b0bee105c114401980f20064039804300ea02f40f086d10ffa26bc4d68c8317b203448c885b3006d002612280092482000420180171faa1ff473489af135a26e40fb85df19ca32b464188831a624a7423f8481252214743ef81830309008e3fe89ad1906008c5bd8b632d9a2c22011c7fd135e339469889ad19060a7401c8b650c3a0cb200bc01700ea008c00f85b30151008e0088172802f005c02e801f8002052c9b34017848a49043fe89af195a002494e809b002300041d883231eca1fe4891820903ea4aa419980b902d20152004c28b164227d45958b1f0f6a027a002c3370003005c0028089000207cc0e64001802e00140048825000202749f6800e801320e400080050166022407480ab002e1a8400480bf02da00441888a2f117a19c447a88ff0142246448b8cad1906056415b8163049a054c0bd873b02c2137a004c00500620042002c34d00120114012801f074200140048017004601cc01d8034804b002400f80bd06220e840008087000a005c01486ef0ffa26e444189ad17b226bc4848ce90ce21a8400c828103160ff48bb8d670596015a011c0170012007c05e83a10002021c00280290dde1ff44d68bd9190620e42228df501a2084c3ba817304ae50146e181bc803f00241d080050002021c01486ef0ffa26b46418017003e3ce4039401f826e005c00c820d0ada392a004c01f0742001400b80010046009c00486ef167e2cb42d68135156500260138017003e002420983a1000a1ff411489af195a05643998025006a17a40518b490f36483431d8c110059009639985df002e00045a88025171a17a409340278046007c00483a1000a19c400b86a1004e1bbc5968b0113f20c4422280ba804f007c00483a10ffa26bc66d8cad19d202548e28027008d008e07d801f874200140048017005e008c01d803f003e0e840048413167e2c543778311028d00fe0178023003e0e840028009002e00045c9803b8282425c13684bb150a08ec2c6402f803e005c1d0800500120004012802f00761b341b286ef045e2c0458b805100e210e4066804b11fa4aac9d4403b80120e8496a8413028d00be0008148804b2e4c5108b3f162a2cac37781be803f0e840028017001219c43508001003e008c0128365048a00bc3778b0113f20c442228241117a292c0db88f500d6245c050402f9072002420983a1000a19c400b86a100022854b258b0f117a0c44517824111ea23fc8ef82471ae206ec48b810b005d009641c8009074200043fe805b19b6285409640238742001400b8413000203cc6df8365061e559c11490bb09760ca200fc0090742007c01186ef1602047458b402380124b5441c8fd508260e843fe90bb19b6009445e401f80022c3c08e8b2480130e8400280170002002401d801f135e1ff41b286ef007e05e459f401f80e2007c01180fe803f005c0008b2b164605e400f40098742001400b8009000200ec02d83650dde51245d8803f0eea10dc6fe8d4302ea2c5a02dc41307421ff411489af135a26e42f78cad19d2320c441816310ee040c126810c8077005c000803b06ca07ac07c403b80020e840048413260208a2004c035002e0e84002865d001200ec02d86f10dde3984596805f2b7e2b8a02fc01703d64f5202dc00901f500ee004801708260e84002865d0ffa08a44d780711cc207b2004c0350742001400b800100760d94262803f00120dc4609403b802e0e840028a6d0b0200d420980010ffa08a44d789ad1372336c6568ce900e203dc641888310ee2c94595873b0e7a22f412681032a3a047c60985fd061e072200bc1d100b6005c01d8141001d00ee2c0805b069a035400b80bf062202ac0b381cd006a21240388439013223f448c84811afa05fc08085e50b6229ac112837f1fba18fa00bc03b002e011201dc01701aa073402d834d006a0004209803b01ea2dfa01dc05b069a104c00b80d5039a0014338803500761b5c9a380cf045226bc4da89ad137217a42f78cad19d2395c60b8bd9110627f4581816302b2043c12a831100be02941168265043a077a01dc01700b60d3420980d5039a00d40008a1516962c3c0ad85e90b5a0c444e28229044a0a3c47f80c10cae1964351886d06ce39cc457844301e1005e01d805b069a) (ReplayFast.packedGroup 6 0x264370801d104a326405f8101003e187414187750fe2025200fc0ad0f5500760018011002e00ac00740178006003c0428003104a212421f8403002201ec32f8749011e008c08480bf069206d40b7821d044623f43ba89090065004602e8003002200ec00b80b5007a009c027801d0a5e011c14683ed00a9005e0018011016a000c0344011800602240428849042e209421f840300f6014c3288101016a004408486d5177a097400b80811b96523c0d683a91236246413388b5195a146448140178006212400180850212007c013816f0bbe3ffa008c003104a040402980170022000c04280890102212421f80bf036a01fc90e932712b6246c48b851d0e8217dc47f8c830fbe1104041401780060214424882502020a24001808510922094013804f0bbe00344b3819925ae1fdc3ba8619002d02566ee80ee80d301a40074089800603a2042c003015501de32e86f7011e1d24056807680571d2432f9183032200ac09c82eb03ca14940234007805e1c1404a875d0ed600fc02a4001807601e400080850cce02bc0034069807604540c880470fce01a409c8287018d000e001805c8027004c09d405f80760072010c0250111001e02f80ed02f90016003800480030084000409587160002049c0b7000100360068000811f349c000408b94aa0002044d3350001021e5e08000810b56cc000407991e6000203ad16f000101ce5ff800080e3035c000406f83b60002035d23d000101a698c800080cf08cc000406388d2000202fc2630001016e4a3800080b337dc0004055aa220002028d3af0001013e5d2800080974edc0004047a4ca0002022d2630001010e7268000807f037c000403d81ba000201dc3250001001600280c8805f08140004025877a0002001c00100060c9401282530f9d00ae00080ad064a197c0c89183005e1564175872503c900a600083250cbe0164ba88754804b1f3c014802500020374001858f174a14bc14695110982018c54b40298f9e000406e800100060c942c78591060e15e2012c7cf0002000c192801c800700a41a38001000600a403f83ad004a02c41074029804a000c0148ba101160002014c02b0f9e00a4000401580021bfc77883cd247a100400a81c12975005637f803b0fca1f741828015009d00ee1e180e0807300049db93af001238946d74025804a00ae1cb8002804b0094015402f8e521cac17082ef01c2507a015c00100060eb417281431d52280a014c323003900963e780010646000c008820f003b024c000401783ca0c2c0b58f988007000c073400980020ec411893af03d6095c025806f2551000e00280170012000c01a8025003a00e44d78cad00521ccc1b080372c3500760008025002e002400e802b0006038c01a402b800a00040128009000600d400b873306c208cc0158b0d06ca0444591843906321ff42018e6903ee26bc4d689b9195a24245ec88831d02015c0658d8b1f7a16f44ed91dd027e1f0c46e886e805b0014000873306c208da001c0030f9d009600b80090dee0092014c02900810096000865d08e60f9200dc5690001000e000801b002e002400184688037000400b8009005a006c00ec9c519b61ff42b483648037007400d8b8d188a3c1200ec0010012005c016801b0e6608cc1b287fd135e32b470c85df000249cc234401b8002005c00d801d22c5006e0008009002e00bc01284bb003500b60008009002e1bdc0168de700d2007606f801c8073000432e87fd0d9a0d941a38ec5040a01b201bc113000100ce23c805680571e6c01b40258002423455380c70b250076180858e802f00740c38016803b007422c8016803b1f3c0008009003a1e4c37f87911de200ca00ec0250056061c622801c80570094b0d80250136002401c803b08b24a744df8c83005500ee00080092b66009404d827b0bbe163c939803300421354191812080730094591402b8dfe080402e85af007a07ac59f86190265005e012809b002e1ff2012c0390056061c3fe89af195a009201cc7cf001200ac01c84590ffa26bc656800900721e240718733006d00e600080130f12199437f8c51221a0f3477880ad2e3248f406b826104b60d6200ac0010e9e3c843c486650dfe334c62883cd1de2068c00a80d3026100de00086652b661a2439580b7011e095a015c009006e061c3fe89af195a07e4015827f0bbe000433295b30ff202dc173819a805700dc0048665005604f4000402b806e061c3fe89ad190600241db8039000200d433295b3053a02dc01582268073000433293b7275e521c8904037801200c600087890cca02347b680b704ae3bc417386ff011e2f42017c66500ce0c1c11c402d80021974ba740298bd24a6a013d273000100763fe8caf03a9002602e80e7001200743e78001000600d200ec009003a009c64789af195a009401a40278002007400480351d421ff44d78cad029a00960fc80db0bca2da472f8b62803b0024009817300ba000400e8009006a000c3e7401da48243440048013195a026cb454017935e32b4b454009802e01e403981c701ca005c0228001002e002400e8001040e021200ec1451a4e05ca00bc009003a005c5c28a2116562e4c36b81bf004e2c5200bc01d004a005c5068b2116162dfc75081be802f00740128fd5001219c41378b25142a3a8400b402780462e32012c009004a)) (q (ReplayFast.packedGroup 5 0x27144df877f0c32049445a88ff19060c240f280c505ce01fc035800c802f02340024013802a021400280030e661cd40338052801f1a84002c007010a000c00f8023042e197c0138003010a008c01780050026024400780350aea17a402089c5129a005c01d801d004a0164166805a803b004c1a34017802a000c042808900f6026436c8005002602442f48041138e395c3bd8271137e241c2ba801f017e21240da802903864fcc00e81c50cae0182007c017000b001c04280030046007c007865f004e02140018023001e197c3998013012200bc34e94ed000a00d42f4872f04f201e4014c003010a007c05f8849036a100c21c8cbf121a015a002c003002a022404280230e66003c32f802f0d3a129439d873d00f6026436c80130122007c05f882502da1ddc06889d313a225346ed8cad124a3bb40c787c31006357444888a7005217a42d580050b1100a600380030026008c399800f0cbe00bc34e94ed0e5258ac2af8347002653b4011802f004a0c2c00a800300f620943bb85df0a5e01140cc402780f204ba00bc015010a000c0098091003e01ec412816d0eee24142f981008027000c0078085000e000c00a8023003e02fc03d80270026042409783b506920bec10e809900fa01cc032803f00aa077408082512dae3612009c003004e008c0438081010a000c04c801f017e040401480350bca005c00988488053000c00a807b0db2007c412816d0eee38a40684027800602140038023003e009c014812e804f1ccc011865f005e1d5c03587f88047000c0078003000e053c00980070006021400a8089029e00d402987350092007c05f807b109206d472f840308724fcc08289c5138e26fc10188b51bb6395c4838c531e4a015c0dc888a803f000c0078023000e000c04e80fd029d0066027805c802b001c00180b280230ee40484007800602d400880150dee001c03a8dbe800f02140018011002a007c01a802d003202fc08085e5010e001c04080171091007e001800f002201dc00a40198cba006200ac0030776000c00f8003010a21244128015010200440808027021202b41d480d9264d009e04280030202212400a80810022009c05f82850062003a013c0390021005600183bb0006005400fc0110116003a00ac0850006005400f8349017e209442480ad002203640d2929c803f000c0428849015a0054412810700220d7c08c80d925b1005602f8003010a04040088849080600544e88cad0c5a31e40184015800620940568011007200543ba82268023000c1dd8010803b0214201843d0252032a00bc0852d8a328a008c003016a000c007800300f6005c00880070212) (q (ReplayFast.packedGroup 3 0x362c8c08aa102a605ec0758213024a029c15d806f03620244244806b00e202e2003c00700020134002800100ea304a000c0050cca00043cd80090df6010c13483cd092e024a004c003016a001400380010f3619941248018800300140008009007600840314009810a000c0028001005e1bec41280130cca212400492df0eea01b44a74009800a006c000c0050116000c424800100a620940098009017e06d4042801501124b7c9f992d9025204ac005827c80130014028804b033a5ab400440018006026400880050002000c412801703a2001c0428015001e000c0da80bf1092061c0298013048a397c96f92d927e6) (ReplayFast.packedGroup 2 0x42e00140458015000a000c042800102120bec003800910923ce405f83492649001e002800700121ccc79c80368013005404280890006212400380010212209400b80bf036a113c1a4840305f637b410c81971236246448b827911fe32b44848c83042a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h53 h58 h59 h64 h96 h100 h105 h107 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z3921,Z882,Z882⟩,(R u32 Z1484 32),Z2360⟩,⟨⟨(R u71 Z310 71),Z3335,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,(R Z3992 u100 100),Z1034,Z1034⟩,(R (R u32 Z1610 32) u64 64),(R Z2567 u58 58)⟩,⟨⟨(R u107 Z516 107),Z3577,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1193,(R Z4065 u100 100),Z1193,Z1193⟩,Z1890,Z2682⟩,⟨⟨(R u7 Z694 7),Z3787,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1371 u123 123),Z4155,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2117,Z2823⟩⟩,⟨⟨⟨Z35,(R Z3182 u64 64),Z35,Z35⟩,⟨Z916,Z3937,Z916,Z916⟩,Z1513,Z2390⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4010,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1685 65),Z2594⟩,⟨⟨(R Z578 u108 108),Z3619,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1235 57),Z4084,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),Z2738⟩,⟨⟨(R u71 Z732 71),Z3832,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1388 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3234 u59 59) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z949,(R Z3956 u100 100),Z949,Z949⟩,(R u32 Z1539 32),(R u44 Z2440 44)⟩,⟨⟨Z431,Z3472,Z431,Z431⟩,⟨Z1110,Z4028,Z1110,Z1110⟩,(R Z1742 u100 100),Z2639⟩,⟨⟨Z622,Z3672,Z622,Z622⟩,⟨(R Z1293 u58 58),Z4114,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1971 7),Z2771⟩,⟨⟨(R u1 Z806 1),Z3874,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1417,Z2297,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3313 u96 96) u112 112),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z3974,Z982,Z982⟩,Z1575,(R u121 Z2522 121)⟩,⟨⟨Z468,Z3521,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u44 Z1804 44),Z2657⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1333,Z4139,Z1333,Z1333⟩,Z2011,Z2793⟩,⟨⟨Z849,Z3901,Z849,Z849⟩,Z1457,Z2330,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3104 u108 108) u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3925,Z892,Z892⟩,Z1488,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3998,Z1041,Z1041⟩,Z1640,Z2573⟩,⟨⟨Z528,Z3591,Z528,Z528⟩,⟨(R Z1213 u96 96),Z4070,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z1901 u69 69),Z2691⟩,⟨⟨(R u7 Z701 7),Z3811,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,(R Z4159 u53 53),Z1375,Z1375⟩,(R Z2142 u58 58),Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3199,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z3942,Z926,Z926⟩,Z1525,(R Z2404 u43 43)⟩,⟨⟨(R u1 Z383 1),Z3417,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4014,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1699,(R Z2615 u59 59)⟩,⟨⟨Z596,Z3633,Z596,Z596⟩,⟨(R u121 Z1252 121),Z4088,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),(R Z2747 u125 125)⟩,⟨⟨(R u32 Z751 32),Z3841,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1392 32),(R u44 Z2237 44),Z2853⟩⟩,⟨⟨⟨Z188,Z3246,Z188,Z188⟩,⟨Z953,Z3962,Z953,Z953⟩,(R u32 Z1544 32),Z2450⟩,⟨⟨Z442,Z3495,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4032,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R Z2645 u123 123)⟩,⟨⟨(R Z630 u69 69),Z3703,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1298,(R Z4118 u53 53),Z1298,Z1298⟩,(R u7 Z1977 7),Z2780⟩,⟨⟨(R u65 Z821 65),Z3878,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1424 u96 96),Z2302,Z2886⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3978,Z992,Z992⟩,(R Z1581 u96 96),(R u121 Z2529 121)⟩,⟨⟨Z473,Z3546,Z473,Z473⟩,⟨(R u71 Z1156 71),(R Z4051 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1814 44),Z2661⟩,⟨⟨(R u70 Z667 70),Z3761,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),(R Z4143 u112 112),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2028,Z2800⟩,⟨⟨Z856,Z3905,Z856,Z856⟩,Z1465,Z2335,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3117 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z3929 u53 53),Z897,Z897⟩,(R u32 Z1493 32),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4002,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),Z2580⟩,⟨⟨(R u44 Z543 44),Z3602,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1220 57),Z4074,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1912 6),(R Z2697 u100 100)⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1379,Z4163,Z1379,Z1379⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z3946,Z933,Z933⟩,(R Z1530 u96 96),Z2422⟩,⟨⟨(R u65 Z402 65),Z3425,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R Z2620 u59 59)⟩,⟨⟨Z607,Z3645,Z607,Z607⟩,⟨(R u121 Z1260 121),(R (R Z4105 u100 100) u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),(R Z2752 u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3860,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1403,(R u44 Z2241 44),Z2857⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3259 u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3966,Z973,Z973⟩,Z1549,(R u57 Z2490 57)⟩,⟨⟨Z451,Z3505,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1783 107),Z2649⟩,⟨⟨(R u6 Z635 6),Z3726,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,Z4122,Z1309,Z1309⟩,(R u71 Z1993 71),Z2784⟩,⟨⟨(R u65 Z830 65),Z3882,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1449,Z2317,Z2894⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,(R Z1585 u96 96),Z2541⟩,⟨⟨(R Z496 u43 43),Z3563,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u32 Z1168 32),Z4056,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R (R Z1875 u5 5) u53 53),Z2665⟩,⟨⟨(R u70 Z674 70),Z3771,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1349,Z4147,Z1349,Z1349⟩,(R (R Z2059 u100 100) u112 112),Z2804⟩,⟨⟨Z866,Z3909,Z866,Z866⟩,(R Z1476 u125 125),Z2340,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3167,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z3933,Z903,Z903⟩,Z1499,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4006 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R Z2589 u122 122)⟩,⟨⟨Z574,Z3615,Z574,Z574⟩,⟨(R u57 Z1229 57),Z4079,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1923 6),Z2729⟩,⟨⟨(R u71 Z726 71),Z3827,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1383,Z4167,Z1383,Z1383⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z3950,Z942,Z942⟩,(R u32 Z1535 32),(R Z2432 u112 112)⟩,⟨⟨(R Z417 u105 105),Z3443,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1100 70),(R Z4024 u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2627⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,⟨Z1274,(R Z4109 u100 100),Z1274,Z1274⟩,(R u7 Z1962 7),Z2766⟩,⟨⟨(R u1 Z798 1),Z3864,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1410,Z2276,Z2863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3291,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z977,(R Z3970 u53 53),Z977,Z977⟩,Z1560,(R u57 Z2503 57)⟩,⟨⟨Z459,Z3512,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1795 u100 100),Z2653⟩,⟨⟨(R u6 Z644 6),Z3739,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1319 u122 122),(R Z4135 u53 53),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2000 71),Z2788⟩,⟨⟨(R u65 Z837 65),Z3886,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1453,(R Z2326 u125 125),Z2902⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,(R u32 Z1592 32),Z2560⟩,⟨⟨Z506,Z3570,Z506,Z506⟩,⟨(R u32 Z1178 32),Z4060,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1883,Z2675⟩,⟨⟨Z682,Z3780,Z682,Z682⟩,⟨Z1360,Z4151,Z1360,Z1360⟩,(R u57 Z2074 57),Z2812⟩,⟨⟨Z875,(R Z3915 u100 100),Z875,Z875⟩,(R Z1480 u125 125),Z2346,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3100 u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z3922,Z884,Z884⟩,(R u32 Z1485 32),Z2361⟩,⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3993,Z1035,Z1035⟩,(R (R u32 Z1611 32) u64 64),Z2568⟩,⟨⟨(R u107 Z519 107),Z3579,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1196,Z4066,Z1196,Z1196⟩,Z1892,Z2684⟩,⟨⟨(R u7 Z695 7),Z3789,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1372 u123 123),Z4156,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2124,Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3183 u58 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z3938,Z919,Z919⟩,Z1514,Z2392⟩,⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4011,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1687 u105 105),Z2598⟩,⟨⟨(R Z579 u108 108),Z3620,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1246 121),(R Z4085 u53 53),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1938 70),Z2739⟩,⟨⟨Z739,Z3833,Z739,Z739⟩,Z1389,(R u44 Z2234 44),Z2847⟩⟩,⟨⟨⟨Z141,(R Z3235 u64 64),Z141,Z141⟩,⟨Z950,Z3957,Z950,Z950⟩,(R u32 Z1540 32),(R u44 Z2442 44)⟩,⟨⟨Z433,Z3479,Z433,Z433⟩,⟨(R u7 Z1113 7),Z4029,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1743 u100 100),(R Z2641 u123 123)⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,⟨(R Z1294 u58 58),(R Z4115 u112 112),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1973 7),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z808 1),Z3875,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1421,Z2299,Z2882⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3314 u96 96) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3975,Z986,Z986⟩,Z1576,(R u121 Z2523 121)⟩,⟨⟨Z469,Z3522,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1808 44),Z2658⟩,⟨⟨(R u6 Z653 6),Z3757,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1339,(R Z4140 u112 112),Z1339,Z1339⟩,Z2017,Z2794⟩,⟨⟨Z850,Z3902,Z850,Z850⟩,Z1459,Z2331,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3106 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3926,Z894,Z894⟩,Z1490,Z2372⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨Z1043,(R Z3999 u112 112),Z1043,Z1043⟩,(R u1 Z1644 1),Z2574⟩,⟨⟨(R u44 Z531 44),Z3593,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1214 u96 96),Z4071,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R Z1902 u69 69),(R Z2694 u100 100)⟩,⟨⟨(R u7 Z704 7),Z3816,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u32 Z1376 32),(R Z4160 u53 53),(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2161,Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3943,Z928,Z928⟩,Z1526,(R u107 Z2419 107)⟩,⟨⟨(R u1 Z386 1),Z3418,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R Z2616 u59 59)⟩,⟨⟨Z599,Z3635,Z599,Z599⟩,⟨(R u121 Z1255 121),Z4089,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1946 70),(R Z2748 u125 125)⟩,⟨⟨(R u32 Z755 32),Z3854,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1393 32),(R u44 Z2238 44),Z2854⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3247,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z954,(R Z3963 u112 112),Z954,Z954⟩,Z1545,(R u44 Z2453 44)⟩,⟨⟨Z443,Z3498,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4033,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,(R Z2646 u123 123)⟩,⟨⟨(R Z631 u69 69),Z3706,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1301,Z4119,Z1301,Z1301⟩,(R u7 Z1978 7),Z2781⟩,⟨⟨(R u65 Z824 65),Z3879,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1426 u96 96),Z2304,Z2887⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z3979,Z993,Z993⟩,(R Z1582 u96 96),(R u121 Z2531 121)⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,Z1822,Z2662⟩,⟨⟨(R u70 Z668 70),Z3762,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),(R Z4144 u112 112),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2033,Z2801⟩,⟨⟨Z858,Z3906,Z858,Z858⟩,Z1466,Z2336,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3118 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R Z3930 u53 53),Z898,Z898⟩,(R u32 Z1494 32),(R Z2378 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4003,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),Z2583⟩,⟨⟨(R u44 Z545 44),Z3610,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R u57 Z1223 57),Z4075,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),(R Z2698 u100 100)⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1380 32),Z4164,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R (R Z2168 u105 105) u122 122),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z3947,Z935,Z935⟩,(R Z1531 u96 96),Z2424⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),(R Z4020 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2621⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,⟨(R u121 Z1261 121),(R Z4106 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),Z2753⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3861,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1404,(R u44 Z2242 44),Z2858⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3260 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z974,Z3967,Z974,Z974⟩,Z1550,(R u57 Z2496 57)⟩,⟨⟨Z453,Z3508,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2650⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,(R Z4132 u112 112),Z1312,Z1312⟩,(R u71 Z1994 71),Z2785⟩,⟨⟨(R u65 Z832 65),Z3883,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1450,(R (R Z2323 u105 105) u125 125),Z2896⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,Z1586,Z2545⟩,⟨⟨(R Z498 u43 43),Z3564,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R u32 Z1172 32),Z4057,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1879,Z2666⟩,⟨⟨(R u70 Z676 70),Z3775,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1351,(R Z4148 u53 53),Z1351,Z1351⟩,(R (R Z2062 u100 100) u112 112),Z2805⟩,⟨⟨Z868,Z3910,Z868,Z868⟩,(R Z1477 u125 125),Z2341,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3179 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z3934,Z905,Z905⟩,Z1500,Z2384⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4007,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),(R Z2591 u122 122)⟩,⟨⟨(R Z575 u108 108),Z3616,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1231 57),Z4081,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1924 6),Z2730⟩,⟨⟨(R u71 Z727 71),Z3828,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1384,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,Z3951,Z945,Z945⟩,(R u32 Z1536 32),(R u44 Z2436 44)⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,Z2630⟩,⟨⟨Z616,Z3663,Z616,Z616⟩,⟨Z1277,(R Z4110 u100 100),Z1277,Z1277⟩,(R u7 Z1965 7),Z2767⟩,⟨⟨(R u1 Z800 1),Z3866,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1411,Z2280,Z2869⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3292,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3971,Z978,Z978⟩,Z1571,(R Z2511 u53 53)⟩,⟨⟨Z460,Z3515,Z460,Z460⟩,⟨(R u71 Z1144 71),(R Z4043 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2654⟩,⟨⟨(R u6 Z647 6),Z3742,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1320 u122 122),Z4136,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2002 71),Z2790⟩,⟨⟨Z840,Z3895,Z840,Z840⟩,Z1454,(R (R Z2327 u105 105) u125 125),Z2903⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3987,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u32 Z1595 32),(R Z2562 u58 58)⟩,⟨⟨(R u107 Z507 107),Z3572,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u32 Z1181 32),Z4061,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1884,Z2677⟩,⟨⟨Z686,Z3783,Z686,Z686⟩,⟨Z1362,Z4152,Z1362,Z1362⟩,(R u57 Z2081 57),Z2813⟩,⟨⟨Z876,(R Z3916 u100 100),Z876,Z876⟩,Z1481,Z2348,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,(R Z3923 u112 112),Z886,Z886⟩,Z1486,Z2362⟩,⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3994,Z1037,Z1037⟩,(R (R u32 Z1612 32) u64 64),Z2570⟩,⟨⟨Z521,Z3581,Z521,Z521⟩,⟨Z1202,Z4068,Z1202,Z1202⟩,Z1895,Z2686⟩,⟨⟨(R u7 Z697 7),Z3792,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1373 u123 123),Z4157,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u44 Z2128 44),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z3940,Z921,Z921⟩,Z1516,Z2396⟩,⟨⟨(R u1 Z377 1),Z3413,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4012,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2601⟩,⟨⟨Z580,Z3629,Z580,Z580⟩,⟨(R u121 Z1249 121),Z4086,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),Z2742⟩,⟨⟨(R u32 Z745 32),Z3835,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1390,(R u44 Z2235 44),Z2849⟩⟩,⟨⟨⟨Z161,(R (R Z3236 u59 59) u64 64),Z161,Z161⟩,⟨Z951,Z3958,Z951,Z951⟩,(R u32 Z1541 32),(R u44 Z2446 44)⟩,⟨⟨Z437,Z3488,Z437,Z437⟩,⟨(R u7 Z1116 7),Z4030,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R Z2642 u123 123)⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z4116,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1974 7),(R Z2777 u53 53)⟩,⟨⟨(R u1 Z811 1),Z3876,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1422 u96 96),Z2300,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3315 u96 96) u112 112),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3976,Z987,Z987⟩,Z1578,(R u121 Z2525 121)⟩,⟨⟨Z471,Z3524,Z471,Z471⟩,⟨(R u71 Z1153 71),Z4048,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1810 44),Z2659⟩,⟨⟨(R u70 Z661 70),Z3758,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1343,(R Z4141 u112 112),Z1343,Z1343⟩,Z2019,Z2796⟩,⟨⟨Z852,Z3903,Z852,Z852⟩,Z1460,Z2332,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3111 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z3927,Z895,Z895⟩,Z1491,Z2374⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,(R Z4000 u112 112),Z1045,Z1045⟩,(R u1 Z1647 1),Z2577⟩,⟨⟨(R u44 Z540 44),Z3596,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1215 u96 96),(R Z4072 u53 53),(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1905,Z2695⟩,⟨⟨(R u7 Z706 7),Z3817,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1377,(R Z4161 u53 53),Z1377,Z1377⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3204,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3944,Z929,Z929⟩,(R Z1528 u96 96),(R u107 Z2420 107)⟩,⟨⟨(R u65 Z396 65),Z3422,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R Z2618 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1257 121),(R Z4102 u100 100),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨(R u32 Z758 32),Z3858,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1394 32),(R u44 Z2239 44),Z2855⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3257,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z964,(R Z3964 u112 112),Z964,Z964⟩,Z1546,(R Z2459 u64 64)⟩,⟨⟨Z448,Z3500,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,Z2647⟩,⟨⟨(R Z632 u69 69),Z3710,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1303,Z4120,Z1303,Z1303⟩,(R u71 Z1988 71),Z2782⟩,⟨⟨(R u65 Z826 65),Z3880,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1427 u96 96),Z2306,Z2890⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z997,Z3980,Z997,Z997⟩,(R Z1583 u96 96),(R u121 Z2532 121)⟩,⟨⟨Z477,Z3548,Z477,Z477⟩,⟨Z1163,Z4054,Z1163,Z1163⟩,Z1852,Z2663⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u59 59),(R Z4145 u112 112),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2034,Z2802⟩,⟨⟨Z860,Z3907,Z860,Z860⟩,Z1468,Z2337,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3124 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z3931,Z900,Z900⟩,(R u32 Z1496 32),(R Z2379 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4004,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1661,Z2586⟩,⟨⟨Z548,Z3613,Z548,Z548⟩,⟨(R u57 Z1225 57),Z4076,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),(R Z2699 u100 100)⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1381 32),Z4165,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R (R Z2169 u108 108) u122 122),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z3948,Z937,Z937⟩,(R Z1533 u96 96),(R u107 Z2425 107)⟩,⟨⟨(R u65 Z408 65),Z3434,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,Z2623⟩,⟨⟨Z610,Z3653,Z610,Z610⟩,⟨Z1263,(R Z4107 u100 100),Z1263,Z1263⟩,Z1952,Z2764⟩,⟨⟨Z792,Z3862,Z792,Z792⟩,Z1405,(R u44 Z2243 44),Z2859⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3261 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z3968,Z975,Z975⟩,Z1552,(R u57 Z2497 57)⟩,⟨⟨Z454,Z3509,Z454,Z454⟩,⟨(R u7 Z1130 7),(R Z4040 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1786 107),Z2651⟩,⟨⟨(R u6 Z641 6),Z3735,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1317 u122 122),Z4133,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1997 71),Z2786⟩,⟨⟨(R u65 Z834 65),Z3884,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1451,(R Z2324 u105 105),Z2897⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,(R u32 Z1589 32),Z2548⟩,⟨⟨Z503,Z3566,Z503,Z503⟩,⟨(R u32 Z1174 32),(R Z4058 u53 53),(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1880,Z2667⟩,⟨⟨(R u70 Z677 70),Z3776,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1353,Z4149,Z1353,Z1353⟩,(R u57 Z2070 57),Z2806⟩,⟨⟨Z872,Z3911,Z872,Z872⟩,(R Z1478 u125 125),Z2343,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3180 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z3935,Z907,Z907⟩,Z1506,Z2385⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),(R Z2592 u122 122)⟩,⟨⟨(R Z576 u108 108),Z3617,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1232 57),(R Z4082 u112 112),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1925 6),Z2733⟩,⟨⟨(R u71 Z729 71),Z3829,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1386 32),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3232 u59 59) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z3952,Z947,Z947⟩,(R u32 Z1537 32),Z2437⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,Z2633⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,⟨(R Z1291 u58 58),(R Z4111 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1967 7),Z2768⟩,⟨⟨(R u1 Z802 1),Z3868,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1415,Z2283,Z2878⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3295,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3972,Z979,Z979⟩,Z1572,(R u121 Z2516 121)⟩,⟨⟨Z463,Z3517,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1801 44),Z2655⟩,⟨⟨(R u6 Z648 6),Z3746,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1321 u122 122),Z4137,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),Z2791⟩,⟨⟨Z845,Z3896,Z845,Z845⟩,Z1455,(R (R Z2328 u105 105) u125 125),Z2906⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3331,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3988,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u32 Z1608 32),(R Z2563 u58 58)⟩,⟨⟨(R u107 Z510 107),Z3574,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1186,Z4062,Z1186,Z1186⟩,Z1886,Z2678⟩,⟨⟨(R u7 Z688 7),Z3784,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1365,(R Z4153 u53 53),Z1365,Z1365⟩,(R u57 Z2083 57),Z2814⟩,⟨⟨Z878,Z3917,Z878,Z878⟩,(R u32 Z1482 32),Z2351,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,(R Z3924 u112 112),Z889,Z889⟩,Z1487,Z2363⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3997,Z1039,Z1039⟩,(R (R u32 Z1613 32) u64 64),Z2571⟩,⟨⟨Z527,Z3589,Z527,Z527⟩,⟨(R Z1210 u96 96),(R Z4069 u112 112),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1900 u69 69),Z2688⟩,⟨⟨(R u7 Z700 7),Z3810,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1374 u123 123),(R Z4158 u53 53),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u44 Z2130 44),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3198,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z3941,Z925,Z925⟩,Z1517,Z2398⟩,⟨⟨(R u1 Z379 1),Z3415,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4013,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1696,Z2607⟩,⟨⟨Z590,Z3632,Z590,Z590⟩,⟨(R u121 Z1251 121),Z4087,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),Z2745⟩,⟨⟨(R u32 Z749 32),Z3837,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1391,(R u44 Z2236 44),Z2850⟩⟩,⟨⟨⟨Z163,Z3245,Z163,Z163⟩,⟨Z952,Z3961,Z952,Z952⟩,(R u32 Z1543 32),(R u44 Z2448 44)⟩,⟨⟨Z440,Z3491,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4031,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1745 u100 100),(R Z2644 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1297,Z4117,Z1297,Z1297⟩,(R u7 Z1976 7),(R Z2778 u53 53)⟩,⟨⟨Z814,Z3877,Z814,Z814⟩,(R Z1423 u96 96),Z2301,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3316 u96 96) u112 112),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3977,Z988,Z988⟩,Z1579,(R u121 Z2528 121)⟩,⟨⟨Z472,Z3545,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1812,Z2660⟩,⟨⟨(R u70 Z664 70),Z3759,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),(R (R Z4142 u53 53) u112 112),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2025,Z2797⟩,⟨⟨Z854,Z3904,Z854,Z854⟩,Z1462,Z2333,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3112 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3928,Z896,Z896⟩,(R u32 Z1492 32),(R Z2376 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4001,Z1048,Z1048⟩,(R u1 Z1653 1),Z2579⟩,⟨⟨(R u44 Z542 44),Z3599,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1216,Z4073,Z1216,Z1216⟩,(R u6 Z1909 6),(R Z2696 u100 100)⟩,⟨⟨(R u71 Z714 71),Z3818,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1378,Z4162,Z1378,Z1378⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3945,Z931,Z931⟩,(R Z1529 u96 96),(R u107 Z2421 107)⟩,⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4017,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R Z2619 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1258 121),(R Z4104 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1949 70),(R Z2751 u125 125)⟩,⟨⟨Z761,Z3859,Z761,Z761⟩,Z1399,(R u44 Z2240 44),Z2856⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3258 u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3965,Z972,Z972⟩,Z1547,Z2488⟩,⟨⟨Z450,Z3501,Z450,Z450⟩,⟨(R u7 Z1126 7),(R Z4036 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u43 43),Z2648⟩,⟨⟨Z633,Z3725,Z633,Z633⟩,⟨Z1307,Z4121,Z1307,Z1307⟩,(R u71 Z1991 71),Z2783⟩,⟨⟨(R u65 Z828 65),Z3881,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1428,Z2311,Z2892⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3981,Z998,Z998⟩,(R Z1584 u96 96),Z2537⟩,⟨⟨Z480,Z3550,Z480,Z480⟩,⟨Z1167,(R Z4055 u112 112),Z1167,Z1167⟩,Z1853,Z2664⟩,⟨⟨(R u70 Z673 70),Z3764,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1348 u59 59),(R Z4146 u112 112),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2040,Z2803⟩,⟨⟨Z863,Z3908,Z863,Z863⟩,Z1471,Z2339,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3932,Z902,Z902⟩,(R u32 Z1497 32),(R Z2381 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,(R Z4005 u53 53),Z1057,Z1057⟩,(R u65 Z1670 65),(R Z2588 u122 122)⟩,⟨⟨Z556,Z3614,Z556,Z556⟩,⟨(R u57 Z1226 57),(R Z4078 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),Z2727⟩,⟨⟨(R u71 Z723 71),Z3826,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1382 32),Z4166,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u107 Z2214 107),Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z3949,Z939,Z939⟩,Z1534,(R u107 Z2427 107)⟩,⟨⟨(R u65 Z411 65),Z3441,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2626⟩,⟨⟨Z612,Z3654,Z612,Z612⟩,⟨Z1269,(R (R Z4108 u53 53) u100 100),Z1269,Z1269⟩,Z1958,Z2765⟩,⟨⟨(R u1 Z795 1),Z3863,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1409,(R u44 (R Z2247 u43 43) 44),Z2862⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3263 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z976,(R Z3969 u53 53),Z976,Z976⟩,Z1553,(R u57 Z2502 57)⟩,⟨⟨Z457,Z3510,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4041,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 Z1789 107),Z2652⟩,⟨⟨(R u6 Z642 6),Z3737,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1318 u122 122),Z4134,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1999 71),Z2787⟩,⟨⟨(R u65 Z835 65),Z3885,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1452,(R (R Z2325 u105 105) u125 125),Z2900⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3325,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3985,Z1003,Z1003⟩,(R u32 Z1590 32),Z2554⟩,⟨⟨(R u107 Z504 107),Z3568,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1176,Z4059,Z1176,Z1176⟩,Z1881,Z2674⟩,⟨⟨(R u70 Z679 70),Z3778,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1354,Z4150,Z1354,Z1354⟩,(R u57 Z2072 57),Z2811⟩,⟨⟨Z873,Z3912,Z873,Z873⟩,(R Z1479 u125 125),Z2345,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3181 u58 58) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z3936,Z913,Z913⟩,Z1512,Z2386⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1682 65),(R Z2593 u122 122)⟩,⟨⟨(R Z577 u108 108),Z3618,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1926,Z2736⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1387 32),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3233 u59 59) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z948,(R Z3955 u100 100),Z948,Z948⟩,(R u32 Z1538 32),Z2439⟩,⟨⟨Z427,Z3470,Z427,Z427⟩,⟨Z1105,(R Z4027 u53 53),Z1105,Z1105⟩,(R Z1741 u100 100),Z2636⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨(R Z1292 u58 58),(R Z4112 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1968 7),Z2770⟩,⟨⟨(R u1 Z804 1),Z3873,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1416,Z2289,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3301,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3973,Z981,Z981⟩,Z1573,(R u121 Z2519 121)⟩,⟨⟨Z466,Z3519,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1803,Z2656⟩,⟨⟨(R u6 Z650 6),Z3749,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1322,Z4138,Z1322,Z1322⟩,(R u71 Z2004 71),Z2792⟩,⟨⟨Z847,Z3900,Z847,Z847⟩,Z1456,Z2329,Z2907⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3333,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,(R Z3991 u100 100),Z1032,Z1032⟩,(R (R u32 Z1609 32) u64 64),(R Z2565 u58 58)⟩,⟨⟨(R u107 Z513 107),Z3575,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1190,Z4063,Z1190,Z1190⟩,Z1889,Z2680⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1370 u123 123),Z4154,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z2086 u43 43),Z2815⟩,⟨⟨Z880,Z3918,Z880,Z880⟩,(R u32 Z1483 32),Z2355,Z3096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
