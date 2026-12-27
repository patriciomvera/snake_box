import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2462287 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114833145) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 1117012018962432152)) (node (node (lf 647215) (lf 3391773) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 13422362641) (lf 129204361715875) (lf 129204361715875)) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 102266795671606) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 61030211084331)) (node (node (lf 1946378261) (lf 3391851) (lf 1946378261) (lf 1946378261)) (node (lf 136901614297269) (lf 16108011622) (lf 136901614297269) (lf 136901614297269)) (lf 12396576851988690042896) (lf 132507192090799))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 121510733455565)) (node (node (lf 663569) (lf 3522857) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 16643981329) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 13134568224772871192612)) (node (node (lf 6715326495144419672198) (lf 3260747) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 125356808634426) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 8117414157133615939732) (lf 3424627) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 1794195) (lf 9372026984762365821102))) (node (node (node (lf 1630343) (lf 3244301) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 13422362631) (lf 100617059360931) (lf 100617059360931)) (lf 4094107681) (lf 6376087583)) (node (node (lf 10403111059) (lf 3277107) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 128653061865496) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 1612349146651181094)) (node (node (lf 101715094446217) (lf 3424599) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 139651399532616) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 139104127639781)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 4094124085) (lf 990910679573102740) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3326229) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218145800) (lf 16643981319) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 83418980840616371656237060) (lf 3440955) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651750) (lf 16643981352) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 10404369013426501156891) (lf 3490145) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639543) (lf 138552827412566) (lf 8120639543) (lf 8120639543)) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 88521357631641) (lf 1187845) (lf 88521357631641) (lf 88521357631641)) (lf 95509714816837451367415836) (lf 14430036119) (lf 16980484285)))) (node (node (node (node (lf 9518817198302440767492) (lf 139654890193136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 14630821978) (lf 29139809902627) (lf 29139809902627)) (lf 8523341879) (lf 1558297154224209946)) (node (node (lf 1695889) (lf 3522847) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 14362001425) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 7181492323)) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579221) (lf 119858981978166) (lf 31339638579221) (lf 31339638579221)) (lf 58829979639883) (lf 13355938164705535475786)) (node (node (lf 4093878293) (lf 3195245) (lf 4093878293) (lf 4093878293)) (node (lf 136351858475188) (lf 16108044394) (lf 136351858475188) (lf 136351858475188)) (lf 941365585509941392) (lf 140203907735759))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 139103053766813)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 17046683665) (lf 11611234469) (lf 11611234469)) (lf 47834057990211) (lf 128108474179749)) (node (node (lf 1253401) (lf 3244369) (lf 1253401) (lf 1253401)) (node (lf 101167217803412) (lf 136351925076026) (lf 101167217803412) (lf 101167217803412)) (lf 1053962173398212802) (lf 59930565189677)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 22817710100) (lf 16175194345))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 14362001415) (lf 819750800901554310) (lf 819750800901554310)) (lf 1441185969646010400) (lf 8523604047)) (node (node (lf 15944596496403) (lf 3473717) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228243495) (lf 139648178307096) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 131407277777095)) (node (node (lf 7969822190145161576596) (lf 3359067) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465954168998) (lf 126458065109076) (lf 104465954168998) (lf 104465954168998)) (lf 15906611405) (lf 139104127639725)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 1540282755446259734) (lf 16712016057))) (node (node (node (lf 1679493) (lf 3277079) (lf 1679493) (lf 1679493)) (node (lf 58827026571307) (lf 17046683655) (lf 58827026571307) (lf 58827026571307)) (lf 1630403) (lf 140202699579551)) (node (node (lf 99516339658901) (lf 3309885) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719401) (lf 102266661453876) (lf 3288719401) (lf 3288719401)) (lf 128107668906183) (lf 136905372803301)) (node (node (lf 102814874558611) (lf 3391845) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 128657491050586) (lf 3825639465) (lf 3825639465)) (lf 16040730831) (lf 61030076833871)) (node (node (lf 1335331) (lf 10201636888) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 136903762043093) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 17047683312) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148511) (lf 122610379350171)) (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 7181459491)) (node (node (lf 84023517546408279781031942) (lf 3375433) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608782372) (lf 16107618358) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12175328519692063703115) (lf 131407546245323)) (node (node (lf 12684861595) (lf 3211631) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399027) (lf 16644964472) (lf 34638710399027) (lf 34638710399027)) (lf 1761493) (lf 131407411994799))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 327687) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196298398) (lf 995415378645057692)) (node (node (lf 3422724115) (lf 3457325) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 100065759117336) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 127558718357668)) (node (node (lf 10330428896601853558792) (lf 3375445) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638307680295) (lf 117661166649416) (lf 34638307680295) (lf 34638307680295)) (lf 7315497035) (lf 68726792429613)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 14564368581) (lf 16175145169))) (node (node (node (lf 237585) (lf 3293455) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 15301640199) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 52232909938719)) (node (node (lf 46732801122323) (lf 3408183) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 13422362664) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 130857454854342)) (node (node (lf 1269787) (lf 3539291) (lf 1269787) (lf 1269787)) (node (lf 104465886920854) (lf 138552693194836) (lf 104465886920854) (lf 104465886920854)) (lf 5436465223) (lf 139104396091597)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 1540282755446259734) (lf 2072701))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 327697) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715075) (lf 1144036915530023070)) (node (node (lf 6641530511650192507012) (lf 3375425) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131953275011216) (lf 119858847760436) (lf 131953275011216) (lf 131953275011216)) (lf 128107668906181) (lf 1117024664621465828)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119913) (lf 139652607492186) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 69826438291535)) (node (node (lf 6644080675) (lf 12080685108) (lf 6644080675) (lf 6644080675)) (lf 851282596235411612) (lf 136903762043033) (lf 1720444884026638398)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1966213) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 14967070923)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 15704342545) (lf 3288703013) (lf 3288703013)) (lf 8412670172895966150788) (lf 59930162274341)) (node (node (lf 118209782161559) (lf 3539273) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363464596172608667668) (lf 109963645616186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 130857723322570)) (node (node (lf 14832378013) (lf 3342703) (lf 14832378013) (lf 14832378013)) (node (lf 34638576115739) (lf 139654620758136) (lf 34638576115739) (lf 34638576115739)) (lf 1794263) (lf 140203773452463))) (node (node (node (lf 581639) (lf 3260681) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 12214255623) (lf 56628540203047) (lf 56628540203047)) (lf 4228358193) (lf 1826911)) (node (node (lf 10109040946669330530323) (lf 3244337) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 8707709976289488486564) (lf 117657945423896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393167559) (lf 61029808365639)) (node (node (lf 119307280507029) (lf 3490133) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835947558) (lf 128656283091016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432139) (lf 132507057873125)) (node (node (lf 86441664369572614550798358) (lf 3187075) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 14295802005) (lf 24831082546))) (node (node (node (lf 630813) (lf 3178773) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 15704342535) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033746499) (lf 69825364418591)) (node (node (lf 46732801187861) (lf 3522871) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 15301640232) (lf 16040452267) (lf 16040452267)) (lf 12101424440460528091144) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 3375457) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813337) (lf 126458199326806) (lf 31339772813337) (lf 31339772813337)) (lf 6375989323) (lf 9298240007368016167116)) (node (node (lf 2214830105) (lf 57349) (lf 2214830105) (lf 2214830105)) (lf 8389107757) (lf 122610110881991) (lf 208915598770236))) (node (node (node (lf 385031) (lf 3162395) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 12214255633) (lf 102815948431523) (lf 102815948431523)) (lf 55530505183301) (lf 23623090208)) (node (node (lf 1237015) (lf 3506497) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 16107601972) (lf 3557187603) (lf 3557187603)) (lf 8560226109437932765320) (lf 1117024664621449416)) (node (node (lf 981886983818403986) (lf 3457383) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 136354743648356) (lf 8120639513) (lf 8120639513)) (lf 1712209) (lf 13503584176538181550126)) (node (node (lf 3422904355) (lf 12483338298) (lf 3422904355) (lf 3422904355)) (lf 1135011022027194524) (lf 136903761928345) (lf 17114718399))))) (node (node (node (node (node (lf 286739) (lf 17114833137) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 1794139)) (node (node (lf 9961593105864873607174) (lf 3440925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 13422960712) (lf 129205167055019) (lf 129205167055019)) (lf 117111478853827) (lf 7181475939)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 109963377180726) (lf 3959840787) (lf 3959840787)) (lf 50033081294923) (lf 59930565173323)) (node (node (lf 4093878299) (lf 3441003) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (lf 114912858317001) (lf 140203907735783))) (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 810742502000967812) (lf 17046683653) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551866551) (lf 139103053766869)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 16644186232) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 1603340847750348836)) (node (node (lf 7895918115861830975622) (lf 3342667) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163456660) (lf 126456320278586) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 1941613)) (node (node (lf 1302559) (lf 3473779) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 981902380739608722) (lf 9372026984762097385646))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 13422878792) (lf 127005338427555) (lf 127005338427555)) (lf 4094042145) (lf 6376054863)) (node (node (lf 1237139) (lf 3375413) (lf 1237139) (lf 1237139)) (node (lf 7449485359) (lf 16107372568) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 1612345298024710182)) (node (node (lf 119309428007061) (lf 3473751) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091735) (lf 117661971955796) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 130307900350669)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 4094124077) (lf 1761367) (lf 25233924152))) (node (node (node (lf 1679505) (lf 3162391) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218129416) (lf 16644104312) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 16912449576) (lf 1450033) (lf 1450033)) (lf 119310502125765) (lf 136905372803303)) (node (node (lf 10404369013426501148690) (lf 3514795) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 31339772715033) (lf 139652339056726) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 88521290514576) (lf 1089553) (lf 88521290514576) (lf 88521290514576)) (lf 103916399665325) (lf 122609976533143) (lf 16980353213)))) (node (node (node (node (lf 1204357) (lf 139654890193136) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 15301640197) (lf 55528088969251) (lf 55528088969251)) (lf 8523341871) (lf 190221619118106)) (node (node (lf 1302663) (lf 3359011) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 14362484822) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 6913024067)) (node (node (lf 84022336846697872777953286) (lf 3211591) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834789) (lf 125356540198966) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 13355938164705535475754)) (node (node (lf 10478020867438799962132) (lf 3244397) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 136351858475160) (lf 136355146301546) (lf 136351858475160) (lf 136351858475160)) (lf 1080978823360118928) (lf 140203907735727))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 1187975) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 139103053717709)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 17046839422) (lf 12684992683) (lf 12684992683)) (lf 56630151012419) (lf 130307497435301)) (node (node (lf 18143619768341) (lf 3260753) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366241058964) (lf 138550948364346) (lf 103366241058964) (lf 103366241058964)) (lf 1679437) (lf 68726792478797)) (node (node (lf 6375612447) (lf 3375481) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 186922681532436) (lf 16175194321))) (node (node (node (lf 684626317392527492) (lf 3211535) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 14362402902) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1441185969645944864) (lf 8523603999)) (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 12080021544) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 131407277777063)) (node (node (lf 7969822186296669536392) (lf 3391835) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954168982) (lf 128657088397396) (lf 104465954168982) (lf 104465954168982)) (lf 8707854109071898132676) (lf 139104396091621)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 188022797295638) (lf 16711884985))) (node (node (node (lf 1417373) (lf 3326231) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 17046757502) (lf 58827831877675) (lf 58827831877675)) (lf 1663171) (lf 1144036915530088654)) (node (node (lf 117108525703317) (lf 3277119) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703017) (lf 109963242962996) (lf 3288703017) (lf 3288703017)) (lf 128106595147913) (lf 132506789388489)) (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825639449) (lf 16107913306) (lf 3825639449) (lf 3825639449)) (lf 13893198023) (lf 61030076833839)) (node (node (lf 2617548835) (lf 327685) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 119311441764505) (lf 210015244632158)))) (node (node (node (node (lf 1335431) (lf 16913465584) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 15704342533) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705591) (lf 14832853195)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 7822338331541218279556) (lf 1876069)) (node (node (lf 100615582834835) (lf 3408201) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608782356) (lf 136351656640566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 14832345243) (lf 3244399) (lf 14832345243) (lf 14832345243)) (node (lf 34638710399019) (lf 16913399932) (lf 34638710399019) (lf 34638710399019)) (lf 1794261) (lf 140203773485263))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 1105960) (lf 56628540153895) (lf 56628540153895)) (lf 1144019321196232862) (lf 1135028616763703452)) (node (node (lf 1812127763) (lf 3522861) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 129757741613220)) (node (node (lf 10330428900450345598984) (lf 3391829) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 34638307680279) (lf 119860189937736) (lf 34638307680279) (lf 34638307680279)) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 4228112407) (lf 3473785) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 14564368533) (lf 16175145137))) (node (node (node (lf 368657) (lf 3326223) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 15301927012) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 29139004497941) (lf 3424567) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 14227767336) (lf 16040468655) (lf 16040468655)) (lf 44535120453641) (lf 130857454854310)) (node (node (lf 50029725442067) (lf 3277151) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 139104396091565)) (node (node (lf 2214846489) (lf 3473791) (lf 2214846489) (lf 2214846489)) (lf 4094074925) (lf 14967054551) (lf 25502392428))) (node (node (node (lf 253969) (lf 3473689) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 1187880) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412128323) (lf 1144036915261587614)) (node (node (lf 7822122132367603810436) (lf 3408193) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (lf 128106595131529) (lf 1080992019110461640)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119897) (lf 126459138850916) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 69826438291503)) (node (node (lf 2886000675) (lf 12214255621) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913260) (lf 136903762026697) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 16643981317) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672799) (lf 14967070875)) (node (node (lf 139273) (lf 3424553) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 15704662122) (lf 4094042157) (lf 4094042157)) (lf 8412670172896167501956) (lf 1603340847750594628)) (node (node (lf 100615985488019) (lf 3162443) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 116560715481146) (lf 103916265447589) (lf 103916265447589)) (lf 129207314784459) (lf 130857723322538)) (node (node (lf 12684861589) (lf 3482023) (lf 12684861589) (lf 12684861589)) (node (lf 34638576050203) (lf 139654889193596) (lf 34638576050203) (lf 34638576050203)) (lf 1761475) (lf 9372026984762366017742))) (node (node (node (lf 1122439) (lf 3326217) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 12214919222) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228358177) (lf 6376087639)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 119856968712216) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 61029808365607)) (node (node (lf 119307817394327) (lf 3539285) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579666835947542) (lf 16107765832) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13758980293) (lf 139104396091627)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 121510599237829) (lf 2039929))) (node (node (node (lf 630829) (lf 3195157) (lf 630829) (lf 630829)) (node (lf 10920724719606218145828) (lf 15704580202) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6644359235) (lf 105785658223678075989245982)) (node (node (lf 83417800140907063963435012) (lf 3326265) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 15435874344) (lf 12819226791) (lf 12819226791)) (lf 1477220814650114056) (lf 130857387475110)) (node (node (lf 50031738707987) (lf 3408225) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 128657222615126) (lf 66524279136309) (lf 66524279136309)) (lf 7449731147) (lf 9298240007368016167084)) (node (node (lf 2214830105) (lf 1105925) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 122610110881943) (lf 208915598770236))) (node (node (node (lf 647175) (lf 3195163) (lf 647175) (lf 647175)) (node (lf 129204227498147) (lf 12215001142) (lf 129204227498147) (lf 129204227498147)) (lf 55531042054213) (lf 193520355377184)) (node (node (lf 30238247673875) (lf 3522881) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 981886983952621714) (lf 3506535) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279021593) (lf 138553766936676) (lf 66524279021593) (lf 66524279021593)) (lf 5436465229) (lf 132507192090855)) (node (node (lf 6644129827) (lf 13422362629) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 1117012018962530504) (lf 17114587327))))) (node (node (node (node (node (lf 548883) (lf 17114800369) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 14362386518) (lf 93469629776035) (lf 93469629776035)) (lf 4228309039) (lf 190221820584010)) (node (node (lf 1302673) (lf 3490077) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 6778806339)) (node (node (lf 47830836371475) (lf 3227973) (lf 47830836371475) (lf 47830836371475)) (node (lf 92484965266054652776169490) (lf 116560447045686) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829979623499) (lf 61030076801099)) (node (node (lf 2214830101) (lf 3457387) (lf 2214830101) (lf 2214830101)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595529) (lf 132507192058063))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 1026915284114751620) (lf 17046741118) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551866543) (lf 121510733455517)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 16912449553) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630151028807) (lf 130307766132933)) (node (node (lf 7896026202252887867526) (lf 3178833) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366442524836) (lf 128655343566906) (lf 103366442524836) (lf 103366442524836)) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 2214846491) (lf 3506547) (lf 2214846491) (lf 2214846491)) (lf 11584834534455803985946) (lf 1744981) (lf 16175194349))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 14227767303) (lf 127005875298467) (lf 127005875298467)) (lf 11806195463340117327904) (lf 8523604055)) (node (node (lf 1269907) (lf 3391797) (lf 1269907) (lf 1269907)) (node (lf 3154468903) (lf 136349643374616) (lf 3154468903) (lf 3154468903)) (lf 7896134315035445444742) (lf 1612349146650951718)) (node (node (lf 6789122479188201341064) (lf 3490135) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (lf 14832738501) (lf 130307900350637)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 4094124061) (lf 52232641372183) (lf 25233924152))) (node (node (node (lf 1286277) (lf 3211543) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 16912449543) (lf 1400875) (lf 1400875)) (lf 1614019) (lf 140202699612319)) (node (node (lf 99516339626131) (lf 3178813) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941189365801) (lf 17046683688) (lf 26941189365801) (lf 26941189365801)) (lf 128106595147973) (lf 132506789404873)) (node (node (lf 102815008792731) (lf 3539297) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136297) (lf 125358956118106) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 1957999)) (node (node (lf 88521290481808) (lf 1187973) (lf 88521290481808) (lf 88521290481808)) (lf 103916399665309) (lf 999917878962077846) (lf 139104060407996)))) (node (node (node (node (lf 1335429) (lf 17047716088) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 8523341855) (lf 1558297154224209946)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 14630469649) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840344261) (lf 6913024035)) (node (node (lf 84023517438318590189256710) (lf 3227975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834773) (lf 126456051843126) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 13355929156955920744490)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (node (lf 136351858458776) (lf 138554169589866) (lf 136351858458776) (lf 136351858458776)) (lf 1080978823360086160) (lf 140203773485287))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 10200743943) (lf 56627600613411) (lf 56627600613411)) (lf 860289795624386718) (lf 139103053717661)) (node (node (lf 1543675923) (lf 3391789) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 10200875032) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 129757943210180)) (node (node (lf 84626873552489231146975240) (lf 3293521) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 846777897163456660) (lf 139650460008506) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 68726792478765)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 186922681532436) (lf 16175177961))) (node (node (node (lf 7379382255801213173892) (lf 3244303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981061849222) (lf 14630469639) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1441185969377509408) (lf 52232909938767)) (node (node (lf 46730922074131) (lf 3522869) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 12214255656) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 3440987) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101167352037526) (lf 16107864148) (lf 101167352037526) (lf 101167352037526)) (lf 1695823) (lf 132507057823949)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 188022327394326) (lf 136904835801273))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 10200743953) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 1004422578034032798)) (node (node (lf 117110136316053) (lf 3309887) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 116560312827956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311039013061) (lf 136904835899593)) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 136354072559706) (lf 8120639541) (lf 8120639541)) (lf 14966972619) (lf 69826438324303)) (node (node (lf 2885984291) (lf 1089576) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 136903762043081) (lf 210015244632126)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 15704563818) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 14832853147)) (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 15435874321) (lf 4094009387) (lf 4094009387)) (lf 8412634141899923931268) (lf 59930162520133)) (node (node (lf 100615985504407) (lf 3424585) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363446580124630417428) (lf 138550679928886) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509478091) (lf 130307900137643)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (node (lf 33539064487963) (lf 17047617662) (lf 33539064487963) (lf 33539064487963)) (lf 1745091) (lf 140203773485231))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 12080021511) (lf 56628003266595) (lf 56628003266595)) (lf 1144019320927797406) (lf 1135028616763637916)) (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 109961363914776) (lf 15906218149) (lf 15906218149)) (lf 118210990497987) (lf 1062977070777794724)) (node (node (lf 10330428900450345582600) (lf 3424597) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 30239992635415) (lf 125357748158536) (lf 30239992635415) (lf 30239992635415)) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 6375596055) (lf 3506553) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 14832804037) (lf 8892402629997261095088))) (node (node (node (lf 630801) (lf 3424531) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 15435874311) (lf 31339370061861) (lf 31339370061861)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 46731190542357) (lf 3473719) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 14362001448) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655861) (lf 119861129461846) (lf 3825655861) (lf 3825655861)) (lf 7449747535) (lf 139104127590605)) (node (node (lf 2214846489) (lf 3506559) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 14564384967) (lf 208915598770236))) (node (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 10994736881380318609451) (lf 12080021521) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042021443) (lf 6376005665)) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769540) (lf 1117020816129425608)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 128658162139236) (lf 3825541145) (lf 3825541145)) (lf 16040845519) (lf 13503516619794991923246)) (node (node (lf 3422871587) (lf 12214902838) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913244) (lf 119311307448473) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 16644087928) (lf 125905692565667) (lf 125905692565667)) (lf 96114251522628260181950494) (lf 14698504347)) (node (node (lf 270353) (lf 3457321) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 1966097) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 1603340847750594596)) (node (node (lf 118209782145171) (lf 3195211) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 117660227125306) (lf 103916265447573) (lf 103916265447573)) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 3359091) (lf 14832345237) (lf 14832345237)) (lf 32439015923739) (lf 1761427) (lf 9372026984762366017710))) (node (node (node (lf 1237127) (lf 3178765) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 12482723847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228325409) (lf 6376087631)) (node (node (lf 10403094675) (lf 3195187) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 125354526933016) (lf 3288719403) (lf 3288719403)) (lf 127008023060679) (lf 61029808136231)) (node (node (lf 101715094462601) (lf 3359063) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437233557518980268054) (lf 136352864600136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832738507) (lf 132507057873101)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 121510599237781) (lf 3080313))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920688686960707141640) (lf 1966087) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644392003) (lf 122610245099727)) (node (node (lf 83418980732527781374738436) (lf 3359035) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 15704342568) (lf 16040452263) (lf 16040452263)) (lf 1477224663142154248) (lf 132506789404901)) (node (node (lf 10404224882845128286226) (lf 3440993) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655849) (lf 16107880534) (lf 3825655849) (lf 3825655849)) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 270365) (lf 1089543) (lf 270365) (lf 270365)) (lf 68723570810925) (lf 14967038151) (lf 208915598770236))) (node (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 193520355377184)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405347) (lf 138550545711156) (lf 3691405347) (lf 3691405347)) (lf 8560262142083443769480) (lf 61030211084387)) (node (node (lf 1286173) (lf 3539303) (lf 1286173) (lf 1286173)) (node (lf 94300641405253634983526424) (lf 139653278580836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 5436465225) (lf 140203907735787)) (node (node (lf 87650737709102135901454371) (lf 13422862408) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341815) (lf 977398781112287384) (lf 140203773386943))))) (node (node (node (node (node (lf 548899) (lf 16980582641) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 14630469637) (lf 1351717) (lf 1351717)) (lf 4228309023) (lf 190221820583962)) (node (node (lf 1433745) (lf 3522845) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 6778806307)) (node (node (lf 47832446984211) (lf 3342661) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 58829174300739) (lf 61030076801067)) (node (node (lf 4093911069) (lf 3178861) (lf 4093911069) (lf 4093911069)) (node (lf 101717040857240) (lf 139653412798566) (lf 101717040857240) (lf 101717040857240)) (lf 132505178579145) (lf 132507192058031))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 1026919682631049348) (lf 1187847) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551866527) (lf 139103053766861)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 16912621692) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 130307766132901)) (node (node (lf 7896026205551422750854) (lf 3211601) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366442524820) (lf 16107651130) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173263995074) (lf 59930565189709)) (node (node (lf 2214846487) (lf 3539315) (lf 2214846487) (lf 2214846487)) (lf 11584825526706189451290) (lf 22817710148) (lf 132507192107217))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 14228185172) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969646010416) (lf 6376054815)) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 138548666662936) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 13208364209366475784230)) (node (node (lf 7969714099905612644488) (lf 3539287) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 139104127639757)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 8389107771) (lf 188022797295686) (lf 16712016089))) (node (node (node (lf 1417349) (lf 3227927) (lf 1417349) (lf 1417349)) (node (lf 32438747504683) (lf 16912539772) (lf 32438747504683) (lf 32438747504683)) (lf 13624729795) (lf 140202699579599)) (node (node (lf 117110136283283) (lf 3277117) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719405) (lf 100067638165556) (lf 3288719405) (lf 3288719405)) (lf 119311039013063) (lf 136904835915977)) (node (node (lf 120407194837147) (lf 3375461) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136281) (lf 126458467762266) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 69826438324327)) (node (node (lf 88521156264080) (lf 10200743941) (lf 88521156264080) (lf 88521156264080)) (lf 139100906021045) (lf 119311441764553) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 17047716080) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148527) (lf 122610379350219)) (node (node (lf 1695879) (lf 3227941) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 125908377215173) (lf 7181459523)) (node (node (lf 84023517546408279848181766) (lf 3342663) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 29140480991253) (lf 128655075131446) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 13355938164155175485482)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 139653681234026) (lf 1531963) (lf 1531963)) (lf 1080978823225868432) (lf 131407411994831))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 10201653272) (lf 30239724216359) (lf 30239724216359)) (lf 1144019321196298414) (lf 1135028616763703500)) (node (node (lf 1812111379) (lf 3440941) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 129757943210148)) (node (node (lf 10330428900450345598996) (lf 3342673) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 68726792429645)) (node (node (lf 4228112411) (lf 3424633) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 186922681532436) (lf 16175177937))) (node (node (node (lf 900799099506311300) (lf 3260687) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 14630838362) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1441184869865881632) (lf 69825364451415)) (node (node (lf 46731190509587) (lf 3359031) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 12482723880) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 7969822190145161560200) (lf 3490139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855785096552431766) (lf 136353669906516) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465227) (lf 132507057823917)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 1540282755446259734) (lf 136904768684216))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 10201735192) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 1144036915530088606)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318457409680) (lf 117659824472116) (lf 97318457409680) (lf 97318457409680)) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 120407194820755) (lf 3506533) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638497305) (lf 138553095848026) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 69826438324271)) (node (node (lf 3422855203) (lf 12080021509) (lf 3422855203) (lf 3422855203)) (lf 139100905971869) (lf 119311441666201) (lf 210015244501054)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1966085) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 3375401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 15436226662) (lf 7315234859) (lf 7315234859)) (lf 8412670170696942895236) (lf 55531981545509)) (node (node (lf 118208171548823) (lf 3457353) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464594523139899412) (lf 139650191573046) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410282221763) (lf 131407411765419)) (node (node (lf 12684894365) (lf 3309935) (lf 12684894365) (lf 12684894365)) (node (lf 34638576115755) (lf 138555109113976) (lf 34638576115755) (lf 34638576115755)) (lf 1745043) (lf 140203773452495))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 12080701492) (lf 56628540137507) (lf 56628540137507)) (lf 4228358201) (lf 1135028616360984732)) (node (node (lf 3422773267) (lf 3211569) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 116558433779736) (lf 15906349229) (lf 15906349229)) (lf 127007083520195) (lf 1892455)) (node (node (lf 101715094462613) (lf 3473749) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (lf 7315497029) (lf 13429788191944442740780)) (node (node (lf 6375858207) (lf 3539321) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 14832803989) (lf 811059))) (node (node (node (lf 368669) (lf 3522835) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 15436144742) (lf 26940786647049) (lf 26940786647049)) (lf 6644342851) (lf 69825364418639)) (node (node (lf 46732801155093) (lf 3506487) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 14630469672) (lf 12819226795) (lf 12819226795)) (lf 1477224663142154308) (lf 127558852591782)) (node (node (lf 50029859659795) (lf 3342687) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339772813353) (lf 125358687682646) (lf 31339772813353) (lf 31339772813353)) (lf 5302214727) (lf 139104127590573)) (node (node (lf 270367) (lf 3539327) (lf 270367) (lf 270367)) (lf 8389107765) (lf 14564384919) (lf 25502392380))) (node (node (node (lf 647185) (lf 3522841) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 12080783412) (lf 129204361732267) (lf 129204361732267)) (lf 46734412161093) (lf 23623090256)) (node (node (lf 7822230220957683957892) (lf 3473729) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 128654940913716) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 1117024664621465800)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639529) (lf 16107995236) (lf 8120639529) (lf 8120639529)) (lf 8781650092566125297862) (lf 13503584176538449985582)) (node (node (lf 6644097059) (lf 12482723845) (lf 6644097059) (lf 6644097059)) (lf 1135011022429847708) (lf 136903762026649) (lf 17114718431)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 16912449541) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 401425) (lf 3506473) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 1966225) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 1603336999258325028)) (node (node (lf 118209782210711) (lf 3244363) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 119859250413626) (lf 101716973625493) (lf 101716973625493)) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 14832607389) (lf 3391859) (lf 14832607389) (lf 14832607389)) (lf 94902964506261946789871642) (lf 1794243) (lf 8855513644349823500462))) (node (node (node (lf 1368199) (lf 3195149) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 12483354682) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228259873) (lf 8523604059)) (node (node (lf 1220755) (lf 3227955) (lf 1220755) (lf 1220755)) (node (lf 3288719399) (lf 126454038577176) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 1612349146651181126)) (node (node (lf 119309428007063) (lf 3408215) (lf 119309428007063) (lf 119309428007063)) (node (lf 11437260579666835849238) (lf 138551887888456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480331) (lf 132507057873069)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 121510330671253) (lf 25233924152))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 10920724715757726105608) (lf 1966215) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11880144576919061954627) (lf 140202699612375)) (node (node (lf 83418980840616371454885892) (lf 3391803) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 1966120) (lf 16040583343) (lf 16040583343)) (lf 1477224663142137864) (lf 136904835916005)) (node (node (lf 10404368998033204142098) (lf 3473761) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825655833) (lf 136353804124246) (lf 3825655833) (lf 3825655833)) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 270361) (lf 1106053) (lf 270361) (lf 270361)) (lf 68723570810909) (lf 14967038103) (lf 16980484317))) (node (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 97926090784102505085681668) (lf 23622975520)) (node (node (lf 30238650343447) (lf 3490115) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 139650057355316) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443753096) (lf 61030211084363)) (node (node (lf 2214830107) (lf 3359083) (lf 2214830107) (lf 2214830107)) (node (lf 101717107974297) (lf 128658296356966) (lf 101717107974297) (lf 101717107974297)) (lf 5436448841) (lf 132507192090831)) (node (node (lf 11208532131) (lf 14227767301) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 1117012018962530456) (lf 140203706269886))))))
set_option maxRecDepth 524288 in
private def p2462287 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26b2654cd23183221cc4f380f91a3a27cc1a583fb0f8226b44d78827105224cc47a8c7713fe03b40a4832703a232a2690c9ff18cf319c63b4d1d98321f044d58831139627ac4298a0f1a3a348450b4d258c7219e2691cc1910e6279c4f5837f13e6285c42987c1141e26ac41889cb1a3a34863b287831446347e20487ec9a3b31c411486d29a3708a41a64d03906224f42e34c199832340c1b489ea9a331f4c68acc4b1379342e2f887ce9a0727bc60c8a1b06a6340c07c8d0b13e6324468a8a169a2f1bb43738cf89a2b1f1c43989e701f227844ed801f0dde013c0a6814b032a06fc0f14d0b86ba27aa681c87313ce1f3c2f88d0b140533c63228d109833286c60c89ef1a06287c1eb8025004633c2689c3d70fad344620487ee9a1f129c686c64519ae342661685c69a0f26c44a04d0597be171a652c9cd127930666838ca51a1603e468487e70f8e21cc4f3838501f227844ed801f19ae272c418893112ce31dc68289ff101e03b460c814b0b8213cc0274d0b9a0e21cc4f3838501f234243e785f713fe31dc5ec8cd69a130fec2048c9113e532966528d079446201450b4ca5940621cc4f383850be21f3c07c8ca513e630941148d031a0d32966818ca49a0f1f9c012802113d6097c44c882712d2203c682c6e30dd233e66828a0e994b1f9c4f5880f004a008465286e30dd2097c5078cf9141534166738a0a91d7213c4ca88ea99f71a24662c4a70d7d3186012802305e6318265ac7390d5d21ce4398cb5143532f62a98cbc90a708cc6384825810620944294873998a21ca666c3cd074521ce67d810301f221ca64ac63b0c0d21ce0ef8021004604d4439882b113a27cc64a89ef199a0f5c50f8d03900e285a64ac025004230941148c9499f7331467d4cc9999216ba680c9331382256a67ec7710fd533ee67d8cfd13fd33fe1c087ce99fb009c011802103be04d44378c31904e30c267dc591140533e666a8ce699ef1d3403848a1905e228244dc9b1113533d6625896699e7073416d843299e30c64677cce30fad33b6661831899d7316c60e4ce98e461f52673c027004a30fa672c48f0d5932de3a88cb699c72e944634ce1974a24d266fc6810d7d337634086c299b731dc4ff4cd988460eda66bc6450fdd335665c8898996b077c65a4cd3897a1b4265ac3790046008465a4cd18fd6333e6258958999b00940118021026a0c6465d886e99970b6c04b4cc9926a19fc663c82912b933161ba89ea97b32f644e54cc3997623ca660c229184932fe324867d197b15543f54cbb9382231265cc9c112d132de3a98070996b1f0409a8cb3936a32c64b18874995f1d9c3634cad919e27344784cab905226ba43cc9b910f132a61df8448994f26bc4d888f4994b1b8c507823313d5328e3f785610fd9212e041815f109621ee4dd887a99431f0464fcc4d0fdd32762e3855f0fd5326e4188c9993961fba64bc3e7076d325612f89ea99271a244d98bf30d8132461c0834a991f0f1c3eb4c8d9192097c645c82b113932263dc88c3139a2672643c75700e1321641889cb0fd5320e3eb8c81935a31fe4e089be98fb209c4df87d698f7312c4614c798bd21f3a5ffc25f17fe272a63bc027004616aa63ac82712e931ce31f87ee98e300940108c35986a097a61ecc3d113931be3f78a2298d731ac4674c6d984e0c42635c83118d326ac3e048cd905e2332633c933104e31964d687c098c731343e04c618f86317e4d689c1118a0c5262ec82d1271316e2d5896d92da266c49b4c59862a315e49c8c5592c6232a629c9c1126531465f488c8989f1fb4626c9ab189727344e54c458d023112624c6bf188f25cc4d54c45804e009434f8c4397f61f0a620c4a50d7d30fe340869e987b266c4d948939352224a46ec83111b930ee17a8c39804a008c18a4c35986a227261bc48f09fd30d64158c3393661f12618c9330b5530be25785c70ac21afa616c94113622742486c9a9121930ae25384da8c9b193425785c69853127435f4c278f862fe65fc88c4984b0e041a64c23897a1b9c36b4c2190fe22a64ca88a8983f0bd41e6831092e727344b94c1d88f61a7a60dc6810d39306607683850fc60c9a60bc2bd04e1305622a852f0a1a120448d89b91201304e35886af0a8e1d3c0384c118d621abc2a38492980b15cc6024c0f8f3215cc04b4c0d850a1c82605c77b0e41302634187250e11301e4de897f939a25fa602c2df012d300e341870e980309fc1de4bff939a225a5fec46d0b4d2fee4b48bf9938226b25fbc109020e2eb25fac8d517e7266c4bc4bf1818e16a25f7c2070d652fb621386690ffd2fae24e857697d320ac4b64be782060cea5f2c47b0b4d2f8e119833897c3172c2d48bdf97b224f25eec81900112f6e41389330b512f66418893097af088c3594bc1801208545e04bd58c4e01c25e9c3eb17652f4638d8721056e14fc0384bcf84522f3610382049797212c41fc05d103620fa5e4c81701a22f1e40a8008978b148438f4bc380122f0602e8815137220f25dfc7c306722ef64d58bbb939a233a5dbcbb710912ee649e883113561ef25dbc9b912492ed624e85c697671d243a380709763104c3f64baf87ae1f525d6c23704722eae0048083103226ec4254ba99096020a5d3c7d3174b20a44e14ba388c61c625d0c3610f812e7e1b0837715992e761b0836d15cd) (ReplayFast.packedGroup 6 0x37766628a969bb71a0c6ecc89d0d39375e3e28bfb0d39375612286da9ba7091436b4dd18d061a726e7c40318e537364018aaa9b97100c6e4c1df0891371e61383189b8b0de43e14dbd93ae23ee224882f905e23ea6ddc9cb106236be4b3869c9b471d9c35f4da1938620a44b5869c9ad319143f544459b4616a20a1ca9b040e050c413886f11e635a45518daf14e6084c53b8da106520c9406383bf07ce36ec5538a8b0e4a36f45378375126603e40818a7b06960fec0ef84449b7b17dc2fc8a87150611ec2d58da399c21f6a6d0c683040e29cc1098a7700c2017c53f8db7018e368c53785f70bf204e45438a8308f616ac4988831133a369c53d8325069636841fb4da394e636dc0638dbb1516081c043808500c2017c1ba893301f2040c1928a7b07ee368c1a5444586ea04d412b84449b7717b42f88a8314de077c0228375026936de10383289b5f35a43e58aa29b570bec19d4da98fb62e965d2896a9b270e041924d698286209c6af482d894e1b0a40bc7670d81050e54d899f137e29cc6d58aa3105a205c0a18a6f042629dc1df83530f8626bc41488f51b862a9c1f38a7f03be11242018d7b1555050e1df821314ee1a0c6e28207028525a6076832a902f29cc1098a77040e0cac2d988169267077c097482d94e6084c53b8207105a0c9243ac103107b0ff419d482d840e29cc1098a77102e20b45378dab1b762a8a416c0ed0651205e6d5881714e6084c53b89bf133e24cc54d8683150e170c10385ff0b4e16a434c80c706520cac0a183bf1b25050e0a1837f065636a453d481792d224cc54d86831516205c2f58dbd150e1a642d34817937e2a6c40b8aa7103f1c943e94817840e29cc1098dab151636bc40f805f13ca205c05f80f2902f2a6c4b48dab154629cc103821304222a2c6d7881f150e36e4537835314ee289c4f080991ad226bc4da8829105a23d443a832b077e36dc1f3838b019a035453f81df065e0174224844f107a100412b88170266218c088481f94de2a2c5398aa30bce2a0c6b489af136a20a441688f512ba21d440f838a9b8b2a9c6e1c7250fa9207e022835314ee289c04c832f03be04d409980c7015a0cac1df8449089e06cc174811110ce207c42680830afa19fa6e0c2330d8536f62f785eb1506358c5434daf94e6084c53b8933040e36f453785ef0bd62a0c543847b1b5d36fe3e18bbd067536f65398dab1b7a2a8a6dbc3bf1b6d36f61098a77040e0c946ddc3bf1b5a36da6dcc6830e4e11f434d4db786f6077c3e289af136a20a441688f510ea113c6dac257026936ae4b48a9b0d0636ac6da48cf919e27344364db58d361c946d9caa71b63201c54f4daf8b5636b606383289b571a64539821314ee26fc1038a9f0f960c941df88071b2536a61f38a7f1b4f0bec3dc4da5877e0c926d0c087010a36826d1c8010865368640083e70865367e3b286d09b3b102419f4d9b87f60d4240cc9bb10312f760ef844e9037206c23a8bdc9b3307745e5cbcb0105365e14f8d958532111a6c9c7d5154d364608185cc9b1f0a7c14c844e9b1b0bcc19d4d8b8e1e1c2c298850c9b131c945d74d878ece347a6c2c1d7080e11326c1c0d70b5536061e084489aff1d9411486c09afb0db417a83c1062135ee4018a9e9af320f402e4d7787ae0db46b94d75927e17326b9c7d71ae332043e04d6f974e26ba6b6c9ad1ad7209c4df8d129ad30d4c3e04d6781ae16a26b2c37b14e5358e23d869a9ac3227434d4d5f935a1ef26aec3730f81356e62d869a978f205c5e34d59894e171a6aacd551369355e4e38d5598ba16a26a9c0d70625354623d869b12da169a6a7c0830eea21444aa89969a9b26743dc4d4b84d609bc303860502aa056c28585051785246e4dc891a87eb118c29d849887e70fd403583f29a9307fc1a283289a8f1a043418b830ef62e2a6a2c7d7137a20c44e58bb09a87150c2a086ac9a831e1c12186d290a7130c4294d3f8a8a124a69ec545093134ee1b78d39808a04d269bcb630bd22d4a69ac63f16d92f563148bd49a4312ec3684ca98dca1b4a638c36d0f8122765fd87bc9057306444e882a98df2744633ccab0f7930ae4cd8916918b313c3de489d86ee27aa415cc1910563482429c7850da120ae60c885313de009401189eb0b22280c3e089ad142e209c462831907ae287c4018a230c8a306407c8025004600843df89ab135a26cc41888271056272c462889d062a30ec12f82f313ee08a44f9835107f6108c63749fb8e461ab2429cca9183221cc4f380270042214c3e289ad1366209c4158933122e319c63b89ff0bea27ec61584db141e127450b87a913d631c411486da98cf319c429cc1910a63482699c2450699214e6548c1910e6279c07c80ed0b22280c3df89af10522574429814903a2164c5038d318c7619e2429cc190f7e26cc415891710e6279c013802106fe27cc4f5885318e2285c50782290f521b944fd84db1a47127436d4ca99952348c60c887313ce276c00f8c670f8226ac4d689b31062209c41589cb1266245c63b89ff01da17d44fd8a171856283c69889f30b2e1654194801d19e207fc51187830da534c660c80f9069a08a463889ea9a5f0ff411483389a5b104c66b4d2b94261c945054c2b804e00846154c6790e6279c50185eb18ce27fa694c2c30899319e6338c189a4f30c44d64d1d98a6)) (q (ReplayFast.packedGroup 6 0x1744aa88449f23193c2e34f8f85e6040c1ac833d1c36173a7c6cc7f127d3e2e3408b4691d723ac041481990320022482c9a912093e2616082bf06713e1e14183b49f0b0efc1da4f83924e240e4dd89029f0302f40c780f69eff080c1da4f7d8eca3dee24e86d0937f1c8c4df4f7982062ada7bbcc2d1bed3dd668a87d4937f27044df87d49ee70aa41da4f718eca1ffa7b7c6451c8d3db611b868d0d813dae31f8f698ece1faa5dbc581176e020a7b3c28507693d9632f87fe9ec721b4099497993361d944bc86c49ec312343564f5f877a0ed40c88bd099ef1d0438d475b8e9e33da3acc75900de1d6a484c9b912113d7634e86a30d0a11fa4bbc9b112ee1b027adc2fb08260e8a7acc24506a13d5e036806b0eb910c625d86d6885f10c4048842e9eab129c7a9c7bd1bf6173a7a8c9c312ba3bac3eb4f4f883619643f74f4d8f6e3b8c3f64ee59dca25da7a5c4c50aca15cc3da4f49884230127a3c2d905113d16316862b00e13d0e321867d0aa2171a7a0c06d00de0fc279fc1bf06953cf60e684329e771efc62386c29e730ca4192819b01e53cde1e38b249823304401786b09e6b1a046a84f3386ba3cc617d8f2f87fa0ce24cfc99f0f71332e01f8cca9e5b1ba435a4f2b85ea0bcc5804f2584263c9464c4f2994c6025a793c61f08d6149270cc6810d062dfa6d3cda71c3237da424c9b910913c9662883109e47118c2924f2196da17cc5994f1f8f7238642e34f1d8dca2a7a78dc7df0c261c6278cc0830216213c4ca88689e2f0fec3ff4f1585ea0c42789c5a712da1a7a788c0f90b993c3e21183509e1b03e40a28a6e9e170bcc5f344838dde120a784c80515553c1e6f1869a9d2302a4051849d094e3a42782c3bf0fb526be2f989ae926b26c449a85a69e0733842d34f01936224d277fc47b1dfb169c5d3cba7126925ae4d8896a9df7267477cc599151521c64d888709dc73b8c4e94ef7870e1f3a77ac2f31a260d547734ef381ae3bc66ab8d129ddf26c449a85a89ddb1ba43e7491593622452775c1870cf13ba634487671c613b9e4e188d30675236647e88d89dcb26c44e887ec9dc72fcc35f4ee194de046453d4edf8eca1c6a76ec47b0b5d3b6e0ef867e933b017c0318631133a2a7a76bc4a71cfb171c35f8e4d97e6250a241c0a9014628ac04484fd09fe120c2654e45989a1faa4ceced7154639f454787e30fbe200c555863f1c8a2a2c4ce87bc9c8b39147268ca09db316445454ed79b6239f276ac7d31da725044e14ed18152029c39187250f6a1dec54d4ecf9ae2323a48bc9b3008a266c48b84da9d9b1d943f64ecb87f60d22764c6df0da525064d889410b8d26be3768c36933b193c4d689af135627044d889cd129627444ce4ec78b8e39ee6fd87c49c8b0fec2018e7b14fd26764ce86070fde05441fd83991c8930de05480a3186d3b1623585229d87053c5374ec188da3afe3de8d1d9a3a169a75ec6e119c93aee37b86ac9d730224031801b0402148c38f4c558c7e391a49cc93918aa0c4a75bc4030fd93ad6081835f1bee102470d833a9d67005c00d85a29d630cdc3624e7386762fdc19c484d909a020a6eec7650f0639cc6ee4d6f9ade1ef2757c4a70b993ab664087bc9d571b743564ea9936226bc3e24ea78c7638d2752c63f1c693a8e33c8cd71d4310f43e24e9f9c0a2a8a74ecccf0cf13a6e66387c49d3319fc4b0c96312c13a5e31d8e049d2313dc5414c07980e1c2a413c8271d213a5664087dc9c2f385c3604e93904e1c8c748c9bf0fa53a3e2c986349d1b029405183850bee39a2745c2070d393a2667783109d0f270c3eb4e8583be37dc741ce750cf13a061e687d69cff03e42e54e7d80c6017c31a4e7b9bf20eda73cc3b71cef0efc3eb4e75994a2562739c7830efa2a5c3448a9a9ce31a046e04e6f92e626f2736c7d7042639ae4e488cd062139a6076814e9ccf34543eb4e659a2a1faa731cd6d0f7d39866b787be9cbf0f1c53f4e5d83be0f5c72dc6791cb31f5c72bcc7f12b5395605280a30232394e1c1814c9ca30bcc1884e4f87160ca2726c0a501460d4c1b0837914f629bc08c85eb0299392e21d86789c930e24076838a9933084c60d483190620fec64c4e4798de1faa722c3b714fd390e3b287ea905325dc4148e4193a21faa71fc6df0f4538f63de89ab139720c44e58d109c7712f437385ed09f938e62f687ce9c6f1efc5514e3583be19e2719c0d7062938c611986c098eb08cc3dc86c118ea267a717c4091a220ce4716c9d111a726c44694e2b93a238a64d889769c4f084c1888c51183938964ea8e2398ba169a710c0d71c0d26764a4899d139618143dc87eb0a021c143b287191535387e1e083a29c3b12746814e1b928a258c46b4e19927e27044cf4e17846629ca70ac95b0cf1384e2538e1188f6383e2e38bdf0b4d383605480a3011228ac03189e50996126427c4e0b86ee29ca704c0a501460d4c1bc814d14dd381e6aa87c09c0b0de4701c1df0f8219e4663ccc7135d341668285a89c03084c18c4dff8dd22a7a6fec37b0f8537ee65289aa9bf3021402f80c502ed37de08185ca9beb021451580c3024537ce4988103127b20c449e85ca9bdb37b41894df18eca1ed26f7c805153d37b665288c29bd716a45434de98b4205d26f3c89d183937961df87e49bc72e9c4b54de193861f4a6efc1d50cf9) (ReplayFast.packedGroup 6 0xddc1b68aca94570f04515500fa01e404631f864516a9403e5b1863b16e1403617d8338a01709dc38e50098cce19a400a50078ace15c427e5005850a3d7a276c4ed09e21ed2801cc811b85400608185ce86cf0d9c566837b15610d9e1b3836515593ffe587872516153ff60e381769ff71d6c0388ff989221aca7fbc2d905ba08127fac2430db53fce1428fa50e353fc67d287189fdf1b943684fed8ace16327f5c5710995205e34488169fbb3f747f4c4030fdd3f8e7f18fe7971e1c945be4fe59fae2c427f1cb8f1fb62df27f0ce191fbf1c9434d4fdd9a222c027edc6830d353f665c4872516ed3f5e20987ee9ce32df45728b871ce22c5a7eac5750f463f4e04886728cdf00b401583288cd719bc049866a9fa3023c04586729f9f1ea43d687189f9b072c0914fcb891613da7e4c0a3009d35366a68acd06be2ab26a6c37506ba2ac2535cabb02062c2251fc017147d299e36986db09d21be2531c06d02e9297e020803f0db5296e34088e294af1c644ef876294a72c4c4d182030691293e35989cd84022732525caaf07062b9a523c213183d290e38c89df0ec6151c2a485c0947f039c51dc329064e28de1598224946717cc517c6e70f9d28ae17a83691453084c1884a2187fa0d742234a098be6279637687ce93bf1c64156872093b7077c1ba844e939b0aa411149c1995a111a4ddc5230e3126e61088c1a803b286400e49b1940a26c24d4ca011351269e4fa89a6934b28844d249a3943a268a4d0ca251341267e50a899e933727f44cd499593e226524c4c9e91311258e508896292ab28344aa494f93da253a4a5c9f9129525265048948812f279404b494593ca2512496c9e3125900ee014803a8063277401848ef803e23ba027c029009d012e014804a809b00a4026404981360122023c09b008d01260198048808f00cc023409793be025a00ac015012d004e00980968023004404b401d94be00724d8ca4b003926a6523801c934f28ec00e49a594ce00724d1ca6300392686535801c933f296c00e499b948600724caca3700392626517801c92c7295c00e495594a600724a7ca330039252e51f801c9293293c00e494594560072496ca2900390236046801c8117022c00e40418082007201fc03f003900ee01d801c806300c400e48ef93b60072047c08f003900f601e801c80bb23bc02e400991de002246dc8ef11b521ae477886a907723bc41d486191de2182041c955010524ae4aa892c908726544214823932a208a410c995104124864ca892a923b26544904839932a20e2442c9a9110920764d4881c911f26a444748679352219a42ec9a910b920de4d48836910f26ec44348ff9376262247ec9bb123922964dd88a490b726ec42d48a39372228a448c9b91121218e4dc8862911726c444540b9936202e2471c9c1133d22064e08880831727040c548df9382252a460c9c111bd22fe4e68d4c83fb27340fe48bd939a2522152c8fd054906e647e81b890ab23f442a484791fa211a459c8fd11c521de47e887688bf258c22f485192c62142458c963129d22be4b189449107266c44147b9934e1ee2456c9a50f71222e4d087b89113268c3dc445f91fe117a182c8c10609221e45e8304910b22fc18242a591660a92441c8b10549220645682a490af22bc15241fd911607f20dcc8890371062e440818a90ab221c0c54851910a062a427c883031502e642a80b8908f215c05c408390a2020a421c84f01050176423805c9083210402e482390860172004c823001120864108008903b20740044bf7806a2fda5d6c03717593d2e0208f4a9f8f0dcc7104815804a205279dc6811e75120e2f98482995f1a246574f4980823d22218c6e1086131861ad8c60981f0104607410d806a0432176c09f05d9037601180dc81bf008c06f4217804a085a10cc0250431044601a8110821700d4085410f806a043a11ec037047908ee01b823a847f00dc11f44b1807212c2259c039096512060138480982b009c60a447f804e11fa024c0210091011e010804681c3008c07045818142160206dc02301b53f163768e389cab17c472a4d3f805e34fa69ec02f1a791636054858c8997010426544c580821312264c0410991131e02084c6892f00bc24b404f8076013a2c7c0a90b1d162605485888b1702a42c540f1805603c207ac02b01e903ce01580f281ef00ac07b42ef814e0bba178c0a705e1079605281e4809700ec02541e7814a079a026c03b0099305e1488c16980b01046024121807a0482091c03d0245049601e8124849f00fc1274249807e0922093c03d024d124e0178492844f00b411341e3814a078a126c03f0499092e01f824a893300bc24c4495805e125224dc02f093508960168224844700b41114f8180563e02791c53b1e450fd601783f4902b1a04345868d0012086440a89b911193f0e0ef836b08913f060cf86371f7f01bc1fc4fbd93a2335a7ddc4c30db53ee628f87189f6f1b5c11483391c5a1fb27dac51f0f1e1c627d9c51f0aed26164cd89849f6335c46e14faf98c635a2463c9b1118d3eb63278b44930327044c04fab8e861c6429d86ac9f533a543e04fa7838e0eda7d2c73d0e7e01c27d1c27d0769212642480829f430ab41444f9f8af219f27cec6830ee93e6e0e8867e9f330f7c3eb4f97859a0b2c19c4f9588363e4e32587ee908b))) (q (q (ReplayFast.packedGroup 6 0x1b84669484b85ea0c4c1d183a101a206c4425516b88ee12ca4f5c9eb1fd2439631f8a4d151a2b5c5a28b6d080643928b4c7410fc9459e2cc8ad4a2cb32ac8b1d0130f8145862cc8a88a1cb0dc484389ad19764392847c3731aba035c4d68cbb211d45763a086b2998f0bd487849eb998e2b845698fe9146227ac53882f50c96192420187ed20260f0487087c1135a314c65d88c11afa0f2c1d081ed05260b1c87c4cc7998e3fa286fc2650e35331e3258649198e2a145228b4f21630dc48584cc78806437c050809d154219fc6639086a1bf4574322836921bd4576322916122ba43728b0c8f511c21914324864b0c060bd41e08369088e0e8c174916114c22ea443d815f221e315c88651618c0643840af887f1086457e2cc8a48a2bb0dc43e08bf90795456e1e787d5052e0e828acc7311371416e17d905aa2af100c8a9515587420e94181815e8b1314e42c45153878e37228a8ca77002200540098994a29f04ac33c514d8c7e3a0468a87eea29706b4059815ea29335c474051478afa128c26e5145836606a409951438afa128c26c5141836e190c5d44c27984e0c4a89fc013129d44f605780dca277004c4d1513991820e8a630cc6113e544de3229122a26b40fc06e5133938e44c64b08678a25f02b42e5512d8ece2e0a895c57d0cf944a6322859116bd449e2f485f715714496011802110e604c2891c5991685448624786b4a23f04640a5511d9e2a41f488dc2091785446605985caa22f06a433c511588ee2d02383c2f5138626f4463888b11ba0e8c1d081fb0e0e09cc02b820f02be034418b511390f235e2888c70704e5443e17a83cb062603440af510d81a216a264ec6571939442e2af85c6a213195c6848cfca1af192486b510788fa2f2a882c0d50269440e4248ba91c0e169c23e84751af2033c40c51018dca334a87fc6870d0a206287ec6450b9543ee82884c1182143e6424884d103a11cc6bc50f784060a1a87ac59916c143968728d7ca1e703640688d7910822f1c41b822d0092097a878c3c1219143be1fe8b16a1db24e42d44daf917e36ba875c245098642f2874c09b013e098a873c2c30596096a871c7c1135a314c87150e58f8226ac62587ef0c92192c3f689ad19760f2c4608c530412009417a90e121ca169c22b88e2a1cb208440e887f109a057c16383a8a1c721244268d7908e6438440e501d84264072870c0d11c0d11ce23985a6a04f0cec7cb90270219437e65587c121bb16645af50db8b4e436623686b2a1af32f433b50d593a2231c83e83cb05ea30e44eb882f139e230465584030782431422383a307423c5418982e903da03443de815f14c222a643e887f103a22a486582729cab29ec5378e551515434e267867ca1a311ec3514c2182be308413950cf8d062d6a866c5ed09fd432e347888aa193035c7e18cc30625431e13d871aa18b0f04861c1d7089143060818aac87970bd41e590bf81b20c4a85ec015002200fa85dc70b0a621c3a841c6b10d5a07fc84150b98e7242ca85bc7450d6542d602284dea1671b7435750b18f7e26b44db8cbb118220bc85450af8d061c9c385509f84261a0464c8773213d4126341876f209142a617a8403078242a2856c213184e3c52855c2130d45417e4eb882f139e23044e888c705ea100c1e0905e90970b1c42550a986260e8c2238fc3089202bc0bf82e901ba217442650a78ef61b42852c8b313ad428e780846d0b554286299867ea0fb0bd483e4c598122092a49ac47b12690f2606b8c591acd0b9622e89cf11be275c6a586910a0a14243818819178e35e45d483c9041e0b941524ca188060ddc650509f8d3e2ea429b883ea13b21344338110a1371cd402e898ea13309cc454885ea12f2a5452a8bca9443276c5108ac907062c5a84ac4cf0ced424e34788e2a12308c41168baaa11f0f04189508d9c8a1efa845cd79211315fc33b508786e21f02842c6b10d5a420e15a8222a103350c2c4507f82320d2a83ec3c920f7083c188423f84c609840f5823ea0f32424480503b93a227547808d072076222a83bcd010b4d41d64b08676a0e711b4838c2070d6141be4108868a0db092400d81ff182141ae61687eaa0d320bc4eb506785f60d7419c506585d22f2a831c6891dad418637486aea0bf0c4c1d18fc3089205fc05781a502be037482ec85d10f9416e209833aa0b31a243b388e3139e1faa82bc85901b941562b984c4a0a737dc58850518dbe1b42827c5f509e9413607585c0a09715942c450498d3a2ea4393883ea08f105c20a8bcaa08b0374821c82110bd220e10883c305d609ac441504182b62f0a81fc85d108140f6050809d0cf940c646f860720621812547ca8f002a00440098948a07725842e390290ced40e62408009120d40a622d85510b52169c06884cf0a6640a281bc6810d062d243c68b4aa06b0bd44715033917a25fc6a5870aa063171c2e5902b035a238c0ae82f7205f207443e502d834e02cc0bf815c91071ca4441502b8d021a1c8105029890224044848bc70d1a12ca813c867109940967eb902391c6273a80fc6870d0a1a0401c85a70b5211ec068901ea04300e42ab901f89660024487501d85ea314c65d88e3062a3c54342868701b203441e48bc71af2406e23e85a6a03318ec58e501795e218ec5775015968a18ec5a14c7b880628ac63d87eea027) (ReplayFast.packedGroup 6 0xf5c1b4920f8426483a773c40905e63b9c5d75211867647bc2038848a41f25ac463920d8d3a482e3db8310a413108c1da52078d0e481617b888a978308345e0520384523b2a1eec3dd24031cc43ea51ff8d0e0bdc47151fd87020d228fdc039107e47ca8fcc3cd21d947de33387970ffd47d60e18120a3e715748f8c1b7175147be19d82c9067947b624f85cc81970f5c1b588c712d60c6418880d301961edc17b869d0d3e1cbc3988471178547ae00980150079194e3298cfca15b0dc485651e98ef61b4a8f3c02b005e17028f2c4911d55478e050809b09be2a028f0c6530fd5477e3278b5697f3035c6ae8bf9062539ee73d85caa3bb341c2e651db826621dc4a351d993a2475e68385caa3ab26f445e8604a3a731744564d5386d6354a8e8d0ff117d473e233856b098947366838d58a397315c2d5488997d222228e4c033006e29448e3c21304bd321e3aa8c86a38b43a41098a90a38711dc26b51c1807200d42e651bf906601228d5c68911c544ce02e892e97932f246bc404f809e2bfc89991ab237b100c3f791bb939e46e663f8c8ea36f1b8c3e751b586ea455a12ac44904aa112a8d9c7d1101d0f461e887d6a36325747a8908aa35f341c78085cb025616a2899c04f15fa44cc8d6c80715f146ae31f8645222946a62cc8aeea34f1b7c35751a586ea468e0ef844ca3430bec19d9027015a381a899c04f15f6404c0278afb15fe1f044d58c4b08061fbc66b863f222b2bbc854c59915e141f6119900ca03b1a3411686c0948f42a438d404f81022b9480e836915ca013c5be9197148d013e8cb804ea08b1ba4407404f95ca41145cc804f16a63a044e183cd15ca307c1038f0105ea0c4c06883cb155229a451185a7111611b422b86b1223a1bb488a404fa30a2b948228b99183e081c1e682f50626436c5a0907d009e17dc56481df22663a02027c0c7079a2b945548a6914463a0472b89c7139215fc2be8961105e458433c804f233f20fc0eb82e91751436e376848f0d6141161b89148a03b02045cd901d1443201c5ca404f95ca2aac4ed844f14422b240e8814f0e0e013a80ec08115ca2aa45348a2317320dc48228b53210e26b486d901d16f9436e0408b9b208a02045728b99210e26b465d8c5310222d4c6be82070e96436a822d18501022b945cc85a514d2288c70285930b222dc45b183c106e20bd463889ad135622fc65d88df194a35f418991810b8e0824897845b208945860ee8678a2bf127c2e3514d815a0432887c2c104c122a62c98b708e0f17e44f2408181021c1c74089bd1896100c8a68cd71151417e63f88d08e0f02041e682f5221e100c8a6905f1d0226f446e8c4b07461fbc66b8ca30fda06c48af91610e0d417e8a6836920be335c891515fa2be2932383c2f5137a23741d082c70106210c455887f0e0d466635786b30dda124a8cbcce31d0145868b08a8ca247448c5a2510f8102443c8c2c5910b26403a771c771094a3b8c67e510f8b4a100c8a691850fdd395e7408e570ced43d63988d78998f1b7c3e748a9a2ce2b5a139c36b198d0206139808115c6201c56f4273810209cc4548b51101e443c31f864521ea2dba887c3690806331c56383c1143e299417a8c7b0fde2dec4e889d70dd2231c469882f1e2a111c128900d20762c545b083831a15352e3738cd29153201c45482f516d6297450b8a9d232e18fc20183c1139e31ec46088df16ee0e846a5860504ca2e2428087410e3d22a6301919913a2273c4eb88c1105e22a2517c5f9145d394e08c85f11ca522a646382f5169a297450b840307820da4862844706263c541d183a120fa0ba405782091152443a8ccc40319ae16645ae427385ea16942c9919914ca287c5b7863f08060f041b487ef13a2273c4eb88c7118220bc78a831320fa0e841d1918f088e08240aa815b05d209ca8cec8bd12b146662d28081100e46648ce89d1139e275c463882f11820bd452e8a1708060f041b48449088e0c4c78a83a3074241f40ee82e9015e0824139c0dd10b2228c5e3909304e5467620187ef0b22403a8ccc081232246628cdc5650b154666403919788061fbc8c5c63f16d546267e4814e810302048c3c7d11019459639c86ac93d7217406e408193d6426457083690101439635990d5939a1c7a854c9cd0d5d0b9606c85a8810302044f59099169e2a845308a1b172e2b844e788df13a2231c78082f5079642a48728b6d11c61814303850102b605641728c7b17162de43a0871f139a436a854c9eb010242645708b4f0c06435284cd16513a102064f585a5010218fc8c59186810327ac8c4918b15c22e5c5b69191232e2e0c1b48aa114c216944eb882f139e23044e88e29118e0bd483e84030782431485483a30742111c78a8313010205540ad820904a2037440b9098a32f2b844e888c710220f041b48c7b1e2a2de410391958dba1d2c357519397161a0c5bc519193ae20bc8c7c403231b0f047e1518b98de27aa8c4c6030b4a27ac8c1918795c246161b4905ea30727446558c70a303055430349eb93d63fa28bfc8df0c1945f602284daa2df1db48b7517b848e1b6a8bcc5010e3145de1208348a163157c26b49eb93d618fc858859316d945d61198b82a2e708cc3df8bbd201942c685889eaa2e316445b050b18c92192c31f85a50b26293454690b115ad45be1099048a2db)) (q (ReplayFast.packedGroup 6 0xff41798355001e0034005900d0676041c92983c113c6277400f8e81138626f44e48f01118e222c46e882f2526169c78a81f7074211dc2378293178536fe4008e81134935b64fa8355078226b465d8f1507fa26ac5dd900d136e20bc223825113d9174e86489e913ea0d54007800d00161644500930d0be2268c3e089b7105e174c4fc83fd2342360451281d125f5174e2e98d6d037636fa980c77d102536fe86489e9261a17c42e98117060e00ac01493029adb174c2c88a01261a36fc2138d6d144936fe18389f500ce01941db83f91b7e10249808a249b7f43244f489f506aa0bcc007800d00164c342f889a30f8226dc41789ab17764b6c19d81d11b7d4c3686489e90ba6045c04889f506aa0c1c0338065005e00ac014800f001a002c016814703a248ec0df81bb0bca12749868a250ffe1d949878d8112960ef498882890e2626cc3c686b317e6258c66f8a0ca61f174c86489e9022e00a40158147037e4c34512800b001e00340dd89f506aa0c1c47a88f3195631fc98889f91d024c3c4d2531180ce0194007800d00160edc1fc930f900249e296dc9f506aa003c006800b089236041df92daa61b43244f485d3022e1644500800b001e0034014802b028e16644a481d1034627d4179835513ba007c204863f1a2227444e789d7118e234c44588df105e42fc19d833903ee18143038d8108ba02cc817815c8ba7003c006800b0ba64b062c889a89adb27d420490c906aa35b22e9c9f50ba6289420490c906aa35b4005800d001e27d42e98a25081201940f190c913d20bcc1aa802b0052051c07c833b11a6274496087ee9adb170c4f482f313c62774007800d001617c44d187c121c226ac6258bbb1f2a1fb465190268ba743244f4806503c6174c6b6530b90062692984c3b7260f20041fc530585060ef22e9c02b0052174c2ef8146a6070e240a24d6d9ada4c06007800d00164bfe401801ca5fb157435f52fb93ea0bcc1aa92fb1b7e0cea97dc00f001a002c46c89b7259249e296fc801143936fe86489e9060e00ac01480f9028e05142f883889adb01940f190c913d227d41838067001e003400589a507f24b7c6df85f1134635b45d04dbfa19227a44fa82f306aa00ac014800f001a002c0a380f9259236fc4d152898f2e4a2296fc9f500ce003c006800b07f60ff44a583b525be1ffa97ccd6b11e54bde16a871aa5eb0b7c21a52f3850610941de52f187ae003c034802d11ea23cc4638c7f06222ebc109872323322832977c3d708120bcc1aa89d113ae231c469882f06220ce4976c25125d70f5c22352e985120eea973c2f306aa101c084833aa237083c88d50bf87aa42fa96bc9dd003e0cdc0f592d6a5cb1f046538448a5c7195c25185c6a5c307440a34d8186aa0ff46c052df85b2025c3c98288a5bb27d42e182f306aa003c006800b01f2049c0e1833b03920ff496dc3b712954b660de8126a5af47b440c52d588ea2072969cc8117414b464018a24a193002c006800f2192268c70292d11352164c4a4863b0b2226c2968c00f001a002c8648fc713454b3e31d8df6a19327d48648409259b4b2451252cb87ae035c95d52c9900a2862963c64322554326005800d001e4b144d283d703be27d41798355219211244d488f50b22234c5f38a04a58b002c007800d2587201c00e52c18c7e4afe2cc8948a57b0f4c8fd493981ae24e46b352bb8626231c95cc9c31a254ade06b91ca9d1f01940348e8f23cd3e3e11984a71f1d4ad612486daa5671db442452b1920220cc02480d708fd106e20d833b036a1fba957c72f0fa54ab6057815ca5571f04954cdfb0b994a9e31f87ef254b181c1fd92a382a20eda473c82311cd468620989e313ba1f044d58c4b1776335c20b87ed19464682950c4550a194a7e1418096a22f191c88b529d8212172a8fcc0d723f130ce5f98c32a5371efc94cc8bf13554a5e33789f098eb1a2463a52758c721ffa862c40121893e4e07c811924e9105e20b8f92a52b14cc2d35293a52211240c285a8a52306242d4528f8eca1fca946c14513d14a2e1e387d4a5131e6404b5287842a4a161e98310a50710647cb87eca5030a0c38d527f88120ce293ecc7f0d2a1f4a93dc77b22011a5662988e30d2a169a93cc7c11345375e1098dd6a4ef03e40e88144a4eb172c502527383be112447a8cab1b8949c6368926f8dae1e1c124526d8d0a1a1c5e351cb842611ec8e58314a23f00ac014911ea4d71a143438bc2a4d30f5c189526793861f526f6c0d71bda37da932c38513d1498e0a7814b24c306f40f1525f8e761c6292ec4fb233613fa92dc1df1ace49666808678a4af11ec92ac2131e25494e40089a4a4a31b9c262524f938e49364b08e34a4970364924c47d08ea2f0a923c7d7248b22fc4de4bdf9bee2f7c6b35243828a1f2c0a3524183a219e291fc6891cf948f60e2842ca47707040f152398c8a3f7291bc73107b21f726e8c2151ba148d63a2874300e148ce119868b067a48c6083881ca45f0e14916c0ed064d48ae1df832aa4531734726ce4d0d85489e1198103094e01146c88943128e322c43b88d904c204cc21f833ea44b1bbc27f522388d215942655221895a12bc5d5521f87da0fbc038521d91b21ee290cc2b32431486e23084caa43306441fc5217876e0aac1de42c5858a07cc1385215876e0eec16b8fa0a427) (q (ReplayFast.packedGroup 6 0x36044d185d30f8226b4978cc5317c94b8602392df93e24b76015802d24554b6e0ef8e0525af19fc2a98580a58711bc5e15265894e1602864c00b001e00344fa83fd1296011c4f892bd1b02268c4d28ba1135a31fc8644d818526011c4f8802b005a1f2c194429380160034007804713e227d414982fb12964af44d285d3005600b46c08a2508120ca419583bf0fae270c4e48cab105e1f042248a1d03be49926c0c00b001a003c02389f113ea0a4c17d894b257a36044d252bd805600b4944c3e7065536062e98d81008e27c4864c02b005a48ac3eb4f8988ea169a149c04713e227d4015800f001a002c016829307fa252c19583bf07ce26943eb89f50526102451285d31b03270c65587c125922872149c2930ba7011c4f883530cdd0a4e02389f10056003c006800b005a0a4c46988d911ea26dc3e085d28527003c006800b052623d465592790526011c4f8802b005a0cac1df800f001a002c41c8c7da586269241ccc7d11e5174e50e832906560e141df8dc913110a4e4fa833b01f2011c4f8802b0052003c006800b005a0cac1df844903a2051c0ddc1df1311011e4fa8047144a10240dd85d32512275c41782928ba7174c5028047144a494c4fa41bb8ba628140238a250c8a27d420490c913d20bcc1aa89e313ba00ac014801f10723e246388a1d0bee17e450089fd0376234446b88d318a632ec457896111ea274494985cb25c642246ca87f301f2042441f81451752074469441bb93ea0bcc86489e91072011c5128d8108120d54032802b00520cec07c814503a2078c0dd928913ae20bc96d528993ea174c502804719e228927c4c9f5008e28942e98f891409494e469924393a233c27c4c9ab1deb312c6784d819dea06fc86489e9005200ac0e48d809deb174c86489e900ca00ac014800b03c6049c6c0c147028a20e63e589f5008e28942048838808f174c86489e9060e00ac014800f001a002c023894b1b023bd47c4842724a53e26183800b001e0034023894b1b023bd486489e9005600a492192891f1223644db800b001e0034023894b13ea0d5418381c326214a26183800b001e0034023894b1b023bd42e990c913d200ac0149253824e490a7c4c3070016003c00680471296360477a90c913d200ac0148f892485479e3e581449f1336042e98a05060e019c032930725b93bd6033806503c606fc0dd93089b03002c007800d13ea174c50290c913d20d54015802913461f044da89611b023e244d491e7028e074477a8678a3cf3604005800f001a3e244d491e7134627d42e98a0506aa1f044d58bbb060e019c03292dd0fc60fe27c4c00b001e003402389a313ea174c50283550f8226ac5dd89b7105e36041498f89194a26b465d8c5305e6278c4ee801f217e4a2419e85cb0b9a494c8a085a901a2169c96b8477257a0c42944c5d3140a002c007800d008e252c4d189f506aa1f044d58bbb136e20bc6c082931f1226d44b090c913d200ac01480f9020e0cdc0a3928924810a4e4fa90c913d20bcc1aa8065005600a419d80f90526051a7c4c9f5219227a41798355005600a42028f8923de113407c92e09b0327d42e98a05001e003400589a306aa1f044da8961135632945dd90c913d20bcc1838d81140227b41c492df25e210141178338a5e327d41aa82f30ba628143e089ad197641ec85f89ab17764b9c4da896118a6002c007800d008e252c4f189dd003e2ea4871883f000608ac94a8339067a4a2433b52df805600a43218f4324ee172a83dc3d320f536561e98d9506214a261fd87c113662fcc4d68c5313c62774033800f001a002c31c863b0b8a45044a485a725be28443ff92890f321e340b8828907794b7e4ee801f25be1a3422b8818a5bf3dc4363525393ea0d5417985d3140a1f044d68cbb217e26ac5dd92e7136e329462989e313ba007c19e85cb0b9a18ec8a0864310f621340b0890d108e169c2298bad0965211e06888469b0343244f485f513fa27d4005800f001a20e420285d3140a268c1aa87c113562eec97389b512c2329486489e9060e278c4ee802b00520e246c091411752128c96392770b9d360618383890016003c006883907f616944fa85d3140a268c1aa87c1136a258442d92531b023bd48b052538016003c00689f50ba628144d183550f8226ac65291a18b963bd631d8dbf8b2625226c0c9f50ba628141aa87c1135a32ec005800f001a011c4a590c913d20bcc032802b005203e4083814501ba078c0dd83131adb0efc1db483993ea003c006800b13460d543e089b7105e26ac5dd90c913d20bcc1838065005600a419d80f907120514149c1d103c606fc0dd92da808f27d42e98a05219227a4179835513c62774007800d00160ff41e08293135235b42fb85f5134627f43e092e5135a26cc4d589b703ba075c65d8c2b177620bc78a8313201a0cec22380ad04a23e2406e885910be212441c8047228d35b6005800f001a0a4c4d48d811ada268a6c0c8011d1d0a4e4fa83fd219227a41798355005600a4007800d001616941498d6d143a253c6df89a51dea4bc407c92e11b0136fe14992df1adb0c1c0338065071e0fc41e089f507fa174c50290c913d20d5401580290f824b944d581d117764b740a34293801e00340058d6d18e2287414988d118fe36fa149d0c913d2174c5028d6d18e228742fc89fd13ea) (ReplayFast.packedGroup 6 0x1cbc6bc88cb87b61f5a45bc00b00ca1adc9818177001e003409d9315008e35b44ca88b7119632ec62e89ad0f8a28741c185911312359c5004d6d8016003c006813b008e0e0495e89a3134a1ef44d68c7f1cf122de007800d0016253c09d93150ba628340238307042622dc1c185911312280406b8d6d06314c9e2e98a0d13c6007c29b932588ea0c8c6bc48b78d6e003445b824b26270b541de5303808e0034048811f1b014bde08f8350a56303f491043df87be034c18c46578cae33f2946cd0721f9472e12582dd25ed468610991cb0f6e307263ec7670fd927f62bc82e30f6919be23886850d3d0c8e4ee801f05f20bdc5e3413b801e0034005801d027627e4006800b001e19bc4ca83c118fa268c2e98a0d215a27b209dd2b1005e00ac014800f001a002c016928d0646265409d89b113fa266c8d092c90b0a12e427c51a1801e00340058c7d134646845009315008e1ef41a589b519624c0a964c0470842107c04b49fd801e00340058c7d1346468450093150f8a26b462992c882770034005800f18fa268c8d08a01262a1f044d68c5302764b244fe413ba342003c006800b18fa268c98a87c1135632949588047027612742e6931301f228441a5834d048e12ec21080968277170c023802f005600a427c84fb0b0a17fc09d814501f204547c990fd012e18e4512878b083e1ffa989d3150ba6283402385cd1e76346e07c8d1aa51b0efc98992d1001a002c00792bd251a265298bc64f0b954a368d08a01262a003c006800b18fa268c3e089b7105e26d465889ab194a4a3407c9303262d4a360238065005600a41a583fb08423f0c0f1928ca607011c007800d001603e408c930313114c8e3928a14a64331fc73b5313805600b4033806506520fe2958c02b005a4c4c98a800f001a002c63e89a30f8a26cc64589ad1976314c65c91a11402286495889eca633128426d52b18ba628344f189dd001e003400f800b04264b244cd86e512c6326461f847d08ea4b3417c82f7178e2074879831907a60f5442050f38ba6283423a847d0426278c4ee801f01ae4ac4879829d04c54b362e98a0d0426278c4ee801f062a41ec06b90f2a593174c5f28a0c98fb31f49665277808e0fec211827313f1447e62985a698fb003c006800b18fa0034005800f0cde26548d08a011a26270c4e38f011a0e258493b89b1223e359c4c45277805600a43228d6721fa19e493b89e8a343003c006800b23424b2451293191312164450281df0c8a164c4a48679008e25744ac8d071896172c98d931f81f20fec1a552c9a592468298ec40d17954c6e32787eea343003c005800d134646844c48591140a164c74b8948a3430034005800f0cde26540158029263617ac5028c711356329409d814501f2468279fc63b0b9504ee023806502763cfc0f1531b80ca00ac0149262a633019401580290bee498a88fc0470be2447a98bd0fd14094c56006800b001e0d4c337899506d2253a94fd311253d4c4e19489f0a6231e4c33187fea61f06a40d587eea61b04541c653098f521ffa6b8cd71175d4c1e16d824aa607077c06b812e8ba70034005800f003a174c50e802f005a1ba435852fb8f920d22970c7d5252f31fc47950c980ca002c30d8ffc8ba7003c006800b003a003c006800b129e174c017802b005a1acc391874b134a1efc4d68c7f0faa2ebc1df832b13e1393e17c88e29b03092c1a849f5975e269245bc0470dab0d241a881190719174e1a98371252d06ee16481ba857f07d40f5831083770afc223404793da003c005800d0376258c02389f1005600b419583bf13ea08cc98341bb8376283450c802f005a137e36e86b08527386c2e641bb8ba64324007800d001636044d187c1136e20bc970844909be266c0dd8a05088e1b5414e89b512c2278c4ee801f129e0ba40ee81d70526213442086430a6a19da149c00f001a002c6c089a313ea174c3e089ad18a626ac5dd8ca5219226dc41792e108921b54223829d09be266c72781bb140a253c17488b71402077414989b31916011c4ee801f106e217402480db0b561a6423a825f04562072149d0c913ea174c4f189dd003e040c0e98df7067e17342ae822b21f106ee149800f001a002c2f781ba9c9f43244fa800f001a002c14985d305fe0cec07d810713d217bc4d848b985fe238a36ac00f0016003426f899b0ba643244fa8d8113460a4c3e089b7105e4b8422382e3135a32e450c92fb0452253c12882330d3a284434186e5133e1dec7d486d5134a139c39d87b4916f3604149804713e200ac01685f51c9d137e2e990c9001e00340058d8113461f044db882f25c2111c4d68cb909be4bec15f9303116e11e4351869b03d60944340823d05da224c45c5303801e00340058d8113464b842e990c90f8226dc417844705d627b297dc9f5001e00340058d811346174c3e089ab1776432402389f1201a252c7d4930289bf174c864800f001a002c6c089a30f8226dc41792e1088e0a744d98c2b260e22dc23c853509be094c4f648b7801e00340058d8113464b8498385d321921f044db882f0892111c4d98c2b25f622dc4d4530793ea003c006800b1b02268c2e987c113562eec4d68c7f2192011c4f8900d12961f5c981d2bd134922de0ee82bf03ae278c4ee801f1af220fc42488b705da094c2c8914714094bee007800d0016))))) (q (q (q (ReplayFast.packedGroup 6 0x7e005800f001a174c5068047027600ac4f4837f132a253c109838313464c543e289ad197635f44a58cb9005228440338065003e1c8c7da89e313ba025a4f1c79125012776023802b13d2003c005800d262a04ec1c189a30ba628344a787c5135a32ec1bf89950b3228140168a25042635f44a589b512c204540b881cf03a201a63228678803f174c506821313c6277400f869d0d461edc34386850b2641ec188831514020f5423e8bc880cb002c007800d0ba62834023813b005627a41bf8995129e084c1c189a3262a1f144d68cbb1afa252c0148a1118fe019403489f9076e05dc049852314321dec4fac7190e461cec4fa49f98016003c0068949005a28941df863f0ba62834007800d0016011c09d802b13d20e0c4d1837f132a00b4512894f262a084c3e289ad19760c443db8dd70e4625244d58c4b11be1fac3b289f18e3227b6280860480cf002c007800d0ba62834023813b005627a41bf8995129e084c1c189a3262a1f144d68cbb1afa252c0168a251356312c03280690c72019c7fe83b70fd60efc3b283110f6e375c39187190ada148a033c639001e00340058047027600ac4f483831346174c506837f132a253c10993150f8a26b465d8d7d129626ac65289b3191632e403383bf06320c442c987b71402375c34f8f9301b24c9c1a8822925b9019e86483b6805b002c007800d0ba62834023813b005627a41bf8995129e084c1c189a3262a1f144d68cbb1afa252c63f80291422019c032842314321e0c3ff8803134a0fe41eb920919b23ff40e3802d26461f52016c04708464a7a015c1df0276011c4f689f100564af44fc92c1262a003c006800b0702268c3e289b7105e11242018a251432200c015c9ed13e200ac016922b001e003400589a5262a003c006800b0276011c4f689f1070235cc4d149ed8016003c00689ed135204a498a8e8f134a3a9c65592c524f149de0e181229d4f2574005800f001a27b44d48593129216447538a04a20f070c0bb4e8f860e00a4508813b1d1e441c8d0c9c3175d441e09d802914220c1c74785d3141a003c006800b2426253a747c7d10ba62834007800d00161c8c3928a19133e1dec0238067001e0e342c886e3214e1b4c12382ef0f6a3d2c2738e8e93db035c2e98a0d262a003c006800b13da0f4c45b8cbb11e6253c792c2eb13b527b606b85d3141a4c544f1801f13da084c6b3893712762fa4466831506321edc1ea8f250ba61a7c5064c5b88f6316c8d04f9f900e26927cdc5d3141a278c00f8c5319760c5418c83d50b563c9623e9324916f0f4c10a83188647129c017c63b0b8d00a6005800f001a3c944d4859312920c8c45b8a05005e00a431d8f9b0b8e356424e899b0be613ec377801c9f37002c007800d1e4a26a42c98949116e281431d804702760c8c1c1898903be3a0a792c00f00160034023813b06460e0c4c48381132a22dc50285d3141a253c340931501ae3c944378913127e256c4ba92cd03be266c09792df0b8a18e432286bf144a1d9493b87fe8647174c506800f001a002c4a78681116e28144d187bd13662fcc4d58ca5185e26dc41789b51962322c4d68c53197204ec98a802b005a3e6c31d86471292164c500832313120e340ef92d1065617141df812f13b603548834f9b801e003400588b7140a268c3de89ab194a26d44b0802f005600a42e38d590b9612744cd80f91f3e26a499589e90bea13dc0a385791f354cae007800d001638144d14f9f801e002c00689a30f7a26ac65288b7140a35644cd85c7093a26d44b089b3191626b465c802f0052169419189890bfe077c7cf84f6a5bf04ec01780290b8e19f424e857909ee1f3427c48eb91d61072328c1010ca2172a191c5d3141a003c006800b129e1a0409d9315008e0e0c1bf89a3132a1ef46eb8213135a30fc60e8cbb06454b76175821104b5441e2e98a0d13c6277400f82eb05d2441c2d352d1916e28142e98a0d001e0034005894f0d021ef44d98bf31356329461789ad197226d498a89e313ba007c2e68f3b0d7e040407e823121222ea423a845f11fa1a6c29886ff0a214b36253847b22f943ce3e484fe86473c9429b847521e60c8c9664f258ba628341098cb91976326461f8319062a0a8c1ea9326916f166445b89f91e4a4b061e092de9e4b003c006800b129e252445b89f92582174c506868102764c5402392dd13e20e0479289a30e620a743de8a19134a26dc417844708064b42792c00f001a002c4a78949116e3c9409d80470702268c2c88ebf14014c6602293189e4b27e42e98a0d0d0204ec023800f001a002c96e89f107023c944d1830126534a643de52dd8ba62834644ca2b05ea3222792cf2513f14b062e98a0d0d0204ec98a8047001e00340058a1d13e20e044d187bd135a32e460d89b90d36082c96e8f258ba62834007800d001604ec023838113461ef44db89ab06fe262434092c10ba628344f189dd003e11f423a88bf06062074420815503b2035442a4a1d87820bd479248b78016003c0068949008e22dc1fd8423259228942a68a1d001a002c00789950276011c99483830b22262450080d717b6273c6395329801a002c00789a326071ef46b6c9ab189631ca50ec13b0ba6283402389e313ba003c006801f00160e0495e89a3134a1ef44d689ab18fe312c3f787ed0caa1dcc4248d6f0e62) (ReplayFast.packedGroup 6 0x4ed621a93b384060ef272fc4470846397a9d8c1010cb2172a885c561221532766528c4b19394ebe5138099081610345d453ad843e0caa9d5c40b0ee61fb29d4c9d1139e3c049d3cc7f274b27ec2d353a3840e097a9d0c59d01e60caa9cfc3d9088d4e762048be6a7370c6c358846518214e6637c86d0a72f035c5374ee184264542704c3611c120de47705395881610349595393865202ec79c5391853a111a9c7c7bd17f61a7a4cec62313394e3605480a3091e13e29c5c7bd271346e44d6538782e60eea9c2cc531abd4e0e392869ca26744cc2c05381924e16029bfc64510514df694b8448a6f7077c74e4e179dca385a9bcc77d15353c1e23d8f06a6e332e449f536ba0464c6a7c9c9ad174135c63918d709acb4dc47c98a971aca474636e8a9e9d8716547614df5814a028c1bf814c84570bf4115927e9acb2a4c3de89ab189619146b289ad15064dac65287ef0fd60b340d98cbb144e0264043808513c2022497185c71752213424f91d114f637d48a891ff14e620741b88213015a0be418a51d1944e2784083833323a137d654987bd1356312c3228d65135a2a0c9b58c531366322c6528be5150e1fbc1fd89b5196203e41a8834b04520d4c1bf8a7314de37d40228261018e10fc09a430590420c129bbc6d126eb165426253719f262a5c9b580f91c121f044d58c4b194a19143f5876526e14dce5d483d9107d4dc63228f7b9ef6171a9b7c46d0d59367e6cf87eaa6db053c0a680bb024d27ee23689fb0fa54dae3228f1d8f7a24f649e89aa9acb3e4c6b28f1d152d3b0e2cb89449acb3b0c32280a90146018c27e84ff093a118424c8d651d8d4da668189aa9acb02940518087010a02241a98d6514de053c076915106e229ca761cf93152e02a405280a30dc230dc27e84ff150e12742369367127e22bc62989b50b561f0406383531aca3b0a9b3c6450b8d3e4e05480a30c8a1ef44d58ca51f264ac454185c7093a13f49b2c6eb153d4ac66528d589f2719143de89ab194a4ac4537935f014a028c90f8d590b963a4454180f90b723e4a9b1c1b310994ac63de89ab194a4ac49af53618b0219f29afc0630b8e3a442328498a5631ef44d58ca51896289c04c8087010a278404485970b26165490f85cb128a2a3c08080fd03d24c6c62a82cd244137d62e1935f14de37d45138099010e02144f080890b2e164c2ca8a8f128a193c98d931703d2171c206840b256137d62e18087010a022454b85970b2616546fa8a8f128a193c98d8d1107f63d6453d535f814a028c042814f028e0dfc2cb8126a6bb13f490d84fea6b70f1c580535987ce0ed29abcb01165a3ba45925355869a4c1c1a55353803203ca9a8c2850e3d4d26194832503364d229a7c325269b0f8c1f28070a6970ca419286af0d62066c2a39349856e01c29a3c82513314d1621287950ffd4d0e1c2804aa683181c45889d4a67f16842cf89a6a67b15240cf8070a677237c30286070fde156c0d780af03020b34421884d175221fc40e90ff02ba0c0447153398c7e1ef44d689ab136a315475f88df1896258423e847b0c0e1fbc86b8677035e0b345db520b92d6231c905869ea66f29ec0098011002a269a99ac7ed19464c3c1618ba8a6672cac7978b14a663009c01286a2a65f279c5368844a6571b4c99586d0a65b1b943bd90a70da64cae25b824500814c9e45c82fd10394c9602e898f0e654c8e07380ef02ed4c5606c916125bf34042d4491d8a1e247443f4fcd81863f32968ca6f002600540088988a5930bcc1aa8338a58b0d241a681c90245488e27f922309f54b0605f80f4a57b41f419c833b0466040c55f507d96b241f458e529f865202fc79c527988a6171a90fc087010a02242c985c70c762a3a005c00b243d47ae00591ea990f002c6435235801648d2875c00b21d542f600590bc9ff7002c7fd4ff380163fca802c00b20090236005808c9fa3002c7e84ff180163fc2045c00b011500f6005803c811f002c047403f801600fa020c00b0081297e0058a5e9e8b002c7a2475b80161d6a7afc00b1ebd3e960058fa49e73002c79c4cb7801632da5eac00b17a9304e0058c1297af002c5eb4071801601c25e8c00b17a12ece0058bb297a7002c5e951f185e622fa8cbc5470929432632787ea9f371a0c9944f938bea051a754c53b0a453a9e1bc92729d1f06440ba4bc998de1fba5e0c9d106c23aa2512c2a9050d28660c98176942b0d6c1798c6c9423154c8f84a0d8f1a1b6a502c2250655280639d801c93f3089419249f58c8a19da4f4c47d08ea2f024eecc2f095a144422f413b8d02019c02380970275174e2e6855d0b95011e60d89b9008d04ee8488ba904b60a7441f40978462439c36040678422011e1058bc2805b16ac109802908ea0c5418c87b705f24a4434e881d05462102015c00b007e00f417982f5134e3c3c4a54029841a0bdc18a401f820604ba007c0d718b500368cb8c1e8017174c5068047001e00340059315027600ac4f4838306fe268c4ca894f04261f144d688df005a289400f8a150d06375c39480291352164c2c88949201e3154032c6ff0c0900a665c85d3141a1a7c7cd80d9264e238a00fc00b001e00342e98a0d008e04ec01589e906fe26544a782130706268c98a87c5135a32ec6be894b18fe00a4508801f06824b243c786db0da612ec2b589f50df1)) (q (ReplayFast.packedGroup 6 0x46da770c6451da938267c687d289071d840a183830c8a170c05480a301121adc6d88a9f154e120c5438e13150617e43779225243613f2241c6b70b8602940518087010a02242fb8e8d0906053c0a691511506031c07c83d7094e29cc2e78369042624fc65d83188cdf499442441438cde2a2c3228aa302862a5c3de89b512c223143b887731366322c4d58ca51aca3824770867d1896434c932c40d19ad434e5138099104a24bc850d2650b8d3b86513809913c207740eb88491af2171c35e8a7306ee4b72704c7bd136a25844d58ca50cf2077c53785c7094e2a0c2fa8a871b6b11f475f466f9546050c54b87bd136a25844d68cb90d0219bc53781df1dc21a6c8508aa302862a5c3de89b7105e19bc537837903be26b465c8ee11836363c4da8cb1118a1dcc3b88a2701322784704864b0fd2020c424844d089222ec6bc82ed031236d2704caa302862a5c3de89b7105e19bc537837903be26b465c8ee11836363c4d58c4b118a1dcc3b88a27013227848698e091af1434e55187bd136a25848b04f9d9356312c9f54ee19546050c54b87bd136a25843378a6f03be0de44db882f1356312c46287730ee21d9c3f38a27013234a440687d11bea1cd44c38e09a7d621226fac29d0546113a694c5350cfd19be4628143152e1d9c5518761023219bc7048d288cdf1d8408c8aa302862a5c3de89b512c226b465c88c50ee61dc4340809913c217bc2f58a83150e379c6b1866f05421fa49d79161211220fa694c7bd135a32ec65c8681014a028c04c8087010a278404481471bea031c8a888b714e6084c6eb8c3f063214dc1ea83d72135050e55188c50ec2021c04280890f7a26cc4db8c8b105e050c5458d291c123e7420582c3089a077c5378a730232439c6fa8ee09f3b050c5458aa30f7a26ac6258087010a02247ce87ef0c7e4fb2858c29b05d93e760a18a8b15463e742c88a869f3b103446287e90eca1ef44da8961136630ac4d68cb90d6e289c04c89e122c2434c9e68a8308f642248588825109226646bc82a11f3a358a858c57d2161434e9f790d315054fbe65c8c1d21a21a563db8694a7db16645474d2982862a2c5518761118a1ef44da89611366322c043808501124f345418d2914de04642f58a8727da19bc1fd87e906960d441a9837f0452454453982130cf210fc12d466f8f7a26b46298edd08f61ef44d58c4b135a32e43b08a27014a028c04c8087010a278404480c7028a0dfc8a88a73042603449c7866f0d0e1fbc651881d0c9621329f6cd2914de2a8c3b088c50f7a26dc41789b31916102c1618a7306ee439c223820704260efc53b909d86fe0c92694caa302862a2c9e68a830ec223143de89b7105e26d44b08cb11356312c19781df06f229cc0228135026602b49f5912b213a102c694512b8c9244aa9f5c64b27c710343f7509d944e026484e53cd918a1d94869d101153d050e54f8aa31aca170c46287650fce4f343728a830bf6191446287650f7a26ac6258fe919ae29fc9e3840d1aca19143de89b512c226ac65289ad19722314513809913c22a6c0a186830eda4e3c34e87292092171c0ee90d2a79b2a8c05480a70f6a4f343918a9b0286376a768c0ad062523164628aa30f7a26ac6258ed0a7c31a043604ed1810e02140448f6f27c12316462840314fe1d841fd832f010e02140448ed1150e4fac4e889d51a0e25849ec864521fa03e4648834b22a20e0c9f153eb810e021404493e99ad24f86545859927c14f9e1138204a7b32a2c72a81df27b13b462c88ed0a7c32a3c9afc63f0fd53b463b08df9810a164c2cb85951bf225141de820306920d441c18122918b3b4454b8681118a2a8c9f08a8b0c8a1fcc4e88d071c523564360822915062a2c54b935f150e4f962418a9ea6bf2a0c32287610d26021c04280890b4a43f407c935f184a17e48a893e3a4b629ba9f0c8c515461d8419785c31caa077c3f689d512c24f66043808501121664547863f0cf13b463f689d1139e32ac63f87bd15464f6455387d3153e1b8c76853df8e4a1a0c6e1869d077e081c19253db83fe08929ecc7ed13a232ac3de93d69c2f102434082331dca1b023b0c76114f629cc1ae8e1713a232ac3df93d79b622a8a70bca7b010a021c04493de8ec329ec539835d08121f9c05480a7010e02140448aa70ec24f643928a9f15364f5c3da880d0f8e1b8c3e486ef152e2a0c34082331c2e1dc43b993db13a24f7e9e78cf11df22a3a9edc409144e0294051809913c2234c714927f067e1b0c17e82ff01f212840a6881d14de03fc4264e178dc6385c54b53d9810a021c0448a7b154e4f445478d1927b51d86553869300c2018c9ec8760a7bb0ba442453d994f6021404387e7086a021404380890e464f4454793d327b21f544de8c4b27b733c477c53d9877e0f1c7b38a7ea7af1d943bd87ed152e2744340823312ed4f5654793d38b42167c4a253d19a324f3e31f8d10a79b02a405387b50e762032921cd0724854f2e063831301da29da69ccd3905d94f263278d58a78f022403185930b2e16542918c0d12894f163f793c38366172a9e0c4770b4d4efe05280a300be053c0a680bb01ed4ef61c187cea7770d8419f4e5f87f6397a748c9ab194a26b462980a501463a442d485cd018e03e40a353b98c0a1f4c28087230e314b3696684a71a0624429dbc0f91921) (q (ReplayFast.packedGroup 6 0x16445438aa3152e1f0c4db882f135626b46298a7302862a4c513809900c22784359822303d207fc2cc8eb9153644347e385a90b4e1a2453780d908ee11bc45f8119103a0c341a8884107f60bac22340f1802e03c2773c14315261c8c3a587cc9d23050c5498a9f0dd22a8c36e8a970f8626ac5dd8a7304660bcc4d6927f15562a7c4018d6b154d32360228c8d1c6537ae3598945843e25125d3cf392726005c9aa47cd80be2a9a2d8c089010e02148a889ad18a6017c5538d6714de2a7c4d68c530b4e11b42e185a50f76050c549874b0d5a1b743758a970bf63a42052d3a91ad1017e5d387d3138632ac71b87d3139220bc4e38961137a22f44e18f01174e1f3418385b1150e1f440a18a93010e0214030805f011237ac10f80a514f60e044a28a8b0b52031c19383f7071e4f4c547863b22c219e430381df03ae02bc06d905d02b902960a18a930f9a16c45d387d313863c044e38961139220bc6f5821f014a251454540a582862a4c3e685b1150e2e9c3e989c31e02341c4e38961139220bc6f5821f010e021404485a9018e0294193838514de040c79f93d4814b050c549821f014a028c043808501120c6c9e98a8f0c763cfc6fb8f0c9bd729cc5438a270132278477383bf1bd60ca41c28a6f03be276c2d485a70cfe19e422482e905d60354299883f14213b9e02f832506560e146f7c0bf01e52e9e2d88a870fa62e9c6f0ce0b15452e9e4e18d071e020d4c05280a314e60dd41ae8a6f1caa16a4063814501f243f46f747cd810e021404491510f9a0da453947cd974e37849fd8a7f1cc22a8c0448087010a45442d88a87118e341c7738d670b52169c53780c708da4ffc5458089010e02148a887d1014a028c030805f27a616843e693f7028a03e487e8aab08460fe47bf83488f9b050c54980a5014602141c18a7b024e0f5c179814706221f3483853ff9516050c54980a50146021c0428089151e3cfc07c8145028e1f349feceb321093b9e0448087010a45442d88a871ace170c4638e6115460224043808522a202940518a6f1caa17c417983d70626031c0a380f91dce37ba9fdce6115460224043808522a216c454383cd0fb6270c78088c705ea0f3418980d1183e081c1e581431526289c04c89e10b4e11b435886ed150629cc9e0846f22394fde02f80f7014a028c04293bf27ee05129fccd6b127d4fb63248cfca79718ec3024e6b87ae39aa9bac9cb13794d8e1e38fa89e1310249644f07853e0a6c12d45b18b624d8a6fcc7e7230d16c66fc85b114e637e47838a970bd22a7c0a18a930dbe1ab43d28143152626bc044937520a13c1e54f85e91516050c54989af15063c1c5378f0903be129c9bcc64527d93bb64ac86789bf3050c5498df91dda2a7a6fcca731e0e2a7c4028aab06a629cc0a18a93135e2a0c537804503be37e453b838114f623144368c4b230a3442462c8c5026537e653781df06a60c1c5d783d7070e27244178dcb089229fc1fd85911bf13c1e0a18a93010e02140448e8d0bee454454f86e9175e0f5c1b489c3118e1f3c1c18a7b26f20bcc9e54d7b8d023c1a0a1cd7b028637be6f78aaaa7ef17c409353f581f23cfa6f5c0c71bd54fc610082249d3f0f9c3f24d7b82862aac6bd8e9e91cf239c1f05379814a028c04292db028d3a7e5518e0b27e22a7c55393630e4a2a6c9bc8aa30f8a26b474f8c7f0f521eb438d869300c21f5c64783bf14fe4fce1428a049d3f314c74f8a6f018e03b46f553f1954e021c042808922a24fbe551836d07ae35cc55153cd850a1c6a9bcd36302862aac05480a70e461c949bc87b4a78f0f5c9099266a5b7165c2c881269bf737ec79f4dab87fa36aa906ccb91976483274fc14315562a7c74f92daa6ef49d433c4e9f810e021404485910b262a2c547863b100a3a7a176c449089e0b0417653639ade2a8a96dca9f02862aac4018a9f02862aac5538805150e02644f08aa30f7a26b44da8c5318fe25846b787310e5e232c41f892717ca4b6a966c4690995487e00b81ff1e7125162ce859b12894806179833c9db30efc66c4e0d91be18124ddc591137532a634381eb0d3926ee90f8a8a92bf1e0c65448c582063b623b0c645194a312c513809913c20be417b8cd70fd632742e5881d059a4d8a1e7c3cf240112562e085950929120e73387ec8287120c5458a730b22120c54581430d2602a40518063150e2a7c3b08a830bda1bbc91284fd08c212623b0c143118a1d8454b8db1154e1d9c54d868109062a2c3b2808900c63c1c39185990b3626ea3b0c761065e050c2418e55151623143b28d4b1506011423d895f09b6127454f86e30da1257e3b0832f0286120c615895f27b1120e46281430eca02a4053848314de38345418a7326ee2a1c54f92cd279a2a5a966c64525994dde0a18e0d1506120c53786450b8623143b28a7306ea2a7c9bb8a970ece36c42538a9b154e340c4789157278d4dde04486e326ed4f963e5834a9c1b170c0a188c50eca1d8470693e50dce165c9954e0d890629bc32287610286021c0428089150e38341c0925b22a138362418a6f03be170c3b088c502861d9434993ef010a2a7c3778e0d0032006c0919354a7df191437386d1093a4fb674185c6890723140a1876509062a5c9f68a9ea78f4f1c53f53ed8152029c9e6c6e3100e1ed43688aa70e46127477053af8bee) (ReplayFast.packedGroup 6 0x28c02f836d06d62a8c62b8a6e80bf017c55393d70f8226ac6258a9f00be2a9c05480a7010e02140448ee70f6a200c3b293e9155526ee5fe86b08b63191c9e140a38112021c042806122a229ec1aa8a7715461f044d68c5313762a1c5fe8089010e0214030915114f60d5453b8aa301461f0404c8a8313762a1c61885ef1516050c54986ad0e4616c24ddc089010e0214030915114f60d5453b8aa30f8226ac65280991506050c549938d093a26ea618c06114ee29bc0448087010a454453d835515461f044d68cbb05e6050c54980d71c66081c358846d1861028e53b8143152602645418c370152028c27f846d0112021c042806122a229ec1aa8aa3150e1f044d6838918624efc9cb4a7780be36ca539c8771275017e0448087010a01848a881431526017c1eb87230d5e081c5398a7b19de2782539c05f0e4629cc543814315261abc1038a7714de0224043808500c245449f78c5781322a0c0a18a9315370e0c3834a778112021c042806122a20f5c1b580d70632315c6b34a7381322a0c0a18ce51525267665d8f148f9b190c2e3406180c237845398061133a0d7453d476188264032030ca77154601844e88cab0f9a3c043b08db294ef318c03047cd81322a0c0a18a930dda38da030c1431526026454193650f9a2a2c04c8a830152028c03084ff0baa13e2030c061154602645418143152611b42478a87135f34743e047cd8f9a2a6c54347cd8f9a018455181431526026454180a901461f044d58ca5135e1ac427c821f093a382c2e349af80c22a8c4a2c7c1135a314c5fe47cd82862a4c04c936515051d8602f872301322a0c0a18a930d5a1f342478a8680c329dc53d81431526026454189af0dda2a1c4a28a8b0ec21c1c53780611b62087c5538e0b1be61f323b0ca8b070a29bc0ef81431526026454189af150e1bb46d88aa700be1f343918c530d5e256c10f8760928b29dc53d8087010a02244a2859910022a3c9e78aaa928b050c549809915061bb4553805f0e46251253bca771537050c54980991506123c9588ec30d6525164a286ae94ef050c549809915064d944ce8aa3150e050c54987c1135a314c2d3846d27a526760a18a9301322a0c4d786ed07022a1c7e28707151629bc0ef88c50ec225747808db30f9b050c549805f0e46018e9b785a680c3050c549806100c61abc1928ee70f9a1f843af48c5802e087c79c47619c1619e204cc143152602a40538a9f1dce026455186e90d5e1ed440282070eca2aac4628a7b133a29dc1c08a730ec2077c1ba8045152e25744e88d6927b12a5e438889b0266346c12f476182862a4c04c8aa3118a2a7c374899d14ee1d845538ee7100a2aac05380a90f6a1d945378e551d1a35a49d48a86933b26743b08aa714ff35ac4e748c581322a8c54f8ee702862a4c37486af040e1d845538087010a02244ce89d1118e23148a88a2787ae2782462d3fb01322a8c539835d133a27444388e8d14de077c02288c493c30d54728499d81322a8c54f8ee7100a2aac05380a902862a4c37487b50eca278426680631ad2379226bc2490dad026604c93ff151502663b087bb101a2a7c7738143152602a405387bd136626ac5f98ca5133a1ed436e8a97094e026451386c281331d8455387bd13662fcc4d58ca5136e20bc0a18a93153e029c77380a9133a1ed453986dd152e0ddc61589e108da129c26b809909b615f402f8535059608cc1298a7b1cbe49d47aa90d303ae06cc2264a27953e050c54980a71dce02a43da86dd152e27842668087010a022403186891ab22a6c31d8ba3151e164c24940998afa1d84553805f0a6a129c0a18a2701323abc6ac86bf0d8a06d433a8689046237d439988ff175126766ee8a9e8ec32a7c6e68a9f100e2a8c77389e1099a018c3de89ab18961d844ce87e507ce29fc2018cd71bc926765518efb133a170ca00476182862a4c54f8807154627842668087010a0224031915106da1d8436e8a9720e237965458d6588ca1644249476182862a4c54f880715463b9c05480a7010e021404486af0f6a081c3b28c55151e3be454f880715460db43de89ab194a26b465d8ee713c213342e186451aca457c3b085fb0b76379418854018bf635929ffc59127f72784266806327f536660eb8d98a7f7119424953f7999e27d2823c3d1208d4f563958bca93c327840a18a9327a71ab4958cee7153d47462f88f0d870a1f3a6ffc04506ea098a4f0c143152627846ff8aa29c17021c04280891c1527860a18a9323a22782761c1431526087c7614e0b8c764f523e6c14315261c8c3a087cc93c327843dd84cd0ded37ae211834893c337ac5458a97094e050c5498ee714e6382c53d836520e21acc10387c50466289c4f089b31356322c5f98bbb194a1b0c36287b70d121a3488590e70eee48cc4c94e0b9dce050c5498deb15162a5c04380850112382c8388aab1e1a45443e189ad18fe32ec3598207139a4ac44018aa6a563307c53f8e7724113c366f58a8b152e050c5498ee71c16021c04280890d66087c9e98a8f0c763c32838c6451e1b1f1495889aa9d2330b466b4deb82862a4c54f86e90dba2a8c5398ee71bd60d4c1b8837b06ca29dc5378a7b02323ae435981ff26a937ae54f8e911bd629da75cc11906fe0d326f5c14315263b9c6f54e91953e3b9c0a18a930dd21b747488a7b060e)))) (q (q (ReplayFast.packedGroup 6 0x2fcc4d68c7f0b2e16542c98ffd28e30faca34c7d716c13ff64d8875b00e251a410e82ab16b642cc10283bd16b208a47fe86891ee21b02883c5910b2e16544d8859300da01bc7fd820703fe080410f946b15de0efc50a8b0708460d4488383bca8df0cac9648aeea8db01ac13c946b876a0eec2138176a8d30a1438d93510f26148aa33c6e10145519635984910b6a518e3f2946187d60fa4038545f87d6321aa2ec50517953fe60388c871ff1516e2048b06a89f091421a4de18b2237845b1944f289a26ac62589ad18fe515c5b087d7077e0ed41fd9459a30a1fbaa2bc59116c6164c5aa85970b2a26c48078d1118e61fac58383fb0eca0ed41de900507d62d6c0bb876703863d645ac4de18b2237845b0880328ab16445ae4de1a89e51344d68c7f0b22165c2ca89b11bc22d727c2c46d0b813786a2a87890f16378400987d5084e3e12a2ac81f16b61c6c39187d2a89f51344d68c7f0b22165c2ca89b1050a2d6ca279453903e2d82a27c591289e2d8ca28c80316b939261928e490655513e2c885970b2a26c41428b5b0d06164c5aa820304f251344d58c4b135a237c63f87e7289e1d943b38b5916ba1b4c56a945116c23d143d6900f1d3e2bbc0328c30a8a316442cb859513620a1440f8b5aa89f1f9c8c287ea980f1a0c6e18725180d5136a2487c0a8971e5c3ff85710db551262c8944786ee2b526a7c7ed1946353a9c8c2a3272108ae1ae822aa88b05dc03881c507d209e41da4c4d989a3ada99ec35306522e7202fc05f26794d0e02f9342a693017c9a4534f80be4d3a9a5c05f2695002e02f800aa3d7017c8f54c8780be321a91ac05f246943ae02f90ea9ff7017c7fd4ff380be3fca802c05f20093fc602f8ff08027017c009401180be004200ac05f00293d1602f8f448eb7017c3ad4f4980be3d227afc05f1ebd3e9602f8fa4996f017c65b4bd580be2f52607c05f181d304e02f8c128097017c025404d80be0132602c05f180901c602f807097a3017c5e84bb380be2eca5e9c05f17a528661dd83b5038a28625dfc233177d510e10a8c1b05460c42a20c05f010a004400a801300821b62a1fc78312be1b4425d80868c4b1cec38e462180be18943108070a87b065c916543b85ea0db494d53838d064e0aa1cc3bd286f06440bb5435856a0caa89dc05f002a44ea794c05f0cc619947945433903220fc17b8a92a8631c946bd542f80be3d143af542d88122e52a15c97317763704a14c7b70679509e1b08ecea84b1674090542398c64c6a9a6c05f26995086159941f833e0fda196c2b7056a0cb2a0ec67722c244caa0dc05f0dce13e427a85f90095506602f8bb30e35505e02f83eb07d20eb40388bd50a36187a89fc05f002a44faa0ac05f00161d2c7b04ded80be0d3436b8ded0da5504e3de8b129f4f10941da82d90ffd25c60e68fa6919b12942be84dc91430d5c119868104261a7c4b3897117762284466833904b610e4188541185ba0922a07cd21108150363f9940b9c564f82a04c4090fe5501e38f871905b20a1aa02c05f0026004400a894aa8070ff4a00c3611ce54ffe08580db10b621929fdc2d7050d4fbe2b584670a454fa600d851d05114f6608e8350a7af006409153d38f321ffa7f0c1c31fc14f0e36e86d2a77f1b8436953a182d60eea9cec76715ed4e5e1bc8aaea71b2bec1b08ae6a087410c06d489190062be2446c89111194dbe2378d20a6cb182c30281b125594c9e3228e1313a2273c4ea8f011a0e31fc4b085a70b52171c3e987d713ea11f40c484af0e6244ca732ce650fa54b2e9ba87d2a56f0a9c17752b1816e057293bc2650e15489e6258eb6a443091c36951f991c6273c3fa51f59cca207a8f9d28b1a2a3fa28f2c7671c2d43ee62588bd0fde1fac30282cd0ab6353a7efc6831fbd43de17d9090a1a72ba417d8ae6a17b201457c50978c7619da41ec3551079424692287d2a0f72c841098acea0e30d541b48acca0570724216502180d618da804c1df06be04ca7f0c0c102e93c565738aaf15d23c2e1af83fd22a53bee6898af89df3017c00891ea9d873b0c5a44ee78d021a6a761caf51ace2afa746c64718ad397e2b185390b15395606b836b126539461de8203049538de78f87b9095e12b446c8e72825f0d54179810301ae077c5f388cf025d382e02f8013002a00444d24e0389f613f42a084989be71c8c38c8fd89bdb07246024de585ba021602f80849bc31c945ad877d16b9377602f86692012004c0089337007e00f41a84dd786de4ada5fcc37317f1020618380809ba30ddc7014dcd8b224e826d9c35f27392aae1798aaa954f1b7c5534db18df63f826d1c3591e151e763948dd08f37017c0c780708c671e6c04a879c8c5f18bc03686329a431edc9934067804a019a4f4c02513d134761ae922699df00e49104ccb860e013a040c7e70101315e01b9090986f0bd48fc4c3186e2375a555c3591bd92a9e8b690fa9547283c84b4a1d86d2287254fc36b25952a4e1b4907a95171d348f24a8788b24082541c45d205529ee3448da2942302845084a77807247ca537c2d521ed28961008a24828703048fa40a9900a2e02053c05f0026004400a8962814734840444099818249da044c05f002200540098a5e810f017c6654085802642f2030cb9b21fa2d8202fc0991506050c54993650112021c042806122a2) (ReplayFast.packedGroup 6 0x4e3c896d12d171549ce5ba876716e5327ea8a801b193e1bbc3748496993f545404a80930036005c1fd950b0dd61aa436e849300da14ec9a8953b2a1e18e432e880d1d3e1f9407b8435077e0eac1028229068e0d04a4c9273193e55148b1947f171549ce5cc8ac9202649caaa6cb992a973afc5a9550faa2a542c37585990f52543aaa2c7bd170554ee37586630f121664a87550baa2a006c236849907ea125c03793510dca5514a85953b044e552674f880caa7754ec31c952707f60eac1028229101a3a7ca9f8c9f0f7a2e2ca3f8b82aa7f54fc57f550b803654541fa87a92a15551e3f689d112d632ac34f87bd16f154e6a9c8b84aa8b198c3c4950aaa874e3c5bd5541a71e2df2a9ecb8315b654f45b9553f97322b945be953d84264e3aa9dc7e5101954e65c1953788822d62a8ac5932a2954d6119947e91430bcc4505533973619145b055298c8a2d5aa8fc64516b1546e5ca864516b95456a8d9515003654a437686df0926547c29d86390cba4d44a9755318d8a2ce42538b5aaa5f2d7491fcb9517022e24a958767247d54b65ca8b8128fe2e22a95cb81094e2ceaa94d51b2a2a006c1fd849907ea125c037854126a2139437395210c7246cc5c98e9f0fca089c1d5820504522e545c08b8916ee1d9ca0655279c322dd43448b72aa4b2e6c5c6947f1709548e2d38b52aa434d443198576aa3f166435495150036124ca87853b26a2187c31983b10d960812a8ec64516bd546ea8a8810aa332e245bb8b912a2f1a0c9c75515812a006c21186632a2a204ca8b86ed0d521b7c1278593040a124c1d8853b0c3d545e2c9801b0cc60fd43fc950aaa2b544c2899462aa27187c1d687e4aa230db41798bbeaa1f1aa400d84930a76150430f8577076213243668204aa1b23444d687bd16262b146d18b5eaa17164c24c84970a8213942bb550987d601c2a83c541092554160b5819b0775540e6c880daaa032eb419c54ff80e2146c7f854fd8e361cf47d293a1a69a4e82a7dc1c903860ef2a7cc2db086953de109836904bd53d661993e088231bac672440f881e10445d441d583aa19e40da8132a9e708c4a78c76b0d81532600994c8a9df0c0c45f54ed82b62a1a476c78d0ffd1076476841ca083055482054eb85b60922a74c3f509f1539e33486670109539623d8f02a9c7044c1c654e1838e0ef44b882ab05114f66a5b86670ff61fdc6ee85e3848e0d449ec85e31fe952de2ce94b70ffe532c7ac859b007e0d42a5bc42908561fe4a5b80890b36023aa6fcd7929bb21e40ae54db90062e02a6cc42908560052a6bc42b02360d42a6ac5710ffd534e4018b60a997047ca4d53d9a5ee0d449ec949b299600f297bc42b25ed53461eb8448a99f3f240a354cd89863d2420f84210111532e26086daa993004400a89a0a98f15d40e682df002553166cb82eb04c544160ec9104a98716742cd89a0a9831e443c78ef8a97f223c42054bd823e10ac7ac859b0b3a022aa5dc521280d49de93b83b4a97313042618011008152de1228013296b1e5c7dd54b3802a004400989b0a96302b408854af90062e1241cc3c71072454aa56c7930ffd52ae59a8b3f1b862ce2a54cf3901e632ce035822482630dec02287c5196604c2a53c37b008a30d2a52c5650989528e1778f4aa943087c194549f848e52762148348a9371e5c3cc8ef8a9333f242fd814aa92f108c3ff549599a219ea959c76f2565470e94a91c2a0c71d9c83152a9a5521ef2751c0e9064d11063228ea30fae11043e089ab136a312c4b08e4b9c96335a220c645086e110474e8cd69d4719144e189bd138e32ac62589611d4522363d987ad057109461eb81bb088e0c446ca8251047a223410c548588121aeca42549391a6222c3458e72a9231c844ef8a6ea91f167c2d08962a91b111c6618310a9170e0c0254fa387d23e8aa44c3bf07823364591548788f641dc84b548594fe1fb2a41c2ab0515520621493d2a8ff1d9c4148816a8fb1d0c36f90510da64fbc1018720a8f73a743f750558da6415436b5473843e1aca913d2271379512602584f6979f1644a24947316c22f3c7678b1ca8f30a040094d6d9ada1efaa3bc36d28e151ce2c8947316b951d610d83ed065551ce2c8859316aa2f3c58e880316c6100c98154718f7e26b465d8d7ca8d31a2494d54578db61b4c37084c4a89b1a24a1d51079006013a7fcc2450ded37866f083ed07de3fe26f0c32b28de16dc64387e4979f51344d688df1356312c2c88bcf220e0efc63f9471289a26b446f89ab189616446f08b5728aa2f3c88383bf18fe165c2ca89b128e6515ca345473840209e47fd546d877607140bb51078b222d8c2c88593254e2d527fec6390ae21fac36d876716b12f3ea2a85911bc22d5ca2689ad11be165c2ca89b10b262d548838bcf28da01c47fe83b5076e09fc0a8816500261e243ff86390c0d3ff62c88de116ae515488385930b2e16544d88bcf28da01c4a2689ad197626ac1fd8423084e109458380130f123ff4103821f15de200c4f083d716c13ff65dd85910b2e16544d88ffd050a080c5ad946f15de0bcc45f868927862d62a37c0ef06553ff61dd8205031e08a4a374bcf8b2237845ab9455220e51344d58bbb135a32ec2cb859513620efc9a68aef1ffa0fec21183ab160e27845e792c89ffb0efc2c88de116ae5154883944d1366)) (q (ReplayFast.packedGroup 6 0x4664053913b129e0d845df95670056031c8a895d1a69a0caaae3c5932a26298c5e683fb07ea55b42d095c92ba21c643fe8575002a18e424b808f2b8e574e37786e70f45574616f8ba30119572630f83b10e3d56de00895c2aa27164ca894e3f8dd238faad7c01122760054ae2551394c6544c5e6846d0b3e569437695aeab57168404555a5ab7656942495513979a298c2c983f52ada544cac683f5002a1264ad2c06f280d544e16f871894c72f3453195ab2b4a561cadb87e507d20fac038853b091a121ca8986390ff65722adbc5932b6d570e4d086392b8556de5e68a632b6e1ba4ac955cf9c5631f2ae6d58d2b97005400e55b7979a298cad295872b6d571e4d18bc91341570e3f78c6f134556de35486932b86571c31c95ab0b3e56dcae4c5990b42023cae486dd2b7957264d089b1133e266c8318962ab8f56ac23685a12b46187c2cf95872b1a0eb44d289a313521ef4ab38cab018e4ae41959150ab8756ac23684252b86198c79480150022571675f89a8ab87108c21295ab07f611b42d095a32b1a187c99b80151c1644ec1d683611352267c3de89ad135626dcab38cbb177620bc063832b22a20bcc1eb92c92356570615f8250922f2e645a08ae515fe2e1c5b18ac9094e245c6ae517d96722b745bf8b5b22fa2b02380c701074156fe5c68b15170a3ba4571535796464d5c56755bd8f420222addc53b08c6124a83ecb0720fa2b52ad2d5ab179a5694ac38432ab732ca457d82f5074556de375880aa2fb129c8be55b597322e2c59e8b5f170631f42538e2b14f5449689289e6ab4b164c3fd95a4ab672c746fb8ab2ab63167cad7c5a12b5b26a475f89a2ab57024c791956ca27344e44d64e1f85ea387aad4c04f1659423e17a908e987730ec4fb55a5979a56942cf85a12b0e022c21655a7812a10b2ad2ca630d522f34215859f0b4200fc01d803d2b460d3430f955302ea01b40c8818d0926466419584f1028e0e32531c59314c5568e7918463011d41ee83d8ae8a73b4e7457a44e589ca5672a85d50b1fd1567623084c4ab1f2e343b38b8494c7298c1fa958f2a261fec5e6859f2b3956861b4800eab3f2df45c786832a7d56762cc85a11fa1563e5e6958f2b25566e008801cab33273c3f755978b420072acac03d26a9563e5e6958f0dde167c24b558fab1e564e2d095918b3e0072ac7c46d0b42167c24b89a51346267c4aa86e50f7a2fec6d8558b86da0d545895571a6da3532531c3f52ada2f34ac5843307ea55b4ac68a632ae156362cf85a1011d298e00a801114c61262ac5cbcd2b0d554e05e9552ab1303040919553029d561e2cf85a1011956167ec87d49fc73f8c5cd44ef96562bf45158ae2893713bc2a0849aab074e3cab7558180da01bc1fb557f89ca118424b557d87ae2bca5e6c59317993e3e5c08adf16762c445618f8f16b917662ec84c4aa1741a48da4c9f938a4a2a5e6cc9f0036542c5e686a919ea55e40098171039a187c791851b050a124c38d86e10dd61e8aabcc2db2a1b09fc1024cf5884a109c0094bcdaa16327c00d83fb08da12641fa849700de4d442728cf5039a004c043827f084a107ca868bcd0dde55e431c9527172a55bc3f789d112d61a6cabdcfd917252f360e68013084a09fc0438bccaaf33a7c9f3557586ce1efa5e6c3fb26a22f34aba550d84fe18e437286e7040a081ca8687ef13a232acabbc7bd172154365be8b8f2a2e2e6267ad35107f6544c30f81710762004c04382df084a107c1028ff5040e33d43778b952a4e5434ab7cad916e62dd45858c7d2ad738ac774550d8d3e259c6258b8118fa2e22a85cc9f2ade139427984f108da542c35486e1091a1bb4375956b1e4655cc00981cd2ae6004c0e485e52a1a2042aafd51b0fdd5436ab98013037e07241fd9569049e081413d807110261f9400583bf03362be40a3950d18a632ecaaf8b4f1b062b12aafcf2b2026458c18989b7105e557cabb80d7160a2efc5695577955a2efc558557385be0b5c38d550b993e006c24c83f52ada01b400b81750c3e55cc2cc867299eb549c67a938f2a1533d667a8b98aaeb549c31c950b0d3e259c5f48c4b13661fbc3de8b98aa17542c5be5573802e05d4ab8c7fb0c3d55be00d849709261aa429d956baad655b60e681c50c3d55ae009808705ae0812ab4c42b0852004aab2c093012a10caaa9c18f02e955460278b2a905b2d8c5c3882d1681327e2c98c9e999b0bd46664c9f993e0254049801b2aa21aa4aa985130a3e466424984f109e61bacab255679a4e1ef2ab2c01707f6204c3f2800b085a520c10283470682558caaed55d1699558e0a5814d032a03daab0c6890d81557e5918af5231a2afaaaecb2715f209cc561555b96961a245a45559969a2be46c18ac2aaa7327c04a80932aa610caaabc28b040955563de8b8aaaa755443548c9f012a024c00d801707f6198caa7815102ea01b4035818f032206343f2919909260cac27884f309ca13bc37086eb0aee1d943c9828b040a08a41278347068205345c98b9122c626b446089ad1366314c5f98ec30d821edc3448f3707462c92aa8cc9f012a024c00d801709320fd403681750866553e331861e993f164c64f5515aa4e5452aa3cb7516ae2dcc59a953b894e29eaa8ac69f1b622bdca87c21315b933d65c58b7917062e5c63e8cf51b61542ea93954724e6) (q (ReplayFast.packedGroup 6 0x2ba2b3ccf03191d57b66478b26913b1684af5417582ea2274af686dd102157b644e967902ea57b4b3e8b992cc31664b30567d913a59e40ba85932bda11b4aa5967b8b321ef44d58c4b194a5844b3d8b1916462c743228d58acf7100cafb8fe8acf359e40ba86dd113a2042b3cc175113a57b437b8fcf0b2656eab3bcc570d8559361b284a72c9959d63b38e46ac9b59343e15673964a2e3456e91b5158159c60d98ba8acdf41fc5d34137869204dc1a8566d8ece311c662566b88062c62b34d6692a8a1ef45c58b3d20c62d7ab34c9ad1356314c62587eb2cce1d9c2d38b48accf169c5a54c9f8fde599c64f434f810a3be41a756678ece55c27f2cfe5164d5996063832aacc72c9c0408af88183030401e50efa1de2cb2b30cb29080656d2b2ec1cb2cb9597ea8e8b98acbb070c30f55ef9d6e57bab2dd61706a2072c30f56598806595e3228b1cacab0db457f55a5ab76124cad287190e3e58dc03680172c72024c3d1565396b237dc55f562586a202147aa803eabc31ffcb12861e913b227440185932bc1227644e960f102559462d38aecac1f1994b074c39987227bab27c7f72c8922762c9889cac9b26cc5f98dc0ac97129c6e0507d963a2c1c1fe907cac872c0c6ac8b0c913b05d43fe846d0b42227498895af0f2a5716b0d9586ab5f44ec00995c4913b16642d095af113a204a7aac24106a12276354846d0dd61b74249806d0cc618e444e95811eaa590c5948b8b167a2e0c5af8b13094e1a2417d8f1eac871ef44d58ca51d7e57a65a48b431ab22cba7aac0132bd65834120835106a603e4af48b97170a2d847aa8b3eabd357a48b189ab194a172c58e914915dd56be9848812a97f3fdcac3489d8cc656ba0bac89d1022164c0ba957f2c85085ea5f8216ac470ff4588551987fa2c120bac5a10b2612640ba808b113a2044048806f0516024c3fe846d0cca1ffc3cf86cb040a081ca8c4175913a2044b11859307ea581c2d0849900da05d430f957f113a198c3fb96450de1592617d8b12ac8f0bec471564581123fd452f5643913a1ff4b1386f0ac83041c677563f85f63ad2ad9d5b3160158f605d803cac770e2c51d563982ea51e42ba861eac6f1c6416c871eac6b0d6c1b98ab0a0171e548055633802258c6009801cac5f2d4457e8d83158d58b604887a2ac572c9c7408af8ac531e5413b871a82df05bc045562791da3ed433287f7141a1c6c16a8088ac4b15bc791562390262276b0e889cac4326b4460839eac3f1024580561d8b260fd47e750a5a14a0e82b0dd4790e35586613d871eab07059c0b7958300e1585e0e1816f06a2080c04554e386a20d24a71803cac2b404c84656138ef61c62b07c7fd2611560e863808aa273554c19550d396c22e146ac8b3e9e573cac869489d8ffa11b444e85930b32168469e8499092e0fd4036806f0dca20343f283bf1e8244e430f86392a9a584c11491751fba274465595450f7a2b841198b12a2eb0d441a4837f1f9944e60a881751fc202440d1808b051607a4b079139049e584c10282072b062b848ba8b12ab07549cac1938f2c15583e1a8834b04520d4c1bf960f2c27584c5c58b8316be1914a3f56138f7a26cc4d58bf31896584440b8adb1646547c650561196b6327c66b560f9552288c5be8b99170e2d4c5b18ac929ea3cecab38ea7019a0b34677560d86960d2401e82411df144e65968b99162e1ef417d83fd22714b660a78a3f25b2052a7f1cb7d171e2e6c7f18ba5103d582e2018b20aae3100c591554388062caa64fc403164922763fe846d0b2616649848499092e1994401806d09e213cc372889d2b0e078caa19173193e0d4cab85543aa4e45dc120835306a2327c7e68b7b172e2b8c1bf9542ac13084c57e56078c4634f244ec6630cca2272b02c017044945ce5958b9715c62c541b283fd22e5550e57e82132a85327eb028c9f2b8558165c58f371ae5327e3928db117d226cc64f87bd1651580e1099516ac0357643eb881f1e6d57fe5c0876717114ba620f92e8abfb09f438f5583aa4e560caa055fb8c8a2d6a867d0cf16ad57e6ada87bd136626ac6158c4b193645f4afbcc7d2a3d3ece33187931f6557d63be871aabe755cc13e95f18e361c7c28f87a2abdf35a458e55ed8dd62042641cc830f792efe1b28bbeab5f0234ad747fd8b3e1ff2af5c32b064a0dfc07955e9969e2ca45c58b8315f6169c34482f523a5579e17a8bf8abc706740cf832aab8f2c740818ab28ffb164cae386a90ffa34fc37595e2abcb3afc58d55e38a8a4664af0c46d2bbf2e4475f8b4cabbb0dfc19455db8b2612628b9cb2b162a2e145cb917315c557666478b209bb7013c5928b2116562ca483d87251bb5575e377880eabab55ec3e989c312d61a6c5bb489d9c163ca400a80130022267c4aa8725113a3f6aae3c5932b8d57265c88a639abe55ec53155c7aa261ff2ae1cb471d7e2de2adbc96f17d231744d987bd0b4e2d3aa89c59f1a7938fe17d929a979b2d4475f8b9694c731fc3e98b928ffb164cae38bcd07f61ff4a8985a114c61bb424295c294c7544c0e68a632b8e55cc3fe8bcd07f656ec38c8575002a38fcadb551394c6571ca898bcd0b3e1684ae495bb0dd600723feca632baa1ff430c8718abab544c213842314c6571cab986a9179a0fec236859f0b4257244d4808f007e01044d3851b141a) (ReplayFast.packedGroup 6 0x8a4a8d947e9ac3164c2d080f70dda1ba42cc95490f8e1f241fc81e31efe46246f58b5d0dda1ba45c08b3b122f2b7c5618d1d1621126e36f86e7092d0c2e2d085990b2605d460087fd08da245c24c849709360fd4abf806d00de13c427991eb06161f941df9515100658743d49527044e54fcaa28d831ac205c41de82032cb63f8475f96a49ac3164c2cc8d830b4203dc0f18d609b07549ca9f8ae116f22bec5c18b8b2cbe084c1b48767241639026b0d5270b3254fc3de89ab18963584577939d1ad135862c985990f7a26cc5f989ad18a626aca93953d2a1e15dc30d83bd04063ff407c8351028e3f84b528d611b06084c556550faa4e5434b0782291fc2358440b950eaa8b268c4ca8955129e580c4cf5515922e47ac3784d61a71e2854585430b8b26245c1fa8d611f9e245c8f58593180211b4a9395c32b6e3ecca8a896712de22fc62e96672ca20c2cb544fb3ac122b8a6b0d1eb0b26245cabf83f50936168460081751ac24954ae44d618b260fd42d08d6126a258dc7d996a69ac311b4a9385931ac254e65cb8b7915f62e2c1eb96a89ac355ec6b095c2a3d7164c48b84970dca20442c9849900de300424b82270dca55fc1fa85a102ea1ff4b1391eb003953fe046808f011656f248bc5990b26245c27885faa8c750b4588498988122c3248bc5a10b2630043fe846d122e1b847e49585122e26242c986e12b761aa40ba87fd26a2576c8f5d54923d63dfca25950c9313164c60085a10dc2124c03680f70b321ff42369463134626a44ca803f007a538cab3838901ae52644c4546382ea1f942c986e12b761b7435487fd26a220448f5d5d3077a081430d86cb0ffd45f64c0870a922f16842c9846d2b5a16642c9891728c656ec0ba846d26a2577c8be954d2a7259a4b2f87bd135a26ac6298c4b2cce1d9c6b48ebf168545f62c994fe922f164c60085a128c6124c03680f708da245c4d1803b1352265401e808b2ace035c0f181471311245e2cc859302ea1f9460085a128c6124c03680f70a8256ec35487fd08da4d4437b88030f523f248be86390c3648ec1de827f0406245c0a380f92cba47ac7fe89ab22c6551459e8b5f1732418c5c54ffd8c72312c65285cb16b63ff45b14917871a0d2448b95b52bf2458c4d58ca5081256c6b218b06a2fb3f242cc8593077e168407b84c90c3e15dc0b883af2a1a583c0f18229024e051c6a685990b42245cada91632b6226cc6158bf322fa205c0ef8abea8c705d424694630dd6204aac2c9a31352265401f803d06a2559c06b89890712558aab7c28507793dce9a68f732ba13f8658584092add30062c981750ffa11b460085451a7a34fc9a686a90dda0ed41db832b02e61e6c13c95ac9fab2e5c5cd8b8516c22e3459f87bd0d1259b2600c1750ffa3f542d08e9f08da3f8424c849700da300437786e7003a4d44af083bf2a4e55ec5bb869b17d22714ac28b92abc30ed4100968aaa9305c433295e0980305d46009548ad5336c45d28dc2ab472e5c5718b850ece568ab07c01304825432600c7fd02ea11b42d096a92c1e3002adbd5c32b6e1a7ab54c1751d3e204ab53c08b2c6547965ac8ad516b6479458356a596922b4c5a591e5160959be2048b129fc305d43fe8fd50b423a7c3548fe10dd21b7c376919900da5a2c407846d0b3259bcac995d3040a5a94b5355d3875e09fcaf0954f2ba55a9e12782031fee0ef430d87fead4b32441c080f90652031c5ae8b4d0b5624c4652969daa561732b37c5a12c0f4d4400e4fe18d5205d474f8fe12166204aaedc6a92166202aa86d50d0025574e33280129fc305d474f8fe129fe2032ad8d5d30f7a56c44d58229189608144b18d87267d56d658984092b6956c63de89b317e6205cad88b0caba72e2c58795b188124b92ad1c377211953feb0781750b421ff42368c01ab624c24331861b180256ba9abc77d29fd49569a8808f0e3258dc3d14fe182ea1ff42d086f70d5212349a695d1076a0edc3cd827900393f5629d83f5269a1aa41da83b72ba205cc3cd827d04f2568a0bad5a52d3a581c3f281751e82576a0bac5932d3a5694b0381750fca0fbc005853b07da201c3e492550ffa125c3738fd50dce2e542cc95d32a4e546c7f289d11c52222c9ab82fb16213f5664891fd1fc208a49ed861f2cde18e47ea94912a595a8e87e8b58ad435974091569d8b265a727e9c0951fa558e61238348aba758dc38c94070e3e1684ae980932c715a7e4e88fdcad3b05d4ad284970dde495440755a58b265692b4dce2d259156960ba86ed0dbe1ba492a8d3f2b4a16645ca8b272bfe3adc4e88b812d3338a45c48a7b2a562d72b4bc9cf2d2b31fcaf6525582ea5a5492a86df0dce164c24b5695900205d2b49cb7315b628ac57a568f974a1a6a82fcb111e66417c6474f8f9f1e2be292ac59324a957561fe8b0ca4ab05d4236968f0932125c1fa86ef2baa2d34b468b7b170a2b8c57e868124a95a36781967eabab01bc2d0968d040e0894100871f2a4e57545bd8f1316a15a3e23681750dd21aa48cc85a12d1a5a3cb48c5a716995a3e78089c32cfe2e4ab46c06d2b025a2e1958325070a03ca44ec3ed11395a265698f3316095a1e36e8812ad0b2cf45cc8b5f2cbe335cb41cc2d1ab15a0663f967ea44f489c64755e5a7165792799c2331e6559fe3eb83c71a262ba2b3ec3c707ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87ca0385211dbe49541bb8739043e1efc2018c4f0eca1c6cac38a24a4ab16844a74edf8b42252a5f7c80b10521ce4a82925517de2e5a60fcbc513452fbe57d8b2905ea0f3457084031dbe0da44638bef183d3b7e47089d107421fb41328edea4ab202c92a41ab836a06aaabfc203239554fe1e682f507414e2e3469232a4ab56b4aa8437b86e20dec557510f8462443a0d5c1ab026520a6405882917322cb49c58b9a9fab323c59648298dd620a42cc8fd49053202c37588290f7a1bac9c49254aa2311bcb3b55058d4a05d292ac9b317e62c645918b250ece33ec89dc59916393b0e34490909017202c3d687b2991b59bc5cc4621884e108c21280110c41184637587b302ea1acc646821f0c22109421184270b42563489d461182ea1acc646821f04421844761934d0f62152c30e96c3077944ee00a9337014e44ec89f899f13361a242cc957e9d875b0c1da4c8d82ea1acc10386110dd61ecc4e692550446005ca88966d02d654141de83fb0846109cb3c85930712166409394991a9a3234a9f87bd2c0626b44d98c5317e63b0c34491ab2d825b1e5828ae71ace2ac2b60c2f315d6592c565551182ea0eec3d8816b00e218742a55255939a1ecc159821d270e4824ac696bd0c430fec2128427266e029c89d913f2a224542308c6eb0f6605d435987a924aa088410f86212d820c8418d96c30c22109421184270b3e16642d0948f2b1a4cfc4cd803d129e26c4a4c8d1d25a118461de86110ffd5b1659f84a716c154fea9f8b7ead87561c14456c18c2a5aa292ac9cd24aa18847e08615077549562c990208f6705d440687b30d665afcb57859f2ba62f548b483eb00e2146c2d09254aba70accaf995d322d15abe3d495fb939a1c6aa8ec421083e004a3d9c811101a05d435982072d7e2734a8e8aff17325abc10e81ff17aa1f943d887a90f660efc1f58a1500e22c5c2a585132bf65b02b57c80d02ea1accb5f89cd04460acc9c3859f134157ee210841f2991547637595fb10532e0c5c58b3d0ece1664a8e882916bd57ee0ba880d0d665afc4e696af043a07fc5ea87e50f621ea43d983eb00e2152c28996c107f616648b189ab1896326ca8f8c7d2bf55b061de82e102e2004ab57c80d02ea1accb5f89cd04460acc9c396aead7f3a7c1108bd4ad5f05d440686b30dd6088c15987e50c46458c4d689b3135626d46298bf3189625842cf899f1336258c49688ef129e26544d48a7b102e31f420690d72d5d5af611182b32d7727341da56b99a321fb2b5bc3bf24ed486690c83bcaa272734a898222ad6b004489d56b38f024a02b58c51f0efe1c62414c82919f5543ea878b389cfb1d9c73e56afa21a128462b56ad84120bdc11681fca04301bc81056ababc657aab47d163135632ac625968ead530edc1dd82d7051132365c18b4f15c22cf457d8b13158a0d5c1798233191954fe56e8b0f046654fab4cc6b30b3e087c4d1568f8fda4e74b478c7d25722e12b47d2b9171959e65c28ae3172e2c54a888afcacdb0acc1fc566987ae2bb2a89c2b3077144e65c18a7b1715228689c89c28c6f2e0c57088a116f105d62c986372a2605d2b2dc3d715f50ae615c824aaca3002caf5564d880643baaf2cb4f2cf22ca2ad2cad516b22d6c58382332ac11ff6af28bcc8c6f18dc2cf95a48c6f1ff40ba86372c4f2f5430a9216ac3b02343cf46378b2605d42a287fd0c6e05ac0cf83b6ac1f4d34b45560995a608cc58256079a262bdab01cb5f1cc62bbaafcd5610d8a129c59c55e1918e289aaefc6811989576e34486c2aba757f430b9216ab93010401e85e4ab7b2b7c5c08b11046654b2adbd6632b5156d658c8ad1166e3ccc58142b985aa0ae2450c8a1162556b6756967eab0b484c4e1557fac9a26c20bac59f02e955661c196a0aa93552457e554d8aea1e82aa4cb3f16a22b8c5bd8dd7158d2aae5a68b5d16222aac561513992d62ddc89c8fdb15ed44e67ed90ab15b9003e59c8add15ee2d2c0078ac09d1f3a3c89c55458d065a3c6e1553f96722b74a538ac0aa7b312c6528c9f16822d8c6ac8b86993f327c3f5553595da084c56942b985a20ae2a90d4630fdd54566888b0aaa1f35645ad51eb9a222c3a5efcaf916ba2d345888bdf15854626a9a89a69ffb0ebc38f4e41abfe1faa6c1c409161d30060b883bc89e3084c50a44c98ae215d436d430b84f208120bac17518021ff423685930b420c2c24d84c907ea13c49a89637132a00fc01e8955011e022ca47894f06a23902278c4c90b261264600830b092e1bbc27984f100da0fd424d85a10b321ff42368d830f924624b2e834b2ac63ff28c4c0f703c6053c091834b1ffb2e047fe95ff2a361fac4e88f012ab13ff65be8ae515fe228458b4e4191424cda6c1c30b0b26132424b86ef09e613c424c806d093605d460087fd08da552440095270b26168407b957b0f922ddc0f1869b029e25bc62e95588993164c18585a102ea1ba437695bb2c0e0c2c2c986a9233201b42cc849b0dda56ec37485a102ea30043fe84c910021f1c3e48b8901ee39040f1918902460d2c6b08b812d322744a318c7c9ac32e1c5728b4116c62c5c68e8ac889930c2c2c986a923321504037806d0b32126c37684c92b761ba40ba8c010ffa565c6b085991712360c720c1711c82187a6c1c59917022e546c18e418c7254ba6c1d5212a1a) (ReplayFast.packedGroup 6 0x391c626884cad9b19243258ba9119620fab65c2310ee64f825e6cb5108fa2f32b64c27d00e15b0e4d68c7f11955ade63f92aeacf700e401b86c29b130a346c4539f85d64e7ab3cc59916ad3136486800687230a3437a8c4d07222dd456e96792cf655544d58c4b2d6e188c3d68fe91d3e2c92b5bc9ab18962e345bf87eb0ee633f45098a59153213344d689b5195632e463f896122b23d4495796af80ba20fc4978ba90b024c3c33e567b95ba2dfc5ba95270f7a26ac625967b1fd22c94b578bc8a18720fc47390c317515abe1f383fb1b064d6464b816b02e657acb47c2a927e159ee3de89ab18962d2c5c687ef0fd61dcc67e8a1314b22a644d68cb918fe45649ca931d91964c72b3cc39115ba2dfc1468b751426296454c95270dea13343de89b3135626d44db8c8b17e6312c5f48c5d105e19145ad859116960ddc32586490c8a56fc3f68773109a24340039103272226e2adfc3770c9619243f4840b203a391c42689b904220a74151883704c6276c0244007800e08b425886c2a72b11f4397869a87233134146839116e644ec6af932f170a23a45e4532f98fe207a857c7eb272a1fba723c64b220523a61fd89892ae20f9c9ac8c9702e605ac65b8e9f17aa188c15496aa8723313414695270ece56fc1c88e4714e228c4474836106f22b3455687bd13662fcc40b82291d72191456a48e98ece1efca7a89ad136626ac5f98c4b14f631f46c3855d081606dc0418895047607d44714391aa4e0ddc1c84887997231fc9ef43918ece0c1c30187bf29ea42344d689b3135626d44db823319162fcc6258cb1105e29ec1c887d1110e014c028809d00aa026c04f8a7921d2113c75b8207077e0f8453e9289064a23a4063837f026a4cba443cc7d0aba2604116823304621d9c53b88a51d6e221c47143918f7e26ac62589b317e629ec4d689b7105e1d9ca7a908d0722164cb3c4887910e016c13890ae872331f40db855d197208b411982310ece36e41fd8981006e0c1c30183911752027404f8aa5089e3adc39283bf24ee29f21c8c98118fe238c443838f0722370caa1488791fa229444356798f7e26b463f881f16a156fe1468ad90ece0ddc8468d898b3254a2626c28d2a4e31343e88d89153229645098b7516fe2bdc56e85931696015e10983710f7e26b465c869f08ea30c429b89b317e6322c04b89b7105e26ac6258cbb2b7e1dc402b840d2cf1015e1b88849130e1cd402b944305f204eab3cd3910e6a261c4c68849108a4c3cb0ac3d5089156fe10983710f7e26b465c869f08ea0dc43df89b317e61afc36089ab189626b484687ed0aba06dc7278c569b130a34a938d8915b62bd45b98c310e521c9c2c98b4915ea2b6c1b88b7304261efc4d58c4b135a32ec65c8a0f14aa2a54b0a876d2b7e1fbc20690492ca303641ea8318ab7f1db43b787bf135a32ec629864b2b7d58563df89ab189626b465d8c53211a1fb40db840b0c9256fe5078a55152a2a8c88182f7217d3626146859322c626cc5f988171356312c63e82c90ece585453d855d191626b44c08cbb1972404ca9386032b7e339c6c48a7515962bb453b8ee9203a100c6dc88a511fa238c443c887000a1434384870f0e520b126c4c2c9036e157401b879d1b1229c45698849010610246dc8d79112a0364014823a9b131e74164855d238a100c61882131b1156fea9385992b7d580e483847ea13f1dc484f55bf8ece282c5488ad915e62d5c1b887bd253642344d989ab05f2327432c8bf3102e29ec2568c56ab47084c9c14ddb95b238c45854c4d851a549c301968f22c626b44d98cb913022fcc6268aa5170a2dec5c6954315c6568cac78afd102e29ec7d9838f08161e74618855d1b1329dc34f8727114a23f422982c50a1a300a626c28d22c626b463f960713662fcc6c4881704521d9cb0a8c4d13025a3c1fd952706920d441c681191bb654a46e187252d6d362657a8d8916e531368b189b317e626b463f968f1fc2360c40f95be911b2e0440b8b8890170ddc1bc8aac8f672c8c3b38b24851b20446268b99101654143a587b32b52580c146482dacf259ea146cb8715ca2cb41bb86eb16821f144d58bbb1e662c5c4d98bf32b521d2c5118aa92a0a2e3c344828d0fca1ec4005854b0a2e16643598b63105a087c67d89a10b261da40558b532a9654f415cc46f1d190a363a5862717aa18a4311800b04425944446832b002e0064146963d05720b5c1a8567b84422f548b4567985661d0410f800b0a36501ab3bc2212cdf2f543f256619d6e2c6aaf8cb2717622c42626c811101654143a587b3189a57c4b01c6b30442087c5ea940722d2146c00555f1abe2202c3a587b30dd65982af8c80b0e961ecc375967aa2771664a8f4c4d90161d2c3d99505189a013c5948b23164a404c3b3908d0c8a44ea626c74b2d5e1aca414c0f90699202e40588291729202e40588291721202e4058829189a1ef2abfc113007931362cc89ab189631347f487e92abd202e4058829164d3ac6353874326913abe34586be989f472cabf82412be12fbe2538eb11d5d20a6405950510521ce45f78c4f0d66088410f94070a4249562d089a0989f2e6c59687392a0a2bfc17a83cd0d662e645728aff06e2081c6364bef90521ce4405950517de1acc110821f280e148462785a11345313ea828bef10521ce435982211016)) (q (ReplayFast.packedGroup 6 0x552a5dbc7bd13662df43408ae511062edaaa0c627001656a2484c85118ce015c1468b870b2651843a8859f0b42268489c8b9907ce5954484485198ce21447ea8057165a0a345be8b870d022e643118bd516a60a3c3de89ad197256a4aa08db90dea2ede3de89b7105e26d44b089b317e629a45118aa9099a2b941bb94f32dd6391c0ee83c50cfe2edc2244e479af220fc424892703ae391aaa0cb99051e2cb43e88b870dea2d4c3de89b7105e26d44b089ab177626b46298b7d0d0229a45118aa9099a2b941bb8f33162e567c23e96cf2a8216bc5648207018e5772acfd59f22c207741e2867f0892154c1ff8bb788022edaacfccb9108a263439a911f0d3a11d4103806701565aaa428cc6700ae5c144288fd58f5a1f92484cb5317322e3c3df89ad19722df46dc8aff0f3a26d44b089b317e6322c65d8c530d0229a45118aa925e24434484485180ae2e3c1468b7d170e1a045cc8a6914462aa4311862717aa2d4c14787bd135a26cc4da8cb91976322c5f989611b72214457f965521c24bc4484cae52b3e084ca7984752dd65944003c6811af220fc09d8909178e249cb578647000d214602b8b5317321ef44d68c530fa221441dd82a917e25742428c057170e0a345be838f16a60a3c5cc87bd135a314c65c8db9060e3f5434081510dea0c1c3de89b7105e26d44b089b317e60a3c1c78a6914462aa42668ae506ee53ccb75970303ba214422480c707f63dcab81cd79107e430c4248927036e5abab75c7690d7e1574b704fd594462aa494888e698cf015c1468b7d18ce270cb8196eb1fa95c1e11494f4add71eb45cd83bf1b862e3c2cf85a113420a14b755703ae063f5602b8b9b18ce270c7ea570380ae5c1414680572e055c162d0859f13420a147b383bb038a05ac7d296e698cf015c6338b98ae072e6c5cc8fe71add314634f8c5113c10b5e16b83b6ae030bd445f56ff82ea152a6f4cde90c3d5bf646c833eadf7234419c56f98e7605d4b749166adef16844d456f583be036ab79c3c106da111ab78c64516615ba628d96e8addf028404d8a89094e1372823c30f0b550f3e1e79046addb31bc7f44d458eca3512b75c7a90e355ba63d8854aadcf5ac4b738012a977006ca5d56e78f02586ab72cc8f16455b8e6478b18a743323c4a551398a364d4260fc6370a361c7a31bd3a100e112aeb59801280af1eb402b828d0dea18dc60f96e30b2612aa63dc3751b9512ae5c58b830ece1fac4e88e29227225ac570947f045a08c45948b79099a2d3c6dc8b4f0ece1fac4ea896113a23c044e98aa114c2286c63d888322c2208c420885f20b20c0c40e8475095616ac6ef80daadc75b8c2c8965eadc72ca45708b79169e2e0c5c587670d022a845308a1b1c2e3adc58989d113a6275c4b588c71c52220c4178db9145644e440b94f315f61574114965f0c963ae45d48ac5107e0dd41e28dca983f164c02b8b830c6e2e2c3b3880d15c20a3437a8c1f28fe1fac11889d113aa25ac714896122722d3c5bc8db91542298450d84cd2dc62bec3ce96e0adc72a845308a1b1d3e2f5414796e1a2c219dc41f85512da3249cb574c1f80ae5b8231bc59300ae0a3437a8b83101a5b840ba96d115c22de431b8b2918f63fa457d89d113aa002c8b388d312c22f543d48f33218e2c4c60f8de39c6a2b1260fc37f064e0c9407182a9183d18de02b880d051a1bd40ba96d11bc62becb7084cd0c6e542420f84212d625ad231bcae116f22d3c5c18aa114362c4c646863704660bcc70b92c908fa1dc446888d719762584549941c9bc7002c8b38bd50f5209f48638bc51bc55b862cc965ea63b102c98e4ddf80ba20fc4978ddeadbf1dc425786be9bbf2ea42c08ddeadbb160433b56db84520d22b6cc421083e5ad2b57cba90b024e1e0eb867a9bc74e1c4d14ca18e5e378c9ca4c4da2b22e9491b40578b26015a474d34d1b1120ce14780708723027404f844c80af0e4414686f5189a015c56d8b7310661cec0ba96d10f7a26ac62587ef07f623a40279509164520ce5078a55152a13345c288330a561ef44d689ab136a32ac7a88c7f189625843e987eb0fde435c650483390662e12650c731059a5aba419c7bd194226b44d58b2318fe312c3f783fb1cee362202bcc4d051a0e4437a880d0e7605d4b6880570f7a26ac62587ef07f65424b054057899a015c56987bd135a26ac4da8cb91896258441956d7802244fa419ca7114621a043f58cfd0ee620ca02bc73b02ea015a673c5510ced015eb6880570f7a32844d58b1b18961fbc1fd950880af1a041bb87bd211a26b44d989ab136a1dcc65c8c5319162fcc625896119ce59ec81e8056ada31cec28d85870c4e152a419c6790cee4c3c42489250b0211f429a869a80af1fbc1fd8cfd0d021cec3e886fb099a3284206805710665b44b6ac51b2da7161c2a556d1a2ce2ba4a84cd891f4654228b3c00b0fc920ce424883306ee2f5433c8dd1051e10fc02491030416098a89bc9250b0136261db83b502d65b22626c28d0dea362489d8c4d0c8a459a626c3770f7e313489b56cf936a25844d68cb903be34a433f85331dcd31364da8961189a56fe050809d0cfd31362668c4d135a32e44dc868113662fccb3d8ce7136e20bc6458c532b7e4e42626c4cd1899391e2c0867e989b26cc5f996cb0d0259ec4d68cb919ce314c32286490c96) (q (ReplayFast.packedGroup 6 0xac12a8425084e5ad42a683fb179a2c4c5cb8b8316f21a045508a6114361eb42c98b4f2d622e2c392881f1af6270c4e389c912d63c0444d88d31c5225844179395270636c4570821108ea0d7411994f3067e0ce405a9293000d095602b880304a93d967d296b084ab00ac5c18b7900ae164c5cb8b4f0d022ca41e387d7138625ac9ca89c712c238a46838f01137a298450d87a904aa3d945af85a70b5211ec23a88bf185e02c41808819124e160498486390ced09563d68b97169e1a0459483c70fae270c4b59395139220bc4e38961195638a44698aa114c2286c1fd95c315c23ccc8ac8b13085610a4b5a854d2ce25554a7993831c8e077412a5671adce5632ae1d4e50fad47ee7998b12a1bf0f1c63f88c125160e8439190dea2075bbc5404ddb802600544aa4bcd88464c22015d103071e00aca9380571006376c31c865f23f60c1c2c987bd135a26cc4d589b5136e32e463f8bf3194a2584417903d0dea1334b4495c3143e29945c28b7b16c22f3457191610b960ddca798c2f2daa20fcb3890c2adab1ca44dc55c3903e282c5288b7315b2570c5ab94f3119619dc3eb87d3185e14cc1518e46ad131ef44da8961135632944d98bf3135a32e4a938b7516fe2e345a58add16b64e541bb970aa5e35a2459a51fb80ae376c32f8639100600aca9385930f7a26b44d989ab136a32e45f98ca512c240f48fd84cd2dc64bc450f8b8516f62bf45b08bcd0f3a5c22978c7bd135a31fc40f87bd2daa26b28fdc7bd25e226b26edc05710061ea4881802b2a4e525c37a84cd0b261ef44d689b3135626d463f8c8b17e632944b0859923f65c3c5058a9114a22dcc56c8b7b16ae376c585837729e608cc3eb87d322163c1c465872b1c8d5c3e02b89b512c226cc5f98c8b135a1ea4a4b8803265e287c5328aa5170a2d845e68b1515c60d84a7982330d864b74256929b11720bf46908cef1082191c8b051fb936a25844d58ca5177626cc5f989ad18fe32e4a938b7516fe2e3454c8a1316962b745878b5b06c24e548ac82332e161b0c2e2833f119610148fd570d85e6296ab74c6c3066a22fa978d6d525e25b8e5c68d6b15ed5b565bd8d6b15e54bc663f881f16a24bc459f535796ae2c2c9ab8abcab07560c5ad568996e635645ab536196462c746ac8b18a20700aca9380571006440c31c865f0b261ef44d689b3135626d463f8ca512c2580499e903d143e29945c28b7b16562e345e69161117e171c1808303095a2b8c40e88831081440e01580571006549c2c987bd135a26cc4d589b5136e32e46298c7f17e632944b0882f2c02287c5328aa5170a2dec5958b8d16a236e42cc933d117e30bc180930907f65a242668ae306ee53cc4419293220620fc32381d7124e4d82b44cb5116f62cfcad7c47b1d7d560e5608b0f26af077c00f44ef89de2dea89fc3fb261100ae3d6802aa18f1094802808c9b1326b463f928b135a31fc514cbaf15d100ae2c9802a8ffb35645c24621991e2c02015c0571006015c3fe802b22c626b463f90c729761684b8a96e70cca4c24215967f22e500ae02b88030ffa458c4d68c7f1976431c6c496e902d6015cac186210b42199433190130efa4d5c1df871b050600548a8913f12aa00ac5145583adce109cab7535780ae188433186650ff60ed41418e0b1a2645426c4cfc100ae362403693569b13015c6c493090c42109cb734d898ff63622310c0572612563431050c780ae200c02b95830efa431c2cf9716ab07015c3be827d0e351ff62c987ad0ff94fc6b718b3ea67b5c645b047fd80ae1df438d96b12b5e5b5403594bb02ea4fc43fe933d002e5b9c3328f39261255a41c5533d80961bd403593fb2e1d1ff637a84cd2daa01ac02b877d0e364fc4ad794bb00da5c3440180e92e365b9c33281e12b0606841df85992bba4cf498487bf07f626ac5dd968922e61efc4d68c7f2e3226dc41789b512c226ac65289b317e6322c6298cb90ffa5b94aec87dd0d321a043989712ae3701acac38286ad132d24b448b1aae33323c58e570f80ae4c247b28feb0f625c3ab6ac0570efa05d4b8686f52daa01c486395af10061ef44d68c7f0e321484b8bc5a12e2b4e844d2541da07a5072b89d1c118ee5b94aec8c2f272a0e4464792931c8e025c56755af80ae200c3be971300da05f403583e502d623a431b92f319b20fec2138719050a168428f8521134a26a44b1803111de24b44aa89a70f7a1a042cc8361135a26cc4d589b12b5e31fc5f98bbb194a11f423a9237185e21046908e72add305d4b748070ae275c340ba86f52daa01c402b877d04fa53f2b86c05710065c32b88c42719ea005400889a8ae1f17fc27b570d80ae40843be970d033a067c38d93f106555c368109356ae1740f462291592e1330bca0e49dd93ba2f1ab82c0d113d136f66de8c7cae071a0460d89e90d355be672f858b0ad21c62b75cae906e62acaa04c64528115abe3408dd89a3f3adc68f8b00ad572ecc3f2565188da1a8aacfc7e10a95015e02b8810aa974aac2568bad06795506187869ea9df0d6c6c64c67850a081260fc195032e0c9a5dbcab3191e2b1a484d4ef178d214639e9138851b08941008c1e80af015c1468b7d10a2242459683bf17322edc57f90ad15c92ede2c9885118ce002c02b828d16fa2e1c48495410a565be45c78b2d17322d4c5db8b4108f6) (ReplayFast.packedGroup 6 0x32bb7c47b167558b6049962caedb2cac5a88b9b158e2bf4bb5d54304e55da62a4876292732d3449c8ac28573164c15c561d9c525874ad2432d84420cb43595767ae121ffa15cd74505722e4abaac3812ecd0ae6ba282b9164e417e82f8ade85731844baa86ed2e8a0e042cc9767164e2d745c48a17153a2d3456f8b3b2a561a24af689c31e02341c714888b0b4e356461786c306060ae2bb3d5051d621acc2d0859f2ecb087caca556b97122b7c588956b2be148fe5ae951b247d00ae3598221043e501c28f95870f4600aabb1c03d18495d8623d8b40aebf3be46125229992203e49144c4f989e30948fe81c92ebb55cc2195755aeaa5d145c9575b870255a464891fd2c1a07fc08a8ba6aeb311145a64ddb8022376a781cb3b08f63c0caf65755ae8a2c9cba28b772e8a1a04baa975795be2c4474988d11e655d56308974507022d342cf85a10d02285c52e8a9d15be0074af681e9138626f44b58f0122b24e542d385a908ea031c4848329064e35e410d958102fa01c26d6c2071b595d16ba28b850b3218444028b8716465d4ea8f91bcae8b164c30888052e8a2e6c3748b2d0dde2d04ba889c3191d5d465a98b7d08f63c04a915745ae8a18443778b3f2a8616646878b60ae8b164cba2574f995a3cca96cc0ed070a17dc96c574d9c5a0cfab7ecd9102060d8cb7e8946ae970da417a8e2699d711ec1938325018e081c675574983fe00faba2c6110dd21664ba28b212e8f54a48de57458dde5cfcba09743ade246f2ba0c3c70806343cae18b42ae7f2c7458d973f163157beb0887672bdd4dfe9bf8cc4974b207c5d28fdaae7f19147095229adb648a2b9ecb630ece2d6ab9dd39d15fd5ce659c876716815ca69398b7cae172d2c3b38b52ac3b234c7148cc52b6918460038611172151265ea86130e9258625e2c0d92e0918460038611178a5ca4a8294492e125874b968bd52e725c2c10f94bf0f3d5cb63ab821d0d6551262cc85930c22015c0038bc52e5254143ff97392e761bdcb9e8c870d4e1d543f0972d0656187c79380e91cbe15aca24573d8b42167c3f286b3043e0c6cad59587007a4d54216573b97aa1f7c11086b2ae73001c5e297378f7a26ac593969997022e24b4c8af8ae6b15bc292572d8fca321c353972cae672e04b98cb111e662b7ab97cb7f161e3ccc56e43f1990e1f9435982b307e15cb60c7832aae57077c5605729800e1bc2b0ec5a10b3e5634b0e5727969a2be472a8ac2ae4b0d8458757239d4e2b0aad3c0932b4d5c8621487fe978b184400386f10e82015ca8286b3105a273438f851b0e361e545e29013040e3ee437b8e5f0b26166430e8613099645a48b19449077e0acc3fc89ad044601c465d8013032e073c08a8f2b06222be2b8fc0af18415c76889914aae371fe41a84c21888e112415e81a518415c668b3851b0e315c5e579868115e95c565908b230d024a6ab89c3c115f15c3e1bf8122ae1716842b7958d0c3e087c7475709812602443cf4fb98f263ee2b4cc6892e015a2673f834ca89317fca2455e58a3e277aaaad23504a939be73793e094af147c52b4bf7895e12b45fb540385f6500a9a2cbd105560fda919cb21284e2c2a8dcc1bf03920532749d64716212f363cf87fe8c23001c40944ab96562c5417d88be854b01b42a48de8800f015c00386eb054a2e0c59e84ab10062e5c5e686390cbe3ca45af95551ab21844749893e979b001c25582a500ae200c3d687a9179a5a249a2859f0e365ad414295aa979b1eb402b88032d625a22255c0571006001c1528b8300ae12ac5cb86eb0cbe2d7c31c8b29167a35648dc893e8957015c40182a5172e2ca45708057191e270c46991fb179a12aa8fdd1fb17052f361528b83000e1eb4b588b8b0d1215342c98057172e2ca45a78c8f138638a468386eb167a2b845508a611436541498483fb179a2bec2cc969916be579405584a71ab23a362378e8d0d852f3664789c9105e26f446e89c3118e3c04a9f82f5221a0da485f90c51b2a09b413790f8895712ac984842b2d6912ae2149308854b001c02b82a510062f3431c86630cca197c3de89ab194a48cc37587392aaa12ac00a94b30022029c6ac899aa467015c4019688979b015c00386eb054a2f3491996898f5a1842919c77d0e724d142cf871b2d620a142cc95ab2966004405393370f7a24b4018899b129e23bc253823306ca26cc4d592a917e62eec6528d59036a370436287b70d1a48cc7cb856110990a9602b880300ae0a9400386eb0cbe18e4b4487bd135a26ac63f8ca527e24cf46ac96e4adc70d4404282412b0d5a265c28ae3167e2d8425383771d8d0a9602b880300ae0a949845671963658248068b04879b45441e69404a3871df439c8254854b0fec00386eb2a0a015c3d687a90b261ef44d689b3135626dc6298c7f18562fcc652882f27e20954b388a1f14ca2a945c28b2b171a2d4457191730d120ddca79842b0852382c2a68599267a1ff425392930c8e470c5d4883f05d609ac9c88d9707860a92b38c0070f5a56b43de89ad18fe5414359859f0b42087cb8a4255aae600ae38d8a250d65001e02b88030056015c12a80071e5255545c582bb0cbe18e45cb8b8316f24cbc4ad893f0e4a2d7c3408aa11436207c2e585c70cf242444e180b5034e25ac677938304162b82aaac7ad2d65001e02b930900ae)))) (q (q (ReplayFast.packedGroup 6 0x30bc74657c796862d4c59797bd8806343aa03c7390d5a1abcadd8221043e501abd8cc8f13865ef4780873900c55ebe459905f009e5d9658e8b2d2cfe19144e18d0726c141be2048d0ea0bf22cc781888d20be41bc1c085a10b3e5d94608506f900a2c9c78188b320be201490d97b1025259fc4e18d071e020cbc446906f15de5ebc1b48ad4a0df169c23686ad0e4647042d38c7715f22ceca9582f5221a356423785cd2122191c085868d20dd5ec64468f031166201490d85fd0f9e0d4cbd8505fa58a201482f573191a65cc2be2cd132f7f1a24922572f91a6222c344972eaf73087c60857b3ab7658deb1b8a250e3d22ce781888d11665eccbdc97bf165a5eacbe1cb1d0c8a5f069d48fdcaf7f2234bd997bb2f665edc4468f0311665eccbdc880f2f7e1ce435686af090a087c2d093a9134248e44d857bf991e5ef64de97ad18960becaf78b16af735ee4bddc5f91e195ee658d979d2f6f0e04bd057b391663c0cbd997b596362c745968ae92cfe19144de925b18962acc54d8fdcaf6722cc02757ad938626f462595ef171e1a24445576795725e3456456f9870a1c1a459c8b3258b201459348b3900a3c0c44688b32f560f1c90d8a9b0b42167cbb397ad2e924b14a4587cb2446123435596f91f72132c27e57adaf5a1ac2bb3c88d0fae270c78085a708da1ac435682b50ebe14fc2a482a52ada5d9abd5c3810e0e5e8290dc805169926fe4df86ae91672014781888d169a22cc4f283532f56486c9a197b195f25ebe00690732d195eae6a1858b0ad2354a90dc4fd09fe486c2b98d53ab4e1ffa459cf03100a2d342fc87cb116616842cf88c5003922ce45997a71e562a7c57c48b3878e354c96085a111663cac1f983a1074609940a897ab0ffe4c443ca97af25a209cc8a857af9e5622cc1e383a302a2049444681cf03ce066430f87110d5a5eb6236968caf571fe4390871b0c2648d4bd4c1a1037e07926a9cf2b0fae270c4e488c7111620bc3448f151aa62b02bd3c3fd156122ce45989c92cfd5e76a8c8b05156e0d7cbce57a5825e2ba2bcecb43160a2adc8a9973f995a21d617d835f10e955ae24e857909e93c0eab58b932ad62e045bb956b2f3a3c0c1c08b270d025d5a781d56b16ee22343e7956b2e7e17e478197a4ae7f55ac5c0956b164e1664ab5979d2e7e0becbd08b10ae7f55acb9f95ecaf4b55ac5a6579daad62e04ab5979d0d022ddabced56b2f2a2c9c17a8af8aad72014ab557478bf21f3aab5c5992ad65d1cba9578791164ae2ba3d747009e5e92ba3c381070a5e1aab5c5992ad55d06bce8afeaad75d4cba0956b16562dec5cd953315fa1a0481ad0351fd155aeba0888d2e8e55ac3e75747965a2df457f82f51a265cfe3409244aad75e3cb9f85f92ad61a04ba397a5af162ba2ba0d741170a2e1cab896e5137a312c66b859916b15d062cc86032e822cac50f8a65154a2d445bd8b9b16c254ccaa186811fd227444e789d51e02341c44588c112c2406c03085c705f60c04181916101f212b42578b1519223094410881d05b621fc420843322960f0c0d183a504ce2132ba0c88d0f9e5d04bd09786af4724a42c057a18b42167c96297491e715d06bc785f92e7e2cb45be95c316815cfeba0973eaf3f02f40c780f2ab870f1cae1579397e20c9abc5d78f13ee29f458e8b2d16562c8432293272cfe1fac66b89c30ee610347808d07240e443467785c6af0f5e3cbc5978f2f265e1aba3d74717362b2457f82f5153d5d1eba182f52f2a5e5aba1caef2f1a2bf2ba0d7432e825d1abceca9f15915e3ebc78b1aaf3759fcbcccce11acd5e5ea99925b158d5e56922967eaf0f2e6c5be9787162d5e4ebc98b1516c254ccb1fd63f158d5e4eba384032f2646f4647864513922ae4417835f22a55e4e4f98a79160e4c9c91c57918d0211ecbbf578f96a22d4c5a1978d8c8a46f2bc5c9f714fa5e2c58e575396462e14ba98b86af172cb45958b2116025e269938cf0af0f323c34082fb24895cfeb9f8b20af0b54cc869488d8b260ae2308cb1d168609cc55c42b98c220ae4400888c92732b7c5938af92e260da417a8938911b0ae4308888d0b3200aa91fc11d26a900ae37495b70dda1ba4a82802b247d5876aff8b890d1258744e895211d6e595a015c74100555e0ea8283810b42167caca821f118a5284bc0c6b301d2321aab5cb2115e62df45a38abd080609ca81ad035139d223644686112ad61bbcadb577fa3a6169a644c681191155ae15c8611100e1bca446c6110572201c4468b8097ef2fdc2e54c4faada37a2446c6110572201c627888d2ad55df615a8324aad72e54aff956aaef743f45ad488d8c220ae46278807164e2e54aff8eb713a2341c714888d045230942cc80f921fa2d72627c6110572201c2cc8c4eae8b2df4a948b0b05f608cc1ae8e2e989f2c9c5ca8a1714ba2a745a68adf16ee546c5ae86811fd25d5c4e889d512d63c04683888b12c2406c87e85c7016a458462784ad0e46011a15cc2b92e8a2e02bb9c3fb276d0ae62c982b89383270496442b9ae8a2e4cba2861105725dcc376977b15f10d3e1a58115069d5dee5938a1714ba2a745a68adf16765c4cb1582f506d2270c44590ed1e02231c34580d101b24f0488e5779841a3082bb9c2b92e8a5dcabbbc01112a95dd62149176aee72e4c5bb9771964e2b7c57c821306d2) (ReplayFast.packedGroup 6 0x2e5c781c8031721395ea42927e88b722b447188af139e35647f48b4083f7018c31c8603206a1edc7818a551692283c5ac8b231cae0f044008b872ae23fa498a89d1139e341c46090fd0b8e0e8c1d0845b2232452c0fd902e9caf3c0c5ac8b490c722e145918a0f1a26270c72b968d1e02341c2e38551203d5d9670d8da29e075d943448681060e5fbc5908b25164e201c3748f032f6a2caabf9c74113ba5fc6512871aafdf5d9466557eb9d022e32bb2c801100a486c31c8b2716ba2e4c340968d860e59fcb468e571386009c7808d072052171a81ac0632eca2c8c31c97eb206a2e1abf5cb232f6e5f9e4008b84afcb004400a97e6aecb5f945938307009e5f94bb297eaafdb004400a801313355fae4008b92afd30dac55857e7802626a2bf2d7652fca201c59555738e7255cabf2c0632eca18e44028807206a2e6abb2d7652f6e2c9ab81d10d2e055e2e2a1858aaecb1f4418397b7100a5d94bda978aafc746f45b1488fa0463fa218bc4ad1e3d08666bc8841178e223c0688313062e0da410c4063860e018abf0c2e5107d5b8601c96e0a83b008ca0e555f8fce557aa22c01728895e862cc97a0a47f005c91f45e38852178aa70c1cd29c150563759414908f0be44235501867604240839500a1870e4486156e1a07a5b8299dc023267500b663b802c909715844254ddfa07a377a824c76d2091011e9988046913b01ac44e57df8fce548299ac09f266940a601c90289ebb4cc47ae49c186aa2702b60c7b72d815116a228178a21312bc884558983865622b0bc1c52c2d178e3cc85e2a9c30244a704ddd8cce3772a15c233285558ce00a96329ee701bc7b954f38d1253caa1fc6e5287d20f6179883ca4730e3c91c50c78f2a431ab56c68d2d595efe2e18bcea85f1524a1750eb848e43aab26c38f2c9917662b885d8a7d302549f452a18a5e4a827e6c5df1f993aa62318ea880bf0adc02f57b785ea491474052e58802075c9725705813a027c22749dd8e821aba031c06313b9441e06c90ec996b191c288c1d70cf1117e457845f0b8e190c28849dd91662e42082c0d12036510c106970500ba35e449189dc80c722cc4468cb52f6e200c39d910713ee29f45918b2916362c745748b2d18e219141b689ad135626d465c8c531976312c652896121fa171c8b084af2fba018c17b82f919ae10346774063947a29f44fb86fb0fa204140318b20820b5efca218003020a438abeec40b0ee61fcabe5c68126515eee50d8a6117062d7c57d8b992cbe0bd41e084031fd227444e789d51a0e222c460896121fa1a2c34695b922c2452c88c902eaf6f32d4459910716462ca458e8b2515d231c44d58c4b2b5a200c596561d8ed608e4ab055ad8c8a3da2883d107196b22ccad68cb511665874ad64cb5916632d4bdb56b18e725ac265ad7b30df6223417a83c12f760db43e09149135a2e1450f8a65154a32e46298cbb1afa0c4c85f820701a25efc65a8b7aaf7f406ca21909b2e055eee17a888d17062e5c740968d138611b4445868122ca2de2bdbcb4f16a235dc57655ad965256b4595561d91665874bd9cafb2dd756b457e561d85ea58741b69149170a51a45c6561d85ea2e0c5cb8b8b2f7e3a02710cb1b2dd62acc7108ae89167166445955efacd62bac1398ab491675f2cbdb88b32c394a5e3a086ad2f661aba459c88d2fba5eec44688b32bde5f74bed84cd2f6e4a5cbe58b27142e29745c08b4d16ba2b0ca8d8b770d02077c7f489d113aa3c04683888b12c2406c2e38301060619f47a184ad10324e02beed2972f9656dabedc741105a1ababdbd2972f962e52af7c5992f6e5f2c94b888d2bde0e0c3e785f9172a5876b0e8b80af7b167c01e561d964e2d74bde8b3aabdf4a5cbdb97cb111a57bc1c28b952bfe58745918b0d1d6e0bec4e797db2f56523abedd52711c55f662cf8c10ac3b2234be592972f6e57bc5ca83852c395f4e74989ceabdf5f2c94b8f2b172a5f64af757b78b325f2cbe997b7164e5f6694b804eafa75f2c59392972f965934be9955f2faf2744829cd0716ba2b0ca8d9052afa72d8c5c38ac9171e2c5c34497d2aca7594c58657d596862adc43a8b04afa70bec90e8874abdf2c8caf78b1cac3b5d1cb0e57d193a25f3e7809792af9b08843575745ae8a2b626ebcb7715f22b0c59d8dd715bd5f2e40388b2a52f200445946118c222bba878cb0515ce43c45584f799ef22d0a5facbf50d89455e647929722ad5d3e56490ef162e2b94ba79152af932c54be3cf3315c55ebe1ba8ad29167166445957ad8a7e1ab2bd5c21f26955d4e2a286acabdf2c9432290589e071ce435686af1d6b56ec86a4e7386aa0d7c55748b39e0622cc5958b8516c257bc5cd95332a863fa468789d1167e234c68385c7095a12bc75a8e7316293ad645995ef170a2d845cd95431a1e2cfcba997ab1e0539ce5528a65143e0bec75a8e73158e0d4c383575391662d445b08a65143e2cac781869315fa0bd4af78b9b2a6640ec7f455ef916654f64028b92a44f41cc2d3505f87820bd406b836b21d93a364029752916722cc05497529167417c40797af20be22cc781888d280e3a3458e8b2d0c8a57bc61693609d1b223478188b32f5e501c82f97c71d1a2d8cb9e92269d1b22349d495ef14462aa45a08b8f15ca323c2538689138626f4bd68f011a0e38a4a9e83030b4e)) (q (ReplayFast.packedGroup 6 0x55bcac85745884a5cbe2139632ac370f5c54e8a5d142e25ac780889b118e341c71485a71ace406c2d482e5221a11d4561961b0706108c1a580f90b96174c56f864706d204eab88c7950506431c2908720ad0b147c3c98e36acef1094b88561b96222a74978cbc513c140be81097689037201c40d4e518a3e1dfc2cf8c0d011d38de606958c932b39441a8481b900a1eec015881b14ea27bc57a8aef15da2bcc57e8aff264e335c6b483fb0eca4e742d090050b3e265240dc80510362dec5a88b850d022e6c71b953316c25e5c70983832d1a2cfa40dd02f10362d645ab8d130d02270c7808d671572521458383832d1a4a365f28b30903740bc402928d103654a492d8d13157a270c4e38f011a0e25842d392f10b8e19dc23686ef0bf255aa40dcd13138626f47809207189632742d3910d19ae11ec205881aaa231fbc3f583fb0eca4012a42c2f32f0d40be402928d0f7600ac5a18b49168e40bc2cf8a7f19ae35a41fd87650b4240144d4528d970e2df4340928ca80f2d4c8768aa914d23c044639523274f2f14188528d96a6344c4e18f011116548c6b382f308f62b2458b8b41248b0e0cb46502fae162d2c1eb8d691a2a370a812cb9b162e3f9c17990909037191468989c3138e3c0468389612036169c63b91c1207a206cb684e3796c22e1458a8a1f14ca2a94a99840906aa0bcc71b49bb9c16004405397e5002a004ca59933712aa23bc496978893471484142808a874b2d0c5a88b0516a629fc678432d8212041c5d542b9a48a1f52133c2fb2049018e62993a680af234419e402b8056018c57d8b2917062d7c5a782b900ae597c13386810d1258a45bc8b8b2fb62e5a133cafb16be2e6402b965f17062d3c20196851fd2273c4e88d070b8e43f44ea896122c2275c4178f010c064fc45cb826710221d2c35794152ced099e25688c1169e29845508a1b16f2406c471830306022f1c40e8d7910fa0f0c8a583a50522099c22581d719dd0ae6015806315f62ca45c18b5f169e0cb4340868916f22e2c80f8b972c52168464786390b3e270c15c89a31e02087c4dd501f8e8220b4bed900baa0a1aca196c02b065a407a467c1df06be21d4467801e9e7b183c5ea87df20153a365948b1305f61ee446c88b3a3f62b82196c06300562d3c5948b5f15f62e0c5308a1b0fa24fc464786390c86191c4e189c705723c04714888b12c2169c2d4830306020bec23680c7162622cc5bc8e8d065a45944094e8d88da2a8450d8b5f169e3a345708b3d094e5442746c37f158a17fc02581df09fe15e433f432daf265eac196958107ee507c0c8958d1e4d22ce64789c712c2270c78089bd203611ec23a890910b224942c0867f08b7077c0ee80da83f725d46e0402b80563a345c0402b83f6018c340868900562ba45908b25164e116c3748381205e501a015c1fb0d121a043db88b30c72018c94694851fa63cf4027880f2c3600acbed8b5b171e327c4e88d0721fa03e4648972eac373f4c79e863916ae2df47f489d11a0e43f407c8c912e89521694688b30c72198c332961b100222cc33286630c722d74a428b4d2f1e0e042d0859f2c1a021c214975eaf1f58a458a9757158e5be4869894711b25f1ab14c68d0d161a041e387d71386271c7808d0712c2169c63b85a91ab247042e58677015a4a5481c54858d022d1c5bd8a911416521415d8ddaac3727bc53a8aef15da454415d948510022bf2a42c68d078e1f5c4e189c71e02341c4b085a90b96171c65a80ad19dd4a3634088b30c7220147e98f3d251a201cbc7961b0dd25ec4a429628af635f8c5b056298d02586c3db964d0dd25ec450f8aa514ca2e6c58a8ae31fd244241ae9493a9262742b0dcb7b237a2df2946c8072c5107ee459863900c607ec5ac8b2315ea4a347e98b871e7a3fa44e889cf1a0e43f407c8c912c8e2c32946cb49164622cc31c8b5927e25f9a746c8071d1907ee459806303f62ba4946961b164d5d9e83590fcac370e0458e8b1b100e2cac4028fd3165a3cf464880f92ece43f2946cb2708b72c7458d8a7d13ee22cc31c8807165620145968fdd264e2c8437497c283f7018cb0d845b2f6a2d7445981fb1fa63cf422d8af9172a32442018cd701f24a344e857b580c622ccb0d845b03f618e45ca97d32a4107ee40081faaeaf37dc70d887483f722cc332866308b65d5cbda8afd03f6382abdac8b308b6198c33297572f6a2bbc0fd94b2af6b22cc31c93f0aecf24fcba3cc5318fe39dcbc953f1991e270c4e38f011a0e222c4b08c770b4e16a48e0927906060c048b08679178e077c9c9c85901b548a665a8cee9d23493c647445b916620144038fd31e7a18e4b14845b192203e49148b611736550c7488060a453324407c91fd07025f8c9c985cb127e31fc9f884a724514e4e37787cf0bf24e4cb1fc1ff0495116e31c963f08b65d0e1c2968d8dde5d1a22dd64d08b62d845cd8d0f167d116ebf1845b05f65a32b1fd74316c22e6cb1f8b14ae875d9cbf18da72d1b46f458b5629ae862bfab0dd21b2f1e52ee4038b4ca90b0e048fe97ab049540d611491fca05f1c1cbd041fb870210a48bb958680c707ec5c1902f0d122e2c3408b7916522d3c5af80630c720c1c30197bb0cc619947948795290a1d04b0d9034a90b2ca4b468b96a06b1684b1494bb134540be0fd8b290c060c1cbdd97b7203f) (q (ReplayFast.packedGroup 6 0x203c142801707ce4d641dd816b17665a2caf9828c91d316842cf803f2ec5111647488050889266e3a68f60888b266c3dd802b005a23a483792150b42564c10f95f90dda54143598723169a11141c2956d2d165a745c9556d80da55b2b4ec3bf0fba270c6838ac31622040cb4e4445843e528419280c7077e11145c955f98d5e1ac42a3960f2adb01ac3af499b805a1eec01588e90846324407c83811bd608a483792150b42266c2cf97a12e925d6cbd594a11efe2a6c3319505018e0efca4b86b30eca1c8c5a6956d088a2e12ab6d5f912f622bcb4e506fa5e6167c2d0906f049e007492ac21f18cd41be1c0975520dd23a63dd802b005a485447496bf0dd25654b7b92550036087c609806d2bc60f940b58637076e09fc21a80930a4a55b292ad6f724aa56aab7bc06b0442304aad5d34d00e205acb5452558e9a1ab492a96f70e9a56aab7bc4872ded49562439254af075d1c4e755ab8d5a121c2d089a7134a4ea467855958dd20e04837d7ab13370e042d097bd26a923a63dd802b005a4854aca96bf0dd258bc39c96b30d5e087c4cd88e90b3e56ac21a499b891a121c2d089a71342266c8378962ad7f00b43dd802b242a203ab37c3852ba74d349a78327044203a40385595870216842cf880f0dd25eacaca521587ce200440d95d3242a1f7c31496bf0b425a2a90ac3e71d3e321c3aa875702d618dc64b921504fe10d40e680931e4d574e40d83e707025e0cbd583252d7e321c0b5921490371d04b5f81758d6605d4357402d90363b4c01649b19362109cb4294b29da720145ae49b1a5e64c44b0d94b2805b206c5a18aef16b200b45b18ed316c2344c1eb89c31e02231c6b38ab913621d94b9e8b5d0dd258bc39c8fab0d5e2e8c24982071536278458349b196c22d0c68989c31e02359c55c89bd189629245448a030fd61fb432586490812102c2d08ba9160e2a6c8868b310b3e169c4d8846f03d220629a3c61707713b4e40d8835900e2d7240dc02d103620d457a80a90f7600ac5c38ed3268e2e1468989bd1896327466b82cd2f1d4d1e3b288072bfe1d0438c871b0a3609f4b374ed3970e291cbc38b84948f201c5c049c1903a114c2d348358f7600ac01688352ba61d9440d8a470fce54f485e83d71da60bcc4e093470c86191c4028a9d14ba20944cc87770d12491a4e0c2c3059a0b2c4e0534785e60f5c7438d070b8e1ae44454ed387ae4d1c31c925b100a5e245888a9b0fae54ac7694f0f810a3be47879336a68f2014a4b8b10a0e74d1c3bb4a4790361eec015802d106a574c523979715fe2e541eb86e92f62344c4e18f01118e169c83989e0af632aa453497771386271c7808d0712c2169c6b3910d221632d42368ac92c5e41c45c784a70ed63c642e657978eca1dc43b9978f273a2be439c96b12d661c6438d89a322a15e3e3228d1324b6270c4de89c71e02341c6258961221a470487e8d11196a40f478c4a478f7600ac01688352ba61d945c98b9b0dd2563c39c8a46aba71d944038801172a57fc3a095d30e321c6cadd827d050a2f5a71bc51f1c6d574e3a088010dda2774356848d2ba659bea30966e9e23485c1444835906a42f441a8f111386344ca925785900a2c42a92c8012a7920d678889d12a4a3c4441a89d1138635a4bbbcd13173520d678889d10f7620d401555259ad22bfa41ac807172a546cad687f3106a2e22838cb4115362c5a757c4ad1d5d3c4640d802d1e2241c457c8aff0dd2201c0528afca0e3206c7888d0711a63c040168c772a4a41c4bc78d0711a65e12838cf0118ee0f5c2d3910d08da41c4b178b952eee1f5ab17c6e922c941c61eb8e292f6a1f5c54d89bd139241c4625882f2e0a35a457297c7162d549640d8f0118ee3c4401697b12a4a201c6b38ac2aa4b341c7808aa517260184a998ac72c5e2b8c374810101fa171c93c846d095e315c8b295249e2342f43dd802b005a206cbcb8f0118ee341c780910d100a2a7456f97c71622108c54d8383069654ac78857c79c524074469823325ce1b1496497c3880a33babcbd79710355eee71a8aae9caf0bcc1aa8e5729095e3e4038a9d172a546c6ac85c7167612bc2568a9b2f1e2c42bc2caa5173654ccbc285c7153612bc256978f16295ed668989bd189635a45a08cfb171d5ec66b3978715915e5e7808d672f132014561559785e6222a40dc02d0f7600ac5a48aed169a201440d87652e161ce4b5896b30e321c6cbf289a38b42268a40dcb4d100a2d4c403978716a100b640d8af9103600b45bb41db83b619e2016c81b005a2d72ac8c5a1136144e618685a8805b5e5cbc4959110361eec0158b812a361a0456f8213005a35649b88c1c805b546c98a8b95170200b44e895ad1712557c41ac3fb2a12167c3a391392b2d00b610983690d022a7452e8a1712d63c0444d88c711a6341c714869f203600b487e96df08ea034406b80f92f1e50cc5618b11106a0e0c024834d045253dabcbc81b16995e3e179840906aa5402bc4c8012b23206c57c881b2b22203abc3cd132eef34546b45591903656445c9575f884e586aac8c81b2b222ddab88d7452c36376c979d71102e64bcab0dc1712ade586aba2c42519ea109c00a9776ab23206c5a687bb005656445c0561b8b3e56aaac8cb5d07ae586c4e1881f0fba2e2439196852e8a5644b1992818f2a4a02ac8c1710b42) (ReplayFast.packedGroup 6 0x3ad62cc8eb5101d5aee26297f718213ad601686df1d6a024c04a945f2d7612eca33856928361234ac694611efd5fe62b7856b0da15aee2d0859f2e925f62a2fc6d30ae61b5a9a3d6bb28be1ab275ac02d0dbe3ad4bfc881b268d5fe636f9215ac4e5eb40b58c870d5a48543f253478e822774bfc87e3139a4d1c38f57f98e8245a43569215891a518275ac02d0dbe589c90a881b1d6948562d097ad02d6321c35786ad242a5674bfbd7490dad5eb630f8f270a765eb275ac74113ba3ad43564da1aaf6549c3ee8da116ed5fa673997e8afeb2e045c497ef8d121c2a811c2f320455f9eab68e50ad775aec358564b96ae2cd45b98b0b2c962b62007c00f16e95f8e9a683ad00be14fc30f57d3876e0ed40b581732d1e5a2a7bacf750fdd5f262048ffeaf8f0bbc15382b107695ef6bd883bcaf6b006c84256b38e725acabd8c5a104fe5e5e2cf808caf1f5e24356853f00e15e2635882b50d595e1e179835525755d8e036806b0ec55c2e16e8720a3135c2c5a449639342253c4cf918912c55d6e5098a5915322f2abacca0b14a22a445e54e3386b238cabaace2d1fb95b96b728b84ae9f5d3c59657419c6a2edab9cd7c91655570e5968b5316822e6cae18b7c85af0b5c1dd5733966a2cdcb9c8ad11c2e2c0ab7fcb51158e2bf45bd8ae32b422cfab70c72515ed5afe5738ef315615a7662595f8ac1f24bc2c055fd8fa6344cb03872515e553f6a7e8afeabf357e44c487eeabf33da48f555f39a262b9aaf7c4fd09f615042c555cfae662c9aacacab715da463458d5593956e0d7c5825591abde2c62a7ec2f32e8149de39187e124ed503eae78a7aa81b0d541ae8acaa5ab1f942a594609b1b0d546c652298cfa333c7b452158d5a1f942439460805b166401651d98566089a769c2b5044d3a2e20f8421010a0d32728c2b707f136ee01e803f069927069a395fc9377474c6b348fbad1e0ed2442c3fb28190a3632287ef17b216a2023d1d91ed100b60238ed3008e2d645a187bb005600b45b1828d16b65cf4344888516c223ec5ab8b5d103e1c944e289bd1af626146258b310e161fb413283fb081216841de8b0702e20e04648968d024523ee0238b43110a2d845b1828d16b62d643448a491512280c016880f2b2a2c1c2048c7d13a2273c78088d31c5231fc45c87d311961cac396884115aa08cc11589c1195d221602388348c6710247ca8d1117525b3441f89c903ba0f6c47d44459e02222c2d382ff05fa4b52146c0470f7600ac0168b5d10a2167cac84047805a11141468633100e011c5a48b4716962d444028b532d4a56b41c08887139d011e3198805088a00b43198807051a1eec015838f0c0622144dd804716e62e1c5bf92151619011e4dd95271d160e145f08dbb21221f4c4e189bd12d63c046838c4b0b4e406c2d491c108ea02c47288aa915ca2b2406a80469ca31914ad691ea9b771c947f38a131532191499391ea93772e6cac789ba97c32df458595291d0a2af2442c02d0c66201c14684450f7600ac1c783811ca20e04197860317c2549c18388851b7642443e99747138624fc78091c118ee169c2d48475018e02c451d81e906094856a8f872525953a2ea938be1242a48a43e989c312d63c042d480c71d160ca2914ca1f173654cc5328b8d162a33c4ac7910920b227444e78f011a0e260480d85c70e1212b42868d21123d48565f08885242a3f9c39286452f0647aa90aca1f173654cc5528a65171a33c482c87290e4e27444e789d51a0e25842e39161095a503a728cb87170a5d1c49f89cf21fa5dcc66b4dbb943e2e6ca998a65171a563c82c95ad13a2273c683898121fa171c38580b5095a07e4182488597c2549c18388851fce1c9439787310c8a284c54c97471c264c9c49f895b2fba5b842e34885943e2e6ca998aa5171a563c88487eb20b21ca439389d1139e2754683898112c243f42e39161016a12b44208d79110a246c0fc8d8a97c32df45bd97292f0635a2319cb4d051a1114319880117c255eca938b7717022e4c54e8a1717122c4456f881f0466270c4e390911c52258417f82fd29e648a43614be1851a11143dd802b005a18cc40087590702108c6f58c9117c2005c00d820303fe3524bad83bd269e2e9c33185130c2a04e4a4b87cf0ad25bfa5f0c02d0f7600ac3198423192203e41c08deb088a28ec12580c705ba525c31c8be091d35d645c9463785fe2072319c80f11d21eec015802d07ce18dc3198b948c6f005c3148bd504365a2a319c44511d200b43dd802b07ce18cc146906f002e549c74f87231eae5a2c103820126b20fec6dd92148c6723a401687bb00560f9c1468633088a0e04192821b040207fc5ea863726b20eec6128e9f0a7e0feca8e861b01f2150c2bb849d0b9a250c6838bf313a22e54aff8e512a52337ca8f48e991d2203a90ac6451ca123a62d087bb005600b41f3828d088a23a40b5968b044a0ad430a8e9ea0df3f845be4e51abfe1fca474d6a9077601bc035968f2c1d0a363dd802b005a0a34428880511d121461428e5129fa1dfc0098171077621449a6411b8842046c64848e98b4223a24ddcb8516f62e6c5718e17162923a63dd802b005a0a344748807088a26ea728c781050653f24ddc59f1ca22684046808b13750a363dd802b051a5a14ac992f3002633d4b0d428d888a1eec015802d2b26))))) (q (q (q (ReplayFast.packedGroup 6 0x186c7888091039a55bc3d08c0124a260027dfc5a1001e167c2cc8fd09e4f171c5ae4f11802609fc1de830b05be1b9c2628ff485a73c441de42d185a60b443694da385aa0b643694d75801e00b426480950126563430d82452769305e5b18aff162e368c5644c0595f22d34453cb7715862b7cad08b3a8d9b10242068a3901050e9613e873f0e3500f69c186cc801f00b401e86e3001e30146a083a50126513ca2f43a5874a00b401e86e3180a350400d8807001e0fec1c7830b2a3a05c42cc8fbf114e12742628c1707564d341f197e30a56161c1778d750d9e1ed26bac3bf060e07a43698765040a0c6c8128a2f16a62d8c58b8b9b1592040cba38d74982f005c1dd82012d1601b4af18f26914f0c1c0f486e3071e1b4436b876503fe080c1dd83bf269a0f942958c13204a2d4c5118a69162e2e3c5728b9b16fa3f9c1ae87d50d06301c4e189c9088a20bc4538c17088d40963f689d1139e27544eb8d0718fe258441787d72a662d8450f8aa514ca2c54571806122c2171c1ae8447020e0ba417590c31af212a45e34fbf980a003ca8e803d100e00b4371830b0b3205c41d2801b07f6386c1dd820104061b5c369849d098a1d947df8aab0fda273c63f8aab2bfa260a7dfc01b0dc6266c3d291989c373f04793885180da3efa1d2cc05007a201c01686e3001e0fec428877b214e0a147f9803f0da6127438d816b2a3a08a4391873907760efc2cc83a515fe2c5c5cd8b7d281a0bcca0391a0874b0e9470d87d31eea270ca948f01118e16a42d386451512292458392f115dd386e5b09533162a2bf42e38e1b25913016016803d0dc62282555caff171e2df43419024807f147c602403d807e2aac01e80950126003c0168435048a375ca2f86df0dce3014abd8b4d205f2e4c769cb770fa6270c7808eb5aede169a602c78f181900fe0078aab005a00fc01e8095012610d4122945f0dbe1b9c6eb8c0507620eb430a82050fca1f2415a8227169a2ddc5c4868319d62cea602cc050c3d375e2b7856b1ba930163138bd528c209e613c83ba9557563401ec03d101d22862cf85a10eb10c2ebfd8087180a1b4a01ec00f005a168401e801b2a3a166401f83f906161b9c7e484c52c8a1b6c0b881c9037e080c1dd83bf07d60f9c555430b801e00b401e803f07f21b4c043817106150fe616f87a0861700b4007803d0b3200fca5f849d2a3a08a410183bb07ce518431397ad172a0c2c5c4868316222be41798b5d2a363c7a01fd41728920a143f283bb02d62eca01ec5a11142167cac3803d007e022c21a87c90699003e2cc800f100e168401686e307f2024c04a878528be028c36884bf011e401412282031efe0ef40b583bf093a1b8cbe38f4b0e461d6c6eb8b5316822df423d8fe29baf260c3eb89c3137a3c046838c4b2ffa34f4770928c9a7b2d0c6788b04930754cc5b08b152486171a1fcc8070b4200b437189830036350460080130ef605c490b83b7077a080410186d7098a0fe4036819f1e4d0fe61fc91fd1a7a0e14092c12503ce073a69ed68d1e71260e2d0802d0dc622862cf8759807e010436b449988ce0102007c5991da602540498eb5005a003c37384bb014615a424c958d003634f4a0d44999da600b404a8093001e1b9c05185690f1e517c11484bb1d6a16842cf808f2ab2506c24c85470eb23a7c4074759972a0c2c5888b890d061d641798af88eb3238c468940d24fd0c2e58592772a525034717400f9da63ad4016800f0616589c2d0957b172a2e4c3e98b77137a312c3ac84bf008218541db83bd1f82080c8fe88a08eb33ad4b13802d06162e4c2d0859f011e18541db83bd077e099410186db0eca301c5c4430b9f6a2704817400f9da63ad401685a129fe167c0478497001e1d641858983294a15ac2a5934d2fa5260e5ca8b93005a5564be983bf0fae26f462588a1aa365f7a185ceb5005a3b4ca7f8b9517262ddc3ac957b0b3e125c2d0808f130652942b5854b0c3e05ac0388279076a0efcb3687d7061626f41228c4b11425f7cb78847b1699260e5c98b772af600b4aac8b1115f20bcc5d789c3114225ac44586830d2e2d2c366d0d11671003e0168ed329fe168475a808f092e003ca52856b25aa187c4c180931eae078c7c090530d9a3f243e387c9029e0d246eb8af92f630bcc588527795e60bcc5855053a8be1f847bf400f9d6a003c4c1c3e72fa5003e76980930b4200b4a7f808f2ab2049cbd88fc91d6a125cc0187650ade15a430f92d502d63e040f187c7028e003c6eb87b724ee414c4c158039da6024c2d0802d011e556409397b11f921b6c7bf83bf07d6078c555c0f70f8e051c5555559848a37547ac83490ade5562bd8c02d0b423b4c0478eb5092e517cbfc86d11efe15a43f092d4a9ff16843c7859f200a023a1d2c3a515d93b4e769880ea97f1b5c36882dd0f413b4eb138eb5005a16847fe8ed30dce167ca7f8c010f425ec4a5f83b507d24d641134c018da6090c1018c0128813b4e0168ffd0b423ad42c6859f098a125ca7f98010f425ef4bd894bf0c3a4b549ac8ed2b0031b6cb2282031801003e6a6800e9baf375c5a649c18c4e51845ea8629176609f44e0550996ae2df4a048b0a9557546c5558af8a8131914a044ffdaa121d1c28d87e51ffa187abffc7490fc950266849408affb2d5c5be95290b8d5fee36b8de50da1) (ReplayFast.packedGroup 6 0x2dea856cb4f16362d1c5768ad31b4f0f04856490392065ef42c9803d005a197c31c8b4d16ba2e245bb8b270d065d2cc17949f24862c446d38ac2b05f2e245bb868315f22b7c1098a2b11922fa4400957b0d395d2e59d847b15be5d2ca4f8b1105f65dfaba5d7132e962be2bdec593005a1e6436f98330da5348e4698d071a460ce2a4fc381293d240ebde865f0b2660dc32f8b5d305e60c434997bd060e164c15d86650cc618e4c1c8b4b0f7a296454c8b7f135626d465289610b96171c6ac916101f212bc2568903161e10a4b715839b0621a4cbde982f060e164c15d8639169a2a7452e8b810f7a1a244d989ab136a2fcc6528961185e172c2e38d5922c203e42568903162210a41a5837f306b38d456148819bea0bac6c7888092071ef44da8961135632946fb8109020e2ea442d890301b6559cc078480b063197c5ae97bd0b261ef44d58ca50c7260bc5a685cb01f2171c4d68c5318ee0aec4da8961207a549c5c0861b164e238c7498303060210a41a58cef06fe040456157bd972260bc30d87990cbe19943319831163a5ef43de89ad219e591c5838247085245d2c18c7bd1356329431c87990b8e12747fa9586af7b60d4bde582f8b26197cc179831306f186c0155831b05e2e2457c8b8118e21a244d597010c362c9a94ac83f184f4a5433b4105820a309ac17cb910c361e64c179831306b4efcc19c2432b0d60c63de89ab17122be45bb9811164d348e1148d230b8d1f762d087dcb05f164c32f861b30525cdc015582d8f7a5a644d5582b9676425479358298cc6197c33297bda4a2561a30dc4250c365ef2c13c7c106ee5b5ac12c091012a0c2c4765823855e1ed2c10c04b09fd607e17787b4b03b0a24904581b8dca001ac0cc24712bd605e2148f54943b287457051c594ea47145384bdd97ba2aca9c6d58b271960563709788b00b5c24c02401f83be0d7c00f581393025fbac08c6832e0150d68b3800b2869603e2998676b01b2cacb808afcb0172e343418b7ab01328ac570575faebe5ad2c03cb191642577c58e57f18e725fc43575805838a1ffa85bc221216d0c5e34583169b132bd45c28d8918e1600e1bf834ab0032dcc59a8cc516ad5ff63b28e3115c537c62bc8df0afc72dfc40f8b72afbf2e145b08b3f19f62e32beccfc90289087610e86aeafa7321c03887e505661ababd3c4250ffd2fee3de8bfb1dcd46366c487bc976f26b44db8c7f105e2edcb3f8b2b231a2bf2bc7cb7b15fa30c4571576f8f1a3f3c29084c5141a0b543d6871a9e475fe479186ad2ada5e3ab9fc78310255c7e6e18b24ac57198c3328088a82f2e2c5bc8725172d49a61098afa83db49a4b1589bd1392505c46e882f1e2a0f5c7e181ed15655bc6bd38ab2ad27525c124566d83ba1122b13d5d107c60aa41dd55cd83be2af2ae5c4670da1354e3cb8d52a95352a45c955a181320d42aacc369155954a633186650029542658894ff95f233361eb978683db0f5ca68953f199a07740f6971ea9532b0c5888b5d164e5cfc7854cadab9e32b47854e759cea19f2a0bcf2b13862724463882f282e3c52934ca291e56270c4e488c7105e49a478a4a29a51628a2a52cbe7195a454aa27d6931645505e1eb831098031b8c6004a578f1e295aa03c4c52ff54ed66089085044601bc24952f1aff2119cbfd52d5a95228ea946c7230d5a55ea3c8c7910e4123a6593900d162100f601681cd007a024c332842702e223b440088050b42485c00d83b7077a16641df8e1b0402080c1f291fd024a490c1c284c506521b5c06386df11d1485e0b88f81884e399a01ec1cd100a00f2600c783288100f60e6802d007a3e042d08c009f03108c7ac8245293637ac3e486d29803073401e832f005a30047c086631e1e46863e4949e980300f419781cd005a46843318f0f0f32488201ec1cd005a00f432f866318021b9c92885a1242d494600d8013098a1e647fa5217839a00f433195872b9530060e6803d0cc600b460085a1242d490e1c28a2e9803004c67a87991801485e0e6803d0cc600b4ac380150eb11f763cc808d096e1b4201ec1cd005a3bdc2d087dd0dbe1b9c7e48f8100261e5c01f88010ffe1f1c3e4957b0b32049c90b8c051b5205345bb803d169936a660f81e2807b00b401f8f39040e08041dd83bf172636a401e4c059f92558c60252179f9205ac1d681e3029a5e7c1938c049f03168401681cd2b9a3bde21293d28fbb00b48d081cd00261e5ca2f80a303fe5f648d08013005a07343cb80a30ffe517c10181ff100200fc77b8f8107760efc3ee48e9aaf623a23eed57b17261f744e18f0123cf2d347e0c5a72ede2dda7c0c16b075a5a2a77bd1a1002600b40e687970da2130c093945f01463f2410188012ff23bdc7e0816b1f02485c0f191e69f83187c7e083baa42f05ac7c081e3028d3bde2fe8ef6a3430734016875923320c2c9e98014a3331e5c25f86d0a0a7091c36c4fbf91a63632733c09105a535d66a080129557399c3f541cd801e18e40168d750dc6201c7888fbf00363504009866102e207340e58971077a55bc6008f59077e099410187650dae12742628aab269a266c8299509171e301c5cd4aaba0a62d4c5b18b9b15564346031893f0b8d414e3f589cf18fe1f5c4c1502588122c527e8c5c7160d3c462b885750da135d6007802d1aea16847df801b0b32)) (q (ReplayFast.packedGroup 6 0x1481f557798a631dc5908b010d02406c1b0971511720bf46908cef08bf11d422f55298b26170c11e92f300561ef44d589ad0122025430d9527164e53a6b4c8e932e4216846f28429298b0d24b878350a5e72e44212861b2f4e0b649ac87650cc64bcc1c7823d0576180c3de89ad136626ac4db8c5317e6329463b91c1298a2e047578a9d17122be432386430d12558417288430d7e21fc2e28161108e315c56f54c5847a198c3de89ab194a26b46298c77136a25845dd89b317e6109430d97a705b24d643b292f30576172c2e3903d01f253145c094e92ac22fdc58854e9961e2bdc9738f6d2c81531604880952dc54bfe30d87fea52b0d843e289b313562fcc5dd8eaf2805199672f94e8847b186c9e98ef70b3e198c4018665047a2e428d0c35d15c108f632186470b4208f281fc6430c8e0d843e089ad135626dc62988c1177632944178c7723824a4c1c88843109221fc0af8b2705f640341cf88751e5235e21cfc3c3088e0a441cf4f299086217c3e089ad1976314c02d8e0721f2036c0f58d7c847b02542e1879905b6515c21483fb0d6e0aec048808d0db607a4928849d099a4aa4415823d162130061e1883e847b1ef44db882f13562eec4d98c8b135a314c01a8361020e040c949839101062ea44268895106e0124600900d047a531487c4c0187222c84567901b298a20fa332c61b10064f4c16d87990db612742e388af136a55da331c5930cbf200c5a6461b8b26198c332861b2a520044009865f005a300400e48e98dbe5fea32fc6650cc6186c0099529002224b447780310cbe52cc2c997e50c723ca447480a7207e382c94a8f0f280a58a48d093f0a52b164cbf280a700260044020803b174226b44d589b518a632944b085a71ab219dc23697ed0af213e4003801ca3430bd498a8c7106da0f044d689ab136a26dc9728bf918a632ec6528961105e0c4c2e585c701a212bc78c810b07fe21946ca9294a07f186c3318665002654a400892fe91d3186c4744a0186c238146bb8ba11c0e26b44d589b51956314c63f8ca512c23d442d387d7225e19dc06d853307b240fa474c7f72c55186e30d88e91402164c0168795048e46843694a0191d2201432f8b5d140218e430d92f311d220145938593005a1e545888adf2c46323c17d835d1a46270ab07c0351e312806a9288e98b26197c4748a010c364bcc01598330b26197c474861b25e600ac3de85930c72197c30d92f311d200ac50086630cca180c79e8429135632942e580f92dc5431640e89929e7b1bec8628f3d25a74cf49698b069e7b0aec8ad9501306200e425784ad0f7a26b44d589b518a631fc5dd896118ee40f479e5501adca4da69698b0ca2b728f453e8b2316022e844d689b5305e314c4b084af094e169c65a8677104a603cb0750c596862d4458d8b05078e54641b08ba105f65b0c4d689ab136e31fc4608bbb194a20bc8ad83a1074640340f9911918413cf6a018edf991e2c52500c8031e7a23a476f861b26d228042c9863925e6197c015980d16ba00e419787bd136a258481e89b7105e26ac65282bb0b9603e4c0b8b81095e54048098af92e260bd48628bf91e3154060559796a0171d0480589dc9dbf186c2c9865f11d24da431c92f300561ef44d58ca5163a172c07c98170b3e3b7a9b4d8190b2618e432f82bb0c364bcc01587bd135632944da8961207a4da45dd8a1716ba2e045889623095e12b41b082fb2a0160662c986390cbe186c979802b301b1ef44d58ca51e4d4da64fb8b23163a2c042e385cb06c2041c0848cef0d1a0bf494d4f3d8c364bcc32f859311d200ac79e8b48a0cf012c7014f3d8b2618e415d865f16864bcc58d906714021ef44d689ab136e4da465d8ca5105e6032500cf3d08521e5432f971922ea16842cf82411401603654289ff15da0db41e082f51afa0c4c862912f19de08245695067950a27fc582951906c20bec3e289ab1776403419d8237020e04246778d0291d3197c30d879525e6198c31c88e9100660345948b97191e26f48339819048e5dbc369580d8c36603424e880325e6197c31c9831b05e1ef2c06c7950cc6197c8538fef2edd23a64748b90a0cf32945dd8b5f1626171c1fe849d141a08a48338ae091d31ef430d865f0f2a4bcc31c89ab177632945938f27093a28348bd82292c462c441b088e8a6e70d848065369968618e49b449039d262c9a3eec47500ce4e0a30dc903100a240c32f85930fba186c0159373100660ca9b9c7dd0cbe164c30d802b0c7260c4c06983726e61ef2c1fc37715b54dce18389ad135626d4c178c7f194a2584b7285cb207a4dcc5928b8d2c524fc29b9c4af18a631dc01c8c7f05761a24471983f0b4e1f5cc079161196a4dcac1fc0b501f20aec59584ab060210a4677834b02020dfc563583793fe2a145228b4b2ab62d2458d8b51306e60f63e0983b86ee2b4ac1bc9ad135632ac63f8ca51ea24a2c396872b1af2238c2e38303060260dac06c59330621f7432f861b0056458cbf5c9ad135631fcb72980d164a5fac57b580d8d1259fcc06583996962d445a3932f8f7a4cbc4d65837895a2f1ac19cead267960c64018902af3b2c6cbce8b50b05f26b44d58c7f194a171c99e58298f820d8458a57bd8f7a320664096009f632d3c5a58b471f622d42ba5d0950b8d1f764819829303635043ee549f9006) (q (ReplayFast.packedGroup 6 0x53161bb8adc9aff1ffc6bf94c4a9d30f9c9ac8c9702d605cca6295eb040645ae15482888cc73c0c331914b90062e22331c66328a1447634482fb06c24a6a331c66317f3200c588466386c204bca6d8bf90cc541963638339095a34825fcc7c113662fccb0e88030f8226ac652929d135a314c63b89b317e61a2454e946905fe0bf467794e90b991f3625787cc92db1bf494d412f8c36200c2c9823d0c0604bc8a58b4d153a297450b8b5d17222c9c5c48bf92b562ddc56f868306ee1ef494d89ad136626dc4b683030602314c441882f20ca1e5c3ff83fb252635e45e384751d7d41963de89b7105e26d44b089ab194a26cc44189ad1302314c4b68b5d06ee1a0c94d8a1714ba2a7488387ff0eca44740d195871586077c7a1916b252641948d2516b87fe0e5c5d48c0311fa4a8475f511d80220214a625107885655a4a6c959a97f3285c52e8a9d065e1adcb898af906da31c417a910725ca26b44d5929b17f2314c65d8ca50d1e1a4418980d115be206488e88651216042c2d385d322d61732b14c0d50b5125b680d896d1b7157164da89611356329432385cb034e19f2ad5d14b0b4204bc401823d0b3e56acac696a6ab57164c122821f040a22741455587822a600aaa5c039006a1734524536da6de0c9a8a5c12f1006164c3018b4d14ba285c5ae8b91164e2e24b118b1105f60d843e0929b135a26ac4db868f0d22314c4608bbb105e21d419d9293020e20745e3887d10b2452c70f80db1c0d4c364248bc7020e174a86ecec10d5913c601c803525522922097c61b047a04bc197949708461e5c7878171192e0ef416982031eb24c346f5412f900608f42c984f107f6109c86e87f90112519caa5838926da2d345ae8b1115f204bc561536d9f9217ec9b681e3032a16840939498aa97164c1f3859f2b1a087c6089289064a5414bc0838aa1bb164c11e880309e20fec86e8b4d099a0e3c3e88a9d14ba285c5c88b8916222ddc56f972f173e1a0c3de854d135a26dc65c8c53105e36e4949954b0f7a26b465c8db9136a25844d58bbb0f3a4b241178e46aa97552c3948d971bb1552e86188e705d2111a928c7972c654376401859321ba49445a65389a5124dbe0638e06a4a32e445c48b7716761a0c6f3c47b1bce559c1039215818e4a2286ec80321b9007e00f8ab6a1bb2e445c48b1116ee2be45ce86830f330bcc94d44f18c361ffc3cb879909e21b8490a44f18b42186c3ff8803047a43740b88c97076e0efc5c88b1116ee2b7c2788af88f3316842cf861b0ffe1e5c401823d0b264944b5d95050f3205c473383bd076e08043f086b2a4a3186c3ff87970b3e13142d08803047a1e640b88e67077a080c37c86d6a1bb1e5c3cc4f29967a11ec5bc4799802a58c211ec5990c36164c11e802d27a60b6c2c9802d0f32024404a95870da61b9c928423d9e5208f486e515b97422c1287bc9ff150a2d4458d8b4b160a0f1c5d082fb06c226b44d596c31f5223045dd872b0e5a0e8cb8e833a9e53186c11e90f71e521664409878b2e424b4a87bc61b084a57144098f298b32514411ec61b0b26170c87b823d00561094ae28b9094c7087cad544ab972e2e2c3448aa114c2286c5bc9417103e42444e182ff05fa341c222929d109a33bc3e6423da1ee164c11e861b0c065c3c44684ab14c658ac3c597212a023ca48ad9233a7124bca8adc78b2e4254042e182bb13ee28f453e8b0122b62e843218647135a213462985a708da48cc8b28b24a4672e844d68c530b4e1a24b14936f23553ca62e182bb154a287c5328b2b162a0bec1b083fd0f8226b44d589b718a623045dd8ca5105e21d4797833b253a4a4c11b810719de60c4321884910863ca443f8d791e7b452c1cf4a6396a22c6cbb78b4c895743dc30d970f0b86164c11e82bb0fce180cbcb84ab0f165c8448186fb1e7a540453190738f7a26b463f95d90f7a26b462985a708ea11f423d85a9135632948e086470c8631dc4da8961177626cc5f98c7f191e48dc53e8b011c8e20944268361019e248c22fcd2108be552a531caa5143e29945958b150c86191c839929492073ec43de44aba1ee186cb87823d1702298c3ca9721095648cc3de89ad0d02240a255c7bd13562e045bd868109555e5e30d970f0b2608f45a88b1b2c565dbe3c597212e2b509c582570f8c361094ae2962aac532e844da8961135a31fc629836114024a6c321864705fe0bf45d488190fae232c23983d91c8d4da69b49628ac8336e43ce97e0853f1ef44d68c5318ee4a446bc82a3053e3762b15c23d102558a6bf18b84ab8b1e2c3ff5529960a2e844d58ca513662fcc4d68361150a27fc47182fd05fe4a7467792ab29d30cd4361529d8c8e4a7287bc23d0b86025430d93d310263bdc3cc842905b6167ca2b94e91f624bcc5948b8b16f22e5c58994170d0643daa74d3d305b60254c12895f2edd4bce5cf87c09f6326b44d58c7f2c02602c2554bf796a22c6c58283c706c22e8417d8fb121be26b211ec8030479117e32386810b8a041c361845f175908f62e1823d0b26186c979802b17ee54a459387bd17122e043448091012a26b4a7489aaaa53024404a87950e8257125fbc663047a170c2c992f300560aec30d86030f7a26b44d58c531776329463b91c12a521e54b908a9d17022c9c588836105f63cbca018bf70b8d500e32183fd2806) (ReplayFast.packedGroup 6 0x525c3ff8b132b160fec17992c91a46365415f81bb0c8643e2481cb970b262d3c6298c7f0b52344c3eb87d3191e031c57d83bf282e2ca4195829f043e5634b5a40cf819e1ef215ec0111b75033e48180cf057a186c4ab888d135a31fc0319600819f04bc0678d2f0f81033e30d812f1206255c5b082bd1656204c06787890ffe0fec2a68b8d170a1a244d689b3135626d44db8c5311c62fccb808961105e0c0c1808a0098531ac410f958c9403299450f8aa50b5232d4571837729e64a4c42690f910ba0f0c75380da819f04bc067823d1c1610ac5008dc518e22b1cac38afc9403186c11e812f0b26033c4818957057a204c705842b0ffe1eac3b2888d135a26ccbf58c5317e6561c2ff8bfd171a2e1434497df185213d24abc12f057a033c5008d85102608f43c1861b0ffe10aca2089572f7941961bb8ad89b0b1ef44d68c7f2d0e5802500c903025e0af4067823d0c36204c3c187ff0856382c4ab861b0f061ffc69783fb171a602c5008b7a9a5f0ddc5714a019656299450f8aa50f824a6c4d689b3135626dc1808c53105e406c2d3929308ea24246bc888315c5240e09782bd0b262d444818b1a92af4f0c122958c9207323c4e1885b995660f215ec0cf065e164c097823d0c36525c211876510261ea43c187891e1e485c0b8829f00360ef41df8e1b07ca132c10082032b0e304c6f585ff2a4e60e41a987c1009626b44d98e0318a631fc5f994ab0b4e11ecc0040cf8b2604bc30182bd1402001c0678d2f120654044ab885b24662c02697cb1b2a3243da4abcb2b171a447458a40cf857a164c0978a01000e08f43f38603019e280c5448a4916c22c1c5ad8b5917420d8434489ad135626d44db8c7f11722eec4b0882f0fae232c3e983bf07b21c8c395884100ba35e44338957053e52cc2a687891a5e212432d840504723814086833e9a5f075c6c289fd0cfd0a7e0b88427076d033e15e8593025e28040038d2f019e0a7c58a80631f6326b4979429f8b2604bc15e8a01000e34bc067859314020a7c42dc3610f82018c4d6429f971a2e1414f83610f8226ac6528aa52a9626b4629861b1f620fec2d483610f8226b462989b7105e4a4c4d58ca50f9a4a744d98bf32c3a2ea442d86890f8226b46298c771356329494d88b905fa0bcc6779502853f08f430d8e0b242e05c421383bd076e5eb4100819f1825033e0678b15161e4cbc58540cfa6d2549c30183610f8226ac652954b053e0d843e089ad18a631dc4db882f136a25844d58ca5177626cc5f98c7f185e4a742d38e0720ca2a645ba8d6b203648dc23d941d019e117e949896c819f0d843e089ad18a6169c23a8c7f246e406c54c8e071356329494e8bbb13662fcc4da840522825d6c42688fd019e117a832cc7f18a646acb0e881f0fae22e446582fd15220f6487c429f86c21f044d58ca52a9626b46298c77136e20bc4d98bf319724da4a93838f0b26280430d8aa5171a2dec3e6929d1b7258745d488492c820a7c83287890ffe0fec949844721860a643948dd8a0cb549c11e861b1c16109cbfe87fe9f631e243ff4d2f8b262d24aad8d2e9aff1f5c3e98cb507b24f52697c59316962c145d089b317e65874a944a01969a2a7452e8a1716ba2e245888b8117261a245d0836114024a6c4d689b31356190c32382ff05fa314c63f8bf317761f5c46587d307b243e43958841047210143b59064857b164c097861b0c060af46bf87830ffe0fec87b8d2f25e626b47d886dd00c534be5958b1506c20bec3e089ab1f622eec69793c29aff2c445c99427164d0af6097823d0c3604f43c187ff084e0af45b08b0716b652cc5d089ad1aee31fc577881f16ae198e36e94671afd0af62c9812f027a198c30d87830ffe109c1fd823d0f7a13c44d689ab136e314c5dd882f18ee0af454c8b8d161e5c94b3385a91ad64a4c57b896d16ea1b74a3394411aff46646bf496d98fe314c80d923708ea208c420885f1a420cec5f3810701b50af62c987bd13562eec4d686630c361e0c3ff842707f608f415e86dd28ce4f0ca20919900c625b26bfc5931afd25b61148b1525922bf4bdc8248857b1ef44d68c5318ee26dc41789b512c226ac5dd8c7f0c361e0c3ff842707f6180c85085a71196207c3eb85a9196a1f4c6bb8b0b2e8a2a441ec872b06c2153402e882310825d64491885f254225b415e87b70d1e1a4491891ee857b26dc41789ad130222e438780db057a468a4b6c36112da0b0c17f96f5089942865bd8ebf08f650fc59f46638c361e0c3ff842707f6164c11e8b052cee2e844d689ab18fe2eec33187830b261b74a3393c3233208a49648aed1aff304444ec21f1141198e2c9865f96962d4440f8b46827b204c097cf0322965144097866329b6186c11e86892b36200c09e8b27305a35fc1fd888d0cbe164cac6821f2f5622741a095568cbf164c32f8803164e285c52e8a9d0a9a2ddc56f87bd135a32e46dc868911c60c0418189b7105e26cc5f98c5306ee220c949805d125e4284a7990f8a14326ac6528647214257126bfc61b0cc6200c5938093025e1ef44d989ab17e65a642d08d7e827b198c30d812f2b36200c04994db0b2608f4a4b84230eca15cc2b494e915f231c44d989b517e632c4211859319f6558459d82291bd60d4407c9727027a04fc27e84f72a0a1bc2acdc61b047a200c5e6d1071799)))) (q (q (ReplayFast.packedGroup 6 0x1c5c48183611d5a3b7a481c7c1135a26ac4db8c5318fe23045dd8ca5105e31dc76f954b0f9a4a7417d83fd1e5e0e44949833b047208dc5d4810710f63cf487c471793ee28f453e8b2b160250145908ba1034626b44d589b51d7e31fc652896108fa48dc3e68d6b0e2e10145d4883f20e645823cccb512e2a2c6a310c593007e001c067823d0c3623b43c683fb0b3e204c5fb92d307ea1b4c1148621060e1c5c97989ad135631fc5dd93731dbd1c5e4fb8a3d14fa2cac5808b2117420d844d689ab136e381c6298bbb105e117c2d346219e562e743e089ad135631fc5dd9333067218821fac78d0dca1eb4262871b141a0e7e1018248807f033c01f839f0e823ee21cfc23d019e001c01f83f50b260e7c8568717163a2d5c5778b590d0250ea38bc4f110062c9c3de89ad18a631dc4d58ca513662fcc65d8cb9136a08f41fa88030df6180c5c08a9d16ee2be4b89868106da0bd4082c2e5020a35f21cfc61b047a033c003803f07ea1e4c28f87ff07f63ed41cf87210fbe2c7457782652a9e0db417a87c307820544b1043f58a3e1e4c04995e50e4216845ea8a2507473a3caa7439f8b26033c01f87930c36001c28f87ff2b4e0fec0498803047a3ed4af2872117661f7c9fd8a250b42553c6ea8e8f2aa6063424e84bb0bf61ef44d58ca50b9a03e4a67955c807f5144067861b000e08f401f839f0b26095480f888d13ba081c1d1874121b90e8e58d947715d90e7e01f839f0ff2033c30d823d007e09543de89ad13662fcc65d8007073e22341d1859f09961e641fa866390062dda1fac7651006164caef93e10452535c1a8808b022a17fc48189571cbe146c38b871107ea081427a82071afa198c5754957a8925972481d067300d1e6611e8ef92dc50e8e30d823d04aa029c2cf83a30a361c44a2786638c26459a1d1c3a30c3e5124a4743a382ce585c5d9871e873f186c11e8803220e1ffa12ac8ed0f1a10ac044403f819e186c0038593007e1e3444682550e82407c3568b9d08da1f044d68c530b4e0e8a12ac0cf100600fc3c6800704aa13c43b286fb0c062c443de89ad18a631dc1cf89ab194a4a744db882f06c20ff41c8879917010e7e3de89ab194a4a745dd89b317e626d44d68a7d16462c843e68eaf27c2198c5d682ff280109562c987bd13662fcc3c6876513fe2a145228b1b160a2d245a390370d7e12bc94a403f800e033c11e861b25fe00fc12a888d2fe6200c5888603000e033c401823d085a1ef44d689b7105e26ac6528bbb09e2068c1fd86fb06c20e445938799047a10b40d18603073e07a4a474255807e4bfc00383fb10062c441b087c1135632945dd88030c062c9c17d8f2f067608a408386db093a171c81f822f15bd00fe06792ff047a001c2cf83fb0b262c141b08255007e2d2212ac42d037e40ac481874104aa5414bf949038b262c1458d82fb06c21f044d58bbb2faa3cbc11486db0da6131427484eb028e42b40748bb31e365c623ccc3610f7a26ac65287cd135a314c63b8bbb136a198c806929504721af4a0185c68cc70ff42028ba9109a23f4abb439f98a631dc54a8b23161a57545b9836118a64a4c460901b1f120bec19d8107104204bc43f815f073d0e8e5a48b1b160a0d841fe803f8f8a26ac5dd9670800f033c11e80072d0a5d7a003c0cf047a00fc00389b0807f0cbc21193112c363c3a003c0cf2d0a198c21383a30c3608f4067803f266e204c2138e0b0b2659dc5d089ad18a6169c236836107f626dc417929313562eec703801100260054496803111de001c6b5896d22ca5c42331c3a30c36033c255d3010ffd0e8e30d80cf07461fe44e08ffc8747186c06787ff1c6e200c11e972e807f23b43c68427011200fcac6435b913a1ac215fd56117190a7e5c4957b16ee1a0c848413d86b61e62097c8411af22074986810723dd033e097823d0c36164c067813d170600ac1d18b13292e204c3c496b5057e05c470d829e8747164c09e80cf169e08f40978b5f120624fc5c187cd17161a24015897512b62e5c5508a611436180ca428afb074612ac4e18f010b4e11b45c880072dee1ab4358874d14c512ae465961d1afd0e8e5c58689172e298450d8b790956207c3b589c3138a3c0422289850b4e247c9508c08857f2e5c5c5823d0c365ad490b8171084e0a7c1de83bf07ca099410087d7138a1ffc4c288130f521d94bf78c13282d04f630d823d0b2604bc067890311a22e5c5c58b4f14020fec15f8307027a2ca41e38c8f138626f478088dd0b52169c23683a308565ad440986630dba30a2331c42b287e3ca21d1cb5f14c2286c589887505f60e8c1d090cb030202bc1379042827b0afc30d812f14020fec2c980cf16be2d3c11e890312b632d44798603027a108c2138b132d6a153433191a112ad198e3c1866292af2e5c5c58aa114c2286c5bc9417103e1a0c4e189c5088a3c044c2891f109a169c949901b25422104134870c857f186c0978a0107f61adc2c980cf16be2d3c5cb823d1206256c65a88f311a22e2c5508a6114362bec68989c3137a3c0446388dd05ca443415f8b2912ae10aca9f96b504da09bc135854d21f12806b9f87fe92af0bd4589958b2e023cbc1fe86830d22094215fc593019e2d3c0978b9715f6344c4e18f01221a2d7c17288c72cb6186c11e890312b632d447988d11542298450d813d0f06) (ReplayFast.packedGroup 6 0x1becabd895b0c762cec2e3909517493d964e7893f0c761fbc1fd8e7f19213cf631d8f3c9ec30e0434986fb2af61c9c394863b0d06314c46f8f2f1002055c79ed1810c0e2c9c0a883e7077606e6b47832482af2e541c0863b142e297454e86fb1af221040ab92431e72341c4e890ae82af2e5431d8a1714ba2a7472095ff2a5a2e044e889d7045208b41188e2906920d34b6f8eaf07f603e4424881d03ae055c0dc4f3987023f2479f80f9192205348dc8da89e5f17e42fb8b3b17ca2d32794cdad0b553c6ebfc85249e0729bcb854ead839619b2747c825121e172c2e38f19000a12ca71bc4b7090a13e270dc071190e3d826ffc5a9169d311e5b08d3116dd19ce3de8c4719b919b633680070ce536163de8b969aff12ec2c184f89aa72dac79f8b5c9a470ba41ff91a49a2b1b8435649bf816206245e1419f833e26fc86d419f81de067c19589bf843e26862ca8d14833f348c5648d53033e2c5c1af806d077e002c9a68b9b165a43bc2c885950b2e0bec5b18d6113422f9c36f821f137e23420cfc0ef070233fc19483270d52067c2e04d539a462b245a080ef00da17a40ef8d53162e0e0457283270b260dd4022800b269a403c5cd8b2d0cf225744b28871105e04ccbb991529aa7164c2d28d371a4634be6028ac89a473f246274d158b2e2682627c0ef070a17dca1e814e9893164c0164c2984263c4c62d80d101b249aa607c327269e03bc15a8070980b170c6024c098b8600f4602d00f1d092fde2c981cc975b1e943f24b9d8dbe517ca2b4a639fba3454b3f4a5787ae102468992b91392231c469882f06224bb493f4a01800e2c7a4e0cdb31363234c95c499f8fee1fe40e741a98352069c19d496d85fa2a1a49ccb532ec22df23a7cf29169d1c5e3ca972084ab23b421482548c3746acb7d42a58e561cb4420423d802a0044009899e83db55ec3e94089840e37fa003c5930c3608f4003802d01121e340f690510e2e09542cc82a48e2f164c01684bb14010a9600381ed0b2600b4044878d20a200f430d859f136213144028717173a0a921adcefd2f390a9600381ed0b2600b436f80890f1a00f430d88ed0da608f412481ff0d6211b4101871b246a1c8ca488613085a06fc91e822907f6201438b83f30342031c5c982a50b5a2d32152c9311e022eec4e1928b0e9d07b62cc8593000e00f411e861b005a022438b8805054a07b401e896c854b23b412a842b0a3e3ed41528a5683db1c5c2c980070c3600b4044878d007a23b42cf83fb0df6201411e8603136240ac21684c5037e283436887c70f924ad47e4814d002e080c0ff94910e363ce428d87231e5655243b1828f1a9a07b2044c5990b26001c01680890dbe201401e823d13820d6c54d85a126561e5c531842b114209148fe893886b7164c003802d0e2e201404486df114200f41ad87230d5e081c10f8b93162259fc57c95e113852a5646389e086b7164c003802d0e2e201404486df138222840f48693007a1adc5a68b930fa6270c4e48f01118e234c417835b152a2e76b7c94a8952b3cac588962315f25034128c25125910d6e58085a708da1ac41ad8207144e2ba2531c6df0146303c47449c18112001c4e08a018b2600b436f919928be30442d097489383164c003802d01121b7c2cf85a12d7526c62c9803d1aa600b214fc015280d02262cc80070e2e164c01e802d100a0a7c37380890ff222844d88dd31eb2127407c8b5d172658048ee89c29363164c003803d0e2e201414f896d92da00b2044c0070b2600b414f880501121c5c01e861b0ffe10ac4b6cb9329522ddc92197708e9f2c049648ae8853f1c5c00388050112024c2c9802d0e9e1fe42cf85a10116131414f824525f6374a14fc03d164e2c4417d829e9207578cb45479988ce131214fc29f17251d3e00388050112024c2c9802d0c361ffc0e4859f0b4213147e486db0da25d243e387c923723ce460240898b321d3c0038593005a08f43fc80890dce028a044c593000e00f411e874f085a1fe44028717005a186c2cf85a10112023c1228dd728be1f1c3e48fc9069a1e64810828b283e08141138327018e2d342d48f01138658045c947998c3e313c0c695888e9f001c2c9802d047a186c3ff880524a11c5e400800685272d0c58d8b051ef20a4cbea4621a0ba036a003c599000d0fd63a787b487471e2440940cf8dba1b4201fcc490f7900ae19793d8800f164c0678007007e00ac3c683a30e2e2e421d1c0cf000e186c2c9803f005623b42cf83fb0f1a2ca411e825516260bec7818b971026437c1fa88d10da608a48d08f2e820b314c65d93a70b4d00fe00380cf0df6164c11e8603007e18843c988132d621c5c7dc83a30e46404c3e089ad18fe4cf48c68b51154a287c5328b8516562dec0828afc8747147c3c980930e423d9451285a12bc60e8a082c7bd135632944d98bf3135a32ec6298cb9136a1a041b682f50782041238bc51f181657947e78a6f0da5188630d823d019e1c5c06786210b2600fc003861b25a61e644b6888d2a0226c4301890306a62e741b097ab267d26c65808ba1135a314c2d3846d22ca2c9a4b6c0cf000e00fc310823d0f1a204c36e97f08c43186c11e80cf0c421c5e01f80070956167cab4842b1c16004475693a08c43180c2c9823d019e1bec003803f0c424b4c38b950092af0becbe547178f32)) (q (ReplayFast.packedGroup 6 0x273c63f89d11a0e3c0400786e3070a490c7e485cb0b8e19e407c849d03a2429c0a280c70b52197a7f3cb47103e2d2a7e8caa7007a003c403900f17c3077c33c895918962f845b18edf9a222c1a5f0c1df025219e44ac8c4b12b631fc4ae8f0117c23a1451c89f314f22c1458b8b15193a406c91b931d19ad2a9e403800f154e490c76f8ac915662ae4bc68ac69dbf5e744c18fd117c23b7c5cd8b17165a3c2c17d927d11e53b7e3228cd713a2273c6838c7f2b6637dc76f4fd196c22d8c58e8d4d22ad2a9e00786e3100e570c7bc89830c8a335c4e889cf1a0e31fc2e3849d214e2a9cb00980b04ce2caa7bccb5716862cc4a72933c9b2324e4596952319c2323a553caa71a5f4d6c58a4c7b87760ed40e292f4983f0fec1da898298132c145a18b531ef22d1498b8c2d0fd92a9e5828b0b161e2c0c58a84d708f655124c1d0ef2c9a587a367cb212e3e2caa26bcfff16290ece80695c7067d0d6e7f38b9a853f2d945b7872516d1078659f847b16f5046e23d8d5a803f1024584400f801e087c859801f0f4a033a00fc49d001e087c859874d0e961c8c37197ab070a0e041a98c131a82006c40287a5278608a4101801f0b222a9a00fc01f01de067c19595d1230a0efc7ee89cf13ae31fc41787d51305007e358846d1822519c08d86cf039a57440b2900f018e0ecc1fd87ef13a2275478088711a0e25842d78fd1003e42b208dc46d17362c5c5b18ac918120d6a007c6e302360064861800f19fe0e0426b905127864cac2608461097e091c2fe8fc90d5a0a7c0f0875a89af046c3d28c1e801f046c26b84c10236135c23086e30d5a1e949e18249012208a43ad87230d62201c402849d218643748db8353070a0c6c18f8fd303ca36440078d2f0d9f1b3c58a8c7b16c11b3e3e990730d9e270a6c8c62f1b2206840a890a116c22c1c9e88b5489af1b8c26b50dd8dc6046c86e90c30bfa1f2c402880700321ab47e487230eb61d343d280e92cde4f0c1248091024e05140e8859f201e19e44ad895918fe312c7ee8b9b25162cb286ec4b709ad430e2ca811aa15b38d455c50a1a1422c2456b8abb08125bf2850c64f0b8e24fc833c8df0c0d36465cd8b1716c62b247048d909a5f2b9458b8b63159243bcb7e4c7b958e2b8caa196fc8d9f234c68385411566364458e4541ac9a403226bd26f019d046e85086e30eb25bdc4038597017e030c367875b00e21ab424685410236419c3c28787098a135a08dccff070217f419390ff02360fda367c8070dc61d642cb85a12142201480780c3017e01b436780cf0dae23a43b287870f4a0924356838102363244249832707f65be41df90dd0fe227544eb8961105e19e44c193a903be2ada4c1cac715c631ec59546cf900e1b8c3ac85970b4218bc8508805201e031406180bf093a430c85686cf21fe07940d083e521ee0ca41a9838120e65e744c18d2ea1ff0e149218da92fb143de317900f03ca068418d8cc70bfa028c123979d1306437e58b8d2f9a5e2d8a4c1d7c11305430e24e88070dc61d642cb85a12142201480780c5018602fc0498091098a5be4861824919fe0e0408d8c9109c60c9c1fd8d15077e1c8c86e87ef13a2273c6838c7f0b8e1f645b050dd97362b945648b2d06ea20e2861d6f9100e18bc402900f0dc65bdc3698c250ef61e9485986ad08da138c8db831b03425aa40e8979d215f41dc33c50ad8da6517c3c3801091d3033c3c288e8a1431b8c2ce8758a0e72c5c58a8ab122ae2c021d9c3e5076529ce53981349d4b1fb44e889d51e0225842d78b451d4a2ada60fc6e30d5a1e1c3c296f708c2121424380150dae3f24038824919fe0e0460f90a10b3641ca850c1152141078608a81e1214303a40a250738b2a12142fe50678da61ed416882489f7f34442048fbf13a1417631f8b08833317dc0a7814b0b82066493050439272169a81fc32316e140de08c9562a0432c5c5c382332401407e11080709ffb07fc82a4fb98e9610427dac4ff0b22165c3d5932b244534ee7808d6716a5034e69d82eb01a620fa252c4a1094a2eaa7b2c59b2e920c927b0c4eb1f913cf665d88e323fe0c6417c8bc707aa35e2521d26d0d1e1cca182d1ff05ee1ccc0abc69111c504e609c8b930d26055c5c483830c760c1400b801b1e7a48bc07685f7077e0ca43eb9749137a0d2445e880f0c0a1fe42808a429e7b170c79cc6031d650c1634981391726055c1c1832f025218ec50b8a5d1476031c07680e3169a36ec2d48451126222f430286070b5224dc5f48931194a34142e591190aae06b4085886511fa43fc9ca850e8273055c5c483830c76170c3018693027220045ca830513a23c046838f3913f22d347598f2f8b52031c51d49f9a45e03b43f1800b09161702182c7ef1fd21fac1fd8b270eca40147d183e713f104e60ab8b89070618ec2e186030d2617e42fb8f2f16762d344988c4b1c262e047598a3b01c603a409c85a31766324423583fb0e321e343f78b9482af2b7c1828cb90d063d8434e830518a63cbc63f838319724f7c5c988010d26237c79e8683040e084419281570a56002a182cf65172a20041824d49827247f46a48a3a860b2e4c34986fb2af61a0c183832f0c76285c52e8a9d15be3ed49218b810fa642444e189bd12d622f434e869b22b21814303820b0a5e115482080b706093ed6349893f1726) (q (ReplayFast.packedGroup 6 0x323a69bc5991a6d364613683a098030f146004d49801e201c05c86e3191e272441789bd1896270c78088050fe246dc8e885ed1a9246d432f8ad115b23b7475b80c70eca28ec12286d29a932d4c5a88b1b156e5ebc8ab4d37900a1fc4403828d2a66003c05c8d37248636443228f789a6f201c402828d2a661fc46a48645165a323c63f88d11a6d35264038805051a54cc3f88b63163a2ae48ab837515a934de40280b9051a1fc43228ac9165a21d4bd08b168fe30a3405c8807100a46dc007803d201e170c2f68e110fe22f843e989c312d63c046a4863f208634da6a4cb4516662d945b48edd08f61a0c0638db70d412f865cd863f16dd1fc61ad863f053d0a36007880701721b8c8db828d0fe22d445a191d1156e077c33c895b18fe38447f347f18dc6003c8db880501720a343f88b6323a217b4564893912691fc6371800f236e201c1468be11a92314c780895b138619e433b87d30a6a1fc499e91d12e811fc6371800f236e201c05c828d17c23c044e187d705460efc629895b207a24c445e8c4b007a0c9c6cf91d11c220a7cb9586050a12207c37f8a5114164c743f84e118dc617548534d9f9e02270c629895b16ae42b4a2980e901c612645ad4d498dc6003c8db8807051a2f846a48b570b4e16a423d80c716620c9c92183bf1cb242b26a4c6e3001e46dc403828d17c247442f685a71b3e11ec6a48abc9b3f2ad46a4c1df0b5219e4063895b26420c9a69ecabd249e57625f0cb6123a217b456381e1126b077c857428d801e201c05c86e3100a0a34921893516a22e6c5bd81e10b4e24c449b8c4b194a22f45f48fe90b8e2cac24e803d214e2dbcc058b8d0fd6181437f869a926b0a34921800f100e02e4402893516a624e46c885a7007a24c47808b71117a270c30287d30a021c8cb09835a926b003c8db80b9051a04a42e186b7126a270c4de89c71e02341c625896121ae35a466b903d059a0fec51b8d3d1a92324251bd1170b86171c2d3954b212a102474749358dc6003c05c828d248624d4b0090a7093a46f45908b191c222c6a49ac6e3001e02e43eb83bf051a0c9c06380e901c6126449a8fe68933429c3bd8ff309323fc249ac5a91a0a24c424e8c4b1b3d0a360078805100e02e449a85c3051a2f84558428d8dc6003c4028807017224d451b8fdf0cf2077c5648ab7051a430e1228ded9bda0d22146c0bb1476324406383fb05193f7e2e191b7017217f4007880512ba256c7808c7f191e3f7c5be8b53165a207c2d48b8f018e1dec99683a52c0a0ca27efc9591896256c63f87d719ae0efc1fd832523fa32440ff80ba946f2b1c58a8b5103be19e44ae8f011a0e16a42e380c7093a0ca41938dd3146d24d62e1893521862b1a49ac9351d0a2b2249acf7719e25e0c55b4933a1de2b1a05cc7bb0dc60c1c8db8805100e4ebc51985e90b2602e4807893315aa449c59890ad06ea01140ef893492671eec3718307001e46dc4028807275e28cc2f485930172403c87b89330cf2077c55e8ac7156a3f7c4e189d10fae10ec3f74fdf8cf225ac68385c7093a42548538fdf2e5524ce4ae895910e2341c62587ef07f647f4648824501f228ec98b80c7126543de5728ac916820dd46d6c1df008a19e449ac95d10e22a5c6d681348173437c80785a5126a02e458390ad199f333c9e740b9a01e35347b190f71a0e171c24e8d9f139e275446f89610c0a181c33c86770a5a05fc0ef80b9156143de4ae89d10cf233c40ef8ab0a1df430c58a50dd93062c5c5cd8b6315922cb46a694a492672aec56b8375126502ee51d80bb25a9430e5cd95331eed42863228f779eee33c27b1cac715c62c545b78b3f16c2077c96780450206476a711c86d1c3b312c9e747ab8da21eac27e40e193a221c4b32813481731024678864513a227544eb887111a6341c4b0882f224a40f46fb8aad145a2ad4115939f22be210442e881d01c20bfc08391190171326e00d9054926b2dc45848abb003e0d7c49a4aa788c249c249acf2116e22d5455d8ad714d6011464d81df1ec5197e403845f8dc6117c8e8804b001e2a9c7e8865f1592077c47c8c8f0fa62cb4391835b0ef61c6c14294c291f32d4c4e189c71e0225842d3867f127215e471d465f801e1b8c8e8865f15622af455d863f279e4f444e787230e4a237c49a8ac08cbf1b8c8e88d4d001e077c47c905d161219e44ad8c7f11be1f4c30287230cbe135a47cc1df009623e470e8b4491f310240ef8fe3279e344465187ed149a281c5b28a8d15ae23e433f895b12ca31fc41787d3246e113439782c30c6523e65468a07149a077c2bc8e3b166611ec2bf8e23138e23e491b96cd1fff0ba42264fe393a2273c4ea89d71e0231fc4b0882f18ee232c3e986790cfe56fc22685351bea18fc324864b1af229349ee8ad69fa32b1c58a8b9b16de077c70ec63f1d3a4f3a553c59908bd24d6302865f8ef645e222fcfd1154e00f4007900f08be2d5c5a18ab916c62c1c9218d11166224d44e8445f801e2a9c01e900f100e3f4470e845f147227cc53c8b0516162c545588b092486197c5818cd71ad211eca4382cd081a15542d388491e0246c44e192369c3b1b8c0078b531592490c49c85a71fc624c470e90a688bf003c1838cf1081227444e789d71e02234c417865f145a29b44f38ab7157a2b1c6a685a708be16a232fc9d512c2) (ReplayFast.packedGroup 6 0x1ccc4aa8681223a382c4718cb92dae456463f8c53125a23bc018820b137e10e44d449c19e1e2fba4dfc5a9272a169c23a8699137e1f6a4d2c74121c91cce009801500221ccc88e89a48e6700ecb5a8013002a00443de89ad18fe4e840098015002227044d48007151e00ecb5a87bd135a31fc3eb8c530b5206243e982a311de24b475f8537108a26346bc88791082237c3498031071e3c3c9b284551a4246ac39949c19382382c21ccbef1e1e0cbc01d8d41077e10e41eb82071c92454221cc3db2dae08cc01d96b506ca609c4d98c8b1e0e26d44b08bf3135a31fc00a8013002224b4477803104b6097c174843908862efc3db8e310d861f4c33f855f1a52134c7234d41adae00ecb5a8bef1e1e0d946b94bef80765ad4c1389ad18fe00540098011274106ce4d58bbb04660d944d98bf30d821edc19e833903661a2c362901d194a322c5f78103020e33bc5e391bf221d2706b6b803b2d6a0ddc3e289ab194a00540098011224e5fb40038a8f12c70c8c5e7494f8c9e18142e384590a1d252676686d88d1b00ecb5a98271356312c34680150026004477c80851a221fbc6cd89a68d1b005400980110c8a18fc87b432d8fda41a497542bd867a0cfc17f82fd2f8502e698b864f20d500ee00980150022007401d8591065900ee009801500221a346df80150026004434680b92fda1bbc01d80410be62014a6484fd0af20af499b8d41279d1a3615e9337296602e4bf6868d0bf24b4485094c9000e0f34547468d802600540088041007602e4bf686ef057a4cdc70184fd11d215e40168805151e53249fb93ce865b02e4bf68013002a00440208ef9010a308c2f6802d2282179205cc015002600444a780b90022004c00a8591296601044a48ddb11d2029c25386e9057a4cdc40294c9065a37044bd88af279236fa196c23306ba129c00a8013002224b447780310f6e1a34344868b24fe08f446a88d70e72322c5f988af0d5e1b142e692e3040e439c196494981721644a59894925a22014a6482bd21424cda4a5c2f3138125263498805299202e415e93370b2252cc4038e0b19e2004400980150172164440294c9057a4cdc01d96d725b24bbc8a843cd8c763a1205cc8050026005400889a901721b8c0168a8f12c6255405382bd266e5b5c7cf94c906ba1a0423d80150026004449688ef0062385c79a85a72f221dc43978931126e3c0417f8c4b12e62fa464589c31a2237044658655094204ea05cc013002a00444d4896312aa11ec15e93370082021440388051c1653248cc8949005a073436c80b912960f346a251999c4a4f3a4b1c013002a004402088e9005a2a3c8cc962f057a00540098011100a532431f8962a333004c00a801113520104474802d151e0af499b846d0b4e24c46258805279e53228a5c6e3214d0af640294c9057a4b440ef914b1df20214612915106d6201c705859129660d441fd8cd720d253428a5c2bd25a23be40428c2522a2005400980111352201c7798e0a857b0e0c00a8013057945064028670a24f3ee400e511d900658ca883c06b04fa506287fc0150026004466b8c7321ef4afca5950ef87061fec1a550dd922a341c8a3915f17553f4686e8fd1039a5db4016845f101d43762c8893392662d82857ccab2ae941d69998b2b05f62c52670cce11a25410e5a08aeb0b4a2ad4ac881cd166640d631f925aa003091405d4fe7a6761faa7efc3fb20693ef602683810cbd394e1c28e5320fe06fc6d44f799fc631f27bbd0511d2b504436b4e598d566082708c5450656578c2df863087672c741d988d31f7936de58b8b6315925d5c5964d9f9f8a4d0c8664a439d2a1ef2182c5090ed21c22002cc7f18a61f5c3e985a70546062429b8d791046017442f8907131e367c00280db061a0c1452188e2800b0014058927d0901367e62985a70a6e237c23d846f0e660c1406d80b1015e238c381860a860b314c2d38537221a0c145e34559800a02bc30586070ab2143a6a4c6450c762c5c0038b089a8318fc69bd07513a912663e8804d07021264402918508bd1eae58b8b2d05f6437224cc4990fa201341c087ab100a117c2c88b628f57126402683850f56201456447ab893201341c0800f0dc6077c33c87ab100a2c5a3d5c95b18fe257468387d120024b3c24e87d3214e1d661ad8007053d12663e8804d070a0e0400787e708be1d6469b849916ae2af47bb8b0a8eb31f9c8c24499809a0e043e887e708be0e1424c8ab103be19e44ad895918fe312c40f8d4089331f9c02683811a6e1f4422f8759070a0d4c37193750fae207c1df8d4113a2275443888d312c21fc43bd86d3045212644c183b2893317cc0269343070a0e041a986e30b2e1b4c3d584b72e920cac06380ef0932560a6a0c7ef0fd63f748f583fb0eca40142ca859714bd34de02683810fa21f9c2c8845e8eb31b8c02683810fa21f9c22f80b90b26165c3ac8d4100361f9c2c8918520aa080c47c8093098a1b443b28c7b077e2aaa47cc203086a3dfc1de83e502ed1fc6b9586788eb31b8c02683810fa21f9c22f85950eb10a369678abc817301341c087d10fce117c2c9804d07020e141a980b915762acc31f91bc817302e431f9157163d02e69bd8fdc809b003c37191b7100a201c05c828d0fe234dc8078be123a217b402688f90c7e2aec6a48b1e91f32b2459681df11f2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d28a0ccb50cee057448ec54f123944d617993cf23324c547df89d1139e40ec23a81071a0e11ec818502da22640b2893c0d703be49642d7511d915e3cfa887ccb918a65c0a87fcaf124b62aea87bc427084a0042879c6690021439e31f8e649c670bcc71950e5970e2c5c5728f331659431e1c097ab218a4d5467f85d70245355e6ab87d2a18b0e049aa80910392092c8fe506f8b361674863808b049e319a835c5a90b4e4f0406a80cd258541a614283ba93475ac439c96b30e321c6c4d18010882b1dcc20a87ec9fef47543e94ff184863fdc3694fb78d5e1ab4110849100e13e7e15a82249ec357c45ca47118a7e4fbc3884763856a1d8a787c7d317353c1e9988a0a811f1684046c59f0117022c047808d00211c4638886d09d9b1704300c5910c013a9649c95229cfb1dec036873d0f6a14e47f847878f0e1e140084e478c9e2dba705c4bb1fdd380e63f8ba9255e20fa6edcb23161a21d455f4dbf96d62d7457c8ac3172618ec72e4dbb98c63f5a6cdcb1d05f62c1a6b0c37f20fd35163b28fb69a831e0c8804d2185fa0bfc40e8d098a161812611cc631fb92fde0ff824880af03e402b4befa63630b498b4a8f8c9e342498d4029841a000c0148311031244d251fc81908a616aa50cc8bd137927063818604935300d401b92011471269e3f582cd0fdd25563278e7c925b10ac00849179e8a16dca3a48ef82f620d60f281a08d1b025421a45a388f62ad211ec0a70b3a08f441a449587020c9a11ec3e7014e08f405f8326847b0f9c2438801014e125480785a3100e0e0411e83fb018a325a2d1cac903be165c5a98e850cf22c5c4ae83812f9d12564008bf6847b08f455d90a1161110e65608e85161d08f698d89d512c260d20cec1df1585029e24383e7047a12540538325064e5e7c21c40a7892a08f401e819d1d3e201c400848707ce0e049a187c90f96029c195968b2f3e3d5c1dd82d70e260a1412486d3125a166c23292231ac2403cbeb9520814f0f9c15a968f044a4d641dd8c7b014e006c0e2806d1eae10d439080950a4512561f385a3064e1f2c24a45a3833a3a7c3ab874107ce08f401e8723100e2004243979f07760edcb54826507f6006c462821f04061f2460885a318462e54aff87ed139e2604bfa44a1970e57fc7524495890e0f9c025819d1d3e1d0411e803d100e2004193928907021f2410f86ab125a166c234900f1eee13eca97423d833a3a7c1f3823d190e1d540778c0f25121f2c35585c0847b12840ce8e9f100e0f9c34688ef12aa125411e80710eba03bc9f9423d890e151c2a18593009643cc11e44959d3e201c4008487092a16442c98595047a1f2467f9055172a41bc5c091e5122e5cca24acbb30e8e03bc24a495587ce0b541018fa1140a03bc5d948ef87ce1f2c0dc468d833a3a7c403880107ce4d641dd81c50d1a0c9c2c993228d1b0eec0e2838126861f243e58c7b086a53e404a978b0b2a16442c986d326ba4c8c8cb85c08943067474f806b055a164c053419d9002121c1f387df0d1a28640ce8f45055216dc195419d92060804154892d11de067425083270f92119435648ef81e601c41938a050a8a1f24356468d8c460732250c06b033a2812243c3e7070a0c9c0718325245a00f407480a7040224b415480711002121c34688ef201e255404882891766146438c87650fd6274478083e7070a0c9c074922d007a038c053832504020aa4400848712aa02441448bb3125a01c474f85450126201c28c87190f46269c3e386ad11de12824d3ccc72d1d25560bb82d7086a0eda496c08f011a022c01d48ef870a0c9c071922d007a17c42cd808f011619c4ae440a787ce029a346c8011441121e4038801172a0f9c1c2832701d20c94916803d01c624b4400868d201e23bc243968e925b0f9c9ac83bb084205da243c3e7070a0c9c07180e9245a00f419295d3043e08846438dbb1d3e121c29e86ad0dbe4d5408a8177076e4ba41fd928f0e3123be1c283e7245a00f4192832701c61a34400900f100e03a406389d113aa3c04683896111de574cb7c821f190e36ec24386ad0dbe57a4c1585ae91df2744780838507ce48b401e832701c61a3440084a1a01e031c25085a916891a361c28f651d7112864e788df07ce0e14192860702a210e6b4783ba847b0f9c1928327147e5a3c07780a7a8da4d62042d0072bdd010662588bd254d005682a84690dad004e8e885f11ca604647b085e4802300540088013003a1a34a648013002a0044985803b2d6a021434694c90026005400880410062029c21c8783019e25543e189ad18fe283440f823c812f1cac3e94031802a004c0088ef9010a00c44d38d9b00765ad4b6b8377012e53243e289ab189643fa018c03b2d6a5b5c1bb809729921f144d58bbb189626cc5f989ad18a6004c00a8011008224b447780311df208cc204822b067e49fc3db82ff1a2226fc3f686c30c7217140da877329662ea42f288190942114cbf685e70b4e26a24dfccfd0ee2157436247338f6e0bdc17c881d18ae21343b986c0812f00ecb5a84390f86025c4d64439adae00ec1bb96b4812f00ecb5a80971366609a04bc0150026004401d96b50e662554340911d1c16238c65c87e72dae23bc0188c8b17e610e49c18c3f13821a041b282331c620bfc17e809719ba157c22990c50eed10e600a80130022) (ReplayFast.packedGroup 6 0x734a1d916707de145c28980f301160ca42cc81ff2f42131436d943d8eca2884beb8d1e856f201c2c9802d000e14fc78d86df0eba0adc3e4977d2877201c2c9800725e30734adb4f1ba5e2572c78d543789821b42978c56f0f425cd404892f0a1ab0b6c1274bd9901e2f645ca86df18225d247648b4d21aa517c1fc8b6b16224664adb846d268d2f665a68b9516d62c447e08bd9279d40dea128fc90be216442ce8383206d50ce1798a5786d2295aa12c5a315f2164409085a30b322e545b58ac3206a2d322d1c1210b224b0490085990b3607a440394250b462adc5a993751cba2d422d1c1e9100e50946b285a3158e509e5f0925a9acb2b24bcc97768b4707a440394250b4618fc7798aba8b47201c6b281e9284a43fca1385a31ace44342d382e518ee344c3748c11145a11bc4de89c71ce6081c40e88bd12c2003443e86070cf2075c0ae5427900e18bc4988c531e0222f44ad89c30c0a181c33c967f175e1f5c280815103a21c8c1df935103420eecafe82010dd2304aa12ca75146a27bc5578af115da2bac57f8afd0c7e38d44ae895b1e0231fc83583d90fad168e6b385a70b462af2a08c3bd286e0ed2821c5990b3a48042ee94c72ade50dc7b34bdba20a2f6c4374e73902a5564557481586d60dd456544c79ce65fa457341218b3a16642c892c10242131c4008805282220145c088010c5e1fe41fd8f0120862054211842b07e605ec0f281a115f24f94b3f89c9105e56542d485a701ae11b42d195551579205678096c71ce62be446988c71e020bcc6c689a917c64f941eb89e10626344c056888b139220544178d96a7cb4f9456350439e0220145c090430d122be4a1295972d8d50961fd8423100a5572a08c9c315f250166898b92a7cb359c5a84ed3ab2e2be2263c4c70b2220044028b9315f22d3456180d72a110bc692d8b5085c30b8410282af05e1177690094792479131e2ce859b098e19a43338fcd2c49131e2c88801100a131c2ee83508bab1e4c3ca8010898f20142c8812110021ffc26385730baa0d2c2eec0f917262be468989c310e25c9a2eac7cb068a1792263c59b098e379408f93e50bc90486900812123ee17749e980110baa091497b45d5824247dc2ee8805100216442ce859b070e3b4c36f8cc718221754bfb45dd8b3a166c2ee86692c9d3b4eb7f88ed2af63b4c5a6540393864f667808fc0824348043fc8121186f55a42618dd482431fe4a01859110021fec402859d24020e1c66396ff186e33d421384c30242179261bd67f13863c0446396c715f239cc9f98b4d186e4f62a01c7c70baa1b421e4c2f30791410ea018b4a9acb410c59743f1900e1d04a0286df0b2200b4a0888012402166c2ce8d652b7645744e6924f0e36148c3d1806d0a7a024416f81772ade0fc26b2c59b24021d044d293511aca34fc7a09168a8231644a0287c9118a4802a02c59121ab1d0435689dd252e56ec11e90d4a8072b046b38af6a7ef18f430253f396362acc6b38ae8a7bb1424a2e53d9957a2ab45158aae9c9b129c7268d58a74f0ff490e53a186d2249c497883f10760bac02482631132314c65d910d28654e5639d871aa6eb18fc5a2537395a22b546ac8adaa6d311ec8cc535b91aa2fcc64588d119721a041198dc1042653dc2688c3ea67f2d1c58d8ad316923224576518f81a62ea2661ca2b1986463a99ec403163d4cee98d8aeea66f2b74568953b15a943c679590f116014cce59682f515fd477e8ef8b64a66317b437384bd101e1fdc3e785e52996526c08b838693371bac4cd532f95ba1c9456c45a38b462ada805c64f1fd138463a0915d2016384274ace950da14cb638b920122e94cae55e86e7161642845ab85ed097a012c0424d379a6e3fa280bcaef202e19140038afea62312749884e3ba00a4802042c0852bde179404994248ad317b43768e3b097a45b42b495eea643006cbdc53118eca4142986c96121594c2e1f78c86a60b4dec7f45301893a47445ae83852f56200411e952b20a21b5c16e9297297e024c2198c911eed4bfe07492fb86fe0c9a708ce110fc94bb6003863081cb039419552eb81ca022a3abc7572f994ba62709506a5ab48042cd97b90bda45b425e87972bdd4b4e80f83249c6f38dc25b858b0ad24142968d2cb01ca05a4bd483b6a5970e1475150618e724182961c63b2ead4afe1038a969c371bb470d52a78ae2072c00852a18e72203a93ecea90ade1c6a4d0cb7d0b26268493e9295850a1ab49278ea926a149f639c8b94a4e33d9c0c8956ea4df575c3e740df826604d405680dea0ab517c36b90552b3a5ed2935c01b002e5d2436586ae9e7b1dfc3c08010916f0da41098681197232ec64c869f116e14dc23a8f3c99e70e0c83f8eb919e6004a930c0171ba64cac2b987a0a4b32b0c5888b5d02062fba346c0930d1949465788aff15ce2bbc32792caa43b0bec90e900ca49f1c6c2b7871e9f771e3c7dd41438286025414183b505be48f62cd8599242f1c6c390853f0a45050e0a18325064e5a3c90b83ba82870e040a19231850a48020a1c3b5077645440e281430022199c3c987cb0bca15ac39052178b225e7a811d0231a2148062ce859b011529ae2e385cd0c7629aa8eec41f260947562fb838501da052a8dfc3812f41468e1fd947aa3432f945bb5135942e29745b59135172945461dd83b5038a)) (q (ReplayFast.packedGroup 6 0x490c59d8385198e46825eac3ef064d2e9657c83852486029c5ae85f70b26331c7e48b6b16ee04e496c48f9860e029c47c8b7714be2e945a68b770dbe0c1c2d3846d27f92e9612892f094bf09445ca80a70bee331c1c18b1105e6331c1a98b5d14be08a4929927e94bf1b7c76486d70eca1274a0448f984a22e540538b5d11f22d342fb890316220e0c5178fc9139603e4089859514be2e762c98b6a94bf3cfc05c8d070eca274452f8cd7048a3b2a4e5c34b029a052c8dc80eb03c5240e0538251169a546c56f836904262e545ae812914ba285c179942d12060f542c98b6b279e4dac7df89d10d0a1a1c08388c7178e415c18a4903842627844e588c291f3169c23d8b3b114316941838251172a029c5ae8a2f2a360e0cb3180811622073489a489d99c2169a364cb890d065dfa30ec2f3042636ba30cc3d70b1b0bcc7444251800e2dac0538b5d10022e4c128861d0c320e0c6f584230b1a331c365834b16ee1ffc56f81391d5a2be42b68d131be6561230cc38f16d62e4c30c889d1386271c68389611622029c5ae863b1e7e171c07c849d0d91227668987d715f20efc91746c995be0d7433c867703a215e43648fc92836490c2478af916ee1e861eb82f31cd91b260a391d5018e53fa30ccb11014e2dac5c98b5d0c7604a454e8a17169a184449f895b1e7e3c9c94e91610cee041c24e85790c32169c236941b305518664988f01117a270c30286070fae14b430c461d84a20e3c0038b6b10022e4c0538b5d0c7604a454e8a170bf21f2c3e385f716762d342c68b110c2224fc4ad8f3f30564a748b09089020e169c4988f01117a270c30387d70c3305741ec91128c232d345b58b93153a297450b85a198a600142d4458d9bd6108c123834b022a526c77c94d50da109460038b6b10022e4c0538b5d0c762c9c12885f90bee2d3464789c3138e3c0468389613056169a128c80117262c9c1e3800716d61adc2c682f51a26270c4e488c711a620bc2d08b77198e0d4c1c18adf001a2c44b11820904a116860038b6b10022e4c59383c70b1a344c4e188c70b3f28ac56f458d9726029c5ae863b15f2490c1c28fc9198e2ddc3eb81391386271c96c8f011a0e2584c159690822f006c2608f76814f145c588859d0b3216442cd80a706a60e1457c82f3022e16345ca942d0a962f622c6c6df15f2167c4008c111726081c7358d12822f2c445bb81170b1a167e3738cd310024cc208bcaf905e616445a68b95285a152c59d847b022d152e37384bd1a8a334a08bc591169a16648cc8b6a814f2b7c2c88b4d240216642ce85170be228bc6638b3b16ee11ec2a581170bc2029c36d8ff503fe080c2c68f650652066c5e88b890d06167c1148b1106ba23e4a16921d164d167e5c48b7710022e4cabd8ba48b1b2cec2c88b4d0b32166c2ce8af917b22f944008f0125722e4a053c0f90b22331c56f85990b3616745888765293653045ec8b7717122e54a16835d0fda27444e788d3110e36ac5c980a7164d152e5178b3b0b222d342f88cc716ee11ec7e487cf0b322dac2ce85171622558c0a5814d01d248ec2f286c91b5246e43ff91991729145e1c181191a664802289c6e709cf12f46e9920089c7108c83f449b8f9e02340039044892f17cc937430b8f0e1b62170c40915fd0ade55790a115dd0a4e6a48b0684872bfc1ad8bae82cf1f4c3eb960706b647d4abe40f393065ae2046c593011a2f54a1d83ed01e504961398af681e7167c2d089030436022a046c593011a03cc09285990706201c0168007039a167c2d0808b048a0d341a481152aca13141fc9644824b1664003808d01e6201c2c9802d039a059c12186df164e04940274243964e2ddc5c48b112a361a0c1334167800e2882092d321114103ce4038593005a001c0e692432b6d02362d08593005a001c0e6808d0dbe03cc64397d30fca1abc44e8f4081e7164c016808d0dbe049400381cd01e6006c0b38f1128be187c11482452e9216640c7819113060cacad4804f1ce60ecc58041678b32001c4038593024a023401680f30dbe52fc24e81cd2d42090cbd6816700220c2c7f88f59043e260c1498e73009e184487897a51565090e09288070b2600b404680f300361b7cb5d8243000e52fc24e81cd0c7219b47e981c102ce553493081a1173a260c6db8293018e5d243f786b121462742121c01b100e164c01686df000e06443f0861f0d5e3f4c0ff954d173903ce36f88a0811b001c2c981cd100e56dc403808d00da3d5c8b3408d811a164c079804b005a1664a3a807104861f94193832b0a8e150c3e487cb03fe13fc64d42438b2603cc0928593100e00b400d8007039a51d4038824309361b9cacf858d1fda024c6f44243900e164c0168007039a166400d8243092e46fc4c18a2105c20adc0498f111bd10adea5f87a1093a138c3698d0d0f9e08a41a982b685c3001c0488fd31bd1090e3f08242856f2c1c86782e08487201c2c9802d000e07342cc804b0a9646fc4c18a2104861f3c1a9831b1fe2520c1028229056e024c2b38de8856f0adca5f858d093a4cac3418d0d160e0b8690e8b1c856f2d6c56090a1161d090e2fe84e71afe52fa092c807000e164c016943f1e36144c28b808b056e1f940e68f410b32187430c806d237e10bc09280111b46090ca1e82e0a87f0adc3e488070b2600b437387e5000e) (ReplayFast.packedGroup 6 0x4cb25cec28700761e4c3904a5f8c9e516a308c7412541121e92c8b6a88ef1d0400392a082270d8458840a793fe4e1463b40578b2600f200ec5c30c76297ca8d401386ca26cc4d581b317e62eec652942b1b8204243db938b22163e5c4264005803a2d340098b3b000a17c45ae80a7005a2dac5c084a7005e24fc62985a708ee11bc31d8d0713a2257446f8d050252015c5ca88010c21015e31d86070c0a45847b48fe9015e4502002c00516220e0c02b8b95014e00740168b6b0c7e2d340098b3b17023f245e18b5d094e4f246828d07018e2574920814e800b015c5ca8005014e00740168b6b17020cbca3193cf13a22e744698af9090e573a02bc801000b00740098b3b000a2d740538b81005a2dac0948113064500164078bff162200745a680131676029c5c08b93153a297450b8adf1f9208cc1ae8c8915f20e1400287b705f65d1c59388d112ea38c43b28bed1b52053407c85df1e2e0cfa002ca1714ba2a740538b8100262cec00e8b4d17262c4456f8c8915f20e141ae82331f9200142d489311e022eec45f89c32b9e2f8c34487d707f62e241df8f6724010016053801d005a2dac5a68129153a297450b80c7000a015c0a54c8986ba0f5c1798d131de23a244e180d901a23c0444593c10d16446a5ffc0a7003a004c5e1c11907063f2491f8e532ac52e761798b9516d618fc56f87ef06ae22da446c64f2d064c6a00ecb9d111a2be400e8b1100262cec0538b81178624fc6838c7f13a24f3c5ca880128092f0e191945483f71a248d581fa974b16543158f450e92586413d924f0a45297e0038b6a911b007400981bd9f9247541c285f71cd206f496d401d8bee004c05383830f9e165c4468af90a06165400e821f0de52236a2a888d0026029c2cb8b951702170c59d951b0b262dac1918d0f2a5e341c20189d1164e544447dc595011522360098b3b014e2e04003880116d62e4c6898f8d0645140e07695dc827308cc1ab91c68227184449f401395be029c5c0850316ee044c09c8b1114be101420383fb111a004c11987a115f20e145d287d7077e23ec1924ba58d020fec0038b6b0fce2a7452e8a17138626f4714888b117a4f8466e87650abe1ffc412884d0c72266469087768a0704e45888a5f080a101c089888d000e2dac56f835d00260e3c0538b81153a297450b86932df22be41eb82f32f0e344c74489c3137a081c107820921b6231c45e8b4d217e0344445868b0432207443e884d0a064d9252fc11315be029c5c08139162208cc52f88f915f1297e089888d000e04e4588801315be029c5c08a9d14ba285c1c296f916ee2e949a6934f064e4b2c52f4ba5800e01b42958967077e0c9c1928a5f81c65a3ca3549678d0208cc1ae87d7138627244b58e29105e45647188cdd0892111c2af81dd233d23e64d892c8911b46cc08947a186ba1e82271d24b063104e609c8af902261f4454d8b770706004c56f80a71702138c5b58007092e00b2271c21306d20f5c54e8a5d142e344c74489c3137a0bdc17c896b118e484c90588bd22b20c6439788310c7e18ec5ca84e316b920c63038605030211545e1413995362ddc00981130fa2029c09c8b5d189220c209cc3830bf23584211926e802722345ca800716d623e454d8b7712ce2be409c8b5d023243bc009496795be2c9c47c8a9b16ee029c6448b8091f3029cae788d118fe57b4089488d82262c9c0408af9070a1f9c3e882518bf249ba089c0a7172609445ae8adf02262be48e8848710022c9c6798b9516220bec1ae88f90c7218fc4468b6a82272e4c4008b9504a22d7456f8369060e17e40538c4916d618fc4b382f3162204641c18a9b022616441a5834d2ac62ddc1fd82290086084c5ff87ee92cf2e4c4008b95014e31245b5863f04a22d7456f8369170223e408c838315360d2c5bb83fb12071a04471959891f32e545c08b1128c6548445bce2d17c509465c980a711422be4128802d16d6170c5a68b81153a297450b8801172a546c88488b71622518ca9082f306aa524a45bd315099a029c5c08129153a297450b8a9b15be2ddc10986811e2611f423a93a10b02425c4ad8959116e312c7f348a18b8617e40538b812df2121c5bb8b2710021a045ca951b1fd2273c4fc802d1d2620c609c8b6a84a30c1c2e180a70b4a09445bb88a10706200456f8b952a36084cb31811311f220045ca8b810b2a022c48182850e461f8460d83b51062259a089c01702264d52481c08b050a493c38d87a32a3a45da47cc213172a13345c08a5d142e2e24aff952d1c82416411689d105f225ac7148c1b187e3abc29b80092c05228658882f3014e2e042e1825116ee1a044008b9528c64dac5ce4251814e2e0454d880115be2c44a318b952a3608ccb4d87ee839b1f7c8268c86814f07345d285f70b4a029c47c8931194a297c5bb890316220e0c5178fc9139603e42c98d52839b029c128951b11f2314c4ad8931117a32946258b9516ba04a454e8a5d169a43f46638af911422cec7f492e3164e07345b593cf0c0e269c65a91191e31331e128880f014e0944a8d88f91262312c5ca848717b33fa459348f991f20944053951b17b21f1c6638b77101e2e9457c924304a22e540538b5d090e2c9c94b84031fd2023468689d116d64c0468380f9262d331e47c8ba5169a2be49218eb497b323e45d28b4d15f2))) (q (q (ReplayFast.packedGroup 6 0x21c444d89610b52169c0ea80c7019a11bc1948c57274520c6011883087970f2c4254a978fa23682529c5171785255606a8bda8e8b165c3a246118b861842477c68912a9150619785408b3b006c55343f3838e6012182c68906090dce0b68e6681cf039c5d241798b265e820bbc78d0e31039ea24808e8117039c045416982d2022a0b6c16d0115047608e808a81c7038c045417382e6022a062c0c5011502fe05f808a817b02f404540c38186022a055c0ab0115006600c8176802f005c0bc4273802e05da0bdc01702f5048e00b8122824f005c093414995c6529c59f414586ea2a5a07bc5910b3a48042cd8373069a0d2cc0b9749084655a4a7380f7253e3d94bd581251f92394c1f98ff910065602092c4b90bde179207bd20106e60d34101834b2ad209cc477842b0b3a001c211817b07f609142c88a5301ee078c0928145029217bc7e44125824a324c5a78afb1652417c5624c939ce635fc3e08689135a26ac62993f32e025574557880310722bf2092cb4b1582049459248efa46a493a139c373069610ac2ce800708460d34900981729ce55a41fd859b2e9216440368273064a294c1f984b90bca17bc96088ef0c5e200caae43f39822124c7fc87ad0d6509ce1b9834d2402605ca73834b2ad2108c1fd859d0b365d2410182450b22066c19483f310060decb9b8a53169e2bec59482731ff23042139c4b90bca09cc2f78ac494a73f1481b437b9a42493a1b9d2010b3a001c08f8373084637ac10194391efd0dce52985d72402164408c88c51b5e388408f859d000e05ec08c8fcd01f216442cd8db70ffe0d24b06876529361e4c114837315ea2bdc64987bc86e70dec1b98d7e9bd346ac5c4437386e60bd4a348fc716950dee5578abf155a2b0417a837b28d136de2c883fb1b6e2abc1b687c1229226d46f48ac69b6f36dc84783790f8220e44da8afd1bd332c440197269b6f2bb41b68b4d1006331a529c5d72402164408c88c51b5e047c2cd859d158a2d3c57d8a5320be2ca2529c007065e108c52994109b5f279481b42dfaaca10cc16f85dc9aff2bd45c18b49157e5224af38b229a931794334c6690cce17726a2c5331d7d34ce39c88129a4300ec39c874110251c5e04a80910cda1c5a353caef0d4e2ae2670c63b157532265b7863b16c12ffe202884c93432684ad446a781ae355a27ad3a90fd506660028ac2824340945cd40f585c22b9a01dc7390e82203c07a86a709ea048439c803b0f9e1d0457c8b932cfa1c8c0cc8353169a322479592271d1128a604a80910f2a1772090c74108ee00ec39c86ed173a001409046a781ea28a4353906f007611dc3a08739173b00146df4a2989ea03d401d87390f9e00141c34745a76a119484244f580761d1427a85f1024113d627a87458bda17e43a240f588ee066401d80f514521bb42f68eb3210a121404580c30f964d52514c03b206e03d427ac1990e7200142fe40f58e7200143a28199007611dc91a87410e7240dc9008a9b0dda03d4211927081eb167407a804b0c5e1c8c1f988ef01265e2c27f846d09e91a960ef8ac689eb2e4c51489c31e025a420ccc591007611dc3a08739033217dc6df41998e721d0427a803b08ee066435287cf070636fa2b3c4232009066627a85671f9248d43a280eb070606623a2c739007611dc3a08dbe8ae73564599456795361bb42f9848f0096488a27ac03b08ee48d43a187390e8a1bb450485f3091e0e1c84286b10b22165407582010b82017c0c990690ace13d49f784cb0ae61c823a2c591007611dc39c800516ba3e3c14987450c762b5c5b38d1d15751d165998ab5079a2c0a389c0eb0bee051a308d6532c86172c6ac81031569162e1fe8838884b0ff441c8aac81cb2e4c5938ac32c4620e201dc61108ee48d43a187410e721c8c5ce8bff009603949a6803b084a1bb42c592010b2e18bc968808b08ca11a491184f90f9615e419380c70e8a0074389474596c2355c5a147138cee2574780858f8b522d322c5c21f24aa4014abc824e884b03943088743269a00ec5ff8b9d08ee1d143a087390e4610941db8f670ffe1e6c9008639064e0d4c7b1858b0b1e2c3455f8e8516b1163e5ae8e091ab1162e5988ab51d0a2c0a212c7430e721844072858f269a00ec5ce8477246a1d0486a8427084a1fec92a80110b2e18bc968808b08d211ac2bb403b8f2a1e4c389803b084e0ed2072c0e50f923ac2072cbff173a11dc91a87410e721c8c2c5835301ca348410f932128de16441df8b9319c2499a690d2011ec61f4c4e18ce191a6341cada907d1bb6129c53548fb843e0812072c58b06a62ffc0258b9d0c2211dc91a87430e821ce4391856711f60fecad38ce10bda17cc759979d01ca1aac96684f899c3012c391935d09fe16442368c890b4e331e5a88b1b10722ada644c9311e022eec4e196e50fa65ce247dc7390e8618445ce858b0ace2ffc02588fb0f96401c64440e58d6211b424285a701163c0407289c3077e1f545c94c898f961fdc9ae86690bb923ee5ff804b173a1844a5687ff0f961e54389935d1cb2093c10292008b172ffc0258b9d0c221d0c39c93490f9e5eac35592010b2e17f42b384f908d2132c7f588fa8acf162c2b388fbab4e52b22cbc59711f52ffe39c8004973b18443a2874307023ac4bd590c526aa030c863808b2cde11ac5ce84291e06) (ReplayFast.packedGroup 6 0x3c6e78d932f06ea3c62793d6e115e53c6e5718375158d3c665608725157934d64e189bd1956312c3e08d350fdd3c5e78b81c304e53c5e06081c300313c0eaf693c32c01366633b86790a6a366267eccfd0ee24bf277cc1e31aee2ca275ac7711881382632a93e298af16a42d3910d24952f7624e802e946f0e0c5174a019e023cba3edc95b1c69078e59381a5834a201c5958a01001e2ba440287db165a2acc0f19433159d28064038b2b034a280424c8ae894031f6c55981e31642201c59587a1159d078e0f181a50dc64ef458041e383c617e450041e3900e2cac0d286e303c62c6c35b8a7d1632280409485f1163a315c5908bdd100a270c4de89c727522cb47808d0712c2335c64e8645081628da62bc1e3163611ec2d38f0113862f764038b2b034a1264b3f4a0195661f6e4038b2b03c62c6c0d284992f362ba20f1c9f714fa28f40f18ae918ae2acc1b58acf164e201c595967d03be344c4e189c7139221c44b0882f17ba3f0c17487db0be619fc33c8b190afe034c50847db959e315c55981e315d20dac0d28b27100e2cacb3e8d13139220bc5ee82e91f86271c4b089c310e2077c02587db13ee29f451e8805165a10345008b191db644ac2bf918e9403123c75e87af24491f6e62b8a01159e2c843ed8ba503491f6e0f18ae918ae2acc1b581a51c122cacb3e8b270dc647a459287250fb6483c4e14c57834a315c1c193af164d3ac6744820721b5315e56781e315d22c047048b2b28664b1459641e3834a078c62b8e69a48606f262bc1e314032c045598c5721420f3450041e3834a0e040268b2682970e0451985f701da3f240a58c4f1cd204540f14eaf9b22165a6d0c381069230940e493d69b230e041228349184a22860e481228ab307fc11143b38c964e1a0d2c8a1034a0ecc0168b1f163627dc53e8a3d164e201c6d08b2b0ab204a454d8805165a3f742d089ce8ab30ecc0168b1f163606946d08ab324b6156457441a5834a2c9a529c5f114a506961d9802d163e2c6c4038b2b1b222014596863f034a24c46298f01189639664ad89c30fde3abc33c4d9196320ecc58d802d163e201c59588a10dd236445918ae92cfe3bc44e180d71a0e2acc19183831a162c726c8c8a116462c046c88ae91e560d545938807165659f4bca8e591d1136466c88b269d5f10ec3eb4d919b220ecc58d8b01005a2c7c31f93cf164e274478081a49cb31a24103906116490ece5938eaf16320ecc2fb85e91566396458e43b391421ba47578b1907661f3c1c18ab318ae39660ef8b231cce3962757c3b311422a6c2f9848f0dda012c27f84fb0aca3a0c3d78ce49d0b13fc27d85651d075e2c67243b3964e20145678b011d062ba41ae8983165a228459182331d0a28241c283b29d0b2b3c5808e8315d20d744c18b2d164608cc0de83b38b220eca741c80716562c8c5678b0104662c044c188f89a373da44e88d071c52173c68d8cae9cd70dac5d794d11bea102c5e548a1a58a2282733c63b1d060c8a450c8a11cce2c845678e8516462c041198b1d165a19144fb8a7d11a638a4b658e6b045604240838cef19b93a165968e67163a1914450969e9cdb270c91b866f8c8a274433791b091432b3c7338b1d165a2c9c59188a10c8a201c5958b21189a3a1458f8e6d0702125c58c8e939a1e480c5534e858b26228232bc645138627447cc865724ca269c5e54e6d96562c8453e8a3d15d241ecb3e967f278e0da474489c3137a1cbc17c82f7118e482c45e8831063139ae5918b0104662cb44c18fdd06ba5d32733c591114139662c98b1e91432c6c0168b1f258a2cb44508ab30c7e077c92d867915d225744ac8f01189606945ec48a1805a4b145968b1b163e2c8c59086811142396431f93cf204627445748f0123a22f9459386ef1631396645085f116020e0c593968d14a538264038b2691434b145968b23005a2c6c58f8b21163a382458c88a116020e0cb468b2691432c8c5908b1b005a2c7c9628b2d1c122c6432786811a22408c5748e591656201c4504e59965a2c844fb8a7d264d38861ba8f011136111480d85a925ba03544204e098c9e384a0bad63702e937ce2fb87ce9bc32c641918b1c940328045964db78ac20b0c42449218bda012c37384bd19fe02122acc5a5100e2cac24c802d0ab22c7a0d2c5a708da16a44fb8a7d100e2cac24c8b230ab22c6423d93c116421ba4b178b25034a4d848e88ab303be19e44ac8c4b1ed236420d2c93f1a0e31fc46f895d1ea21f5c3e986070cf20a8c05781a529bd15664038b2b099a27dc53e8499164615644988c531e0222f44ad89c31ea2181433b87d70fa614c42a782a32265156640385a70dde13342ac8921137a271c45e89610c0a19dcc0784550a9e36be2408f830b01248659093a5165515664038b2b0b4e16a42d284cd13ee29f480d84751242207c46592371af221e448d807f11be256c4e7941d100a194c596407f8c0e18142ac815d00fe143a490cb1b138626f44e38f01117a25842d485a708f611f46d086070c0a02bc0c085110cee05742a78581124221fa6d0c63f1b2320145964d7f9bc2324e10f8596812f232c04b8d79263a4acc3f64c578b222c725edc1890b5d0c5617c80d10629103e17d881d103221342078d909787133c2d34ba5848a165a553c6811c9929ce53985a8909701144e189c71e02)) (q (ReplayFast.packedGroup 6 0x135c3718df3265e0e1479392ef28b108be3e8811d282e3f6405c84d702ce0d6c7de8fed2bfa0a7c0d5ce1d1379059e7ec87d1023a04c64029416823b1f4405c84d7174226ac625813106b633c408e830b1f0504c60d5838f0fa202e426b8ba1136a25844d58ca5135a237c63f81a5000e0a7c3eb95bf05460f6c0988f830c763cfc33c8607105640b2098c7d1000e02e426b8ba1135a31fc14f87d707b606ac7ec81670f0e26dc4178361034a0ac431c863d0c821ffc7c783fb0262077c22682e9265d04c60d287d1000e0a7c15886410172135c5d089ad18fe1f5c1ed863d1f1e01e47ec81ab02ce1e1c31c87ff07f626d44b095bf13562eec997822f277616444158130856306ac3e88007053e02e426b8ba1135a31fc3eb83db077e3f640b38787136a25844d58c4b11be19dc33c857903ae10ec15880110b0a130c4f685768563069415d82d71f1e05442a7860883571f4405c84d719022e820b3c7d10172135c0b38f8317423f640d5835b023a0c2a0d5c78317d9059e5d089ab189626b446f8c7f0fa233c41ad8007053e18ecb0087d70c0e109c1df92a2826316847b2411d8c7e26ac4da8cab189625847a890d7034a3e5415840b9823a3e0c3e8813106b602e476b81671f8e505a0d2c72f0e562dd20b3cfd90dc6059c3688fd9209a3c9c08e8f830fa204c41ad849d1c8904c67ec87d10262108c40294170fa23b5c64087c282633f6440281310c721f44003829f023a3e0ca0b8e051aee3c64793837f06963b5c0c2c0f91bf61f0a098c1670ffd04760b387d1034a04741ad87ff065e178c6ee411d834a332c0d581a50d9e130c24e80b91fb21f44875801106a20d2415d80f9023a04641a986e31e32505c99780450f8604c44d989ab136a30ac6258cb109ba04cc8a28535197a06120d5c1a50d9e130c24e80b91fb21f446ae90eb00220d441a482bb01f2047408c83530dc63c64a0b932f008a1f0c09889b3135626d46158c4b1962137465187ef026614d40d58185830a3e3a6aec1a51997047c4a4cf592401069636787d109862524008842b08423f640d2880c9293059c123841f0da63f643e889490dc6505a4a4c7d11dae059c3e189ad18fe3c0a0d2d04d034a332c79346cf82ce168e6ea92008b0b18e43e880110cce1fbc1ad42b1934e3e3a0b3c7d11fb21e0c1ad82b1282e059c7c1876518aa0c2e2cc829e85633f640b38f830172133428b904d0b45059e7ec82b1209a1f443c1835b0eca19146b489cf18fe059a158c7d11fb21e0c1ad87651ede505a05ccfd90e463cbc37280b9012a1e142c287b506161f44a0b8ed70f8226b463f8df906b60bbc15382b124125802185cfd901723cbc2c284bb0dca413451b8f271e32012c77984fd0be63d9205ccf2f20f63e0c7ec86e50fa202e425b86d10eca1e0c1ad830b209a35a44e78c7f2bf90c2e3e88fd9096e1b94368878306b6505c83d8f830eca3b5c7d740b99fb23cbc372908f01721e1c829801081730c2c78c87d101723c9c3678949282e32046ae49499fb2332c0d246cf9fb21b946e9842106e502e67ec86e51ba61f4476b904d282e02e43e089ab18961b3c1b98c808d9f0fec215834112920d6a05cc7d11fb24134a0b86e51ba602e483d8f831dae0d2c1fd842b06b6508c047829e86173f643728dd30616038c1bf8a3a86173f6405c830b0fa23c9c367834b0706505c6408c708d9f41ec7c18fd90dca1f441fd967d010e10ac1ad8cd7009e273c63f86ce810f1e1c04386d886170c2c745834a86171b946e9830b06a2091c1b9801086170d04210830aa11f1274797907b1f061f4476b908f282e1f044d58ca5005e0a7c003936706b5423e83d8f831fb21f448268f27100a0d6c722c6450b934fe42e340b9a0f63e0c3e88ed71fb202e424e8e45282e413479380f91f061f4466581e300ae0a7c31d93f90b91391607c92aa868b19141ad40b9a0f61f4476b8fd90dca1b4436b87650f060d1407c8f830fa20d6c7ec86451c8a02e43e0829f282e125c7f6507b9fb241be37284e6a04b3b5c3e04ccba04a332a82fcb730e4a2dfa82bced71ae541361c0804ca00f38b46964ff190fe4d927b1cf0111160bf483544838f76401c7ec87d107063fc4016902509063d8cabe44838fa20d6cb948aab0906477c1fd907ea04b20147ec50078fa2505c7ec8ff99fc23fd6402835a9fe33f649d78b732a4e1f44b4688051e5e0d6cb94937f0b222d5a7f6c0071fd700b47de8fd3807a35d602781e2823b1304261811f1aea04720abc2fd02ad3f1e32287c1135626d46558c4b12c23d4484490d70f8226ac62589a724ca3e3e7c68b750e625d6a7c6c72d0e4a5d6232cc65927893e0e5ad872516ad3d965a58725168d3cbe59c872516693b5e78d83532af63cbcc058ae306ee0d741b4941709ae2bf4026968d170a3f2459f8c4f005a20141ad8e532b1e404476b8b609e5f3c6c1a9957b265e3cbc1bb835d06d2505c26b8f27009a3d8eb468fc9166a2dcca93957b100a0d6cb948e531e834dfc5ab4f2fa65e3c6c1a9957b0e4a0ddc1ae8369282e135c793804d2d1a3f2459c8f2f07f63d045a58c4f81da17dc62792629e831c945bf957b0b4a00b414f880506b6394c4468b5a9e5f2dfca9391fd1ac208a45ad84a70d8625d465c8c531e5e081c9ed82b3183a48b45a54f2f8652140c0638edd1695) (q (ReplayFast.packedGroup 6 0x26cc5f989ab17762cd407f80fb136e20bc4d68c530fa208cc53a89ef146a0b84b6183390f6e0bf43618e310abe04ac659c59115d904ae9cf85a921f204ac7ff42e187f60b843ff87652ac212ac57b4b3584660cfc19e83fb05c21edc68e8f711c612b460d28afb15ce2cd4aba89ab18962b449e78afe95a3069457d8cb315fa55d44db882f1e2a2abc0d28afb166a32cc57e8ae72aea346c5778d1d136e20bc4d68c53155e3bdc573940d159629d44f78a351a561ffc5f683fb00224e7ca5a82490b2207a45688aed20d62baa695c78315f1347631c8e049a3726ac65292ce99973cfc45789b522c532ce57c8b35034a2bec573880319032bfc84c93ce966b069457d8aaf15ce50345658af1222a2cd446c89b71b892cd65738aaf02062bec0038aff15321d9407a8a7513de28d46d9822b067e0bfc11482cb2aea26ac6258ca5193a3d3c2e68ba9093a206436c91ed15d6606c57c4ad1a2022be20d2cb3515de42a41c381a515ce503459a8aef217a2bfc07a8aaf0c062be440391b715fa17a457681df15a12cd685e8aaf15ce428457f41a5955e2b9c0d28aed005a2bc4a0681df15f2201c57e880515fe03d4568cfe3279d06961c381a50be61f3c3778af8834b2b9c5658af5155e2bac68e81a495331f9c07a87ed215e27424f6c1991ace2be24a0c18f1e2d1d6651d929f017e32cc9a946cfa0da415227ec233274d135e13283ba8907278c2cb9351050a375ca8e801129f63d621efd52716e65ca459a8f4116f90ac64438975139e205c7ef8c7c845f164458341318172047458581312d1a04a41c28acd278e292a098c11d161602e40de8acd278e2b9a08ec0b907064ebcb4688052a4e3f24627811d02625cec57a8aff26fe06962c88aee826302e45d789c31c5204c45be90372a8d04c65d789c31c524f1c56d8ae50b224cda08ecb3515a24f1c57540b98fa23f641178f2f0cde505c08e8f190172491426b40b98fa219bca0b80b9023a3c6424181311e4e1e8499741318fa219bca0b811d1e3208bc79785f91fb21bbc786411d82623d942c887d10cde505c7ec81311eca077c1178f2f100a0d6c08e85f30dde02e4a938d2b034a3e0c15890a109ae33fc9978ed71e4e13f42bc92290cfa296454c8b7512ba256c4ac89650426231c7148c7f189620bc67e83df24ca39aa27ec7d10cde505c7ec822f1e5e04c47b2880506b63e0c85084d70dde17cc67f8f270252012c15884fd0d7f12742e44131845e3cbc3e8866f282e1afc2f6813106b602e42d2802d053e3f643778ef30c7e077c793867919fe5a744ac46bf8fa204c41ad866f282e02e42d2802d053e3e0c3278ef303be4284793867909ae256c1c0974682633f643e881310cdf1b3c35f89410172549c08e87d1204a26cc5f9967b135a19bc1ad8007053e34ac2d087591ec925060d2807300ea01dc7c747598fa202e4812866f06b6001c14f95271a5606940b38bce8d9f1f44337835b000e0a7c70286410fa219bc1ad8007053e1afc1178d2b034a0de40ef8e050f8218f44da89b71f1e258441780750cfe37d489946bf8fa20f6c82b466f823a1ef44d58c4b275626b463f81a527da4fac35f422f8cde1f441ad822f282e1ef44d58c4b27d604743e8866f06b626ac62593ab0172549c4d98bf31d6a26b463f81a50d7f232c7c7466f8fa2001c14f80b9045e505c08e95271a5606943de89ad136626d40b38c7f17e625847c187d72cf656fc1ed866f0b425efc7b2466f8fa208bca0b80b90f7a26d44b089b317e626b4629811d2a4e069476d8e050afa19047c78345178619ba1a2c6c305961afa185c37f245908be3e88345045e135c78c835f1fb20c2c1ed81d9100a0d6cbe48655a6fa1f5a185c7d1068a135c08e932f046608bc78c835f06160a7c0d28fd90d9e2dd4398880506b6385cbe487730ee25d6c32a80ff2e9a3442367c0b90fa20d147ec87251ff11616bbf85a705fa0bfc49b8bc718564c62117c7d1068a135c185829f099a02e47ec8483045e3c9c0de88051eca4da41ad422f8172120c1178f830b0a11ec337c5911ec916161eb80b909061f441a284d72a4e3144109932e868b08bc7c184cd206e1f44185829f045e3e0c2668fd9070220149978ed71f920d6c729863f1b5a3c62185c22f0b323e0a117c11d0172549c3e884a7045e135c185829f000e0d6cbe4834513a238a46e0932e868b1f44003835b05621fba185c7d1045e135c08e84a71fb20c2c0178d0713a234447fa422f823a129c26687d1045e3c9c1c08345053e00bc733893f03be5d1c78c8f651f92313a1a2c7d1061608bc7938381023a129c05c95271a56001c1ad8d1b14b22a645ba873126fe3b8c3b989410cdd0c2e322863b0eb108be997822f006e0c2c78c8345023a02e4a938fd90fa220141ad972926fd0d1608e8d2b034a3f643e887250e62084c54c80cb100a195c1ad430ba65e04741178231006e02e43e895271a563f64241872515322014158835b1dc64734736422f845e0ac67ec87d1100a0d12117c0b9023a549c72641678c7626b44d589b518fe32944b087d70546059a0d3c66721e5059e46f85cb1dd619e4adf88e30c0e069c05a8d79072a537208ed05f01733f643e8811d282e1b8c117816706b602e426b82b11e3242847c185e90f9e12641c342b18fa20474a0b822f1fb2059c1ad80b92f92) (ReplayFast.packedGroup 6 0x3306428899695330ed463d915105b61b4a4cbc3b50842107c0084257900a095c40283d706aa1bb446b87d71d12270c1038f010d6211b4a9148d787ae0d5475848a78b8e225654386048e03565c58b46c9820203f45d545db8b4e11b468d44f788da15e427f4145828a4efa1acc095012219b477b4257adf22bfa0a2c48f0b2e07fc35840df870637ca032c20b01be1d940cc8b95000e20045c9806515f203fc0a281df1a26270c4e38f0112c2359c5a68c7915323494a4b414584162e54032876510022e4c57c819916220d641eb81df1a2619544e383fb12c24dda07fc801000e2e72032c20b172a001c5b58b8910022e4c0cc81df00ca03fc5ae863b0cf2256c63f88df0c0a181c37f815125161f6476c8b2681ff037c0328cff070206641058b9503be1d944008b9318f217b45a68b3b01fe57b44e189c71e0225842d385a90cfe13540638329040e051456f40ffa92e108c2ed8c9080cb082c5ca8765171220045c9800716d603fc1fd87ff0c7207b44ad8c7f11be01943e941ed9c6a066207fc19904162e540038b6b171220045c98b11079a2d7412b835f03be001454e8a1714ba07b417f84f70e561cb4abd86ff0caa0f6c6bc804b15be19445c087690ed608cc42480ff0c820cfc30288b111ad13de0ef87d3139220bc224844d07b20f6c16184f70c7a14247fb44f78fa6271c4b089bd117a077c27b86410cf113de42193dd10fe057430541ed84162e540cc81df171220045c98b1106be13dc22682c308920f6c1ec800716d62a7450b8a5d03da18f43208849010635e44cb872b1d861de20f6c1991622082c5ca835f171220045c981df000e2dac1e68b5d0cf2256c63f81ed15be00140258651170208cc30d44f783322e241058b9510022e4c588835f000a23d447988d318fe2f9c40f8b5d16ee012c56f8be30ca22e0212bcb1105f6588c1e38f0b11e631fc46087010fb108fe588835f01c9082e0cc823f1622082c8508b5c841757fc06f876519a6082c5c9808d16d618fc0028257164e08f4a124257a60a066211fc20b172602345b5819903be18fc8d1820b172606640468b6b2bfe08fc12b8af909ee2c9c31f81df0eca164433c895d12b6341c46f8b5d1aa63e4407c8607093a3d640a8917b05a513de8c88dce84af082c5c9808d16d618fc0cc823d260a078a11fc20b172602345b58199047e08f40f1863f260908fe57c820b172602345b58b4d206a0662105c7e72365037e27b81990d92037c58890a128a9037e27b8b890332077caff86e71676095c0468b6b0c7e2b7c1ba8045153a285c52e876d0ede1b242d28dad16ba36cc080884910b2082c44f8c8b113632c44b088f7114e076c84489db01be0f4c6bc420b89ee2e243b78a5d0eda2a740cc8257011a2dacaff8adf0dce2cec022837503be36cc0808083112a03f407c832f0c7e285c36f8b770d6e08fc45390dd0416481c12f8cc115f1229e4ae89d1114d36ce8ed93169b5b164436448a78c7e0bac54f81db21151b2627b8b4d0d92095c4538af9047a078c17d87b72bfe1b7c5bb86e7167611ec0cc8adf16220e0467583bf06ea36b44798dca9b5b32e46298f290d3d1b2627b8b4d2bfe1b7c5bb86e7167611ec36448a789ee57fc36f86e7169a00144534d5183322dac5ae8af916225d94967461d8d06187227bcb951002095e5c484f70dbe55ec12b819917262cec5bb81df0d0635443e98b4d138e258433c801d28a932b61c28c4e89ef2e4caff825703322e245ca8b3b1702001c5b584f716ee50c40ef8b4d1097399ca2a44f784ae1d945c995ff172a13dc4258007195a2a6654c838115f132b6aff8b95000e2dac0cc8b3b1702077c73380f716b9212e0028423292e1f247e6834a89ef066412b8b3b2bfe2e545c9800716d62e245c086890ed22a7450b8a5d1622077c1af8e6716ba2b7c02284f7071e1f242c88b4d10962554395872d0dfe29cc7b18823129a3fc2425cb4d0fa6270c4258ed289ef2c440cc8cad03c5095e37386ed2bfe549c5c9957b16ee00145c48b9515be2e04025876b0ed2001c5b58257162208cc0cc8a9d14ba13343e981df1386271c4b58d071c52258434d92cf19ba11b45ae849d08a612c42f684f7121e15e441286410cf5095e5c98adf0dda2e240cc8b772af61f4c9e381df06ea270c4e48af912d621c441783812706081c1948325018e0efc4ed844904ae0fec9db812c9abb0e041584d2b8f422c3268ec11920fe4d54142951d024a531c2b68720822f1b7c08b4d1b8dbe1ab25ebc0c717ad3206826880e97af0efc24a4b358ef61c6a568c4750d3d0cb61b482e908161dbc1964a9f9c12212495991e0953306640f182f5153e2d3418387d1000a16446df49bf891e1bb42f98e849347421435886ad03fe1e9476446518dbe164496a457b8db60d443cb892c85c318ec8a78f3e857b18f42bd8676825701bc3aa8bd681f72b9c0d28afb02562bc464080fb11222bf2095cad115ea069457d8ae7281a2b2c00380f515ce08cc557957513562eec19f8103235103ee56581a515f62b4457a8ae704662abca068a7513de28d4aba89ad136626ac4db8bf318962eec4178f3315d203ec578800715fe03d454c8af9137e4eac9ce96c3273e0cfc3b280ff1c06268c57940fb935632945dd8afb046629d44f780fb15de040c9558651057903ee57d8d1d15f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c40b496a88203077c5cd8aa91446314c780895b138619e433f88cb0fae3c3c31e83d91a5244ca065c8071736010c04484cd0196344c4e18d3b159241c417982568197201c5cd80cb162e0bcc46b40cb9412123c2f986ed0239010e0448ae516fa032c57f8101048617cc5ca88070dde2e6c02180df00961bbc57f880717360f5c2f9836904263ed4236920b1d0d010e1eb8b7d170e1a045728213162e289c62888c908da322c5f981391ce2010c1adc49d09f509469e6859684872b945be80cb15fe1c045348a2315522d4c10cc21306d20f5c68993c71d12270c39882f905ee231c271920a82032b945be80cb15fe084c04484cd14461adc1b48b95100e2e6c1eb810116a61e847448d132b522c5c17c82f7138626f401e8d651a0e22f45b8851716c6403c453410181962bfc5ca880717362b9404486e716fa084c2f98a3302022e3c1ad82430d06270c4b588c70d42289c2368b17023b522c7da4101972a201c5cd80890dce032c57f8b7d15ca47a42cb82450f422c5a065c089019604049218921100e12645cd41018112032c9218101070228cc3ac41018196022492190df00ae28843d540cb8196164408040cb81122df45c3868101962c5c572823306ba040408e8ac91552288c5348b53274e078c11e8b9b1c42270c40f87d7171e0efc0a1411d8bda0e1410c926e82032b940658b1706ba2e1c1198b7d0d020224080811d043308f49d381e2823b0e1412841018196312486f40cb81120e040658a211736125c9378b53005a17e4ba3900f0fb62b22065c381011217b4510926e8113022457f811d15922d0410c8b6303be032c0808b871cce31245b84101801e2e52065ca211736022457f80cb09322e52065c21901122bfc065811d1592077c5a08b63170e399c45440cb96c62d047528931172a32947de861881132b945a0811d159201141b7808916a6035c0ef8a72811304745648b4104322d8c0658b95100e2e6c04480b908bd02265ca8807023a2b245a0821916c60404044872308bf2e6c572836f060e01145548a6903be0f5c5d789c3138e27244388961105e4b1ca6889db0582013c22f410181962e544038b9b171e2b9408e8ac906de2d04022821916c62aa45118a691132227c6458c7f1962258447b81df07ae2ebc6d98f99258e53444ed872b0e5a04041608bca8113032c5ca86e9100e2e6c5c78ae5023a2b241b783071682011410c8b631552288c5348745139225f448c8089170e346c82a90b308da122411481ff040e450c1118259051e0abc7a588e91f32068c5d782e927a902265ca86e9171e01145b184a719f6137426d87650af211b43da8f2d05c602223a2cb95100e2e6c572811d15920dbc1838b41008a08645b18aa914d221dc41781df07ae1d14a6889db0582013c8a3845e8e8b24444b980cb172a1ba4183821910de415485981ff0e8921be4178877172a201c5cd8b8f060e2b945a0811d1592011410c8b63155229a45c38cfb29e6013c3b4845e8e0328845cd468b966a2e1a065cb9501960c1c39c90612c5e273424484910b26334a2c2c6e323d1032e5108b9b15ca2df4109811d15922d045548a2314d2032c95c445f87ae36cc7e18101020623aa08ecae5023a2c5c22f81bd15fe2e544038b9b0f42047458b845f037a2bfc572835704322e544038b9b05e62d045be86e907ae16145c7868b162e0bcc1ab8b631552288c53487230eb62ebc0be85931386271c80788c711a6341c380896122be2a4c9738691211204ba345cb9b0d5e081c744458588be2e545be811d162e06f457f8ae50432201c5cd8b631682268439c9061170e081c4e68233094e289c38d89791191117e0948b9504322d04403845f0dc63ef42c28b9a8c332e1c016903e823b04740948b9504322d044038b9b08be1b8c826858595fe0f5c743821916823c04ba8952308da420c82a445f900e2e6c5a98b631552288c5348b87005a2dc419185a1127d04761c18fc90bee037c6568b95100e1ba43d68b9b023a56a42ca89cb2afe0454b738cc0843308642c88b52843316145a08ae51552288c53485a514422e6c22f869314a62c5c30c8b8704322bfc82291d084330d746668d1307ae0bcc74480d9138608241078f01118e222c9e0868b0431186651085a515ca16145298b1706ba117c5cd86df022e47446088aff040e186222fcae516fa28845cd8b410b0a117c5c3868124ae2f9457f8f01070a270c3eb83bf19d5117e57285a5144224e45be8b9b168216145548a2314d2145c58b8be5172a3c0422f89c315fe4abc1ee8357185116162c88b5316822b242e18ae51552288c5348b95100e2e6c2c2832f10de2df449c8bd71bb921be572837503be2d4c5a080450dd22f5c4378db3026a03e406b8aff209a0e0499093548b0b16445728b95100e2e6c564837516a62d040228b1729fa3ef45c389550b0a1ba46fcd321240116165a98b411552288c5348b7d127235ec34085849bbb0dd40ef804510de2264479891312b644146d9813503aa136c85a8679015a04442ae857f10ca21a441f884325ba0b249cf4bd7900e2e6c5a98c5318fe359c57f87d717ae16a26dfc91910ee36ce0ef8375026516162c2872f21e926865be86df134133062ca8597050a334c9278cc08eb30e046c887589b5b07141394d258b2e0a145e8906899a71c6c38f856f0a45) (ReplayFast.packedGroup 6 0x364c53e825d08462aa44468a890b0e07fc75c409b84b229d4052809b2e0a0e441df83c707f629f412e8a7908122014554425d9b2647f40ff824b012a0b544cb409b84b2026c47a412d87024d2a04dc915113621c453a807300ea014c03b805100aa0294551809f013602748748261040e08a41198a790702309419480f9018e04b4536968d1d72440a12cc3d706d24be4b8240a5814a0cdc55040a5905a014c02a807300ea01dc02880a52eb20cc4103825d00a601dc02a807500a201ccbad90e904b2226212ec87500a60154039807500ee014405297590662081c416975b04ba226444f8cb912c240f49c18aa5011a2004546863f155109761988207013e026c12e822906a6014c02a807300ea01dc02880a52eb20cc4103882d2eb6026c05086d7093a12dc26e8a81145e0dd453644b79226096665c93830fb5029654e8337154213641988207001e29d405284b704b1136600788d684b31b7c540809f013609641148ec90dae12740078a75100e2a9436f809b01421e9435683d708da5c1447a891509b112de4038aa51ad6226219bc331040e12da052c33706622a7405286e10dae3fbc3b281ff0f062aa49008a8904522a8410386ab0c9e206a355c09f01361fac4e8889b06ee0962052c6e1100e051447490510dae2a945428091014a2fdc2738a88896f1ef44d98c8b096d0cde19b8a9c896f0ddc8744337897a2a2425b86e106620cdc5508807001e2a940a28a85014a1b4c84181ff0d564ba4c118222814b1d943c180a51551051637081450f4a3af219bc331040e027c04d833714ea087c1bb87c1136626ac6458c4b04b208a425e8a892786257c3b28aa92192206e0478a8c866f12f4544849d0662081c04f809b06e2421c4d989ab1916312c65282590b9a08a407c93c312be1d9455487ed07f60cdc1a88a788663014c03b805500ea0144039882d2eb60cc453a886f1542206c55288f711d62a4247bc3710426568c66a90e891d721bc550833114ea0dc440d8aa5153a35c4859481b866229d44378aa1153a0dc4029807700aa01d40288073232a5d64109881a90df21bc3edc7db1549229e40080ca90df20b41988a7500a601dc02a807500a201ccbad886f07ae0da4970970490df01dc03a807300aa014439191a71f191f6e4038a9c86630cc45508a9d100e1264552433180a60154039807500ee01443ed9759105a0cc455288a72eb61ef443789ad136a0efc6298cb1064a031c04d809d06a604d453680ed0b522a123edc8a7018e026c04e87db26960d4c3e089b5153a32c4609813501d229b2198c377114e031c029807700aa01d40288073105a5d6c04f809b013a23acbac86830f7a26cc4da89b7191632c44178261026a29b447b832506fe29e41c88331265123de1df970491d7031c04d809d0f8226cc4da8c2b196204d453680e9190e1acc357846d0dc2478a453c377114d21be80187bc905b2a7404f882d15420ddc04d886f11d520b6488882d154a126454e482d953a20b447b90b9152123de53a8911154a21bc8f4822912f20f5c64588f706d25c124bcc213013e026c1b48258905b27341038911154a29d4437809f013602741eb8369089e23d4479889b118e186412c8a2714fa08a453c86d328be1b5c4cb8f492431206e3df8c3d21d11d5e4ee881b0eae1d043569637011214ecadd8f4522cd206e40d882c92331dec4084911953a201c550837710de027c04d88eb8f7e26cc6458261115308a48f4486f90de0ddc45448d786d229d2437c86f11532a8443ac6e3153921be029805500e601d403b80510fb65d643df89b319164714874820710ea21bc19548a7865621d61df87bf194e5c12437c0c7013602743e189ad136a314c658813514da03b45428edd15021b9454e47db8dba2a723d5d2d70cf11d165308a1b17551c065f1823317e9186663f8e8088af115c30285c70a5e2a0c2ab848120f212ca2c3ceb9260e41fa2b4c00b064a0cac1a980c71a4e1f02271c905090112d6259907908fd12863208510890f1a1c22fc301117d0fbe411884110fe207422a9364869f58e41a74187830e062409a436f8036334a0cfc7eb033e1fb216fd6cb0ee6102c7724257a43e0b7c8fe41018d5e0404356420b95862c4443a8b5c833f297c00f41399f5a2d0a065c0cb101d04064e6848d090a334a065c043019604045a686ed0272082c0cf82439e0227b20cfc9d123161faa09cc9dd0e822734356927d0e3d04762d3846d0cee55ac2e341019fa6032e376823d01965f6c04640cb8dda1d5c70d83ef0196364c11e86b1090a260c19592eb018e11b402180890416078cb7c804b1d6615a42508d1f2e622742065c6ed0eae386c03696f90096087c0808e37019633fc1c090c526aa17b49eb40cb8dda08f4b7c804b023a032c021411d8bda12d404241018dda1d5c10f8e1b07de5be49758495043e010c11e92010197260c243408993ba1d04b1b86ad1d5212342428095144a334a021cb950112010c37680cb15fe04042f9848f1412067c9a1875b09fe3cb42c3901e8203022402180cb15fe003c016810115360e045648fc503be403c5eb8e148203010c0658aff01125be4044804301962bfc5728b1706ba003c0168b71100e2e6c5a98b870dda13340258ac921be5d3c2f681010b52169c063846d22ca367c27d8587096a4d34ae88221043e)) (q (ReplayFast.packedGroup 6 0x2984278803914c20ddc01c8a610f7e01cc52a8037006626b44d98c7f1916097c1038035146a472452e919509b100d619e8a69006a28f44d58c4b080614643f7403586e228e401989b5196200d41ee8d6100f10f760398a55083e108400884c314ba1e1c2d14371806e26ac5dd833d14d200d46ce433d948a00e45308037006600d45188371146a12dc51c836509b629043e18c35135a26ac1038c5318fe2eec2d385a9067a11b423d80c705f6294451e86b325120f7226dc07b149201cc52a84bd096e29141b88a350072298426d8a510dc23a5410f8ec10d61136e522803914c228c425b8a3906ca0dc451a8037006600d43df89ad135630d46298bbb040e169c2d4833d0d32031c17d8a3d2512398453244b780f629240398a55096e290426d86e514b9136e03984e714a912de51884b7148a00e4530807314aa00dc01987c3186a26b41038c5314ba169c5f2846d09be294225bc03906ee29821eec32b0e463c145324371946201ec524803914c201cc52a837107ba00ac4d443dd946200e4530837118d501ee2e1803909e2298201cc039194a12dcaa5403990da26f401c8a41096e29240398a55006e00d403d8a3907ba28b49218a3505e60d5419e88d313a2136c6788a6889b7200426ccd1314c90f760198035201101ee436807314aa00e45208033006a0f7451a924300f50f761ee8a4510da00e4520807314aa00d472a8a3714590f76436807314aa00e452086e7006600d406f807b946201e66d98a2c8073297401c880514d100e602884b7149201cc52a8a5d100e299403d8079006a276401c86450b9e24fc6838c7f12ba27448448d6909b2294424c8f51146a0f7441f83d71322370c3ba44d998fe201c532807314aa003c6898a34896f1aac5328a5d00e6295424c8a35096e294401b80331a26270c44d8544896f12dc26c838100e6295436f84e7206d136626d8a650b32293451c8035100229a426c863f1f7e28d226dc4b706a6136451a89b1135113660398a55001e297225bc07314aa3f1452086df006600e425b84db08da297468d804d0f4a420c9e144b780e6295451886df1a1628b401980351b7d01ce3bf8a650eb213645308a310c6e28d43bf8a650ce629443ed8037006600e45348073147a0f9c3df89b3186a2fcc1038caf1c222962039c4d9102229a43398a510c6e28d425b8a490efe299435b8039071e100ca078a590eae48043d4821f00e51f6e5308377146119ce26c8a61006e00e4339477f89b2298401b80390ce61f4426c8a61096e2924528877f06a60d8451c80f710191dfe26c8a61096e292401b80390efe28e43ed87bf136635cc5f983c72cf61b1451e86890eca525c5f68a590cce410a3edc4d9230d1dfe26c8a61006e00d43df89b313562fcc5dd94292cf518de31b8a6909b229841b687bf135a31fc6898a650eb3200c52e46378fce136401c803714c20db479d8a51101a0c1c25b8a490f8226cc5f98caf14b2013c51e86c50eca48041428cf68a8b53dc51844d98a8a29a426c8a51006e00e452e86370ece296466e880714ca29a44ba8bf318fe274c3ac8c8f14791d6625b8a4924021664a88863f149918de34084b7149200dc01c86c717e6274c3f585198c7e146226cc63709b21aac25b8a490d6e00dc01c8a5d0dd21d646578a590076459483089cd0e361c7c3bf85991d511d6651a8a651ad625d2355c80714b9136626c863794d215164028a5c89b312dc52484d90a33166452644d989b21ba452e44d9946212dc5248033006a474451684d9070228e47118db289b312dc52497ab240112de26c8a4d0d6e00dc01a8039096e298431d85d1127e250c46f8bf319ba1b0c3628a510d121d9452c803b13e1137602887d30fae181430382a30a62060c99244d9806a00e40038a6909b229843228f5289b31adc62444b7977247021c8c6e1097a1b5c35881ff24010cde17e863686630e043ac80bb26a905b62e38b5482d343fc5a24165884e0ed413e83b702ca01c42958f6702da114412e81c312e223b400381a317661c643b2877d10020cc419b8f450a8a2e047b392010f7a26b446f83b702a205a45a28c95168505a67b392010f7a26ac65289b317e626b446f8c53076a09f41db815109e2169c2d480c707224a2419384b702d20e2a25bc0c7064e0d4c1038027240204a40b482250d263aec26684811202241c41d8049096e407461a8bc7046602b45838f3f161112de56a8c9515ad0e463de89ad18a6169c01389ab194a2eec4d98bf311be05a42788391086f32545ae439180a22c245788b551eda443417987cd103a2ffca00433782ca5aaa198c427076e0ed412e816517661c64400877d17210976142827d02da059428c807084b30244049899722a105a68e58350814b2dac4038b6c8143391c5b0409f8e421c4438d409d8d621184608409b80de29ba010c051004200cc5e54077a40207fc357407582d201c2028ca7100a22a841bb809d014201d474c89b480eb01443df8aa080e734848ae8e110e3214ec005405180a21f6a02acfc91959014e2c8802c80a32a74039807500a601dc0288055014a2a8c04f809d04b229d404d835306ea0d745368a792d1a2a047e48c4f005a2a3412e87d71386272448a882f08960fec6b096ee84bb0d7453c837514da0d4c039807500a601dc0288055014a2a8c1df8437078e) (q (ReplayFast.packedGroup 6 0x37c44e8b449c6f4bbc47c87ed04521d949e14e2b96d61ba44368ad71c462dbc5b38e2b23a2342c57883831c8938ae3f38e2316de21b45b586e912962d5466b89cf18fe2744683900f1a2615ccb7c8af092970fec00f838301be342c5a2834b16aa03e487e8063127d21b67118b6f0fce203c3748e2b10da003c0a28af118da252a436ce2b1576388c43687e716ce013c0f18b6f15ae2bc47228e4d16d239ac3918baf137a312cad68e369cd72d9c7118b6f10da2bc456b87e7009e078c7228e4d16d21a243b3880f08222ccc9bf8e369c9b00ec6604e459612007c11988f890db388c3f3880f0dd2077c56b837510da2c246028e378b222d52436cb6715ae1f9c3dd838119fe31e4bd593551e422d5480780f9008a129c0998d0310d938ae71187e7101e1ba455d81df15ae0dd45b78b451de62bc47de8b671c56391410f8e370702431471c93551c8f4f5c0614e459576388c3f3880f168a2dbc7798af11f7a1ba49908e37070233fc9aa85d70bf938de58490a124022d52715c6e91c462dbc0969061003e3de45b4494b95762c24183894b284a2d52711c7bb014938864038591019538760ef8e5a9c370254048866c9c2b2104449823a94f325cc6528a789c075584a984ddf9ffa1aba6eec8df127d23be25388ee826b077c1ba8db3296204d26edc26d04d629226e1cb85157e542c56d4dbf95622afc6b58aba9af335e43c9892c9b6f022c86293d69b3f123c9114d9d850a165a695c3851a553666b468054994f329c2874d79ac5a10ca4fcc0550be627e2628c48f14121bb49118c510b81245e48b85969ae33e7c1954d6b8466313a6b2c0950f12607a6a7c4232b423362695c0ed1a5534ee076837f1a5752842cb4d2783fe0ca2677c0950122501a00ec01d16b90a365b2828d16150ade15b8ae699d717047a2972d0b2d3356315875109165b4a653c8fd108531b62cb8591048a0052635cac316ba2dac1e68b1098af2afc5b383cd161931460a0804a989f4f3c716927e987b20147e84c298f4a49aa1fac06b07ea0abc6094c118c062d8464490d3005e1e0c600c49d019d2ffe3c180ce925b10a44964bf5a8e6165a5ebd6370d652f2e40587c4978f2b946e78ace978b1bac8904bb181d606825d5c44d0536239a5d4c5f50b812e565789359163d2aa605c87d2954b2e645be94f5170d2a865cb8dc316f122161a6834b0452221254fd63518d92a7638087ee9523086c1bf957f26a92a3603d88be95131f4c1e88a858e5a1cac3bf4a8196be597c31d800716d929f64d58ca513662fcc53cd6e90b9904764b0811c94ef06e438d4a75ac5e2e32080c03b020129c640e88408ae715cc5b34a6d9bb62d62534c67316612996410887e94c30f54b364a5d900e1f445c0868114b90a667c58b4884c308cc02283631e02226c714825f04c23db414c8a3894bf21143bf4a5d96ee201c5bd4a59907e1dfa278c4f116e51d16ac785ce866f2bbc57893c915d500ce019833680a301443a24a5780a24c921f7c03300a20fba364c03300a21b2252ac03300a23662528c03300a22a7a10cc05100660862526c0510066315a207c03300a2103a524c05100664f72522c051006636da418c03300a220c232bc0510066195a4b3c0510066259a009c03300a2004a2d0c03300a2168204bc03300a2025a51fc033147d29060288c00947b00cc028910e8053014401444a5806601442524a398066014483541b3806601440d94a35806601447f3473380a200cc39940d380a2034a518c03300a23a3a517c03300a2492210bc051042d04be0198051025d0416028803302090a9602882a48fbb014401987dc8d9b01443664a2d80a2583a513c03320712886028909a8c6700cc0288632888b00cc2224909806624221e7c05100660f3a508c05100662f124f4c03300a25b424ecc0331bbd274e01980512639272e02880332d9926c602880331a9d26a6019805120812686019926c92fb00cc02892b292f3014499349438066014487d48e780a2239a489c05100664ce2488c03300a240ca47bc0332669019e019805100cd23ae019805113d104ee0288033027523a60198a1091af014401992109143014453b489f80a233ba44cc051006641221e5c05100660f2a446c0510066427a43ac03300a2438a437c03300a243e2426c03300a2409a424c051006645ba004c033001120860198820903300cc40c481d80662072422c033178d210e0198051175121060198051109920fe0288033109120960198051104920ee01980511085020e01980510105208e0288822905b0144422405d80a2017240dc05110811f6e028883e8eff01446bc4759806640c2380c03320751aae71595de8ce7428455a466f8dd21d6c7db4637894e34122e7cae3162a2e14b6287008a8b2bbc56a8b6128662c1a28ccaf3161649dc56c8a5716f513c657a8adb1a562e12273c96b187d136e9c18b7b16a2602c0f0869e8837106c5bc44d996f24e0c5c544b7a6a214f41b7441b97061a0474643dd838a05ea1d4c34d11420d221b8cb7b16a20784789433d83324b0c5ae42958efa4e5203dd649165101e6390856d242d01ce5948ec7163900e67518070806f014401988c105f62ec47eb841320b64a0c20d8561204e020c05988ab11c63d6c1d48295222100d633787d2806700e4530803300f62f3a019ca310072) (ReplayFast.packedGroup 6 0x14c5bd8afd17263c24377935b167d1676178854b8dc62e4a178d171162a37cc1c28afd05e6014c1a9953d02422b8c5cd8b9305e2164c5b742f19ad64dac6278b851152602a029c54b0b261674352805316c20bc459f953d2a662e6c0528e670cf229d45c2454baa7a014c2ce8933158e152ca9982f116a217f467f8c468b3b014c5b082f12a7a152c5cd859d162a037c4078b510b9e3ef44d1804f20aa11b45958245007a4ed405284610b4e41444988765189643222e7d53d00a62d445b082f1167e54cc5cd8b85005a1ff46879109014a24fc6838403081a102c31b88df12ba210c303887b22c24ab22ced53d173610242e7859d15c5173ea9e805316c20bc459f8b9b101e003c6878b848b3b0d74197854b00a60bc4a9e8b9b15fa0bcc2e78b8520aa203c4d182290b3a313c6778b6f0b261b3a2e7cafd05e60d74a9e8b9b08120cbc02982f10d6e2e4c2e787450eca3484afd906094eb25744ac8d0718963e4498890c88a971ba45c9405385e20e44029800f0a965092436d53d173629d45a8454b8722014c00786e92a7a2e6c28b8b15134611b42cc80a523323a8a029cae307221ba4a9e8b9b170a014c8e88d0b15fa0d4c1c18b1505e635ac2cc8b6e80a72b1c1c886a5187a014c2c883910dd254f45f08ae306ea0bc459f804516a238d492d895d15fa04b41c092be872354f440742f1aa7a203ca9e82f10dda38e42a58a9b07022b1c57e886d16a20e44236859917c2449a1c8d53d10da0bc4376854b15361a9471c948b17360e44b1790cd005a563c2bc8be1292921b62c882f08a970bc4a9e8b15024230f42c896f915fa0bcc571953d17360bc43768e3906a6013c595803d10da35ac2a58b8485e30bc475d800f1d6a3ac4349953d2a662c5457e82f316a22e6c5b08a1f0e0233c275dd53d01963ad6178953d1d693ac6178953d1d623ad60a2880e9d633ac41c08afd2a7a2a6c5638b512a66496a758d53d05e22a6c5638a3316a2203ca99800f188f496c57e4a75807a5dac0f142f19d622a6c5c28b612a7a2e6c35282f10be600b45a88c4712ba25647808c4b101e169cad6846d14e90bc6a9e95331d622a6c56386ed24de33fca458afd1b3e0bc2758cb852a7a2e6c58a8eb12df21c1c5718afd06a608cc1798c4f18922dba758d53d126531462f98c509d4b17e49de439f85aa0e7a751c59116a11d8e3778b928a7f001c29f8d9306523a8c0cd84231bd632441258f172add14feb47963f23fa1fe4390871b0a7e1d8a751c0071b260ca40cd9581268a0fdc9a4879305563b1438f4db3808a36ca74cca93025d3a3e00d84bf25693a3670d87fe88c7118c3564e8b8e9a5d4a0bac47702e9277e36f878d11da60948288ec91f564fbc38c89df0e4251f4b4993fa80af015c807880500393a1e0c88f169d0b0be445f494192821252711c3bf078e12540f18941884633644a08c909c2f034406c8a5e80af015c0f180070fa2203c02784991891371e41f8a849b33191431d8043000e195a4a5c0451a46252c09a4d5dac3a227a650c2a91e8916de67580c70b6e1acc3f28207077e371a51bc7b705ee0be434f80092c0509e63158f450c465184a22827892f318ac7a2862304f60dba4b3d57f0699252e4338840913b18fc72290108cbf0f646fa8fa88caf2dac40280a48ae706448ee429f864e0c94b4783bb04b25e7c0c782730032038a052c29f03c6013c5b5804d168a029455d83851b31029602187bb014a2dbc14f81e315ae0dd48ab429f8f7602945b7894b16ca2b5c2b98af10cbe195c14f93c68cbf252c5b28ad70f422c2232bc7bb014a15cc0268b4515ae2bc44a58b6516de4f1c3918cc08c6719148e686568ae7010c3dd80a516de2dac0268b4509322d9c32f8b690c660e0424b85728c67010c0268b450f7602945848633092e0e142c88abb21422d52319c0430f7602945b78b6b09322d9c32f863316d1197e56b894b16ca1d9c6ae8e17161118ce3dd80a516de2dac0218499009a2d142b9c591230a165c5aa9511185a15ca2d6c23d0906165c3a4824505630a149f3416998965162026c7bb014a203c5b78043009a2c2456b816928662bc20b4c16916aa403c2d2804316de0134584894b16ca281c32f8b6712f234420b4c04316de16940268b0912962d9456b8a07003e50cc1ae8af1101e197c5b38681189a0b7c70b8ca10ece1dc44b38b690c660efc1e383db13a2273c0f1881b1e02234c45c814310ba08ac517812901b616b2026c5a502d2388c5b7889d1576010c56b8ef306ea077c8ab8af103c60e04158804d101d0ac61c08ad715760dd44a58b650b4a2d9c5d382b116d2050c1df83e30caa4f6c765489d8706342c5b586ef14a505a63dd8b55201e05a459980a512962d9423d85a516de384c44e8b6b16ce3ef4578411d9e02341c08e416996aa16940218ad712962d94503816916ce388c5b7897916d656b46b48cd70dde2da43b283fb267a401410c8af119fe17e41984169946e16943dd80a5201e203c7de81689d0307a44224e7187b61f6a6a1c801201d1d7ea0587ec8e875e2435684ff0e86350c3af47438d5a13fc27d8743233539b61c097ab0b2d39ae3b292749c9b40142cb4e458b222d1271bca9b0b22294a715c6df18d9252e4368043100a2daa436ce2316de2b5c4368b6b0dd2252c715800f15e2268c2368e371612)))) (q (q (ReplayFast.packedGroup 6 0xdc440d419582423f141a987d100861694031802d0cae18fc1e48ab120e638d44ac8c4b03290f260908fc500c60d4c02185a5005a195c31f83c9237a078a1e4c6930c7e06544e78c7f11be1f4c3eb86050c0e4dec15185310306279c5568a57103636fc1b8c50b00650656afc95112401048603185a5005a195c02187d106e2048458585190c7e11dc69e412180c60dc402185a5005a195c31f87d102422b6c5868abf032a2bd46e184da832b0d8c10983c88243018c1b880430b4a00b432b863f0d0204840ca826709b7078c23bd3cf27a2273c05c8c7f072339dc0a1419580c60dc46a680430b4a00b432b863f0fa22ac483981df1c6a396c4ad83bf18fe050c554412180c6010c2d2802d0cae04840ca4371a3661bbc02185a5005a195c31f87d123a213c428c8a6306e21dcc3b88391004627cc66689ee87231a0431f8a6307221fbc07a83d70fae270c44582f304322b321c8c63f139e31fc46f87d30fae4abc30382a3077e05440c183b705ae1f6c21a81a310850dc631f87eb139e31fc46f87d315521814391850126a248020d5cee10d4d018e37380430fa216940d580cb1f7a0dc402b854514c6018c01e93a9127e195c3f58f7d1f210dc637384bd22da3ddc61486d683571b9c02187d1035612f440785991a96429c32b87650172439a0d5c6e7099a1f4402b880f0d6e010c3e885a50f763ef42a2851914c600f432b83571f223cfc24e8c19214e02e45548ff724a2355c4e180d1240e2a1a0cac63f155e2b9c6678e3482eb010c05285990cae04861838d1303565afa052c3070086344c77996bf137a3bd455c40a188ee05d4add8d1a810308f419e81e280d32ad455b9791157901860ca81e680a7014ca9e8be10b3254ca029c0a102422b1c2fc953d17360e4403480611f7a2bf435b86ef16a2014c5bd84db16c20204595803d06e2029226dc121158e54f45cd839100d201847de8afd0142014c93d85173016408c58a4371899a0d5c08e90c9134e1964688910b14610486a9e839100d201847de8afd16a221b4a13406180d22d44a9e802d014a02841c886ef00a62dec5cd8be109b62d842c28afd06ae0dc40308cd701f20fec64881208b0b01a45a884db16c200b4a9e8be1014a014c5bd8b850d0202841c886ef17360c1c5718fb31e2611d42c2902306ae0dc458a806119ae0e0c98f458596a2287c56393e501ae26ec4988d0512e6329425793b10e65136e5718585060e01a4016953d17c22d440298b7b170a1a040508b9b2aa2136c44589bb20b227445638b8d0fde04841c18d1c89b7014c5bd858504262e14034802d2a7a2f845a880a51736287c26d8931126e312c4b988bd17d24fb43f78607187e06bc23a87328b0b02842f683910dde2bf467f91d11879136e05083910dde01a49f282f31d4a2c521b8c9d512c22744050806916a2047433c85f9235e2b1a1abc93f1a0e314c4e885a70b5211d451a411d93a204744ea42f1939e237c4e88f010b52060430340a181422e4a0f0ce09134e210a08dc5a71262312c65288bd1c12269c98b8607016628b2050c2f101423f241b88357167e01a45a8805316f654f47de8b851ca62f847098b6081430bc45c9903702360d5c029806916a2078459f8b7b2a7a2e6c5b080a11c26383c5c2849d22950dc603480532dfe0bc42c282f1070201a494f8069170a014c5bd8681040e0dc208dc2f100d2014c5bd84db040e3ecc1c08329018e046c5b0876114a62e9a3b0c053301601a45a882f103c22dec826957b1ab5046e029980b171a01a45a8953d06ae02941788b3f16f62e6c477811b170a4134abd44db80a62dec59f8b8d00d2136c4b78c5d0b9f2f945a8435780d2014c5bd803d03c6173c57e82f51f660d5c0298b7b2a7a01a457185cf1f6600f40f18afd05ea00b45a881e11736550c1b483c11456482c46488e117d20e84855826517261c8c59a45cf85e201a40168585a09a2e4a178cae32a7a2e6c58a805300d22d440f082f1007a4664052435796f62e34c05888909b50bc62e782f1162a078c0298b7b06ae0bcc59f953d173601a45a883c11456389c461980b17761d845c982290b09173e57e953d05e201a47de8b9285e32c54a9e8069005a02940298b5103c246645cd406985e254f47e891710b9e2e1403485f32a7a2e6c2e196c505e22b1c3a2c1df26f101a6a9e8b9b0c8a170c0298b7b0b9e2e14340839105e22b1c50f8ae305be0dd4034895d12b2226c7148c4b1a065b7cad68cd724ca1facb6286bd171a210c37792dd114a33fc57e954318960e3ca888595015609d4b56889e80d30bc4a9e86a500d22e6a2e7c5cf15c518de4be877e8b9f1644a9e82f10d4a54cc3a28a1f00a62dec1788ac70722012c2e78b152a7a2e6c352904d15fa20547d9953316c218dc2f985a50ec63bb462584cd19862cac3f593eb1152016c02c8899171a24cea88859691534fac3f589a70ffa19f44ae88c715260c441ea881b113224145108f5c8ffb32f43674763899a1edc3a2869f0d3a11b429b9225146e15e473a92788e8b44c44b746cf907e44da31bc3910b9e2c543718c6c8b9f0cbc1c882f118791676803905a8a97017449742f18b26152c178838301be1644a9e8b8500a62dec5cd8b6101421d8c7498b3e8a970bc42a580de85e3167417885cf0ec606f22e7cae3162a2e14119953d1736) (ReplayFast.packedGroup 6 0x40408b804b0a2e169426094370da2176427688ec834b018c0808117009620145618ef30ca20692260c5190982130c03180070b0a1e3490b86d3040648022c2c0630202045c0258517100a1f3c1c386510a8b1f4405c902e8a33040408b87d100c620146a686d10dae3a543cb87f71bca080c2f294fb01c9145e37385ed097a201404244f5800e3a343698eb3049113c63698eb329d513b600386d10da653ac7598203098648f226dc7d70fa63bec1df872314ed0656496834e82030404031819509b613762f181a689b7018c08094b7032912062408493925a1e5c0d54481870232448fe80f7200110ee3c688ed035730dc900419580c6001c0ca87d7077e20140d589412bd906ae0318805000e1f445ce419580ae271c4b08063100a07b2080c19500c6040405281aa8793001c71141ab80ae0f244ad81aa87930efc003865718fe237c303815119b257b20d5c05703d90656052810100ae060e3eb89c712c207b20b7c5c718ee40a484b410180c6201403181170202001c2d287d102420e045d382071c462a5c29f97752401048677d82431385045e03188050009040671b810100c60e0407b4101814a1f4402590370dda17b43a1846d0b4e3c044e18efa814b2014031c04d0086040432b806307020c1c31f83c90fde269c704974712b619e486b843b10821f5c42e89c3137a271c78088bd12c216a43038e3522c202bc06d40638086040432b863f237a46cc0268117014a018c31f91bd03c627bc07989cf13aa25841b840f38fde1fac1fd8765273a401439c962f0e362e8c062828301862652052c1170086040432b863f2366013407989ef2e2e2bcc57a818311964abc91b87db02421bbc57580a51dc60782090c0430c7e04840b7877103c1060e4e189c71e0225845f28e3515d6491455740f38086040432b863f237a03ca08bc04d0086040432b863f237a46cc371811702de1fbc70483fb01e6045c35b804d0086040432b863f15e6060c71a895b12b231fc40f8942830718fc1978aaf149641fc1a58aef01f20d5c87e416f808618fc4e789d5014a31fc4b08ea51a265eea090c0430c7e1fac55589d5014a0f5c4b08ea52f75045e8d986e30086040432b863f022e1d9427a4117a3661b8c02680430b4a033c9e1849d048a420c23092e9276a0fd48808a9b044642cc39181aa820346cc2d28fea81e718fc031cd1307ae26f45558c4b117a269c70486050c0e156c421887b090a3bc2026c5a50242013401e81e3005a018c7de804e80c71694031810102420134050803d005a1b7c02187d100ca045c94680f2822f1694090804d007a078c02780430306015c31c85a500c60404090804d0142019401686df0fa23c8c01e81e32642045c7bb84931a7e130c295861f02de004415d8f610c96192441f89d1139e3c0463f8c770fa61f5c1e88a8905465d6a0c1c5a50242013401e80432d2e3f92050c02d007a0282090c1010242060c36f93a88307010c09089cf18fe1f4c31f88df0c0a14c43eb82a30c0e060c4ea896113a238a40808693032a136c013845500ba241c2409095170229ec26e44db9c4a04820cac12113a23c044e781010b4e1ba463f89fa8243010c31f8101024206542d3846d09b658bcafc44dbaa42010a0cac06302020484021863f0b4a1b7c3f5876520a21b4c24e809d03fe065439185da832b010c31f89a70fd61fbc3e98ff71dc2270c4de855b117a181c0d7884310f606547eb85a9090b02bc0c0815c832b1d9435b80430c7e16944f98b03160e50dc2d38b11128602ac2378fbd0e0a20649028ae68243010c31f89311e0222f44e187d30fae0a8c30381830e46181429885010fde1fac4d381af0eca1bfc2ad87192eb5040603180430b4a04840ca804d007a260c66b8485020259e2242c599166104060318195009a5394080415f82be11de43d8842832b0484021863f2a2a05fc5f28c531e0239620bfd3cf160504864e78c7f0202029432b41018b4a1f5c016803d2cfa3ef4af640a58086273c63f8aa90df61f5c3e982a311be18fc30286070a62060c08091bd014a078a080ca0b14ad02962d28043139e31fc31f86030fae0efc4ea896113a23c045f283d71c6a2bac15b8ab480c7010c2d28063005a195c31f91bd0202018c02185a5005a195c31f84cd03c602944e189bd138e312c45e89610fd61fbc4d395150c0a181c4c4855b035e1a04421888b10f602dc0ae805902fe04763fe867a814b0404090806323661bbc02185a5005a195c31f87d10fae0efc05285f9032a04742a282b7870a0a7a0cac0430fde0f5cba180f4814b1694031802d0cae010c3eb83bf02022aa4090863f014a0f2415b87ef2a220fec60f83b704fa5e7c5024175888a2102080c12100c646cc37780430b4a00b432b863f020205d415b819507923f743f587ef2bf21d941fd962f00765f347af84ed05060bba1e4c9d1139e2754780896118ee0dc633c81df0b4106562d286ef008600b432b863f13ca06544ea811d261906567ee87ef2bf254441fd962f20c2121418d80c5076d04068d986ef0086169401686570c7e1f442fc96f90a8a0474080412180c646cc37780430b4a00b432b863f02421a4c7e28353032a47441b88101820257e21b8c63f13a2273c4698c7f11be1f4c3eb86050c0e0a8c29881832be618fc1eb840913de2b2c57a8be309ba)) (q (ReplayFast.packedGroup 6 0x39945954137891e605437086b1093615649df8ce50f4a15bc07586e1093604dc02581410be60e320a0c48f0dc233ac3a1413781d6123cc0a86e10d62126c2ac93bf19ca037c2fa8ceb0b8250bc3c6880881d7123cc0a86e10d62126c2ac93bf086233942d981cd028213fc0758137246a24b41fc44ff8dc2339424798150d62126c2ac93bf0b660734218804b1d0613fa0e6c48f0eb61e9c0759820828316cc24786e119ca05040e68755009649720a0c5b3018e1b8424786b10936081c67287230e86012c0a08707271a179c7308b908bcf4e3458a8b9715fa2b8c1798c5f210d15be3708ba51bd9126e2478597043e1ac220ec71f0e3658b42b78de4813f027c2fa85e7030d08be041841c830f06f40c38b12813f06f4300809f161e17ac1498b07045e26ac65295b1135a31fc24d8b0b103e2fe458a449b800e2c244d58ca5005e12745ff8b1086cf26b446f8c7f0fa627040b3409f813e2b3216fc723246a3ea4077922a852b1a0466e83451c29027e04f8b0b16221df439c871b073e4f0c58684111606164458382931ab222bc4da822e813f06f4589809f0bea179c0c3cab1026b0a4c702409f837a2c4c09a8b9f0f7e26ac6528693000e2c2458186f9013e258c586409f800e1e34533839f013d04d60de8b1313e60a542e185eb0bce2ac41b38b03008a37f44d689b518fe32c44b08803162a1f4c3eb81d50e621cbc0c387db10ca04d214ac007161206f45898b07052a13342fa8ab106ce0a4c3df89ab194a3cfc53580fd100626b446f8c7f13e62c543e986050e5e2a0c0b34295800e2c1c3be8b09052608bc4d58ca5005e56c424e8a0d073e0a54390871b162a14043918ff6845f504c0dec1bd2f0a2c5a0dec70509361ccc1178b0d16162b340de8ab113e6313416f81df0b222c1c14986810cf2396c4ae895b12b20f6c7148c7f18965b7c957926514b1126e0de822f0e6619445818ab10d4e2c1c58681df1cce126a353c5910e65194602586ed0be618ce2c88d9e870f201c4df422f962206f440386e3162a003c5828499070e31e41498807037a2b9c58a8e5d156106f60de822f15cd06f63198733037a1bbc588422f8c6608bc3748b10845f2b34319873313e62c2c3538b15278e1cc43978b11100a1b8c3778b17161a08bc58146338ca21cca117c633045d1cce582800f0e0b1a9c58a46518b261942353c807162119d63f289790b2d19463288b10801b344c671800c8ca3201c58a800f160a2b345848df3100a0d4c1c28b1715ce4174af989c3137a231c62588bd001a19441098b0a8ca3081c4038b1520c22c3cafc90b318261c8c0be85f987ae47cc555876d03a500361eb800d0632181c3028aab0302156c0e945e398fe237c9dc45db90f612122eccbe5167916163e987d711960a8c29b8a568a8b08e4202833889ef26dc41789ab1776101c0d4844889eb2bb46b08b4289e313dc5c184f509e21f044d58c4b18e614665b3913b1fd1145e2bf86751482112227bcd2b1692003c5238b8489eb13c44c4957109ea2e1427b8b831a56003c5a444f789e22624ab883fb1ac213d4a9b8b8489eb0dfc11e83e717060c2c193936f169113c627b84f516922e1400784f089ef60fc5238b8289eb34ac278cadb06ee2e0a276c36105e626b465d8313136e20bc4d58bbb1b2a53bc7e1881b015a27aa24dc5930cad0fbe0748c12872314143024363a722365cb57423f9fd20d8c11f865686c757e47208d1106c600b409885f70706126a1b1c7eb07ae0d8c3b38e1d157d0d8e1eb972b1cb508fe02187eb07ae08fc0e9824d83ba396a11fd3ed0eda2dfa0e9cd13137a22f43f7840d07ae078443d8607090a4aec0d2c2f902b905d61428f6710a20dba090c1d3081a36f2080c81d123d0336bfc8798814b02b419d408588f63f6a031c24d049e435416e9004801f1f4403180070cae04040078121014a06945c08a171622001456180cd15be08fc6a6823303be02145bb868104c2050c1df87d70caa396c4e18407080a18f40ba426180ca39bc5544085800a2b0c2f681df16222e0456f823300961bb426d808500ca2e2424e86890d8e25d44bd8c5312c2169c27b867e819b0294080800515861f4411f80a502022c440028ac3001e0694090839115be0d8c59d8045170208cc50b8063000e195c1c781df12aa29cc06684db00ca2e241309561129a25744e189751db61f4c62991ab0afe1cb42d382fd07dd136e01d84da8723029459d800502022c440078b81034a04845bb8fc12f223cd478082fb0172270c1c881e289b7480414292550e360b7412744c38a1e4d92260d473240110e66d683ba851b217442041a5814a04040318007000a31aa090c063100a048208bc3230b4224fa007c117034a04040318007001e1b8c635400f801e045c2d281a500ae040403180070cae130455489c3137a271c4b58f011a0e22f44b085a90b4e181c8568e3522c202bcc078439051a1f7455644c1800e1e3427884f4801f06940808063000e169436f800f0f1a277c3fd84f4801f1b7c260800f022e069402b8101098611b42d38c5312b607b2261c7d10d624a3410f87d31d2a271c24e896121a242b2260c1170b4a069402b810100c620145ef41a580c6040408b804b0a2e201426081a50a8913060318101022e012c28b88050f1a13043e486df2806136a260c0630f1a) (q (ReplayFast.packedGroup 6 0x2d9c3cb84bb0db515be5a281290d4e195c5b687c1135a31fc3e98ad707b2281c1ed872f00ba24bc40d88370cae2db435387c1136a25844d98c8b135a314c2b78be50f5601242218262806300c42cb4671b01e11fa2c6c58d16dd1436080850c8cb71f941da827d1e8913962728b6f0c3316345b845b99d8e32d444f457585f22072272c6571011137e5b4868916e219245b487670fda42ec3878a7b2ac20b2422c850d11fa228224dc65b1076254a216c72b1cc10f7610f84de879f4804142924e86cb4824a4b8283034d00c632b8b6d06ca2dbc35387c1135a31fc0188aa90fa61f5c6898723077e2bc49d6821f0b721aca1b2c65716da2f3c0188b690b1a2dc48c283651356126a1b2cc4b194a56b43f785cb16ce0fec00f828181f23d6213cc62d04f100c61ee803082d32ecc3f0946e8063195c5b686a70f822dbc353865716da00c45b282811d9e2c7a018c9b7105e26b45b786a702d200c41fd83cf163e18641b28af1043e140c8a98aba879f195c1428cf51a66493a1b2cb090cae2db401883fb06ca2d9c17d8bbf15ad0a0632b8b6d06ca2d9c4d68c7f02d200c41428cf508461e4c38d87230faa5abc5d783bf040e3924578416996e200c41fd816909fd00c601882810ffe1df45b542818cae2db41408b6506ca2d9c1ee8b6f0d4e1efc4d58c4b135a31fc5038b712d6e4fb45e7918519ae54441e78b1e87bb16348c284ff1356312c1ee858d16e22dac39d8e430e350f762c6828504022c7c5b885a50cae2db40af8af107ba0d4c1bc832901da2aea1eec65716da0b7e3df89ab189622747f442818062195c5b68281085a2c7c0af8af1043e0f745b786a705be2dac264d3090d5d0f763a083dc885b0a041b2801b0cae2db480282851ece55bc3ca85d5077e0644a7d92350d62124438286b315e2081cb1f8a1506a22c22140c36500360a0458f90051ece55bc0c88273246a1ac4b1684910f524592140c28116e10f764bc821f22ce12448ae42818d4e195c5b6838f0f7e26ac625859116aa4cf466b40e7832209ca018c03106ca039c3fb819b8aea58b433840e78efa039a018c01b00f208048028b1f006215b438c819b17661f84a37876283371c8c58f865716da2dbc353936281cf16443354031a00a2c7c00d807904060a041b28b670062072c1a88b0905f6071c0e0820101ce1c64754836516ce195c5b686a70f8226b43598a5b16c9039e32b8b6d0e46039c5b786a71cc1039e13d80e70e8e2ecc3f0819b03410d9600d889b0f1a0d94476807904060a0413d8a0d0da613240d3886d098a515c27281771f9e13a444485c10fbe5da21b2c3fb11361e3432b859106ca21b460694910da63f3c409889b0f1a16441fd836510da1c841408c0d07ba05dc24e87a71612195c5b6869901ce2ecc3f0842d086206fc5d8486d91361e3400d856b27de485c2628ea90a7a080c369888909d217021b2c89b0f4e2c2432b8b6d141a08a456b83650f8a26ac5dd900d10da2c7a0b4c1691355226e44d83fb0cae2db45b888a911931f044d58c4b19ae2f3a454c65716da0d4c34c8b09048a0d345e7918501f23c7244dc65716da226c584836116e2226c584865711522c7c5b687c11356195c5b68c4b1a5a2f3a454c9192009226e7ac824501f20d241a9865716da2f3c8c28e7a911321b458f87a71612031c32b8b6d02be2bc40768abb119e2f3a436c78d200a30341428cf50e365fe43d68b6a902b071c7c047a78b1a1e9c578865716de20265b686a71cc51e9e4048b1f0846195c5b687a709ba1a9c3e089ab194a2d5431c85cb1c0a03e4c018aba9013163432b8b6d0d4e1f0440489ac8fbb1f744b347a78cae2db456b83770b1a195c5b68c650f4e2c7c404cc7f191e2dba3eed4d9097e1b6a3d3d4970f062daa3cdd201048a0a147dd89968f33063c944476382be2bc23b0d5412acd1d5617992988e0b4d342488bf483371e6c0cd80ef20d21c123a1c37f192e5e7c9444733932e1c1e74383bc8e0b2bc40af8b1e8dc30f5c47c82f32b811ac6b648cd284bb0bcc9414075850609f412e80110a2a4fa403a44ff89fe1a9e32b83f916d91a6632b836116d91a5e083889e8c6b101c421460199520bf419c45eb85b20b748ee83b51d0e0d422f3ce870769057e1e082f5071e195c5b6836d0bce2dc499e91831d6e3fa4651815f0892111c9878a4510b20b1c4d68cbb11820c4c1e58e1f03ba077c89e42c78cae31c45b6415f87820bd447a88f3118e230418983a11c3e0b1c0d880af0302057a2f3cb6b0cae2db41b687c1135a18644018b6e8b1b200c5b5456f8cae2db434c89ae89ff195c3e08b6c89371f041fcc37715ad073623a8697006622fa0a2c5ab168905061798a9e826f270c4de88d318961fbc60b40eb891e605437086b119ca126c2c98559139a4efc3b280eb028a04dc67585c1285e152431a878d028104de0a28137091e605437086b10936156436b849d0b22081c2f985f5271a07341fc84ff16250fe62f986e1091e1ac424d98150ab21b5c09b938d0bea12742c983f889ff2d7c5408afb158a171c1798103128e23645f383fb268e36ac59441cd8be64e342fa849d1012027c0e684312cb62e5a218c593179e1f044d58ca50b8e17340818ce0839b164c0e683f9979e1f044d58ca514d507365cb858d15f50506391805f0326461402783bb165a) (ReplayFast.packedGroup 6 0x48c438d412b82222d9c04b8af1058e26ac625815f163e12ac3f787eb1ed20fec3b28b6916d6544439d871b24be01d41db94610a7604aa088c4ab0fce04448078b5504ba1024205865716da025c57882c71356312c9f589ad18a60db414d8e7b193a21042d4886701a2035c085429fa2be20643ce820d22c22262088c4ab04ba007c1fd8111157604644a441118b8612ac12e84090816195c5b6809715e20b1c4d58c4b27d626d44b08cb106da077c65f884110ce0a6c72a90e102210a6e0188b4484bb12ac04b8af1058e26ac62593eb136e20bc0af8b1f19ae1fb46518b550eca0974584829f157600c432b8b6d140e0a6c5a2429f823248047ac94cd1ba90a6e1b68a6103be3f0c22683d3058621d40f4920084bb025c57882c7135a314c12e8abb0062359c5a2425d8956195c5b6809715e20b1c4d58bbb136e20bc1b689ad19760bcc6ca8c4b04ba335c5aa87ed194629849f58a070252213400188751c89025e32b8b6d012e2aec1bc8c69012e2aec0ef865716da0de42558a0718960a6c20582cb16de1f044d689b5136e31fc4b0882f0cbe0a7c33c42cb8956312c14d83fb012e057c58f8c9705961fac3b282df01320fec0af8b1f192e0c1c5ca83e70956007c04b87e70cae0d447bf82d5067e325c7b9828900ea497c40842df85360fec0af8b1f192e0c1c5ca8097067e0b7c944433f80625e7a165cc4b05360fec0af8b1f192e0c1c5ca83e70956007c04b87e705960cfc0188742867f403c16fc20124010b2e193834b2f3e070c991429b89564fac04b8abb02be1fbc3f68ca305960a6c5b742cb83be195c5b683790956281c3e08d731a6a26d44db83d912c220bc22682c3053f272c69487d28537077c32b8b6d06f20c1c3e887c1136a26dc6588961105e113422482c3148a0a6c45a88e5124a0f8402c81890cfe34e42c04097860e12ac09480971612007c018865716da0d842558b45174226ac4db8c4b177620bc9f58cf10fda328c703829f10b2029406d81892cd9029605880a4853f218c41f914d05960cfa04bc65716da0b7c5b7837f02be2c7c14f95d30a561a4c56b83770956281c2208e610f823e745aa89ad135626d44db8d6118fe312c4b0882f07f6232c86b939f012e295a16fc37f02be2c7c14f865716da2b5c1bb83e71afe199a14fc37f02be2c7c25587e705be0f9c185829e85bf195c5b68b650f7a26ac62589ad18fe32e41bf815f163e12ac5b782df0b4a03b444e93df147654445b442df96de15bc3eb415f8cae2db41fc865716da057c57884bb16de12ac201838f0fce281c16f8b450f8226b44d589b5136e3e7462988c118962eec4b0882f1d6e3fa466b8765201e139427f8abb006e2c241bf8eb90afe07742d7806d00de14ac5378443088e0f0c3bf897d28322da2221c40311ee110c43d87db052245522d7c37f00164bfc969457f8892113433f83bf07860f1452283270efe031c29985ae89ff1d942018a0703be372c226867f07860f141718a450af21dfc5b5857f0e962ccc37587b489cb195c5b684ab05be1f044d58c4b1fd23adc4db882f1f3a26b45a28403140e2d9427281df1b9611341e183c5148a1dfc23e911e89cb12ac3f3865716da1f044d58c4b1fd2403c2018cd71d6e2eec7ce89ad02be2bc425d8b6f157600dc5848eb909ca2d9c122920089cb0dfc3f3900f1d721d9435b8c7d2316161c5b48203272900de65182fb006e000c42642df8cae2db425585a505bd12ee32b8b6d0d4e3b3a255c61916de13fc4d68c7f191e139457884bb16ca18645b78b710ba613fc4d68c7f0cae2db458f84230d2a2aec01887d71c0a0efc31c920919b2525c255979f1ee64eb47a346958ba62dc42728af10c322dbc27f89ad18fe39dc3b145d380622c2430c8b6f0d4e195c5b684e515e212ec5b28a07168a1f044d689ab18a631fc5dd8ca511961f5c3e983bf07b21a5406393ad064e0e2c09485a70a6e1dfc40d885d01b602c405580ad0b36235c2e98b548d2b195c5b686a71c0d199e9b68b448b1b358449681190cce0492060c59b018112ee30c8031168a195c5b684bb157637144db882f136a25844d68c7f18a6077c1bc8b71140e2dbc465865f0fa61e9c02e892f17ca1eaa25dc65716da2dc425d8695148616323b1c37f08464bfc66c8f1706951a5632b8b6d00622d143de89ad0d2a1d8a3d3c72f0b191d8e35380310cae2db45a287bd136e20bc4da8961135632944d98bf3135a314c25d84e515e22dc450388e30ec62c2445c82fd0f4e10143fb879503ba458475f867f08ea206447447f78e6216323d3c449272207743caca2f1d7d1d8e32b8b6d2036281c3d3837f16ce1d8c5aa8eb91ac208a41fd892d29ea112422393910a9a075c0ee82c314b11d8e3d38b670cae2db480d8a07185e1a643b183fb06960d2407c82290b9639aca7a4763888e4e44949877f107e06ec16194f48d33075c2d884488977195c5b683f900622d1432b8b6d0f8226b46298699203612ea34cc9ad18a64a445a244bb80622d1432b8b6d0f8226ac5dd89ad09ca15bc0948b71140e447c23d8475166612ec473881b0efe217434c80db090e02b44848dab0d022c243d38b668d332d1432b8e0716d912ee0188b450cae2db43e089ad18a632e4272856f16de2dc41e182a317e22bc458f828f0d264a24b4793db15ae08945ca89b919ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x517c20f8da30e663d52078c043003e18fc078413198ce4764bff822681e303cc00680530086201c0e98131047e03c2098c9cf1302066c13c823d0fca04c43a482b0847f0fac1d68f1706a1074ea888e4081e303cc0068053047a03c483491d918cd03c60068053047a201c0218e41139e275c4c0882f02620efc1f580f1077a0fec57c8fc3033103c60cd859101e104c6a93819b04f2201c3f28f57087103ce0068053100e007c021819b04520914101918501be544420e89cf17a6237c83481510c0d037e02988072a5900363e8880f01be010c006801f03360cbc07981310c7e010c05c8827139e256c3f597290fe2010c40f89bd138e312c4b08f691c6a2afa079c7d1033603cc660819b0e461f4c4de8c4b0b22066c0218057126503ce0cd838101e61cf49a68c0e81e7066c2cb8d9d249e54743998c9081bf00343e8819b01be00ec6608597072a087c83040df8fa2203c006819b01be1ba450485f3291618ca06fc19b0b22066c3748e6d001a010c00f863f03361ba406f8e7301e629fc11f40f395ea03cc6168336801b00340cd815381d638aa006c19b23661b8c0068ba523d1003600f804303a611043e989c712c226f44e188c7033646cc37180df071e110c02b88bd189639ccbdd83d7063200342418ad902a62dd2241c21315ba2ab40ed85f8888716440cd44418fa232021cac19b007636742cb841d11f5082622087a283a7066c39184830171066e01e838f0336014c00782090086110c0e984bb072a2bb225dc1d3097600f42218eb307024314723812a872b014c0078b4902720e5400f41d38412010c0cd8053007a074c221800f02721bec00f86b7101e12643bd83a50dc62bb491086d107ae0bbc73e93ef0e321c8c5d78f75137a10344a144bb8412010c0cd8053007a074c221800f168604e425d880f001e12643718aed0d7e429a25dc3830336014c01e81d308863acc0078ad326aa0454abf846b08ca12ac79e83a52c5e1c645a382250e461cf49e3934915d912ae029800f1699110e0cd80530412010c0e9800f15a600f400f937508862bb41b48d13137a312c45e800d040e54d45a69061168d110e0cd805304120e044078499088617c42eb812a8887066c0298209101e12641c081d324de33fc52986e90f5a1ea409593cd017508260cd820900a5074e0cd8053001e486c0e94209801e486a0e9c19b007a074c0218053001e007c9ba8043001e2d2c5a682090a2617b4377918919fe59a45554209801e294c55b81df1cb619e41eb895915da312c24c8f6b1691074e1c7803d0336014c007804302722d2c56989ff003e2d340a98aed070212645a491891ed647d455589d1168e0efc68386e92f561254af490c526aa58f4b4693d682a7344c1eb8369137a2aac62588bd0eda074c3038605001a07840a9850b041220620cdc03d033608f44038801201e2d340cc925b15f1110620f85ea848727b45a6419b9002066c11e8e21206d066e11e8807007a007c0cd80651002010c31f8b4d0fd6090c4e8419b888217b4289823d100e00f40cd8807079e48049e6951d0bd620043d1419b8e922f4c11392010b360a146338f672a3a48241a384b90bca066c03c4441847a40da1f0c65303c10e561eb8d131556396c4de877103ba312c0e9843d0fdd0c660118025063103c6a93808d1002403c40387bb05be39044e7898107c208f42cb843928c2080c1d583490f960e0c07885c109160e5221cc80700ca02343f2872307f209943858b8887f310e41da43e184f2165a1cac7bb05be201c0cc83950e8a2d721cad52b28a903c60788596867f078c59442df80862e62165c3031366220c4d688df078a0e5430582c78a16141452f429b8d0626cc44189b7105e26b446f89ab03be348c22483c5053622fc1ca8303103a0b16285860a85371a0c4da8961135a26044c9881b057a1c9c28287790e1108ee3e089ab1896084c5e3420d86da4a1a0fec3d50625057e1df9461089e14ac0ee877e828b5a3c904412b869a487c9aa4111a00a3d7c39c87050e3201d41db40978fb64e0200fc01f09561f9c32b880c803f195c5b6809715e20db40af84ab058e26b44d58cb91976312c9f5811116ce4fb49d58843114a04ac340829b0df6007c0a282f7041a07f4a218274828b12ac32b8b6d012e2bc416389ab003e281c4d68c4b27d604445b393ab02561a041b68f3b02da2d549f6884318a632e445f82f91032114c34f8591061e05120b6ce4f113d007e0888b670956025c57882c71356312c652823b0fde1fac35e801f02d908ee095809715e20b1c4d691ff09561f9c807865716da04445b3812b0d02025c57882c71356312c9f593ab27da21044498843136e20bc5dd89b317e626b465d8cb906da281c162801f14c21fb435e888d04765ba46c6401f8452025c32b84ab07f61b5400f42c58d020db4a218363042a0be43f4938f1032114c66f429b82222d9c09584ab012e2bc416389ab18964fac9d593ed108622944d98bf3135a260465c815f0fce2da47b4879d102e0b1426f412b8cae12ac04b8af1058e26ac625811116ce26cc5f9815f163e1f9c5b2812b201e0a6c3f683fb003e0b2c5b482df071a5b6c40b42df82320d44114881685971d0490083cf200a4a542f587a90f450a6e2558b6502561f9c807811116ce057c58f87650ece462c5b4874b04bb) (ReplayFast.packedGroup 6 0x41f201ec19906ea2b7a01dc5f3019500c6100916a801b082409c869300760034018803d009a2d24b0494bb00a62014130404d833e00f6104803d003e0134018803b0272386400681bd00861024b5291e50c9e1fbc9b5800f13a2037c68383350b950826113880700a600c409c869301720822113c03b027200c403282271c32003402681bd16ba007456f81992b7a38c40818007003e44744bd422780762e04018803b16fe04e440380530e4a082600681bd100a010c9e8823e82731eec09c82df100a01345ae87bb02720b7c003801f001a06f41e6819883fb17cc3768d9e833f003ca924139801a06f409c805304120134018808d0fce403c00f838f0f7607f209cc00d037a102411389d113ae231c4698d071c5220bc11e8139033e090c1aa8e570dc1090e01880b90e4600340de8409009a00ec57a8aef15f21044565940d2d822f8a0cfc22713a2234c683823d027200c405c803b1a5619440068031047a02e40de822713a2234c68381391a5601345348593001a089c4e8803b11a6341c11e8139006202e4695804d003e067c62b8b58833f38a40188d070fce0134191973d033d04e601880b9001e00340de84090fce013401d803d169204e472b8aed2bd200c401d9189007a013400696f9181108f668c8226833f00ec006804d006206f469586512b4a4284339819f19f62afa113c03b001a013401880572bf1067e5ba8d2b1581049e077866e809b049c2c8803d007600c4006819f100e20140298043009a4dd45a58b492c1251fa0cfc03b006200340de8065095608f407d8b8105e62e2463a8ade824f049c0298197900e00120c6c807114d049e007800d0b2200ec5a496090076003c5a48031169600f4002880500864dd4a3f403b833e049c391818d00761b7c00680eb1a3612242c88ddf20aa33bc124418d824e067c018800d037a0e3c3dd80b900a6201c0468af9003e2004021863f03f904de7e49262824f089c36f803b033e03ac2c8801521061244006839f0b2a165c6ef8137024e00c40c688012ada5f9c1fc418d9532518440741378b2600ea093c03b0b2200ec11386df033e00344d18489100e014c40280eb1f9241546778229073e09245fb8ddf18261e9482884c501261a3409381370e2606340cb83b8826f015c09b87d2844f00ec113823f8b26007a113c227100e014c3e989bd189600340de8805279e010a113c19f006200340de8af917122ddc30e8ade833f08f4029819f0932203a0cfc00d007639a400388050b2200346354153955a4b3c56a41379386234c00684c7037a010c09b927f05e603d201dc153001e014c4008153001e014c403800d037a010c0188065047a102401d87ec82a7054ca5d805282a7486c01e801f001a06f402193cf139e2d3463f8fbd1a262bb20a1c28313c61c443c840318062054c029800f2436054c029800f006227fc01e801f0df600340de838f00864dd49e88d1113a2273c6838c7f11be1f5c68983bf07b20f6c57681431d662d0c3038605180a05442988ab7076e0b5c3bf8385086a21e448d83270346038c0ae8451020e143c2ab85d08287054c029800f006200f400681bd00864dd468889cf18fe344c57687d7077e203c24c819f006200f415b8142833f003426d415382a648044008209033e00c401e801f001a06f41c787bb008607f617983551a223efc8118e2f13a2273c60c81f7118e237c3038605016606b422e881d10fa12140fe815c841308f48d6419f806200f46a1417588aa14bc8a04153806200f400f8801008618fc0188801008608f440395110077274478082428063003401d81530eca16442c980310b2e3d9cab7819102a205d44008bb3008646149a8819f0a0245fc4e741758076165c2c981750076165c7b3859100a6015c2c980312ade05441df82090e461f544de88bd0c0d082601d85971ece0f8c2c8805300ae164c018956f032209cc04981510b2a00349a887050a0218344a688df1a0e256c10485f30bee16cc3e587c7098a0ca49ed86d70c2242b2104c03b0b2e55bc2c993511ece064413980931d5208240488153001a170418e83210f9e319c365824e82eb55bc7b3819102e9066e4cf85d482a700ec72640798a9214f438e403b8b2e066c1d885930b2a36b40368cd3038a00340a9921700f21a3440288010075066e1fd800d0b26066c2cb828520d21644113836f10a2201c6a842278b2e41a45e98723077e1644142801b0336164c1fd8e51044e33d43c98079100a00eebb189df0075089e02980571eea010a104c28500be12da0cdc593003e08f402983fb001a165c2c89069077e0f94692876502a6109c02187ed139e31fc46f819b26a2140402b8604833733a402941538baa4bd2006c19b0b260032078c2d31e2e01ac0c8981c801b0034211880101e2054c2b38f672ade0a142ea819129f632440bace5102e9054e2cb819a81e3066c2cb800d1002201421180f102a60d44c0b8f7f132a06441f9827282a700344028423033603cc6f5838302a616440914153ae12072ca4b40f384061c1c7bf40f1801a2014211819b048a16448fe8b9c801b066c2cb800d00a6201c0cd827901e246142c8815318a203cc142837b041233da079c053100e54ba078c0f303360034029880701e216441138c6d000a1f241d442278336003402980f10b5a03cc40386e724c2)) (q (ReplayFast.packedGroup 6 0x273c4e88e2913ae20bcb39808103c6370c3b38183005a380c443822907be30948fe8da1024e04b404c9565092a3ab4a1095810a4a187a040c6e9110e551a034c03d101e00ec5c0803d00a6001c00f800f00ca2d340cc8b3b03be212a01ec801009a0234403803d008501960328069070228240c680de80d3019401d8069100e19440a54069809601940728387114d019601d800d03c6019455f8069037a0d7c5c088070b16014a034c065070200ec0348053001e2d24054849680d300ec523406580760134a93800d03c6020400f80690b4a003c029880700ca02241c0812b017607a490f91fd07520fec0e488011c7210cc02182bb0c7e2f648fc89d1139e0c0c7a6896b11be345c303860502b211642ab8a708113020400f8069009a06f401d9527001a078c17d87b911b2003c02988072b9d020601d8c4880d300ec0269527001a078c0348381010217cc67f86ef01122004029957b07921f644e189bd12d622f47838b770d3a1a6c10383291b2603bc1fb8591051e165c02b86070c0a07a422a852f135102260268065070200eca93800d008618fc5ec89d11c521b041148c2523fa07242c88123048502061c094bb01bd01a6301803b00d22b7c4038805032d01a60de800d03c60ff46a6800d03c606f417d804d00762f8c46888d518fe2fcc0348c8f00a501a6a93880700ca38c2026c03b009a00b400f80690142054c0a58089001a078c0de8801008618fc52e826680d300340f18153037a0bec01d804d0142040c034835f0101040e050804d007600b40a9814b07e220048078102810300ec050804d005a007c0a981bd0296201c0f6808080d301a455f41ed837a00340f188070412297427e8ade8297014c0a5800f2b25054e00681e300760134016801f0142054c4038053001e2adc1e381df100a396c31f804282a7054c01d804d03fa089c0f641fd82a60e0401d804d0142231409590c509560fc472341ed805a007c021863f001a2d345ec93d913a1054e1c0803b009a00b405080df02a602240168eb30661022600686ed0111054e050804d00760e0406f800d1f8a2004095811f04ae02ea06fc053001e037c71c86ef1699037e007800d03c6323c4e38961156e077c02b8678809b028401d800d01be17cc025859103fa01341c08cff04861bbc1d481ff040609041948d9301de2f446bc8c91024658b4400853e809b00ec050859102a602846a685910076003440388010086260c026955e82a7003402981d5000e007c4028153138657b20a9c1bd001a078c4698d0714da3ccc0a941d580ae040a0cbc00d1306010c02981e3037a0bec6a6801f0c7e370c7ee88b70849037e2c880df1002201c050803b032e00740814197900e35fc1c086f304861f3c2d98d270751037e01d80df101e04e406f803b008600340f180a11892007c6e7818380a6007c01d8043001a078c02b8dc313ae20bc4ea896113a2341c856832326e646d455a4103808600344c18d4d02050136716804c82f3010c006803b06a60e0409c898300ae040ebaa804c81bf0284006880501be0e042c894a881bf201401d80df02f217a408141798f9e324c3794103900a014c02b800d03c60f1c0c140df86520c940778007001a56041fb859526920aac1b7808a8143028406f8cad10023f2407685f7070a37cc656800d09e648b419494210b81037e1c280df2d1a001206fc0a1100200340f18007003e00ec029800f16922cbc64789c31a0e0c8c06f8b42814300340f1804302065be469580a1003e18fc0cb81ec8207010c1c2803b001a040c0ea8c49201e093c4fc81791d662ecc8e590c52eba47f2127c00d03c607b68de805283ab040c00681e30086065c029805723763f72081c00d03c6010c1c2803b19e6093c40781bd130627e417d802d003e18fc7ee89cf1182237c0bc8bb30c0a1404081871e82f303a45ea410384ca5a3c6d283a0807705e4081880700761b7c8e889211afe37e201ec01f0c7e00340f19305158500ee0bc85910206201c5bb8179000a248459d8b4d08f600ec01e8adf1f8206640228a17001a078c49b893b18a630ac43b882f12b642d40ea8d2303da15f4421894b07fa145a130c70b1bb61c220bcc03b02f1040e01d810302f30ac45ae410382063f240bc8e5304c21644240426184c2203a0bcc261000a0984072cd4d001a03920a5c053001e00340f19519198d040e921810305622482081d24300a6003c01d800d03c62d0c55c8a3306a60e042c581bc8077052c01d8053001e12645a6403b8b86052c0cb880702f21b7c08185fd100200ea0bcc5c30296065c4038179003e366400681e3169a0cf40de81ed07023644500895c8207201c3e78801020505e6003814b02f23ef400241798296001c7de8103008636642e1800d03c605e4beb8fe88207010c00681e306a60e040de859d020606620a5c2b1056e06f4006814b0b86078c18c8801008634b44e888d304150c6615b800d0296170ca5442b78296170c757414b829639a2158c80704c31264029424f900e04e42f6926e848728ec6db9354847b00346ba4227900212aa104cb810273201c029800f027216445a44139900e014c2c880df801e170c00681e315a62cbc64789c3138e272443888d3122a25844178f33037a294c55b8375008a2334065c1d51295013600681e3037a0bec95e905b2182) (q (ReplayFast.packedGroup 6 0x14043044111812e19da079c72f02cd03365c28b1512ae2dea05dc6850d0e04ba03ac14b02a604a4401877d0e724f3406680f30e321404003801f00ea108c5cf85970f8226b462988df0c0a322480a8c770b4101d6002814b02a602ec3be8739279a1c6403a80f302f2459435986eb1f92544c1db831b07ca0c8493181110bf505e63be87390e32001c754856d2959054e3be873902964f342cb877d0e721c640a5880301764f3403a8283000e18bc0a987ff084e0eac00881e50a3a145405f81a10d61054e00380cd0efa1ce438c8501003e18e4093414b8efa1ce438c80f3019a1404401812d000e007c64487bd135a31fc09fcc8f203104e604a80910bb904b6003801f024f1ef470689ac81e71ce43be825d0efa03cc3ff95730e721c6405d8a250d5e1acc37585912b7503ce3be8668819b1df406686690efa033439c8719024e03cc3da86eb0ffe1644add91c3084e0f3c2ee40f381e602ea093c0070a72158c3d88126819b001450d877d0e721c6428086930df6200c5cb80e5019a253445884111e02271c5a7812b8b0a169a093c4630a4503ce16792b6819b001459e850116be2a040668b831ab23774072c005000e007c5408604819b033c36e80cc81bf2f942c88b4e81771ce4afa40358846001c01a809101760d44c0b82d5076a049c1de40bb806a025421180070e6609fc9008035000e0254211873305b204e201ac005084604fc1db83bf006a001c06f80bb04ca03cc03b80e5172e2de4a0b8ae102561f543b289c3292e25ac0d384d922ea49a2072c007084600d406f80f31bd604fc1db83bf06a602ec13280f900ee007c096837f1f9a525c0728011023e3acc5e78dfb0f7903963b287892af60392096c005000e108c01a80df01e637ac1a980bb04ca080407c838d022a0464a868eb3179e512c3df812d1356525c65286390b9504fe0038423006a037c0798deb06a602ec132820101f201dc0e18f1703265434036818f2896574409694970c72069c7e68eb3027e1704236814b0f7e24f45e7414b800a54e2096c00500ee1d943c4957b1722549c3df89ad13021c2c56e8b7518622bda095c005172e2e2c6038b7881cb1efc7d489ad171a602c8be40df85a603942f3408d96f602345c24093af8e1ed201ac00508460d2c1a98351045201dc00380930496549c1018f7f01be0ef41df81c7292e1d9401a8b8b17062a844bb89c2806b549c3df89ad136631fc5f986c1006a2e12049c0050846001c7ac82d3018a024c14483b50322006440a973f292d024e2118f5906960d4c03b800700d6006440a94970f0655ec5c98e6101e101de049842306a201dc7bf920905aa0204211812b06a101de211809306a201dc10182d5075e0b4a03bc08108460ef40c8809306a21d6c096814b034e4c2403b414b8126605c900412d88460d44096812b05ba04e670d9496825b108c1de8351000e07fc06f81c7099104ae1258783019e1b74a4b857129c25102049c423000e024c38383b48127024c211800701ca0b64a4b85df1c3503c60028b9081cb0b4c144806b1e2d024e2118007017609fc04940bba9f6037a054ccd92f3e4eb2049c005012602eca4b80e5023e02a2072c0930176525c003842301e637ac1a981e901f203943e089ad135631fc65280f08247001c79f801e81e303e400387d7077e354c66c878903860042072c005000e007c50d8b8b16be2a042e5893f1a0e237c41386070c0a1cb438188e31ea202dc16340bb800a001c21180f31bd60d4c07c86390396069c091837f01762d7c57d8d1323ae270a05dc7c1135632942e58d7715dd024e0028423000e007c5cb80930176525c07280df04fe080c0d383511bd62d8409180f906fe332a072c42301ca0d44078931305a503c621180e506a2024c00380f105aa0ed4093c19100320312081c0070c0e007a078c42301ca02eca4b8093002215c404080cf1b010396211800701e2001405d80070846025439982d51bd60d4c07c94970c722e5c081811901c9040e002863901ff2e5c073ce05158d039673d8b608177024c21180bb01ca039c16982d90779039e0038f1700d606447a3920881cb00143b28b9708460d441a582291bca0d4c3cb8b8518660afa05dc0930846001c05d80df876a039c1de40bb800a024c16c80a987460042050c2f9058d024e0028423000e024c04880a103961ccca4b803110261e943d486ae8143108c1a880a1292e53840e393b281430014211834b06a60d441148b97171a1d9405083731eb22e14619956081430014b9f801b084631641a84099800a3612046c0050eca2e5c1a5835106a65c1a044c71b00ea1c62040c005102501a60028b972f1e4d3466c920906ca063c141832704960dfc6a740658eee015e412899880ab1a9433c40538b4e16a406a8a2e809b001450d8b291716056c0aa82c6807b0014724402d805a2edc01e87c106da4e5a01ec005158a2bec5cb836b107100b65748ef91655003e3e082de801b2044002c005001a078c027819f005a1644007402d805a2d3201dc9a90c19003e007802d000a03fa016c805001f08f4002c00d03c600ec01e8385000a201cb468053009a003c0168b49165e323c00f89c31a0e0c8c09c8b42800b001401e404d80aa00f2021c007003d00f6034880500760134032803d00a601a409c804302f207540068057193e) (ReplayFast.packedGroup 6 0x30fc9b8864c829b0f6c12641478e5e209c7fb895b0a5a19da0a2c0671036025c482867708fe139c4ae413f8b9602d488c88ad1162181a045c7bd135a32e467c89b512c226ac65289b317e6322c46f8007003e050c0458b7b16c2322457186790d0200bc6178f3f196a19dc1bb81dd0c0a181c25680b30a5a04ea045c005000e007c64183bf028e04fc9e6808b2c760514195413f8f7a26b463f813f01fd051e185803d2d1e1c6a0a1c0051706283c5c28b7316b218ec56d83770f7a398464189ad13561cc439783db11be32943bf81670c0e44644d04139ab9a19fa096c1df0f5500b63be8139005903fe702880b158e3b3c55940cd800a5ecc00280cd2cfe270c4638cab22c62de4c048b28819b00145cb8b2b16f6369c571402d800a024c40180750efa069c3ff83fb019a03fc87b8011125a07240df9173025a1bd427484eb0b2248f4b47802d029a051c1a980c70286001420d4143a466381c58d402d800a0e2c94f802c825b1df40668069000e04b49f7806f0a72607a096c77d00d21c6207fc005012601a403a877d097215ac2b286f50e3a1ed41538d64819b1df4034825d01fe1df40d387ff00d2200c03a812d2b4e166c91e92012d1e09ec38c82ef019a16243da412d8efa1ffc49680690efa4804927871904f6158c6b240ff800a1df40d387ff07f6024c034880300ea1bd4900801b279a1c6c38c8a25040603342c880ff02320d0c5d3802c824f00145708ac506ea050a07fc7ff125a16441fd8125069a00b41a98cc70286381c3de80c7136e0cac41783bf19061a9422440cd834e1ffc1fd80072056569c6a485230bde01b4ac08dcd0059024e034877d019a4f344f1809317da069ca5c949704922832049c00500d21df406693cd0112278c0bb85011006024c8e78a0d049233641df80ff172e039450c87d681ff01a40bb80930a02200c003801f01fe3224093409380d203344f1877d02ee001c70586e51fde43dc9f78539012503fe034877d019a4f3404489e302ee473c506824919b20efc64140cd80d205dc280877d0e36200c003801f019a080c90080df0f7a26b463f812d027e3222074ccbb2d0213ba06fc005172e2ca40728a19191d0336002806902ee200c03a895f141a119c2b584c5019a2e5c5bc8b29167a323c4e18f0101bd033606687bd135a31fc2c88c8f2bb22c6cad78b18819b2dec59f87bd135a314c2c885ce80d3001c39f8069019a1eb438891e914de302a066c0690e46200c00380e9019a03fc0cb8c8901cd065e6b780ff800a2e5c5948ac515023a42066c005000e01d4401872300d203a4066832f1f4a04a407f8a1b172e2de45948b8316be2a043e983c70d02209c72d89c3137a222c243893f03ae0c0c2e385cb02f3042c256882110d103fe6b7817d16562dec5b08c89170a1ef45fd8681135626d4b579329194a25841819279301e019c57140cd819a00145cb8b79170601ec340909081d300140348fa50e46200c03a80ff02f22e5c5948b830fa6270c46988b3000a01a4594807516f23e9439180e9143a2bea0bcc179019b35bc0668b2a82f305f40748d890b22458c8c6933f135a2dec51e8afc81d30dfc0748eb91a4e480207fc0051f4a05f44018075000e007c07f8179143e2e5c5bd8b850d4a2b1c1bc8dc5135a26d44db8c5312c220bc1b185910b9e381433f96cf0c7a025a0bcc005000e007c03a872300d203fc7d2817d0fa6270c4e389c91e0232ac4b0882f0f7a286c5bc8b2917062b141e381df089616445a786790cfe35ec250901b0c7a1eac04b892505ce20fa07fc0050efa0fec3ff863910061c8c07f877d0ffe18e4413895b135a1ef40a9c0051bc5050e0028b97165220e456240698e46054c6b780690f5a1df47d2817917da054c0be873d0e46200c03a800716f62c540cb81431709065e1b08a1f0d021efc4d689ab136e32e45dd882f0d3a3b9c0cb8afd269a060c3ff83fb0c02365c47182ff145e3a8a0cbc3610f7e5c344d6406982a63e940be8723100601d4003801f032e01a46b78a1f16f62d846448b15170a2fec1b086810f7a29f4b579329135626d44db84ad03de0bfc6528961105e211479f980f06660d8c3bf4069832e054c3918d6f10061c8c3be85670e7a3e9403a8b7b170a1a04034419782a61cf4391880300ea1df41ac87ad0da212740cb90f728821ffc0e381cb0c72066466c834b077e4d341a991631f5226b45bd8afd1f6648320ccc1990b8e2d8458388271f25066649f88af18fe26d43e99828832f1df400387ad0da212740a987231006007c2b89497031e06465b08bb9005d063e3e989c319564bca0a9c005071e3e940be8723100601d4003801f0df62e5c5bc87d3138626f44e38d07117a25840a986810d0a2e0c0c78b5f1502039430381910dca2cf488c908922810646002877d15023dec5af418f800a01d45bc877d000e054c3408b8317da1eb40a1c143031b214c0084153800a200c5cb8007003e01d439187d3137a22f44e18f0116f21cf47d2877d2122054c3d7817916260bcc57d934d03061ffc87b818d050a1c542cb8577169e12e42ec418d8776054430585010e41060e0d387fb1f0d05e6a4b83650ae6069a0a9c00510062e5c03a8723000e424400f87d3137a22f45408607016e03944e38961138625ac5bc838f1f4a05f437d800516be2a040ba869a8297)))) (q (q (ReplayFast.packedGroup 6 0x1adc39181c128ce05242b2834f048e2e4a1a7c6dd2dee35921a0c3a901860d320a4c6db04520d040678ba5253e081c0a4824781e2071e24a87bc838302e45638a1f006a2cac5c682b116f6010c3f38f1b15c6371414d84871355039e07381a189ba47dc9e994bd0021039e03b8255006a1c8c02184970452091c12280810f061ffc31c81a121660ac405c8b7b171a2cac50f980b0e523b5c3df89ad1356237c07393292302121c28183030f2a2d42073c63901cd068631c8207069e12643688f11093a4a9c008834b038e07041a9831f0636165c234842508c213140d080b91336407a24cc6dd0dca02e40a4434f86fe0d3c1b88f110dba0ac405c8ed716f62e345718b3f0322545c2688c3482930524563449786920d4407c8353092e2d840de8e7b0c721ffc3c18b92892f0d241a9803501720d9407887c1092b5a544d6425584aa01da230cb611d8e06f212ac7230f1a00b404d84230112325c040409b8f1a1c6c0bb802d008602041c5846b08c224b412a841b013645d2230c78d0e3605dc2b694ad0a2a375c9fd91670b2e01ac976445181724a2a0c6c5510966243c435810b2232181a03bc461032e404c03b8af90f06114431c901710062bf43e089ad18fe5a045548bed1dee1b740c64451832e404c74d804308c22bdc0cb901313de19e40ef889115fa1f0422889ad0b4232ca1cec98111be1edc386839d0c15120e23a84a114e112061748a2c80ef01dc230c02d15f101de0cb807708c2224457e847f81723982230d013032d01de57c807708c1119e34481bb29e1118e34487691881118640196eb032d01de57a8af9005a2bdc0cb89ef00860e3c4018afd00ee1184573872d174226b463f87d707b62a1443c88df02ae46ac17f82c701e511860cb8afd202639821e7d201079e43dc7b3445193de2bbc80b8367935a0d9c395882686bb2e7c0e4835d03d90b6e75c82db1ac105be31d816e86af193c1ab44438c761722000c2f7000111066a6935688771edc53c4013894e004a21cc06f286902269e68088812b1e5c04a44338c0618c200bc603002d09ce301827282f7180c0bd40198c060062212c6030c5d107630185268837180c29143f98c0614a20b9c6030cd5007e0b9801e87ef183c00f43f18c52007a1f2c617003d05ae0b5801e82e305c400f43e38c2a007a1efc613003d0f66311801e8793189c00f43b98cc2007a1d8c51f003d0ebe32e801e875b148400f43ab8a36007a047c08f003d046e2cc801e81771edc05d40298c9e046a000c0010051041608290ec828b05140de4191832206f21d1c01b1bbd04260848696829305240de4395a2b60662003c0070ec50e362998dae8717137421d4095812a3a3a011c0231c2d0e2622984b4870f0dfc2c3438590e61b2210bc027145d00960128216870701bcb134381804e289a1bdc7bd033d0dce3de82de86e31e14705436f88161b321b2c78327850d7e63081e48227044c07840a7814e07921aad65505bd0d0e62281e4867b11849744337a02607b2198c61f003d0ca60ef83790cfa27f4227432187824292002c00522590c76002938c8633001455242ef800a2a02169c00515190b3e0028ecc80f7001403d4051800a0142039c00500e50afe0029192856f00143a742b1800a505a155c0052db10a9e00291fa85070014646427f800a596a12bc0052b71093e002917284870014a4c423d800a4e62116c0052251089e0028a66843300146a34209800a17ea0fec005071507be002838c83db001457041e5800a286a0f1c0050bfd07560028b8a839700141c441c9800a2c4a0dfc005101906f60028b968363001459e419f800a2d7a0ccc005169d065e0028afa82eb00145624147800a1bda0a1c005170504ae0028b788223001437c4103800a1bc2066c0050de9024e1b08dba81170014016880c80ff4fac4d3883e80eb1f5c72d89c3137a077c0eb8f011a0e312c64e85a90b9644bc6888069934e28b2016c77d00ea200c0348093005a022c0028007003e1bec0818a1b172e2de45c18b5f150203345a78ae1028e1a040a68e13043231343bf881b27e221e448d885d067e4f34055807f1262314c4b98ca512b630bc088407f800a2d3c5408dff0b4e036c23a8e35233a01fa081c007003e1ef44d689b3135626d465c8c5311be322c5f98ca512c233e40958b7b16c232245c28b5102062b8c250802f0c9a406c8b0911906ee12b409d412b8f7a26b465c8cf9136a258463f8c530df604ac0a18b59169218ec1b8412b82562d1a0a1cc8307b20f6c3de89ad197233e463f8c8f0fa6237c39786810efe4ca443c917901e7181430581b12561022e2ca808a819b001438c851d0a02006c5cb80e501be22c404490f7138e39e2045c005005a024c034880300ea1df4003801f0286022c0798b9716f22b8457d87a1019a2c4c9e687170846092ca7140f3800e007c37d87bd135a26d465c88df01d2258467c838f279a02ac0798b7b16c232247d986790d021814303869f03ba05d2079c9ad18fe1f4c3eb8d132afa2bbcb8b80f2811701d44018093005a01a43be808a828b5b140c8408b800a001c00f81430b4a022c5cb8b7916be2a0457080050d02286c0a2813f0bc624fa0a2c147189a05343bf8879028a12b4017893f1a0e31fc46f895d191e181c65a815c828b206c4828067103a08b4553847f028a) (ReplayFast.packedGroup 6 0x7540e082df000a0bd40cb838f00f6075434181e51d6e066c4e889d51a0e25840d382df000a050c0a982df06fe047c44241db83ca067c6869161095a297a08fc0f90232047a0e0c2f5032e0e3c03d82df0d0607940cd81c113a227546838961034e054c1bf811b011e067c122968883833fa40d3c11b05dd066e31f8fe901fa273a08fd0fd033d00060cc8001047d02861ba81ec80fb07540a180050d5656b2000c6930562075407f82df0e521c9c391863f023e066c0d3840b0fe627544b0807d1c6a0aec00882df0c7e102c3f989cf11be06644eb882f13a20cfc0ea868302ea00040e08e9f07ce25a47a282a904b100060ba833f033207540f2800080fb0b7c31f840b0fe6273c46f89d7105e27544b089d1067e066434181e51c6a05d40ed800183ce065c09c88c70d060004530882310fe028403e41e787ce0c2a0edc17503320b7c34681c11d3e0f9c4b48ca126b107060e4863f2046065a050c0a1111501f603e860d034a222a0d3c19b01fe0b7c0d381d50c7e1fac4e788df0a1218120d3c19b034d06ae0ee81d714b1069e07f82df0c7e075439481e519a229520d0c3e712d1066e07f81d50e52066c37f82df0ede1db431f81e50c12237c4ad8a548337075437f80ff05be1a4c158811f067e18fc394872703ca05440cd83fb081a325c4be8197028a22d43bf81dd07aa0604302894d12a2231c4178e0105d9066e16f863f0fde066c4e74145832e04e61b481ec823f03fc16f811f01fe0b7c201838f0c7e075439487270d06079446f8139028a03fc16f819b8c7e383209cc8df0c7e04e20a2c607009a47e209cc76d0ede1bfc304815902aa2962099c8df2301047e4e78dce81ff1a4c07888030561013619f8301009903f646f8d0901f901ae05c94d30172527c05c952700d652bc4018b8d006a03fc5a88043017218ec01a8b2b171a1ca43938a1f0f7a3afc4d6847501f903fe021830b0a0603b41598207283e0514a8b85f51f0903f646f88e30c0e0c044d4408d86fe26b44d58c53194a16a42e580c701f25774b1f834c80d702e43de89ad197233e40358803158d01ae3de89b512c226ac65289b317e626b40218f3f005e03f403587270e5252bc31d81db0efe0c8c25784ad235627643b5884503ea4f82035c803171900ee03b80f100d602fc0218b89142e2d7400e8b8116ee1c9c39487bd011a26b44d989ab06fe237c5f98ca5005e3cfc25680f9069a0d2c11484232ac22c9c37f848700750236561801d1c0a03c2035c0bf011a01dc021806b057610a416d80811452549c07880ff0eca0b7416c949d06a24d641a980f91712285c5618b8116ee2c9c56f81df0f8653d439489ad136a26dc4c08cb1105e04cc129844d089e10041c983c514921c3a07fc2db08521ffc07f8fcd06a103fe120920080d7023405f807701fe1c8c00b806b0f3e153409c8591169a03c43de89ad136a26dc65c8c5312c220bc67c91e7099a2ddc0ce811f1bea2e2456187270cfe381c0c8c0d5012d04e63fc8d6080d703c40d387ff125a01ac08c8591024a2d343de89ad18a63f02035c1a70e46005c035411f86f22b0a065c7e32f2501ae3ff892d0a9a525c1fd80f12a4e170c391832f0206012c065880b0b2212e45a687bd0cca26d44db85772652258441785790b064e448b392ed02723afc703817d00d6578c058822503d2085a065cb3b179626dc41789b512c232c44058b2715be2b0c02280ca802f164402181910f2617543fc92f72b0e047c1a5963f04961d0c00d82030e3e106c03681e7002e066a0c8c1a70ffe525c496924f24021c64512827b0a2a01c4af1916681ff0204046c0bf00ee00b440180b905621644401802d006a0644496808d1ac21e2c93a80fe8323010c4018b51170a2dec01680351656287c5c695270a9a02644d989ab136a4ca475f8bf3090e25841818ae329e6120a046c1a7125a00443ff811f0119053e9fa834a81cf1e5c0678565069d02fe12a86b7065e01dc02187e701ce02fc1fd892d085210ac211854d0f2e200c0a484931712285c5ae801d164e053c5bb868315be1ef49948377135626dc181830105963294417829b25ca3cfc2408446829f519c6bf8adf16762d341bb87c31d8e26d475f89612129052640180f0817f039c40180f1017e01dc0d080e704aa1c8c0a4814f048a0d248ba891727a61f9474f831b290608120a7c0e700ee02fc2cb81498342010c79c8803169a1ef44da8961135632944d68c530b52031c51d837f16ba0b8456140bf80ee06840738d7f100602fc1bf95872c720d2c6d4949b28ce3f24104814f018e03c43de89ad18a6163a05fc0e700ee1c8c0d08d7f00863ce40a48d15091a11b4232800b017e0c9c1a9819102ea0664177893483231f044d68c530b4e2adc74b8b428293039c40181490ffe18e40788e051585052603b872301ce06840218d7f1e72052440186cb06920d441a980f901e21f044d58ca503562cec0c88ade83573cfc55c4191936a32c46d941499afe1ab42328d3f01861f949cd834a81cf095401a80770086039c49687f9035605240e082b12af602e45bd8371171a2cac50f980b16c22cfc39487271dae064494d87bd0c76127c1818301135a211446f91810efd07061bf842b0ff210a449680431a76519c79c87dd068e090c05f84bf019e02020a4c7f9085610a449683fb006a)) (q (ReplayFast.packedGroup 6 0x6060f7834a809b010c034817503be06641208e3501ae256c4b2819711be20bc303860503da05441ba8df5009a00d42118c96822b010c0348175000204ac391819f05de04540cc81e3048238d406b83cd12ba07247808d07017e169c2e3804b028611b424e84a7036203c437584fa822b05d40cf82ef01be091c6bf819705e607242cb9465003607fc0f7834081bf010c0ef81bd079a396c0e483c7006a0cfa034c001025607540f2872300d206640c08297008616441778115037a00d4396833f01be0c0c18083c7049a0b1a08ac2470086108c2cb946504f207fc10087e506a20ef41f5811504e50a5e0348199053a164414b429d80d20664000812b0e4610440064297833e0604034819905be08b4000812b03aa06c4831818b0285091e19f82f51afe065a0c5c00d0dba31b20c0c0690332000409581d50e46072417982fd05fe065c6bf81bd01e21cb43958411037e06c40de81e5008616440cf82ef029a206c163881d03020392034c001068e06f40c582df00d204ac0ea834f048e0a3c14e82a1052e03c41b583091262312c10487ee861303c439185a708da3aac2d3846d0b521c8c0a18c7d13ae20bc9c883530612065ca39979307ce0e1c03d436b85be1edc0ea83fb0506102c206907f023235841a981ed06a2065c114855905ee0be48ca8143000a0dac44b825a86d7312c4b9897f27da32bc387845900a10d3e29a85370b4e314c4ad82090ced09c613294610769091e16f812904e2058c0f2873700ba261c4c6898f131623fc0ee82471256236c4e889d513ae3c044b0882f0b52169c8b087ab0312192c324846f0892112c421803305d20df20b1c2df03ca0bd417c816300ba274478082e484e30b7c0f283fb08060a0c205840d1ac2065c17c82f70f6e1cdc02e898705ca228c422897d107e24c4138850712fe1c3a1a3c18b06431f440df418b80d2000409582cb0642065c0c5800105960c840cb804303ca07543e8806902561c8c1c7803503920bf417f80f30b4e11b426040f38e5a24c478088bd1386232c54282c710f203ca190c7d10f6e5edc16ec2f3067e00d40e442cb829206f20c5c07b01ef0dfc07b4069831606f4034821b82920b7a034c1290316086c0cb8001037a0bbc0cf812b0e4601a44e88cf11fd21fac0e4833f01e200142d78e9f0dba3a2a034c2ef033e04a468385cb016a0b2c4fa89591dea01a2165cd070b8e154478085a7178649e41c6421b800206f4177819f02561c8c18382f5067e086c49280f110060b7c15882cb05ba27447808d070b8e15445e1858085bb03c40cf93eb19ae1fac4d383fb000a1ff436e90b3099a0e8cb5e42cb85e60be440182df00d20bbc33b4069833e25744ac8d071896327432c8068856314d429b907713e9086e17982ef033e4c5417c82f7037a00040ea81e5108a086c1e9829d01e20ac440182de85630a6c47882b1081a075c22542b190c6042c4be97668537312c64e807e84370be417b82ef033e079410d804305be017429a84731a0227d202ec05d131e1cda10dc2c70c0a25347808d0724f2169a0c5c2ef033e07540f287d10e5a1cac0a68a8500ba208c40d892f10be086c19f818b05e60f5c0e48075006a0b7a0c5c14d025207940cb818b03920bfc01980db0b523414629849f0952256cb6e418b84360cfc3e881d5006a0dfc16f818b1ad21db403f421b8f6e0bd49f84069833e0bbc03485ca831727444e78f0118fe5d1c2d487d7061a065a0c0cddd22bd047e36e82dc81ff18fc9a087ea8003060408f800103aa03fc16f869305621ca4393829b04360bdc17c816313a23c042d4830d061e0c2406c82172415058e18381e50fda4fac65187ef048e0aec3b781ab0c7e1dfc43d825301b20f540b1818b11e5086e39181d50e4e1ca434982b101fe000408f81810536169419f82df032e3a7c165821b2512578c6f79289018e0dfc0e48eef13a2335c9e782d98236067a15dc7ed0ede0b6210dc33f032e0f9c2d2869305760bb40c9821b044a01bc21983e28437064c139821b06370f2403842cb823e0cfc34982b103aa1c9c39480ff0002060414d82cb05bd0bb61dd82d700610b76774814285b34fac651884285970f9c16597931262312c0d387ee859718fcbe887ee85770244018825885370cfc16f869303aa0fec141829b0576065c1f3837f037306e49ac42bb83ca0bdc17c840d08160aec0d5883f10761dfc43f82e501b20f546298f01109e256c0b1863f22c10aee3b686490fd627444e78f0113020b94416877f11562114138850718050a6e1fd85a5067e1a4c0ba8255032e0be4010c40d0816496c010863f0c9211dc0b1402181ae0dac0ef840d0816496c6b38a730c9224ec01083d510a909561f39359192e5e7cb47832a835f1d0c5d34181823e00040ea80ff04aa1a0c8e982df0c7e1ca4393868303ca16a4445894d0c0e0604411887f111625344e886050c0e1bfc057815d035e1fd212ac1d501fe0b7c39487270d06079408d819f05de222c4ae89d124ca458431b87ea84a7065c0f287ed1946091c3b781ab0efe0514b0a4247a7d625f43f6411f81fe0b7c123811e849709bc028424785de082631f811a823f0754393872901fe047c341820884870ee41d7801084834b7c71a4209911e0b7a0fac1ed24ae41bc0d841c18392104c1c783211fb9066e54a89d0823f) (q (ReplayFast.packedGroup 6 0x18921a4c40317dd06e60dc862b01da0d3c05097bf06ba079c1a4880306d60ddc56a8acf0c8a5bb21b5c37715c90d3e2458ba886930d740dc8d7f01da0d4c51d81112186140c03793db2d1e0284103806d06920034496834f1766493a1a7c3072a4e00ec6ec9064837302841ae800b0616202a050c35d1afe0d4c0dc80f90142140c18582b3069b4f6c1a641b9829206e403443478fca0cf6077832d996e00320dcc2df06a608fc5f783fb08060cfc1f381b8814302840ba4321860e0d545be868305be1efc4d688e305f232e43ce89b512c226ac652859703d22f3c5118ae51862084c393869f230a49e48b08a5e86373804572431794aa0c26320884285a3101431a42cb86da26dc4178a6109d903f620187f501fa273c135981284bf08cc6e094f304be096c26982eb04110ac610c871a803f05ac1528ff3003d07160e28330854b0eb438c42a188321dcc11c875e84931e3c1244297852e1c6214ec719074a0a5e1d5807084e31fac6f88676849b35543de424987621c62123cb15006a2caa120d461076d07ee0e1835083231b7406797c7067a1ed20b1c6dd0f0e033c91080a32b3a12fca5140fd88061fd44e788df072203f2092c37f2ba5047e22f8908822b047c0f6404588da3aaa000c00101e1008608c9201024a605c5e6400183aa04540a18689008a0b7c0218021000204ac39180df100606f40b1819f05de22fc45689bd115e22c464787d70646181c19f83bf036205441768bc482c7164406f414d8c0a467433c411783fa0c9a06fc04505be037c40181bc81bf011416f80430332075408a81430d12008400081e50fa21cac0b1819f05de5dfc18b80df029a045c27182a482c71c8c0008021008a0b7c08a81d502c6065c0cc81430d1204ac0c886eb048e07b40d88639048207240fd88bf2efe256484a4191832e0754395872d0fa2011416f8043033204540108001025607943918249006a0cfc64789c3138e3c044b08241049a05d40ef8e350b5219fc31e8190849b0dfcbd5838684931cb40a1868903ca22b44719247116223441ed8a85039207940f6835d0466186c2a28407107e29249fb42478286075437581ed036209040e4835d046644fc30d4241833207b42e187d100860cbc01a833f191e270c4e389c91e0221c44b0882f0b4e12842369473070e05d44a58edb0aa638d20b1c1d52f8a050a08ac0010256011416f872302c603c436e90b306ca1e0c35680cf045a159408a422d87ea1562104c1ab0cfd058e000812b008a0b7c3918307017e03c4073c6dd21660d943c186ad043e092406780e705a21ed408ac4e12101038610f808e808b000408a812b01c21c8c0cd86dd0d5a11b40cb90b3043e01140cc802103aa169c498920105de058a0d7c3e71d3e0bb474581930865066e3f3800c822b00040ea8021008a04541048115035e27444e7888b11be1c0c0cd41af8fd61bf437f88ad1162066e302811a822b06640f2819f05de0ac40b1893112b2169c08a87010cee445c3f589a70ffa133c37e8f1e82c7312c45f86fd0fd504869008dd30bc23d6208ac1e5033e0bbc54e40f385de4162070c1d50042050c344888b13a23dac0d38f68809b12243564045800207540268143000a01144e88e290d1204ac3f38723001a10440d88591198a067a026c04d037a000409587e70e4603840068a8b0dba518435685b50fc9038619f8d7f032e0f0420180eb0fce00348ca86dd040e16440cf8c6d19ae066c0e440d5836207940cf915f211226a2069c52b04e242ea034c591033d01363f38320808b08b47b44021800204ac0228021009a35fc0df405d877e0f5c3f281bc808b0754034817503be013416f8021009e0cfc022819705e6072417c82f703da000409581e501c2034c06a814301e60f4c1ea805c81e70dd40ef8dbd0242102c079895911e219e46fa88e911fe1cda079cc4b12e61ff42528a7a81a7065c1ba81df03ca09fc1968d130caa270c4de89c9081a21c4625882f197a1ff422780d3108503860ba81df05be0354002918529290356075818a808b1c8c29585350a621cac0de94610fca0f6431f867b233a1812010c06902ea07b41ba804d03be00040ea8199008a065c02780d701aa008429a85371991035615082a319da37d2010c2df1de60be40108162808b01340068001025601a40cc81750e46011410f80d50dba1ab4236893524020bba06ac069033205d40f68375009a0b7c0ef800103aa07940a180d51b7a31f415189d1139e27544eb8f0118fe25844178d29089a0ba4070962900b903864e58e3481ab013416f8005000204ac02282210e460fec201833f037e3a7c64b8151032603fc18d4045800204ac034819902ea07b41ba804d05be077c0ea81e50e4642cc0a181150dd606c402280e101e606f486c80d481c336f463e83bf01c104560a1819905be079439186b508da03540de80f31c4a31f2079c2df07f6100c14181af067d0356396872b0b4e24c46298f011896256c4e190d713a631f2026c001009a0724179819700f60bfc17e82fb00d20454021812b03aa07f40f181bd0b221cac396817503be07940cc80f32e8e16a451c895b01aa152c3d541e39afe0f9c093c327064a5e7c176404d8086013431e864100d2075416587d1006a049c19f83030602323c1ff839900a226f428588bd0c15013608a85910099) (ReplayFast.packedGroup 6 0x13346bf852b07ce0efc03e80a10f8226b44d589b5136e061c46f8c4b194a2584417817304161bec09a8b2d16c60ffc972814b03be3d0c367867c8417312c2c8820b16fa2cb45c7800d0d0633540a588bf0a020e64306420ba6be0b3c1a487650fd21b943a8832883e7100cb2b8c9e837357dc64f404b8b22012c00a800b0a560f9c1df807d0142165c0f4823f0f8206e437d89ab194a312c4d688df030e05cc0f98135a6be100c09a855f1f222c720dcc9ab194a312c0f4818702e606e40f9cb2d16822d8c1ff863b005e3cfc8af84a3070906e61fd935f059e100c3f48f591cfe2c720c3c9ab136e312c4178dc902e72ae4559900b159104d6206840b0806210c58e88fd129d012e00a83e7077e01f4025804310061644b9196f12aea26ac652813507fa07ca088d623164d012e050807d002a0f9c2c887c11356312c6528111047d005648b81b901da35fc00a804b10060cac10385f500fa02843f285c10e4611b40c38b76809706e402580ed1afe0cacb47830b00fa02841a3817307b23d14316862b0fbe00341058b350f8a26ac6258bbb18e643920dcc91703710816561801d1c0907ce55992cf1639079e0b285d5220d06e6025807d0fca5aac8b487230e8e1cec077817303720cac2ca82072d1e3e7c0f38b812d5e2dda0f3c0430f1a079a0dcc1b9009505ce0b9804a830f310c351404b802a0cb44018d7f0096245c07683390fca10e43ae404b922e0cb46bf8803030e012c1958207060e00ec03e80a10fca10e47cf875d27b6151c2e08bcf03e6549c6ec8b7683e71f144d58ca50086089c3fc93f51eb1061e08b804b922e164419687e50e4635fc401801500fa02840c381f3040a549c3e289ad1972012c0818b770d3611b42d99222840b165c00d824506820c7c10282ad0516386ca404187809601f41968d7f10060054050803d056a16cc0c3875d093a150c7e541878862061a196c91706590d1e1fd935913050cb6196801512d2081c0768d7f2d1e17d4185807d0142170411f846d068e307c6b6432d922e01f4bdf832c868f2e3ca8b8b7c865b0054196823f001a35fc03e80a10fca2eb47ea87230f5e1d4c195820727b60d1c23686d32a4e1efc10d8dd91356052c9398c84868f012c27c8bcf230a1274763432d8b22005403e80a1068e0f642df85bd009600341be834f0f8226ac4da8c4b194a2584167832d0dca0d6c7c8434f80fa0d1c1ec837d01421f144d689ab136a237c6258961069e0cb21becac915ca052c6e8434f98e6193c952432d829642b2167cc9f2cb231ca13ec32d1d3d082e7d1827d07060964346801908360df200ac917002905a62138018829718ec31f8b628223260c6398393162e4b3c5b140158416010c0a591690fca1cec03e80a12f7e1f144d58ca50b2e2f3c0b481ff022200540d0420b829605ce3f2873b0019052e0b9814b00fa02844018d7f0f8a26ac6528043179e0b3c0d0d52b005d052e2c8814a8337591c593414b829605cc3f28723100635fc03e80a10f8a26cc5f9819b01da165ca3a896902224f6c1038c9b069d066e3e289ab1776082a0a5c59102e61f9439188031afe01f405087c513662fcc0a581a10336081c1a7d5271bb2592a0a5c7c5136a32c4391814b018e11045c486831bb2081c01e433d8c7e327a0b9c7e51afe05cc185833d02950d265ae864f17b1082e1058b2682e735fc03e87e50e460d245be8b8f0d0637641038172869316446bf87e5001a32dc3d6872300fa165ca37820703fe326ca938dd91fc1086e5be8bfb170d05ce006946f196d01f6050807d02e60efc1f3821a867303b41a7421b8292086a159c38b002d086e19f82df080616440cf82ef19ae27444eb8d07105e372c0ba850306fe165c2e581ff1051079e3908dd7083505ce0a48172802f28a400b417382e6003439d867482e7245c03e81730a06079c1bf830b1afe1644159819f043603c2167c11118d9086e19f807d10060b7c11f834901f20d320b9c17301e107ce6a7920908463dfc16a8fa082e705d4050880305be07cc6bf880305be05d40ef807d0fca1d4c65b875101de0cac112968f003616440cf82ef04360cfc5d687af02e5086e74e8fe882e7265c1dd935902d60fec20e817317d62a3a0f9c3bf07ce0cfc6e588f11896373c11f41b9ad5603bc08b407d80fa03c20a5c2cf08ca465a03ec07d0df6072405088030e760b7c14181b901da07cc1ec8f450c5a1f8c9e7863f03da27444e788d311be052c19f82a70ef65064154803c829709f41c18c7b02a2052c31241f381da072474f91670fca164403d833f069e0efc0cf82ef247216744e889cf13aa275c08388d31a0e23044b0882f06723d6c1d08449088e07cc0ee829101aa30820dcc80305be05d40e490a100d101f603e821a833716440768803034210e49ed81111936089203ec19b039210246bf82bf00fa0f647a293cf0c7e273c46f8591033e42849b581750c0e01ec0768151070501f60e48591033e33c44e8896b214205d407680011afe04ac0dc8cb70f5a1f8403e85f512d21704103965080fb067c09581b100fa165c00a81ff28dd06e60ea81c90b22067c67889cf1182274468388d3214205d407682ef081207940508e9f22ce1f9403d833f0a560d3c1df927f03623d6c1d0915f03e609ac4d4823e814302840dc880a87274c0c564437d9e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x26d44b089ab194a312c4d68cbb02962e1c5078b7f166e2d649f5935f0eda422405d915f134e2a8c42083d3010e0c441039464810f0bdc2ba405d8036003400a874b0096404c11f805d08222baa02ecaf50f8a26ac652896280970054809801b01d600345459195040e012c026823f28e21b748098b2d0c7e1f044d58c4b0fd61d9436986d1209608b2026c01b0dba1d2c0269195151603ac00a818b28c21f947a28279055e0aa490096bd04b23d2c34680868097006c006874b1d562a2c00a901315fe012c57484031191012e00d80eb002a062ca3087e50c5a16ec2df80fb039604da00dc04b100603c4025801b00ba00b45bb40ddaa4e4a6a00dc04b00ba0054809801b00ee1f044d68cbb005a167c593405d8b220172031c3c10f8226b44d589b509ee0b2c65d88c102ae424c5dd8961057a0c4c6c680ad081d017600d80152026012c03b80430b4a017403140a1808600bc79f849d01f2605c09a40638f8226b465d8c3b136a25844d58ca516ae2c845ba863b01760bd46be83c12e02424c18981f1225e211442c8e3501b901760258803002a404c00d804b00ee1f044d58b2730222e2200dc04b100603c4050805d0b2e1644025801520262f3c3e089ad11be04e403182850036200c00a84230ace4824ab785d50f2651845e981c30996122c9a8834b1cbe07bc081904e80c700542cb80a100962f3c80987c1135a237c09c827900c604c20c3cb8116223cfc08482f30a8904e614280430f1a506460683eb0a0241a40a8863b0c19028602581490b22005480987c1135632945e7804b0086200c2cb8f3f105626d44b089ad00ba13341c78077014204e20bfc04308460d441018f7f077a0fac1f98272827300bc31d8b7717122e0405d84ad23560be43ac40a1a0261f044d58ca5008600bc24e8f3f01f20d6409a807716ee2e240508b10826b09142bd405d8096200c078805d0096200c00a9013179e1efc4d58ca5008600bc24e952b0f1a08f202ec04b100603c402e804b10060054809812f825e2f3a02ec04b100603c4025880316ee0054809804b10061efc4da8961135632945dd89ad19722f3c2c8859700ee07a4021801d1e7e02ec07c805d08463d62097c7bf135632940d080428177077469840a185e63e6a02ec35f16762e24588915f21121e7417992e7025d012e050804b002a56a2025c0a10096133400a8171230a0172050c04b099a00542d2823f0b22165c8c281e904f2028457f82df14460d545be800d16c631c44d689ab136a26dc65d8ca512c220bc0178135171e1cec3f293cd077e1d943bd8f3d06360c645c381a3225e06ec44f40a1a30a165c11f804b099a005402e8197025602eca888285001a273c39d80a111be4d4492781c90a02547430681512add02ee00a804b099a461402e812b032e00040ea813902863da44e8896b017504e600a804b099a461402e8197047e0afc81181c90b2e09e400d824501e20dc437283f90da63354a308bac80bb08fc2cb81e920262f3c3e089ad1356237c6258ca5193a269c3f586591f22172c421884100ba20ac40c890d016a12cc35c88e2826b0b7c01788df16fa288c34191ff11c60be409a8b870c9a12b440c8845124e240433b86710b021c9c10d413594461adc44a40cd8fde0fec32d40bb993207b2050c73b20460864128407da62e03e4085834b025207ba02ec4590c09012e00a823f009602ec0b8823f0b2e404c5e787c1026a26ac6258ca526be31cc7c887652cd612742538dd52ae1012e2c891850b2e00540258aff05be00345a08b6318e226ac03e8ca5050a1cec6ac868a8097005402581970272012c0958591033e00540cb81b10b2e09e40f49185047e0284078805d13a2341c7c88d59093a050c63687a91ba901762c8819f047e165c9af931b2a220fec000800518da3d643d680f903da017498b8213241a24fa050c1e50506072466b8bef151e0bcc08389d113aa275c24f88c712c220bc40e8d952112298440d404b8b22165c8c2823f002a404c3e089ab1896544463983fb179e329498b80f910563e4424e935f0eca26d44b0804b01423d541a88dd51efe1f8406697c704e1012e80987c1135632746258ca50cb2269c4218c7326be26d44b089ad1972012c6c1817f2a2a0a7c3418e8482e7312c6e74171809e0cfa0a7c9a70fd61e743b681ab0cf104d6809863f1845048e164831881772bfc16f8355165a2df463883c1135a08ec4ce401f803e05c479e40a1847e165c5e78af900fa4c6c327931707f60a040e9407d86422e3a025c0f526750056050807d002a0fb46bf804b026a02ec281837f069a03e45e787c51356329409140bb814200541df807d001635fc09a880307ce0444bdf8b5d0f8a26dc4178449088e26ac65280431e7e07740eb8b2716ee1f144d58ca5177626b4460852b10562c4417d932901760e8209ac015001618ac03e804b2f7e0ce407683e7077e028409a837f0f8226ac4db8c4b194a20bc11f814f18e611245b181d11e7e03e4bec414f87f6052c0a78b631fd22c7209ac015001601f4bdf8d7f0a560f9c1df80a1130608fc3e08133935a26ac4db88c118962eec652882f18e6111c5118b7d162e2cb45b182fb09ee0e840a58133265202ee14880ba809716440258803033a028403e804b0086200c3e289b512c234c45ae404b847e0054005804b0b22) (ReplayFast.packedGroup 6 0x26d44b089ad18a62f94b6e407d9356312c70489a70fd61db441d88691ed21a0c6888fe90fde0fec3b289b512c232944d68cb9002a27fc5a48b1b160a0334576807d03422cbc844814e80fb2bb45828b431c9e01f206ac0d50f79047642293930b5503560bf816b1356312c06a8b751ed22dca087c36311ce112206ac1390b8626ac625816b02fe0054a9381cb03a2327c08e8b7f2fba284c4da896122c23fa44d98bf3136e26b419787ef27d633f406a883b1082404c57b887f10d2074c8ff8161021e21d44238215103a080e23a938e827326ac625816b02fe0054a9381cb03a2327c08e8b7f2fba26d44b08ca5135a314c1978b5b2ef61f346ac901b027107c6473869882734fac47187fd016a19f40ef8a2c823b26d44b091611356312c4d68cb9065e3da43f787eb27d6283c1fd897d023a012c09c8af4823b312c3f5876d1ed2283c9f589a722c232946298cb916b20474b5141d18f7a5a744d541cb969659d45a4417f82fe1ef20c0d0c3011d05fe0b581cb02fe2dd40e880151356312c7f487ef0fd6269c9f58b2107f61db4066811b15e6404c4d589b512c2458465289ad19760cbc5058b57030243f40948a2d00060c5456c820f10e90746a8a8bc1161505fe3de816b0396074408d816b13561adc0bf8b5b18961fac4d393eb193a01320bfc9ad18a631dc4da896122c226ac6258fe9194a32e400a87ef0fd6269c9f583fb0eda25f441d886902fe404c0c08683065e04a40f8813915dd07c687e929b016a042a0c0c9ab194a03e40e98ab881f343f407c818082ff1a0c63b80cd159e2c7480d817f0efe07be108869c83a3046c0e841d3a49a26d20e8c7bd1356312c8f589b512c245844d68c5318ee26ac6528c4b19721a0c3f589a71a224fac76f876d21fa0476471901b016a05fc5168d6303be04720e5c16b002a2d2c08d87bd002a2d0c5a38e3d160a26b44d589b51972312c65289611fd21fac9328cd716360fec0668aed0eda27fc35b879d0cee171c56995351092545c02c84cf071103361f380cc82d718fc08d816a827336e409c416b8c8a2d6c8678645140600545a18b570c9619240b59013202e1f044d689ab18a632ec4c08c4b05ca072c75b87ed2cae0fec2058841107e034c3bf820d0e52021c23a81408397404c3e089b7105e26d44b089ad18a632e43228a030c9619243b787e912fa072a0b5c0150c8a2d0c5ab816b2cae074475b89d119560dea0e8c645288e192c4be86490ede100c3228a0303a105ae3228b57288e1f040e989ab18961fb41fd8c9702d60f8c13e41d38c92192c3b7897d0fd219145018015168607463e089ad136a26dc65c8c5312c220bc0e5c9251b72070c3bf820903561604224847b17b5070e3948d970d3906ee0cc819f24b60d5c518847b0051068625e85a2833b1d0438d8719139a56ec8ae418b8c0e176c0f0418786be27ba0bfc6450e520a6c3bf40fd83aa1a2400081e501f9050665c8c5311c6411c35041238b6208bc166812282731e743bf4137a50626c209ace3f165904c625e86da822311348588448820715442a98ec681f72ecc02b806f22cd03ae1e58eb681ab00541fd804b1b0503369ac82552d1e427202ec3e7013e0174900828518f502861b08f30813f0f9c3cd405d9c76480434682852479015e5d98296809b015c3ba404b9ac2095200dc221242900560258149003600547dc800c802b005402581710b22012c16f805d047e18fc00d800d009a050c3a081b1002a067c2538323151e341c1fd89d1019a54447d183eb04463fea02ec59100b9018e20183c105ea0c44a4688c305c6312c94787b480bb012c16f805d067e100c00a819707820bd40ea819f05de335c4e889cf13aa341c460896104ae0e84135826f01aa08fa02ec04b05be06c4006804d0096050c002859103aa1a240cf95ad13a238a4662404b802a012c03b90130036017404f848f1006018c8ae82070f7e26b465d8d7d164d027e02e8015009601dc809801b00c6027c2c887bf135a32ec4d58ca5005a010c0508d7d040e051c4ee40a19bc22c8a04fc01b00c61d0402585910f1a1c6c0bb91cf141a2e941cf4063802a012c02e806300ee200c5c08b27289a2e22031c05d002a012c03b90130b4a165c5e78c71135632940508f2b0f8226b465d8c3b0086200c0888b11164e018c5c4405d802a012c03b90130036017424780eb02061d0494080fb22ba293c2ea87f9040e58fc09785b702ca17d404f83bf028104bea7d83508207006c025880300ba03ac00a80770086404c3e089ab177632942cb8bcf03d23cfc01780f9105605fc0c340fb8e82094202ec04b002a404c02e8803025d0176025801500ee404c00d805d0b22165c5e79465074609e463882070d521f944d585b7077e329450a80a1013d0176025801b1006005403b9013190e05f42cb8bcf03d231c44d58ca501422cec1af8c71136a25844d58ca5177626b465d80430c7642248af8adf16220bcc9738e988097006c006874b082201740258015047e56a400a901318d2312c6528dcf1646258c58c405d803600343a58411047e0174006804b002a404c00d85910e96052c3e089ab1896329407d813102061d2c3f780cd2a220fec1f483eb2d7a3fea098c0fb0f8226ac625814b12662e1a07dc7c113563294625814b01f6543c7b5810396820c8c5b140fb8f82)) (q (ReplayFast.packedGroup 6 0x26cc5f98a2316c605042e58ec7021207a40474141970e2c5c572823320421714aed413b821e2c5c5d089ab1776439400680470e963a7c1f883c900e2088486c8568821f2c5c5d089ad18a6042e006804701f31d2c079cbfd1d5502de05b80f320261f044d58c4b2bf2192c32489b7105e26cc5f98c8b135a32ec629818700a603342e180f915ce2c3417287672756210441b8acd14f6407443a804987a62a4c10782eb05f2098c4ed84a5009103e63e089b7105e26ac5dd8c4b135a32ec62984091172361c3f68af50ede0bcc9648a611b2a213443781eb1c6503ce05b92f31356312cafc92f3016e19240238053001a1d2c34987d1135a26040798b0d0ece31f468f83fb06de0d1c74f80d3131a09941f883c90e1601c4147873681e710246c387ed05761dbc50789ad11720d844db882f136a2584629864b0c92055c471881905f61ecc74f83f10792381c2d3847300e211bc091828f154503360e882932a3e0d846318d86816f014c023800d0e9601f6755846d06ba26ba029c053002a2d4c023807d231202143f580ad90b62742042c645224501f600a8b53001a465436e80e120261f044d58ca50236023c5a18dd30c8a2ed2029c01516a62c141b087c11356312c6789122808f014c00a8199008e0b7c0ea812b057e003406f807d0c7e07540f28143000a3dac82c8f3501fe27444e789d505e202dc780898112c2406c2d383052fde128433b8475012e07e4134805080fb00540cc812b010a0cbc16f863f03ca003435b807d032e07d40cf83570b8e04fc05689d1139e3c0490388df17ca2252056c63f27d61fac4d3876d037501f600a819905be18fc095830700fa27444e789d505e23c0444588df12c2406c5f285a90c0a38d40b5408585be18fc0f2828303921fbc13389d1139e2754780844511be25842d4887d0c0e1284242404780a60b7c0428005028604ac15f81d5001a005406f8199023607940cf82ef01e6011cad69109016a27444e78f011a0e260480d85c72fde1c2425681f90a1902160878053057e0754006801501be046c35b82df025600540cc819f010a065c0669023027624fc4e7865921fa1fac3f789a70eda0fec41d814501f221a40f68129021628c40568c5a82774c5465c88e302820be4475869c810b067c16f812b002a0664006807d13a2273c4b58d07111626042e3849d027602140d886e51ba6023a09dc49d05be00540cc90fd016a1adc0f2800d039201ec17e83e7010a06c454386e50e1a1c24132876526b20964a7c86d8821f014c0d340cd832e0b7c14181c9063a0bcc47188bf11e6273c49888c31b2a406c129407d9a2207247f487ef067e0fec066405380fa0dcc00a807d16a62df45c78683135a26d44db8cb918a6237c4b0882f00a62f9480d88e30b4e16a423a810f15fe028e17280a2821f02c42508307021e458471a860502c219da087c307029618f4087413582762b92087c0b116fa0dac087812383ba06243d5844f08922494160883e821f288c08781df01b648047408858821f1a0c33f80970e52363c34e4053936a25844d6801500fa2d4c5be8b8f024645840298aff014732e43ce8c530d0647fc09a405380fa0dac03e8123171e028c08d89ad002a2d4c5be8b87136a25848b089ab0d06288c5b188e31cf602d40bf8b2d00a6121c0eb810f0f2905fe5c3801516a63b1c2568e7b016a26ac65287cd135a32e45be8db9060e26d44b09161136e20bc4d98bf31916288c3e8838f15ca5b540f8813a81470034091801500fa046c4d68cb916a62e3c5be89b512c245843418a2316c6238c73d80b501462cb41808ae503021e52051cb7d0d0626b447180b516a6288c0518b1702ae0ccc0bf413591c60be410b85ab061e545a091c07d171e04d408d8122821f26dc41789ad1972062a025c3070fa20e3c02583fb021d062e3948d8f1835048e4d68cb9002a2d4c5be8b8718a61a0c5118b630c8e062c0298123202e47fc3ce8a4c824700545a989ab194a2e1c3e687d1060e0dac09140538d06062c4d58ca50f9a26b447189b317e626046298cb906060c040d092a9068a0a5451696d500a50686256889f103a09b43b5891f1b15048e4d68cb916fa2e1c6dc89b7105e26ac65289b317e6314c511812306c64a4c473877f08ce20fa0c5c9ad11c626cc5f989ab087622e40ab8d5c81472d4c5be80cd1bce108420f8b410f0e1b9405141818d061ca40f7413580fa2e3c0068015026a0dac08d8ae5135a314c65c8b5316fa1a0c4718181202e0b948ff82f90f3a084c10b9516830326b465c8b5316fa36e457295af16821b940c58ac906fe06020c5c9ad18a626cc5a98b7d1446062c59683030602220c029418b860e26dc41789ad18a61f441c780cd07f64a4c0c541358236005403e8b5316fa2e3c34189ad162e22e41b089ab194a314c5118b6311c6055c09e8643026a2bfc1f3817f06660b441a385cd147e5a3cb32418b83be2eac753417f935a314c4db882f252632e434181c30f2901f603e87bc82d719dc05881618a12160406d8861125d053e3f587ef1c123fa43b6843d03c219e443d895d12b63c0406ac8df0b521214303407d81aa05ac4d58c4b0fd626b446f8c53002a38247f4807d168e2dd43b6818b0b5101f606a816b002a01f44898b4a80fb26ac62589a70fd626b446f8a510eda249403e83910273) (q (ReplayFast.packedGroup 6 0x258475585a90c0e0e4430284a10286001405788310a12142c344870b103209a4421401b8006003400a80df008e006c19f804f05be0cfc20181d5008a050c002868918fa27444e789d513022584385826f04d6069c78080450286100c0cc888b0606309c08d81da808b03848ca401b8036000c0ea82df001a005406f8199008e1a4c0228143000a046c344819f05de56b44e889cf20c6442478089810e1230542d340458236012200dc00300360cfc027800303aa0b7c00a8199008a274400d807b21960cfc023800d0392275c4178d0711a63c0414181e50e960c1c0f6835d054e08ac6d58eab023611b40cf82ef252637dc083811c8037011c006800303920b7c02289d111a63c0400a81990036065c78481ed046603e40a1401b808e003400181d503920b7c02289d11c52045400d81fd03c5011600181c905be33c416c4003819a000c00680470e96005403e804516a62e3c0698b2d135a26cc4d589b5136e314c46f8bf31962258441785a90b4e12842368eab170e1a248d5970126660c0c180947315ca53cc05b8e050c0a460406d8509051902de57284a114460cbc0a5863b0c7a0e1c42088251592207449781df129611cc3d5404580fa000c00680470e96005405687bd135a26ac6298c4b0b4e011419e40ad963602b46e7407d816e01f4069c36b0f8101f605b807d170e000c00a8b53171e288c066838f135a26cc4da89b718a646ac5f98961105e12840698aff22720bdc07990130c7a0cbc17280d708ce08ba06bc0d7088d03ce46f860501aa142c043887c81af288c31e8ae505d60ba443a40d3935a314c2d480c7136a258425089b7105e26cc5f98b8f11be288c1c7832f07ce5e4c9448ae505da0dfc0a88ac929e6181c3059629149218f4175822f234901f60018015016e2d4c00680470e96465436e8eab035e01f205bc38f0006035c06980f316fe02dc084c63f18e60f84704887b01aa256c4d68ea10cf1035662980d481e731bc31f87eb134e1db4704814f10861f04703887b135a121483340d780060054069918918a9034e001863f019a0034023874b002a465436e8eab035e404c3e089ab189631cc3f583fb0eca48840c840cd80060034023874b002a03340698b53171e2c5c5968ba105f626b48d58c5301e62e1a069c9832605024e5828b1b0c7e024a066c00325e626ac62580cd171e4f3c58740cd808e4bcc4da896113662fcc64589ad11be314c001800d0e961a4c00a80cd14462d4c58b810b06c2055c5c385a71c0e1a248d580c711720bcc57f83e71d3e4a24176819315ca081c0a884330c1614ac285850904be0e02066c00325e626ac62589ad18a60054065810b0c7e57e2065d3cf1609006e3a58e9f07e20f24038822107de4a22001c003171e006c05b811b2c2102de4e88cab298a1f0200dc11b071e006c001801516962e3c509800d008e1d2c5ad80490c8a2dfc05b901315ee1f047639315135a26ac4da84af095a32ec62589612fba32d4421884115ba22940438a9304ea5ab443a40b79d3e0f2470281251581014e0ef88b50221006e0018b8f1b062c3c5d089ab1896335c08d8b5a8007046c00d80030d12014c02380b7170e2c8c09789d1230632ac57a87c109e2202a05bc00d0e96465475580e100fb11b480989ae8037046c00d80030d12011c0068049170e000c344800d008e006c0248a0f16b20cbc34786910f6e014ca8f810f20262bd43e08e7b262a26b44d58cbb1896327493289a7070a21d451683d31da101263a580b72329006e08d80030d12014c00680470e96006c58b8b8706c22514755401b80a60034023874b00fa0332001c11b0092000c197805316c6032c5c3801b165a288c1b58ae50f824a6c4d689b3135626d44db83030602314c4c08bf3194a258441794f30b72191c32181a10b9a28b4b14886f07863c9200dc04900a6000c0658b8716c6288c19780470036404c57f87c1135a26cc4d589b518a632ec5f98ca512c20b943e680d31d8e12b457294f3196a210c420808715261f6cc0789ae81a71f044d58ca50f9a26b462982e513662fcc1c78a230c8e2b94a79822f25360bdc17c816d10ea4aa41e98ea71459006e006874b1d3e0dac1f883c91c0e006c03840cb801a011c3a59195016e038499990132535012608d8003065e014c02381090196404c3e089ab189604bc3e089ad18a631dc4d58ca5189601244d38f690fd64fac5ac96a315ea1db494d8ec7016a28b442182f701ae28fa024c7c1135a314c63b89b7105e26ac62589b317e6322c4c08cbb202e547c3b38c7d27560fec0db80d30c8a2b5432482e5108621043ed8a7b203a20dc02440cb8006011c0298109021e003409789d119561f041bb813b06a6341c780874b01961f94a0a937282771914a23412f83e606e2087c053001a011c3a58e9f07e20f240928071101608849c44109801a1d2c8ca80e1040e404c3e089ad135632ec62580b702121fac7f480730eca3002084d0171afa595a05bceab0dba023c122821d0402374c36981631e9204ba001c053016e2c5c5d089ad18a6043c09d8aff05ca04242e18b87162e2e844d58bbb06c20bcc2a289b317e626b465d8a2302822b948108bbf152638c42038769108221d44338e05000604320a0cb87162e2b948108e31036a158424d4109970e2c5c5d089ab17760d841798545194a) (ReplayFast.packedGroup 6 0x2c8c5df85451a222e844db882f0105007e3bd93c280131cec3ab86eb1f9e0eacadd9167216e00da002c003001a00940958005032e00a4030833f05ea0b7c20180091206050a004c06100c60cfa002c025001a000c0028061067e0cbc09582df010a050c34081a7003e14ac08d84030fde27544b089d1028607940cf888b1a1a343c8848303060212b4004892f0b020ecc33e81df0fde2744683814303ca067c4458d0d0b960c0c1808178803f009416f800d000600140428061067e100c3f789d512c21cec005916707e238d4038817506fe0c9454883ad2c6d0016012812b002a066416f800d00061cec37d8283039200140cb831d05e600a400d833f07821fbc0e089d1139e275c13288c7118220bc15889e1217e36547ad88b92ef1006e00680030e76015c001800d0e76007c0244005804a0b7c006800300360cfc095800502861a040e482670053069c012c00d0006018403e95a900fa00545a9800316fa1ef44da896113662fcc006802900c22cb40318b87019a00941fd840107fe01648b0806d01c202dc33b855519bd01b6069806d0eca1e0418c8243045245d2036c73b00d901660308b2d07fe10045be87bd136a25844d98bf3135a32e45c386810df61f4431c80d307e20f24038828f00ca337c2ae88a1107e02dc47f892500b2077439a8d630f5501962b0806481a71cec03680d70eca08a418c40cd80fa0daa012cb5316fa1ef44db882f136a25844d68c5319722e1c0308b2d00a60d8c01280cd0fc638d4564837f2f2503365be8a230e761bec3e891670a560eac5108ee708da5b4c49c402596fa1ef44db882f170e0d8c0308b2d00a60c1c4d98bf3135a314c511873b0df61f4431c80d30632337c114855d01ae033405b8231046a009206bc73b22ce037c03683ab038a3cf2069c7bd136e20bc5c38765054a01b41f883c90fc601c406982c3089a077c564837f15220c92069c56101ae0336323811b16c501f600680030052018400a807d0806582c205840d13ee2c6c066901315d21f0404789ad1646314c17286810f8226ac62589b317e626b465c8cfd23fe5f2c4208875010e085456840cd80c2100c58d80cd06ee2b3a066c40300c2021459187bd136a25844d58c4b13662fcc206840b019a458406940e18f7a26d44b0916119ce02da06fc73b22ce01b41d58f3d03f60cc2069c6810e7633f4846876500da02de1f883c91066035a03ec00d0006018403e80b701a6404c02787bd136e20bc4d58c4b135a2c8457489f706c629848ff8ca327d64eac43a40d3816e01f400680030052034c1bb80df06a6000c35b800d0e761ef44d58c4b1d6e1d94152806d07e20f243f18071064a2a4440540df80c22b3a069c0610e761f044d589b7189620bc0698eb7082e014c20a8ca319ae1d9403683f1079201c414780d702362d5a06bc83f068636d43bf40d39356312c3f780cd8236595a05bc07d001a000c0148061016e404c3e089ad135632ec4608c4b011e2bd459183c101d63fa2047c0610ef6018c08d808f2cae01cc24e8dd4816f00340018061010a2c8cc1f87c11356312c28c40858e761dec38c83df00db459c03680fa80fb00540428bc880c71cec3bd8719009e0eac1ef916680c31cec00f804900af0eac9a8808e80935184834808e806f0fc4038402980061bec00680150fa200a45118b5316fa2c5c1b08ba1135a26ac4db8c53177620bc01b8b870d0201244c18b2d06c61504799823700a61d54012d01b0049014e0ee83c5089100960128a212d5d0126340801b027a2bfa01bc00500c656a2014c0030df60054029807d00c2260c01490131e561f044d58c4b135a347c01b804900ae238a041c6490c9620ec0418869117604440ef914d1c0d0186001800d00fa005402990130f8226ac62589ad18a6061c9f580b700c22624205840901ea4fb44208b0b05ca1a048ff887511c60854101808680c31cec3f6876500c102de5828299027a2bb203ec05320261f044db882f13562eec62580030df61adc03189831e56404c68f93eb13623e5c1618b012de62b9a031c003001a1cec3bd8061a79a023a029c00d0006006c3de89ad1356312c7ee8015001a0014001801b0052260c37d80370092347c02b864500a6238a02bc6810d762c2c0508bbd0f79014e08d8d9a80932c0459089f717421a044d682a11792314c324864b10824ca4023cf89006500de5868b230f7a0d8417d8dbb1356192c6258bbb026d00a65828b49072a10241b089ad135626dc6258bbb105e2c6cb308fd71e6634b420a84170ac200dc41f805280371cec00f83e71d3e0eec1f883c92d91001600680030e761dec124925f054a1c6c1d5800b22ce0fc41fb83e500ae0a7413d82a904ee10bc195801101c658f403081ce8007000c0ea800d002a037c0cc82df03ca011c00d863f0092065c0148143000a3dac07e9059139e2754079804592c21282014c003002a066400d82df0c7e003402380df0e960114024819724b60cbc0ea91950dba3aac103846d0b4e24c462988bd12b6181433b85090af200a40cf885303da0da4031833f05560482024c2df0c7e07540248143000a1a247b580fd01fe273c19f815113020f9c26b870a809306643a591950dba3aac0d7846d067e169c0b98930808b0b7c31f81d503ca0a0c0e487ef233227444e789d508da3c0446f898102ae)))) (q (q (ReplayFast.packedGroup 6 0xa60168b4c803f0f9c7dd920103fe1e64834401b9e720892002c003002a0014006880316ee2e245a687bd008626b434188e318a631dc80d89b512c226044d5830700762c9c243830309420e742858509023e2064492884304da1c2c3b58139170200ac00e400d800600541f38423000e0952002c00310060012004c803000500165bb8015060e285c5a68b891622044c5d086831c0e26b44da95af18a6055c45c88e312c2406c2d3804708ea24a441087ab10be116a001c015001a000c00280090036066416f863f003e04ac01b863f1b9e00a419f403793a2273c78088df0b4e18142368501134900a639d87eb0fde1d941fd80290091007e16f819703ca1bec00f81710c7e0e3c01b89cf13aa01140124037871e18fc70489a70fde0094479895b21ae19e433b807f087e1ff402d901b1262010421e815e804b314c8868024803f18fc5f28931126e314c6258be912b638244d390d70cf242244a181ab0d02085460e401b8012404c002800d00061cec00a87c1135a314c00d8b530b4e11b400f80370d59007e80987c1135a314c5a98aff0b4e381c06882e5136a25842508a2313662fcc6458cbb19722df480d8a1108ea35f4596801f004b314c2d3847523fe299406a401f96a62bfc8098e0701a2288c0a5863d003e04d45c3401b802a002480987c11356312c002800d00061cec37d801b0c7e31cc3f583fb0eca00a402480250159012604482408053266c0ce401ba0261f044d58c4b0c7e1fac4d389b512c226b446f86fb1c12373c00d8aed168e435c33c81e1009a077443d86810c0e0694994401f8ef60972004c0030052001400f82df0c7e0034004833f0eae373c7e789cf0a023832014c01f0256001400a801f03320b7c31f830700061bec004833f1b9e34dc4e889cf13aa0bc478088df12c216a42d3901b0c0e181471a8475015e153c28780db10c2248a004c005002a007c0cc82df0c7e00241f38041126225642d48e35018e4bec0ba401f803e0dac0028015003e2d4c00680030e761f044d689ab18a632942d3846d00521ab475594730dd62e1c5a0832324022d8a014c005002a007c5a987c1135a314c2d389b512c2237c4d58e0714460c1c00186fb001a2df449c901b08ea00a459684870092181430386770a9e143c057810080931f044d68c530b4e11d480d95af136a258425089b7105e26ac7038a23029618f493d8123170e1a04994811f01622164492812d01b500a600a801f000a2d4c3e089ad18a62df480d89b7105e381c0638a230012000c1f3832706fe0df4564809f03be58a40258b86804b18fc4d689ab136a3e7462988df1896250c4b08c270b4e18144d3865308aa329a00fc01f06ee001400186fb002a2b4c31f96ed0c7e00944e889cf13aa3c0446f8961184e16a42d386050c0e128433b8455123a1212012c63f1c1231cc4d387eb021210f4026855b0299006e31f89ab1f3a312c00d401f8012001400186fb002a1f044d58c4b1c1200a44d58c4b135a237c183863f18e6373c1fd8b1b192e05447028c9509ea2ada004c005002a0024349801f063a00940f282df033207240cb863f279e0bcc92d8fbf2046273c3808c4f03ee237c302860708ba02cc0d6882110d2043201bc6eb0f520672014c63f1286373c084401f800600140068015060e0d7401282df03320a0c0e481ed0c7e4f3c4e889cf13aa234c46f89610c0a38d4280925f0ef63cf415381a3003d0096006800300120d74002873b0df600540128b53162e2b943e089ad136626d46298c8b17e625842d384a108da45747559165040e2e1c3758233168230d412d84d109aa0ba436280650ced009601280052c9a4c0a012c00306ba001437d80150f8226ac62580cb1c1218fc00dc1091285003e421845310310026002800d00061cec00a87d1001e002400d82df0256072431f8dcf04ce00944e7401bac9a0e3c00d8b5316fa2c5c5d0836105f656bc70389ab136e3afc9948b411776121c417847d0d0202940298b87042e49ec1e181328037006c1c7809306c2244c585400f801e0b7c09581c9032e4f3c31f89cf2046009646f821913e1003e18e86fb004a288c5a98b7d162e2bfc0078e0705e626b406c80d1020a3afc47583d308fa28843bf89a11bb1009618e801b8c7e006a004c005002a0c1c00482df03320a0c0e4833f0c7e4f3c1f389d1139e275478088df12c2181c71a8151192e0b5c21a81a30b52007c0638353064d007e4e888d31e02273c17885a901aa02943104009800a00244c18b2d16022f046394009800a0034001873b002a0f9c74f800916a62c5c1b08e07018e4a24b4783bb18f6064c03c843280130d740048005002a006e63180cb12265452004c003000a1bec00a87d10012288c5a98b7d162e052c31e864106c22e8475f8e072b5e01744da89b708fa031c5c38961105e4a2409182072d5e28841b1968f068d002631f80058006003400a800500c20024027833f002a0034001800500360184004901302361f044da89611356329462589ad1976314c5968ae92cae2c740478cb516465f7458d82e5164627dc58e807326c2309c3e684ad0dd6210c420808713ba1f6c10392848037000c002800d002a006c0048171002a003400180050036002402790131e56260c001800d002a2cb45808b1b174226ac6258bbb24fe0cec66b8229003e) (ReplayFast.packedGroup 6 0xc5c6405980062c5202bc0030379014e0018ac6809f000c5a8404d80062e4a025c003170901260018b3e808b000c5b0403f80062dea01dc00315c500de0018b2a804b000c012402980060202011c0230042398c03b4025935a26ac471970105e6091a011c021000601dc5c9802d30161efc4d58023006a47c458a402380061efc07489ac8043000c0df401780060b7c0de82ef00ea067a00ac00305ea0b72008c7bd0b4226b2002c2db2c7e3ae2001c00310060014078400b9696005c58240058006200c002800300ee0db43e089ad1976314c011800b008a359c2d3846d0022008437d915d040e35f400a40218006001403b836d0f8226b401080231bd22e02008c003000a01dc010836d0f8226b465d800b18a6010c02285a708da1a4c0118c39004a4574103831107a60efc6be87410df6381c06889b512c2128417289ab177626cc5f987e716222e045938545250200a47b6886f0a9a0594008402980ca309c33c86770aaa06aa012c7c1135a381c06889b512c226ac6528bbb004a2c42010c005000601dc1b687c1135a314c01182f305ea01146b385a708da008458880158006002c0028043002a2c9c5c48ac308461d048ae92812c7e5af41a881191e710086001800500ee010c1b680230f8226b44d98bf3136a25840228e07061a12846298c771ace0bdc17c82f50f6e26dc41780f3005218e437d8b81164e2b0c00e949700421d9459d803f08ce1292014c00500065ec403b40238006200c011800300560cbc021800500ee0db43e089ad18a601144da89611356329446f86b7005100c632081a90cf1008e0018043000a01dc1b687c1135a314c022800b0b4e11b40118b111c0e03443e089ad136a25844d58ca517761a4c012c01f1711008e005800500061d043c695fb22b9007e17984a118a6359c63b909302ae238c40c881d02de219443e810d107a47bc00dc00901a900361b483368017000c0a480030cc6006c0029013000601dc02187c1135a314c17289b512c232ec70384a121c2169c4758d7d001a007c106800a803f314c2d3847520360b9463b88df010e009443e891f0c7a130a006cc530145002e3e089ad18a60b9465c800b23fe4ca417c82170ec1002e3db87c1135a32ec62986870d0a406c10680231c0d002631e8308800f07f40934005800a052400140058006010c00a8005001a0024016874105663ce438b801f2396001c3ab814700621aa4246800b1c2100c65eb90b708d60a1c061971b0e35001e1f380071a9d007e159878d013605dca4b83e70ada25c433640098f7a001400489ad18a600dc00d40098f7a000c021800d065e00244d68c530b5226d44b08307094251444da89611356329431d8f3f01760b8489793fe80130054c1e8003000a00540218b430c76003400f8b1b00122d24aad8b4b13fe26b44d989ab136a238c5f98ca512c20c0c180802f15a653cc288889e803f000c00a83e70846001c9048cd90152078c3a180311f4e0b5470d80c106a10026006832f0006010c35b802b003e00243de89ad135626d4652896118a6237c014c4a116ba169c2d4863b005e3cfc84b82e124f22f0c0c6401f802a000c006802b000a2d0cc1e8003008600544d58ca5005e12745ff8b4c801b0014014800d049a007c75f400d8006010c0148015000a00343a0803b00921ef44d689ab11be2eec75f846d17ae14041ae93cb20f901260018043005200140068741060e0e3c1f3928103ce05945cf8e110baa00443e0821f1c0e1c6428e8515135a02ac063850100e2237c08b817d0252036c42c887926c900a600a80030052003201dc78d02ee1c6c1cf8a0d277e56ec26091ce801b003400d8005006e314c7d840378b4e16a400fc46d018e48049d6930b28e5003600f800d0006010c00d80050d264bcc4d689ab136a314c5dd8ca512c2169c1ae907d0c7600bc84b909524f2040c1c6401f8036000c02183e710062e7c70387c1018e26b494488df05da054421b400d8006001400d800d1006010c7d886b725e60d744d589b5194a25845888c530b52169c63b88df003a2d74ba5801e801b000c0068b9f26dd00361f3835925124eb41768031018a00349ac401b802a00245a6401786c21f044db882f136a25844d58ca5135a237c65589ff1686055c31d929d005e3cfc05d8c950cee181408385510a160b1c40c882110860b449c88d9704d221fc173885707860572006c09521ed001600d800d0006001402180370f7a26b462985a9018e00ec1c580170fc21f7c3a48bb306564bfc9ed8f9f25ee05ec41a403b806e000c002802d00361ef438b803b003a2d740468204808b00545a6403b80061c5c0068043002a1e3404d8f390fc21d245d982870e4211ac9758d708037000c002802d16ee006c0018005002a00a4001802d1622000c021802d0f7a26ac5dd803b008a2c9c4ab8b80808b000cad7802d0f1a2c9c59d80a1045204c201dc7bd135a26ac652803b0d02066a020c1cd108100ee1b08c530b4e16a463b88df2b5e007e593801d16ba0bec89784572535006e0018005005a2ddc01b8003000a0f9c00d801f0f7a26b462985a9018e4a24103804100765aba020c02d170100ee39183ce803700dc00287bd135a314c2d480c725120f9c0018043002a079c00d4037802a000c0148004803f0f9c0b281831f4e004400f8bb3079d)) (q (ReplayFast.packedGroup 6 0x55c5f989610b4e1284236800d009601ac900400d80ba51a4344961d046638c417f86c30ed2003a005c005004200b401a8b9f008604a400687c1135a314c0098cdb0b42002a009c00d000a006c010802d006a00fc009836506b22a2c5fb80608027006c0048005004200b401a8b9f001a1f040218013003a2d645078082803b00840218005005a00d4006801b173e1f044d58ca5001200940098689136a25844d98bf3135a237c63f87d3085a1f5c39683bf00da0bb40a88c9515aa280c738801c804b2c0c1918b06801b0014010802d006a006c5cf802500723982003c007001901de5fa800c80eb045c006407181ce0032036c969001901ae1ee800c80cf0fbc00640658a060032031d3210019007e00f93f080c35744006403d807a003202fc8c5001901569a6800c80934d3c006404781de003201fc0ed001900be110800c8057087c006402786fe0032012c021008600142c8802d006a2e7c0948e610f7e35cc4d989b505462fcc4b0802713fe2b4c582955b16960f6c21687db16920076a798e310ed20c5a00dc005004200b401a80430022017402d802b00b201c400d80450f8226b44d989ab136a238c0ab8cb917e632944b082ff005e4a7405d849d1aba012c3c1863b007e017401d86d103021b94024915f2112297a00dc011004200b40388005006a0164015805b007e010c00d804b1a8201243de89ad18a6164403e401b80ba00141c787bf135a26cc4da8c5317e62584b0e8591009e22e475f932902ae128423a8047103221f400d4011804200b405c8005006a063a002c00510160084002802500860074c1d8129014e004201bc371032900960028b9f00ee009400281c700390096010802d000a00741a980251abd009e75f8027002100ae1b08058803b0ddc01d4005803a013400e802b000a008401b80430f8626ac6528078800b008400e802b008a00143e089ab194a0134021878317ba3fba015c01d009a001400e8021006e00ac1b287c1045226ac5dd8060806f00a400e8037000a008402a805905f600b4038929a80ab013400f800d007e015402487bf135626b465c89b7105e00ac0228487194a260405f87e700ba1adc016805b00e23f6c6b1929b0d3a11e4238804f0606081c40c881d0a062644029805f1b2e206c1e281d90891017e1cb870b059a442c3bc4055807e010c02e86b7099a1efc4d689ab11be32940158045090e18ec017860729da181201cc01f001a1c8c05f80e68063010c010401d803a00a2012cc7f01724a2c0068b25110e2c8200ec00d000a0084016801d1cc21c8c07380b8803b007c0028021017e398200ac01d16ba2c446fb8ac2800b00140144009801a123c07685f50b82165c5fa805f2759001600a8021005a016c01b804b008600ec002805300ca26b44d989ab136a26dc5f98bbb194a32c44b0882f29e63ccc004804908c60c8c250894a801301d402984cd00121644022863b00a90026629805d009e58a4702867f0c7a00246a28097148209ac4404005802a012c0108043000a009402487c313562eec652806d064601cc0224025800a00543758063001a001400a802100860dfc03997ab008a06149aa4005802a008401f87bf00c626b46298025000a008c03e8048804b00343df89b512c226ac652803f0076012c0168043008a01ac31d8f3f01762fecb5780dd24f2603c05a8066804716340064015804200b400a80230042010c3df89ad136a31fc658807f224a3b3c3df89ad18fe2c9458e87d3085a1a240b34023802a00843df89ad18fe01fc3df89b5196226b463f802d008616448928031191e1efc4d68c7f0fa626cc5f98b25159e232c702842d0e5a53cc3ed8008802b00e409480230042010c3df89ad135631fc5dd8ca500fe009400a859120fa0c8cada40258252010c01280779a760032039c0f7001900e60118021005a010c3df89ad136626ac63f88df17e62eec652807f00ee00e483e87d70fa618ec79f80731e6e46ac30283350dfe558201cc00d0dd60dfc4cd96f71cee00e203bc02100861efc4d68c7f02521644012cc8f004900c60088ab6802b00840168043004a1f0c4da896113562eec4d98bf3135a31fc629801518ee004200ac9ff16962c1459782fb07a20052012c9f700222c6a011c021005a11fa002c00d000a140a00fc307001b00340144015ac3a118c018400d804201dc006802100ee010c011801f004a1e0c067849d002a067c2218056802b008c01280211a821e0c06786dd003e015c13f802d00ee005474482070b220272012c01f00ae09fc010802d0002075403b801502861a2415c401f804201dc0218023004a1e0c067849d003e1f044d58ca51aee00bc022401f804600940108d410f06033c36e8077005a010c349808500b61f044d689ab136a32ec5dd8ca512c2021c02c8591009e381c068801e810f00d401b85911afa081c04e4025804201dc016808500b6012c34480250f8102160108d7700ed004e5bf8a1316b62c3c59c8add00261f0a041c63b06cd005e00b819880631f4c0188dc6810300b401440238052008c02b8021032e00b400082bf002a4242001c003011501fe00196e4806b000c01a40558006015203ec0030b9d01e60018c1080eb000c3524073800634ba038c003301501b6001973880cb000c04c40638006093a030c00320e901760018a1e80b7) (q (ReplayFast.packedGroup 5 0x1a24000859103321f4c4e189c5138e27247808e29130a25844178305002a0724008909105fa0bfc0f6835d0032004c0ba800703be58a41df80550cfe113c29582eb012d006600686891b82587425084a480270014010802d03aa000400a8011001e06c437592010056266c0094015800a002c010802d0002010c0a181d50fa627144c28305139220bc4e38961137a22f446e800f0d1200d4039833f03da05d41e383751a46276c0ef84a10caa0bac0068005002a00642858a4902aa21541d380c904950066305839b0e190056002830306020e641628050801f002c002800d0042010c0a1802d03aa1a24000812b0fa6270c4e289c71e0226144b08305001e06646bd8015039200640cf901b212e1114bd14019800a002c0068015039200840168001028604ac00781991af6010c0ea87d3138a261418289c31c5225ac4de85c3003219049c1961d008236c200cc00b001a1a2484882ff05fa1f4c4e28985060a271c4b089bd117a270c7148ff70722142c40c890b13d212c43b582390d8d0056002800b004200b400081430256003c0cc8d7b036207543448035067e0054011819f05de007a00ac00500160034010802d0002050c095800f033235ec02181d50fa627144c28305138e25844e18f010d1205d40ef9629203612843d58261124a1dac41f400f801600340028021005a0004021814303aa1f4c4e28985060a271c4b089bd117a270c7148d070d12003c0e48591033e0bbc07290910646141428582fd05fe20644f494f303d90046002800b02861f4c4de868905a5003e005800d000a008401680010086050c0ea87d3138a261418289bd117a04ac3448035067e16440cf82ef01ca3254488850b090e05640ad876b00a1003600281e48017015c002c00b000a0084021801500a60de43e189ab194a003401a8059001e4b3c022400f800a008400680350022003a00ac021000a002c008800d006a35343e189ad18fe1f5c1df8006801f003c005920103fa017a008c0050042003401a800b002255d44d58ca50b220052008c01b000a003c0108035001607f4008804300ea00f4023802b00320bb40b480bc8033010c1da83b7051202f404880188037003c002805509221d3403b401180de00bc024400f801e006c026400f802200a2006c0810041002e014800b000a006c010802d006a0034007804b06ca1b741ac807117ee1d34009c06700c1003e010800b001a0114002803b005a00d402c805b00ba2e7c34482330f8a26cc4d581b317e632943b4876b0d864a744209469095a00ca006c00b000a006c01d8021005a00d402c805b173e010c2c8804f0f8226b44d989b518a6) (ReplayFast.packedGroup 4 0xa40058005001a001c00180010fa6270c68380210f06033c24e8009033e0bbc2e34009800e008400680090dba35040319200801b002c002800d001e072400480310256001c35b800300020afc3e9801127a2270c4de82df1a0e22f4009819f05de4244072813f12da171a009c00b000a00c40048003000204ac00781c927a20b7c00881b11a82001a007c00b000a0024009800f056e3bf40cc4011800a002c77f8198801f004c00a800b0fa626f44e38c4b12c200240038011001e009c01b4015a0de001a009c00500060002007c00505be067c1778e4b002d0026003800900421e0c01c80cf093a1644002800b033e0bbc76a4009800a003c00481c90042010c0ba83cd00d1003e002800b00421644004802d006a0cfc22889c712c20042004c005001a002c0108043005a075400082bf001200d40e487d3137a272445e882f03da0d742c8909101ca0bfc17e85090a162064168939f058e0f6c0ee86548013002c0028021005a0afc00081d50fa6270c4b5800900f64242004c005001604ac03282072705001e002800b004200b400081d50086050c0078693000e067c1778827127e256c19181b1002200240cc87d31fee425c3e689c30a163c041c685a6802300141778152800f002c002800d0042010c0a1802d03aa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462287 : (runProg 6 (evenMask 217) (s2462287,get4 s2462287 0) p2462287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462287 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3291 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3918,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1537 32),(R Z2274 u112 112)⟩,⟨⟨(R u7 Z297 7),Z3452,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z3991,Z1043,Z1043⟩,Z1716,(R u57 Z2490 57)⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,⟨(R u57 Z1234 57),Z4063,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2704⟩,⟨⟨(R u6 Z638 6),Z3803,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1405,(R Z4154 u56 56),Z1405,Z1405⟩,(R Z2034 u56 56),Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3936,Z889,Z889⟩,Z1572,Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3515,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4009,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,(R Z2566 u58 58)⟩,⟨⟨Z521,Z3666,Z521,Z521⟩,⟨Z1312,Z4083,Z1312,Z1312⟩,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z682,Z3837,Z682,Z682⟩,(R Z1450 u61 61),(R u121 (R u105 Z2109 105) 121),Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3375,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z3955,Z935,Z935⟩,(R u32 Z1599 32),(R u48 Z2386 48)⟩,⟨⟨(R u65 Z405 65),Z3559,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4027,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z567,Z3719,Z567,Z567⟩,⟨Z1353,Z4112,Z1353,Z1353⟩,(R u70 Z1944 70),Z2784⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1482 32),(R Z2169 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3420,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z976 u52 52),Z3973,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨Z447,Z3593,Z447,Z447⟩,⟨Z1158,(R Z4045 u84 84),Z1158,Z1158⟩,Z1826,Z2676⟩,⟨⟨(R Z604 u5 5),Z3762,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u32 Z1382 32),Z4130,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u7 Z1978 7),Z2804⟩,⟨⟨Z766,Z3900,Z766,Z766⟩,Z1506,(R u105 Z2211 105),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R Z3311 u112 112) 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3922,Z847,Z847⟩,(R u32 Z1541 32),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u71 Z303 71),Z3467,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z3995,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,(R u57 Z2499 57)⟩,⟨⟨Z493,Z3642,Z493,Z493⟩,⟨Z1272,Z4068,Z1272,Z1272⟩,Z1866,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3811,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1423 u84 84) u96 96),(R Z4158 u56 56),(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,(R Z2059 u112 112),Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3941,Z898,Z898⟩,Z1578,Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4013,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1757,Z2583⟩,⟨⟨Z527,Z3691,Z527,Z527⟩,⟨(R (R Z1319 u89 89) u122 122),Z4087,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1904 u69 69),Z2760⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨(R Z945 u84 84),Z3959,(R Z945 u84 84),(R Z945 u84 84)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2390 48)⟩,⟨⟨Z422,Z3568,Z422,Z422⟩,⟨(R u7 Z1127 7),Z4031,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,Z2626⟩,⟨⟨Z576,Z3733,Z576,Z576⟩,⟨(R (R Z1370 u89 89) u123 123),Z4117,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1951 70),Z2788⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R (R Z2192 u41 41) u44 44),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3427,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1008,Z3977,Z1008,Z1008⟩,(R u105 (R u65 Z1681 65) 105),Z2427⟩,⟨⟨Z459,Z3603,Z459,Z459⟩,⟨(R u32 Z1168 32),Z4049,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1833,Z2684⟩,⟨⟨Z612,Z3776,Z612,Z612⟩,⟨(R u32 Z1386 32),Z4135,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u71 Z1994 71),Z2818⟩,⟨⟨Z792,Z3904,Z792,Z792⟩,Z1516,Z2252,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3928,Z858,Z858⟩,Z1546,Z2306⟩,⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,(R u57 Z2506 57)⟩,⟨⟨Z500,Z3652,Z500,Z500⟩,⟨(R Z1291 u58 58),(R Z4073 u56 56),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1876 u5 5),Z2729⟩,⟨⟨(R u70 Z667 70),Z3820,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1429,(R Z4162 u56 56),Z1429,Z1429⟩,(R u121 (R u105 Z2093 105) 121),Z2845⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z905,(R Z3945 u84 84),Z905,Z905⟩,(R Z1583 u96 96),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3531,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4017,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3707,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1333,Z4103,Z1333,Z1333⟩,(R u6 Z1915 6),Z2771⟩,⟨⟨(R u7 Z701 7),Z3861,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R u105 Z2145 105),(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3388,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z3965,Z952,Z952⟩,Z1640,Z2395⟩,⟨⟨Z431,Z3574,Z431,Z431⟩,⟨(R u71 Z1142 71),(R Z4036 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z580,Z3741,Z580,Z580⟩,⟨(R (R Z1374 u89 89) u123 123),Z4121,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2793⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,Z1491,(R (R Z2196 u41 41) u59 59),Z3158⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),(R Z3981 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1696,(R Z2432 u112 112)⟩,⟨⟨Z468,Z3614,Z468,Z468⟩,⟨(R (R Z1215 u84 84) u96 96),Z4054,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,Z1839,(R Z2695 u84 84)⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,⟨Z1390,Z4139,Z1390,Z1390⟩,(R u71 Z2002 71),Z2823⟩,⟨⟨(R u1 Z802 1),Z3908,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1528 u96 96),Z2259,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,(R Z3932 u56 56),Z868,Z868⟩,Z1552,(R u105 Z2313 105)⟩,⟨⟨Z315,Z3509,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4005,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1744,Z2560⟩,⟨⟨Z510,Z3660,Z510,Z510⟩,⟨(R Z1295 u58 58),Z4078,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3825,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1440,Z4166,Z1440,Z1440⟩,(R u121 (R u105 Z2102 105) 121),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3355,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3949,Z916,Z916⟩,(R u32 Z1589 32),Z2382⟩,⟨⟨(R Z391 u41 41),Z3547,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1105,Z4022,Z1105,Z1105⟩,Z1777,Z2606⟩,⟨⟨Z557,Z3713,Z557,Z557⟩,⟨(R Z1344 u59 59),Z4108,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1935 70),Z2780⟩,⟨⟨Z709,Z3866,Z709,Z709⟩,(R Z1478 u125 125),(R u105 Z2152 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3412,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3969,Z972,Z972⟩,(R u1 Z1653 1),Z2401⟩,⟨⟨Z440,Z3579,Z440,Z440⟩,⟨(R u71 Z1152 71),(R Z4041 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1821 u44 44),(R Z2645 u123 123)⟩,⟨⟨Z596,Z3758,Z596,Z596⟩,⟨Z1378,Z4126,Z1378,Z1378⟩,(R u7 Z1973 7),Z2800⟩,⟨⟨(R u32 Z751 32),Z3895,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1496 32),Z2201,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3441,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1035,Z3985,Z1035,Z1035⟩,Z1705,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z474,Z3618,Z474,Z474⟩,⟨(R u57 Z1226 57),(R Z4059 u56 56),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1848,(R Z2699 u84 84)⟩,⟨⟨(R Z631 u69 69),Z3789,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u32 Z1394 32),Z4150,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2011,(R Z2831 u56 56)⟩,⟨⟨(R u1 Z809 1),Z3912,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1533 u96 96),Z2269,(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3292 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),Z2276⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3454,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3992,Z1045,Z1045⟩,Z1721,(R u57 Z2493 57)⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,⟨(R u57 Z1235 57),Z4065,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1854,Z2706⟩,⟨⟨(R u6 Z641 6),Z3805,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1411,Z4155,Z1411,Z1411⟩,Z2038,Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u84 84),Z3937,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1573,Z2361⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4010,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z522,Z3670,Z522,Z522⟩,⟨(R Z1316 u89 89),Z4084,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1900 u69 69),Z2753⟩,⟨⟨Z686,Z3839,Z686,Z686⟩,(R Z1451 u61 61),(R u105 Z2112 105),Z2857⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨Z937,Z3956,Z937,Z937⟩,(R u32 Z1601 32),(R u48 Z2387 48)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3563,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u7 Z1120 7),(R Z4028 u56 56),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z569,Z3721,Z569,Z569⟩,⟨Z1354,Z4113,Z1354,Z1354⟩,(R u70 Z1947 70),Z2785⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1483 32),Z2170,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3422,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z977 u52 52),Z3974,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨Z450,Z3596,Z450,Z450⟩,⟨Z1163,(R Z4046 u84 84),Z1163,Z1163⟩,Z1827,Z2678⟩,⟨⟨(R Z606 u5 5),Z3763,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1383,Z4131,Z1383,Z1383⟩,(R u71 Z1988 71),Z2805⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3901,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1512,Z2214,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R Z3312 u96 96) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3925,Z849,Z849⟩,(R u32 Z1543 32),(R (R (R Z2301 u41 41) u46 46) u61 61)⟩,⟨⟨(R u71 Z308 71),Z3477,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z3996,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,(R u57 Z2502 57)⟩,⟨⟨Z495,Z3644,Z495,Z495⟩,⟨Z1274,Z4070,Z1274,Z1274⟩,Z1869,(R Z2722 u61 61)⟩,⟨⟨(R Z656 u46 46),Z3813,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R (R Z1426 u84 84) u96 96),Z4159,(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,(R Z2061 u112 112),Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3942,Z900,Z900⟩,Z1579,Z2372⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4014,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1758,Z2586⟩,⟨⟨Z528,Z3692,Z528,Z528⟩,⟨(R (R Z1320 u89 89) u122 122),Z4088,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1905,Z2761⟩,⟨⟨(R u7 Z695 7),Z3858,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3384,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z947 u84 84),Z3960,(R Z947 u84 84),(R Z947 u84 84)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2392 48)⟩,⟨⟨Z424,Z3569,Z424,Z424⟩,⟨(R u7 Z1129 7),(R Z4032 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,Z2627⟩,⟨⟨Z577,Z3735,Z577,Z577⟩,⟨(R (R Z1371 u89 89) u123 123),Z4118,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1952,Z2790⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3430,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z3978,Z1013,Z1013⟩,(R u105 (R u65 Z1684 65) 105),(R Z2429 u112 112)⟩,⟨⟨Z460,Z3610,Z460,Z460⟩,⟨(R u32 Z1174 32),Z4051,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1835,Z2685⟩,⟨⟨Z616,Z3778,Z616,Z616⟩,⟨(R u32 Z1387 32),(R Z4136 u56 56),(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u71 Z1997 71),Z2819⟩,⟨⟨(R u1 Z795 1),(R Z3905 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2253,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3929,Z860,Z860⟩,Z1547,(R u105 Z2307 105)⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1741,Z2541⟩,⟨⟨Z503,Z3653,Z503,Z503⟩,⟨(R Z1292 u58 58),Z4074,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1880,Z2730⟩,⟨⟨(R u70 Z668 70),Z3821,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1430,(R Z4163 u56 56),Z1430,Z1430⟩,(R u121 (R u105 Z2096 105) 121),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R Z3946 u84 84),Z907,Z907⟩,(R Z1584 u96 96),(R Z2378 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3534,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3708,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1334,Z4104,Z1334,Z1334⟩,(R u6 Z1918 6),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z703 7),Z3862,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1475 u89 89),(R u105 Z2147 105),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3390,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z3966,Z957,Z957⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨Z433,Z3575,Z433,Z433⟩,⟨(R u71 Z1146 71),(R Z4037 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1806,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z587,Z3754,Z587,Z587⟩,⟨Z1375,Z4122,Z1375,Z1375⟩,(R u7 Z1967 7),Z2794⟩,⟨⟨(R u32 Z745 32),Z3884,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1492 32),(R u105 Z2197 105),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3436,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),(R Z3982 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1698,(R Z2433 u112 112)⟩,⟨⟨Z469,Z3615,Z469,Z469⟩,⟨(R u57 Z1220 57),Z4056,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1841,(R Z2696 u84 84)⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,⟨Z1391,Z4147,Z1391,Z1391⟩,(R u71 Z2003 71),Z2824⟩,⟨⟨(R u1 Z804 1),Z3909,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1529 u96 96),Z2263,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3933,Z876,Z876⟩,Z1553,(R u105 Z2315 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3510,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4006,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1745,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,⟨Z1306,Z4079,Z1306,Z1306⟩,Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3830,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1442,Z4167,Z1442,Z1442⟩,(R u121 (R u105 Z2104 105) 121),Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3950,Z919,Z919⟩,(R u32 Z1590 32),(R u48 Z2383 48)⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4023,Z1110,Z1110⟩,Z1778,Z2607⟩,⟨⟨Z560,Z3715,Z560,Z560⟩,⟨(R Z1345 u59 59),(R Z4109 u56 56),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1938 70),Z2781⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1479 u89 89) u125 125),Z2154,Z3052⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3413,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u52 52),Z3970,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1656 1),Z2408⟩,⟨⟨Z442,Z3587,Z442,Z442⟩,⟨(R u71 Z1153 71),(R Z4042 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z599,Z3759,Z599,Z599⟩,⟨Z1379,Z4127,Z1379,Z1379⟩,(R u7 Z1974 7),Z2801⟩,⟨⟨(R u48 Z752 48),Z3896,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1497 32),Z2203,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3443,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1037,Z3986,Z1037,Z1037⟩,Z1707,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z477,Z3619,Z477,Z477⟩,⟨(R u57 Z1229 57),Z4060,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1849,Z2700⟩,⟨⟨(R Z632 u69 69),Z3791,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1395,Z4151,Z1395,Z1395⟩,(R u48 Z2013 48),Z2833⟩,⟨⟨(R u1 Z811 1),Z3915,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,(R Z2270 u112 112),(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3295 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3920,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1539 32),(R (R (R Z2297 u41 41) u46 46) u61 61)⟩,⟨⟨(R u71 Z301 71),Z3456,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,Z1722,(R u57 Z2496 57)⟩,⟨⟨Z487,Z3635,Z487,Z487⟩,⟨Z1237,Z4066,Z1237,Z1237⟩,Z1860,Z2712⟩,⟨⟨(R u6 Z644 6),Z3806,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1417,Z4156,Z1417,Z1417⟩,Z2043,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z894 u84 84),Z3938,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1575,Z2362⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,Z4011,Z1079,Z1079⟩,Z1752,Z2579⟩,⟨⟨Z524,Z3689,Z524,Z524⟩,⟨(R (R Z1317 u89 89) u122 122),Z4085,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1901 u69 69),Z2758⟩,⟨⟨(R u7 Z688 7),Z3840,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1452 u61 61),Z2117,(R u128 Z2887 128)⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨Z939,Z3957,Z939,Z939⟩,(R u32 Z1608 32),(R u48 Z2388 48)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3564,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u7 Z1122 7),Z4029,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1794,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z574,Z3722,Z574,Z574⟩,⟨Z1356,Z4114,Z1356,Z1356⟩,(R u70 Z1949 70),Z2786⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1484 32),Z2188,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3424,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z3975,Z1004,Z1004⟩,(R u105 (R u65 Z1675 65) 105),Z2424⟩,⟨⟨Z453,Z3598,Z453,Z453⟩,⟨Z1164,(R Z4047 u84 84),Z1164,Z1164⟩,Z1828,Z2679⟩,⟨⟨Z609,Z3764,Z609,Z609⟩,⟨Z1384,Z4133,Z1384,Z1384⟩,(R u71 Z1991 71),Z2806⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3902,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1513,(R Z2221 u123 123),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3926,Z854,Z854⟩,(R u32 Z1544 32),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z3997,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1731,(R u57 Z2503 57)⟩,⟨⟨Z496,Z3645,Z496,Z496⟩,⟨Z1275,Z4071,Z1275,Z1275⟩,(R Z1874 u5 5),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1427 u84 84) u96 96),Z4160,(R (R Z1427 u84 84) u96 96),(R (R Z1427 u84 84) u96 96)⟩,(R Z2062 u112 112),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3943,Z902,Z902⟩,(R Z1581 u96 96),Z2374⟩,⟨⟨(R u1 Z370 1),Z3528,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),(R Z4015 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z548,Z3694,Z548,Z548⟩,⟨(R Z1321 u122 122),Z4089,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),Z2762⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R (R (R Z2142 u41 41) u46 46) u58 58),(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z189,Z3385,Z189,Z189⟩,⟨(R Z948 u84 84),Z3961,(R Z948 u84 84),(R Z948 u84 84)⟩,(R (R u32 Z1612 32) u64 64),Z2393⟩,⟨⟨Z425,Z3570,Z425,Z425⟩,⟨(R u7 Z1130 7),(R Z4033 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2630⟩,⟨⟨Z578,Z3737,Z578,Z578⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4119 u56 56),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1958,Z2791⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3098⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z3979,Z1019,Z1019⟩,Z1693,(R Z2430 u112 112)⟩,⟨⟨Z463,Z3611,Z463,Z463⟩,⟨(R Z1186 u56 56),Z4052,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1836,Z2687⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,⟨(R u32 Z1388 32),Z4137,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u71 Z1999 71),Z2820⟩,⟨⟨(R u1 Z798 1),(R Z3906 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2257,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3930,Z863,Z863⟩,Z1549,(R u105 Z2309 105)⟩,⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4003,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1742,Z2547⟩,⟨⟨Z506,Z3654,Z506,Z506⟩,⟨(R Z1293 u58 58),Z4075,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1881,Z2736⟩,⟨⟨(R u70 Z670 70),Z3823,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1434,(R Z4164 u56 56),Z1434,Z1434⟩,(R u121 (R u105 Z2098 105) 121),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z3947,Z911,Z911⟩,(R Z1585 u96 96),(R Z2379 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3545,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4020,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1774,(R Z2593 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3710,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1336,Z4106,Z1336,Z1336⟩,(R u6 Z1921 6),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z704 7),Z3863,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2148 105),Z2908⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3405,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,Z3967,Z962,Z962⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨Z434,Z3577,Z434,Z434⟩,⟨(R u71 Z1148 71),(R Z4038 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,(R Z2643 u113 113)⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,⟨(R u32 Z1376 32),Z4123,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u7 Z1968 7),Z2796⟩,⟨⟨(R u48 Z746 48),Z3885,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1493 32),(R u105 Z2198 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1028 u5 5),Z3983,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1701,(R u48 Z2444 48)⟩,⟨⟨Z471,Z3616,Z471,Z471⟩,⟨(R u57 Z1223 57),Z4057,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1846,(R Z2697 u84 84)⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1392 32),Z4148,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u71 Z2004 71),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z806 1),Z3910,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1530 u96 96),Z2264,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3934,Z878,Z878⟩,Z1560,(R u105 Z2320 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3512,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4007 u56 56),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z516,Z3663,Z516,Z516⟩,⟨Z1307,Z4080,Z1307,Z1307⟩,Z1890,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3833,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1445,(R u121 (R u105 Z2106 105) 121),Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3951,Z921,Z921⟩,(R u32 Z1593 32),(R u48 Z2384 48)⟩,⟨⟨(R u65 Z399 65),Z3555,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4025,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1780,Z2613⟩,⟨⟨Z561,Z3716,Z561,Z561⟩,⟨(R Z1346 u59 59),Z4110,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1940 70),Z2782⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),Z2156,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z974 u52 52),(R Z3971 u56 56),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1659 1),Z2419⟩,⟨⟨Z443,Z3589,Z443,Z443⟩,⟨(R u71 Z1155 71),(R Z4043 u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1824 u44 44) u52 52),Z2674⟩,⟨⟨(R Z601 u5 5),Z3760,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u32 Z1380 32),(R Z4128 u56 56),(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u7 Z1976 7),Z2802⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3897,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1499,(R u105 Z2207 105),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,Z1710,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨(R u57 Z1231 57),Z4061,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1850,Z2701⟩,⟨⟨Z633,Z3792,Z633,Z633⟩,⟨Z1399,Z4152,Z1399,Z1399⟩,(R u48 Z2016 48),Z2834⟩,⟨⟨Z814,Z3916,Z814,Z814⟩,(R u32 Z1535 32),(R Z2271 u112 112),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3301 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3921,Z845,Z845⟩,(R u32 Z1540 32),(R (R (R Z2299 u41 41) u46 46) u61 61)⟩,⟨⟨(R u71 Z302 71),Z3458,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,(R u57 Z2497 57)⟩,⟨⟨Z490,Z3641,Z490,Z490⟩,⟨Z1269,Z4067,Z1269,Z1269⟩,Z1864,Z2713⟩,⟨⟨(R u6 Z647 6),Z3810,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1422 u84 84) u96 96),Z4157,(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩,Z2049,Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z897 u84 84),Z3940,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1576,Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4012,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2580⟩,⟨⟨Z526,Z3690,Z526,Z526⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4086 u56 56),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1903 u69 69),Z2759⟩,⟨⟨(R u7 Z691 7),Z3841,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u61 61),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2888⟩⟩,⟨⟨⟨Z162,Z3380,Z162,Z162⟩,⟨Z942,Z3958,Z942,Z942⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2389 48)⟩,⟨⟨Z421,Z3566,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4030,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,(R Z2620 u59 59)⟩,⟨⟨Z575,Z3724,Z575,Z575⟩,⟨Z1365,Z4116,Z1365,Z1365⟩,(R u70 Z1950 70),Z2787⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1485 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3425,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1006,Z3976,Z1006,Z1006⟩,(R u65 Z1679 65),Z2425⟩,⟨⟨Z457,Z3602,Z457,Z457⟩,⟨(R u32 Z1165 32),Z4048,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1830,Z2681⟩,⟨⟨Z610,Z3775,Z610,Z610⟩,⟨Z1385,Z4134,Z1385,Z1385⟩,(R u71 Z1993 71),Z2817⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3903,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1514,Z2251,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3927,Z856,Z856⟩,Z1545,Z2304⟩,⟨⟨(R u71 Z310 71),Z3491,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,Z1733,(R u57 Z2505 57)⟩,⟨⟨Z499,Z3651,Z499,Z499⟩,⟨Z1277,Z4072,Z1277,Z1277⟩,(R Z1875 u5 5),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1428,Z4161,Z1428,Z1428⟩,(R Z2063 u112 112),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3944,Z903,Z903⟩,(R Z1582 u96 96),(R Z2376 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3530,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3696,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1322,Z4102,Z1322,Z1322⟩,(R u6 Z1912 6),Z2770⟩,⟨⟨(R u7 Z700 7),Z3860,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3386,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z949 u84 84),Z3962,(R Z949 u84 84),(R Z949 u84 84)⟩,(R (R u32 Z1613 32) u64 64),Z2394⟩,⟨⟨Z428,Z3572,Z428,Z428⟩,⟨(R u71 Z1139 71),(R Z4034 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2639⟩,⟨⟨Z579,Z3739,Z579,Z579⟩,⟨(R Z1373 u123 123),Z4120,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1962 7),Z2792⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,Z1490,(R (R Z2195 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z3980,Z1022,Z1022⟩,Z1695,(R Z2431 u112 112)⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨(R (R Z1210 u84 84) u96 96),Z4053,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z1837,Z2690⟩,⟨⟨Z619,Z3782,Z619,Z619⟩,⟨Z1389,Z4138,Z1389,Z1389⟩,(R u71 Z2000 71),Z2821⟩,⟨⟨(R u1 Z800 1),Z3907,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1526,Z2258,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,(R Z3931 u56 56),Z866,Z866⟩,Z1550,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3508,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4004,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1743,Z2551⟩,⟨⟨Z507,Z3656,Z507,Z507⟩,⟨(R Z1294 u58 58),Z4076,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1883,Z2742⟩,⟨⟨(R u70 Z673 70),Z3824,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1439,Z4165,Z1439,Z1439⟩,(R u121 (R u105 Z2100 105) 121),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3948,Z913,Z913⟩,(R u32 Z1588 32),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3546,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4021,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1775,Z2594⟩,⟨⟨Z556,Z3712,Z556,Z556⟩,⟨Z1339,Z4107,Z1339,Z1339⟩,(R u6 Z1924 6),(R Z2779 u56 56)⟩,⟨⟨(R u7 Z706 7),Z3864,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2150 105),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3410,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z3968,Z963,Z963⟩,(R u1 Z1650 1),Z2399⟩,⟨⟨Z437,Z3578,Z437,Z437⟩,⟨(R u71 Z1150 71),(R Z4039 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z593,Z3757,Z593,Z593⟩,⟨Z1377,Z4125,Z1377,Z1377⟩,(R u7 Z1971 7),Z2797⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3886,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1494 32),(R u105 Z2200 105),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3439,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z3984,Z1034,Z1034⟩,Z1704,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z472,Z3617,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4058,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,(R Z2698 u84 84)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1393 32),(R Z4149 u56 56),(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2005,(R Z2830 u56 56)⟩,⟨⟨(R u1 Z808 1),Z3911,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1531 u96 96),Z2265,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z880,Z3935,Z880,Z880⟩,Z1571,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3514,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4008 u56 56),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z519,Z3665,Z519,Z519⟩,⟨Z1309,Z4081,Z1309,Z1309⟩,Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3835,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1449,(R u121 (R u105 Z2107 105) 121),Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3373,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3952,Z924,Z924⟩,(R u32 Z1595 32),(R u48 Z2385 48)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3557,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1116 7),Z4026,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z563,Z3718,Z563,Z563⟩,⟨(R Z1347 u59 59),Z4111,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1941 70),Z2783⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2161,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z975 u52 52),(R Z3972 u56 56),(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1661 u41 41),Z2420⟩,⟨⟨Z446,Z3591,Z446,Z446⟩,⟨(R u71 Z1156 71),(R (R Z4044 u56 56) u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1825 u44 44) u52 52),Z2675⟩,⟨⟨(R Z602 u5 5),Z3761,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u32 Z1381 32),Z4129,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u7 Z1977 7),Z2803⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3898,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1500,(R u105 Z2209 105),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,Z1715,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z480,Z3629,Z480,Z480⟩,⟨(R u57 Z1232 57),Z4062,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1851,Z2703⟩,⟨⟨(R u6 Z635 6),Z3801,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1404,Z4153,Z1404,Z1404⟩,(R u48 Z2022 48),Z2835⟩,⟨⟨(R u65 Z821 65),Z3917,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1536 32),(R Z2272 u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462287 ok2462287)
