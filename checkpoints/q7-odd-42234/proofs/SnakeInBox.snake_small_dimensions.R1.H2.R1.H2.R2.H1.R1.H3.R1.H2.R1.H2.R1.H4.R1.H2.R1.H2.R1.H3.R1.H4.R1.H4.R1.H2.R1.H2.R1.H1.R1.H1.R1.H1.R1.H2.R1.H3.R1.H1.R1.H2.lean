import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224555201) (lf 155653) (lf 155653)) (node (lf 1026919682631049348) (lf 1089576) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115557171377) (lf 6510305357)) (node (node (lf 253959) (lf 3277089) (lf 253959) (lf 253959)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 1153045214564909216)) (node (node (lf 47830433718291) (lf 3293509) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608782356) (lf 15435874344) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448837) (lf 16040960235)) (node (node (lf 2214846487) (lf 3391845) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051482) (lf 138551887888456) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704933395) (lf 141303419363565))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 14630821978) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 12839492374438240485404)) (node (node (lf 927837191354318982) (lf 3457321) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 13422362641) (lf 7449468971) (lf 7449468971)) (lf 8486466157489704943750) (lf 1603336999258325028)) (node (node (lf 963870386419851398) (lf 3260747) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339772698647) (lf 131953475846196) (lf 31339772698647) (lf 31339772698647)) (lf 7449747535) (lf 132507057873069)) (node (node (lf 12819095703) (lf 3309935) (lf 12819095703) (lf 12819095703)) (node (lf 11658900734477227884572) (lf 136353804124246) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 14497259668) (lf 8892402629997261095088))) (node (node (node (lf 581639) (lf 3293453) (lf 581639) (lf 581639)) (node (lf 10920724715757726105608) (lf 1105937) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042021443) (lf 6376087631)) (node (node (lf 3422740499) (lf 3506485) (lf 3422740499) (lf 3422740499)) (node (lf 62125695688749) (lf 16107044881) (lf 62125695688749) (lf 62125695688749)) (lf 128107132035271) (lf 61029808136231)) (node (node (lf 50031738707987) (lf 3359063) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552431766) (lf 12886425658) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040845519) (lf 9298240007367613317292)) (node (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 15705342052) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 119311441649815) (lf 141303956054201))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 1053937981860438178) (lf 14227767303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 1004422578034032798)) (node (node (lf 46731190542357) (lf 3195197) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 15301640216) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 132506789404901)) (node (node (lf 237595) (lf 3211615) (lf 237595) (lf 237595)) (node (lf 136902151184567) (lf 15033958496) (lf 136902151184567) (lf 136902151184567)) (lf 132505178595533) (lf 131407411994799)) (node (node (lf 55528088969251) (lf 3408255) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372703) (lf 136904298930377) (lf 8389500989)))) (node (node (node (node (lf 286727) (lf 141303419248833) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 12214902838) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728433) (lf 8389353557)) (node (node (lf 647199) (lf 3195173) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 196625) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 6913040483)) (node (node (lf 47832446984211) (lf 3227975) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447589) (lf 16912449576) (lf 103916265447589) (lf 103916265447589)) (lf 7315497029) (lf 1941613)) (node (node (lf 4228112411) (lf 3539301) (lf 4228112411) (lf 4228112411)) (node (lf 12819341499) (lf 125358553464916) (lf 12819341499) (lf 12819341499)) (lf 6107586627) (lf 132507192074449))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 1035927981061849222) (lf 15301910628) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5033746499) (lf 1826911)) (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 14362001425) (lf 11879702699) (lf 11879702699)) (lf 44535120453641) (lf 130307766132901)) (node (node (lf 18143619768329) (lf 3178833) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 12886392886) (lf 34638307581975) (lf 34638307581975)) (lf 7449731143) (lf 139104396091621)) (node (node (lf 1318945) (lf 3441009) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 126458467762266) (lf 139101174472891) (lf 139101174472891)) (lf 1761367) (lf 811091))) (node (node (node (lf 1630343) (lf 3244303) (lf 1630343) (lf 1630343)) (node (lf 32438747488291) (lf 327687) (lf 32438747488291) (lf 32438747488291)) (lf 55531042086981) (lf 105784551419033653416149022)) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126800) (lf 16912449553) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128107668906181) (lf 1612349146650951718)) (node (node (lf 87421711769747) (lf 3490135) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772813337) (lf 119859250413626) (lf 31339772813337) (lf 31339772813337)) (lf 53331750412361) (lf 62129856897071)) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148527) (lf 15705358438) (lf 34638576148527) (lf 34638576148527)) (lf 118761685827734) (lf 140754200232120))) (node (node (node (lf 1417361) (lf 3408153) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 8412670170696942895236) (lf 6510223393)) (node (node (lf 83418980732527781374738436) (lf 3211583) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840787) (lf 16643981336) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 4093878293) (lf 3375457) (lf 4093878293) (lf 4093878293)) (node (lf 136352328261814) (lf 16107700336) (lf 136352328261814) (lf 136352328261814)) (lf 123709085556937) (lf 1076488969238724782)) (node (node (lf 55528894308389) (lf 3539327) (lf 55528894308389) (lf 55528894308389)) (lf 864796144299327646) (lf 1117015867454570696) (lf 140754468831420)))) (node (node (node (node (lf 9518817198302440767492) (lf 1157563658807279808) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 1572997) (lf 56628003266595) (lf 56628003266595)) (lf 141300197695649) (lf 6510256205)) (node (node (lf 1433745) (lf 3211559) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 12080021521) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 6913024035)) (node (node (lf 84023517546408279781031942) (lf 3408201) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 68727060930637)) (node (node (lf 6375858207) (lf 3457383) (lf 6375858207) (lf 6375858207)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (lf 5704933445) (lf 132507057856689))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 31338833174565) (lf 1917061) (lf 31338833174565) (lf 31338833174565)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 15033171985) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 129757943210148)) (node (node (lf 10330428900450345598996) (lf 3342673) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11437260579666835849238) (lf 119858981978166) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448519) (lf 139104396091565)) (node (node (lf 106113677910173) (lf 3391859) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138589) (lf 138553095848026) (lf 106115557138589) (lf 106115557138589)) (lf 52232641372183) (lf 2039929))) (node (node (node (lf 79791760605864921497911300) (lf 3391763) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218878664867) (lf 12214255623) (lf 96218878664867) (lf 96218878664867)) (lf 112713432342723) (lf 123710025162959)) (node (node (lf 84672462880915) (lf 3211577) (lf 84672462880915) (lf 84672462880915)) (node (lf 864788446912544912) (lf 12214255640) (lf 864788446912544912) (lf 864788446912544912)) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 120407060603027) (lf 3440987) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136281) (lf 15704997946) (lf 66524279136281) (lf 66524279136281)) (lf 62127843418185) (lf 7449927727)) (node (node (lf 6644129827) (lf 3391869) (lf 6644129827) (lf 6644129827)) (node (lf 4228341791) (lf 16108044400) (lf 4228341791) (lf 4228341791)) (lf 119311441764553) (lf 2072811))) (node (node (node (lf 1679493) (lf 3522841) (lf 1679493) (lf 1679493)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 43435608825923) (lf 123710025179297)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661834789) (lf 12482723880) (lf 33538661834789) (lf 33538661834789)) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 10537361557) (lf 3490145) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399019) (lf 117661166649416) (lf 34638710399019) (lf 34638710399019)) (lf 8265082710607389065360) (lf 62129856716849)) (node (node (lf 88255274414894044026257412) (lf 1106053) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691421873) (lf 6107586587) (lf 25636356158)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 14228168788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595545760) (lf 8389402653)) (node (node (lf 1695879) (lf 3326247) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 12482723857) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 55531981545509)) (node (node (lf 118209782210711) (lf 3539273) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366241058964) (lf 123157382692916) (lf 103366241058964) (lf 103366241058964)) (lf 1062963875027697860) (lf 13429734148748914294828)) (node (node (lf 14966595743) (lf 3309933) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860061) (lf 125358687682646) (lf 68723570860061) (lf 68723570860061)) (lf 1531270608053633044) (lf 141303419314353))) (node (node (node (lf 1105927) (lf 3178765) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 16644087928) (lf 26940786647049) (lf 26940786647049)) (lf 1613893) (lf 6510338079)) (node (node (lf 1812111379) (lf 3375413) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 15435874321) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 1892455)) (node (node (lf 1269787) (lf 3424597) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 15704965174) (lf 105015642742935) (lf 105015642742935)) (lf 14966972619) (lf 9298240007368016167084)) (node (node (lf 864779649745649808) (lf 3539315) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 139100905971885) (lf 131956428636256) (lf 139100905971885) (lf 139100905971885)) (lf 1540282755446259734) (lf 25233924152))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 1572871) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 1008928926708973774)) (node (node (lf 29139004465171) (lf 3440955) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 14227767320) (lf 3691421747) (lf 3691421747)) (lf 1486230763086635074) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 3277149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279021593) (lf 13423345736) (lf 66524279021593) (lf 66524279021593)) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405495) (lf 138554572243056) (lf 106115691405495) (lf 106115691405495)) (lf 136903762043081) (lf 1925307))) (node (node (node (lf 918828892453732484) (lf 3277083) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234853) (lf 1916935) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 141302345441489)) (node (node (lf 954848892909928580) (lf 3178821) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339638464533) (lf 14362001448) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398212802) (lf 1080992019110461640)) (node (node (lf 12684861589) (lf 3228003) (lf 12684861589) (lf 12684861589)) (node (lf 34638576115739) (lf 126457259802696) (lf 34638576115739) (lf 34638576115739)) (lf 8855446076609772716176) (lf 13577312605488510795824)) (node (node (lf 125906229502117) (lf 1187973) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 14967070875) (lf 141304224751841))))) (node (node (node (node (node (lf 286725) (lf 141303956250849) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 12080021509) (lf 1368103) (lf 1368103)) (lf 106115557171361) (lf 8389402715)) (node (node (lf 385031) (lf 3326241) (lf 385031) (lf 385031)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 1153045214564843680)) (node (node (lf 30238650343447) (lf 3342661) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363446580124630417428) (lf 1916968) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 663629) (lf 15906726091)) (node (node (lf 4228128799) (lf 3424613) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455803985946) (lf 117661971955796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6107619411) (lf 132507192107217))) (node (node (node (lf 1597603) (lf 3326211) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 15033171973) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 12839492374438240419868)) (node (node (lf 1187857) (lf 3506473) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 13422960712) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 18143619768341) (lf 3342667) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680295) (lf 136351522422836) (lf 34638307680295) (lf 34638307680295)) (lf 5302214727) (lf 139104127639781)) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (node (lf 106115557187765) (lf 138552827412566) (lf 106115557187765) (lf 106115557187765)) (lf 118761551593620) (lf 9445818464107209818288))) (node (node (node (lf 1122439) (lf 3326221) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145800) (lf 1187975) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 46734412161093) (lf 6376087583)) (node (node (lf 5570224147) (lf 3522869) (lf 5570224147) (lf 5570224147)) (node (lf 62125695688745) (lf 16107315312) (lf 62125695688745) (lf 62125695688745)) (lf 128107668906183) (lf 1612349146651181126)) (node (node (lf 10404224882845128286226) (lf 3408215) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465886920854) (lf 109963645616186) (lf 104465886920854) (lf 104465886920854)) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808194401632412) (lf 131956697071716) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122609976533143) (lf 136904835801273))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 1053944579064430763) (lf 14228185172) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377247941) (lf 1843297)) (node (node (lf 46732801155093) (lf 3277117) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405347) (lf 15435874328) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 2214830101) (lf 3277151) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184565) (lf 15302393956) (lf 136902151184565) (lf 136902151184565)) (lf 123709085573321) (lf 1080995317913796814)) (node (node (lf 55528894275619) (lf 3441023) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309487) (lf 1008925627905638600) (lf 208915598770236)))) (node (node (node (node (lf 286739) (lf 1157563659344281824) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 12482723845) (lf 30239724216359) (lf 30239724216359)) (lf 141300197728417) (lf 6107602973)) (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (node (lf 15906250925) (lf 1187864) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 47832447049751) (lf 3260743) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (lf 893005) (lf 68727060930661)) (node (node (lf 6375596059) (lf 3359079) (lf 6375596059) (lf 6375596059)) (node (lf 12819325099) (lf 126458065109076) (lf 12819325099) (lf 12819325099)) (lf 6107586579) (lf 132507191877809))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 1035927981531652230) (lf 15435874309) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5570617411) (lf 53332690034775)) (node (node (lf 663569) (lf 3244331) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 14362484822) (lf 11879702695) (lf 11879702695)) (lf 44535120437257) (lf 128108474179749)) (node (node (lf 31338296188951) (lf 3211601) (lf 31338296188951) (lf 31338296188951)) (node (lf 11437260579666835947558) (lf 109963377180726) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 132507057823949)) (node (node (lf 53328528793625) (lf 3457393) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665325) (lf 15705260122) (lf 103916399665325) (lf 103916399665325)) (lf 52232641470535) (lf 811059))) (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702001000833058) (lf 1105960) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 16912621692) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 128107668971721) (lf 13208364209366475784230)) (node (node (lf 102815008792731) (lf 3539287) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (lf 62127843434569) (lf 7584211023)) (node (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (node (lf 34638576148511) (lf 131956831289446) (lf 34638576148511) (lf 34638576148511)) (lf 999917878962077846) (lf 136904768684216))) (node (node (node (lf 1679505) (lf 3424537) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 14630838362) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 1585320401457250336)) (node (node (lf 83418980840616371454885892) (lf 3244351) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 16912449560) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 136904835915977)) (node (node (lf 237589) (lf 3408225) (lf 237589) (lf 237589)) (node (lf 136352328261812) (lf 16644571256) (lf 136352328261812) (lf 136352328261812)) (lf 132505178579145) (lf 1974385)) (node (node (lf 55528894341157) (lf 57349) (lf 55528894341157) (lf 55528894341157)) (lf 864796144299262110) (lf 1117015867454554312) (lf 7449862207)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 13422362629) (lf 56628540137507) (lf 56628540137507)) (lf 141300197630113) (lf 8389402709)) (node (node (lf 1695889) (lf 3227943) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 12080783412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 13060754226330580041762)) (node (node (lf 100615985488019) (lf 3424585) (lf 100615985488019) (lf 100615985488019)) (node (lf 103366442524836) (lf 116560312827956) (lf 103366442524836) (lf 103366442524836)) (lf 14027432133) (lf 68727060930605)) (node (node (lf 10805829787) (lf 3506535) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (lf 5704933397) (lf 141303419347153))) (node (node (node (lf 1220741) (lf 3178761) (lf 1220741) (lf 1220741)) (node (lf 22542605918217) (lf 16107044869) (lf 22542605918217) (lf 22542605918217)) (lf 13624713411) (lf 6510338135)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 15033573472) (lf 12819226795) (lf 12819226795)) (lf 1477220814650114056) (lf 127558718357668)) (node (node (lf 10330428896601853558792) (lf 3277139) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437260579116744491030) (lf 123157516910646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966989007) (lf 139104127590605)) (node (node (lf 123705863954589) (lf 3424627) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472885) (lf 125359358771296) (lf 139101174472885) (lf 139101174472885)) (lf 1540282755446358086) (lf 3080313))) (node (node (node (lf 79174032212100) (lf 3490067) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204361732267) (lf 12214919222) (lf 129204361732267) (lf 129204361732267)) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 1220629) (lf 3227961) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 12482723864) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3178845) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638497305) (lf 131953878499386) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192781) (lf 13503521126143398363182)) (node (node (lf 87650737709102135901454371) (lf 3416479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228309039) (lf 16644915320) (lf 4228309039) (lf 4228309039)) (lf 136903762043093) (lf 2072795))) (node (node (node (lf 1417373) (lf 3162395) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 15301927012) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 141302345490641)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 1572904) (lf 33538661834773) (lf 33538661834773)) (lf 981897982156300482) (lf 136905372803273)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399003) (lf 119860189937736) (lf 34638710399003) (lf 34638710399003)) (lf 8855378520966094717072) (lf 62129722499121)) (node (node (lf 99517413499043) (lf 139269) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421857) (lf 6107521051) (lf 210014103650366)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 14362001413) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602264933595480224) (lf 8389304397)) (node (node (lf 1433759) (lf 3375401) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 12483436602) (lf 7449485359) (lf 7449485359)) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 819742003734659206) (lf 3162443) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846777897163456660) (lf 125356405981236) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 13429788193594314162220)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (node (lf 68723570810925) (lf 126458199326806) (lf 68723570810925) (lf 68723570810925)) (lf 119311307415701) (lf 132506789224625))) (node (node (node (lf 73735) (lf 3195149) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 16912449541) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 42336097181763) (lf 52232909938767)) (node (node (lf 3422724115) (lf 3391797) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 15436226662) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 61029808365639)) (node (node (lf 32437539397651) (lf 3473749) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465954168998) (lf 131953610063926) (lf 104465954168998) (lf 104465954168998)) (lf 16040714443) (lf 8855504637150434525356)) (node (node (lf 1008894837821505680) (lf 3252619) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 139100905971869) (lf 136354475212896) (lf 139100905971869) (lf 139100905971869)) (lf 12617996332616565440534) (lf 25233924152))) (node (node (node (lf 237573) (lf 3227925) (lf 237573) (lf 237573)) (node (lf 129204361715875) (lf 1572999) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 1008928926708973726)) (node (node (lf 46731190509587) (lf 3506491) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959857203) (lf 14362001432) (lf 3959857203) (lf 3959857203)) (lf 1486237360290627659) (lf 127558852591782)) (node (node (lf 1286173) (lf 3293533) (lf 1286173) (lf 1286173)) (node (lf 11511308765289750265880) (lf 14228652116) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 101553901350691461298487312) (lf 132507192058063)) (node (node (lf 93469629776035) (lf 3539325) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115691405487) (lf 138555109113976) (lf 106115691405487) (lf 106115691405487)) (lf 123709622493385) (lf 1794235))) (node (node (node (lf 253969) (lf 3178785) (lf 253969) (lf 253969)) (node (lf 7315365933) (lf 1917063) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 123709622460577)) (node (node (lf 954862087519248516) (lf 3195205) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 33538661720085) (lf 14630469672) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 1117020816129425608)) (node (node (lf 846764701413228692) (lf 3309923) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638576050203) (lf 15705112648) (lf 34638576050203) (lf 34638576050203)) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 810742502000967812) (lf 196613) (lf 810742502000967812) (lf 810742502000967812)) (lf 141300197744825) (lf 14698504347) (lf 141304224751809))))) (node (node (node (node (node (lf 548869) (lf 141303956250817) (lf 548869) (lf 548869)) (node (lf 25841275035683) (lf 12080685108) (lf 25841275035683) (lf 25841275035683)) (lf 141300197728441) (lf 6510305309)) (node (node (lf 647175) (lf 3359011) (lf 647175) (lf 647175)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 98531217821735768159698950) (lf 9445746397715736690848)) (node (node (lf 47830836387863) (lf 3162439) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464594523139899412) (lf 16107044904) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315529805) (lf 15906726059)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (node (lf 11584825526706189451290) (lf 119860995244116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5839151171) (lf 132507192107185))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 819750800901554310) (lf 15033475168) (lf 819750800901554310) (lf 819750800901554310)) (lf 5570601027) (lf 12839492371139302883356)) (node (node (lf 139273) (lf 3522857) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 14227767313) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 1603340847750348836)) (node (node (lf 13745439023113) (lf 3359055) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680279) (lf 138550545711156) (lf 34638307680279) (lf 34638307680279)) (lf 7449731147) (lf 130307900350669)) (node (node (lf 14966841503) (lf 3375473) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187757) (lf 123159932829786) (lf 106115557187757) (lf 106115557187757)) (lf 14295793812) (lf 9445818464106941382832))) (node (node (node (lf 1237127) (lf 3162383) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218129416) (lf 196615) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530505183301) (lf 6376054863)) (node (node (lf 3422773267) (lf 3359031) (lf 3422773267) (lf 3422773267)) (node (lf 62125695672361) (lf 16643981329) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013061) (lf 1612349146651181094)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 7584211047)) (node (node (lf 3422855203) (lf 3473785) (lf 3422855203) (lf 3422855203)) (node (lf 9298010295745849426076) (lf 136354743648356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122060287959238) (lf 140754200363224))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 1053944578930204834) (lf 14362001415) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7822338331541218279556) (lf 6510338129)) (node (node (lf 46732801187861) (lf 3309885) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405331) (lf 1916952) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 128108608659657)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (node (lf 105565532897460) (lf 15436611686) (lf 105565532897460) (lf 105565532897460)) (lf 132505178595529) (lf 1080995317913796782)) (node (node (lf 29140078370853) (lf 3473791) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309471) (lf 1117015867454570708) (lf 17249050861)))) (node (node (node (node (lf 548883) (lf 1157563659344281792) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 12483338298) (lf 56628003282983) (lf 56628003282983)) (lf 106115288670369) (lf 8389353549)) (node (node (lf 9961593105864873607174) (lf 3309861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 327697) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 6778806307)) (node (node (lf 84022336846697872777953286) (lf 3342663) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 102266661453876) (lf 101716973625493) (lf 101716973625493)) (lf 14027432139) (lf 62129722662989)) (node (node (lf 4228112407) (lf 3408231) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844155546) (lf 15705210964) (lf 855787295844155546) (lf 855787295844155546)) (lf 102157552558725185994768402) (lf 141303419347177))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 15436128358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644359235) (lf 53332690034767)) (node (node (lf 1187977) (lf 3260715) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 1477224663142154308) (lf 130307497435301)) (node (node (lf 84626873552489231146975240) (lf 3244369) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11437260579666835947542) (lf 116560447045686) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100949364644900102929465414) (lf 132507057823917)) (node (node (lf 10625473221738958618640) (lf 3482023) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399665309) (lf 131956025983066) (lf 103916399665309) (lf 103916399665309)) (lf 52232641470487) (lf 679987))) (node (node (node (lf 79790579942186610048679940) (lf 3293455) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1342097980676988962) (lf 12080021511) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 327704) (lf 132504104607919) (lf 132504104607919)) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 120407194837147) (lf 3359067) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772715033) (lf 125356808634426) (lf 31339772715033) (lf 31339772715033)) (lf 62128917192783) (lf 7584210991)) (node (node (lf 6644097059) (lf 3219847) (lf 6644097059) (lf 6644097059)) (node (lf 4228341815) (lf 136354877866086) (lf 4228341815) (lf 4228341815)) (lf 122060220711062) (lf 1153058409375531192))) (node (node (node (lf 1286277) (lf 3473689) (lf 1286277) (lf 1286277)) (node (lf 4094009387) (lf 15033171975) (lf 4094009387) (lf 4094009387)) (lf 8412670172896167501956) (lf 123710025179345)) (node (node (lf 83418980840616371656237060) (lf 3277119) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 12080021544) (lf 31339638579237) (lf 31339638579237)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 499741) (lf 3440993) (lf 499741) (lf 499741)) (node (lf 1531963) (lf 16913006716) (lf 1531963) (lf 1531963)) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 88253503491431971867082756) (lf 1105925) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 860289795624386718) (lf 1794139) (lf 25636487262)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 13422862408) (lf 56628540203047) (lf 56628540203047)) (lf 7121298999747529801888) (lf 6510256157)) (node (node (lf 1302663) (lf 3260711) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 12214255633) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 1876069)) (node (node (lf 118208171532435) (lf 3457353) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366442524820) (lf 117659824472116) (lf 103366442524820) (lf 103366442524820)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 10805829783) (lf 3539303) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (lf 46734814781461) (lf 132507057660081))) (node (node (node (lf 1351813) (lf 3211529) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 16107217008) (lf 26940786663433) (lf 26940786663433)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 1204243) (lf 3244337) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 15301640209) (lf 16040452267) (lf 16040452267)) (lf 1477224663142154248) (lf 129757741613220)) (node (node (lf 10330428900450345598984) (lf 3375445) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015777091735) (lf 125356540198966) (lf 105015777091735) (lf 105015777091735)) (lf 16040730831) (lf 139104127590573)) (node (node (lf 123708011454623) (lf 3473779) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472877) (lf 126458870415456) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446358038) (lf 25233924152))) (node (node (node (lf 237585) (lf 3522835) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 122610245099727)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 1080969475564880016) (lf 1572888) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 8560262142083443753096) (lf 130857454854342)) (node (node (lf 120407194820755) (lf 3195229) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192777) (lf 132507192090855)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (node (lf 4228309023) (lf 16913350780) (lf 4228309023) (lf 4228309023)) (lf 123709622509769) (lf 2072763))) (node (node (node (lf 1679517) (lf 3195163) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 123710025113761)) (node (node (lf 117110136348821) (lf 3359043) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 13422362664) (lf 29140480991253) (lf 29140480991253)) (lf 1053955576194228418) (lf 9150666052579048063176)) (node (node (lf 10805813397) (lf 3162467) (lf 10805813397) (lf 10805813397)) (node (lf 33539064487963) (lf 123158724870216) (lf 33539064487963) (lf 33539064487963)) (lf 8855446076609906966672) (lf 1657386792662171728)) (node (node (lf 125905692565667) (lf 1187845) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744829) (lf 12765570287405265141786) (lf 210014103650366)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 14362386518) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933327044768) (lf 8389304349)) (node (node (lf 1695903) (lf 3408169) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1572881) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 1603340847750594628)) (node (node (lf 963857191810515078) (lf 3195211) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (lf 5436465223) (lf 132507057873125)) (node (node (lf 12819095707) (lf 3162479) (lf 12819095707) (lf 12819095707)) (node (lf 68723570810909) (lf 15705227350) (lf 68723570810909) (lf 68723570810909)) (lf 14497259716) (lf 9445818464107210014928))) (node (node (node (lf 188423) (lf 3244301) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 16912523388) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 46734143692867) (lf 6376087639)) (node (node (lf 5570207763) (lf 3424565) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 1916945) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 61029808365607)) (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465954168982) (lf 136351656640566) (lf 104465954168982) (lf 104465954168982)) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 1008911880453062800) (lf 3375481) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7084401006900703232156) (lf 138553498501216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122610110881991) (lf 141303956185305))) (node (node (node (lf 368645) (lf 3277077) (lf 368645) (lf 368645)) (node (lf 129205167055019) (lf 13422362631) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 1008928926708908190)) (node (node (lf 46732801122323) (lf 3522875) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 14630469656) (lf 3557187619) (lf 3557187619)) (lf 1486237360156401730) (lf 1071984270166769830)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (node (lf 106115288719541) (lf 14362869846) (lf 106115288719541) (lf 106115288719541)) (lf 114912858317001) (lf 132507192058031)) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 136904298930389) (lf 138554170359994))) (node (node (node (lf 385041) (lf 3211553) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 16107044871) (lf 97318390292645) (lf 97318390292645)) (lf 56630687883331) (lf 1153045214564909264)) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 15033172008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 630859) (lf 1117024664621465800)) (node (node (lf 1302559) (lf 3342691) (lf 1302559) (lf 1302559)) (node (lf 32439015923739) (lf 131954818023496) (lf 32439015923739) (lf 32439015923739)) (lf 6107603027) (lf 1657386792661942320)) (node (node (lf 1026915284114751620) (lf 1089560) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691323553) (lf 122060489179290) (lf 141304224686305))))) (node (node (node (node (node (lf 155655) (lf 141303956119745) (lf 155655) (lf 155655)) (node (lf 30239321546787) (lf 12214255621) (lf 30239321546787) (lf 30239321546787)) (lf 106115557105825) (lf 6107603021)) (node (node (lf 385055) (lf 3391779) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 1153045214162190496)) (node (node (lf 47832447000599) (lf 3211591) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464596172608667668) (lf 16643981352) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 630853) (lf 1071986469458493610)) (node (node (lf 2080595991) (lf 3506533) (lf 2080595991) (lf 2080595991)) (node (lf 11584834533905444192282) (lf 123159530176596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5839151123) (lf 141303419363561))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 15301640197) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644342851) (lf 12839492374437837766684)) (node (node (lf 270353) (lf 3162411) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 14228267092) (lf 7449600047) (lf 7449600047)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 31337759301653) (lf 3457359) (lf 31337759301653) (lf 31337759301653)) (node (lf 30239992635415) (lf 102266795671606) (lf 30239992635415) (lf 30239992635415)) (lf 6375989319) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 3408241) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187741) (lf 125358956118106) (lf 106115557187741) (lf 106115557187741)) (lf 118761551593620) (lf 9445818463007429755056))) (node (node (node (lf 1368199) (lf 3211535) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1105944) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 6376054815)) (node (node (lf 5570256915) (lf 3408183) (lf 5570256915) (lf 5570256915)) (node (lf 11215841098488869093392) (lf 16644186232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107132035269) (lf 1612345298024710182)) (node (node (lf 10404369013426501156891) (lf 3473751) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 31339772813353) (lf 117660227125306) (lf 31339772813353) (lf 31339772813353)) (lf 62127843434573) (lf 62129856897103)) (node (node (lf 6644080675) (lf 3506553) (lf 6644080675) (lf 6644080675)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (lf 122060287959190) (lf 140754200363192))) (node (node (node (lf 9887797121271134814212) (lf 3375385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064422562) (lf 14362402902) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412634141899923931268) (lf 6510338081)) (node (node (lf 83417800140907063963435012) (lf 3162431) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 16107044888) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 270365) (lf 3342687) (lf 270365) (lf 270365)) (node (lf 136351858475188) (lf 1917120) (lf 136351858475188) (lf 136351858475188)) (lf 132506252353743) (lf 1080995317913600174)) (node (node (lf 55528357437477) (lf 3506559) (lf 55528357437477) (lf 55528357437477)) (lf 864796144299327662) (lf 1117012018962530504) (lf 16980484285)))) (node (node (node (node (lf 548899) (lf 1157563659344150720) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 1572869) (lf 56628540153895) (lf 56628540153895)) (lf 141300197695665) (lf 8389353501)) (node (node (lf 1302673) (lf 3162407) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 1187880) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 84023517438318590189256710) (lf 3375433) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 12886376500) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 62129722662957)) (node (node (lf 6375596055) (lf 3424615) (lf 6375596055) (lf 6375596055)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (lf 1744981) (lf 132507057856721))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 1916933) (lf 26940786663461) (lf 26940786663461)) (lf 97322144410151951708749891) (lf 6510338139)) (node (node (lf 1319057) (lf 3309867) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 14630920282) (lf 16040468655) (lf 16040468655)) (lf 12101424440460528091144) (lf 129757943210180)) (node (node (lf 10330320810210796666888) (lf 3293521) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11437233557518980268054) (lf 117659958689846) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448523) (lf 139104396091597)) (node (node (lf 10625756950164884652048) (lf 3359091) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557138605) (lf 136354072559706) (lf 106115557138605) (lf 106115557138605)) (lf 47834326425623) (lf 203416228479026))) (node (node (node (lf 79791760533807327459983364) (lf 3326223) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1342104577880981547) (lf 12080701492) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 97926681115943859833552900) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3522871) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 12080021528) (lf 132504104607917) (lf 132504104607917)) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 3391835) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136297) (lf 126456320278586) (lf 66524279136297) (lf 66524279136297)) (lf 53331750395977) (lf 7449927759)) (node (node (lf 3422904355) (lf 3375485) (lf 3422904355) (lf 3422904355)) (node (lf 4228341807) (lf 138553901154406) (lf 4228341807) (lf 4228341807)) (lf 123709622509781) (lf 1153058409375531192))) (node (node (node (lf 1417349) (lf 3490073) (lf 1417349) (lf 1417349)) (node (lf 7315234859) (lf 15033491552) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 141302345490649)) (node (node (lf 99516339626131) (lf 3309887) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579221) (lf 12214255656) (lf 31339638579221) (lf 31339638579221)) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 10805813403) (lf 3473761) (lf 10805813403) (lf 10805813403)) (node (lf 34638710399027) (lf 116561655005256) (lf 34638710399027) (lf 34638710399027)) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 88255274378863047984037892) (lf 1089543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691421881) (lf 6376087579) (lf 25636487230)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 14227767301) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602264933595545776) (lf 8389402701)) (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 12215001142) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 118209782145171) (lf 3490121) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167217803412) (lf 119858847760436) (lf 101167217803412) (lf 101167217803412)) (lf 15906480325) (lf 68726792429613)) (node (node (lf 12819112095) (lf 3244397) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860077) (lf 123159664394326) (lf 68723570860077) (lf 68723570860077)) (lf 5704818709) (lf 141303419314385))) (node (node (node (lf 1613957) (lf 3227913) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 16643981317) (lf 31339370061861) (lf 31339370061861)) (lf 111063963566275) (lf 6510338127)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 15302008932) (lf 12819226791) (lf 12819226791)) (lf 1477224663142137864) (lf 1062977070777794724)) (node (node (lf 10330428900450345582600) (lf 3391829) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (lf 13893198023) (lf 9298240007368016167116)) (node (node (lf 123708011454621) (lf 3506547) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472861) (lf 15705309280) (lf 139101174472861) (lf 139101174472861)) (lf 1540278906820018198) (lf 25233924152))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 1080969475564863632) (lf 13422362648) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 50033081278531) (lf 130857454854310)) (node (node (lf 837756402579759250) (lf 3244381) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119897) (lf 138550948364346) (lf 66524279119897) (lf 66524279119897)) (lf 101553310987325458780586000) (lf 132507192090831)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (node (lf 11732412989545260630046) (lf 136355548954736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 136904298930391) (lf 1925339))) (node (node (node (lf 1679533) (lf 3244315) (lf 1679533) (lf 1679533)) (node (lf 4094009381) (lf 15436144742) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 141302345490593)) (node (node (lf 810733704834072708) (lf 3457347) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33538930286629) (lf 14227767336) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173398221003) (lf 1117024664621465828)) (node (node (lf 12684894365) (lf 3195235) (lf 12684894365) (lf 12684894365)) (node (lf 33539064422427) (lf 125357748158536) (lf 33539064422427) (lf 33539064422427)) (lf 8855446076609906933904) (lf 1657386792662171696)) (node (node (lf 125906229436579) (lf 1089553) (lf 125906229436579) (lf 125906229436579)) (lf 106115691389105) (lf 14967070923) (lf 141304224751857)))) (node (node (node (node (lf 1335443) (lf 3260675) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (lf 9445602263833815416992) (lf 12839366270349736509468)) (node (node (lf 1695919) (lf 3424553) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1573009) (lf 4228243499) (lf 4228243499)) (lf 8486466154191170060422) (lf 1603340847750594596)) (node (node (lf 963870385950048390) (lf 3244363) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638441930775) (lf 15704948788) (lf 34638441930775) (lf 34638441930775)) (lf 6376005711) (lf 132507057873101)) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (node (lf 11658617006051033448476) (lf 131955757547606) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 118761551593620) (lf 9445818464107210014896))) (node (node (node (lf 319495) (lf 3260685) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 1187847) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55530236715075) (lf 52232909938719)) (node (node (lf 1812127763) (lf 3473717) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1917073) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 56631493189671)) (node (node (lf 50031738740763) (lf 3539285) (lf 50031738740763) (lf 50031738740763)) (node (lf 101167352037526) (lf 138550679928886) (lf 101167352037526) (lf 101167352037526)) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 126459138850916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122610110881943) (lf 141303956185273))) (node (node (node (lf 630789) (lf 3162391) (lf 630789) (lf 630789)) (node (lf 837765199746654370) (lf 13422878792) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 1008928926440472734)) (node (node (lf 29139004497941) (lf 3178813) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 15033171992) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 130857387475110)) (node (node (lf 4093878299) (lf 3162463) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297269) (lf 14631305306) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573325) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372719) (lf 136903762026697) (lf 2072701))) (node (node (node (lf 647185) (lf 3244321) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 16107233392) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 1013431976446263456)) (node (node (lf 30238247673875) (lf 3260741) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608782372) (lf 15301640232) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497035) (lf 1117024664621449416)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455804051498) (lf 136352864600136) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5704933443) (lf 1657386792527724592)) (node (node (lf 1026919682161262724) (lf 327685) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 141300197744801) (lf 6510305365) (lf 141304224686273))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x209c653c9bf0f6d32961da80789947320c3db4ca1990a1eda64fc7b9137e274c45d8302993b20b449e4c9b8ff61f2264cc46f0b91325e3508c958b3226164c289ad1275324e2cc8303192324f4647c973118132364888c8b93a624da644cc81121d321e60588be990b1fbc641c9bd1903277c4ee4c758d1231d263fc70b144d31f661789bc98eb00bc01686a118cf305c3dc4c559382312e4e189a8915b22b40a24bdf88f21b0a492c6890d41224e48a8821935a271226ec9bb11250bf63fd824b86c21f1a002c24b040604ac0c380fd00b627cc0168029000227ac17e8107140e001451b8821048a226c44e8831104e277445d89251416050c26e88750686146c40c83c7108e023415287ee924b30f463d8a0292430b6c18148218406281c63a8297187a280c02d89f3000227ac410808d108e206443a814305b631c462a890b86fe225641888d489bb13741a148218a36283c31dc9f513da0d841a083e107be0282002c12b005a00a40028c4a89bb27d44f683e507c60282002c29705fa041c095818700b627cc001800113d600140468845108e212440a8819103a21ec43a88930f76051410d89bd106225044ee858300b627cc0d7862b0b661b043f64005830e18ec002805f906226f43dc4005852e061c02f805d00b627cc0028001124a250462b814510e621e440a882110f622c449081af05921d1c26e8bde8c770a5c02d8003000227ac10d8891103221d43dd8145137a160c31d8831128227741bbc5b30a521fb217ec24b040604ac0c380fd00b600b4014800113d60bf4503811110be21844318865102a206440e882110ea212444a890b028605141bb8a37187a280c63d88bb104e2274633824498f70b6c63cc02d00560c0a63bc3610f91319e1018c3d14060b6c4f989eb052e02346388c551062319c63ac3c7068231ce1b08a0e98e30afc0d4838f072a283c51d83610ff6107a633c2bf035223544ee837f071e283c1b08c67083d17ce2488c4c86ef286c4f9802d005227ac1bb820d011a17cc625c2450c5b312c45045f3916221ec3dd89bd138a20c44158925122a30dc509805d00b627cc0d782c90c5a1d1c2a685f30bfe14b450b846f189931be3778c4588c213521bbca1b040600bc0168029000a000c4f58a2b04360ddc0458297142612141228c3f8966242663488a285fb286c12582030256061c1938329041e082c5158c3f121228dc61a8a1300b627cc0178029000a27ac62282bf035200b40158c37121e2444418882711aa277445d8c6f06fe0bf45058a03141e319c1d18363083d31be15f81a9005a00ac1c78a0f18ce107c636c3630606280a635c6e30f89319e4028a330e961fba484c0fd030e04ac101820b041e28ac50d83771426319c4f9802f005200144f5808d1092207448487bb090a271c2598c69905a245a633c12b186e2454625c82b138a1ee21bbc02f005a00ac1bb8491137e31344138a17126e26042cc87a90d42312a632c8b918c720c44ee87ee98c3177c3e24c5f88fe16cc29586c298bb16cc3fa8c5b928a270c4f14c5186c6312640287c6987f286c51589f3005e00b4014800513d6091445088a3105620b44e2891706ee284c61b84b3011a12141bec84906f726ec4844377986a314a125c187053a092c1bb837d040604ac07e805d00b627cc001800113d630fc0a2837b140e312450d8c5118aa20c44a08c5718870234621884698b3284c23d84b298af160c31d847f0b653156016802b117226f417e8a03187a314e3dc8a3698a30a7402e800313d6086c621889098930a7402e8003000227ac2d4811110c2310e40c88a904990dee02d818700020a741258c3f028a0dec101812b01fa27cc017802b005200144f58107041e286c5158c43146e31240468849103a24243dd8485137e2714413882b126e24542598a130922313450b8c4f8afa1662626c5d10b9131260838a1b041e28ac09580fd0f7626f44e288311056277448a8c371426124462487f09897289c37286da989318a431685cb0baa288a623c7b9182b305445d4c43943628ac125837b00b627cc0178029000a27ac61a8a131886311604688451092205440e887b12121214259890f106227740d786670fe1310e02e805b13e6000c61b890f1062277412688a7102a21ec0d7862d0fe130de0178029186d31062be8a16987f0a7402e8003115b21e441088ad049930f61af833e98771b9c61cc8030f8930de259851d096d30d624886eb0db5092e02e805b000600040a1824b10f230ce4cf88ac98630b6c1ca82fe985f277c4c54c2d888e1a82615c6890d3d30a607985a0984f118c2cd8319076230961d780789847174c2e34c218d661ac428b872d00f1307e35986b10a2e119260dc53f1835307615d875b0141306e15d80a09833277c44d4c17930230564e989be9827042c0848be89823232c4c8c9ad1321303e0ee86b4981b110434e4c0b90562612604c1070659301e107832a980b209c45d83009807205c0084c0183f61ad25ffc831128216ca5fec9cd10f92fee4238bf980ce20ee40c883a97ef205406e8813902600425fac01100ce204c4e5883897e70cac5f8c9bd17df277c4624bed879a1fba5f5c4910b892fa6109821517cf00440468817139a211a5f2c84701192f8e41489d497c326bc4ef89bc97bf11fc318854d0a592f76594834f15e5) (ReplayFast.packedGroup 6 0x30f4679884704060f7c3e389ff047e316451586eb0dc61b9c5098a27146612dc3b986a498b327b40178029004e1ae4113801f03aa0c4c18b83b101f2177c62c4d5386ea0d14017802d141e201c3fd8805144628ec51986330fe22774418896912fe19ac2aa86131426285c2ef87cb0de2289c38586a49aa31a243a286c486eb00a4015813710da20ac4508d4d140634dc4348827117600b450783611a9e282c1ba83029a9f0f6419e4d4d805a00a461e820319d5352e31987f09a93016c4f9800113d61fc43f786450c7a0a6c1b74c7398e61f2218fc005063e347668e8d4786b227fa6a2c4af1425350e24886d49a3b00ac0148d1c924324845014d3b86a627fa69cc7ed190225a269bc02d005600a409b830710eb349c434431f946e016c0c3800113d60c7c18e811110c2206443a81450286286c0028d3b068a34dc69c87c89a830adc0504d3f905225b269ec74b0e9a023269dc02b005204dc4348827117631ec5018d37108e34e62eb85d3144617fc50b4d37941e201c3fd8a230c0628ea695c6e70f89211e1af87c8863f286c0028a07108e0c7c1948d2a9a6b21bc699c82d138e1eda698c6371a5f19ac696c5210fd934ae016802b005204dc436882b114233aa694c3630f91349e4e988ba9a3f18a4629cca30fd9211e002818701fa00ac0148847064204dc433886d10de20c4415882d13ba24544e38d1f18a5349632585c69a3f30d468f8a1298db00b40158c6d0f91347e01780291a3e1fc451186290bae172c23784b29a4724444c0c9d31301348639880789a3f016c4f9800113d61fc43f786370c5e0a941b74d0b989a12446854847800a03f44234d1d8f6e04dc68dc9c71a3325cc4374847908e0d344ff4847805e00ac014813710ce21a44378831104e20b446289dd126e271c4234d178f6a1d146424d158de61f12689c9dd1062226c6754d118922172a365c32b0f561b2a687c45d0b3930d61018c351a15343641489c090e7272c4394d0b9456083c4ff4c1d8fe214ac3f748478fe20cac3db86290f5a28dc2cc8c23142d0dbe0468145108e01764e68874800b061c07e812b000a017408381a9183a288c1b783c70c661fc44ee883111363426016802919d534163858c2a99ff242425b4cf788b633be26f843686df283c503836f19e228da1b7ca07141e288c1b787b7137a20c44ee805b000233bc0a18875103223a431987f10fda0a9c1eb4cef9a0a28ea1b7c36f19fa280c67b8ced805a00ac64f436f80b627cc016802b000227ac3ff87b7146626f44df86331062209c4ee88bb0fe21fb4153874b011a211c65f8819140621d4181830706de050a60eca0f140e06a402d89f30002198c0d7887b102a21cc0a1814519fe18f46848a37100e307451d802d19de33b46188a02983b00b40158c1d14060b6c67783029a130f1c683c7b719061fc260ec80113ea27b41ef83e10142009c1d9835d083e0c4c19f828703aa07f416982270e52159c3708c1d0f3933fe5078a07005a00ac67f8a3706c2201c679841914060e3c677830699ff33fc51d8a0f140e34160168cbf1406311c6184d038e961fb2680c83113ba1fc267fca0f140e00b4015880119fa280c16d8c9e99fb0ecc1ae841899df00b40148cee99f700bc0158cf499ef0b6c67b4ced805e00b4015802906be1f242ee8a170af61664676893699f327144c886c499ef1f545054cf58af61662679c35f067932f641588a08e6b115c2ce427d8e6a01e202ec05d078e03f465e8a0f04fa281c678c361067909f650783c7000a04ac0d48139005a00ac0148325079a282c13e8a03060633be45d8ced904e2274675c24113fd09f61b183a3082a0e3418987d904fa0aa4674c1d704c1339e31487ec997b32f451b4ce5937e338e4e989d099c308ec4ff4cdb8bae333640387c4903b320445c405d943632f451b80050256061c07e805b000227ac6668a070222217c4308863102a206440e887b116221d4424814300ba051260cc5d30f95017602d89f3005a00ac01489ff00ba28ac50781af0c5e336c4fa89ed13e600b401489eb187a32fc11183e10142146c24c808d0b92174c50b8c4f126a24dc418882713ba22743fa829b047501764ff805d13e600b401580290d723064511862f141e337c50182db060622e445d8831104e277444e87f504761d143a882c899bf0d844f68027187a32fc15b8227003e0754189831707620fd407c8cdd8ba61f2260cc02d005600a42eb8c1919b7280c16d830319ab22ec413889d04813066016802906be1f2466a824118322772627c02f0056313a66ac8030fde1d145194cd18ba61f12666cccd140627fc6688a2b19aa0cac3d587ad141e0d8c017802d005600a4120889d104e24dc4c085990d42285c5138cd98ba6335e37187ca99ab00b40148cb5918a20c465a4cd386c61f1a668c02f005a00ac0148241113622744188827118a262c49b832b0f561eb4363859908de285c2e985c8999f17643e24ccd805a00ac16c83030656332e5f788b8999317fc3098a1f0fa628ea663c74513021b14662c827131932f6002812b1979330e31787f0998318a42e34cbf86ba0cf265eccb913fd32ee3a187ee997300b40148cb78c5a0902410c821114132d644d82409967195c2e64cb18c521fc2657c05f1189230e41788c2800b00144ff4cad8bae30e2655c9371953)) (q (ReplayFast.packedGroup 6 0x1b542e6875d0eb604640504d778046125c36a86db0eba08926bacd7516ea175c5b84d758bb217845cb4d738eba1e926b8c3531adf012c09b4d6d87660c52638c48f0da922ee63888ba9ad7194433e4d69982e1eca6b3c7a7055e1e726b0c9bf0f65357e4f18d559a1a1eca48ac9ad122935363a18c850f65351e3ad86d49a8b0d0c69ec3c70fe134ee38486ae9a6b10c42ce4d2d84061b7a689ccab19f53426110833e99d70f346a54ce1991626fa36ec2030db9337e10186d69993080c19f4cb99902273a639c83113161b1a638c9d311392ff63198d4b13e7316c2d948ed93862512470c9df1281228600089fa90df30bc4bf482d8dce1bb4002c82d145500060028a371a8e0002416cd5d144d016e04683d71096267c47640018002041c5038005146e041407e805a90572734470482797fa255202dca0f005600a43db89bf138e209c41688bb10de04dc02d8c711405016e3db89c5105622844de883113ba283c02d89f3005a00a44f58cbf06ba0f1c19f87f10fde352c1018645035e21ec40a8845011a0a6c670495f88f61b0a000c0fd000a28dc000895f140e283c1ab8ca9117631c663d8a0b07b20d0c4ff82031971257e0028a3706ae2096016802b05b2327a000c005146e351c0028a37104a281c50780fd140632fc1e3805b13e600ac014800113d61edc4de89c7106220b44ee886f0fe204dc0c78667022206bc42f89cb10f524de28f8d2c904b280c41280290056001451b8351143603f40818a0f1a6a04dc0d4805b13e61edc4de89bf138a20c4413882b13ba24dc4508c710fde1fc42958667144606bc43d881512be19246278a170b9e3582638c02d00520f1c19483cd14160e8c20d82bf19c120964128a1a91ab0e3c189484f87460c4a412c0290056001451b83510f6e271c416886f026e27144158915137a20c44ee8a0f020603f402d89f3005e27ac4128a23035e202443d8a33102a211442787ef0fda0f4c0468cc10a4e147c2ea8d44909f27cc4f58d3c904b00a40158005146e0d443db89c7105a21bc09b89c5105622844de883113ba00b433387f1065233aa31dc96702570234412884e800b001469d80fd0c76041c5038005068a04ac46a8a0f1aaa20c43e489dd18e2288c2f08a130bba285c67983c7005e00a467d8937104e244466f4c71999233ca490c395070123561a2802d005623544908a03141e201c3fd88051a9e288c51d8a33141618cc16d83950c260c1450b88bb0bbe209c509896b18b31554335492191aa33cc1e38a0f100e1fec4028a23147628cc3198d4b13ba20c44b4866b0aaa184c50985df142d235669d83450f9627b4017802919e630f41e382b7141e201c40283f5144628cc1898d4b03aa277411388310dd6243c6b346cb9316277c4874005805200ac07e863b020e281c0028a0f06c2353c5058921026e1b2c46a8a02922f15ec64948d586c2353c50582db005a00ac0148303117222ec418882711aa2274684820313fe0d0412283c718e20e02365c63b020e281c07e80050d9631cc50783610f8e00a40168cbf187a0f1c1ef820313fe0904451882d122e316451586eb1a26284a490c02d005621a44368827105622ec4508d4d1241344e01780291136228c418882d13ba245c66fc7f10b6212ca639cc73140d1b2e3658a23100e283a664c3c71a951b2e5038a0f0ff60d8451d8d4f0c66282c66486cb1405332601682db072a30c445c883111aa0e0461ac3c706791b2e0168029197e30f41e382031a261fc231dca1b01fa18ec09586cb186a31b61a287c88d971b2c50788070ff620145118a3b1466357c5078345005e00a461185c90c521f2c2378c6d14261554259866b1a7e244a636c6eb13fe0d341a98a0719be280a31dca1b0c7630d62eb8a230ba6332450b463b8c76286c07e8a0f1a52280c63b8a0705b230d441588bf18d930d62e4846f005e00a445089150966284c6398d09186a281a685c431093918ee50d863b0d97175c2e98a23142e283c3fd8613147518ee3658a1b01fa283c40387fb144628ec6af880514661fec51d8807144627d44f68c230b9214f468586030b3a287c2188657093a02846b48a07044618ea6b4c3cd0fb6282a685cc230b9214f423786290922342c51546cb943603f450788070ff620145118a3b14661b2c2e98d5e8d971b2c5098d5f0aaa00bc0148c230b9218a423784af1a02243a365c6cb1abf184c50b482985b20c0a365cc23189a18a429e849114561d143f889dd13c620c4414889b1192263c6af86cb140d359e5098555096d35961af87ca9ac71cac03c4d618b8e22963148d06905f20bc4524d0b8e8a1fb44ee89e3106220a444d898f1abe281c68586c89abf18ec1018d088d9731342378d0b0d9534763a787ec913f270c44f431f992a30b2002c005063e347451b4d5d805e00b44924d5b88c21aba6a9c72f0e6205d403c4d218e561e9a61fc1b706eb1cbc690431f863e041c50380fd06ea0f1c6788a0e97c72f8c45e437581fa001418f8107140e0dd41a28d53141e355441889dd187e34ea6acc7451a931a243614c3f830e03f461e8cf3108e080c1ef87c713fe356451586eb1426061c017802d00521fc46a485b1187e08fa6acc9ff040600b40148c59122e20b44518d49047d355e34486c69aab0d146aa8d3b9a76280a6aac97f121e226c017802d0052) (ReplayFast.packedGroup 6 0x11ae01b846a88cf00dc233446d806e11b20fec03503f907fe01a81fe83f700d40fd4eab815e3aaa732c50f1cc90f0601b83c09e13126436f4f078bce19f2782c9dd0fdd3c0e0db841e8a6b1e7c29a87a69e0312943ba4eff878e1fba77ec34918113bb677687b69df70f4c3f74ef9994636f245ec9c311793bde31e8b849deb05bc20c4ef38e3a2e32778c455086d3bbe22f86b69ddb27444df4eeb8b062e0a774c56d0d053b9e06a81308e431c7c3908078908b21140464ea388f63a8a227c4b5096e108c2274ee5854e0a941954ee387aa3b8631c87f09dbf037c1ce83009dbb05ac180484180ce25944204edb8c7a3b662c185b29daf1c2435a4ed58c062e12769c79f0a2a1e92768c5551c0e36f24d5c41708320afc0d4877f0cd626ac4d6896e9d9f0b640838349065e37642dc4ecd922a12d2765c1b708353b263448b88902f205c008490192ca2402763c2c71077019c41d88b291fb26ec47e4ec58e8a36f2761c0d3060123ee4e688fa928b270c4a285b49d831d0c3f585b908de1b6275fc7431d7b11bc36a4ebb93ba1dda75cc10715b13ade65c87e29d6b007c067838d0fb209824e8c9d313a21f8a759c2130d221b12758c5110e793abe3178e009d5b18a42e24ea988de3aa2755c19302de06ea751cea30d853aa62a284cc9c0b0e3c3f1498b9c0a262a753c4ed086d3a962c18b849d471ea42db4ea18fb22e3274fc8090ade1e9274ec7770fc63a6e67189a69d33117c3574e97840603f41a04d638e121dfa39cc72d1ac51cde39b80770e7124164e589049d2b1a7c352868b08953a4e17083cd07013a465f68b289d1f08841a14e8d80ea01cc39d4e8b891e1b6a1f4c1a1034a308a1f3c3e901360f9a743c47b1d0e1eca744c7b71d0f37442dc4e5187aa191c3f8498f9ca2263a742c49b0a6214fc3d04e83871a1f6415a82609d03305417f46318c6219ac28e85b29cff10141fa833a877b01d403b83bc9cfb1ed463e86c69cf70c5c189817901f1307e60f8e79806e1aca73bc5150ae126c64d887ae991b32342594e759a4612ca6a0c0471a8139ce01980370b4539c62ec8d149cdf21d41804e6d85b60b645934e6b8ba61682733c1e91cce37e2734c689179121164e588449ccf321c17f4e65886613d2731cbaf0bbe2dca730c6c310de1a7269fc7af1a7e16ca72fc033006e169241cc0670ea620e44cec9cb13392506046810d1096267c43248319062250272ec2db05fd26164c286a09cb7390c2d94e13816602b4237847b1c2538e62ef8e389273270c49c45b18b6212d24c1c9c3130521ae4e1886a9c9f393c4f24e59900a34aa72bc8051a5139564ea89139386244a729c5d117d539464e189e30fdd233e47988ce9c9f26443614e4d8042125c08d85cc9c971a243858d8e9c931f5c55f4e4783d20c0a722c47b0b661b0c721c991128d290e05980ad1486024c26984d508a6128202fc05f1315371e64187ec9b6302c405783c71b62371c20e4db1816202bc6d84e419a1a1eea71ece3d158538fe37186d695371f6454d4e3d90122a7a71dc9c3128a16ca71cc6f1188938de2c18d8c988b02cc0568c449c2f02cc0588e169c6b27943be8e33935a26aa718c6e51ab538be3778d5a991f1ca405980b10fee1bb43d3493d927a323c1804e2d8e8a11ec715c9f30fd938a66ec832c9c4f1bbc3d34e2586521b22711c32d18260caa424c8490119388623d85b69c3f33943d94e1d8dc21aba70dc7430f4538661ab87b69c2f1ca43d14e159bce0cb24b8c97312e1384e2668aa29c2303f42dc4e0f8b06373a706c7090d61382e4708968995332a44e84e098e8a1fb2703c77513bb2774702c9df1349380e3a28e019abe1fb26ffc7cb06c2204264cc0fd193137ee0698dfa9bfb03cc18c4dfb8872168a6fcc1e9185520c641889bd0f6537de11787769beb1c2434e437d86fa02326f9c0b3015a37c624886eb0bb2134a6f7c5d90f9537b607183029bd7083c3624cc5841e1ebc3628cc5136137a61958de793c623264e188c89bcb278c6f1c9c3131d37860f482ff190e30b26efc7d1157d37761e687f49bb70d5c5454dd9929225cc4664d3f9286274c4d849c19a7e27026ebc1e9060d37560f489249ba70d643dc4dd191c226f26e7c1070b6934ce69989489b9337241804dcd871e0bfa6e5cccb0659372647088b89b8f0d8454b4dc5835619aa6b4cd690d3d370e60b869e97c31ebc5f087b89b83088436f4dbf84421b6a6dec6330fd936ee0838a8a9b730e3c6dbc35f062536d62aa87749b6715543bf4db1878e0f3420d83a9153536be1ae841e9b5b111434e4dab887e11cc2594da98b0a204a6d3c20f0d8d36962bf858117e9368e37387f70f8d368609a88c5918a277c4334d9f81a60c5a625cc4b10d536763a186d4980716dc2538132902f273440b4819903211046014bfb97f602326cdc1070b6d3666083832e9b2f037c1804cf581c633d26cac83900cd364e31486829b230d645474d8f888e1a7240acc950d39204e40a88129b1b11ec2d94d8b81c60c026c4c08d0ea621344b289a09b0f038c0f483530605246e4e5891a878310cc287846a877f0f0403983be9b0b1a245e6875517a5360e1818305068a0e3c20f4d218ada3482652c3b71949360628a85130d5d35fe3ae821f0dad35f60db86809a8f12646a34d7b829a17f26bcc4971aee))) (q (q (ReplayFast.packedGroup 6 0xdf602083cf0fda14a41be84829ef302ac053866a9eef11bc02089e112d611dc346868b079e1fb43a18f770fa239a27bbc18d114203f436a86e719e22a745b4883f17ca155444088170cd604040d64f7586c21f243e385df16ea11ec3738bb4955f2abc00e8019003625ca7b9c44d0022240a7aac2db129d050e7aa81429ed73dac7aecb930a471f445c644ff8a463d7426c844509fe1a927b8c3cf12813dbe43188489edb080c1214f6b9eca3d6a7b4cf111ecf253c4f04f658bfe3d8e5de8f618fa22eda7afc1ad104622027aec0410a46120c008890c9eb72ec47acc7d117553d5e1c88bf49eab01745f24f5395ee17fc57d4f5197122ecc2ff8ba69e9f160c2da4f4d9a6218445fd4f4b95e60d545874f4993c634347a3c7b71e8b3d141a7835516153d16576834b15dd3d067a08ba51e8718f45cb4f418c5e18cc5ca4f3f85c20caa79ecbbb0c062eba79dc5330a7a134a79cc5530a9a2fea79bc0f507620c5279ac1070b713cce7998aef06b22b42799c351069e2b32798c35900960912797c19903753cb639c80791e57118c35a4f29856a0ae40ed4f27843e1b7a792c6e90da93c8e29e8539086d3c8602480450b913c7e7898b509e3b14f42504f1b8c062eaa78ccf1516813c5e1e68b289e2b3c445944f139e222ce253bca7717a139e601a8e789e230f343f84f0f8aaa012c25a465b806a00cc18b46598cb6027432c4f0d8132025432f4a8783460472541cdd9065d29fe22e84cc94f7114c2664a778e162f02539cb3514962c2a537cadd020e2cc2533cb950c062e5a4e9ca6713a529ae08b833c94cf1f8c1ca8b1914c7180c58b4a41803e290252fc3950e16292c5f187e294b701d40ab4a578092011c36f4a538d12083c4a786c7149f16bc19749df83ae277a525c1e91861291e6f188ed08f616cc2dc87a901fa1b1c101820f06822cea520c0f314430c5c18a828d03f927e62ef86eb0f9513c6278843693e3177c4f6c6f10f95277e14081fa93a72d2c4e6c6031691272e0f38c2a804b28d401249c3943a270a4ddca19137526e650889b8936f28244db49b5947a26d24d9ca25136526c651c89b0935f28c44d749ad942a26b24cfca05133d25f64fe897c92f728b44bd4979945225e24bbca0112ed25d6506897492e728844b940a193f202824b2c9f712c9010e0188042807327bc01c48f1804e23c2029c03100a5013e052804e809b02940264051814a0142027c03b009d013601d804c80a300ec02840a193e2028200ec01d0141006e00d80a080330064050402594fe00924e1ca67004926ee53180249373296c01249b794a600924daca87004926ce537802493632a0c01249af94f600924d6ca5f0049267e527802492fb291c012497b94ee00924bcca73004925de525802492eb295c012497394d600924b2ca410049025e04b8024812b0254012404980920092023c0470049010e0218024807300e401248f193da009204cc09900490116022802480cf23c4033401191e20042441c8f1110522664788898811b2594046495b92ca256a497c965125d20fe4cf883e9047267c411481f933e207a47fc99f11fd21564dd8854903726ec40d48d39376234a445c9bb1115218e4dd886290b726ec42d4837937620da349c9cd0d2525564e68954923b273448e48a9939a22a2444c9cd111121664e68858910f272c44348e79396239a453c9cb114d223e4e5888e90bf272c42f49279386249a4a7c9d31361074e4e981d28193274c064494d93a6253a46bc9d311ad23de4ef88f690a3277c428484d93be2132479c9df1299212e479884a91bb23cc46e487191e621c2421c973108525264b989488a5b26b4296442f935a10ba3d7c9b90f5d24ce4db87ae924f26cc3d748f7935e1eba47ac9b50f5d1a4e4bb8692910f25d4349488592fa1a4a42ac9790d25214e4bd86928b1b24cc2c6452d924e14b2217c8f7085d214647a842e83a7221c0e9484d910a074a064c8510191212e42a80c89087214c064408d909a023241fc84b0119019e4218066907b20f40334823907e019a008c8230021207e40f80109037206c0084c27806e309a730c6891cc135e600e8d789aef00746bb4c13807a304a5f4c03f17d13a160248e849c9b00747264e7d8d1239f2745c6e51d1535f64008d7c904b0d2c412410f807a043a164c0a905910b2e05482ca835b029c0d641af814e06ba074c02b01d103ae01580ea858f02a416341f1805a07c20f6c02d03d907be01681ee822300f4088410d807a043210cc03f0431085e01f8216843700fc10d448180821202242c0410909120e0208482889b00bc226444b805e112a2abc0ab0aad013e014804e809b00a402640ed805603b22adc0ab0ab51566055855880a300a402840e78056039a6f7c6f11bdd3c2e1b1884e9cef02cc73b4d0b8092342a2bbc0b30aed128602484a08937012424d449f8092127a24ec049093911a601b84688af302cc2bc4571816615c22bac0b30ae915ce059857281ef00cc07b40f9806603e2169c0b105a50b4605882d085ab02c416a42d781620b5a0dcc0af0371014e0218052837b02bc0de41bb815e06ea60dc0491835046e022811a823b011408e4121808a048208fc045023d08ae023822a844b011c1124465806e119207dc03301f5080601a82008453011c114422d808e08b2113c047044d) (ReplayFast.packedGroup 6 0x39e65d8858f1cf2328c3f687431a861b5436b8b8108de12641018ff90f66271465e891515d6012c25a82430aaa0afc3d28bd89cf328ec5648a850d2a1b8437287b517b22e044e289bd138e155448a8c8112e218143358eaf0fe21d343a583d1108a21ec47c81ad00963fb26edcf951bb63fec7df86b90fda3dac3a187291c2e1e747c08e791fd53fee6ed8fbf0d721fc468e8f6b07a20f3c3778fa51f821ecc4df89c5138e349c48a8d1912e233c41aa8c7b1ef21a542c787d11f1a2eac53c804b109221145f288fd1fef3fb44d5c54f1355376e7df8ddb0fe21fb47d287431fee350c36a86d708de12647fc8ffb1f7a3f047c3855504421ecc4e28915095a10e47ffc6b30d5e3ff614781fa9ff71ca43ce4ff99b0215c27fbc7ed0e8628b455d8b651ed61ca43ce8feb9b023fd26edcfeb1bb53efe4f18d0d0f663e926edce7305b63e943d989bf1a4e16747df84630d4e376c7a58ff5994a1fa27dfcfbf0b413fce2ce87e908c632927f5c5a90ba23faa7f8c39103ca0bfa4d5c8590c0a19a45fc813503ca26aa7f7c2450486070410d4fed8c02113a7f5c6950b1e3eec3708fbd0fa22f4c5178bab16062dec7f38ae50f663abc02589c50e96180448a84b5096e113c2118485120a23e27f2c9a10ba61f143e486e31fca2ec45de8b2516122f3c3178fd3167e0d845b64fe59fca3d643178f609fcb3f947ca413f8b16162409f8be69fd31b8c5e44fe585b6174c3e286e30dda3dac4f188bd1fc93f9e5e8855516f53f2637186ed1f9215545e54fe58ba61f241a287c51cd63efe2ce80d30d4e0c041c787e89ed73efc3f649a193423daa7f1cb93176217fc5de4fd59e223f5459f4fe197fe26f27efcf611fbb1f442ff8b8c9fb73c44599824b16c13eae112802303aa307a647cc5b0fd926864d08f411f56323c5d88ba30b063f447ea8b3f1fb33c444f188ed1faf373c5754fd584962db27e9cf11079a0d1c1078fcc9fa31bb437186f117b22f3c7e7ce2d17013f366f38f3e991f323c7b04fcb879a301a7e4c6e30de22de2647cf41191e3e7a7e3c347180d323e6478f589f8b0f341964c8f991e33c27e1c53f09353b366e78b3a991f3b347de8729191e1bb43578e7908c61fa43e88ca516cd3b362c18ecd13c627944f388ed1c6625c42d985b51ef2010423788a11f86155423b847b0cd63eec302860103023ecc3a1877d05860b145fd4fc39f82177c71c84610de2014c2684fc18fa22dea766c7f10fda3e1c3a187451f761b8c7d987c70f8a11bc1b085df0b662d6456a89470aaa012c7664fbf9f761d147dec7d117a13eee3e88bc89f671b8c36a4fad8dda1ac27d5c58f13421a547a08fab17622ef45928bdb17462c242c182db06aa1edc4df89bd1a4e253c6408f769f573e547cf8cf11e823eb47d58fb29f731ca43574fab93c634347d54fb788b610da7d9cfb31a4e1a547d28f590b1e3d847bbc35518f61fc41e783d10fda1ea43db89bd138e23844b885b30b6a3de4020842d0d7614a47bb884903be21527dac94f1ac13ece4df8faa934326847d8cfa3178d3e9e161877c9f471f445e049a19ed6163c7a089a11f462ec45de8b2517b628ec5d18b090b063ea40f48fa69f473e7c7ca8fa31f5b3eb47ac4faf87a20f3c5fd4fad85b6160c47b89bd1f5a1ecc5834fad85b6160c47b89bd1f573e947d4c3550f6d3e8e7b08f411eb23e8c6784fa7937e26f44e38d2711c232044b885b30b6a3ddc3f84fa39f4a0d543db8c831f453e963e88bd29f4707a43d4858f0fa21fc45e98a2f06aa1edc4df89bd138e349c47089710b663ddc2da49a19e8226847d0cba31f3f1f445ce4f9d973e0d847c78b9a934326847ad4f9b90760b227c7c6e70f8d3d5e3e4836115a926862c18f6313420f1c7c78b25150a2b2451d8b0905b607a46a589e3117a23b449385b50d161a3430286011eae2baa7c7cf95078e160c16d8f8f19e207a4346868b078e160c6a589e313ce22f447689710c0a18042d985b51ef201044508f571f1926864d08f999f2a2c927cbc0fd06793e563e88b1e9f2705045fa49a193423e465848cf18fa22c0a4d0c9a105b6160c6788f8f929e27843f84cf18c0218140f485830d161a346788a85159228ec6a589e3117a23b457585b51eaf0d4c0808f571cb933c62c18d4b13c623b42da80fd1f0233c47c68dcf1f093e363e88ae4934307a416d85830b1e268447b8933129e34fc4b488b9129227842da88a11eed3e2e42d883c9eef06347bc8041079e1fb4294883f108a21744d5c2db0c0a18046ca8391060a397405b835301d126860f482db0d121a2c34689a1150a2b2451d8bcf079a2db459f83610f8e27e43738b8115d62f642aa835300963ddc6938e5d06060e3c1c880d51356204c1c98f898a1636527bbc89d12d6091433582bf035210724d0cf771a4e25343448583134216cc4a389151f023e1c1b087c90f8e177c3e88bc916f62b94373804b17a23e0e2aa84b493433e1c345868903d2160c4d08f830b693e1e1e68f858fa22ce24d0c041079e0f443008605129223844f389690fda3de4294837d011a04ac41f89a1124622043a984d90aaa17d43358373035a0d4c72e4f8381fa33c47c0c7d116cd3dfe05f85f49eef160c4a185b50b6627843028f7706da1f4478f4f7792d63de40c689e10d161a247bb837c9efb177c7bdc6eb0f89)) (q (ReplayFast.packedGroup 6 0x2b9287bc2db18f243a287ac7b7158943c681d8be4a1a7186430b90ef21a622f44898d0d21e143ce2d08b90a1e343bc16d8c791fe20e5418080d317f2292c1e783d10f6e2e445408bc517ca169421c846116fe152457480d50096438423884aea1df0b6c1ca8ac5154a40b455a90ed814a02ac3db89bf138a349c48a830101a6169421c846121cf12dc55050d385b6439c869802b0052000463c90eb9182346409950c7a1aa431a869c5ed21a643a646c86170c320f3c1e882db072a39747f890d503be431e42090c70709439e30b861915d229144fd90db879e0f4486d50e5808200f47448a80a1c711842ce50e19cba3fc486fc1df17e943762c380bf0b69436e3db89bf1a4e3fc45fc8be50c6e433286cc45b0b39435e0e6821aa1ab0b6c7f88301104602e443c8144a1a7230c4e487b721a31f5c5e94ec39d8616822c6c00b001e1632866c9e312da21f48668be4a19f311c80c50cd926e06b433550cb91f2184c85e50c985b60e543a6875105422ee45da837f0dce236446e88bd13b6397452587e303ba38345d950c7915e0932862c2db13aa273c45e8927112a0e041bf81d1049a01840f281452187037418250c185b60e5485f8c1d13c6278445e88d720923fc41c0861b217221cc6ca50bf85b60e5441f884510f242fc3f1861b0c3a3654485cff104de242c45c50bf85b627544e788bd112a42e41c050bd8fae2eda85dc0e5060942e616d9049060203740a250b786a62b7a85ac99111e942ce32285b4a1631a246f047cd8de61f321bbc64506ed42be29485b2a15b19144f98d1ca15737ec18050a99eae2b42853c3550f6e42961aa82db072a26fc6718d2711ae1f8c80c8e5d20920c0428581df01ba365443988a7028a428e1268384a1430d5484fc35315d1427659087451639426e3748d42a1331a24616509784de0e1284ac4910dbd206684988f70d420b9c40c50938d1a1a2c40b50918c66413a847c5070b3142362bf8581102d422e05f8110a113230468c88bf122a038c02584471ae219a425b50879f66125c60f50858dda1b8c5ec8bcf1f9b1d141078fcd0fdd420e0ec825e9ee30f447b85081918e278419687f1198303f4660507f8f6e26fc6938ff12092271c4b889bd1902419c1e883cf1e9941f647b897f0d3d41ee1ab8acca0f341dc11085cd0caa410283bc22109324102830c4470b313d3683081ad1e9941d616d87b7137e349c7f88c79137a32044e28cbd0fde1fc431c863720da418a839c837009d41c601d803f048141be05280a9048941b614d82a5047941ae1508bfaa0d3253c2cc842710a5419e3db89bd19021fc431b86390fde26fc693904911ae322c0f281df03d200b416d8611203636944208be5129e1d441508853084e0dfc17d8598a0cb109c4a75063a0362f927b7c0e315a9043e1968ee51ede043a830d01b10f9417e252866aa0bb111c352505b8bb23dea82cc74516c9415e5b18f6b0dda1d145b4505586c22b42829c6f10f8941463bb877505863ce2827c57b0b6941360838acca09715ec493504985b60e4c072830091f323e4823c7d3206141163a18f3100960a6c1208be504062fe436f84450a9e11bc25850438332106a820c01d0032011a81fc04b048540f669682409ffb1acc35781d51ff940ee02e88a9049a0e1405c8144a0731c7481950378e4e1ad281ac04b096d40ce37086b0a0631f5c5ea502f8e1a154c3ba502d83d2311c72e502b83d21a927eac7ed1faa1bb4371902997b21d145e7502785420dba812d01f0701408e347869117cd40863aa86d491f323e47b1501f91ba27a27edcfdb0fda407637186ed20272ed43a28bb891f323e4809501b8c2a18445fc501986aa3fc616d8ff0a02f0c0c2cac7a90b2a1a8280ac60117f1404e7ee8b93202317fc5d8500f8e8a2fb2806c13310e226526d2c1df03ca3692805c91510d9402664383029fbb3f747ac50078afe160440950058dda2b9a801c7c51eae2b8456886e31fa62b8a800c7d114f13dae5b186e316c937ee0718acc91f323e47b149ab8c5203f461148f991f23e624d0c58b103523e647c89a11f2237ec7d88f6b03d20d5416d87b5137e349c4e389711a3226f464089c5197a1fc478883c707a20f3c8008bb116da3fdc5648a8506aa0b6c17f838f18f6163c2e88aeb1702012c79882bf083606a4698866b17ca21144d5500183d20d5469382ff071e0c0c2d48ff70ba23de47e08f811f1a012c79880d504820afc01f841b035234c409a884910c604427fbcd271fdb0c0c7c3c0d30b41266e38d8067133537ee7d88f6b03d20b6c6fd8f8717b62db42e987c906c20d1459f8f1113c622f47f64f879f4a3eec0f482db0b52174c7bd8d2b0f923f047de85551fee24444f087f10fda0f441e78f870e960d847ab8a9d14b2012c42484b5096e0dec7fdc42309093fde1a28d271fdb0c0c7f5c0d31cd537ee7e98dfb17b62db459f85d318ed37ee7d2868903d20b6c2e987c9068a37ec4f087f11f0e0d847c04fe5957229d45fd4fbf83d237ee4c08d270d4237ec18148f99ec623e47b5c62f1eb539e62c4894e9bb708341048be691f33d8c7f289a11bb62c945428ac916122f6c1aa8e79179e1ed44df89c5137a271c6938915190234643f887ed1a3a0f441e78745108a2f945ec8bd50e3a38bc51d8ac917621a542c78b8115d623e41aa804b1fed) (ReplayFast.packedGroup 6 0x23e41ca823b115a2bdc54689ff22220d1488e87f113c627844f388ed1a1a338c46b89710c321f8c1c0837f0c2e09bc41188790f662c1c566834915e62bbc12587c90ba6177c57c8af521ba05140c3817f0b7219ac23d85552009447e00d8976a23b0d143198af920f63374583511193fe2a3416d83950c3244443f889e313c222f446b8e5d06020e041bf826b038602e430b8841104622bc43c911d0289444630c8a49151a0b6c1ca86390c6e44444ea89cf117a2254640830107020dfc3f780b9204d44463198af90c6e18e43148619149227fc54682db072a1f8c30b866520d61edc58385d31cd633442ce85c501a610e423784bd06022bd445f8915095941ae16d89bf137a349c46b8c811cba0dfc3f7827920d522b616d8395222222b41a2835506a6447c3f889e313c2279c45e88ed11ae25c41c0837f19c617b416d83950c321f8c30b826f15d229143e49113a0ae3de44fd9112a243006c4d8511f8c662ba482b87c8915b44442f682db072a186487788ad2237186416d83950fc6185c4858e6f0fe2278c4f089e7117a235c4b88c791cba0e041bf81df1ef2446642091189b97228463c8dcb140d39be33386330c520b6c1ca911b223e02945548e6b18462a2406980fd1cde04d288fc6670c720e543f1890b0c2e186416d910d1046001c01e803b10f205145228381026a21ac46c5119a1aa22bc88e4825904a281a877c5ed05b60e5487788ad93aa273c45e8895190239747f8830107020dfc3f787f103be02e41508639115943be2f682db072a1f8c30b890b21de44643f889e313c222f446b8c791cba0e041bf8d9503be4354453911d810e093288cc3950cce446488dcd3713f54466880910d222f1edc5405111a20a444488ac35315b1444e6ca8823107a21cc42e90dd01d20514182818703be16e42da842b103544468888b2d0c322a9450b85ed05b60e5488987f113c6278445e88c911ae0cb41c081870c2e4352889ca61154a285c2f6910f15b144465308aa5142e17b416d839515b2186488787f113c6278443588bd11ae2d6c525838106c22e2430b90d50f8e061c0bf81350de2012c5b7510f8c6e18e416d8395221a27544e788bd112a3204180838106fe1fbc06a9026a21b18dc31c82db072a1f8c30b890b17f221045f28999221a1fbc4f189e1117a235c86a8380a21b0b6c1ca82a10e9a0dfc38c88d9117a292a485c2db12153e2e7c580e8a20b2a9450b85ed17220d543db910185b60e544df89bd1a4e235c640861907021fc430b863921a908ee11d8ee6a19b070c135824ca00b2c143738b008c63218443e8be5035a18c2773c7d7160504362dc85b30186043246dca4913fe2a341e783d105b60e5446d87b7137e26f44e38ce31a4e235c6408d190c321f8c72e83010c2e09e406a8ee717f2208c6ca88410fda2f9443c88a713321d2c0a28719070a078c12648db949227fc54683950f6e26fc4de89c719c6349c64089710c321f8c72e861704f234ba11dd0cb11f208ec88290fb079a0d4c1a28ad1148a0f3c1e882db072a3d5c3e385df20ae2a244fd8ad70c66236c4ea89cf13b222f44768c8112e2185c30c8d2f2202079442c8d39860a442c07448db8c6627ec54483cf07a20b6c1ca86190fc6185c8028bf9219a22f447688db1a72440246dc84113322fe45f286330e96236c38c50058e2e1c4c8028ae0a21702dc2c385b49a5f2fe46978be48c6319ac318851d0b0e04342dc51098e2e1c4c5c48b8f220f1bb412550f1907e43c442e800b01d1441647c90cb04760d54868510383ca0c12880c87d17ca06b474bc5490cd5236e0f48717060a2fe44118be510ba14a407480b70b7108ee86983cd078e08ec05380a501522a745528a9506c21f242e98a89155218cc7bc896d10d6227c09a8e97048508ee1e683c70bda08ec435889f11b643fc01e803b007e2964528813506c206a420e82bf048543fe1ca82db117a3b7c72e81df1fe231e41e783d121fe273c44a8617218d43fe1ca82db117a3b7c5258ff11cba31e41e783d10fc6185c86a8d95108221144cc863721fe0e1446e89e90fda1d2c38c50ff917a31e476f86171b2a229c87ec1df0499435e5968b5b17122e0c5b783611bdd236e2f688daa0af174c56d4d2f8c6e24dc30b8f5f0cd5236e1ca88bd1cba077c16d83011fe231e41e783d10c32185c86a8d9517f2208c453887d10ba06b40748007108a18dc126838511b623744b889e91a5d08ee2f688d912da27544f190f7117e22e44608c0b197a238468c90f90476010401e803b14c204cc09a80d30cce39ac2dc8a6484773e7430b83950fc618642f68ee704753e760158029000204ca11dc7ed11c20e543f186170c320f342f6908b126e3474294874b0cd643ec11d888f8fae2ce211dc7ed079e0f341e883c7072a223c0f2871704ea415c7ce85b901fa04a411d82030685415e2e98cd10f920d8482b488f85b63654420883d10e6223c45b899905921c640f490d71f3a16e42d98101025216140a2823b103607241c24f9d9f3a2d7286bc5d30b3a10e411e90d70d4143ee3eb8b8ca1170f3c1e8883f17ca21e487d4ee7879e0f341e882db0c6e18cc333883f17ca34dc43c886517f209bc1c2814521163b9a87dc617072a1f8c30c83d105b62fe40f2826f0e2e09d41c28145018e002c00688f70d261af411e50f98fae)))) (q (q (q (ReplayFast.packedGroup 6 0x451a85cc3550fe20f3c3f6817f1c32298c4df89c5138e349c65e891512e231ec6cb8f7921ca458c85c9075009644fc30090daa1733c443f890b9078e163c2518f7722ba174473985c50b8e12342448119022e3c847de87ff153e0dac00d9165843a0cea8b1cb5f0ffe2eb27bbce19138e25c47bc89bd11c226fc69387f107a21fb416d8583129e16cc7bb868b0d760df2872c3551c3226fc6938d9718f6271c4b889c5122a298c3f687f10e961d148b08f8321ca394c53a51619ef245045fc86011eb1457e0b880cd01ed45765ae87ff173d456e89f8faea1cb439453251478fda1d2c3f883cf07a220fc8338881228d456616d8391058a3fc445f88b91c66225484b8776a2af18bc89d9155a0622ec28a6c04b1ff712d47fd84b6a29329f43ff8a58a27718bc87ec7d31eb13e0e020803b1f06297286dcbf911664504164803f048542e659487ff167541d65ac87ff16f941a65988fcb1751419e16d9156a04f43f41c2426b84d63d8a80dc6e51a853d4e16d830107020dfc06e818b204d3d368a091550a062fe2135c17f04d63d347a987f10fda406c1a990671726285c5528a6117222e145ad8e190ffe298c4df8b8f1a4e1d2c6cb9015a02a4502833c5ff175e18543089068a0371fc43f6901b1726285c5528a6117222e145ad83550ffe2e3c3a587b5228226fc69390190c0a405280dc7f10bfe18543088a1f14d22ab45d783551f52343486d4f4d8c5e18dc50f8a69155a2bec5c28baf20ce298c83a901b228109ae0bf85ed22761fc43f683d1079e3d345848a8d13fe29245838af715e61ffc582874b17ca017480d8acd06ae386460a839105b61edc72e90b9137e09ac46b83849e9b3d348a486150c224344834c0e306a61fc41e783d105b6386453189bf138e322c693897118f60c0c7bc81e903be453442080851a3a36948344f4d8fe20f3c1e887ed05b63d345c98a17154a29845c88b5b06aa1ffc5c7874b0f6a20fc4df89c71102349c4b89019228e455e1c98edca28f06b479c866a9e9b185486887f1079e0f441aa8a631f5226fc4e38d2712e231ec7bc8a451e9944ee89d87d3161144ee89d9147229145563f591410eea142c5fc514786a6199c0719147014a2b1409b8d1b1f51451e8339146a27744ec8a4515388de12d289dd147151244ea8a8c46f096a2a8289dc63706aa298c7d489bf1a4e31ec80d913b22821f4c54250678c6e18e48a683cf20cd41d61aa8fa9137e349c63d9074a29f077c1814d9785b60e4c6cb4693801a1a4a833c0e306a618dc31c82db1c3245344df80831a4e419c181514d81c60d4c70c8a63137e271c6938d1918f6418c01e803b0265452e4e289910d9145263e98b92a28f1f4c5ed513b93f6291483a507f8012093283ac35520fe41d2867c3550f6e30548244a6386aa433a47ccaeb15aa1ffc573417f91f205fc58c913b14c545161268386a2870e5c3f1826f06fd3e9e3a68fa6a2830f441e78be4a27f24dc29484b4a27b1c5c4e54fc585c23f1289dc17f17fd44be1e6908097e7083c5f987b4a233184c58c4e639526006400e801b133d2ffe3eb8b1e82ff05fc47c8e6317fe0d4c56f8bff06a605fc47c910d8c062b725ffc17f11f22ffc731cafd1c77180c57d4bff82fe0b6c47c83951cc62e945ff910d1172225471d510d97fe3f6c87f8b8705b60e5472e8ff10602292c0ee81df01a62ecc88689cf19021fbc3f8901d19a23d02886cba51562288c53682db072a0db44e987090a16183c41e8e6b1e822e5c3f8858313c6278449388d707021ac40a086e310361a3c5da50ff8c122e927edcba517760e5416d87b71eeb26fc4de88d71c7732041c085ef0fe12ffe5d283cd16662d8462383610c122e1c12587c90ba6177c7a08b9716ea160c71d8bb314be292c5dc88b91eea2ffa71dc6e31fb62ed44f1847b1c75311e5dd8c47177632a41ca8ff1177640b45d283cf07a22ac45118a6d06da274c285860f17f221045f289990c821c643a58c52a197235c8654e6382fe23e473186190c06287c5348aad21fe22e44618c8113b644343f850ff8c062ab45348a1f0c320b6c1ca836d1cba3fc40ef8add221e1fc44f08ce311ae274c1c0837f0a164462731d13306da0f441e683cf22721ec487f88bf118624544ed89d30c32142c3018a1f14d22ab45988b5f06c22b743e485d31cc62e5402588bb17f244ba87fc60314d22ab487b90ff15b944e63019137975e2ab450f8c471c8243a289ac613170944ce3098ed4830f061c05f8144a263012c09a512f97ca44b62a48477096944ae0c68183026944962a48477095d44460c490d4a19702e41c290c9853e09320bfd0cb0bda23e40bf8afd224a42dc1b7cab1144629b416d839522222eec89489d5139e22f444a8c8106020e043f787f1183a057405c90c903160dba894c2db072a1f8c285890b223a05840b58381224f0c0445e88d8a24b42dc5b083cd16660f3c1e88b871562288c53682db22222eec1b0824b0f92174c2ef8adf172e2dd4025912313aa273c45e891319023fc45258edf17663f6c37186ed0c8a2ed45dc8be508f62fe42a884b4a2470b6c1ca87e30a1622ec88e816702d63b7c43a8136a23b187c4118958917707947f8827511760912888cca9072a2ac451182db0fc608ec802c16b115b311c180423b8a16187c4ae90cf00cd05fe86585ed05b6) (ReplayFast.packedGroup 6 0x17b42c782db0c62446c1c0837f222616840698305005a08c411b81df1e721d1436486c50efa1a3c055854d0aaa20f41bd881b21ba120279cc5a101a60c140ef802d0f9634e47e4877c9a731d3412688af10821f5c55e4631872a1f8c38986170c320b6c1e883cf0c62415c4fd85a11e72034c1808305046e1df43a587451a7118c61e783cd07a218c279cc0ab1e7118c67bc863113f62fe282ac34520aa0f3488d501193321c624e8ca4513a1291e470890e93a33c4482a87f1079e0f443f68805148e1d2c3a289d120ae34e44ea88bd1512450430c86170b4227ec069910317f13f267e48ae09a73415c3e583950c321f8c30b87130e1627ec7f286e315c127467889055100a291c3f887ed0e961d1480888ed117a1d0c1e783d113a21ef45448ae3107e219436a846f021927461ca87cb13a2186469c49d195721b8c55a8f790e1627444b54d39872a0b6c8a088590b1e431c0f48d38a18f431c87bc7d71781431e3e586e321171f5c5e450118fda1d2c3f883cf07a20e544b689d50c321f8c3b68f7922c219aa523c7d717a1153e2f6826b11b60e5416d83530c32153c4f189e113ce22f467188d712e230c463c8ff12236077c30b83d1079e3de4863454f86a617b4135817f100a236c78887ed148e153c53e8a5114ca297c3a283610ba629c466b8a748a9f09ac46d817f100a17b4523854f0fae3c4a2a7c7ed0a9e1d143a5835314be1fc41b090e910d622f47ce90ef15722aa466c8ab48a9f1fb478887f105b60d4c30c839514662b0459d836120222df4025908b117a244c6188301227e077c06a9141102e45dc21d854f096d291e3f68f110fe2291c59d8a07152a29443a590ef117a43a2523c7ed0fe20d4c30c83612022291c020803d14fa16e44a389151f05291e1a986190fe21fb48088743148e297c3a5874521d221ac45e89131f3a43bc05580a515722a8455a91531f6543be8a0861722ed43a61e783d106a618641ca896d13aa3de43f1884521ee185c38988c11b2a34647ce4a4786a60b6c30c87f10fda40443a183c7072a28cc5608b7d009643a487788bd122623b45238c3114960c045e581dd03be2f0c06a8fb30d6611bc21c85b3224a161462350ef958228cc84550e9958228cc3f883c70fda422c45e8a4714962f2c3718bc2a11723644ea90e9117e22e465e8915227e422a808c5df13f227b48778a7d202143be52f8745177d40461ca82db14662b045e58bc31a3a399c8a087150e2e2fe246dcf9104d605fc46d90ef172640c4808517588de45c62bd85b2a20b15543a28774a08f10b4241503d8bb22faa46dd17516da411c8ba8bb104d605fc575880517b218bc51d8ac905b60d4c81e89e3117a365c7f888db22e22e0246dc8c906a60b6c46d83cd065a3f4c07e8107179e17cc5d148db8bbe244c45e880517b2236c882503d86a620145ec862f14762b24542858f1e221fc43f688db07a20f3c3a1874b0e8a04ac8a08bcf120627e45c0804b0aaa18048bb88bf197a245425a903d089d45de1a98d971fe22fe28bac17f21de09aa89cc66b0c0244de0d58bfaa07b11bc0f4903ca20b1f2c1a985a10b3a034c21c830303d22f1c3788b810aaa40d2881c2db0722440a880c5df21c543be3fd8f80a1a7174c61185c520d7045c7edc5d31cd616748af80f7086217f403a87d71c7714dc27a48db86c21fec59f426b91b62c1c135909f1c753cf638e86ae9c772eec71d8613172138ee5dd8b0721de3cf2623c8172281236e13588db15fa0d5485e8c471fb5236e46d835504d638ec1aa8ee691b7328c13590d31c7629244ff8a8d0bda236c3f88c1d0c721edc30c8395137e338c3f1861720d5434e13586132202434c30191051709434e899861321a5440613591390c5e43bc89b87b7143e2ab488050ef8c32163c86990eea273163c3f890d3227109ae1359014a2e72fe46ca8be510261d2c26b852ca2e30d4c2c789e3122622f402585550c0240d441e843911fa1694227916f81a6391a135cd5f04d537562ce90e3087237545e2516d8aaa059c335516b879a30228adcd0d1f5109ae1358f62a2af012c6b8813501aa0442822c4fd0be909ae13590159f4a2f6a7bbc2db1a4e253418280e9001a050447cc4d90be909ae47c8aeb11f22c241aa817f101628ec5648a8522ae09ac2c78e1914c626fc4e28d27122a365c8188bb1208a3ddc80a8ba2a08b1fb43f8804b0c02456a80acbb106aa38644df8d271b2e298c51d8ac9150a1fc48228bcf1a3a40528b1c5d121c541165ea83551c3226fc6938d97138a245465e8a6314762b2454287ed0e861fc41e882db22c62f1c0f48ff70ba22e04025913f2089458e38e86e120361abc36a8b8121b710e423790b9809612ca83ac19f01a123e6678826b22ae05fc85c907521b605fc1359157217241d447c5161835a20fc44051498a0619aa83ac3550fe2386453189bf138a271c693891512e231ec6cb8f7922c245243e99163202a19643f6851b1a3a19740d1916920ea17cc5e587ff16c945a6025913ea2cf088c36f516186aa38644df8d271b2e31ec4e38971138a245465e8a630fda1d0c3f8874b0e8a1f4c32c9161007600fc7c18a75048207a480d8a70a2bb03f409951478202205c2c2894f21cb10b42d950b9a2ae09ac0bf87d3217223e486dc355148a1ed44df89c71a4e25c463d90191ef2)) (q (ReplayFast.packedGroup 6 0x2daa8dac63d21f941ce4249073236946e63da8b6aa1cb0e04872837ea36720045ed8bd9235a26fc4e289bd1916349c640822f845e30743f787430e8a1d345e791b315d546de0e4824ca36b2f94454805d20320d5416d857b20923d4c47b8bf9211e0b6c17d80dd048205140e69144a3670d5431482db23662e8c729901b17262f1c0718e46a3670d546cb8a3b15922a1433186470c7a04ac5f2895d22ee141c67a8620845f08bc57551b18c8a349c8248f4c845f1fac6939019132238cc1aa8a3b15922a1416d8d9723622f3c1178f4c9ab3176c871422f926e1914293877d1746356436485d5178e08bc871830301c62e4a8d8c3551b2e406451d8ac9150a3d34314864517462fae2ea8beaa35346a43f889e31a1a46b44008fa916d546a68d489e31a1a46b44008b6b235f3d2c3da51ad9f522f6a8d4d1a923573e045b651a98fda1d0c4008a8515922f6c5ec83550e8a1d2c3da8bcf228226fc4de88e103a72bac693898106aa28ec5648a8505b645dc8d38bc70dca1b5c36a820308de074c80d8ba283a7349c1aa82db0b6616e43d4914703be074c1b882fea34f07a438683030d3e035484951a588f6468e36187a90b65468637387ca9c6b1d341618e34a33f155430b866b0c3244da8cec2c50efd466e8ca9196a33318647d751978c32185c6ca5195872e464e38987e29bef35443858df7185545ce8b9817f23054646444804b1e6203fc25981f1087e205a8c7c29b054a090a8c6c845109222c426e91891fdd462e13c87e2a3130b2413a9187872e1f8a8c2c6131625460e58c860323032ffc58b517f8486090413882c8a2fb0f3c1e88d88a2f7268c3a94e359c6a1fba8bcc3cd1a2d45d61078f3ea2e705fc7cc51598d22082436251538b3a44fe219850f08cd449e47d8bf903ce3a52892c4730b65444e60a8fa8a1d311cc3bd454d81a616922a3c5d10b390dbe8bb8be484d70a64121417f82fe09ac2a6836f100a2d821b7c54d02fe09ac8748bbd15fa2ee42a3836f170e182485bd0bd17493dde0e8824c86df42dc7bb858f072a0dbc2f68f4122230b6c2f78e6b0702034c8934f778b1e0e545588a2314da0b6c3f889e313c222f467188d70fc6450c1c0837f0e121c443858161223a20f44208067176636540a085f110b622bc491892703a20934409808b0d1e2ed437186b103ba30c41a98f768a8f05fc135854d21d220445dc8bbd15fa0f3459983610a8e2e1c888911315bd446e30d861d18663eba889c3cd07a20e545588a2314da0b6c1a98d8b14be23044618bb31a32276c3f1861b0c3a1c4c41e88231f5e218c4408645035e2e5c6f7915716e944462a68b8704d605fc8748bbd072a2bf45588a2314da0b6c7088d8b15bd430e0f490c32125409e42088af072a0b6c8134e11872a22e44618c8113b61fb43f1874b0c3618743898fae8a8f05fc135854d21d220441e68b3306c22ee45de8afd0a8e3842887c68f1bb5443638887748a8f151c56f50f9a17a3d022a3c7eb1562288c536835314be2ecc4f88b750a8e19042f7860f0c1a45048ac8bf88a8f012c1a987eb0b1e2ac45118a6d05b6448c4ea89d7117a38cc76f8ff1223a3d342a3850b0ee93846135858f02fe15348748811079a2ccc1b08bb9177a0e5457e8ab1144629b470889e313c2279445e8ce30fc61c44389870b176627c45ba8adf21df0f3c1e8839505b60d4c8bb8edf18620c048a0911d107a077c06a854b103611c48b94e11879a2ccc1e38adf15fa1fb43a28bb513f22dd43a183530096297c5d9901d1f661b5c3e5846f0442174c7ff8b97087212cc48788e11c220cf2874c7fb16c1439660e87ef03be062c1508c4291b745d436a454d8a9a236c3018ee79dce2bea2a6c8db0a9a4392862c2db139e22541bf82a10702275445e8a67011a20fc5f288af10f243142c0908d028a077c85d50e58c2643ec89950dd8d621ad43788464a1a7184c5ad4d8b86a6362a863cbe3060141ae81d9140a0af183481d502798624444813454d91b6153482a4f398ba63ce42e24e4f8e9e11e47278d1ca0ab18c43018b5e8ef716142d946318fae2d9a2a6c26b11b605fc402854d0c5e1dec5d6863115b93f6e69390808c6318bc5568a69143e18dc31c83530c32443c3f58631228227544eb88bd1c6645dc7f8871120a11dee3bd90f89f93002c05c9103049939be3eb8b9c98670b14389877694cf00ac01683048ef718e43178805072a0b6c1a9861914ce1dec73789d5139e22f444a830118623fc41c0837f01aa077c0a28879186632043f7874d049934de054877c8ef71fac1e683530c3218cc31b8629072a185c33386651a6e3f243bd8a5121a629923bdd1411f5e45dc1628713117e38cc3bd4fc9952a434c5544f39984639ac0658fda94cf0d4c30c86330c5e18a453e8a3315822e7c88785d30b8a308c1e6906b1675153e23d85b88a9b09ac46d854d02fe153c886463186da18644e986170c061c4c50f8aad1f5d153e402839505b60d4c30c854f0c62278c45e88ed060231e406980d50c2e180c7358a69155a299c870858521ca249a318c7f10fda1d2c31889d18c0629a2318c3530c6221ac45e8f9d0c062ab487746318c0643a22a7c60317591536135817f100a236c2f6854f13a2278c4f089e513ce22f44768de319c6235c719897115ce415452283950fc61c2c38986170c32) (ReplayFast.packedGroup 6 0x2e8c48b8b809927111c6494fd59fa22f1c0f4880705b631dc59f83cd068e3c444f188bd11920c0c19680d315d6038c0838b931cd62e8a7e8c8071faa278c47690530bba175c5758b93174615ec7e88dcf210b092c59f505398ee2cfc1e68347210a1f1244cc2db20a622643e891d113c622f48ef85dd1b0f2f045728d871719477e3e882db23bb201c63b8bc116722b940f483470606034c07185a11719475619691d3820e2b928e8c80705b63c4c5e08b7b18ee07a42ee85d715ca2e345ce891786a6038c2238916992332442cc4899900e1f448e889e30fa2201c8e991d51132476e2eb8b9c913331dc44c51d593c6474c47687d120a647528ecc87d035d47565bd90fd1c6e2f228e9c7d10dc6336c5ce88070dc6092c47687d121fa2ce47078ae4a3a33c4c43291b38dc6092a829c8070bc23dec63b87d111332f247e98b3890cb1fb43a28bc886df201c2f09052802300447c8404f8ca619448204011a35600444329173237a013c1b78bda809f45cc44c804f1f493fce60588f4809f46d41aa87b5138a32f47f991d7239626f464091cf122a26fc69391d3009e47443f783d123aa40641aa82db18f2198c82491b3126e149c8e084ad0096111c57051d586aa1ed44df8d2723a6148a8e8c3550f6a26fc69391d3138a32f48eb91cb137a32048e7901905b631e4331852b21fa190c8e891d4a3af00ec01f8a7103d209028eac3550f6a271465e91cb137e349c80c82db18f226045c48a61205a2f941c98bf90e1a1114815404f85b6349c63c898114ba2ddc5b781e90d260c0c2ca804f129d474e1aa82db1f4607a418180d30fa216842e78b9c9fe70d543da89bd1902473c4df8d2720323fca69bc0ab1a6d3fce3148ff305b631e433187d121fa29e455e8b8d0c82190c8e8d04923653fce7f980af01661a0a7f9c7d1173a28c47f951cf879e47363a687ee9fe7173c7f98d7d04fb1ccc13e51cba0de07a455a51b198d223028d6c181035d455e0ba8686913345cc7d287d11131443e22184ac91ff1c8c01a80370d6922661aa87b5137a32043f6874b0fe20f3c1e88f1105b626fc6938c79138e346447089c5122a32f43318b7b14f22af45f2884510922b9443d886322ad221601980370b4e2862117c0af01661a1a027c68b0d1a2262008c011237a40548b983550f6a26fc4e289bd1916349c640822f06aa1ed44df8d2720320b6c63c89c5197a2604251917311fe46b482488851f4607a4349906f06062fe40718595106a253c027868b0d1a090401f8898910b45cc31482db06aa1ed44df89c51a4e31e48d6899121fa15f47cf85d5129e190c32089c70fa2171c2e280fd08de124424687631086221453c8abd0e8a443c36448438afa0b6c06e8141108546b61aa87b5137e349c16d91ad03d20c0c06985230bb616828d6cfa31ab2148a47fc35505b61ed44df8d2718f226f447089c5197a260425186630c7a46b42bd894f11fe07a4349868b0d1a41bc44c9073808200f42db48ff86aa1ed44df82db0af6253c69390490c7a322c47f91b120e61f4c53451b18fa62ab2839c63d0c8a191c1aa87b5137e349c80c82db18f226f464089c5197a38cc46b8c8b23621fbc3a69072a38f20cc02748ff8af6038c2cc84270a0e113431188ff12b146b61aa87b5137e349c16d91ad238e0df28e4c5011f5d471e2ed87d3238a2e9a8d6cd5906fb1f4c5c241d3848a090414b82c8802346f40088a8515922f6c8d689bf137a238464087f10fda0f441e787430e8a1d2c5f281d3179d00468b9801106fa3e928d3c067126142ee2fa8141027a181c5fa50718a8a1a1a5fbc2db072642ea44cc2db1fe241241818bf71b291a4e224870d20550df625182db06aa1ed44df89c5137a26046938cbd11c2320463c87f10fda1d0c3a2874b238e148c1be888515c207a483783030b2a0374838881922810df63f883cf07a23c442bd894f0b6610b4241837d121a029405488991fdd00468b98fa506a60b6c33187b5137e27144de89c71302349c65e88e11902346463c8d970fe23c443f683d1079e1d0c3a2874b238e469c008888514e22e2455a914110922114071886310f60c0c0d781df026242340888693129d22167cf901b1f7500461a98d271b2e0b6c63c8ff11916004444251a786a6365c16d8c791fe207a4837830301c629848a091a71f5d22165388b89156a038c2bd908f1f5d00461a98d2718f2322c34a852301c615ec82783030b32253c01e810103be109c0088884a38f0b6c2ed90e31f4647160f48feca37b3ef45ec51a9937e3ea2432d173235221948de51b3907e2f944b186490c0e2fe2432c80117b62f641b7d1ad170226fc4e289bd138e349c7198915190234644328aeb06aa3fc451d8ac9150a198c0258d97237e2e8c8e091b30fde1d341b78b9301c635c40c2883f238722040d7436f809618a42e785c50b8e11bc07e84b5026a15440c2836ea38324dc29384b4a37f365c0258ff10c8e19148d987ef0e9a20fc5f2888122ee06bc2a885b18b6204d28d9c7eb1f5e15443ba8509206921968d689c71a3226f464088e1138a245465e89bf17022f645ed8a3b15922a1433187f11e221fb41e883cf0e9620fc5f2886511022bac8abcd2706aa0b6c0258d9722ee06bc2a8813522ae12d48a385af03be253c0e68240a35345cc8d491b3237b3e0440651bb86aa))) (q (q (ReplayFast.packedGroup 6 0xd1c6314e3582c2142c4208999117a292c38c4d39879a318e59d8b6917c7201c63b49e985120b4a21dc89922e638d49048d3913d22f8c84f843a849309244e790c518c509262bd839505b61f8c8ca861d0c361c2c411883d17f221e45f291cf13c62784476892711ae0dfc1c08249028a061c00685b708f621525f1cd3917c62b145408a37072a0b6c31e88dd174227542e788bd23e910ee69c8be3158a2a0451b839505b639544ea89cf117a225464090bf18620c041c091cf183a2e440ef818b08762f9272acd391caa2f8e5f1909f21412f8e1e783d1158a2a0451b86630c8218f48a08845174221ec2ea85cf16fe2ba45c891dd17c64802850c39505b642844ea88bd18620c040ef91f50b9e482c3228ba0a1430f445628a81146e0e5416d86630fc6465438890a1240218743228823174222042ea81af16fe2ba443ac0e31b1621d46b850a1958a28dc3318b910bb62dfc574804b224527a69048d39213e42849048d39158a2a0451b839505b64814320864311ba27544e788bd112a32046188ff106fe473c0ef8c4291bb190c320839505b646542f7860d0c1e0e045fc88dd17ca27a48e75205a41234e45628a81146e0e5416d920513aa273c45e90bf06023e1c5c85205a41234e472acac5150228dc1ca82db0cc644a485f88b91ca940961ca82db2182435481291cea17f0e5416d889519020e048e78c1d031642fa850d2091a72427c8505103a1a22eba851c70b0ee942869048d39158a2a0451b90a11186276c8ca90d1175e19048fe50a19a720e5416d830101a616848fa4d39872a0b6c1aa87b5137e27144de8ce31a4e235c7198c810fc6465453382ff239e419c38881df21420dfc1c087ef1eea062c86a8d391559428683382db072a299c3f58d371b2a409c45385ef214540ee4df8ce3072a1f8c2858d2706aa419c1e883cf1f5e1904852823a9c6b22641ca82db22e6198c85092092076440c3f889e313c2227c45e8d0d19c6235c3f1919506fe0e04388909f1c6947ee0c3904ea20740ec84f91fa9ee315ec4a289e313c223b467185b308ee48024a2ce110af60f343f6874b2206480406e89d51ee225128fdd03b072a0b6c8fd8c310602077c90285db0b9e2dfc5d08ae90096482c3a5854b08ee1fb464484b4a4170f3c1e88ac51502450421dc43b109148161ca82db23eb2e4472acd8b15d110ee5628a81146e0e542ed8b7f15d203548bb881b0e22154421d87e31caa40d281dc39505b60d543da902d23f626f464087f11e221fb48e783d10e8a481455a903b21da47d2904c39517ae28cc5608355240f40b47d48a63137e338c69387e320ce444e285901190824042879c3cf07a23ea430490a4a14322641ca82db22e6198c88990f30fe2278c4f0889f117a343467188d70fc646541bf83810e22428471ac16105b60e545338c3106021ed40ef8ac517f23654411892b114e2174126808701160b0c71a829d21aa155c1218609009647ca879d0a1079e0e5416d91fb18f20c047f880d3240e278c4f08d0d19c6235c3da87e3158a419c38890270c1243ca903c2db072a47ec18080d3079e0f341e887ed0e8a481c81d85a123e9481e16d83950602034c9028ae901c643ca902c74b0e8a3fc416d8c79079e0f341ca87b5137e27146718cbd0fc6419c388876f107a3ebc901c4dd00763fba900d19523fd440e88191ff8c3a186c7d751fd8c1a183c7d751f58c122a927f0c7b50af63f8281dcc3103be3fc456291f50f6a086c4df889105b60e5418088d720ce40ea8fdc3951172230c64089db13921fc43f687e3232a1ed43a58bd30e2228dc5408ac51f5e183c8fcc7d7175d47de16d8ec2a3eb02940548ac50f6a208412151f3828204f407451ef85b60e54761511397ae47bc5c79113072a0b6c6c58ae6a3e3328c78851ef86aa47b61ca91eb85b6444c76151e98b060d543da89bd11c232042d987ed08f645f623b917c913322647c851e18b3232744994fcd8af62bda44cc01122e622647e691aaa3a33f6c5ae4fe98a5e15ca7edc63d16bd3f364038fe917b247847e68bc703d247445d1880705b631dc3e48b3f15d60d141e691e91fb60c0a8f4c0d301c639ac5c951e7897a10c423351e397ca450471a51d18c8a191c40391e11f9a2f1c51d8ac9150a0b6c63b8b3f079a0d1c8f188b917de320419691cf23a147968d28be4a3c707a416d830301a616845c980e315d5478651d8ac9150a198c2ee85d70bc22bac5c98ba31702414c07186470c8a278c8e78be5107e22048ee88c11a3235c48efc167035d47760718353209245dc0d78551088635c4805d00b20693f3663b8c6b167e2f3c1e683471f993fa67f48fbca36b2e345bd857b20c3038c8304fe98fa23fa42eb91b517393fa64038c771f0a0d1c16d880718ee3fa47c283cd236a18a48ee88b917de0cb407e87d10b8e2e728eec7d123b918ee31d8648a3a32f942d68109234b424c47b4fe9900e31b44038c6b0c520b6c7f489e3119246d48d283cd065a3cfc07e820f0b8e2e6a8d2c7d1100e31dc59c4fe98fa2201c63b90fd0c7a2ce45ce8bed19b61d147f44899913246aa829c04b0af6038c1a982db127221ac45e89270b3204cc1818d971fe2110c213810121bd3f5634086870a6615ca7e8cde311da469244cc01105b645cc8de88991fa22f1c0f48fd50bba175c2f08aeb1726) (ReplayFast.packedGroup 6 0x224042808b0c82430265ccdcb1c6a32e26e5c2db213e372a71aca5f156a38d455c8c6b1e0b201c54e4e358e8a3c1469b4cb9872a0b6c3318cb91c6a3dc64ea89cf117a232444a8c8118623fc41bf8381239e077c0c5824d115e023401e832d203d38d61ca91290c7a2374530911114c932e63208c1d197244a2296c23101b20e5416d86630fd614b42ee85d70bc21dbc71a835315b229144fd8d392402275c719911a9c6b0b6c1ca876f005223e469c8e351182230c68c89db240239be01e803b148a395607181329c6b0e5416d8d8b1fe229148ff4d398c8a149c28f8d7515b6012c6c591b1096923e616d83950ede2b645308b8316de18f4025912313aa275c4e7886b117a244c7198c81237d14b629683cd0c1223e4644cb670fae2d7a47cc80711f231dc447452d8a5a0f34636c3531289318e403867c8a5b03641e68231072a0b6c485852d1887275445e8ec291f32d7c5f18b308a5b0f34485852d203e42841e78629072a0b6c33187e3232a1c4426b815b0c1e419c0b5816702c222e446088951a320e1447c8645228222a412681d111ee16b4098894595aa201c854490b96b62f8c59648f990ea39ac6118887819603da43ace6f1729135e88e86411f5d08c606c8a7d14662b0411884d70bba2b9c5c7835310e9135e5608a3314fa135c6318875872a0b6c43a839505b61f8c30d861d121621045fc89990e32292c45c889519020dfc1c087ef183a062c1508be489af135c1a98ae689af2b0453e839505b6198c26b887593aa273c45e8895190230c47f890e489af2e3c5608a33072a44a431e9111173d08c65608a7d01b20e5416d866307a20f3c69c85dd0bae17845738b8f173e2df46c580e30c8a23044228d1910f635c430e81ae81b30e5416d80d90bba175c2f082310ede135c3f889e313c222f44768ce311ae299c3f1919506fe0e043888161104621e443a835315b22b6c30491fa90eb0b6c1ca8a6702c22104457883d18620c040ef80b9049a021c04190d5103618242f88b83224a2dba26bc2db072a1dbc26b8353148a27ec56c8adb1ee22b5a26bc3cd05b60e543b7866314be00a426b89d5139e22f464087ed0e8a21d46c58a45128a2b6a43acb8916b62cb45c5880723651dbe0538a89154a21d455044d7872a1f8c388919514be1dbc44384d6805300ac01488a118f243ac4fd48878c120e543f191950ede1c441e888231caa220401e803b148a29940d7904f026a1aee438894a89af2b645308a1716de20f47d7804b11fa1d2c2a587ed1912113a118c39505b629f45198ac115ce2e3c5cf8b7d06a6362c2bd9053009622fc45c88f713aa278c65e88e10fe23c443f685b307a20f3c35d8529231903661ca82db0cc638d406c87f113c627844f28939117a378c67188d71c66299c3f1919506fe0e04388870b02c223e4411884117f236541188879115e24ac1a3901f09ae18246218c6d049a401c043874d053a249c0a2800d01ba221c36491e30aae12942cc4c6d917a077c0e883050b26249a621c08901163f240a244d7868e407c0b088f91b2a378c16d866309ae44743a29159188523e603d807d00fe2a742968ab5100e3f4c6358fe4846322f416d8395060230c40ef816114ce227c331882310822fe442e88af12560934043808b0e9a0b0c14e90d50c1247cc3be82430096155a06cc3cd0a5a03620aec70b0efd036671a83cd203e08c406c89cf19021fb43a582db072a275445e8a6713060f3c1e88be502ba07a438590c30d3d057611889cf19021fb43a284d702b903664e78c810fda1d2c3a289d71c6605741a983cf079a0f441ca84d70e16291406c80ab01521dfa06cc9d5130607a434f868b0f5240ac45e82db060a273c479889513ae38cc5f280d910b224748f9850711f103664c181e90d3e1a2c346902b117a0b6c1828a67113e2f9442488fb2126137406c821b21e20194162844b0efe12ac11f423182ba0f3c1e6839505b61f8c8ca87110e16407c850852d0462183c8fe88411b2a1d2c45787ed09ae278c4f08de311ae45641268385188705042f888130d1e249a118c3cd072a1f8c385852d2142407c388919502ba0f3c1e88c430c3a47fc7088823108221e4457874b0fda279471989e111ae278c6f182db09ae45641268385028a03741828231046e1b2428e877c988714b4850901f05b6198c88e816b02c2135c3a287ed13c6278445e8de311ae0c148ac838518da310a26bc353068a135c8014c6d846e08c41a2874b0fda278c4f28de31c661df428e86c918da135e3e588071ed505761e783cd07a20e5416d901f214214b426b89d5139e22f444a8c8118620c047f887ed03be1d2c5f288a9049a0e140ae905717f114b654e8be31529135e1ca87e30e2246541e68a5f2142407c1e782db0cc61dbc7d78823107a21043a5885d09ba22bc3f689e313c2279444f88bd11da235c6188301204e077c06990cb0c12206c074858909ae43bc493842d0d1e14b410d8773048604942db90d71cd62d745f18b2ea143281c84fcbe3141d407e52c8be314a139561ca87e3232a1dbc38883cf23fe38443a59027203e1fb23b7c3cf079a0f4416d906702c222fc45c8cbd112a32041c287ed0e8a1d2c3b78e55049a22bc4559203011939560ef81c9047938d61ca82db14662b0469c87f113c6278467188d70fc6450c1c08e3518c7)) (q (ReplayFast.packedGroup 6 0xb6c1aa837d071e062c57582db06aa0e3c0c5902d09fa2b8240cc56d0d0d13f616d83550fa22d9c3da87fd0e5208bc1c789bf137a349c64082ff03ba1ad401b8ca50ada19f43438629080e386c3f6437d86aa0b6c27e902d03160df227ec355079e0f343b583930722188440c8bc71f5226fc4de89c71916349c6408d1909f91ade3f68d1d0e862f3c37086d50f3a1adc2b7856d0862119227ec3c715d6038c16d830303be07745b68809159628f427e9033179e25443f686290cfa1a042b781a91ae22e024a8ca3b15922a143a788dd9f5e4504846908e89fb202427e873890331dac1e683cf07220dc6310837089fb06dc27e462186aa0b6c34a81e90f6a26fc4e289bd1302349c65e8c790606475c06e85951032253c44888b30d1a1a2431046bd8ffa14b639487e883a30f341e3812722e6074451c8ac717b62e4459e8b6b0ffa16842968ca5076e15b43438403110e0cf2296c7fd0fd214b41ba41d1824e45cc0e88f5d06aa47ac1aa83cf07a20f1c1c983910d7a07a43da89bf05b63fda35ec38f0d7a18a41aa876b0cc623745648acb178e2bac029885f1702012c3da89c5137a271c65e8915190234648e0883f011a220445b81af059204dc17d8f3091bb1ff444285a1045e1a046a987e883a30d5409382db22e607445648aa50ffa22641aa82db071e1fa43948ab503d23fdc65341d186aa0f341e3812722e6074481688dd17262a9c50c8b2d16b62e243fe87290fa22514652856d0d0e19f42018407067634843d186cf057215043b449458ffa1fa247cc74318a523761aa82db11331684441c0d31159218616787a290bf15bc63748538b0616d42d991470a5245020e8c3c705b60e3c35e885322b60742429c35519d91af64f78a3f150a298452c87fd0fd20dd42d0852d82ea13f620d87950d0d07467d4838f03a22b6416d89bf1a4e0d548e2837d95d60dc63fe87e90e523e8a0e8cfa913c61fb44a8837106e60e441c983cf07a21dac16d89bf137a271c69388e11a320744118837d22823ebc09589a3208a1ea42c58589102e077c4268ddb0ea50df64f187ed12a20dcc1e683d10a4a17d42c5858906fa034c2d08f5c86fb0e4c1aa82db0cc60c0c0ef881706f908c62c185b30bea14a427e8fae83a31fb41c9866303a208c435e9140846308c47c3852c8c43086c164823c8a5b1d3c4df8355079a0f4416d86630c4214b44a746218cc6217a296c9bf1a4e0b6c18181e903be0e4c296800d10a6256c310485f938e34641c9852d018604c40d7887d0d7b2554310452d938e34641c9852d0c410df6430887d06f914b64a9895d10be220c1bec111035e04c20e8c9bd11c21fb41c8839306aa0f3c1e8876b05b6198c0e89141025620fc04689a3110222dc0d782c906fa442c17d8753138a32f44df823d0d7a376c2c2894e86fb271c68c89bd11c226fc69383030262077c8a341d1937a23843f685290b7216cc080858503a208c61be8b9283a30d5433189bf1a4e18844a9881303be3fb2093d173113203645828231024e074452489ff151a198c57b85dd159a2c1c70c88f9137e258c3f84127824e07463048ee68317038c70c8c150601049e52489ff151a0e5416d8663128a2c1c093896313c2473c60e8b0303a227544e788bd112a0dfc1c0818b011a22bc8668c31068a1f244038af283a329244ff8a8d11ba14b2093caf7149227fc546839505b61fc44f189e1117a23b467188d70fc646541bf838102c21c44385911d1046210441e85f102822174446892703a207bc40d8c31060a10b406991f31cd6049c2dc8af8928b29244ff8a8d0cc623e43f889631ac123e61ca82db13c6278445e8ce311ae1f8c8ca837f07021c4438581611046210488e885d111a17c449381d103de0bfc182835723e508c65828a4913fe2a341ca82db079a2bbc579823117c617742eb85e1159a2bdc57c8af501c623e43f586452402275445e830523fe1c4c1388e9c91f315ec07183cf07a20e5416d8e11060a1dbc046920113aa24e447689270b3216cc0e38447084e11ec429476f8e9611dc7154231960a2c1c3b7823120f623e457b839505b61edc4df8d27215523e652489ff151a0b6c2e78af9159a19141ab8e19137e27146718d271c66465476f8f4c84632c1483d8663046232a431483d1149227fc54691952402186c30e864517f22be443e85c7035e2b3407e80e31c32346c0984231995229244ff8a8d072a198c3f191950e2208c426b48d9838e07ba3b7cb071c3e2c1c58291951606380452489ff151a1d2c8fe852d8fae2bea124c57b1a6616d2118c7b5182a419a06cc89905b645cc331843b01b208c429688d90bba175c2f0824913f60d4c014424985b60e543b788f906a6291456c8adb15ae34e4323863d049123e616d83950ede23e469c894513aa273c45e88951902362c1c087ef148a2b6c0c5863d218925161ca82db128a182430d861d1172362c5228adb0c8e409246cc8d9068e31b24b1c39505b6338c46b87e3232a23741c0871102c2447246cce351972372c1ca82db1f923dc465c8dcb128a22e446c49458c3a465430d8841115e0e5430482db112a320485f837f239e41fa46cccb90c3a46546e5861b1046258c1ca86091f920b6c3318d8b0602164c4a290d5204a19241c08041007a236447685b6928b062c0c7838111b2232419689449f93) (q (ReplayFast.packedGroup 6 0x2f348198a3d01be444a480c04b06a6324c891437180960d4c1ca82db1b2e0c0406a8395186207747f88ac5150228dc33184710fc627544e78913190224048198bcd08f60dc2480c71d17a511c67f88ac5150228dc384850b206644748708faf179a160c23890ac8e330d4c34a83950ed60b6c7d48a63137e27144de8ce31a4e245464087e314ce365c61887090a1607748198d6100961c643f691c105b60e547d489bf1a4e0c040698ce30fc6142c53389c5122a298c2d290ed08723ebc02084b28e33012c8b4871913322404497855b089d35865508a5d16f23ebc26b8d1c8a5b0dcc1ca81270ed614b48dd8a9d16d6283c903452d86e60e542968cb91a732b84485902d15d132e68b9812706e60e541e7876b06a633b465c8d391aa70d4c1ca82db117e22e44618cbd112a276c4e487e30a161ee451b8ac516fe2f1402581e90e2e09041229189116222cc4538bf902c246dc1c24d39872a0d4c8fb8ced972240b45c44cb98ade0d4c40483950cfa18a463788bf1172230c6058c8113b627243f687e30e861c243ce86e90f6a37545e64c6f86a647ba296c3730a5a2b644858ae90f7226fc69391ee92170d54574452d86a614b446189c912161edc5c8490ba2e6049c404822f00a60dcc29688c313b60e543f18709110a27241a9890b072a230c4ed8c6f0fc5324e62b91fc98df0f443318f8718db230c4e48fa9158a0d4c4608d191f3a012c2858d7102ce06bc43e88bb17f128f602588c31392230468c83531f5235c40998b3d035203f420d8e8f13470b3c0fd49638ace35aa4a8c7d71cca17f248bc5c90a7a342a485c7b516fd2216404822f0ade1bbc26986870f4e1e74358853f036a0b34167801b03f514b68b98127101208bc029835306e60e5416d86631862299c7f8830103ba034c29685a10d6d1e3e31e85b3008211ec23984771572311a35bc35317222a945308b6f00961edc4df89c5137a40ec671891519021fb4891916923f914b6377885f1de61ac21b9c3cd024e0b6c8b981d110060dcc59f8b6d09fa2e4c296838f0d6e175c2f08aeb17462e040718d8b0af6230464e8599088e441c5e346b7900631da296c37310060f3459f8b6d09fa2e4c1b08acb147628f45648a85078e0b6c5758419082e0d4c0d481b7059e01e427d80e318ee175c2f08ba31702414c2bd8d7113c621a46458d270b3245dc1818447228207745e389510c8a1ada27ec5dd18ed0dce1e682db06e60e3c27e878f0bae17842968ad516ba2d640718d8b0af6230464e85990872111c5b187290dda1aba296c5d7071e200c1e38db10a5a28244fe8a1d0496362c2bd86ed0dce22e447b8a290d1228b2296c5e10bae32943e8852d110a230464e8d1915ca163c1a980e3121646d45ce490b966a2ddc1b0804b22ba0cf2442c58f1b0d14b640186ed0f8e100469044fd86e613f41c78803079a2214695890b0a5a3c5c5b28f570f8a0d4c3768b6303d2397445f8c0b124a1af621c859c8a5b200c1178ca50ada1a1c20187c886e70f3416d83730f1e175c2f086bd15aa2d745ac835301c615ec2968b6303d2324a296c8030a591af62f085d710060f1c6d886bd12c628a44fe8a1d142a07a448b496390061fa440187d106ea06dc20c836116711e3e40182db1a561e3c78b8b651eae1f141a980e30dda1bcc5b18b5903d2111c1818c8712491e3e40183cd18ee3e121b9c37309fb17742914373900608bc442890b0b421fa41ba87c502ea08c63c7868683a3049c3b582db22e60744118838f09fa2f6c1aa83731726062c57543739f5226f464089c5122a32f44df8d2714c60d545758d9706e513f627e8fa491bb0d4c6c580e31172230464e88dd0f5215ec6f08ba10baa2dfa46ec8f70b321a246c28447179a1e743748b7e8c43118c70e44fd871e0b6c1aa8fa9205a26fc693830109fa038c570835505b60e3c7d489bf1a4e0c0427e80e315aa0d5416d838f1f5226fc69390cf05fe271448a89bd0ffa07743949033071e1f4435886b511ba1bbc21c8037194a13ec4ad8621008200ec2598a5c92b702ac05290e68c430b6c18080dd18f2369487088f70d1e2f2227ec38f06aa0b6c7d489bf1a4e0bfc0ef8c79137a3204470902d0c422e245388ab50b9e1f4c5cc8ae1174e13f442987ec8c430e3c1aa82db1f5226fc69382ff03ba1ff439490330fa223743108f8091bb024c04887691c2d18861db83b50e521ad401b87d11e5a2e32118c3cf079a1dac16d8231150a2b2451d8bdb15d60d547d48a63137e27144de8c8b1a4e32f448a89911902365c1b98b9301c618841818bc703be23744a881dd14762b245429033179e34743a786450a4e2e8c36485d504660dc45c049518e3a2f521b9ca3b15922a141e783cd07a2176c2e78b811746012c1b8847b08ee212404684dd116e0b247f74371896a12cc49b91c884633e94118876b079a0f3c531837084631af43fe87e90fa61f443848f8d06aa0b6c7d489bf1a4e31e44de8c8111c208c481682ff171229c455a8ba709fa077c2e787ed10a62e62118c3551f5226fc693898105b60dcc11884fd03d21a9429183030872153227ecb89174e173c1bec63d173108c61aa8fa9137e349c6cb82db18f226f464088e1129a260453187ed046207a435283030872034c2d28b8c84632e245388ab5174e173c1188b9883a3049c8b981d1202a) (ReplayFast.packedGroup 6 0x1ecc4938ac506460bc454a8a9112a70d7c19d48bb808222ea497c74512021fb429384a500821fbc44c81910e1634dc3ba88451252140c332855692031d14344870b13c627844f289831bc6338c7198c2b0d3a35746a88df70fc634dc3bb82770a0e0a5c0b68ec6894b1d14344870b094a1fb44f189e5130638cc780869c894b11ec23787450c52129469b8aa91352260c6868e4b154a1ecc56288dd8ba61712252c62908f61d1438588dd0eea12942a285551aba288c50d8c0b138a1ecc51b8a0f0bae318a46ec0410e8a1a2438589a9134e26944c18ce3190230ac34e8d5d0fc61fbc13b844502da226445dcbf90f1d129602087450d121c2c3ba87770aa2129434e897f181632044eb87ef0fc622643c7816d04e62fe244cc7450e160a8c14c8d5113161dda442cbef11ee0cb4195868f01fe040c5f448538336046a3c7c5270e3306445f246b7865a0a8c197452d8b0a11cc2db44af81aa0b7c180444d900a441a213cf3718490dce35486ab0a310dc6404835305b615bc1b8842701c611340f4837306051136404844d1789109e2b7880906a612bc5c884270f69135e22e8546895f15bc404835305b60dcc25791c5101208bc5e38a290fd230fc34344af85b60e3c72e81e911322f121b9c37311710dc62b78809045e1bbc26a803708be0dc45ed844d9f52109e4de837399021fc4314867c86e320243948ff484770dcc1ca87df024e45cc1b68371077e202422684271a721dac11d8bc5072a0f3c16d835310a6292c46188dd1aa508ee1ca890b144e2ad487988530475109e1b687df077e202426b842715d111c600d801d0089109e5628a37072a0f4416d866306a611c40718d8b117223044618895193a34644ed87e30c12186c30e8709084e2dfc0258d71026606bc43d887d10e62fe40c3909688e30d4c5628a81146e0e541e783d105b6198c5c885db0b9e2dfc5d0804b08e227544e788bd122623b444a8c8118623fc41808d9703be034c06a878f0b4a10e429684af126e41aa296c47308ee311a238c04b06a62b145408a37072a0f3c1e8876b05b61f8c28584711172230444a88e1190234642968d71026a037c06a86b70b061e3c31e88f70b661a448be87ec8d6f142c30f911d12a609bc4398187070914b60b381af10f621f442289550c8a11dc76c861e88e30e543f1835305b630c41808d9703ba035423844d7879e0f443b58fa90d6e14b411dc7191f5226fc67183950fc6142c693835520ce0b6c5338a630cc62b645228a8915ae173c26b823b23d22b6a38cc5db15b11ade1ca8fa9137e338c3f1870905b6349c53389bd1902298c1aa866303161adc2b785db0dde1e745528a610e8640ec3f6444d889a0dcc1ca8d39089a0db41b987df06e20efc6498cb8889b1134574837306e21c64676835506da1f7c63683be8e330d54226837323da2b62226c12722e60db41b987df06e20efc404822f072a0f3c1e882db0cc60d4c02987190316038c6c58a81158a22e446088c311c234644ed844d0c1218745bf8baf1ae206a40d7868110f618a43258845174211dc8b84719824e45cc1b9837106a60e5416d88851722310c38c485f8c8234723c7cc810b0618f43c787ed0b661b8475f471986da1f7c1df8809045e014c5c8885f18de22e44708719072a1f8c384836d0fbe0efc404822f00a62e4442f8b7f00960f3459e8ac5150228dc1a983c70cc62e844978bcd11762402497c3bf101240cc14681fb078a007c7478177150e1a02442c12722e60db41b987df06e20efc33188850d6d1c661ca87df06da1f8c38485a10b3a05e407b83c501960a342e385c92066194468546b78e32298c50b86b6910b049c8b98809045e014c1a98ca9089b0e5409391730fc61c24442437186e60e541e781270ed60b6c8b98371125e35841a9818b1b1611345b58bc51186354c40488dd93b615bc3f1870911b9358657483cf07a23ea4296c9bf0c120b6c1ca8d2714ce2a24852444d872a0f4416d866306a6062c0718d8b117223044618c9d13b61f8c30d87090a5a109e6408b6b10122b145408695094615bc2ea86ef17421e742bd87430b3223dc3f68427089a191447d9140925f0dc41b98395125e34e4649c39505b60d4c0c58bd30c1247e2497c371125e2ba41b98c9319db0d541ca83cf05b61ee44df89c514c6433c69388d7122a299c18086090c36165c4ad902699270dcc1e783d1192618245078a9d214d324e1aa837318db32a48b98127101208bc1ca87e30e12014c442492f86e20dcc1ca83d1024e0b6c8b9866306a6062c0718d8b158e2dac461805313b61f8c38488850a5b31b45bf437186e60e54093876b22e614b41b888531a71242e1aa902c90a70e541e782db0cc60d4c67685db0b9e354c5258a671fe22f145388ab516ee2e647d4804b137e40ec67191e922450dc6331837116d62d6c2ed871915a90dc61ca876b0cc60dc456c890b15d2176c2e78fa914c629144fd8a8915ae2b6c4df903b19c6349c3f1906723d208ea1b8c39505b6198c1a9837117222a945308a171f52298c81d89bf137a1adc6718d2711c232042ea87e31b2e30c43f68b830476077c429437186a620241ca86630bb6173c38c8b7f1742012c1b888c313b61f8c45d892e947b080c4ccc7550dad24be46189db072a1f8c38488b911c22b145408a370d2a0f341e3876b1202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x408436b846f040612b411e91258a8a0afc3d049ef802228a400b8015002600944f7870b2235448e21f868b0d41446e0098017002a43024f7c017002a004c0088a2921ce1eec4df89810cb6267c4d781e91a4e338c352869f087e11143d5868d05fe0c0c88d8169002a004c00b865b133e004451489f713de009c44c8d95102603544fe511b8fa226d2664c0fd1991444e31e85b4a223159c3ce5107926e156a879c475096543c64f287ec986b03f461a50ef8c7a1fc2876c5830c5616d2875c0111452005c00a80130ff6001c4da50e7868a005c00a80130cb6267c4be8353140143963eb8972a1c31fec3e350c1a18226d276cc57b0b6d3b5e18b8a0498db060c0c287f091ff0adc1134071823a175c0dd4011802a004c00b8011147223fc4cf8037006a3b5c4bb80d912ea01c435a4a358572089a47fc29d006600d41af8316802300dc01a8a35145a1ad435986e10f6200cc0388a0d11fe1f7c3f38319002123fe00b8015002626d447f8037006a1ad43848017002a004c4bb90e51dd901c603780710fb21f5439e48ff806a005c00a801300660e3c18c899f135e23fc4da83950fb225d251aca1118da28d476bced9146131b600b8015002625dc87290e7133e1ed44de8c81138a38cc3b58037006a1d1406c90eb21c23b5c63650eb802e00540098977006e00d41618ed70eed439e14e8033006a0d7418b50e5868a0d547f950e1853a0c744fb89ef0fde24dc3f6819100b5437e0da867ea1af0b942c0894ea1ab14742ad4e1d888e38746c74ed9806e00d476c50cf820e413a6c9c04b1196233448a8d19129240d409a904f0a8a06a46c950cb8fee34aa14ec29d1421431e2aa877ca18b222c0f750c38a4e1b0a860c7d1135d42fe0f290dea163191423b85b2a1571fc460e863aa1531f4c4da50a78c56373a852c13103521a02601c0e30af624f418088b91182238468c8c029c57038c7154e01802e005400986f30dd63802850c5d70b8d427e09988c5065d425e107908f88f63b3a3e6c8050f9932460f48c90a113431c3f15053844a1b7a14ed053053941fe49b85568a4b14942fa506b87aa0cb40c787f0a0af1c54283902aa0a7005c00a801320771f644d750278736464a812c3d502060cb27fac7b71fdb37442db4f75806e00c42b785d509a9238e1d0882311c53d4e34c894e8023005c00a80130022267a649c5d31ce50a7600a8013002e0a744da87d114612826223893c853b2834504829d192628147a98fed14713d4e5048c93140a3fd41e682e113ee27bc3db89bf137a338c46b8c8117de1fbc7888c1d065a0cac772818f011a22bc17083cd228600cc00b8015002600d418c838f12ee0dfc103824c9927198c00b80150026409464989b1072a0f3417089f713de009c77687b7137e26f46718d2711ae32048a187ef1e2230747ba90670a16372e7a9911c992740941ca83cd05c2005c00a80131b96175c2ee8a1d143225f408380e31925372e1758017002a004c4bb80d9204a0b846668395006e00cc00b80150026372c2d189ba824f0bac0935025869227f214eca0d002e00540098a25053a05fc4cf429d941a28241e682e113ee27bc0198017002a009c00980351fda0c5c18c89b1068a0e3c3db89bf137a338c46b8c8117de18648a1837f1dc6307419586171b2a0a7442243ef862e0fbc18c501f919e0cba714c1071c52373a80ac10b0b693e1e7c38a24a007208c471839e9fdb00cc01a8fec99f3083c1a78cf90f693fde019803507660c627fac34506963fce32d8a049fdb0d8c18b4fd3855e0b4a770c3d11dc1062e1ab818a9f931d2c31b87ec8edf19143b74e1f9c3e1f8a7c6c3d31dca1fba7c3c017002a004c3098e5f13753dc681581e91e9b165c1814f018eaa426a779c1e10d3d3b9e0f48dc39b861ed276cc71d0d693afe2eb8e9d900e34a2725c6d51c871b6c3ae82249c371a241078f3f118e232c4c08cbd122a264434e8243096e1b1438482bf0a8a386a71ac68b0d1a204a715c1e921120c0a648c447185a0c0c3d48c909c0338040124e1d8f52166235dc6bb0265385e34187bd0cfd384687583029b971bb46e58a289c03001c4bd4dc98af6038c6e48dce9bef1b1c0828dda9bab1c2c0124dcb802e005400986e70de625ec4bb90b1142936c6224844117e936963e989729b0f173c2d04d858e4e1c9403c4d6b841e1a3c197810910351cfe03a80730e7d35862db8d539c861b1a365c6cb096934e637984d499db11f423f8be687770ee41dd8078998f233c3d7493d8af6038c49e8598997315bc26944a188621282649c32d180b30144634c6f8d1237e41078cc698db1dd462a87b4988f26044d34c438aae449c4954c3f930622f4612c69f14cf1eac17f4a63833206e24edc4470afa262e7f9869c92032acc00d8019136522661cd87170fc5129634682dd129d001e38586890e8a24043f787ed0322226425286c31cc226344c98de3005e141c4c08ce31a3226a461587e31a6e1dd43bb816d04ee210441e80671b2a24dc33288b710b624c442282c70aae001c01e803b1bf208dc22380eb125f04cc52244a58e8a24043f78899078e1fb4344870b00821294293892f1352269c4c18de31a1a338c615869d1aba35443f184230406141c0b682771176276c48384810b56262a4edc5070406070468683c711f6205c22585811317) (ReplayFast.packedGroup 6 0xa648e64df7985e238487585b30b721d3c3d485850b0e37da875cc2f11c2468a873c2bb07da02743b350a98ba616724d0c589134142962fe87db032605bc0ab50798eb619442a15077819616820a1c5f5031205840a150418afa2f8281dc7e90b4a1ab418c502d930622f453386a09fef15bc2ed867c9b5b1c546d641b1900a3fcc20c81b100f13fce40282cf082d3e1e54b801b003200744db4f758ade20243434f71805e00b43524f538dae1b542458221009134b61e68bed06561d0c6964f2d9516006c00e801912f93c860d0811c9e1b05e407b4e818ef60cac196820f020e2b8a3bdcb9b22ea2d1a213c4230ef500460088426877700441dd404f8022013a238c01108e109f6008827c9b0b00446c24e7b802241da739c0112081397e00890789c03004479640978022025a6d2c0111e1902560088094808b0044022409980220262023c011008d34f60088f20809300440244a578022295a39cc0110e711c86008872099c3004473d437580220dd2652c011194930860088c20980300446004079802201e264ac51708cd324e31e87ec992305cc0ab4a398e861b7a518c28104bd28560088a14944b0ecc1fc8a24945b05d420d4a2983fa0c4a512c175062928761a582d914333a043da47198a3e1c6250ac7430e8a295c4bd4a1183fa0c62502c56f0dd2133a4e5cc2b13962812506c1e7140b07845fa4a018af616640f489f708820c0c18387ab05be05b434f881b04f620f24fbc1e305ba0c0a4d8c1070261196e37983108ac717847bd44fd99c2166214ec0e30875009e2f087cc802f201c27e4011804e0a740088a0506ba284200ac04b206a4354259401383360472008c017002a004c4dc911b21ce005c00a8013004e0a741b089b112ee1eec4df8d27002110ee2238c95094d0ea63a18cde86e31fe4188c5e10f8907462c1863d1b19028623d8071888e42e2037c7450ef901b602590f2806f190c3f84011802228a400b80150026292c81d8974806b0e7406f83068067191468e4031800e0092013c031002228a40388a1121ce0a740378017002a004c4bb8037004a001c51680271472196c70089f9133e286452f897507b2353c19d822305a601b440380a0804f005c00a801312ee00445148037004a00c438580710946439c4fb8033004e00d43dd8eed137e0e3c0b6898119c6349c188899f1132415c773902b00ce1eac34589031ee2112a01bc017002a004c4bb803100e22844873801114520a743b580371c021ba44d8897b0f761a244df89c5137a338c6938c810cb6267c5258ee712ea1c241ec833b0406089c1d482b905562894404856f0f4500de01b89c5006201c450887b306e100de65e876b006201c450890e7002228a414e8017002a004c01b897507b2353c19d820303a226c43d989bf137a338c640843b133e07a41d4823d144a0afc7ba8809023a06d420e443b806600d41d18310875300445148cbd181627dc01381e920ae226430c823d108222dc164829b05321fba01bc03100e2284401b8371947207463e685df0bc22864050c613144900de01880111452439c3db89bf1a4e292c7f9403180e228448738011145200c400b8015002626d47fb899f006e43844d887b7137e349c4be87d5141a0b6c4bb843b22e607a40e883710606176c0718a18806f284400a8013002e3fdc4cf8071053a00dc51c86f30ff625dc3e485d901b232444ba8f871a9d00de50880371fee1f548b98a0c806f284440090e70f7626f464089c71a3226fc0088a29002a004c00b8ff7133e0a7401b83e1036a10641c783a9141a40b44bb4037802e004c00a897d1a4e322c0088a2914223fdc4cf807121ce0a7401b85db0baa286450e811d0af6038c6a78599141a0b6c7a98302806f28444008017002600544be8ff7133e01c4873829d006600dc050833d01fa168450c80e321490286400829d07be02842b1867c806f18a469e829d006e00c4009833d067604742e18651099a028433a89fd85561072038ce5f00e200445148a151432111c8738017002a004c4d887bb137e322c5088a01136a3fdc4cf8da50afa166407189fc9403005c00a801314621f5c304897293df160c889407180e22844873829d002e0054009865b133e27bc50089bb192639cc3de8c911f0e353c0bf8a0c9f0f0a7403780150026047419c809b032a089c20e86e705a5324614e801306760cfc1f0811c9403289400a8013002e17fc30990a912e527be0088a29002a004c00b865b133e285414e880712fa13f450c844701c627bc4c38989193a230c2cc87ad060607a450049ef802e004c00a897d0cb6267c14e880709fa2864071801114522804253c1e919221eac61640719422129c51c8c490026005400b8a1121c226d414e865b133e0044514897721ce009452f89751a9e0f6403789ef145a0cec11182d300da201c7c3406d80da004c3e7841d032a01c276bc195083927be87587c6894f280401980351dae28544f790e7002228a43dd89c5122a32f44df89811422005c00a801303d2449c2538c2b145a44a44d744a7802228a40f482eb0e1228c40098017002a00445148a15053a44a44bd91470676080c73e84a70481451e14e83d907be0f8450680a122e61d5c4049110a25328543aa86d70406090402589fca24f004451481e9002e0054009902b124a1c2451689af0eaa)) (q (ReplayFast.packedGroup 6 0x38f48c68aa701462a8c2ed80af016619fc049808f016219848718ab71bbe2b2c31480ad012201a4035876b000e1ed43a08abb137a12446408a7b0fda13cc55f87430e0e1b7c3ec908295171c246074a3f9fa2278a051c22f153e201c563918d154e02cc05787b3137a32047248aab0b9e19fc3148abf1536028a4fac60f0c1a2fe2051c22f153e20245618807158e1ecc4de8c81015e02cc8c68aa71c922aac2e7867f0c521fb43f8874d0e96023c048809301622abc4e38d19137e338c54580a3151e0d64025912a8147377c565822f153e20245618a3f014627d48e691dc9c93023c04880931c9218f46a251dd947e028c02d4e49845e2a7c4038ac7151620245618ddf15961ecc4de88e1190226fc6718a3f0146024404789f501261fb43f8859f0e9a392455785832362373c04688ef07ae47368ca91fca393007c0ab422f9c924634553822f0b9e02cc0578683011e024c33051c58fe246fe0c685b4a3770e3c1a28eeca36f1b8c3e351b588f637dc4874cbb878e32ea8d9ce490cc13bee3a68efaa363041432385b4a34f1c4c3f182730eed42be29590ae86ef23846408376a34b07dc18c51a38ea21fba69dc4391a7546360478091012635146ef860915952a6e7888a9a8a3f147c2958774a29f0d4c49e40b1816602bc33f864b01622aaa885c4471c8d3d9e18b80cb19c1391e3d98c170d41384e104881a9c13469c2ac4d3592561562622c0fd22612a5e4c889e51b792a4e2bd8e449487253c46dc8c7181114862c18f6721dd02c60588aa3151e38243dd89c7129214848c690e88a43236c7098a43157614845478e090f7634344f189bd138a245465e8a930dc22b0c0588aa3147e028c048808f13ea024c69a80d3016e2a2c082804b231a167c62284dd152e206c731820501be038c4228fef154e0b142d38d950872154481a4c45951e38243dd89bd231a311269aca8f1c121eec4de918d1c26290c2908a8f1c121eec4df8d2715261a5451f8091011e27d40498c81188a2a5c7318dbb103621542c380c111ed2a5e69a8a96840b0b0c10282429b770b748a74c45951e38240588aa314862aec46d85210dc22b0c2cf8c81151e384c51f80a30f76271465e8a8b020a012c424874d05861fcc1518242952736ec709459f9902340a290ce131b76384c88585af0b0a161c3d687a9156e1ecc4de8c81231a02c44df89811546322c4e2891511c22a4c55387f10fda0a9c0c68d270122023c0498a971c8e398c8d18521095a10e42cf8a8f01a631128d1ca3f014627d45f28849102e218c0f1810d0d420d5c21c89f72327034c2cf510b956e1ecc4de8c81231a02c44df8aa31c2623843f887ed054e06346938a3f0146024404789f5012642c42d98be5109211cc8858a971c8e398c2528a8f10360d540f480b705be0c0a885ca3f13ea042419291a49c8f1ecc4de8c81231a384c69ac7f1078e03f469a4a9381fa111c7238a931516041c54b87f1078e34d665f8a9e91b702c45518a431576384c6c887b7137a320447089c5122a32f44df8c8b0b52024c46d8ab7231a442c55387ed0e861b5469a849aa21728fc05189f50af6111c2d9859908de11cc0b5910b1516049425b85030db6080c5478a0d0481236e0588a43157636443db89bd190223848c687ed0e86236c86c85a90126126c36a48db91b62a9a8bec4390d5d391e2bd859901c62a2a709c091011e024c3d989bd11c227bc6a2ce49155d31161aa8e468163290c55d8a3f016602b44fa84a3188a2adc8c680b10dd21ecc5478ac3137e26f44c088e11a8a16e42da8dc708de1ea42c385850e9613342418439120e1a840f088169a8b290c62280b10f6626f464089bf13023512704c3591515351654580fd1576463455b80b3015a041c0828101152e351470484cc9a8b1b446a24e098dd22b0c55f84390fda28fc05189f50e9a1d2c5f290930d3a1c2c3e88aca816331148c68ab7147e02cc05880ad014627d426984d508de10e46c887b7137e26f44c08c8111c216cc2dc87a90b0e16143f687f10e860a9c0c68a8f0d3a1a8438481e10f42205c561874b17c931165218abb016602b43728c4509a62a9c2378e131292271c7044e138af602cc05785b30c5218cc33f8ab29c131edc6c8cd911515290e05980ad231a1ecc4e289bd13223204470917d1c262a8c5218aa70af616cc23784d30dde38245614e1391c2320451f80a313ea11ec6c685b921d61ea42c385850e9e1fc4363818d1bb62a3a521c6b90b52290c37784611586384c3a290eaa31b18cc55980af0c5202cc33f517d956e45f45598633156e45f48c68a8aa2fb45f4117518d956e2acc8c686bd0f66271c4b889bd190226fc4c08689147e028c048808f13ea024c34e86a104f2464c55787d3159636f400386190e2a00cc6a5875100ce2fe44988be5031a31b474385590cd5464e3d989bd11c232044df8689147e028c4fa858321de27bc757894f0b660a9c0828101038a33b28c6c091011e024c55386130bfe2b2c3e98aaea3131a843d58302a2fb45f454f44a189a6128426a517d900220245658007158533a61ec835d00e645740b88175071a10543ec82a919d20c4a8aec35d0629293e3d68a4ea2b70cfc47f833ca28f008407c5113862e0c4c0bc9112a2530c4c893c3ab075a01e288dc31706261ac435981790a2e444e1488078a1e7) (ReplayFast.packedGroup 6 0x169295fc7570eb247ca286c451099e143421b52bd85d223da95dc60316613e4e08a85cc9a7738cc48a87751a7612b209ec13d1f254ae65758bd91e1e2ef295bc4b300962baa914c019044648a295ac3390dbd4ace2e8921ea563168494480f6a55f125c02452ad8dbe1d6c3ae801aa55704641f08342a53f12641f083df253d4aa624b86dea54f1a1c3288572a54b394c2e8853314f54a8e15687a2a53308846df86df0a824a8c74781a323e64a6479481f70dfd4a8e2a081a50576006a950c3e11a820d741ef91f3067d4a7e00d9292a53b0ce494c86dea5371d843af91f2a5331d6c3ae91f2a52f1e943ce828b05a1222e445883ca52b1ce43d05293892e126400c8048a52305dc0dc49c3803a006400d89c2a51f088c73d85cca51b137c2a18513086d435625990d5096d4a2e03c84630b394a2603a81750ae619fa943cce101f201cc0fe4d1b86b2012c3dd8d1b02654a16410823ca5070d640258cb6a5031b5c1118c70a4ff0a1c169527d8a62126a93dc5e90b4149e61688e84a4ef07dc18b5275862e0c54510837324d532ae6558598a4e707e488986b491c737b46e486130c2a18440f588e2a4e30d2c3dc526f8af634fa936c2ab05a5443e281910e9fdb15ec7f687b28f331e643c68292a4d70ec41d780789c472324493868f1c4549a64028e7094c71a1c531867ca4cf0a0c131526584460cea5fac38707060b9c1748399072e2fd2931c6eb21c13f0e36b8fc30db549862ee925f900e1f228e6c1f70d6927d64df89bd19c632044fa91cd0e9619043f649f5937a32048e789bf19c646543f88c1d0c8627d45f2525da42a133212dc25b0035496e04f8f290dbe1b5c372849aa4b3088437e47978f2e1a021d2c3a7074a01e292bc6e518e149561b48312a4a70f6419d4d898fde30746c441b1868a0c5c7a2406980d206c2889c069222544a60349128a23701a488d401180d200421ddc0690775013e034804e88e301a4238427d80d209f26c2c0691b0939ee0348e7a9cbf01a472f4e0180d2380200dc069003500660348018803b01a400e473980d21ce2390c0690e4135e60348d7886eb01a41ba4ca580d23292613c069184d30860348c20983701a460d407980d201e2928c57b17c1493e2bf858117d149360f58c2b04f60bfa925c6e90eb6123c36c5249a1de2ec2923c71d0e0d4486034801d2241491629e85411b81490e6178bef1b4e49063d5832ea47f2ccc1078bb4a47b200c738523b994643ba893c069224d014e03486eb00a6133a88fc069003a447a8f6c069067e1b6c8f686d6a473171c91bc0cb023548d61e68b6d1e162d5a2a4c4790a9212d2919c2b9044948c62d085a50bb6119a917c01f187a0d7c0658a20a45b1fcc915cde501653b16034801b003200744ba484b93222794762413b8a6e10d427940db97f2205c06d813b109548a608b8342a44f008408e51f5833647d23c9c6810f2619fa83cc4990ace41e2912c1750371488e37086d6a4431b9436b521f891a1712900c1a5240148762a884450959486e034879d0ada32943f45219822a025290bc7090a8a1e7290ac06900a5484e4f08bec86670f341708332a42345cc586520f800e2c82906c0690cea06dc39087a2991b012c646520b8bae1712904c2230dad481e4a789e10fe9481629e8d40839f073c12652038c8e1fc40c685baa403193473151ff84460d8419d51fd8ade178433e51fb961a0b845854ab396a62d345788b4f15662c9a8fccb4d03d22bc2539ca7315dd47de5a9870b169947d60678156a3e701a400c8470a2671a2434e50ffa26643fc5c351ef8af634fc3d7847f08fa233c7114c05980a30224dac0690036007400c89b4a3db068460d51eb857239ca8f4c1190b8d39ce0348e72a32300048c84d2d85c234b211dc2eb047538ae1a98e2a82ff0bac0bf4dc985b23722843c6e3210d1d96034817100f11d8e3b1809f0ec9464601e9190988702ac62150bb8afa42ea27fc42909fd28360168a0c99db01046764ddb807e376a8f1c3551dcd37261a48dc8a2c3029c8b05087a036421a7f2ca2b1fc9188639586208e3302ac38c478f80821e3a7bbc26f1eed420e1589082814714dc0514a3183ae28c2429c0cf10a54776268853109a925ee034801b003200744bd51b380d2006c00c801d137131c6638918c8027033c009518d80d2006400e801b14ad35060348d409ce7006c7395089972642445d1454d8a9a0c0a49fc871127d3bf6101835d1dfe0cea74bc3cd1e7d392600f81f719c138f606a830280d743cc0354e3983aa1b6a6f9c6330b72316c6a54ddf803e03da66ac04b19aa37b26c8cce11ece007c8ad4d458dda314265ac395211131be07183490601309631b8d1c981f0e543f14acb84ee09cc11e4ac785b22b0e80f8994957f075c0fe4abb93aa1f8a55bc9811a4e3092559c70b18dd2aae00f81d519c12a7e16c832e812722e45f78f3e81231a340e0869e811f1d443f782a3016501a604780910126377c5658069153e2aca553c603155d2a8e65a832e953f180c6a24a9b85b23bf2547cd2901ed1d0601080f6845f18dc74b40b38d121b12058c38f03ba0c4a057c1d503f902b63878d94814710d424e406b8e9a1df2034d18d154e02bc05980a31546176c33f822f00d22b1c049808f1bbe2b2c71c8ab710062b0c0038abb1be646ca034cd91045e))) (q (q (ReplayFast.packedGroup 6 0x7f41f8831326814dd623d926ea6af00749a6c019135d4c8631483c725d50fee1fd9320a62f03349a65311819e0472631c2b70576026c9aa83c70fa61b7c988937518c64c5a990c3f90d0d318e21c932326de4d541e084390bfa4cfc26485c525f62f046318bd52606001c982531787ce4d5415b82bb0dbe39a43e9936f07820f1c21c932109924d5c3149316a6ef29dc3f153578bfa4d5c33e867f0f7e4294067833ea6af20445ea884726ad4c8621c87d326aa0adc15d86df1cd2026c1e083c7267e4c842fe5375a6221f4c15d82ad26de13bc37987a308da201440187bf00ee4dac0fe831326e745cc5a05311a6aa0adc15d86df26221bda9b8c00717ad4c6e6af935ca6234d5415b82bb0dbe0ab49b7931b26224d7c99e531188722f4c7a587b5137e2604988533f88d211b40108a5aa6374c6c99f83e6a6df131c289846ca67f4dbc9aa82b705761b7c5e98e6908721bec26383f7267e0c4a9b7c2ad057649ac1fa85130f454c6e15d87d3055a026c1e084ef078e0f7c9b7807500ee4dac98d8157019a28429b7c7d3078211ac23680210992131c3d1880f26324db6852867ea6d701d403b83c2a6ab12f4218846889df1f6c277531797aa29dc3f889e313061a745b14f4983e60a4a432c7f11e922f4a277c4ef12a2006c1598d4110ca1aac0ed530997962c145be8b3b15ce425c5cf4d078b7a126a4a8c1a5033a2542432c7d72612026c15b82b310ca13240ed801f09de39949aa8d0708724c5a9aad3550bf9219668384ef1cca026c011801f0872119c03a81570bfa4c5c4324d078576341c25e8f269a0f13bc73282bb0136008c00f83c70872119c03a851310ca055c0ee85fd0fa618a4793849b0c96341c373936525f9341e3e98d070dfd4da653b86a50fc62d341ca8b1a9a0f0ab415d83c70f46203c1ef8d06a6131f6c984536784b2076a97dce6925f54d9653b8bd4a6c7001c5e8530989de4c2435588650fae39929b0d26b062605ec1a280d30f7616645c8535d8fe21fbc981874526094c26277935d097a008c21c846b0782491403a8865003e055c2fe87d70c52006c15d81dd1e4e39a498486f317a22f0435092ef12fd4c2600d8f2726114d7e40487a2a61339a40ee9308a62f07741e38629262d4d76011846908ca1aac287886590ca49160d2819d0bf9219600d8d410566076a277c7db09de219426484bd08c211743eb809d013e0fb492283eaa6ab4d342d05245813a007c2d0934d248a4d4c9aa935b8c9a4cf29aac5a126a61f4c9aa86f3002e4d669a49357a2e62d345a7800716a54d5637b933d10123fda9a9d33501ea07cc03c52459b82491429d85fca69b05c40ab4865813a1f6c04f83ed07d613bc43286ab08c64cd49a6864d26a31f5c99e534d8fae027404f83ed268e0fac00f934d0dfa4d3e00b933ca69b027c04e83eb267a159c4048683214a0ff49a5c53b0f454d268b98b56a68f027c04e801f0fae08840ed924504c601cc0ab85fd268b14dc29d8dc090cb02743ed809f07da0fac2778023003e10e423380750a1e144c0ab85fd0fae1f4c314864d0a82491437d8865078e10e41fb88050f461f241f8859b26870c549a0d173161a47e498b533f83ba391c5e0531f85b6248298eca77181e2bc48158b4c89df1f6c04f809d00460f1c98f86ab263a138429b84ef0a5e14e486e846509920fac2e292f7a5ee0ffe33e83ff0cfd4cee9128318a65f13f43d95329971e15ec5cf523fa47e2bf298ed31f0d561f6c04f809d004610e41f683eb26524c7437690dd06c24cbc31486550c9a1f5c3e9933b06264cf68b98b50a6770f1c963927701a64ce63f889e312722e3499bc599266315ec5ce531d8fb64c7c04e809f07da0f1c98e93310caa19343eb92f6a66b49ac999c35d06254c9e5a3857b16894966011846524b24c9a998d329265f0274011801f0fae17f43b1815700ea119425e84c70a854cb6011801f0bfa055c03a84652657132425e85c4a6531aac04f80230fae1b941108465264f076c03b8262a63b1f6c98f80230dde119404e801f26394c7e3ed809d0046007c1e3843908d60f04234807502ae4c7c992c6f30dd61f5c3e985fd264739a4990c62925f72f5453b92faa5c34b845c4531f8fb602741e0801f004611ac98ec07502ae0f1c3eb931b8bfa4c6631492eaa62f4c54985ce6913064c2a98ac9e30fe14c4e4c1931197824c3e734930d8d422c7c0f48b0287ef0fec1fb87a29a0f2f4c7998d06a6171a845e053099782391c5e9486597aa39a453b8bd125f22192983cba30c662ef2971d2e317314c165da863317354c0e5cf863317714c0623d8b7aa5ff2f2c23d8b7c9cd339a45e052fd8fe2278c4c192e6a5f71fc497cc9e313064b7297bcb9d17a61ecc4de8c811a962eda97acba10c662eea979c7b325e326f4977cc8110c94bb66af87f0a5d71fc4974c9e31a1a4b92973c6a517814b963d98bd2a5c718cc5d952e18c262eca96fc2d906554b7634e8bc0a5b72d6c96cc61316c14b5e26292d58a261192969c50322394b467fb85db0ade20242d09023a44a19fa442c88511ee0f4c81152cf97d20caa018c03112f14b362b9867f09ea4292965cbcf0c122ea2964c47b0af612b46348932a58f01d403b83c480bf017c05943cb87920f2c5f2481990122062962c5130d0d4b0e3858d68a5830f7c20e48839106) (ReplayFast.packedGroup 6 0xf1c1ff8bd312431ecc642886597921d145e843ff8d56118c00883df08b61e241e3938501324cf41ff859b26fe04e42fe80d10a7614dc95a43f985ee4804231845b16ce1e2435584ef078e0fe41f68097124218a44328dfda4d637f2490c78907da027c73283c70cde17f42cd813907de24821fcc3c726320fe2008c35d00220c4a1fcc2f70dc24804230843907f24bde5e987b3138a2454755cb7b16062f245ce8eab15c948065b382f70d56480497b86ed26421bd431483c708720fbc06993950c964ce299bc7f113c624e499b5395976e4e265ea93798c262e32990c78907da027c73285fd262e0fbc37a52f785ee2d9c90093210f120fb404f8e650d560f1c2fe931707de39942fe813912432f4c7a389bf11ae2c7c7368b5112422f52900cb6707be1e2417b86ab09de4bdc37686e30de24e2c9bc937b24024cf29bdc3611b214de637182270dda1d8c1b086f10bfa4de42fe937b2712175c8ad91f50b8201d49c9c5790a854bde1e3931925ed48063269201024e3b129c2c76723194e0e31483df078e195400c92ed22414bde5b383df0f120bdc35583c726d24e0c9c9939525ee17f409c938517a94bde1e38e650a5e4e2c26492f6a72b1bbc99e88091e0e144c2b3801d08c94e4e37086e527164e362fe813926ff439c5e987b3137e235c9bf8b1ea7070bdc355878916ce4da41e3932b270604e42fe938b8a1e10cc2325385a70a4b929c4c5c7271217129c2c9bf190a235c58f931f169e1d145a95383963e2f5497289bf11ae4dfe98f8b5087f30bdc355878916ce13bc9b483df0dde4dec99e856710121a0c1fe81b707f24d7c8ad853b26fb47d42fe537ba3e6342c2e65369a66a0d742878317262e17f29abc7b326872d540938b228ef72cbc3bd8af8a68349ac18c43bf81e603c41df829300f1439e5ab8127164941de5a3812716293e7607780d09d5711ec85c4c7b9ece0cfa4fdcf9d13f530a69938b471b9e2b4a3c4c09d1cca49123c3c6ed0deb2c7c0938b5087ef31ec50542f78fb61f4c3c3895109de0f1c5b383f70f120fb4873809f056e3aac37a864b270e0bdc2ee88070dbe1f241fd84c70df10bde31484390dfe1324229809718522f543f889e119c6278c4c18c6326d24ddc17b8b1e8deb25443c483ed013e197c37a8e6b26860fb404f865f078e10e437c85d30c524d9498e934125f91bd64a8878907da027c32f82b721ce41dc26485bd0dbe1bd283bc9510f120fb437f8453012e1bdc83b85f2a63b168491b80f3255e17223c4c95107be1e2498e87890c520f1c21c93570b364bac1b093650fe2278c4c192e703ba0c5c9a053578f1218a41e3843925d60d8463b83f526ca0f1c3f889e313064b9c0ee8313268345cc6c1d1f91619348e69190348f131e2400b938507ff25443378e650a5e0ffa3c4c3df12a20f1c21c87891cd2360c5ea8a7725f24d726c1d38b0992174c37a478987be25443c486eb227e17f4337931726fe39cc36886cf0a86144c2bc478996a21e249c2866e8f13399421980990f1229048b9478986ba4cf2337d3830bf90fde5b3878712a210e41fb88090f120fb404f82bb056e0ab475587a30cde192c33a930b268216840698e9d0f920d145ea8bc1261e26244618b1f1cda360c180839523f14d064a8878926f60fb23c4c3f716ce254427783df263a1e1c5b383f7002e0f7c40489511fee44fc3c486fa9cc311ec730478990121e2434190a507fa00643ad935e8f131e242b3918c91ff0d7451043f796ce1e1c4a884ef07ee0fb404f82bb055a3aac9a087a3100a23fc2cd937c91ff25441f6809f0cbe0adc15d88ff0b421bec9a1c4bd08a63134065809691ff168436f8431271a01221fbcb670f0e254427783c7087223fc31493930b364d5c32f85410a660fdc97586e7100a1e8c1f89342a6af0f7c32a9356a72718a49759391900a31da9c7c655253b007400c8d3c91ff254494e86f30dce201489f88ff18ee17f42cd937ea53b254494e938f0b4213242f4538fa62e17f4732843301324e36079933ca53b0f7c94e938b09921bea9c5c5c70b8a47cc9c4c1170926012294ed293253a17329c3c4bd27014e0e98b85a0a6f74c84755466f8cda19bc3d1530b8dd24c2a4a8c09d12a13aae3c383c7013e026c15d82b7055a39942fe93170b4213249bd93831d5617742e786f526174e0436f4eab9cca17f498b85a1099210e49c28e6b0f7a1f0c755841f02e6055c010846709364b1c36f831703ba4d7498589e2a70b132437f538389924c5c1f3937f0dfd4e06218849aa6ff39ac3e19378a6f71e1c04d93170b42132415682b70576027c5b3937d0bba4d7c289937b08cd4df69a087a307ee0fd418a933ca6f710c436f86faa683131c28985708f0f1f6c3c3531d8c9a4d5a631c7f113c6343452dc7b517a51e1e3e98c6326de4d541e084ef263a06742fc933f0992296c2a185f90b8a06741f583ed262e1e1c3b186cf26824de6988833ea6830fec1ae8bd522e64c965a292758c262d2a52dc01d0032296c235478787d60fb437488ff264a150c3c3867d267a0d7493a5325a3e61da41fb833ea63b0f041e384390bfa4c849928c63078217f40d283eb07da13bc99083610c524dbc1e3843908d211b400e80770c9a15049a08bd50fe2278c4f081fd1306338c98e9377071e0c4c908534186c20f1c40286e70f46)) (q (ReplayFast.packedGroup 6 0x131c33f4a2d82f228b29fdcf7915614fe65cb8613170503de3e980f683db222c0f653f782d64cba8c6c6a516c53c9e1708b3c94af46347938a56a7eb04246764c2998522c9a9f9c0cb008903de3eb80f6a7e3184c5da53ef969a2fb459a53eda7d61d1459d8f1116a54fae5a78f11166d00c600c89b512f6006c01853e997462e4c5928cf515d54f9e3858c0ea77f192c2e252f3901a1a0c0c981b8a5d32cd40038b3aa377001c5b4447197a64bcc5e840f788e20bdc8dd86ff098e12f426486f725d24efc2d080f70dbe4eb49dc86290c96318c1a180cb150d03de37b86ff27ce131c26493b9277a19fc732880d036e104404f80f7003e032c19e8224a77f4ba499e53ad8a763992974d1bb0dfe12f426486f725d2168407993e3255a1b3c2a0834306761d9c022830d1e514ba68dd86ff097a132437b932b0b4203d407993e3255a1b3c1a191f5023a4eb42fe52ad9b82295a8ddc6f723761b3c3a1846b255a18a497452ad80ea0f0437f84bd0dee17f48fa8bd306864efa8ddc46b00ea1bfc25e86f70dbe46ec99e93e90c52193c326918d04464d0c7a292aca7d30f0437f84c7097a132437b93bd0bfa19fc40691f508220cf49df9342a37711ac03b86f70dfe12f436f80af0782131c26491bb080a4db406685fd27cf18a4327864d270a088c631536d94ae3c9c9b6864f0c9a006a202c31706324dac20284030d0d46ee37f84bd0dee46ec9f380cb17aa4f8c65f92d917194f9e235807501f14f963148c62a3771bdc37f84bd08d64f9400f91baa7cb01dc37f84bd0dee07f418c936b11fe4f8e9df8bd2a3771b7c9b28a5703aa0c5c18c8bd323762f52238c7d708e14f8632793bca2eb45d44f153df836a3dd29eec0f501e649ac03c8f490129305e8b98b55169a2bc46c18b0d169e0d5460b53db872a0e129ecc5c9019634f25f9c3cd17e54f5e5ae8dbd16c1305e3da8c1712494f5698b8318a7a72e8c5e78d8d170147ee73691faa56f0cf419d8045043a47ca238c7d308e136961e68b2c88e30bdc95b86291b4a11c426484c718c62f4c327864d0c522d9c4048f7527a61e8c3a191eb0fda0cec4f18e41868a39029e9c40d059a4f468f9833c88e34adc6d2862905ee11c463153bb8eba0b349af44718c96193432784710df54ba697487eca617088c1a14471a61600642388e7306854c2e3ae82232615459632a86570b9229ac8f991651a79369695b862905ee369426486e92776318a9e7c3cd16714f3659c834f16054eee9e6845d0b424cf49dd8b66a79b10e499e8bd31cd22f0472381dd1b224f2e1ae8b66a7931ecc9e0c9bd19023c7a6d2c6290df63694631d3c116aa2c1c59e8ae9079a0d3463153c19e664ab69e38c62a4532d5c1e68b3e9b4b11a46d285e90caa195c2df922906863a3c0234da58b424ab499e80f3150e3a3c6d252ad8caa195c9148d3d04423a3c2e192aca76b3f1459c52b796ce0bdc21c92b710124ef489f846708d24ed42fe807509f604e48fa93b727814f1e59c83cd16a14f069e093c596ae2f6c59f8ba315d60b841e687b31e662fc460453c197a61ecc79989bf138a26f44e38ce311ae24546408bef1a32256c9e053bd8992131c33e52b7a77a4adc374932b1cd22f4c79987b3137e26f46408bef16a22ce417083cd1e223f144a785ad0ef54ade9de9395227e119c2fe807509f647d495b53c193f64f129d9d3b316714ade89f85fd027210e49e085e917a61ecc4df89c5137a271c67188d7122a32045f78d1912b617342378f3313f64f145c092b716114f1659c8b5127870b841e68e9317da3f148359143183a0e64772803d17f54f0637d913f0cde171c04e938725d74efc5aa8ba117762cf431983cd25d54efe3d98f33137a32045f78b391a5a2d429ded395276a132422e85a1267a4eee65f9319a6a603cc022422988d60f0403b85fd214a150c0c9801f003208a413282bca5cb0da418a9319277626fc97253bb96a22f5446b8d2714e64c6c74953b98bfa19fc0c9866ea76f173c69252d18b4203cc85293ad25a14ed689f84670bfa01d428991f506861bec74786d10d9e088c023854302aa00629d9ce9316a14ec60f48b24a75f007c0fe53ad813a39929d5cb8d2753184c5db53a790ca1fbc4f28e330efa2f429d2c36306294e8e3268542a73323749cc85c8a7431bb43798466a73f1ecc9cec9c5122a2c0c5bd903515c94e6e3198bb6a73319548f9539797462c9459f8a9b15d54e360d091f2a11f45cc5a58b2715e22c345a18b4f168e2b4c1078633211d4e0e8b98ec4a6ff0d3c5f95371972615ec5d1535b81f20c621f6c09d07d94d365a3810715a54ce69358312a6432d140938b12a6370e5458753199e962daa8bac8c91a1a1ed45aa8b07179a45d459e52a385764a8a900cbb70c662e721f6c09f07d91e2600e801b269913be36f8e6887ff1fec63b42f78fae0bda1fdd12706310fe65e28bdb26e22f3217bc7db0fa62d9c3c482f70d5613bc900845b08c2118c1fc86ed0dc60ffc1f6809f012e39942b9849d1bfa4c6498d865f0bba201c1fd87c8a63739ac2e980cb0b914c663378c858bba4cf21ffc011269d0fe61e3931905ee1aac5b3920108c613bc22d878907f20ffc1f680971bfa027c73283c727190ffe231845b0f121aac1e383df00220ffc642938317a64c6c326934c990b0f7c9ad938487ff) (ReplayFast.packedGroup 6 0x4ce28bac6570caa48dc24e85c8a1bb15cc04e85330cdd3fa600886ab21ba1f5c3c385130de24e2c37186ed0d5610e45b38363062e4dec7f487bd22ea3afc9ca51758bc6034c92c93170bfa18a45a88865171a4cdc78983cd13c62cac59b8fd1165d45969be85c69fd33a749ca4ab395662c3272fd309164137f66fe8b8a9c834fe45d14dfda7e22f3a202c7d716a103ee98d8b4080231f4c00840f7a0b21fb2008c0f70fae004437080fb08092fce5e981b18f6626f464081b1255510165e982d583622f22132c1b1169e2cdc58093eb079a0d3c8ba41b196a22c0c5f98b3881f703dc00886e10dde03ec3eb86ab05ee06c41328405267a1f5c07b80110dde1b840d882f70d5603ec13284630d564cd45b3426588ca09943258655093a4cf403a8d9106ba17ac9b585c9022e4d6a132c46500ea4e2c99685fd23ea17341a1849d013e089a0d8c0f700221bbc37087d708724bda008c0fb0fae03dc17b80110362099420282d52679296e29e849c85ab0b543558bd308c637f4799811b0f7626f46408f1f0c52309c2e348938f66224c81a44058c96173c3378e650a6e171216ac6ab17a61bd41b48bdd0f7626f46408f190c520c5c2cd923884cb06c416a86ab08ca1014232807504ca17ee9f2938b0bfa47d42f585c684cb1bf4232807700ea4e2c32585fd262e47d49ff85cd003e1b44366929304ca0af437a831708020c62202c51300ea4e2c355936b080a4e2c5e9937306260d143da89bd19023c6431493d50bf9101632592f30bf906c60d88b6705aa1aac37e840517a61bd4231926b0bf6309c3378e650a6e4baa202c2d516ce1aac5e984630dea49ac20285fb8c523c7c4f18e41062510162318dfd184e49ac33785fb259a14bc33f8411062506c616a846509f64e2c355843917a610143d989bf138a26f44e38ce311ae24546408bef1a32256c78f86290bfa04e498b81b12785101620286292791101635582d508ca144c9c585fd262e1bd42f3840494af034c18c45fb8cfa3fa433744bd8c521ecc6418f1885ab2f4c372822b90ca08aa0b7cbed1671004607d87d701ee0bdc008816f05aa1bf2209d2250d010b5635582f705aa045c02293471cca4e147948a570b861704337932c85ab4c2c72f834282df132425e86e5265645941a2862910ca314c5e9401182de03ec3eb80f70d560bdc209846305aa004437a43bf96a6049c59042d581ee0bdc35587d701f605bc20984630dfa296c2bc82d5077e4d1c9f9927a877f399432f93850bfa088c92d80cf819e011216ace8f26160b549c2826701320d0c1df86d10d9e03442fd85f90a85296e07b82f70d561f5c07d816f0dfa296c8dc864d268e02649f980cf0bfa4eb429b86df066e0c5c37a51b98dfa39949c3938504461b7c3a193110bfa18a419d83450fda278c68691b894b703dc17b86ab0fae03ec0b7841308c61bf421c8e8f26160b549c282670c9a026419e8343077e0d1436886cf01a217ec2a18545273a296a209c6fd16ce104c93a835d197e4da418b865f0a7a4a649f9441388ca144c03a938b0dfa104c8fa85fd0c5219349c3938504461b7c3a1833b068a0d74629934288274c2c20993850c9a0cf42f384110cfd104e98593850c9a3c1a0b7c0fb0fae03dc35584c9098e1184372845f0ec64c9499a932121ce4d5c4de8c810c2621943f6862902de45cc5a5416f898e12f426482f726764ef42fe867f0a864ffc0b784110816104c00c80cf00f20d041588292a677131c2648e65013e14e49de867f036e1044205841300f20a4c133801f03b204741a05325901a4b6433e86870c5221943f689e31a1a4d5c99d817714c503ee3eb80f708720274732815501f61bbc370849d19664bda955d30527d535ee9928b569853202492c422b96721ecc4de8c8117da2d420aac1a3045503ee3eb809d1cca0bdc07b80fb08c2118c35586fd0c6230a495586570bfa35ec0aa819b00f202542e693b70da2202c9f0828303b54aae23086fd013a1aac9c392ab25d54ab65998633165d4aae04e846108c615cca098c270de930a637e801118524aac32b81190da21732614c6fd013a026c3b38e65270e4ab40aa85fd0c9e4cf2115c19b0bf903ee07d809d1cca026c35584390456119403b851304c62d9ca0a93c50c52195c5e987b3137a32044708f1318514f1604d807704c61bf42fe8155033602540ed86d10b9a2f4c3d989bf138a26f44e38ce311ae24546408bef1a32256c405809b00ee0b4c27d8139032610741a293c3a78a27ec9bc93c2a82b1bf432794130bfa05540cd809503b61b442e685e6a4b3193ca0d85fc845703ec04e8e6501361aac26484c70dca117c11592592826202ca0a93e10c522f4c3d989bd19024fb69f687eca7c317f46bd8155032601e404a841b04fe076a92cc80d27c24b6207dc09b0d562d9ca0f846524b201d404a81550226034465f80faa83f1aac26484c708be504ca0ed3352679506e0c9868297e70b841a78bf2a8332d2c3198b46a0b341645b453c396964f0c5995417869622b2a0ac46108be49ac93ad32122e649d487354138c9e437a96ccb5b25b22db2a08c37f03120512a07cb9b281b373c571540b8efa09d43ba50c9870a43241c0540988f61b22a03cc7914053bd60b98ef4a80b26446d3540388f6369aa00cb2b1b1a2cda9ffc15700ea05bc23293fd8992)))) (q (q (q (ReplayFast.packedGroup 6 0x12f6373864b10061bcc3768629087212f49b7846d0d0e01dc3e181fd150e338419e8267a3f6099a25ec8030bba1684343879b16ce28b454742679cd2099c97b930c84cf2ddc5c48b9926ea2efa132c57b0b3224d464088e111ee1fc48278325280104e600882650fae1f4c09c82670bf21bfc13387d30fae116c9ca4267804210cc85293fd0dfe10cc3eb87db0bfa0084852843108b611640d8809d02aa15cc65985e70cfd06c635582670de904e600882650fa61f5c3ed82f7087204e425e86ef08a2114c99586e91cd2305c2fb8b6726aa077497a9335036112f621980230fae1f6c2fe8021086212f437d85fb02aa4cf45b38cbf27c517ee0ab807303fa099c99e44bd8866008c3eb87db0bfa10c401086ab0dc24cf4133809b02aa089c659834317e5099e64893d482730044010843304ca429423884c904ca0044010843304ce008c3eb82f702722d9c21c8c290a8a4e7c5e944718f2e19fa09cc5fd02721f4c3ed90a519224c5c0ab933f097a361c03992f903fa4b9418c836b0679099e17b80110042008c21982650fae1f6c35584590dc217f409c90a50bf6026c0a6815504ce089c03c834317a611c41c787b3137e235c9d9447185261e6423845fb99222d9c25ec809083611c63cd868284cb1f4c3ed801105ee1f5c1328471097a1bfc2fcc453272912f623887d70c5210cc010864d0c96193c00e86f726ae318a238c5f90fae18a4355845508b6116425e847116ce10e4314843100424d3c2fd93350de917ee405933d0bf64d040398fd3145912f622c845b08aa1aac2fc87d70c5210cc01084390c9a192c327801d26724d3c25e935784464be41a1534f8dea4d0499a8f1f13c603e449c8d0d0f6605d49b08b910af62e8299cc7d72646278c476933684cb1f5c3ed801126724d3c5b384390fae09943748c1708a6114431493559cd2318c2fb81dd26694d3e99c80110fb61f5c13282f716ce1f5c314843100421bec9aa86550cae4d3a9aac629267a318c5438cbea67300443ed87d700420bdc326864f003a4ce42638b670c9e192c326862910120b343d191eb023a0d0c63144bd897a2f4a99cc0110fb61f5c132864f0fae10c49aa86fa84cb18a4355845508b61164370933916ce2f4ca0e8264a673192c31493389b332cb46cc8ad8a6ab18a4326934f803a1d748b38c629fa73f4c93686dea68f2c4c0f48af6a66f4cdc5bd50cfa19e2b5299dc753133a465a99ccbd316f620c499bcb8d17922e74996c57b1b194c9629985410f45212e425895e9b932ce45ce8dc915c94c8e43287eca6272fbc54f52f1a5e22f42709ce1310794bf629e85410dbd4b3612a81daa5334ec458451b585b22ce2689cd13142d3aae4048f0680231f6c0084ab3957a29e45bd8bc9145e2b9458191b51d5529063e18ce08bef08a47238b9117b6184c5dd4229a5c22f1a058d367003500463e985f700220bdc1148ab325321b9c97986eb227e119c03a80770dce10e4058859b0f7a1f0c18b8a41259a077405789530fae4d94989862925fa3c7c9859228a62717f48528157083a026c16940b18b4203cc3eb93650162459432b86551a7a18a49c2821f12a6046c2e4846f0c620d8c78f89e32616244c5c08bd916122bac5de85552623012c258530b93c627844c18ce325ce07747028312816316843eb936501e62d9c1b192f919e62f549858f1f13c627844c18ce326ee02c4973530b8c5217f433790a50272026c1698415071e1f8c4e7889527654be60aa811ca5332acc00882290bee4a649a886f3087218c440283630f92166c2e9831703ba1f5c7348bc10d424bde4c38c691d554a662fb92990df14b369b58811062a166c3e45299956617dc9ac863104521174935801106c6132455982f70b4203d403c831305020a1c20a93dd0375408e0038b4c9567004411485f705ee10e42ee8ab30dd61b9c89f84670a264ee4966864d270e408c8c6c6e725e5408e2ee85a10fae4ee4326864f270a18a49b2929901e63a749b680971e52077478c89e313064632559c011045217742fb843915664e8440180750a2619f434386290fae1f245318363002e10349af87432626278c9e387f4956717dc37c92f3045200442ee8e9d002208a42ee85a10bee131c21c87d726ca39a44329023277218a497c87ec88d347ec93d925b156508a611480110bee11a437992f38fae1bd2114c2290ec54bbe1b183c119e6254c0aa80af26d20c4c314838f0fae2f545e8937725de273a3b1c7d7272908a600885f708d21bac37984c926aa4dbc17b822909923a72114c43908d64a6403b82d70fae1d8c11493c7264508a6114867ea53301dc1af89531d3a02bc9b583128bef1f4c2fb527ba3f62d5c5e78bd916122c9459f9229041e1d145f683471bd1496e0938b21163a2bb45678b0b041e1d141a69175879a37a45f64fe98e8a1b22642cb4110ca3a444f188c9276917de7f480110de21b8c92d927b0fae32142d0934f253217dc8af91750bf94b3632593b8a53332142d080d30de21b8c376933d100e457c975862916a221945ea90770fda4b344f1839525314bae2fe867d0a5e3992966d1fb20ee1fb44f188bd2532049c1808af1068e2c9a94ccb111fa22c7293dd25b00221bb43eb8b5124eb049c58745f7814617dc46e50239cca17dc04e852f2045496e7f4846300221aac31891b986c6) (ReplayFast.packedGroup 6 0x44f455f8df5176e186430b806717f224c45f2855920c731b43354df58bb6167255fc4391bea0042060cb03179239a43e980c0909b0a0455f40c18f6626f46408b8d17aa26f44708613176e4bc455e8a79145e34743f887ed0ea22d9c4268b9d209e49442bd818d018216cc192808d19da23bc17383d69c032f241158bc11c0239a437d87d30f6626fc4de8c8117aa2c0c8318629258e2edc31992d117394b1e2ed92c708e14b462e8932b0b39418e4c08b8d25de27144c8808f227a28bc53c8abd16ce4b4460e92f9173a21348318bb6a5f3191c5f2861d17f1418e31c9062a5a32e344c0913d0c3a4b42977c4490e2a1a72968cb8d145e2af43f586c30c3622ea2d5c5270b5610ac24052c7a5a21672700c7d31c013b5e2b785d50cf938065ea822b17822c7c58183550f6a26fc6938a4b1b971f6c5a849039206112a426c8090ade1754325867c8ccb03f465f422b8fae08ac5e942d581fa0cfa115cef50fa61f6c16a87d70dea18c4115835d24e61bf43328d591016151c92c87b3137a320464883c7197e0cec08e926d1dad199631887d30fb60b543eb86f504561bf425187b306ba21944de8c8119224c8c1e38cbf067603f41018b5117a22f244e28e331a6e0f3c0c88991137e338c4e486c50d9229e45178bd5171a1ea43d5868f0d221e3c8ca86650e22036a16ac6310fa61f6c3eb8ef51b960b541ae927317aa213479b80791c0216742d2925903ee456c8fa93f309ca17f42df92f8909b1f5c77a86310dde372c5e487d70fb60b541ae87b3258e271c68c89bd11c232043a7875116062dec5c68613176e21343f883c71b222b9419d81dd1e0f080c941484d8c521f5c5c68b7b06ba20249778b9d1e0e21342b380fd25ef4a8419e52efa5de4bc61ac8ae4a5df198c53c8abd0bda16a431d8ae525cb012c0c2527380ee49ca963c7d70fb60b541ae89bd19021fb43f78629078e32fc19d92c71e6e1ce48fa86b503f207dc03c822724b217f42728096a58f26f464087ef0fae1f6c4e28991078e2d441e787ed03222f2419d82030c521f5c2f686c905ee2af453c8b7b08de11e45ce85c50c76198c2f54dcb8fa61f6c3eb8dcb17a924861e38920a4b303cc2d2520196a62fb459d507f8c3a186c6ca4665937e338c8ca89c51c6634dc4de8c810fc61dd428f83990a06199483f8929125621144f58bf8a3ff1aa439291129d471a3c3614a8b9a4e338c6078a8b1861389623d8e251d4546e643289bd190205ba4dcc0951372025c1ae93d0a31b0b849bf512181ea1692280c12b126214020c2c18f0309414e06a8dda9fe70e5416d837e9ad71a446b54fd386aa0d64567426b841a09aa0c2c1850269140625984b50a02156a77ac6a70021372e58f87b30bda26fc4de8ce31a4e235c6408b5122e6303c331850b16060e5416d823b20320d543f787f1183a31e48338abd14f2372a710c3530265340631492f0992321943f74c63859a0af2520cb8108f62e8a514d2011a01102e33e840b0cfd26be00c9120909b15ec71045fb87b617ea3c3c5e90b39197e42288b1059117e60ef82dd041221322fbc86100f1131e27289ae88db2e1c2aa8b6e88672bdc1078b2c85ef4c0436442898ace4e8a133c68912bd099637186eb08d906c620d87bf082904e615a82b10dbd004617b8011004210cc09c87d70fa6099c1328289272a1f6c2fe90a51c2e131c289857326de02740d8428984ca10cc01187db004210c422d84530df20a2404e809b02aa1d9c8298cf325e50a262fe9317192219bc3e18ff284cb10cc01187db0bfa0084852843108721bb437986e705124cfc236936f013605340aa8077044e32cc0fe8343097a09949b5935b26e5099637686f30dce20142fb8363062e034c7348b8d173a2edc31982648bef4b1c20c87c30bf113266318b24897b200c92c42898866008c2fe8021214a115c31886ed100a12f48af85a10f863bd420c841d051201e2133c7db04ce18a400887d70272008c01082f708723f4c2fb865f0f0e28a426486eb14824d64423881106c24bbc03980f9144129069e392fa945310e4236807700ea1be40fe8a2926d64d6c37a4a2997aa4d948ff86f506c64c2c78f47878d56116499e91b916cd197e2fb80230042197c3c384c90dd628a474e86f48f0f11b403b86f903fa01d43c3936b26b646323c3c6f514823a7232fc6ab08b22d9c8dc87868bef3f4c04d809f0046116c22985f70cbe174c04d86f925ca499497ac36116cd4b9698e86f48bef3f4c04f845308ae15cc04d85f7100e2d9a2fbc5dd0bee1a1a7e9cfd3272a10c4011802108b6114c972908f0df2414c5438cf30de94b9632b85d32731423e2a087669fe70c5437a4fd38c9a193c00e4c6397022e4c5848bc7177a38ac5754c29800e2f0260bcb3317e7184c5964a8f97821e663cc8b1e94532f245e091bb16d91e668158b028f2f2f045bd8b03173a2c7c5c68ae50af60a72133c7d304cd17ee166841a897b49ac1b18ff31451099e09c82f70022008401187d704ce1f6c5b386e70de61bb440284bd08da17e43e1807703fa338403a92c71e5e10622fccd29267912f625e85d30f86166c5438a21067a423a25ec7c906c64d42133c0110fae0bdc09c87db0dce192c401864f0de61bb43148023004210e425e86710bee11b403a81b91d3a31dc13345f7804216840ba8a8f0371)) (q (ReplayFast.packedGroup 6 0x2e22624cf5513c113260b88315062e4dac9f840938c62036c402941f18920d141b0936309922ef45d98b4b16322bf4599923f14960f3404944c9a3f647bc3e293bd0bb2184c26451efa77a184c8f752178af61a2447a8c0b088e099c964869d0e86485a624c0db1891507e06d8c5082e303340b880f8a83b3f14577541b872a37828f7cba3245247ec51d8a8515922f1c59f8b09260e2c94344834723dd4ef68b98b44a773038c57240db8fa6036a9c2c11722b54d8e8b98b4ea5ff1fe49b150dda1ba4ee206dc0db21152fde1a3835315a1036e06d8bf6a4b31f5c39b45778fae15da5fbc28925e51ebe5ab8a3b150a2b245ec8bc717262c245d19299098e0b6c344857b1eaa1ebc47b898d13c2230c4bf92d11b8a2fdc3498faf1b2a1fd432388448643408c0038b8916ee2cd45cc81570af60f3423d8b35156a29c451393ef13c61dbc19043ed94762b245ec8bc717022e8c26383eca14b001c0938b1a8aef2f549c28bc0898f1d145ec419d800e4bfa0abc7451785036e06080db277a3bd471191210de20a243eb92590b3a1f0c3de927300f2131c2fe819d02ae0f0c04e83130aee0dca263c5110d6a07dc263419da14a17f40ab809b033a0b4c20e53ff86c62d9a9e2c0110b394ef606080db05121f5c39b80110df2177c2ce530b81360f84887c22712a5388e2ee859c81b7036c3eb80c1272a3afc5b346cb8d961b0a06dc7d717aa1f5c0608e230de23bd414480db16f62d4459c8b03171a2e741e6820f0af611ec9878ae481b72dec5e8886506be036c5ce8b5108f64ef407e8a2f14f22af45c6857b0ede16dc4a1894711da338c48a89e3221e46543f1930b0fdd4ef61af8e4922b5036e43287090e261c4435a8b51145e29e455e8b03171a2e740fb933108f61dbc8ad80fd0b6e251c4a588ed1322278c8ac895f0fde1eac34780db228139869f98a209c47388c81843ed8af6111c1338e61131a1c3c38683ec9c471f5c7118bc0a6c717844234e238fae0a249b1432191da378c71185b706421b2297fcb53173e4ca497f8ae71676366c9e28942a73300649de4d9f83ba367a811d02316a54e169d680070c262ee2144c7d70511384e23d804b06a637dc4bf889b1172243c6fc82411fe2365c25a85051c254d3e6f38330a61f366c083834d270a252a975c44715aa205459452b786c649ac18f51db86a637827e6c44710290c7e22383150626034c0ee831e97fb11ec5fe4e1b9bca369a559cfcd15f1263e95092b685130a24060880516cd0a265e48bd501821bcc3768289131e2f047348e1b16f62d445ce8bb70c66393c5ce863308f62c0c55e8a79145e2b945598df7088a25fc4e7913d233218646a58d9513c623b46f185b925a204144224e1b8ba62d448b98e5716cd263e1449394902b012c1e6834d1c350a261448b6687db322c9ff42898512030440a828901821bb41f686f3173a175c75f8d250f9203f41a28bd517822e344c78b7b088e4c3a4c7c97f13122fbc4618b511f8a29ca40ad1db18ed127e010811a851303041f6828917910fb62ee85a11d3a16748af92ea851316a406086ed0de6263c9cc8bd501820f1c37988150ace16a406086f30e860fb42708e17214a0a24010849e931f2f244c78b7b06c211ec7348b8d0af63e5e7cb934f1ac136966d28b44a7ff506c2cc48158dda20529cccb9d2732263c5e4539987be0f843c4498f9cd22e345bd8b510af611ec58193ff167120565bd8e69131e257a1f6c0c107da005c2b386ed1cd21bcc5c6857b17822dec2238683036e0fcc1fe807926be4e64384930f1316205460589d7163e0bcc3f1541b82d6188aa0acc131aad504e1a38b22a7ff0b8485a8da6a097412c5d053fd83f21ad28ead1d517394fc6146817300f14b1e28392c6a7cb2c6c3448b1ca7c70a1413153e19532400a6eac019003637544bc53c5a6524f1459d53dd96ae2e4c5d18b3f0af60b8447b53d5968a10cc79f8b2ca793398c1ca8ec4a78b0b844a753c386aa292a55ccab926da2a829dec01b003a25e2193c6c7064e23da9dbcb4f168e2d0c9938d8ca76b06dc34153b3a6361f8a529c7ad14a508b615881d90459257617a86a08def001c5dc462380ce2574311422b8fb62d5a060c0c104561bda9d8c17502ee0c529d6cb8f000e2e4a9d0cb9f000e2e8a9cfc0bd01d14e7680392bd1025410e0d29042a41b0b343ac920ca7330d7403b8315266a03e406581f322b54e164678330a4bb19c492e43b58e620ed43f44901803a240280bc9811a4e405c4a7537d803e03e29bdcaa5088e256a9b9c2f5265d4dbe5a582db16314db605580a5155211ec25a536988f63cd29b3c2f50b3146668c3919889d315b427451878e2e461a9b0c8991b29030606090d08ab3019c5fc89310ab137163a7847f0d8515665f285591b894d5e1138340a6ab0d7419d534f84060cea7a4c2571e914cfe1e38416a23f006488f532b8ad6146298ecd1d1f5e1fc2986c9290ab14c2e1cc8faea60349ac20c52fba0da1fbc14c82a3047913a638f801109d14be61ae848d09124a8453592b6a5a308343a880b2a58f142c34e44e98e3e13a428c4e0193021c5428391329beb010401f86c681831f5c11586fb0ed639a45e08b031c02030496387d3137a32046fa8bd4a58f2c0c97887b49beb2f243f687511a3a28bc53c8abd094626fc4e3898112e2) (ReplayFast.packedGroup 6 0x15b43a18b3924871c849af51bb89420d8c40392a5059a46ec5f192a10ce210728ddcb8916de2e0c3148b2d08f61a2450b8aa51e2239b472789e30b0a23b46f18d57182616e2868c7a90b761afc1994f978bc227b27b4d1bb16c539b61708f689507041c54147638fa61d8a543c227003e2a1a6e4c1d5044d312640482cd0e3a1d643cf4321a1a24bac19084050c9a18a4318908b0fa61eac34490fb1892049c736844d0fae3722736cbc717322ddc5708395265a250c6938c6f9b162bfa624c4a1024d207640186f30ade359c3d386b100360a1c0fd4321864220743e98bce903b2e2c5cd857b169e0b6c47b88b9072a2b8c6c58b0086434344975864d0c9e18a41908b41168a3b149938b4705d620745a1847b24de47ec1b083df1f2d207699385e109422d4c3a287ed17c6278c736892686431f4c16d90d125d619343278629189243ec1908ba30af624cc4a7894913c24cb45c085e10942131c3fa8be32451128637984a08643193c3268629024e0e5462490fb05b60c8440e857b126625249968c6f0dda1bcc5bb4c6f8942490a40ec2db15b62e642268b2f1e22207463752438af634fc23d91db8fae2dea250c5e10ade48542504321872a0b6c19086f32486476c56d524385b615ec69f93bd08f62b5a190c39505b60c844e18adb2486476e8ed8b70a48717846b387cd0e124bcc57c4321900e0b6c2bd832111ee253c4e789e10c3a303c44c861b0e12490c5508a1314ba4c72921c8070bc215bc7ba92430f9931265ad8c4916b94bce1a28e66989315ec16d82eb16da24cc47b8949139e4cb49d991b30e122d646248d6790061bcc2b78d66a5d705fc2024fcf8f523f3c5ec4dc997aa0e546e44e779cee1e7a967c6f304954a9600c801d2549312662480f6a593006400e801b13594a9600d89ba8a2b14542ba525d8b0a11f469f5243881a1e9a868c09321a1486e38781eb18550f2e16c83caa42f007c9c2520d8cae4e3a856c66302fd33a61d68ce89ef30cb40858109259d280667d8a008ab33de42ac48e38692238a4e5cf711395310e7b88c42a0a334dc8284e959ee23a5266ac35319a9167e322859e88ff11fc85651fd8cea49724c7c35d131d42d650593e08cbf02a432f4031803a00c2852c80523f94216107924281b30bac06c42118d2208426eac01d1ba919de33b920c937302644dc4fd7891a4a92766c809243532d616d8cb48bf31a442fc4eb985b64f6a758c5cf277d36ee1aa8dba9cf7088c73d43b58ffe0ed2683c35d1ad91d2629e8d0684231d2410886c49b5302e486440938fa6024a6aed329173e2b9c9818ecc990b503c59b45718f4e14d42b84c119d722e0a049c0db01261d8c2eb8cdb0f8a1f2c2e38803068a03f4608835f0fae3212608c09301b61d8c2eb87c510064bca604cc110d9111a63578eb1086d024e06d863108d2024c602c80719a51ebe5a28b8b17062b645968da516de2bdc219810708f60ccc98788cb0f525012049c0db012611a4318836314121ebc3118bcf177a2e8c98384c70fda278c476908901fa30148ad8b3e980b2e4c2bd8fd69807161c6d44a0983ee446a3d7c0db0c623144234d0310c62036c234824b100e188e3eb93aa88d317b48fd93510cc611a45ab8a3b15922e4c5d18b25167e2bac1a4810724523f141e588c707220e4c64593e90a0e188a234d1fb0fae11a45c18b47165e2c5456d83cd072a038c1a4830111722fbc3bd446996a22e348fd8b1f16720e541e68ae50797038c1a48c04833b07dc60f409381b6024c0ce83cb07db336c5b643cb833a2f1c5c98bcf16ae024c33180db0bda2e8c1e5880708d22e041f6832105c24212234c807178e1a245ab91fd0bc21f3c1a2836106c64f7459287af161222e47f843cb833a2db2190c57b0d1242d20cec09301b6067466d8a08833b0f2c04980db1412201c0ce8bbf169a11a41258bc3169a2cd4170832088d32f0c40385e10f9e0d8c852419da116024c504880701b6092c1e584690d120672234c0931412201c1e580db0bc21f3c1b18468941328245b14a7386be1f1a504cb65079646ea37bd1ef17150f2e04980db10061bdc1a290fb14120d848fe836319b647ec1e58b4d166a2e6458d8ae116ee041c1ca8c02879747ec97583cb264e2c345788ad3053a2d0a1e5c68907962dc458a941b15f10f2e344857b11ee253c964897f1172243c4a1898d18124bbc6ae8a73157241cc62f921707962bd48bb8b10a5d72e6c58e8b0115c64fc45bc4a098126200c06d8a090bae1f126bac1950371282604986f721f6200c06d8d7506be28245a69327161a2bc4569829d06222d0a504cb630126200c06d87c50dee35d404985e106be43ec1a28a09161d35d65a08b6516c6024c37b8d7516ba43ec1a2880301b6507c97593aca83f200c2b7867c9aeb024c37b90fb1006198c06d85e1275a35d440185e1275a0d14975cf1718120b8459592eb15dd30262bd8689129e231c4c68c09242e2caa9f8c57b053b0d4c14e51dba3b62be29dec0e3072a0b6c2bd88f7126a273c45c8cf5181e1a6c1824d759aea2cbc7e68af8a75b2b4417092c8a6371a2446388cb1192253c4c889e30b0a161c6e28d571ca22fa2964c68915ae2b6c2bd90b5a16a485a504c2db26362d7456a8a0916b11bde04980db10061f1a2bbcbbd17661bdc5da40939bfa024c2bb51efa75a))) (q (q (ReplayFast.packedGroup 6 0x1e843cf88031ff104563738d4724de314404d811505a23e4c23284c920363fe494a41bd8dce011c62886d70db61d749498115187a11942648739296e06f2264c1491f39119632990a0837b1b9c35784911a8e49bc6288ff927a21fdc0de9075234106f608a85d30f8216f42328075037a069c0a984c8a96f04541f383e9034a1f543ed85c70bae3f8a7c9c1150da608947c981a519e54916089924519e552d63738c5116c1516e3e288030eaa2eda83ad0331a8e07dc186804720ea13a400c84910eba50cca2d5075822a41d42e34747898e1fb223cc20f08f21d1c36454b3966618bc59854af8b9217140d194ae9d233a445a054b18ba652c248bc5d3122d52c62ce94b1122f245c61154b18ba652bc04e81a31a162372a57d2370b41296e6118a5b0b9102b638680aca95b1774a2054ab83f201e22b8c7f7055e15c43f487c7050e100416854a98046529e0ea8fc2a94b11bc7d954a388ea11e45f34d15900a3452160c55522da19ac0c09161035a21f45fc870f05821dfaa50c42309013f8e87f8fe29283367c2cc4483894213d2006c12b121a15ec82785b312820034241549f891611542674c7d8f6631f46ab549d8afa15ec5ca455d891e1574267450d89161432a4dc58b129d38f61ab82df1c79526637286aea92f03d41af8d65062e1aac2d3549386c63cda157d4950d5e027c15794930f39525635785350f4e524e2628ff88c6b1eb417282e30b6e18d46765491851e01e2a47cb27181e2c2a853c583214d52365aa8cb51645522e5a4862f169552260608ef5215200c2a43c18303020cb2a42c3510f6d405680a8b90a90707a45e0548195e60d6456a4cdf99be0caaa3fc01d288951f61108dbf0f7e0cea396c72d0f4151ee37086d48ec700643b1507fa32a41faa3cc1d9044951de1078242a8e70d2ca395475828a0e12140c28104c151ce16c92509db3010401e8ed914c951c6223932ea02b2dfc2238bc48c6b18d480a546f8dc613a2a36c03d12810f1620b841d074a49ac1488177078951ae1708d3e88db11b45c75469976a2e1c5ba932d172d519e167879ea3972a448e58a8ca8cb2f1c6a48bcea8c71b949fa5461891610daa2fd215099d099e5a18b4d04ce2d1a81bc1f9206d5176422919aa4bb1a3c92e545b9ff21e82a2cc88917c9515e0fa86b0a8ab1c5c5e0540397922e745bd94031605514e5e38b2523c62c22a28c4a11cca1abc95b940ca89f2f743db544d80221f4c39b4c618de23182a25c73700215126a23847b0f52366aa23c47b041e0d340838ac31b4d511624d84e8a887307c7ff81fb00ee1192a20c7f90f8950fe250843509d10996018826500214a1e9438a20a19f433c5ad543d8e121abc9b2543b96a63cfc59d5439900a092aa1bc2230db135fe6bf801aa86b14f42a086d484cb145c1325433855e0aac36b54318cda19cc3e2542f85620ad436b542d8bc2485426953b983d22bd26cccd9917054afe9dc8b1e983713a46a08c1b0dad2ffe15d8766808f011c02486da933f123c0294763803a006c4cf4671a0ba2dea29dcb1b05b22cd2274c6db23d61b52250c53b0a6e1b52049c6d70a7e1b6a018c7630062192c3ed809286434afc390870680631d8c3d884e90fb60c84049863117fe193440383630fa612843388031283d50aea028aeaa8530b64a13c20f1bd1433e5ae90cf16514ce61078ec58e8a37a2274c7630f624ce440187db0642024c3188bff0c9a193c1b18d4500623b142748b50a84b3adc3f853f197462e4c5e38b81164a2c249f88aeaa54b3cb488f939913864b2495293f11cc5508e0838ad4a843008c7ff53398fb64ce2a0fcb4d169e2d4c0038b56a673024c3149338a8370c5403c940f82ea107aa06d3f50d5e144403c51bba3762e6aa02cae315ce001c5704f699ed22d929fac6b3051e1aba9f0d0d1166d483e58e8b25241e2c6a9dec0e306094bce16683df25e526ce5178a79157a2fea4d6ca2714e22ad45fd499f809201142e6497d937625dc4d68979136e26cc4be93bd133d4f765928b3f05b22c9459f8aeb27b70d246f65099979e42645e353d18f4e1e7415782d0a77b0b6471553ad823247ca9d0c0e3026d15d626984d10a2615d29c7c7750aaa2d829c2c3450f954d4661e8d4119e5483632a865700364832994c04b01c6427a98ec045008e0cfa979c41d082e05dc0dd4de99bd21fba967c805259d238e16c857b1b9e250c69388e2a5d721943f952e987ca044c6794e998e563a6295bc07500e61cf2937c07303f230828f7c6b500221ac2859c7d917a13dce3ec8b668ee733d408087729d4711f47514f0f88f63c3a769c6ed1e791dce3088f7285330a643b98be5030619aa4fed0b3090519c62f086f10f9d00c6049864f0c9a19c43e9862913fa00c47698b8b17362cdc2bd93eb13c623b4a064ed3852a1f4c76991bba7422e62769d0d123de15ec76950d1a5d22cfa769ce6d1e221a2434889e3156a289c57f8157119223b46f1820f21a21b2408593f49527178474e49fd8126193c3268363100e27f44bd84e9179127f6049864f0c9a19c454991ba8ce30d8c4038be325420cec33889fd27a12a4e049864d06c6201c3278a9313862e74274c2cd0eb219dc20f926b09d23b4a549c0930c9a1284327862915261a245bb8b35265a316c7884a938af639b459a8f8716560b3495b8a9300ea) (ReplayFast.packedGroup 6 0x10c9ad85ff1201425e107834705b2041ca248d2b9bb22a7a4dad11f263a3e1c16c8805003a006c00c8d3d13863cb44d192c9136a24042ee87c51a561bb44bd89790d12511a4dac9a325923cb400c801b003a34f44e1911f263a3e1c0248633212e4f5c4bd49a38bbe345240ed31d1f0e447c1a382d905d6006c00e801912ea0f3440e8d3d13863cb454d8107118e2334693894913de25cc3e989b527920c040698ff92705207600d801d003225d402493d70036007400c89bb263a3e1c1e6911f068e0b64175880512f600c41078aaf065615f44638f550d124e643c486ed0e3a1f14a2186b1103a268ca4a531d803a006c00c91b306c24c7269ec5d31a79508e3769442a7af39cc37386daa6b717843798cb8a62315a453f4fa98ade13324c7c7b72366007400d801912ee007400d80191f520d3c731898f136d4c3e37286d8a5d328e43f652d98c2e18648cb8d2f22d2211294ac7d917a934462ea8d10a527144c3414e77894250cc3ae8e76a48f170c0d184e8a48b0d8c4a98cbf0442032a91ac7d9169148ce3ec8baaa3d71c745d551a19f66434e91986daa197485426a50a18f5a0d5c1804f0d9b0e3c343f450878e8a2a5c31987a91c5941d631e85831c5930fe77a8e22952f2a5c4af4abb987e2aea82acfb3092e406c371908703aa510a7fcc5dd0b413f767b98f189f7318bc5d84f9d971a1f645a24f619d6a07f278bcb570fb62ec275ac2211d4b47b419d4e91972e2e8c3018b948197288406592869d0b223c5984e4b8fb63f8a3c1c7db17550c2e3738c5103661e0c1858b6d20aa2d82508c63316b90c2e08a86e718a2368c86587f70bbe1cc41dc830b0fce0eec9e885130b491cc63fb87e90e620dd439780f50b4a284401184668f07392c3c187d31fb93a0e2ff8baa9c9706cc7b087829c7324c486a47838f0606cc7f14a6f95a61f645724a478fb22ce23c1c6e718a218c225ecb4b07571f645db42b7972e15ec5c341b3822a1b9c6288803195a29cc3e287c70bc217741a281b300460adc3ea87d30fa2390c5ad8bab173a392c237863d097a23b44f187f50e861b5c10182250756151425044bd8c7a45c21d5c9471296245446783c3166a2bbc5958ad1088e4c4215bc6e7195a200c53981b30046392c23787c7068a1f142ee85e1022a31441d587550dae080c3eb87d916520c2472182b716b60f0c466894916ba16dc3048a6e87571b9c25e42b797022bac5848b3f17262e8c62e804b1b36291c25941b38dce200c3e285e1195a314415b81b31c721b9c4018a7318a232b43e285e11c960ade24d927d013e0ada0d9c6e7100629cc0d98e4a86130c24a4e8b8283671b9c81088030f8e0d145398cad18a21b5436d87430eb647ac10181d903660eac3ed87831c873c5c5a0478396720f0c46489e31d210f0e79f934d06610eae08a86e710061f142ee8c510f8e007c1e18cad14e60d142f087dd0756034c0b880f9075a0f1c3f789e3127223243c1949d0b32317459c86090662364e5378b949aef18242cc8c5d9702111c5e34783965a304419843ab86320fec1d5878287870f0c18c83b907761e0e2b693d087870c2c3f441b38e861b9c40187c7068a1f142ee85e114e632b408a8c510f060f0c3ea837503661a0c3148b511e2e1fd44f188c9037a2ce21e1c01f0e7e4d6c14883c30fb631745c08aeb16122cfc5c9923517462f1c08384471b260cc262ecb5f099318245c641158dce04540fb90330e3a12f66288b66856f1d6c94b4115856e1b9c3fb811518a212f48698b6c897b0adc40194b4861352747524115822a1b9c937862108b6448403c42b7822a1b9c53982b708621abc39c9121022a1b9c53982b70f8e10c435986af0e721ca41848ed3092a10d4245846f0f8a35dc9378c510bc6132436b875d0f0651fc25e8b5f0e8617b43ee814b1d060f1c5ce863d0b063172264c1150dce29cc15b8d770f8e10c435787291da611bc1a28c51040613243ed8d7396be1d265b685bd8c122d6a264cb5d167213244f18e911e321fac2de8f3f119a25243a494230b6d1d262bd8b5a8b7b2b4c5a38af1264e4c3a264c8c911da06f45698b47264e366a0decf171e7d04563738115037a29cc3e282b70b7a177c2f084bb1f7213222ded27d09361284112809289931b9c02381bd14e60adc3e383450f8a04549378c510bc63a6403c84bb091e12fc35983090942006494b8743099203f40d08eb516524f5c4f188c91f8a35ea250d4331ae50ade721947a837b200c08a86e7008e49bc62881bd013a026c15b8149099203f40d08113044a1b5c36d87430eaa1e0424d82610d5e356c1d684bb16b6516c8d0834516524f5c4f188c911da3f148488b46856f06f404d809d0fee0454373804724de1ce403c86af08be143c24d90210db6089497492450fb906f608a86e7008e49bc62882b7094206f439c80790d5e117c9c08e85013e0b42250c6d701261d7400c42b7a8f61d6ca3741bd8dce011c07780750fee045436981bd06be0894090809f285e03440a7815109e6491c3ee41bd8da603bc03a87f70dce49bc6288cd7062a449c0b980d1037a31c409082b724c906f624d8749013e12842fe82d10fba1c7474241158dce011c6a381bd022a13a400c91eb092250cc2de87290e721b9c65680ef18a239ac96c4f939d22278c464833316810eb61d6838c8b7b)) (q (ReplayFast.packedGroup 6 0x1aac2e08437203a3cac4a9926d083940769d881ba9e570f6495083df09da137c93f87dd0776506a278c6e31bc640745b083631a52471c59984f104060cfc19d8e7f25420c4c18a81f70d564fcc2498f230b8913c63718363242e2ed480e8bb70d9247fc2378f2b03ee1aac9858095086e13c42e284ed0cb93cae6c88f2b2669471e5da8de322b20bac34a88c9113e2ac4536820f08f237ac3d591c705860b1456f804b069a0904812945903e1471e5da91c7069a2b7a8e3c20f113e090c0258adea3671d441e787eea2af20249da51378fae04ec3834e798d1e39e2893c3f32521447e00c821f04b61d8415e50df8ca6437a509caa114ba284c5be8b73170227d45a14f29843e3ca436b50e5892e40be2e286511fb9095603b8255224e0e327eec5c9248e17127c5c0191f0f194c2e381950cfd3e1635886af03f2118c03c4f5f81ea168279dc28f03f93cb6a1a84e89ce718bc5c34e639ee2289a72dc75f0ec200626eac3dd003134f636b80930ecd25f62e685c7092217aa04cc7fb19a5025e2c1897c812b025404c8097003133069248ba299731c7c2b6879c991f0e941ee841a990f038c0f4834705b237b464384a698b72e443048bae98271d743ad801897bb1a0c340856f0bcd013e02785cc958f18f45d84aaf891e3c92553cadb15f22dc45c1829d173109fe13f82d2942b2d1c1708b2e93e716742d0845d12f703d403c41bd942a2f743db81bd16d22a7452c8a0f16ce1f443eb8b6d13ea2d7a0dec76b17ba2ca454e8a5916ce1f645a08e4305c225ec4f986b9037a1ed457989bd041632048358d88942b3dcc5a049f397ba32ba4e1ccc11f8926ee8ab8a62937337644f749b7a76206e24dac0f514c526be0ea8224931f43bc62d89ee92fb18f44f990ee92f72d945948b670fb22d0472182e126fe2bca4bcc1e3001627dc17f81691f15108e40b908d084616624bbc03d007e2a7c52849758fda0a9c3f849739f0a4f824b2cb2d00622cc47c28609167d24066498b2e91e30d8c3f9c8070f9d1e2631e8fdc8ec7175ca20457586c6326a117c5170b3900961af8314803b174c24886eb1ca6006e79d8574803308bc012911f003a006c00c89750ec60f1c11d83cd1cc626e44db4763803a006400d8025135e263c4de8c810fe21d8c4e187f30f11207602585008fe743bc87247638c521d8a3b9c20f25bd18961a7820f1d2d167e68e874f0a4e1b2227ec7ab05ba0b7c40d8ddb10921d4436242c1997e45ca14cc5db197109b64de8bef041e0d3c4e289910d8a1eac197832b031a1a3c364915911c232f47128107021233b440991c704d508be3ec878880930e1c749826d0499011e70c80e309f9009601291b280873bfc1a140399cb61b22012c0430072240440387c512fa270c02180391202201c00d8019003a207401280491d3a285492f8e63068a0d8488f8f871e5a041c02392c9212e25eca3792a5016625cc71187d7289902ce4f7863d191d011e00e801b00323dec378897b12f2083c56380b2808700e4480897d0036007400c80490bba178402387c3008651bc94392a4808f007400d8019008e010e4be89c30036007400c8039120217744dd857b0bc24b2440e802512f600c4557863d1c5900e611792c90036006400e881d004a010c4bd87450032006c00e822f2592010c01c897a80871bac023403992fa270c319822f2592198c3f689e31306010c6f18038808725f44e1881d0036007400c804900861ea42bd8583137625cc2ef85750de225e455f859c807325f44e18ea30c6608bc00d8019003a259447891f31ce61fb423f89e313c224e447685b500721b1460989b7187a398c7aa897506860f648d94039a592198c4be89c3103a006c00e80190092010c478803923e639cc344869127321bc42ba85df1e5a26ec6e78773136e30f4731422f92fa270c00d8019003a2074012822f210e25ea117c01b003200744bb822f0096006c00c801d103a0094024946f12f215544be89c312ca23c401c8633142a0b0414c9035088a36f44f289e71c6625c4a05877d22da19ac1619136853318cc2aa890f122a244c640896f13521fcc8b6940b205e1df43ba8bf905310b062cf890f225908be00d801d00322074012804928de25e42aa897d138625944788633142a0b04044859f08ee25a44d2890f243a45b4117940b1ebd0b064be89c30c66006c00e8019136a0124a37881d004a28543f6801b0032007440e802512f215544be89c312ca23c401c89e313ca279c4768e3312e2502c817877522da0b046ea882313de256431249b58036006400e881d004a0124a3789790aaa25f44e1896511e200e42bd84470c6628543b787ed13c627944f3891311da38cc4b88611206a0b04848497d8036006400e80491a7a26d42ec85d7263a4a74553946f250e25f2860c6291e212a9e00d801d0032430400e89b50bae006c00c8d3d120200c4553529da36626d43e1931d0bae176400c801b003a34f41b1944312f926d600d929c903b46cc00e801b0032447c98e8f87103a398c1b1830b136a1bcc37692c912f24e0c4e18d3d250d4e0e4bd8689041e11ec6ab899312923cb4a2387ad1b3526d640e8c511cc520769c192c90036007400c89b5137620743ed8aaf0afa447c17593c912f20a7479653c980360074a115383903a26d43ed8aaf0036007400c89bb0092) (q (ReplayFast.packedGroup 6 0xcec08e82b9003e089a089cb7302262c5a1dcd3d10de63f043e98b5f0b1e148ca5a84470faa08c49e886e705a21fdc1dc873106be211c6c892170bae077494381d5187a254c08c83eb0fa239a418f86a10fce17fc4c392a315be2bf4634854520691cc63fb94b5088e1f549e886e715e62ca45b28b41102a2b521dcc523296a1f549e886e70e62163c11893d10dce0b441af8d910fa239a418f83b9015e48bc790473196522d945ae8b4105c21a2431e93748a470b445b1823127a21b9c2918589963a2c0414e8ae28a4708c422386890a462bb456680e30b3224d447b87d51b01148e118858f118108c6291857d0b124f4437987d304621b9c16887f70faa3f322c4c7d3046216243e88b5b0afa2eaa291c2310a4516263e982310fee0c243ae93d119c21bcc78686e729760b4470987ad18ee0d842eb92170e62516c1a9802903d2530c5528b85170e1624a6287d304622a949e88ce105a2384c0f483530dce52ec3798f0d0f5a1ea43b587df1302349c6fc86a105fe0c0c222827b01be266aa62c353009621a444e89110482152410182d520a5530e3d6857d1c562e92739ce73170952ee5d4857d17153c365b9857d16dd384e5d3857d1711338657d857d15ed1d7656c857d15b91cc668383bd0eba3382118d3d10de60b4411887310fa608c4a5d80170fee31dc2e98f410fa21f549e886f30dce0b445ce85830b0a161c5d38b7315f6287c58b8add14d22ab45a48ba903d2384a118c7f729764f4437986e72986174c423859d122e045c08c94c51b0e3c349128230a98b530c3fb94bb0ba6211c96b54c38fa62d742c18b5e9bb704146ed54bb8fee4f4437986e70faa52ec3e994bf1f3e1f442e987c9068a52bc2378b391792390c3d687a92986301c58154c3919626446d38af2a9771f4c9e886f30dce0b44a5d94bf29822c54398c3b30e6153069e886f30dce52c2a5fc7ad0f52160c5b98afb15ba2cc4a238ba8a9771f443e993d10de61b9ca5894bb297b2cbc2c18b30a9771f4c9e886f30dce2e742c18b7315f62b7484b8ba8a97339a44a754b795ea2be46c68b00a96b0b447d1549d8fa239a2a2ecb0b15de2cb4568829d16554ffea2e8b30a7a31f4c3fb87c527a2174c2ee8f410f8e1f443ea93ff06be0d8c5af8b9d15e62ca45a0858327c22b52a4ac58317554ffe3fb87c527a2177496b53d18fee1f143e383450fa21f543e982d127a24ffc2eb949506be0d8c5c6830b1f9a2ca45a0857d1cd2390c66385ff247d3f365d38b7315f62b745a48b8516623f345d454958fee1f149ff85d725ad51fe2be8b8ca8bb2e9c5b98afb162e2b746438b84a8b72c5c2be8b12a7ff4ffc9e887f70f8e0d143e882d10f2d2a9e5538b14a7ff1fdc3e387d127fd4f463fb87c70fa24ffc3fb865b25af1f443ea933c9edf2ce45a88b0327c22b926c0caf105b62bb2460cad5161e0a745ad47fd91924c52068c0d1012913163178bb682270b6c5a2829d15a50116089804486fb2e6c31e8ba886cb0df45d342d18dda1fdc3e284c506ca1bb439487f70f8e0b4415744c586ca1bb439486b1050e1abc3fb85dd0fd21ff43e3840103f64f4401192d686cb1ca437687f70fa21e9c3cf836501360aec15c87d30d5e1ac46c0843903ba1f543fe87c70f8a0d14a4a8cad0bba0c2496b87e900420e3c652811d068647ec58782ff118232745c68f6f0b310d9639487f70dda14d43cf87a70fa21abc3fe87c50ed213141b2503d85720aac3cf42afa92a0abc35845418bb21bac248903d0a823f72a2cd2c523cd4bce04d92f29d331bbc74c4cfd867a33f40ca901c88131e84204879c93831ecc4e08c58a89b41ec576544995e21f64581544393aa23b44f754418fd20fc499252c1859a4b0217cc8f712fe24d461682f90b313c864a98f211879434e86986d4a8470d34a1354218766506e40087e8a81f18cc58a53e1820e0d346e78dd91f894b563e587c70bae204200dc01b0b890676011819c8ebb0c3c3f4457186c6498a1dec3b306ea1e44a07831486cb1d743fb86ed0f8a1ca435887d50fd20ef41b285708ebb1fdc37687c70f8a1ca43ae949505a310043f442af855e0a1c16847fd8e5235143fb86ed0f8a49bc3fe9495055e0b423fec7fd27a21fa42b683ba9d9b03bc04a4da389724b523aec6e70e521ac43fb824b18a23b3465685630eba26bc04943658dce1ca435887f70ac632b40d98da306ca024c11081fb051a1fa29edc20301254f5e0b88314a0a70d4c09a81330356414a9e4c791083d4ed621891a0a73337648534fad8e3a3eb2169c419083e0ab416953838a7a068c00c531d8f961f2437988108eb304d409b80b701d5024e04986db1f864e04a1047578eae1d6400c4f53803e36fc7a9853f0ecd4c2e0cb819506854b7e2f08810a5931a243468218a54b041c4c74cc785c2331c79f4f098ebe3c2294ec499286a2372948cb7d17022ddc0038b78a4bf1d1464952498bba4a2c2d090d901e303c404a521d85b24f6a8f9c63928b9471e35d904e9dab1f6499147478e8e2f3a381ced5170d11a6357835f1412443c8ad81f91aca29cc08e80950b8210dc3f2870308d235145b3510f86be456c04d81a1221d13c62788adf00962d8456f86e31192227c3b58f2b166648fc1a6824103ba3c2c74b8b4a9e571f0c2e98e490dc600c43de92171b224c2c8ad809503f2) (ReplayFast.packedGroup 6 0x56208dc01f0235047600f811c823f007c08f4eb796124a0c5c04d5595d62c2468d8b808463361c0ba82308ee735546da47479f721d1a1b7d3dd172503de5d68ba916e6421c5ca40ef8ee644041b7872316da1c746c287d70ee63f1c3ec836f01de1c9c38480f724923adc82c40f7a0ee03dc31e9061962e049c5a45059803e17746c3906111ba4ac40ba853121093ade38e87d906de03bc384862901ef03ec75b80f69f8f0dbc38e87230ee603bc4088c610fb241621b7c71d06de1dcc0778361002e44043ec8fc720c3174c2ce86a70f9541668308fc7a2e64d8c7e683be8ee71c8c077871d0ee61f6487347738fae03bc83e836f0fae03bc3938d850e4a1c743b99321170a180c5ad8b8706c2201c0db83a505a51dce3eb87730c122b724e9c7d915e11dce38487d701de038c3048afb06a61f648ea436f8ee644043eb872320b21dcc1b78fe28623201c18847af95f64ce45d447738f5e416439187d701de3614392871d13a63f1c917907d0ee644165d48609171541f658b89658c122c4a3b9cfc7245e1dcc3a28b8f0c122eb23b9d22f0fde278c464907d17ee1dcc4b249d38f5e1c8c077871d13a63f1e5928bcf167e2c24263921693a71c743d787d701de1c248b989d30fe2278c4f288c91c66441458c8bb516662bf416c8fc6a20b180c5d68ba9220a2dca4e9c7d70fb2522a3d7c9d301de1f5c391871d0fb236943d791fb24b618245a449d3a202416439187d701de36140ad87250e3a1c2491787d924f6274c4eb89cf1c6632049f694b303221fac21983cd240230cc5058a5520a22d2a917c8070bba06dc7ea50598e3a03bc82c87d91c85416682c8b65161e2bcc594921785b20d1ca1351d5962e32d45a45185990a50042da8d8d020e2b5a889cad515e60d3459450af83ee076a842c67f0f821a0a83ecb091d8b2bdc3048afa81df1f646c280ef292603bc6c287230e3a3b141af949723fe177440887c69d8b1c247218ec5102231845b2906126ba2da44f287451c664e3c5ac50618ba63344353859c9d8b17747af443395fa18bc57d40ef8e461f5c6c287250e3a1c2421991ff22261f1c35680ef100e3f8a3d7cb57179e2c245759229167e0b84263942281df10cc3e392d510223e5c077846997b22e8c5e78bb120ea2e02077c4330f8e20447cb92d514121ebc234915b01de03f418a838f0fc627544768b5f13de2d723d7cec50f5d10ce1a2836306be2db483084331d8b18245af443388663b12830d2cb17153f665ab8b3f1fb22e8a156c2ad083d411660791849fe31ecc70189bf137a18dc6718c81239e47ca425c745177a4c1c4254fcf977a4c1c5e784c710972e8c5c08fcf10953f365a18b4b210e2d1a75dd1cf05863aea6aacd55135105460a880949f7f282476683149d8b2d145c78da5165a2e2c1708ec49ea315ec1bb4f2d80321d7c6384f218bea411426c45918f52164434e4f0d8606166421390be855b1064156927e9ad70d3c4e289bd04da26445f788e1210a369c08587a90f5635ac8578ee510913c0e8598b529deb0b6434483471f7d1d4e107889d118e26344f0823d20d64b442cf865e8113021c04487529d070b640f4907c9c572eb43ed83be9a87008c24b91a094d729ac6a14e0ba53e0f8436d8f2d06724a3a6c0c3b10829350e95785c31d1d32760d28c1a8a831bac2a04a8780621f2c77a859c930f177c98e4933a6ca39a44329291152e3b445e545418a82350a460c5e1187520ee24b86d4905b2e74572939923a91fde3358e0b1b9d0b465758b9305a22e023aec1b50ca61a022c4cf6916d90fae56a8b0f06a62bca168cb2516120a745e34231a54e1a02089cb8d1d062eda07cd3d10dce1f445e487d302261fdc7c08c7701f2174c2ee8f4127a21f543e882d107d608c43798fc10dce39a458f8b5117821b9c379876b05b6162447b8c69129225fc55c8d8d296e20b456d81e90eb903e607c87d5168a0fac1688b8927a24d1c58986e717162bdc3798b6f154a285c118876b15b21d761a9804b05b61a247aa88f7113a26344bf88b9048a4b443508ff11b2e0b24222883a87d7044c7c083610fee0fac9e8458985b624ca291c47b1aa636321dcc63d15f5044e08993d10dce3eea089c7d116724f443e886f316f61f549e886e705a21f4411887d3022639a41dc820f1cd22b941a6852308f62d1c1e68cc68a4739a46d3898d132652e44a48d9b14290ee657d8af915e211ec31e946a822753043ea80f904620b445c48af7165a2b645a284330d120d346d28cc681f308c43e993d10de61b9c168858f077203e429181130faa1f448fd8e69297224cc4638c9d16a216249ff875d0bae326c1a28bc10b1e51741e68c0715ea2bb440ad06115991d762c78aa70e6318f47b741138226148e9e883b90fee0d8c1f5c3b3077a1fa207cc3b90b1e0b441b083b50a460fac1d98d0706264ec49d780f887d70fac089d3d105a21f443ea82310fa6044a291c7d307720fac9e882d10a460ecc3ea87d10462044e379858f1ea2044c5bd8b1f15ca2c0c7158bb68227163c6c0936f0bfe044a2c4cbbf0b122de2291c7f727a20ee41b087e90fce4f221f5c3b906c24f443fb83eb06ea1f9c3c88f0287d71fdc1dc8c7706c2175c3e993d10dce1fa4652856d07d64b0470b83f307c2510433043f3867a2a1c19d43eb880e0fcc0da935f067a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4761ef83e100320f644028f8f27224ffc08e8db707de4cd46c883f10ac2166c9a58518823b07f40578c3d023a174c01887dca7ff20141858077075e0b3c99a8daf03e640748ad801701950fce1f9847b051252546b053dd96060d3457253db802e254c0578d90a7a32c0c5728359069a2f4c59c8953015e36da9e4c80924d6106420b81b7059e01e29dfc6e90aca1e729d7c3cd14a14e666418cc2a71f27544e78d0d19021edc3f88baf0c5e2eea0cdc3a319d20d741ec8d4f0676066c1c682b103b20a04427419ba71e066c00f538f819e066c0105375965a182459852b18b9e4ac2861cd1d0e9e430a7c4c4470f52391c6c781eb03c6401c7c4536f98da06ba9b1cb0d00722d5459391fb282d4d3e1a582d920d52f7e3a78bde9dbb0b641a5839d1db93d3634c8f4ca673155c3bf50558ff2158a6ffc6eb1bfe3dea3f9c3610fe5006e2ec905b0922201c90a801a9c7f415471f531d8bba30ea98dc6e30bbe118426884d5091e060a666c5dd1999492635881f903ee4922989c35f067630f40d09226a0170d7c110833b187a340e0d0811c8073340c5a293130072005c5a04d239cf60d0a01cd3130072201c5a04039964e00e46818b452626177461d85630f922d0c1a28af11a463a7456992a3269a167421c804b1ebe168453180d30a8a402c09952a38bba3a748548f5f14c6144c8424d238072340c5a293130bba2bc43e4834518d62d3461d8b53161a47ec6c18d231b0e42a40698439060622fc605902b16a21c2c9514d239a062d1498985dd007231ac5868d8323f62c9c9578b470072340c5a293130bba2bc43e4834518d62d342b18b4318762d4c3318a0b153229548fb8abb073605b4569934d00962a8c103820b2636141c2818d2320554c6e5fc8d95223a300c4f7876f12962f944679024a6274abc974cb4b25ab180c20251978fa21bd27e6c1d503f524fe08080d70b3224fc0994da780964f6c84f4d03a55e30e63048404952f201c2b149cd8c8a340a075c491277d00e601c8b45006203ac5a4486f9006196a075c609255d00e60758b4f00722d0400b8361089a2d2c4f88b531f9a174c43746358dda30e20c1c5151ab500e65a08635169e2bc40c18b53164e083c075836313e22d0c4e685dd11e23afc61f8b470e8a2d24a5f847b0c7a00e24e6c0eb0c6a0d8c4f8818316a62d3c5a589cd0ba63f324e6c0eb0c6a0d8c5a5886f99362a1c4e68b568c6b03ac880863516962d3c5788b2703062d4c5868ad3068e083c5a18fcd0f9f15542e9859d0872245c81a80fd2626243a31acb4f15e22c9c0c18b53161a2d045698745068e47ec10780eb14162a6452a85dd100e31845a1909700962d1c668859d0eba30fc22d891702362d2407e80b5153e2a8c46388cb1192077c73c8cbd1322278c40b8de904861b249f690f30f1d060e0c18b0d01d61bb46288b40830703ac3768b4f15e22c9c5a0880519a22d1c569909718c22d0a097c47b0b0624444a185b718ae041428040eba04604bc5a592d50bba03ac9748b4f169a2bc431a8183168118d65a78b4d01d62c9c9748b470d122d0c23d8da7132625240e88405880a2d220c1c8030de61f3c1a2856f164e083c5a38a0b153250b4478934d08de2c348fd931b153d04be07592e9169a2bc40c192d520464ba4075812f16862d1c31989e313463c620c1cb4f164e23244768de325a2083c5a38a0b15322b4c9a6834d0c6a0cba097d2e9168e18cc0758b27169e2d343448a0b153211ec727812f11da378c2dc90e9282904be5a7902301f22d5c5a692e9168e1a2454b87510c66393c23d80eb164e282c54c8a5513c6186430b8ee317ca2bc45fc8da710de44f2075d2e9168e2d3481180f916ae2d3c96a858f0d12282c54c8a551682005c4d1836116962bc45698b430c66012c23d8a971c9e37dc3a8897f10ce243c6d6913d1b56376c4f18619232e352c41e8845078e060c42d817d020a44ac19e812f06a6489c08e80b501d5376e4768de30b6616e46ab80c31bb54ba681192d50ba64ba49c88b40a5d32bc4593840516924b542e99023169e2d3410792e90c5218bc46e8c23169611bc07e88031aae1f244c68995068a3bd44678b0d06623a7472152e9969e2c9c10792d50ba6408c5a692e901fa17242378d57131a264477a89e5161a395c78c52e9a0462d3c5a692d5164e083c97486f31686174c5a088051a521f2456991fb1b060d140258aa2a5d3174c3e587c5068a201472192e91aae11bc46e85c90c5203f49a78f18a5d326544c888cf13ca0cc44d58f18a047408c5a752d580622d3c5a48b45204603e43048b56a047408c9574fcd8cc63f322b9c7ab0d7e0cba209c573013a14cc20952cb83c6485c25252c199023942958c4990b894abe9518b50a54f1c3c0f3905ca5471f445ab528f832a48da943c5d9242a416c6f886eb0922006c339920aa4f708840224bfb9c02023c5fd522f8c52170c97441ad98da06b290bc7a90f5a405a692cd851f0919be2e78d250c960554337520188aa51828c2c4910baa40ba8b5c1a3253542162b985310ca2171283ec46f1d59148e3448522a0b32ef42aa8bd89e573afc7954f93863a3e4a7e3c5a9230905663d8823a81e70b848b5409581e602520a7c14f012905260a4809482a7054c04a4117822e0252066c0cd012902d605a8094804300840ac401f803e) (ReplayFast.packedGroup 6 0x10e53b87090fbe030c0218199173a2d9c03486d317a61ee40d6810d137a05f43238c8111c21fc48e2818d0b0616e45d5846f2746459c00c410d8b621f7c061819900d22c0c5ce831d0cda1ee44de89c71902238468c8337163e320c086890327a104363d884770c8a3074086823b07ae218c4754c838f72271c68c89bd1902271448a866d00962abc9e88477126e12d2557c0df02ce35c219bca77018606645b38b030fbe01a43dc89c71a32271448a8cbd137a2e742d8866d0ed60d7419b93d100c22b940258aaf03ba3cc465b803f0cbd19961e3866513dd16c63ef80c303322d9c0348b030da62f4c2d887b9138a26f44e38cbd1902346497d81dd12062c7c1ae8ae5155f012c18b80d3130f059c09b490382ce05ac6b88ae48da72d9c53b86e7287116c65ce87b7137a32044ba89c71a32271448a81ad0cc601f43368a770ed628bc5e0871717f221f449581af220e2b9402585b08cdb1c545e04337990211dc49b84b50533012c572419983320cdc14c811906862c0c368833d08de010c06192f502320d0c101833d068a29dc3848bd30f72271465e891515ca012c121912509690a6614c83370332126423780c314ee39ec00c834306760a5407e933b068a1b9c5728bd31606012c3dc8d1b138a26f44e389151902346425a81352256141449b866c85330cdc0cc849908de030c53b82991cf600641a1833b052a03f499d83450dce2b945e98b0300961ee468d89c5137a271c48a8c811a3212d460e87f1026a14140c2866d82c64f4214cc33702320cf497a8bd3066e04641a18b030186080c5b38cbf15ca0a6458f433783324a7c5b341ab8ca2194c00c419996ce010c6e080c314ee1f7c0cc80fd0232045c572883b0dbe459c3738b0300d2080c19b833900322f4c025851b0f7227144de89c7197a320468c8243026604d415f81a902c610744048bb70356142c333846b92ea4f420ccc04314ee1c243ef85cd0b9206645db846b078e0fcc2998655175601a43368bd30dce20143ce466da7321ee2235ccbf163e030c19e834316060d841018bd315ca0a66a4192828333194c328866d27760062021ca77182606645ce811900862edc32985cd14ee0a645e98c1303322e7408c898680871f7c53b829917a6304c0cc8b9d02321d0c03487b91d5e2eac4de8cb319021b4c021429994ee304c0cc8b9d02320c2c58f8465176e42b4235419994ee0664373943916cd066653b8c1302fa1d0c06186b917a62f0438b8a79157a1ecc4de8c810fde324c3f68bab0c8a1f6c5a883cf109213741e787df17a61ecc4e28cbd02fa0c7453b876b160601a432f8ae500963fba061ca7716f6030c0aac75b155d030e5bd815514ee1ba4061848b09d20664185829922e611ae01c83e525ea0cf214cd21526b5066657287df14ee122c37486d517a64ea45ce874302aa01a43db9215137e26f46458c811b7a1fbc5db83c7140a0a6421c8b8d19ea2d9c65f8b1e818729dc5bd86e90186066460994370031066690a8ae503322c7c235890317a61f7c0348b031c3226fc6938bc114962d42481ca7726b600e48568bb688d729dc374815527522e743ef806907ca0cf43ed86d517561d0c1e092f517a50f063db8c83192506669e587df14ee0c2c5e9815500d20cf41e387b7137a32043f787431e49030e2378b7b27522e743ef8069160606645db83c117a61edc4de89c711c234644b889fb27363f8430c85b90b662f049fd803d01861ea42c287170e2a283403389031c8d0f065db8a7726f2268c5b34199a42a29dc384856f078232845e98d670bc2200c98e80191a720664962846a994318a4237815527522e743ef80690f6e26f464088e10fe216cc1e3858306862eac111864f00310f0653b856f0dd21c241e08bd319421e744048b66994305544c3c7df00d21d0c3698343078e32821e0c56f0bc2200c33e415596ce0554245848f08de4ea43ef806914ee1ba438483c117a6261c888856f101206d40d186829b8f02cc5d5498781fa2e749cd8e8887830fcc402836127ba49ec19d415581fa4ea45ce87df00d229dc37493ff032a068c90a86d50db61d0c19b815507824e6c6e380b30f6e2eac5e989f928290f06374935b053220245ee415581fa2e7453b86e9130e0a6450283c1016605545d549878fbe29dc9cd8dc701661edc5d58bd3130e50529ffca7718263c929d4ca770dd212446df93a902324ffa9d4c4910be617245c685d52751517638a8a79157a28bc8cc8b50a883173c26445358f3e14d43b4542d81e6509e6f38ceaa82f041c5bd944708f61eb46b0541580620c2c3ed9401a2e600e2888c809182644449ee53ff982620ec08b53dd98260064166879ea677125c24c81191afe045a0d6cbb727361edc28589c712e24fec4de8c8111c2271448a8619267634c423b8a2f178216e438b8823225a220409481aca6771edc4de8c810fda25d43f88a770ed64f440c68e8717821c5c517933aa7a32f0438b89b2a74720242b393a30c9a218427093d0a7b7202428c886127a3455c03c534b97824bce38b8abd17f62f228e2c647238915864028f8e87e70f7c1f0801880d32d9c9ee8b3915ca2c0c1a98b1f06b22f4c1a293650e12201412593911f1e1bcc734811d12a633cc10180fd00d24f6c9e880af25e60e8c6c885d317922e741f98b7a80d301dc1d7806927fd)) (q (ReplayFast.packedGroup 6 0x2f4c53b880518ee2ce4581846b16f6047458f8337212e2b92235c0c317a606644d18a76823b06640618bd314ee0d8c08e8b7b0bbe1f3208ec46b128e264453b87df01862f4c0cc83370a6a2e7423d8363008639a438486c71606080c1078b39023a254a235cae5066e29dc0618bd3033214d45ce847b053611ac79a8b388a6b174c72b446b8fbe030c5e9836303320a6c53b8805066e1c24423811d067a174c07e854f173906665c680c317a6010c0188198853729dc0618bd3008618a414d8b8d00622eac317863d0afa2edc5ce8bc1214a3afc5bd8b1f16060a74572429b8fbe29dc0618bd3066e010c734876b08d62edc5e080170bba1c5c59c8a7915ca2c0c034820f053611de16c81e91dea1d4a235c0c317a629dc40287090c5e18cc5d58b9d19a20f2e2e993c481870f2c0618bb716f61ecc4e28991137a32044df8ce3178211ac23b87f103b2517223bc3370796030c5db8b7b0f6627144c889bd19022f0423580431cd237d44df8a2f0c721864979446b866e010c7348bde87971ecc19b80431cd226fc4e289bd138e264464089711bea0f2c5e043238646253a1e5c0c3176e0cdc61284a3145e19b453b876b0e2e2af41e58c6d08d50f2e61283cb0c7211ae30c8bfa87971864704866a81871c2453b804310120f2c2b787df00d21ed44de8c81242a030c31487b10fda1d0c9af879d10c20b340608bab0c122e342ed868727be06dc00c80790a7a29fa1e5c3cb16f5030e53b83cb16f615bc02187df00d21ed44e289911cd20cdc4de8c81218626fc40487b10e123fdc5c680c308d614d4629860908ed14d63d887090322190c3f7847797561d0c060879c88d7010c73483371bea28bc9a540c394ee3fdc06143cb80861f7c03487b5138a26447348337137a32048618df5122a32f44df8b0315ca29dc40486630f6228bc33687090946012c37d83cb057e0b3c1668f3104860704107820d08d61e743a18c530fde257c361819127a20154a51863b00b60ba4a4d446b84f215142b68567206a01e400c869b02b605f44d643cb95ca1ed44e28991008639a419b89bd1902430c4e38d1914ee202433687090f4e1e7c29a856d0e860a5415d8c530fde37ac0c88b3927a22abc58f835d27910cde0218bc885372c7c1b18ebf004e505c5ce4299853a2c0a0d6c7db0071030e30e8b8c8087030c5e98043007206b40eccbb70c061e0a0d6c0c317a6010c01c8a77263a2e343ed81998c122eaa021c04316720f340cc8bb715ca030c5e98a7703662c7c1ca931d171a1b9c0218b39079632b45ce419994ee030c5e990ad06162c7a061cb6703322edc3ef80c30e86010c59c8299137a180c6408bab17da372a0ccc7df00862ce40d680c3053206d453b88090e8626f46408bed0fda2d44314810d8d0606d4404878b0ada323a061c1ad02fa026c06187df00862ce435c8a770ed61c240868bb710121e743cf8b0300d215bc2b682cf00f229e455e87b5138a26f465e8c81033236241e383cd16a20e940a5838d04c2076436b410d8c062eac331810c835b29dc38480c322222edc0d68f1a853301a43db41ad8e1229dc0619111021b1f6c3ef804316722d4417083cd176e1ae403487b9137a32045f78f8d0359030e3ef804316721ae453b876b0e121ba4581806901861ed44df89c5137a338c65e8c81021a00440cc846b0c522af45e084771826006428d829905360cdc5db87db28b911de55e87df00862ce453b86e9160601a43da89c5197a26f4640810d03321ae43b5817d066e0f346e5446b821a1f7c0218b3900d21ed44de8c811e22372a086c477018611ac00c817d0fbe2eac53b8b0300d21ba45bd87b5137a32044e289150cda25d4629860f021a4f4223bc0c308d600640be87df175629dc58180690dd21ed44de8c81138a32f40218b390cda19042d8819987a606643f7446b975611dc5db862f08ee2edc3ef80690f6a146c4de8c8100862ce430c866d1dc611aa23bca770a361f7c5d580690f6a26f46408043167219b4404847712ea1fc41ea85b18c1e4f4223bca770ace2eac314863d173a510433e429b8ace4e8c29b93da8533010c59c8a770e1239443218ee3173a2eac5db8499274506665bd820b05360a6412140c38fbe29dc034804316721ae4336876b052a030c1e383db0f6a26f46408bef183a2d44170906b033106b660e87f10cda29dc3b5863903334f4402a8336818729dc166809b013e1f7c034804316721c243da89bd19022fbc0618b9d03323b8c1ea934f176e1fc458f8809277618a4321856d1c9a2eac93584f508361f6c33d81b722c906663ef8a7700d20a543748b7b160619b40cc8bb7035a18649e8433794f236220d6c7b5138e25c44de8c81138a245403f80850c6e30dc629945525b106660618b9d0fbe29dc03487b5138e34644df8d27059a0a5404d86e916f62c0c0218b390cda1c2440493bb0ada06649e8815b1dba01e458f83af083606a433a867b15ca48e402585a1026e03845c6419994ee1f7c03487b5137a32043748b7b1606010c59c8c1d03320f343208dcb1755030e3ef8a7700d21ed44de8c81059a0a543748b7b1606010c59c866d0e1206b472893bb0ada030c9e8864503331ed44de8c81138a2454629810da2d22b92061ca77035a20243da89c71a3226fc693815b1dba01e458f83af083606a457281072261) (ReplayFast.packedGroup 6 0x2e7478dc7d51edd276e14d8b6717fe276c2774bff85361f4c5d5857d0b062e345ce8b6713b7174c2ba8eb089df2e3427789db15c925064c08c8b12821a824edc8650dc62f043758b7b16061eac14d829d163e1f5401c82e116720d7c18f83b316cd13be5c688650dc62f04375829b0fa63c6c58f8bd114f228bc55e8bab16062dec572844709de2604645894f254e1664345868d01ae206c0708607107913be4328b030dd62dec572804b0dc62f04223829b0fa62eac5e88743113a244425b84b30ee21db423789db09de2ffc101834d047e2ce45b381dd076636da78dc29b05d63ac63ea86f499fb33f46b383e120391f0e4bf8c0b1902275c6a5861723310a6e43286e31e362f049b287371d622f445ea874d0e961f0c5db829b171a2b943ed803916f6111c5818abd145e29e4025878b173a175c325920b08de12cc488898116ce3a743cc478b888e15ec30d861d1eda27544c1878b254e36527b6c57b20fe4654422878b1f5e191c98a47c397a23c6c3a5874d10ca1b8c5ea8b031d622dec55e8a2f14f21cdc00893650cc63f9c9d590a9173a167431987c30f7a2b945b389d90fc60e3c7b6896f12d238cc6408db31a960afc99f4f6d8cd6467c0d4826905a527664eb89d91c6625c46d982c5233d3ce63ed86f49e37219437193651d622d9c5ea8b0315ca2f445e08bab1e362c7c0f483530e9a1d2c3018abb176e0e741cd860d0c1226cc5c6801702722ce45ce83d525493c6e5d58603176e3a742ee84c88c5718ac8b691389e13177474e4eb18dd62192744c5dd05361f2a6a1c6e31a8539361cc89b29c2f1b8c3574e098c122e1a6d4c5d30bae36a49d54de587e6499400c4da98bae174c3eb90fe9aeb0e6c8c58a669acf0ecc1568312999303a40058da889a3497c6f28d508307118437885df09aa1344298818299431d2c3208c529803278c5ae86310f122d7a5ffc7430ee23db436f4a639a36332494147bf88b61ad22e1c0770e663002232c2031e110fae08389ee85af263c8c0425384a61c1a09cd0a9027210c46c382d708ce01d46ef93f3122e170c40383eb184611943fc87bf1ace361c06990a9087232823dfc6511cf60cfc1a187bf193904e616b8d870b861fe440385d72416172465a86510ca605e400c923702723f742c443e7a52a439a09cd15f01a60fac37c916702721d845ff838d17aa4d941f380388b87175c2e1920b0b92194c53192371cd5298e2e1920b0ca623ac5314cb58e82377c9ec4a638bae42a46c392250d0e4b1484245c38bae334473585c311d614fc91294592151170e2eb87c9068a334416b80d30b8610e421891e7192a01d4962851314c6100c3f48d6719430db43ec936516062f043cc898911861e0c0f491b50605170e2eb859c87cf32d411c42d7a546175c16b920b0b92194432980191b0e48dc1af8d650df2088c9328ca10dbd0b5e3fc85d71d3a16242eb82d70f96439424c90a91b0e119c18680950a263ca47c542d78bae16743fc85d71d3a479c21880770a26145c6c3829b012a35d432886530b8612749a882d71ee60f9c88f87dc9aeb175c7af8e9d184635d470b4dcb8fb22f026dcc7d5232d359e01c90e7024e08e26a9cf7324ea00e269cc60f107932ce03c867d0a261672650c2bb27192b0e1078ac31bd5320e0da8018955f2ce43e88b3e94ef2fdc567834d1615257e049895f013e026c10f944528de10c47ff495f9f56024a481cadd01c62e123c1cb0d0cdf1f6458f4239a41e2c6c5908aed0e162a445268a0306da257c8c393b30fc60e645578239120647eca4783cd22e6201c7bd87c9159e2c441a290811302322c3378783162519be4c0836d215239ac2da8439227e034c3d4868d0d161a9433791d50c1a04f450680ff019108e6590895f155e2c6c38587e30732461c9078aed152229345018b2322e6320c11c80eb162e27d453b423995da2c4453b858f0cc61c2c5488a4d140626fc4e289f5130238cc48a8b17223a3ac4283855108de1a943bf82390961320e5898c378c124602557cb1b0e162a445268a03155e2c8c3d99173137e173c2ea898119162c4c5888acf0f07363c83f87831c392abe2e985d7208a2c624afc9d51a1a257c3d98b230bae45ca4afc9d51a1a2bb44af8b2314ef3f4c3da495f99c60db44af91fb16160f348b98b0f100e1f241a2908092bf45cc5f18b0e92072c6c385803927660d844758b190c06411458b8f390ba6195490683f324c923ae2eb8be28f17260c49c869d0b321e0e06b8e348da72774649466d97822c0c59c801728724e442e986e71cd2268c0cc8a79157a28bc5e48b7b176e2b945ce863308f637dc4bf89cf0d3e37e43f181dd1b722c7a31fc62911b916d64c0869d0b6310e4854458b8b0618fc08285b48a9f1944959453f8ca647a2235c53f0ed10a9636382a50d850cde3018bb685370044711419996ce047619b80431cd2030c5e9829b0332047458f846b16f6153c2e985dd173a2edc23d90ad0072162c59c836107b20cf419d80fd0406354c2dc458b866e11ac5bd80c317a606642a785d3173a2b9408e8b1f212e2c0a2a7c46b16f6047458f87df01862f4c0cc8a77100a0cdc0218e69145e19b43848c77160601a459c820f05b2153c5ce8cd115ca16740258011122e2eac07e8a9f1546231c0f48d27129e39e45388ab51dbe162c85f454f8186))) (q (q (ReplayFast.packedGroup 6 0x2a2c46b82db104621044458879111a22bc4a781ef053e031c0e1941098df338c30e8c0f11ae0b6c2c980dd129e05140c48c6e9eef338c1ca8c0f0a16409c54588d71a4e0b6c72e830506ae00ac0b58823108221e442e88af19923b0e2c980dd129e31bc1e783d11eee51d2637cff3263e31bc7bb4c5b99c60e542ca876b181e142c8138a8b11ae349c16d85ed0c12183c62d8a1714c2208c420883d10ba22bc06c83811cba0c141ab8cc88703338c3078c0f0a162a2c46b82db1d86475214fc39505b60e0475c829f21994756445894ea32f18245d351158d122e625f3ca81146e2f9a87fc5951a4e2ebc57d93c3174d3b0e2f889a103863ae2445c2791116236264ed43519393026603820f18111656093859502fe3b0c87f8ec516c543fe0bf85951d86200c2ee8d2715e6292c1a983471eae2ca2761c17f0b2a1774693839505b6005c6fd8ec29d8b177431a4dfb85d629dc5778349159933865af844d166131be04381448c47422c5d445958b2a188c670859500620bac4038c6f1bf62e2454b86e30496336c4af4dfb98de349c6b9cad91bf60d4c57b4c6f99c216540188ce318de4f9c6938d73100e0b6c1ca87c70dce2b9c6c58b0498df33842ca80311a4e35cc40391b7072a0b6c6378ae09ae70e5416d834506c230c41808dfb03ba038c57086e30d662a5c8cb4ce18c6216563ef8d7321fe1654693880719c244541a28361186207746fd8ec50dc61acc2b19197983e008c9da4dfb872a0b6c1808c3105d6292c6fd9346a22b338c2ca8ce1100e46dc76293e71f1e44163048b8e9d8b18245c44ce19a4e2e141ca82db19c11656693839505b616545c28ce195ba362c57d45958b2a349c175836d0c122d6c5c49321089a2cb456c834918622e340ee8fac8b2b44141ca82db0d12253c7628b8519c2349c4c081e90b2a0c12762c57d1a4e0e5417593471d8a445472e4a8b953a465c5528a8b158a349c09391d51862077403f807d00f6016402a8057151a07a455a8fad136547560bf8017152a0d245444a8b9a4e016402a807d00fe015c03d8a8b135a4f0c54651b58e163152545d1b5232e2a94545843908c21ed44e2891512b546d61aa8a8ca32f349c8cb80e31511465e1ca82db06022a241a98a8c91b31a5c46c5065884a41926d0cda1153d462e37080c0a2cb394c2f981a3023527f613b81ed1b2a0d645068905020227f47fa4c558f6631543bf51318d5e4fd439e503b8fd240ec07a827ca23f1a34867c2e711ed05960b28169026d3f6e146817900f130063eb804294e7433c02187d7223e4a1c25d86eb14e63f6c60050cfa23e4a1c25d86eb14e618c489889e31fb723b45ae8fdb219d44c68e887eca23f12ec0898588952746ec1b2837d0c7a001c5d844bb952612ec37580311fc60d8c856c7fb1f6706ec1d98d670626407478dc09b24fd12ee78d84ba9ef70fcc9224f1b813242b225dc09927290dc60188fe282271bc41b890a5022612ec7f188f18bc223c225dd0a506e212ec0188a972729044e8528f1b0225371e6498b9c822742946e388070976044a7b7cbad0c5e2ee26e3c37109764294378824b199e2f549ba804315ca2e740838dc69e3700c43ed9131007112ee8528f1b00a71bc41b18a0900a603bc35886af03f2117c22a926b1ede01e2029c6f106c6282466b80532342122c25d8f7b2931014e3788363223607e46028cd7223e526402984bf0a2a1d7c7d9511f8de20d8c504845f08aa49ac03c8ecd00493c6e8528f1b223d44e63ec94009e37429478d9131a2e638c42b1511f8fb200e488f9125a3f6496a88fc6f11c62092a883c63d173942968528b66a15b1f5c7f150a586e21f5c6b9504588be135277bcef7170529ce53992df1ac90dc63ea8370999f1bc46674371a08a00e48b986f106e1411637887d101322d9a7f3caab01953e6e14b87150e2e3e6a7d5c7d71e813e2e7fe80929ef71c946c2926b1edf3b349d24f6d86c6204277acef5131904be23d88bf1a4e2644152812e9ceb39d44924f398f5a511a794c1b5191d3c6e3ec80389c63201c8b946d38da61df25ffc5e10c69289690a8182933f04140808be683771fec1b183b3082e107c0cb8a250375014e1b08053133e122c1f9926506760cf493d801889df23844f7429b9e520062021cbd10536010c5db84ef180a2d9a277cbff171a13bc5ea86091e722eaa5ffc29b00862edc6668b6693b7160c5ce404389de2f5433189db163e2ffc4b6896b1226338c9ca8043181e3c6a021c4ef17aa21943a1870900861db470b8fb31c6210e423784ad16f52ffe277938913b62c7c572866309de2f54581921506a62ffc5e08a5f1e37076401c4bff963e2c0c2778bd50cc62af45178a790e961d3443287431f664c6c2378b7b1fce012c25a891119c61864813919f0c72185c4d949db97fe276c5814bff85362d9c1b187cb0cc613bc2ef939493b70a6c5728b6706c613bc5ea8abd145e29e43a5874d16f6012c4ed8915122626a475e896f233e18cc5ce8c1917fd3af616287131b652ffe33184ef2729276e7f38b7b053621943a18ebd096913be5b387d317560a6c3fd824b09de2e344ed8b9d19b617fc5db49db8afa18f478d44ef85361fec12587d3175652b46688f41173a160c78d429b97fe13bc14d8b670ff61f4c5d589db173a18f47b68361002e1f5467e86f49edb) (ReplayFast.packedGroup 6 0x215e03d807d00ae01fc02a805900a63f944d6868905122a541078a9d100a2a8442b8da91a510a2654e88050fbe01ec03e805700fe015402c80531fca092c22693910de626b4550868910ee0f646d48aa926da215c23d890f0406238461e8edb01fa2ab42dc8629051121de03d807d00ae01fc02a805900a63f9422689ad0d12201412586f315420d8c4a98cf30406215c29a8fe690af2aa49b6847b18e6243a3bcc35f2235014e03f807d00f6016402a805700a626ca287c4530b39080602b807f00b201f402a807b136507fe05280a706b204da0aec3b31539014e3e88ac902ba07fc54e8053158a029405587b3138a26f4719891511c2080423784b5154212445548edb1471080681086d518b62b02029c0a901560d8c1858c050f962b04100896d12de244c719877f0e121c2c55a80531c2e10e44ad420195624fec3198da9155107fe0ff8857152107fe0ff820120722ad2100ca910fa22b241008203047e2274545888a847f07a405480a5047d08060ae899883ff2a440ae807f00fa01ec02c805500ae07744ef8877135a07fc10081d500ee0a3c2878ac10eaa44dc36c450f8fa22b240ae80a901561c2c2878ac50dae1d0c3bc89a70b2a222a09dc71d02763cf243bca9113be21dc0ee815d0a1e2b1470b8ffd11471c0436b48778d5a057409d88578fb2049c54c450f86aa208209dc7550fae1c1c287813b204120863da882120dd05763e88ac902ba2ac43018a3882bb2b240ae887700ae016403d807d00fe015442b89ad02ba0d1405480ab0dce1bac560870b0efe26a448988a31e0a1f22451caa10bba4dea445c7d91531057646c8ac50dce2b0402b805900f601f403f805510ae26b40ae91cb113e26a462588aa82bb236456286e71582015c02c807b00fa01fc02a8857135a02a405280ab1116080c121889f13521f440ae8ac89117236456286eb15421b9c56080a501562344451889f18d226a425a846f1115316e3a18d3691a32364562805700b201ec03e807f00aa215c4d688d120dd312e05480ab02b9234637581dd0dce2b04468831706c62a72468caa10152029405380ab01a623444ad84b50d3611bc36f874315121de4625813691a3034c05280a7123221c446848d980ae016403d807d00fe015442b89ad015202943da89c5197a24548e5824320de080c0ee8c6f1582316c46c83189993046494d4c6f814a02ac3aa86e922a21b7a62dc0a901562a741d991b51591303e24b86df0b8a45ac2e44a398fae2ab246cc0d3014a029c469c7b9138e3464468c137151122ae3e88ac8911728e469b48578dc61b9455086e110ae1b8c43bc6cb1589215e5608ac50152029405587b9138a38cc65e891520de12dc0ee84391ac61ad2365c359151117c63f787ed032217c43658be5155a324c55446cb94d2324c53245f18c8a19045ca44afa1e60b1a1c0cbad1db62e7a182cbb11db62e8a137c009235105168ac82091aae14a424040eb9a1e01e2074c5d501d5031e2ed8f74817b39ec36b4009818e1654693839505b600245eb8a7d15ce03640748357031612bc6718c0f072a142c05e8279005a031c54588d71a4e0b6c1ab8edf1046210488e901110f222bc70c81e3219226f40a2818999023b82004c17f017a1654545839505b600240c48ae903ba07a45e28d271b160d4c2578edf04de18345d7830517a50d6e23d86ca860b1c748f7426f83d22f140f28a810cc600b40ee90bf223a39e45e6903917a506262ca8b070013349c0c4907b20ce0b6c54580bd005a338c1ca8c0f0a16222c4a78279108222bc33188d71a4e0c042c9911d01d217c400490c8831302f46718c0f04f2142c01680c71516349c9e1835520ce4042074c0bd19c6303c13c850b005a2a2c1c08d38817b349c16d8395060a00ac0638a8b19c6303c285816b017a1a548088d2705b60e541828ce302d6303c72e859511ae09bc8a18385031202e40748609277a051443b88d310ae0f341ad48579a4e0e5472e829f85d6316a074cd27072a39741758c5b1a4e0b6c1ca830511ae338c607826f070a02e48a1816b1cba16541e6829f01d22164468835b84760d6a14fc5951a4e0e544558e5c817b349c16d8395060a05ac0158e5d0b2a0a7c2c980bd10ae2364074485799c60e54607850b1516235c16d885710ba21cc411826f22860e141e885f102890a7e69382db072a0c14671816b181e142c0158e5d0b2a2a2c4a7829f06ae03545408bc51c6a4d8214fc2db1a4e0e541828e5d0b2a0bac14f8bc518b70d54a26429f99c60e540b58c0f0a1600ac54588d705b622642528823108221e442e88af199243243048c6e8387031c1ca8d271cba16545eb835715cd031e2ca8a8b11ae349c671839505b6303c813850b018e163c0e1860f053e3974182802b1046210442e88af199223661ab88ab86a62c1a14fc1c311ae338c3b59027181e142c545860f005a2104457829f0be2223416d894f01b223620e1c0c70b1e338c607850b204e2a2c69382eb11563ddc01681c306aa45cc83386632239070e4558f7719c6303c385902711ae070a455c5952205031e6718a8b0b2a22ac51b876b172241fc45388730c3a316c1ca8c0f11ae349c16d80d9018e3b0c18248ab98b6338c3b58c0f0e16409c46b8f7701b2070e06381611d720a7c0e190c51155031e0168ce3181e1c2c1ca850b204e)) (q (ReplayFast.packedGroup 6 0x37d43e38a71131a26044ca83bb047e299435c8a4910ee29441af8847111633742ec81dd14c230b452e48778d962914467882f007e00ec01e834d065e090417081dd113d1f1e4ca88cf105e08fc53286cb07761ae401f803b007a21dc5268a490f8e09040ee888b14a20cbc170889f80723c2c52c488b86be33746c847c7877608fc53286cb148a29241a2834d0f8e1f2452c8a510dda3caa43bc9951326346443b8a61007600f45228a4901c6388243bc8cf0d960eec11f8a6519ba0d144bb882186c22962365ca81148a29241ac83bb007e00ec02087b9138a32f448a899104861b2c6ab86c9057e29f453c8a710e861c743cf87a30dde2974395c54509691b1e1ac8a4487770eec41089c513221b2a1ddc3bb150200fc02086c718fa29c2363c3bb150229f43638a4d007e00ec524889f1116297439581dd03f222ac43b845508be01e47df8345196d22ae3638a4d1116297452c886b9d3249aa395c88b14ba29643638a4d0e5621aa44fc3bb14b229f43ff8a85101229b48c589d090d71b1c5268a5911162974359845f266a0c4c528834510d5222e1dd8a81007601043d989c5122a12cc21c88779e7a29e2395d26b0e563bba435c3bb150200fc01e87b5138a26f44c88bef248237d242bc0d3125d20861dd87b315011b1e1dd8a810d8e0d5452446cb807e01047f446c794b2208453e87ff150a1b2c4df80090d8e2952410c3bb150200fc020874522961ed2365d11707770a241dd8a71000e18b21ddc3bb007e010452c8805100e38c453e8a6d00721d14364899113ca1fb431787db14d11b1e3ec8a7887770eec316ca850b771fec52c43bb8b7608fc53286b90c06184c5348a6129120eea2ddca6d0963201c52c43bb847e299460c836f86c62962144ca7d100a296211fc36f14d2160c14486b9007e00ec01e8041047e2a048008a850c7a16ec4a389151322355c3648a710e8629e407786af08721d1453e860314da200c3ce85450ade12c452e423f847e0dbe3eb8a78851300fc01e804105122a043168a710d12355c4c68993130225241b78a61077629a455f8e2314da1afe31985b88777010401f862d14e2355c4c98949007a0eea316c289150200fc02086ed0de229f43168a6d1f06243c61788e10d8e1ea4839462d85122a043768a7d007e00f402087450d92264c4a4836f14c230fc53483bb8b0618f42dd436f8b523b62192ca4923ae0d4c52242898d721ec4060823f94d2160c418907283ff1ee46e8907282bb014c470904f021232047a887f112ea0c948f2412d80a616cc4a186071302322c6938a008153503c58c40a7975a03e45d740a5958e2e8a03fcbed255a1fb203ed22918ca0dba029c053151901ee3948ca5128901be004908080b3169423183bb0631015e0048ca680ab1ccca10405380de2b143658a9d00f601f402b807f00aa01640298fe5157a02a4052806f158a057456487b5138a32f4121820f152a029c1ae8a9104de222a053ca8900f601f402b807f00aa01640298fe5015202940378ac502ba2b243da89c5197a090c1078a950406271c68c882103ba029c9298a9904de2a4419d833f01fa04b406983ee82bb01bc562862d03fe2a440ae80a500de2b1483781dd014e0c6406988d284030ecc99941ff8152029410089bf138a26f44e38cbd11c234644b8824303fe2ac43e98aad0c5e4fea0ffc06f158a01ec03e805700fe015402c80531fca1f4c3ea8aad153208fc5548a8903fe034c0718d87154908fe2c18edb0d7e3d52100c06f21e9070e3be87d1008502ae317932280df01bc56487d1040101be03d807d00ae01fc02a805900a63f943ef823f1582070c548806f14e6001c8808ab480df01bc554823f158201ec03e805700fe015402c80531fca2a840559087156102ae03d807d00ae01fc02a80591fca11ec05480a501561d1469b86d313522ab448980311c4610e4258406f83862a440378ebf153901be037889f0512244c11f8ac100f601f402b807f00aa01640298fe5014a02ac5588745000e34dc55a89a51bde320455087ed0c0612d43148aad08de2374018428983862a4403d807d00ae01fc02a805900a63f9405480a5068a0d7c121820f152901be11f8ac100f601f402b807f00aa01640298fe5015202ac03741c3847e2b0403d807d00ae01fc02a805900a63f9405480ab038601be4d4806e8387070c144891310d62a840538a890fee2a9435e895a8fef038c6b84289922621ac02980a5014e2ae42e98a89154a0d4c9d041c38fbe014c0e185df0bc20dc20e1c23f15820a2455a86f1038607743fb89a9113e215c54a89ed06c22a723fbcac1015202ac706877e838708fc5608289156a1bc405480ab0fee227444f81c313522a643be87d900851fde9c2906e851301ec03e805700fe015402c80531fca02a405581e90e163414623877e847f2a74029828915221fdc11f895b157210e48548aa500621824556423f80f601f402b807f00aa016454e82891522244448c8009105e2a6442b8a9506c211341ec833b135a080c11f485780f601f402b807f00aa01640298fe5015202941a394768fef01ec03e805700fe015402c80531fca029405386f324d250e45448bf715522a54083820f1b410a260298a9d05122a543fb8d4510ad1fde1b180a701561bcc47892690f9a2ac45448aa90bbe18cc01883090fed) (ReplayFast.packedGroup 6 0x14c01d863a8a03014c01d850092ef014c01d8d8892b7014c01d8bf4827b00ec029813c925f00ec71a48858076014c442490980a600ec4fa48f180a6493a0a1c03b00a6050a46cc03b1341234e029803b1bed234601d8053140122ee01d805314191c6601d87188f1f014c3c748ab80a6466a44fc03b00a642ea44dc05319d9222e02988ba90ef00ec029919e90e300ec84648578076401a424c05322ed211601d9092908300ec828483f8076014c8a0483d80a600ec7d7483980a64472411c03b00a634ba410c03b22c1043e01d8053021d207e01d881e902f00ec40b413f8076014c09f481b8076206a409c03b10251f1e01d805317c91b2e01d805310911b1e029803b108904ae01d805302551afe01d8053107d023601d8053011918b602988228b77014c420406780a6019a295c053107912c60298bf886df014c6ca432580a62fa218dc34d05fb2c0457f800716090aa65088b6084ff0d8c8b9412f80a600ec31e847b0d122bbc0f48a071bf62b44025812f1cea148c69f8df7006a111421f82df12fe226c4e58f9b048908fe39c8f8483ff1ba48c241ad867e340c19d4163837a2daa0afc97b2461030e2ed89f2817f30f46818952810b160c31e93e081073c9c5aa4081965a2d147398f108093451c9f9404180a600ec46b82e117da3c441e68fc51f1a41ac295810f011a02fc4578048807f0aa413f403d86fe0e1c0af8186807700ec0418a81148a0d64524403b810a00ec02081ad14e229948008a8514b2020c540823f14ea030c3858f0114f900ee0298081047e29d4020808514ca394c31481ad01062a048008a85007a29b417e89bd1902271465e89bf19c6296401f803b13d61f8c3f886190c2e0e3c52491d7196e2b2c52681dd20064ccc9d74085807a29b417e8085137900f602080810bb6438c5228a4914e20bf44e28cbd007600fc12081e703ba02048eb8a4d0082176c3318a59047e29d490a803d14ca12442f98e532622194c9359335246e0c6201ec05305fa271c68c89bf1302020c54080810b1e00ec01e89eb03fe04d409987a90b06058c963911c85fb020c88b42898ca24ac2020ca5d01062a043d9803b0082271448a84b3087229240408083150200f42d280d31a362912042c8e1010909c6078814902f506b6040916314c902060408a4881c3304c940408181062a04363808315021ed453089c71a3202047378a4c8103014c0d68a51007600fc4e28cbd048207741218271138e34645308081007a27ac52c835d04022a145228133026a0384069831b24d613ec3098823238506b601d803f138a32f412089c71a3226f45f7803d06662a7c52681dd14aa29641d1803b007a215c18c4083851208fc53a808314ba1bac0d68ccd14b106b60d682fd11c23b6453042fd847e29d40418a5d0dd600ec01e886714b20a2447885e1199a292452687f314c229145fb8e54851329b452c823f14ea020c52e86eb051229341b18cd313f20dbc5304289835a2994536863314b208fc53a808314ba1bac020828914c245c44a588cf064a438417e834512ed0c961928a6086df29643fd8324851306b45328a6d0c6608fc53a808314ba00fc0208f7d1346177c3fd8dff148a3b3c5284085807a010435f4083948a020c3b58289035a299411f8a75007600f402080850c7a18cc5348a6d1c463fe42ee843901a612cc48c887102660d147448cd70fa64962042c1ad14ca020c251803d008216e44a38915010a29341b78f8314d90dbe1448f0914b1021602081ad14ca0a2401f8ecf14a20214536801714b1021602081ad14ca00f42dc8947122a020c2518f828107014c0d68a65051208fc53a8a7d263a29b407c8a85010a020c01e89eb008218cc2dc894311da338c4f186171b7a0dbc538830b0c32293444c883886df03e4542823f14ea0454526859500721f6c4e84289948a128c0d6823f14ea0dbc1a2828919ae46dc25885e2851329c45308447035a29942bd803b00820a221b7c1ad14ca29842bd84a30076010452c836f14e2111c144c4b30512243a1b7ca61035a299411f8a750dc60dbc5268363180a178c66b436f8af600ec01e80e30266219c144c8e120e506b652c8a49035a175c2e98a6d14c229e43eb85ff14d106b611f8a750512416c52e81ad14e229146948a4d06a6475c44e898106de29441b08cdd14c20eee07184a686df06b4522835323ae226c5f7803f007a2a7a144c5bb05121dac11f8a7514b20abc52e8a85035a29c4385876b096229b43018a691f06244c4d48c011b690abe375801a835b0abc41082af068a08fc53a86e3007e00ec0d68a8501f21d8c53e8a491a8629b41b7905b19a2307c0ee8f83121209021b7c62d035b06b45348a51047e29d4371836f149a0b641dd87c514b2201c3018a6c86df0dbc15741ad94a20abc11f8a75007e00f40d683630d961f6c7c941ad8fa62a141578345149a25dc463859503591b2e08a8c0087770abc1a2823f14ea1b8c01f803b007a174c3e08a61148a427c0718a4d19a62962157c23f14ea1b8c60c82af14d2335c2eb8a6d14c21f4c192c61315090abe11f8a750dc630645308cd70bae17fc536423f847e299436583bb0d7200fc02083250d1229e453880ef0f8e1b243a1874514fa1bb465687c5055e35146678cd10d5e1ac49c589df0e0d0c966fa8995105e1f1c19286cb149a)))) (q (q (q (ReplayFast.packedGroup 6 0x25ac4d384b51b6a3af47d3846f0a5218fc43b47bd8cc6163c7ac8fe28be348ac3f743159f4e27748e740f7862a2d7c40387fb1fc60c545af880517561f6401c80f7024e2c5a07bc31516be201c5d28805144a1f0437180f70f7a168407a8add175a00e42f88b310822118c85445f195f60d342f847c1862a2d7c4028807144a2e9448187c10ba62e5407b8bf514122eac69287d9076203d401c80251662364c8d083cd08de37ca5fac31516be20143d74903862a2d7c40287cb06c61eba3e7d10121491ebe9199060862b2d7c3d887af175a029c18a865b17f10c563d78bad0dda2b746288b1719c22fd45d48afb0f622dcc18a909719a22e523d7cbf517522bec3d88a1f0ed62fdc5b9831515ba1ebc1b18f0919ba2e945ca8f4108f63c3c469890e8f5f1f3c58b8bf515f6240c59883470f5d2fde630811292071ec41b080171f2e0c523e7c76b17ea2e947ac8bb10f9e2cc463b824b1b521bc407b47cf8f621dac5d28f59162e2bec56e835317ea2ea41078bf901ee2dcc3e78315862a2fdc5d4431596e62ebc57d86b915ba240c6698d291a8a2eb418a8f2b16620d343d7d233007217c617083cd0f5d0c566a28bad0e8a0d8c7248b8515ba1ae457d8a1f06122e5423d894b1662443c8ad922701fa4fcc2db83151ada250c47683a324d62ec467189e3007213ec30e9195239e12c42f84903962e2dcc5d78afb15ba240c1a9804b17f62e5423d9097166233841b08bad0e8a41849298d4f040603f480686c897f72ebc919803922e6336c376906097f331847f14bf7975e2fd637191b719a6092c1a28bf522e648cc01c4bf5962e2cc416c8add0dc62bec54b8ccd19b62dcc4818d931b4d2fa636584dd042d0c9e3d68c2f11c20c9a5f3d4a70d6104ee370813a8cf319e433d82ac946b0d3460346cfa1061c1c3678a348b8701d423185c317cb377c2d2498782d6261a564cca528352b1e84d8e530be61ba43ad9246958b03e41af87fb19f90ee60838c9b068a03cc4668d19129204cc6e7804b07712b062e98cd91eda31aa55fcc99213d2af61a6804b096a243c4898c8117de26a44d580390fb24d94021877493573c444d58fc4957314f491c4ab5a06a243c64086030e8d096600c83e322be2ad4078817904b20e3255accb5110e348c24e4ab18b8e30f467985c9034a4812556c5dd1006211a554c11722b52a9604a910f244d2a8631488dd26052a3604a85a09427027c04d944492a3041c69590a68edb0dd43f4472d892e3eda382c5c72512221a27ac0730e5a0a1c6104411a9564cd21fdc0f527fa01e21e1cd471826482400c42f7851e008c0fe42918a2e1ab499a42859746173c5de40c19ab20a1414780c108b60a4418c80950fae076c03b83130b360fec327864d0032087432582030c520d1443284112646278c4648de30ef60f0c17b8b368183388c06093f488230a3c142829100ee35643eb845b06320c4c04a859b068a42bc1fd86290c9e1934991801913c608746868e430f6a0d8c5e943fba1ba13d4297809d0cfa19fc208922487df010c5e941e583ca0e6c50e438b82da20e21c4c33f067a080c54643698bea2364302852a856705d41b382d285073d1458394131679016624c849700b2025407a83fb03ee0acc35986b501361b446c290af07164f8a02cc0590b821682131c4630d564d0202cc5a500b2126424b846315420a0a02cc49903ee49dc159831900b20fbc1a2809b034206941f4838f07124dac2e382830b9e16944a88263215e08841b44263887201cc248846f078e098c382903316da2dac3da8eed142627144de8915190212b43f787f10eda3dba1fdc0950b360acc0d081a50b8d0ace00c8d41056642ba141c07903f20c641fd805905060a447c291ef0d9a44dc3ee4aa181a205cc0a483190d56306a193c3270b6d2a7651281129533206c3654a95962a160c58b4a939d922e2a548d11517352a361e3922c95032a3472f42e5a24a00e20aec20f020e0d340ae832f07aa0f4c3d582e305ca2a02546c7450ae5009e1b1802714e52a2e409836e95131b1c1b74a8595f20ee45768acd15ea2a6c6ec93688d771aec4f7494b88f6083c083834d1b3635844a587ab203d2a0644d8d6094fb2e8c5c08aeb212e2c9253ccaf915f62c04582907515e929d6580800715fd29c65cd8ba915c629b608380b28ae7083c3f689e3119223b46f186c51d661b243d487ab1f8e286c5b88adb069a37a4812857307a603fc5004a69a37618f45498bac82bb041c1a68330807700ec0ae412d807604b2029c05317cd2996029901093fb00ec02989fc94c300ec0298f8894bb014c969499f8076014c4cf4a598076014c85547c380a600ec3e1478b80a600ec3c54477807611da4ecc03b00a62762315c03b00a618aa52ac03b00a63fc23a9c03b0ea529460298dda80b700ec029805a949b014c01d8bfa949300ec0298d6a948b00ec0298f0c884700ec2114a3980a6414a056c053015925e60298978942300ec02991f2941b014c01d90be940300ec02994a284db00ec029826c89fb014c01d84fc801b00ec029800c93eb00ec0298db0903b00ec029881c83db014c0f649eb80a641fa471c05311c527460298f789397014ca3649a58076300a4d0c0531d8d266e029899a932b00ec9ce499380a600ec8cc497b80a6400a32fc03b0cbd156601d85588c77) (ReplayFast.packedGroup 6 0x4a6453b804b020e0b6470880d31ff108ae5848b6d260e2e8c3d8822b07de1f5c18243eda84e3f12182c0250f622e8c983822b07de2f643a5874d0e862bac5de807d178e28ec050865907da2cfc1b089f917024164234830521da11bc07e8dc11a9e500447f92f7012a13b4946939288d3251c4768e3312da18ac387919c87db2e8c0508583260e0c743ec8fd884572bac1f68b3f020e08ac05980a084572bac1f68b3f069a1fb44f188c901e608aa226c44b0d410fb65ec807d15d62ef40128a3b06c227e45c09059089a1fb45ec8bbd13ca38cc1f68db4889b028464985830da61dbc4f382c5058625c4315402597b22bac03e8bc714762f3c81486892062028458480251746497c26889e3041a08246f1884a804b01f423492910bbe2db45848bc7179e40a401280171e122cfc2268b24804b01f423492910bbe2db490a8b0920622f1c5ec8bcf0d1240a45de874713c6378c6a48deb1aa211bc59f8203189a171463b836124a604649ac865d0a6639fc53d8a7f004a4d4c08b4469961240c4575807d094611a409c8bbd20b216c2425cdc51d46267c05945e38aae019c498444d8d123bd46f543ed8fae4d92053ca3d17a901f65b6807d17f2029c5e785e307da212c2268c51167e29f458445e3814e2f3c03e9031014a2fe458485e30dda25445c980171e122a0459f4951814e178c376902917f22e045e78b0900fa290481880a517464cb44a388ed1322278c3fa86c9078e080c1078b3f06c2254c1a08aeb164a012c071835301fa471a2f1cb09100e029c5e7807d17f230141258a7d167d029e03e8ba317f22e0437185e3167e2c244a88ccd180a2e4c592809314ee2bac16c80a692a32c242f18b3f0dc640c4050807d17462fe45de89ab18a22c940498a7715d6080c4a849ab80fa2e8c5fc8b81177a2c242f18b3f2062028457590a7020e251c05989150e86529495c45e38dc640c41b0824b089a201c0508bf917022c245de86e30f96416403e8ba315d6178c0258bd5135610e425b890f190223848778c3521d926ae3718e170b4a361407a8f8a9097212c5ec43ed80fa2fe437686e31f9e2f6208acc3f1999029e1018107265101f65fc80a70dda32b45de83ed022a351c5b6844d1cb220146a185d31cee307c5c981dd135e17fc9118bb10e861f6c03e43ed97f22e045848bcf014e1bb45758b6d089a20146288b3f19a22c941078b9305b233540ee8fad17a9029e05383ed10db40c47f143ed90da1b8c1f6486d8bae21b474e8b6c90db2fe45758b811612012c81480a717262c941a980e3156a03f40998867190221b42378ce7241521b60538b9317f22bac59280e316120d4c5c0804b156a03f409989ab10d92ad62eb90290b8e1724314846f21e226ae5848bcf20522644364820f167e245e4758b6c83bf32342cc40a797b22fe45c08a3b0ba62db458480a71d7e333400b8807164a42a43718c3f167e29dc575875d08b6245c5e790290142083c16c804b01fa046c5518a9f016a077c46588c9197a26444f1824317aa1b2416187d9140248a432187f4814f2fe45c08b09177a416456089ab15d642a421c86a700222ad405345b1814e16c455a49ab97f22e045b68c1906c20d8c94a89aa95832fe45c09059177a2f642e98b6d0dc62b0466c929d1fba0d8423789ab0fb21f6c0218fb91a7643c24d5cb3f18320d1458485d300720b9494e8fdd08de4ae44878c8117de26aa5ffc5d31ebe0d7c9458aa908b649ca074c0e900612fe65fc85d9153a2db25fccc0317fe44049b88bf9260e392c7ec4c03a202044a5fccbf916da0d8422689f902252fee39c8e2e97f31bc45b68311153a177c0188bf8953b1bc41888d1515392fe68808fe297ef0ac4a3c4b578fb22d5a5fac11b093e39824f4c9e908312a2e5848b2525320d4c120496b8dc625aa4eec0dd01ca2a2a4d4d0f90c663eac5ce496b8fb6036a4b4c26d0f71124e2498ea68f870d543e14903859215962dd88b689a7123c2b284d28f8707a464f47bda4662d223a9c80916bd0eee05087b3175d03de1a983ba814348cc01c80a7174a2bec07b8ba7143e2d7c7ac8bb10ea63c2475f8add170a009c5ca830916e602845d6870b0ede1e2c3d7c74d1d75028607b8ba7014e2e945af87531e122e147ac802716e6111c75f8309172a2b741b18afb03662ea434480a1128224423a9cf591762029c5d28b5f100e48cc01c8afb01ee2e9c58b90ff05b6231c3a98bad0f5e22fc6058add06a61ef45c283bb0cb62dca3ded2330072029c5d28afb002e4c7483447af9eb22ec4919803915f603dc5d381e918620d4c56e4753a46600e43b581268c7f07a416c834705fe399c69387170ea506269af85670ada3ca400c40a78cc648cc01c917315ba2d7c07b8ba70f6206240538bb1175a0c2c5d48afb0d1248cc01c87bd170a198c50f89a30a6a2dcc5ca8f41009611ec72788d30f86243c89e8dad0c3236ac41e8a51262906265af876b0f5e03dc5d38f591762001c5d487bd170a0d8c4fc8bab0fb22dcc2aa80f7174e3d645d8870b0f7a2e143318afb143e00e431f8b951e823b4418a874b12062b744ec8877115625a40c486c692073af474d91868c7f155407b8ba70e162bec50f85d315ba012c31f8ce3232a186430b84b1062a167421c84b7121e244c64089a91dc236d43e0c74b0f8d18fe02585551222)) (q (ReplayFast.packedGroup 6 0xe418f80fb0ff2024c7fe843915e62c7c16d8ad5229e2d723fcc3b90b1e00c43718563063e1f6c01c8cad24e90c7e3718cdb063e201c12545638b1e0ee42f085630c6a044a2b1c3b910de158a3fac2390071158e3ef858f14e6158c3498b0e8ac71f7c2c783b914e61fd4403862b0ac6483a3fac7db0e8d1d8e95a85cc8773184c1dc412d825a4fb23a3c60901411cc63eb80a0877318241dc46d3932a24a2349c60901421f6c315c127007113fe8e78a588827019c71c43b9a17a02821c4c39910790c164dd851308250abe40a8af483bf1f5401240a7804a1f5401280a70ff203e401c8f810fa21f4c02180a105320abc18285d711d61f248fd834507122c6c5708b77144e2cd409c8aff079a2e24709804b0772038c27f846f01fa03fc0ef85c7087a110c31543898ff2175c3e4834500720a6415788eb23f61d8c3e980a10fa203e437194b128fe2e3459c8043079a2c7c1dc846f0bae2b94071838914562de4580804b03be10f422184ff01fa03fc2e3862b8c521fd44f1860b117a283490e44ff865a231409943b98bae482c2e4862901fa38543fa43898bae2c0c5bd804b1812083c55f4305804a1f4c05087d113b6009405380391f020a6415787d301420c141c48b1b15c22e6459a834901e6041c4dc43898fa6028407c87d100860c7c5ce863d16720f343fa89e30fa6028431e88ed1f8d0c7e3718ccd12bd0c1601280a700723e0414c82af0fa61f443fc80f906c2092c00b8305173a1b8c0508043171a2c7c5bd8b0315ca0b6c1a980290c7a0e243fa89e7063e0404421438981c618f41e3833d01fa471c0258b02863f038c4f1860b127222f44768cf5296e110c52243059f460092157c7d117820d8c3fc80f91ace06dc13e942085331f4c05087d105323c2475f8309055e3afc602869501f2080437c900b05a33ceca1042af8e622e7214cc6950fa602843e8803901f20a6409c85dd002e16840698b7b0fa62e742c18b3907722b9214cc7d1171a1f4457287d116f61f4c05087d10afa0a6458f40a7804a03e43e880a525fe3ac2052c7d1014a1f549e78038814b03e482a85e10ff21f241a28f810aea1f445e4804316062ce4a148b1e80fb3c045ea402596da029401282af06162c9405386f3172601f45e38a3b100a2bac82d8ba326e223045de930716120b44a1c8b3e85a34f8447142af814e0294437802506e103a694a9348814b029c01280a501d20dc4096c2af1022416a074c0251726029405380e9014215f403e8bc7161229cc592812d167e0b641688bcf20521a2466242d1814e416c4038b6c825b029c05285d917c62db2052c025014a1f6c0538a7321cd02965b680a501422e8c5ec80a7004a2e4c03e8bc7161229cc5928aeb01c60d4c0968bcf20520b4459f8361071203f44f789431302322c693869311a10b461a9810705b20c12096c025014e29cc5928b9315d6038c584807d178e02845d19371014a0d4c096846f16da1bac6ce8ba3004a028405380b31fc6041c2f087f3167d02d61018ea4814f00945c99031014215f403e82d1004a40c40538fe3122e1b4c0ee80a717aa18ac584807d0d720d7c5c0802517262bac81880a10afa31745e38a3b174602948058a2103fa1f64069830f04d201cc01c859903be0c7c8a38935127611cc34680b511e6302c40d889f123e13fa369c0a70c562c2403e8025170240c40508fe306be2e4c575857d18ba36dc18b8c7b1ece034c0bc937d044633cc2cc81df078e24d42378c81009e3302315d03101422e040128b93179e029c03e8bc706be31742be86891282250c0e88ba3122e3f8a053c0a7004a18ac2eb93712062029494a8fd88c5740c40128fe2814f2cfc57580a716d913b63a6820b1bd1029e5c0807d178e00945c98b09190e2c9474e886c804b13b45c0862b004a029ca58462b804a2cfc03e8bc7014e2f3c3448aeb17462c2479c894a804b00945de801716d9009601286d31746174c31546d380fa2f1c0538bcf0d122bac51d85a90c661b4c2ef8b811482393c5b683611612012c4698867121e36ac52889e31a960f1c19e80fd0b72251c4c88d57040628e44a98b248da70094315d39116d9029e0538b0889db00944d18b6c89a324dc363930c814f00940538b3f0dce50e45b640a7804a1b9c5b68c51164a01f45e381e905b22bac1a680250dce20144d18cd117022e8c0258107014e2a8a182cbcf20521a24561422b8a8204e2012c02516d9007600e8e531be21baca1840258456009418283611832134494f86d10675134603e802504560c140d883611832174c63b8aeb242a13445c0813920b22f1c2e285c90346115ca3e811709da006432e82230b3a303ca2544ed9612012c97e8f23040610e467f8a8a88af0f7c95a845707e506c61b0921509a204e42e98ab10232407427685c503620f7c95a92a108af1d7c84741b18ba6046427685c529260d8460c8c7724ca51f400c81171e46115c99a926b00f20a1c0d844eda53e39ec4a9430580fa08ac012921509a204e45c0905917b22c242e98aeb167e0c141b184ed0b6317142e481a317e90c1659f8b2505b201f45e3929916122bac1a68b81045604e482c8bd90ba60c1407e85c909db11bc55e44d1952e0072182cb0904562bac5c0804b1fd63842115c02515d601f45e38ba304562c245b68a97002e3c245c08b3f164a) (ReplayFast.packedGroup 6 0x8cc0e3411f8dca438c2ef8d5922c611843598d5b02ea1ce438e8283058607dc0eb81d5023e0d9c925933d0fb6058c6bf865902960e340bb81a6858705d437284611ffe356c890873885071b946ad81750e721184161828322423ffa15dd42f04c10a0e3728d5b02ea1ce487185df08c21acc0fb822106d6488c92583f30f021e1451685a482eb1b9487192150bbe11843598d5b0a2a0d6c399872304fa169407a80f11fb605d414182c31ea60dac3f2943305670f7c20d42838dca438c2ef8d5b06b609f423094630b4a03d414187330d6607741598b0f0faa47ec15d42b381ea3f6c3f282b286b71b94230835b096e448469245159ab211843728d5b293e51842978514896f1b9423086b303ee356c95b85a5281a518404a435b8dca1184a3186b31ab63f347ff835b256e2f921adc6e51146356a15dc0d326860c0c60a91ae82c73a2c3728c1b032e488415d89f108c21acc6ad87010ece18843c087850b4a3f6c20f81628673282404a85a485871b94752846128c61b9435982211f9a48542d280f5012a143403c4231867247b20cfc6e50922046408b8455287e10da0c1c3c707c20f7c3f7874324ad04be03a85cf046103063448d57054a2fa201fcaaf1652223c01f8b3701821f7c86888030cb62cac475866316722cd40038f0916161f5c59894b1165e52f409740c191d600fc59b8aef15a2281c8808b2b033e2cbc23d80c11616060c59992ad210e4c24469890f217210e47698b3883070304585803f11d6060c8808b2b033e2cbc59f8b371d8a04fc08a8b3b20ea2cc2060c0c116761bb46288b28818300fc47591011656067c5978b370ed641d484380a11666177461f87db1ebe4924060928a833f00fc47591012961060e4759215033e1f7c05380f90305067e07c8b3b007e2cdc3a28aef0fbe029c59988eb15a22cac0258555033e52c43d4835b165d067e3ef80a7165603e459d88eb007e2cdca588b2f255a38b201fcb29007e067c00dc6eb24d2006a0cfc2c3007e067c5998aef15a22cac02588ab0ff6201459f8b3b0366155459685d3126a2c2c41786bd096d22ae01f88ab01f21b9c59f8cd1122d22ae01f82c3013602744558b350dc633446698e3f165a06cc59f87d10ecd22ae01f88ab126a23aa455c2c3007e067c5998aef161629dc59d8aaf14be23cc01c419f8bae201c3ae403f85862bbc45580a703662cb498e85dd16762ca40da8e9d100e2a5c3408b0b14ee0c7c0cf81a50c562cd438581e915760e3c821803f071922ae55788d1255a2ccc59782c303662ca459688e3166a1c2c4558b2b13f20d8ca0088f38fb64aea455c17d15de2b445038ed10c061d2c3a680a113b21b1c3ed88ab164d238e0d98b2d16521b8c59c88e329263492468c91f16750b0e4758b29123e0b0c4fc836311e62c2a161c91f12722abc5778a7716162cec1618b3514be2342161c91f16522cac49c8aaf16162cec5778ad100961b8c18f8b330aaa0b0c2e9929d1fba11bc25a882f9222002401c86030fb60282161c91f16762cac49c8b29063e2ccc2aa8ad10dc62abc5778a771616012c50392ad0126080c7fe843908b612dca2289111232245428d8ce3105e25bc8138243058621da49ccaaf16523c24447c88f166524d67848b3306c6174c64d8b3f111f180c447491f81f22cfc0d98b2d16720c2c98e9138911f223c050491783662cb2479c12711a123ae59681b3155d238e8b988d1948e00e2462cbdb167e521457548c398822362436c86d0c1a182450b84b090db287c5c2861b0961071e30e861b1a4e322c2cc830306023d340e3839b218a14aa433c0130719212e8d68d1a89871c843ab879d10c2130c03c84e30a851fe62ea87f8902b1c4c56587e290230d6481f47f989221ba46df90e5022e17221a8cadd16920d4407983cd05c21fd68128a588f2f086c26e852a8f173eec5e746b785b21ada3a3c6ef08c2176c2b790ca8e630d742b6856707e64f22338d1e3160516564de8bef190226fc74b8207008111de4ba805a827f205423b8b65141e19c42ee8ec5100621bc5b18f5715e62d64025873116ce177440187c9068a07a434487d70fb2028401c859505b6292c44e898d117209045ef92d1112a23dc104813f263d1cc6398880310de2d6457985dd1eae012c3e483451d8a2d8c0f486890ed6066438b87d9007216541e783d1113a26341228bdf0cbd1cc64018af30bba1f241a28ec516c637e44c488c31496204223bcb650ce217745948af3068e20543b58ec516c618fc1cd84768d271f645e4467183662d6a2b1cea12641157e2eb81d117050ee606592f683671a4c1dc858f0e620d8c40381b3236e1e2a0d9c1b304cb43dc8cb41b38e8e1cc40d987d70086163c3ed80390d260ee40188c0504ca0d8c0d985630fbe066439b8797130619c40ee8313071e49ac3f189cf190205bc7bd84e10abe14623cbc58f0fb600e4349803113c62fb459c8eff248906ce349858f077206cc3c5c0310e8d1a4e3cb87f90d26163c3ef878b0af6516c58a87db0fe91e2e567856316222c8458d870b15da280c3ef858f0c1202843ed803904721ebc553876f0f15210e53b8dfb15d91e5e3a385630ff2163c1dc8731100e00c461d8f8f0bae0d143eb87968e632d9c30487308e231c445e84815824e20467b980388ff31d1c2b1858f077200c43ed87d70dc6))) (q (q (ReplayFast.packedGroup 6 0x5d45d68663137e338c105834106da2b744e28cbd10121e949af87090fc6051c8f58ba6828f05b44c082eb143e0b540ee827712f60e7c96388df0f521eac346868b10e6204c0a380ff14ae032216ac16d01422ebc50f8c2b0d4a2ea428386e912f62dcc57d825d84e63cc2105c38f24d61f8c2b6870926bd05760508baf05061ed44de89c5197a198c15f8afb02ba2dcc12e820b172a2b740508baf1e62041c1a081dd1a360e8c52b425d82ea2eb40ae8b7315f60afc0508baf05061ed44e28cbd0f362b744088203041e1b5c5d4420b82ea2eb416681ab0b5205745b98afb057e02845d782830f6a271c68c89c5197a040c404866315ba012c408820b14b20ca409a81a90d05066e38a84b082bb05d45d682cd059e20242b7815d0356175434281b7036a01e400c8bab09c612342a1415d81422ebc14187b5137a05d45d68add0ade2bec4708bef138a26444df8809143e2e540cd879d0dd21bbc5d48ba714a605720cdcadd172a05d45d6819b0e422eaa0cdc56f036e455c06386290612373a081c0a1175e05d45d683d50fe2063c3f7874302fa0a0c3da89bd17de3f141988b4904062eac081801907b60974631410387aa1fc456e818f05060cc40818ba9041e2bea081ce5102062e54232833082eb1ef40ba8b3101422ebc14187b5137a198c1b6834082eb05d40cd8b4882eb02845d78f5b050612dc5d487b5138e34644de8c810a2a1fc40ba8647172a0aac5b98afb25ca2b720bacf5b01422ebc25b8ba90a2a0a0c3da89bd190205d44df8ce3143e0b520bac283183a278c68681748a2b0d740508baf0506287c1e383d124ca32fc0df87b5170a26fc4de8ce319020b0c28d89cd003204645ca44b79eb602845d782830cc6287c3da8d170e8a26fc4de8c5319c632040c8851516620d740cd8b49079e12dc16ac2c305aa2e1225bc28301422ebc3da89bd190227144c88645096d14560508baf0506345c3a28c5303221ed44de8c81138a26443318a1f1df62bec4b4820f0b3e18ea1a8d487035d015602a80788643394c2f98d870ca648da155c5a90cc60a0c0508baf06ba0d445d4832103360aac5a48bad0f6a345c4e289bd079e264464084b6864317541ef83f30356487a155c73106ba0cec65f819b2792046403b9083175601d43ab871f06424d7c27182ab003112de14180a1175e345c3a283c707a21fb419d84578c76080c2cf435186ba17543fc849117d617240d5845724c90d065a48bef190202845d7835105c23e320cdc7d903350c5e0508baf06820f1c02580a1175e0a0c3db89c71a3226f464089c5197a26fc46b8ce3062e06143f84341997e03f42c98d1a862f012c0508baf0b0215fc3d68283143e0f1c1ec8c1d0fde2d24161918f22861b2c32f881b1e62070440841bf95ba0b545d28afb06822dcc18b81dd037e49ac8ae80d30a2906fe0508baf05060b545d28afb06822dcc025831703ba32dc30c87b7138a32f4798835d063a06fc23185a501a6298a0dfc4fb00ee0a5c0ee80a1175e0a0c3db89bf1302287c5d381fd037e12dc7768c2b04e61e5a25bc2750e16240a18bc04b01422ebc14187b7138e34644de8c81138a24544df8ce306ba287c189884f062e4cd41c78b4901a613ec3f181370e1219a4333903508721fc43f6916913261ad45d3434181422ebc14182d50f6e26fc671835d06820c4c18b9335071e11743f187090a8e12dc04a86b50e122e9c0cc870b09ce4cac5d644b7972a02845d78ba505061edc1ae884f1692186499a84fb137a06b40df8709050602845d78a1f040608845d486b5174e1c5c73e868906de14ac23e89a5257a206a1a0c34122ba49ac22e85a4868302845d7828305aa2e943db89bd19020d741a081d506760f1c1f98d4b0fe22e5431492b286830c3c16a835d1e6e025422984b7082207e474c85470a5e0fcc1ad927f24da026c91383408a5f121c67b44b788a60b540fe828717560d6c2438ea686b70d741f98415203a065497b42d586ba2bec1ad915d06262b7406981dd096e4d4c04a82d50a2a143c5b9451581422ebc1ae8a6285ab02845d7835d0506176c3da8b73138e012c9418d1904060b5409944b795ba13ec25b81dd15ba0d740508baf14c6343c5b9435b95f60e3c93583a309f62d2456e835b01a612dc2ce845d16e613ec25b86630b1e0a0c0508baf143e374c02589bf138e338c68c8137035220645d6919502ce20e225bc6630b1e0a0c0508baf0b9e176c5ca8b731ba6012c4e38d19026e04cc08281670c3e209c0d7435b95ba13ec331858f06ba0a0c0508baf143e0c5c0ee85a10bb62dcc6e9804b137e27144e38ce3197a346479887e304ea261c41c42e38e6a2a32161d1cf0d8e27aa141c0a1175e2bec1ac8adc838f1a248618a4c838b0244171832a82ef207c44040bb81422ebc5d68eed04f2287c316885d096224ac1b7891b0e121edc4e28915137e322c331857b038e05dc34b859917563ed40e280bb03da204c073828317521d5400a8b730dd215bc3a9879c850726f447089c51322317c23e84db10a1071e13c8a6482ef02845d78a1f1dda09e434d8a6482eb02843db8bae81cf16649fb80e682c71edc4de83770c362a220a5c2d90f6e26f45f78c811f1a26fc6938ce3129e35d430e832f065a052c56d861b1fea222c124414b8f6e271c68c89bf1a4e0b64071921d0266) (ReplayFast.packedGroup 6 0xfa409f822b199a201c3ec8697007e1bb46308043050115ce05081df0fb2276c06680a707d204fc1158697007e0b640ef87d90ae639a449388f513c626442e589a32805172e3ef8a69264515ce05080cd014e0fa409f822b199a201c34b803f05d6077c3ec86ed18c229e48838a8087d30fa43ec8f73163e029c0d98f091d410fa61f487d91ee62c7c40280f9004a077c06687d91e160e8c1b18d4503ba39a40cc884d17821a7c4bf8a29078e10641c6819320390fa63ec8b670faa19bc01285cb06c615cc3e58697019a077c01289a90fb22f44021932313c62e742b9836313ca38cc476803f242a19644f8819907d21cdca158775014200447548f348cb31f6402181df019a1a5c01f86f9150e0a022b9c0250366077c06687d90ae61bdc2bb91bb0bbe24ca2b9c5730fb61f640ef80cd1352010c34b8281007d15ce2ef8112850329e42b98a7083af075c14045c98c061cca0efc7d916ce19640ef88050b9119663ec81df01f219ea2e4c1df1ce2033434b94b083bf1f540ef87d9004a03348598c2917910fa601280cd0e0108ae3ec8675014d077e3ea86590ba64364066869703be4404115811b013a068c24e88dc8457174c52d41df8ba6077c9f985a0844b04fc58741df8ba6033461185c90a7a440424e40cd8d2e196c3c0822b0e121e5c0ef811f0dc6385c358846308b6277c11285d307d20e3406694570eca1682066c7970f0208ac38481df0cb61b8c35889df0d2e047c70b845b044a0fa4066838c87d34a741f48c1a819b0334735422597ce024c509822483bf08ac3ec81de8f2f08ac3ec879703bf06640ef479784561c243c0865b023e1b8c70b86b108c6116c7ed828d03f639ac5f343658c062c62115c7330fb208ac3ea8337004908ae3ec865b0f0208ac08f831f16cd08ae3ed87d90cb64c7402185dd0f021a5c01f822b06ca1e5c53b8aec8f2f37ec1b2c0a106ca2b3c5368b1486cb02846e382d913c6260c45e88ed06ca1e6421c8b0322de169a1b2c0a106ca2e647078ae08f031f6432d87671e122d9a3b3c7d5004a1f640ec411d8e1204743718f848ea726a439ace0f172d1cce3ed80a08e4722d40e947018c0615da34bc7db0d2e077a35ec60316c11a5e34b80a10fb20cda34bc65b002e3dca115d31d045519ee012867583662e3232dc7d50cb300942e5c1b31d41164e01c8b548aa70cfc555915a821f12c469a400b983a0b84020800b021d02860508b5e8a8b1ea434c932e81cf14ac4fa885b01cd145616f881a811318e404487ec8a1f1b14364868f09010576a0582c681433d6c050815d162d0f6e151805a8507154c88641bf81fe221205ac3d3234502865d587d9169206fc5d480a1175e0a0c05a87b7137a2fbc598862515f506fe5d586b91eb22ec405a83db166102d67ac8bb1016a2e940df913489c702dc40b44b783ee42bc189884f24cd11961ae8cbf082a046480e43dba46a0b841e6828301422ebc05a8ba5143e47c49c787b70c7218dc4de8c8117de3e34508897687771edc4df8d2719c622640f4836f1c7a24bc96140b5816a2d7a158c71d0eaa488c09d82b10fb20d0651890328663173c94543298a0a1424449432580961d6218bc50f15190b56095917a855715bc37787a4841720247748ac883133f1481280ff0649060e16c8f8c82bb05745d541758ade1bbc3ce40b5975602d458b90fd176205761dd89bf001248d20a3c809028e32942b6872f0d06101c3d14147901204940a383750f2a3b2a0a3c56d1591049640487e922ae0dd2081c3db1ba902d60508baf1eb60a0c0818b310f6a271c68c89bd11c232044e28915197a05d45d687310cc62bec0df8b8515ba02d45d48147174e05745ca830923623d4430e818916e61bbc0c18125265e10e479e8baa824b034c092915d1fda49ac237845f28bd060e0c186c710f606bc09b80d310d645720c4c04b08f620740c1c75104d61fba0aecf5b02062cc40df835d028e2e9c72480b517522e1456e8afb01422ebc14187b5138e34644de8c810cc6287c1558aa916e636448ad84210096077407e8cb70c3a298c09a820901ae31b40bb81ae828f02d45d48f5b02062cc40df8add15f602845d782830f6a26f447089c5132224544df8c8b130205d4331913d25a20574155814716e505765c2828301422ebc50f8b95061246c405dc61d02c502d67ad8103166206fc5c28add15f602845d782830f6a26f44708c81138a245465e89bf19c6322c4c0817505d6198c50f86b9016a2e9c0a38b7305562e5418491b11ea2187430d80bb25f6058c4bb918700b502ee14180a1175e287c05d81e10fc227f43458c0c828f06fc5c28add15f602845d78a1f088e0c5c30d859927ee005406b8929125624bc2588d8f04f2391a05ac10316622b7457d80a1175e0a0c3da89bd19020d740ba8bad0dc2446c0ee814716e602d4941414786ba060c74c93c8821b0f849e44103850602845d78ca302ea2eb440481030e862fb45a487ed0c52051c0da810c828f1d5c5d5410382060c740ba8bad10123d6c14180a1175e0bac3318a1f0f6a26fc4e289bd138e338c48a8d1902ba082c56e834106da051c2a2856f16e62bec0258893096a11bc16a8709031217ec0d4867b0cea04d407e85cb1b250b563da89c5197a26fc67187e30a0e05b44bd825d84ee09720a3c0a1175e3d6c14187b5137a)) (q (ReplayFast.packedGroup 6 0xf341a4877a80df028400d80cd00722c645da8b970fa2160c01289a90012250c6c640278366029c04b401b80de006c5b781b3004a029c5ba87d30bfe028200dc06f003a033401c801b0de20c440898d4522e5006e037801b0382033401c80a5004e45ca052c0a50382033401c86f30b1204b20e0c01d259e12ea052c01d06c2498c052830b14e502963758097004f00742f087f2803701bc00d801d019a00fc052827f004a06cc5c481c11182009c99041c180de06cc50b8b83019a00e41e682e113522e1c67589e313c2260c46488ed19c6235c00486192286185c589852b06de0c2c47e8ad918222e3c2dc8dcf06661c2c21587a9134a112c0e086a284ff0074066803920aa15c48b940a5807e006c13f812d014a52740188f410612033401c8e6d007d09fe00d80310612033401c80f910de00947a081b3152639b200dc01d019a00e42ec801b1cae21bc8b9401b803a09fc00d85d9019a00e40968575014a45ca13fc5d9003a0d841ff85410f9a04b601281b30ded01be00e82e500de268c2ef827f250e172c7848575144a15dc90a812d0a8e0fd44a98cf30c02046497c88dd0b6a2f421fac01d242a177c69483f307ea4acc2468533274a313453f8a7b2631180600e85df0aea0094003837f1781151e2e5812d003a48542ef857513463c2451292870aee28ac5e58bbf160218041e3895319e6046497c88dd0a8e39a42dac7d70cba027c2998dc914fe4cd22a3c0cd00720f4400e85df0aea009438585b50a8e269c60589d70c2e465430c89930e962102300c01d13464a1c5e585df0b9615d40128f09144a2efc3858363183215dc06686010b6a278430180a101b61f5c31492ea8a8f1a7421c85468c0300943008576825b00742e589a3250e177c2ba8f09144a50ac0128577019a00e401f82e1079a04b45e58bbf16021c2c1a690810b6a180630182571cd104b60668039007e0f34170801d13464a1c2ef85cb0aea3c24512942b004a04b453a8745284504b60668039007e0f34170801d13464a1c2e585df0aea3c24512942b160a2f0c1078a35119623244c889e31aae04b42378aa08b9700744d192870bbe172c00e8a9d241e033431545cb819a00e42c4c7df014e45ca13fc01d019a09fc2ef801d13463e7c00e8a9d237515ce1be83398ba600741b18a8682ff18a4317896b014101be1728b71003a05fc03785d30aea00942b98b74863718dc508417f819a00e4588817f00df0b945b885d3003a033401c80a7002e3afc01f91fb16222b5c1e6834900dd0b9600e80cd00720c6c1728b75014e005c4038f090bba00fc3e48ad723f62c441e683450012236a172c01d019a0b9413fca9704fd0b9600e89a30bbe0ce41b080cd06c60b922b0c0cd1c6200e219cc01d13da1f2464d88070aed0c6e18d83390b52198c00e85df06c227b4066803913f245cc11b81ad03aa4cd403b89f286733f042c44281803a0d8479b85610dc60a0420887791f0a088c231927f0b4a144419c830f1f6e12541ad4589804a15ce30183eda3b6028218dc03f003a033401c85730bbe0c6c3e987d119360d141e680a1007e033401c82e10b5220b218dc01d134600fc33185892202009406680392856041c18d83ec8b130074066827f807209fc4fc4573807e2bd456b8107069a03341f6803887df03341df43e9819a05fc01c437f8fae0df2123c0cd007200fc1708247109a23541bf43698c020da21bec603014100763188b67014200741afc7d1068f180c01242818dc63f0c9898092846f2884552915a844b15f487e413f8fae1af4050401d803a2d8204bc0cd2801007605381b316b6033401c85dd003a4c7440187c50f920d1404b8aad007e390c140813f1192278c78a862901b6474209fc0cd007200fc1708e811f8a41345ae4097803a029c98e8224803b2da404b801d0141025e04b85dd019a00e461f8127161e3d7c6928b66803b00745ac80970bba033405387df0bda08dc5ae813f0fb908de5798695019a00e431e858324ea2b5483a93e11ed6359401f4097803a029c0668039027208dc5b48b5d141e2d645798b631ed21c2c93a87af15aa012c644863d0b064f8401f835f012e402c1e38a2119e6034c07e86ba812f033401c85830ede18f404b898f08e60404082899f0f8e0d1c42282e7240d08de5b4801d0bba0d143e586f90272033401c80a716ba283c5ac8af316c61c2c93a911315aa402c5108095084208dc1e38cf301fa004c91381a306fa02842c189ef0ede250c67187e3232a0e26306838886fb388c89f85fc846f033401c80a70e161ebc2ee83470fde278c4f289831c6616743bb8439046e1a921a3c0cd00721ec41f7874b0fae02844c7858321de267c4f182e70d1a249a00ec0a70fbe1f3c00e8345068d00763e780a70fbe00741a3c9f90b1100766a980cd00720d7c01f801d16ba2b540798b671192278c3c482578fae028200ed2150f9e029c3ef801d0b1104fe09f85d70272354c7af928b00ee421412b8d250dc652c212bc5d71ebe4a2c0fc853f06be335c4db8bff04ae076c33f821d035504fe05385d7263a200c09f8281007e211c5874281a47a4c7418e94b08457012c8bf41df868e0b6454f90250d6e081c54c40cd8ece1f6c06680a707d21a5c0ef87d9007e02842b98b9b1602160c1158e6903323a0c5df422b819a077c2b9837d014e) (q (ReplayFast.packedGroup 6 0xd8c0668113210e28cc469890f096610e40d9811513c64d7499193ed078e03bc19e86b503ee2a9208ac01b0102044c843801d0022005c78485a9135211ec08a41b3803602fc053804b08f6007400880171e1216a404089a90226421c51988d3121e12cc21c85a48273005c008801d0ff604b61d9903a82271ae400e8011002e3c2404090130b52006c4d4812c8133006c35c8081003a004400b8f0906c630644d481130132404c096ca3f0fd9026600d8113003a004400b8f09013200941b18c1913521ae40409087025a278c1bf9322825b006c089847b003a004400b8f0906c630644d48081022b23b47e88c010701044e00e8011002e3c2404c802506c630644d480a7003602fc025808101f3033401c8b9f14362e5c3a285550fda0c544f189e513ce244c71989710a9230cc43b40bf82261ae43e980bf01f20282089c08100361ae4573801d0022005c7848adf004a421c56d811306f9029e0538acc8227020400b8011067250aa07cc08115ce41d400d40a78036007400880171e122bf40408b050aaa27fc05387a90d7203e43a287ed1c9e278c4f289e71bc63f4471989710d8a02fc3be940b004a0a5c43b40a7814e1ae4040801d0022005c78483630036128c05f802515f2306437c857315f902fe040801d0022005c78483630036033401c87d10ff606ec05f8cdd057e00fc5cf8b97079a15549d340f98c52007400880171e120d8c06689a91832036c21940a7803a004400b8f090b5226a4040801d0022005c784801b1c5a029c5dc40bf803a004400b8f091589029e040801b210e2c12040c01d0022005c784801b019a00e429a8081079a02fc053811301f22be45fe8afc822702fc05380170036033401c8081079a007400885351e122b7c5fe8ada81f3020405f820f014e006c008801d1a8a005c066853500720f34185834d12962a4466340bf8102005c00e8011061614d478480cd00722b8c5808bb517360d34a1640a7802e006c066803901020f3400e80110a6a3c240538af9159a2bf423d81071be5029e3d480170036033401c8081079a007400885351e12029c56f8adb08f6386c6a540a78f5a005c066803901020f3400e80110a6a3c244d487fd1469020604080f9004a00740088d45002e1f5c3364081803a004400b8f0901f214d405080810b063a42040c01d002e004418580a11e1203e40128081014b180c5da4081803a005c00885351e1203e474880a1003a004400b8f0901f2009429a89a906c60c2c00d8d4503a223b44f18081007e08dc0d682030a46025e3018bb28103007400b80110a6a3c244d480cd1e2200e200bc017003a00441b180810366009407c90ac8103005c008808101f20c2c1b840818036128c00b846d171e004400e80cd012e00943e981bb158a0afc04089e51c66070a04bc01721f61c0a00bc01d0022033401c80a71d7e06cc5c18ad915ee005c01f8da505c230441a6832d119a25244f78031a1f6028200bc0a703662bdc008801d15b23afc4038363019a00e400b830b236e2e3c5c492451ef61c2c1e3851b0f5e43ec5c180a11dee263ca12810507320e5c43687c6802f005c00880a70366007475f8b831d3a30141b1801b00622e2c2a980a10abe23b44f180cb0dda497c5c740178022007475f8363155602fa008c0cd012e029c00b81b326420294008801b0946007418f801701f200940d980110dce2b6400d8af700962c4c1a980cd0072002444e8b89268e090410189991719029600b80f9004a06cc1f48b1280531d4c56f40178022033401c8017263a45ca00bc3ef003a005c1a29261012d009e4f4841c802f033408980cd002e18ac57640178036128c052801d019a00e401380170fa61f4414c83ff01422edc01f91fb0aaa2c7c0148b9d105a2b941e490a70096251c23489152259005e01380cd0072009452f9401014a2c5400e80cd0072005c01f8acf079a041c16b4027804e03343158b1a814b009c00d84a3003a00442e98e590272025a013c01d0ac2006c2518011003a0c7c3718cd1236e0d14125803f019a47ec0498203004e02940968f41022904b600d84a3002200743718cd1236e0d14125803f019a024c1018e97007104560668039118e232400489e3004a03e43e880431bb9029658a80a9152a2b3c5418dce804f007400886e30496006c2518cd10126080c01f91b7068a033401c87d30fae009474b88c700122c7a008c0cd0072009c01880a500223b148b94011814a00744028011022a1f12008c011022b009c01880cd022700e42ee91728023009c01887d30036128c2d0859d002232543eb873f0e81029601380970062006c251801d022a1be46664027804e198c04b406f9f760092013c06f012e009c08980a51715044e2eb8027014a044c066876b2641044e0138ad9019a00e40538b13001222741ca82db003a201c050801b171e18d45498b8915ee35cc9a3804b06a618fc45c82411cce00fc47b82092212230c39140a5803a006c2518017296101be0378113014a2c7a089cbb700df009c050801b09460074066803900de029458a8b13163a2a5431e8017159e00fc1e693e11509029605380270142006c251801d019a00e40048943014a160c31e81131716005c7e341138142009c05280cd0072029c004894303a2006a052c0cd0072029c00488c7003a2e0c00b8adb007e) (ReplayFast.packedGroup 6 0x389a0a6c14d069110d621a8e3a8aeb26bc36c4573a1a613a408c83888a63117c22a926b1f7e104221bc4371551112e08f86210dc215c422586e10d5e40cc08f8531270252a48694531813e1d6c4d786d688970e9481986e107b2284c22581d7071a054c0a78c13288a01e4a3d853109e915c622d86ae8ac34df48d244598ad6411221bce9908b2451c27290d90612188421b85c122b5157e60e87c68a930f8c1118281067513b627684bb0031151e1a980cc87ff0ffc5754541974606c47f08b928a6b042440b44af8eee14143be42cb895e0b2a001c2dd00050c9e3d583268a671eac7a6452388f6292219ac57d1aed08c619a823089ff17b433044f98bda1f7227bc5ed0cb9007e2f6801e804317b401044f38bda13da278c5ed09e505462f684f88143054405044eb89d602820a6c14d0141139627280a089db195c05044e18c9e0282269c64d0141130e32580a089771954050448d89c20282236c023092e434a0a2c00f0289000e0018978877b1e341de41838696060a234c3d309d9112e0118be68867160449f4431a10a15e21ffceb703610fe66aa81b087eb514c0d840eb8bb603aa1f7c3591add0fa601589dc800300044cf43cb805e27d20f6c02d03d90f2637484d287130d7497b43818eb64efa1bec5db26210dc6412824086d7344c120436798ea09021b2c4311b4506f60de8236832f065c8934363a89a092a1b0c7d916810d7e3d989c1137e26f44e386190c2e338c6408971204e25d46368822869317f405043478f421e7416681b2867309e44cd433386760d748b9401180222312041c01101050cb6008897c80a70044029431f80222f7218ac01129190c46008901486170044825430980221e1a182c0111d550b9600883f885af004492a42c180224d0a11dc01104750a660088fa4850300441b5427f80222032125c011160d091e0088bba8483004451b423780222daa0f9c0110bc9076e00883668387004459e41c180222f5a0ddc011101506ce008880e836300445ed417f80222dfa09cc0110bd104760088ba0822b00442f34113802217aa077c0111721036e0088b22819b004457440b380221bf2053c0111799028e0088bc48133004437f408180221bea037c3df0581010e08c8d08807f1f642c9403986ca2c92014c5670cfa455c26140258ad2133a00ec7210f39006e0088bd2802f004440683048023006c01f801d002e010c0508011019a029c0518f0900720f343f889e311da036c014401b8086028404c87d1004a180c0598017002201bc053900b003a0d8c784801b09460a0451080950842010c050808114462ee456f8b9717661d2c3a6811311da03bc4f7868d133d044e040801d0022005c7848bb901321f44012806f0036128c06680a705022ecc38580b30e962e5c5118043014200e44ea89e3230e1f8c1c490ee81df01bc00b8011019a029c805801d1e122e5c02180a10b06006c56f80b301022ee43a6874b09460a04511836314420254210803911da249c4f782e7133d02ce00b801100de0334053900b003a0d8c04c8f090036128c1408a21012a108404087d1004a010c050803901b6288c5dc8adf172e2bf45d985830166324c385876f020204144f187af0f8e260c4cf88451de5036e02180a106be026606d8099008602841a38011002e020400e8f0906c63eca06dc0990086028400e87fb068d02660088017003a3c245db40438022005c00e8f09217a1f5c021808117a1010e00e87d3004a005c00d84a3002201bc05380811e12026406d87d72926010c08e82811da22e6206dc0990036155400880cd00de020400e80a306c600e401f8f1113ca1f5c0218bc10dc62824869846f1a7502663eb87d3004a1c2c00d80a70102010c7688b9c80df01bc06d80a080df02640378099003a004400b8f090149036e04c908a814f020400e8011002e0d8c00d84a31832029c06d83390df1036e04c80a7003a004400b8f09176a174c2ba837d0049029e00e8011002e174c1b185751832028c040801b0946033401c8cd9036200fc73585b1079a3c4407a86cd092e1b444f0809511ae091c0ed81f300f208bc05387dd017f454c38340a7802e00442e9801d06c633640668081036239ac07a85b1092e025460c86d1007200fc1e680a31e22278446b824703b607cc03c822f2789028e0408017003a00441b180a3014e174c60c85750c5e05fc05087d70e6e0f2a051c0170c52029c61180fd019a00e4008801d1e1202645da80a30102174c0d8803f15fa2b7c1a68fc51192278c4658e331cd648dc0be83cd05c22ee45d98575004a1c2c2d48a230f5e420467191870a3e13fc306860f1511029e00e8011002e3c244d440a3803a004400b8f0906c633644d440998102007400880171e12006c25180cd00721ae405380990df204e405f8629135205fc46e80db0ba62ee480984f1014616844f180f5201e1fbc01f83c70822254c3ee807708c61c948e686ce817f020400d84a30d72026437c8139004a005c00880bf0672028400e8f0901de03e63018bb881df005c040801b0946029c35c80990df2004405f8339014204e400e8f09004a1d143f689e30c0613c205fc0810036128c05386b901321be409c801d0022005c78480ef004a02fc02580f881df007400880171e1216a4040801b0946029c35c80990df226a423d80bf0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f045bd92bf1c3916b68f886290ef513163178b331696404c5f644b39736160c642434f908a1a720c0cb3b260647c45a94133937a32043ea84c51e3d030e7e9836280ab04cc3e887d500aa1f4406185ac8283060442491d881930b842be814101fe035c06440c382661f543e8805501850736151881081871f4487e80c31f7a51fc09986f30fa2178c2d490fd0faa1a543d989bd19023c7c320864316a2473c3658b0316720d3c3d989bd17de32044e28915137e1ae41708e970b2a34b45bd8fb5039a012c237885520ca12ca379c1330faa1f443a080558dea3e0440083b304020d740fc82ad036e0152099c7d1026501c65678aed00e22c42099c13301863ac47c08d0704025084746937d1e7504ce09985ad8f6626f464087d5278e3242099c7d502661ecc4de8c8117de4f3478f862916a22ce41e68fc517da0b8407e87431a221bda1e0c7b9297226fa145c28b0d3d0b4618e863d238a43bc4ba812700b509265cf863d171e0f0491d8fe104920a9c294818d05a904ce3e881331d610a3e589857b16290a2e384869b1b9a1fa213ec57d1dd504263db89bd1902473c5f7906b079a47c45f68fc514b2192c08485ad0de505de5898b150c7a00ea099c0c31f0220041d987411a0e08041ae82ad036e4df416840c39f02030c400812d1b7104be02583ef026606bc0808176818709f47c087d11002030c6c385cf051e1e0409784d70a9e3294564873b07e63a341458417110e0d142e38d010f7104be2e7859d025e10c433e86511a1632d23c0c5cf1b0e3e04a10820101ea08bca48428f8b9e14fc6c38f810fa20a241f9801904464d5414784d70be62b247468886851f3e0414483f30b9e14fc00c822326aa361c400812f110e0d0a061cdb904fa43f47c087d12842080438481dd051e030c3c08e6917a235a45cc8b7720ea2efa3c0cf8106ba080404c8f6084fb3e0440087410b9e16743c08d5908c604bc13e8ac88f031d046c387d50fa21e04421878910861c1431493c10f711c1614485cf1ca61c123c0c7410faa1f4479987810f132d443c3d1b90f751e062e78f81284208bc2ce832108ce125ca57412d825a3e023a0d0fd0fa21f547998b5116721cbc5ce454587d2151418146118eaa488a268c6890f6e26f464089bf184a4b2c7da88710f8d108e6408bef0e810b9e8358a58824732044ba88e1191615ec8e2909122e2253c30887c700b60ba417384e31396108c26881230cd5131626290fc864723c4191477b937a2fbc7e280fd065900be017802b005a4624501437186e2280a3bcccfb14351dbe5ce863d266d1d9e27285188ecb1d0c0ba8b7a8ea741ac3a0cf8d12ed1cbe31e91f08e072d3c0938b1c8bc7175437287028a07140c2f143c187822e7a391c4c30b891c0638087230ec206aa391c70119923442380c49122ce1c02381c491205d1be65a98a33167650ec170906b11e2253a257c4af0df111263e386c7096202b42249132818b226c3e380c5123a3c820e5c1cb042d1c060d58bea8dff110454c46fd9302322c4a7936718590bfe28a82fe89c723842bd90e9209e51c488f84e28df7138400c46f98bc61df2085c6470216092237bc09919bd1bce4228fb48de3035407f81308ddb2e7471b8b7a8a2b0b7428a44f78be6394c24881191b8213dc08b92151fad1bae4328d5f1b8d1b9e37190ef1a2e2e6a371d0ef173d1b6663386a48da3324c3f6862f172d10c6289843085ef330c8778b9682bf0dd439780f502be0bdc18c46cd85c602542cd85c119dd1aee27280948d6f06448df41ad844206b219cc7df003628bc38488010faa2b243f48b5109f60e3c57286b70672349c4df8dd316050ce672e8d9706711ade3848ac900362b943ea8b5105b620043f4838f09f643f43d988ad110632844de80d301be118c64088e11b0e2f048e78b9d0e1e162c4d946a38c5e314a34bcae5257e0d5c655467f813a2ae233dccc321f9114e22994608ceb18b44ac401f87460e3400f87328cdb1b9424890d28cc30454343465d836e0ff492145f184ae006a10ac3d30ea208542f8465b8012484a32cc60904ad195e75986570d1e206a32bceb30d8a1b0c10a8a008cab3bec3f687190fdd193e2c982c78fb2006a043c8b312c20b1c043864d81161922325c74d0f8118fe77d8ee30fda1d2c41046358c7a1cca0aec55502ba431a318cc811ea239443e341ed8d3a1a94346827703d918ae30485b08c0315f412b45fd82160424029454b8a961d2c70389cc8bdb1d3416345eb8fb22c322f4c5550ee61ecc62a874d137e186430b8ce3134209cc3f145e78c66380a2f2c11d06ae2b6a128c0951ebe42bc128928a8bc3206c49645dfa4ca4eb419e42598dbe4ad46e09167009d08763a385cf1b0e14fc86c85c5244a12742b3867e8163130c32881ab0ca61d1c2e78d870b3a436468593d9043a13e405881f704b117763708c1328f648246389381092a49e22ecc0191826459a2ebd0cf132916fe37083c28b6b20243418305080e389a200c80903560f7c56487e90ada10042e985bf0676100c40c45659d322b22200c56d10120cf41a184010806174c2da8682806b00d42b281d28ba70b3415c87a28b971b8488845b58ada34843d193250dc21da215ac2cd056a1e8a067c021019d090e025834d048516c62b384d30d0516260ed841882a7054c0d345798ade) (ReplayFast.packedGroup 6 0x241402784850842045a01ac03501de04bc00d4147874e19ea097c0550cb206c201ac035108604bc0a38ad917062cb408387b7137a23844f78256828f01540a480351086052c5138147178d052e0a48035025e196402a8b3f00aa2bac07182d900aa1f0c5844149806a04bc4218a0316362c4c58a828f16161edc08589bd02ee095a097cb1f171a03240cc88431dda0dc41cd839d0c360dbc097814795c22e6459a857b020e052a097cae500f71edc4df8d271916038c4fb88570b3214cc03d40358cc600d411b8b5b16ce2c3c7a587b7137e46ac0048281025e1d543748f251332482424582211e5a011419e83e51681032602a8bd4806b015440480350362028c06d80ef019a0474071857b0496006c1a9843b0eaa05fc0aa8f250dd215bc1f9848b133248243ce82211e5a1c840228149036a069c30484e0806b0154331876b01921d54061814727e21ecc4df89c5138e26046718d27197a34644fd815f025e2e2457b8ad9268e2dbc44c9057009600d2097c05501864fc43d989c71a3227ec4de88e1190226fc6938c8b0c3a065c57f8ae117322ddc0718cf50af647146dd843d025d065e02a93f10c3a030c3d989c71a3227ec4de88e11902271465e89bf19c6322c3bd82af1132186c55381e906de47141bb92fb0d8d057e02a87b3138a24549f880c316362c4c5678b1516222bb4038861b00961874223846f08e610cc36f88bb1e0d051e061875510121ba42b781551e4a266490487a50f3a0fcc245820304423cb415f8721029201140da81a709c204cc0af86091712051c57b415f80aa2f1c584814783d24a143da413380aa25945924125937e260464586f281932c7c5c6805501862f545e08b03257e066477387ab0f8501ee5f0861d05ba0b7c1e540558c0a3e0403d813300aa1ca4a10407b9f0204cc02a87d1019201ec33840c980aa170c3e886710fa2006c3ea87d116a21f445818f810266200402a87d5019247ec42187290aca43f43e887e915920e3c0578125163e2e3495f8b3917920c046658624824b04cc7c080550e522b242b688010fd21b849dd87a70356101c10540c980aa04cc7c087290aca43f43e888010fd22b2405784010416100c0da81970b7e0cec0a382b91b921ad421c8b8d163e089434b40af8ada04542da8819036a101c99284fe80ab1f4400d813305161f4402a80c9015e2f02064cf81076625141da815e815f04cc14587d100aa0a5c0578f3316061f443ea8b5102660a2c7c090fd0fa25084a3f81330516015414b80af06ea056c38487d121fa1ed44df89bd1302447c10083c1129e07fc5c68ae516721a2c5bd8607019222ec82e40af9f020ecc057873107be06ac09242978fa233c4978829685332c9c56983eb168d0a5e3e887d516a20154099828b1f022004a108375036e0c7c314815b0e121ed44df8981137a43f413e87d1223e08041e08b9d0e8202bc1ae83bd193908067c087ab05c20ba434f869d03ba079c1e5820116590a2e14c87d117821db4099805501861f443ea8f950516361c2e782b301a616748fd843916063e043e881e9060622fc605833920550a2e7ca876d0fa22c0c7c08133018620040f482970f521eb41458ca6852f0154061829685673e0440085cf076e0dd43f381b71afa1a1c0d5879505650a5e3ea87d116a207a487e8f8102661dac3e882db0f120dd40db80c70f6a26fc4e289bd15ca2dec6938cbd11c23cc49419019052e2e742c590b10cbd1e260f48f8110021fa41c78a18876f3e042e7859d1b0e0ed440087e915920edc26b8819196632d420181970ca229ac685476d8fa21db400d428b9302349c14586a08f03040c00c81b508311db658180c30faa2f045c68b1f16a22b940f482db0f7230546f641338fa2006c3b681328ef72acc0f492168edb18147c092d721fa0d743b68fde815f3e041ae820107661ffc9aa8417059e02ba3b6cf8107661ffc79b876c8e832ce43a08ae48deb1bd459a4741879a38a220ec1b507c2107233dc103083519c602a801a8c0b015414c452f9cd219c2232c45b014104ce3e881330f6502b658c8127169501567de90fd015a01547ef412d86ae3952056c605015a01547c084650766341c100835d025a3cdc0fb87e51f0a104404a82e30bce456c05991630a5e489c78d835a8bcf047c09c872d09be138e1f985de88cb43f43e880ad08ca030c271811f194602aa271c0c308ca18bc3e88605063a1edc4de8c810cf63f2458f897516f6049c02d8c6d138111963e8874083ab3d44271883e815b3ef43e88bc10fa2015405685e71f0201543028db904021f443ea80ad12422d4423281d5066502b602a86051f0236e410081dd0fa21f545a88d0701a60d741d9877b0f6628bc5db8ae5173a2c0c4df89bd0c66298c4c08c8125da2dec7e489751dc20f1c41f86c724ca0ccc19e80ad24fe08840658e6106b613ac229477b8c0a36e47c0835d08ca088475a804326aa0cfc04c92f9078e353495a44658c0a01546dc8f81076608040fe828708ca0f1c3e887b3176e26f4640867a8bcf2edc5e485e717391d0602a8bb68deb4b8c8f846058fa21f5402a8bb71abe1bd2213c74115d902b647086050b0643b4056911f02020004213834e807715ec6408ee300751d0684e8cf916391cee2c5805a8e6b2ccc39a8ade8def2ccc5a5900f17691bd689d8f1e8de7)) (q (ReplayFast.packedGroup 6 0x1f63da89bd19023bec4df8ce30fc62714719810b1ea201c4363827312524ce2031c055164a2c6c0008b210e161ed44df8ce3130216444de803580aa23846408a03164a2c7c3808b151ea2471416185ea8003000401a80ef00aa06c43098246800301540af803500c6015401a8229006a0144000803b8f6e26fc6938ce3113200ec4c0802f018100ee3d5803a800300d400087b7137e05240284001800201f414f8b1280fb00d40008063853e0142000c00100aa2e4c0928b128003015401a8229006a014425180010ed61edc4df8ce31a4e018c44c807d280e00ec060c1e70f6d01f63db89bf0f561eb4105406380aa1edc4e38971137a32044e28991137e349c4c08a3b179e2ef434492cb011e018c268894f249a18e46368857229218541b7406380aa2ef43db89bd190230943d682d900c616a40e58aea801b03240bb8ca68003015401a80510f6e26fc6718d270182000444c803b001a3c049ca403b8d1a0372006c05524a23902000c055018200d43db89bf1a4e501c35c8051094601f402a8bbd0f6e26f44708c81137e4c1c9b88ba3211215044ba84a5129e00ec7a891c5085a000400640dd8d16186c2a240c1806a01443b580631e0201543d687ab0f6e26fc1058bd480c701543db89bf19161de416c87ad0f56271c4b889bd04164c1c5de8ba325da3d44091405180aa4464592403580c6028c01a80a70d1203bc06d805102fe0c4406080dd05f215f42f840dd80aa029c34481b10482198c3b580dd0b0215fc072813703c6206c30e81eb0c3614aa09bd0091859039607180cc81bb1a2437e861d11ee262c8f08911131a186c4bf871701ba2f7c61681e3032d030634480ef01821eb417682ef192d030634480ef0f5a1bf44c68bdf12221dac060843b0495030602a82df05ba03bc0d882410cc6039417a82f3205a186c4ea8899032d0146031805100a7036c066835304950146031803501de029c06d80a300a6030402a80db03620a2c02a81b101b6187411b880900a215f42618ed680a301542518689036209044a788f710d226344f0897f1172430c04792ef096220d43e38c6d019a038c6f6813703d20142145c717073607ac55d40c181b60b6c327405380aa04742bd80a70d1206c4120847f0416250c4c689e1238a023c3638053061623dc4ea897f11321874977836e80a715ec344824105b20b7416f889b00a616dc0608441139607a44c28cf4841726046458ce32596253c44c861d05be0f2c4ae8598832f019c1b789311026156c21f8475095904be32392ed031a3a1a031c063025e2c4a0a1c4a5011e338c44c8e010012253431e860f21de0dbc5268143102610a4901412f80aa04ba0c5c39d2009018e0cb806300aa2f1c0c587b284031ccc5a6418b937e00245a6807b8c121cca031c76b0cc600d40cb807b0316018c3d98689137e26040028201053e4b2a031ca2b16f2111c3d98063137e1ea4346868b19c651c430d889907d1062e02a86630ed628ec5c08c5d179e1a24031c7b3221626fc4e281e903c6260437e89150f5a298442b8063106624a486a816d031601320f3c9bf2596080203dc4a3032e00d433181e70416210c251807b00aa28ec5758bcf167e038c344927105b226fc4e38be1202e260469392cb21ae34642bf90a110ae07a40f5881b106601440b292c70a55082e10580c300f71ed44df8981000a01ea105c0550ed6082c57542258baa15bc76b86870cee06aa105c055179e0d5c3dc89bd190227144c88689063a16a425190c3019218040e5c05506ae1ee44e28991137e4b2c6938c8b13021a240718a3b17c24b1c2cc82df0882145440b89971122241ca508d57054a072c7738dd704f61c6a0f3c1e70c3a1ecc4df89c5137a2604671899119022384002889900f60d5c2f28ae30af611fc8e28a4c80f71ecc4df8ce31132187496582010d12186c03d8ae284031ecc4df8ce31132260430e92ef06de215c7da82df07964dcc72341e780aa28ec5759371179e2e8c1ab80e30d121ee45f089bf138a26f44e382dd05be322c4c888e11a324fa46e291b1088213f428a881710fe20d402891df026d069e89592ec832f015461b8b2482ef00245a8415f825e2c4a0a4c0551a4e26045e38b8118ba4b2c02a8b092532129c8158c2d2246299c285827b07d101c63db89bd11c232048e28162809f130c2e34035806a013c07780cd00e20154780817f01b6028c0d887d90496164c1a9829d05b60e543d48de080e3006c027c055009e210c03881491726049609287b682971f645a64149806a0524038804f1086196402a8f0115d6038c3dd89bf19160cd412b4149809e00d442180c903321edc4df8981191618242618beb0de501c602a804f108600d4331876b164a2c6c58987b7138a245458f87551e02186c5888447159e280c2d486b915da01c4449801508de1474494892b0dbe24141018485250615fc0f393f7096103de2618bea809f015401a804f01ee04be56c8b931c3204964df80091f3903de3fc812501861ee44df87d900aa03dc5a68009178d03de4c080f70012360c5788ad31686485c14e40f780aa2bac5c080f7161104963fc80c915ca06640928e1880f701ec1b7404f80aa00d43fc85a90d72198c3b58b2516362c4c5678b11088e1ecc4e289150c362c7c3aa8aed00e2224c00a846f0a3a24a436f91671b82) (ReplayFast.packedGroup 6 0x400780b916c6015457f8bc3178e289c3da89bf138a26f44e386030c1a183c6718cbd190234645d987e301ba0e6c5bb85bb096222dc43e936f15c2012c1f782fb03a502e602a8bc703322bfc137814a801f00e4000800f02b21ae42c787b5137e0024a2480038c1e1ed44df89811ee2183467188990a5623f42dd88b7112e0dbc25889bd17de32044e28cbd129a349c0f491e300064bec3d4892f269e20a43e380b90c821494629415980aa003c01c8b0925320fd43da86d90f562f54346868b137e1f0c55b850700aa1ed44de8c81137e235c584815900aa0e445ab415980aa05a451d85bb06de22bc4728813074202e40ac83870fde0a84126400f807200042c7800f038a1ae43da89bf1302349c017818315e5071602a800f16d9065e02a929481d3015451d81c5032d003e01c86b90002163c3da800f137e2604693802f01d2066400489d303071c5c3da89bf0c1e1c542dd88b70a5623f444b89bd1902271465e8d27130207a400187e1143903a602a8b3f0f6a26f46408bef269e060c35c8bd512ee1f64914400f863a00e435c80010b1e1ed44df89c5137a26046938cbd190200bc074860f03321c5c38a80090b7614ac44b88b711fa274c001c1e925f60b2411e821b001e000c3468f310899072e02a80df15d503a602a929917b21ed44df89811a4e00bc0748055038a142c2c7866301ba2e048918627032e255c13d82fe838b05ac0b68306832f19d4313408b8e161ed44df8ce30fc605b4650860d011618343da89bd19023bec5f789c51c6626fc4a6870b04ee09cc6e187770f521eac345906b010e1b2c48e884509ba1364964832b065e1fac7bf415f8a520b520a3c1b7028d022e3da89bd17de32044df8981096225ec44882e1079a3a5c7c681c5043100e60458b0b163600042c7803900aa2c9457687b5137e338c38587e302da280c0a489bd19023bec5f789c51c66235c4c0815f0cc6185c7e48ee322e61b2c4bd88fd04ee3af474a415f82da1c2c09b87ab0d1a41ac043805d115220ac4aa861f00ca09341cf83cd007a3f1201cc039230103b61e6875280732c3c02a8b2115da1ed44e28cbd137e338c4de808b1616280c59286b90002163c07687e30c0600e4306860f01ba2c44029815f04ee09cc7988ace82bf057c4bd40ed80aa2c6c3da808b164a00040cc87170e2a03b20afc0630b2903b602a8b21137a2bb45858a03164a1ae42c787e10072180c30780dd0a562c4442d805300c603b42ca87d926c5018e02580628117022c0008b1b15da2c7c02a858f164a280c12b81498e161ed44df8ce30fc605b465089090c0618344bd87b5138a32f471989bf130209dc16286a50efe09142558c4281cb19bc908408b961e0154592918300aa2bb43da89c5122a32f44df8ce3130226f45908b1b14062c94000858f0cc6022c3f1816d01ba2c440728137159e05243528f31088a09cc41c414982da09dc34c8a5d206904de0b6869f258e09dc41c40e580aa2c440b686630f6a271465e8a03164a1834567804b04ba018a06ec6e90bb64f7c90a8c1307923a7c05bc2cd0031022e02a8b2110122bb459286b900021c240cc8755006a2c44045805304ad022e5888b150b9e0a2429f85d9159e0064237804b0e564eea031c9c71a3226f464084b10a5621f442d936f0eb1014e4708c810b0643bc64991c521620a9c16a40358ade1ba43ce4001800200d40294001806a028c077800100c60702043c7c70c9624dc851406380aa06c406d870b0c121ccc072831480a3431c287403580a22c4c01a835515ed00d602a805117262c4c01a8b870f6a180c4df80090e6635ea028c03500a201541144051806a014414f803500c6014201ac055006a057a026c7c309b200ee05c86430be900d602a8663000200d405b80870076289c5e38b7717862efc3d981571c0618744df89c5137a271c6718009122a26446408d19204e186c3f7852b00ce16ec31684b1032220dc4b388ef11024dbc04583d70f1e1c644d68657096a11e4026834b0de1022e3f7819101160a8c364847b0c12192201dc0b7006a000414f803a810f015400080b7006a198c25180dd0f6a00ec4df89c5137a289c5e38bc3177e338c71989911902002430e90270c36055c68b84b10fda0644474812307ae1e3c38c89ad0c621b243be885f041e021a091c08b21e612ba06ec29f006900ee01d80550f6a26fc4c08005137a32044e289911a4e40a45ec8bcf00be1fbca3287ed0d12486c04781910a4e1124191904900b502de02a8663000203745e380b7006a2ddc30e8bc30f6626f464089bf19c6409c513861b096221f49b789c71a32048a092c2570331048e57f87f715c1037601a829f016e00d43da89bf0076052205bc03500020a7c05b805517862f1c51384a30cc61edc4df8ce30c3a409c57f80c11732182407b40c18f6e271471989bd0af63d442818fa700e102de01a80638076015400083e6806b0154000920f164a280c58d8b210e1600d458887b3088e26fc4de861b0c3a26046458ce311ae23846c78e1d20ba1f8c346868b04ee07b4258836f12f622ec45387af047202e405b824d162a413c7f6878f12b500d60008b2100c6210c02a8b250f6618244df89bd01ee338c147803480c701542518b1b164a0004590870b1406198c3da86090c3618744df89810b22018c58580f7162a))) (q (q (ReplayFast.packedGroup 6 0xdec45787f1049e063408785a9040207ac57886030b1a1f6410b81991cfa44cc215905f090107ae3d687c303d64e7a100c0030f6a003c4df8981000a1a24671815b001238044de8c81138a2644861808f03da18640e38639138e25c44a78603000a1dac399852b0a2a47e4891855915a5043e4e389710ed619ac301810f1d0e21d20f6c7b5137e002425e41eb83d217e44928e3d084a204a0f3c0031632078c00787b5137e260400280390c322c6434487b5137e2604671815b137a32044e28991038e3b843c141e38072003c0018b1d176a1ed44df80090b922d3a0c1c0b91379056e38b87e304ee1a7a0a1c7b5137a32044e28991137e02f6307803b99c6461c34490c31c02293441e8036800701540078039007602f43da89bf000600243ec941e8007003c3da89bf0002000c004836080071ed44df8ce31132260400286630b1e202400181430d1238040c180d901020564384872118561f8c0ad883903c60bc40f6852a8307173c3ae415990121d5c3ce879f0ace02da0a1c7b5137e00243ec8b4e80071ed44df89c5137a32044c0800500061a244c890c3001205644df8981000a26f44708c81138a264412b86890b06253c16f814280071dac2c78b0104ae060c00140bd807602f42f541cb8e7643ba05ec0550072003c58e87b5137a2bb44df8981227a2fbc700920f0076189458580bd161e00042e7853f0eae2bb45018663001e163c40480d901022c4465c8acf00c6056c39080e9a8ce01e206cc809044902f602a8039001e2c749f2920f00022c545878aed0f6a26f44e289911902430c0478915137e26043b58663017a249421c80d9162211ec097881d159d03664048aed1406176c56792151f5211bc46986291fed02f63da89bd138a264464090c3011e26fc4c0913d11c224543b5866303c202f4588847b1cfa04bc1198500817b20244c8808f1c02338c50180bd129e2b3c8d8804d149a1a6c1cc87e2817b16142c388171fee20fc658404d8f5a0ba48e2889b02561f1c76d8923102e136c217403b8072003c58f81990a5d00e602a800f179e1a245848b250f6a0fd44df89c5137a260469389911902023c86180c900722f6406c90291a2e33e4629819100b500e602a8bcf16124a644928509164a1dac5ab8055147600e480c899a80730e4c485400f8076003c3b58039024e080405e804d0072003c10c87b5137e338c81389810ed6049c01d80010b1e1c2c0e58f710fc60e2c1ce852b096223f407481e70bd21dcc1dd864b0c720d7a074c7b5137e26040e580010b1e128c74a87d923f102f602a804d0072003c10c87b5137e338c81389810ed600042c79365176e398c30c86170a5623f45e087b5137a32047e489bf19c6186481389c712e2271465e8981160607a497d8e951366155431c9062809b086401d800f0072198c12b80550f6a26fc671902713021dac000858f26ca4ddc731838b0a0e2a3a01dc00f007200042c7803b04321ed4650860d137e2604671860f204e025c3858f710c0602f41b7804d15f902f630180e8811319543be403b8432003c3b580890072000404c803b001e1dac04480990432183401c87b5137e338c813860f137a2fbc6408ca10002289c57f8bc106de07ac5cc82890b9e3f7405e8b350a7611a483586c683d732042c1863d12ea07aa01dc7b5137e338c813860f001226f44708bef1902271471989811942198c2c7870b01d23dc430684b106de22cc01d820b009a0b2c57c87770512173c7ee864b017a4d3c577404d92361ed44df89811ee226f464089c5197a25340f491e325f6448c3d487ab125e0134363420b8c7a43a4105403b8f6a26fc30789811ee20dbc48d89bd1902271465e894d16061e640f491e3087e4bec3d487ab125e13644d9803b0f85086e5f78c81079a270c3f8421980aa003c3b583e6817b14fc72d80bc8417160c31e8c9321de129435b897513de192c29a805a83db23644a740898946198c007876b007200042c78127011203a46e58b4c81d31ed44df8ce3204e183c4e28e33130232843858f710c1a16ec258852b116e24ac47e85571d2a428c3bf81e90bd9022602a8bc7001e1ed44df898100722c2494c8d270002176c2c7808907ea40ac3d5843923261f0a044c6630e1a1c3c074402f80122d02007c02f16c600bc000800f00721ae42c7820b024a1ed40f689bf138a26f44e38eed0c2e18644c08d27197a32044b8839b1ee22bcc1b781e925f6478c4ce892f011238f4411420b80aa00bc007820b22e63c5a105c663007200042c791ab024a07b63da89bf1302338c7b888990fc62bcc82b838a82cb1ccc5a9402f801e00e4017816483d7238464091c506ee26b20b2c05515fe2f1c1378200805f00bc8b9800f0072059400087b7137e049469381eb0db235a421c87ab0a9907ae39991f883cf4ee474a41cb8c2e415c57e4165801e024602a9154805f003c01c802f001e38aa017c0010b1e037404881250f6a26fc67188991302349c017866307da3bb41c5844504ae1e62048c0550f6a26fc4c08d27005e271c68c89c5197a037458492991702448c0b28aeb07fe3cc471e81cb012240ac55b881b088a09cc29541cb9e6209d4194899a82cb01540e58aeb1bae012c0b241c596b2014c5ae416981722e7a0acc7d9168d02e64708c810b0618f46498377238a25d416a400f8072) (ReplayFast.packedGroup 6 0x1b22017c00d05e608f401f80471f322c740a08b15043a00bc58841419f3208f40a0805512c905067cc803f047a0c540a38964808f0bcc0a08047001a1edc4de88e10fb22f240d7cb9d0c7a1bb2023c141001a0bcc11e8663007e1a54180817d00aa0b6c0df81e703363e447ae8e1901c615f44df89c7008e349c68c860b087a36ec0d787f680ab194c0da880900a90c060068335032d06be0d783010a2a21fa19ac141001a0bcc0a382db8fb213220a3c23d028e00fa10bc41f08360f640ed41478b9e20244b190d90b42006424e82cd028e32d20a0c23d10120bcc01f856f0dde1d1c0a0878b062a3e8431e80c90e3a05d43a187b9137e26f464590eb08de517c21c8216828308f401f82f3005f00bc11e832f007e18243a3880917062e3431e871d11f205d2017c6ef05f61d1c264400d801a164c0d880db0012250c053802f05e608f419a817f028206c400488c705b603ec05385cf0a7e070c7e5824a866b06c401f874705df1824077400d801a46ac0068b0f00ae2d04006c02f05e608f40068f99161a0bbc4b2432f836a20242b7832e85df2c7401f8747162208743da8b15137a173c29f8bef16161894576400d805e08f40be82f30cc600fc34a82ef05b60cd402b81e70f163d742be800d03364104348860b037e0c063dc89c71a3226fc69380e3008e37b4180844304ee12c42dd887d111a06bc3fb81ee801b0cd402b81b5101215bc1978fa10c7a0b6c0068391072620240da856f065e3e843c5925d1eba079c0df80e31f221ee430389bf137a0dbc693894d11c2246c6dd889f18ae1362006c809036a15bc1978fa10dde3d7400681bf0e3a45f449e43358cc61d1c02b878b033608747d082850a7e2abc7c88625037e233c4e48e1885df4abc1778328865f194c2ea868485df06d4404803f0e8e04b432980558b9e1a02017c02f0b2608dc179805501f703bc30481b080ab00fc11e82f301b601540bf81b10012250c05380fb0283074408e40fb847a202401f82f300aa173c6c3859d21b2258c231849d09e20bbc00d40558dde08dc17d801a805f0bcc017805502822c7458880fb162905060a083238f163e840cd821d9a6607420a0c057025b2d3c5a38b4301f720c40e84055825a2c3c09691ab025a00bc179832b01f60bcc11e803f1b0e034c02a91fb1c860c0445c8c81112a3c642f7931f168101562e7859d08c643646c3821d0ca2015468584f105dd04b601782f3047a00fc404812d1f3225942e78d870b3a43644b18d0b08c613c41778b1e825b00bc179823d0cc600fc19181e7255e066c1978f5d0afa1ee44df89c71a4e34643058f91037e038c023804b07de110c0a0812c865f20242e78d870b3a43644b18d0b08c613c417780c8864708f401782f306460cae02b83298c122d12191c809007e173c6c3859d21b2258c0698d0b08c613c41778b5105b60e5445642ef8e3a1d5c383825b27b100be177802f23550bbe11e803f0dde0bec17743158baa15bc4048f750cfa06dc0d58739059a15e2188cb0d23f62c2c1e68f8d0fe90c2e370813b0e3a31241a0430796f6346c57243038012278446382db079a196c8358ee514b100be3db89bf005e2c3a17fc8090dde15bc17d81b509c21a0a179c5f105e602420bbc25702ed0bee38e815885f3006c17ac13b13be40e2179c2570e661edc0bb8b1e85e32d1430992ae85df003458f42c1937a3204a0c8a0b169e2d1c57887f112ea34745a8871d1c5e2d0c097852300b508f68b982c1032e08f2160d2e90fb22edc2e492e8849b1f1c30b84b08477084c126417782ee26fa0f4c38d22be361a0a5c5db0ade031c9ef8ff7036e485427f853d0e4229ec40485db1fee15bc06393df1e3a06dc3ab921506fa17da01fc0010036052c00080db014600fc0d88395157607a4125414b8002036c05181b10482095c125803f03d2002411d889d13c2183c3f887ef183a052c321906d0f8d02c616382c080ab015405842ed80aa0ffa172c05509f10b7e02a854085bb01541a3401780aa005a008c05500210a1602a828485970154898406980aa01a2159c05520510abe02a83f8854f015482c42a580aa1d22150c05506690a7602a8c5c852f01549b8428f80aa0f12145c055272d09fe02a909884f70154a28427580aa50f212ec055256d093e02a8dfc848b0154983423d80aa4d2211cc05505c908ce02a93d2845301546bd421980aa48a210bc05527d1082e02a93948403015487341ed80aa1cfa0f5c0550e79079e02a8a3a83c7015413f41bb80aa06ea0d9c055036506c602a81b0837f0154575419b80aa2e020aec0550e6d052e38b819a821f214c2e3400180aa00045e38b1b0f6e26fc5e08009029500e612b8bc0800706fc197400180aa000c00780010aee483c3da89bf00722f3c00486030e66507a01cc0550006000400787b5137a32044e28991011e1a248618e33137e483c2bb8039098e2f6462987ef28ca18e4363812b11622434087836d00b60b6467c894f02ba16aa087c0550006003c000920f269200e602a87b5137a32044e28991137e26040028ce30aee002444c8619283e071c3da89bd190218e476a40018072078c0f387b5137e0024344898119c6056c0078005138e25c44de8c81138a264469380030002163c70090c3011e07b430c81c70a5616ec316836f0c7231b4771885b09ba)) (q (ReplayFast.packedGroup 6 0x26fc67191730c06046e3998fc9204e2b4c5788b430aaa3e9c0c1863910ed009e000800f001a06ec08f86e5203612443a186db0fde1fb415c83c70c5206440ed866d004e0cb40ca811a832312443728dbf033e17320c1d0270c3205e67e4824c82ef0b64004912e82472d0c3ec8b7a811332843068a88805b409c0e2861b0c960222000c001032e000400682008003000458f87d900022c340008179140600b448487b2805b4604000c29f000219bc0bb402b805600b44148a0680071d143f6819111d206941eb82a32812048a000c1790002075c0018b3705b21ed43068ca1031626fc4de8ce319022fbc8138efb269e3f92001c00302ee075c000836d02f2198c3da89bf19c6183c81389bd1902349c306874519421fb4321818305b202d463c8a8883071ed44de8c81138a264465e8e33140e2bbc25888e90305014650381c5034900060bb869302ee000c000831d06da1a540bc86630f6a26fc671902703ae183c30687b5137a32044e28991197a38cc4df8d270e8a345c42f8c530c86016c10882a30d8a1eac3478c7906de239c0c180511599075e3998176838b409c30d861d096106960c888e912c219341eb417782ee05e458f87b514062c34484825682ef05e400187b5137e27144de8ce31a4e00247198cbd132232045f7902707ee2d3c57881770c1e183425881a523f62c9c107937f153e063442f84690f8d069630684b111d2198c18e81838e8a345c629864307ae01ac106812304d612a4364417782ee1ed20bcc00d164242cc0c140ad8c8e0f443f840518b7614ac4468178800700340018f99037e0d5c7b182b304021a8c3994003801a02b47a281e5015a3d14006805114062c745858acf16422bb47a38e03084e083c4de86390c6e1ea43d58bef0005014605681a51e8a07148b981d71c3201443a28e031a2e0dc44df89c505b218e431b83d319c638cc0c587c7204e0a0c258417983de38f440d40ad801a02b45018b19163a2c8452a8782815b003418e80c322e607a405687b7137e27144de89c719c638cc65e899119023464813935d13f605e48098bb515fa2b7c5cb8c530c8a3a8c32384fd00b6062c0fd4179818600343db89bd19020c7402881790e05014606187451df20142056c00d03ea0eac05641fba1e60a8c408812283eb16a40f49173001a0c7402885c90e05014606187b50e8a345c4df89c5137a271c6298ce31c6626446408d190c7218dc8138619050627ec028805a83d300345dc8603001a38aa0e2c843001a07140f2cb191446404c5da8bb916662bf491f8c530f6a345c16c81e504da06444e289bd07a6062c4c88c810d92167c445860d0c750716421800d038a280c84e8b1d16162c845768c531e8e345c31c8637138a0f4c3e38e3318660a0c30c84b0838b210c0d281d70e8a3be40e241d7966e2c0416c87b508d2062c4de81e519023b8c7e486171fc9071642187b50e8a345c4df89c5137a271c6298ce31c66264464089710c7218dc30c902705060dc4411805180ce43cc151890d00a10696421800d179628cc59d8b050f6a0b64107937f138a26f40f2818b07aa0f4c4c88c810b3e09320c1cb5304de2c120bcd3051da9022625889a10111036e3018b4a801b00341b18fd30a8e036a0a8c9bf001208a2099c6191dc2071a01fcbc9145e2e7459c8b7b1606148c3dc402f89123bc2006c03f005e003435c82f30ed603ec3db8183022b3e843048b8281e348ec7d040938dc2304c940920928f6045400c84950a7a49f433e403f805e00fc00686b905e61dac08f809301e208dca2781c5137903c6049803f001a1b8409980f107ca0a0475a833d1ffe116c02240f1812600fc006823d005e04cc2a486e10fb218841798c1300321b5ca3d85670442125427a8fff057601e42ee814f01e21c2406880fd04620e341c7815103620474a2187e282a346bc77689bd09de3e82099c03f001a0bcc17a82e48127003401f8621005e0bcc11e880902f206d4049813307ba0e942c44133807e08f4179800d005e05e40498151007e08f4179800d005e05e404981db0f6e26f46408bef026606943a181a0834b06d404d809d1012188437080e903ae1c24776838f083e10643ca81a522ad075e08f86e10ae240cc24d857480af2c9c02b8b0a81d31ce407441a19202324c5f68b46812706d404e8809023e1884370809305ea0b941108c8f08963ffc3c293810da905e611e8809007e0034310802f0dc20bec0bc83a508961ce40db85fb042e00643ca943522ad05e601f800d047a0bcc370815385f60b920a8c24b019a164c08e8085038504ce10c828a805f00fc11e800d05e600bc15286e10c42173c87281330136194c2e381a1032a486417a815103ae07d46c3807905ca05e40f441518f2640ca099c6e10b9e43946a38019183635fc17a82e502661ce40788d8682671b84a17903303f60a340f4402f807e003417c823d05e6003401f802f026600fc1478653036a026c40486e11a8e0b6c0818d7905ea05440a981db0f020e9c1d2856d25261ce428c415382323a3c0a942db807e00bc185832b01910a3e01788090dc2351c00c84e91afe12841b28ffe805f20243708d470c42015460980190b7e306c36b82cd207a076c147400d801a00bc163414796ca2d7410e8b58828304641f2833c805f00bc7b9800c808f2074025820d231e) (q (ReplayFast.packedGroup 6 0x600680010161004600680b0800300340008197040100060618000801f0f4401b40018002003c013800d0022198c0158a0316422c545678aed0f6e26fc4e28ce31c6632f40358b11023e1b94589861d018230cc1d4881480d71edc4e38d19138a32f44df8ce300a201ac0b3816b07dd00ae000800f004e0034008866301aa00ac08f811504fa1edc4df89c5137a271c6718d27220a38cc6408bef11c20ddc68c8151011100ae06a8027001a049c3db89bf137a271c6718d190c1e27ec06f8ca10c1a409c01584b102a22b6c57c8b710096064407140df91c232045cf8ae70dc6160c31e858b07d60ddc23b40d58002004433180270e660352044c9cd204e27ec25186e501120b649a78efb0f8e1b1c0e2887b15b22bdc6088d9915363b7c101936f1d8204d411a84ae80d726f464089cd0096039403584b101c50356006907701aa1edc4e38d1913f626f464089bf19c6003409383bf20ee2bc45698b43204e2734025806b01ca038c25880df02ce0fba071c9bd1902271465e864b0f8e1fbc87981cc80d71edc4e38d190c8e069a015c02b140e01aa044cb2f15de022459640d5801a0efc0938af10f6a26fc67190271416003c251811f2642022630e80c080e32e7c57383eb167501ae3da802b0c1a26fc4de8b2f19c632044708583204e183c48091c50962192a02bc61d00e1009e0618026805b0a24271402781aa00b40138a0302221eda013c02701aa00b402b802b85b21ed40c589bf137a338c6938c8117de409c015808880af291c02b40518e260b143f182771e6100b600887b7137a2fbc3318c810b5200b40138acf0e660c42016c001002201ac07b802701aa16a43db89bf19c6409c00489c71a3226f45f78c81138a38cc69383710022198c028934f1df63b7407181c5005a21f43998ad303062d0a071cad915ee2dbc02580e3096203962a885071125038e3db89bd1902271448a864b0f8e470462940518f6e26fc6718b2d038a1edc4de8c81137e338c30e887d26de258400489c71a322b44071813102be01440c78c1d0c91022677d934f01110356013800d00222c8459d80d50c122e3c2e781771e0503560068b210b520044331830302c9009e0008011063a009c06a8a0315da1ed4072811192121e0a072c7b5138e34644de8c81138a245465e8e33137e338c5018acf001e1a542d4866301ee01ac5888b130096016c0c291c10c9218ec4b0874d25f608144448c3303e1016e4ba8c5325da1d2c89582c300b503560008011001e009c18e85a90cc6046c091818d0c12285c57b87b501ca26fc4de89c70c1a2dbc6718c811a32012c813860f0a5618b4431888126de0fbc09a80d50222064632181a6831b182456c412382360004008800f004e047c2e782890a7e1ed400c89bf138e0a5467180091a32409c3078a6f024627ec04486430f6a271c68c808925da44ac02594488237000400880270cc603dc3da89bf138e338c0048d1914de27ec091811b0c3a071443e94490307038c42587f682bf21f43da89c71a3226f4640936f18a64bb4098818d0c95046e00680010022158c035c4c3001a1c146c340278002003c0068011077e2c141ec8ae70e6618245c7811f0b9e0a245be853f0f6a00644e289bd044624546408343245e1c142e290db0b450046000806b1086003c0138aaf001a46f47b18f9903ce00447d082450f6e26f44e38c8117de238496089711f923bec365837b0236066c62c90e922da18fc0838dcf0b0e077c7c8411b9f421ae4251811f1eba0b7c823947280230034013806b155e00048de8f630d7216a40df8011138a26f448a8c811f923bec77186cb06f6046c0cd82a7229a3e4208dc00d1086003c7b1811f1eba08042ff873280d700340138f631f3206fc70c89bd11c2320418e91bd1f9201ac7d0824512ea08048b981cb0e6501ae0068027237a3d8c7cc81bf1c3226f46408fc9138e34644e289151c6600041ab800f0d7216a47c880e503360a9c025806b229a2434095863922561fc2072d01b03221d0c68f40a98c063822013c0e5053e009c0068001001e1edc4df89c5137a271c6718e33190225c408d8a0316322c84054861912ea184c589811f1622316463681790e261f8c1398db28237009c00687b7138e34644de8bef190226fc6938ce30002003c4fd811b02be2ee45998adf172e0b6477d934f139a3b7c35f87c7110207149b78b871362047c06981390b41057e3db89c71a3227ec4de8bef190226fc671800f0d72065408f815f204e3f240d28183138e25c44de8c81255a2cac4ba887682bf00343db89bd11c22fbc6408b3b15ce4c0c5cf82d91f1a4d3c79a815f0fd906564de88e117de32044df8ce3001a06546ae411b804e00343db89bf001226f4640811b17722d2c5cb89cd0e6605464708c81001a160c168411b80020034013800f0f6e26fc004831d138e34644fd8971137a32044e289151c66338c30181510236067a0d2cad715b618cc1af419f95ce2df45829303173e012c3f88975225a44ac02d4151823e1ccc0a8419583062fca013c0c322e60034000802714062c645908b0d15da1ed44e289bd138e38cc64089711f922b3c0ca8b110aaa3af47d3861910ee18e40bc4195801e406c3a18eaf0e65009e01387b683073bec9a78182804f45cc25e89bd1902009c0f489c71a3227ec4b889c51c66) (ReplayFast.packedGroup 6 0xde00085db062d009e0058007004e1edc4de8c8125561edc4de8c81137e338c8c389c513220d9c12b8133176d002e005803704ca2e2201bc007001600dc5df8b99043a2ddc04b863d18a62f040ab80399012052a01bc0390017001c00580370c462e6c51587b5137a242405c40378f6a26fc4c0800500161ed44df8ce313021a240ad89c5132226f464081331c020442008cb97170e0adc02b400b800e2d3c5a386890f6a27144de8991190223845a8808f1b8a0c7456981cb04ad001e01b800716c600dc0038b65002200dc0038b410b521ed44df89c5137a2604671899119022fbc0029187001604cc02d8b28806f004404485a90f164abc7d880371eba2abc344866305c21ed44df89bd129e15f402d4007802216a40588663000e2efc5a68a27166a1edc4df89bd19022fbc005805b879a0b846408bef00b63c42003c0b10cc6004404485a9000e2e2c3db89bd0c122d3c59b83cd05c232045f793eb00b73e3460e805a800f02c43318011011216a434480070f6a26fc4e289bd1302380448a899119022fbc002808f2186019c0a1808700be1be41e6897280bf198c3da89bf1302001470081430186066438489bd190227144c8808f17de245400385a900be0104040815902fa01b41e68a5880db1a24595844722162bbc0f0806d0da60052020cad10082084c74b4087965a369417082e680cf00244c0868919c6056c00280b1002202248118b45164e435c03387e30c3a25ea033c6890cc6017c5a1844722162b4c57881e100da178400a405f81b2066202dd06b0c75004602d80891eba4abc00891ab00023ec43c587b5137a320403382b31dfa017a033c0010f163ec434487b5138a26444de8c81218646cc4df898103ce019c2ea832f02364be42be800f0c0e1f1c90a8fa908721a8489993f704f212c2033c1bf0ed61e2c7d886890f6a27144c889bd1902430c48a89bf1302079c331819b053a09fc6c78f91206a01b40f085050da6156a02dc05b16c6016c5b280110cc61ed44df89811c0200140888b4100b700040088663011216a402d8bbf169a289c5c487b5138a26f44c88c812366019c5e181571212345c3f683c707a2115c9aa406780022bfc3da89c71a32271448a89bf19c6289c331876b10121cc457080870c121f8c30d861d0986046c1cb868300ce2ddc0d4893107de165c00a40878c12049202dc089002204545a78b8b14560c743da89bf138a26f44e38ce31c66320468c91871602049c5e58909239e186c30e811b09622b8c5bc80870096061402d41278f6a271448a8a2b0cc61dac571860902362de402584470c361874209412380021cc4404835d083a1c240cc87570f4504563da89bf130200140088663011238040888114823700042ea853f25f21c8a08ac0010d120d748118b450aa6364490a811903ba30b44928b430872175497c8fa88223050c06ac12501871ed44df89810d12338c0ad89bd0fc644cc1cc838b08820dbc2c885d68163022497087b5137e260400289bd138a26440448229049e338c8c38c810266050c85b4089802202243c592af1f623e440588aaf04324632058c5cf0f6a02c405291aa816326f464089c513221e2c1598d4920fa1fb2052c8090b9e02944b183f2814b0004398835d0b9e3d7c9aa93c900ee08bc65985d3035502263da89bf1302004405880a5011102c605887b5137e260400289bd17de320400885a901aa030c484800f00162cdc9f582e117da1904071cf8d05a9030e06a89bd190227144c88cbd137e26048118b4f15e22d340618b270ed6023c42f820f227a05f41978ad30cbe090c5a140d5937e260404440b1802200f405880a5814a2d02058c001002200f42e7853f0f6a26fc4c080051ebe030c48480d5179620240588bc881ab00043da89bd1902003c4df8981000a24244e28cbd0b9e3d7c0a191b310be2bfc5e18ae10d8e202439888b101aa0f1c1f987ef0ca21d0c5e0865d0d0903560008bc306ba4d549e4820300ee45fc075804b16ed030e00085cf1ebe408c4048b5101631c840ac8225010100f62e785a1007a1672052ca0f16ca050c5b1400b801e050c42f8b3527de0b841e68e97001639e40c440898b9e167421c8257033239a496e403d898614fc39193170692095c732848d086900462d48011006e009c3da89bf130200144de8bef190227144c8803d177e2bfc3128b34807b338c8c3803d176a2cdc9f586170c323b841708f8d0c6e2a2201ecce3230e04cc57e8625166500de0f3878b255e3ec47b18aaf04321a2417082150f6a26fc4de88d719022fbc66187ef183a3b8474b8fc5011a1afc0058189115e21e4832803d219a391a015c1611d25009e5a78a0b164e2d2c5a686890f6a26fc4e289bd1302338c4c88c8102b6430c7718619149900462d48011255e06fc0008f910f163ec43da89c5132226f4640808f1ec63b8434490c3011a22dc365837b197a26fc4a6898103ce46ac01380c90e8a095c3178cc3078e4d54101917f1cfa012ca508145090244cc3508e79085209e41bc8368804f1ed44de8c8100be1fbc10183c7066500463da89bf130200144de8c81138a264400880db012e050c0524011880a00364c0800504ae39a45e08ce313022f245db815b0265002617580018022003401380011e961ed44df800916821f640008b66804f00048d5400d961e))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc0004033804a000c3da89bd006620245f78c81000e128c3a382ff0ade031c0b787430eca0aac39c82cd036e455c31586fa807f095c01f403380221ed44de8c81004a4aac0198002804b00043da89bd19020044003810110121cc408581110e720094182862909a613843f683f300321d0c16685d3056a0af2088c00110120d7403a81b7279216c41f940258002485412b86ef0e62202439c84110af205d422f82cd004a146429b876882170004398835d1e6e1ce42088463239a146435d85a48203004400380e3010d013637781f3242a116400092150dde0d7493584111f7e115426a91dd009a1aba071c00106ba3cdc39c841108c638bc1844089940e242459d40118006004404480e30f6a271c68c89fb01e72424882402f80020d742ea853f242a2aa497c8455005e1714266849309ce47f433983f32601038e04480110f6a26f45f780070152031406ac609018f2e2c6d293d4818b00041ae87311c92154c6c88aa902320b9438e82fb0eae1aac9af8493016d022600887b5137a32042d48003000e0224331805b018a3a1405dc00109860d7408d8e49017601d41d8915d02e23b34059834904ae0b2c2758e64817700041ae8e490986104412b8c91078e0cf405d8116818b1ed44de80030b520224331805b0022001c74280c38002130c1ae87310aa639245549157082202ee8fa80b189ca0d22047c00106ba01cc1d893b105a5022600880868067095c3da89bd190246cc5f78bb70c3200ca02ec313000100ce7708c250f8e017445480330c4a2ce2043c257275501b61838b02809b1e541ad401180021ed40018007002201342e78f5f00ca458c00087b5138e34640598d2517a227ec48440658002173c7af928b00ee10441d781f910121ce416787bf052608b49a08251035630844b18c8308e101364de8c81000e013403284c527d90196000835d1e6e458c0598d2505c9013600389bd17de000c0208603166648fc74b404180020d7479b84110e7201dc23191cd155215c417284e709261b3c1f993548023001c3da89c712e234644de8c81137e338c0019163008200444fd8ae316f22ed40268bcb232a473c7e4831b10ed01363da89bd1902000c0039163008200445da8ee117de1dac00593eb166e18dc17080e317d901062e784c3007a43642d085c50cfe1272008c00722c6163c3da89c71a3226f45f78c81137e16a4001869513f601940598067008200440268a550ded01360268bb880cf00041ae8f3714121044554915b21b213942e08fb680cb1ed44e38d1922c627ec2c789bd17de32044df85a90d2a1dac00580410022013402d8b32809b00243da89bd190246cc4e38d19138a245465e86191dc230943e386c700ba216444488a911f622c4019804b22fe1d64104804d00ca19a4227404d801207c40e94033937a2fbc4df88d719c65074577818705c20f3474b8387228608ea008caf50c4a2caa005c00106ba3cdc39c841108c616948e684368007001c3da800b00662d143048b470f6a26f46408033264e23845a291c5137e338c30e861b05e227144c88e3314162d3c0268b531a2e00440b184b11df6000a026c001168e0bc45a589bd11c2282c5a78af116a20bfc5a193b70a4618a45938731060900ce5a38b4f137a320401988e1138a264448a8cbd0072198c5a38b4f1ab22d0c23d812f15a601345a987451a2e38941ed86c8809b2d3c3b5804715e100e65a794191c060b045a9400b801630e45a2400b8002001c96a8b4b0b9e3d7c945800b00722d440598d248073000403b83af03f21ce41678b510f7e3d24015c0952681002e0058000804f083c8bf40118e8a469a005c461206e2d42003c00b2356002c5b1800b16ca002c3da89bd19021a244e289912186023c4df898119c6056c00289c71a32235c003801116ba02b43e381c711520e640b5816102ce2b540988101004e1eb42d790c9070a07246ab402791c2235c344894f223e073c44d83830d861fac2d940119682002e0058fb10f161a240038fa1255e079c0088f5d052e1ee44df89c5137a26044a78c8111c2447c34489911b8a0ba48e292c723661bfc026401180163ec43c58689000e3e843da89bf138a26f44a689911902430c00880270646324c06480390565009e005809080233e849578c81015a1e2c8d988e11f621a240f382450192095c2c18edb1f6a447c23e80c48017002c0088bbf169a2cd417083cd26fe2bfa008c00b000e00440368011004e002c00386890f6a26fc4e289bd1302338c4c88c81000a056c047814300cd0046013800b000e00445158b4f166e2e6c5c5810b05c20f343db86130212108c4de4011804e002c00386890f6a26fc4e289bd1302338c46b8991190200140ad808f21860044331806700be02b452683990c3a00ac5964067968e2c9c9938b45021602ea008c7b5137a32044e28991011e26fc4c0868919c6056c0028007045204cc00840278016001c013806700db2d3c59b872f1735019e003800b004e1ed44df89bd1302238400281430531009e0058007004e2d3c59b8b9b15c6015e3db8bf101e5009e013866300161a243da89bf138a26f44e389811c0226446408d19000a430c06a805680bf016c5974057800e408c5a38b2715a64d3402b85db018e16840d480d31361015e5a388e117de2d0c133936908f614b43f5832713a1) (ReplayFast.packedGroup 6 0x95c0a9815702b306b401b4157938e346407cc0db13f6242407c41538be61c0408c8e5b09ed05464848b8e829b18244848b44828724248fb4035806a050a0a5d26f0001050e5b3803500061dac35c8f010f6e26f412b807f81722d72026c4e1029900d60008003009a01fc06e856f0dd21edc4de8c81006a49bc74c807922ae18a40a186091b4a1fc20a1c0010dd249bc74c8079036e07fc40480dd01c616c46098019059a0aaa01ac003009a01fc06e87b7137a320401a81ff242a043426480e2821b1ba460991111d3e07b416682cf00f2006428b855c81c720240da84e1063d00d60ff880901ba1d5412b80350e4206dc304831f168a4304596407f809a000c03f80938002202406e835d0ff2024c74c810c80ff202406e813303323bb41c780010dd20d7475a80cb06260e2479d8380809b013403f80e30f6e26f464082a91e3101fe026807f25b5038e02680031e022d9a03fc04d0366000c5b380010dd21d544cc9021241208842459297012a12fc25c85a2809b000c374807f009a1edc4de89c719022fbc4708d1913f6050c07180f3028e052c0a28b9c82971ba43aa813b20721c7479e8bf714624c3c25c82dc828f042c0a2c057182d050e03f8003009a04a63db8003045216b460b404d82520134000812903e61ba41ae8eb5242a0f241dc413380021ba41ae8eb520420554070848b026301141c4412980021ba41ae8eb5092202be0008d470ae501fe00186e9023e02bc56387b7137a271c6408bef11c234644fd80e301e6042c02b8003023e02bc56387b7138e34644fd86e9137a32045f788e101c6042c0798971138a32f44df8ce30ed6128c35c8b33166a4ab48c3807f0c2e18644ba8559096234c42948891116616e416481291fde2bba085c7b7137a2fbc64089bf19c62e5c5cc8b2f142a461c77086170c320f347c684b10abd03ce56f8ad119d62b6a071cad328322c9c5a387ed1b9e3cd43a1846f0dba293a057c001023e1ba4039838f24d63bb42b5870903321d54204407380021ba41ae8eb5023e4ccc0aa804783fa0a1c1ad40338f6a33949bb400780122d340ad897a8007001c00191aa800f001c01980031682283c5b489090f69001e0018b6500062d9c0198003054a001c38e876b1c5e00cc00187b5137a320442f89c51322245465e8b41028e2bcc5ac800f2366023456a88b70096180c023917f16c211bc36085cf1d5a314a019c25700062d9a017cb9d16a22ce402b8ae48007000400380030f1602bc01982b3237a01cc68b86a318a60f1c10c8f630c7a0d747d09355197e39241018f670192077401782ec80e7000c3c58033237a4abc0399179155d01ce0038003015e00cc1598073004a0b92039c6a31ec500ce00192af0f163e440398003015e001c01980e3018a01d419140e39eca3d72019c003000e3e44057878b006601943a380b71f42066c0df8aaf0b06252a019c0031f2202bc957878b1ec618bc0198aaf0c4a379c7884033800602bc7b1862f000e01047d080330b061eec6e8823280cf02cc03340af80060242039caaf195e1892012c00106ba3cdc07484108023042c005c00b01c5000e0018011004a01cc05787b7137a022464083cd0dcd02be03980af004a0044001800702621edc4df8c8b025e03ca098c00106ba3cdc20880e910ca1ed46298bd10c7a286c48440e980ee1c9407580e880e7095c00180250f0e02bc0128131036e1edc4de8c8104ae0004039835d19220f1c6c0926d26a904c600080070006004401280af0262104427d87b5137e26f46458ce3025e095c0994135813a134c8e48348826732045e88b8d1922465430e883d1ea22e72098c0010cc6163c6ac810108221ed427d89bf138e338c68c89fb01d21c243f18397071503a600080b31f0902be012801100061edc4de8c8126ba0f3407480af0da2180c80940e9a55a4fb2057c00100221edc4de8c81137e322c01281bb0006001c0478411015e04bc12b80d5a6464c149818a55176d02be27d87b7137a32049ae83cf07a2271c68c89bf19c6163c231830913f600fc3848d850fc64c8c1cc8397260605e441c403f8002118c2d2859d1ab647342658767012900960088003000e009401f80e9015e1edc4de8bef01a902be000803f10121cc403a80af022b06dc33040af80021ed44de8c81007e01d4398835d10121ce42088115060a18a43f687430f3a1aac0578312822b000420887390f6a26f4470803f00ea473408a876e825f1de450b411580021cc41ae83050a32139c29c83f309fe026c022935680eb0004398835d0dde485408a807507623efc9e4845507e6121c267411580024854377873110121ce420881750af2117c16684cf1e7a11aa074c001000e1edc4de8c81016e06843a180e9036e0ec407a91a50b4a116c093827102a503a600088090e720454231926b01d201e409382cf1e920b9208ac0010e72473435a81f900f216942b680950a32139c17240b7800220241ae87311e6e1ce42088463239a169428c809509be1ad41f9830f0832105c0da80b6807f1edc4de8c8111c20bdc36883cd0fd600fc071804d0c0651a201fc603166500ce000835d1e6e2fea012c011004a00cc01f40c78202031c39c8115024f0004231845b0d5600aa08ac0010d6a16941fd80950ada13941b94101800206dc1d880f502f616948d28464818f)) (q (ReplayFast.packedGroup 6 0x2d4473189bd17de3204019838f0086018c7898bb7239e0c6a04bc097002e2d9a076c00106ba1cc418284e109a63792075c80908da120c2b685110d0606d488840c18002130c404835d0e621a0c0da8c130182177c9e4848d20f1030694f8762817f005c17240978ed601fe003801703321ee44de8bef19023bb45a8838f0086018e00b80030d7200bc59c404380020d7401ad33322ba07740698b7b15ca298c5814017800e00d4021825700061ed44df86bd0c12011c00b8981137a1ae402980db12120304578405396fa014c5cf4047942e011a00bc5cf1b0e005c2ce4043806a095c02187b5137a1dac00186b900fd010e12b80350b7a00d40de80070006010c00087550b9e0a247af853f0e42176424b8a8d04b602fa021c13f006b018c02187b5137a2fbc6408257012e00d43da89bf130205bc06dcc7f1cc503060048a0b02922d3204bc0010012010c003809900c6000c3da89c71a3226fc67189bd04ae1ae41ae8eb513f605a430681430fc6183c1c7831303fa09a4484897a80c7000c0218007013202a412b8063012e0ca2054c00106ba3ad47058cbf0bbe02a408b40638006010c00380990f6a26f45f78c8104ae163c060803500121ed40318a0b169a052457840c180020d7475a8e0b11fe177c04a80a98ebe20ea04bc7b5137a2fbc6408257006a018e4de8bef02c900d600186b9006a2d4a021c257000e000c35c876b008602a400080630e3e49ac39080f522ba025a031c04300061dac12b80070d72018c054c7b9013726f43048b6f00a62e0a031c063012f010c3b582570f6a26f44708bef1902000c35c80b9053200bc59740638006010c03e8043000e000c3b582570d721ed44de860300c501f6000835d1e6e1d544048731035a4eec43088ff04be01e404a84e70e0d018e5cb805316e9010e3b5825700c601f400080430e3e49ac39080630006095c1ae80a9101206dc9e48daf07c21e441e1404384ae1dac031804300fb1ed44de8c8117de182400186b9168a00bc59640438002000c031875504ae0d7405488090e6221843d193bb00860c4c7b383f1197d010e42681fd0e0e010c9a2801880c700043b5825700c61c7c390926b01ea45746c3807c80c732a412b8063012d01f6301807c812f001c001876b04ae180c044807d8f6a26f46408bef00f9022600087550b9e0a246c3859d227e1c1c5fb89990dbe4aa48f380950a26437c12d407d80061ae4599802f1695018e003858f014a1ed406d80970012271c68c89fb0c06183c3068afd15be2dd48c3806280bf2fbc640805f015a00d44e682c317122cb401ec2e1021100d659d802f85c203b2003c00716ce000c017811f000e0a9412b402f800e06f40178035000e0a9201ac02f05ca00040018035000e1ed401786bd006e08842ed89bd138a38cc0f186b902a600f40b4807d0dae1b7c2479387098226d42d3407d8e86396c3ba930b20e100f6001802f02a600d43da89c71a3226f435c89fb028605a2017cc89000f000c003811f007a00d43db80a9137e178c645812f0111001e01e8035000e1edc4e38d1913f60222003c07d007a00bc384803500061ed400389bf137a260447083211cc605bc038407d806a00bc0ae803d0e121ed44df86091302398c0ab8046807b00bc3848035000600f412b815d04ba0304776838f02da03ac336809b0cc601f2075c56100010306000815d0dca0974384835d05223ad4208827b24021edc4df8ce30fc60e3c8ae93f3242a15741c4407d8f6e271c68c89fb137e338c4de8035094605845a98b45164e2d1c993861b00f9026e3db89bd190208a49fc814501e500f601780350006047c12b815c805f00d401787b7138e34644fd803d01131824023c151168900f6000802f011200d4001803d008e1b94a4c86b108be11540fc81f700f23b3405080d10cda048404d89af1a79011e01a87b7138e34644fd89bd137e338c023810b0cc605840a34047800603dc094403d8002000c1ae815f000600d4044802f0f6e26fc671803d138e34644fd84a326ee2d449d5866317a20e5c0b68b8d173a0304581403d81ee4eaa017c08905ca0224001803d005e00042e89165062d00f600080890006047c01a835d007a06b447f8033012a0e3c2299333006e13ac023403d80020d7479b803d1ca6135c0dd8f2f24d60ab499a4089806a000c35c814d04ae03ac3db89c71a3227ec044824902df26f447089090531022601a8003092226f45f78c8100060ca4696808882cf180c5a58909177103ae12b814d006a000c90a87b5137a2fbc470800701d6059a0b5c9bd11c22fbc0b3c07105320596044890911423f12075c0010bb6124472985f30a9e0df40d586531ebe03ac24f84f10ec2094a003c0350f6a26f4001811f000e036c2e8821b01110586640805f015a05844e682c3165a015c56c416195ce015c59d4147806a128c5a98b4523ee2c9c5a393270c36187403e410b8f6e271c68c89fb137a3204114814701e5001e3da89c71a3226f447089bf19c626040c089fb02c21f8c0b6810b16962b4ca0c8b27168e185c6e787a9000d042e3da89c71a3227ec4de8c81137e338c079810b232a473c056805702f22cca0b0d1f70e161bd20a6c1570f6e271c68c89fb029a095a0afc6e50a6252620a6c0350f6e000c35c80a90e02053412441578002000c1ae80350f6a) (ReplayFast.packedGroup 6 0xac00180172356000401a8fa10c7a1eec4de8c8111c219943f84035806a4a7c65183c70fde330c3a182591ec500d6000835d197e4d5407e8203055e367c176402f813202a2015c007255e000c3da89bd19022fbc00b802b155e08645f68e9721de1d0c10190951f4100ae00b8007000600ac06491ab00023d743da89bd11c200bc7d08665247500be3808f64805700040018017000e1ed44de88e1190203240a98fa1235619948774015800e000c00a805f0191005600380152355005e0038090802b001c9578003002e3d7401a802b053a15f49fb87bb137e322c15085ff0c0e271448a8981053a066c7d8876b03ce06fc06b8f91002a24a4495892f069e12c413c8c2c80571eec4de8bef19021dac35c802f018200aa017cf5d03361eec4de89c5122a0a74026802f0b5a2aba026cf6319023ec40f38fa1048a07546a5402f833600bc08c81bf02263e4485c846f0bb212ec2e24035800e005c7ae800301223d9401a821903fe03c201ac1330191005e00392af0006005c3da89bd006a02446408cc321de3d8c7d08285014a086c557403580020f1c10c835d26aa32fc11080fd1442034c157402f80de13b403140178006037400387b5137a2fbc640876b255e000c35c8017005700bc557401780021ba41ae8ac700e606b490a926b01c205542868130800f005c3da89c71a3200ac00389fb16d21ed400389091681005e0158017018e000a015c25716ce001e015804d0f6a032c00380030f6a26f45f78c81137e338c02b866300561ae412b8b5116723c7c5f682e100b639443228b8d1dca0dac16182d4800f0004003804d0f6a26fc671802b06ba032c12b80a10fc60e3c01a40a1800e013401580570f6a032c0018b5117a21c443da89c71a3226f464086630e26473c5bd8a2f16062e3430e862d11024dbc05084c300c6311457240a1973a4cc4056816280af013401587b7008f021c4df8c8b008e313c0b3405180122d0c5788051216900ae05080170056013402b80e505ca000400b87b91b0a03d46c3816a81cb00041ae8f371b0a0b92068c3510eb1028600b802b0006001c02687b9138e34644fd80570d7202845a8890917a1028601e800108c649ac4de80971b0e45740b78168812f0004231926b08b603d42cd809500f207dc7a48313081e10347ea403d8002473435786b50b4a167404a83fb061a0c3c273803c80af00040158663000e013400b858f02021ed44df89bd138e338c68c89fb012e1c246c287e300ae0a4428b80d080af00040268007002e025c38487b5137e338c3f1838f005604046c289c71a3227ec4e28cbd137a198c2c7859d0b9e0284354933301ca0e5c02b838a81cb001c3da89c71a3227ec5a98b4315e22b4c0358b4681431acc16581dd09f60e2c1cb827316862bc47988ad2812f0004015801702023e1404b80a081a301e4134838b16a2015e0688ae500ae016a068caef15a22cec0728b2a8143000413185a4812f000400b802b02023e1402687b5137a2fbc3318257012e4734231935316722d447e291d300b5025e0008095024e1efc86c83fb061a0c3c272803d8cf20dca015c02b0f6a271c68c804d01f100ae0008007009a005c00187b5137a32044e28e33137e338c2c780d10fc60e3c0b6809700561a9c35485a5266603d46c28bb71e3e185c333803d072e09cc5a98db3168500f64e38d1913f600f2015c001012e0134003801700061ed44de80d1137e338c3f1816d071e271c68c8c810b1e00ac0fb91a50d664ccc07a851713f634940f58bb701d63c7a015c0010142145c22d86ad00550286000808f0b4a0c242368094812f00040268007002e000c3da89bd01a226fc67187e302da0e3c4e38d191902163c12b8097014207dc8e691a52666118c07a89fb176e3c7c03c80eb8c2e199c134803d8a56216c01e40a1824e1694050830881a30004640870904ae025c06881f7239a118c9a08c2726a62edc78f8b390c662e7410d8b5081a31c24093808f176e3c7c3198b9d0b4a0286000809507f61394396408f800206ec1ae808f08220b8c2d285e70129025e00081bb0d6215c47c281f7012a028404780d10b4204e42e090d2809b000c0038017012e017c07682e50002013439c81b710120ec4370819d018203ac07185b100320b3420d83c7114a0c7a076c0970006005c02f820a812f000c003801700be0b9404b404d8dc21abc9c5804c81d71b84261846d01d601341a480a10e71030606080ec81e7068c1c4404d8dc21abc0a588090b9613840da804d252601e2063c05f05c9025e000862124d61b840a5807901ea469406385a50b42116c050813901a2351c2e0857280bf1b840a5813b2106184201ec00916f62b941928b02802f005c5b380970f6a00f402f80cb8c12011a02fc097002e00f400387b5137e338c4de93ab0cc600cc4c08b510332398c1c780030d72032c021805e8197000433180030b52130c02d8b3906ba02fe04c8eb500ff032c031c00106ba0cfc65f85cd07c239ea01ec0bf012e005c00380330f6a26fc4c08b510332398c1c780630cc6010c03f8bc1007a2ce2031c063012e001c3da89bd1902005c019838f173a2edc31980431e3d018e2c78097002e001c01987b5137e26045a883970332398c00180630cc6173c1c5809921ca167427d846680c7005c0cc8097000e1ed44df898119c6))) (q (q (ReplayFast.packedGroup 6 0x2e403181dd25cd02e62e7807f0512000c29f85d9078600640dc84971cf611c41f180bf245e3a3a036c0b91739010e021800d00ab13240034043800600e4002836d001a066406280dd00aa1ecc70f89bf137a26044708e6300863ccc0b680070c1a01cc13b806d01a6169421c8b390db22b841f58b9880ab001406e8809000600e4052805505123ccc00c87b50bf6271c0d48d191b0e034c5728b0307de2dea036cae5173a2ce4083806c818b00340ec8002800b001c0068e690332000c1b687b31c3e26fc4c08ce3000a183430780c481933d0c39a40c78c062bf2062c07302b62f02061cb9907d62cd2060caf7001300240a4408b8012022a000c6cd0001007e00f8000817f2a3400040bd85c6000205dd355000102b61ad800081531cc400040a1a06e000202cc0590001027e2088000813b4574000409ba34a000204ad3330001024e9e4800081233494000408f812a0002043c255000101fe7af800080fb3e140004075875a0002039c00912f501be8ff800080d323fc0004067a6820002031c2d700010186724800080bf33a4000405ba2520002029cf370001014665f8000809b0d74000404781ea0002022c319000100e61d18000806f07e4000403183ee0002015cf730005005e00680c8801f036c519400d8fb2000a003c7330007000ca4080070006005c023803900561ecc00689bf191604bc484800e805700040018f33006e00c40158017068a3924006800709c6126432885cd0f66045c06584eb069205c48fa817322b900de00b8037000600fc01c8007008e00343d989bf137a322c6718c81025e465430e861b1212095c648883d139a2e7201fcaf706b22b6201cc00315a60d6457840378f6600c40018f33002e00ac0068007137a320406580ba8063000400b800700060d14015800d1e66011401f8039035a101402383b90f6626fc645812f137a3204671851b006e00c2023cae706b22c1201fc00701961eca01cc00109c6194407b80be806f0b0c05688748057001c00b8003001a011c3d940178002001c0018345242a00347998f37002e104403b8463005600dc19887b3137e27144de8ce31c66320401c803f05ca361401e403f800206b479b841108c6169404a84e51f6e12541f9838924ca004c9c183488073001c23184fb016603a45a88c9126462f441e883cf232a09d470f851f1c9900de00085db023e458c2b4837d006e436478e81f708164cca015c001002e000c1a28f331e6e1044231800700560c243d98001002e047c0018007005600541a28f331e6e104400689bd0c0600e4640803f1b0a03544328dbd143500ae0008015068a3ccc79b841108c6003426b860304ae019c04784e30442027c25b401780063ccc0068007068a00ac02286b9002e00b40d680370f6626fc4e289bd1302338c65e804d04ae014c38580db1c3e183c306890900a22b4a022c00d280a0d6417e4029a30e183c30684b0800f001c7998002800f000ca408001000e000c1a2802910121cc401a805b008a1b8404981150e721e74182875b01e6304a022c05b000e000c1a28029006a06b490a800d008a017c0604045800204cc086809d07c20e249e4804508a2122c502405f800e1ae43b5809b0f65016e000800700060d14014803501ba02dc79b87b3137e338c02680578e4201f2026c00d00d23814021403580020294271809d0eb6126432885bf1b8201fa014c003002f00540068603001f095c9788b02800f001ca408002800f000c003800d837e0d647c8400780063ccc003800f0052005c014800f00061ecc4de8007001a1dac05b802b006a02e45cd402980064854003800f001a01d401187b3137e27144de898113223204002818d06b22c0457f80bd15e1008e00088091fee00dc0118f1d06fa49ac9a9915c802f1ecc4de88e10c122e2c5c181d116dd001e0018f330002003c0068003068a1cc408880290f6626fc4de898119c632040268007002e1ce49af874319ce0c1200bc0010e6220240408123002d013600180b7005602dc002858f0cc6095c0348e69026e1f8a014c003068a00340078075009a001c014802b95fe0d6457040078002044440482cd059e00ec03c831f01c6101c00c848d000d00a6004804d0f6626fc4c08005137a338c64588090cc6000c1a28123083a1f8c0b6838f0056105c2c8861b07be0fcc01d80291cd22d44581815b129e447c1ac82e901cd013600085db006e16742d0845d26a500ee26986fa806b04b43d989bf138a26f44c089911902001405e4017937e26f46718c810fc60e3c01a400f80063ccc00680a5001e031400b87b2801f000405280c3024a046c04084c302221cc44048003068a1ecc4df89bd19c632043f1838f0d0600d416682cf07fa003c03c9355091a04d411340358f4a32ec20b402b800a2a4c09b4017937e27144de89811322320400286090c1e2d145c4803b171500360018f33000600343018014801b4ba40068011010d00363d989bf138a26f44c88c810019005657e835915bd003e00093ad0711001e9eb83488007001c9578003002a46f40158017155e086404880f119461ed460e91cf001e04ac48686bf110221743f787c719860b840cd89c5137a271c65e891517de346474b8fc51a5a11bc7c88207001216a40f386b9037e012c07f90b91ff6205c3b8843d232201840684017800e) (ReplayFast.packedGroup 5 0x560008593001e001c05380a30d12033400a811d0b0618f412580170386020c1e6834d1485005e00080a70146485408e88090d1201340548053004605fc0408e450e86007400d40158002003c06685931012029c0518689014a173c0e1808300fe0f34125820f146a232c65e89911bd6006c3a1872101b205fc0408243057e1e7a007c007001b0004123800b8c06000a004c0010035001e00085f0800b000412040038362000600b80050012000479980192901000600480050006002c00380011e665204006800e80030024a408009000e002c2c7800500063ccc1ec8001001a1baa005c009000a000c799948100be02dc04f80150c42180c00540098056001c0068009099100660018039009a017c04e80610092353a004c0050012047c0018007001a1ed44e38d1913f626f41b6801f001e031401080df15ca00645ce4021800600e414480110b9e040c03b803709e60114396808f259a087c04381ab021d003e01c804d07b2017c04e8095001e353c932803124fe4fcc1308415071a064c010401f800600e43708621029601e40238045003e112c35685a4803f00e4370814b0c4201e4023809b00be02bc23682bb00b2053c03a4019960601ac5bd40098f6a26f464080030012003499180190c6a2e7200cc00d000e13240028003001200343da89bd1902001c0558bb7138e34644df8ce306da173c008807f04d2458c059807d13f61c243f1860f0c1a01ca000c00d000600e4026805f013a014405d805d171a003c04f833124da00c400080ac8023173c03f8330801f01dc01b805a801300345b3800300f6001400187b5137a23840068b8d00121ccc007860301921d1c4de88e1035e12cc31e8b9a801f000c002800d171a1ccc05b8336801300140068b8d0ed60194004800522c62edc5bd8ae517921ed44de8c81138a32f459c8c25016a3b8c36388b11606012c013400980ca000c572803900220254026809d018e458c0ee80d314c62dea002c017008600143d989bf1302003c0038609007e2e240608b8e800b163c0038005005601540018039009a02541ec8d4f109a219a002c007001a163c021800500060db401580631e661ed401989bf0c1e180c3068981001e01cc13480090b9e0a24190859d00fe040c04c843100f23e1c05e8019285e007a004cafd176600245dc40638072017c026809507b2353c0a0884d071a007c06740558086001435c8f330f6a26fc4de898111c2003c038805501862b8202acf330012022c5774043801a015400680430ed6001435c94810f6a26f4003806d018a00340cc804329021ed44df8ce30fc60e3c4c089bd190200142e7859d0872)) (q (ReplayFast.packedGroup 4 0x86c05f897f0b3a10e421886a521be077414d400f800208dc00980010006001412b859301461c2c125800f0386020c1e6800b0f5e091c00b811d0c7a43bc29094250c1e18344f0868b0d1a0e5c1b788d7027a229c8a240178642001a007c001000e054c026800b02b2091a003c001046e000400d8001000e092c3ec800e802b01340298090801f000400980a70386083c3a280190029001e000801b001a00040018007001e08e401282ee802b00040e18593010645d2009c00d00020702006c003000200340778609000d0036000801b001a0ac400082c7000208dc000824b0b26033400981c3002a047404285f0802b004c0078809002a0b942e7807f001a03743908088802b173c261804f1b0e4a3c3404013801e0034026803500a606b4034808f0026015c17240138152003400983df07e600ec3ad849509d6150a009c00d009a00d402880930026489c0d180b0801b000400d87d90006000400382ef0002006c11b8001002a001c0538017023a160c00680010e3a38bc0bf824b016e03344a581c2802f00042c98007002a010403281c30106091c0668001002a092c1a680a7041e1dac1e68f3f1bd2232c464801b0e9e1d4465e89e30e3a3b84717808d02fe22dc1154015800208dc00082c7000e005400b4019869a033200bc00101f5) (q (ReplayFast.packedGroup 3 0x3ec0008007001a0014125811f019a021408e801100ee00dc0508727012e019a001c001046e003c00980030002002a009c007001a01340028015005a06b403781270079003e000800306fe091a002c7d90002000c002800b8cb203ba002c001046e004c001800104ae003c0bf859301461c2c125800b023a18f42c1854b0f5e00140e18f111cda278c345868d11da17f47a740058002000c00280a3023a164c066801721de263c4f0810519c600a43e340178002000c002859301460f1c41f8051005203f4a21400b80260004001800d000e095c00780990b26028c385824b005e11b40e1800b019a091c1a685cf0512) (ReplayFast.packedGroup 0 0x90fb2000411b80010b26000c0e1800f04ae))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h32 h44 h46 h52 h53 h58 h59 h63 h64 h76 h84 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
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
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3306,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z897 u84 84),(R Z3906 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1624,(R u46 Z2331 46)⟩,⟨⟨(R u7 Z292 7),Z3472,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,(R Z2484 u110 110)⟩,⟨⟨Z478,Z3639,Z478,Z478⟩,⟨(R Z1292 u58 58),(R Z4042 u84 84),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1918 6),(R u125 Z2728 125)⟩,⟨⟨(R u7 Z691 7),Z3776,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1451 u61 61),Z4111,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2074 57),Z2887⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3922,Z939,Z939⟩,Z1640,(R u46 Z2352 46)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3512,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1126 7),Z3991,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1798,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z525 u76 76),Z3666,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1330,Z4059,Z1330,Z1330⟩,(R u7 Z1968 7),Z2783⟩,⟨⟨(R u71 Z729 71),Z3824,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1505 u32 32),Z4129,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3378,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u52 52),Z3941,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1701,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z382 1),Z3569,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1167,Z4007,Z1167,Z1167⟩,Z1831,Z2613⟩,⟨⟨Z599,Z3716,Z599,Z599⟩,⟨(R Z1373 u123 123),(R Z4077 u32 32),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2004 71),Z2805⟩,⟨⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1530,(R Z4148 u53 53),Z1530,Z1530⟩,Z2205,Z3097⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1053 u69 69),Z3957,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,(R Z2434 u127 127)⟩,⟨⟨Z434,Z3599,Z434,Z434⟩,⟨(R u57 Z1229 57),(R Z4025 u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,Z2674⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3752,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1408,(R Z4094 u32 32),Z1408,Z1408⟩,Z2040,Z2845⟩,⟨⟨Z849,Z3882,Z849,Z849⟩,Z1566,Z2266,(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3310,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z3910,Z902,Z902⟩,Z1628,(R u46 Z2335 46)⟩,⟨⟨(R u7 Z296 7),Z3489,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),(R Z3979 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,(R u57 Z2490 57)⟩,⟨⟨Z490,Z3645,Z490,Z490⟩,⟨Z1306,(R Z4046 u84 84),Z1306,Z1306⟩,(R u6 Z1924 6),Z2753⟩,⟨⟨(R u7 Z700 7),Z3783,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u125 Z1458 125),Z4116,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R u57 Z2081 57),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3333,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z948 u84 84),Z3926,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z3995,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1806,Z2580⟩,⟨⟨Z532,Z3689,Z532,Z532⟩,⟨Z1339,(R Z4064 u32 32),Z1339,Z1339⟩,(R u7 Z1977 7),Z2790⟩,⟨⟨Z739,Z3828,Z739,Z739⟩,⟨Z1511,Z4134,Z1511,Z1511⟩,Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3385,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1015,(R Z3945 u84 84),Z1015,Z1015⟩,Z1710,Z2404⟩,⟨⟨Z391,Z3575,Z391,Z391⟩,⟨(R Z1187 u32 32),Z4011,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1839,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z607,Z3722,Z607,Z607⟩,⟨Z1378,Z4081,Z1378,Z1378⟩,Z2016,Z2813⟩,⟨⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1545,(R Z4153 u53 53),Z1545,Z1545⟩,(R (R Z2220 u105 105) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3433,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1743,(R u46 Z2450 46)⟩,⟨⟨Z443,Z3608,Z443,Z443⟩,⟨(R u57 Z1235 57),(R Z4029 u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,Z2679⟩,⟨⟨(R u6 Z650 6),Z3758,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1426 u76 76) u84 84),(R Z4098 u32 32),(R (R Z1426 u76 76) u84 84),(R (R Z1426 u76 76) u84 84)⟩,Z2048,(R Z2858 u127 127)⟩,⟨⟨Z860,Z3886,Z860,Z860⟩,(R Z1583 u127 127),(R Z2274 u76 76),(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3314 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,(R Z3914 u32 32),Z911,Z911⟩,Z1632,(R u46 Z2340 46)⟩,⟨⟨(R u71 Z302 71),Z3500,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),Z3983,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,(R u57 Z2503 57)⟩,⟨⟨Z500,Z3653,Z500,Z500⟩,⟨(R Z1316 u89 89),Z4051,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1941 70),Z2767⟩,⟨⟨(R u7 Z706 7),Z3789,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1486,Z4120,Z1486,Z1486⟩,(R u46 Z2122 46),Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3341,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z953,(R Z3930 u53 53),Z953,Z953⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z3999,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1822 u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3696,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1347 u59 59),Z4068,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1991 71),Z2794⟩,⟨⟨Z768,Z3835,Z768,Z768⟩,⟨Z1519,Z4138,Z1519,Z1519⟩,Z2188,Z3052⟩⟩,⟨⟨⟨Z164,Z3403,Z164,Z164⟩,⟨Z1031,Z3949,Z1031,Z1031⟩,Z1720,Z2413⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3582,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1210 u84 84),(R Z4017 u76 76),(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1849,Z2630⟩,⟨⟨Z613,Z3737,Z613,Z613⟩,⟨Z1385,(R Z4085 u53 53),Z1385,Z1385⟩,Z2023,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z811 1),Z3874,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u63 Z1550 63),(R Z4158 u53 53),(R u63 Z1550 63),(R u63 Z1550 63)⟩,Z2251,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3439,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1747,Z2468⟩,⟨⟨Z454,Z3613,Z454,Z454⟩,⟨Z1274,(R Z4034 u84 84),Z1274,Z1274⟩,Z1895,Z2687⟩,⟨⟨(R u70 Z664 70),Z3762,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1430,Z4103,Z1430,Z1430⟩,Z2059,Z2869⟩,⟨⟨Z870,Z3898,Z870,Z870⟩,Z1615,(R u46 Z2283 46),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3918,Z921,Z921⟩,Z1636,(R u46 Z2345 46)⟩,⟨⟨(R u71 Z310 71),Z3506,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1118 7),Z3987,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,Z2551⟩,⟨⟨Z519,Z3660,Z519,Z519⟩,⟨(R (R Z1320 u89 89) u122 122),Z4055,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1952 u110 110),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z721 71),Z3816,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1491,Z4125,Z1491,Z1491⟩,(R (R Z2141 u44 44) u58 58),Z2903⟩⟩,⟨⟨⟨Z88,Z3372,Z88,Z88⟩,⟨Z963,Z3934,Z963,Z963⟩,Z1693,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z373 1),Z3563,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4003,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2594⟩,⟨⟨Z580,Z3710,Z580,Z580⟩,⟨Z1365,(R Z4072 u53 53),Z1365,Z1365⟩,(R u71 Z1999 71),Z2801⟩,⟨⟨(R Z786 u76 76),Z3841,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1525,Z4143,Z1525,Z1525⟩,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,(R Z3953 u32 32),Z1041,Z1041⟩,Z1725,(R Z2429 u127 127)⟩,⟨⟨Z427,Z3593,Z427,Z427⟩,⟨(R u57 Z1220 57),(R Z4021 u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1875 u5 5) u53 53),(R Z2643 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3746,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1395,(R Z4090 u32 32),Z1395,Z1395⟩,Z2034,Z2836⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1561,Z4163,Z1561,Z1561⟩,Z2257,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3446,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1076 6),(R Z3969 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,Z2478⟩,⟨⟨(R Z469 u76 76),Z3632,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1283,(R Z4038 u84 84),Z1283,Z1283⟩,(R Z1904 u69 69),(R Z2696 u84 84)⟩,⟨⟨(R u70 Z676 70),Z3769,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1440,Z4107,Z1440,Z1440⟩,Z2063,(R Z2882 u52 52)⟩,⟨⟨Z889,Z3902,Z889,Z889⟩,Z1619,(R u125 Z2318 125),Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3307,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3907,Z898,Z898⟩,Z1625,(R u46 Z2332 46)⟩,⟨⟨(R u7 Z293 7),Z3475,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,(R Z2485 u110 110)⟩,⟨⟨Z480,Z3641,Z480,Z480⟩,⟨(R Z1293 u58 58),(R (R Z4043 u53 53) u84 84),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u46 (R u6 Z1920 6) 46),(R u125 Z2734 125)⟩,⟨⟨(R u7 Z694 7),Z3778,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1452 u61 61),Z4113,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2076 57),Z2888⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3327,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3923,Z942,Z942⟩,(R u1 Z1644 1),(R u46 Z2353 46)⟩,⟨⟨Z315,Z3514,Z315,Z315⟩,⟨(R u7 Z1127 7),Z3992,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨Z528,Z3670,Z528,Z528⟩,⟨Z1333,Z4060,Z1333,Z1333⟩,(R u7 Z1971 7),Z2784⟩,⟨⟨(R u71 Z730 71),Z3825,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1508,Z4130,Z1508,Z1508⟩,(R (R Z2167 u105 105) u122 122),Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3380,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u52 52),Z3942,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1704,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z383 1),Z3570,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1170,Z4008,Z1170,Z1170⟩,Z1833,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3718,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4078,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2005,Z2806⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1531,Z4149,Z1531,Z1531⟩,Z2214,Z3098⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1054 u69 69),Z3958,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1736,Z2435⟩,⟨⟨Z437,Z3602,Z437,Z437⟩,⟨(R u57 Z1231 57),(R Z4026 u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,Z2675⟩,⟨⟨(R u6 Z644 6),Z3754,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1414,(R Z4095 u32 32),Z1414,Z1414⟩,Z2042,(R Z2853 u127 127)⟩,⟨⟨Z854,Z3883,Z854,Z854⟩,Z1571,(R Z2271 u76 76),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3311 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z3911,Z903,Z903⟩,Z1629,(R u46 Z2336 46)⟩,⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1099 70),(R Z3980 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨Z493,Z3647,Z493,Z493⟩,⟨Z1307,Z4048,Z1307,Z1307⟩,(R u46 (R u6 Z1925 6) 46),Z2764⟩,⟨⟨(R u7 Z701 7),Z3784,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u125 Z1469 125),Z4117,(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R u57 Z2083 57),Z2895⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3335,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z949 u84 84),Z3927,(R Z949 u84 84),(R Z949 u84 84)⟩,(R u1 Z1655 1),Z2383⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3521,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),Z3996,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1812,Z2583⟩,⟨⟨Z533,Z3690,Z533,Z533⟩,⟨(R Z1344 u59 59),Z4065,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),Z2791⟩,⟨⟨Z746,Z3829,Z746,Z746⟩,⟨Z1512,(R Z4135 u53 53),Z1512,Z1512⟩,Z2181,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨(R Z1025 u5 5),(R Z3946 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1715,Z2409⟩,⟨⟨(R u65 Z396 65),Z3577,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1189 u32 32),Z4012,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1842,(R Z2620 u59 59)⟩,⟨⟨Z609,Z3724,Z609,Z609⟩,⟨Z1379,Z4082,Z1379,Z1379⟩,Z2017,(R u63 Z2814 63)⟩,⟨⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1546,Z4154,Z1546,Z1546⟩,(R Z2221 u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3434,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),Z3962,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z446,Z3609,Z446,Z446⟩,⟨Z1269,(R Z4030 u76 76),Z1269,Z1269⟩,Z1889,Z2681⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3759,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨(R (R Z1427 u76 76) u84 84),(R Z4099 u32 32),(R (R Z1427 u76 76) u84 84),(R (R Z1427 u76 76) u84 84)⟩,Z2049,Z2859⟩,⟨⟨Z863,Z3895,Z863,Z863⟩,(R Z1584 u127 127),(R Z2275 u76 76),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3915,Z913,Z913⟩,Z1633,(R u46 Z2341 46)⟩,⟨⟨(R u71 Z303 71),Z3501,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z3984,Z1105,Z1105⟩,Z1783,(R Z2511 u53 53)⟩,⟨⟨Z512,Z3654,Z512,Z512⟩,⟨(R (R Z1317 u89 89) u122 122),Z4052,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2768⟩,⟨⟨(R u71 Z714 71),Z3791,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1487,Z4121,Z1487,Z1487⟩,(R u46 Z2124 46),Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3351,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z954,Z3931,Z954,Z954⟩,(R u65 Z1673 65),(R u63 Z2388 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4000,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3703,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1348 u59 59),Z4069,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1993 71),Z2796⟩,⟨⟨Z769,Z3837,Z769,Z769⟩,⟨Z1520,Z4140,Z1520,Z1520⟩,(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3408,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1034,Z3950,Z1034,Z1034⟩,Z1721,Z2415⟩,⟨⟨Z421,Z3583,Z421,Z421⟩,⟨(R Z1212 u84 84),(R Z4018 u76 76),(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1850,Z2639⟩,⟨⟨Z618,Z3742,Z618,Z618⟩,⟨Z1389,Z4086,Z1389,Z1389⟩,Z2025,(R Z2829 u53 53)⟩,⟨⟨Z814,Z3875,Z814,Z814⟩,⟨(R u63 Z1552 63),(R Z4159 u53 53),(R u63 Z1552 63),(R u63 Z1552 63)⟩,Z2252,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3441,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),Z3966,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,Z2469⟩,⟨⟨Z457,Z3620,Z457,Z457⟩,⟨Z1275,(R (R Z4035 u32 32) u84 84),Z1275,Z1275⟩,(R Z1900 u69 69),Z2690⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1431,Z4104,Z1431,Z1431⟩,Z2060,Z2875⟩,⟨⟨Z876,Z3899,Z876,Z876⟩,Z1616,(R u46 Z2285 46),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3919,Z924,Z924⟩,Z1637,(R u46 Z2346 46)⟩,⟨⟨(R u71 Z311 71),Z3508,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1120 7),Z3988,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1794,Z2560⟩,⟨⟨(R Z521 u76 76),Z3661,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1321 u122 122),Z4056,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1958,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1499,Z4126,Z1499,Z1499⟩,Z2158,Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3373,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z3935,Z972,Z972⟩,Z1694,Z2393⟩,⟨⟨(R u1 Z376 1),Z3564,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z4004,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,Z2606⟩,⟨⟨Z586,Z3712,Z586,Z586⟩,⟨(R (R Z1370 u89 89) u123 123),Z4073,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2000 71),Z2802⟩,⟨⟨(R Z787 u76 76),Z3854,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1526,Z4144,Z1526,Z1526⟩,(R Z2196 u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3415,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1043,(R Z3954 u32 32),Z1043,Z1043⟩,Z1727,(R Z2431 u127 127)⟩,⟨⟨Z428,Z3595,Z428,Z428⟩,⟨(R u57 Z1223 57),(R Z4022 u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z633,Z3747,Z633,Z633⟩,⟨(R Z1400 u32 32),(R Z4091 u32 32),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2035,Z2838⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3879,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1562,Z4165,Z1562,Z1562⟩,Z2260,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3469,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1077 6),(R Z3970 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,Z2479⟩,⟨⟨(R Z473 u76 76),Z3633,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1286,(R Z4039 u84 84),Z1286,Z1286⟩,Z1905,(R Z2697 u84 84)⟩,⟨⟨(R Z682 u110 110),Z3773,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1442,(R Z4108 u53 53),Z1442,Z1442⟩,(R u57 Z2067 57),(R Z2883 u64 64)⟩,⟨⟨(R Z892 u84 84),(R Z3903 u76 76),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1620,(R u125 Z2322 125),Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3308,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z3908,Z899,Z899⟩,Z1626,(R u46 Z2333 46)⟩,⟨⟨(R u7 Z294 7),Z3477,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1772,Z2486⟩,⟨⟨Z481,Z3642,Z481,Z481⟩,⟨(R Z1294 u58 58),(R Z4044 u84 84),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1921 6),(R u125 Z2735 125)⟩,⟨⟨(R u7 Z695 7),Z3780,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1453 u61 61),Z4114,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2078 57),Z2889⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3328,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z945 u84 84),Z3924,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u1 Z1649 1),(R u46 Z2354 46)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3515,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z3993,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z529,Z3680,Z529,Z529⟩,⟨Z1334,Z4061,Z1334,Z1334⟩,(R u7 Z1974 7),Z2785⟩,⟨⟨(R u71 Z732 71),Z3826,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1509,Z4132,Z1509,Z1509⟩,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3382,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u52 52),(R Z3943 u76 76),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1705,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z385 1),Z3572,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1176,Z4009,Z1176,Z1176⟩,Z1836,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3719,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,Z2011,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z800 1),Z3862,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1532,Z4150,Z1532,Z1532⟩,(R (R Z2217 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1055 u69 69),Z3959,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1741,(R u46 Z2437 46)⟩,⟨⟨Z440,Z3603,Z440,Z440⟩,⟨(R u57 Z1232 57),(R (R Z4027 u53 53) u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,Z2676⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1422 u76 76) u84 84),(R Z4096 u32 32),(R (R Z1422 u76 76) u84 84),(R (R Z1422 u76 76) u84 84)⟩,Z2043,(R Z2854 u127 127)⟩,⟨⟨Z856,Z3884,Z856,Z856⟩,Z1572,(R Z2272 u76 76),(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3312 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3912,Z905,Z905⟩,Z1630,(R u46 Z2337 46)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3495,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),(R Z3981 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,(R u57 Z2497 57)⟩,⟨⟨Z495,Z3651,Z495,Z495⟩,⟨Z1309,Z4049,Z1309,Z1309⟩,(R u70 Z1935 70),Z2765⟩,⟨⟨(R u7 Z703 7),Z3786,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1475 u89 89),(R Z4118 u53 53),(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2086,Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3337,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z3928,Z950,Z950⟩,(R u1 Z1656 1),Z2384⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3522,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1820 u44 44) u52 52),Z2586⟩,⟨⟨Z548,Z3691,Z548,Z548⟩,⟨(R Z1345 u59 59),Z4066,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1979,Z2792⟩,⟨⟨(R Z760 u32 32),Z3830,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1513,Z4136,Z1513,Z1513⟩,Z2183,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z162,Z3388,Z162,Z162⟩,⟨(R (R Z1027 u5 5) u53 53),Z3947,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1716,Z2410⟩,⟨⟨(R u65 Z399 65),Z3578,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1198,(R (R Z4015 u76 76) u84 84),Z1198,Z1198⟩,Z1847,Z2626⟩,⟨⟨Z610,Z3733,Z610,Z610⟩,⟨Z1383,Z4083,Z1383,Z1383⟩,Z2019,(R u63 Z2815 63)⟩,⟨⟨(R u1 Z808 1),Z3868,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u63 Z1547 63),Z4155,(R u63 Z1547 63),(R u63 Z1547 63)⟩,(R (R Z2222 u105 105) u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3436,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1065 6),Z3963,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1745,Z2466⟩,⟨⟨Z447,Z3610,Z447,Z447⟩,⟨Z1271,(R Z4032 u84 84),Z1271,Z1271⟩,Z1890,Z2684⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3760,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨Z1428,(R Z4100 u32 32),Z1428,Z1428⟩,Z2051,Z2862⟩,⟨⟨Z866,Z3896,Z866,Z866⟩,(R Z1586 u127 127),Z2276,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3916,Z916,Z916⟩,Z1634,(R u46 Z2342 46)⟩,⟨⟨(R u71 Z308 71),Z3503,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z3985,Z1110,Z1110⟩,Z1784,Z2541⟩,⟨⟨Z513,Z3656,Z513,Z513⟩,⟨(R (R Z1318 u89 89) u122 122),Z4053,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨(R u71 Z717 71),Z3792,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1488,Z4123,Z1488,Z1488⟩,Z2126,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3352,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z3932,Z957,Z957⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z368,Z3547,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4001,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3707,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1354,Z4070,Z1354,Z1354⟩,(R u71 Z1994 71),Z2797⟩,⟨⟨Z775,Z3839,Z775,Z775⟩,⟨Z1522,Z4141,Z1522,Z1522⟩,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3410,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,Z1722,Z2419⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨(R Z1214 u84 84),(R (R Z4019 u32 32) u76 76),(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1851,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z619,Z3743,Z619,Z619⟩,⟨Z1390,Z4087,Z1390,Z1390⟩,Z2028,Z2833⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u63 Z1553 63),(R Z4160 u53 53),(R u63 Z1553 63),(R u63 Z1553 63)⟩,Z2254,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3443,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2470⟩,⟨⟨Z466,Z3621,Z466,Z466⟩,⟨Z1277,(R Z4036 u84 84),Z1277,Z1277⟩,(R Z1901 u69 69),Z2694⟩,⟨⟨(R u70 Z670 70),Z3765,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1434,Z4105,Z1434,Z1434⟩,Z2061,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z878,Z3900,Z878,Z878⟩,Z1617,(R Z2302 u61 61),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z3920,Z935,Z935⟩,Z1638,(R u46 Z2348 46)⟩,⟨⟨(R u71 Z312 71),Z3509,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1122 7),(R Z3989 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z522 u76 76),Z3663,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1322,Z4057,Z1322,Z1322⟩,(R u7 Z1965 7),Z2780⟩,⟨⟨(R u71 Z726 71),Z3818,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1500,(R Z4127 u53 53),Z1500,Z1500⟩,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3375,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z3936,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1695,(R u63 Z2394 63)⟩,⟨⟨(R u1 Z377 1),Z3566,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,(R Z4005 u53 53),Z1158,Z1158⟩,Z1828,Z2607⟩,⟨⟨Z590,Z3713,Z590,Z590⟩,⟨(R (R Z1371 u89 89) u123 123),Z4074,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2002 71),Z2803⟩,⟨⟨(R Z791 u76 76),Z3858,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1528,Z4145,Z1528,Z1528⟩,Z2201,Z3095⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3417,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1045,Z3955,Z1045,Z1045⟩,Z1730,(R Z2432 u127 127)⟩,⟨⟨Z431,Z3596,Z431,Z431⟩,⟨(R u57 Z1225 57),(R Z4023 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1877 u5 5) u53 53),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1402,(R Z4092 u32 32),Z1402,Z1402⟩,Z2038,Z2839⟩,⟨⟨Z845,Z3880,Z845,Z845⟩,Z1563,Z2261,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3470,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1084,Z3971,Z1084,Z1084⟩,Z1760,(R Z2482 u110 110)⟩,⟨⟨Z474,Z3635,Z474,Z474⟩,⟨Z1290,(R Z4040 u84 84),Z1290,Z1290⟩,(R u46 (R u6 Z1914 6) 46),(R Z2698 u84 84)⟩,⟨⟨Z686,Z3774,Z686,Z686⟩,⟨Z1445,Z4109,Z1445,Z1445⟩,(R u57 Z2070 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z894 u84 84),(R Z3904 u76 76),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1621,(R (R Z2324 u105 105) u110 110),Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3309,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,Z3909,Z900,Z900⟩,Z1627,(R u46 Z2334 46)⟩,⟨⟨(R u7 Z295 7),Z3479,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,(R Z2487 u110 110)⟩,⟨⟨Z484,Z3644,Z484,Z484⟩,⟨(R Z1295 u58 58),(R Z4045 u84 84),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u46 (R u6 Z1923 6) 46),(R Z2749 u113 113)⟩,⟨⟨(R u7 Z697 7),Z3782,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1454 u61 61),Z4115,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2080 57),Z2890⟩⟩,⟨⟨⟨Z35,Z3331,Z35,Z35⟩,⟨(R Z947 u84 84),Z3925,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1650 1),(R u46 Z2355 46)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3517,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z3994,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1803,Z2579⟩,⟨⟨Z530,Z3684,Z530,Z530⟩,⟨Z1336,Z4063,Z1336,Z1336⟩,(R u7 Z1976 7),Z2786⟩,⟨⟨Z735,Z3827,Z735,Z735⟩,⟨Z1510,Z4133,Z1510,Z1510⟩,(R (R Z2169 u110 110) u122 122),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3384,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,(R Z3944 u76 76),Z1004,Z1004⟩,Z1707,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z386 1),Z3574,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1184 u32 32),Z4010,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1837,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z604 u5 5),Z3721,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1377,Z4080,Z1377,Z1377⟩,Z2014,Z2812⟩,⟨⟨(R u1 Z802 1),Z3863,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1534,Z4151,Z1534,Z1534⟩,(R (R Z2219 u105 105) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3432,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1056 u69 69),Z3960,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1742,(R u46 Z2439 46)⟩,⟨⟨Z442,Z3606,Z442,Z442⟩,⟨(R u57 Z1234 57),(R Z4028 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,Z2678⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3757,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨(R (R Z1425 u76 76) u84 84),(R (R Z4097 u32 32) u53 53),(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,Z2045,(R Z2856 u127 127)⟩,⟨⟨Z858,Z3885,Z858,Z858⟩,(R Z1582 u127 127),(R Z2273 u76 76),(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3313 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,(R Z3913 u32 32),Z907,Z907⟩,Z1631,(R u46 Z2339 46)⟩,⟨⟨(R u71 Z301 71),Z3498,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),(R Z3982 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨Z496,Z3652,Z496,Z496⟩,⟨Z1312,(R Z4050 u32 32),Z1312,Z1312⟩,(R u70 Z1938 70),Z2766⟩,⟨⟨(R u7 Z704 7),Z3787,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1481,Z4119,Z1481,Z1481⟩,Z2117,Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3339,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,(R Z3929 u53 53),Z952,Z952⟩,Z1661,(R u63 Z2385 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3524,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z3998,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1821 u44 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z549 u44 44),Z3694,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1346 u59 59),Z4067,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1988 71),Z2793⟩,⟨⟨(R Z763 u32 32),Z3833,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1518,Z4137,Z1518,Z1518⟩,Z2185,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z163,Z3390,Z163,Z163⟩,⟨(R (R Z1028 u5 5) u53 53),Z3948,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1718,Z2412⟩,⟨⟨(R u65 Z405 65),Z3579,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1204,(R Z4016 u76 76),Z1204,Z1204⟩,Z1848,Z2627⟩,⟨⟨Z612,Z3735,Z612,Z612⟩,⟨Z1384,Z4084,Z1384,Z1384⟩,Z2022,(R u63 Z2823 63)⟩,⟨⟨(R u1 Z809 1),Z3873,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u63 Z1549 63),Z4156,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2250,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3437,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1067 6),Z3964,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2467⟩,⟨⟨Z453,Z3611,Z453,Z453⟩,⟨Z1272,(R Z4033 u84 84),Z1272,Z1272⟩,Z1892,Z2685⟩,⟨⟨(R u70 Z661 70),Z3761,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1429,Z4102,Z1429,Z1429⟩,Z2054,Z2863⟩,⟨⟨Z868,Z3897,Z868,Z868⟩,Z1614,(R u46 Z2280 46),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3917,Z919,Z919⟩,Z1635,(R u46 Z2343 46)⟩,⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1116 7),Z3986,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,Z2548⟩,⟨⟨Z516,Z3658,Z516,Z516⟩,⟨(R (R Z1319 u89 89) u122 122),Z4054,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2771⟩,⟨⟨(R u71 Z720 71),Z3813,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1490,Z4124,Z1490,Z1490⟩,(R u46 Z2135 46),Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3353,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z3933,Z962,Z962⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2390 63)⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4002,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1825 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3708,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1356,Z4071,Z1356,Z1356⟩,(R u71 Z1997 71),Z2800⟩,⟨⟨Z781,Z3840,Z781,Z781⟩,⟨Z1523,(R Z4142 u53 53),Z1523,Z1523⟩,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,Z1724,Z2421⟩,⟨⟨Z425,Z3591,Z425,Z425⟩,⟨(R Z1215 u84 84),(R Z4020 u76 76),(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1863,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3745,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1391,Z4088,Z1391,Z1391⟩,Z2033,Z2835⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1555 u32 32),Z4162,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2255,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3445,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1074 6),Z3968,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2471⟩,⟨⟨(R Z468 u76 76),Z3627,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1280,(R Z4037 u84 84),Z1280,Z1280⟩,(R Z1902 u69 69),(R Z2695 u84 84)⟩,⟨⟨(R u70 Z673 70),Z3767,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1436,Z4106,Z1436,Z1436⟩,Z2062,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z880,Z3901,Z880,Z880⟩,Z1618,(R u125 Z2316 125),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3323,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z3921,Z937,Z937⟩,Z1639,(R u46 Z2351 46)⟩,⟨⟨(R u71 Z313 71),Z3510,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1124 7),(R Z3990 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1796,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z524 u76 76),Z3665,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1328,(R Z4058 u53 53),Z1328,Z1328⟩,(R u7 Z1967 7),Z2782⟩,⟨⟨(R u71 Z727 71),Z3823,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1502 u32 32),Z4128,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2165 u105 105) u110 110),Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3376,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z974 u52 52),Z3940,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1696,Z2395⟩,⟨⟨(R u1 Z379 1),Z3568,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,(R Z4006 u53 53),Z1163,Z1163⟩,Z1830,Z2610⟩,⟨⟨Z596,Z3715,Z596,Z596⟩,⟨(R (R Z1372 u89 89) u123 123),Z4075,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2804⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,⟨Z1529,Z4147,Z1529,Z1529⟩,Z2203,Z3096⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3422,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1051 u69 69),Z3956,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,(R Z2433 u127 127)⟩,⟨⟨Z433,Z3598,Z433,Z433⟩,⟨(R u57 Z1226 57),(R Z4024 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3750,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1405,(R Z4093 u32 32),Z1405,Z1405⟩,Z2039,Z2844⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1565,Z2263,Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3471,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z3972,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,(R Z2483 u110 110)⟩,⟨⟨Z477,Z3637,Z477,Z477⟩,⟨(R Z1291 u58 58),(R Z4041 u84 84),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1915 6),(R Z2699 u84 84)⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1450 u61 61),Z4110,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z895 u84 84),(R Z3905 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1623,(R u46 Z2330 46),Z3305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
