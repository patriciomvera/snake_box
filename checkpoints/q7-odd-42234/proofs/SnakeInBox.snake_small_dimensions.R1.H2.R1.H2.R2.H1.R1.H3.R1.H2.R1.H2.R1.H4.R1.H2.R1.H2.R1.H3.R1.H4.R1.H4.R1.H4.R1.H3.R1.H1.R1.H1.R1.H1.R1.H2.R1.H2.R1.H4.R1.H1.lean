import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2460611 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956185273) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 3383707) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 8265118743802991411352)) (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824393) (lf 15704580202) (lf 97318121824393) (lf 97318121824393)) (lf 98531217821735768159698950) (lf 52232909938767)) (node (node (lf 6641530511650192507012) (lf 3178809) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 630859) (lf 13134550210374361710628)) (node (node (lf 981886983818403986) (lf 3277151) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639529) (lf 15704342628) (lf 8120639529) (lf 8120639529)) (lf 6107586627) (lf 8389533803))) (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 12483338298) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969377509408) (lf 999920078253801626)) (node (node (lf 1695879) (lf 3408153) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 13422960712) (lf 58827831894059) (lf 58827831894059)) (lf 40136939708425) (lf 1008928926708973726)) (node (node (lf 14429642899) (lf 3391811) (lf 14429642899) (lf 14429642899)) (node (lf 797232803100295312) (lf 123157785346106) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436465223) (lf 130857387475110)) (node (node (lf 10805813397) (lf 3457381) (lf 10805813397) (lf 10805813397)) (lf 34638710399027) (lf 121510330671253) (lf 1957999))) (node (node (node (lf 1122439) (lf 141304224686305) (lf 1122439) (lf 1122439)) (node (lf 10846892702916925472774) (lf 15704563818) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 46734143692867) (lf 68725718556749)) (node (node (lf 1812111379) (lf 3457315) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 16107315312) (lf 3288703019) (lf 3288703019)) (lf 128106595147913) (lf 123710025179345)) (node (node (lf 88520954929301) (lf 3539273) (lf 88520954929301) (lf 88520954929301)) (node (lf 93089501971846011145191444) (lf 138551887888456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040845519) (lf 66527500738601)) (node (node (lf 6375858207) (lf 3211631) (lf 6375858207) (lf 6375858207)) (lf 4094124061) (lf 1540282755446259734) (lf 132507192058031))) (node (node (node (lf 237573) (lf 3350935) (lf 237573) (lf 237573)) (node (lf 22542605918217) (lf 12482723847) (lf 22542605918217) (lf 22542605918217)) (lf 918844288368394372) (lf 139103322218701)) (node (node (lf 46731190509587) (lf 3244331) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (lf 12175256455500821782594) (lf 6778806339)) (node (node (lf 7969822190145161576584) (lf 3539285) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819308695) (lf 136353804124246) (lf 12819308695) (lf 12819308695)) (lf 123709085556937) (lf 1117024664621465800)) (node (node (lf 6509830175) (lf 3375481) (lf 6509830175) (lf 6509830175)) (lf 139100906021045) (lf 123709622509769) (lf 1153054011731804336)))) (node (node (node (node (lf 548871) (lf 140754200363192) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 1106053) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 1794139)) (node (node (lf 253959) (lf 3293455) (lf 253959) (lf 253959)) (node (lf 128104984289445) (lf 16644104312) (lf 128104984289445) (lf 128104984289445)) (lf 118211393167559) (lf 6376087583)) (node (node (lf 47830433718291) (lf 3506491) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 61029808136231)) (node (node (lf 4093878299) (lf 3408225) (lf 4093878299) (lf 4093878299)) (node (lf 12416622761) (lf 128658296356966) (lf 12416622761) (lf 12416622761)) (lf 51132995625029) (lf 8389484621))) (node (node (node (lf 73733) (lf 16980353213) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 14228168788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 927837191354318982) (lf 3522841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 14362484822) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12101424440460528091144) (lf 1843297)) (node (node (lf 18143619768341) (lf 3195205) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 131953878499386) (lf 3557187603) (lf 3557187603)) (lf 6375989323) (lf 57731273498697)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (lf 34638576115739) (lf 118761551593620) (lf 7584211023))) (node (node (node (lf 1122313) (lf 141304157569248) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 16644087928) (lf 11342766243) (lf 11342766243)) (lf 55531042021443) (lf 105181121517887267174711324)) (node (node (lf 3422740499) (lf 3211559) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 16912621692) (lf 4094042157) (lf 4094042157)) (lf 128107668971721) (lf 141302345490593)) (node (node (lf 119307817394327) (lf 3342667) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464594523139899412) (lf 14227898452) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62128917192783) (lf 62129453998121)) (node (node (lf 12819112095) (lf 3408241) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 119311441649815) (lf 1076488969238724782))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 14227767303) (lf 57727649128485) (lf 57727649128485)) (lf 1630279) (lf 8265136760400524181660)) (node (node (lf 46732801155093) (lf 3211569) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 102265856147496) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 6913024035)) (node (node (lf 50031738740763) (lf 3473751) (lf 50031738740763) (lf 50031738740763)) (node (lf 12752191638) (lf 126458467762266) (lf 12752191638) (lf 12752191638)) (lf 8265082710607389065360) (lf 1117024664621220008)) (node (node (lf 6509830169) (lf 3473785) (lf 6509830169) (lf 6509830169)) (lf 139100905971869) (lf 119311441666201) (lf 1153054011328954544)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153058409375531192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 4228325425) (lf 51133398278171)) (node (node (lf 647199) (lf 3195157) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 123710025195735)) (node (node (lf 10256777031044682629126) (lf 3375425) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7583703087) (lf 128654940913716) (lf 7583703087) (lf 7583703087)) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (node (lf 16711622825) (lf 131957099724906) (lf 16711622825) (lf 16711622825)) (lf 1531274456545771588) (lf 7584129069))) (node (node (node (lf 1122437) (lf 901214) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 14630821978) (lf 99517413531813) (lf 99517413531813)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 15033573472) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614661) (lf 53332555735073)) (node (node (lf 31338296188951) (lf 3211591) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 62129454243881)) (node (node (lf 2214846487) (lf 3539303) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 52232641470535) (lf 61030076833839))) (node (node (node (lf 79791760605864921497911300) (lf 3195139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503532199) (lf 1187847) (lf 15503532199) (lf 15503532199)) (lf 55531042086981) (lf 139103322218715)) (node (node (lf 82814444134824463330082835) (lf 3375401) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499757) (lf 109961363914776) (lf 499757) (lf 499757)) (lf 8560262138234951729288) (lf 9445746397716005191888)) (node (node (lf 101715094446217) (lf 3342673) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192777) (lf 132506789404841)) (node (node (lf 14966579355) (lf 3506545) (lf 14966579355) (lf 14966579355)) (lf 4094074909) (lf 122060287959190) (lf 13577312605488242360368))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 89464347790445215167578120) (lf 14630469639) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630151028807) (lf 1826911)) (node (node (lf 83418980840616371454885892) (lf 3277107) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243495) (lf 119858042454056) (lf 4228243495) (lf 4228243495)) (lf 129206509461699) (lf 57731139264549)) (node (node (lf 10404369013426366930962) (lf 3391835) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (lf 5839167571) (lf 7449960491)) (node (node (lf 123705863938201) (lf 3219847) (lf 123705863938201) (lf 123705863938201)) (lf 1135011022429847708) (lf 123709622493337) (lf 203416228479026)))) (node (node (node (node (lf 1204359) (lf 1925339) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 11275378728) (lf 55528088969251) (lf 55528088969251)) (lf 11806195463340117327904) (lf 12765570287955624935450)) (node (node (lf 1433745) (lf 3211543) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486430125394151096454) (lf 123710025162911)) (node (node (lf 118208171548823) (lf 3506497) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 109963645616186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832738501) (lf 130857454854342)) (node (node (lf 85837127663781805736280084) (lf 3342691) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614280857) (lf 138554572243056) (lf 136901614280857) (lf 136901614280857)) (lf 1531274456545656852) (lf 8389435437))) (node (node (node (lf 73735) (lf 7382745150) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1089636) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 68725987057749)) (node (node (lf 1450129) (lf 3211553) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 15436226662) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013063) (lf 1585320401457250336)) (node (node (lf 10330428900450345598996) (lf 3408201) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834773) (lf 126457259802696) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 66528037642341)) (node (node (lf 4228112411) (lf 3244397) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 1540282755446358086) (lf 7449927727))) (node (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15503581351) (lf 11274616839) (lf 15503581351) (lf 15503581351)) (lf 112713432342723) (lf 121510733455517)) (node (node (lf 84672462880915) (lf 3506473) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 123155503644696) (lf 11879686309) (lf 11879686309)) (lf 58829979623499) (lf 9445746397715736690848)) (node (node (lf 6789122479188201341064) (lf 3391829) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167217803412) (lf 14362116182) (lf 101167217803412) (lf 101167217803412)) (lf 114912858317001) (lf 136905372803273)) (node (node (lf 8191210140627843104918) (lf 3473779) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 123709622509781) (lf 141303419314385))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 819207) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883331) (lf 6510338135)) (node (node (lf 99516339658901) (lf 3424565) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (lf 1053962173263995074) (lf 7047258181)) (node (node (lf 120407194820755) (lf 3195229) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638497305) (lf 131956428636256) (lf 31339638497305) (lf 31339638497305)) (lf 50033618214979) (lf 61030076801067)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 136904298930377) (lf 25233924152))))) (node (node (node (node (node (lf 286725) (lf 141303956054201) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 57349) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 9150593986187843240088)) (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 16107044871) (lf 128104984289447) (lf 128104984289447)) (lf 113812943986883) (lf 6376087639)) (node (node (lf 7822122132367603810436) (lf 3359035) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 1892455)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 16107044964) (lf 8120639513) (lf 8120639513)) (lf 6107586579) (lf 8389484645))) (node (node (node (lf 1597603) (lf 8389369917) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 13422362629) (lf 55528894341157) (lf 55528894341157)) (lf 1441184869865881632) (lf 1810525)) (node (node (lf 1433759) (lf 3424537) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 44535120453641) (lf 1008928926708908190)) (node (node (lf 14429708439) (lf 3457347) (lf 14429708439) (lf 14429708439)) (node (lf 1080961229026328720) (lf 12483067962) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6376005711) (lf 1908841)) (node (node (lf 12684894365) (lf 3506533) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 120960776315076) (lf 62129856929895))) (node (node (node (lf 1237127) (lf 141303956250849) (lf 1237127) (lf 1237127)) (node (lf 10847144907794660253702) (lf 16107044869) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 55530236715075) (lf 68725718556701)) (node (node (lf 3422724115) (lf 3227941) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 16643981329) (lf 3020251173) (lf 3020251173)) (lf 128107132035269) (lf 141302345490649)) (node (node (lf 101715094462613) (lf 3162443) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782372) (lf 117661971955796) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8781650092566125297862) (lf 57731139051561)) (node (node (lf 86441664369572614550798358) (lf 3285391) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107771) (lf 12617996332616565440534) (lf 131407411994831))) (node (node (node (lf 368645) (lf 3416479) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 12483354682) (lf 26940786663433) (lf 26940786663433)) (lf 954873085387358340) (lf 139103322218653)) (node (node (lf 46732801122323) (lf 3260715) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 136349643374616) (lf 3288719403) (lf 3288719403)) (lf 12175328513094859710530) (lf 6778806307)) (node (node (lf 7969822190145161560200) (lf 3359063) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416508055) (lf 138552827412566) (lf 12416508055) (lf 12416508055)) (lf 132505178579145) (lf 1117024664621465768)) (node (node (lf 2214830105) (lf 3408249) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 136904298930391) (lf 1085498367650955440)))) (node (node (node (node (lf 286739) (lf 140754200232120) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 139269) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228358201) (lf 52233044189267)) (node (node (lf 385031) (lf 3326223) (lf 385031) (lf 385031)) (node (lf 128104447385737) (lf 16912449543) (lf 128104447385737) (lf 128104447385737)) (lf 127007486189767) (lf 6376054863)) (node (node (lf 47830836387863) (lf 3522875) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 630853) (lf 13208364209916567371846)) (node (node (lf 6241361947) (lf 3440993) (lf 6241361947) (lf 6241361947)) (node (lf 12416622745) (lf 131956831289446) (lf 12416622745) (lf 12416622745)) (lf 51132995624981) (lf 8389484589))) (node (node (node (lf 172037) (lf 141304224522429) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 14362001413) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 14630469649) (lf 96218878664867) (lf 96218878664867)) (lf 12101532526851584983048) (lf 53332690051153)) (node (node (lf 13745439023113) (lf 3227973) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 136351925076026) (lf 3959840803) (lf 3959840803)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (lf 34638576050203) (lf 120960574849172) (lf 7584210991))) (node (node (node (lf 40134926082057) (lf 141303889133792) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 16912449541) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 105181121531399715324264476)) (node (node (lf 5570224147) (lf 3227943) (lf 5570224147) (lf 5570224147)) (node (lf 401453) (lf 92369177608216) (lf 401453) (lf 401453)) (lf 8560262142083443769540) (lf 123709890961617)) (node (node (lf 101715094462601) (lf 3178833) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363464596172608667668) (lf 126458065109076) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750395977) (lf 66527500509225)) (node (node (lf 14966595743) (lf 3441009) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 122609976533143) (lf 1974385))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 57727649128457) (lf 14228185172) (lf 57727649128457) (lf 57727649128457)) (lf 47833655337027) (lf 9298167940976811278492)) (node (node (lf 46732801187861) (lf 3309873) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 50031738707987) (lf 3490135) (lf 50031738707987) (lf 50031738707987)) (node (lf 12349390998) (lf 128657491050586) (lf 12349390998) (lf 12349390998)) (lf 8855378520966094717072) (lf 1925227)) (node (node (lf 87046200935750735069642768) (lf 3506553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 851282596235411612) (lf 136903762043033) (lf 811091)))) (node (node (node (node (lf 1204357) (lf 2072811) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 10200743941) (lf 93469629776035) (lf 93469629776035)) (lf 4228325409) (lf 52232909905947)) (node (node (lf 647215) (lf 3227925) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044291) (lf 123710025195727)) (node (node (lf 10268893331) (lf 3408193) (lf 10268893331) (lf 10268893331)) (node (lf 3288703017) (lf 131953475846196) (lf 3288703017) (lf 3288703017)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 4093878293) (lf 3539297) (lf 4093878293) (lf 4093878293)) (node (lf 16711622809) (lf 136355146301546) (lf 16711622809) (lf 16711622809)) (lf 1531274456545771540) (lf 8389533773))) (node (node (node (lf 1220741) (lf 901182) (lf 1220741) (lf 1220741)) (node (lf 774711505958748292) (lf 15033171973) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644359235) (lf 68725718605901)) (node (node (lf 663569) (lf 3522845) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 819217) (lf 129204361715875) (lf 129204361715875)) (lf 119310502125765) (lf 1585320401457348688)) (node (node (lf 18143619751945) (lf 3227975) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638579237) (lf 119860189937736) (lf 31339638579237) (lf 31339638579237)) (lf 14027448519) (lf 66527500755017)) (node (node (lf 4228128799) (lf 3391851) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 52232641470487) (lf 7449960527))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419427) (lf 1187975) (lf 11745419427) (lf 11745419427)) (lf 97926090784102505085681668) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769480) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 3162451) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163456660) (lf 138552693194836) (lf 846777897163456660) (lf 846777897163456660)) (lf 101553310987325458780586000) (lf 136904835915977)) (node (node (lf 12819095703) (lf 3359091) (lf 12819095703) (lf 12819095703)) (lf 8389107765) (lf 118761685827734) (lf 132507192074417))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 89464347826474012186542088) (lf 14630838362) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687899719) (lf 53332690034775)) (node (node (lf 99516071190675) (lf 3309875) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 6778806341)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639465) (lf 15033204832) (lf 3825639465) (lf 3825639465)) (lf 6107603027) (lf 7181459531)) (node (node (lf 725166411895472272) (lf 3375485) (lf 725166411895472272) (lf 725166411895472272)) (lf 1135011022027194524) (lf 136903762026697) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 1925307) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 12080021509) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969646010416) (lf 12765561280206010400794)) (node (node (lf 1695889) (lf 3227927) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 12482723857) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 14429659287) (lf 3522881) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (lf 990906280989769924) (lf 130857454854310)) (node (node (lf 10805813403) (lf 3375461) (lf 10805813403) (lf 10805813403)) (node (lf 136901614182553) (lf 138555109113976) (lf 136901614182553) (lf 136901614182553)) (lf 121510599237829) (lf 13429734147099646853164))) (node (node (node (lf 188423) (lf 7382745150) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 15435874309) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 53332555767837)) (node (node (lf 1712273) (lf 3277089) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 15704342545) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107132035271) (lf 1585320401323032608)) (node (node (lf 10330428896601853558792) (lf 3424585) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 29140480991253) (lf 128656283091016) (lf 29140480991253) (lf 29140480991253)) (lf 16040714443) (lf 62129454227529)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 12617996332616565440534) (lf 110620845065368920025317422))) (node (node (node (lf 237585) (lf 3285391) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 11275395112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111478853827) (lf 123709890928845)) (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 10201366552) (lf 12685025453) (lf 12685025453)) (lf 50033081278531) (lf 9445746396616225063072)) (node (node (lf 7969714099905612644488) (lf 3424597) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366241058964) (lf 126458199326806) (lf 103366241058964) (lf 103366241058964)) (lf 123709085573321) (lf 136905372803241)) (node (node (lf 1318945) (lf 3506547) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 119311441764553) (lf 141303419314353))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 15435874311) (lf 92919941079177) (lf 92919941079177)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 117108525703317) (lf 3473717) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 1053962173398212802) (lf 7047258149)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119913) (lf 136354475212896) (lf 66524279119913) (lf 66524279119913)) (lf 6107619411) (lf 13355938164155175485482)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 516155) (lf 123709622395033) (lf 206716307046456))))) (node (node (node (node (node (lf 155655) (lf 136904835801273) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 1105925) (lf 3422871587) (lf 3422871587)) (lf 12819325103) (lf 9150562459341049888920)) (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 16107233392) (lf 128105521160359) (lf 128105521160359)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 7822230220957683957892) (lf 3391803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 61029942616135)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (node (lf 66524279021593) (lf 16643981412) (lf 66524279021593) (lf 66524279021593)) (lf 102157552558725185994768402) (lf 7181475917))) (node (node (node (lf 873787397950718084) (lf 208915598639164) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 13422862408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1597507) (lf 53332555817045)) (node (node (lf 1695903) (lf 3473689) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 14228267092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 57729796874309) (lf 1008928926440472734)) (node (node (lf 7895918115861830975622) (lf 3490115) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (lf 7449747535) (lf 62129454243941)) (node (node (lf 14832378013) (lf 3539301) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 990910679573102740) (lf 7584211051))) (node (node (node (lf 1368199) (lf 141304157634800) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 16107217008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734412128323) (lf 105180088500219139439820828)) (node (node (lf 5570207763) (lf 3309861) (lf 5570207763) (lf 5570207763)) (node (lf 368683) (lf 16644186232) (lf 368683) (lf 368683)) (lf 128107668906181) (lf 141302345490641)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782356) (lf 119860995244116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1712209) (lf 66528037642313)) (node (node (lf 10805829787) (lf 3309935) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 122610110881991) (lf 131407411994799))) (node (node (node (lf 630789) (lf 3449251) (lf 630789) (lf 630789)) (node (lf 57727649128487) (lf 13422362631) (lf 57727649128487) (lf 57727649128487)) (lf 954875284410613892) (lf 139103053717709)) (node (node (lf 29139004497941) (lf 3309867) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 138548666662936) (lf 3288719399) (lf 3288719399)) (lf 12175328519692063703115) (lf 7181492323)) (node (node (lf 1269787) (lf 3408215) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 123159932829786) (lf 12819161239) (lf 12819161239)) (lf 132506252353741) (lf 1080992019110232232)) (node (node (lf 53328528777241) (lf 3424633) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 123709622509721) (lf 1153054011731607728)))) (node (node (node (node (lf 548883) (lf 136904768684216) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1187845) (lf 11208532131) (lf 11208532131)) (lf 4228358193) (lf 52233044189259)) (node (node (lf 647175) (lf 3490067) (lf 647175) (lf 647175)) (node (lf 101716705222793) (lf 16912539772) (lf 101716705222793) (lf 101716705222793)) (lf 127008023060679) (lf 6376054815)) (node (node (lf 10256524826167014998022) (lf 3277117) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 12080414772) (lf 1450033) (lf 1450033)) (lf 761933) (lf 13208364209916567371814)) (node (node (lf 2214830101) (lf 3473761) (lf 2214830101) (lf 2214830101)) (node (lf 16711622837) (lf 136354877866086) (lf 16711622837) (lf 16711622837)) (lf 46734814781461) (lf 8389533797))) (node (node (node (lf 303109) (lf 140754468700348) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 12101532530700077023240) (lf 53332690051105)) (node (node (lf 31337759301653) (lf 3342661) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840787) (lf 138550948364346) (lf 3959840787) (lf 3959840787)) (lf 6375989319) (lf 66528037642343)) (node (node (lf 1302559) (lf 3457383) (lf 1302559) (lf 1302559)) (lf 32439015923739) (lf 990910679573102740) (lf 7449960551))) (node (node (node (lf 79790579942186610048679940) (lf 3162371) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745435815) (lf 16912523388) (lf 11745435815) (lf 11745435815)) (lf 55530505183301) (lf 123709890978005)) (node (node (lf 3422773267) (lf 3260711) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 98966247473176) (lf 4094009381) (lf 4094009381)) (lf 7969930299079227113608) (lf 141302345474265)) (node (node (lf 119309428007063) (lf 3211601) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447589) (lf 128657088397396) (lf 103916265447589) (lf 103916265447589)) (lf 62127843418185) (lf 136905372803303)) (node (node (lf 10671579287) (lf 3457393) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 122060287959238) (lf 7584211025))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 14362001415) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 9298154428528259072156)) (node (node (lf 83417800140907063963435012) (lf 3195187) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 7181459491)) (node (node (lf 10404224882845128286226) (lf 3539287) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465954029718) (lf 131956025983066) (lf 104465954029718) (lf 104465954029718)) (lf 8855446076609906966672) (lf 7449960547)) (node (node (lf 123705863954589) (lf 3539321) (lf 123705863954589) (lf 123705863954589)) (lf 1135011022429913260) (lf 123709622493385) (lf 811059)))) (node (node (node (node (lf 1335429) (lf 2072795) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 10201636888) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 12765570287955625001034)) (node (node (lf 9961593105864873607174) (lf 3277077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023109831) (lf 123710025195679)) (node (node (lf 118207768879251) (lf 3440961) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703085) (lf 136351522422836) (lf 7583703085) (lf 7583703085)) (lf 14027432133) (lf 128108608413863)) (node (node (lf 6241361941) (lf 3260771) (lf 6241361941) (lf 6241361941)) (node (lf 101716973658265) (lf 138554169589866) (lf 101716973658265) (lf 101716973658265)) (lf 1531270608053633044) (lf 8389533741))) (node (node (node (lf 1351813) (lf 770110) (lf 1351813) (lf 1351813)) (node (lf 810742502000967812) (lf 15033475168) (lf 810742502000967812) (lf 810742502000967812)) (lf 97322144410151951708749891) (lf 68725718605853)) (node (node (lf 1187977) (lf 3522847) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 1187940) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147973) (lf 1585320401457348640)) (node (node (lf 31338296188949) (lf 3342663) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638579221) (lf 123158724870216) (lf 31339638579221) (lf 31339638579221)) (lf 14966989007) (lf 66527500754985)) (node (node (lf 6375612447) (lf 3178861) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 47834326425623) (lf 7449960495))) (node (node (node (lf 6198790635083801870468) (lf 3227907) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 10200743943) (lf 127005338427555) (lf 127005338427555)) (lf 97926681079912863791333380) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443753096) (lf 9445746397716005191840)) (node (node (lf 101715631349897) (lf 3227987) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366442524836) (lf 119861129461846) (lf 103366442524836) (lf 103366442524836)) (lf 101553901283135817486237712) (lf 136904835915945)) (node (node (lf 14966579351) (lf 3391859) (lf 14966579351) (lf 14966579351)) (lf 8389107757) (lf 999917878962077846) (lf 141303419363537))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582280) (lf 15033171975) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47834057990211) (lf 6510338139)) (node (node (lf 117108257235091) (lf 3375413) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 11275108392) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 6778806309)) (node (node (lf 120407060603027) (lf 3539291) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825639449) (lf 126458870415456) (lf 3825639449) (lf 3825639449)) (lf 5704933443) (lf 7181459499)) (node (node (lf 1008894837821505680) (lf 3391869) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1564735) (lf 119311307448473) (lf 25233924200)))) (node (node (node (node (lf 1597575) (lf 1794235) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 12080685108) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969646010400) (lf 12765570287405265141786)) (node (node (lf 1302663) (lf 3277079) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 12483436602) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 122610245099679)) (node (node (lf 10671546515) (lf 3547567) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 117660227125306) (lf 132503030849705) (lf 132503030849705)) (lf 1695823) (lf 127558852591782)) (node (node (lf 10537361557) (lf 3391845) (lf 10537361557) (lf 10537361557)) (lf 1116994424494424216) (lf 121510599237781) (lf 13429788193594112835628))) (node (node (node (lf 319495) (lf 141304224751857) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 111063963566275) (lf 68725987057741)) (node (node (lf 1204243) (lf 3326241) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 15704662122) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455614601) (lf 123710025212113)) (node (node (lf 10330428900450345598984) (lf 3457353) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638464533) (lf 131954818023496) (lf 31339638464533) (lf 31339638464533)) (lf 14966972615) (lf 62129454227497)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 1540282755446358038) (lf 132507192090855))) (node (node (node (lf 368657) (lf 3293443) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 12080021511) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 139103322218709)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 6913040483)) (node (node (lf 7969822190145161576596) (lf 3473749) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 128657222615126) (lf 846777897163456660) (lf 846777897163456660)) (lf 132505178595529) (lf 132506789159081)) (node (node (lf 2214846489) (lf 3539315) (lf 2214846489) (lf 2214846489)) (lf 103916399665325) (lf 136903762043093) (lf 132506789224625))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 15436144742) (lf 128104447402149) (lf 128104447402149)) (lf 98530627489893313900199942) (lf 6510338127)) (node (node (lf 117110136316053) (lf 3506485) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 1679437) (lf 57731139018789)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119897) (lf 138553498501216) (lf 66524279119897) (lf 66524279119897)) (lf 5839151171) (lf 130857655943338)) (node (node (lf 2885984291) (lf 3506557) (lf 2885984291) (lf 2885984291)) (lf 516143) (lf 136904298930329) (lf 206716307046456))))) (node (node (node (node (node (lf 286727) (lf 140754200363224) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 1089543) (lf 3422904355) (lf 3422904355)) (lf 12819325087) (lf 9150593986187843141784)) (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 16643981319) (lf 128104447402121) (lf 128104447402121)) (lf 127007083520195) (lf 6376087631)) (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 663629) (lf 61029808365639)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (node (lf 11511308765289616048152) (lf 16912449636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1744981) (lf 7181475885))) (node (node (node (lf 1089541) (lf 17249050845) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 14227767301) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 14362001425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101532530700077023300) (lf 1004422578034032798)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 128655343566906) (lf 3557187619) (lf 3557187619)) (lf 5302214727) (lf 66527500755045)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (lf 33539064422427) (lf 120960776315028) (lf 7584211047))) (node (node (node (lf 1630343) (lf 141304157634784) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 16643981317) (lf 96218610196643) (lf 96218610196643)) (lf 55530505150531) (lf 105181121531399715726917660)) (node (node (lf 1812127763) (lf 3162407) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 16912449553) (lf 3288703013) (lf 3288703013)) (lf 128106595131529) (lf 123710025113761)) (node (node (lf 101715631349911) (lf 3260747) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363446580124630417428) (lf 123159530176596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53331750412361) (lf 66528037642281)) (node (node (lf 10805829783) (lf 3342703) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 122610110881943) (lf 1080995317913600174))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 13422878792) (lf 26940786647049) (lf 26940786647049)) (lf 954875284611965060) (lf 139103053717661)) (node (node (lf 46731190542357) (lf 3178801) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 113813212455107) (lf 6913024067)) (node (node (lf 50031738724379) (lf 3424599) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752191654) (lf 14630551642) (lf 12752191654) (lf 12752191654)) (lf 132506252353737) (lf 1117020816129196200)) (node (node (lf 6509830173) (lf 3449251) (lf 6509830173) (lf 6509830173)) (lf 139100905971885) (lf 136903762043081) (lf 9445818464106941382832)))) (node (node (node (node (lf 548899) (lf 1153058409375531192) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (lf 4228358177) (lf 52233044189211)) (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 10200743953) (lf 128105521225897) (lf 128105521225897)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 10256777027746147745798) (lf 3350935) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3288719401) (lf 126455917625396) (lf 3288719401) (lf 3288719401)) (lf 14027432139) (lf 13208337187768711561254)) (node (node (lf 4093911069) (lf 3490145) (lf 4093911069) (lf 4093911069)) (node (lf 12416524441) (lf 138553901154406) (lf 12416524441) (lf 12416524441)) (lf 51132995510293) (lf 7584129101))) (node (node (node (lf 565253) (lf 7449862207) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 14630469637) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 15033171985) (lf 102815948431523) (lf 102815948431523)) (lf 12101532530700077006856) (lf 53332689952801)) (node (node (lf 18143619768329) (lf 3162439) (lf 18143619768329) (lf 18143619768329)) (node (lf 11289668610479358230546) (lf 116561655005256) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7449731143) (lf 62129454243913)) (node (node (lf 2214846491) (lf 3506535) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 1761367) (lf 61030076833871))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 139271) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 123709890977997)) (node (node (lf 5570256915) (lf 3309863) (lf 5570256915) (lf 5570256915)) (node (lf 368677) (lf 102264782405656) (lf 368677) (lf 368677)) (lf 8560226109437932765320) (lf 141302345474209)) (node (node (lf 101715631349909) (lf 3260753) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447573) (lf 131955623329876) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192781) (lf 132506789404873)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (lf 4094074925) (lf 999917878962077846) (lf 7584210993))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 14362402902) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47834058006599) (lf 9298167940976408625308)) (node (node (lf 83418980732527781374738436) (lf 3227955) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (lf 120410416439491) (lf 106993846205060452603936802)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12752044182) (lf 136354072559706) (lf 12752044182) (lf 12752044182)) (lf 8855446076609772716176) (lf 7449960523)) (node (node (lf 123705863954585) (lf 3187075) (lf 123705863954585) (lf 123705863954585)) (lf 1135011022429913244) (lf 136904298930389) (lf 679987)))) (node (node (node (node (lf 1597573) (lf 2072763) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 11274616837) (lf 29139809902627) (lf 29139809902627)) (lf 4094042145) (lf 12765570287955625000986)) (node (node (lf 1302673) (lf 3162391) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7896134315035445444742) (lf 123710025162959)) (node (node (lf 10671562903) (lf 3473729) (lf 10671562903) (lf 10671562903)) (node (lf 7583703081) (lf 138550545711156) (lf 7583703081) (lf 7583703081)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 6241624093) (lf 3309923) (lf 6241624093) (lf 6241624093)) (node (lf 136901614280873) (lf 136355548954736) (lf 136901614280873) (lf 136901614280873)) (lf 12544200348022960848916) (lf 8389435469))) (node (node (node (lf 1613957) (lf 7382745150) (lf 1613957) (lf 1613957)) (node (lf 810742502202318980) (lf 819205) (lf 810742502202318980) (lf 810742502202318980)) (lf 13356277955) (lf 53332555767885)) (node (node (lf 1319057) (lf 3178785) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 15435874321) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 110514274869385) (lf 12986944728738600452128)) (node (node (lf 84626873552489231146975240) (lf 3375433) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538661834789) (lf 13422592072) (lf 33538661834789) (lf 33538661834789)) (lf 16040730831) (lf 57731273269289)) (node (node (lf 2080595991) (lf 3195245) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 52232641372183) (lf 7449927759))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 10201653272) (lf 15503515811) (lf 15503515811)) (lf 97926681115943859833552900) (lf 139103053766869)) (node (node (lf 10403111059) (lf 3457321) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 119856968712216) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 119309428072601) (lf 3375445) (lf 119309428072601) (lf 119309428072601)) (node (lf 103366442524820) (lf 123159664394326) (lf 103366442524820) (lf 103366442524820)) (lf 101553901350691461298487312) (lf 128108608430249)) (node (node (lf 14966841503) (lf 3424627) (lf 14966841503) (lf 14966841503)) (lf 8389107741) (lf 122060220711062) (lf 141303419363505))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630151012419) (lf 53332690001999)) (node (node (lf 117110136283283) (lf 3391797) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 1053962173398221003) (lf 55531981545509)) (node (node (lf 102815008776339) (lf 3178845) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 128657893703776) (lf 8120639541) (lf 8120639541)) (lf 5704933395) (lf 61030076801099)) (node (node (lf 1008894837821472912) (lf 3416479) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228341807) (lf 136903762026649) (lf 206716307046456)))) (node (node (node (node (lf 1335443) (lf 138554170359994) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 12482723845) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 14967087323)) (node (node (lf 1433735) (lf 3375385) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 13422362641) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 1008928926708973774)) (node (node (lf 118208171532435) (lf 3359043) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 1071984270166769830)) (node (node (lf 12684861595) (lf 3424613) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 119311307415701) (lf 13429788193593710182444))) (node (node (node (lf 581639) (lf 141304224751841) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 15704342533) (lf 56628003266595) (lf 56628003266595)) (lf 1613893) (lf 68725987057693)) (node (node (lf 1543675923) (lf 3391779) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 119310502125705) (lf 141302345490653)) (node (node (lf 10330428900450345582600) (lf 3490121) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538661720085) (lf 136352864600136) (lf 33538661720085) (lf 33538661720085)) (lf 16040714439) (lf 66527500738633)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 4094124077) (lf 1540278906820018198) (lf 132507192058063))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 12080701492) (lf 26940786663461) (lf 26940786663461)) (lf 117111747322053) (lf 123709890928797)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (node (lf 846773498580123812) (lf 128653061865496) (lf 846773498580123812) (lf 846773498580123812)) (lf 58829979607107) (lf 7181475939)) (node (node (lf 7969822186296669536392) (lf 3490133) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819308711) (lf 131955757547606) (lf 12819308711) (lf 12819308711)) (lf 132506252353743) (lf 136904835670185)) (node (node (lf 53328528793625) (lf 3252619) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 119311441764505) (lf 1153054011731804368))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 15704342535) (lf 101716705222823) (lf 101716705222823)) (lf 98531217785703672605851654) (lf 6510338079)) (node (node (lf 117110136348821) (lf 3522869) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 6778560549)) (node (node (lf 981886983952629915) (lf 3244383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825541145) (lf 15435874404) (lf 3825541145) (lf 3825541145)) (lf 5839151123) (lf 7584178277)) (node (node (lf 3422855203) (lf 3539325) (lf 3422855203) (lf 3422855203)) (lf 516127) (lf 136903761928345) (lf 141303956185305))))))
set_option maxRecDepth 524288 in
private def p2460611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c441d4c6984a2317c50d8325005a00ac1288c6898fb285c39a8c7b805a00a463cc3ad04e5024e04988d698ef1a742eb4c6f9416280c41a88330a6231ba63ac02f0056278c43189590b2a289c639c5d918e31744617c67110692ff63d0871a80c704c40db810700c62ff450b823900c2000c0008a0307ea0bc412088c910a622b40b683a9074a0db41c88a47005a317c50d8c6706852ff60838063142e08e46388107036e018c50b8c730472018450580011406317c50d8325143e05b45fe88ad0a3a214c6174c738262018c50b8239020e00b40158c6998be31a2638ca4707220daa637c7b9012923fe43588fe98db178c5ff4c6b98ca2562634ca1b068e319e47b8c6590c6318e4f187f898c31fec4f189f711ee0d1a62fc38906d53176434895e98b711a42e94c598e02315e2ca8c559342273c4ae4c53868e31464af8c4f932223f2626c939189727dc4ac4c498f4e20ca623c397101931161a38c438e0231065ed88fa98631b746184c3f8f1a28da61ec70b186f2fc44f04c31805e00b43808be30ff5304e3148824919b11c438543418dba1c02132c93d0127273c4f44063847204c40db810700c60d041328093119a291c61b851d0472018450580011406304c0b688ad18620dba61dc3d31873205c5254c13980e286c609832511ea21b448183bd186a0eba61bcc0714362ff450f83bd182623dc4318913083630d61fa836e919b1c8c11c873514761c6c3d088cd183630ce17888329837282c0018a03182302541228885181f277c46548cd8e6a28ec39182390e96288c38e848b17fa287c34583fb1835024e1a08063047204c40db810700c2282c0008a031456303c5238111180e226444d889d1436214c42b885b115a2214466816d064a30a447a886d1206024c04a82f1077a0eba049c239181e291c39180031406024c12287310e6e290c51181e90bce2ffc5194c0f8e6a303c51d434180c608e409881b7020e0184505802d005200045018341148e304413b88d310c623dc6098a1f02da2ff4456836f0a3a30c642983f5185f220c04a82f31065304e6038c291435304611c841505ca301c50d8061141600045018c13012a220c42988ad02da0c9420b8c11185b0ebc611c86d1205304e28e8bfd1846287a5fecc2b06dd0d06098802d00522fdc5fe8131036e018450580030002280c1728341143e05b44568853110623243fe8095048a27844368963182620745174c2b941a2814203840501510d060318131068130962dc852f10612ff60318239026206dc0838061005a00a40008a030222226442988ad02da2ff45238c07143630a447b886311a6309413b4c29864a309e016802b068d309611c8c23980e286c1928417182221b420a8903082e0eba60eca23181312346054bfd805a00a41a08bf784ee0eb65fe88d686831ff44f089e310da218c481899d082a00bc0168417075e1fb41a043ab89560e9e434893e86831c0451b4063847204c40db8107005a00ac1758bf707560eb41d38063183a302439a8a47180e286c1a08c2191ee218c489841a981306dc5fb83a7075a04c40838c08983f11ec2dc85310e15307603181b705d62fdc1d383ad075608e4098810700c2282c0018001140628ec12288c911962334429885710b622b4442889d02de025408886811812306e391871b18331e8441d4c09805a00ac014827711a6235c431886711ee27a46044c0f8e461d2c51188e3891a1c723d7c9df1265018e0db82eb17ee0e9c1d683ab047204c4083806300c2282c001800114060994471816f0f5e28ac2bd8c0f182221b44b189d318260254441885311be0a9c60bc6e50fe1305623984aa982715ec340847b0b713046016802b11ea2784604c3411812286a607c2eb1416000c50182451196215c44280950d0220d23d7c2eb00c6282c0018001140616bc088889911362274429885710b6237c44288cd054e025412287af106530362b985949817176c2e94bfd90ce27a43fd4bfb8ff62f865f088f697f300bc0148bfa91c7099417582390262041c0318a0b0006280c45688b110a6216c44188991192238c04a82a717fa286c5fc89a710da2784604cc070ffa291a603c38d06d530160f483171466290c601c5e318031d345ffc843100d2ff6098802d00560d0447a886d134e2fe25fdc4ab0a4212ba5fcc0030002280c088824508f61b943d7870a97ef018c0308003000205b415288b117eb270c4714bf3864a0f241a14bf19402269a5f7c44f0e012fb63c9879500d92fae2ee85d085c70b8c1524be98a7e0c240544be78dbe1dea5f2c9a7140223425f1c99d17c327dc4f14bdf95b203a458549ad939e26b25eec0db0b252f5e43a8bd697b7219c4d04bd9889e16425e8cbd112c52f5e3c8806c97ab218c4ac859297a7038c2c94bd190da255a5e7c86d12c616e25e6c723100d2f2e008822317752f262f485d2978f01b40f5887713e222e25e2c883178701b442988768f471e8c3864bc1909e038c5dfc84d00212ef60088bbb80da21344f78874977322044f7894a976f12342e64bb5889e2cd25d9c011012a21444f888829763220c04a4baf8f1a2de25d6c86513f12eae4e98a0113c12ea608d85d2974f12345d2c2510e392e8e39c87f6974303f42d44b9f8e5a1fd25cecb9d170a2e343928b96973b2e745bf872d17052e7639387391715) (q (ReplayFast.packedGroup 6 0x31c461d880318ff0fd41b44c3b98e206f41fa8a2b020e282c0008a0307f60ff450f81111962226c1b78a1b10ae221404a851d18fe351451d8c87146607a461d8d0a9a8b1edc4184c719456041c017802b005231c42f185dd0bce28cc5138a2303d204fc45088a3114a218c432886712b2262c49e85990c72292c41e8a430aa21ae425486711a8711a42eb4d41944634fe2a884ae98e328ac0838c709a7b0e344064d3b871a286a69ccd110681236e43588da9a6f1fdc69ac9e310c634ce4ce8d31868228da643ca0d140a09646434d2f93ce2352643cc87015134b60eb8305081134ae51d87150ba534961a58d21975a2092671cc5717dd322e33e883880c7018c6458ce3148d0d06017802d0681322e031810719160fd46588d2114352eb65d688f89a430dd468583a507a630e661c8a1e9a2b0dc4017802906ea0dfc50d8a17180e09444048a3b0e461d7c51183ab9a4a11cc1d589ae9a0718e46818cbc991b2eb44ad4c8b820e06dc0318c8b1a2a34846464d298f4e349e36e870a9a4b1c8c11c82510ebe28ec5118a3708e6348e36e870e991b0dc41ba837f1436285c6038251101228ec3ad8c8c9a4334541ba837f1436285c6038251147620d464786791465347e65e8a269a3b1b743d387250e19346e3c18a369a33094438d4cb7805e00b40148c07071a08e44048723198209cc65b8a229a2b00a4015813f1146219448a8d149973301c11c8cb89a2f19e441a4d15884201845058001140620d4419868b0d060ba465d4d13805e00b4014880b100e0e4439187590ea6285c5218a3b146e0c5c36e82770e02344667288d29917018c6458ce38706338a687c48d0e31338e015802919c534361288c5e991701840db80011406044444c8853115a05b40318107148e322c1fa83a51962286c1ba8d0b805a00ac014813f0696342667888a09917291c03081b70002280c088889910a622b40b7816d1456018c0838c8a9a0f0c140544d0592b61aec680c8651315322e680839f06ea0dfc50d8c8b142d340e4af882510d227f2645cc8b190228ca680c02f005600a409f88a11146218c43288f712b224544c58c291436301c65883051a0233ec2f185dd1466289c31285989a030e7c20e83c3149620fc2048a3303ae19d45f586b50c4a289a67fc8631226107267ec74d100d33ee1c6880a99f333c44894cf3914e21a46794cf78cfa1ae467ac5251061330601680290e461d7c6604cf393d61fe2678c9f711ed33be2a88a4299db30345178ceb8d221742674c5670eba1fa2673c93919cb27dc4ce4ce38ff2338609f8cdf93d633764c888a699b733343fb4cd98eb2201a66bc4370b45335624685d499a71eb43884cd188be168a667c86513c922ae4f788aa999b27944f3891499971f3c2104cc98ebe311a663c8350a6220ca662c815145d32ee04a816f11062f364f888ac89cf139c21e45b38f5220c2031c0630262041c2d98415081e2f32657c39104da285a5e6c3f5005a00ac0148bcd0ff2291c6588a1b069623dc43188d304da285c644c39106d12f361fa802d005600a464445b383d228cc5e680630262041c016802b195e291c2d98a4b197632e450d8cc507a60d2a662c02d005223dc47e886310d2234c4af8cbd144e17bc405880707221c8c660c273142d32ee5198843148632d450d8c07071a32ec1e18a1f10361e0451f4cb5805a00ac1e9834b196a23da65dc843148600b40148cbb197a289c2f7880d0e46330450b8273062e330e46b841b10ce245a660c251197f323c51d4cbd805e00ac6594cbb92b232d6431891310661f3c20d45b3820e00b401585b3197632d450d4cbb907e32e6017802d005600a4603838d101620242f785f90e46289c51185710b2a256443188d3127209cc65bc4ab142e11cc1288a3a996b0d2c1de8817143d16ce41f802f005623f4434895f0b66285c1c8880b0bde289c659c5710b2916ce47e886912be23dc43188d3107e00bc016802b005209cc3918835100e16cc2f78595144d32c61c68368995f2f340f48131036e0194030802f005600043fc89e310c625644fa88350b661a0c2ca8a2f02de22ac427881d102a25dc50f8a4b0c8a32b61e188249957219c46b4ca98fe223d450089d2994b11742d14bcd994a2f32653c6390b3132960db80610002280c1fd816d022222b44f88898994732743fc4ca18926175a64fc7fb193b209464dc9e3193327dc4fa4c9390c627d44124c8993c627a4431886711ee235c1a5826d1436285c1c4836898d31f342574bcd945631a45238063026206dc08380610002280c088889910a622b45e6816c990b17744064c05872232525e6cc93142e2f3451d839f005a00ac01481e91466321450d8325068e23dc43188d3180a09b2642c5e3180e0e341b4825919112f3650b8bcd190932462ee880a979b00b401580290bc6324450d8325068e23dc43188d3191e2f341394c91871a3242649c3911926325e51d8c9584a20daa606c02f00563032649c39103d228cc2f18c919016323e4218c8d90661e9c5214c8b8bc60e446038369049a32262048c878d321742642c1e91465320e2f3880698d328ac0318131036e041c03080011406044444c889b10a6215c456888502da31bc6348a3a990319d441a4c7383d231cc5194c7f8ce21742634cc69142e31ec391874b1446123438c85d70f42) (ReplayFast.packedGroup 6 0x202a60dc1cb03e904c652381311436041c6768d31183628cc41f88431496290c63f8cb4983704c450d8063142600b40158c1b0bee17fc5138a23197a34ec692895f10c6292c4348989107a23f4521834b0aa233d433c840f0d71306e69881311436203469a883d14861c8c083802d00520da41b583f5047231cc60d8a17144632bc1394d358d5234d2676ca470262286c0318a13020e00b40158a2b0bd634c46a98a271a8228cc41f8d4719d935066a98a271a8234945254d419aa6289c69d8863127200bc014883d101a290c3918d4d1a8134ee017802d005634ea692c3d30c7234926a9c02f00522fac2e9880d08d214f43918d4d144612ac49c886311ee30aa6a6cc1b1a7308e41b54cef990e33ba615cc29143e30ac1b44d35805a00ac525884907a6321c620834a9a4b00b40158d249a63018c1c98a1299830f4c609496793ce259a5f2c70f17ca09ca65fcbd10b713016500896291ab15444ad8d010d6504c646a806314260e640838131101617dc5138cbd12ba219c602413191aa34ac3918107005a00a46a68cc1107e210c0988a43142e0c5c13b8caf14461d4c65f4d2b80c6284c1cc81071a9a203467ac5fd1983345c5194cb7862e09da46aca2b00c6284c1cc85eb1016203408380011406043c6588c07112e0fd411c884f116e235441e8a43189234aa647cbf11335306e39187531836330246ac72300c60184505802d005204c450b827311a623544318865133a24546438a4310920c5c3548421036207aa643c7230e9a31d66988a3a98e71d546248a3a983728ec69c8a3682631d543ad8a3b191e2122031c131148e0e0c03145b78f4e1cb441885b70e15240e60d826c80cb11cc38540638262291c016802b0ff2278c43188f7187204c452380650ff22784436890300c6041c50d8c7307ea20d44198683145e205440e88191496287c51f83c30ee20eca639c36906de0e2411c8a1718f631be3a08a3680cb041c0988a47145601941be802d005600a43fc89e313d6218c43488f7114e0d2c1a3813f081e1fbc0f48c751465316e69a87f4983b290c4208a3289531cd43a58c1c80cb01940988a470706286c5158107005e00ac014800114061fe44f189e913d6218c433886912b224f4453813f03b606c40f481111466226c42b888518de28ec6398a270b3233b460686230bc228bc5118691196d01960988a470706286c515810700ca282c017802b0052000450187f913c627a44f5886310ce21a44ac893d114e04fc0d881e9022228cc44b889b109e215c4a5888518de28ec6398a2719da17843618a230bae11a42548c7d18b6155a63ec52319e931ce0f48a3318e617641fa85d106de1a5c6434c6f98de0fd41b7836904720e2463e4d158cba20b265bc5d70dae11a42a284a8983b307451d4c5b805e00a4234848d18b6288a653c02f0056329a62dc7450955222e4c28861812a21844454c0591ae24f465b41318262041c6028c5b1a2932e61e483b098b732e462d4d138aa21ae265cccb1180e0fd41bf8a1704a228ec61d8c8f1465316e1ba8a1a87571c8c017802919921d5451183ab147530fe4d38a01126d301608381310216301461f802d0056316c0f48a330bde289c65c8a1b197a257c43488fd18730d2c1e98c3898b700ac014813f114a219c46b893d196e286c6858c5b18730ef461c4c3f987e07a451981db19f6286c017802d005600a440588071a260e443918a23142e354c13b88d311b2218c43488f712b224fc1a584af07a6151452586db0c4619742cc8a269aa71c8c016802b082e0c5c1a58a4311f61d344338a3b146e26841a04caf805e00a446c8869127e20d42db84aa987f00a4015813f114a219c49e88d7005e00b440588071a260e443918a23142e2fe4255827304ee0c3c2398c1a980b30145198843148620fc61f8a4a98b70f4c6854c05980a200c1b48c3b87ea345a602c1e9005200ac09f88a510ce235c4518865131624540168c051436342c1e98a4b107a290c33c88350d7220c41fa83fd081a15243d38369183632ba602c02d005232c4603838d07ea08e4406841d0e460eec139835504fa285a098ca2b020e30ec0988c5b1aa2179c51185e314660dc4017802906fe285c602880914761c8c3ad8a43146e15441a08ce7095d35461b8880a98b70dd462d8a1b1a9b0fd46584c5b98b6178c51985dd144e1ffc1b8837506fe286c50b8c07180a353451d4d059a0a16626a7c95913ee26226a6c02f00563124521883d149618e42cc895912b6218c432898913f220cc35d88250f4215141dd87e304f20d526a5cd011275316e5068a0506ea0dfc50d8a171962301c12685d30ba214f40eb80a8987728ac0838c3b0bc617745198a2718b60fd4017802d005600a40f4813f114232c44318a1b1a7723dc4ac8347198b1fbc2ca4c5b8bc628cc2ee8a270bce288c017802b0052316c662859912b2218c49c88350ce21abc6a184a898b700bc01580291a9530ee0838a2b187634ec5138d131446353451988070e4633b4017802912b2218c49c8c5b09553536017802b005207a46a5c13f1142352643189590b32331631c8625198a292a6a3ca4b12be0f4c43488fd069534ee016802b00522fac338880b1a8e219c45288fb027e20d4207834b1a75351e40387230ba611a40178029127a12ac6898a2298e310dc24c4c3b820e))) (q (q (ReplayFast.packedGroup 6 0x451184a91456041c08744b78ea21fa2254c131096e12a4098810718be33d462d44b780c6284c25b85df144e1794519802f005616dc6a489e28b6f1fe409844b79a56041c2e984690262000451181070d91000625b8a1b026200045158063142616dc2fa8c388b6f12dc50d8001145604c42db8c39944e32f44ac886313c61b1e1bb87f88b6f018c5098053096e286c098802d00561b1c2db87f711ef278c43188f71871240e5f187f48d8f12dc50d80631426014c0838d2b02c2057c0d089030e46018c509810700a634ac0b0813103de33bc51d86c7141a281424580a9049e0a6417e871a920704c41bb8a0d03ea029448146c789a6159c68d4001941a28140838063142617a40298d2b02c2057c0d084b70ba612242e881cb0152123451d8131143600041bb81f50d8e34dc391872d14860c743f38307053134ae031838f142534963f482fd0fbd12de0988063142612dc5158d2b0bea3492695c131096e28ac0318a13072a014c083815f01fa349225bc0631426041c2f484b70ba5240643189890d6912de25b81311202218c676c9e30fe924062468d33147512de0318a13020e17a42e9872300c6284c0838053072a17a40af80f302c212dc0e585d0896f28345028027091212140548025045a091c14b4001826200044808131000212dc2544c9784920daa364cced192d12de09886c9145612dc692ca27197a256443189e319ea1fd268dca430e7228da67ac131020e317c1288cef14751b2609880631426041c36485e91446346c62f8c5b84a2316c51d46c98262041c36485d3144611a467a8d1b144533b63998cf48d9300041b880631426041c029815f01e6174c0838a05004e1214012824918bd12de0008131120200041b8813100c6284c08384b714561b242fa8cec9a3f333c3fa4d1b8e7e28da67ac02f005233d2681c9cf127933b6511810f992e043c3998cec8d93000409884a906e2018c5098107141a009c07e815d0b52169c0d28519010208c41ac44b780020dc40318a13020e177c2e88d03143603f425b86c902b9340e0008377026133d62558ced927a219c632c9e90fe912de08380631426177c2e8800106e2283407e815d096e169a615c69709121752480c381142d16de1b8813100c6284c083815f01fa12a61bb8a1a800304c40008a1b0952289c6328d3a895304c40008a1b095216dc50b87f91836278c39187350e961d1c4318a3b1446290c47b8901091630763df87188b6f12a409880011436041c016802b185628ac3fc89e113c621b443189a711ee0d1c1a587ed06d60da412883f514760f4c68b85b7183a292a615c1310002286c0318a13020e177c2e985d10a7a240e6338901820e30aa254c1310002286c0318a13005a00ac014838f142e12a451587f9120227844f189e9148621b4431886712c623dc46b834706961fbc1e98a4b108228cc33c8d17106233b42dc81bd07fa103439a852f120512a609880631426041c2ef84a90ba219c46764cef8e4e28da676c131020e00b401487f713d2219c46b827304720dbc63dc3f51069306e0988107005a00a43fb89e910ce235c69c8272896f069460d4001896e26840988063142600043fc89e313d2218c4338959127a32f451385f51446043c51d8131020e0dac11c8251142e1d2c63d4c159a3628fa087c02f00521ccc60a400180c6284c0838001140628ac2f285df1466289c087836911360fd442b88850262282c017802b14061fe44f189e510c621944ac89150b3220cc41a8531037e1ab404a8cb585d21082657c7f9197a31ce62589e297ef257c3fb886913d512de4d0813100c6284c083836907ea12dc51587f913c62794431886512b2245465e8a2701fa05741ab81db0776107225bc10706d60da41828131096e289c6358a0d140a303451785d30ba21a7429e80a8896f018c509810701fa12dc0af827b06b112de0318a13020e2834502802701fa057c2d485d3096e01624d0c0630716284a4ceca370e8231ec49fc2390e35240601680290e8e0c5c5fb44118726202a1d5c399101509c61cc88088263291c098827100c6284c1d58d510e4600bc01485f70bfe17f42f58a27144628cc51589a119790eae1b8880884e304c4523827107561c8c1b98a170eaa1d7c3ad8a371476288c5218341133a218c4e4878d149620fc51987a70aa21f442088c7287570dc40318a13075628ac40685f70bfe17f465a8a27144628cc4ac886313122404525883d1486154467a867908261ae2480c3d31a050eae0318a13070f17ac4064271943604c4523838706e232bc3ff872300c6284c0838a0d140a00b401480271962301c11c890114860eac50b831704e2234c4318959133a33bc02c815f01fa347a1d5c7ff075524063ad8cec870f28ac523813106e2286c65787ff0e46018c5098107141a28140168029004e0004501810f1962301c44b8239109e24041c3825d19da290c18b827111a623644318869133a24fc6778a2300b205846928a330d921742692ca43005e00a469f4cef8e461d4c63a4ced8ffe018c5098107141a281401388430eb201640b0815f034207240fa4caf80c6284c40685eb1a5628aa098ca470262018c5098caf14560e4c017802910121c8c40585ff0bfa32d45118a33134325644ae886310ce24e44d08cef095d32d62fb8d1e995f018c50985eb1a62) (ReplayFast.packedGroup 6 0x269c54a8221153208541aa8d8b01e2362456289a7152a275455e8d790e8208541108a990b5e364454883850ff627ac43488a713d2219c49e88d704321b7c5288a0d0156025c52983e1153a225c6cc8ab10bda2a84025835901b603dc09f813b024a06c45dd846b08de0044428836b10a608e44418275061e02525ddc04b0e8212ac25685031775366610a8d9c9b2b20543534d9181fa0d6244bc57f112d2eee1c287410432087c5288a0d0156366c55885ed1542012c221813f0022078c5dd4d8b9b122b1407889a7152a1d041108a990432087c4ea8959042a2af40378a11154a15c43c28d8b156236646c8835906aa113c06d83bb1542164c2fd8a9102060e1405e87fb13ca27ac4328869122a229c6ca4d99957a25644d38a95043e08641108a991b1203c44ea87851b161e0c56485af0716181455880bb0172026c04c877f158221046af87e50e9e1f226cac219043e294450680ab0892163c008884d109e21d403681e31b29362e55285710b5e085435486031b161bfc2c84d8b8dbe15c45288a0d015618e431d8ac900da21d4427884d071636441aa844907c2004454e8897865a1fc2078c9a7152a088454c8aa91b320e2c55e8d79042a269c54a8221043e08646c48aa91b3203c45528a911532256455e806f1422225c06d834f020602f46cf8ab10bc22a84227877f1b162b0431188411059367e3c28a51141a02ac6d1844900222134427887500da18ec2c985731b3d368e6c586251b3f205455648979b12269c54a82150442087c10c8aa91b3203c45528a9912b2367c44b8ab09b3f2a4455e80bb017202dc04c80970bc22a84227877f1b162b0431188410dae0d6c6af87e50b8e0f843b384091ac71c4c1b74897957a362456289a7152a1d0410a8221043e2aa46cc80f1154a1e1454883711532294450680ab1ac627944f5886510d22454453835b0776366c1f080df01ce2a740f4806d083a108c43a83f904ce213c09e8897022103c65488aa9152a2b143a085870bb617645508ab11ac627944f5886510d224544c588a701e1215e311843f0b5503c602583711532294450680ab03d204fc09e80db017e0d6c1dd841d084606f41878111112e226c4278857111e22140788095032a151c35d4d99957a35e44d38a950432087c4ac8abd14a228340558d99152217a42ef85e515422a94558844f0f0a367c06d85990b2a18ec6d0c5750aee2ef26cfc0b7016a046c0ac4d99934e2a546c48ac50e82088454c8959042a2af46cc85d915620d546cecd8f1b370eec6cb4d9984422a6410a8aa506aa0eec6c78d590e8202ec05b8d97156221042f08aa1089e16642ca86230ae61b5c3488aac9b2f0e140f487fd13ca27ac4328869122a229c6cac42304ce04fa6c5c5990b221e142ba8d8a9b271d3441e88089b132af43c1877f159236245604d918ae216546c7c0db06b1363655e8803100a357a6c5ca51141a02ac06f80e71779362605d80b90136026441e87e91b0f1f943a687c89adb026404b83e10811357e6af8d58934f269c55c8215157a02e405a8d6d04a20a526c2c7a10fc5360e0f180e5027135fe4f888509afb07a42114d7783ce2f165e28094934f2af44d38d589ae30e4414d49a792b2085455e86df1ae235dc6be8803158a1fd44f0886d134e35fc54c821b0f5a097452880b9016a02ac386870b04720a543ae8aa108e220c441982f10382232e04a888510ae232c1204d818ef614042704d7f957a0e246bec6df017202d4148829b04721ffc56287f513c221b44d38d7b8f5a1c326bcc783159135de38180bb0172026c04c8d609aeb21b44f087f49ae703941a24d71842a02e405a87230e4e1ca437e829b158a2a841cb85f30bce17fc54c8aa515522a44659c0e9196535be1bb8325077a0d0a6b6c7511ab135ae3ab87189ad309441b74d67802221343c2884f1acb21d40364d6386e21fea6b0c7c90fc9357e05d80b90fd1357637e85949ab71e945604d598efe2b026abc7e3158135561e983771945354e64d87f89a9b15c46a4c0e90b25351e1be87f8977f213c5df4d418fca2b0269fc4730b7134ee3fa80e913d631742c94d3787a6209269ac3251a6703a41a249c5812a1eec444898313892f2608d8bc89a630fec41b494393de250a1f7c4390a2211921f6c3ef00f60fb2695c20d06c60d6268dc251053109563e082550e35307624a8c1c99eb2dcc2f18b5899df33bc59a85e3166133be2f385f916ad32be28c8464940b28146578aeb0e7a2cda657c7490e762bd2637c0b701762aa455885e30db128165028b8298b728943a18a3898370de4511c04b027d281659e874315f526864d08b390e862bda4d0c7290e562baa4cec8150cea2dba364c5fb0db112a624587188003000450b8131070200a401684a914461d2c3fd89e910ce235c1398239020e0dac0988001142e1b244d08a1a91ef177c2e944a98002285c09884a914361b261c0802d005623dc3fc44a98002285c098838100c6284c0838a0d140a00b401489a1095228ac3648a3b195e289c2fa80fd183605743fd89e910ce235c13b831714861d3c4ce87c10f7e02a461cc1c906d1306e63781308d9304c439a8d368b6f17d45d044a9934204c40008a170702018c50981070bd212a451d848d0ba512a60008a1702621cd40008c1b142d043e11c82728003018c509838f0262)) (q (ReplayFast.packedGroup 6 0x37b455684ff156a19745588d59158a358456087390cea36fc33a8dcb15421c0c5db8aa90af619d46e58a51015620c43fa87ab0f52278c4f289e113ee279c50089711316258c35a88350366025444289df126616e430a842f08fd388611083469c3b11cc707c5b90e1637de4d689689be302ec05a8a530136134c26a845b093535866f88c3d0cba2ac455686751bed35666f88c3d156a13fc4098abd1ab202ec05c8099013633f46b04df3817602e46f94df1904e30f655a84ff1bda02ec05b806f00e62b2433586d91c1e37c44218ac506ee376c61e4e0f9bda02ec27f80b700de01cc33586d91c3a2b14707872315922ad43c6872715822ae470fc0bb01721e0c3f187bd157938765648e191569383e6f680bb09fe02dc03780730cd61b645648ab51c1e386e5628e19908637c270bc24b0e35383e55a8ac90c461fdc4f189f713ea32b43c18e0e9c2b32b464d87f69c271e844194e1187ea0d9a707cdeb153938363d38ac09c171e9c4ac4db588d216e24e6c9cf139936462a884a698df1fd4627cc730b2130f66c88a9892b319d4418486b88d2173227fcaad1bda188c43586a90d9a13fc5548c6f0bb217842f28ac5154a2a8454885730706256455a495f92be313c1a24bed8f4a2eae1fd883292b31cfc2278bf70b2122b64f187fa89ff21ac037807309fe2b142f7866d156a204c5d544ff955a1a0c27f4883910a025243bc4730b7d1dde61e87f489ff21ac556857b0d9a29440558a0d0c4636d43fc89e313c227dc500895913ea25c44ea89630c2a185c41888350b7216f417a852f037a10bc0638095110627c44568877128a13fc552865d159237dc4128ac103122fb227fc93d0b22061c27f816d09c60ea43bb87f09b6b36d4435806f00e619b42f88383152121ae0378073156221ac3354e058e8a38146e04e09812a221c4e1889d0219381e0f486b51c0b34043fe491b870a246c54a4e038e662ae24c7c991131d38062668aa09bff354c69b4dfd816e02d41cc85f71bdd37ee08385c09bf30f244124d9187063694548811301fa3642431c86313ea34da4c3cc05130d37de05d80b91beb20c46f9c7a10fc937c63c68ac09bdf03f40b14ded9bda2b0433880bb0172026c04b88310f4237bc3f24ded8ce220d46f683fb153937be35f861f0d4537b65dd8deb90362af26f4c6b51bcf20946f2cc991311378e05b80b5023637861c981609bbf1b943854ddd81b6375a6edc0b7016a0dc41c18a910236177c0b048f7823623da6ecc40f0d69375e21f85a89bab08843804dd38bd60eaa6e8c0bb01721f8a6e7c7a1106137362c88bf112ad372e3a28dc11a021fd26e4c0bb016a371e24687530bce134a6e2c5e71019370e07483469b8315443594dbf957236f63d388309357279c4d54dbb90262af26dcc221068631045f74c6b98d6164a6dbc6711b6b205c54e8db387f620d26d8c11b152136be08d81609b5b0e0c3fc4dab80de284408d8121020536a64b289f713a92406480895897a315c4239844f0b722f442c84da7817602d404d8a5300e6284424d8465099d369605b80b506e20e0c0b08a909b470e0c0f487f90d6a340668089e49b3f0eec4124cbf997e24f26cec2210695366e0258221196d366618b827490db258c43689870d69365e0f486b49b2302dc05a809714a636240924d8d980a27826c5c74b0ff536261c581629b0f056c1b081629af3041c6584d719b0a20c26b6c5710b21359e33986b29abf02e405a83911a352eee3d2883097572af46ac8abd017602e404d809917561ffc6c34bab8f06357c41e8ac892071cfc4818bee934f0e5c404493d8ae2164a48dc0b9016a0dc468d48d78fe22eac3fd48a784ae1c8243ac2570e3921ae40b8815153a2ab4434c3fb1901219e435891a909b1eb438547a38cf220c2078cabd0dbe08540788863114226a44268ac510d21e8c54a82211532219c1aa83e11af1219e36f82150f462a541108a9900e201bc43a8867152205141aa83691ada0fc2433ca9510ea036c04c809706fe219c083840906d1225e0f4804b06fe04fa43ac21506b121a64268d8d1589219e09d8139009607a455085f915611e8e05c80b505220a6c11c87230eb61d5456087a3157121961c6835490b702e405a8d70909b03c443189e31099214e39387f4909f1c8c3fa484d842a02e405a83a5152a1fd4391829b06e21fe21d2c7410fe906c631185aa81e32af44ea89a7152a362456280f11b1606c41d2884f1522088454c83bb0e820dc43fd89e910ce24f44f28865122a086410f86df0f062b241f08a9d112e21445288a0d015607a40f18ab10bda2a84025884c90a30fec20e484f84420e2c54c43a5934e2a540d8822115320e941c58a90874b269c54a8221153208541ad8d89158a03c44d38a950e8206c41b887fb13d621a445389e910ce24f46c58219043e2af45288a0d0156036c4288109074a04fc0f481e3156217b4550884d9ace1926221846b09550e964d38a95044206c40788abd1b122b146c5874106e21fec4f58869114e036c428810913ca21944c589150432087c4b8804b04ce04bc55085ed1562365c21083a51af115e62be8bbe874b161c55e8a51141a02ac41086790d6a1ae40cb850500da21d443d884f10b62134486897b00220f6c3248579074a137c30e485186e204ec09c804b154217b40f48ab08363) (ReplayFast.packedGroup 6 0x270c42f4859938621624a7c9c3129d251e4e189469183277c460488993be222242ac9df10a9230e4ef88c29137277c44d489393be224a439c9df10e522364f8888c92d727c44db495593e225e24a2c9f11289237e4f888de912327c4448458593de161246ec9ef11b9231e4f788c6923f279c48f495393ee393a45fc9f7117d21fe4fb887e924b27dc4b8490593ee2412479ca0111e522ce50088b2923b28044b741c3923a070a0ccc91d0331242e48e890a9153247445448b5932222d2068c99101a1248e4c8896a886b273c21a420b939e082a3f8c9dd0fe124864ed87f0923f275c3f848f393a61fc2478c9d90fe11bbe4cc86ee91df265437748ed932e1bba2c2c9530b0923064aa8584886b248c21a48bf924210d245ac925086922ce48f8434865f23c4197488d91da0cba444c8ef065d221e479832e84172304105487f917e082a0e1c8b503850666459819881a3223406840959112025243dc887012901b643f806c90f321e4036485f90f601b2008c85f0021217642e801090b32164008485590aa00426dcc7431b713b0e3fc8b7a9ccb011c7324e578dba395a714c5f31c51360e1ba8d8299a71b946694e63808e398a18cc0b1063107ae05781ea81df00ac0774229805a08a2112c02d0449089e0168226822300ec088410d80760432120c03d0481090e01e8242848b00f4122447d807e11f2240c03f090111fe01f847e88ab00bc22a4453805e114a22bc02f08ad154e0598552809f00a4027404d805201322abc0b30aad1556059855480a300a402840ed805603b2749c2d51d25378e05c8ec29abf17ac6f14c71808e31c2657c7551abd126e01b8cae8933011c24d4497808e125a231c0470931016601b84628083010402c456f817615ba2b4c0bb0ad115b605d856c8ad702ec2b5410180660402081c033020504160198104864302e419041f3816e07ca0fbc0b703ed0156020805480af010402b42e385820b8a5f4c04717d104960218124864702e41914237806a08da0fac0b703e9096e022825a88cb00dc2324461806e1182233c03708cd08d601a8234846700d41194e9580663a5271bc5111c6d0fbe01b83ee9d8b178c4054ec385a60c8a760c1e906ea107260bc4950e4127564fb89d5182d14de3f085370fd1347e39f8d1e9d7f014c2694ebd8bc2173275dc05302c53ae61a188f993ce23e24d9c9f713653ade156830a9d6b15ec5a14eb3832a2092758c4950a85220644080949bbf11cc6ef4eaf895a12bc21384569d5b18fc755c3d910493aa633f88349d4f03941ec83449d4b06541a2487d80da260c43e4ea38d063a862bd85b89d3f18a45a24e9d9cee2d2274dcc9912c93a6636e8b489d2f1e045a94d7f9afe0042495c9df125524a64f889289d2b03540ce81049d27083c11a4e918f4211a438c42b790360ada747c78316993a362b086d29d171d7c2f3880e9d131eb44184bb98aaa2ee404a4e878ce21732740ce81169d3a0e2348e829d0b1dfc5a64e838a8a1332740c78d16a539fe3af8dc49cfb1d7c4064e79969e39e45a94e7b8af62d12497c9ef125d39e63c68b489cef1e345a74e7584a20d9a739c25706dd39c60e981d717d539be39984730fea36342e04dbf93f2262c31f8dbf104939b634688349cd72bcc5bc8b21062e39a61fd841a9ccf04ec09c81e915e6012c59a4e65892e14cc29f87e29cc7101c5f446678cce19940404e618cc2198c0404e5f8c4a397633a8da29cb701f403f83ea9cb3075c2044e578e4e1fdc61b870e9cab0d641aa81a70205394e1e18b269ca31d6c4d34e4f93aa1fc2726c49f0d65313662684aa99cf339c2554d07808a341a725c033006e16a2724c57317b1391e2f38cd89c8b0884721c44f18a9390668483449c7f0bec3f24e3d8bba169a71dc1d30bad38e636e86df171134466888272910327bc4404e37887213d271acb6f0be62cca6d4c7f11b5216e26bac033006e16aa4dfc9ef137d258e6ba89629c670c941a14c558b2231543804e318e4a113c2538c4d0b2138ae3368e2b09fd38be3f187a10f4538ae5648ab5110b20644424e298eb237c2700c0bb016a11a42398e009bab0fd41b64dab8f7a1f8a4facc8d0b21256e4f3895a933f1e943d148a393ce267a337c4ff102a19ba366c9e7114519be55486cd158a13fc6f686230cde19342f18aa50ba2378c6d58a91159201c403789f515320e341ab881d07e127d61e980e906ea34dc4fc89e712b623e41a287ef0b2519be55486cd158a13fc6f6806f00e6188c33785dd17d617340908ac90bba378c5488ab103d2026404b8a53013627d46ea880b101a21243ad87590932008c12d83671bb720742044dd5957201bc508838d07222a640808a951a6e16a44fc843f13ce267c55a8cff8dba1cac6ea49f58132025c5088a530926009412b881d153a102465683c307f60d9c4fa837119fd24ee4f3893a8d9b2aa403780730cda38ac71486cd1bb619ba716c5db176d1b366f680bb016e1b3436c85e51c591b366f686cd0ba2046c716cdad152138ae3fc8e299c4a2b22713c7ad13c9389631189e313ee27d427f8cad1c47207454e4dbf831e1ad26b0c469020e175a6accac9187b1e044f2c819157924ce2278598910b1e0c55e466d902a13fa334c55103d21aea27fcded017602dc037807309fe2214334866d104e1b62442cc3d0c46)))) (q (q (q (ReplayFast.packedGroup 6 0x35ba7c1c63b0c6e2f0a7c0c37b1e870c947a14f7f968a29c451785750aee215410b8d6e9efb0d1c2c6c7eb0b1a1c027bdc86916e116266d98675168a2dbc2c48b669ef310044198edf8f6a3b82641c8a91361314e10b821d1b41311668188a48b1319d419282210b1231146298c82988b162433a86ad190608845558a71145e0c941bc80e91dbe0d1c45088f5183623cc59986dd0bce3bdc5b445898cea19c41928589188a320e43f8ad6988b08841bc80e9068e23ec47e89ad18ba16642278b330bce3bdc72385cd16d22db423489dc8b131fac11086ad0b1616246418ad70bd6201c405872306e231127bbcc41068d320e1108379068e23ec47e8bdb19ba1c0460d872319062cca629c37901d2314c6a44f758aea15dc5df4f738c6e3d327b8cdc115c13c4e2b9862517b13bce4348af09c9f2b2c43fc5eb0821090e76c824314ea2df45198aaf15e62d945b98b0b04420c947798b7b06f61d043fb89e313d233c46558e33078e0f144098b770dbe3c4c7af86870d12177c2ed878515b22cd443c8d651c9e21fc17288809de717744058f651dca1c8c1b885dd064a2bcc11086df1ebe244c1cf83fb077a20cc73587ad1de5090e1218f6990d22c222c1c58310a9090e1218f689edf142c5e14f6d9106226c0884f6b8f3a01b44de4f699b6619d47708b708857109c24042439db210ac57a8af104861c8c7b28afd0e7e1c9c5758f4b15ed090e33a824315fa17747448af719fa1dfc57d424394b2285c5498f5312b21fd47b487b5181e090c4f1887f8dbe0c944a98f590b06215410d82a310fd3da633a89590f6a1ecc4418f67880620d2215c42b1db13c4e110837b0fee278c6788f131c6510ae192842b1b6619c433a8b6716de1b7c11085dd1eca1734405872308d20dc47af89a9109a2da467e877f16d93d962ee88068b0b2adc53d8bc488570c942c385af06f636cc33a8b67145e2aac36f82210e821fdc4f18ce519e2254c3808343068e03143c2878708560f1c2c28d649ec71d2c59b4f61809607a409e4f5f99ca33c43808ddd068d3d762ef8f5b823617427acc6eb0b02254a7abc23d04762eca7aac5450fc93d4e3d689589ea33594313c6271e993d3e08d81009e9b152c3594f4b9c5a3024687854103aa1a8a7a4cafd1e462e5a7a3c31708353c2678485a69e8b046c1b44f43878a3d0610e83429e7f09dc13a81fb04893cf618b89de9e772de479ccf3516e93cde5b48f358f4e2eaa799c5830b0205a45d94f319722154459d4f0981b63c241a24f1790623c5c5dd87ad17153cbe74888309e5b353c2c84bcf979e2782795c0e90c4a164a794cdbd16793c9e5be8f0516c53c965cc8dbd171d3c8e18b837308353c860b780ef112622ba78fc20d10ea1c6c78ec53f092d3c6e2a287a10fbd3c5e78b87a71e33204c5c84f1790262e2278acbb10f0a2f0a789c83510621ecc3c28787078e3c46201840117893c3e1bd87f89e1b279c5f086c69e17204c5c94f09877620b2783c5f708213c161fd8d169e07041c1b44f0182d62ef277fc81315f13bf644988789df715442564ef98be63bde3a988069deb02cc05786b89de71d345ba4ef196e62d643398b66955b2ab400e8019003625ba777c455002224b2776c5ff08213bae19289529dd31dfc5cc4ed79dae05b2773c6df1dcb204c5bb4ee3864a1fc447f89e69dc3204c5b54edf864a312c6788953068e38cc37086e301d6038c1e28bbf1aca3b7631b8edb88a2164276ccecb1b653b5e5e68bb09dab2ec444880ec9da715ec2de4ed18d6a33dc31b8bc49d9f0e04766c37715cd279e1de89e69d973b245b2868316ad3b2633a867916a926764ce8b7a9d8f2dec3148b6e9d2714d429e84d28a93153c2a48bc49c9f0e1402582769bc70c0c18382129af71e0c5c94d298e9e1c62618c0470086174a546c1e90d6d2a2629e8498950b1b946bd4a6794ce2e443c18b829503028c35246a1806a00cc1ac469f8d42029434f4a7d83aa174a53bc0a1013a1a92539c1d5024929be22d84cc94d71cf43a38b84808302d40204a678f021e345c041a98b5206a42d14a6382420da24e1c96f0c52270a504c01f1411297e3c68b0c94b701f40bd4a57808e01143904a538e8e1fda526c393159928c61108bf294230e4c56d4a0981ee28061ac835713ef0b7411949f18be627be3a9880c93cf0c941b982210685277e0f4837f084527763928d2893b71c9c6184025948a00924ebca2d13ad274e51489d2939f29344e749c3946a270a4dbca49136d26665208998932f28944cb4995943a26524c8ca151321260e51e898292f328644bc4971944225c24b7ca3112dd02a650880a8921f284448749d9806a3a4a17bc2f71bc50106018804080ab00c402a40578062015a027c0ad009d0136056804c80a302b4028404f8072013a026c0390099014601c805081532824054401d803a02a200dc01b0151006600c80a8804b2a1401249d794de00924e9ca6b0049273e5468024938729dc01249b7951200924ccca810049265e5338024932b297c012499194ae00924c1ca7d004925e652d802492e3298c012496f94e60092487ca530049027e04f8024813b02740124047808e0092022c0450049028605080248087010c012406d921e01b2008c90f002122f648788bc812b260c04a485d93062172477c9c311dd21ee4e1887a90bf) (ReplayFast.packedGroup 6 0x40aa77ecefd01dd40ae617902aa0832a8c513860916a20dec3fc903f864a0f244f18c9919e224146fc8ead076220d431e867f203940f64fe898f0d693d3631e8f4ca07717042dc80cb021940e633886791eba2bba81bc0bf0afe16f281ac7ad171940ce2a386b8a06317742fb8ad4a05f1dd4153502d805600a4031813aa0572b4c7ee8b42a053046c0af502787922b0c5fd8ab2a04b23f466e813aa04738cc7a19021842e2ef280fc57f018e16f280ec3251e860d1442f80c1116205ba80dc819172540566338f809fa306cc35a4ec384860fec7e88af31d8640541b98835064a0f240dd868d07622d5c48388f9068a03a443f8ad8a02b2bcc80a83731066406619283c905de0ebc48388f9202f28c45b9501595e62abc5198a750c120dcc8045013864a27e44f988f9123e308c1d883af04121de41538067043a05bc0718348a013331c7f6c325079221ec44088b11fda37e432086431aca30b67a182c5185a23d27f6c32513f227cc47c8c2320220ec2761caf3064a0f245bd837b1d86278c48283af10661dc440c8b769fa30c941e486391bf227cc61183b1075e20cc41a82ef1fa218e46fc89f3106a19f433f883307920c9461183af05de0ec44fe898f13f223e44ad8609194e2f4c7f68a9314b221ec5d888b102de03ac1a4859303fa3f827f6c3731fd9401e07583489fdb256c5e988350cfe19c441982ef1a2e23e41928e331f363d0c1a2821701d2401c7ee90089fa319f433f86391bf227e46678fed15fa3f443fc4fed8c123fb2808c3251f360d14071816e9fdb18e46fc89f911f2256c19283c9194e3fb41bd8a8715862ec45e68bd302de03ac1a48593042e3f825e9c57717a53fb631c8df913f2256c65389fd131e333c47c832507921fe47198f9b1e860d145438ac3042e038c7f6500f935a23c2407c5ff0ea6203a612c68b1849403629785b8a0171a2c6a2500994da2a9c7f65007951e29547f6500586f60c941e489e313c2326467889051bf23e047198f9b068a143410b80e30b16359443c885511e622ac46e86eb02de400e15383b49fdb3e2c7dac67d1f693e2e4408fed1761090e1218f8b102a2c5a800c45117893ffe36f8b109ffb2c4c3d38b0e9ff72c443d28b129ff3039c09f40e191022ec47c18fe118d6164422884491aca03846bf4ff7889e12aa7fac74f1a1d3fce2f48f5a9fe322045d88f831fde3f846354fef81ce037c7f6cd65088a35fa7f5c6e30dc235fa7f4c6791f3d3e2e1218f8b1fcf20545be4fe58f5a2dda7edc373077a0fec19288f511fa33c46118c5d12260ec41d78833106a107420d81bb05de14c40c2831311022ec443088b71aca2f344c281eb02de1a3c074857f127a14242ca4fd796f21e945bb4f8b864a090c7c58fd715fe3f6c572837907f63e827f1cf831a923f862ba85771afd1ac633c8dbc856b23f466e8c5d11f6340c5ed80e90096113c7e38c1b0d6212ba108c21105693f6e57f837315fe18247ed8b9b07f621fc68b8b629fbf19c47eec5eb1eb53f6e5638a8b0ff2278c67883fb1fb310b46b74fd7902a090a7eac0eb01c6359443c8bbf10e608ec02782729f430ef47d04fd392be24f27e8caf506fa2b2c338867915de046c2eb85d108d217a4575873f089e1fd44f189e919ca312c68184a70d5616442cc87eb067a2fba7e7cfcd04ae175c34d8f969f9b095c24a8f969f97113c2ca4fc9815a02c413b4fc7889e1d0c2c887eb17dd3f0617482f304dd314e1778bc491db1fe44f18c4b1f8110b63fc88350cfa19fc41989e319e23e6c4828c4b042e00b41928fc7120a312c10e8217044200b419286371f06314c43e8bb112a61ed43dc82ef11da10b41d7833f0b293f1e7df8fc70aea164421689529f8f216442a88b1110605bc7e2c2ef076d3ee610d87f913c633c47cd8905064a3efc7e2833f1f713f163fc89e3189631ac2cc8f7508a235927e1c881176235947c184510b313f064408883176235947c1844510aa3efe2bb80e318d511162ba84450b213ef666789069f772b8c5478a550ff2278c4828fb987623e1c1d74fb78442333c3fc8b849f6b31f43594fb39f4a0a9a7d8c9891b813ebe5488d5f1551127e24f86b89f5b179c77b4fab97061e945c04fa98dbe2d727d3c5ff1ded3e962ba8fa38dd6247a7d0c0e91d8233e41a24f9f8ae216f27cec571123d3e6e19283c71f3303ac1a24f8b84863e2c40a8f8c9f2f007400c80449f2b0d140c383b09f2714043bd4f8d97363e3457f4f91979a237c15383b5018205ba7c7c04b095d3e361bd8ac715162d4c1fd8d17106620d45b185310ce219fc7c287f70e6a1d2c5c78e2d16813e164f189ed19e224144338f849e2b1ed478a4f85864a0fec1de8f8497f708843a08bfb1c653e2e121881516a62bfc6d9867916c617745c3880b07f6279c1de8cf112263b041c98ae49f13061c7c3c2ef19753e161a283b108363b0420e80c1030a0c3c077889311053c860608f208487090c7b44bc9891a2f227b4cf6916153dfe34486871eb21bb46bf8f7f17613b9e3168eda8b131ef438c4243848616245a38b650ae62df47738b729eff10047bcc7b510653b9e579832513ce23d477388f28b130c941218ed91de616241bd8db30cea19fc33e8b45145e29c45558b710ff2278c6258cf11ef22ec44418f7f12a63e047c185910b2610b407188550402)) (q (ReplayFast.packedGroup 6 0x175c2f48469153e1d2c2564f8b8c6e18ec33e867f0c120c941bd88c11e1e278c678890518523e0c6b288ab1f160f14002816f1f730ef41d84f8b9fbe2054545442d8cfa19fc7c5840108590f161bd8f0f13c633c47ec426984d20f146d94f6f842e0d1a1e2c609064a19fc33e8fbb1526285c52c8afd15da0df46a380e913c6312c67885991f360d141a383c51ede20cc7dc8af49edf19f47b78fde9f773eec7db4d73864a0f1c6b94fbb86f203a48088fbb1f430c947d0442d81d20de433e867f064a351c7c589e3011633c42168346a02302cc05780ad0d7604fc366898a9f77100433e867f0d5e3e2e0748379064a351c46089e313d6312c6788cdd18520d1c10b8ff1007600e409d426984d22bf45768db314b2285c54983250cfe19f41fd88331d9e0ef47df87f913c6312c67889051ade3e6c1d781fd05860bbc7c542699b6609a47dbc81516a509a61fd883304d202cc0578ac30d763404787426984d223e41de83731f6e38ca134c2691ed21abe40a8b9a84d319f433f8609064a09a4571837b1f7e0ef47dd4269922a241c33c867d0cfe182419283bd06e6106c20e83af07620c3c18986af04d22a1c5d88bcd02de40446288bd284d318247df8f0f02de278c4f488b119e2340c4d68bf510f638cc01f8007007200f45368269054e12b45428a65179229ea7b4c37b0ff22f847cd48c186f64052121c8c104863da280bc3cb058a0eba7efc40308022ec2622c54708de12b2121c8c104863f7c58290171616416c6228db2a0c331f429784ac988b188c33886790d5a1aac58385dd17d63d9471e85cd1016168c083872301b611a41b88143087e12d45668b0302723114253505b9fbe2c14585905b159a32b44ff886720c236ca835c7991785418633c8b070bba202c1b8905f87f641a282dcfdf1e0e2c1280bc8c1162a090c7ef8b05152e297450d8b0b15ce417c1c287f913c627ac6678c99131e405c41a8dbf08061004831863d20c2416a831c8350802100c41286b31f6a0f2c2838bc4a02f2b9c1c287f913d232ac4f189050c122a5c52e8a1b0ce219fc33e8679160e405c31e863f20c620cc8358bb1179a2f0c1e582c520db0ebc1d9832d02dd41ae1c287b920da2c3c3a58e2d1605418e54b8a5d1436100482dd06b1761405e33c8b070cfa19fc3388ae7070a1fe44f48cab13c6326454b8a5d143620941e583cd20c6416c419901720db0ba43dc82f3161e09d4716804b1605416e33e867f152e297450d905aa0bf2b347ef8b051616417c6d9506b97861e2c77950638e822c3282fc6710cf23d745834fdf95ce417c1bf906316162b3458a83fb1a2e20d47ef8b06a0c73b3c82fcb0b20be2c541fd906313fe219c68b8835160e19c47ee8acd20d30f0c833c1e90839419654c8019003a006c4ca5063961618e4656506190621ecc779505f961618e43fc905d93c63264656505b8802405e5d88bc30f123bce40c8b109183230480b8ef2a07f32646fc501786e6405a74fc6391d3d405e46090171de73bcc579501791820c9412183c9207e2d941fd901711ea23fc61189ff076220d43078df8a093278c48283b10c1e20d281fc8c104860fec6408a2f155640fc3fc8b6f19022aac5388a2f1f2a416c8248ad6a0b7320468b887f16a941660d28162a0af138c4a4806d149e004282acd531bf1414e0de81b3027919de0e086771761414636e872b0e013b0e0dc901c91833b0c304824311822bcc1fd837319772abc5198a75064a0f2482689f913e623e46118345076220cc41a8cc7030e030480c81bb1975413e5e6816ea09b0c941e48df90a1a30b4629818b032a0ec4825c345208323e44834d099a1204fa629c64510be25ea4bbcc67068923be2868325079219144bb897d12f622ac0368f43058a1e2c47a88ff076a27b40b787f700160034067873511de23ca460cec30c12090c1fd88c115da314c8208834a08717dc405504186e219e4577904119222bf2820c37d207340e45654c53906a3e5452c8a93064a0f2433f867d18a627e44f988f918460d141d883af106603047c34c538cf22bbc33e867f0ce23e5452c8a1715260c941e48df90c4618f43558c530ff22bf42ee8e3d1eca168c2e680db0e4610fc23484b5068a2bac47d8d03094d314e19289e319e2241471983af10660b3c62948c186e62302813c0c101dd390600d89b691834104304832507923e5481388c11a1720d46fc86ad0cf219c431183250792342c82180ad154e3d7471e8beb151e036c0838e410279410e6fc86ad0cf219fc33883c9185a18f47ca83252086217c002803b007229b44588f5d02de29541d8813d0d9a241a7cac32507923e52813c609064a0f2481388c193f227cc36688f91846309c7198f43068a0ec41d78d17106620d410b80c105de19fc0b788af1162224c44d8bf501de04441538779123e23040049047015e02b409e50278c12409c41a8df9079219c433c86ad2096342e6858a2b1eba284a825d03f20861fe45435041a0820dcc8254f959d5a27e44f988f918463e52825ca691546289c304832520563a9c824d04710693a9e7568bad1d4d411e33e867f064a0f2482189f913e623e4611834507620ebc419904581ba3e1a821c67d0cfe0f246fc863d185a2f0c43e8bb1137620cc19283c90f6a0bbc3d583af0f36241c47c8a30985b0c94616502b9a2e) (ReplayFast.packedGroup 6 0x3592863c81516d943162f28f5aa18727b4860c8671ed30fec7a34f0b9ed20fec41987a52182294c7854f7b922a244c47c89051e8638cc1d88f7b075d43064f688671e8f0ef47a350b193ce2d2284fc9e716cd3da65cb837b077a2fec5c14bb78bc22eda7a4c3bd1e913bce5cd8b9906f6294a121c39f04d22b9c585909f2162090c6d986710cea19e45848b071de63da465689ff10ce42ec7ee8acc9ed3188c31c8b050bba38f45f585a30b9a034c7b4811901f6050c0bd90bd0c4214e46384ef387f6179c41985cd091a3bca85fc70b0fd616e2779cb0f0f5a3bca85ec74d101942ee1bf905e8487427c4108849048542e631f90b7879a209285ac457125621e2859c98b1b7e3d346b250b1a13e20844238242a15f0ba41798274a15b04342de50ab86fe42a60f48420a13f09a484f8b169fe308647f850a78dd208ec38650a58b46428e21c851108c1427e134909f1615428640a8b08a0cf0fec833509f9b66205433a8b08a13b1bac3cd509b88e6129a84cc2391c21425e4398878a0eb07a4077504b8ae61642823c8151d9540fe2359092a073079c0ca86b4a033036c2d54e6b8bb6168a685c2e704e932ee3e686b884d30c9412182691a1629d45198aaf15e639ac5be83c907f60dcc65d8b47106a331c4199019207240fc4fc89f313fe23e461188671f360ec420e81bb1f7f3efc0f5503f94662abc53a8df90c5e3f6c81f4cbb86e60fec1e485871b6632ec3048ecb205637e44fc88f9207f279c5b9503987920c941bc908711ea23fc61189ff076237e40dd862f1fd940be104902ea0570c94311860f1c7a0ec406d904aa02323e41a24ec390fa23941e483251d853e563c68b729cd72bcc5578a75064a0e7c41e8b7907f60ef41b98e6b122a244c47c89051e8638cc1d883af106a3dee6638833042e06ec1778f2197621e947dd4d0b84d2342c7908aed07f641d2790cd0b1ef609a41fd8c8115e220d468b867115de40e42ee85cd024e0dd48348f691226188c81f4ea78f1a2bd2685cf7b079209a41928d0b07f632047538f210c7237e44f98c23076220d468b8cc7106606ec3388f949e4340ac753c3c9064a3c8475388349f2b40447ca9013864a27cc61183af05de0ec44fc88f9211a025443d8bb111ca22c480985771fc205bc10b90069e4318e48438bad975a37e2753c3791e420c947538c81144e29a482350958eb22032843c3791a65404652a8fdd14d93e565478fdd154d3c86551863901d24042761cbf31d86421a685cf7b079209a419285871b6619d433f83fb212a0dcc7ca8d0b13f227cc47c8c23068a3c841d850958cea0de4685837913fe219c83450938afa16e2848c7931f0d423e3c68adaa11b00ac01683489ed33da45f5508b8f560a9c472887d10322aea2a4c0b30a9142262e08c05126d421e1da8217054d42163c68b36a1071e345bf50798f32359283acdb30ce219e45778fa11fba2b2a7d0c3751f413dee7bd8aff1b6619d47c24f7b84d2090c7bd907916a60fec1b98fa115ca41d46d950818ae216e2822c04b208941fe3a98d0ea0f30c9441e881520f20fec1de8373062e106c48a891311f224141a28e331e860ec441a8833198e061c10b81bb0cea1eac3d28a7115563e445d849ef8bfe27ba6f0c11b0bd6378283ec5ff0ea641ee1c9880ca08b3e3c256844109013dfe2f38bb69ef741147bf8f7a9f0f0de46b98f4317853c8e1fd83bd1e453dfe7c383fb106a19c433a8f7ea0f321a45b64f8784863e1c13450778a6615b27c3c379107a0fec19288351066331c33a867f14e22aac5b683bd1fce3e1c3d5891510f623e44588d73068a03740b7504587f6205441a8d170ce22d8c83b88350cfe331c4198ac7151618241928379077a3f9c7c38915122623e44828d73068a41141d750758ce219e483a50779eba2b9283acfdd16c541ce2ee8beb0b9a3da609085dd1c7a168c7b48101086e188403e881920e314e427a4269848609a44108846a0df35fc7ef50558c724152830c46911ed40563159014a0b72e4c36f8b849fcf0fec4cec3bd1d8109a6134899d16fa2bcc6d9867120b62b647f38f5d1d95416e40a8b650d122dec1bd8aaf146629d46a388c113c633c46b9881316ee0fec4198fc516e540560b38616933b26746d94fd9809612aa7e2c7b31e293efe43d88ba9f6f1ae428286b49f1b1d2c02590609f1709643904f69833a0354080499d9ed226745cd4f87864a0ef476083b1120a244a7b4c2690b0e3e3433a8f691f0b20545784f699ed20df43fc867d0cfe19d41348587102a29c45558f848857012c256842b095d3bee01f80391df629927b4cf6904d13a961928ea49ed319d43388f691eff3b2c7ae8ad69ed319e4338881515ca3d745b1426984d22df45bd8db3168e2bcc5578a3314ea0c9440a8b650d0e1a247b488c11e1e3dfc4f1862d0c1e24145e18fdf17623f144194f7f8ae62bcc1bd8aaf146629d41928f0f1f7e278c4a98f7f1dc910b637186e10a1a2ef21e2c325068a0ec41d780e303763e1a134c2691b6619d45388aab15e22d145b783fb078909a6134842d1b653a961e38ea4885b10b440a8afe885b3e2c2168fb68d5f14345e1442d86f21ab4074842d015a2b0c09f8cdf1e1d10b6304842d0d5d3e2e7c58fb69f77237c1534f8b8d5619e433886af1e1e3e2c4f480ad151e2a9c681811b0ba2))) (q (q (ReplayFast.packedGroup 6 0x74021506f88d611bc83750f98d0e351287bc37b17f5430611c90b18f7a1c6a848c033006e16b2846c76d0f35422e40c8e370c4141362e990498a7a31c2815c43f0b4540961a3901d98824142809c0b3015a12bc54f50098d0e20c2803c43f203140163418b58a00715cc30b4fed81a6040268ac8411a293c8632e864d16e135466a8874715f60fec7904fa585860eba790ca59142e2a4c1e483251f4a20d486c8833198e1e9457c8f2113f227cc47c8c23075e0ec40dd887b012a2ec445888e505860d2480380e302de15cc48f8feb15e93ece0748d4717c32f841a24fa594b22a4c1e48325106a43644198cc70f4a2be479089f913e623e461183af076206ec43d8095112a23941618bf3069203040c3837501dd0b0e0fe82c3054d3c8652c8a171526400c7904fa38e722bd27b4c201044d3a9e7538afa9e871d143fa4f2190322bc2761c5710b7a294e6c687f88e8f354412187471b66294c1fd83731e923d0c7908fa31d8624447b44ec39bf2190c3ca864110fa23941e487810c5e0c946118ec3075e436400382a69e433e8c7a48f209f470c9487c8c269e931e345594f218d523c847a1d0c113fd3c861e48df9209a1a0c8018a69205629b2616c0e90275294e6d98a8314862afc1fd8a530bfa17bc5708b4f06f230b2529cabf14862a0c5298373185b0f241928c2d13f227cc47c8c2317e60d147a183af076220cc663821701c606ec1778883012a21544728fb2985b0f241928df90c82190c616887d178626ec790879b146223d461183af076220cc66381bb05de2ec2790c3251e1e23e47d2834501c6408a787c9072009294e1b98b4f157e290c54183c9064a1aa452989f913e623e46118bf3068a3d0c1d783b11066331c10b80db018206ec1778883012a215487788e516da0a9c3098fa294a72d3c55f8a43079237e4826868320562d7a098c02b005204c46139025142525b609e88c1915225b23a3cd510792090c6d988c10e8e291c5438ac314a60fec7908f0f06f22b8c2f285f116c22d44346868b1e92404c4194f499bf21e5432186411fd93c863a38ac3150e291c1e483250d06400c5b089f90bca176447c8ae3210e2d42787c74707f62b0c5438a4707920c9478789f913e623e46118ec3076243646638b51037642445d84f0f8e8e0fec5618a87148e0f2419286a9209a3b0c47a90871e1e2b8c34685e516c1294e46087470ce2294c1fd88c10e8e2b0c5438a4707920c947a486870d12400c4fc89f311f2308c5f98f43075e436441982171e41400e34486871bf21e5431986351fdb2f0c86c8bb09e9323043a38ac3150e291c1e4832516de3d244fc89f311f23b0c1a28b511f0b036c8774f4991821d1c5618a87148e1aa48268ec312223d22787d0d920113b0e1e4832518460ec486c8cc703763fb2529c37915c63d6c5b0868311821d1c7c28b6e91df1e045c9474787920c941bd874714a6278c4f48c9919e224144e68df90f2a42341a190d91d4a1e4c3c0821711de0ebc1d88833209206ec80e908b155523be75283250792423441790db1aca3b0c46e860f200523061e483250d522e5c5418a43157e0dec5fd8f0f1182278c64c8cf1120a37e4752850d10fa26ec3cd88ef200b0ebc3b8883291df278c64c8df907921434678837b1d4a24145fd840308023c44343900511dd42465618a470be24242856c6231bf142468488ae2a03715c407190ac9f7718cc31a8f109f0b1e0480d4f0993e6247430a4ef390322dba6a8c2431de63c2457f8afb1b6635442f18f8515dd3e462ca8e4f98ba24826a8c671107e29645498325102a0fec1de8d5115e21a1c344868315de43dc57685731c9e23d46788c2311e6244c1d790d91066082420d8bb10f4a0c547dd4e4f95de0ef41928e4f068934ce1ba8d329c9f03a47274f7b8ae22bb2784cef3064a090c6d98f0915162b1c5cc83fb077a0dcc7bd4f09864a3c2485885fd0bde178c40a8f9116862b541de83731ed233e484350b19e1220541b990b121f333c44898f68a1ef20fc32e90d317d643dc0a086d4a1ef20fc32e90d317d61b5406981a1020142c67c8883f064a43dc85883bd13ce421c5ac887f15b543de19283bd068a036c8694f91864a1a34345868314e22aac1fd83bd06e63d1c48a891311f2241471983451e860ec486c8833042e061c5d887a51f213c2619286a91506290c55f83bd1e1217f42f785e315c22d3c5af90870d063f6a784c373077a0fec55f8a83064a20545b686870d121a0c5af8f0911ea33c46118913075e0ec4419841b0c260bbc18988f317621de41048fba9e1320fc1b983bd064a3c245a7908710fe2b8287ace3d0b52196c879c4b521e310dc23050ef8c9a169a876c77f16b943ae0748fca9117222c34750e98dbe36e2784c65d1e11439e1bc8dc29dff31442ca4ef39de62bfc57d83fb10661e9477f50e59296154a7c2c6831f09438e34c86971f2d438634b85cc9ef73dec7a350df97b623c286ec039007a29e41108272a1b702cc05887d0a1b310043d58832a1af3f241108ab2a187068436d4ded9bda435a785c033006e28a432e85ac9bdb02dc05d8ded0db53bce1b98f0b1732430c7794f0b86e63c2a86bc0b701761b6286ac5ed21a719742d350d1807e00ec2df50cf902a29c2866c7a51065432e40a8aaaa19301b44a85007864a0f1c8034bc19782) (ReplayFast.packedGroup 6 0x5c00a80132316392c6ba896f0bb6188c512873f0cea381a4e1c013002e00543509219146a26440f4922513d6263c4e189cf231635d44b78623243f19d435a49c393c6326400a8013002e265490f89c31a6d48969028a390ffa214c3a08a3d1cea286290fca39002e0054009921ea447041c51c80150026005c90287f913c2301491152199472005400980170d4226540198031243217c42ef8a35145a1b1c4f08c05187205640839223a43a25bc910d18b139e487e3c18819133148762bd86730b7930e603a8149187207d290cc0150026005c35089950b0e481403a80330062058c0af9091038e188c0fa87f91e16278c43189cea42b34dc4e75205802e00540098371240a274c90a89b70d420ddc4ca521586e2005c00a80130d42265490e920d8bee392a902d20513f2259c4d58ccf241a292490f92152431487e00a8013002e0dc43508995243b0dd44c850298bd640a290ac0150026005c1b886a1132a01d4019803106e6286490a921ca4330054009801706e21a844ca8a3906d20d9c083811b047228b41b98a19241e260c90c8d1d0eb6291290ec077006200d414882970eb6480290dca390e521b741b48367020e046c11c8a2d0ae211cc89752178c7235b290ac36502b2057c0e485fd03e9481600a8013002e0dc43508995240a0dcc4bc5205a40a29241b8921522be0dc490b52198ae200dc0188017002a004c7f485bf146a11a423989970bf2134290bc017002a004c3508809132a210c41e8a35239a273a90aca39002e004c00a875b004a484e3c689cf0efe48464098998a41f00c401a91058eaa4412906c371147200c401a8853147a483450c8251109e0a5a906c3a5147148161b88033006a48128b1c03300620fd41b29163083d482e1b58721020e11a424a8a2d241315c42df520784a239d49008290a40b0ddc901c359143906ce0d981b51069480617d8322a3ff046c2f28ceaa3fb07cc36c51fb84b6028c09251f9860a096a8fac017002a004c8fa804b132e17e42f98a35145247de0f480e9027147d609d813d01d207a48c08a34a3e7326448951f184b60dba8f7c38906b147b610281fb068547ae2908556a3d3287401980352261479e35d85230aa947962208bbca3c711cc2aa51e1806600d48efc3e106b544fe89f8024a3bb283c50380270e1e1c342978bb11786114482882190a1a3f842c851db8c5e20928ecc83d19f9475e2b9862f0b25475618b85510fa13d061e78f40a3a70f3c1a182c70835474631c8df8a39f177c2d451cd8c7234da8e5d097009947262ef8e4aa38f230c11351c58a5a1c2a8e1c6230da947063418834a37f0f4c20d5021843a40827ccc3d11f3133363fc8ccd083946f6345846f0b7110b65078a07004e35b42168700a3771d5440651b9806e00cc2ec85a4a36f112442a51b5941e281c8d9c835198e222a8d8c297143146be1e98fb2a35b19342d551ab87a603a431c91a9868a23e48d3c9f91a6d46968b78a3492bf03a44af8d4ca347005c00a801307a60ef44e791a1902e25c28cfc81512dd467640b89ce856b03a415a5145802e0054009875922893bfe11087431dfd466e3118824a3331ecc4405197924e21bc02780e908a54656060816ca327113428284a6a3231fe48c7cd8d0b7d463601b80310ace178426a46fd92421fc44a98c5d11fe278c2ca83470dfa1fea8c5c037006645b2486c85f12193c2e0098017002a274c2f88f0aa313274c8c3c5dd1c95461600b80150026178c2fe85f9145a26445129183889e448a8c0c017002a004c4e985ef1e15442e2b9910a9fa319ec7e8517f8c4635d28bec0510275442e074910aa2f723cc4f0517988063aa2645c7a9191545de8ba841d0322063449e5175832e064c49e51738d1616ca8b8c223079e0d0a8b7c017002a004c31186391aea274a8b6c6570b5545ae2c78346a2d31ef47fa46f39896254c3798590a2cf1fe44db5165820e458e0ed8158a2a708845078a07004e1e3c8a98beea2c31b843718bbe856b088415a8346a2bf01dc0188035052e0a6c17c83229dff113c5f783470fd63bfa67fc017002a004c3a6875b130633fc4bc515d92be16628adc5eb22b30e6c4055157802e00540098843228940a60198031205145563cc91538dc21b8c5de51518dae1ffc369514f8bde392a8a6c16302be071c0fa4079806e00c403c907789a241dc26a514b83d224046a64fb18ae2005c00a801317a2113c51e85910e9a312c7d88024a2931c3c8a3c10b1ead45163c68024a28703ac8a0c45108922ef289fc78d147144f63728e0ea277045c0ac5139839607d289bc5d90b4d44d61cc913381fa0d5a898c3bb06b544be2df912d9bee1c3a61fc4730e6e012c3878c3f095944ae3ac84d4a25311e423d8bb2a24f0f9c1f48080a24b15cc79551238ae203a44af8594a243159c269511f886e1262175c2eb04060a9288ec7ed0685446e0e581f2a2330e34603836701a6101c09251178dc60c9c48f4bcb87a60dd41a5910304362f2a88ac6e3064e254a889c38d06cd443e01f910ea22317742e6510f97864422886c19705922f0a885c3c90c5e31461a28c510b25442629681c11761441e2be846b0b7d44161288391052d440e06e8329068944061e9837511f2228c1a5834301ca03743f683270e021e5c3cc8443177943fe3a087f6a1fb117c73550fb8036)) (q (ReplayFast.packedGroup 6 0x16bc5148037006600c426784d10ace180c61c8a3502b2041c7f45165a40a28e42df8e571a73041c69c515f84720a5a84dca390a8a159c512844f2135451e40b9146a2af005c00a8013020e046c8fb8990a2a707a409c5147806600d403b807506b20fca89fcc7d0aad11160198035088a480a7d8c11701512f2e1fe910e888b481400b8015002623044db87230ffa27a46818cab13c633c46258ce51472270c5148a07004e2f2c5228fb114321d743a88a251306113c36e8bef059e086c7ea80e301d203ac89f85070a1a11142578bbf228b21bc026513f941e281c0138bc31aca21c45df804d205311b42554fd599e2312c5078a07004e16542cc87ef1eea14347cc8d649f631c8c51c8a0f140e005c00a8027002608845e089970e9e260c82884510892322c1948327177e215467f834b079e0f4443c4cff947211242288221141e281c01380e9232e3f541658276991728e41108a0f140e009c1a38f4101d23f525e0ca390442283c5038027089e2fbc7e387eb0fda1b8c370850d0b2a3e647a08bc09797481400b8015002623044db87230ffa278460289e91956278c6788a39138628a43e58bcb12f21d8c11083170efe279c137899912e208e41b38407080a02a43e1920a97971f2c9028017002a004c46089b70e461ff44f489ad1796260c67f8c8b06cd37fe2fd84cc9917322c51c4cff802e004c00a87cb1796260c4f489ad147201dc018803524020a44645c2391a392f2e03b8031006a481a460ca39138628a49028017002a004c3508995118228d45e589cf107e202c40485fd0bf2178c3918991144a28b4074844f0ae216544ab895d17e22f6c6558cff004a366c50c920f130611cc4ee4bcb918228d400a8013002e2f2c421913e9797230451a8a39002e00540098bcb132e17e48a28810979748144e18a29118228d400a8013002e1a844ca83d31472283c5038027089e202c8c285fd0bc61fbc4c88a2d01d216544ab895d12c2256c6028d0311fe27e48de834b1a6e1e343cc86fb0c82190c0368bcb12a211ac2ab84a6990718e48a348c1802a004c00b86a1132a270c5148dff139e23044c88c8306d20fd40098017002a3e848d04c8383d203a49028017002a004c08381390d9a24547f391a09183004c00a80171bfe273c4608809101628e44e18a29205217fc5168a250cf2455c7d848c18026005400b8dff139e1aa435089951472270c5148033006220f40128c83145a15c44608a15191617fc61c87ff144a05648af844f0e76041c4bc8fe912ca339462585950f22038c8a981950b21322e03a803300624532460cc83145a19e44e18a290ae2005c00a80131bfe273c41e80250d42265490280e903d2452c31d8c8b0d72459409c88c11fd1459600b8013002a15444cb85450cf21a844ca9205147200dc018810702160da41b583f50472459448a8967135616e468e8469147a1d4c267516583d2281c0138ec108420f3c18885489917270c5148c83145a19e400a8013002e1a844ca8a39229618ec0f480e91bfe273c41e8025240a283c50380271316264c4ad86cd10ce04e4083810b06d20fd4760842119160f3c1888fc29907005c00a80131bfe273c41e80250d4226544e18a29240a28e4814899101d207a4641898b13261b344d588670272041c1b4836b07ea08e42108d1d062e28f49078a189907005c0098015205226440f489c314521a844ca80e91bfe273c41e80251906004c00a80171bfe273c4e18a2922af18948cf4c83a40a28e401b8031002e005400986b50d7619c42a28551132e179c26a84cd0ba21d4c2348107130604e464189dc9bff005400980170d4226544e18a29240a18e469b89f913fa256c4b3898f1bfe275c8148991228f46ac3f78d489bff00cc01886791a9a3fa435a91651429270e00b801500261a844ca89c3230e483451689911bfe455c51a81e90cf2451c41e89cf234a379635a8de51a6d455e00a8013002e161c51c918122ae273a8a3c017002a004c01289c31bfe48344c89187145a1aa40f486791092462c4b791470d6a1ae43118551212217cc4cb51478af6262c4b385bd238231fe0838c7e9bff005c0098015241a26448c38a2d0d4226549028a39101620242f785f3146a28940f48679228e00942a886b9131637fc2bd878d12de462c4e75147a30e28b451a867903d21c8c9028a39141e281c00b8015004e004c3ad874d12f2260c110804b22fe1ad44c586cd1a5e24ec6ff813d04e6192462280cb228d37fe3918a39002e00540098d2f12ce34fc51e920f0e9a25e46cd80249387005400980170d42265490289b7138646c48dc86230cba37fc4e751b1802e004c00a91b1139e005c00a8013136e48143fc89e31932005400980170d4226548bf8d36a4470ffc5e251b1802e005400989b7240a28b43fc89e1180a462c4b7857b23620da408392198d0616f28d8c013002e00548c5896f07ea47024e1c017002600544db921913221a844ca8037006628d40f489c3236228b491189cf231625bc33981b18362368a911d20507a631fc66651b1802a004c00b86a1132a481451c836906d60fd491389cf07a63b0448a8ccf0ffa214c3a08a3d04a228624e1ca35002e004c00a921913221a844ca9205147200c401a922313ae270c1fa8365244e273c1e98ec1122a333c3fe87230e8246c2913d2051472) (ReplayFast.packedGroup 6 0x41445f78cf119fd2a2651c8017002a004c4bc872b0dba02a49028d7514522a241c9838b136e2654429822113c627a46728cf1105232ac8288bef19152a2612f8a2d0ae228e430486a9002e005400989790e561b74054920513222a241c689b710a6278c4f489e119ca312c6558d03135a301460f91a120d61c343d09001021604243dc919f043209cc137812b061a0c5c216893d148a190c84d87e51082273a800ca39240a005c00a801312f21cac0548a89071a26dc42989e919561aa4304899120d646d412f8a2d0dba26b438691a10ae227846028c1f13da219c4f58cdd13c6312c6728f9f0d1a40040f187b923b946d6189821f04dd400612f8a2d1472005c00a801312f21cac9028a0f140e009c09c813d01ce037c216842104de0bd410c9128885b28e45078a07004e0c4c1878267200210b2835d1a104be28b42b88a39002e005400989790e561b7442989e9135a27846028c1f13da219c4f58cdd13c6312c902823d0476467c7cf906b03ba070409e8263084141ae11e823b233e15c451c8a0f140e009c5d8912912aa037c49e8595027211440f1906b0c8d467e5078a07004e467a8d0c25f145a15c451c8017002a004c4bc872b0dba214c4f489ad13c2301460f89eb240a283c50380270b7e395c385810b021208f47ab8bb1089222d44a285010ede13928c6ca390ae21654224872b0dba283c5038027027604fc085810903c63d5c1398275043e0c3c8ee4a89802e004c00a899104be28b44bc80a9240a28e44ca839d01d220a449c9189132e17e454451898e5611cc7edc44f1fb12a269028017002a004c4bc8995132203a441489c9127202a41ce825f145a28e439587031fb6009418b84990a8a1e9c3e8449980ea00dc018801709aa13344008499151202948fe4fdb806e00c484d912a9f63159c8954d758c9a35d267fc8291917142c2248cff088a322a734cce517dd2fee08d8f5b0bae17a42314829947208846728cf120a20d2c1a382d107a2481a12fc25f103a097c30485af1472005c00a801312f202a49028a21105228741c6838b136e264442989ed10ce136c1fd8bab20ce10743dc81dd236920a6510920514721cac4f38cf113c61ff452480170026005426d9187145202a41c98991122618245078a07004e419c7ed425fa342288412f84db877a47a212fc017002a004c4bc896f2342288451c86dd015248145fd8a1d071a097c4db82cb10a627b44338e6884bf005c00a801312f225bc8d08fb1144228e43958703015248145078a07006e00c4013838d071626dc4c8885313c627a44f589ed19ca312c681886720a208644148a290ae6165463780e701be14343128bc31aca28d45df9029132e178412f8469099a13442b3876284bf28e436e8a0f140e395c45a823d04be136c5d883f9083540a60259028905301dc03a8037006600d44144fb1944228e436e80a9240a005c00a80130dfe2fec50e838d242626dc195823b10a6278c4f48953195615cc7d8918c97f728e400b80150026279c1928bfb11ea23cc52485732311484e5108a390dba02a403b8075006e00cc00b8015002600d41c6838b136e264442989e113da484c4e988298b560d6c41483f0a42728e45078a07004e15cc228844911e60cb442a88790c62059c0ccc1e301ce0662906c3d7235718d441251a18026005c00a896f147225e439580a9240a46844ca91ab11fa33c462e89e30ffa29241c99187132228a407491d7233946860098017002a28e48f089cf0f0646828d5c3312355482e1e9919ca40f28e450780272407142c22484451ac946ae90291aaa3ef1a2441a51ab802e0054009899512f246ac4e788171026288452091b187f6451a8d5ca39002e00540098a310f0625c48d0c81b133146364e9918d132d467e08581092251465e1ec80e5069546362ed8e4aa30b18bc63751658af648628b1c96f102a273a8abc2211dfe1fb45f751478f5a20ca7d8c73f1cae12841394bc19472088400b801500261c0482886df147a26643de85890e3611a411c84a704de270e2a288c1861a1f8a350c4430dc21c02222ca07004e0ca41938bbe815302a400b8015002600949098a3886a7204c4e740a98152288400a8013002e1a844ca83bd064a23044db8a39138628a49028bc1132e0d4c222922506d20d9c4f18cf113ce0d1450c80e9049a3ec450a44459442005400980170d4226541de8445118226dc51c9205006200d41fa87f921ee27b450c8867053630e6186841a86a7111400b8015002623044db89c31452481401b80310aba133c2348489091628b44c185710ff236348b240a9888a00dc0198031002e00540098035228e0d4c4ca8c3913ae2f044cb918d146a455c054855d0912133a8abc017002a004c46089b7138628a4902922506d227ac66e91568153101c20280a89783111400b8015002623044db89c31452481451c8031006a1cfc22787fd13c627b46728c4b19e2219c5e08a19052e094414d8983061a1b745f7821b04463f54074833f142a458c90d4c39a28e00540098017006a00cc1a98995088a23044db8a39138628a490280310ae21fe44f189e119ca312c6788c051872289439f8bc114320a5c128898308e6459261cc9c31452005c00a8013118226dc90287f913c230142b88445187211a42df9165020e28f41b4836b04b2122c20380a89873))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39422682e5178900c60098017002a11144e981270c06273c8c5896f1472262c1a98a410efe29140189187230228b451a81e90ce645fc35a4031802e00540098031077a097c4b843538026005c00a844513a6049c301835284bf004c00a8017024e11144e98603233900de3418bba806327e448a8013002e005422289d3024e0cc40998a3d0152481401b8033006200d41ce82510ea20a54186842303d228d412f85aa8c070cc40998a3d015228e400b801500261e343c18a4513321ef4301893f8ea23462301c7bd00ee005c1ce91870e9a162438d825906421f8c73284b91c9511160748a390662049c0998a3d0152481401b8031002e00540098445079e307c47d8cf1139a32ac48989e30c0625e41ce83131452277c62b8a35132e17e43a984d50a8a159c49f8024888b03a451c9205002e005400984450442322c4b088ff13ce0d2c9058970991748140998a3d01d211140548331024e09741ce8a291916165262bc743089e315c8ab4a299472088400b801500261fbc2b8834713ae23ec5148bdb1dfe2892645ca39088a02a4198812704ba0e740998a3d002e0054009844f132e28a45168d4d191617e451a91a50c4a458a645c0e9147248142228221026628f40548331024e09741ce80170026005422789970ea626444e488d3006e00c426a8545127e29142b38a35190647644e7493f947208840998a3d240a0c5c39e87d104de1e8449f4a298ea600dc018848d0bce134250cc5f9100d264651c8a0f004e312c678834706961fbc1e892030b2911160998a3d240a286430189e313d633742224603802e005400980a9072226dc90287f8888b28640748a39141e00dc0188017002a009c0098c4b19e211141a38f9904363f54228844f08922f0c4cb8c8b10e21d5c4eb8051091a04fc26881e90bc228d2099c013002e00540548133071226541c889b7071e26443018a291472481412e885313c6312c4f58cdd19e203a460f84451f660ef44b891af0026005400b919c888b03a451c8a0f004e1fbc2ca8451089e1124222886f1aca01440f1813e9917283c50380271aca2f0c5df8871021245f260fc3cf04460d2a544c473105315ec33985b88c07004c00b8015105225bc0548133071e26443018a35072226dc8bf8e5c905328e400b801500264882301ca39002e005400980a902660e444db885313c230144f489ad13c633c464c8727071226541c7899104ba1b749028a0f140e009c12f91b9212228b42f68a2508e6395c38582f3085a25bc8c589cf07a6440c8f682411192233c6bf857d220e307c69f81bf012910b62bd86831a7d097e00b80150026188c32e92148363041c1b7413384be28b400b8015002625e451c8037006204cc51a81b10b0e15c42168829136e214c4f189e913c227ac6728d03180a263c64589910c0607a48c48997151216e474186b89513097c51681330cf228d2414c25f145a06c42b88133146a005c00a801312f202a4902838d072626544c880e903d220a445089651312306c4cb8679015200dc01885b90d7211a42a284cd100a133a0d8c133146a097c5168a39002e005400989790e5602a401b803313a606c41c68393132a26442d58e4b044207a431185f3144a11cc54489cf231625bc2bd867310da16e2544c01700260054054839313220e344ca8a39141e281c0139101234d06c60098017002a274c0998a3504be28b44bc80a9240a28e45078027136e214c4f189e1193233c460281b112de462c4e78a89024e0e2c4ca822107a61e5c3cc834b06863ab41948efc9513005c00a8013136e26448b784998cf2368a0d8c017002a004c4db8a35006e00cc2bd86731a7e265c72585f503622642099c0a91472005c00a8013151225bc09989d3229e26dc42989e3193212644ca839d1e1617c44e790911493188c69b4499802e00540098037006600d41ad85ab0776188c32e8825139d04ce51c8017002a004c4bc872b015248142168133134a2f6c47f89e90ffa29241c68393132a264411080e923460d2a216ca390e5602a49028017002a004c4698cab13d21ff4524838d072626544c880e9105104ce51c825f145a15ec00b8015002625e439586dd015248145078a07004e322c4c8842d0442087c10c8a1d071a26dc42989e313d227844f589ed189624144d68c0519ba219c60f8cff0932395c3868479026624f48eb86310c5a273c5e18d6523c22ec45df8a2105ea0bbc26d8d75865a0eba099ca390e56283c503802701be44a418782f504ea04cc21044999472086410f8a0f140e009c11e8261176222048c680e71fde18b45e1442d802e004c00a8c8b132228e412f8a2d0af625e439586dd0e0602a49028a0f140e009c8288bef0892265c2168a49071a17e44ca849901d215142b38829004a25944d489c9062e307c67f826f0fa23d5c38481090b7d10b651c8017002a004c4bc90510892114439586dd1916264412f8a2d0af648145078a07004e214c4f189e913c2312c4d68c05183e33fc6ba870d236a10b47e0893d176218c45e14d7584be28b451c885313c2301467f857b002e005400989790e561b744f489ad183e283c50380271eae04248b24cff821633fa1fcc16907f2070a216c0df01ce09cc137812b085a33fe3428f9e991728e400b8015002625e439586dd015248141c9838b136e2654429822113c6) (ReplayFast.packedGroup 6 0x35c4797cf2f0b81388e3a58e219a322a526b8c90f154202ec05c892313d61fd43a28d711581380631184ff0c9a2ac433c8dca9b131c8c487866d1572026404b809b1c56246c3fa883113c230142e085bd22ca3e7c3f5857f155a2a946c48a950ea22b043d289e49b131fd4715891b106a278c6728d890b4537c61bd8e209b132a8455a8a510156283421f8701043241bc711490f8cda243c55c8e2b12362ad43a78ac117762af43c68d4190262b22487c66d1c56246c55a8ab914a202ec05c80b50156283403984d309aa11a421b843f08ca243c3fc89e313c2339460285b90b821fac2bf857d020e20c441a87a107ea0bd40de836f04a22a543a0870104321f8c6bf8ac10f522ec248dc0bb016e19c433c86d31561243e05c80b7016a026404b809b06e2246c548816102c6034c07e890f04ae419414c837b1529232e1b8816112362a42336cab51a82232c311866d156236245644d41956a232c5588679156a232c558885313c230144f489ad13c6312c67287270fe640045488e011be202ec05c88310f421e9c6a04df18dba40ac3808fef15621b7438185af0436088454a906b08e62a846f8875d109541ae6028a51015628342dc85c10e1e39542bf857d05e61edc68b8855037a220a465c8cb1bd9400655a885313c230144f18c4b15623804815885313d6263c4f18ce5199e1c9c36e8a510156026404b8a0d01361c041679001155a205456487a30f1a36fc3cb900b1a2e1ee40368bc312a22ec40de81b31cde155435c500190a6278460289e30dba29440558a0d0af647048b2895912a616e417a810b021207fc8944e018132025c04d8aa50ae216e4700843f0b2218e43128ac9102a2ab26c4c67914a202ac506885313d6333c4c78dbf0f46402c68b87990f2e1ee47e88bc48933362454885a70c4613fc32684991561362605b80b51b113fbe54c8fe381fa169a712c7010fda0d1a465c7270fea1c9c3f988cb159238942d780bb016e025c04d86d30ce21a9c41a83fb1c453f56269911f09a9232e4f489ad13c6339436e80bb016a21045608d1d13ba11a42398e01154210fc269870103f627a44d6870314a202ec05b80ab0cda21043698ac10ec619c43d38d1d13ba097441c844508f60ff44654fcf8eb63f361c888089f2f219c20d4f0b86d647e41b44eff8042040a76bc3dd07be0202741c679106216e4297847e9ccb1d546234e61904a1e4c1e68d649cbb2fc46028e550b7217043db87eb0afa15fc8a44e5597e2301485f4201859e0cec0368d6512a626f437a82010f361bac5df4e4b8882163c1a58345059e07fc1948bbc9b3717742d145838b02160a6a9c621103a07140cd817a99ff1efc34b85429917249430a9003106a14ac0dc80c1030e0bd443d8883176222c442a8feb02da0cac4a94bb98cea1fd44f189eb12b231bc492898f08a2113c80188351f6a1acc0dc82f51771316e30e86150372062c76b4c31914623e488e87009783159c2f686d0975b1d4453bc24f0e35063e7a686b30d6a151c0c78bc494af193489b4a459aa62094520c6ad199928f64198cc703660ba45d84a3980da26f43cd4a358dea44724a3c4e3128e22c22a7c54f0c6e0d4a516c1e70c761ad2514c1d3024928960d3810094430c545e24a1d884e424a009c013224d286600990e2942b004c87d4a0f80263f32503c0131f2d274e0098fce813f004c04f49cf802629da04ec0130139010e00980428143004c0504045802601124dbc0131861011e0098046932f004c52b46678026199a4cac0131cc126460098e548103004c040497981d207a40998c1f027e3f8c438805092e31a0c4184851833e05ea301c7a10e4116362278c6e89b70d5c1ad83970465111634683ff10710d4e33c86b285cb159c3a784ce843f087c10c8bbc84bf15c42ca8221026611241a3834b065245d442a82d110f104ce10d8327068d02a63ac8a1880ef17e477b403398e61652018c571004f03a462b402582460da200bc3910eb6204200acbad17e5004e51c8a0f140e005c00a8027002648140548025142a0e4c1c5838f136e26544bc82210e821ff44f189e1124a30140188a410dbe1e0c3c389cf0066274c785918b239228d44b78ecb145a256490e88350af61dbc0de861d0c2a062c7e2403399ca28e438089910b1a03ac90389528063004c00b8015147202a40128a15071626541c7897904420e4c4db92050e821ff44f18cf11ade206c4b840258152009450e807703c6077401991e11442136c0189205002e0054009838d136e28e41c489790e821ff44f688670266283c503802707f6331c419841b05d20c5c5d888611786271c3c287ba80f31a0c6d940778152009450e803323c2288426d9205002e0054009838d136e28e41c489790e821ff44f6886710a101d64a6803580963e3c8f584aa8067005c00a8013139e009450e8a390f06266403b8075006600d41ad881b07e100c600b8015002628e40188017002a004c51c87872421009651c802506a61e1c52040318f32273a012c013002e005422289d3024e04cc51e92050c06273c01888a30d9a34bc49d8ccf22ce004c00b801513a628e4907918112f228d412f80250e7a366c4cb85f30ea601e212fc1e91472005c00a8013241e25e41109187145a283c50380270e9a47642f991f5144a316c085804b18362f04622827304ee)) (q (ReplayFast.packedGroup 6 0x17942fd8aa9154215c418a89e319320f5462583f303850f561eb82018c8620920e1c31513da219c0b882b70bca2aa42b88db71592221456289e1184a452409386a914a202ac50682010386217c5e18881117641ac85f81eb10662ae43d582e9158210841c08a950ea2126218ac171056e17ec5508885158a37d470187f4840308040b882b70bf62a842f28aa9110a2b148a48db71592049c35480ab141a21bc45b894b1aca07ac1ea8381152a01343378ab91bea39d424c8ccf07ea1d445608315122a449a337c73308e61fd44f48d03095a1e5489f43d587aa1fe44f682cb10ce108a1f9c64108961642100cdb7159205c48a48885158a0adc2f28aa90bf62a841f986710ae20dc43fc89e1184a30144f48cab13c633c464c8c4b024e1aa452880bb016e02ac04c8097141a026c1c7838b152a41943a583d31a6e188c32186411c961b5c2ca884501c61f2c1008343064e19bc4198ccd1f823efa337ca51015628341fe906b110635fc44d810d220d0fce2b883710ff227846128c0513c633c464c8c4b024e29440558099012e283404d883507fa0e2c441906511360f4c69b901b0c8619047258594856f22145628db7159205c42c380bb016e02d404c809700e201bc04d812b155219bc75986d3155a19c4317857322c620d41fa83fb02360e2c54e815b07e63a5408283b9003e0ada8b1c12b1552369405b80b502c6036c635488582e202ec05b8097013638ac2fe86d322c60fec54e8d5f110945261ff9163158a452441a5163816e05c42fe8e2b0176453e61786d29beb05c43fc87f507021c8c6fa514982e2026404b809b0d1a1a24554866f155a179475951279b6e2b2435480ab141a22dc6b281eb07aa107a510c311144137d624c8a948a0b1bcc22a417182e202ec05c80b70a0a2b0471586d70ce237d26acd189187b11cc72e89368a0b36dc564850502e202ec05b8e2b0dae16bc04d8097187a1a9a4f2cd790b79221640e86a682e336dc5648885158a210c56080970132026c0b8862f1ab22ab2442ca91070614143fc89e10ae230942828db715922a443fc89e1180a025c04c809b02e218bc556857114a202ac871888520d62ec441987b513c922166db8ac902e2190432180ab141a221287dc0e90695438e085868d0b794036298900c984b3014612506b94a202ac1fe83ff176122165e181c38f322ad20b8c8850a0a15c454885af1b6e2b242c380ab141a41ac5608843158a04ac1c18dad0c0a31ac4f189ed01be039c6258c990b222094656850b05a2217c5e188b102e2070c85f8ab90e9e387c55a50bf94a202ac8058bb121370ff4849c7b91065070e085868d03660ffc0e1506b812e026404d8885155a36dc6ac4e1b8e9232de025837f196d221628286831b6e2b242b88a91156a386c52880ab141a36b41c1906a8a0b2aa44428ac50a0a2ad2848c62f01d241be69b8e19991a475a282cdb715923864282488595222ad41c18aa91b6e2b2452880ab0132025c506809b110a19c43488aad0c5e15cc3fc906b98d6278c62585911062112464548858cde2aa46db8ac9017602dc04c809701361b4c2f08aa10e7e113c3fe89e318962214556862f209522166db8885159140ae0368984a0030f5420d4db79b6e21045608813102e2af45f68a9c9fdf0c5c2114f6f881232c26dbcf6f017602dc6db86d69d6702ec05b8eb30da53dbe32884fe9d671a440958aa89b6308848324da59b4a0e0c6d84e2f87fa0ffc8cc4e2386b2034c4c84cc586fa3ecc0748cc49c03077c35a4df18596106a6f6c36f050a0da25f1c7f517c61c02639cc730fe935c66788c9907b23acc1a5491b93c62494487c6150ede20c2465d0c90aa919b62b88e1c8b6b47cc20e4525980a34fa282c5e31bd9126605c80b504a20e3c14c446b816e02d41c58160825b0c9c7b7412b9ae211ac2da857d0afe1fbc3f5866d1572232c3918ab50fea2784715891b121e278c6728aa1189627a46558d03180a04ac552883510620bd40de8cf10132025c04d812d20ca126429287a9094e2b0421f87510b4a2a5406d8df0893329440558a0d1762220c6bf889b043640ec380837d087e04cc06d85a488d719b455c88cb0e462ad43fa89e11c56246c48789e3154235c4602883510620bd43d081bd19e229440558099012e283404d91bd0b72220c234846b025a1c848328251222a2a5442a837b044202fc1948346825b19b455c88cb0e462ad43fa89e11c56246c48789e3154235c462589e91956340c602812b154a20d41fa89eb19ba041c1b78369047209441b8838b152a2a4424c804b04ea036c20a813e8257041c05b80b50ae2113c8de85910b2a036c0ca815b152204b4085812b095e141452880ab141a20d441883f505ea0dbc5d8823904a22f0c8da8a9499af216419748cb921e2a843368ab91ae2041c46587f913c230144f48d031956278c62585af01362ad4715873f1236380455288310f421c6466b84969c03041c52880b7016a02ac5068571089e16e42c8859508d211ac06d8195206e056c548812b095e141438e823904a22a5410f82729b13125c38c48cb816e02d44654d719ae238044184d719ae22a946c4890f154219b455c87a11c5e388c3fa4e2f8ae2278460285bd1c0338ac48d4d719b12243c55080bb017235c427f864d1c022ac47178ac09ae336243368ab91236) (ReplayFast.packedGroup 6 0x1d646d38021004636960928f0a9a8315c40b88ab10cf21d4c38c84690b72259c4c586b50c72350205bc0bf016e2ae470f90bf0f4202fc05b8ab9155a2b0465dc7a51b7532d64648244958b3c1c4098848955b02ec05c885b8e9a1f8a384c5f7217902de05f839302e22ac433c85af217e02ec05a809b0e061e9c6f58ac1159202dc552863917a22a842ff8759025744ac88f84d2816f1c0c2d780b7016a026404b809b0bee37f4714880d02c605848328aa10eb6036c08383d308e62a542e0837304422594678834a81e32ae47148e0c817f05c45588ac5017e2ae439387f513d6263c4f08c0513d232ac85f87a10f4e2b046e887b90f6e294405580f1155219e4095885b0e121ae455681270c0e12742aa894b196a2202556c171156203c45548679158a02fc55c87270fea27ac4c790bf0f6e1ee43d38ac10f4237444f48cab13c23014095885b0e121ae45568cb587fe345a556ca510156220c430889b12a2478c81d47098e4e05c45588a51015628340f381e903c2220c440889b1aca40ec384847315421d7454a83812369216e39387f513d6263c4f08c0502e22ac452880ab1f6e07a40f08a911106226c81d8473154217d455285710c6e153e2288c6e81e305c45588ac5017e2ae439387f513d6263c0788a9103d20e0c4f68867217e1e9c56087b90f6e1eb43d08a51017602e4055846b0fca211c410849f0f3a26d45568880893f0b2c168842288d7143428386ba81e342fc05f8ab90f5a1e9c562811b08d63694078446b823605c45588ac5017e2ae439387f513d6263c85f87b90f6e1b740558a0d0bd2177c5508aa5120632ec167882f20d628b47b98bc281e31c9c3fa89e319e2339405b80b50156026404b8a0d0136056c0b0846b01b60e3c8328c1f152a0884828834b0a160f441e98f6a817f2b1485f87a102e22ac404c80970136216c3fa89e913da32ac43380f1155202fc6d2849f07fa1eac1748ac1084237440f4875115222a5408d8fc108d636c224fc0f115522b1405f8da502e22ac485f87a110b61fd44f6886713d6263c66e89e91a0632ac52880ab203620d466386710cfe02544758f5b0ba217345488107091a07a409e8aa108421074025854f05920c6205fc0f1155205c45588ac5217e1e8442d87f513d6263c4f48cab14a202ac04c8097141a026c24f8aa1017e2a4408d85df154a32d465d83f5105e0ffc516836906de0dc41c5838f0472419454a91b504423b4420a826e9977113c0b88ab10fea278c6258ce514a202ac5068cbb0b32165431d87eb106a331c5f7867f059e3f0a65dc44f02e22ac43fa89e319ca294405b80b50156026404b8a0d0136036c0ac838b071e419454a822101c62f8c35086e3106a331c42a867f110532d605f8a91158a42fc3d0885b0fea27b443389e919560ff43d582e9158237443a88a9507023f0420d821504420eec54c866f87160d5205fcac501e22aa424f8aa102e22ac485f87a110b61fd44f6886713d6263c66e89e91a0632ac0f483830a9e2b046e88751152a012c09f813d017e2ab45d3866f07fa32d25d3c67d20652ab60b88ab122f2392a337ca5101563db22a7c171156207a485f87a114a202ac50687a90f56154433786b90d761c8433f882f08d22ec4210841d2326443224fc171156242fc3d0885b0fea27b443389e91956278c6258a51015628342468d0f1fea176c2f487210eae2b045528a9104722a543d487ab07060c5c85591b504de0ffc7f840f182e22ac456290bf0f42216c3fa89eb131e27846028679025603c456087a90f56127c2a781e91975153e550812b02e22ac433c90bf0f42216c3fa89eb131e278460289e9195602ac5068a910bea2a942b88a2d0a9e16e423487190e421d5c11c8a9507020c5c8da8275178621c4027449f958205c455885af14a202ac24e85510c0e1ae409381e11106226c81d84690e321c84128876881e32b1409581710b5e42fc3d08dd10e9e2a84303812702e22ac433c90bf0f42216c6d98d17153a206c1fe83ff025605c455886790fea27ac4c789e1180a42fc52880ab141a2af407886df0f662f8c441878711363c5481d81e7093d216e39187411c4101c6391807122922e9c562914f15721cac54a839110b62ab411a514f974e2b146578dc9152a1d0c5504ba78e461d04393873f152a2ae45d38aa0a2931c8c05c80b522922b143a08727152a2ae41c48d1aa2931c8c1c6880d0bce2a843948743157232bc54a51278dba1c3285fc83320370fec725c4ff1539320e1ba8c8289ff205c27f8ac89c3f2b243c68ac10e9a387a701c099012e01c403783f108120d541b38df5841a08ca6f9c171048537ae3d38ac1107a37ca6dbc75b0fc52ab605c80b50536083414c44ff8f0637aa0b8ce4b158a37d46db8ac9155a2a741e18171154a1aa40558a0d07f613fc7018aa889ff05c45528aad153a13fc05d80b70bb21b4c759c6711b653a560c8841c9c972ab454e83fb016e13fc05d8171154a17bc8a74e03825617c466687f91522078c4f189ed1932219c65691c1083614341658c529beb05c455280b7016a0dc41c1837715222a642f88dee955b36dc564881b157a1e0c55a48bb832a314a442c6350c662f0a337c23904a22a540258d9889ff05c4552864d09fd126641a8315837a16f215bc3f51065070e2b88c6e82e336dc5648171056e))) (q (q (ReplayFast.packedGroup 6 0x1d92910c41b19f20d0a90dc3930722015290cc75f0be648561c8880ca2370e0c56f4f2d8db6446c3684d678c4a113c7968d6685730b5c15c521384b20d9a908cc991825483e18b90aa9953279c36e8ca89e3b1c6c78e871ca4170f0c1fd8cad083a106c31986351be22f0c51e4fbb8f062d62442c9e3193243644428fbb240f1ea48044fbb88061e547dd88811cc1221686c89e319321e5441a8cc70d1222045d888851cc1481631a8bc4a4071e345ac42b38566006a3ecc7d90da947f6202801a87cb0f941f18080a3eb13645e251e98f1a2d8a8f1c78316c547863c18b5ca3bb0e0457751d98d0638728e4c4731b5127164198cc7138937c61688df0a37346e457a873516fd46e6393874115ed01be5c3874115fd004e0378012943301bc50c4a1580de2852507c06f141d274e03789d2803701bc00d401980de006200ec06f0039199e03786669cc701bc731499580de265202ac06f00a9015e037805697d301bc5f4408180de02028d7c57122f61fe28d3c74f0f7e122c38f51a5a3822dc26d7c38f1b5d195603786590caa02028d1c1a3226546861c78f44a33f0dd48814e4180de0074720519d8daa1b6428b856aa32b210c7234ed780de3b5a8c9c2dd035706ac1f850398d6640e44654e2980de0dac38e8e290e35344668890508a8f11c42a384aca31b169c2d585ed08c1462e037865b0cbe02028c3c01f180e0e340698a009bef37dc2e044f38a7210ec27948e38eae238a8c0c12106dd45fe010812497731c9c4ac86250ae61e9c5dc4f6d839a3db267fc4950abe33fa8bec1a103e545be39f844f094d459e3938b0ea2c70bec3f1515789121732819d0331625454e3d68b10a06740cc586514f8786476a2a6c54d089a129a8a4c30d053144a630d86150376465288fc6df11ad047e08f809c825704ac146c06f051a0152886c2431601442e1848366a21307540eb8368a17f0b4c1904c4d8096313283fc5e30b9941ae12c871aa0671e3458b502f8a7a341a103c207054d406e48e88351062185417a852b1389401e3ac85f909953fc63c18b109f672c8c1108ae89f5f2ca47b7c78d16453db606b817a9b231cec2278d909eaf1e345894f4780de006450a4f418dba1c2c395872515f53c5674f8b470c5e2d92774c1e912023522768c24d06cd3aee074837522a507de0fa81f70342014c0af4e4b93ce33e47a34e2b89a2134c28a84649c53074c5f44e2796b21e345af4e21860e281a70fc1230ba1281e0378a069aef35dc5c3474784ba1d1a15ac379056938361be8fb284d30cc41344e078e86455a15ac7430569087e016821e9c0700fc8944d51866235426fec03d1ead37ce192910a8b0b28ec2c24deb8706381a6e8c3731e812136372884c975b1f045d64dc9807e44226ddc5d921a536de162902e84230bfc1084db189a214cc26a498380de006c00c801d1305369e52f8b129aef3ba45ca44a98952265e0378019003a006c4cb4d5f83aa0dba6adcafd04a22e32683c06f1a0d281e00d8a069ab318e464f4ab596a63fa45b1406f80de2ad26abc8a912c1350615b83669a731b34697813d1a7209ca65dc38d06ad32be3148cac959319d46984ac183c235da55ed0b91e212ae633a86290d652ac66258d6c955b03741a34aa980960dfc13b4aa582360e2c1b54aa187ea30ba54cc01f02012a564c88e23003e3c2a2d9c67d0b652a4633e8d4494a303f41ca8358941b17dc486c39b10190b3616682c904dd216e13384ae841f083c11943db921a0f6a27fc23306b505c62cc80db06b903c61248366817f007c08240bb872a17d407e8eba8173107421182e7063102d637f834a8157007c10689908137036c04cc3bb06ad025e3dc883305e2449a039c797178901c6010810080df02ec05c90bf0f4202fc56480bf01562aa46af8e2b217e05c40378a9500e238f42ee807302020e3467d8097157242f45608cbb1091025e1c687ad1bd62af440d8e0280e738ac6cd8171012e026c0398021024211845f58dc90d46389c55c407181562aa405f90bf017602d40398aa501e22ae43d38ac100e22a842f387592256134c21b846480e302fc85f80f115721eb455e87a7158202ac7d78aa906fe01c43d080bb0172012c227809909561f943f184690ffe05c404b809b0b9a206435140f1817e02ac7d7837f155201c485f87a102e22ac483f8aa10096113c04c8f8f095615442348ac1016f1d3438c409982e22ac405f80ab1f5e07a404c8097128222a409f813d01d2041c27f8f6f153102ae85f80bf0f4205c455880bb017219e405b8a9101e22a846578a95155a2a745528ac10156216c55c40ab8e8605c4558867914a202ac5068d58995f02fc85f87a1017602e4564ccaf15721e9c6db8ac0955b02fc0788aa102e22ac405b8a9103d219e485f8e2b0f4229440558a0d152a0dfc0258743153a2b045568ab908e6397444f8937027e401c2554a9d8e86012c1bf81e9062e154435c898b1a5e24ec13b86ff1f1d03c62d780bf217e1e8456480f1195e17cc0b889f10ea63bdc1c68df3153a205c6e88848959305c455880b7152219e485f80bf0132025c04d8aa51aae35041c690650486452c54e8639102e2b226abc7a1017602e4657875f15721e9c6ab4d41954a05c455880b7152207a42d790bf017e1e846d387531a822af46e88d5a9b4f025c55c87a71582) (ReplayFast.packedGroup 6 0xc04986c75925010c0604f851908ce131496385cd087e188c3918301254f2d4c5b181c317350c06940809f0a320c2496383050e420bec1808467087e4bbc1fa87230eba1f949558623254e211c10a865301020b7c6cf89f9199e1fdc4198381254a1e0c57c409f9032027a985ce3d0bba034c2e9530396762be45c48b5d26062b7a984cb250f4e2ca2983cf6d0c414c165968d51162d4a465af92910b854c0e2398fd8a603388c1b552ffa05a284a7dcc3251f7130a66148a1e813f207404f52fd908e1f943b0409f902a027a7d9cfb31601123e2ec848ea5cb4b943105153a2a62c3a972d2d30b4d123e2e885cd1e8e04842478046a1170e44405409fa1161024550809ea31b1d3c8c652af9b662c8a8fed23f1711422e052908a813f029c71b8621013e4a028c6c72102eb10dc24b409fa5ca028c96985a7098a0bec1828309014e47f41fa843f0e464bf42f785d90be205d404f8021086e04948c6409f814e027c24b80d7231b1c841b592ab06e24abc3fa44ff972a1eb45c7417581464b4c2d385f10bb217bc2628175004210dc092872118be1d9a0bac0a325a6027c8c6817500fe4b7c27f52fda5f61f943ff8846a5f7130c28a8568a5cb207497252f9964e2c8c97bc77f16514b9697292f7039e102297bd2e507de396431052d381aa4b4a976c8ef17354b7612192dd16014b9695c92e501460fbc1fa875925d94b9695c92c7060a0c2439080a307ea4b9497ac723087e20541f792f30eba4bb652d92eca5e74aac76787f713c633946788833254a4ad4978cb2d162e279c57f4a5b80b2119c0108a5aa5df130c28a8466a5cb0c14184881505f6028c1f791fd07ea4b9403e807f25be13fc976cc2f0c4113fe0bd8f6d01aa317c27f52e5902a0fbc23284670042131426187e5108e30bc6a986d2a5bf01f403f83f0a58f12d421b8058a3fb4b7c963908b23f94b8e1e98b0ca5bf4b1c84592df003517162e28496a117075c0e7908aa5bf206405192e5258e007c71b92e3098a2a8496f8620a5c74b1c71b80a30046007c230807d25c54bae3c18b88a53f4a0417d8309253d4aa69548b92a5cb2074972528da51a2e2a974c3a515dd4b9e41a8833252e1e9c94c52e5804611941f792e100fa007c971c17b15421882970c1d7039e188296fd2d30b4d4b7613492db965a4b6659192d78f062c9a96ad2d104863eba969c19d02f54b461218b2c99730c9465c52cf8e9e4a0274bcb4d1d2e2d3a019c0330fe904160af816103420412966cb75164a2c3c4ce8adca5972d3c2b88b5ea5931e045bb52c7903a4b1605392c3814a1022960cb1d0ae22c6a95fc4c5096a173295ece89171d4aee40c92b9902a4a02944d28916914ade45189ab25664ad671c92b0a5672e045ac8b7f166e11cc42652b18e021e0c588822115f14abe66792af172a451c5c752af90664a9c952802d0f062aec53f92ad8d5e2c42955cb93170a4aa63c18b9aa15327b443390a9228e4a6441a50a996ee42a456f52a79c7220cc9528be3206b40d45c952a597021eb45bf52a39d9e1ff2950c321253f211c3f2529594ce4a545cc529d96c619e45be529b8f1a4a2e9458b58a5332dd433c8b5aa52f2d7c33c8b78a52b2d8c5be86b1171d44f65af8b8b17224a443d6913ca5272e2c7448b90a5232e2c2398b3ca51f2e047448b7ea51b1dfc5c44e399c722e043728b7e91df23bc5cb528b8cf22dca944c63916e54a1e36f8be2a50b1dfc5a750ed96b243b45af528390ce2692940ca671aed49fe5ca877f170d275e5c28b970f1a2e6a050c043008a0dbc1fa809f0142027415b87a1132e260c8a38999008e010c41a86710bae20644eb91c112dd49f632685ed0ace43bc8be86d2a4f711cc2b884a7074e248293cc22106e609ca93ac72724ea449a3d8c23d0f621c3293bc5150a321b6a4bbc5ab01b625da267cd6d0b2215cc5aa445988b2133c287843ca4eb30dc3fd46c98ace1b22939c32d11e549c62ef8fe2a397079c0f491caa39f03f48e74f0182ce3c02915c48d245527d622789f49f773eec5ae526f8f022ca28c0c01904b24602936c3650e4149ae06d9136a2af176c8ab526991d602e2933c5a903520402932c5ab028a168a361c6c30d7e168a931cb5324c33a3c5a4525f84a2238a92ec5cb06dd496e5af9259a3d22d6292bc493008d49561e9841c9cc712547318405080e265a929c7210f7e1f0400d525189261c827aac30d1eaa12b2537ce2d0bb614d45374ff983c63fe2927c0df043d49363e287c31e8d492e2b29249802620b2923ccab1a0609d4256830d0a8a1f9a922c8c310f1490e4e18422a4830eec609523f8f062dfa7cbcf9713fd48f61c48e74a477124c24a8019008d48e60d181f2a423007400c801b13ad41a61e190692422244a8f5c4ab23d612ba91bc78d171d0c8e14c829705b20c8a91ac3891da148ce4c8810300f608ca918c7831675337e1c2804b0ffa337c09d522f8f062bfa63cc385009631e2916c71b04b212a2915c7570e3d48a62998496a44f17c48c585a6a3331ed48cc518f8ae2463c3fa4dd98cf218e4913882524521fe44f5898f1bb2345a914c40b1a2d489e31c867913f227f4667898f0ff2345c20986b4a44b18bc30d47db8fb60b7a357c3d3122a27e48df841d1a6e0b2c51e81910d5d470e1e9891513f2107469b81db238509c613883ab0bfe)) (q (ReplayFast.packedGroup 6 0x2a060538a80900b4c543ad807f25be4dcc2cf880506ad4dce67d880106aa37d488953718e9a4dba0a7c2bb00b217bc877931f26de4c54421807d0a2a1b6c405814f1e59016615d80590eb24dbe40c9280a6db37d496f8354a60f4c1c2e8536b96fe2bdc4f38b0ea03b088480e89e6a53f4a7c5bc4c438442310c4f35369a65a2d8a9b3cb990c722de298ed31d171d4bf6234884c9e4f3c9c59652ed90324bb282ed2fd20ba1fd29b2c825078634dc580536387860f4c5805361822e3d1a8d8cb7523622c829afcb27172a2ddc57c90bb15bd4d761218b271d122c920a1c36702860dba9adc7ad186e01929acc3fb16314d5e1e18cad083a37c43c481e318a54d562f88fe2a6a706442115351906220d49a7d3250f5a42a29a6c53d08c509963fa82651f1d4d2e8be86d4a6932ca46a88b12a68f2c9c6a88b1081af035c0215345a62e20c29a1cb2716422c944e78b1ca6832cb4590863916354cfe0ea81cd0c414c365d5930d16414cf61fd8b210cf22c7299dc38906a94ce61d781b902dd4cde16587d0a66b2b4c79e8aec9fdf3fbc57b42a7876a0ec417682a6a667309c50d533181d200ca997cef5155d4cb65ab863916850aee40a82baa6574914112532980660654637517ba2f61fd2993c31715e92f865f087f6a647034c0214e859d0a2d2215dc81905754c7631c8b749f7b2d8c5a98b1719662b920bcd2f51f7902760bc809c85770aec940531384620d52979c6910b994a8642286d7038a07ca929cbaf16e50aee40c82baa31b0f241da49b78ba6034c4db4d87a5a60d6a50acb63171e34fc5a049cf8cf23a22349cb25253236ca288cb5d16ee4c9468b42bb902a14446c38511139e027c230807f0d221a4c34a8a150ece19c46f68f47063a09341b3838f14e6007c15d830b9b9e0c2a50ad18d00322854503836ea31b1f0412c918c939f144404f89cf1b0f1d3c6c351e1806615c45ac91e116c5361e338883510624c9497a87ad0f062e3a4e7c43f08c2016403e84fd139e1d443918671230237b48d086712302171c30f8d870b4d46069558e390fea27a46678d03202620d441892a517c600b416784ff0f0629fc5938b5d17122ddc8058dbf1e21361e34d869d08c6174c0908a15246a04024e7c76700b2273c2cf8d870c0e4b741c592fb06ce08345004d878d361a742e3918106de39cc02249cf8c3e169c6c392dd1fc603dc5398e73139d361e34d869d230226dc12b8e730b96494a261c4c509861b42288c09f0a224c7c391843f1b0e1314261874f0eba1b4c71c92ab254249f49798ecf0fee278c67292f50e020fec7d952f587f62c8a93ec5a701ee3f8c6a9931d24f94a866c3874f0e4611941f7807d0c423db40e2836f06d207cc11c837107161fdc97a89e9264a26b454290a987f62c926c3d0a308c2188403e85151eda0dbc1b482850ece39cc38a871304b201142a181790031144604f8d87262601f428885190c423db46f64d87a6461c8c423809f25421314261874f25564b7485486230936168432a87f51b0e278c64c931926370fec59650a9a556211c98d85a71fc603fc07b87f521524b965968b8f23622e52854c9e9135a42a41b8911b06ce1e0c11c9326a1534b9471b80a50a7604943f2836f061a08e485452e58c424b947b680a501460dbc3e482390fca0c34854c9e9215226b49928783264f2a145bf532587f62c9a98dc43f08ca0fbc03e86211eda0dbc1b4823906e24c6c5c38b8f17362e543d69274a543027c85184610ece01f403f85150a3218847b6836f0e2609649505323813e4afc230807d214614643108f6d1bda428c230876700fa14643108f6d0bae1c541b7532184422c5a98fc64d09354c760528e369f7b2c8c5c28b0d1f723ef43fa531ba6361e0c5c28b4916b24a240e1531b9726394c5a68d5916ed4c6670988250f06394a4cecb17133a2b9298bd3170f4e1e945c4531797161eb45c853158eb21182989c75d08c14c465ae867916ed3ea67d48b58813f207404f530f83a63d1a986c7a31639327664e87f48ca7194c040460396a615c45b1436586ca180c419526f964e49bc59652fd96364b0463752fb87160d6204fc819013d4bbe7d78b2c9c7f074c0e780d90139384e6568b2286031734262851908ce166c2e6409f813e187c1804659861238fa180c09f0602195c2cd864d1c2619643ac875f25ba4b0e4248cfa8cb3384c32c809f0a3243cc180859b0cae193423080232586102442480a510161f1c1af83910e421d92961c75b0e9a47e420481d3180e4b72709c09f0602195c94083011c26130c04f86570c9a19542d083f5108e361a709c09f0a3243cc18086570c9a196432a85a11c264b0c97d529f9f2a2df2709c3f50812211c0528d870ec21da43e38da584a21c826c3ce130fca0b6416d831f06b64b7232cc09f0a3243cc18086590b36173432b85a10c9a029c0518309060a0bec97d929f0042008c22d872125fa07d46c387651092422a6c3c75b0fca01044008d871b494a7e04f83010c9a029c97d851921e6166c2e6865708c24a7c3ac875307ea4b9a180c81506014b1e5a481c317090c061fa8c2f087e027c28c83ef258e4bbc24d8467098a0c0498685cd0c461c8c953928107ea1c8c3a7875d1c26008c2a1801d03a64aac1fa8f0b06e21fdc4f18c99104a20cc729878325490c0604f851908ce) (ReplayFast.packedGroup 6 0x34061847d0b5e24f47a7864108a9066e0e2819b03e5051e40a81468ef7223400684e10ef61e1c17542bd85d61dea0a6c92d08a5052e418870b08d219c415e40e18fee27a44d689e3189620c438590a7106614b40e080e11115051e71c87230c12053495189e313d233944d989ad028e2b1c5c78b87172a4c6c95e84ff150a2134990839f07fa1e1c2968dc90e021e1446f8945084e0bac2708be6828f1c8c95189e9135a278c6788c9919ca05347678e390ece052c0a38abb14fe28fc5c08b8916222be46c392b1012e0ffc3cc879707a60884311843f0696036c0ca85a51786176c5d8900b16b9051e0a58723254627a44d689e3193205341fa8767247e1eb4542884d106208e42348671057a207498c930d0c46051a15ec5db0b99052e3918ecf2546278c6728c9919e24e344f489ad247e2a1411c87ad106205341fa814b06ce0dbc1ce811b0579052e39192a313c632647678ce519e24e3491f89e9135a05341fa87670ace0aec542884d047211a41b3836f073a052c6ff538d9c722e045888af9169a361c95883d30442163c1a55385820e04f29b9c38107062b2a9b8cb250f5a2c9a9adc0f70b554d5e5d58b1aa6872eac58053158c8619046b245cf8d2217842e741138226010a985c6e70e151b5607f86d4a55321844a892a8a55b06fc956530787920c941d752cf86f60e145664d0b847a342a956c1b502794aa625584ad0a06155a7c9c1e317890f2e326935487470f2c1e683a31f263c42950d2a10c414a9e98b8832a543211436885fb2541417682e8b409d373a6c69b505d965e18e459a4e41968211cc5b146d58caa16aa264c6d709921b52329c0191c81193e32786529c1f19342d144c58b4616ac07e860686031eb4707414d9d9e4a8c6678164828f0d9c1b7839d029a051c3ec41659066454c04f9147156e29ec51d86af171d027e55d8a7f147e1abc5ca4059902a0aec0b2809f0a32206440e8059086e0c0482e864d0989417696784668c3f4c6c41942bb902a0aec04f851920ba187c9b7505d8e4610fc15d809f0c4614640b28467257e207440c905d25554a561e98b14a3e319e45a151e9972a4c6c8a3505da0ba4a9a8c0cbab16553ade5a38551165d37de18d8eb69b0f34dc5884a5b9726070c5a642bb8576027c326865702ca146452d90f32222206494a4a5b8576027c32686570b4214643ad93150046206440e92dd071a28023eec6dd00c9166e4ce8b728577027c2cd81650a320aec87985cc8577027c3268657087e1c8c40c881d0576116c955930b0fea27a44d692b30f2e1e0c98891808c3f1d64233401595f62e645c18b2916262b8411083790029136e6ef84731bed10e68f48b5e82e736cc59041658c3e027e04f937102ca206440a817308724a020bdc17b25a6214403d84da887310e4011881d0c421d643ad874d0fba47c452d4d53a51626763c18b768fbb1d343ad8439004620740108d53086e44443ee91f11339295e2fb8fe2933b1d343ad862102f64b4c428807b09b64d0a3eec5ef0fb105ce0b9936e8fb748c459b4179a60e2dda018cb3b15f22d745888b4d00622b7a0b9c81902ca2074338874d26a1059695d9371270a205440c881d013e05cc0b292bf0989059621c88150046206440e8621004210dc0b2875102f24cfc63b84c59e4e14449c98835057b1e0c945417982f601ec11982bd25b9059639188150c421d9c52b816510a24b4c52d85a7098a177c30292ab02f21fd2302c38906ad05e64f6886702f218143c19393236226745964605972a2ddc56f8b111ca64c9476044c5a5564c2c3fa89e9135a4acc3c18510857b21446c34173a6e2008421c93851aa61f64262938526e2008421c8d530fb2205431081650046206440e8437013e10fc39186090fba028c0d68173267e0af463b938d0e061d443ed84670c0a01fc96f823326b605e41b4837125521fd44f48ccf1a064dcc8098a7f147e4c949568b948fb71f6435487cb004610fc391858708ba167c2f880810fb60eec1f68a0106e20dbc11c92ab0fea4e3c4f189e913da00b464c89051a06219c8099391272620cc9ab87830ee20ecc5965393a5ea1e0c98d539194fe4c944e2883305d2106a3edc6a90e461f6c10a836f06d208e41b892ab271f1fd44f189e913d627b464c8d0319ba219c80992ff271e4e44943935796462e1c9ab8adaa7232cec57c8c7915bd4e3e97a928726491f663ec86d2a71b1d9c52bd33f1bd91f76310881d10a24b4c0bd8a5b14ae01ec913814f0fba1d44119835b073a0da23eecded0ecd1f6e16f87db0fba1b5a8f8c0a3267e47c29c2c81527094e2e12c93899b9e1c829c3cb510ae22d829c2c81d103230bc97a931b0f064c929c1cb0504422bb29c0cc0f04814dfe2b88d3e9fe32c347f88b16a6fb1e0c944537b8a6a15043f253799fe22c329bacc0526e94dde19087e4a6eb34fc3f5870ea6e74a1c3c19321a6422bfa9b3d367169d4dc640e8058987b2aec53f8b3b171228fc56f8af9187a4c0a9adc35b02a60d52985cb9b171e2d8c5ca8b410fea1b949ad53078c722d328f0cb93074a2be27a7cb8523c22d2202cc81505764dc402c480584864d1c9a4877f1645053e99f812480b3053c15d8059013e4dbc3ac875b262a428c03e8519100a3d3c2ee93429e9f169c9a193070d36118c2e9930b1e9d4d0e40c82432685)))) (q (q (q (ReplayFast.packedGroup 6 0x3df44a9539f803e040a070c81501c14e4646f894505d636029adc33b006542de1de8377083541e658e8325160d3db6590832516153a3e59886791669377e05980af0d7503860708819103a4d426d0c191017122763118655057e11cc6a28831106a45e43dc8da110f625944c4889d1e9a1ad481d81e51e21368664c879709c135ee6d98b00957b02cc0568aa708e612b2427c291049a281a36ac095032249a2275c33b0b2913863cc8abc8747190c85b40e181c235ea112c5990b2203ac6d040e181c21d7412e87230c12206471c8225156629e45bf92a5166e0e8c5c04225903238e4070875d04ba1c8c304822515162b1c5c78b95168213fc1d1c7f513c627a44d989ad150a21348a382f10a5a372423681c1110625146078d8104060902112c2251032038442782bb0c1220746ef84e10f061d743cc83a289c3195436a80810f0616ac07e89ed10ce1e64270830d264a446c729841a89c34d6c338875d0e461384116827d133213ac3108f6d18bd377e391875d0576207430482bf063e3a3c3c183a393d226b44f18c990e462aec53f8a3f17122cec5888797012e0e8c3918dde9d1f0afc118878309c327a44d689e319322aec53f8a3f17122c9c3cb809709c2267433e867f21722f12270cb3b171227a44d683cb0c9a015c2d185d916ba11cc691823909c1377e51f8a7f1576278c64c85870d524e7a270c38905210e8e4ce867d0cfe4e4216ac2312675089640c8e3901c21d743918609044a28dc5598a7916fe4a9459b8b81170e2d243fa89e313d232644d989ad150a21346ef914705e214b423681c11b92222c46f89450c7220943c587890746138415e4225903238e4070875d0e46182440e87f513d208944d68a4b15162b1c5c78b9516822d4c5968a85109a451c481844f0f0a1e1c16a42259c7209743e589e313d23a3c6258d03274e278c747879713d226b464c8c4b044a4e944ce867d0cfe42e43c18ca7157629fc83c8b88844b1e0c3548e8f1c722cec48182cf04494e9e9d387830c722c443cc93a885ab0bc40fd852d221e4eac7ef4225866238e412e89e3275a3a3c32189e319ca1e5c4f489ad120a1e0c4118abb147e2e2459d8b271aca21e416a809717de237446182c3044a0cac1d753ad99324c629d5cfe126514ea63c1879710462aec51f8b3b169a113c3218cc5178621c6438894d009a47aa9d3cce5189632643c1882516762d345888bef089e0cfc2cc5079812e220483c53a59642287c5308a9b271e2c929d1ccad16494e866568b18a73f1b741bb8d370f2e1fdc62989e91bfe26b441781c107fa1c2c032852d1115038640a80e0a73b0dfc83340e181c235ee5c28b9b103235ea9cdc0e702711ade0d986b6a73327e4357845587fa11529cbc8f90d5d4e563db847b0e154e4e2aa86b28ca7101c2028652840f24143cc887d178623945d881bb0766081c1d853919d5a2f126acc8531b4627ac418863f0c7a263c3db87b91ab14e3e4f189e919321e5c4d68799012e3d3a9c6c0af01621082963c243164535663cc8d58a57b252c2aa527d93d6263c0f4846aa45f032409c42e79f8220cc17382f104dd400608381389e9f19f433f8bb117863a5631f83d71049383e11e87b9224d37fe4f6886713c632641eb8e951049361e01f803d0e1d0b5636e89e319ca1e5c4f489ad012e0d0464c8c4b105e0704893870b007a14b4218888a81c320640704201862640020a5cc9918962d2453c8ab3146e10c4320850b258d051e1ec820081c31d9c3e58723028e052c5c080e105aa37fc40a8d87172937fe57c87230fee0e144948ade9b0f2e2441887b91a8a28fc53f8abb093a27ac667898f0f320aec52d8b771b7e1e5c6acc06d178625445d8855519db06cc35c4a5b8bda383a16acb891702205452d420f85aa083a52dc7f5169a2e5441a88310f72351451f8a7f1576278c3bdcc990f321e5c22ac3d5244503860a58b891702051c71c8767102a1c8c3fa89e3172a2be439180e10ce211545bb86790ef62d7222ac5ed0c9a11543ec477b93da219c2ed8f5d257e168c326881d26bd03864f489ad012e1e6464c8c4b0ce228fc53f8abb06622d343cb80e106e20e1456f877b198e10c47f98b5c8ef728fc53f8abb07ea20bc7a2870b16ba14b421840e1893a0382218c68d17622f0c197c64322ea2092070cb4d0f2e27a44d6809713da219c4f58cdd0f32326451f8a7f157618241ea80e100da2f0c663893517621a345ae832f001e08ec23e870e865f331c64c83d5147e29fc55d885f178635945d88f75036619fc0df8953083a2ddc1e191ff065e2b7c061813881c32d3451f8a7f157620bc38580e1221e11443208a5a8297052c5bf8783102a2e3a1d0cf8303ce1aea0a5c1470ece1c8c0a583a1102a48ba1d0c8151d121dec67683311c72127430487f513d226b4542884d228e070429689b3047608f401e87ad1b92220c3d78bab0862254c3c283a0886314b42d8843108f91dee3c18ac68743251446f877a8297205457a87ad028e38e43b387230c120e840a5838515b624a615d85b682971fdc41889e90ce226b40a5928b0ace17b432686d308ab49f42d143a1866212741c08b49170e29e45598a370f5a38e43fb883113c627a462589ad109a1ec485391470a5a37240e089291fc2220c4a987af08aa223470183a11ab2222a22acb49170e) (ReplayFast.packedGroup 6 0x2f4c70185b899074fb49f98b2d26ca27e44ad8c831fba2b3a9f9c39104854fb658d93ed07364fca9f7d3ef16354fde9b293f5991a320a9f9cb5315a62c149b291f31fcd4fc636e844f27c94fbe7828b42a7db090c58d53eb8e6e2bd2718c57108e615447185231902a48c29f4c1211e154f9e1fd8fa0a7cb393c2c853e38ec22c8a6bcc3f51af14f868078064a7bf1e346a88b0ca7bb1e9c5cc53db8f4e2e0a9ecd31b1f414eee9dd8ae4a7a3096c88953978c9a17bc2d1534f87ea451a972d323140148fe16c82db06b548c60b2936e9b1f08546c74f879032299a0b2c81902c93dee1bc91229ca72bbc5838373064a36e2671c5fd0821321e5138aa314d22bb458289e706e60fec9cb4c3d844223cc4cd8bee94af113c1ab835501b60854671489d841a01123ffd00b07f60f0c4d489af1932248c3cb83d5106634fc3dc820689b73dec5774165a47e4b940b2805901c2210c3ff875b0e46321c2d1862309b6138628887ad2619136e8888469263227e44ff89ab10ce21347ae935e82cb48fc729816501c21d6c3ac872309c22cb45ca8a4b15162b1c5a08b8715fe2df427f889d253a2d8c2398f071caa136c57288f5126e041c025883b095631141fa8fdf089a32c47c38b16913b17749e844e18e4603843ac875b02ca394c9a793d924624f6c5938a3f14fe2aec5ae8b770cf2351444e824314ae2d7433c847315f22aec53f8a3f15be30f472e844d13e6138468b53db81c205943ad8e530f064d3a9ecc5dd0f062c9c9e8ccfb04854d3e5c08b23048633ec2ee928b1d11394e91f816523d2321e070875924c638e4391922313f2228c4d58c871b0e4c0c7298b3b26b2451a729c783164e2aec7298b77264a4ea2981cb8125ea451a95ac66d16c505960708165238719342f780590b45059691f80e11c721d6c3ac87230c1239a42f1907f19f611a4405837124c605945968b41170e2bfc58b8325077a36e20b2ce3902ca470c95a9230a3872e0458692f5109a26ac8e141659336228c5f88165269e1c2a734c6a91c72498c7348b63172a292c5638b41170e15c423984ff089e1c2c3c287871352312c9e88d6c9cd31f6c73492a5256f4bd44194e69a4c638e42278783147e29fc55d8af916ba4c943cc883320161e5c95b838d19f617f454a9303042a39a449c52b7a56e454c1b99398a56b113c95a53d1a7a216529ebc7ad16b94f563d68b3aa7a71eb45a6523f971248fc5c74bf797ee24f29e8c19502954f3e48383b09f3b3e745b053cd96ee07a456f53cb87062b329e4c2dd033e02029e3cb0d0dba2c3a9e2c82b05a94f0e1de8b12a78307c436953bf8392074c0b053bd904a0f0c7d753bb96a62d8c6a68b16a77318e45a553a98dba18e441289f911461e5c4f98c2312b6113c5f785910b321e643f7857507620ebc0c381fd27514ede1bd8a30a76b2af454f53b38f0e2f0a9d8d38f166d19562d58a0106b208bc32a53a182f22e529c7cb7f16924dfc5ac52a1965e2cc45818571274948de5928b1d16324b0469f5223a6324a243c18178a0bb4ab402583189e6b2d0482e93a09d031ad44be4d5996c64da45cfccad1639296e1c58a0093bb0454021497d995a2c82427c78f1aca04cc1a38f750dfe16523bdc7ef1f311d863bf8b268c9f0b7416d82908b9f0ddc58740e1902a0382264cf5b154a3d1434d869d1a0d10e619d8700886319c47ad414b80da25f432340e181c2275c3b08723029610c421c8b8316fe1e9c41887a716e62e1c53c8ab3146e1fd44f18c990f2a13244194439887216de91b8b8a887310e4391878d157e290c5418b790b6e2c4c1bb87f713c627a4667938f19321e5c4d686af1a8a1e647568097244516de39187f50f1a2a0c5218abf093a1c8c9c78d59057616dc5704431829603844eb855b086228dc5598a7917062e1c5b987a7173e278c64c8795106620c4264c79307fa3d3a218c7231d0210c421cc81d09d910c63c68abf14862a0c5bc87f513c64e3c6a284c8829703843b0814b0576296a0a5c0e113ae1c8c21886710d22156c21c8b83170e2d643d3814a88731b7474084390fea278c4f489ad1b0e4e54264cce5068220c441a87a70f722afc3bd8b98886303842ad84c901c221144eb87610e46173c740881d08621fd22e7c72317062e1c58687f50f4e278c0a58c9916b234dc2f0862313b9132607084c90ab72e2c91b8b7e8993038440e84c917063cd459144318dba1c8c4f189e919ca312c64c89ad0682361c276878d0f2e025c55f8b291b661e645d58cad0f6e188c21892a1087113b65cc8f35165913260708e81108a275c3b087630e46173c21c87f513c60e24625864f0992264427689911d02193c2ad884f010126460d081a306ad213e03d823103e6264405281c50042188440c84f48ab717ec02981f103de1b44040855b04620d5416d884e8c9f188c327893d0462363a2e7c0e1108a275c3b087232542173c3fa52a18bc2277636884bb0b99173e4f489ad13c632640708763103a0e243b086230c9e4a8411881271c460d542e78d9f08d227745cc52a18c46278c64c91ff0ac32b3c6568ae482972d242b887f513c627846128795106220cc1fe814a89db158495084ed25014ebe06280eea75b15dc07645a59a6e188c2d253ab8bea3f8a9d4cd6524e73dd49398bbea74f11a469153a5864a23ca7becce519e2)) (q (ReplayFast.packedGroup 6 0x7400d8de2a8831e945a644bf901a12fc14c543f872239d2a1ecb4916b24a2c8404e218e3a388438c45398a7614e438c53d5a7aa2ce2734c8430eb639a2768c3911da150ee8478ae4a87317e4a0853eb93424fac59b403180622e029f5d3eb16fd50de2b893e09e4f2d8c5a98b8716822c5c57f8f2715c950d616d87e8a867210c7e754318d262dfa847d08f15c150be0d9841ca85b4f4c5a5542b947e29fc55d8bc4a85328dc53c8ab31789378e02380430bad08de11b8de2a813046c1c994091e89509e18e824d05313a0631c856103d23a02a10cb8f170e1b74a104103903a040aa12c75b27f5324e1dd8c92a8471fa43ef82fd06414fd631c93f4a74320949bed37d274150863948beea83f0c7414c53f5a7ea34daa0ecadf0f062b6aa0dc4d309a214542b6541987320e1a7d0cfa11631504ea098c06a82f2c648ea8ae8a82b179ca0854139a0e32c2a08c3911cf91cbe3978b8b15ee1d2459c5385a70a175aa07cb7717222cec56f8a9d15f13b462028ed0a81b10142038a0706d5325e08d8c96a817179c3af8806a813341c1b55407808601141b54e4f9c9e3522a02c6dd0e52295a6bcd3db0f4532fe6bc8d168a9315c465f43cf879e1522985c55114421f4223cc4792615500e4378d65009e087413b540196761cdc57c43a183ca1ad2188c98b13961f4418894010cfe19f45d883a1144150064e5898b0d7220e420a87d0a7ff00fc01d803d225d3d5e7ab8b16921b17fc3af890ca7d311e422953c9872642562ff90948aa71f443c785528207040c338881926a14ea63c68b2ca63f25945eecc4b19322f744a9503d83d240f2981c39110214bae6d98b249a4b210c3ac85671a494b266998adaa5431d7c7e64e5396620ef4729527b877a0c9469989e715953afe2fd85671d7d18ee075863b0b2548960758592991715cc6455039805640e2730c7951cc1486e00f93e8a39702bc8e54c798e9631e28f9c6a904d11f7639487dca0c715cc9124ef59dea418a427c791109d25e61ba8978991700ac645425f997a097a1e2c531078940e677a9038831f3bd40c74d678ae2359a51ec0b1147934463958d10a39700a48e54cdf8e96337a8f4c727012d40a639b90288e8f0cc43a34e0f8e56383a537c48914dd1ec637287b08a9b1cec2a649d384b2274a264c38b09914636192918ca36f1c9c3fd50078ace401a096c37b0259283e12c8a0ea363195c2d145c58a7a17128c4c0af0162108a33dc67b22bf078435a500f81820a9a081c81502053e869ac8b3516063e845684fdda74a23d2398ccad23e6417a397c7310e6e1cbc57d4731967a1cc45754d9f9636367c5a54fb1a5922de26cfc3fb228e2d325eecd9f17b915e62bf857882f31e040bc4f7b90862842734c5fd1cd13c6e2fe907a9cd30e6c40847ff87f61ffa643c849142113b69eb8baa89c346c45bb413190923f32081c4e10262040c2f18b8f165a48c45ff8155a7ba2eaa081c13116a62e3c59684e12462040c276412b9a7a2c5a081cb63170e2e3c421812b1682040c1928a11162d040e2b886dd020504ae42185f910220554095413182624dba508c38d10111ffe1e18325236d1b26234854509951a4e5ad8b0f15ee2b747938b388263138442192310262178c4034207838e07ca098c4e10d26321c918838d07220e4c0988b2325822c045748acf194e1b22098c69324360e4c1c8838d09c2321c1e1813116fe2d6c5878af715ba15c41928ca71ef62ce421f85f91f6104c6349838d0786321c0988a3714f22acc5088b0d064a4bd48db413189c2210c91888070dba1a4c1c683c30722138464386a90262394c67741318d260e4427085f913420e341e18393190e0dc442187f3246218242b881311cd2286c52e8a97159a2c0c573876b08e60fec80591890ffe3c6c49c89371c1e190c32082071cb91b2658c85f90255055642185670d921b440aa912b09a610dc98f412b9086159c36c86d1034a07cc052812b0fd1321e58d8b49071a0e446434f278ae2329e1bc802699071bfc1a4469389c248c442188088207403c0814131864a0f0c09886dd064a1a4c074834511f623d447c89ad2542040c5538a6d07f61aba349c32514aa2a3c5688ad507f61a4a526c9ab2202348c4cec21522bd1a4e35789ab020500563c6801489c313843498b7d146629d45578b4716420fec1e1838d16163db412191b707362b62349c4e10d262cb45a9931b071a2c5c9688fa107362b92349c69309c20e34653863926ca27fc433837119062c0482f8a4c8d2713841b88693133a2df45198a75155e2dcc5a38b2116ae1b741fd8571071a2c2c7b6891f0d5d2676793838d194e18e41c882431fba4432270c4e1133946de1ba80e920234044357499d96fa2dcc40c899c9e3715c436e8cad175636cc4fc87b70f721a344ad891f11061644195832d236d329e40c926289c313845c78b7f10324baa270d23109c220342f3881923d2488c4fc895b2606498c65392d707860fec5d591472751035606a835706b24b7c9e444e190321382081c6dd089e1ca43ee8f1b24f5035606a819d02054ff61d8891f037615c444553fb8bd624329fccb2d16464fce3c193ef90322c9a9d4d3d514fe2aec39493a897bb1fbc5ee8356a7db0b2c18c4fdda7de287c54d8b1d165a4b04591867926ca20c468b89f90f720ffc4ad8967222e) (ReplayFast.packedGroup 6 0x2bfa9becaf31cce2b629b6cad715e2399e1bf8e669e3f2d5c5b1862916a9274e1c6814509ea28243a68d3d0bba1c24092941306d61efc12b9453008913d63a6945e828b0e346c9874d1ef613d4a2f81448b8f095c78e41459a7a274c0a285c693a727bc69e85eb071a0d6478f8a008b8f34f42f5936929a232c41fa881926fa345c5be44f59ef60e346c994d1103a1d3469e90ab09ea53a42e3869d13a60daa27ac74d1ef6188c1c68d9329a2207406a90ab0c42206429c94eb06d6095c919802109ea01fc9b654eb871a1d34069825504ae074c88940d39402034c91954e9871a2a0472c91131962095c972802114e5539e49d8f8ea9cb2d1c5da8590a65b2d5c2b88b4693eb2d8c5ac932d16862cc44fa8d58a78b18bca715229892e48a49e24f7b8e9a3dea73dce7b29722d0aa71cb6716e21e0c5b554e1a3ae1654a6dcb41089e2e1aa03c56528454f163df87de9cf752e473d539d95aa365c5ab533795ca2bfc9ce8b2c9e2f1a642f185d09ce3167c71f4c478eb6311a415c927125a2204036852f266d07160d181c503e904062ee9215008f537c41f85dd0ebe20043aa804702363d7447b904d0a7a06a48d891390d463784738828706d9011e3aa94df0ebe17740238d9b269a4f143334047a9be200408080470cce20ac98940478bba537c3af88010eaa41340908123008e173441f8e3d01fe3c5c009931301013c5e22e8059102e501c35180f1014e3962023c43718e2011c05380f1102e1022080c75f0eaa41340908f17222243cc03e8665020238f278bc75529b619c478b504d8bba4132a6fc5dd211541368268beaa9bb31c488854db8eb620f47b2534d8b52499c069802117d64d342e94bd78f1e2f5aa6cc83f19c5535e88e8beea9ab17bca2d4f1f80463c7a238c46d08e22eca1d0c62b0741534e213847ca9a33c545b88b7d0c4a2d4aa67cb0d16ce2dcc2b994cd8c4a3ba2a65c4c1008153166788953222a0d2c194909d977e0f446b2501fa2c2427280ad115064e1e6c3768952a0230f4c8084f198eaa20220dbc3930ce61aa478c8b990c5206dc4868b3d05162d3c5e88b8b13cb1d54855428b872603f42fb8a51101a09f41458367298a058a0dbcf190d5206dc4f288491e0d2796011801f173218a41c98673169e279406d8359113a31ec1b349e5927a345c4ab83f5180a40520dbcf19173218a44f28393024e15ec3398a0101b603f40798b4f280e24f42128957123a185430b893d12ae30142a48f9f203e149c0db810d113225143cb84e29e33279478c54c9a26a03f4415801308be16b280ac3931962444c0838fe9169e03f480a4e2f8eaa517a4f2ce2f13c9531e0a29113202b34ac50049e592ca15ec339883507ea2792717c76b25021e143c3857b0ce624947179015102e2ca2717c67314862a0c55f8d65106a38bc41854c5a77e2642a61cd8f0b2913d629c84f49f27106c20e830f1f25382643089350ae23e7c2dc8e09001a11faa60c77d250130de3938853186e348aa5fcb71297b2d9ca5dc78d16d952dea5c94b70b2552e62b9857116a952de78a862516e152d61168249052d11662438458a15739d41288e2887ef0c3c1fb90aa955b0df41948aaca95303fc1cc85f72346058a8e5c95d1896340c4c484af23961aea7dfc33126c92f064208bc0835f52a45a84185835e06147df54b38f121e2c43c4999803a006400d8998a9631d544d354af924616fa98acb3923aa2bda6f1c0191bc539863ca93151cc152b60b783b4a9571f2c9405385822e4e12904c03f007648245365489807e00ec8c78a6ca8fb113c0194fa394d62e5ca448b8294d729ac7d18afca8f751ec5cb8b830e7e2cf2a3dd47d28f62cfaa54cb3f089e2e125dacb47176a2dcaa3ec73928f9529e9c68a2117860efc20d54a5877e2f0aa51c03b1c1152863aa8a76a93f51fc59c949d8e7e2dfa25ec4bd0fc5394e7298b06a9372c647d986df120551ce3ab94729d6f3adc5a75499968e24f45ab5497861a108aa4ad1b90fed524e2ae87de848f214c6a38ada84570c6c3ae824704560a4aa48c38f00a6509aa47c9e32545523654b90d71525522e0298fd4a9131d0457d532797062dcc56d8af5264e277a6becb211afa2b3aa43cb8720a22bfaa42cb871a4e2e3a281c5090a061acaa41cb950dbe2e1aa40c48708790a5614a8293071e015a3eecb570fba2dca2bcc57912a54e161c58368894711a4251938485370c7c118829aa8ff1c9c3998b36a8fb1d1459b547b8e762e12a3ccb990e722e1a978ccf119324c649788b86a8ef1cfc3a08aeaa8eb0f4c5f05473849e1c7aa38c1e915b551be21d8718a8db09441914e4b95fe2e1c5968e4b162d51ae1b98acaa8d307d40d081a50b4d519e2fb83991742016440654658be633224c3c9870d71518e2fb9158a8c34dac5924a778f8a29daa2fc251072251767148e74a8b720fc403545996322ca43a48ae8a46748cc500545795fe2d045be8a9d15c927be1cc89ee897f0e5c25f4991932207d2a2acb47266a2d3aa29c4910e31514612c871e84ab095400d4d4b9a963702a27c53d0a821c62971c8250f1a4b8a362c6c10d8a201aa26c2ff06061c6aa25cb8315c22bec6538b3ca88351045a75449892a41faa23cb3d0f4a2ceaa22c4b10da5510e38b87e297d338846838be90e351f1e18487c68e3b0114023871c9bc7))) (q (q (ReplayFast.packedGroup 6 0x340618504876f312c2b985910a16249422784410f360b5c07680c30182254c3b9906285af312c2c8850b17a640545df420f801a030483190030a52138a0d5c5f72952519c8e78fe30a3219aa0a7c5ef21dd03561c68044813315a403f8320808b05147bd874d217a364c0a7820f081e011404c8ecb13a6506433a8ad70c022c7a04cc0d510321d340a28d93029e103c7bd90bd041e0114a0c85e700ae06ac3e58099170e536c5ca861f15ca07a4596931b16822a2c5258ac70cfa19fc3da91991762239c1db8d050b32152c4b088a910ce0b5c12e93ed083e1aee1e094a4876f2f3457281e9165a4c6c5458a4b158e182406d80df01ce05bc1db859112c2219c1ab83bb21564cda1dbc7ef1fc20a8c1db8909131e1aec2a593b28133364c0a7874d028a103c06a8819263227e44ad8f7b217a083c02294190bce015c0d589f5159e2c6459181e91266036c04c883307ea32c473a91131a56034a04cc82f013220944ff8867083e1074186837f1a362ba24facd93081e1d347bd8145217a053c10780450cfa19fc06a94190bce015c0d58609195a0fec1e189f913e627f44ad8c23131e377c3008a5515b62b4422785910b322eac3f7857707623e241d746019b26053c3a68145195a27fc43389fd131e0f0c1fd840f1ef642f4107804503d21aec20f8545061a36145d541ab96a62c6c5698cad07f60f0c39881e913fe0dfc4338aed083e09448a440d58e9a3dec0a290bd1b26053c107840f008a47c42078d931ef6083c94e874d028a42f40a780450662035409389ef251619fc33e86791d1e2a9c5368d59163a27d422789f913e60fec1e187ef0aee256c6118bab07620ebc2cc818705de3b5206acd931ef6083c3a68145217a053c20780450cf23dec85e814f1b26083c94e874d028a103c0228b1d15aa1cc41bf945f15dd01163388b7d168e25f459089f913e60f0c4ad8c230c0218244fb8b57293235b406d8bab176a1e844f7835901aa0d5c16e81ab21561884500801f008927de4ad83fb168e2abc53a85e729ca1fac3f78bab198e0ebc17793fc8c032d1c7658b650bce15cca72440f841e364c7bd881d103618042078b7c93a719d45b846018cea538a107cd93029e1d340a28f7b041e18045a38b531686506456981e90d6a262464c8cad24c220de40d8b1a8c03083c6c9874d217a05147bd89d30c021d347bd8145217a364c0a7820f13a627dc625895b131227e435a86b30a0e20dc6ac94191d0120de3a68f7b028a42f46c9820f13a6256c4fc882505a2312c4c4932f12ae247440e8c932832206ca7193cd0ae6185426e87830ede29e451b8455106d324e5ac91e310362d724fbc74d1ef6051485e8d93029e083c4e989f716b22ac440e84cf296e113c06d8b3106ae27bc1dd8de727392ac66d98b1c93ef1d347bd8145217a364c0a7820f13a650642f389f71562207469c844f15b6324c5b34d3995a22ccc649c1e923ae1ad406d898919260d5a558cab1089e2b4481e8f3495632b6c81e8e1293ef50642cc80db106a0fd46588e752226298c695923293a72df45b194190bce2b94a6d81e90d6a262c4ad85911b6615cc487cb2d0b8f20745b8420f9b26053c3a681450b5e083c4f785c716a6180ca6d8d6d12ae301448e8db321022cb4234881d0b122dc44878b94913b1dbc30a45c79ef6051485e814f041e27bc2e38d1707ea32c473a94c6912f3f442d79081242e48247268e088cab2ac44b245c78b5e28cc53a8aaf16e62d1c9968bb51b6635b4590895712b6207448e8c2513f22d9441a86150f32140422a420f9b26053c3a681451ef6083c2e386019b662c84207cf7b081e2dca2e3c74d1ef605146c990bd029e083c2d786010b8e1ad40f48db3159e1c7432a923d04a23254768840710a3469c7a3471d84ae1a9671483668cab034c61d8cb08b8f053c0a289891932209468b83bb07ea0d5473a911319620834069420f8b5e2b945be8b5303d21ad44c5895b12ce24f455a908101b6041c234835906ae343443a89f6829f13d485e85dd1b263dec0a78ecb041e2dcc5be8db31642103e3c1881b16ed083e7bd8145217a1c244f885dd029e3b2c2078b5915de40c4598939d06fe012c0f48743041d103e3a68f7b028a42f46c9870913e217740a78ecb0b8e1ad40f48adb15ca2b5c2bd865513f2209420788348cab1ad44b385b908d216243c193cc8b8f262c3668967106a0fd48898cb104ae041c500916501b64db22e2c37f092f07a402586b5041f262c3668d3902f7363c09f414fa17a1c243a68f7b041e05ec3df87c1092e008c00e8a090bba28042ce814e892f27c42ee8a090b8e1c720bdca090bba27c40bd871b0e3222742e2849706aa02941ac881d10a21674310417b8bba008c38c84370922225c3528a090caa167440e817b0c41225e50485dd029e167432a420fa17a17744f8874d041e51bc29c8d88841f42f47bd87a1103a225a0a2cf7b0e9a188c69e838d028a1c242ee84f51412274c107881d029e01143d088978bba4c32022c71b0e32095c21d804485af2b9457f8b7d112e2d020a7c14f25c232c2107c38d028a13d450489d30e9a34f42ee89f10e12364c7bd8ecb1e3e399c714840704ae011440f85890f7a10ec3be820f04220b5c1aa4e67871a444c6588257020e280406d8e67113e30147974e67a6da4df43148ae51cce) (ReplayFast.packedGroup 6 0x281c7e9912301a223d42208c23180a08244794693902e20f440483712296205473d950b004e1a4c5739507077a460a349c83d10120dc4a858813229600c436f8817102a39ec01386931dc62c12349c817107a20241b8914b102a39eca85802707f61d0c025881300621b7c6538e5320b21a4c60c92478e361c6411c84690b72491c4b446938d26454c336402796022c6c5918ae9004e2c62a85c83d1421452e41e8809071a20f405488070bce205c40a8fcf04863b2c5808b1b163a2c8458f8acf0c4a452aa84c0a501461f227d0cfa1165d49ee7ff86df04d22c9a7eecfdd24f5541e574832515cd460e5658aed15de460c573550587f62c7aa81cae90e862c6206cc0d901413ffe7ff8b0ca66f409499b8b48aa030c9458d8ca7159d010e08e8042a7cf2b9c5748acb27ce2bb2802d00516cd53fe6cb8b0aa9f7179c3a9848d1efe150485e52af8ba61da49578b87107e2e0c78b94fb1b7619748be85a329fb49dc87954fb95b60dfc67d8817161a2c8c791832529f3245447c8a06a55f2b6c1bf8b83062e33ac5b38a67255e2d24317881b1f2f2c8c97a8e1307863e5a957cbeb0ce2206c957521d95f21e0c57a4d019e8634046894f039e064872a7bc8f31336255c5f7833d0b2953d63748953040a1c3a84ec133183e42741a551fba3f63c2a514d1131452301aa79cb2916da53c603c8b5ea14319e458350598d06428207cc0f920b153be366813ea9db204c9e9524b9082265492594228f3f26f43cf4cc38e920dfc18b83c307f6330c65b53fb8eaa4feaa73d4e7131553ae29e81d5003152bea578920a8bb09443a8945ca9d31d44a67c3892155531e1c494c59c5248f278ec0231e3952de2f78bfea94b2204a4cc8e7017129363948a4ca8df20344058759109134b660f834702660d2c19483d1228133161b982210e561b746728cf10e02307c1a3850b08921fbca62450387263d145528d2d0a05213e6a389e319e2312c074837d0e721e44a378033198a1fbc427546f81d20df409986ff155a0d2c0cb9140a8bf07240e3836ea8a717e442444479afe111c5e14c178f86305a87dc3d321f51d7e18b873d04dd12fe02289ef0ebe343491e82511c46074c118840924020c2425f871ea87f205c590541b9b7a4f466d98b28a2b71e345b3409b931626244ad8c9929c2026c8ed4ffd8cea409478cc50516d9240640e89010cea2db440b85052049240640e8ffd102e0e5c4248e7f22b63c644805085967a42145a04901a97e260c6de8ae127a207a448053fd8a0a2d9a7fec831106a3ff41fa943ea7db228c4ad891f17de0cec2cb498397162ce44c18b7ea7a32cf47248b82a7670fd473a49478efe2d9a33dc67b0d6605b428f8946a6db15cc7745337a99e2b6a970cb0916ca3ba456b528b9086499e40d9344a4234bec1ab8a01045e0fc28f8cb47168a3adc55c51e5871a3c2c05181d327a1478e2b991d70b220fcc07380df23c947563dc8401106513ce40c84f30ef94526243912188b6132a869c4932187173434b90bc855f01fc1578ed7077142f62e989090b99427e07f865f0b4d418e3d28adea07b513c7104fd19fa22d9a818c675166940965b9867516cd407e3e187c5003140565b0897116dd3f4639c8b6c9c77075c71d450f8f4a2e5a108c7bd00fe1f8c287881b04221df27c4c62f1aa9084610890b0909f065c4274f4784a21d448584f358bfa3002777cb510c5e2dba3e0c7c10f7e0062377ca190bad14263418b70853f122c69442098a120ec41d7818b04123bbc00888551a7e21e414f86ee9e5f2b545778b311686329c5ac4f1f970e1cf457f4efd96da2d7c5898ae116f22e6433981e91bcb18a46f24ed587163d12747c5a30b4e117c07f808093ab27544f14115983a17342e881150232095492b418f9bc6063a66ac5fb00a63352746c46318e200849334e81a1863cb2733c0fd1c9b17c48694daf8436002c099834303263bf20fbc0531eb6046c6d781cb03ed379e39f87f49bc720c417a88349b2715ec9f04d8f8442197486985a301b610fc8124d898d0619b2180c683060136161c88af89a9f178ca2d4a0786620ef41a18a0724f64e0a61ad09f15e1281e9648b489333177424687531c5a3a4ca0d49978c4a260e6e0896f9a9e3922281d4190bd615a4552811b050e532c2ea4019940e3d1c00c8983056e1e844cb40199e8e281c61a8018803b140c2c8401b80964aa200cc01d0032006c8a389991b0a48448e0881912dd361641a86711bc535663f68327065221546fe88830f721c3269cc5ed224134ae2bd868318b616e421784e29a0b0ddc3574cd58ace1d7426942b7856e0dba068c3250af605ac08480dd2206034447e4ca9864a32a2649c74d0b11322e2fc875922412ed63418dbc8dd715f43758952944b28944054a7d872e0112512c80d0eb621224fbc5191c7927662f08cd485ef276417b829093eb196c74640998fc202643ef4991991a34da484c5cb03aa38823b9d44f14fa388236cc6250cea3ba230fc0e70b25180664588308ad30e646f08f45039226422a5c5510e7a2a747c789411276219c4e5920f105e4752282c78d16e1103e7ea80a51d26069636886d9034a07ca1dbc53f09a50ce632e8dbb144a20b216bcc99189615cc8ed859105a2064c2858d6510be01b444a892d137a0edc20780ed06720b5c80f8952881f)) (q (ReplayFast.packedGroup 6 0x1d343ad87231e5e0c0451d8b7f14f62bdc56e936b161e012c110837911f623fc1de832519561fc4068927915521b8c7f5830f19690c06018875b0e9a08245398a091e5e11cc41e87230d06090c2f78813101638e470e8301254a454c6548d84941320f47838209102a00c43a6875b0e460e3467d8a090bde204c5148ecb1c7208e48fd820d10ca0d641dd80db18822b2c6c74c4195ee2b745ba804b06fe419c0f494ef12292b2e239912d1a7d29ce0138209102a00c43ac874d0eb620f459c8b2f1ca633ec2f788131d963a2459d4a07a1d62b2a292c36906ce29cc00f825a84c305241b64027902a00c43ac802716661494130454790d22c62292c0310eb61d64013881516661d34104883d0d52205c9ac8e5310264f542928cef19f51496341883a84c340c440b8db31631009e2c38815107a009c40b82610a4a54145038dd30a8e2d5468b8b64940f205440b8b1f00621d345b4875b15e2113c2c38209107a2b5c1bf838d19f6281c54a94050bc608541dd8b6520a24a0c83345258b0e009c130844f102e0824018874d0eb61c8c41e852518820e3467d8a952436178c10a9233041a301c88981230812204c71c8c550e0218944d1865915b22bcc1d385451f1d31062928587004e0984503c587041200c43a6875b0e460e3454a88131c72295c1f38df5230e28a22a3c83d075717f41d5452580621d3441e80271ba6161c1308817041220543ac872319c63b2c2928b7516ae1b7423983011dc914962c386251c92255c6028869246d098641e8817164620545b380310eb21d343918261200a4e3c4b48813135a4aca130c5af19f621a467a40278b0e082401887590e9a1d6c41e826110fe14945868af515b60dcc40b8027064a151c47a88f3102638e2292c83d04c221fc104881500621d343ad8a070a4a2bc45848ca715ad281e5878af7194e2b72292c03104121d6c41e826110fe113c36e852515ce2b2c074859512ae23cc40b95068a4b082441e826110fe149456680310e4608241bf8a070432286c52e8a970dba205c58083fb10263f4c5888785188226bc4908e0f0e1620ec196868908e131061bf804b089e317466e83a70b2a3fe4814924e940f012c50d8a5d0dba113c3e590511a2231544cd89a3047618b431283a7102e47ac8148b0124e6252a292cca71952205c567426184122054018874d0eb620f41308b6716aa2bc45b48b09089e329c1108ad720a2338c4cd8ecb0a49098640b80310e9a08243ac875b0e4620f47978683140e338c963826125d5281ea1885871a7e25946788261161a2c8c56d8547864a0dd450342619a7e25a44d68d0312ca3394239844f0dba3f7469184ab17de0984a83420980621d3440a854723061d6c73d883d10fe3104104838d102e33ec54a921b0bc648cc106911310260fd47d0914b968a2c6c4348b469f4315cc8a38b6a988320542a3883d1cf621fc7d080310eb2452c891875b1fce1fbc3f5872306f208848e48bef1882370a8e4c0310eb620542a38fe7107a39ec43f8fa106f21d348c191230fde1c8c5138aa314d22d142c088171636281c1fd881311f623d45a693d3135a308c3c38785214e3c047dc518396d215cc5a5514b966615cc597512396ce15cc5a44fe795e215cc5764fa195a615cc56b45478a8e177441e80310eb61d343ac8f0719f64d3440b8e8d0b9a19c47afc81326a13a3674690f3014e14fc299807f26ed151e41e8817102a00c43a6854719f6204c2f78ecb26a1363e5ad8e8916b9151e41e8f07102e1fac40a80310eb21d343ad87231b1e17bc2a38a2b16b22d545538a6d16622bbc5ad8b1d15aa2c1c5ab8373009608844f381e911f623f45ed8cab19ba1c0493c8aa9027e113411d831301ca3e822a3c57b0afa15fc5b38b3315e228bc5848ad715562c7c5b48b6506e6279c02581e911f623f46558d0319ba151a6c7c83d1e0e205c3f787eb102a00c43ac874d0eb61c8c40583711fce15ec2be857f16ce2ccc5788a2f16122b5c5558b690442012c6c78f5f16ca2284469893903d2151e09e92790a8e41660858dfc9fcf1fbc3f58b5916622bbc5ad8b1d15aa2c1c6c7822113ce2d5c7af88fb03d222845ed8c1b1bba1c027eec6dd23913f4e018874d1026454a797cb59163a2c1c5778ca916b5394e59b8b0316322bac6548b38856b2d2458d8aed169632a45824031907a3f3c41e8809071a20f440380310bee17bc2f985dd10120dc44098817102a3b2c72982b5258d394e1218b1d0af62c7a15ac243163a2ba45678b192a06012c9a888310f42491a018c83d10120e4c41e8809071a20f440380310bc6452c4098817102a3f3c72987ef04123cbc5b38b6516662bc456b82b516893cbe2b98f2f16913e862c188789ca74cdc93d8f2f1ca62d945998af116122b5ca8082b49e5f2c145a38aed16362b4c67cc9e719f23f9a729ce5315e62cd456c8ca71615394e9f38fa10cea18943a1844f0b2231546258221131253fc5664c3d8c4a4f92104cb090ae62c12018c83d1f9e542c40a8e7b229620f440483711026205c0188209159a2b4c56d8acb15a2540436f874318791a4e7978b068413205c41e880906e2452c40a8e7b2a16009c409803104122cdc5818b2f0dbe3f72104c817107a20241b8914b102a39eca8580270d2628dc53c8ab3161a2d245ac92f516ce401419280e9077a) (ReplayFast.packedGroup 6 0x259c4c589250a9219cc3128573200618545168e891b66030433d443183e2011c0818b6d171610c46208675102e506a082c11b0726010490d8569020910c60f8804702062db489c91c116be431c5898cfb109210c40f8804702062db48e08b5f1daa36cc594840728121a5c7ad5139a18e2c4c02381f102062db41fa83fb19622ca467d811b10922d7c341928aa18f07c4023810316da2d3c5cc862f0ae606dc69b89f912ce0e4c86383f506d23d140838b5f0d064a42863c04703e2040c5b691c1106a10c45af4047a37617dc89e8b5f03523c1c8638f5b072620340db9139109237840238040a27b06dc0f885af237617dc1c9880d0e463c1c89e939716da1a0c0f8928b29e544f62d78849252e46c45b6857b102644f28e4c0fd25f546ee0f881b723922d7c2fb8393101a1c8c7838b3d17162e0c8dd86dd107e310494b91f500b22db28facb8b0af6345c84c8acaa3774a040db81f123922d7c40d91baa393046c82651bb96520fec8e0881916d9431e3618f5a9fc717dc40641b78bfe50440db4f87a2860d2a2eac6170c2a061c2148bbc836f06dc2ea8eed97061e0c494c81b172117565948d51162617fc0f88d3d0baa2db449481028bab2ca4a7881b7165235445898399104217fc0f8941928de046c552836918563c2c1298e5928261754a6593be836f2e64776883f16f206dc5af881516da19d408d839318f60da277ac11b07262ea48e494cb070d06de5cc8ef50bfe07c47c38b83107e2de4a648103036e2db27c3c5ff19f53bd62ff9411101f205c9a441f1a3f607c44ad8957101e460c5af8703024e2afc54186a90bfa20fc5cc8ef5169e4b2c6128f871cca2e0c57d8fe3103a2db43c186830c5e47041ff901a9fc7256c4fc8b830f320f544b08867157e2a0c5218b29277a0fec1e18db30c821a346b28bc3110222e418781eb083d3e1e5a789f916260f4c8ed8f8716d93bd6407883f173217f477a90c716253bd679781f112ae30148c18b5f13de0e64a3380fd00822db48fa815e83e3203c77a8b1313de0e648fd85fd237601040f886cf9bde1b3c7f141f19dea2c4c4f7839923f617f48dd80411706203c41f8b99167a460c5af8b4f2596113c6b685950c5e036c5b68163103a07c490851fb901e460c94b8849102e4f428fac10722c9476604780910f753bd65c183311dea2d3c7979349218e205c5cc51c986d205840af93bf01f607d2863cf2f06624d24795c81b14cd3bd677a844f20fa2cf277ad18316be15c440785911dea2e6441f8b79252e18945b6881d27a13bd6198880f104218bc4248b6d0bfa20747959348901f460c5af83931e0e203c5a78b83167a113c8638b991dea2c4c8c38ce316f1461e31c8991242d3bd68638b9907262e0c4078b3d1e0e2d3c227918316be2a0c5218cfb0bfa2de49b39297242e06dc625895b16da26244fc8dbf103a3bd459450c79706460c5af8c41230e06dc86351878726203c8c18c4117062cf47838b4f089e4b2c589881716520c944098c3d9722205436f8c3d16d9348669083429d731abc1e98eb8a3070e4c2f58f5b1752461c5319182a30f17ac5d484951eb6075ca045183a4ae172c739515383ae2fa2687c7531a1d441610a91049fbb04047ee514b81fa4532896c5f328dd38663818103225a17cc2ee93d71c324a92896c39125721d6c4064e19a7aa1ca408e4ddb9fca2dd26eace8d0bde4ae45ffc75b17fd28a60f386b8823b38649ea8815254a13fc71c87ad0f6e1ee408e8dd522a5047670c93d508e61ee43db87ad102a4a9427f92b90eb638e4746839728ce015c3cc9427225a1c3c11c8a29180e444c08e8ddaa25b19e44d58dbf22593756239825d1baa3ab43cc912d947e2aec53f86791a2e44b485983ff110144b64b387970b8206f4a154dd58cf227e44b389ab0b821c3c68b81071b0a08e46ea50eb8bba5094814934ca0df2ddc3d18b5ca05317746234fd39d123f4c4264fdd90923d927e9c67108d2444270cc8151c323a347d0cf2f1ca733bc2f980570bba1d547294f558f821c7a78ec299052e3c7418f82349e5f17dc795c39b2375343ea7d8d0e9d1b38bc0814e53872209448828d1b1e3a0b6411a4e4b8bf2300270cca7d25013446866851099df0e448dd4cb584a21c7a654c4930e310d460d382dd06a20faa620c02729b22de25eacf1520dd29ce0748e1894132c6c5678b1915d2329c59148fb8f8a4a0219ccae516a60ce45a048e39c962e62468cff90c622f54450483d8fe251ac56647f186ea0dfc57344dd959a35445674339962e2bfc6538b86856b118c29980a50349092e5728d4916a5082656e8b6916ea3cac58740d18496238a018c4dd23e9009e0138815107a0344018881719f617742f1914a8063205c41e80d110fe009c10480310eb21d343ad82b50bba4d34826812110263a3488883390ce24d72180ce891621034640b802704122054018874d0eb61c8c41e8a7301a22c8c5748b1f164a2c6c58e86dd1e0e2b3c1808fb3009611cc50f8a6115361a0c70e8e5d0f42234449b8f5515510c0641e8027163600c43a68b2516461b7458e8209102a1c8c67d85ef10263b2c9b88e1c81a329cc0138209102a00c43a6872301a22d245a28b4b0dba2d0ca7691d881a329cc104881500621d343ad8a0901a22d9c5788b6919522c22068ca73141220f478382090062)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c5268b211ef62ca4336820f1ef610462088b288cdb2cb43bf862f0cda2c9a902c83f25dd355e9a58b2c99d716546ab813a949b083c6758b230e9a2ca43c68a4ca25b204c5934ceb9642083c8968b1d0bc6353c8698b2d0c5e2c7c3488ceb2892083c090812304ae095438d924d24dd44b690285fd25e644b459680271652204c40a8b27006e2c7a896cacf16020dd402b8b190ae2287c54d8a610c5e190c3208b1f225a27e43578e6d26ba115443e8d650d1630948b989bb1062255c8cc8cb3089e1e6a9aec78b27dd44b6580820f11f244b4882d10502f94816a2d8b2d0c823c6ca2d8b2d1602287c54d8a61159e0dd4406880707224812979c20f0bf2516c596862f163e426458e86411602287c54d8a611e362b3c1ba8077282248164218b29225a27e4357879522e61152896cb0111f23ecc0be5099891a4bca82cc843015104162f58104977b0ac4109486d8c5219cc4368a88949b104459647618e5633943cb86a119e21e648cb9103177917164b389ab0b72170469180cb20b1083e2e28b1d1b6a009c5968b25041e2c8c50f8a9b14c21d842f785f70be62c845678b1900ae19e439484730f4635143dc8f9312ce26ac2dc85c1207e348c0658107021608e46fe8c0715d22c043ad839114993e4e3cc8a818cf242cc73688808ec3171458e8db5004e083c592920510864d742e28b1d1b6a2c94107920510862c8433c8027165a2c8c395879915022c7c2bd8761071a44b458c8ddd9a2e42647c94a8184ba36d4592820f0b8a2c7490288431642009c5968ddd28ce0e3469e81650a4b2a0472c85249bbb2c8c3cc872b04ba287c54d8a6116023ecc9b183730f2e4dc447c8c311bba0d2a9b8c67913f23ab48058e6d1bc62f12902c027165a2c8c50f8a9b14c233ec7838fcf100e2c047d98acf107a1c8c3ac879916321e5c3c19101164e27e43578d37201639b41fe8bb1178618d4336c819163d17166da8027165a2c941078b23143e2a6c53085dd0cda2c7c2e28843232a33ec7838fcf16324fac5808fb3159e20f4880879913f21abc3cb8d3721f20ffc1fe92048b8b17742e2935d95d229ce1c88a248b8b2cb459086290cea2c8c39587990ec20e34281912d159e171458c476184ba2cb4590862916462a6c5308b011f664d8c9b283731a4227e44f987970fde0ca419388f9186224742ea834a8cdb2c8c6da802727e62cb2208c8130ec1083e58d8103163e15cc2088acf0cda2c84312867503d23ba435a8b011316256c107913c8cdb10440818b25163e2c6c59186dd14e62c64394866d163a178c9ae8faf165a20fca2d880b07221d929aec44f0ae6009c4218b2d19f618bc9b28b0127da27e2539cacf0bf236d40138843165a33ec317936514e62c026dacdb5165110469b885eb07264d745968faf08224254a12884302094d7601394d926ba2c829b8cb2502062c6c58f8b23163a1a0c3368b190726425489e524f8ce62f42336c6830dba1ca45e8866d0c5e1e9c9278b2ca6d7076c6f0534b902a2c7a998c027266115ae2b580a50a6a4d2a9aec103163e4cc633a913ca3f7086c92b91148a9f14342a7503996322b3c39f844f2661401e29882e9110136d67d78b2d129f204c9f148cb954a43141268a188a3f179c3a98d3c841f15cc3128591041e2c642278b22841f1aa42b98027165a127459086290f96287c54d80d5164a083c4ab8c4b12b624744c489f91b7e185435988250a02147c16888ca841f2c8c0138b2d0ae62c84314859123ae161c24e87cb143e2a6c76e8449129e1e0c1ea87991aca22ac4a1820f124a262487c9038841f15cc30b8615041e05b404884e2929f2c6c31785730f9627e44f989fd12b6259c48e898f23ae164421f844f08a22c649ae86170c2a03040c38db5164247ec359816d0a3e15544a788b09b6b46548038db516394d7633a8b21232a1a0c58e53378c86039c63553098c824bee285867aa5d70f543c48d6508aa466441946d58daa4b1a965c19129314b1e3cb91e9178939b61ff8e6ca5731eac948c3fd10654a2e33885cb27114a0e33886791eba2c728afc67f22bd380633f8e0085af312c16b91d6a4f70e3c0fbc5e903ed49ce19480e3068d495e3f587ef1ef9493e0138b28a48f22045eb50e183a20362299c56b0a66438287dc4691d0d3e4e36e8aca996f386c3348af28bab00ac2ea4bc186fe3e4a1e2cf9b078924063548900820b460c08248d181ce234225fd219097d06063978cb682fb0dd487d40f78cba2f02050c0f7014105de0bb80a08243048405040f581ea0282079c0f3014102f605e80a0804300840be401f803e060291bc01f02f9049600f8124996f2bdc56e8b39196e2e2a919caff18f22d0290dcb9915fe32dc5a0521195a62b5c8ed8ae4a3f718948af444b8ae618b42258c6ea3eb2dc45be867316c53bf60238efc9e4b274c79251bb8d622d528d8cb99171e2dc45da8b62a27b20c46d99308a273206c58f511f808e2b827b8cad115b231047b850c781b6475a639c0db020e057a627cb7d03d22b92620cad90cea2b5a531ca6301e20282615ca2718e632f25e7c571179e1fe2516c571184919ee2b88c4f0ff112a600c87c3095111062f08c2a88631aa494b41b78e82447a023c047169e06dc59e84310bfa2de42f58b5f03e2040c5b68625171611cc4148965189635b422584410ce6) (ReplayFast.packedGroup 6 0x1b46b2895103be31f42aa41df956629e45c086b903be46643d1495fa43a20845e98fbb0ae22e043c4878b156628dc53c83c9064a421c4af88f511f2190c5e18c251fbe3c3a778c7c11952048268fc493092a048c12a812099ef0e3c67b41198ba6173408c903c99ef046c64a4c458f663ed45c08d1f131504be6a5859b0ff227ac667898f1b7e3d340978fb51de104be6a587f90a1a27ac4c7932f13c220c460289e91a0618fc77880910f66309467b846f147e2e042bf85c10f321cfc43c8c45113604bc0864ef19bc639b46abcd5317021e64a154d538f161e0ca144d4b8b5e19e46a94ced8f061e6455d92c7171112663468498924339ec9f28921089e248c619cef127612f4e5e98371250230cca418b8715fe0e041b992ab162e011484a8b8f00822d049f58cb716a6040c64d884316fa15a427f8ec92569326e5a98dd307562d8c8fa94d117a130ce5e9837125024874619838106e64aac9bc8045212a38e45bf8041166e32dc0818b4929c6448c3178c9b1ba60eac5ac8ef1263e34fa64dd28110864a945b985690f462d62619d21d17a60dc4940878307020dcc9559379008a42545c4940100822cec61983f519362d3465bc0fd0bee3c1ca5488432299326e3c18b892502161c08194e30c5e326c421856923822d7264dcdd307562d749278b7698672e2471c91131daa08e45ae84730e1e26a46728c4b186608546fa82dd17de44cc5a64c3386b2472406d8103169a39ec7e54bd397a648741bf941c97a72bfc1bf8ae4839b1d3ca4940d781ae073491b40d781ae07340104bbd8bb212542e64ac18d661ad42838ac0974314642304ac59a8a1edc8e246d593d226b48f489ed10ce1b52257c44f0e7e1fac5f182210446086c7ba886f1aca14342838599095e03a40264a4d8fea326c0a349f78bca2ea2466c7b71199279634483ff106926363dc8c3324e9253e1e991da927b1bdc8b54897927a16445e9914280ef20fc03b482781d22f52250c9891b2d10464248ef6841f00c46da41638bfa516a018c163159e00c4107874d20f5058e018820f18021042018c0310bfe2b3c2fc84108063009c596820f00622c6c0b187031536128409385fd0bd62c8458e92c1104e27e44f989fd12b6259c4c78d17184a19e41fe8896904f009c5968163041e03549b244a1804e2cb40188b1b02c6083c567805709423dec2f18b01163a4b046a6896111fe441450444a1959e10465908027165a00c458d8163041e03549fb8b00867f17bc600403180620e4401889e5041d00c60188b1f067e27fc40a898c867f00c458f88271f662ba425093f88063209c7d9833f15d22c045918acf06ea083c50f8a9b14c2253c11c841111b623fc43384a10ebe2cb44c69363232e27e44f983430fde00c477c8b192a064402018c91d16520cfc567882716020dd40b1820f0e06287c54d8a61108635f4590830f06263b0433a83ff0c2a00c480d441188222c8a4a7c94f082327fc4c68027082126364138b0102c63efc596494f841e128459693a916521d344a744a191b60cfc567820f004e2ca470d8b190ea617cca2d84a0929f42c496b433f904e083c79783931e0e1c245918b29275220fc19f4827841e0e34413898d0b3e33ec4f880451cca51645748d3d129e10fc594816300b22c7c9028acf16322c842a886751a963e3a4c6c20f071a27c44a78057159e209c022816306ae0d6416e89f70bde26343aa923d2402346a4c6cb1916522c842a88215087e2ba4a2c8f8f1282340c46d898d196d27de1c6835906ae0b744f88e650466008c40289f708c1253e1c689f11e5e17dc78380fd239244d4020815f05ba52a46f78117010207d441f92de904f209c2fb8ba0904f083c1c689f1163201145948163159e209c2f785dd16422c744a788050b56036c05089d104a22ba461d8cb1020e012c33c8dc113161b341bf813a93a30e341b38c0703a645fa402c38d04ae20124a7c20f071a01142ce835706b20b7433392ee904f083c1c6804519f6168c41392ee90574e5c8c5881f045e2ef2402c367180e19b60e9812482c7083c3368b1b02c617bc6008b29100a3dbc5964805841e19b458d81630bde30044a78b2882c7058c5948b21004e2cb431493f9163d058e59088050a1a058a402c63f0c56355a0b1c66d1636058c58c84a124322ba2250c7cb04ba083c4f8838d0be61d4c4038849067f204c4024163893a2c843e5820f0cda2c6c19f8f2f28b2058ca0b87a5158a2c9a19fc1630cda2c6c9238b21093a1f2c1078acf00ae0cfc3aa8fdd163a0e44a36899f29422c9a19fc551093a1f2c50f8a9b14c22ba4a2c941700961eac19f8993128233b42568a4d10563aba19fc37f00960c5c0f488a911b6219c09f8e1b13be127c19f882307b5058e3368b1b248e2c842a8849d0f96188c1078a1f153629844e589d1114634bc47c893b12ce263c6768a2102c62b3c0f486b90ce219d433c8b1f163a17746cd9073222210fc732846928b2129a0b1c49d164219b458d820f1e5e17dc574804128b20e4c8c19283163a1ae459181db1bde058c0b08b011f66036c083837304ee389425085c0a48f12743e58b210f52491ca2c941713a2263c1079173174e2c740f49183159d491e3e5820f0eaa3f748b98b1c8cdb161c33686a90c4a4d2c9a04ced8cfe33b2526c73b26161eac923466d9646)) (q (ReplayFast.packedGroup 6 0x27dca0e874b0096041c0918121027a1c847c582391432006413a848f19fe105c93084ef23b6538a05bca6703be208414f80b725550a7e53381df053e0ade3a88cb4853f00040ef8821243a2f4c6c589eb199e33744c7829f0bae3e2c3388df31b7e20c46f18f4d106a538c1ff8629188a355a14fc10702363d84a0e41df94ce1f040ef8fbb02460a7c2cd86990bae299c3e081df1f76048c339429f9042299c3e081df1f76048c3d0895929c60adc63b412d893a010409681170bfa0e4c0f7816083bf20842d787a11f7e1e0c419897129c62074992415180963cfa096d261243a1274a0e8ca712be282440e90051061032e75194e28003299c3ed8001013b1efc14f40018fb6368c7dd8fcb14ce1d3c00084870e321e8404e90431916032c02a409d9042299c243874f0e324aac6d18fbb0f4238847e58bd312e21fe4a71881d0259000653387db0e9e000404e87c128a2006204ecfcb013a0154a0e882102a24de40ef83ef255604b46a343ef94ce322c01889210b35077e533874f1b463eec410881d0e32538c3d0897082a3299c3a7887507de20847e58bd301aa4aac3fc89e3189604b40bb881d29c6036405090c724c104b60d68da31f7620847e58bd3243a278c64c93190a1a208c4f6886710424b6c6d983fb0d1637fc086c41b061e355a04eca670e9e21d47e5809d01e6296a04eca6707de04343a7887510423f2c5e99379025a0da41b7839304b24aac00c809d0ace17ec0f784d302a2318c41092f10c464384369409d9042166c36389e31aaa3264314922329c603d404e80d8825b3f2c410812d25b90436086940d06d104363a78875021a0dbc12c801902ee03640a9815101ea38aa086c35f080e3d52000c7db07de368c7dd88211f962f4c90e8a670e9e11a40ef80010ace032c955810d07164de40968e7306de02f412c871700321f8c186832105a60b6c2dd8177077116ee1e985bb0f0643dc59345bb87a62e0453c8a3715662c8c97a8f970f121abc19291bf11f248844898ea50dd64082096c82114ce032c95585fb0ace3f2c3a785bb080e04b22ddc7c122c60062096c3f526f20f4c4108bd3243a07bc0eb86d30c464d9464f883313e61d046118b8116461dc4983410d9042299c234800101964aac2fd856707de3f2c5e9921d0e9e0da41b5871704ae341c3f1915303de101c18686d302ba188c0798f9726c61d0464f40cb90863e9a000c3ef1b463eec4108fcb17a6487483e859b024e208495587f913c627846678cf1180a352c68b8bcf1b7e17042dc83f50076032c00081bd021a15f41b48899071622446bf937901de04b20efc4690fb6368c7dd88211f962f4c90e941d0b76166c74d92ab0ff227844f58ccf180a33744c792ff1a962f3c6df85c10b72077c997803b01961fac2be87990f2e1d0410f806d029a2f8a74dcda31f76166c533882101aa4de4490820f1a9619ec69cc81d29c519ee2bd86291d3616e22ddcfcb00aa299c41085670b7619ec9558d250bf2210c19f80192256072c93b84648cf719c423483ef1b463eec4108fcb17a61fe44f08c05106a16e41fa857b06de538c12c8695003116ee53385671f960154a0e846907de368c7dd882117a61d3c2dd92ab0cf61f8c18687f913da219c69c92610bda3bc41fa8e7306d20dbc1ce8259014248fc1904ef1a3821084a7181db0c9a1b4a69cc7f913da219c2b89191179e4cdc085868b2612355c1fe8421083604a44118c6a8cf70fbc339c7a1056f1c5c15b45bb8ace17e4421833f0ce50fbe6d18fbb10423f2c5e98a670e9e0fbc234848b090e34e402a867b255603549bc85bb1a4a17e42b38843067e53ac339d12b09361b422ddc1071f7620842cd8921041e2074a7186730af618a474d85ba8cf7041c3fc919113c230142e086710cf6352a69cc11704aa044a33dca670ace1d3c41085710af64984a7185ed0c9a1b4c0e38255264643ba1f7cda310423f2c5e98a670e9e3bc408b80550e321e844108fbb14ce1d3c8218c8b1a720b94955926107de10fc33d89710c464cfca7150439a9620c2778ca670f8234a26d1ca670e9e123443a8da302463bc26d1c821091a2f24a0e8c090bae174c93086710bc2179c2cd92ab0c72368a7e5cfcb24be3eea7e5ca671fba20843d08fcb035a12f41c892ab07124de41c7941d06e21fe46aa89eb0a1a3374419883107ea0ff43458d691aae041c6c14fdd927e299a7e5c4bd072209448d3874f00321f0418e87e30fc2159c42344bd84a2469c3a78e75192a074c00c87c105f6509c25e94729f7f20cc4189005103a4bd27b7cfbf0f0629fc55d8b891ede2c9a7dfca7915662dfc5918f6fa3aa222a787d47f293937ce34e869b003114de3f085370f9124868f98a6710421d6c7878fbb1242538c6198e8c924324846f9837528393c3e3548d4b1b6537ce533875b124250746f992611867177490a4921a84a299a388cc4b23c51c2629f87de8bab17541c9870902064a9441886711eb6401216bc62f05ad17565bf8e3917021e243c58ab314f220842fe85eb0bee17fc2cd92891f76498408187db0cf215c423994e3186624842a4896512d2030c6258925135a485c30a85d50ede0814388470994ce1c242fb90431fc6210c3ad92a50b361e8c77a8b589def040c06a881d1d1a1556121820e83bf2e043c4878b156628dc53387cb1b7e) (ReplayFast.packedGroup 6 0x7a45ee941d24c232dc145c28b008113be11e859b0cf204749bc812d08e6000460a810328ce50747448a7f15762e043cc87290f4635143dc8e191502487449d85c50096192211ec11d26f20e3409684730b5e12740008e39039e299c410884307563f3c67d941d243a2f4c9f585ef009649840818e7b152a538c10a88d109de1a043428d57047a2f92277c62f000238e409693ff182a2f449bf8acb17022acc4b2823b0f161c4208eca6709de0474a19859a823b04b408e8729139e2e0208ec4ef025a11cc2d7849d1042148c3c185bb0b3641bc6a5811d0cf6538a2ddc4ef2866299a291c4ef14ce17547e744ef825a12740008a670f96208490e8bd327d613bc01e823d0476148ca0e85bb17022acc3398473109a451c4d783ff074e402c00d467380024a943d145d58002299c42192a5208516ee02583d3025a11cc0008e39182a073c53387830f32088455d91010ec2234c49c89a904ee12b4032830d0a8a1e843f2884326e2166a291d21d025a13bc11e803d000220845e983d30b5e305453385d50f06088455d85231e0e210c2dd859b1a8a3e4c47c896706861fbc69f4523800212749f5921d1c72208493081031cf64f1472244ef800212749f58331025a11cc71c870f1352339427785bb0a46507478385d524c2113c9584523800212749f5882117a6487409684731c721c3c4d888db21ba0cc4a4689af074e33744d48c99039e299c3e5804b187e49e495682750a462e041878d531d5a006a2ddca671086352a277c001093a4fac4108bd3243a04b42398e390e1e26c446d90dd066252344d78923135233c464c83d3182a073c565903f0fde15fc1a183452042065469b446f97021e2c55987f513d226b44f189b3193204b40008e39182a073c46692a5150a2134744914712b20bc4236910f1b9242e49c843cb81ea057a14fc78b1d12451c887884c83bf000471c812d1b0e30540e78d5719da1ec45c0412f8c6a3aaa096c00123f9032e2bd88d6813f0c642104099a0561a3a030cead26f100c62b9844f2309000604c8fbb104200040e7810d243a2f4c01892ab0e96362c09789e913da1aa465588671cda01849bc809f010a0c3c1fe84211bfe20cc10082f30f6a09d451f804b178d027e0978d8b13c227a4681809f1cda1d2c0e7812d1aae0f5c64f409f980a2084237809f0195073e3cb8789170104b66c589e11cda27ac66e89e91a06278c64c812f1042143409694e3013e355c1ea8191032a49841e58a232839027e3a5846f145a31f4256926100960f2ca0e40619b1627847368c0513d2340c65589e319e2326409786a90e9634dc86b850d013e0ff40968061145a46f45fc87ef28ea374445d40619b16278c64c8d370a1a1d2c4f48cab21ae43741e989ed10ce340c53387cb1102355c493894b00c20f546b88191227e088421182671d5d04b6286857b0c6a30946ab409f93c6326469b850d199e20846ff809f198e20cc3da8d56806320840868bd3243a02647dd81df0002299c06a874d26f20f4c0e7906b00320a7c01883fb04860c94421833f0fc249841868571237e488409689150442247c3b68b80853f299c3a681df01323eec38c846901aa4de4410881d29c61a0c33d859b067e3c6c930941d01d218bc2a441cf94ce1d340ef871914ce03549bc874d021a02647dd88210002127423484912452210c2cd8d4b048619ec69c820e821b077c7ee40b79046107204cc0b70926073c14f812306de094490e87151ce60da4051810d092a11a40ef8001093a299c41084ef2306035478b941d26f2166c04c892103d2200c107881d0ba2538c3388de489df048c1b7823906d20dc453388212556362c4f189e9193232ac68184ef283a3b549bc83d307f64b6c0bb80d9103a03d4a7191db24c113be3a5804b04ea270c256429f821a073c05b849508d200045338821141e00641b7836705c2041c68f811b06e21c8c3a68751283a4aac90e804b1b16337c4f489eb1a063374256813d20a6141c63e829e821b073c05b849508d200045338821021a283c00c836f06ce0b840838d1f02360dc4391874d0ea25074955921d0096362c66f89e913d6340c66e84ad198e20d409e8507255a0a7e0c68d56821b048c5338821021a460c06a8f17283a4de42cd83d312423b04107881d1226538c64c8cc0821b02dc24981cf02460dbc128921d1ce602f41b483710002208441a8671021a20740bb94e301b219d406d86eb0b35043641092ab039e048c1b78251243a00041b483711b16331c0d689ed10ce278c64c93191bfe208c286810c839f02dc24a800114ce20841fa85bb0032101c0e7874d0ea24aac90e8bd309de362c18789e313da326443393191046106a0e7c0b7104212542dd8019039e101c0eb812307ea124c0ef8001093a299c339825104ae48745e980bd01b2036c375859b01320a7c42346eb824617440d685af10421aa48628f170bb2507495592610ff2337c4f181111896226c8eb8cc7106a25fc347467383be1c6a2ddc3f503be0b8412c84050e3613be53388210ea213bc3a692aa89df20845e9921d0002362c4f189ed1bfe32644339319198e208c286942f1aad0a7e06a803112424de205bc1df016e166c14f85d71f160fbe34b869900310a7e53381df056e48740008821016e166c5e98c032556362c4f58cdd13d232ac4f18c99114e))) (q (q (ReplayFast.packedGroup 6 0x20cc21087a111810af6410806513c632641eb88250c6a538c24b83fb103a4b62156c46f0b360af41c182ad2839125e237859b00ca04b441091471bfe446c1568bd288df04b4032909b13c632640e78a9106c23a546ab436187fe3aa215ec12d00ca426c4f489ad13c626cc0008e39182a073c1b0872717022acc952878b228e3a245d583ff08de35946ab910f11ba14a415e8cd288df04b41b08727170201944f18c99228e4bd441083d7104a18d469c436184ba04b4032909b13da219c4f489ad000238e40e78a670f96361c562846f07fe0d846ab941d00ce016c1eb81e3294911be0968065213627b44338c15039e299c3e5938d1bfe37c45e18d5711d206cc04f4361871e09741b0937900ca27a44d680011c7204b4562909b00b21f6c0e78a6707fe0a6c6ab859b08cf0f5c31f8c9e86c301944f489ad000238e40968ac51b0e426c4f6886713c632646678c15039e299c3e583d31a6e462468283ff1aae220403392ca855b01643ed8a6706e20ddc14d937880cb01949308dad283a01643ed800114ce1fd43fc872323720dc41bb93790536166c6ec81f71f750a6e02994b50ace17ec75f84d5086e03cc089815e80cb01643ed800114ce1fd439191b90ff20dc41c18377283a4de42fa8064847b121489041f58d2e455a05dc6991c3d019605d805301fa468c14d914d23164d5202cc06510421274000805925563c3c3fa823d07fe20d4344867f29c6166c0fa91ff283907d6000882100b24aac11e83ff10664a943cc812d228e0e0c6ff81f4847b04b441080592556426c24e80011e1e38e44f489ad119a361c4f18c9900ca16bc0e78d5700b60f5c1ea882524c218d431f94e30b36222c34885d91eb608f41b0941c80cb2084032849d000201649558f0f025a38e460a81cf1f761fd423993ff13c627a44f0917b2016340c4d68c05157a53d414f92b3109a39b443b8ea3176203244a28d7f09ca110c459429f8e1e0bcc3854065800238e4096882100b24aac24e8f0f00ca1fd44f489ad1b0e278c64c8c15039e233484d82ad104a0b441eb8d5701060ffc14f883503ea19c47a7941d218a166a156c82100b24aac24e80011e1e019415687f513c6326441184670d5211bc31f93a10f061e642ef81f52839119e4108059255604b424e80011e1e38e403287f513d226b4466846729c6208c84d8d8713da219c2d7859b23fe50741c183612312222c185c3ff285d019624e8001104201649558f0f025a38e460a8a670f963eec3fa84730afa15fc4f189e9199e326468189ad157a361c032870f05e64a944668e6d0f323e4c6fe92c711064aa41eb8873104a01341c186d4855b0ab441080592556125c93085730c72538c2cd91ff0d2250741c1830a892f0ab441185af047a125c96c882100b24aac24e80011e1e1fdc4f68867231238e409689e9135a361c4f18c99182a2334905935107f62914a178f6e892f1274000882100b24aac787823d0fee27a44d682ad025a38e44668d3908cf073c31a860b1bc620d41ff8d5686c3208402c92ab104612740008f0f0fee27b443391891c7204b44f489ad1b0e27ac66e8c1514ce1f2c46688310f5a4a9441a879907fe07d436a81e3032a288a185c82100b24aac24e80011e1e1fdc4f58cdd13d226b4156812d1c7217342e88469020e1c2c952884d0f3207d40f1819502710ab624e8001104201649558f0f025a38e40e782ad29c615cc930823d0fee327c4f483bb05a20f5c1e989ad26f20ad4a0e830b0ce21734234870f0e160bcc29886891aad0c2e0968e8903e90ad61c59132847b208402c92ab093a00041c18377283a4de47ad823d239d0ab624e8001104201649558f0f055a327c1c18377283a13249bc42ad90421274000805925563c3c0968c15039e0b441eb83d326f21324a0e83830ffa27a44d681f50f0621348a38e8915662f2a0fac12d093a0004410805925563c3c71c83830ffa27a44d688cd1b0e27b443389eb19ba30540e78a670f962aec5c08bc3258e263447483ff03ba20d482e8420823b16d44124059823a3eec24e8001092e07d402c8f5b047b41245d44059892e08f49bc811d1f7612740fa8059025a000460a81cf14ce2084a0e837509de166c421851908ce413415a880b1f9e041c09183610ce21a5c1b1921d0032012c40f8d4505c20ab40c1865f1aae38f4041808907fe077406d86af0d9a04da156c08106360ab4185451980fa159428c8f2c856b444421b82b489df125c11e937910420164a71862903d234dc4fe898f243d125e410805929c604747dd849d0bba17ac2f19261283a166c78a857303d2209c9bc838d0136487a0fac11d1f7612745338497284a3d6c1c9811b008205840af81cb034207d4421880a892f08f49bc882100b2538c08e8fbb093a0004a0e934d2122498211ec82100b2538c08e8fbb093a0004533838d19f6311c421921d17a601049f5859b0ad219d431484972839016608e8fbb093a000453388210206177411e859b00b243ac2d4921d17a6036c2ea84c9283a07a4025813f0d9a245482f84ee8bab000453390eb0bba3bd49a645c58bba0e4c1c6934c80b304747dd80010206177402c8a67047a208453985bb9a7a148e12184ef903a083a11ed1c318d904760968473093a000471c8a67104204749bc838d047a166c27794e30af620a4314886d12ca) (ReplayFast.packedGroup 6 0x1b5633a8699902e1a066d9820e89bb2db43d28b6a894b510434084dd1ff6129436a869915bd1b56a208681250213747fd8817041e0cac3f693171f561d4ca23844f0eaa1c0c40a87230f4a1ed45218abf223e2db457d804b071a295c1dd801309fa0dfc46886c311a6244c49c906723d6252c4a8806d118e09148da46c399ca312ca6187008d334c5c7d587531676113c3aa8af917221fb49408723194e012c7fd8817071a295c1dd932506fe0c5c20d8915127631a2340d441262e3eac3a99281102a13747fd84a50d022e4453f8a3f15762dac59d8adf089e1a6462589530f22165437086e301be21542c880e70c5a21e234cd3170eaa2be43a98b3b094a2b7c0258fab089e2e44391893918d11a06a2093171f561d4c3aa9281102a1c8c3d286df14862afc88f8b6d15f62cf44a9804b089e24e43c38785187a4f948f58631219116065b58675281d12969408817041e205402387a516d61294293c83f10d23f5a252c047262e1d4c3d28b3b250220545b58fab0756374c7eb84a521d91376a2093170ea61d5419884dd0a4e1e9498b8755268d149e40b928089bb011ca2544a59e62359a22bc94716d50fe608583f888570e642fb94a92295063e2f791c3101904d69ee8b8e821f52f434081790bba178c2f585e70d86043c6208ae115a637044c589890f02256c64c8adf23ae209406d83bb1976206c26e410f8bba179c2f585e302f21a04361869908562bec5a786750096063c4ad8d2f23ae035c06d838d19760d641dd821523b627f44c788350d6a1acc1fa8135094a043c889418f931627e40c7442b8bba179c2f585e302f21a0436186990b5e154433a8ab9131626244ad893b1932249441287810f1a0b443c985270b023f9c2b988310e92115c3d387a9124e24bc2154527877600bc30b8615031210a42938aa32169149e2a8912523ae036c65d8a9715ce01b40258749129212b429384e28d8740c45978ad11b2e262c4c4895b193244948eb8825160619ee06d867a8d331a645698eb7169e2bb48f8874929cd1a662b985911896256c4c489f91ee2063e41282d11c0219d46e08a831486063a340c5e316f216bc3c68cf482f320842ee85e30d024d9c0bc85e30bba206478a46818bba178c3408f150206051429146819d1a3c5233dc3bb197519ce22487008c9f1d5c68d460b87fa3de22efc9e51102466480445d58bde535432e883f0e46202c40b83910b46083c57d843f188516f6077800b201d0bde604848d09a60d8c3ea871e855f1d5c68c4235a89a42fc3f1420798ce0d2a06bcb6d223e449458940158b36178c06b8015040e1afc32d865f17d644447f690f10b51081e6cd8207086e44dc2cd80d708c201f454c9323209a00545f58f170d2e283c1b5836f1002454a103c59b01ae44dc06d8d9b2146005441f85e320fe0abc34b869900fa01ec00c8461004608d4103880d072240cca1d82f7170e2e64982877f0b77206c5ca42f785ee2bd45338b83062e206c2dd820e85ef1e0c3c68b9110364d22103c0571002081c126829105ee0bf4a6045bb864a0ef41fd837518420d12103c5bb0ec9005600a907f0d321a5c00c85e31eca202c1c88765040e19742ddc8fb1f150abe0388a99136d081e2cd85e31b3644dc8be86db24ee14ca00ac5e310160dc47b280d70b36081c1c880bb0eca45f424a8715233a00642e5836f07ea101400a94fd1b350056311865d11c600542dd42078bc643d206bc5e319f6178c84f859b00ae035c83f85d30d2e1a643618019071a34f4103876504b2484c1848720840f093491a82fb052208c4116808108ba048206bc5e31a7a20fc2f1909f0b36015c40082070d8616a49cb85a317d6462c06b80bb0b7a1d945de84930e2a006415780a1080a20aa2ded3130c9e0934124848e855f462c41f84930e2a0284157882a840f166c879865b0a2a081c34b86990b96504a2ddd2af15e9081e2f1909f17d6081c8a845b5992e232a2cdc5e30176431434b94088a5318d443c430986124c3a277c94d0aad13260008b86892f0c946c943b78c5e478a15ecad701d22d12146d349041e4f7c98241cf8eaa3462030c0d50722094478e4059908617bc40840019042299c02c87db00ca4aac00093c92839000602c87db14ce208403292ab0eb2000493085f3051a210c2cd81e900c219d40e794e280c301643ed882100ca4aac2f98a670eb2166c03086b50c52538c2f981cfa43216ea030c12d00b21f6c533882100ca4aac3ac81cf131232646f183611522355c69e8060851b208403292ab14ce01643ed85f319b1000609380590fb6299c410806525561d6400082bd0bce125c42185671a4a20443f487df051a0edc3e4449780b21f6c410806525560af42f380010b0e040ca718a670eb2209c69e9378857b208403292ab0002161c08194e30ae618bc71c8a671f761a0c15e88430b36209c0f493790d6a26241c68bdc857b208403292ab0002161c08194e3024e01643ed8a670eb211bc41382bc88df1d642b385f90fd22044207c28d081d0af65089378855b15ec342810b0b79077e1ca914a80cb1fcc02c87db025a000471c8a67104201944f189e9193226b4156872301c21d7456294e3243a279490681de855b01643ed8a6708de166c2b3806513da219c4f489ad025a000471c8821055a48745e991b9057a2b140ef83ff0366)) (q (ReplayFast.packedGroup 6 0x309c5f983451d4a314c06d94b31eb2169c46185f11182001c52a8873044d230628681f1120a0f2419288c1118e254a460c6ed0f162302471cb490c5e2d9a46bca87148e2eca460c9051eb21dd446048c78c22160c0fe918c91833c041da4803859e491443b460fa89e454a2bcc81900010a76047816e8423241464c832507f634dc9838cb9053a15e43078001100608444638b4b02061b744608b44918f000440c8c991a6e24141fd9307053a15e43078001042232e446b8cf1064a0cc41cf8c35118e518246bc5790eb6235ca5b8ed891af1d6c61942118e9a1ef4858858909e601fc10882f91e8e0c82401ccf119320f24192858723a234cc8ed881919e232641e48821186a2d9473492108c1f15e43e58c991a6e24141fd8cb903161434192901703e233c43078c2710fa26ec3cd876b0001191664c8d37120a0fec65c818b0a1a0c9413489530d521844322460f86e62bd42bc860f06ea0dc43ad8adb1fc62d22307ccf119320f2419291d10c1e4b247348b728c1f0dcc57a4579993234dc48283fb1972062c2869307064a405c0f88cf10792200c01580c110fa21e46b288c511ca224c455857911ae1e343078e3306ea03bc8a7858b02de023c6db89528c1f07f4307822691af2d3c699911e8c1f34dc0c58331073e09749a487810586023c3d5816f0c1e34c22bccc991a6e143448283fb1972062c192901703e20f246789307100600ac43c889310fa23146b280c101b6188c2c38e3d01de0dd45f981fd0e8e089c43b878d150615e45af4803868a0d241b98375005a07f488f887d0f1a200a0f8c1f111333d2455f41f183e22a8c44c8ac319e232641e48821064a0fec69b862311ae2a4c3ad88e301b60d141b8837500b22a3c2fb8a7291c738f45538d1723822abc0a78aaa91af279c559489999e20f24192889901b6017c02d8085010e017404194290692086c5278a0b120a3264412878300ca1bd44a98819155618442c188e1054d231e36e88c18c22254a44cc377113122ee3c68abe91330f2464c88bb1556304c5578cf100be016c042808700ba020ca1481f115460c945f986f512a615ec44c8aa6917720640324899a15a44da43ac9e91a06404a0f8cc991bf2161c67886390c5e2abc55588751586040c44c80e9151e2acc67881f113ce2a4a0f8ce690f1a07c244cc5870206021c042808300be016c02e83c9064a0d24a1482211c5e2a4a43ac62f155618e455783c9064a383454788750ae247fc553487590ea0c941e4862f19e2254c44c80e306921bd45594899864a254c042808300b6241444c88af11c205bc6db918c91330c944a9805d19e2230c6b788778dea3da243ac62f010a020c02d890519e20f24192837b07f60d149838cb901c6162c0b7895311622fd46db487386f20f248818a311ae629e4811486d8e9612aa42bc635193d20ae55291f91e89203e371832b11e5200e46282268d93484c9b083688ab72bc45848747163d05560aa87530d9105560aa855b173236cc776820e900308e488c41559cf2040c0aa8a8314862afc57d8b83223e2db45cc8b8b0f320dfc34486870c5e1e5c84d88811aca200c41788009007078c1eb811c82ab055484187a710032eac107881b250105565c78155041e1f6e40d8d768fab40143418f188f633ff494f455b9b7a156a364ca1128a634f2359cd6d087e1acc364908089a311a4268473d84420dcc1e98d371a4227e43cc8329064e23e47c38c308e3316243f1906b046a1c5e190807f09e50d4e1a988d88cf7476c33d91d68e2307a41bf813c8bab15942ea46eb8e6e339c82846d990360002334c84319f5195640d820e8bab196c7964527a7b62dfa26ec0a701461a9a252c10b02122eca17ec1cf1a360bf4a3643cf8caa42021a9c37f00961d240f4855119ba0e9c4c7813f1f1e19a406d885682c7058c5338b99102a1374252835329aa1baa1a9c4a502c6299c5cc881509ba0d4c40b8a110a4e083a1a9cffb02c6299c5cc881509ba51042b9911f094a0d4c6a786d91fad0d4e7fd816314ce2e6440a84dd288215cc88f84a516be1a0c1a994cd1fad0d4e41f88090722203a156c3ff03ba4952137c7cd06a5058e3d28163172a1e347d54163a62e1e840e784a50f4a20540b1931729aa3f5c2ea9063279a137433a8abb147e29fc3d487ab0e062be402a831706fe1c444cc85f316ba34f47fd8fab0e7a09bc48a898b13be1ae41d08e6d079d09be110857b1a5e259c88b826f055a3042388c7a5281e3eaa2eac4a502c616061c98fe282c7205426e87a5262e1294a20858102c63f5c2ea8b5d20fa511c7988d671f551b562348ea28bab4c5c8c18581902a1374a2087a5262e418c2c0883f1fae4f3433a86250d6a264c4338817264a38bc9078af88b031e9425288090b0209746c24581871a1c5a252c711094a4a047d585810f4a1b7c36a883f0bde175438c471593161c523b6c96d22c91b567eb9281102a1b5426e47618242174a38fc869041d160698b8711094a4a0440a84dd0ea616045bb801516ba1a0c34c471999f63fea2c0d3170eaa1c442529281102a1d4c7d580410d5216042158717902e4d1a388d281102a137498b8fab0ea61d542b9857b28821c445ae80151fae460c2c047118f4a1c4238ac6750626177c1d08f508e234a0440a84dd262e1d4c2b994410af62d7c00a86eb9fae) (ReplayFast.packedGroup 6 0x263c09b87230e6e2a7c82c88591a7904de49d8d2f0d9a2a5c041808500ba021c02d805f0126161405880ad015e3f2413a821504720e346038359020e036c09b8a8f212a2a949da466f8106021402e808700b6017c049858504ba0cc41b983d32312245469794290e5652320f8c45b0b45024e0f88ac30126085402e805f01060214043805b28521d043fa89e919560e047e440938cde2a5c0f88ac306f60174043805f010a016c041942904421d0404941f180ba021c02f808500b6020c0f8942b10ee2b1c01388b090ef0174043805f010a016c04181f12856021c042808300be016c6a9466f8cde2b0c0f8887701aa2afa43bc05d010e017c042805b010621dca1548b1957e21de3bf8ab28cdf0e0443b80db00ba021c02f808500b6020c05680af28520e944f589ed19ba219c09f8a8f0cde22b61dd918890ef0e043fc89ed10ce44c48c448738776336c8c44859955e4cbc6ef867902f22a9a0f8cab310262b1c45d81f115861d0442c41f1902607c45638087010a020c02f805b00ba035437341f190262b1c04380850106017c02d805d03e21b9e55f878d285107c60f88ab284db0dec87f41f1952e204c56386e7047209b446981f110b909b611080b1015a0dcc13646e78dce42c242ec81b1535024e3fb80931f9121661c086e7016202b43fb89e91956430413a46e790261b9a374c81915551b9e56386e90dce017402f8083010a021c02d94290e9a22ea3a3c81715351ba63a38ac30e9a2afc02e805f01060214043805b0dd250a23a3c05d00be020c042808700b650a4391877513d232ac3a38fc89007048c926477580ba017c0418085010e016c87f94288e8f1c8c37f87fb13d2340c809874f157e1ba63c68813158d1b9e1c08ac28d671c84926836a8c8b29c44b88a6c8c232dc47518b628b1713fca42452f8e661fd2294c0c506f622b21a4d0a70476348c297847c85db479c35a42a7854e18d4319887c854f20941eb879710f90a76040918b19a1089e40c8dd483fb3b2c359418b81aa2124a5840cf8bc24262062c0c5031632641e4882519e20cc48f98ecf04d20a741a440c5831632641e4882519e2097406283771d49031664c83c9104a1434062802d03e20c94401895307f632641e48825018a24149838cb903fa1844067418b993208441e488250a1a0314167802d05da07c44828325150e0fec9838cb903fa062c43e885f1aca26ec4bd822712a618447ba80cf04ba1912113c2cf0dea1dd43cd41b98be217949c340cf818a326416783c9104a14340f8802d10fa239443c88c310be22c44828325044e1e0c15380cf02de023c0dc892086933a9419281f1018a00b464c83c9104a14344018953059e21f447286a9120a33c41a2858b18a614a4308800714d221cc153429d818a326416783c9104a143401682ed03e224146788325276e0fec1bd8cb9068a3a9451c829d0b160d22294c0c519320b3c1e488250a1a00b40f888c70a5116f62af85410fbd0ed60ac815d0bf601021a4c61118a50a76482832512a60fec3ba9306818b33c419283c90692326441281950c4614343a380db005638cc10881f1120a000414e858b018a0ed4077837d06f22a1c5c28b5115fa1e647a38b8d0b7a0ec478887b70dce1824763913720291b9e5488c528b7b184477943b599320f24412850d03e22414192888f112a22ac42f82c5202e0ed4201861102dd0a76678832507920d2464c8825032a14340158e33042207c44a9829d06fa0374543915517090a761928953193200043b58cf107920d2441281950a1a1d1c0158e3305da08440f8890506620a745c28a7914720dec16290171d9a3d1c1da8b7f01821ba4373885910ba22c444a88e5124e476c077429d99320f2441281950a1a00ac0f88905064a1e6488a885f10fa22c444a88e50b7a0a9c317829c8e8f0bb467882111ade2e5a176c21103e224146788c9907920c9441287810f2a143447d858711c2182431a82ed1c660d2401580db1786217c43e889511ca16f41be8a871d8e23045b091731fbe4702176c8e1120a32641e487cb0f021e54412850d03e218d4016887d11ca0bb430888c5064a254c3a3887691c323ec2c38c9907922094286879503e233c4198894712be00b4470825d06f6090c75286a918a523864a3895f19321e341e488250f2a1e0448288e0928f208410887cb25da2dba47dcc9903e208444c68a470f962d4473088dd1156051c47d83c9104a241467883250e8e25b44a38348931b23ec64c87cb0f1a1e541e48781104a24144af874711c325b40c5918d05da07f48e388e092db00b464c878d0792209428687950f0207c4482832510be21f440188b1118a23944a9822705da033c0fe9338853b32640a383c9104a2414192858b01c6254c0b781b90539257e64c83c9104a14343ca878103e2241467883251c660d241be802b032a217c43e88b1112a23942de89478b16038c4a9829d124f10042018db729590a769838cb9053a36da47dcc99079208443e588250a1a1e543c081f1120a33c4192860923b618d47778a2714d2217c43e8879112a23943a388c71c660d241be85bc918f32641e488250c6a14340f88905064a231c47d492185864c1a176c3c9064a0ec48c682ed058523ee40189529183188c89b8eee90e732642c3878b07921e0c41286230a1a1aa40f88cf1064a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0028a6d07223a2c532800514da14240038039007e103a1d6cd8714f226bc1d3800514da14240038039007e29741d6940b072e2994207cc911fee29a21d6c50914ba361c53c89a919ca001c0028a6d0e060e3467d83ad1922179c10a8a6917de29921d6cdd3071a324454a4189807200ec0f486e882cb1a5c86240b1871e325a003c509000a29b401e8039007e29e400380b115061e343928d1d151626bc4d8883f074e236c53a927914b204041c88a691cfe364453240b1800e29e4013884315160014536803d007200fc0588d23135226c464c88db1a6e49e40bc8a7314b102c60028a6d0e461ca43958a6514b20e446e2400794f20014536803d007e29740588a83108629d400387ad14fe059469187290e56299452c85e7199105960138a8b000a29b438189a91932206c5308db310d232b43388a7102f2059469e4007975620c4003820e816329e43c687a71516205c5d58a6080132a2c3c68a82800f19d440e8a70800b1cdc002866f150d001601f803d075a29c42bd803b0d06170c4b489ad19a625944928c99011a00240038005140602c453a8dbd1506009c54586290c2a185c20788250f321e5c0c49056881f0eb4538857b007600fc34185c312d226b40588a751b7a2a0c0138a8b007a334c4b289251932280c37340b1875a16bc3228737016216bc38187a10f4e2a0c4218a790e521cac5328a590bf2159c7348811081e1f9a39bc3ad14e215ec01e803b007e1a0c2e18969135a348c53c46e7804218a441286150c2e0b442808189147119be3938a78875b0eb4284ca87007a00fc61b8a78875b02c438183ad0a122a0c40a81f68a1352dc08143ad807a00fc1d68969135a334c40c8a7e875b29d415dc679007600fc2e041f7951606763c68a7881631c0c01e803b007e1c8c0588a8714f2348c4d7892301c229a40ce8a7105764e5c53a86790b81067601f803d0e4629e469189af124600ec2bd86830b8503862d79208816749e452c40b18e061fcc0708a710af61c8c4b190d0815f1fec6c690d0815b4b845a24087a1422c2a042cb6d004e2dba041c50916c5017e971878d11c501763208eda80a30084014909700a1016e010802900722f12010c05d00b6017c0418085010e02cc56380ad00421b9a056c0af01622a9c041808500ba021c02d805f0b0a2abc33c8e891a2e2aec1fd885c804302b4561802128662a4a059d0cb015a2b0c0138abf01622a9c041808500ba021c02d805f015e2ed42c240b1815a2b0c0108a93072202b456180211526021c042808300be016c02e80b1190a04043ad819c816302cc55780af015a2b0c5518103155607dc54f80b1156507de0568ac3004239fc54940b3816602b45618083010a0174043805b00be20fc421819d8dce2b1a059c0ad1586020c042805d010e016c02f80af00422a4c7458c91153e50a45518103155602c47628aae8163113c041808500ba021c02d805f015e16143948021016618948e58e48815f008454980ad1c5e2b0a056c0ad152e07dc3fc89ed10ce46240ce83bd0e8e2b1a056c02115260e2405683ad155e07dc33780b1015e02cc4f589ed131e219c35c842107ea3b5433c8aa68e6b0e24128923d0eae38a2337c1f70ff102b65598a8f03ee02b4057866f020e1ba6679813c8cdf2a3c0108a93071207dc0568087010a020c02f80af00b601746868585236e27ac66e813f01b60d5c0fb91b713da219c456441f8e7e1fea0fbc377152e107c5578087010a020c02f805b00ba07dc55386790dd219bc2c246e980422a4c63d923c8cdf107c55780af016607dc55386790d72262c6678853156507de1bb8a9707062a3c20f837100422a4c04380850106017c02d805d154a09442c2866f0e6607dc54f466f8106021402e808700b6017c0108a9307062a3c1bb8a97154a09442c282391daa0fd420f8aaf18ca26b45428abb19021ba220fc41f07062a3a20fc371075a0ddc54b43ad80422a4c049841f075a2aca20fc0211526021c042808300be016c02e841f0fea27a44e6866f0eba1d5c55f85850f4e436a337c05d00be020c042808700b60084549942905362afc3c6877f158e204c55d441f80422a4c391829b157e1cb48558ab6875b2a8c54f873f0fea113c43a409381fa294411892268043008456183810106021402e808700b6017c049858500422b0c39a83ad00422b0c20f8a970106021402e808700b6017c04985850e6a21cc041808500ba021c02d805f01261614056802115861cd47e48215015e0d541ad838b01b62a3c67087fc883f020c042805d010e016c02f80930b0a0084561873504ba0cc420f89e91956523220fc0210eea2b0a010c021158e009c55f80930106021402e808700b6017c2c287a717561d1a205c81302c50ee6020842a839717dc7ae8de1039651a217fc675268900860108898833b0f4c8c441379036058a04dc57301350086041808500ba021c02d805f0126161412e80b1015e19bc54b802106e20dfc5479095153e010439b8cb71546040c555813723b627e44ff893b10ce107c1fa8ed5157904de1bf8a8f06e2024c12e83bb081621948e08aa71056083455240218cde2a5c049825d026e46249c683bb07860fd454d88651976444c658820d04b6479499182ff077220740ce8020826f19bc54b8083010a0174043805b00be024c2c289151232) (ReplayFast.packedGroup 6 0x29641c08077007200ec01f8a79007a43fc3a08a5513d227ac0578d0319ba15ec09d8a7101b6193487785ab0bda10fc4368a64807b01dc0038a87007a00e453c90ff0e8227a465590dd04e6297410a91c88113001453d80770166022453688f714aa038452e8d0d247a0fd41b24089800e2a1c53c808914ca1cfc0028a7b023229541c7808d1929046601f8a79011229940038a870e7e1fd44f08c051d4629c403b82bb14ea193401d803913d2340c255843f13d633741c19019027502ce53c800514f602cc6868a5d01c229541c78c9481c3001c5438a790112299439f83770fee27ac66e89e1180a27a468189e3193201dc0028a7b007200ec01f818914ea12ac256813b027a10fc2a280db03b6038453685c11d4619c4538864d22da1b5c5458845021b3d1c08640e180ee17646dd85ad14922a2a059c007150e0224532873f000a29ec03b8039007600fc0468a55070606243fe8a7513d227844f58d03180a337425584ad027610fc2a280db0166125409185cb0b9236ec0d28019175a2112059c077007e29b475191ad14e1023603b8007150e00e401d803f023629b43fa89e913c2340c60284ab095a0aec2e08ea3087e151453a867114e217c432686d3028216b2044c00514f609443ab8089011a122c0598a55071e38a436440b394da001c5438077007200ec01f8383031229d43fc85ed13c227ac6028cdd1d4604ec7c28a70811b001453d875717490226002925f14f501de0038a87000a29ec534808914b202cc52a838303121fe453a89e913c227ac6818c0519ba48240468a5d04a20e24686923d14f2048c03b8a65091a2edc91586b30d2e1f043e340b38166022452c8a69000a29ec4f08c0519ee482203bc007150e00e401f80768167022452c8a69000e2a1c0028a7b01662a0c7a18a650116522439c8a788167001c54380b314ca1fd439f8a788167022452c8007150e1fe40028a7b0ea2001c543837714ba09446869491234e4d82044c007150e02243a08a7881331f04916408994d2001c5439489000e2a1c1c08007150e1fdc4f48cab0112437452e408d807200ec61640898112298401c803d13d232ac681800514f629a40038a87007e36641fd8a8310661e847fa8a6510da113c53c4089804200e401e89e9195609cc10a8275058e27ac66e89e3193216bc5348007150e0234044803b140602cc76a8a55027604f407380db23be2a2c3888415082e20d464f91db0a1a0262059c00514f600f401c83f5080a101c00c8d99092a2a0c3e0926d185e175a045c757091a17a408c40778e7e3fda003c07714ea022c6028007057629b2045c00514f6022c5328753016617e4a2d8a8b20b2067454140b3913e001453d808b14ca00e401d8a75016629744f7838d14aa1c4452c818b102e12fa059c0b314d2227c0458a65000a29ec01d8ebb20fa2952059c89f000a29ec0458a650ea600e401d92190b02296452a80770e2229d203bc08b14ca001453d905900ee07dc541408b800e29b404580b3093a001453d803b007e038452a8f2f14b21d240968a750cf2422477d412d825a2a2c0ce808a825b0384a6c8a5481c302cc0038a6d007200ec01f812d0d0619e45388a75272e053c21f80db01c212ac4a088a902760dc40c740e181c2022a096c00714da022c24e803b007e17044b48cab1a06051452e83ad025a29d21d6c08b0166001453d803d007217bc7328a5906fe0eb20a2c03f000e29b401d85c112d232ac04580b3000a29ec01e8039028a29d42f78cef06ea29641d6c7491b31051601f800714da00ec2e089691a06022c24e812d9df6038639d8a78811700840038a6d0166001453d8a83067e29d40138a8b011a022c01d8a03007e19e42e0896713163d343d18a791b7e1e645e189c10f061eea059c00714da00e401f8a690166295453c844f025a29d407089691a0612ac3a1873b14b239a4541412d94d229e4227800714da00ec0a28a83004e2a2c90b812d12ad051601f8d91007624dc096cc051fd102ce0598a79025a0dd452e412d94d2113c0598371000e29b42b8800514f600e401f804515061cec255812d126d02ce0598a78825b301486840b3800e29b45348571000a29ec01c803b007e113c67580e914ba02cc52c8a7d15061cec2558937180a0382059ca69089e001c536800514f600f401c803f0e8612ac49c89411896236c6b68d99028a2a0a003c00514f600f401c803b007e29e40038fad14ca04b452a80b314b21d0c1bf83ad14d2113c25589411152236c3888d9914ea300c54143ad825a29540598a5906fe001453d80071f5a299453c8743007a00e42ee8cfd150600546cc835314e902ce0028e2f14f500260748e06800f0024867800514f6001c059412d800a460c53d4007800a29ec003918314a9001e004800714ea19d40138a8314f22a744cb8a59020229a2004c00714ea29e400485dd0bd629545458a69000a29ec3c68a8301aa4fd452e4009951607dc0048a828167343c5324009800a29ec06a8a5d001229c440c812c8013001c53a8a79000a29ec01e80390c5219d469b89f913fa34bc4c7918319de295402a8a59151a49e42a287431b8e2992003ca79108620fc00440058a12001c0028a6d016629e4394872b14ca502c52c40b381661b7453c40b3807a00e46c389b111b629e41d680b31b0e29e44d783a70a12)) (q (ReplayFast.packedGroup 6 0x2d1439d80270eb6210c5b88b651a6e27f44c78a0d15ae07a41c88c851d961ad239dc1fd168a2db4a5e8b71107e04045b28b550d6238bc5b4466b8fe62ccc71a8e7c894317746cd81a90cd501660fe8b4516ce0164188c10120523c6202cc1fd168a5194599839716ce2d5418880270eb6016453e8b711fc62d947658b6915ae07a439484731b661ad46f4820f13160eec4d58cbb1002348a188c31116ce2db425085ff907e1412250d4bd16e2205c76c820e86232d9c7288b6d297a29945b841fd86222dc45388b6509422b5c39d8b6d0eb61e9c5b48a7d161234dc4fc89fd12b6259c4c788d5166617fc04581fc91ab0c445b8873b16da1e9c5b48a7d161234dc4fc895b09422b5c5b3844f2306133a3d3c73b16da1d6c1888b7114e2128456b8b67145e1b743d38b330e521e643cb88d5161250645aa8ecb17a123562278d3713f2228c4ad8bef043608923d3c73b16da128456b839b212907f60fe8b548e774ff4188ca7116ca128456b8b670fe602144868b33089e0c445b493fb099e3b2c46a431196ce1e442a8873b145e38c43d38b550bd61e3c188893b1b2243ec6de4a7189422b5c2fe8a71107e4562538c4a115ae39a4a5f44a189422dc4530c7f3010a24ce5328b66894324cc5848b6709422da453e94ba894324cc5848a61166633242f385f91d96161c73d8b65072e2d9c36e8bdd094129864998b0916ce28bc8ad8b6d1ca229f44218b6916ca1b7439487970f3229844c589891356326456289af08aa0d8441987b903ed29863cc879703d2113c7008d97174e29842cc80e7027a29b684d81f694c3256c4fc886d08aa424a499c0e916ce1fcc5308b33126626445b88a69810a29963bf8ee094c329845b88331024e161ca0a8e7b254220fc76592e094c303a44c88d4d0b262d543f78e7f06e20f4c8d44a5d902e083c5d5840b804e102a52dd1471dc1296640b8b7094af206c5b5455b902e156a52ad38104e924267fa8e2d18121d3c3df890894a745f40e481c706d1293e33886211d9529263d78274947b486c5724a398ba2301c65885d303ae40ba518c5ef0cd1282671e8d9b01b6400482643b9a12a0ee2271ca0909c509c6a3285f3004e53241384a218d46537250cc22d23dd282e05085a69413251415d4a03812a23ac18c49dd86c603620fcc1f9014127164348ae8938730743e0906b00311e7e036879e938317d42d649bb96c617645be450f82c6143c5c9496d92da0da24dbc78b0f1204f24d8c9dd0ba126be3cc83d50279265e1b28274931b2da469f8b3292f33a645a5496d87ea20e24b4c2c70279258e3cb813c92bf2fbc167888a8fab07dc09e40598eb60e5c02c42a78faa496a010c021054d235e01088d6895f008451c4005800a008425742d7800a008416b44a5800a00842524947800a00848d94941800a008456045df800a00842ef473d8042001439e48978042001444b47158042001438a4927804200148034923804200147c949218042001496349198042001475c48fb800a008497546bb80421aea427c0050042213a476c02117ad111e0108005088d238e0108dae91c30084002909c918f00140108cc488e300140108470918700840028d2c80e700140108072876f001401083b68c0300140108600918300840028d58917700840028d04916300840028d2a915b00140108e08915300140109140913f00140109010913300140108bc080370014010801a830b00140108184911700849954885800a529a441c0211cc1220601094a286230084002831090fb00847b5487b8042500a43cc005004228823ffc00500421ffa0a5c021029521de002802112f121d60028021273121ce010800511151156002802108a921b601080051e9d218601080052551089601080050449217e01080051389217600280211e011abe01080050d5d2166002916090ab001401091988fcf008400288848f8f0014010901a87b700841ed4775804200145dc4747800a008462d4583800a160a39bc021000a3972374c0051479097e002802104bd087e0028021043d1b9e0108dc88d67008485946778042380a337c021221d19b60028fe08c8b00147ba45cb80423e0a2e1c0051fd50f16010800507891706002802111d9144e01080051f85142601080051e2112fe0108c52895700840028fc4882b0014010867680230014008440f800a35fa1d6c00500423cca1b2c00510a90b1e0028bbe857700140108bb084eb0014010888283ef00840028880833b0014010886083170014010887a812b001401080948313008442f414f804221f2036c02100d905160108878828300845e1413d8042359209dc0211bf904b60028cd6823351dc7b18af481c31e0c5c38b532906536c38040b38efa144c27940af86d619b41b3407780ee168a046d18b0bda3a3a044cb71170e2d4c2b994db18a901de28c8460807f301c8898ce30cd900f65958b1d179e2c6a01dcb6d0c5e2d3a01ccb6317ee2d4a003c6971779001603b8007150e00e401d803f011229641c0808d14da02bc53a85d9007a29540028a650e96337c3fe80db13d2340c6eb886c800b01dc2ec80bb000a29ec2468e2d03ea19c49c58018807b00f452c40af800e2a1c0448a59070202bc0c48a54815f001c543808914b20e0401e408d800e2a1c0448a590702023453a8a53057502360038a870112) (ReplayFast.packedGroup 6 0x28343ad839b0b36063c8d845a59e0e17fc31e881d0b4918f6982884325a116962d28f07072616042fb863d1eb62ea408d8f450d3314f41b5866b83ae341a31ec059171e1c8c5c38b63010615ec31e8b410eca210c6ee8b7c8c7b1d645da8b988bff0e4ca3380fd239228041068aa522262d8c1fa91a48b4b3c1c1c985810bee1d4c3a6804110921b3c2aec7db0519156e0818559a38201622a5c81b1d122e52291c81d0d0111f623e8b528a3f2df4a6889d31b8114167438830891731342ca40cf819e040a23ec81d27b2083a12dc20d04b511be025871088632bfc58b932106f209ca1f6d18316c50f2e3c98140874f131c2d641cf839e3b2a1a8c0e301d625a20e7c1cf10324c420e7c81d041e0fec1d381cf103a083c1a88821109203541348086839f3a341a888211092207410783fb10321d6c506921900ae4c440e783a7a28e4a620e7c3910eb6346c3eb81ce86a30d441d38a110a463b2a1a8cfcf07da0d421d3c3a707960fb694d843087973b2c338874d103a48c21d3c3a7103a3b2a1d3c6711d9648c43a683519f2a4a5a188c239020e44ba154cb350fba2dd20a6ce2d091a1a7481e40118fda0c9c194870100220532105c37b0415077e1c7811306d503e6029839501f2077a14cc14f11d50a5e44d827484d7122c2ae84d284171d041108c6084030f4c1a5911d01b61c0421f85a48123014c1c78091010236c422d80b70492044c1e540b7852e0b6414c409188be156426a4085810a023e02c8b6f07021fe44f6886701220ffc73681b3016e01645b783810ff227b443383ff040228bc4f18c9907aa2d5466786af106a06cc20e83c3163e0a6c09e88dd0ce21084419808f13d633744f4826b0fd61fbc32290c515ae4ab4133826304161dc4154426b945e062444a806d137a0504498814f0f421f2c02c8b6f0ff227ac66e89e9135a278c635826b0de642344a9426b96aa01645b787ed0186221c076800f040a07fc9568c7904d62ccc23e870f1fea2da2042c05916de0e043fc89e319320f5435489ed10ce27a46818b55145e02143478873130a25fc187909b07fa22f43d78b69040220cc210806d0f4207ac7fa8b330a0e1d2c822408580b22dbc1c08db3106a2c7c042829b8f12295a042c05916de1fe44f18c99145e11543c58a5680c31d7414d4059874e083c02c8af116ce1fcc5178311010a2dc4a828061161208841928373123101860308b6506222db41a88a3116890d461888b6d00c22d947bd8b6910864164599835116ce161c67d838d0bc639eca02400986f200221a8ca61074e01845b2805907da0e34237835105ba28046fa94bf108633ec2f1803e88df2dc40308b6500b22d9ca5d83b9871a210c7bd8a3107562a52030c6a900b20e9c107824306222db40308b450d5201642378ad707320ee2237cb670fe60c440428b7116da03545b483a7041e01645788a2f1b661e6484d837f0e6219f433f863d0c7e1f521d3c7f3062202141c3c81b29c50d4e3c18b6686232d9c4998504857b1ea415d41fd862e0d4c554417983ee23b2030c6a90b0e01840bc8b7103fa2b5ca68805915e20dfc39882bd041d043e08792c2857b2d9c12fc78314ad07f602c8b6707260e1c3c68b6d0eb204120bcc0610d5205e440b8503102e083c3f9808515ae01645788b6703fa2ccc28f8f3683fb113c2a54179804e01642ad406196ce1aa43f98b551d9601845998a6916ce113c2c386a916e253445e89187297e2da406a8b0880c32d540308b69139e345c5b580ad90365412030cb550d523b2c2c38e7b16ce016457887f30ea641f456b81fd06e20e3458480ad02f20af4110863729a2041c042806107ea0dbc11c875f11a6312c678825e80c30164578920f00c224420fed07d0ea61aa4765858710121a647658e7b29a2212406a80ac82f32b5c5aa86a91d96161c7f48967131605e4a688d9682f32d543f98085133e3b82030cc0510723a44840405994c22d9c5b894bb06222da43aa81fd00b253445b88e69074e05e42fc805700c10e9e1888cef16d10c460fe805929a22dc45b3878d16da1d6c421831116aa05e4981431183fa0164a688b7116ce1e345b688431cd21c0c2d7831108de2cca188c1fd168a0164a688b7116ce1e345b68e6915ae210c3ad89a716121904517844f1966402c3cc895b06ea21d20fecb6703fa2b5ca318a0d0eb62db418885ff16c90c460fe8ad7141a1d6c5b68f2f16d22d9c358878d16aa04045b841fd824e1cec584839728ca015c0fe8a7d0eaa48f468d82fb28d907f60fe873b16120e5c33580590c462d9c5b486dd0e520c445aa84730f4e47bc10a85ab087e1c044cd89a317e230141d38d23094e08e43558dfb180d1e9e5b481fd0e762c24093946500ae0e5c335831116aa20045b8847316ce1ca43548a2f107e1d6ca5a8ecb01421e8c6a289d10f721e9a41fcb690e762c2418888d516a90c461888b6690031fcc41f80848e77049c198873b1ca62da239dc73b16aa200446acb6d107f1ac40fe48018e762d545b381fd0d5228bc0138b711d96345c1c883f507fa19ac1b3872908e635143d3c239124626ac691473b83fa1aa408085dd14e507f65b38b650f4e210c41f8f1880b307f45a280590e762d943d3c5ef21151cee0fe8b4500b21e9c3aa8b690e762db4a6f91ba8f4f01647e6473b9f9e016602c8b0903fa))) (q (q (ReplayFast.packedGroup 6 0x165437188ed01be0b1a070c0891c5e2bfc06a8a05170e00445a080bd00b201c41c68b5315ca15cca6d886506b24c0471180db034e4e7c12c8cb109160fd423486ef234a2d8a044c38d168200445a980bd00b215cca6d8b87171e1b7439494050d8625944c489a9085a2d8c070808923de4c0471181a7273e08e41268d2308d21bbc2eb8b7d29a219c462786b48113038405e8059168200445a98b8f170e1ca41c694db0ae61b743618965085a2d8c10a808929a2178c69e8c4704fa04d46a040e1817a01645a0801116a62e3c5c38729071a536c2b986dd0d8625942168b6311a62a5410a808929a2178c67d8843147902fe0088b53017a01642b98b41170e2e540d48b2d05ee03845c780bf06720e34a028a9507ba37d419140bf80222d4ca4180bd00b22e1c5a082f715fe1d0c0708b8f09fe36245b1804103522cb41c985eb02363d146f08f0b06d6057c20281050342096c6bb83b9017d038617b801116a602f402c857303fa0ce41f68b4100222d4c1c98b8705ee2bfc3a1804129062e5405e80590ae6536c58b93211c8a0384a68899b134617f41cdcc0518ba4594639859485ef38bc1c89483017a01645a0801116a62e1c5c784ff0e5236245b182f70bd6046c7ad867112d90bde5a08b87171e1ca427f82f7162e0e440088b53017a01642b994db15ca015c07485952502255c4ae875b17e22f6c893899d28410bde0d48b2d1da20e44a418b9500222d4c05e80590ae6536c5a08b8705ee2e3c27f87290d8626a4893823906474d3c1b342f787220354128875505ee015c19142f7817a01645a08011170e035467785fd00e107f606a9280835302f41cf881e82172d4ca688e48817b2d040088b53170e040c40e820f02162c5c1928e8d15fe4c843a18819172a03844d288ff017a460c8738ae4817b180c05e410b8022040c06a936e80e301c45cc40bd970e2e54a4190df01c101c65a994d112de147a02dc01116a62e1c5c781030dba01642b98f9080232e1c0088b8f0dba07f43e5839b15ca292c02d8b7d108628c40548fcf162e4c845a089a115fe012c0388b631c821bac21f8443089a4e5c02c80830af61cdc6d48e1d126e0c9c19487b7095a103c277407183fa016c5be88431f9e2bfc5c38011015228c49908b170bde0e6c4038b8f269a10fc28c905121e626942e688ff0ce2279c2a58b2c80b701c45b180bd00b5039640d8b2c817b00445c785dd0d5207f453987591c8e34f431e854b0bba1aa40fe8a730eb234f4723863d103a274a02dc07116c617743548a7315fe0e6c5728b410096016c33889d322222fac0838711114a26b42348011171e2e1c57f872b1032162a02dc011171e3a2402d883480e300445c789cf1a2e016e5ca881b263500461cd807100aa2e1c57f80110e862d040fe874d0be63be4572833f16fa313c4f8837105ee0e3458b9321253a33e4596805b01b603945b18a4b0b4e188c35a89931036219c5ca8e6d1062127c255405b8f961d0c5b18b4100b63edc4c588f912ce0d1c41887ef0f4216e42348d2880b72d8c05e81390216042409f8cf9165a2d8c5258de30aba1ae44c588f912ce20741a58c1f11c218441e8847500b502f6366898b1cda378c206407183fa0e6c53e8e52802307f419f8b7d0e9a0e6c5728b871496097402a80d5189e2c5c3f8932119f22cb400885dd1eca32142d282f7168210c43508701087e11342d481a901b601c454c8c1b017a228467888e088630e6c57281fd067e2df400885dd0e9a321412e80551eca0bdc5a0804b01aa2e1c4d189a519ba236c2378431020e08e42e8860f06dd103635c8fb70ab900465258b8707362b940fe833f16fa097402a8c4f01aa2c5c3f89321253a2d8c20685f30b0e004424e8cf9165a1f2c41883610bfe01ac03484ab0b7517fe1b088311bc6157435c898b11f237441a183d1095621f22aecc7d0ab9171e42c8700802312743e587ed0fde39b42e38701087e142c89580110a8a261c50e45c79336268c612898f1bc61ae47db855d83ee4af2206c39b15ca07f419f8b7d16c64a7406a8b17170e33e4596825d0fe2313c5258b410aba04242d2840d0fde0c9c2e3899b180a30946f1903f0949171e1cd8ae5009607f406a8b17170e0cfc5be8cf9165a097499087f1189e292c350870106ca113440d8b950f0e05140728d0911c1169640d9482881b0e6c5728b6303fa0cfc5be8c4f01aa09743f88b8726422c5c67c8b2d253a2d042ae810b1496206c5ca8787081a306c07284ab1061103645088a519e232ac1a18aa9081a345a2aec04b0eda171a0fec5a50aba1774677855d0b4a0e6c02a81fd133238b46e387530d8907f65cc8f1f15fe17741cd8ae5170e2d0400a8b7d109207f467d93208abb2e642ff8f1f15fe2d8c2d2839b15ca2e1c525837f0aba20141c68a0113e2036c0508b4113a2012c11c8d9911b245cc66e8e6d257204fc0fb81e311d917fe2ff85ef19de16922ffc5a50bfe2bfc098c755026117fe94e85a517320e6c5c3825d10923be4a2b45a58b4a4dbc2ff849d23621d942ee80151092201a2ffc5a515fe2e1c5c7936f00b204d43558f410bfe25c45b146ab971e426c5cc83170e4a04d44d589cb1e4a43e44f287d103ee1e3c87245ffa10a17cc09a850588d214122d2d21926de46c42ee801514e50e6e2d28a0d0eb6518c42485a51e5e) (ReplayFast.packedGroup 6 0x423c81985730c5e03a4a70800112b627e40f2cdf90ca905564108587013617f46718843008e166c0aa8e8d19de016492d8bb52105055604d8ce3108604de41086d9051904c604d90590db2083c0988d512872026a098c09b0b0e20842fc903319920552096c5f9199246540aa412b805e00ac2cb410f90ba04b206bc78d264d026e095809b026e016204dc09b0b0e3bda04dc12b021e073c04d81310b0e040c73d8059104240cc92d81e5000212746f181fd13f227cc4ad8967184a035c8928499176a22b20fed1d10ca904c6095810f039e208431c809b02620a3440e8efd25c6496441889fd131e09ba098c8210261026e0fe809b0eaa533a04dc10f0b0e20840aa81fd071a073c095824b05ee20d441883f50f42299c65891130d92095c40c811300b21a7c27884910a86151404d8ab885ef0e3440280d319620fd468b925884970e340238835100a0fd40698cb083fb043c095882124b6161c0818e7b00b2073c31c92e70f460fd465881071fd2020c29341e58c722084842898317a235e2087c12b1042161c31c81fd06620e34125810300b219d408789011cfe083c8428983152220d404d8401080636f435a8f7303ee290c88f8b8303ca09a63cc813c821f040c410810e849707f44108e2f041315e408741fd83fa2084000881b25a907f609588210b0e18e41c88e7f03fa2094168824b1c5e040c02c867504123ca459c42098256161c08180590cea15cc31c820914862e2c88f80d71896256c4c486b31522378c70081f6841337044c5895b1b7a0822125d183008e4aec3c690251b7a2dfa0fec9fd131e07f402392bb210a1ec46e041fd93fa263c4fc895b0b0e38bc081805901ae3dc433a91251b822c0a0d4c0c1030e05b20b7c16f179a0aea09bc6751b661b64107412ba4a604ac2c381370352343c08141a9825604dc2f38759104229cc5798dc5071a2c2c1c98ad900b2253c4fc88f902fa08845b94137826e2dd40d48fe5039e36cc32a41a9839e20c209bc13700b2161c99681cf16ae1f2c06a8b0b104e06a209bc1cf0a4504ae519812b161607f456c8bdf0496207409b424b8b0e2f5402c41fd824e161c41081fd0bd629cc08241fd82563e54585858716ae073c9968523035328cc2c3805917aa470416b883101c60ffc1fe8965201a22048b241378ffe083a095c5870256040c5ba80591e2a2dcc3cb85730b0e28cca72895b13f243e44f28a6d135d04ae5b980d5175d03863ca83b6819f297400840bf9d0214542b540bda3822c1a044c5e319f501c65038aea80b7205c008c05b00e20224725805b017a2b9400880cf121a02fa067c08900b619c47bf929c8023022402d80111a1e180a05fc05b017a01c4008808901aa2c5c3818b53170e033c5b18269165a207402c94d1017d033e05e8ae52306022205fc49d010625c46f18499201a22b205ecb7d00e2004404480d5162e2d4c23e805929a2274c9b6408980b601c482c801116a6040c02c8573170e2df4a6889d301122d8c05e8b17010632fc55a40bd80222d4c0448b6302062df44e994d100b215cc5c38b8f0dba0cc405e8aff26421cac62a8449017e020c55a8d17072631fa05fcb5314962b9412580e91c9e255c2a48bf1180a11ec87188c0817b00445a9808916c6040c5be89d329a201642b98b8701062ad468b810707ea3222044c01102062df44e994d116a601642b9805b011202f4774890d15c902f604483310022040c5be89d3171e152c968408980b6179c0388759025501c602d801100e2179c0448b7d0822040c792408980b601c42f3941100e2016c687801100b6055458b8b8726422e6478f8aff16a601c406780590ae61aa424e8a4b171e04d40448ce5222a521c3c8878f08920d4446340898dba26a44e48ac51c1e20c434481f7062e252c2a94071802201c402d881d1d1a0554146408392ca312c6b6859308921802038c08316c601646d98971026e2cb202dc01116a62e1c5258b4129b602f402c805b024e02245cc80710b362d8c04191730f2202fc31686310282031e4f28de3057502fe2b98d6d12ae301448e89e51bc6459430b80c71101022605f80890082016c05e8b4100222d4c5c380d5171e326c4218b7d29a215a44e98bd116c502fe58b805b07262e1c04480412642038405f85eb02363d145d48f5b06d64efc81740bf817e02f40088b5329b62d045c38b63010606a4a688bd1079e2e3c2348c9283532d040088b5300b60e4c05e805929b617f442181a910221d34a1040e1970e2d0457f87430082016c1c9801116a602f402c857329b6292c5cc80710bfa03848c18b6303521e3c38086a10f221b8c1a8837318ad06a62b9899b0736268a070c05b170e00445a080bd00b201c43b28f1a8113016c05e8059168200445a98b871c5e2e3c36e8729011204d40388d890b362d8a044c05b017a2d040088b53170e39a45be94d113a62f44a128b6280b700445a980bd00b215cca6d8b41170e292c572805701122c5c19c8ca701d216544ab895d12c22fc45ed88671c5e2e3c02d94210dba1ca41938329042a088c19b833301c208e468e8d230e1a11b43dc840f08e223a40ee83ff06321062070c39106ce0a441fa8c3881132d040088b5315ca02f402c857329b62e1c525838d011203547178b99140a2bfc02580e1042a28f41bf88d111a6339462586c30d42)) (q (ReplayFast.packedGroup 6 0x2dbc81f8a2f16d22634737873308e635143f5857f020e1c3c11c813b06da0e2457843f387e62dc2256cb6d0ce236cc5dd847c89230fbc5508671106220d4a82881b16d61eb45b4825925160dba1f9c671102e0fca245c57f12a511f652b8b1e88f7204c5b84477a19a3b8223ac04b08e6006c3dc8d0b106507f61e281fc882b1e5c0a04411982e229c93686ee878b0f1420a8411089a2d12238cca51415113602c8b6f07020e0c578809315ad10c686c81f7110510465b3805916de104409383c5082a10c412e85870d520dc402c8b6f145e16d45aa8e7b0f1a2db40308b33089e1cfc3fa81c3265227a43208d030f320504438443180b210c45b7441580b22dbc20a843187022bc220acb6706e201645b784150e7e1c9c20ccfd1166612f45b4441580b22dbc20a882129a21fd44f18c990f062dac6569138882b52f41e2805916de1054599837116ce379c39f89e319321e0c5b58f4716d21b741c18ad701fa44cc52883bb042a2f8c21f919b0b5510561e2805916de03e4208c38315ad100636e8ac5124103e62fa80f927550f1602c8b6f06ee2c221a2c3ef2189062e1de8325073e01645b783772a0a2eac6d98cc702de107420d81b3124e0ba4447818b130210444f1840119e224143478345078a3ee40f381e9204d05be1de8325122a244c47c8905068a0ebc7dc82ef037603040c3816e882301643638b6e880310041f9440d91ce0c62200c05916de0ddc58f8325077a278c678834513da219c48295050d1a106c20e8fb9031a1ba4060904e87e736cc58f43ed80b22dbc3a0872715e23d1c5b443dd945e0b3c0c488950282253409e894300b22dbc37f86fb1042538c37a87830b0e2db43fc89e91a06278c625888b0c8a16442ca89530c723c5406181fd07720b1c5aa8035166645a45b483dd08ee02121eec9e9135a27844598d270a5613920fec05916de0b3c5178189112a04f43fc89e3189615c41f683dd0df61bd42ca917b018607f41dc43ed859e053c46284af045207fc37691ae87bb1bfc5b3429b80b22dbc14d89f9199e36b43fc87f515ae0dc41c0837715e22c2467b85b516d249ec3998b3285371904656829b163d0f3e320837725f50ee62ca932901d90eae3fc89e1184a4c243ea439b96a635545a843398dba348c14f8a54866f1d6c5064323979a06a217bc5e105ed09de1eb9352805300a4016827685ef12343a790c284df434c3b0403f84de00fc5c6426f84ba0cc48dc826f19e2523a137c25d23722dfc198946105ee14341b990ff13da219c4f08c0513c633c467282210c4628ec1e98799068644741a587ef064e0ca438080db032a22a421f8447028a2d2c2d6889306ca03bc2218427167209bc2ed8b7516b63b044ef85b9061e105201fc311051a009c5ba8b8f0c5200fa188cb8b16fe1dfc5c4878d10262e3a17bc817171d0a3600b80ce84df17b45bf822106fa1fdc4f18ce5193233c4100424b90362e220fecdad13da219c4f089e31932312c1c18e6d145a35b40fb84551046378c4198927083504c626c862d0c2904ae4f5898f22bd0386410833114e6090a04dc9a91fa5005e04d8b7f002e1e3482c8b8a802f026c51d8001002e17bc198881900b21b6485491c116b600544218fcf101651841b888f90d5d026e00080170bde026c070884310160dc440c812b0caa01641fd83251b6647048028aef1456088448c412b81c2210c00b8ce30bde201c82c800106624d3428c90f310361734759820e81c3000404d8d510ca9026e00b85ef2822005c2f78bff00022084842801524b611cc1c8880d0e46206402c857b23822ed41fa8b831bda0d9c36e8310802f00ec5a48103168a005c31986351696289c84d8799011304f402fc9e521f207da00bc03b1696040c5a283d3144e0cc44108d3713f2228c4b389ab13ca43e40448e7910864164597872900be005c576938306e6348435088c0811300ec5a4405f8bc610b45a1403b807600fe2bc80588077017c098803f013600ec2cd85e3104215cc04489f912b634bc0fe8b3717062b6ca7083f301ce03847328b7f21f2279495c8795285103865c18b370c5e15cc0958a0515ea0dfc0258e1b1b3207ec07041fd826200fc2b9862f10422f6484240898c5e00fc000881b277900ee01f8e27007e04c42c3857101122e0c59e8e6d089e15e402c803b099e1a0c4ab800117a21dac3e3408980be0e340fe83f506d2041c0448059103a1e3497a4089a2ca02244b241fd8af215620b0cdb324ce083a044c05f1896326433d403f8112026c02f8843075639447bd858702c2178c1dc838d04b6301c01f80d283cb01fca03416180be19a404d412580321a5c0d2408980be026c42180890146029c04d805f10860eac7288587071a504c09280d282ab07bc08b816080bf04c441081550af201642b9862f03fa017c56d80e91322538202fc1fd0af20164317857300be026c4218fcf02aa04c40f289f91146256c47c80710442092c0be8ad0849708847e341e580b218bc0f2800083fb15e402c862f0ae6017c04d88431f9e1f2c0aa81310d52286c5868b03159a2b9c2278743009616444ae895b1a0627e47c7800123b6141c3cc91eb129a05041e6865480bf20840fe805f103a0a3202fc0590c5e15cc0fe81550262369c2c3944b00be1e344fc8adb12b635220fec13102aa161c4108e8d00b2) (ReplayFast.packedGroup 6 0x210c6008cfb002e2c1220bd42d10610fb61928169123e4f3a1e2c20f16550efe3c381408773137c26c8968870f0ddc8b843538442082c1a1819311d902ae1b580ab1e15080e33b83290915062e285887c82ef0904101800f1b0104461e88d83233e04420a9c11b1eb6175c2498e631e8a0dbc739815313ba05dc50740599b7e3edc09e405180a22c7c40b8051070e2c7a028c05916de01440c58b0906a62dc41dc837107020e0c5788ad7077e27a44d68db30ce23b2c08d8aa50bae343411c881308d22da46698b6a877f01645b787f500b22dbc5b388531bce1062160c3fb0dd2105c5e68141058241b21dcc05916de01445b287f91b662eac4f6886713d6263c1dc812b07f628bc1e281e920ce10841df83c1124e11ac09e43c596ce01446d98ecb0ce20fec0c58b0906a62dc456b811b154a0f141c58a5b16d20f7612b8a01194203ca1e2caa50472046c02c8b6f1a1a2da46a18e5687730fec41a805916de01445b283b907820efc1fd8a2f0cfe1ab43fc89ed10ce2eac21089270a1a04f21dcc3fb148236ca1a9c3fb00b22dbc0288b65078a0f0c522883480671fac37b8032853705144548893077107f61948364810b1e64490406583661082028c05100ca2dc2028c08508ee0142056c1bd03823e7a047d32901d61bfc461408580ca115c5b84065a2b601465b38b6d089a0f1402c8b6f015a28bc3fc89e313d2278464c89ad07aa01443cc8a2d1cda021447d8b6916d63d1c03240859cda2482032c05916de2bc43a0844d16da0f1405687f913c6312c028857100ba16bc64c83d513d232ac032808f0f3213bc0fe82e680a301645b78b6d089a0f1405687f913d2340c3548a2f16aa0a6c1f68ad700a22da417b8b33089e1cfc04287eb0dbe00cc5b580df1e8e170c03a8af0810b01645b78b6d16aa01445b482f716661134056829b078a1fe44f18c9907aa0194481800107ba3d1c10c8af080a32d541f6844d015a0a6c02c8b6f078a1fe44f18c9907aa0194584858706a61b74042846900a22ccc481821507ba086457885d70712388a028c6dd00b22dbc3938b5507da2b5c22680ad05362db41e287f913c632641ea89eb19ba27a44d68a2f093a1e644d78ac521360142042c6dd00b22dbc3938b5507da2b5c22680ad05362db41e287f913c632641ea89eb19ba27a44d68065145e395c14f84750f3226bc562805188aa07dc042883500a24ab223ac05916de0f1448181fb07b90fb61a990c480cb11341e98b6d078a01645b780ad145e1fe46aa89e30c8619043cc806519ca33c409e83ed146a47ec322917b065222a421cc439006511365b8844d00b22db45b780ad06e20e041bb838315e22c2456b80610b6a2d9c4098b3329722dac227873f0fea1b7c36189e2889b113422bc8172a0906962b385e10349113635488330f4211345aa8edf128e06cc22b8a5b16d1115e5b6884100b22dbc05682f716661fe44f189e913da33946258d0310ce108420e830d07761f943f0882d0a8a1c8c3a8862316ce2bc47e3844f10b511364198edf015a01645b787f913c6312c4f6886722ee39b46638a2f03ee204c5b58b6707e71e1c3c2813c815b02b45b34313a016097e23981b583ee451443040ad815a2c7c12f80ad14b22c7a056c0ad166601645b7873f168a1aa4517818b161211343fb89eb13da33744338db307e606d41dd83c3056a2dc47908ad708ae0c4c68a88ed16d9115e73681b3037e2d54935813886272eac42a8ee0836b0fec39f87f7198e36cc5d589ed10ce107420d81b50dd20ba40fb8947116e239c0f5831308ae37c409e445785d201ac3e7831886271cfc3fb8cc713d2340c655831708ea0c4c42f878502810fce0c58b09168a11341fd80ad078210740ed81e315ae17c41c58093008237ba056c0ad16da115c5b38b6d0f1a11ea056cb6706a62d1407b8b71078a01645b783f316d21aa451787270fee000423e8c9f0f321e5c25f80ad1bfd11f61a98b4501ee2dc400083c322710fce5a2835307e603dc23e8f4729c511f61f98353168a03dc5b8874f0ace11f43de871888fb01640328b6e87e72d145b385ed06a601645b78b6d297e19741f98af1070243fc18b89ed10ce124423e8817163e54145d584210f42076c39084bb0da5124602c8b6f07022d9c87f89e9195608e412b875f03e20884584447d96da2ff45d5877f08f90fce3ab8251102e2c7c0c594c716110d4e02c8b6f07e60f143fc8671092212b41f98353099e2da45b3874f0ace016426e8b551542278c64c87991cda378c2778b450bda4524278853d29d60064739836f06d235a40e889dd01ea02841ce44f18e9e01645b7858900c913be1e2805916de2d5451794b907aa0eaa267c6711b663a2423e41f183e2282a1a9c3f3078a01645b7849116aa19c45178b330ff2278c4f489e119e226b46028e6d1bc640fc1a98b0907a6133c5b4898d0e6611cc6a287eb0afe1c3c09d91ed14a9133e338805916de12b41f9849116aa36cc58f88311bc639b426787b314ad133e38187cb033a271c3dd876b00c90d4e338805916de12b41f983c509222d5459987f913c220c46f18e6d180a27a44d687cb1542133c381923d15e213bc56b838b0d9214741a944ef80b22dbc33884ad07e60f142488b550ff21c0c4188de31cda27a468187cb1f1a0d4e0ce89c706a61eea267cb3300b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc3b2401180422c3c00a805b041e4b3448a891311f20314008810128c100ee00a80ab004e008402d820f0076460c52e801126c6297c062891301ad038600b80270042016c5c58b4f00764d2200bc017072202ac38181ce81ab2c444f38af8819f02ac00a85810396130447b40479c5e005a01dd2191e5e015c1c880270eaa0bf2013c05b041e008400a824309ea009c0948017002a004453985dd0259005e00a80170043011400a805b041e033c06a8399008e009c84a801101c200ec08194d116962cbc656805113f2259c5448b43284a0082023c0d5019e0414023827102f5011e06a80cf0302011400a805b02060144023803b0cea140c226404781aa06047428046820b01140c080e1019e040c02881630209038606a8015051610aa06ac0d5019e0e5c07081cf826e04a2070c181019e016c9a88045002a073c76488150021035652e8011002a033c07080d50042073c0c0805b26a1035652e80110076060400a8e971092035400a8a5d1092033c02d801103020e3417f8a110a4a48c2070c0cf008a016c153805101c200ec998801081c318240fd85f31a7a1d6406780e083f70e340c08b4d169207ec013928482530114081812883f7005402d820f0022534401d83c3195a27fc43381fb1cfe37143ac945483f7005401d805b041e32b44fe898f008a2b4c0f481cf0d6906ae03c818f903201420c0c05b041e0584022417b81fa17dc1cc8fe3002a10ac02d84c722660d648c985ac82c320640bd412982520142070c0450cea0582067c0cf081603820bdc86900a1041602d8ac9041d038602d820f019e011440a8ac900a103562ee8cfa819f033c00880e101aa389a070c0d501c21d5400a82090021038606a8015190d033e02d80450cf21a02022c045071a00540708016808b0114055c01500b6083c1fd8835039e411c008404580b6083c00a80e1008a3cec00a80270042179ca374045802a2dcc02d820f07f602ac0708af306fe01147b68b0b077a0884910831716f2009c3a68011190a00ec5a34045802a01145bc8b73019e2d1c01d877f1dca0042067c015008a2de45b98c91019e2122070c01501c20e4409b8e2f168e00ec0828010826f005408085dd144904b60e7805b0d01038600a805b041e038400881cf1b65038600a8b5700b6083c1fd80e0817b205402840ab802a02f4055805b041e0fec013911f10263442082c05b041e2dd41fd91471dc902f605e80ab004e005456c805b041e4fec79d40bd802a005c00a8ad9017a27bc020856900b6083c00a83fb01562d5c070c815031d033e3bf8ee4817b005402d820f0156009c79c911e815702ac00a8ad9002200ec5a38337017902ae00a8ad9002200ec5a385f700b6083c05580e1161502f67ca911e815716042fb801500b610ac07e91c9008232ec8c983a68153008400a8371107a04143b28fe281370084020801500b6083c5ba8af71716026c0548b0f0ad22b741fd920e8153005457b8b7500b6083c1de83731e7a3fbc9b58adc813700540108b8b16ea1cbc02d820f122a244c48b89cd262a058c04d8b0f018a204c008409b9a5e1b3459c8af7002a2dd401080410ad20e3456e818106fe07a4025817a8043009c008803b0082005402d820f00422d1c5768103165e2d2474f8cad13f21b3447c89e7160a15a41c680ab15a6041c2374021804e00440208015015206ac0108b7515ee2b740f4837f00b6083c85d8731122a188c3668a088043009c0208015015206ac9f5805b041e004405e8c850042244c04d935f1032014406790f9025228cc5798ad91b661e641e183fb13ca19c444c911109fa43cc250412980b61c7a010c05b041e0fec64c80150bba4fac02d820f002200043b588191472014409180cf195e016c10786dd0f2e32643cc8ce506820144482801512fa426c1e180210c4618d44728d9b027a10fc51087010a3a0b0c0fb80dd82d20eca067d0251b6502f61c680a9802a005e02d8554802b033c01d80151d3a50cc02d820f019e00ec00a8aed002e2c14146821112263c8c5a780a91e6a2b4a054c0cf0076005402d820f15da005c582821112263c8c5a79059165e0fec1e1837308360c3c20e8965064a0a3451382ad18062d0c6638919113e09d410b80dd0252441c1b24017802a033c01d8aed00b6083c1e183fb144e20841988017025a2cbc2cd8ad306fe012c0548b4f0f1a0c5c3ca87491986106c48a89131a5e32646cc8cad0f021e4c0fd8b4d0452206446280510c6a053a054c015019e005c2f18418802f033c01d8015002e035474e4017802a033c01d8b4300b6083c1fd855a802b0054518805b041e033c00a833f002e0fec42180a90bde201c8e18457017a014200ac137044e11ac067882128ca005492d4227826e089c23a446b9f4211aa23ac05b041e0fec0c7d1c100a104de0c78137002a016c10780cf054e014403c9202854f15e4067418f826e005402d8b5f26920e34153818f00a10a9e02d8079041d04de09b85ef00b6083c067882108ea27c440683fb10664a9c41a87a10ce248c4153907f17d64afc24292e51b36462c32d82b1856213ca23ac38d026f04dc067446b819e208400b903288af005402d820f0bc60cfc6369195108632442e2887f0a3243cc75985cc80b71b6402d444d8022009c94792931b1e2ed494642ff80a20bfc7d844198076) (ReplayFast.packedGroup 6 0xbdc14681af218a12dc10b80190f82164418d895d0fca1f8468185450e461d447c7838c896f048c17b828d0452188c86280bb0bae085c36584690b222574681853f071a0c7c25b453f8e863f6229dc5ef0a37197405544d389a614fc7ea4025804a0062261c4c30a76146a21dce1d05190a8621d907082d3241c1d883af02d2059c3b882a1027a20ec34381f68c7b14cc009462d80860dba11fc6e5150a4e5411f81768c434704138461983020f12176c04b05d9184631481808c1f0fec2fb4609923a2272303c8330f6a0d8466382ba801f0aec4a286df17ce3604007842f109a334c3958a548c03215441945ff81d20dd47cc8dc3026604f437f86450b290a8e15082a308dd15ae91e8d0d0ea2094496281230612095492881208aa715ac2a9801887bb0e2c76a8305154a046c72c83dc8bfb15cc05e45f987c20ad20f0c1e703c21f522fbc817078917d61138373127e0e322f7c5ef015517ce3d987b50ede18640b481670fa917be40b85eb8bd202f206ec77101ba21522f4c3c510d20d02013c3c50656009a2f3c9250bce137c30a45e7924a254c801832b10b9037e06f85228bc7176c2d345258a4a2b922eecb63054e2f3c5a945518aa2344c51481e102f117560f488808b9f046c5d486991eb517163a786a48b6b1cfca3e4305954a0c1476a45ad8e1e0a7c52a800b1101020e341808286931cac1a44003864e000a094c63f025116963f6893c8b3715cca7043f983ba0fe22c6c09301f1160630486a68af3182440f456f8c121a8a00fc609003d13e630484f889ef182427b44fb8c1213ea0bfc60902fd014632b80508ad71a7402845698d2a01422adc69100a1156632880508aab193402845538d360142274c4e900a1152e1878714810715ec0414029805221ea1a4c00f0691000e00188e28a9315cc4684543805e230a0e1c1c30789042e304810a829b05347a540918bea02421fcc68507f100e601c82a68a6701f42ea42ad86ea0ab2293c5330add149691982a6826f04dc19f429d8bda0a72098c57302610e161c28a2286a300ac1a842658e960992252c38b1055018e03184a480c30e2c0304447805e111a291c02f1151147e016888a8a334ba4138448f87de123a135c74f04d508f62ed823c839b1efc0e64503871252d2058c0b1119513d62f689f489e31d74a4844ef8cca43f226ec49d1e1d1366615833e899f173c10844c7a8f20a9a262d11b05fd01be03782a68983276c19f44bf9d9a0e32245c0530bf6055424544bb8f8224fa245c25100a61302043c377010d02de0298757016d0db68d0866b08f90c063108050810f3b3c1b88383159a12fc58380870976122c1b68b0300a6130418085ce89831d5c64a80b7284e21421b6c4bf160e12ec1b644bf96163b3c1c18acd23423b3c1b88383159a046c64a85cf07ea451c5888c81031d0db658583710b5e021c1b68b0f1d9e0dc49d9883486db39bc0838c3b06d912ee2d780871d9e08e412885cf09762c0c39984730fea27a44f089ad26e912ee76782510b9e0e0c56685af010e0c061808dbd1625122e1bb8383159a045c1b8836d06ee101c6bd42978e6614bc23989e1180a395481d87b70f720a5a180cecf0eba524402985cf06e2122c18084bb02aa159c75f88410e12419225dcecf0916205c93d8b0b214235ea180c5e90bf6021c4098300895b101c1b4448b89162c042568d7b07f6014433891c110d22c1c8628b0a8917206c24544ad9032122a05bc2510c9e02dc9008e7489431d748194491a18a0fbc126847c89170004242cb1706ee0a9a23ec11b071e0daa23dc72d0e1911de0f4838324861ae2008c01120690e6e008839a88eb00447d1446f8022235a0dcc011037100f6008803c88d7004482d445780224602226c01128f506be00881ae8857004453544198022194a205c0111f390e9e0089294873b004426243998022275a1cbc01123c10e4e0088d5a872300441ce438d80222bf21a0c01116f50cfe0088a46866f004442542ff80222e4a17ec011172d0b0e0088846854f00445cd428d80222cfa145c0110c0d09c60088b60845300445a8422780222c5210bc01115c508460088b8c841f00445c2420980221da20fdc0110ec5073e0088766839700445ce41c3964a395c591417b80222dec0bd8675031d060640e805082f736cc0b1c81b078904de0178a371476289c5158727038504b63fc885306ee2c32094c3d703ce37a2082c0a10209043e2d593ab08c104165058ba10b51027e6f8809e82072dd45c78629274504060088b9b165a2e1c7868afe81c300445bd8b9b165641a457140d78e7e1632067c75d291503363ae80530bf63f5205fc167027902ae00892aa81530044477409b80221fd45cd405b833a271a023c01117362d8c94e85b91b1a214a022c5910b26039c454403b819a137c26c810e804f00445238b2b172605ac0b383b880430ddc9e540178022211405f4015a14a1df2008c021002a016c10780ab0022179ca088242802300440228587008e040c02880ab0076026c70580110b0e0114055803b008e0084054810300a218942b9802700b6005c107403b81560e4402381ce802f447c58993c301d20c94628401181560084022805b041e005c0708011160a2d2c19283bd230638bc41e94f92669004607080170156009c02d803b215200442c08393019e)) (q (ReplayFast.packedGroup 6 0x20b41dd8817017a0f141fd815b107615cc2bd8671045209c42ec86d0817f157c0538841105a205c00983e7258a02fc0f28321039e4dec26187e4817f157c053838906ce0da40a4853726f609f405f41498712157c14182790b7a02fe8f786d70da2052452940a3804e02ac2f78841105a023405180190f9202fc00983e70aca1f943ef8321051e0a0c62f81d306cd02fe107808d042217bc0558841004e20b405187c901ba0a34394801105fe1b9411380bf102e060c1e280bd092e09c206ec5670fca1f7c16d875d064102fe04685ef0156028c00c8011004e210417f820f0f0e1e144168211051a06bc39481ad017e037440b8e5a81bb0b6c1dd83e5010205a40e381ed034e085c13f8281227502fe2f7808d0156009c420882d035e06b41078211051a1ca411380a30f92006400882ff07761e1c3c286e50a6e1f942b283e5078a05a40e38325042e0a14143834502aa09c40dc93e0814702342f780ab0022009c420882d041e084417f80a301ba02fc0d781ad0346093442080130712159432c83668347093405f828d1082068c41683bb0f0e1e1440b81c7844e08a437283c5064a05a410b847d286e09c20b4c227078a0c941fd8229067e34cc47c8169017906b6420820f04220e340e781e507ca004c1e2901d044d02fe0518841105a159c32c81ad0fca0c1c05f41ad9082159c32c80a3105a0be405fc0bf017a16042f0836f0db6046c91c41a38e561ca41c6828d063a33a206ec5ef0156083c0468211004e02f40c1858101ba03dc394828c8307210441685d91b76168c0d380fb18e20a742b384b5286903ee6dd81a70bb221042e989f70c7a3fb206ec5ef015602f4046801105fe084437282710b0215ec34180f70875023605580270bde210441680a501ba08a440b80bd02ae03ec0c1801307ce02342b28533015e067c1a785ab08ba05d40d28389034607920d2c0190f823e2a0d1c75101460ae419087e50e26084c738862c833f0d6452986d722121602057c3e7069a067c3a88df5015e08ca0cfd0ab2495060e2f780dd045202f40138841105a029440b815704e215ec1e283fb0776056e113832505fe0cfc107846b0f0a1e1c0ad40fb8bde037411480bd004e210441680a5102e055c138857b078a0fec17f83bb067e393407e80fb044e0fac19282bf041e11ac3c2815b923e05a20abc5d91212168c05d80190f82270c12c8f8b24a201dc87983051cb503762fe80270bde2104416870301ba0f8c16e83e705b60f14113820f08d63b8c1c6839319d21d4414a40dd804e17bc420882d014a0bfc1dd882101ba159c2b2828d01020f940098183033e068c0d383c5044e0fec192815702b60e341b981a482b7089c3e5815b1cea0c2449f415b864a0a3419f8371038d055e113832507f6159404081830ace0a3441087cb067e055c0ad836b06e206b40e3c38f042e03a46998c5111ea23f42868c2318ba0ebc2ca82c5089e1e7a0d6c371044e0a341c681a5a1d2083a0adc2270e060e4c128835f076a085c653820e82af0dbc1b4825904a20e4400c804102b61b040ec40dd804e17bc42080dd0fca1fa43e0871328be1b5c0eb8d5e81bb17bc4208027105a029406e831d0032055c0eb81d51ad1055e36b81c7039235a206ec5ef1082009c41680a528460c843e980a30cb2096405f8d9524ba3e2a05fc6d70da248e40ab8260814b029c2af87bf0fca1f7c16d87510641009e2f78623017e157c05588410cba15644ca86610cc608a415f8573014a1efc0e687e5041e11ac0d7828d063e0b6c16c838d01ba09c434193e51ada255c48e90030c2a205c01340dd845215cc05383ef1d62125427c925102ca175c10b8eff06c6329c1ae8226814b17bc05585590cba08a42b9899510820bfc05f855f0a3a084400886e507f20c0c341868904e202941468817078a0fec06e83bb07ce0b6c11387e9064a3bac391891f1352241c3858fb9075e11b40b582a281bb17bc05f80ab04220bfc37283f90ab2188c32e822900220c0c34182711082029440b83c50d1215cc107828d0452147419f844f0e52390c2c893e5042a255c192832d17e2089c385870d267611b409d838c814b0294220811b034902fe2f7851b0bde02fc35e86bf0ce203741f780ab132a0c6c3f287a10605037617f85ef017e19c41d984b7045209c42b886bd0d7e188c19f8581035a03744ca82bf041e11ac3c283ed102e0f141fd832d0656179c4b2883b0f421ed43d987df08de1d3c81f828c81bb0bfc11480dd054d12de05f83f98ce2004418180aa876736cc30c40dd8ae20cfc34180dd07ae26dc16fcde30bbd03763418971104a18244f940bf8a7608a416f82710ae2188c2f782ff067e02ac107846b0ab21e143c3868307da205c1e283fb064a0cb4195883b0ee21ed43d985f312e625d44ad890b07f20ecc06e80be87f315c41e086bb028a148c15d88930b2e0fe407643ed923e25cc30a876f0607183c41d42df8a7617bc05584b700222654420846b05be02eca8486cb0bc21f7c3f2831f039d0b7e8628211045215642b98841041e188c00c81a5051a1ca49f88e43042a07fc16f81af1b990b7e108820f051a1ca44ca831b05c219842ac88410e16449c46684690b9a1b2c32c87e50fd20c0c0e782df04ba48d41dd83e514aa089c1e283ff07d912de11485590ae62654420820f0c46) (ReplayFast.packedGroup 6 0x3cb436d81a10b4d007e196840e802701f4130801f0026199401d927102121fe44f08c0507160f8405e80af07ea052433a8f03156105261fd8b208213399c01d409d83fe147a01dc0bd0076007c009810909de0f841dd826100fa1fe44f589ed015e263c4338113102613bc07f809d07f600dc3d0882f0e9e11dc5904109803e02f4409807d0076098400987f913d6337497f89ed10ce333c27e83e1077604241fa81f926b24c941fd923d16422b3c6be854b138904264f589ed19ba219c97f841b083a4f344f28c81106a20cc56c8b73124e078c06cc787027901464f189eb13da241466e886725fe106c20e88351066331c0d982e910e607a40f382c1159d00ee00f83e907ce0a7400f80130cca0f9c1f083bb04c201f401d8813108202f42b285330bb21fe44f089ed10ce014460283fb163a4594751868312e2041c23493510f4234347c5937680a3106c20e830d03b61fa43f286d70a821604a8481d703aa358a01dc01f002613f41f0826100fa014401d80bd006e1dac22680bf02261ff44f1892513c2481c60283ff07fa0fec15d8b1d128a459408488b0817f0fec5944051803e004c33283e907c2176440985a3017614540f9827c8077007c009844d09fa0eec130807d0ffa27ac4f68cdd10ce4bfc05e803b017e481c20d8051083902fe8e08ad480a307740f2403ba3822d7a00fc813056a00ec00f90d5017e014433381490bb616a422d835b045e048460585d101b212240e8856e829302fc02886230076007c86a826100fa1fe44f089eb180a263c07f81df0f423a8c40b81f908d234a401b40bf803e00ec2f1803b003e02fc86a80bd102e169c2d584b303f234a43d080ff92e220c433a8b56817f43540e3401f807603fc00f84ef010202fc10980510b420b5402a81491212069e40b81f88293176c0a481fb20ed05262ed848d02921d5c0d34213807602fc00f8817017a071c48481f9851213820e3c337105902fe07f803b003e13bc04085db0cba07c411780bb03ea006412982ab0425007e01d826100fa02fc00f862300a2199c2d0859d05aa01540e388170ff227844f58c05131e02740ef874f09a23a8a0efcb570cea4e720e3c817006d007e05f88170076067c05e801f013b4d4499e80ae803f03fc3a7809d299e01540ef81c70142007c12b8a4f1b9e1c6a0efc4fb08b213da0cfc037017903c63f7861a8077204c15a819f0cce0afc028865d0c46098403e82d502321ff44f58cdd25fe00ec2d080f0807701f40cf865d04c2199c16a81190ffa27ac66e92ff057e0144311803b01e30d6c10a881713da219c08c80f113d6263c64086751f6a4d646f1862703c21ad2078cb7715b22dcc5798b21050e27941fd8bab0a16331c44c83c1095500ee0cf865d0cce0b5415f80510c46036c01d807d033e1974130866705aa04643fe8051102e0a140cf80510cba0a0a01dc0db00fa098408c87fd13d6337497f898f13c230144f189250662205c0788675138a4e7435a857b10524f34a3886150c2e11a40db84d7007610f40fc40f1966a03c4057419f9026205c05e827f050601f413081df033d0a2633a935083bf077c3fe81df056a27ac66e92ff0511077e391811928fe0e24a6781df16710a264f48cab199e0ad414280db0c0a16ac1ad843f042a0a1c43489c5164e2b3c58c854b15510a1e5bb928716e50a164f58cdd050a4d4441a83f526b248f4078428593ca27ac66e89e91a061f2c338867520621a1c5bb8ad916422eac3d08ddb0f6a24fc579937d1ac2006a141c281039221a497a92f726490a065908fd7175509fe0cf8817056a34546dd85d901fe02ec2d181f304f209f6369867104f736cc97c42798a2a149a0cfc0bd102e098403e80bf056a0a2c2d380db073a10fc28880af25ea4d6439f87f9250e27ac10a8cdd267603c61fd8b2115d22b3c0f48384817f02f440b8d15006f00dc5ae8b5f17da2c7201bc683238236cc9928037165102be64091c116ad029607e80ae80ff11c4040407d84c202fc9b980a50cca01fc1b88817033e02f403e80f107ea0712119c22d046503c61b492350246006407884710142167c2e484e683bf1c8c85584dc838b0e0c6408ad882ff0e0c568407d80fa28642d5845d0242298c06c8e3f02fd067e13080bf017a05661c18113959e01e456a40bf814a199403f8371239203f415a80bf045a16ac22e811301b207140ac827b03bd02fe052866504c201fc93885f907022bcc5778f0515d102be22f89c080ff399c130838300fe2b8456d877f10261312052c26106e2004c15a835706aa03fc040823126e501fe32e8841249219749aa8813017a21041b8807d00fe1594299829d105a1764057819f014a02fa057c841105a02bc05f81cf0f920c1c88541cf8fbe1f9414481ce84c3204c0084233849203c41b5829103a60bec20441ed83820c520f2c1e310f107663f783a90c2d073683c83b11639072664080bc838f116ca404189831225ea0d6c81b0021069e3b985cc83470a44149875d00ad056e2f283ef02b626c20b4c7ab0579056e2f290d282ab15ec4b88de309323a0c8068a488293176c73591cf091a38b402a84cd0a2e14d42b640a986620dec25f40a384e20df456a408d817a009e1e2807904e1009690980248023004405482a70a1e2eac2fb40118bde009c04680ab014602fc2af80111082))) (q (q (ReplayFast.packedGroup 6 0x2b6c2258557208909be2b987fb13ca278c6258173030906c657c8adf00b62cec02590ae830b1fec4f0880f198e20cc4f688670dbe1ed442a917b04ea0aec19683650d76112420d9329059604f2069cb2716462ba458c8acf10aa1e1413e403d82324dcc3fd89e91a061aa45a68b1b165e2bb49ab8ad31b661e843d987b5003619c423485d70e42229c1b180d28077019401e80bd102e1c0c3e586a904de06c4767818525ea0fec01d8b0083631aa41288285030a0fd41fd8b1d0d0606c4761428586ee01f20c2c57323822c1c7d49079163a0ef47758e0d123e244c48390b7083a2eac6638fb905d20612137c01304fd00f603280bd102e00f45ac92f5238100f605e8013102e53a413f85730f961aa4137932507f60ffc1fe8b1d15d21a0c3a0838121fe06dc01e8ec3106227a406484690f421ecc42a8d031a5222044a5878526b20a0e227803484df004c40b80bd29d209fc8e0857314562d747d48b1d04de278c4f0892512a61e1c4078785065a2eac4f28cc70f6a215413a813d06ca059c31884df01e109fe58d8079168503b608c8573161a2c447ff8ae716061e142ef8953089e16d4447894b2652030c01a80ec80770ff41ff857300762d741cb868313c2309402d883080771b7c01d8741044243fc4f187870f0a339467891fb0e0211241a8854280771b7c1fe857315de285c8d786830ff20ca44f189e1145a00ec063427d889e252c01a427b86e200847678c95022e12ea13cd167161909be28c8b5884c3156c86241cd86ea0dcc0e6425393ca43e495c8a54848300842488ece846f156c2e641fb83f608dc3e283ee846f07ec40189d883f712347c581fa845f05cc3ce41d78396075c23a42138dba11144b88571257245cc0fb8275042626a423c80dd11e623d47cc88ec84270aec4a282750dba15c488a89530406037422488bf0a021392104c3730442278c4f49115195609143af41f98a1614346b64157840a0902013cba313c633c40fb835314aa009c8f640659026019440b81f902ad07f6246947303f70fbc5db41f983f23eac95b41f983f61dfc59393251b6607e495341fb96522eac98b8b291b6607e63388bb683cb11244cb41df8f1e1e4442785ff0fde34ea0ebc48d0bc203443ab826e83ab1bec1a541d1827a052c34182de815b112419480dd0a4609d40569176839b0e342488216838f101420c87c3092a10420d0cce51896254c2758bee80cb204c032419f87020e0c57a849115b5060e354894682e715cc773416b95da12445694143906231f4296916e80b7016c3dd40658d52004c40b814316762e445938b4d264a4a9c17f8f4313da219c51f8b81089e05940b98af907020c5c032816a82e72d745c0844f05fe20cc51f8cf7098a05ac0d98cca82d7331c95c8745128e0aec2b9844b265222120b2c44f198e4ae43a285711cda4ca40bc4157902e067a0a1c817028643343bf92f48287113440b801305fa290c59e8b29169e2e0c227878517561e1c3da80bd0ae6177c994813c811f023c0a5410987f60ef41929221061a30643f140fb82ee2a1206ec32703f9029e3d28959017900de10d8be2804f0f444764013902e009c2f58013004e00dc40b80a7017a03740b988310f4203d4409828881ef11a419c40f5981238b42468bc90246229c6b5856f0242015453740dd810e19c433a8e2d1eda2dcc5908b0b02922dd439386dd0fee278c48289530c263ee2065d169161d029e0098027010e205c01b849d0ff2278c4f08cf1180a02f403e80af01fe30a497a814905ea20bc4928db313ca2c74414857b201a445400680a702a900ee492911500761d1a006c00d085e1d1a053c6dd040500de40b80bd006e009c2f440378026009c40b80bd014e05cc2a38013004e205c05e8087014e05cc3fc89eb131e21a43138a1f164644b46f1883105be1e1c01b40a7810e19d45198f6d16e62c84585814900f60ef43fb89e313da241443383b1216e10740b586130dd2170c775407b96e61cfc59a4077874204f201dc4df081d00de3d9813d0c562502013c037004e00ec32e82f703ea060a01dc027006e00ec2ec865d0b46205c4208ba902ca10dc23181571a2900ee32e80270bb2168c01b884100ee10dc07d8d14804f00dc01d8027017a17c4420865d01ee159c36d81ef0b023454053854101b9009e40b80bd004e02f440b801300fa0ddc01d80bd0cba17c42d1843f019500ee01b803b00f502369a88683163a13b45ad403b908219742f6803a80f7205c0468013004201ec21f80bd0197004c3fc89e113c6241401b8817102601f407a883510624d6497a93250f421cfc36f92870442032c49f8f5e81972bbca8380ca81eb1a0c58e8fa9077a0fec9d28613039901f658386831af501ee00988170cba16ac03e80db017a00843fc89e1180a278c678857b022647043419165184a4d6497a903f1bc635ec0998062806f00dc03d811b0cba17642d18ba9086e02ec0b280191b7603d41298143080a3d6c1b681a118e208245f4407b806e36ec2ec80bb22fa004c32e85a3102e04240fa845b0032074433881a11fda048403d81c722790746a2285cc838f12340688237114d068660485d10ce244f2084c0371b76176405d917d102e19742d182790da619c4409827a816f0e3c05b4037902e02f4409803680fb41e458380a3163a0ef44bb403b8ace) (ReplayFast.packedGroup 6 0x278c64c8c4b19e23d1c16d814707221dac4f58cdd25fe333c3e5804300e22bd456d8b5902fa0f3c10e84ae80871ef43a78d29216241ac24382570952010c1b483f511750b6e00982db170d0af600980210ff227ac66e92ff13c632644f08b17161a2c145838799145a4c2422a91c1031d02b600982bd24c6000400980210ff2278c16f89eb19ba4bfc4f6886713c230146788c4b16c62e54a418ae50c064eec7de8a2d12a603a488a8c1f08a202b40e883fd22ed0b7e00984c885b7004c57293211f7a03a42a142bd802600843fc89eb19ba4bfc4f089e319322c5c5868b11160a2c1c3cc8e6d145a23ea038c0131e4e046452682a30fea27ac66e92ff13c230144f48cab13c6312c15e80710f3201743498221027a126461282e703ed0b6616282d5a66e0c9c19485228597004c7f840d98dbe1fec4f18cf123f6036477542c581d21bf2098c63b02610af626d822124ad0ae633e87b310610aae7c0887c84b70c1412d8aa4829b1d5c0a642a3a59e12fa14acacd15ce3f6c5814293960a15c458342918342278a147c5731d69034e62580d3181a04c20b9c7f913c6312c0698ce502e644548bd83290a4610e20b9c7ed0ff2278c6788c4b02e60e1c88a86e100670d441a386f100650a2e33a857313c627844f5812b189624943e3898f003a164430a8de321f210a42714283805a1b7439387f913d226b44f18ce5158a47ec14182750b8203741118672851337c40fb888f0ff2278c62584c10e4e144c09e854f24fa4eb2009c81300250a1e833927d0d750a160f383c108390a0e36e87270ff2278c54891fb22f619b415d41e18cfa19fc0f0403b86920864481401d8c6e0072009c03b002617ba0e4ccf11896370c0748d5c834f27ac66e89e319e2312c07485b510ed04c61f9878718961b7c8fd813082a70a041828552826319144a983290a46165419d9286817b15dc2ba89e9135a278c672813d043e24bc3228bef0691029e1ed814f24d1004e09880bd02a600ec00980a716e62d241418b80814f04c405e8153014e00ec00981c9034e2ddc1cb87750ff2379c5c48371097a2cea0d3c1310026029c0a980bd0392069c141c7f90c4a15cc418883513ca36cc3d98413018e1ad45e6898b1312256c49285930352400a0d3c153034d07261d2841715da36b46f38ad3165e0e3c25e4131817a00ec0a9883113c62494625801313ca36cc0988b7316922e0431285730f6607242c9413193c202f401d89e502a6029c3e5801302622d345bb85730c4a1dd43e341319bc620c44f18925014e1f2c2ef87b312960a0c09881a713d6263c4f18c4b0c4a3c4c9c942839b66004c40b8b1a838b0d844a9855d0192175435c41a7807636cca1f4153807602f40d380bd0cea00ec0098b7702a62eaca1f41538cea1a0c5ab86890ce21e84417885516e62d1c14187f502a60e040e28cf715e50a0e5b9874100f62bcc128922a82a7278c62581730ae628cc1378787164204f40a986310c3e2b620f0c09503c223ac04f4281954a046c11c93a70bad029e40980a6805b1dec31d402b805e00ac0168e25143507268018323018d02fe65e8a2a814f02fc40b803b0502029c40b8282817f205c01d8b79017e0722141d3250391081639c879118964ae41b085b323f60aec2e0866d0c7500ee409803b002106c63938ada825b19cc460403b902600ea092c325077a3e946b740d98f0a1e1c7cd864502790196194852309d61c02022c2210ae61b7c3fd81b713c60c9c1948ce518961e1c38080d30a4500f62f281b08077205c05e803b002601146cf8065007a09e206acb5b15ba02362788344807b0ddc2b98e39007a278c6258eeb181a2c9c59180d5164901962b98e390fea45ec4f18ce518ea01940468b11064a2c9a046c7f513c6312c3d691472686036497a40659712133c0964045902e02f401d80651082004c6cf808d008a46e4a4f80b10ace178405d81250cb248d2022c7cb008906c676a838b0b9d01162b98e390fea45ec4f189ed19ca312c4338c7526a227943388687218a06c45c09325164e2e2456f84c50a9e37c4195832d21360114318942a83631aa410287ad0eee06c42348ebc840b2b741c1812c83631fd44f289e9135a340c2b9917b0f5a2a1484d9147175608142ef92f526b22b3c52a894b0a9e0a0a096c7f513c6339463a8b7f215209bc59240d58f5a1c9c2b987fb13c627a462589b312a647ec4d6878701a603541948a85077223741758be681b3279406a80d910aa4a42076cb590e4e2d6a06cc5df01ab034c0b980d881a715cc3189224807b1fe409684ce807701940098817017a00ec01e82f70f961aa406985730362046495189e313d227844828d0301aa2e045918b0d25ea2eac1de83251dd61de41d740d599e215cc1428bab01aa1b7c3da93a501d90a16a4d8b26836333dc01087f913c633c40d88b23161a2b6c1de8d34836315cc0d883fb106609f63d0893e836340e458040d3944e2d345a48b1b160a2cbc36f83fb06ee1cfc3fb935713c61ecc3da8cf1120a3bac6b78fb904360eb201ec06500760bdc05e88170f96004ca7483dd02324dcc3fd89e91a06278c62585af0e061aa44f2803d01a64c9497a83fb07fa4d640b98ae9159e177c13e40d382321fec4f289eb19ba4bfc4f48d03195620cc66380d303621ed442a827512961ebc1378af5166e)) (q (ReplayFast.packedGroup 6 0x26a021c0090086049c05685af008a46e439380d4808b002401a8043015a028c1bb80090fee278c4f48ccf19ca26b463a8799008a034c06cc6dd0f2e2b1443a40d38b5e049c06a8af68147004c5c786dd0e4e0ddc3fb89e313d233948fd89ad0146254c2b9855b1fe5028e36e8ac50bf6028c08d89e501b102b601a804306ee17ec2b38009015a034c39191b900a6335406784d509a63a4c241849b0ff21b4c4f687e307a6076c433949681ef278c8fd804881a71fdc4f189e1199e33948fd8c750f32034c36e804881a72d6c9848a2d10e902b60098485002600245c786dd0e4e2d8c3018043006a46dc4f189e913c233948fd8953135a30149ca84990147021412e80f719a9021600986dd14962bfc990812c808700d40048043010a028c3938add01d2351c4f18c4b018a475c0c08b24814700843fb89e319ca31d4056408580261f2c5728013171e0df48db89e9135a1b7439385e10b5e127456280a30ed60214009837d236e27a44d6872713c647ec6788c4b0dba03a452582c50a9e1654194844901ba103c4dc88c91262534c691829f02ae3674168879c8147004c5c791b713d226b44f187270b162e5423480d3046d010e02180a30e4e2b745ad837d0ff215c44f18c4b039232cc3cc82d4814729343fa89e313d2278467289ad180a31d43cc80ad06fa028c56e85712016126449040ad8fea278c3cc8c4b149a47ec02487eb0fda1b7402e86f3015a2b72024c799149a1e5c09e864522f60ca4291935b17c5010e0098a4b15ca180c5c78b6306fa1c9c36e91b7058a278c4f489e1189626b46028fbd272a438c22480dd213609d201ac01300121f2c58b8a1b161a09e4587804300921fd44f18035024e0b5c1304035961e2c0c13c93c70fea27a44d688cd161a240c0108013162e1fd44f489ad23d227b443389e319321e5c1678a1b0f9600d412e845507aa050449088e90366027a01ac013159a2c5c58187f513d633744f48d0313c6312c2278a1b0d522b9c14a821904ca00d41db894b0ab607dc0d984a280932c340048279161e010c00985e1161e09e49e38b0d14362c5c024811b01b209043fb89e313d21e6464c89ad158a27941ea892081bf0a443fa404985960124042c573031d01260098acd0bc2159c5878279278e2c3458b808504ba1284010917b0fea27a44d68ac523d227ac66e89e30f2e4cdc04e843f09aa132c02484691a4653d452a92ad20a620d204ecbe3059e0272042c013159a4f1c58b827922f61fd44f489ad161e2b144f58cdd161a1e5c2d78a1b05462b9c99b8799027a248449781b300760b2c04280df245e148a042c1f918dd010e0098b1714362c1c14987f52016278c4f489e1189632644d68c05065e12640424009808608a4113820f0012052c5e48013051a1794153833f19ee046c1c680d90e8618bc39e414b808608a4113820f02b6052c13642fb8f321e5c1a8426d9e8e0e34009828d0e860a9c19f873d03f318bc0c7414b8026056c02182710452083c1538083831e052c317808282b70044021c01300862d4c582837705b21fe44f180c5106d01163a0822104da278c6728c9919e247ec3cc81470f2e49cc09e85230b8d010e0218377008a00240fc8bc902b604643fd89e305f2031417d830390362c8a17dc04306ee00240fc8bc9008a056c08c87fb13c60be40628cf119ca2f240ad881b16323ecc9b194d685f3004c6788c4b19ca2e1c5a091fb05f1056e3de875114ee385c0ad42f980262bfc9908e0717de3f1c350911d0a1a0b441a842e78ff227846028499075507e60fc8043008a3e240c741f98026010c1bb804516c6180c0098b8714961dac3e58f4700de2bfc99087fb13c627846728c4b19e230140a58b4118ae2fbc0758a3503f20b4443e414b8f7a063c36a8d2880870114004804313c6004c58b87cb1436049c16b818e808b0b2c1bb800902960004022429185ae278a022c013172a33dc02240d98ab61742022c013170e292c0378aff01b20114487414b8002004c165800916c62e54a418603002612140098b870d52052c16d94db16821cfc148841e85b70e3c245414b80262e1c525806f15fe4c843fd8045036e278c3c28787064e33946258cf1112e1c040a5858f032e3672021cb0d0fea1fe41d2873f06e22b9c2458b028013010c0048229042e0b6c0099169051a089c10782a71e8e206c1c683c506f2329c19283c90fd636e216dc00900210b66009926282fb156c5db40098026010c0be800916922b4c5a98d47057b278c3c180c5106e2d32004c2f7057a3d1c15181190ff6278c40d801300122c8c0628b868013339400480c51f662ba45678b1924ae329a004c01315ca2d040048afe857b004c17b84c900020af2056c0ad02790af60098a4b172a2b945a0837d01d21cfc20f80d913c62cb4625859b030105f6009804305ee16bc38186a90f962c5c5868b05159a2c0c39f844f0fea27a4681879705963d1c3de8ae7052a099401a84690a42252c3908f8b114e24bc3778481084a0482056c7f913c633c462580e9026619142ca85a505b1010e00986a900860cfc15382270452085c3ff8071835a0f12021c01300421fe44f189eb199e33946788cdd25fe02b47a38391057a01c45a48ad316a62bb49c183d30f32010c3a09197155a0d0c3cb8b2f064e0514350836480e302b415e80210ff2) (ReplayFast.packedGroup 6 0xb62002c009010e004c0048005170e2dcc02e8b0c800b002401480650ff2278c64c80050066473403d400580261fe44f48d0313c633c46258a4b1682536c5be873f005a47ec00285b51dba06843f686e1070e0d42019c7f913c6312c678879900663394015808c80671fb4019406580262c5c50d8b0b160618e43fc873f089e035c4f189e913d604ac00087990f2e327c3f585770aea312c4d6898f120616647da81931242087c5878f4715cd00a60048087005100d63cc8a91124100a6009802916a600245a38b0505b20e6c314818e8053004c004803500522e1c5b9805da0aa1b64591402980121fe44f18cf11932312c01a802900ba1e6403293330066023439391cd16e9017600987f913c633c46258a4b171e2df484d8361050500a600980090ff2278c6788c99189600d40148799000245a402e8033235e4da469b405d8ff2278c6258c99028e1e643f783270652148c2c88595239a020a014c0130e0600243fc89eb19ba278c6788c4b006a12745258b7d00da00a402e825d011621dc572406d80262df452587f913d6263c4f18c4b13c212743e587ed0fde3b740559169179201b45728741034d02ae0098b7d180a4a745b18ab51bc628b40e2408d81ee1fe2032c0130ff2278c64c81470f32312c3f687ef064e0ca403285230e4e4c742c840338fd61b8c0194063831e000202ec01316fa1fe44f08c0513c64a743018b63156a17746f1911512a628b424c843300c622b2019c6e100ba00ca014c0130ff2278c678933313d232ac6258b7d00de2bfc99091fb04160d0c7be8dc324ae49cc07586e11dba216401482c906a1020e5ef8bc90026020c9b4406d80261fbc3f687f913c633c46258ce5005601945be8131172900d60098b1714362c2c58686390ff204ac000879913c627a44f58c99135a263c4128fb507ae376449080cb160d002601a820f0012084436e8229044e023414681af0e5202ac03694f70ae215cc138855b218a034a036c01304221ca436e82a7067e1aa43e5806d015a02d410d80d5044604b206ac3d90c86457205acf7717dd02b600987cb0d520cfc153806d0ae615c4138855b01d2085c0dc8f5a80db1ca436e81a127e202d44798f91127226a4320899b0f32038c4668bef043601b2055c7290dba08a405587ef06660cd462c40ab80261ca436e82290fde06844d488cd12720a9c19f87cb015616543cc879712b621d2055c01306520c9c3f787290dba08a4153833f0d5203ac19d8e430c821e64036408d801200d41088229044e083c05580ad011a15c42b982710bc2156c7ad80d386ea085a046c3710452089c06986dd0e560e3404686f91f21023606d80e9042e17ec0298cd5011a057c2348271020e52ba069c013054e08a436e88f311ea27cc4cd822701a63e441d38c8281a7004c36e82a7067a1c042c78d36815b0c9403840ab802600d410782a70f3202b401a8009041e08a4055801304221cac1c68229044e0a9c19f80d301aa227c1fd807081ab03a4046821681a7004c15382110dba0cfc138840b0ae2402c479895700ba21d2056c013006a083c1538799002600d41138329064e1fbc0048211041e08a4055872b071a1c8c153833f015a148c1d380d3011a085c074859512c223fc0ea40d380260cfc153820f045202b4108827120160352056c3270fde01a40a3864301d602b406940d580260ca419387ef071a083c11482a7067e148c06a859512b627e443a86411a6d035600982710fde159c11482a7067e036c07482170bf6014c66a80cf071e057c26a84690906041c23285bf09fa259c43a40ab8422083c05580d4825b19144b140d580260a9c3cc8013054e1b743cb822701aa0cfc1d3812d0aee15d40a2836523f6086c4d48343158a23e443a412d8dba254c479891f135227cc3578ac50f2e115206ac3d90c8603ac8d440ad87b2190c05685928157004c1138325078a206c05540d3991a089205ac3d90c8603ac62840ad92c223fc05a40a3909a2a148a382f10ced01966728c4b193247ec4a98799028e0192036c06d027a25441638557088611b4253404d8e4e1fd44f489ad23d22b143cc8d0308e601142be857f1a461fbc054892103ee218409d80a310de0df402640a98d1a20d40de8e6e806b00d45a4800916962c140098b530e4e0af43fa40378afa15fc01b40a387b2327c0ca8be0806f01b409e892d058e114c01b40458e4e1fd44f489ad13c247a456289e30f323014678917b222a12641948677124216fc19c888104420dec8cb40438c5e04dc06f40358026002401a8043170e2dfc51b87cb008a049c1bb87f913c6031416b80a2808b004c5c38adb008a091a051c181164501264f180c506060b7a022c9e3018a2c8c62580e923ae0602021c7cb0d52002401a8043293e02b405187f50dba0114a4f89e313d233946818c75009232640a38c4b23f64454054837d000a124456840a394762ce422780a30fd61b8c37082fb0b6902b6009949f0d521f2c5258b4129b62e3c36e80a38fea240c4f189e90442086c1118c4b0342340c3f780050c8a01a4437894b044a47ac0cb8e0d00990116a4f804501461b74a4f87f5149a278c4f48ce51896340c63a8049222a15c40028b3081472d6c51d8b390ae2113c3fa8a4d01ae16d44f1864101c6068442c8268808b004c3018b4129b62e3c36e81a113c6)))) (q (q (q (ReplayFast.packedGroup 6 0x63c05a402b80262cb498d8124800700940198703000a000c024808b0f1a28dc5b986290cea381459b814d16b203fc3d587a90ff2278c4f087e7124a3014015408b88561fdc4f18c99025e1e543c687f713d6263c3c98a3716e60504314867512b205a43e686b68093004c0018025000a292c5c38b7d17462564903867513c627844f587a10f5630144c78049055e2d046e58d010c5606cc0bc4049802624945be86751496090c0248551168101260098b7d0e061274055802b990219d42bd808b1051000e01287cb006600ac22687f7240e278c64c8003025e1e543c980c1146e012409e40c1804a1e34001c013004a1f2c015844d0fee27ac66e89e113d2340c4f18cf1240e1aa40198005170e2d0400180b50f224ae44f282750576226c06089bb00262d8c525825119ee02ec572901f0e420444234854d02810306602857b0d0625c42dc87a108d2369205ac01324fd000e009802b170e00943e5844d0fee27a465589e319e2481c0198703000a161c57f9321147a049c3c892b913ca1d7c13a878f181e000c122402b804a00142f6802b0eae02d43c680c1146e00940198b590ff21a0c4f18c99025e1e548b983cb018d02d6009802b0eae00142f680b516c60306003848d217902d64b887a1055d00ae01287cb00663544015878d1646206c056c013295500ae009802508561fdc4f18cf1240e00cc3818a4b170e2bfc95c89e504ea07dc60783530fde0822012c02b00262e64012818f14cd01ae0099280805700ac086806a81371554369819b0602063c29c8e370b4501ae015825d004a00cc0c0801314962cb498d8325077a2eac6d98cc702de42dc185841d05d2249c473831900ce01ac8e99041058100ae0128063002600cc0c08100804b00940158b831e8e0b7a015c7f90056009401989e3018a04347958b28811f2d7c046cc050af61a0c4b88c250932378c02d408b801a0552015c025006600143fc8013011e0b0c5be809b0e7e2d0433a8b990e06022c4f2883100561e8404680ab81ea2d8a04dc0130cea2e643a887f712b227ac3d0898f0fbe022c640854500560fd45468e75071e2b92047c0131732023c39f8b4100da2d8c2bd86831e8e2e543c387f90056246a047c0130d522e643a887030fee27a44f58d0319ba2794045802b011a2d8c4dd806d1682023c33885cd022a17442348ae5020e360c042850b0a0e129a047c27d106100ae286802a80db1d442f685672292034403681fc811b27842bd868312361f1a045c0130f0e3d1c5ca402b802627b44338b9904ba02141e88191083a02e41fe88e71e8e177c5ca4025806600940154065980a15ec03281ed238100ae0098b83170e28dc38180010ed600ac391811922d22d642bd86830116159c047808d0a1a14047848d36811f2bd410e810906050236341857b095e1e6c0978635136a27cc4b889bf23b21f1a045c01316b21a0c2bd8b8716e618a43fc812b0f8e2782015c013170e000457a852906050096019808b000200943a087f913c6031404140258f2e1e643fb89e313da333c6728c9919e224940628867025e00ac0a78141027a23ac45c88ab07a61abc69b89e507ea0ff431482bb0a3a1a1c418852b011a02e40f5812722060e440b680250c3a15ec577408d844236741a181a90fde1872045c013006600142c38a4b00de2bfc99087f70202278c4f5839f19ca33c4492898f011a022c042807b03ce01f490f408d80d2142c28685010e0238943f586e30dc244a430d88af01820d92045c0130f0e16ea03dc0130fee27944f6886713c624946788ce5149601ec04283d1146a36741a187010186061c0c687ef064e03c420e861708520ff43438996810b004c4f28a4b10fa04f442a92910bbd01ee0098a4b00fa01ea041c81b15d101f60ca8197069501ee0c4864a80db302408f87c08067004c5868b170f1a00ca024d2b913ca07da019c013161a2c5c58980330e820434573403380262c4c58b810d009200ca032c00910aa25c2024c013162e2c343fb89e1000a00043c18049031d01762b3874f04690126589870313ca01245818009160e176400380bb00320b8440d885f07f62c02024c2f7103601f2019d10d00261b6458b4009980a15ec8e08971093246f417a805a800b004c0028399002600245a98b49000a39da004c013001200cc5c392891aaa2c32019c009010e004c02e80050012012401987f90e72278c9b3886280bb00240438013000a0024263809b13c62df45cc8a4b040a01260098f568013004c0028e79000a0024586837700921fe4009844d17062e1c51b89e3199e326435787950f2611540eb917316b101260098b8700921fda004c0050d52002400981cb20660ddc3fb89e313d2333c67289ad18ea01743c6879901b22e2a02ec013039640cc1bb87f713c6339463a89e9135a47ec09a8b99171e20c493a88330efe1b7484d8ac507fe084c439802704a609740424009800a00241bb805d00ca11d422683d3016e1ce457080e90df6081a032c377006501760048013000a2e643bf8b95002600141bb84c70fee278c5cc8cf10f22312c52586a903be1e3c572805d03f633dc17c405d80261fdc4f191fb19e2312c5258b630c0605cc04788968013004c7ab8005800a0024016c17b002100a60c78010800b004c0028b0516a62d240148b2f1bce278c0628b1b1036) (ReplayFast.packedGroup 6 0x52e001825b239103a612e80e9293e02d4062c3c3000203140c740e98006097407c80b50786018c06280e90e4e2dd456e90a920d103a64348b72818b1fdc64f89e90c5218d44d68b75146600dc5b940b59b6a2c9450f8b230f9601ca048c3310007000c074800302e6369c05a40879eba23dc29e836c80a702e43c6820e8043100c8fb40058d1a3d9a001c003000a0084001827b000900862fa87bd0021001600280b9041e052c002816904e206ac0b140058006008400183811d9e049c0b98169160e2c3c04386a90f960014586827900a62c0c3fa8473015205b44f4868b1a0626b48f481b480a717c4062875d0122197c029417386ee000a0b7c0ef009201f4033816d81520a5a0b4c003010e05a40e6822682d3021c120800282b70f348d54087805a021c0014155993242e48bc8400829b18a45a340d3824612b2032c065136d033e02480d923810336127941e818b159c066401d9522312c02480ef021a034c840937f1062007438381c480e3206c03e80ef1d12032a001c00300e203a2029c5670eba014c06780911d264f02038c003067e02e41078227074e1f2c0388325018a0fec4898835237e20cc48c830b124e0ba411082230819052e3c182fe8027004c2924147802615e2081c0130205038600980e0802f004c00b410b8026042a09ac013137504ce0098e408263004c2c54039802600e2097c01317a504b600991928257004c09a4125802650ea08fc013189d0456009859a8223004ca6d410d8026180a084c01329050406009925a81f7004c26340f7802639e2078c0130ac103be009929c81d7004c27f40e980260e62072c0131429038e0098d7681bb004c9a040d980264c6a06ac01325bd01be009806e81a7004c55a40d18026292a065c0131729030600982c28173004c15340b580262c5a056c01315c902ae0098b528107004c5cc407d80262e3a034c01316f9019e0098b408093004c5b1403f80260fc2015c013170d009e0098afe804b004c596400b8f321052001c01300062e1c0008c630026000c5c38b0d018a0c0a001c0130006002c2db80130006002c0e580250fee278c6728c7513da219c4f489ad20664a7c00286dd158a025c1b081f704ea303c01593dd173220c423d88ed0ce24a7401383d11eba055c79e943a805732643cc8ead1241002e012800300162dd45878c6300262e3c64c80c51a6e1844592400b804a000c00287270fee278c6728c7500261c9c3fb89e9135a002c58b8b0b0f320d8423384008017004c39387f713c227a44d680970dba2b1460289e319e233943e5804916fa0d8415d806700162d8c01589cf0afa15fc01f840e80cf1c9c3fb89e9135a025c36e8ac506c207dc47382bb12d609d44f6886713c633c4672806700d20f440f380b9044241441a1879d01ba109c426400b8e4e1fdc4f489ad012e1b745628361057622444f6886713c633c42c3800b22e2307c1949075093d002e39387f713d226b404b86dd158a0d8415d889113c633c42c3814124fa01f400580ef026501f60098ae50e4e1fdc4f489ad012e1b7456282bb112209d44f589e30b0e01f43f793af0416418419c407d8282254c19480dd088e23dc2808469116901263e580490e4e1fdc4f18cf107b2327c039822100f9012639387f70f3227a44d68ccf08020ffc45d404780262e3c5628275181e06744a48b9509fe3d4c07d402b8dba254c88a83290026292c5b18047093219da012c013000600ac01290330026072c3fb89e30f060314977878d1251009601580250006012439387f713c6339463a87cb04ba01ce39387f713d226b404b87970f3227b4433807303660ffc6ff8299013d01ce39386dd158a025c200809507ae23ac6d08c9e809b025c3cb8799011501260158c6300062c3c062878304962c92022c7270fee27a44d68037079a215a01bc7990e4e1b745628797124214248fb402b8026000c5c786dd0e4e2c5c012825d0d5200143fb89e9135a025c01b87270fee27a44d689e3031e004c3b586dd0e4e2b1404b890519e22c5c4f2809511ca206c015403f80261b743938a4b064e086c099838706861c040c9818a806f004c5c787f713d226b44f18a4b09fe2e542c58831106611a433881c10dce251401b8b631376173201bcac504ea303c4d98971047e080a012c013000600940248073292a278c01b80c510364bba01bc003292a278c64c91b919ca31d44f6886713d226b40628005007e00dc04185d9015500de3cb86dd158a025c3e587990d52161c0568221015617c46b88401006e0ab456a40378dba013401b8044815b32643cc8aef1cda34dc49081f7081a09da055ccf1193233941108200807f2bdc01f8d3680e70124039881b1601022e02f813d07ae215a039c02500064f1c8dc8b0f0fee27a44d68ac523d21e644f6886714360e7c9b183fb061637fc039407b8fde0cb424c8677033a0aec7518949081e139421a4049800200960098003171e1b749908aff162e292c8dc86a9000a161ca4a89e313d2339467889ad20a2025c5628049004a2e6409a8f4118923474418842703822304013402580261dac5c78aff264241442858b170f9603940098a4b004a0aaa024c013171e3394828850b0dba2b1404b8a4b09fe162c5ca88311066429c3c3877f0382080c03d8872804b0f1c87b4003800600940c780ac8067)) (q (ReplayFast.packedGroup 6 0x2940be810d02fa0124736802b01a2053c0c7806f0167032c2a78184814b00240128045175636cc3d08ff501dd026e00480d9008a014448480ef1069023e2b9802b00d219d431287f90516278c64086df124a07644a9405b827a1424300401799320e8a004c001008a016c047844d0fee278c64c87030ed6063c4f080bf277a188c317809b002e051459e800916bd026e5138122802f000c2ec9271226e005c2d1405b831e1dac02287030f9602cc02d87f913c6278464c80a480b7023c0c780b3013604643fb89ed10ce27ac66e89e10f961dac022870300b602d470a80210c4618cc078811325fe02345ac8aef07f60f0c0b340b59632002458e405b93d6263c4f080af01fe053417a862906c23ed402d40b3831e023c04d81190fee278c64c80b3006227b443387cb0ed601143818cad004218bc411935707f636cc20d853105d2016a018cb19163600c459140b38006023c0228f4707ba02d400ac0030f7a176400380bb034a124c08282b30166005205ac08f02321fdc4f58cdd13c632640c780b5205a058401081631c2a27b443386290c66208c0a48b7302cf331c3cc889882c727145794161964218a433a8dea828b1e3451b814482a72cbc0048b42829b2d5c0048b34829718bc0a640f580063b5455282571a0e03cc71f409b9e8e0112047c00100c6023c04d8045029611d43fb89e319324ef405f81fb0141023e0318147008a018c07a876b0136052c23a87f713c632649de8623017e27ac66e89e10e0603c497f8145011d052e39a80028247052c58d40f5981207ec091901f01e9052e3f38b4e828b1f9c7d740a5811a02845cf40818006462c0528080814318bc13f409b808a052c000814f00bb159c3a787bd0b1241ac6d5805d0e2d01460a785ed028a028402a826b028e17b42b3874f0aaa026c028856904a9053e001825107121712050c0030ace1d3c2f691492162095c02880a1231648fc6d5414580061d3c16d814482970304022814b0ff2278c64c92230e9e1ef47a3858920d61f843ef83210ac60b4c279414b8182011400080030e9e1ef4858858904ae121c3ef80a1097212c42d4414581fa0e2c38e8a00827f059c31883c1033103c69aa8002817f4ef43149252817b02ac3fd857313a902d656c862901e1028e06f8ad28117000c07e91c9056a0b74913407b8882341a026c0bf144d01160268045004a2eac067814a808b01145bf92f518921fe497a8a371646278c4f680a31932219c70991471be214342574045808a28ec59290a907861fe466689ed0146002c43386e90835011602687270fee278c4f489ed19ca32644d6886718ea1e648f4807b008a2c749608b1b07aa0b9a03dc7270fee27a44d691e913c633943cc8c7513da219c026807b008b01140aa808b000a1004051c3fb1bfd022e5ab83c307f60c2c0c1407b8006161c39387f70dba27a44d68ac523d2278c672879918ea27b443389eb19ba1e5c0268b1d016a39b413a840112560f5c64f86230c7e065413b819116424d54567813f070a099c131870127d2070a02fc80f0e4e1b744d69395065a12642a791d50146079403d4051800617b40f8404d80a2013401280d9005601f439387f7175603ac8a38c4923aa27b443389e3189602ac6f8818f00be26d41174051809a0144591808b169101460268051164a2d2c045c3c3194618bc03140518e4e1fdc4f18ce518ea054c04886dd0e4e1fdc4f489ad158a47a44f18ce519321e6463a89eb19ba1e5c02886a9009a16bc58d80b5011611541ea8261106a251c0a2814f017a2b3c0ee81bf0f5e254c09c803b0186221a0a9c04500c50146048804d00a201f4012802b00d202ac39387f513da219c8ea91791522036414282888297063c0754051809a052c8dc949513c6339464c8c75018a04ac00186dd13c632643cb879913d6263c4f489ad0b5e47a456280dd02aa01140a481530786014206ecb2101ba21b44a0414b809a09743fc89e3193203140958727193204ac3c680c519ca31d4039412ba512384a062cb7527724e8a026c0c502c246e4026802b004e00940a580e9000602b42ec80bb00fa1b74068909f0d521fdc4f189e91a0626b404b8ac5004209d409587cb03e636cc5d586710f4203ac2e685d108d21c3c11d858312a60cb409d84250242058c00d806682c70a7427a82b0825727a44d6807d02561414693404d818a03a40b091b90fee278c6728c7513da219c02683c302c63852026d1b913c6339463a89e9135a2c940268b2281d317642aa85a701d2168a0b0c0c502c201f4001802b0e4e1fdc4f489ad0dba2b1401291d513da219c2ec909f00fe097499d83bb01b200fc1858c4908360afc50140338066020a03fc003046208b48c5807e82c3000c06285d902c2018c84f80bb071205a439181cb293e0a742b381f5046208f400c91ef045602820b4c7f713c6339463a89ed10ce278c64c83c3195a058e1fd841b083a18d43198df102821ba20b0c25d016903a62ad80bb046e4b4c180818f1c6e13a415040c5818a034403e8025005601a436e87270fee27a44f689ad10ce2b1404b9179057603a40a58287015903a601287f722f227a44d689e3136609740b08046818b03a4a4a91b913c627a44f58ccf135a263c0a580c500b3339463a8c99164a2c845918acf012e1e5c3cc8a9106c207a443681f700b1) (ReplayFast.packedGroup 6 0xfd496283090e4205d400f87f513c6312c0268025005602ac033804902ca020a012c01b089a1fd44f18c9900024ef4050818e803f000c8e482b5025a4992002c003003e006c6da81cb01ee009405880050201009600d81cb1b6a1fd41fd89e9106a26b4338803125cd007e00181270036021c049858d089a05bc00f8062800b13643fa89e1180a27a44d689e30ae20014015802500f9001664c83a3000900c6001801b00120dc47a283f510660c4414093da804b1b7401a40058396339463a8c99145a00142188b8b004a2e0a011c0030a2e14541ce401b80120dc400d803f28ba008c9b9808b006e049c02281190062018a022c00306e21d3c2fd80990e3a07bc08b815d01e6121c2c4812e8047000c01f800906e2006ca2e803723ba4dcc02280fd056a472450080d5025a008c12b85c508c20e72032c75104a2531201fc003003600241b8803f26e6017e7a28305258a396408d8ca101e900fe2b580028063006c38187cb00621fd44f189e118963264026815b05ae2d0c597806502a5006e004801b007e4dcc01e91dd011600dc004807f237213643fa805f13c501fe1c08af680bf3264625800920160e04736909b15da2bd415d832f001500f601e8002807f000c00d800904ba00fc03e8383015a024c03080b10156019c02481330056527c3fa900b0152463c36e89e900b326b42d6403f801200fc03f808500be01643fa89e313d226b400483831896013464c8ad515b62b4c3cc808e810b000c03f803f04ba006c3e5812700c2527c04e80330109027604887f513c6312c02689e1120a32645928b7f16962d6c85483c317561e643cb8571145a0cbc7368585101e0a6c1778d74810b1fd44f189e113d226b4681909b010a2d245ac8b37145a0292042c0912136241464c800906e21b743cb8ac5010a0fec1e18db3014602945a1818307aa113c0dd809d076102963548e6d04bd028e64c8799189601345978b31011f0cbc7368400810b000c58d92c11632113c361407f8006002400d80b100be01640018009003602c401f87cb00fe1fd44f18ce518ea0e0c051407f8006024400480b100be16bc12e86a90fea278c4f48c99120a26b403f817f0706067c84d8acf02d61b7422787971b660fec1e183d5119a027443981bb076101fe0c785e1098a4bf411b403f8006006c004809300be00fc02cc72707062b6a01fc0030012006c049805f06e200840ac800300120dc4010809304ba155401f805902fd017e1c18adc80b31fd44f48d030d521f2c004838321362b3c56a8005062500fe00180930bda07c484f8249045a0a7418f81a28043000c04985d90176427c03f8355007e0c7c0d18249049a123a00dc0090036008401bc381004d0086004801b0042477401b804587022bcc6ec8aec806f000c0049373056a472409680d501fa0dc45008023021d0086001800926e612941828ed500464b1472c8bfa8037006c03480d90042345c02440218006006c0048383015a01f493d8305154a3b54033823908121ccc2978e3b13d211a44d68d230055006e00d80370006018c004801f293e03e41c181b115b9007e00187f513c627a44f58ccf19ca32644d6898f18ea008400f92410569006e031804500120164a4f927b0706006c56c405982961fd44f189e913d6339464c89ad131e31d4081812b12fa1e643cb90f9012e055406e404580c600240438383159e21a456c4037806e01144fc8967261a015c5ba8b4b1bb22d6a02bc7270e0a50f2022c0c50e4e04aa01bc7f513c63264062812b0fea278c64c8c4b009a27ac4c789e1180a27a44d686dd0f321e5c04b8ac501ba05545ab8b47265a00d602f917a804300241c1805900422b62019c7f513c627846258c05009a037c5a58b43085a2cba00fcc9916e62c840ad801e804b1e642004021a2f2326485c8add142600d456d401f806e2dd200dcadd15b61dd456940098012009400d80830066019c3a287f721b227a465580450e06007c9038021012a233c0678869175636cc03487a10ce2015c8628027015a0c5c0a8405780060e241288d0d19ee494402b8233024100ce00f80090036009402280e3019e21a40fd8068803f0024019801b8f96002401280d1008a1c0c01580d9011e019c39f87f713d227b4655886717561e8400d80ab0222007c22580210ae609bc994885f05e60ba449f841b004e0b34042401f808a002401280d90056023c033873f003602ac088801f0fee36cc5d589eb19ba27a465580d1014a01240868e6d031e02ca052c0030d521e8403385af04c202b402b805b004e1d441c482b7247a3434066850303a648ea02dc04b255a42bc4a3401f81561fdc4f6886713d232ac4f18c4b005603440348285003e032c3038785077d007e00183611b662eac3e587030ed63d1c42f8027061e3f041fb841b0842085405683bb0d5a0e2c0b8401b80120094015808f00ce1cfc3fb89ed10ce0364022805b0036033c00a8146803700240158067031e042400180090aaa4d5405680250e7e1fdc4f08bab01961ed435480d9198e36cc4f48d030f96034402280e9009239b415d809b004e012c00d86490b62203c00f917a813753a4001405b998e36cc01580d100d219d41b08285031e032c3c3878500b5023e00480d90f96009402280a5013602ac04791c105ee0122052c00901b20094022809b0156))) (q (q (ReplayFast.packedGroup 6 0x15c4093825d041e0114146872908e61e5c8058db30d1a008c19583390042005c4d440238006083c36e88f100b252ba010c003000e083c39486dd006e323c19c401f8922006200dc003078a0fec00686210032007c010401980060f141a088690019004e40d800f80060042006c0030051001e001833e800b02e4001c003005e03ec002802f000601bc015873f029e019a002c02f000600ac393807c800700bc01f80e3005e00ac00180ab003602b401f80cb0f0a0e0c0688787000e04f407380050ae60032003c7cb0032004c007802f000602ac00d80ad1b5a00fc065860b13d2340c015885503ee20c4345814300920bdc033400580361f2c0028055005e009c009800f000602ac0568dad13da219c4f58cdd13c6312c1c18ff903c6039c025813900ce041c3a7817d0ace0124086800722ee4ca418683f5087e0b94a21836e803300bc002802700261aa4007801b015a36b44f58cdd13d232ac1c189e507fe39b441988350092016c0be8066800b003c01780030156006c0568dad007e032c305802b0f0a27b443389eb19ba0e0c0688005073e09740188cc7106a1e1c00c81f711ce04f40f1809e803303440ee81bf273600e2007c02f000602ac00d80ad1b5a00fc065860b0056278c3c2810913d226b44d9838301a200141cf807d026203ac5428ac51d12451c37381c111be00643c390a70cde0bac33680e7001e2f9c3068c6a803300bc001801b015a36b401f810913d226b403e8ac50196182c74491470382025446781310dce251454280eb13c626cc1c18157017a05da009c02f000602ac00d80ad1b5a00fc065860b00561e144f6886713d6263c66e838301a201a408f801306c20ae43c38019004e07dc15d894b027a172c1768ff88033006c056838301a209740188833106a1ed40f04013805e00ac01f80cb0212006c0568003015636b44f1878700d20ae41b08e5f13d226b44d98005073e01f40758097139e02540ce8047001e239449a803b054900363188c6a800f078c8ba8422800700bc00180830056001440d877f0195000e00d802f015a0e0c012804d0e0600fc065802b000a0e7c3fb89e313c2249460289e50006009c00380490af61a0c8e08ed31d4206dc6128de3018e0fd408380c9033a00341b78023126a11fc11c8219093a004a003c02f007e032c012802b009a1e1c02180070bb2001448480bb00661f0400c918b04b210146fb4043805e006c05683830fee27944f5898f01a201a408f80430cea3edc42a807680071d4401891c1190220cc024813500d21e84654806d1c2e000a026c03f004a006c01780ad070603ac3fb883112b227a43388683135a012409a886b0261010e017895900d100ce2ec8033000e006c00280bb034a270c00c81f30926283c3ec840500064a2c739404180160aea018c3f5006100fe40d80048037001400d881b00d500e604880a68007041400140378122257a01aced5000500ce84f8002806348f400140238122223200fc389000500761c580028037006c0178027005601bc01b90ff13c62784625801f003a010401880ab00ce0444602802b024e008c4f2811501b600fc2f28049145a4704341916507fa40dc440402381560984086804901ae4ca4011403180ce042c012401d805e007c015801b006e009c037801d0065008e35480d1000a206c06587850f0e074200ec49d015643fc4f08c0513d232ac4f18c4b024e00141cf801d004601f4086804921361b74612849903ee09d42a7895310de013c01a803122ca032444040358122012405580d1007235b40618449027622240ff8272806343fc03e909b0576255446f86a913da219c4f489ad13c626cc002839f0c8e206c0cb8191019603ac21190a705c6003a00fc003005e00ac00d8037004e43fc4f08c0501fa007c02080350be200c401fc0030716057c083811b22ca012201ac02f0036000c03480fd07164724500820d154a01247088d16803f001400f8033800600140c0802f00d232041fa8ed5003a01c2018c0030aaa4d52011c00307162a947a2811b01a601ea00fc00323920ad416e83df0101000602e8000803b000c3a78099080e4e1200dc025003600ac00e801f00ce1cfc3fa89e1180a000c04980ab0ae602c401f80490d06039200fc00300c20076001801b004a0e540938069003a32041fa8e751daa05ba00ec01b003a00aa00dc0250036007c01a800301261f2c09380b1007e00ca00fc0450037007c06080250f96049c01f80350046052c00d80308047000c01a8005007e472415a808707763b5c01187f5193a27a431481cf135a1e84154401b8ae6006a00fc003004a03e40a5849d04ba1f2c093803f24f6007c09b804305ae03b44b2828f015e03fc3418499201a0bd402b88ac808b0184001401d800601a407c80ab0f9600fc93d807d01de214c41a89e313c227ac1fe8c05131e007201fc003072a019201ac003072a1c8c855949e8063527c3fa89e319ca31d44f489ad19322d245978b4712f22d2c3cc8797119a0d8404b892110da04a200fca2716922d1c00f8b4316961fd433c807313d620d43cb898f08260ffc1fe855d0d7100be36c8004804b0604002401f96961c9c5a4401b98de00bc06f400980be000a002c0090036001401b83811d4d0016004800500360e0c09240058006006c0028cf7016e094491e8d0d089a) (ReplayFast.packedGroup 3 0x22c001802c8027004c00180190422005c1c6800f00060014003821706fe083c84d83c507f60f0c0c7801b08ae36cc08e87b70d12078c020401b800e001484d87990c6a18cc0444019800600641e2820f007a09c4045822900f20014003800304e215c410886dd0f2e426c1e2800f0ed6006c22b8db3195a1edc34689f913f627cc0ce840b101e2524196867708de139422484348037000c002800704221e5c138909b0f32190c0a08db30d1a1a2c15d401780060844107801b002e085c0068005000e000c11483c50786476c22b8db313fe1edc3dc8689027e010200bc003003608a400c83c50422007c1388003000a)) (q (ReplayFast.packedGroup 2 0x1c1078743001e00440bd86a90f2e08a4006862f0f96085c1bf804b209615244ae800b1a0601d2004c003003a00d40e38008802b09c46b6808d12ad003e00181ad00060f1400a82710356003a00ac0030026005c02880150021005e0018005078a005c10b8019071a0fec1bf80e100c5006604d8012802f) (ReplayFast.packedGroup 1 0x400180528003000400182fc80030014001800f04520034317820f00261c0c3e580110f063d1c0bd838d00020a340d7800700120052003c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460611 : (runProg 6 (evenMask 217) (s2460611,get4 s2460611 0) p2460611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  intro h32 h44 h54 h58 h59 h63 h64 h91 h114 h122 h123 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460611 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3096,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3881,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1549 63),Z2271⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z983,Z3970,Z983,Z983⟩,Z1772,Z2393⟩,⟨⟨Z468,Z3581,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u54 (R u6 Z1915 6) 54),(R Z2565 u58 58)⟩,⟨⟨(R Z631 u69 69),Z3754,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u32 Z1393 32),(R Z4148 u114 114),(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2081 57),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3912,Z860,Z860⟩,(R (R u32 Z1612 32) u64 64),(R Z2324 u105 105)⟩,⟨⟨(R u71 Z310 71),Z3433,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3992,Z1019,Z1019⟩,Z1803,(R Z2431 u127 127)⟩,⟨⟨(R u91 Z516 91),Z3623,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1210 u96 96),Z4082,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3780,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1429,Z2161,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3304,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z919 u27 27),Z3930,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1695,Z2346⟩,⟨⟨(R u1 Z373 1),Z3483,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z4008,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1835,Z2466⟩,⟨⟨Z554,Z3660,Z554,Z554⟩,⟨Z1290,Z4111,Z1290,Z1290⟩,(R u71 Z2004 71),Z2662⟩,⟨⟨(R u7 Z706 7),Z3820,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1484 32),(R (R Z2195 u44 44) u59 59),Z2839⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3328,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z954,Z3951,Z954,Z954⟩,(R Z1742 u114 114),Z2369⟩,⟨⟨Z428,Z3521,Z428,Z428⟩,⟨Z1110,Z4028,Z1110,Z1110⟩,(R Z1874 u5 5),(R u57 Z2496 57)⟩,⟨⟨Z578,Z3715,Z578,Z578⟩,⟨(R u91 Z1354 91),Z4129,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2048,(R Z2694 u114 114)⟩,⟨⟨(R u32 Z749 32),Z3858,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1514,Z2254,(R Z2907 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3100 u122 122) u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3898,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1584 u96 96) u127 127),Z2276⟩,⟨⟨(R u7 Z292 7),Z3388,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z990,Z3974,Z990,Z990⟩,Z1777,(R u63 Z2398 63)⟩,⟨⟨Z478,Z3595,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),Z2613⟩,⟨⟨(R u6 Z641 6),Z3759,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1403 91),Z4153,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2122,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3918,Z870,Z870⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3439,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z3996,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1821 u44 44),Z2435⟩,⟨⟨Z528,Z3633,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4086,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1973 7),Z2650⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1440,(R (R Z2167 u105 105) u122 122),(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z141,(R (R Z3314 u96 96) u127 127),Z141,Z141⟩,⟨(R u91 Z926 91),Z3934,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1701,Z2354⟩,⟨⟨(R u1 Z382 1),Z3500,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z4012,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1842,Z2471⟩,⟨⟨Z560,Z3670,Z560,Z560⟩,⟨(R Z1294 u58 58),(R Z4116 u114 114),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2019,Z2666⟩,⟨⟨(R u71 Z720 71),Z3827,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2205,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,Z3957,Z964,Z964⟩,Z1746,Z2377⟩,⟨⟨Z437,Z3546,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4034,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R u57 Z2503 57)⟩,⟨⟨Z596,Z3721,Z596,Z596⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4134,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,Z2059,(R Z2699 u114 114)⟩,⟨⟨(R u32 Z758 32),Z3862,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1526,Z2258,(R Z2911 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3104 u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1592 32),Z2283⟩,⟨⟨(R u7 Z296 7),Z3413,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3980,Z998,Z998⟩,Z1784,Z2409⟩,⟨⟨(R Z500 u27 27),Z3614,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u32 Z1172 32),Z4058,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3763,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1410 91),Z4158,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R (R Z2138 u44 44) u58 58),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3922,Z882,Z882⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4000,Z1037,Z1037⟩,Z1826,Z2450⟩,⟨⟨Z533,Z3644,Z533,Z533⟩,⟨Z1269,Z4103,Z1269,Z1269⟩,(R u7 Z1978 7),Z2654⟩,⟨⟨(R u7 Z691 7),Z3792,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),Z2181,Z2819⟩⟩,⟨⟨⟨Z164,Z3319,Z164,Z164⟩,⟨(R u91 Z933 91),Z3940,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1710,Z2358⟩,⟨⟨Z391,Z3508,Z391,Z391⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4020,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1849,Z2482⟩,⟨⟨Z567,Z3696,Z567,Z567⟩,⟨Z1312,Z4120,Z1312,Z1312⟩,Z2028,Z2680⟩,⟨⟨(R u71 Z727 71),Z3831,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1493 32),(R (R Z2219 u105 105) u123 123),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z974,Z3961,Z974,Z974⟩,Z1752,Z2382⟩,⟨⟨Z446,Z3559,Z446,Z446⟩,⟨(R u7 Z1127 7),Z4039,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1890,Z2545⟩,⟨⟨(R Z605 u5 5),Z3735,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1375,Z4138,Z1375,Z1375⟩,(R u57 Z2067 57),(R u54 Z2704 54)⟩,⟨⟨Z778,Z3868,Z778,Z778⟩,(R Z1531 u96 96),Z2262,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3906,Z849,Z849⟩,(R u32 Z1608 32),(R Z2300 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3424,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,Z1795,Z2415⟩,⟨⟨Z507,Z3618,Z507,Z507⟩,⟨Z1186,Z4078,Z1186,Z1186⟩,(R u70 Z1949 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z656,Z3774,Z656,Z656⟩,⟨Z1417,Z4163,Z1417,Z1417⟩,(R (R Z2143 u44 44) u58 58),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,(R Z3926 u114 114),Z898,Z898⟩,(R u65 Z1673 65),Z2341⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3470,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z4004,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1830,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3653,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1275,Z4107,Z1275,Z1275⟩,(R u71 Z1997 71),Z2658⟩,⟨⟨(R u7 Z700 7),Z3813,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1475 u89 89),(R (R Z2191 u44 44) u59 59),(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z190,Z3323,Z190,Z190⟩,⟨(R u91 Z942 91),Z3945,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1720,Z2362⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3514,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4024,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1860,Z2486⟩,⟨⟨Z574,Z3708,Z574,Z574⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4125 u114 114),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2038,Z2690⟩,⟨⟨Z735,Z3839,Z735,Z735⟩,Z1500,Z2250,Z2902⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,(R Z3965 u114 114),Z978,Z978⟩,Z1760,(R u63 Z2388 63)⟩,⟨⟨Z459,Z3566,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4043,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1903 u69 69),(R u54 Z2553 54)⟩,⟨⟨Z619,Z3743,Z619,Z619⟩,⟨Z1389,Z4143,Z1389,Z1389⟩,Z2075,Z2713⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,(R u32 Z1537 32),Z2266,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3097,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3895,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1550 63),Z2272⟩,⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,Z3971,Z984,Z984⟩,Z1773,(R u63 Z2394 63)⟩,⟨⟨Z469,Z3589,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2594⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,⟨(R u32 Z1394 32),(R Z4149 u114 114),(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2083 57),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u54 Z3178 54),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3915,Z863,Z863⟩,(R (R u32 Z1613 32) u64 64),Z2329⟩,⟨⟨(R u71 Z311 71),Z3434,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,Z1806,(R Z2432 u127 127)⟩,⟨⟨(R u91 Z519 91),Z3627,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R Z1213 u96 96),(R Z4083 u114 114),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨(R u70 Z673 70),Z3782,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R (R Z2164 u105 105) u122 122),Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3307,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z923 u27 27),Z3931,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1696,Z2348⟩,⟨⟨(R u1 Z376 1),Z3491,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z4009,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1837,Z2467⟩,⟨⟨Z556,Z3661,Z556,Z556⟩,⟨(R Z1291 u58 58),Z4113,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2005,Z2663⟩,⟨⟨Z709,Z3823,Z709,Z709⟩,(R u32 Z1485 32),(R Z2196 u59 59),Z2844⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3331,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z3952,Z957,Z957⟩,(R Z1743 u114 114),Z2371⟩,⟨⟨Z431,Z3522,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4029,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1875 u5 5),(R u57 Z2497 57)⟩,⟨⟨Z579,Z3716,Z579,Z579⟩,⟨(R u91 Z1356 91),Z4130,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2049,(R Z2695 u114 114)⟩,⟨⟨(R u32 Z751 32),Z3859,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1516,Z2255,(R Z2908 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3101 u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3899,Z814,Z814⟩,(R u32 Z1588 32),Z2277⟩,⟨⟨(R u7 Z293 7),Z3390,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z993,Z3975,Z993,Z993⟩,Z1778,(R u63 Z2399 63)⟩,⟨⟨Z481,Z3596,Z481,Z481⟩,⟨Z1158,Z4055,Z1158,Z1158⟩,(R u54 (R u6 Z1924 6) 54),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3760,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1404 91),Z4154,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2124,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3200,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3919,Z872,Z872⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨Z1031,Z3997,Z1031,Z1031⟩,(R Z1823 u44 44),Z2437⟩,⟨⟨Z529,Z3635,Z529,Z529⟩,⟨(R u57 Z1234 57),Z4087,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1442,(R (R Z2168 u105 105) u122 122),(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z161,(R (R Z3315 u96 96) u127 127),Z161,Z161⟩,⟨Z928,Z3935,Z928,Z928⟩,Z1704,Z2355⟩,⟨⟨(R u1 Z383 1),Z3501,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4015,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1846,Z2472⟩,⟨⟨Z561,Z3689,Z561,Z561⟩,⟨(R Z1295 u58 58),Z4117,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2022,Z2667⟩,⟨⟨(R u71 Z721 71),Z3828,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2214,Z2859⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z970,Z3958,Z970,Z970⟩,Z1748,Z2379⟩,⟨⟨Z440,Z3550,Z440,Z440⟩,⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨Z599,Z3722,Z599,Z599⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4135,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,Z2060,Z2700⟩,⟨⟨Z761,Z3863,Z761,Z761⟩,(R Z1528 u96 96),Z2259,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3903,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1593 32),Z2289⟩,⟨⟨(R u7 Z297 7),Z3415,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3981,Z999,Z999⟩,Z1786,Z2410⟩,⟨⟨(R u91 Z503 91),Z3615,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u32 Z1174 32),Z4059,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨(R u6 Z650 6),Z3764,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1411 91),Z4159,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R (R Z2140 u44 44) u58 58),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z894 u114 114),Z3923,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1656 1),Z2337⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3458,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,(R Z4001 u114 114),Z1043,Z1043⟩,Z1827,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z538,Z3645,Z538,Z538⟩,⟨Z1271,Z4104,Z1271,Z1271⟩,(R u71 Z1991 71),Z2655⟩,⟨⟨(R u7 Z694 7),Z3803,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),Z2183,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z187,Z3320,Z187,Z187⟩,⟨(R u91 Z935 91),Z3942,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1715,Z2359⟩,⟨⟨(R u65 Z396 65),Z3509,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1850,Z2483⟩,⟨⟨Z569,Z3697,Z569,Z569⟩,⟨(R Z1316 u89 89),Z4121,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2033,Z2681⟩,⟨⟨(R u71 Z729 71),Z3833,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1494 32),(R (R Z2220 u105 105) u123 123),Z2892⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z975,Z3962,Z975,Z975⟩,Z1754,Z2383⟩,⟨⟨Z450,Z3560,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4040,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),(R u54 Z2547 54)⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,⟨(R u32 Z1386 32),(R Z4140 u114 114),(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u57 Z2070 57),(R u54 Z2706 54)⟩,⟨⟨(R Z786 u96 96),Z3873,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1533 u96 96),Z2263,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3907,Z854,Z854⟩,(R (R u32 Z1609 32) u64 64),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3425,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3987,Z1003,Z1003⟩,Z1798,Z2419⟩,⟨⟨(R u91 Z510 91),Z3619,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1193,Z4079,Z1193,Z1193⟩,(R Z1952 u118 118),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3775,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1421,Z4165,Z1421,Z1421⟩,Z2154,(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3927,Z902,Z902⟩,(R u65 Z1679 65),Z2342⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3472,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z4005,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1831,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3654,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1277,Z4108,Z1277,Z1277⟩,(R u71 Z2000 71),Z2659⟩,⟨⟨(R u7 Z701 7),Z3816,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,(R Z2192 u44 44),Z2829⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3324,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z3946,Z947,Z947⟩,Z1721,Z2366⟩,⟨⟨Z421,Z3515,Z421,Z421⟩,⟨(R u70 Z1097 70),(R Z4025 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1863,Z2487⟩,⟨⟨Z575,Z3710,Z575,Z575⟩,⟨(R (R Z1320 u89 89) u122 122),Z4126,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2042,Z2691⟩,⟨⟨Z739,Z3840,Z739,Z739⟩,Z1506,Z2251,Z2903⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3967,Z980,Z980⟩,Z1763,Z2389⟩,⟨⟨Z460,Z3568,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1904 u69 69),(R u54 Z2554 54)⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1390,Z4144,Z1390,Z1390⟩,(R u57 Z2076 57),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 (R u32 Z1538 32) 63),Z2267,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),Z3896,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1571 91),Z2273⟩,⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z3972,Z986,Z986⟩,Z1774,Z2395⟩,⟨⟨Z472,Z3591,Z472,Z472⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),Z2600⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1395,(R Z4150 u114 114),Z1395,Z1395⟩,Z2086,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3916,Z866,Z866⟩,Z1640,Z2330⟩,⟨⟨(R u71 Z312 71),Z3436,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3994,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1811,(R Z2433 u127 127)⟩,⟨⟨Z522,Z3629,Z522,Z522⟩,⟨(R u57 Z1223 57),Z4084,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1968 7),Z2648⟩,⟨⟨(R u70 Z674 70),Z3783,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R Z2165 u105 105),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3312 u96 96) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z924 u27 27),Z3932,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1698,Z2351⟩,⟨⟨(R u1 Z377 1),Z3495,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4010,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1839,Z2469⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,⟨(R Z1292 u58 58),Z4114,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2011,Z2664⟩,⟨⟨(R u71 Z714 71),Z3824,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2201,Z2845⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3333,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z958,Z3955,Z958,Z958⟩,(R Z1744 u114 114),Z2372⟩,⟨⟨Z433,Z3524,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4030,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1876 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z580,Z3718,Z580,Z580⟩,⟨(R u91 Z1365 91),Z4132,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2051,(R Z2696 u114 114)⟩,⟨⟨Z752,Z3860,Z752,Z752⟩,Z1517,Z2256,(R Z2909 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3102 u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3900,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1589 32),Z2278⟩,⟨⟨(R u7 Z294 7),Z3408,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z994,Z3976,Z994,Z994⟩,Z1780,(R u63 Z2401 63)⟩,⟨⟨(R Z495 u27 27),Z3602,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1163,(R Z4056 u114 114),Z1163,Z1163⟩,(R u54 (R u6 Z1925 6) 54),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3761,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1405 91),Z4155,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2126,(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3210 u118 118) u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3920,Z873,Z873⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,(R Z1824 u44 44),Z2439⟩,⟨⟨Z530,Z3641,Z530,Z530⟩,⟨(R u57 Z1235 57),Z4088,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1976 7),Z2652⟩,⟨⟨Z686,Z3789,Z686,Z686⟩,Z1445,(R Z2169 u122 122),(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z162,Z3317,Z162,Z162⟩,⟨(R u91 Z929 91),Z3936,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1705,Z2356⟩,⟨⟨(R u1 Z385 1),Z3503,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4016,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1847,Z2473⟩,⟨⟨Z563,Z3690,Z563,Z563⟩,⟨Z1306,Z4118,Z1306,Z1306⟩,Z2023,Z2678⟩,⟨⟨(R u71 Z723 71),Z3829,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,(R (R Z2217 u105 105) u123 123),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3959,Z972,Z972⟩,Z1749,Z2380⟩,⟨⟨Z442,Z3555,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,(R u57 Z2506 57)⟩,⟨⟨(R Z601 u5 5),Z3724,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4136,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2061,(R u54 Z2701 54)⟩,⟨⟨Z769,Z3864,Z769,Z769⟩,(R Z1529 u96 96),Z2260,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3904,Z845,Z845⟩,(R u32 Z1595 32),(R Z2297 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3417,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1789,Z2412⟩,⟨⟨Z504,Z3616,Z504,Z504⟩,⟨(R u32 Z1178 32),Z4060,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1944 70),Z2630⟩,⟨⟨(R u6 Z651 6),Z3771,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1415,Z4160,Z1415,Z1415⟩,(R (R Z2141 u44 44) u58 58),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z896 u114 114),Z3924,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1661,Z2339⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3467,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),(R Z4002 u114 114),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1828,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z539,Z3651,Z539,Z539⟩,⟨Z1272,Z4105,Z1272,Z1272⟩,(R u71 Z1993 71),Z2656⟩,⟨⟨(R u7 Z695 7),Z3810,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),Z2185,(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z188,Z3321,Z188,Z188⟩,⟨Z937,Z3943,Z937,Z937⟩,Z1716,Z2360⟩,⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1851,Z2484⟩,⟨⟨Z570,Z3701,Z570,Z570⟩,⟨(R (R Z1317 u89 89) u122 122),Z4123,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2034,Z2682⟩,⟨⟨(R u71 Z730 71),Z3835,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1496 32),(R Z2221 u123 123),Z2893⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z976,Z3963,Z976,Z976⟩,Z1757,(R u63 Z2385 63)⟩,⟨⟨Z451,Z3563,Z451,Z451⟩,⟨(R u7 Z1130 7),(R Z4041 u114 114),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),(R u54 Z2548 54)⟩,⟨⟨Z613,Z3741,Z613,Z613⟩,⟨(R u32 Z1387 32),Z4141,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u57 Z2072 57),(R u54 Z2707 54)⟩,⟨⟨(R Z789 u96 96),Z3874,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1534,Z2264,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3908,Z856,Z856⟩,(R (R u32 Z1610 32) u64 64),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3427,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3988,Z1004,Z1004⟩,Z1799,Z2421⟩,⟨⟨(R u91 Z512 91),Z3620,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1196,Z4080,Z1196,Z1196⟩,Z1958,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3776,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1427 u96 96),Z2156,(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3301,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3928,Z905,Z905⟩,(R (R Z1687 u105 105) u113 113),Z2343⟩,⟨⟨Z368,Z3475,Z368,Z368⟩,⟨(R Z1056 u69 69),Z4006,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1832,Z2463⟩,⟨⟨(R Z552 u44 44),Z3656,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1283,Z4109,Z1283,Z1283⟩,(R u71 Z2002 71),Z2660⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1482 32),(R (R Z2193 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3325,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3947,Z951,Z951⟩,Z1724,Z2367⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,(R u57 Z2490 57)⟩,⟨⟨Z576,Z3712,Z576,Z576⟩,⟨(R Z1321 u122 122),Z4127,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2043,Z2692⟩,⟨⟨(R u32 Z745 32),Z3841,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1512,Z2252,Z2904⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3968,Z981,Z981⟩,Z1768,(R u63 Z2390 63)⟩,⟨⟨Z463,Z3569,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1905,Z2557⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1391,Z4145,Z1391,Z1391⟩,(R u57 Z2078 57),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u1 Z798 1),Z3878,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 (R u32 Z1543 32) 63),Z2268,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3099 u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z809 1),Z3897,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1572 91),Z2274⟩,⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z987,Z3973,Z987,Z987⟩,Z1775,(R u63 Z2396 63)⟩,⟨⟨Z474,Z3593,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u54 (R u6 Z1921 6) 54),Z2606⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1399 u27 27),(R Z4151 u114 114),(R Z1399 u27 27),(R Z1399 u27 27)⟩,Z2117,(R u54 Z2760 54)⟩⟩,⟨⟨⟨Z35,(R u125 Z3187 125),Z35,Z35⟩,⟨Z868,Z3917,Z868,Z868⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3995,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1820 u44 44),(R Z2434 u127 127)⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4085,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1971 7),Z2649⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1436,(R (R Z2166 u105 105) u122 122),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3313 u96 96) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3933,Z925,Z925⟩,Z1699,Z2353⟩,⟨⟨(R u1 Z379 1),Z3498,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4011,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1841,Z2470⟩,⟨⟨Z559,Z3666,Z559,Z559⟩,⟨(R Z1293 u58 58),Z4115,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2016,Z2665⟩,⟨⟨(R u71 Z717 71),Z3825,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2203,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z3956,Z963,Z963⟩,(R Z1745 u114 114),Z2374⟩,⟨⟨Z434,Z3545,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1879,(R u57 Z2502 57)⟩,⟨⟨Z590,Z3719,Z590,Z590⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z4133 u114 114),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,Z2054,(R Z2697 u114 114)⟩,⟨⟨(R u32 Z755 32),Z3861,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1525,Z2257,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3103 u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1590 32),Z2280⟩,⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z3979,Z995,Z995⟩,Z1783,Z2404⟩,⟨⟨(R Z498 u27 27),Z3613,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨(R u32 Z1168 32),Z4057,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1935 70),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3762,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1409 91),Z4156,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2135,(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z3231 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3921,Z876,Z876⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3999,Z1035,Z1035⟩,(R Z1825 u44 44),Z2444⟩,⟨⟨Z532,Z3642,Z532,Z532⟩,⟨(R Z1237 u27 27),Z4102,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1977 7),Z2653⟩,⟨⟨(R u7 Z688 7),Z3791,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2170,Z2818⟩⟩,⟨⟨⟨Z163,Z3318,Z163,Z163⟩,⟨Z931,Z3939,Z931,Z931⟩,Z1707,Z2357⟩,⟨⟨(R u1 Z386 1),Z3505,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4018,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1848,Z2477⟩,⟨⟨Z565,Z3692,Z565,Z565⟩,⟨Z1307,Z4119,Z1307,Z1307⟩,Z2025,Z2679⟩,⟨⟨(R u71 Z726 71),Z3830,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1492 32),(R Z2218 u105 105),(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z3960,Z973,Z973⟩,Z1751,Z2381⟩,⟨⟨Z443,Z3557,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4038,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1889,Z2511⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4137,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,Z2063,(R u54 Z2703 54)⟩,⟨⟨Z772,Z3866,Z772,Z772⟩,(R Z1530 u96 96),Z2261,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3905,Z847,Z847⟩,(R u32 Z1601 32),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3422,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,Z1794,Z2413⟩,⟨⟨(R u91 Z506 91),Z3617,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u32 Z1181 32),Z4061,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨(R u6 Z653 6),Z3773,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1416,Z4162,Z1416,Z1416⟩,(R Z2142 u58 58),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z897 u114 114),(R Z3925 u114 114),(R Z897 u114 114),(R Z897 u114 114)⟩,(R u65 Z1670 65),Z2340⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3469,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4003,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1829,(R Z2459 u64 64)⟩,⟨⟨Z548,Z3652,Z548,Z548⟩,⟨Z1274,(R Z4106 u114 114),Z1274,Z1274⟩,(R u71 Z1994 71),Z2657⟩,⟨⟨(R u7 Z697 7),Z3811,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),Z2188,(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z189,Z3322,Z189,Z189⟩,⟨(R u91 Z939 91),Z3944,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1718,Z2361⟩,⟨⟨(R u65 Z405 65),Z3512,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4023,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,Z2485⟩,⟨⟨Z572,Z3707,Z572,Z572⟩,⟨(R (R Z1318 u89 89) u122 122),Z4124,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2035,Z2683⟩,⟨⟨(R u71 Z732 71),Z3837,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1497 32),(R (R Z2222 u105 105) u123 123),Z2894⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z977,Z3964,Z977,Z977⟩,Z1758,Z2387⟩,⟨⟨Z457,Z3564,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1902 u69 69),Z2551⟩,⟨⟨Z618,Z3742,Z618,Z618⟩,⟨(R u32 Z1388 32),Z4142,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u57 Z2074 57),Z2712⟩,⟨⟨(R Z790 u96 96),Z3875,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1536 32),Z2265,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u125 Z3155 125) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3911,Z858,Z858⟩,(R (R u32 Z1611 32) u64 64),(R u125 Z2305 125)⟩,⟨⟨(R u71 Z309 71),Z3432,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3991,Z1013,Z1013⟩,Z1800,(R Z2429 u127 127)⟩,⟨⟨Z513,Z3621,Z513,Z513⟩,⟨Z1202,Z4081,Z1202,Z1202⟩,(R u7 Z1962 7),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3778,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2158,(R u54 Z2779 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3302,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3929,Z911,Z911⟩,Z1693,Z2345⟩,⟨⟨(R u1 Z370 1),Z3479,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,Z1834,Z2464⟩,⟨⟨(R Z553 u44 44),Z3658,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1286,Z4110,Z1286,Z1286⟩,(R u71 Z2003 71),Z2661⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1483 32),(R (R Z2194 u44 44) u59 59),Z2838⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z3948,Z952,Z952⟩,Z1730,Z2368⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,⟨(R Z1105 u118 118),Z4027,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1869,(R u57 Z2493 57)⟩,⟨⟨Z577,Z3713,Z577,Z577⟩,⟨(R u91 Z1353 91),Z4128,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2045,Z2693⟩,⟨⟨Z746,Z3854,Z746,Z746⟩,Z1513,Z2253,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z3969,Z982,Z982⟩,Z1769,(R u63 Z2392 63)⟩,⟨⟨Z466,Z3570,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),(R u54 Z2560 54)⟩,⟨⟨(R Z630 u69 69),Z3753,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u32 Z1392 32),(R Z4147 u114 114),(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2080 57),(R u54 Z2754 54)⟩,⟨⟨(R u1 Z800 1),Z3879,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u63 (R u32 Z1544 32) 63),Z2269,Z3095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460611 ok2460611)
