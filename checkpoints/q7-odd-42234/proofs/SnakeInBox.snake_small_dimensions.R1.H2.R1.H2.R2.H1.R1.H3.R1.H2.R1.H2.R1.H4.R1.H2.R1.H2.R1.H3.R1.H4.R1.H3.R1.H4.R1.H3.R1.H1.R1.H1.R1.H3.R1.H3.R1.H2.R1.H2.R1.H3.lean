import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293443) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 16912621692) (lf 57727112241189) (lf 57727112241189)) (lf 35738356244511) (lf 139103053717709)) (node (node (lf 927837191354318982) (lf 3408183) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 138552693194836) (lf 4228243495) (lf 4228243495)) (lf 13624713411) (lf 130307497681093)) (node (node (lf 84628054252196339615170568) (lf 3424615) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916265447573) (lf 13758980293) (lf 68726792429613)) (node (node (lf 10625612834976808796176) (lf 14630821978) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1116994424628740264) (lf 6376022039) (lf 1859763))) (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 100066832859176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117051) (lf 17114587295)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 139654889193596) (lf 35737416622121) (lf 35737416622121)) (lf 97926681115943859833552900) (lf 196819964198950)) (node (node (lf 120407194820755) (lf 3424627) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835947558) (lf 7449862223) (lf 16980484301)) (node (node (lf 11476983971) (lf 1105944) (lf 11476983971) (lf 11476983971)) (lf 102816351084699) (lf 8120901657) (lf 136905708208312))) (node (node (node (lf 79174032212100) (lf 3244315) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751483038) (lf 122060556402848)) (node (node (lf 46732801187861) (lf 3342673) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 1477237858288402440) (lf 16712016041)) (node (node (lf 12684861595) (lf 3441021) (lf 12684861595) (lf 12684861595)) (lf 35737953558581) (lf 696403) (lf 16040943791)) (node (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977645) (lf 121510733373595) (lf 14020088513050138345532))) (node (node (node (lf 918828892453732484) (lf 3522857) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 106115557171377) (lf 15369789603)) (node (node (lf 2080579607) (lf 3490139) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 6375858207) (lf 1187973) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 46734814781461) (lf 130857723298000)) (node (node (lf 2751782947) (lf 12215001142) (lf 2751782947) (lf 2751782947)) (lf 139100906021021) (lf 12839352759550854397980) (lf 140204243271902)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 12080021528) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956087) (lf 6376087631)) (node (node (lf 401425) (lf 3522871) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 15235375299) (lf 128108474179749)) (node (node (lf 32437673631771) (lf 3359083) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571348) (lf 14832771277) (lf 15906726117)) (node (node (lf 864779649745649808) (lf 15704563818) (lf 864779649745649808) (lf 864779649745649808)) (lf 94905178124558541550665754) (lf 188022797303830) (lf 16712130743))) (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 119858042454056) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117039) (lf 14967087321)) (node (node (lf 10403111059) (lf 3375433) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 125908377247941) (lf 860261)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579116744491030) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 8338730055520019054755) (lf 12080701492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 52233044189259) (lf 8389615707))) (node (node (node (lf 237573) (lf 3178785) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 102266795671606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356260897) (lf 1859683)) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 58829979639883) (lf 61030211084331)) (node (node (lf 14832378013) (lf 3359103) (lf 14832378013) (lf 14832378013)) (lf 35737953558569) (lf 745555) (lf 140203773485231)) (node (node (lf 125906229436579) (lf 16644104312) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311901) (lf 999920078253867162) (lf 16980345020))) (node (node (node (lf 385055) (lf 3440943) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 7121298999747529801888) (lf 1876069)) (node (node (lf 3691241495) (lf 3244383) (lf 3691241495) (lf 3691241495)) (lf 33538661834773) (lf 1053955576194228418) (lf 1071986469458690250)) (node (node (lf 12819112095) (lf 11275378728) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 12544182333624451366932) (lf 129757943038128)) (node (node (lf 3691372583) (lf 12886089792) (lf 3691372583) (lf 3691372583)) (lf 139101174472877) (lf 16980353243) (lf 1148553160883421374)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 14227767320) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705583) (lf 69825364451359)) (node (node (lf 1450129) (lf 3506491) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (lf 6778560579) (lf 1062975421309026468)) (node (node (lf 10404224882845128286226) (lf 3244397) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 15906611405) (lf 139104127639781)) (node (node (lf 6644080675) (lf 16912523388) (lf 6644080675) (lf 6644080675)) (lf 105016045559987) (lf 8120901717) (lf 8120901689))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866551) (lf 14967054497)) (node (node (lf 1220629) (lf 3539273) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 8412670172895966150788) (lf 860201)) (node (node (lf 1946378261) (lf 3473785) (lf 1946378261) (lf 1946378261)) (lf 135802505322663) (lf 16040845519) (lf 7449960495)) (node (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026797) (lf 104576584825608357357961242) (lf 8523833403))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 125356540198966) (lf 3020251173) (lf 3020251173)) (lf 4362575905) (lf 6778806307)) (node (node (lf 810733704834072708) (lf 3408215) (lf 810733704834072708) (lf 810733704834072708)) (lf 12148170915) (lf 12175328519692063703115) (lf 58830516477995)) (node (node (lf 8117414157133615939732) (lf 3473791) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136297) (lf 6107586579) (lf 16040960177)) (node (node (lf 125906229502117) (lf 17046757502) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187765) (lf 1810525) (lf 8523735135))) (node (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 128655746220096) (lf 1433647) (lf 1433647)) (lf 869299194036617376) (lf 57731139018789)) (node (node (lf 100065692762246) (lf 3375461) (lf 100065692762246) (lf 100065692762246)) (lf 11363464596172608782356) (lf 7315497035) (lf 1071985919098699946)) (node (node (lf 14966579355) (lf 12214902838) (lf 14966579355) (lf 14966579355)) (lf 136902151184567) (lf 121510599237781) (lf 811091)) (node (node (lf 100617059377319) (lf 14630920282) (lf 100617059377319) (lf 100617059377319)) (lf 7084401006900703232156) (lf 121510733455517) (lf 8389599297)))) (node (node (node (node (lf 873787397950718084) (lf 3195149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 16643981336) (lf 101716705222821) (lf 101716705222821)) (lf 96114251527134608588390430) (lf 14967070927)) (node (node (lf 1812111379) (lf 3309887) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 138554169589866) (lf 16040452263) (lf 16040452263)) (lf 5704884293) (lf 196819964199010)) (node (node (lf 102814874558611) (lf 3342703) (lf 102814874558611) (lf 102814874558611)) (lf 34638307680295) (lf 6376005711) (lf 139104127639725)) (node (node (lf 87650737709102135901454371) (lf 1187847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399583387) (lf 8120901657) (lf 136905775325369))) (node (node (node (lf 1368199) (lf 3408153) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 105565196386356) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833759) (lf 14832771233)) (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 5973254153) (lf 8121032745)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 9076626847213796245654) (lf 14027448525) (lf 8523735087)) (node (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 122610379350219) (lf 2072701))) (node (node (node (lf 1679493) (lf 3375401) (lf 1679493) (lf 1679493)) (node (lf 7315365933) (lf 139650191573046) (lf 7315365933) (lf 7315365933)) (lf 106115691421857) (lf 7181459523)) (node (node (lf 1237015) (lf 3539287) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 120410282221763) (lf 109412288176132714901618730)) (node (node (lf 2080595991) (lf 1106053) (lf 2080595991) (lf 2080595991)) (lf 66524816023605) (lf 14698569923) (lf 15906709713)) (node (node (lf 8412526040113556504708) (lf 11275477032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 68725718605901) (lf 140204310388959))) (node (node (node (lf 1695879) (lf 3473717) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 6644342851) (lf 13134568224772871192612)) (node (node (lf 31337759301653) (lf 3506533) (lf 31337759301653) (lf 31337759301653)) (lf 103916265447603) (lf 6241755205) (lf 59930565189677)) (node (node (lf 8191210140627843104918) (lf 12885991488) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 990910679573217428) (lf 2023651)) (node (node (lf 819750800968704134) (lf 15704662122) (lf 819750800968704134) (lf 819750800968704134)) (lf 9298010295745849426076) (lf 16980353237) (lf 3195139))))) (node (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 31338833174537) (lf 17046683665) (lf 31338833174537) (lf 31338833174537)) (lf 69823350956091) (lf 139103053717661)) (node (node (lf 1187857) (lf 3424567) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (lf 15235326147) (lf 125909316706469)) (node (node (lf 84628054252200188107210760) (lf 3457383) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973625493) (lf 14832738507) (lf 13429720636300764741676)) (node (node (lf 10805829789) (lf 15301640197) (lf 10805829789) (lf 10805829789)) (lf 1116998273120780456) (lf 188022797303890) (lf 1728691))) (node (node (node (lf 565253) (lf 3162383) (lf 565253) (lf 565253)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372719) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3457347) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 117111747289283) (lf 196819964149798)) (node (node (lf 120409073901723) (lf 3473779) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579666835947542) (lf 12322920488879407095882) (lf 16980484269)) (node (node (lf 12013854883) (lf 11274616839) (lf 12013854883) (lf 12013854883)) (lf 855787295844221098) (lf 16711885013) (lf 136904768684216))) (node (node (node (lf 237585) (lf 3277083) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588483047582) (lf 122060556337312)) (node (node (lf 83417800140907063963435012) (lf 3375445) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959873587) (lf 12101532535098593280008) (lf 136355080077480)) (node (node (lf 14832345243) (lf 3473789) (lf 14832345243) (lf 14832345243)) (lf 31339772813353) (lf 6107603027) (lf 17114718415)) (node (node (lf 125905424130211) (lf 15704342535) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977629) (lf 122610245066955) (lf 139104127525053))) (node (node (node (lf 253969) (lf 3162411) (lf 253969) (lf 253969)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 106115557171361) (lf 15772442819)) (node (node (lf 3691192343) (lf 3539291) (lf 3691192343) (lf 3691192343)) (lf 31339638579237) (lf 129207314800843) (lf 131407411962027)) (node (node (lf 86441664369572614550798358) (lf 196613) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524816023593) (lf 48933972254741) (lf 130857723297968)) (node (node (lf 3154452519) (lf 12482723857) (lf 3154452519) (lf 3154452519)) (lf 106115557138605) (lf 12839492372788972978204) (lf 140204243271870)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 12214255640) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 34638576148527) (lf 8523604059)) (node (node (lf 663569) (lf 3359035) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 8338874188302428700867) (lf 1062977070778040516)) (node (node (lf 50031738724379) (lf 3391851) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 15906513101) (lf 16980484331)) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (lf 94905178124558541550600218) (lf 188022797254678) (lf 17114783927))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 58827831894059) (lf 125355600674856) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117023) (lf 14967087313)) (node (node (lf 14161207443) (lf 3408201) (lf 14161207443) (lf 14161207443)) (lf 11879702697) (lf 954875284410613892) (lf 7047258153)) (node (node (lf 981886983952629915) (lf 3375481) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091763) (lf 14966972619) (lf 1957999)) (node (node (lf 1351717) (lf 12214255623) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 51133398278171) (lf 8389615675))) (node (node (node (lf 368645) (lf 3211553) (lf 368645) (lf 368645)) (node (lf 1053944579064430763) (lf 105565330604086) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4362592317) (lf 827491)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (lf 35737953558553) (lf 680003) (lf 1144045712696787118)) (node (node (lf 99517413531813) (lf 16912449543) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 999920078253801626) (lf 139104060407996))) (node (node (node (lf 647199) (lf 3178801) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 116561118134336) (lf 15906218149) (lf 15906218149)) (lf 869299194305118384) (lf 59930162520133)) (node (node (lf 84022336846697872777953286) (lf 3318163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 29140480991253) (lf 1053962173398212802) (lf 1071986469458690218)) (node (node (lf 14966595743) (lf 12080021509) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 88858040197222780681601030) (lf 14227767313) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472861) (lf 14832853149) (lf 8523849849)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 14630469656) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 8523604047)) (node (node (lf 1712273) (lf 3522875) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 138553766936676) (lf 12819226795) (lf 12819226795)) (lf 46734412128323) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3309933) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772796951) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 2886000675) (lf 17046683653) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 5973385241) (lf 1693419987324829752))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 139649252048936) (lf 96218878664867) (lf 96218878664867)) (lf 140200551866543) (lf 14966988961)) (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (lf 12953460909) (lf 1026937276964839556) (lf 8121032805)) (node (node (lf 2214830101) (lf 3506553) (lf 2214830101) (lf 2214830101)) (lf 7010591510958326464662) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 29140078370853) (lf 12885426183) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026781) (lf 104576584825608357357895706) (lf 8255266907))) (node (node (node (lf 1679505) (lf 3309861) (lf 1679505) (lf 1679505)) (node (lf 4094009387) (lf 128655075131446) (lf 4094009387) (lf 4094009387)) (lf 96716463925156082222497824) (lf 876643)) (node (node (lf 954848892909928580) (lf 3424599) (lf 954848892909928580) (lf 954848892909928580)) (lf 12148170899) (lf 113813212455107) (lf 109412288176133265261609034)) (node (node (lf 1302559) (lf 3178881) (lf 1302559) (lf 1302559)) (lf 66524279136281) (lf 14698586323) (lf 16040927441)) (node (node (lf 6641602578041397330052) (lf 196625) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187757) (lf 51133398294605) (lf 8523735103))) (node (node (node (lf 1695889) (lf 3375413) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (lf 869298094524989600) (lf 13134568226422340206660)) (node (node (lf 100066162565254) (lf 3391845) (lf 100066162565254) (lf 100066162565254)) (lf 11363446580124630417428) (lf 5436448837) (lf 1941613)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 119311307415701) (lf 811059)) (node (node (lf 100617059360931) (lf 15301640209) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 139103053766861) (lf 211114689265728)))) (node (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 16912449560) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405495) (lf 17114587355)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 139653681234026) (lf 16040583343) (lf 16040583343)) (lf 6778626117) (lf 1612349146718289958)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680279) (lf 7449747535) (lf 16980484325)) (node (node (lf 11208532131) (lf 1105937) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 8120901717) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3473689) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 7084410014100092207262) (lf 14564335777)) (node (node (lf 29139004497941) (lf 3359055) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 1477237858288402500) (lf 16712016101)) (node (node (lf 85837127663781805736280084) (lf 3375485) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076653869361651826838) (lf 1712335) (lf 13503584176538449985582)) (node (node (lf 88253503491431971867082756) (lf 14630469639) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860085) (lf 122610379350171) (lf 8389615725))) (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 106115691389105) (lf 7181459491)) (node (node (lf 30238247673875) (lf 3359067) (lf 30238247673875) (lf 30238247673875)) (lf 12550824099) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 6375596059) (lf 139269) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 14698569875) (lf 15906709681)) (node (node (lf 8412526040113757855876) (lf 12080021521) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 68725718605853) (lf 140204310388927))) (node (node (node (lf 1433759) (lf 3506485) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (lf 6644392003) (lf 13134568226422339960868)) (node (node (lf 31338296188951) (lf 3539301) (lf 31338296188951) (lf 31338296188951)) (lf 101716973740197) (lf 7315497029) (lf 68726792478797)) (node (node (lf 1318945) (lf 14227767301) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 972894631594852500) (lf 2023635)) (node (node (lf 819750800901554310) (lf 16643981329) (lf 819750800901554310) (lf 819750800901554310)) (lf 9298023808193998979228) (lf 14832803997) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 17046839422) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356211759) (lf 9298154428528259072156)) (node (node (lf 139273) (lf 3473719) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (lf 15235342531) (lf 130307766132933)) (node (node (lf 84628054252200188107194376) (lf 3506535) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103915996881045) (lf 15906480331) (lf 13429788191944845393964)) (node (node (lf 12953329823) (lf 15301910628) (lf 12953329823) (lf 12953329823)) (lf 1531963) (lf 1540282755513466902) (lf 135255098540210))) (node (node (node (lf 1122437) (lf 3211535) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 105564391079976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372703) (lf 140202699612319)) (node (node (lf 12013707411) (lf 3490115) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 125907840311491) (lf 1908841)) (node (node (lf 120409073868947) (lf 3506547) (lf 120409073868947) (lf 120409073868947)) (lf 11437233557518980268054) (lf 14027448523) (lf 139104127590605)) (node (node (lf 15235080355) (lf 11275395112) (lf 15235080355) (lf 15235080355)) (lf 855787295844221082) (lf 16644776148) (lf 8523849851))) (node (node (node (lf 368657) (lf 3490077) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 9371806279240076607646) (lf 122060287901856)) (node (node (lf 83418980732527781374738436) (lf 3391829) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691405347) (lf 1663051) (lf 1925227)) (node (node (lf 10805813397) (lf 3506557) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 5704933443) (lf 17114718383)) (node (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311925) (lf 122610245001371) (lf 16980476124))) (node (node (node (lf 385041) (lf 3244331) (lf 385041) (lf 385041)) (node (lf 12685025453) (lf 136351925076026) (lf 12685025453) (lf 12685025453)) (lf 106115557105825) (lf 15772442787)) (node (node (lf 30238650327059) (lf 3277149) (lf 30238650327059) (lf 30238650327059)) (lf 31339638579221) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 10805829787) (lf 1089560) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 12544200349672429731908) (lf 130857723101360)) (node (node (lf 3691323431) (lf 12483436602) (lf 3691323431) (lf 3691323431)) (lf 106115557138589) (lf 14832853205) (lf 140204243140798)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 12482723864) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 34638576148511) (lf 6376087583)) (node (node (lf 1187977) (lf 3391803) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 1062977070778040484)) (node (node (lf 50031738740763) (lf 3441003) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 14832738501) (lf 15906726093)) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (lf 94905178115550791936065562) (lf 1777753) (lf 139654621749430))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309487) (lf 14967087265)) (node (node (lf 12013756563) (lf 3457353) (lf 12013756563) (lf 12013756563)) (lf 12953460911) (lf 1026932878448541828) (lf 991337)) (node (node (lf 981886983952621714) (lf 3408249) (lf 981886983952621714) (lf 981886983952621714)) (lf 135802505339063) (lf 16040714443) (lf 8523735147)) (node (node (lf 29139809902627) (lf 12214919222) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 52232909905947) (lf 8523833451))) (node (node (node (lf 9887797121271134814212) (lf 3359011) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064422562) (lf 116560447045686) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738356162593) (lf 7181475939)) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 12175256455500821782594) (lf 59930565173291)) (node (node (lf 14832345237) (lf 3408255) (lf 14832345237) (lf 14832345237)) (lf 66524816023607) (lf 679955) (lf 16040960233)) (node (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 990912328639266970) (lf 139104060407996))) (node (node (node (lf 9961593105864873607174) (lf 3211569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 119859653066816) (lf 15906349229) (lf 15906349229)) (lf 869299194305118368) (lf 59930162520101)) (node (node (lf 819742003734659206) (lf 3342687) (lf 819742003734659206) (lf 819742003734659206)) (lf 31339638464533) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 12080685108) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 12544200349672429617172) (lf 1007699)) (node (node (lf 96218610196643) (lf 14228267092) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 121510733455565) (lf 8523849793)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 15301640216) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672815) (lf 8523603999)) (node (node (lf 1204243) (lf 3195197) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 55530505150531) (lf 7449944103)) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930775) (lf 1695823) (lf 130307900350637)) (node (node (lf 3422871587) (lf 17046741118) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 991321) (lf 136905775456473))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 100067638165556) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866527) (lf 14832836817)) (node (node (lf 46730922074131) (lf 3195211) (lf 46730922074131) (lf 46730922074131)) (lf 12953460905) (lf 13356253318) (lf 66527500738601)) (node (node (lf 4093878293) (lf 3539321) (lf 4093878293) (lf 4093878293)) (lf 9076653869361651925158) (lf 1712209) (lf 69826438324271)) (node (node (lf 55528357437477) (lf 12886007872) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 104576584816600607743361050) (lf 8255266875))) (node (node (node (lf 1286277) (lf 3211559) (lf 1286277) (lf 1286277)) (node (lf 3288703013) (lf 136351656640566) (lf 3288703013) (lf 3288703013)) (lf 106115691421881) (lf 811075)) (node (node (lf 954862087049461892) (lf 3473751) (lf 954862087049461892) (lf 954862087049461892)) (lf 12550856883) (lf 120410416455883) (lf 109412288176133265261609002)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 35737953542185) (lf 14295916739) (lf 16040927409)) (node (node (lf 8412490009117514285188) (lf 1187864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187741) (lf 68725718605909) (lf 8523604031))) (node (node (node (lf 1302663) (lf 3391797) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 138551351017536) (lf 3288719399) (lf 3288719399)) (lf 1597507) (lf 13134568226422340206628)) (node (node (lf 819742003734659206) (lf 3424613) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363464594523139899412) (lf 6241787981) (lf 68726792478821)) (node (node (lf 14966579351) (lf 12483338298) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 121510330671253) (lf 679987)) (node (node (lf 783718705347707014) (lf 15302008932) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298023808194401697948) (lf 139103053766813) (lf 3162371)))) (node (node (node (node (lf 73733) (lf 3260685) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 17046683672) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 14967070879)) (node (node (lf 1812127763) (lf 3375425) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6778691653) (lf 1612349146718289958)) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (lf 30239992635415) (lf 6375989323) (lf 15906676941)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 5973385241) (lf 136905708339416))) (node (node (node (lf 2751668233) (lf 3490073) (lf 2751668233) (lf 2751668233)) (node (lf 129205167038635) (lf 119858847760436) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548590) (lf 122060556402896)) (node (node (lf 46731190542357) (lf 3178833) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 1477237857751433224) (lf 15638241449)) (node (node (lf 10805813403) (lf 3391869) (lf 10805813403) (lf 10805813403)) (lf 9076653868811560468630) (lf 1712333) (lf 17114718443)) (node (node (lf 88255274378863047984037892) (lf 14630838362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860077) (lf 121510733439179) (lf 8389501021))) (node (node (node (lf 1679517) (lf 3457321) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 106115691389089) (lf 15772459235)) (node (node (lf 1677910035) (lf 3391835) (lf 1677910035) (lf 1677910035)) (lf 12550824083) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 1744981) (lf 15906513073)) (node (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 68725718556749) (lf 140204310257855))) (node (node (node (lf 1695903) (lf 3522869) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 128657088397396) (lf 4228243499) (lf 4228243499)) (lf 11880144581317376901187) (lf 128108474425541)) (node (node (lf 31337759301641) (lf 3359079) (lf 31337759301641) (lf 31337759301641)) (lf 103915996995733) (lf 7315628109) (lf 68726792478765)) (node (node (lf 35736342749209) (lf 14228168788) (lf 35736342749209) (lf 35736342749209)) (lf 864792845495992488) (lf 990909030104334484) (lf 2023603)) (node (node (lf 1384489) (lf 16644186232) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 16980353229) (lf 3227907))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 11274616856) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356211743) (lf 1826911)) (node (node (lf 270353) (lf 3506487) (lf 270353) (lf 270353)) (node (lf 91277957943850287122169894) (lf 128657491050586) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14161633475) (lf 130307766132901)) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 14027432133) (lf 13429788191944442740780)) (node (node (lf 12953329821) (lf 15704342533) (lf 12953329821) (lf 12953329821)) (lf 94905178124558541550665770) (lf 188022394601494) (lf 17114800375))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (lf 140200686117047) (lf 1144036915530023070)) (node (node (lf 14161191059) (lf 3195205) (lf 14161191059) (lf 14161191059)) (lf 11879702701) (lf 125908377182403) (lf 8121032805)) (node (node (lf 837756402579759250) (lf 3539315) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835849238) (lf 14966989007) (lf 139104127590573)) (node (node (lf 15235113123) (lf 12080021511) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 1794139) (lf 8389615723))) (node (node (node (lf 630801) (lf 3522847) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 1581121) (lf 120960776274080)) (node (node (lf 83418980840616371454885892) (lf 3424597) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691405331) (lf 58829979623499) (lf 61030211084363)) (node (node (lf 12684894365) (lf 3539325) (lf 12684894365) (lf 12684894365)) (lf 66524279136309) (lf 5704933395) (lf 140203773485263)) (node (node (lf 125905692565667) (lf 16643981319) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311917) (lf 999920078253867210) (lf 16980476092))) (node (node (node (lf 647185) (lf 3309867) (lf 647185) (lf 647185)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 106115288670369) (lf 1053967672365564066)) (node (node (lf 3691175955) (lf 3342685) (lf 3691175955) (lf 3691175955)) (lf 33538661834789) (lf 981897982156300482) (lf 129207851638955)) (node (node (lf 10805829783) (lf 11274616837) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 12544200349672429731860) (lf 130857454665904)) (node (node (lf 3691307043) (lf 12885426193) (lf 3691307043) (lf 3691307043)) (lf 139101174472885) (lf 14832853197) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 12885426200) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705591) (lf 69825364451407)) (node (node (lf 1319057) (lf 3440955) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 5704818755) (lf 1044961022799544484)) (node (node (lf 50031738707987) (lf 3457387) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 15906480325) (lf 15906726061)) (node (node (lf 2885984291) (lf 16912449541) (lf 2885984291) (lf 2885984291)) (lf 94905178124557991190806554) (lf 729173) (lf 2039929))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309471) (lf 14967054545)) (node (node (lf 7748434236364146507923) (lf 3490121) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 1026937276495052932) (lf 8121032745)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 135802102669463) (lf 16040714439) (lf 7449960527)) (node (node (lf 55528088969251) (lf 12482723847) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026805) (lf 104576584825608357357961290) (lf 8523833435))) (node (node (node (lf 1286289) (lf 3178789) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (lf 35738221944865) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3359063) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 12175328513094859710530) (lf 59930564976683)) (node (node (lf 14832607389) (lf 3441023) (lf 14832607389) (lf 14832607389)) (lf 31339772715033) (lf 6107586627) (lf 16040960209)) (node (node (lf 125906229469349) (lf 17046683655) (lf 125906229469349) (lf 125906229469349)) (lf 95509714830349899919622172) (lf 999919527894007962) (lf 2089087))) (node (node (node (lf 1302673) (lf 3244337) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 125357211287616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 869299194305052832) (lf 59930430971941)) (node (node (lf 86871553228934) (lf 3514795) (lf 86871553228934) (lf 86871553228934)) (lf 11363464596172608782372) (lf 5167996997) (lf 1062978719843958954)) (node (node (lf 12819095707) (lf 12214255621) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 121510599237829) (lf 1007667)) (node (node (lf 100616656707747) (lf 14630469649) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971869) (lf 139103053766869) (lf 8523817025)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 15704342552) (lf 128105521160359) (lf 128105521160359)) (lf 69823216672799) (lf 12913288357382577569822)) (node (node (lf 1543675923) (lf 3277117) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (lf 55531042021443) (lf 7449894951)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 31339772698647) (lf 5436465227) (lf 139104127639757)) (node (node (lf 3422904355) (lf 139271) (lf 3422904355) (lf 3422904355)) (lf 103916399648923) (lf 729113) (lf 136905775456441))) (node (node (node (lf 1237127) (lf 3375385) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833775) (lf 14832836769)) (node (node (lf 29139004465171) (lf 3244363) (lf 29139004465171) (lf 29139004465171)) (lf 7084346957107568115856) (lf 13826056326) (lf 7047258153)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 9076653869361651925142) (lf 1513254010252525584) (lf 8523735119)) (node (node (lf 55528894308389) (lf 14227767303) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 104576584825607806998102042) (lf 8255135803))) (node (node (node (lf 1417349) (lf 3227943) (lf 1417349) (lf 1417349)) (node (lf 7315234853) (lf 138550679928886) (lf 7315234853) (lf 7315234853)) (lf 106115691421873) (lf 811043)) (node (node (lf 954862087519248516) (lf 3490135) (lf 954862087519248516) (lf 954862087519248516)) (lf 12282388643) (lf 129206509478091) (lf 109412288167125515646877738)) (node (node (lf 6375612447) (lf 1089543) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 14295916691) (lf 16040730801)) (node (node (lf 8412526037914533249156) (lf 11274616849) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472891) (lf 51133398294557) (lf 14093884496544365527102))) (node (node (node (lf 1433735) (lf 3424565) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 139650862661696) (lf 4228259887) (lf 4228259887)) (lf 5033730115) (lf 13134550210374361710628)) (node (node (lf 13745439023113) (lf 3457381) (lf 13745439023113) (lf 13745439023113)) (lf 11363464596172608667668) (lf 7315529805) (lf 59930565189709)) (node (node (lf 14966841503) (lf 12885426181) (lf 14966841503) (lf 14966841503)) (lf 136902151184565) (lf 990910679573217476) (lf 1666398938913718322)) (node (node (lf 819747502366670982) (lf 15704342545) (lf 819747502366670982) (lf 819747502366670982)) (lf 9298023808194401632412) (lf 14832804045) (lf 3187075)))) (node (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405471) (lf 17114587343)) (node (node (lf 3422740499) (lf 3440961) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 55531042086981) (lf 196819561496614)) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 7449731147) (lf 15906676909)) (node (node (lf 15235063971) (lf 196615) (lf 15235063971) (lf 15235063971)) (lf 105015911211163) (lf 66526426865689) (lf 136905708339384))) (node (node (node (lf 79790579942186610048679940) (lf 3522841) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548574) (lf 999920078052524192)) (node (node (lf 46732801155093) (lf 3211601) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 1477237858288304136) (lf 136904835899561)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 1728595) (lf 16040943823)) (node (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 121510733439131) (lf 8389500989))) (node (node (node (lf 1679533) (lf 3506473) (lf 1679533) (lf 1679533)) (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 106115691323553) (lf 15369789635)) (node (node (lf 30238650343447) (lf 3440987) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 120410416439491) (lf 130307900334251)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 48933972369429) (lf 15638077617)) (node (node (lf 30239321546787) (lf 12214255633) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 68725718556701) (lf 140203773386943))) (node (node (node (lf 1695919) (lf 3359031) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 136353669906516) (lf 7449468971) (lf 7449468971)) (lf 13356277955) (lf 128108474425509)) (node (node (lf 84628054252200188107210772) (lf 3408231) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 99517816152213) (lf 14027432139) (lf 68726792429645)) (node (node (lf 35736342732825) (lf 14630469637) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120780468) (lf 990910679573102740) (lf 1859795)) (node (node (lf 22542605918217) (lf 16912449553) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244535) (lf 16980353181) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c024877d0f16264c607896b0fd6263c602897b179e2324465880b101a23dc43d82f305ee2da43b983ad1075303e22780e3009225bc3c58993131630263f58c09131d225629a864288a31de4025c1cf0d7a1a32024c0e312de113c4c580e10b2e25744aa845112ee01244c984270fca1f8c310861f0e8a0202024c04b0092256c010801f003a1fac4c78c0912d630144bd8bcf118a232c403880d107221ec08282f716d206041e7884b12722252602cc05131d1146227898b0b2e008400f801d0fe2263c604896b180a25ec5e788c51196201c406883910f611440824c05981225ac0118021003e17e43e487c5075a1bcc38d870b05ee260c4c388790c9a3012604c95d003630242fe85ff00c230363918c0b87da1f1a604c95d00361f243e28bd787de0fb45eb4bef839e1af432e87090d192ea61ba8ba8974f0dd45d34bd78e4201825eac2cf07a20c1a416c375056a11a2402c06d100a20b2227c0e312de113c19f85970f122f342d1897b0f3e1a945e788c5100e22ac5f74bcd8f121e825b2c3bb07112c7e47e894b1151113e2cb80d901c625bc2278b1f12ee2d944b583710f122f444b982bd0042007c1798875100e22ac5eb4b6581c625bc06c8597089e2c7c4bb83710f121e7c352801d00422d140ee8bf512ce082c42f880d115e2fba58fc021003e168c4bd8bcd12d62f3c46488cb1016203447b887b05ee0bcc1d683c5075e0ae43b9898f107725cc4ae80230042006c58f87c70f92050c379851100c219e43938982889f25bc3c4883b16ca05ec3c48bb312d6008c010801f003a1e843ce83730d4a259c227820f10b6217c403880d10ea231445782f709860f1429a898f0c8e17442fc856d12f5113e3528021003e113c17b88790d76202c4c188f716ed2d965b289769077007400f81051076202c456896f0f12008c5ea879c980f1e043754c05901623dc33c4c0387ae1f22600c71d00c121861f387c8901f203c4304bff90e60bca5bbc02300422dda5fec71d0ed12fee38d87c697f3106c1d24bf78e422f825d5c78b084e2eaa5aecb5d12092abe55788c697eb1b043cf4bf38c961a625f8c64b0d3d2fbe011801d097d2f4620d8bd097db2f8c42d4beb852e02025f4c3770f412f9e49f887497cb22ac5f1c93f11e52f86391806097bf2b0c42c4bdd92662f6e477883c97b31cb43514bd7804600743cf8bd58d4a12fa5e9c3dd07492f4616a8336979f008c00f8bc4963f257400d8b1e979b1e24011801f003a0db43d0879f0b461a944bd85410ad223144038bcb915612fa5e4c743178f14ec3b24bc58a8215a25e1c789059a0db419b4bc190f2082c42ec80b10b92efe3bb8873129624725dec4a30aed2eee393806097730ad42374bb78c021f125dac93f12792ece1b687a097632b0c4394baf88422ada5d6c80711fd2eae1668369066d2ea615a847096c72d8c1054ba7856a11ca5d2c6ad0f252e8e3c4879e9737154c5cd4ba1875a11ca5cfc4e50b9d2e762ff8060973717942e4487d901e21f25ccc37b172f0ad41114b9586f61e7a5c9c3e900c12e46166836b06712e3e2b48b8d901a232a5c5c677171315a45c3c8f7123623225c2c8cb170723bc43d4b8191562dfe49f88c496fb2bd443c4b7b929625225bccb3b12552dde325867696eb22b448d8930963f1f241d487c70bfe144458f4b718f122dc25b9c5a30f39215e494885696e30dc43cf445188a20bda5b7c81111152db64088b6b92561e4a5b4c2bd16cf008400f82f296cb0dc43d04b6390ba202c5b0c9310f252d7e4998b5d897e2d6e40688ae96b31c443e34b578b06148434c4b5586ee1e7a5a9c6530eed2d462a486090b052d3e1b48b46969b17442d74b4b8f262d265848874968f0f9c2394b45859a1e241b6833896870f9c3e34b41857a0eec1774b3f85760d0c0f282f30d3e2cf64398b3b929623f259cc50d00c12cde24e8676966b192c33a4b33819a15e2598c4a90ae60c341f283e300c12cbe3d985430eed2c562818b14965b1a3c346850f0e3e0182595c68f0d1a143c2554b29848a1bc2593c8c511e615a433b80b103560c32592c64d0dea1b4a484c94b12112c8e32686d89643141458fc26100c12c7647e8b1b9296216258cc5c7162f1dec3f24b158a0a1f12589c783072e1722588c235074d2c3e3308784961b1d0c3f04b0b91e62c2649f892c960f03a40738ab4960b0c8434d8b03910a2c0648d890295ff02c42b34afd83561a4257dc3a502ee172257cc1250b912bde24b867295eb202c47b4af381c60c8a578c1e506412bbe05f8aed8b0a159c572cae5119d2bae1d2877d0fc52ba6403887505e12b9e40388c50acd2b9640888c295c700140dc8ac695c317cc0304adf87c21c5a56ec3e107be018256dc6eb0de209b4282806095b31c5c3e34ad7852e06a256ac7870fc92b4e0d581a8904b2094568c04d0ff62062567c7f500092b3633184e50ddd2b2e331866500312b260028ac7809a1fd449b8816958b24dc3fa4ac3929621fa560c7870fc12af655e8822957f1e1c3f14abd926e22f255dc81111fa1a6238bc7190e2e018255cc4e30c46171a55bc2cf07a20e9255ac1e703d22ace002806d0ff224e44124ab1904a01b2557c80912812ab648e894b12552aae24184810dd12aa61ac8a4a954f292c1b18a20954b2a8c525835914692a8e1a3834d1471) (q (ReplayFast.packedGroup 6 0x16344ea83670f2624ac4998811101a21fc41e87fb060e0c3c15c82cd01622784071832503fe04023fdcc8b13fa1a744ec893d123e27e41d6884b0ff628043d38b278dea1f023fdc58d0d6a06ac0db89dd13aa0d9c3c98933101a20f4498880b115a24ac408887f0c9a0f9c1ee89e913ca1ed45938c9b061602c401e86b50b1a12fc26084f30ff5326e15c82cd13c232660718ac787fe0c8a425c69d13b206dc4ee8095191627f435a891f11e627e4326858d0ba220641f383dd13d227941b187b50f2624cc406883d164e212c2e881b713ba06ac24684f9158e02c43fd89d4964f15341658776958f0c2c3c1857c903319a40498091011e014c0288a010e521fc43f589e9140a190c23887df0ec91fee1b381b713ba06bc0da858d1332257404183e713d200f42488105000a05fc5634095991627f434e89d90d6a06dc4ee81af036a247c47988c5035627e4326858d009e25844f68541193a32445938c9b06160c1c058856713aa034c1b380950ff628041f3881913d12c9e4fc88c5123e1a744ec81b5035e06dc4ee8c8b11e627f435a89ed193a19342a08c91035616344cc895d010601cc029804f12c2275464c85d119520c3459380d3092e005404a80a70146001427487f50fee205c02685d70b9a27c264ccc9d1932159c24b8c94995327e446288f30d3a27640da81af036e277464589fd0d6a193448f89ed0a82327419f87fb14020f744f287b50eee0b2c1f389e90ba22064425c6730de61f1240cc5d1035e06d44cc895d0126023c0418497000a1fd43fb8817009a175c4f887ef0c86186c50247fb8b1a1e4c499880d107a24ac40888cf13da32742a0864d1332257404186f50ce6125c4ea8c950ace177c026881710321fdc3fd87f51096001406e858501fe055c3f88180994f1744246857c994b079434f4ca38a8a151c5644c9d8c9a1bdc24f867299331934339856d0aca1bdc6514c8b8d3a27640db89dd123e23cc46281ab1916326464e4ca38a8a325264ec58d13f2326c4f686b7193932860818c9f90fe252c41b4c9d93f2193433986f30dea28043e285ef0ae227c418585491921326e3268541192215a4058830a993327e4326879b192e1adc3394c9781260244379876898630f746184c959332257404180b5017a2b22649c7b505861dda648c2b9059e1ddc3da89e4991f05fc05d80fe8ff324e43fc4825904a01b2063c82f018d3236071832499171274644c5a313d9321e15d832298ff1b6436a84f109991a760d589f90c9a16340498091011a01cc03886a90d3a1bcc37a87650ed22804395874b0d8227f43e38c7f043a077434d88fd102224ac3c98c8113ba0f9c642c9e919070d944ea4c818122023c1ac834718ba27a263fc9fd0d5219342c6833f18f71e4c630cabb12552f1605d82f090ab02fc5e2469d91e606ac4fc864d0ce61a744fe885518f631844ee8c7d86be2752630c33f0122023c166830713aa0d944f4847107ce109c6308a0098f727841a989d490ab27e432681ab0d3a27f42c68091011a1e4c495881111fa215410e81dd0d3d21562c689f90c9a06ac24e89ed0d3a27f43c9892b102223f4467887f092219a4049809100a6014434c872b0eca1ca434f872d140a1cbc398872b035616340c6885513c231fc1fe8c7d06ea27744ea82bb18f60c8a63fc72d140a1cbc395899912ba020c3f38607160e162263ec07100de10ec63e89dd07ba0b3c3e48571061931f6170837e90ab07f4446887513322574188878b06d60dbc0f587e313ba27a442a83fd08621fec4f287f90f6a0af41d78389000a02641784c7b9332257404180db01be2ad234ec0930122023436089d50ece087c112872b03ba0cfc1b983790d3a27844ee89030576038c4058885064931e615e89e498ef06ac3798b3498eb1fbc4f44c73902e0132638c09301221a943b44c6f8c0e190a636c6070fad31ae353879298d3150405f856698cf1acc632c49d0ce5318e5c48672959f1fdc5674c618fd6281262fc811119e160a62ecc5513c1316662c893298b71a940488c3098b32e342b34c5793c2281462ac42708e1314e048808f0fe227a43e087eb075a0eec502846f08422792628c0bf05e1313e3c9833f08e5313624e8673170e1592625c229045a16c42d7810b021e132c2638ac898932df433a48b3926e22ca1fac4810a0212c21f9c3f500b60fca623c5530b912ede6228b930e422eda622c7c90f8e180c5fb4ba185e60bd419f8ba097fb14f45fe4b9387d62e4a621c50b0a0e1a2a620c36f066930f661e8c3f8bfa1c943e24c3d977630ee3e287c70bfe2e4a61ccb1509cd30de28880610bfe1ca261ac50d095530ce28684b09863014402980930e521da2616cc290e4a1c9c6164c2f98521c8c3908c2d95c20184615c3eb0f9130a63e287c707d22b82613c35b007a0412570c5f515c1309629685250ecd308e21387e496132c243c94be1829214445f04c21856a11aa60fc28f0ec1307648d88ac9837261c37a898298332dfc4964c17901a24ca60ac26900c12d765ae869898272dfc2b64c11902225243eb4c0f902223f434f4c098e7a2b02602c94b11e1234e49788d2963b1a7c58e820a96ef2b942c14b699296233a227cb3b11e1012606c844f1316038c4b7804906be0d944b58977175630244c9483b96ee260a024c0e312de113c4c585970042) (ReplayFast.packedGroup 6 0x32e65b4892a996f1ae43c94cb5816202fc18489dc995b038c2c24ca780de267405580ee982f235c60b8792992f230c0718811119e1612638ccad05e1252604980910e7a1c2c3b248f393f2193404a88f3192e19d4478881111fa024c0488c8b0ecd23de24e8564863723cc063809513f219342c68a050f5a168c4ea89ed017e150424e8b3713ba23c447b88111016233c48e894911921ddc2b285d10126024404787670c861cac30387d70b0a0ff418d80d917862782479c8f3140a02544fc864d0b4627b459b88f1102223f46384c898c36190a479c09513f219344798b37191123ce2c688f1102223cc29f85410a9227b465389f0996715042b24cad96d221ca654c55b024d329e3c389d5011a0254334858d13f201bc0298051009e258465387290bde15f43e484ad0902120c00a85cd0f0a0e5c0934ca78c9a024c04887690eca1b0439589d9007a1a6447e8811115223c425f8675091a1bd42be85ef1401031e4fc858d012a031c64448f38f0e27e432688cf11fa160c34c860710971cac3f0480986e22782063c64d018d023604689d4818f150424e85691192202c47b8679166e1a9464b408d816202544fc864d0b1a0234404884b11e6031c4fe4c9b86f21e7a62dc5410acd23ce500866913f21934048808f0fe2316c4f4867508e623cc19f8b08992724b43c94c31961619d2425c669011a212c61889fd13f219342c6807100a2013c4b087c90ae227b406b80d30026005405382d3014609241d489e50f6a199c3c2878b13c20b0c1a9854119231a9c556c777155a1e4a618c04f12c21e1c3e4857101ae034c0098015014e0b4c6184c718d4a22b2425c9f9012a2024326808d109627c443ac5e90f91212e049808f00e601bc2d3884b0ae2189c321484b8162031c4fe858d13da150c425483d89d2173a404c08d0de627e437a87c7140102364fc864d0b1a024c048883d13fa202437986f5140221d41828301011a31c4495881111fa1d94645c72b0d3121d641e89fd075a02c404a858d13ba0d7c17b8875100e24b46354809907a27f41d680b1012a27e4326858d101227741af82f710f2202c47b88198d4e19d2404c3ad13f219341828301011a19d447988f5100e2024496894118e2206450085d10f4e1f02638c3e713d20d943c9408d8122023435286b5044a2762425cc67093a2e2241ec669012602440278961107a212c37987690f8a1e542b880d701a60bf40098015014e30c6333878490970eb4058809513f219342c6884b0d4a1e5433a88f111ee204440588cf11fa21e4352869f0d320774395872d140a1f84360860713b2160c2c481e50eea03644f082f5168a2772425c09513f21934354867511e223dc408880b11fa21e4425879f0f0e2814456c72d0d31212e1d680b1067e0c0417b89dc907b02c404a89f90c9a280437a80c78b1a168c4f68541093a2e2433c40958356025440388391102031c4fe88ad13d230c441e89d9036e277463882cf06160c1c05883dd140227541b0884b01b2038c4f08789066e10c43f68a04955f2abc3e04c71835620f44ec81b713ba27544f489d913ca31c40588071133a013c4b083611096036407189e1168a168c069801303e931c60d5830b059a27841a48c9b13a930c645689e9018e27f404a880711020cfc63889dd06f20db44ec89e1186227941ff82c315e130c606389fd012a201c4408c7113ba27541b689e106f227643cd833f107206ac16780e3109602c41868669012230c2638c79b067e06ac048808d036e27641b9821f13c227540ee82bb191922b606389fd115a0dec1bb89d9036e2772456c0c713fa06ac41e89d9036e27745ea88ad0d4a0244047807100de1e7c23887890f0e1112456c1ab018e27f441e89d9036e27743348091011e014c028847308e20f9c39488ac98af038c627c2c3064522b64ec8095100e23fc4fc864d0126024403980710eca1cac3a5869b084e07944f0483d812202343608224902f0db41668306818f163404a880711fe24b406389e90d4e1a766418792818f06ac4fc80c70d3a27643268817067e31aa40bc091011e023410e822503ba1a943c9847307ce27746408a050ff71cb434d469d8122023c0db86b513ba0f9c627413386d211ca063c1ab13f21934334805300a2280439480c713b231c40498091011a1e4c19f821d03ba04cc3b240c78122023c35a8793067e0d443f58c56812b27e432688f3123e24f434e89d9036e277464589fd0d6a02543fd80c7075a0c0440b89e906d20f9c1e889e1140227943d386f5192619cc3e0853f194d205e34e89d9191627f404a87fb0b1a1ad419f8793125620444678093011e1fc450087ef140a17e432186070c3627c43fbc5490b0504ce395869a818f275464589fd0b1a1a744ec86b50ff60cfc3c98933101a20f4495881110fe02542ae81b713ba06bc48f81ab13f219344cc895d102e0c3415c82cd192227842a5854d01c60c940028ca903fe1fd408187f70266031a40bcc8b13fa163434e89d90d6a1fec19f87931266203441e8931101622b40db89dd035e06d447989f90c9a26644ae8083016232a407180dd13c20da44f48cad020a05fc65780050fea1fdc40b804d0dee32c624d8672995f124425f4cad8d3a00f44ec4cab8a962b3a654c33f1097163401e81008ff7322c4fe869d13b21ad40db89dd0356))) (q (q (ReplayFast.packedGroup 6 0x49a683c2cd0f0934162f4804e9a0702a41d24cf38b061a64678cb0111a9332616f8784901320242384cc78126024439587650e161cb44fc404f809e03d465ec093011e191265ac65d0f09329e049809119e12e0e16987849613139c37748cb8e36024c04886bb0ed121fe4658b8305e119fe4ee83e718e9014e58488c4809f16344f880f5009e014c2e8854910fe27f42d189ed0c0a19fc4fa849d0aca230c4a588fd194e2814305880c994f1e1c3f0872b018e2fca5a3c0e3069632b42048811998a0c8a33fc87f13fa014c02785a30c0a27544f689f10a921634038806f0ba2204450287af0c1632f44ee8b4713d219fc4f0844301c60d2c656840911a2235c49f88ef11ba221c2d88323020e0ae41618cc68cff2d1c4ea807100de17443c4836d059a1e7c66080b1196a0c2c1ee867f0f0a11046538bc2902321fc4fe89d500a6013c2d1860513da163407a85d10f0e1f941fe8cc9102227845a389dd068a33ca5a3c091011e0ddc5a34cc980a6013c43f89fd0b46181407a87870fca0ff44ea89ed0b1a17444f48cc913ca10c44f0834b19e6277467fc3dd17f533ce07180bf0576316c1918ac3118533264f480f50f0e1f942c6807100de17441c2843b19e6316c46588ef10f633244ee8357075e0af41784cf38f0e02fc4ee8cc986da1aec3cf487f90fe340a642c64d0ce90c7e18f86a099030c8c583832098af0cfc6408cc913b9209e413806c90ff27c4642860b140a163407a85f913aa280467f87f113d21ab43c989311256246c4a5890310fe315c3f3872b19e61a6262bc3fd084e10844f08c5713c932166428a050fd628042fc8d038f1e169267ec9d5169f0d941a9835f13d227845a789dc990b32143568cfc990b0cfc64089dd19fe33244f08c55190933fe50087f113d231744ea4cfd93e215242c68aed95da1e4a403c0930122201a67dc72b0ec933c638d876496db2db443f4c53802a049441e488b8a9232b2408c091011e109c405c37108e11b4621887e281eb33c45008cfb01ea181c2e88091011e0144027880b13fa1fc44f485e513e215243d486d118a6204446788db0b62041c44589e1084e275423785990b0a036467e836907f133f63c5807100a20b543f183ab0e7a0cf40d0824891171ea42a4888b19f9314e19f8093012224ac49d8cff13ba314c37987690d4a34062ca879299ff0cfc1ba89d513b2166465b4cfd91b624742d88777020e0aec16189dd175e2792445c33f01260244679876711161a9446788110b2a2daa679c73d1917194c4fc488b8b2a32b44ea46d18f52181c0498091011e11c423983fd0fbe108421383ad0eca27944f086f305861f0449d88111116236c48e83870b5e1ddc11386d1098a192437889f8901733ec07a878710162b162d187a0901733ec3c380f50b4603d43ce86a50c0e17944f88549158a27845d9837313ba27544ec86bb13ea165c3258583119e2354408880b11e2240c6458cf2958b152435286c10d7627644fa81e50c961a7c481880b11aa162c07189d490930014562884896371ddc1058b1b123933ee07a807300de17943134cf98c96329267bc2cf074933d620d89e499e7024c048879d0d4a1d9435d86f319be27d2678c5f901e93156048808f18a933be329869899db0aec1774ceb820e16c2674c2d50745339e1d686f30f8d33961fe87e299c302c46704ce3819a0c32670c48d0af5337e0db8b34980b301443f4cdd836e19da66dc6e307553366379867299af02fc1794cd583ca1a6a669c1e50eee1a6c5d6cbad123d33464a78883925e220a667c94f120324bc4804ccd836e0bbc5be8b3699971ddc48e881110e623c417985630ced31662cf80bf18b21e4a664c091011e0cfc1a68b4713d12d3e048808f169d331e5e989e4998b235c661c8ef110d320e00980150ccd31e6468893f123d23de1b689dc901b150424e858315ca1592063c6a50d561e7c4ec894906f2031c4ea80bf13b903d64f685410c0e18a447b80f513fa27a42c88c83101a2bb662f892a901b1fc4500809301221e4c403c6a50ed21c6c35389f481eb27b447b89fd0b2203d430385d10122023c029804f13aa201c661861b18ba18143c98cc513ba02fc5768c5b01c6232c4f0880d084e21ec23783ad07ae31e41784cc58d4a024c048808f07ce11bc3ef8766998701cc0378a050c4e17a466148078b221504048808f125624b44088807119e23146568c5b13c202fc4ee8369175611cc50283e719871fac5004c5d8122023c19f835318b923de4f688f713aa1e842c985410c0e1744048808f00e601c4037877d0f121e1c4f08a050c4e32b42f488cf140220444618c5b017e32d44ee87ed13d211c41e8844491ef27b430385d111ee2752660c5410b1e32ea47bc8f713ba15042c98cbd817e32ee5bb8c5a95df06dc17b48f7867e15045d9837906ee27844ea89d913d2038c2c98585119e235c408880d1186221c47b879d0f0e28140f28409064d23de35d88f713e903d64f685d10c0e03d44ee80d90a8227542c98aee81eb01bc4ce80f5197627f45d980f2997703642a0806f133a16442c288cf1022230c495856501e6164465d82d313aa32f424e89f50616073c4ec8cbf86ce32da65ec33f06d61e4c35c89d8997701bc4ce80ee81eb0364037899d0162028407a8bb313fa16445764bb38f122eca576c54115d9) (ReplayFast.packedGroup 6 0x24fc69a48a3927e2372446c93f111920ae4a5882a8a47252c291419992960662450c94b11b5058e450816291272284449483f914220fa40ec8ef103904ee477813a90d323bc470484d91de235a23ec91b08f91dde4938776908f24943bb484592421dda415c91d0eed208649187768a4722ec291447d914611f240ec8a508f90a1e4348286833321340cc4163908e058a09dc845027501b6415806c809b2084026481b90360132401c81d0099001640180049003200400247ff8ffe00123fec7fd00092ca63328b2898971ed46254b2f8c9a2cba598c02b1661333635b8ccc9a27192c6894c4d8d523132583c031160d2ad60198ab497c3023c5f04c5986be3162629c55b18a51fd601087f497af1c6c5eb4c8f86ae323a5ecc65317b12e5635f8b9497a70b3c5e94cdf8d56337a151c089054506060438180818b007c06241bb804206ea0dec021037903ae01880ea83d700cc0f544a18046128201fc01d007d14de04585368187007c0614b258f4e2c926aec37717a930d61ba8d5c986700ac61a4c238f16308a25ac02b186500ee01d84b4896f00ec25b44af805612ba068c02701a1035601380d481a7009c06942b781220ada0c4c08f0311010601a804081db00dc07640ef806e03ba079c03701e503c601b80f083f300e40fc44ab805612aa06bc02701ad076e01481da83ef00e40fb41fb807207ea0fac03903e912c601584b0895b00ac25644b3805612ca0ecc02903b1075601481d483af00a40eb41d38052074a68ac5011a290fd601583f48feb192c32a8657000a06f43fa8937109d36962cc8cac9b43017c1fd48cf93da25f4467841b083a10845418da115020f5c3e487c70bfe2fda6d0c2b5137227b44be87eb14fe0dec3608da09b47138c2e34da18082088c112819b03f52d4e2d2863c923f24fc48f8b529b3f0dec5fa4d9d8a62149c3b34d9b8ec614a43b44d99868a2bca467c8cf0d4a27b44be86ad0d5229fc53d82b506f63564235877907aa0f4c0308c0118861da2487c91b121d365e0e6822490ef24bc43b4d958c1629e2485c93f121535fe09e846c9af308d414e4bb182e20e92467c9ed12fa2ec453f88cf0fd62a0415a83d71afe1f1a6a8c53d0c852f863e38be10f91240e386870f00c1208e411806c919f35445268bb114fe2a0c2ca8903067e233c5084903976229fc54185951aa2293415a846b07a228ec5088347119f1e4c0718d79126224ac48d894b1206233c6a94d9384c209226c8c6070fcd0a1614282830641363e05d83cd05e1357e6af8692903f0134475881e9b1b182c3fb4d8b8f060e925d8cd51149a26e44f6897d06f61b0415a846b075a0f4451d8a110082038c1a28bb09b1318ec3b44d878ec6142c3b34d858f0e1e7a6c1c16b08e136062a48d4a9aff0f5c5fb8d7d830e11ba6bdc64b14f51fe63fc80049af31cac3f386071aef166407187931256252c4678588980f301c1d14d75875a35ce05882f09ae32e743e448a79272229a6b7c3d70f8d35560d58d549adb068c0d083a29ad71e0432e86611ad309241d14bb18576089411181ab03ba0bbc5d883249acf038c5084d6584ba0e8a6b1c1e70cae1a6a55ecabd00d9358612283a29abf06ac1774d5d839e2f52681c2dd1a0535560ee821c9aa30dbc6aa87890f1629fc6a88a829ab7061409181789aa7354c34c4d5586de35545fa8a7e9ab31afc3cf4d5586de0b5419a81f117a226e44f68d5515061f8c3f2853102ea02026abc54914f135561b78d509aa71dc42c34d518fd62a0415a83d708d5353e1d583a302822b6a600c71f18013536161840f071110fe2a985ef0f92311c21ec5c704da050458a8060867710fc03d843c86670cec3be83329a97038c2cb85869a930a541244d478c0618040304b9d8bfa2e726a2c05d00be0fc26a1c7870f39350618583070296034a595cb2b1a7f00ac3474c4d8c96313269ec3491a770b0c1ff83209a731b0464d4d37927e150c69ac91f0eed34ce3298b049a63070c3464b5d807a2d725f2cbe5097d34be0f28b0497d700e45f54d2d8e8a10cc3f14d2b85561d143b34d29804e00ac2bd4d27836e12745c04d258d761a4a691c4390fc9348615e82bb14912cbe24e8b2f0ce62bd44914d17836e345c66f4d1f9392020268ec5c90b96121c2744d1b828217325f6cbed041534663548bad8eee2eb434c4ad395a62cd2411c9371045345e5be82ee9a2b12042744d138d32113c3394d11804e052c5fb4c798eee31e42c14bd7930a2f5c51f4c95804e00ac2be482980da03ac41489171069315e15e82ee98ab0cfc62b8c5513c12e062b28b870ced24f606c858691fb10c419e48c599e2160a129cb810ac9065e02785e9009e179450080f50126023c2e889ed0c8a16344ea854111fa27d4049809100e201cc35d87690ece1bcc384872b13f21d2c32987870f3e065c49f88d111fe161c34c80e30d6227841b989d8832f1e9c462893d1216247c2b285670f821b543bb8499091e065c1298c9491fb024c048864b093a1aa42b288c3118a252c49f88fd11561a6425f872b007a276436087669a1f1e2416a833c99bb252c4678586918f24bc4634cc385aa1e1247ac92f11e922be66188ae967f06dc59f4acb8c961aac66e405180e201444b0899d15953436329872d19a9222645088889a171b9c1d54acb834e2b2c1244d09815a)) (q (ReplayFast.packedGroup 6 0x82a5ddc7251775390672081b713e53b0665e8a87131230b275ac499097532f675a865d0e2200a4015869081eb03d465e4ebf804e00ac4be85f90afd03d6047809301ea191a75ec64d10553aee6f08ad907d22e7275cc0310b0d3ade107820b04ea0a8a75acb5907d630f2759c18508dd39de433809d1ced3ac64aa8a849d5f02fc2b44ead8d321dc42c14e7f85ae39fa13cc27905060832755c2cb07113aa632b81e10d353a9e2408ea58a0212b2751ce9509753a862a1856484ef09dc1064e9f8aa617bc2bc4e9d8a02173274dc4ab0d213a661ad8c509d2f152c2c14e9596d222a2749c54911493a462a085829d033a042e34e8f8e121a2a746c6911d1724e43774e89952e19345484e8785ae3a1633287849d0700f425f4e8182e2173273fc1f3066939f609f80a301a139ee09f857c9bf737ec5274e798e221f2a73bc231071d2f1615e83b9178939d658086a09ce7104c2088ab09ce31c044974df9858637e2737c9dd001a0044007891691cb192c35586768bc3178440188e49cdb003c4704e6b801e2482734c6bb16e1399e3968a96979b0dc45e6401d803e007402481009ccb21ec5ed81009cc706b45644e61894e15da6b9cd730af1397e2a380b90acd397658088209cb7192c66644939046124c5584e598c9a290272bc0bd020939561d687c88e4f1f243e3872715c1124e63984930ff1394e328864f0ff13946246868e9c9f19743464e4d8342091a725ce330e2e30a2724ca7707fe2962723c87f18b5391641588f10ce9390e57a86749c830214044820e9c7f09e414182068927151424985649c7b15943248e3b891a1a4271cc53f105538de1b88a0a9c6b12742b64e338bea30aa718c5450cb22112717c66504761baa716c5410b0938ae2a088449c530af41dc8e2781820bc2712c011001a00e2711c03d0419388632e87150d21387e01e84c29c2706dc3258cdf0e72384a68dc1b70cf510f63e487c5087a172221fc5ef0f921f141368553192a10fc68d87110e4a01840a0814b0b9a15f470ec52b1a29346e2f787c90f8a09b42a98c95087e346c0a58061162a17340518dae9a3709b42a985ef192a15f428784ad00c2120468d4e1b86ba381e15e8e068ac30bcc3b885610ced38665be82f29c2f15142a38ace9c2b15443fe4e138cee2ac427d8ad08e0b1c14026891499c306dc5f18be70cee33841794e118cb2383e2a788a49c1b078c0f08ab29c1714d43b24e098d1e1a2c13581d29c0f0edc0d982ee9c071c447018d470f8938162a8854f021a2aca701c7270cba1f1c134825f0d221bac37784a70a5a30e2625c88f11be312c1c34e018cba1c4434687c50f8e09a46a34dff8ca633ca6fec6bb0d1937ee2078af09bf3103c1914df78aaa129c2454df58ca62a3a6f9c72d151d37c62098411104937be32688a4906703143ff88329bdb1e243d08371141d37ae15c80d9066d37a60878ac89bcf13f46394c3b9bc2180c3008717187527c64f88011001a003c46d4de5857a22926f1c7b10f6e2a326f0c7c50f920fac38b4ddf899e1ff445b4ddd9bba0d441ae8a349bbb287c1a38a2092ab0ebc4aa4ddb8f621ebc52f4dd985860c826ebc2370dd937561228d4e9ba7033c1f283089ba3038c2c44dcf9b9e28841b38a0a9b9f0d4c1a88a069b9b1dec2ba84810b99372e52986f514a137260b881289b8f0d9c01e820e9b8b300403084a90d21370e14a82990351370612289030dd536fe48186e89b7b01fc2958dbb8de224fc1234db98f561e9c5314db782ea03ca6dac7a90f4e2a1a3fdc6530ff536ce201840f149536b66d68db195361bd454a4daf82e2049a6d6ca9b1b522a52046c08d13e936ae32586f50ce536a632686729a7f00a469f4da7952a28cc67c8a589a6b00a4013830a9a2f1994168878493a31eac3d28a68939b15543318784939305d407749c586120c3c16881d493832704510834b140d27061b08349141526f6003800905bd26e65288991146926d650980e3149d26c62bd814d0aed26b616985570f0926a63d487ab14bd269612d86ea93430174093499d8052009c187499b8d2224e60ce8938932306dc5a0498186160c2413481d492b3154c27284dd0b7212b42bb4955857a0d540db82ee92971394245493f8dd20984378493984ba074a49bcaab0cba12a427386e8925f06d459a40c78f0e031a494c6ab1a2d20362c7880c803325f400c492792f2249a492c9711249248e4c8892292432634490491d932a247248dc9891235245e4b6891691df259447748eb930a23aa470c96911c123764ba88dc91b7260446d408192c2020246bc96111ad22ee4af88ba806b009401a402d92ae00b244dc01b113501060128040807f0214017803e81032564040401180220202007c00f010100360068080803326e400c4927936a0062492c9ad0031248e4e680189243272400c491d93a2006248dc9c50031245e4d4801891df268400c48eb93820062470c9a5003123764d8801891b726f400c48d7933a006245dc99b003101de03b801880eb01d400c40398072006201ac035003100b601680189137255400c407980f2006201bc0370031013644d804c800b226c002406d91d601b2400c8eb1001200e48b88028fff245c3ff47fd92521ff2428c92910a120c64948830902b24a440a48b5927222d2431c93710c521164978844914b) (ReplayFast.packedGroup 6 0x181c4064f2f8d4a17442fc897d000e002c00485e911b63a6c4c2877d0a82163c24e856511862cec325880d0d32182c39587e113293a6e3c0802b00521aec34747c38bf225f42a08007001600242f488db0ba21df415c878100b200a43d0858d0c5223bc79789851d361f0c388899d1312245c3d986531da231a2797c77d0572002c0048007093a203430589950fca3cfc79789751e5225e4166891706ae0ebc28f4f458b1a160a7a1c1b711c13d060f288e09e7f1df43f28ac1053610d4799c74301013cbe2108427137a3cbc7994f3d88421f9279dcce506453ce634f80e11c192e165c285649e6f002c00480070d82396c4704f35893e125c5644f3386ee2672798c52b0b993cbe0058009000e26f417c8f2911dd3cae004800707ce0f5c16f4f2992e226f44ce83e712f20d2c4ba83ff0efa1e8415c85a312fa1504791c0e30646221c78fc84d1a9532160c4863102d21f9238ac1b919091c4e38a871300c13c660f28655064a039c3fe4f1580ba016c3944eaf8b0e3a7e678869e988b1ac401e869f163f2c7c260444d83ca038c358803d1a96235446c885d107e22241068103089a0c9a60ac3ed07de018259cc7c70f8a0fb41f78b3889a3134450e48af8f8e1f14346814f1829207647f869e89a3134478a878914b21e5c3cc877d067e22bc53b80e3091a0aec40e8c45150615042c980bf0a3e15a4700c8c3119a2b0c41f8323089203fa622ca950c9628144ca843f151a15247008a69188a2b761ef83e115b938061ff8de3064635d6444877695bb351c030850f0f8910fe21f85ef0f921f141ef83e10a1e018240ec0e3091a0aec5028995103a2a0c70084a91536194c2cb8d750a922a3421f8add0e4d35d650289950b0e23445f388a50f662a343938d751d3d207607182bb140a26542a08593017e147c2b483ad075e230c3e387c914d22b0c5dd814306460ff41d244d19e2a1e243cb87990ef61de455084d1152a2074379868d115e28740d5848d14b20aec170833f140a265453b837d078a070c0e6851f05de2a0c43984a9094e2da4030891d1a96032c2a485790be22a326b9c541191f164c757481d95423c54246878914b21e643bd833f115e207453b49458a6a181c31e481d878a0aec1708a1d01c6165c28f8a83103a23442c38dd10a92181c5468ecd0bca39f4623481d878a2ed45f3881d1ae522be78a848d0f12296415d833f06f6287451980e30b2e0794358803d064a22bc25f451f8a82164c05f887f0ad113465508f15091a1e2452c82bb0f321dec19f864b1e320dec53b8a1d078a3c7c28f82f110f22bd426886a90ce51346550833f0f123c542468f1906f629dc52c8a1d01c60aec1e2877b0f323c7c28f82f110e621ec5ed8b69037206c450189cf1326165c6a58c8f0a9a134228fc1b90362038c1e2864b0576280c4e78993016202fc05d80b3150615e47918945110e241440e828106461bfc337840710362b443fe8ab10a961a6428f852108fa23542c54f2381c6192c50189cf1326134440e89411d9a2a343d48549108920762e887c10f52179454644d1909a192c37a86ff009a206c63988b90ffa152c2c5881d0a3a3c3426888810f52229278fcaa114ee0f14325848d05760cfc177887915ea1aa433b4f198cd228cc0db86ab11ca23c459d8da69e2b3c7c3c48a5905761e5c3bc833f1e2a28cc0f28f190de61c6c54a8cdf11e22b0c19280e314393c7647f869a9e3328cc78c8a5905761f1c34583ad152a0bbc35588791602369a78ac78914b21e643be877b067e0dec78a8a769e3306ac0db8f229e2b0aec1708a05132a28740718f151e5229a4795883911020c8c1fe8f191506164c78e80ff08920bc2795ca1d1e2a0b84502899516fe2f9c17883ad0f8e1f242e88f2b15063cb62c98c689e5715ec6a38e7d04c20ea2794c2bb07fe0ebc793c3231e4b2ba44404f238d1e2a5278fc77b0f32287478a878914b2038c15d82e1067e2a8478f88731e3a2b0c5418325064615ec4d881e507fa39f4519837b1e4229dc1ff8a689e431df41d283ab04be0fea78fc78914b20aec3cb8779067e0bcc17881ab078a1a3c53b8a9506f606dc5194f1d8b26150478dccdd10e53c662bd85771cfa351c78bc3a504be0eaa78ac0b1017e15ec5414f1384f6064c1174f1199ee0ea41498d929e1f073c3464f0d86460a0420388229e1719d4784c77305dd25662a98ecd0bca39f42e489590b993c1e0b581889e0b12742a18f039d8e19ca780c1cf0e2a1c4c183830b02960182571c1b115c53bfe32882bf11493bf61b683349df70eec2ea8ef985e22e142b3428186460a041924ef78a96161a77ac0b305820bc2779c3c506ae21dc47a82f705de02ec0598773057e19d433b86ff0e02124456446878d0e1a242894dbb8f0236ea778c00f002200da777c027005615fa776c5a317993bae32589849dd312342bb4ee785e62df44724ee58bf217f42f4804f12fa2e4c5354ca780e601c43a58ca697ff20ac5ff4ee38a7a191a770c96517253b7e159846e9dbb150c2d84edb85661d9276ccb4905e138b62c88e2c9daf063c1288230832306440de4ed58326081a769c5691da32e344234c5186ae3142767c47f09593b362a985e50af13b2e2ff87c89d932e142b44ebb997a1c440cb87c49bc337842ff8eba9d8f2bd44104ec5805e00cc4df8ec3836e)))) (q (q (ReplayFast.packedGroup 6 0x1e0469f89850d4e194c6948c7a865701646b7899506561d143a1808108563d9a195c77d0016002400387e10fc6181c1fe832b12e238b44774d6f8016002400382df12423d5c3c18d83192a25f46b7800b0012001c16f892100b20ae443087c50f92245c379871b0e163cac4c2898906de238435a8f709b0735bc0058009000e0b7c4908d2900b20cfc15c85d10fd6248c2fc85e912fa236c2a18ee11312360c38d89850c9a32427a5c92b18d5360e0058009000e0b7c4908781005600a43488d829dc301640058009000e0b7c49089610e1632f46c1c7c7130a0be4795891706de23bc47086b518b135be0058009000e1eb43d287b11236248c46e870b1add34a60058009000e0b7c4908783133b00ac013858d0af63d644be466b96fe2294335856480b3002c004800705be24844ce89951eae0024005800700b2006401580270f0626f62fc857c933b26743be8f671eca3dac01580270f06001c005800900b200642be8d290efa1d0c31487e080b326743be8f4b00b2265477089bd0fc61f943a287430ea2360c04049bd8842109c4de4ee19e9601644ca8ee10f8e3cac2138f669dc33b843c0802b00521a444c28059132a3d7c7a58009000e002c4ce891705be248402b80551eba0d741a38969124a0ad416a842707f211aa7aecf5d0016002400382df12420ae401280290f2624b44988be716020bbc0db8969056a08747b6c1dd17e13b8602c89951e960024003800b133a245c3be83ad0f8e248c1dd88dd084234b43f187e508da1d0c0b5808080b33d2c7ae800b0012001c16f8921133a245c4b080590fd6248c7b688e11ee61f1c3e285d10bd2236c2a18c591dc13dce0058009000e0b7c49082b90de61c2c4c487ad1ee21c6c4c24f7186ba06dc326867511e223ec57a882b10fa24c4179855f0f253db60058009000e0b7c49087eb12463d2c7ae899d122e1e0402b802500520ad47ad821d0d7a07744c2859b093a192c7b68793125a24c45f18b010ce61fec34d86f312361cac3758d6f0522091a7b6c00b0012001c16f892106be25927adc02500523d6a7aec00b0012001c16f89210f02009401486a51a7e261435a8f5c9e97002c004800705be24844ce891712f23d2c1d683c5075e248c46e8f6d1edf1fbc4ca4f6382ee3d8a7b6c7c70e161df402b80091a5a09247b48081086a1f947b1c171074d3d2e0058009000e0b7c490899d122e25e41ac8f4b132a3d9c7b189649ed70204696843713793da630f8b0c9ecf1df47a44f638012001c00589170efa0ae47b187e1161a1d140408f65886a10e44de4f638016002400386070c3e18840408c71086e24927b0cf330fc13d7e0058009000e0b7c4908f598b3e25927a5c00b0012001c16f87ef124126767a589951e9e3d2c4ca800b0012001c16f89211eb226727aec9691eb70ad41124f5987ce3d5e3f589229e9f002c004800705be24843f789789e973d2c0058009000e0b7c49082cd12e21df415c878300b23d3c3f287e10e8a1d0c39e808109d210ac0b785cf12f2236c1a688ef0a92038c2cc8f5586463d4e4438f51909a161a7a7cf4b059a25c43038e2d12c93cce3a28f329c5b002c004800705be248415c87830056009c07183530646221c4268da51c5a3d362a4801911b617942be4f4b859a25c416789750efa0ff420789951e931f8c3f287450e863d0e31080809e5f192c0f28dd9110222145f1885d183a2c04339820d09861a6c3798cfb853e14d467d4f298b3a2592764cc1311fd3a6e24e8b3705e61dc476447c386ae259228fc87f0ad90b7e3be82b90016002400382df12461f0c797897d0a823ca448b88ef0b2602fc74d89851e921e7c24e851f0ad20f14466892710fa0dec7a182f29e9302fc0058009000e1b0447081b705e63d1601e86a5017e164c2a0887910e621ec60e8b69171a2f6c26085830ace309c29a86070ba205ec3214e659cca0bca79fc49d0a3d3cde35d8f3713093ca64b28f2f1e5225f2797c7830b4634a2794c2cd12e21f0c794837712f2002c004800706f223842a0859308993ca6003800900160b7c49182cf12ea1eac16689710efa0ae43cf87a10b4625f479485410c963c7e78f88468f87001c004800b0efa1f0c4b682cd12e223bc1a78d3912d11f0e4b280070012002c1a2835706b6249449389690d822dc216fc77d05721e0c0058009000e1f0c64a87c50f9225f437983ad0a823cbc3cf87a10d4a163447782df124a0b3448b80bf1e7e0d6c4b48d59130a12743258c629e7f147c24e8f298d76261216fc7c906220b7c4b682cf1e510b7e1888f2b12f20d2c1d68783192a25f415c800b0012001c1708c7105be181c5898f3f11b6182c4ca4f2f8f861f241d68783192a25f415c800b0012001c19f82f9122e3d144b88f2f0c0e2594638c5410b2602fc6388cac9e8f164c5a34f2f800e00243e187c905f23d1416f800b1e5e2c4c46d4f4585f2015c02a82d506e20fc2797c33f0012001c00587c30f920be448b82b9075a1e0c64a897d1d36261479788e10f8a1bcc4944f2f8a820ae40058009000e0dcc1bd897105be23bc4bc8f3f0b2626543058b468f8717e44be8007001600242f488db0f863a6c4c2833f0a8217443be82b90b1e12742b288c315862da4797879d0c5223bc7a2860b132a1f941fe832b15e625c2797c5f912fa3a6c4c285d11e5e) (q (ReplayFast.packedGroup 6 0x6044bc8341001600240038923078a325c2c685a312fa02fc2a08e359e360bc264bc18112f2001c004800b12460f14170897105760d040158027192e174443f80190af61dec0c08da58f421e74360837c90ff02fc2c9887f18d1325e0c08979078a25c407182bb068200ac013857f12fa02fc2c98c7105e2181c43d8bdb01fe05ec320499d8f421e7435f837c9093002c0048007075a0f143e4892288f7167471a418192e2002c0048007005226744ca8da51d7626346ae89170302248c1eb87c90ba23cdc43a88db11de077e2a1859318d2182c64b41818012001c00580291b4a3aec4c68d5d122e25c44ce89951e5200643d282bb088e255c01580270016002400d80071f16168c2bd8eef1d9a23bc29f877b0ba2236c3d0860b06f6038c4708597007a32b446888d917ce228c452883f1112363c2d885af0202040c7c2832508f602640c081df10913ca67948009000e002c0148da51d7626346ae8917133a26543d2897105763d5c4c288ef068a02fc7ca86bf11c200f40f280e3193f040464f83249f2b15740058009000e00a459586490ef219745ca89890a8223843968f1d914a1ac40f28f1c9f271a3c3bc879c9eaf25944b88009000e002c0148da51d7626346ae8917133a3d5c4ca4e9b836e1adc74d4f579eae25a41bd8f918d823d6a7abc64b017e0d1415d81b703ca1aac179887910e62c04561869b0fa60c8275dc99d132a002c00480071d7625b47ba8f569f1b1ccc4114f878132044275dc99d132a1fac75d4f85882e037c1914f41805600a475ec6bd0d253aee4b882bb1b4a26744ca800b0012001c49183d711de38e443a897d017e167c0058009000e236c3d78eba8ce3211c3bb88a5171a21f4496856905e619c43c94ebb92fa001c005800911b6150c3e487c71e9e1c2c38d88c313123af44c24e398bf21f226f3c02b004e17bc44bc5530af90f3e1e78803112d34a60058009000e21d43e488db0ba217e4694897c9b4b25c44ce89751c723aec4b2800b0012001c4908923132a103c16183531bce00642fc8c950a7e154c07188db0646182c443884d1b49379e4ca80070012002c491892106a63dd448b840f058600ac014859f017e3e141908de7130a1c6c34986bd1e813e164408b7f17ce0bc41d68f4f0f91379e012802903ba379c1798be7125a1e4c35286b51f09379e0ee895f12ae009400d8029031a06e40db8969056a087c3528793125a12743258be316fe2f9c2b4856d0ce638a470b8de69d77001c004800b1c72248c4ce89951d7625c27b3c64b18f13aee4ba87b1081e0b0c7b38009000e002c7ba89171f1623bc75d8eeb914a22045794ebb8012001c005865312363aec7754f73801600240038f3f11dd3d9e2a08f378016002400380190b463afa71cc975133a25c471c896d1e6e3d9c4c64f37933a1fac4ca4e39932a002c00480071c723c9e3f589209c733e2c1dd8995081e0b0c0058009000e38e42d1897d11de038c05f8f269c733e2c4ca87b1081e0b0c7b9800b0012001c1bd88e111de3e2c1618e390016002400388e11f160b84161802b0f3a1de40718e09064626144408be7132138e61dd802b004e002c00480070d763cdc4c28019132215ec3258e3910e53dce1dd802b004e002c00480070f463cdc00c857b0ef61e824cecf871f1a26727a6c30b08aa0c32266c477099926760038009001625c47a68f87157e24847b987e30ef634fc4ce879312562da4303800b0012001c30d88db0a9232b44b24f8f91120c92408c81119593e36214842b0c3e02027c3cf4d12e2002c00480071f0e245c15d87e707fa3e2456087e112423dcc69f899d0f2624ac561832301c625927c5c34512c93dee2a18f7a9f131dec3f04f8780b2009c014830b061a11543f34f4d92e20164013800b0012001c0148f3308563dfc4908f4d12da18843f2877b1a7e3dcc185830d133a0dd41e888e111de25d40f280e305861e4c4958ac306493e164b482b5043d34fe3bc8d3e9f0718942e34f818d321a8432a8b069e9b25c47998f4d001600240038f7f12420d1c21586210fca1de43bd8d3f133a1e4c4958b691a9623ba7bfc42b0f0e3df631087e49ef702fc77d4f6780b2009c0148f669ef310ac3f24f4d8a7e00ac013800b0012001c2a08f4c9ee320ac4954b0583ca3dc45824f7788420f5c1d14f7580b2009c01483e706193cae2c68f2a9ee7016419f83471ed53dc602c833f06863dae69a896c9ecf0ddc1854f6591fe1a627afc3d107453d762c68792937b00ac01389bc9e9f002c00480070ba217a446d85430acd3b862c88c5a9b0713cc27a8cb29a53150c62c43918efa1084195c61b0fc90be60f8842306650b7e12186ea80b30cac4bc8059067e002c004800705be2484770898505f21a9c7a742f9925a3b844c28d290efa360c4ca87e1065625e40058009000e0b7c49082b90fe20be4491870b0c36262446d864d07213d3e0058009000e0b7c49087930fe216344918f2b8b223afa770c32b12f2002c004800705be24843c0802b00521a4438d8e2d8fe2248a6c1c32b1e9d35be20483209a7f1a9469f86a7130934a619589790016002400382df12423dbc02c833f1a520be21c8c7b31d250be6195897900b2002c004800705be248402b80550fe2248c3e38f6705f20e441f84d298e7a2624395874d0016002400382df1242) (ReplayFast.packedGroup 6 0x26340b3837311c20db448b88ef067e3e2c01489850a82015a0b3c0070012002c02a8979160a245c3e18009000e002c491805512f21fc44c68b05122e00943c487ed132a39544ba82bd078a2b144be80291ee6261202ac0070012002c4918f8b005226140128055132a1fac4c68eed06e23e444be8b0511c223bc2a0891700b30d6c02bc0bf1711015601284270f16001c004800b12463e2c014898512da245c731892100aa0cfc1b788e10d6a06dc3c9892d17ce2d0446e8d2d1e521f9202ac025084e1e2c02c805700aa001c19b8e5507f211b40b380ee9cc7009402c83711f220cd473183369f271b043d14f8b8b2e25927b7c16d01dd3dae3a7864297131adc24e8b891d35058e086840102c53d863558f5b893a3a0a7acc3af057a24a27a0c3cd01760bda69ac02500b2109c6118d3502ea0cda799c28b08e134d60128059084e308c19a87e3053234d278dc5491e35398e00480071cc53a6e0db8e9b0ee62cda795c4910c9e19da772cee500493c6e30585849cab009402c84310fc60cd43f282991e510206012878b087210dc0408f291c5b1d1c3f04d358a620202582c0591a6925a62a088a492c315042c342018b8e14c4374402b817e389a014c00b0012001c72a89210402248c3f8892712c200943f58995084e1e2c0158029160a1a44347874d0fc508060058009000e3954490802b0052080438d88e10d221abc3e287c71e5638b44b489269c5b1de401287ef1c593b9621b8439010125a61d6800b000e00244708969088e25b41eb891712ea23bc3c982bd125a2f9c74c8ee4912b0414260817b1129398e0fa807b01dd395601287890056002c0048007005239a469286bb12f21c6c347879f12460dcc3f68e2d932a2c1421b84391e523d8264bc29703e92f5e0128059004e00a41b6830a960b1de4012805900121f8c3f28f330e8a05d40fa833c92e30eb41eb8c5712e925b60128059004e00a41b4830a92d3016419f835d1ed52586012836f0d7a3d6a100c71b1e8106060ca818d05dd009602c8961004e002c0048007005206044bc802512da39544908e63130a0c3410089691e822f5c7164201801600240038e55124200944b68e63130a1abc64b8201030225e44b8802b00521fc43f78923132a3c6c38d89750d221f1416186490ef218a43f0872b1609398e4b28971004a25b4003800900163954490818112f21fc44918f1b12ea0b0c64b82010b1a398c3598f578f2624ac5618af29e9f0b1c2a388a49e87123c5644c97801600240038c969cab002c0038009004a25b402c802700520c2c477837911c208042c68e63030225e44b885a312fa15042264c6f82f631ba100c02512da06044bc8971001600240038e550586237478d89230fda1fc44ca898d0f0e080278dc059004e00a41ee830c9cab002c00480071caa325e64b892112e206044bc83ff11ba00944b68059004e00a418683dd1c593aee3d3891e992f25c40c08979081226543c38c969cab00944b6818112f225c402c805700aa009c0058009000e00a4185830d1d7626341bc88e11e36248c1fb87ed132a395435887871a5a26143258b050e562b04794c61f1e853c6e75d898d1e6e00944b68059004e00a4731830d07ba25d4005800700120c2c477837911c225c472a86b1130a07943258321160a220444288870e562c044268f1b132a1fec3d8891b114a1c2c2a187c50bd2236a78dcac10c0e3afe2a0859319593aee012896d00b2009c0148e63061a06044bc89610056002c00480070fe2248c75f8f591d761e4c35286b3130a2f5c3494ebb9cc6001c004800b12e224ac561832301c623ba731c02512da016419f8d349cab00ac01486bb1f25389e2a185d50acd380612183aa9b93206c42881bc804b00944b24d3f8536110a64bc18112f225c402c80550016002400383fd07fe1f943f188dd0c3e188430d8c96992b090c21983aa990b0aec1a0840701d20c8a4a2c1b31cc50f0e1e18e269093184c2c1481192562da44988c1d0b06251425d4025830225e44b883410576002c00480071092248401285d105c225e402b80550056009c0058009000e1fbc3f88995124639543e483f104021dec69f857d12fa164405f8ed90f2508067b48d2d010210d47be4025801600240038849124225c4170818106fe0aec4bc8341004a00a4408897d017e167c64288db0a8631642b386a511862334561887d05e20bcc225832103ba08041108968990b001c004800b030225e44b8834105762124490881112fa1fc44918875075a21fa408c00b0012001c4248921030225e440888db1bce38b2408c00b0012001c424892105c206044bc8971102210244ca8599192a181c6424c95830225e44b8881108122654003800b00120ffc46e83fd109224841708c850b4e001c4b882bb00b2015430f86211b9202041d58549048632b44c4884d0f66194c423481192e2002c00480071092248415d818112f20d0464a859901c615244084c95801600240038849124206044bc86071ede002c004800710922484170818112f23216716855d00ae01542fc8ebf192a1f243bd8f8907e232143f28643086610d42948080992f37240408295075521264b882bb030225e41a080e3192e3cdc71a8c971e6e164c05f897101c60aec0c08979068221247008f4e9c6b15042c980bf1c69325e4b880e30576))) (q (q (ReplayFast.packedGroup 6 0x206407a4c55893a160c33989f997c623424a4c48317ad206602889fd1012280404880930ece1a9446588f313e90c6e4048a0100a227f466387cf119627d4049809100e201cc3a587670d4a2024500805113fa065c3e286f30efe0c6c689848d093a15dc4f640519012280402888190cba329a40cc051140a1fbc4f480f510122804038806f00e627d468287c90f8a21841d683d70de61c2c73789e5012a25243248818929323ec43e8c7d18ad01464048a0100a21a7638d855f9a0a1f12028c8091402201c4a489f51a0a1f14379805113d203d42c68095166a2bd4498869c80a320245008d050f8a1bcc3e483ad1292320c02889f513f2201c3c0877f0c9201c4037807318aa21847bb8e6f13ca1ed415e855f0ce619d424680950aee319c4f6455f8efe192447888fb15ea20ac43e893105e20bbc3c980b1012a157c2bc89ec91af2c2c63348099012281446b89fd0fe227a44ea80f50b1a31743bc86490d5a1e4c498892b16022da434c872b0fc21f8c30384271ba2278246bc809140a1e043bf87790126023c038806f00e6065c07a8c190c86168c2c689f10c0e27b44ea87a90baa15242c1880d11a227d45bf88a30cbe198435d8c6918b63b7446b879f13ba02c4083836d1b6e02ba404c64901260244047807100de01cc3d287eb0fda27f44f4819701ea190c2d1858d0c0e27b44ea85411d2a39bc63c82bb10120aec15e8cf513c13a562a0877906ee34e43cf89d90d7627d42c18e951ec13ebe33b877305e53eb61b483089f570ed45244fa9856a1d8a624c6b7036e31244aa4ea595563a924afc95f06713e9e00a80d29f4b09143774f9d86160c1c0a58f9c9f470b3c1838fa187b20f6c0304f9f85a2198418583070d1a1a3c0a5850f1f3b09b40304ad78cca1b6c1358ad719113e6e16d82dd12493e663bc86ea9f2f1df41d283ab029e097c0304f3996762da475685830b121cdc3b8854b0a9a3ce2756cb3b16d23ab27cac59719e53e4633086909f17156c2ac89249eeb14440a780609c2b153c70a4f73827a04a27b3cf490bfe2e745fb8f4f87be1f1a7a4c7c90f8a0f845fb4f378a86166c5564f318e2e0fbc3e44f2984561b62658c6ff19613c26159846a9e032784007800d00222492779cef114ea1fbc5504ef18fd61fc453b467b8046008433d4eef92c6274c40f4ee59e9e0b143fe4e63809a24543814e558cda3c22725c0cd019e04a271fc5531e62311a055c0ab139123be4ea800f002200344774e2585763d9a701c2bb06820c826f7c7830ef60cd419c817301dd379e05380d49bc3052c0684dd58f6e229259cc49d18c5001e0038b38887f001c21f4add800e2b7260ac007182937160038ef09777001c5dd4713800e1c4a56cc00715b130ee0038c3a9b83001c78048af800e22ba21ec00708791c9e00387269b7f001c7254c29800e30a26b8c0071c49353e0038dc49a8f001c7014d41800e370269ac0071ba901de00380769a53001c6df4075800e01d201bc007006d01e600380788073001c01c4be1800e2f8264bc0071a8d30060038c00973b001c5ce4c89800e353a616c0071859240e003890298df001c6a04c37800e30da5fbc00717ed2ede0038bb6987b001c61e4b93800e2e4a617c007185d2b860038ae09643001c5904b2d800e2cb2030c00700c12b6e0038ada8e2f001c38b4adf800e2b7a60cc093011e32225fac14f02860e9a17ec5f90f921e0c2fc8995160a2f5c2be814b05f92f5e28784ac960b1c6c4ca42fd85fa0342571c50109cd26f60a08126932b17e43e2498d84ba091a4c2c3e7130a1c8c3e3498587ce26143e44989828a11ba4c2c00711ae2e724bec143025125e600388d70e2e0fbc38c8d7092eb0c24186837903a925c60038de092db127c24b8ae2925f062432141af966a24bc0d7496583c638fc34d49578b0a31bc07f47c3836a06be0d78ac880ab1c6c3e24029800e00e401b82b905760af449288dd0f1623f2012c1b1057e0bca00dc42700170dbc199400981c603fa003c01b00aa001c4bc80091e6e2632004c0250fde25944ab4007800e002c004801b1f1600a44c280251eea245c3e1833f06e20dbc49088ef11c21acc3c981b7125a2f9c4b88d2892cb1e2c4ca47c38012001c005801b1eea245c02a801911de2594490835f0f852596776802492bf325c19b47c38016001c00488ef0052261400d8f75122e015400c8de711b615247c586b30f2624b43e1877b1a6a26542fc8d290f5e1f141eb870b12ea262415e8dee8f87006c003800b001201544de801880ab006c7c58029130a00940058009000e15742a0849d00aa248435987c30f1626543f789271eea245c47785a506be31643c985d110211f0e0058009000e015449087c312f2255e3f789951ed23b947a447c3801600240038055124200a44c286b3093a150400d8f8b1eea245c477835f017e059e3c98081983215a202ac9650012001c0058bd7122e00a44c285411f1602fc02a88e106b62e2202ac025004f1e241b98bf48037002c0048007124601544bc87f1131a006c2d187c312f9006e01489850012001c005892300aa25e43f8898d004a059c1b6891706e623840db83c511de1e243f6899512be255c013801b0d6e3bcc4a087c300323bbc76685d111b61ea43e086f512361cf404087e28f87002c0048007004a248c02a89790fe2) (ReplayFast.packedGroup 6 0x2cb2020c04f00810186027806095b7013c56d4adf809e2b7a4bec3a9074605bc4be504d8d4e06e459a825905dd412e32586a70ce5412638586eca08f013c2f885ed00c141162ca8586994f1934653504384d20762820c3571de940fe32f8661124140f60278c150f8e09ac1864e6b809e00447354d1f809e188c3128d1ea0771f8c7d9833ca0731dfc28785110af93e7602781cf1e1e1a3c2878f9ca06f2cec56190170ee60c927d0c04f1f4140d6136826b061d1c5e02787170dd539b602780111cd903b605080ec976305dc5d84bed97da2392819c1e50d56192c0db8677181e23c2751cea30b0d40c6256857ca05f013c2fb85fb00c13b963b78ee4a05b17b42e6502ba0522a843d48a8ca0531e943d78a8aa04f1bbc3748295048d4096027800f001a004446e50238dd21bb433290218526091a798c04f1e621f1280fca710fde2a5a779cef31539407652d87ef14c9406e02787eb12e2291280cc7870f41405e0f286b10d3d3e4e1bd8f9299e333c42c45015802e13841245013809e137403085eb022e1722808c2dd05b6245a807c01501dd3f0e0b68fc2a01b192c633500b828a0622804c59b0d66127425d5007823a0ea2802c3531469400e21c84371cdd34de16187b71a6d3e1e2da85af02b63e1a800c2a70ec93ffe3268aac9ffb10ac2148e6e9ff70acc2394ff9809e1d8c3b082b30a7a2e745c987cc9fef05cc0574ff58de614d43b04ff3881e0b0c1944ff1830a19027f7c7ed148d3fb63b1825b056d3fae0278633030e240c3b24fe98fda28e27f3c8a5129a1f5a7f2c26907453f8e7ef8a469fc31cb46894ad7809e139426e811d024a018456b80769fbf1cb45204fdd893a163c2a0864b0b063f5c4684fdb893a163c2a0864b0d523f5c46888ff0b063f663e886989faf2f8c5bf86730f7a15927eac6f51a253f4e24e8fd18d52344a7e7c5410b1e31327e6ca37058628d27e5c50309d12b1e1a08ac69f9329840db8a22937326e45104fc782e610ea7e2c5cf0b8e050c0934fc38152049a6e2c04f001a37127e0c1f106693efe1b98fbd875606840fa4fbb886e3ee63a487e292af0aec2a080e3017e164c1a28af31102221c5bf8bdb109a159c2e889569e4b3c945794fb7977e25527dac04f001e004400689229f670a646b8c04f1ae111362cb844c9df7150c77d455f8696157a638c2bb18e11c5637c87149f63013c09f80609dcb1dcc7724e9b8d6e3a6a3e1c0210f8525b6010896c889b0d242264efb857a3bea706c0331c19316e3568c5a9ec3164c7b04f7b857a3dea622c597188931c61a28c709eb30d547ac4e118f6638426dec5311b79371e35c8dc6915b194c4564e718d5639c26a6c7b11a993e963328fa49c9b1e1c56242f986de0be2268c78709a137de32f8df692930a4472646818d0225224c6c19d13193dde027800f001a00444934f6f81523dba5f5c04f17d535c60078d709e1706ac24686929dfb0b0c1924e95881e37626dbc78906da1e7a6ccc013039231ba682c3c519db0d046764cfd85b61e12645c03d06c2083a63ec9390745121e24384e698d31e2c16a8431066931960cd895e978300f45e08cd698bb0b346378cf50026257a627c015024d310635d8b54983302fc1a282f0940b3e3c4834a01834607ea4fec19d03a927d61ee87ca93db02c418749e9848a1baa4f0c3ff189d27765f18be71e15275600989d493b3004c0d189d5833631ba4ccc2bb0649036e63980db159d25762138c4091ef15fc2bc8555095912661928bdf0415065e15d8d9881eb2fa40684095895a024e00a80d08123192c34d408f859a3bf2039c19b03a901c6112822303360762037ccc51ba101460098126809f013c02889ed012a2804049808f00e201bc03980f50b1a168c4fe89d50fd61fc450289e918ba1ab43c9892b16d2306432189f10c0e1fda027c05113da179402740838bba12642b2405180a215742d280f480a315044ea8593012a28040498091011e01c403981970c86181c0288a0501061da43b386f30e96160c38488d113ea2f8c32586a918c9014630385410b261e1c63e88f713c232b44688b7f0aca31a4246849d13ba27d435d80510d1e1e7c0e7833f06ee276422689e891ef1e1c2a08593101a160c4fa88d10d762dfc3cf8c6911ed020e35289d50b262664041895d0d761b044fa89d91ec23ce44544c758ab21e125a7c34b017e0f1415d8f250abd23b640288ed0c2d2be607086150b09279629085829197156c57c480783920c3234ec48d0d1519fe069830c8abf102457940c789ca171a04ac0c713fa33f434e8d05100e1f2406389fd140a19fc06389fd1a0a201c3e483ad140a157c07a809507ae31d204ac58d13ea1acc3c9892d17ce279462b870b0129201e06389fd100e01bc03880731a0a30644f885490126023c321860701ea16344ea8b4f15d9031e2af86f30126023c68286430c0e03d464588cb13ea1aa40634c8b8c9627d43888c8a99eb0c2c0508c6e998f04941d44ca78dea19d263ec07100de01cc2ea861b13e1316e2ca8cf298ab150467948f3890612c240cc1250b9920263038c5e811b120c2564051811a2024500805113fa065c18dc70b0f89031e2c685a313da150462a408d9012280402889fd032e1f143bf877911960c6c50288190e9a1e7404680c713da25242be40c7919627d406388f29033)) (q (ReplayFast.packedGroup 6 0x1564793c9231e4e24728a3c011095d451614d828d22892aa65548a55068229ca554caa31551451688a8764a287188c2e391418ab2156c03c49a1802200344d084b0a27f37143a590f3067144f630c8010a2771864008800d2273426c7938fb4a26f44dc3d887ad14c544de53487b51535449689285cca1d3028c8744db99b72299c3da8a98a26b15642ad8076a2671e8422e8646a2632a547ee8a82a25f166c53e512d9b5a2a82892c4af096600544d051158a0e12ca887c28d0536420c872c5070ec90fde02e805f07ed0cc619890e52252003c88791150cc21a24892511586624394894800f051a0a6c00b87650a0e12b2887c33121ca44a400782930536154c88a86610dd6443c68a85c7001e0a6c146912b8c5e1d92894c17702de311a893c18700c1443e2a98013221e42d288ad1150cca447288ac07b21ca005c00990b5024e017425650e58662005c88a90e50cc21a24892800f024605dc2e58d1509ba12aa892c2db052e448e11f81a8a24310cc21a800ea2372a8454a8a831b62318a875d0eb223544561989114a23f27443d88a66a23b0a6c14986eaa23743d455051198b222a0a88ac017095e12ac330868900ba140488a911782ee05bc2e551158026003c5f58127052617343c181a8a22710e421b800ea21f15e4874c13f024d0cc6198910f21d21864889424b80b6092a889c55300fe01f4220853b0c86171c22f91118a5a1d92887d0e90aa60cc403f807d0026188c55c85c71c7e1354296812700b6092c8874b65857a2d92887c553002e12b434486610d7a440c3be87e0a2071e140d4878b03f143a600b90e922054436329869aa217194c53e5103866218648815109a106441e1b48306a20b150452e510380fa005c009905d8b96049c02e84aa866301fc16d905d1c7e154c1cf91030cc21a2435e8330a20741742a98017095a140487351019bea23d4480867721f143fe5198a9b15422a5452c8a1d1b560794071834f206e23c287ec8f5120243e487dcdf521ed43e64568a8ea1ef19dc6d58a41036e28b287ac7a50f5a2a62879c45b0ec9438e0e28fa2a0bb005c82e86bb095d417630c90e521c6005c25585010d7a1a2433082db00fe41742e5839f035207e420d8ef39de23bca871c6230e86438a86fc62321bd43c654b8dab152143be5498a3114ae40cc52250ed8e5a37fa6fac64b1be90cc60d481f906621e12875c7a50f4e2a6a874c4d50955439e30c85c6a1cb005c257505da1ca135482e50e58b960e543e550e3802e12ac280850721c300ec29950df8b8e43762a984aea1b7141c25550d9867e0d1c19c8f00a1af04740a583a8a1ab2ad419050d380c2137469450d1859e1bac3868903200f3e8480350cf852e110a866c54109762d6c42350cb80ba017c1fc50c9836e0d5410550c785ba0eaa862c33f0f26430e2cf8a1c818f156406350c1881610345584ecb921623fa61ececb187942fe1af8ba4a17b078c398869aa137003c84d50bb8a0e143432350b9855242de2118470a16b154c71f8d150b9942ce2f785530e4e1f143888bbb0282052c71f85cd1a2a15f2858c7650ec20a2412d86bd056d42be3bc8d2912063a92778cef114e61fb454f489983862caa20cc06d113210626f4c10b1bd142b601c833ca1571d143f150a980820872853c43708720042852c61f0fc1428e154821c9df702fc52d8efb14e9427672b909ca1432e4c3e6509f851a1d9284ec1770a620a6c84dc00d0022247272bc53102ee0a6c007417f82fe395a84cc42517d60b341b484231b8a0ce284bc7670ec2099c15b509590a2206a7e0c2cd06d63f02849c061095215da848cc6f01a6016c0ea4bdd97ba0402847c4310fd1404e30e9012a11b0b4c168891ca1171a9c1a387929f1b150463c41a78dda1ba40d382469d6b1cd47c64d839b063ad2844c72d0ca6316a843cd2d0fc61d0c6e250858baa16d2841c3e507c6018283fd07f0b9142062a98c4720ff171c08e84dd00c141f644188450caa320283dd079141e0d34505507986ca0d4c5254f078c8e3c1c31e50778f6a1ecc52f506d9c7241b43e387c50c03180460a40db85862dbc561838f064608a406d507586ee3932839c2270dd541c60e08306a0df1f243e2906d8e423052835c9550c962efa834c1c90d21418e3bd90630e8a1d0c0078f7d88563df2833c241001d41963858994a0c71dec7c487e302ee187c214800ea0c30f541e98060a0bf0aec75d505d8f96416e1f083df00c141662638824a0af3d2471c83df192d41561c18306a0a7106c19a50518c163e52827c73f0e8200327bac6a70d5e28aa027c04f1ee93e5e0278f969f47013c7d14f67809e3d9a7a4c04f1e913e7e0278f9e92e3013c4b84007809e001a21fc04f087d2b760278adc982b013c60a4bbb809e2eea760c04f1d811c4e027871295b3013c56c4c3b809e30ea65ec04f197937060278dc0915f013c457443d809e10f2393c04f0e4d36fe0278dbe9853013c6144d4f809e353a6a3c04f1a8d35060278d409a6b013c69a4d29809e34a2007c04f001d0036027800c8023013c0084c97809e325a600c04f18012e760278b9c9913013c6444c2d809e30b2481c04f120534460278d10986f013c61b4bf7809e2fda5dbc04f176d30f60278c3c9727013c5c94c2f809e30ba570c04f15c12cc60278b309643013c5904b2d809e) (ReplayFast.packedGroup 6 0x2b419883f5222e20646de8ea5204214c48a350218dd21bb43bf839f0b993a9614d8aab00ed36f62e385cb0efe0e7c37748f38f8a23cc6de84a7066244a4056867d223a3a948118dbd225202b4479867d0662129c30d8ea5a23a311c6d1812700b6050481087cb0dd6248c39e891d0fd61aec4904dbd815a23cc33e911d06623a940bb8dbd0022258a752c0ad11e619f419880c712c5368e2ad8da30019347e0b780750ab617224b1d1751a3e12aa479c7c5066202b4479914f12c60cc405688f322523a94811c44508823bb489d4ea5866202b4479861b229d258e056829b1d4a258a76cc2bd1db126865288353142923ce1fa911712c626848a085c71b7a14c4479805f204526861fa89a100221734258877f1a3f017c81349638536375c81140ad8f8a02b206dc6bb227502b606d86bb0662036c34480ad1a3e45944b1913b1196452482ec8cb21fa171a4b1c42112c5347e03f8293051a44d468a88190b9a01dc1ca811d094a440240cc55b1031258e8b2843312c6188c68f8f771fbf1fc47da49638866459446590fd22863ddc7da87f11cd502b63e29165015a154c7ef80db015a12a42a984a720ba258c8b286890662123435286bd227e111414d828d00ee45ec3038ce322561d942bc85350c6602c48ae838108e60eb48b08b5f8b2a2d7a671d08305a6338a8bdd165088a01fc68a85530b8d44fe82e896322ca0cc4211913b0662258c06d80ad0952154c2e390b51a2a14b48bd4b5d952e28bc50c86530e5a2d725afca9f1466291c50e90bf007a2d7a89eca2d1d06285a862c6c9070d02b606d86bb01593c9e54c8a571a1a28c216cc3431a5d02b682e916505b2111403f8d15066244d4146829b12c6036c344848d015a1df42e385cd21d23d3479340ada0ba0b648b28445051a0a6c06d8331091a02b48628f278c0e36e435287650a6a43cc8878a7f0b1e3c9a887c7eb22fe2a62879d17d2279431619880db20ba0b64056860720ba459416c844500fe345419891350536258c06d8689091a1a9435e910f227e43cc29a862f22ba431454c8aa122ff2a048b8c5412111457654b8a2f14aa2864329915ca18b1fac541917d0a822044862513f861e43a42e640ada2ca111489a80ac9e4f29fc5328a971e4e290a89eca6915362a0c5238f27857a194c86642d9a0ba258c8b2833108460b643bd8789227645da16cc0db0d76036c4b1905d1e4e0cc430384230d7a07d416c853f0ab2156c48e89212112246a16cd1750846459489f82d90b9a049c02e913d095544fe21186190022436c89f4f27a0ba0cc48b885590ab63c9a8bec58f150545c606d8331015b19f4056505d92c6036c198905d0aa612a485a91710fb61f742e38d1522f7149487e811b22f33b6c030517181b619f41989170a0bb459433e905d22e21f748bbc5c722eb140424084aaa2e7420c186505d8ab2156c87e861b20b945c630d80ac92c71f144b1515394ca290c15e8388a20309bc030496381b61aec8808ef2803b00744b1510181b619f419891010aa6186c8a9878b0159440630d9100a2df44148b6ca5b1492288c2268a0ca2cb01f468a9116a2b30af41d78388a2030cc488091530ab2156c89a80750875454e2e485c702de34548a2c07f0875440606d867d066210e43c580ad0ab2156c87e905c815b1e142e485c7015a43f206dc33107fa123435291450aa644a406d90b5024a0e543e590fd0b8e181c880841d084243ac30c909b00223ed448d88eb1b5623c4608c72d182144068a2855301b60cc485a812521fa171c30383950f9604741cf912907fa12348a99159088634fc1468077094601841378ef31bea06ac87586a50d821d9429a90ff2202295c5188a1b22bb07946225101a2021fb44a7915ca2c71cb43eb51598aa6186c2e35153885a10c430c9151a1363ed48a5c7ed1eed43f668a848100f1036e3e280da9fbf168c8b14dcd859a0c2a5d0cfc9146d23de47a89010ce643e206dd16522a636e48a2912907fa1234352914b088a0a6c14680db0eca44ac30385070c6612b48a886c111ee02c48748dcd17d21e8487f833f19a243f44a787d71be643ec47d887d1fbe34845d082f107763f228a8d1452252454c8a584450536036c146912b22ca1d9431985350c0e36e41fe848d0d4a1b0c76680b122b211cc1d6910f22a245848b5ca91152e2a747f0c6f51fc145863f58a671532295c52282c3068e1cb42ca916105e145661ba915119a21fac8788a190b2e4562668ca9914ae291450d872d032e33443eb5151953e44b42ca9158a29745948a991452252108c776914b22a145a654a8aa11b62344a8b3c369130145968a2912922a6110406d828d0536154c89591638af243a485a51619d5a21ca8afca6f0fda2a528aec7d722b71cb453840db80fe345406d85caa2af02a407740dba28a154c03d90e90af21634083828d0536454c6dc83fd091a1a948ab84230b461d9429a85070c7612b400a8475024e04bc0a08df50d8611cc5d3833f22b244b48788a671526263c4e589ff1532295c5228a9d143619cc33b81b10f261bdc06d892aa1e31fac878515991f22d6c25d5157a28a154c03d90e90af2454c2d18ef2a2ab1cb454c51538c3645468a2914f8aa63a9c2e3514d83ae09ba661c789198545168a283f5222e12bc2ac90e70021452e30c909b001a3ed43f58e6aa293))))) (q (q (q (ReplayFast.packedGroup 6 0x258c1fb84a90d7a1a2424686a522ce2d7c54f8b5d241f165c50c4b5f96be1fac8ffca31148a2a6439686530b2a0d7463d43f7896a12ac2839175162e1af48ff89631b721a2433e80ad07ee481c5a98607221e299454b8a7f14860af4906c65324171504904c58f18f1481e5348a9f15362a84519917d2272291c15e835d1d7624b465b43f787ee43a42e586191de60b341b49205055a1d947d98dc323a60cca902cd711b8a0cca1fbc2cd0b4a0fda901cb751c3d47762ad91dc815302a401b51ff92c601f468a920323fd39267248a68a407154c740520196021a7a8ffc07d1a2a12ac28391f8a3f71dec74051b782ea46da8ecc931143a307470f51b782da172a89cc5411505258e25a867d12c612a458b8689015a47ec2a982011de644e437591bb23b2311c8db8edb04be0acc8fec63308dd46de12391b7055a44ac2bc51398e82413c89c51d9a3b2353c11b90dea3f712d44b184a920cf187462391b302ca1d4c3214963896a19f48ba84ab12c61ba437785070e7e419c8fcc61d0b960594321420189c608028fbc237054b0a9413751f5948e0d6453b51f3859a0dac18342a986de00340f882a92151439e27190e6a3bb1e0c3bd833d1ae2477401c51f184fa29fc2c98a1884fb16442cc8a1084630e341c4827d046147be372823b0b96045c03051bd8f5646f258bc0ad162e154c30d91eb0b8d4716006811b238a01828ebc61b23ae171a8f6c3c514b547ae30d91d723d31cf43f351e796ce25aa8f2cead125535fe0a08d7ea3c724c48f0cb01202d477e5328a97145e29cc52a82c30ca60ffc80b83891126241a8bbc389071a0ffc205840d045a25dc4d98ab2962f02b430d8b170c3645da8eec7830ef607cc19e51db858631e24c4c14b1311476602d811b00ee091a8ebcd151552188c3f341bba12a06ea8e8d1d1149947561618a54a3a7028401b51d187fe29aa8e7c5910f2547361ba830aa3971ba414a86eea3930d1c1af8a0aa38f2a045228855143547163a482370dd5470e0908074a383072c18351bf8a823c0a8cbd14f216a3e0c2bc4aa98a5a34521fbc30b061a0fdc2318646896b2aa48cb84b5063546a652d84091491465e86e84b1232e3a9c7405197a3522aa43619197056a017428084af234e17348da8daf0af2413c89551bd87760e3289cc00f227146ee33290670dd546e6332823b0ddd46ce08b8121236601828dbc061048e032c03b51b58b8e3e0c2e651b39c5e01d2878d0e906193f366908fcc955343745544fc3881e2932554caa9096a1f127c1c17121d12aa67c191a70c3218742588607226e123435284ad00ba141c55486c31bea3f0c77982b50eca1cac8a390f123332aec4785147a362451a667cccf0fad3f0e8b4909b0e564662554c6191a2a187436185cd1f86437c17c8ef295472a8c5548a34a363299c2078a569b5746b42078daaa35f299c54e8a5714360b0c207869906a62c0c5794f5794ce2a7452b8a1b0586103c6e78f5696c32a7c52c912d143a2bd41a98b609b5736ac53051ada35a29426d5cdab14c546b65298dcb1b5146ae530840314dd46a67c18ef2a34f3a9c256850d0b8d4696533840314e9468e531840314e13e0e0568f830ef60caa8d0c1b7148912d62f784b4a33f1d141568764a1bf00340934f839d4e12b425786c300ba141c286902d21be3e0c093800d0e8a46661558764a3130ffc537518386ee0c2289fc6190a650b6615d82d8896314342f284b083af0b3c0eb509f8d7612b2479c293051a09ba056c8f30d12460c89f8559213e36f423f8481015a14342f58061231215642e7839f072a09bc3af9198a13f120c24085590dde4474555839f0b9e05dc84f519d847a1bba7a7cf4f15c1466e8bf8a82a33309bc81087550a6600428cbc6bd095936f60bb8dbc83af0b6c0eb5195948a295c0cb8a1a9d4b0b3c752519382e637128c8c3df0e4d463e2b78c32a31b179461943318ab20cc28c5c36322010cc600a84e50661460e89f9183015a05dc8c4c6190c56408400851878bd601828c2c5411501460e056913f002a15642408330a303163c659517f8b1e44028bdca7f0b1e29fc5328a97148615046598653057a3b4276cc7eb14d228745238a83017e0d7c76c90bea2cf44247795165829a053c1864e9d80fa3a728b0c36b1b9945260718a0ca27f02b42f28c330159117622e8644a2130b34884510180a632ca84fc531002142761669166a0470eec1da8a3881b714342598ea7095a154c2f885cf002a036a479c0ad0bca23ca810c29b213d3a7603f84449b7b01f40b78d150b9d23ce05687df8a1a12ca3edc1690c890cc619885ce8b87191422e87a08663050c06dc16f024d02b619880ad11e63a7433e8689223a36f42e191290fb6036c8408c47047a0e54375875504dd1f6e2a987db0fbe1f74375839b0f091f6e2a99081188e08f41ce86eb0fb632d26dece7907be0f841c980610a021bba2e1cdbd02ee02b474e867d223a170c19880da8b873a7433e88f3015a36f43ef87dd20421bac2e1839b196936f647980ad22ea36f2752cfa106193a764798ea50aa6408c3e583df07c20e5474e8060a04744fc75288f32046440405686a52252181c2a983fd1d4e40842e6872b0a6242741cf8fb50f4a1bbc32491478fae253c4808698a27f186c811510191e602b414d8ea72041408e8a78ea591e6) (q (ReplayFast.packedGroup 6 0x3e5450a43f59bea0fd474090f711e220ac2a08917922e29f2740ca7b0b3a28521facdf507ea43dc47888f910562d6c89e8541122d0fd67c68a7a81eb0fd400a84a30af203d40c44397890215642e6811d0c3a1864008832b0d821aec241848d0d4a3a0488a86470f2a330c3c290ff059e0e5c87791b7245b1fb4914ca6f1fb629aa07ad06101ea43c63be83a29d031b0424180170b46128c661864700c207dc3af87531af136be8418daf061a045c069421b81a212042ac821b0b8d11a615a836f08d136be4de90f0843703442408559002a086c6d785cd1d0226f43e644a59de61a9434484a7094a1af4887920722122d7a887d10f152e29fc32992238e5a45c26d7c21b01a212042ac8015015a17347408daf137a186c09e91b71de5487e0589172a3af06ac8844c8d949a32345085189a31229828dbc61908de0ab40084217842e0a7210dcf49043545c62c78c54a207407c3f7917114d543f651d81b7144d086e0688481090608042ac85cd023a3a0487e861b002e44ec77982ad0c0e1234352821b222a1d943959169221e45aa10dd0fd002e186c89d8ef3055a02b425186c300c24184872821b08d543f630d80170d12129403090e59de644ec83082a4a13f0a2c1374fe19f420e8a56ec1d707450a9611a82a4954f29542048a72922f3f845404797954e0fde1a6835114490fd61448235052a439403042018ab23a0410091cb0021034648b83f501a2171c280909e81a30fdc48b83f50f2e2b7470e88190b9a047435d80d1095d370e30c800e95bb0fd43cb86bb095e168c4ac48138f0e34b23f4ca5318e2285a068c0d10b8b168c2bc43f59026245c1fb80ad0b8a0fd42e4907f21fa0e641e987e91de50fd605683f7122e204c2e291031b860fd440c85cd1d0201dc1cc86ed0f8a1cf489d43f58a020fd456e90610c363bca6e1c0ad07ee245c40985c50cfa1f1430d8dc31de6140483045c59ac21f342e288cb20fe2484491823d0fd61fa448e45c59ac2171440c8e8100ee46da2e2cd610b8a0e941d382dd04861b9403a8aeb2275440e7d285c51631342e3c085c51a15358616d8d609b8717341cc86ee96330b6c58c47e98e7a3e643f448138f8a0fdc48b91031c3a173408e8e810c0e475c91182db0316370c3cb80ad091a1a947798619001e08fc15683a307a6018428387650e561b0c0fe916922d61fac4c789cb148a2a64844859519de15342a5890516021fe45ad8931102612fc85f803ea207370c48b91a69b8719f434492230d7a440c1fb891705b61e1405692291c3a17347408dc304720e8c132878d243e48ae29385310ec9370e08e82db00c2141c6e1522985b6171c9148d15155208e429283a304ca1d92881c3f7122e186c16d85c72452345411c807f220548a62e385c90a02489e08e8060a3af245c05691d6a447245c1fb905d1c3a206474080770c361f1489d51a1806e00e419f83470666249287ec91707ee41fc1ef87caa1bb0d0c01e80e30931245e2a984af0d76245a7c0ca3314b229dc2268a1c922f245c86e4d65a34228c248bc3f70aa643f48ba921d0b1a156c3c1877b0a7e1dfc3cb80ad091a1a943e28d651242245c01c803700ee226c45d892300f2436419e87931f1624b4498892b057630745808b691d7612ec2c1904512361464374872b1f0135961fb86891ac943f6344855b0aa61e0c3bd853f0f2e0fdc24686a522ea487487e89210032245c01c803700ee01e42c790d9102320443c950fd87ee35962a99175243a12ac28387830efe370c5a94b19848a0eaa3cbc3f7015a0b3c87e87970a1a15d48238fa11aca3a923cbd0fd1632168c76680cf015a154c1fb87971d4e12b48d38e8100be141c30c92230d8207546ae8f06a4470b3c007823f07460f447834797859e19f434484a90f0a1e5c7d151cd94de1bd45384b19815a43f42a983f7244615cc91482cf1d4e20648d38e8113ea1b0c58c92270382473477952298d1248962548ea4a44743f41fb89f5015a154c2bc9223019a3a9c3618041234e3a0458c8619244a489e03b913aa44b0b3c0e0800f047e07b415583a306020872911c0cf0aa60b3c2548fa100c20e8c67b823d046a08e4091905d236f186c89d50fd986646dc257868907ee02b487e8819059e488c3cd8c6ea44702b41fb90fd103212bc255805d0d12485c4fa8b191de5370e30c8dc29633186c58c52218ef6171a8dbd1b7095d370e00791231b860a2c3b2521f801e07cc891521d824618742e551b78d7646da90dd1350491448e891800ea36f0fdc05690fd13ea1a24255805d236e20647799217859e0f4433f50d38e7a434a8dbc4ab0a0e186c31e50fd859e14041fa8fa10d120e8c67b8ea5024a3ec411e823921f912c68db80ee87ef0fdc90b85a31d9a3d5c258855324333a9c8da52179eae12ba90aca1f19aa28d28f6c553236a42d468a807d21d13d5e35d83f69e8b3d141dd8e989a7b0b341b68dcd0f0a067c4c0432b8f0e0caa671cb7f19652c5e671917305a224824b1c1e51a7912d681191ed146d0fde8c687c5162e12d435289630d7a0fdc9088f5723c7299454b8a2f23c629527abd2110fd616547ab521381c637e2908ca9f153628cc52c865324030d442ca9166a3c728643968653081e0b0c1a78d2ea2cf478c3c94b5f94d22a6c5198a5922720b0c0f28653240220821fbcb17096a) (ReplayFast.packedGroup 6 0x86c32e82d905be2f7484d861d0cba0b6416f909b248a197416c82df2136048c8bd8b1922761a428bdc41f1de544ee49c917b03a52f765ee821b0cba0b6416f861d001e44ea5eec21b0cba0b7c16c86bd015a1a945ee8e6b24764916167869103a20724922523b8cba0b6416f8e6b0d22048c32e81ab12722b34377924909ba074c9258b19210210bc91d524b927249240e9806105b6053c1d4524984d2071c1d482dd124139ae0068e6a97bb086c32e80ad17ba1a440e881c90fd63f944659247818e248a922d2450ab2156c03a5245824632d483f85cf0f1a13742178f9697bb086c32e82df05b21af477987eb20363ed4091841f030a2e6c0bc8a8101b2166c5ee52438a8241128c3c78307553e6e16a8f9a85bf1d0416f4fe58bce461a62dcfe503a50b66271873f0dd1086e35e80ad0d4a0b64303821b15362a7c51986531de6186430e909b242210b415682d518b614fc89c85e50aee15f4318912b08de0a541e891e59cfa0eaa62dc5950b06316c46a884d0e56307458089330eca1a7c3c985350406130210dc2d90c0e43ac05686a523ca490c54b872d19de2c044a887d71de6443c1fe85e50c3218741e88553156e15dc0928631043639aa921c6071de6443c3f585e50c3218741e885530aee3ed43189241883a086a8f2c2d90c0e43ac35e80ad0d4a443c2a991e5145e2a7454b8a430e5a194c67788ff17ce242c2f285770afa16340588cf31cfa28643ba85cd06b60bc426287bf0da547963528607221e02b492087eb153228c4522872d06ba47943c952418aa6163455ec5e50aed22562c78cf290d7208c43582a285b30b642a986bd015a1a942f28b9b1196171c2bb857d0b1a02c473e903f112a280c4e78a9b146628743298367007a1e4c4988933183a2c045ed84c1097e1a6485e81010a3613cc0708abd0a6d225605886bd0d4a1fac54c8a3114361cb41b3803d19de24145ed8b5b112940fe81f869103a207247d884d9124148fe3968cf2833306b415f81e1033148f626f8078a44f137c008518b8b9e140c7d085b999ee0ea4149824885b31af405686a50b72232c7798b530a7a14ec8c58d1d023a018491382d897bb1fac5408a3114360d7401e90bf017e2f72913c1d1242d462e830877b2316489c2e4523b94fe28bc5218a5514322f061a182bb03ca2f02918c7ed153146de13483fa8b731af405686a50bce17ac0308ef320c2462c16c81d1242e46dc0928ab685b33bcc2dc83fd0836484488787d105b2290c8efc7eb14890b6616c87eb1bba2a645188a570ca60aec69742d9945e2a5c52a865305b146de8728691073e1dfc32f85cf09d214b429d8eda8b730acc830923108de0b540c28f170746455c11c825d0b720cf28c5c7790efa1e34348841b03a231f28bdc269074d449632f8661006d44064568a968fbf156400881230b9d02b689280ad0fbe0342879c7450fcd3d5e53983c5148516e62dc81f4815b03442869125213e02b276fc25f0f8d02b606885e9015936be6d98e489af317ac31b80f59dbe0182056cd791eae120407a90f30ab2173c00a80d10286049c0b2807b224a14340308107002e1a242e880ad091a1a9435e91b70fca36e412687e70efa1e2c39587530eaa1914137858d075a462c2388daf067e45ec3c98931160244046778a7ca31736e48ef923b0fe22a048c58a30a47729ac52583f7220143ce6bc8f570902156407a85cf002a03440a1812702ca44942868061002e1a2405686a521e62aac566875504be11bc77950f38b9e050c093816500f601f428680610ba2123489b824d0e963bcc159876508e209bc29a833f210643cc8bd91f10f2624b45bf87eb238d46463c185bf1e2d3e0689c8f80a2d318e42374d79a24a03d4068850d015a1aec35e916909561f9400b878b1f2e465c0fb8143024600440308745054e35e28b4d12501ea03442869175095615642e7814300c246448b4523981a63a928b4d12501a214348ba80f5095615642e781430cfa01848ce86bd0ba202b424686a51de60acc830846b067e47c48b48b5d0fd644045405237944e07945265235953648ce3f68a70a4630acc830922f870211aa89fc53b227d3f8675282cf04ba3f82911c78b0fc946de39e8aaaa337038c50b51978e861f9a8c6c6530d3d4396159906104dd03d607a80d10a1a449484fc6bb0965400683083a699e333c467745b98522427a07ac0d10bd203d2252c745200103d6068850d224a12cc07a85b90c3643ac30384a501a214342f5806101ea1a2430d861d002e4392892c5e501a116e607a848301a216e48e59124a2d3466c54f40f5a31a03460688559090203d42e3513d8b461902898c0d3130123de6fa88f6811f1e2404751258c32187400850ff859e1e1287bc3a3051211aa667c63108d9015e5168a4114fa285c2a0858f00ad0a9683082a500c1086e156846e81eb1f1406884810906187430c80112396086c35d855901ea449435d85590b46465a1faca99234a0e5e3968ccf19dd03d606884810906187430c8011239602b410d832b0d821aec3038559002e005424686a50b9a04741cb863101ea12cc02f81d507ea343e68791311541343e6fa89171532488c54049178fda29bc7ee8a6a87eb18cc8758607055a35743b289c90e563ecc8b48d0f1bea43bc1fa877521fe43dc48b88f116d2163c3ba8582a1ff))) (q (q (ReplayFast.packedGroup 6 0x4a7664182dd0f094a6e0458085098149b6830926c85d70bac2b45299a4d64a5a94ac2b125294a5e15a8375210611aa935c53d24d54a561ba83e308d549e63879278a0cf1794931889721d2033c4819066a5270f640e582cf060d4a4652083bb14c54a3e465805b059e0f640e5867ea51b199416c928d001d27b60d589eca51b1d048dd528b8aa6017c2f28b9b018e419c8749030847706fc11d826ea513072c02d805f06ea420c94191f7061e368c0695287830a18e48278764a50b198c272893ea50706145d3500da01a2a02940c11d1fca48bc93fc1470c853fde26e8fa497bb0b745ee8ff7001949f633184e505b20b7c3ef527b823a173a803c2cf200e01822dec77f0b7a4672931c53d24c549e61ec82b1047a072c1374d358cca0b6c69a527785ba2f7293ac7370d3142068239080a4e70b3c7d0926c9cdb00347365271a23e1e9453a8fb520c249be3a082ad083a3fac237526d874a0e8c08e9264a4d71c3405692629297198c4a5526983c61ce4048526789fa19ca932c23d00c1498e38684dd24c3179c2894cd98d4a123466c80ac93fb09744fe525f893e1bfc339525b8bd241ba925c3d70f9947fe0b291e3827a0622846c2bb114940fe73e88969c271cdc7094f8b836e329a794c58d1fca190431e81870a7a018278cc59b14b939de1b18365140d37063968a629aa7033444b406d957a01b25c1c07d0c3a347257eca2d19aa294a55ec71b249524863fa88a4865f073c32e8dc10d210c7e32a86988437050c2e740d18b2a0c7c6a9406d84362cf435286bd01a21974384806d14d228cc4908691035607440e4902709ba1394030908d123a156c08d80c90f0a02bc19780d9153e296416181e506a2126401e8a1c92432a8453486bd0e12197459e8a47057a0eec3488a9f1466291c1ae86a503560bbc5f3925e80db0344384865d0d7a086c59e86a500da1a440d581d10392409c26e84e500c22af45178a651242156c169811b01921e140578afd065f0cbc18483e51de52bf606c8a550586079450c803d069e126255ecb3d00da0344384865d0d22074410d81c9204e137403084e50d7a2af41668ef30fd60da4841892301920c2255ed02709ca2af43c68afd1cee23842ad8b829cef103c352835103ca37643f58889126a496a57ecf8b1706249255ec7eb14cd01b610d911f01a21c2432e86bd167a1a940368a9d145e290c53283bb1de62af457e8ea91ced2bf65218a65057a0b64447894f22a60e1c08382270dd61cac3a987410fae39ac3038185173616943224abd9486299454e8a2f0e1219743ea87d3157a2bf4754c35b14312af62c6858f14fe154c55e4afd9d5a21cc57e4b5d900a23045ae4e7790ee2bf657e8b4080db086c88f80d10e12197436286bd0d4a3bcc80d87eb131e272c4ff8a6714620af41ae92590f2624b4498892b17ce22345808b691c0e01b439587d30fa21cdc37585830b123a5c11387710a9a0e3c34f81591c1901b65b48ead1d521a646a986a10faa1854309865503c601b473b8e0c8207057c0814ccf87760af41c348bd8cae3c62250c35d06ce282213bc1e304ed034635e821b0d4a034477984a1153e2a6c51988bd0e5e1cc46678a1d0b2a0d9c01e80e10f2624ac4998b6917b61624081c1570205333e2ca89cf140620144608a1d06ce00f43c98931183a2d7625f84c109e614da45ec59519de2c044988793114f0d9c50e44a18d7a1a942508a3115321cb46778b0112622a742ca879306ce286a250c6bd167a19a435287eb23c612849078a970e5a33bc5808951120a21341b482cd1b72184c42487d7221e33c429f83fd1ba6179406c8337180215f42bb91b50ef2033481f86910b920c1466744a18fd6483c54b872d19de2c044a88a651b72128445388b38c2a1f5a453c5a7152e1cb4677890516b623fc4858653145e27ec4e38a1916ba00f426084f30a6e22f44598823099a3ca2250c7eb152e1cb46778905109a23fc485865314ca27ec4e38db90faa39cc88788a70aba154c2f2857d0aee46d42c684c516ba3a5c36986fb094132de511835114912cf634280ac81a31af410d86a5196e2cf434280d0967b1a9410d86bd196e2cf454f8a33148e0d748ff925f925a49763c992078b4228728ffca9f148e28cc1ae8aa114d20eec15e8a9b17ce3aec178853f016215f49034b3d967a47fc54e525b8f2649662d08a1a967b1fac92c8a97145e290c53285530e5a0af41dd857d143202c41ad8cef167a0bc265bc5e5196e2a7c5348aa11db3291c54183bb0b363b6265bd259153a2a645188a4515020d742cd8cb712622c0445652598fd628bc5218a6514fe0eec15e925911fe440292ccbe71d32286292ad06117f148be83f85cb0f061b841d4521187a6370e13083a28437086c38486bd0e3e1c74600875b0eb20474779906124aa2fe490882cf156e16e45d8841d1b852fe616a8bf8a423418408e922f02ee10749088553208e173471f801109d1484630386a5221e484292ac11d24aa495e7f28b52954f2a9c54f5255a08e311a91ec48b00ed450e91e9142a4a7188c58652518a821132927c653202d49363a187648437086c925c5e90f894926217842d001d49160f28d0d05762c0c6b74cc785ba331a91dcfa10749462e16781252316232a8bdc5590b92171c08e84d900c12f7609288cb1e2e3f9210dc0ad0d7a) (ReplayFast.packedGroup 6 0xea2037c12100de200461786070d4a29cc2f490e714ca1ec4201831b072e407a400c80100de443e2f491038f8a44063ac927f17ed439e2f48f48994719dc5be8cec900321d4037431585761eb432581b706863434154c56111fd085e14983a480df01b40908a910c961a947798a9d0f4a0c5465186070c32187473582710d863f7453f806f152e45ac88086f50e5a124447f8b0117c6242c4a88ca70daa1f5c0d58251031e085c532840f14aa0aa44e482f8842f271c4c5838507a208bc521886710021534160882080df17942a9861d0c3239ac156860724d61d048069083148628642cb90e7120605042e686e100de085c238406f87fa108c03750e78bca154c056912b0aed419e15e882a99470c540908a9d0f4a3bcc0368a910c961a946518a970dea1cb48818185221e419c53f85e522d633bc24688ff112e242c87490e6a21f2a5c3968a910dea1e941e990611d963f9495551038242328c54b872d00da2a4454e86f51de60c543d2864b0d4a419c53f85e50c8645ac29e8cef091a420c47f8897121639f4873c6d3098a172a833c72d209f1bd47e9501b87a641847f28d5099473bcc036812115220c5454e8ca31fb629fa794c4d51e52144a574c8c31e590c56779806d02421a9457486070c32187473586c3008228642cb8315152e1cb467880d901c60be452a43158c3a186473582ad1432181c18a900d148611cc237836f07fa01be52a806f032d403615687411fd52ba65748121153a1e94779806d15221a94361900d152e1bd43968ecb8bca154c548864b0b8e13143698ecb19dd403602085e50aa6439c06383150b92469c81f4ca98b8e32a42e54f298e9a14ca764c889064d2d2e11a83a295d3048453f8a9d00da3f6c5484315856a49ac94c8ba725062fac0c3929f00c108ee7f282b50bd6240c11d9299174e4a7c1989287007104860908315137b17bc71c831b0f8a2fdc6888141216a225a18ac7eb00da1a9477986c324b22ba44de86070c3218747da8b4b21d62a648aa8cef19e23ab458080d91256254417c87930fae0c5452b4b4b8c3a18647da860724b20ad4352926b0e82420c7f58a45143642fc5a5892b08e242e456183fd032e295a4decae91de61fac090806d152649643528ca3153245547948ec90c96179435290830a7a190c0c28cef11fe2f8c66c8d53137a2e6a794c3d11d9329146778b01143624c485f4ca3a4d62e6c830908302820fe4481928a95d33bcc3f5806d1526496436182b50c961a9450d8ae90c0e186430e8fb5169611cc235841d08460a6c88f91471fd645525a5c33f06de1e4c52b892b16d23742574c7eb1de601b40908a930d86286c92c864b0d4a2ba48aa8b4b1946291463090be9947455454c82b50c9617943528375174e4a0c2358187235e33bc8f9842311fe06ac0e58fb517c62cd4030853b19b21bcc26a851296972a6487582b514364964549864b0bca154c35285c7098a33bc47f8b01121624c436986d90f2642fc3798227067e29142359293209e401a574c7eb0bca154c0638b9b234e2ba4833903e95d30ad44659247254d04865748c2f02412c2e5a58c568243048457486071d920c6c8814ae98242181c352910f1de6048430c87eb0c3a3ed41568a810a8216440368a930c96181c3f7926b24e21d047f592a314ce1b0c63c82bd2036420c5d3412182423b2457487c50eb2495a574c7230f890486764806d0fd63bcc5498a81251e447c5338121201a2a649528f2915d24aac4ff89cb131e1a948418a451616286a574cf2915322a040368a930d4a2ba40c392ab00c12c2e65190bf16161c52827c53d015a144c3b2902109aa1d2a574c2b51436299c4ff89cb131e11cc5d3833f06de29143c98fcd194602fc49683b715d140360908ef31d9249ac03081871b47169432041218fd64a3c533911f00da2a4c54089ff1396263c7798ec90d4a093c02f812115324a9492c8da3210629146518a1a9b472a64159824f14ce447c54089ff1396263c0208a1b19462914941929f1b46077437987fb089e4032651c64b057a02fc85f835f0ce224b45f18be7193a38a40128ca29b470acc02f929703964a7c479844504de07bc126412180be299c0368a930c962a04352870f018e1b0c9449259093a291415e812104be368c0c286430ea61bac8d9877f0b91368e063870f251a248c8278edb0a6a4332090c70f0566192c9238a1b0ab642fc1af85c9125a04842b08da3035647da947c7eb1de63b2494792a725524aae29e8b52a553018408e92571a3a14942e552a7919649ac063907f00c241844918783023a09141d4528f8fd64a9492c8ec900da2a4c50d8a81093a4a3c52290bf125a2dfc8e3524780b6240c11d9246a54b01b43614ec98bd23b2430385d100da1fac549880d1501375e48187411bad4a8e830841d08dd3b262f4806d0d864a8c2e887eb0d4a3bcc5498a810bce3f9415a9259093a4a9454c8ec921064a9a764c0411436304c522837503964a7c18781dd01623b243fd52a5a4b2174495292a7948a304c50d52a58bd6240c15a8fe50bce4a5c8418ba7066208ec94389228ac32f8c5f3856111494a8e3f585e900da1b0c2e88ef315262a042f585e71fca0ad492c9061093a010450d8c13148a4a5c1ba81cb253e106c20e830f03f64a8600980d2982742fc05f8c1312594a7e1ba81cb0439)) (q (ReplayFast.packedGroup 6 0x28bc0368653153a29943528a7f0a824b3454892f70e561d0c9648a550586334a97bd2cf14aa0b0c0f28ebb25eb23fc5f852cd80da29943528b3d259a4b2452a92f385864abe72e90169d9701b43298a9d14ca1a9435e8a910dea4bc453f85530bca2e6c76585c70e563a9c95752f18a8212747e98f030e560b0c9678a54a5df038c1a78324a5db10a42158e6aa5d7074434852e994d628e466b8a0ea5cf14b427452e595e6285a8b0c1cf22c1332600b865f199110f62f4843c990326dc4f58c811499451603e9144a5c717a47c4843ca4cf13e493352e18c9628fa96fcf7707fe3c0296ec5e525654b6e7f285c8a0273f9480985c6a5b3194c83352d78b9e140c2e451c5a376471403b432f86ea0cba49fc4e3127d4ac67108691256209ba96ad0250022003c0068f010f56006447582c30a82192c41551b98f1646e24b4c2c312d14b4e214842b1f694b465338a8114ae1504161882aa59f1e2c95587e2a59b29943a192530fce1e2c95a8a55152e0b0c0f286531d762072965c74508521f9a964c78b258e1f9421c8e6aa58f1e2c21b87e4a58b258c5819016a58710d493b8074a583172432190df82ca04f486f52bf8bca2e6c44b864324af0594874483d907a2d4c2e3853d0a76495a41ecfe50bd6179c38f82b3179220f295dc78b087210dc95d52bd89aa018295dd2530fc2003400780110e5633bc48d52b9a46e323295bce6f0776409295ac73d0e12453a667c7ab199d4ace623889702de43a2958c6610499453e32e911d0dd626343484ab9862e1a7a10dc4e305b2086c55c47178e7a1c2c38b87e081b7036c8a742d992060b62957c7e702de45aa956c96314a94aae3c58439086e494c73550678f6a419a81dc2d520754aa64988b0119494a9e8a3916aa54b0d744c850878b222a0281dc4310f16421c81d5299801e004447552238862488a947c69f063a20aa847c78b211d49c62f49270a51b2c343c59282a5173a4453d5289a20a160a943c72b0e8a003c006801117e623aa941c07d00fe1d0c21d87e6907b437c008883ca4e349c43bd843ca4e31f843a687c4a4af489c27451f38f16494c8f9524794c2298c52e86f518cd47de21b87e2a3e71e2c3f091b98fca1d1421c8fb4a36b28ac537896314a146ce0c38642a35f10cc69a80769f771e2c7dd516b8aa61724874857c8e2f1c5c57087c48403198c27282009dbf1bac3c083aa8e2f016c39e87791dbe1c5a8abc77d0611451e21586250fcd252e2ac894aa25b1dec3ee878b2146172288dc435224200440068018a21f1d643879256a14746cc1cf843aa03f17bc2a987c90f8a0f7460a850f0a0a46d444b4ff7823a17224b6c64b166a25b43394ed99cfa42d2756ca3706be28326f2c23d198d355614881a103f5354e092807896c31ec46f248e783da428a2f1c04d11ce178a400c347190d06fe0a28147061101be33f90d7061901b60368c2f00da26f4037806d037e2a7c35291191506181c92d91f50f2632e474843979a221f1211dc36f08360cca04dc09b018901b603792a5154206fc303806d152a2a7c35285951fba2a0c1cb89d114d23bcc11d87931002179430c861d213628741a98a5908460be494c89c922ae42d46a9423b8bca154c30c861d21360aac2ca86070c961a94496892b17c62da47568cd90b121cac11d8800872f4a9403781bf0c32187484d82ab153e1654303806d152a192c3528ef3083a0e5c3c9833f08d60f4450e835f148d0e5e20e8993140624c44958b0116d23ab434f8e970b121cac0ee80d9053a002c1218a5915361cbc583423b8aee2874020912b01c61bcc52c836b16c106fe80f8c2f047601bc0df8a691542274480f806d152a2a7c36183971003291c50e82bd0776192c4e7899314061a941af85a10f2624b45f18be7114a32c48268ef5178a2d0463981b119550e5e2f285531002420c1f2853d0c8606141cb8015234e354a5b0c64b125a24c45f18b010cea24766aa869e900328742d08375056a17943529283174e11ac0c3880115ea24c43c9835314b20b3421191c10612426c03090e909aa172a400c5e5152a192c66c8d53072f049c5cd423b80de06fc5508a9f04763b64534423b80de2a0c0368a95203e08ec3618a9f0b36192c352839715ea24c43c988012556420a400d01f06ea0ad40378a9f250611ac50e835314b2108c84d853b16a50e5e5418a95093a1a94633912d0de649ac944908300c2061c5d3423b80de2a0c0368a95153e174411d8a470b3612746098a1c847701bc54181bf203e01b454a864b153e1a942f38fe521064a941ba81cb061e010413e849d016208ec89c911a837f01bc80f806d037e0e5c2a98c470b8e1b0c75382b5207e048c1e8837508d6225c949841d1f62135484d439780de2a84036901f037e0e5c6d88a950c962a7c5418801148e166c6338af5126242fc50e480180de2a0c036901f037e0e5c54a8a9f0d4a0f4495282b506ea200423541bf80de01b454a8a9f0ba2179454181bf148e287413e849d182506fe037806d203e179c7f281bf0bca2a0c54a8a9f0d4a4a9494a8801883609f424e8b60872f232c1cb80c720c224740ebc70d1fed06fe1e9870f047a49f466390e5100224740df81d70751407e779910f10ea3bca400c5c1024a46e448e43979196031c48e824505b635841d4816f023a240c946412185b6) (ReplayFast.packedGroup 6 0x2134423483d8f120db441e855b0ab234f462e50dd86ee420c4f650a3944e293491b8a3b21fa43745085009857a06dc7eac82b11e22cda7e1c58f0b2e284209bc49d026d27b624e8f2f057220ac47888c3166e27b42b44f2f893a0c2418380b103562e2a784c3770f1220f4884855b0ab234f66f78d13833600e241ec36d1a2e0b3469e878512be198c8e9432994ee4b1452c4137807a103c1a78f2e81b7080c06d85530bca168c31e85770eb202b206dc2030d76036c41e86c10d4a169c6fa8ee106522a8454c898f13fe2a4c2a0858f22aa127468986990dee1be447f8b7f026d0ca68af83291dc32a045358ec78fda2a0a6f5c7ed14dd36ae24e90fa865337d47ea40db907a080c36086bb0d4a036c1948b5f8aa617945cd85a3227a495c2bc43299bea36e4194878906e22d7c5338aa115322a048aa8cef0a82163c47f858116c203645e18a4498cb0f8c7844b5f86e21e246fa8b5f0d3223fc4828be3109a31942a0858f114a37ac2c34c6586e21e2453e8a7b194e06ac62e90fc96bf1e246fa8fc71be615042c7849d0b0203645e1833721f60ae476345819d5e161c0ee88d1066a0ae445243299bea36e41948b5f1dc246c434c88ff16022f8c6d589690a8212742c0882092d33f0c52e40db8d4a080c35d86c1107a036c6328968826f159409b856892d30ff46fa83291b721e242118425213240947da800f001a0044737801911d6246c15e8541093a1bd478140db8d76179406d92b2865337d46dc8b5f1dc21a6419488ff14ce2a044b48a5686531a6447f8907160222244a887d7065215047ed88a50b0329441618a6086532974526923705860ca42c088209dc33f1c6e0872d0a8228b49798a5298cb20f477082030d763a747768df50d4a31945338aa115322a04549915519de150447f8b6117c629148eb8b3698cb3b841018e9d1dda1aec6fa86c10d4a402485183710f1237d454a8a7b151e298487c85410b1e23fc4828ebb16c2213415c8a3f0b0e442406c8c651689428e77686991faa23fc53e8be3194e06ac88490fca013080c74e8eed0d7637d436086a51f8e37cc7eac5410b1e12747ed8fd7146622ac7b08a1c9be737cc54a4fc794fa1cb45414ee180fa01742f384d519513b2e5338a3114ea4b1452b483d84061e1c3f0874d015a20f410187870fc21d14395925315aa1aec3528aa31d9647cc21c9113214e0034475891b003212747ea4ecb8d761cac6fa8db90d821a94765877522da39d673a82c314ae29446e5849d1a253b2e5d68541220a39d65358a4d258a289a551c42b25a6003c006801111d6246c8278018840701b41018717154538be38887c4996f15045d64c818ef21f82551c20300da1cf43f087e70f162a8c9238b3d25b92a8e03682030e7a1f9c551910f015a453c3614ab99fca4b02551c06d04061cf43f0878b0d4a1af45518a65153a29fc5488a550f5615042c7864b093a4bc4161882b0f7a230c6594aa380da080c39e8f890fc21de410d84b70d7a1e2c3be87e70d4a49ac88784b30dd644744a5898d157210ec7e390a3225a404c2e8825f1c5e01d405780b119022a8c029c59100a63b82551c33f060e2a8a640ca810fe229aa55cc73d056a451c3b292d323764b540068535115223ac80480188e4b1c942f987c4840701b4938820300da3b2c8df8c810d862cf441ed2bf254d080e76586a500da46fc64082031532421c52b8a310ca60d448b342039d961fc403691bf19021b0c3528203225e294c5168a7106a2079441e87930e5639d4498420380da3b2c8df8c810d4a194c1018a23196e3c648b38a4884073b2c3f8806d237e32046dc86a504062ae4525420380da3b2c8df8c810d862cf46dc86a525964be441e87550ea61d345a98fe524023f3455c8595149a277c4d58a210a82080a900d08303a24ac241ed2cb1f12451c41e42038ca620844158ebb18f23074580892b11a242f434f879316ae4114101815f16b92ae632982c3240215042c8882110563aec580892b11a22ae2900d201144d46fe8f987f1237d320664086bd00da491e2a985e50b8e3a9c9239283254e1d143a992c0a54f4b743f352478bca154c96592a70ea61d0c9604c819d961af46fa806d1b721a949678c8114ce44149238a610fe223c48df8b3b16d220ac5248bf125ef0c7482252cf8d7a37d43528a7d153244bc54785410fe212748df8fd714a6234447f892d208a2fc418b879299033b2c35e8df500da36e435285a719022a4c4c789ff23e62a048438a5725a212742a082c311e2230c33b85650ad23c0c64e8257026f04dc2f14c819d9601b43f88c81237f1e2c61192c70fca494c21c8f7699033b2c3f886bd1bea36e43528c8114de292c53586f5093a0b0c8df4c819d961af46fa8db90d4a32042ca8dcb149a29446338fcf093a23e42e88b5b16a614d425d4c81858601b496586bd0d4a4b3c53d897b13d6165497b854b25f61e4c498892b16022fcc3958ac312f61f9c8a383fd25aa145464052fb86a6284297cc53d0bce2d4a97bc5950dea3aec78188d111fe12448228b57160e2fc2967c5410b223aec46888ff125a2ae63c98ab920894b2655c87929d9736e454b86531d964b243618a2f00da2cf496792bf8ea64afa967ca65259e1f843f38a550ef20ff495981e5202e411c483871f11121a446ec81d1259b0d0c52152c99d96)))) (q (q (q (ReplayFast.packedGroup 6 0x73c1bc8f9f2007089411082ab03f53c7e54d86531e3d07e6719878706561f846db829b03f210ea763c1ab19d9394632191e30b952b365518e331ca22b340138e8b13a23b1c52d8a6b147229dc5388a250a821ac415e8fef8ca61cb45d64ec7a5f23fbc7634e8b8cba1c24345868d22ea3a2a7f7c5412046274495f8fef1ceb0af462888731056194c9188a9a959b38cc7288fcd20062b3473a8a5b14d6283c5258a392046038c1a28e34a2071dec3bc85c90b9e3f948ba871f0d152b363bd87790e123324784868b0d1a12ac49c8acca14f4acc1a58a08a0073f343cf833f06fa332473a8a5b14d6283c5258a39204646fa73acfcd1cea29745348a3714922d3c5064e75a0463b1c73a8f458fda296273ac541257e2e8c4408be71d7631445204e519c661e1c1958c0915821e7c929874516be10e48899003214e4adc47790251eee003400c8029123631442a092d910e52d7e21d837d02de2d7c3bf855b0ab2226403a4dbd8cba1c24345868d22ea07440e4902699931974384868b0d1a45d40e681c3204d32668ba82fba3962634377424b835639420fccad50f0e38cc3cf8ac10e861d146048d3903f20bec3bf87830ab6156403a81c9165a092c0d442fb82de36f42e485cf0a0613a432f878505f61a3a5afc5c90b9e140c274910319912a8e5518a931502299c719854119322d7c550911f1ea60b0c5b88a5696bf2a4c32587870fc22d7c5aa8c230e5636e47e68d1899332a8c5408a671c663264550911f15263d4c16182bd14ae36dc5224c9995462a4c5408a671c661e1c3f0879f0f3a163460492531b7246e473a4ba385860d2c64c4aa39c662a8c19f8ba31e8a0dc41bb837b1f9a4aec5308a51147e285407183bb1c694aee7e692bb0f563d4e2c78e5c9e8b2a8c5d18f4506da0dcc7a98a612577441451b8a23221f283402cc59300b13d4e5518f4506da408c3d5837317463d4c5378a15147e28ac2a082bd1d3221cc887882a9ea72a8c7a2837306da2e8c19f85411ea64b3c7f78a389ea71aa43c4832b1812494c21b843922264aec02b90a72006003447f80291d753d165518ba31e8a29848828a4914b628342c9849d089a352c51188d106f22dfc42a8a369e8b2a8c5d18f4514de29441ff82c31ea5443e3f68df518122a527a9c33f0a8228542c980e31ea62bca791cf2314293d165518f451746192c3d58e331a86163c78f8e5d1f9a0de488752dd8ed21d9c387874a9e8b2a8c5d18e330b1a1eac73a8e5d1f9a0de47a24e758c963024560872b1cba3f341bc86a91ce92e8e53d8ba306e20ddc1bd8fcd21471aa48514ba394ba29ac1da8a7b067e2e8c1b68373147643ec51382bd12522a0c37a8c0914f92e8e96e8a7a954738cc3d18041154629745308a0d220a192c3548ba314b62dc42c68ff51492288c958c0e303ca3aba5d1c7a3141a01042c692b11746292297cc7ed14d14ac6354864b01c6352c2268eaf11a2288c7aac1dd17c64ac41104aa39c663d545518b7125e539763258e5ca2cf1aa48b38a82a5e71e8c0208ff51e8b3d143d5864b221e3c7a978c2b5044608940cd904303b211cc1358d889e8b29ec5288a15152a28ac2a08f449feb0ad41118225033607ec14c82970ece18ec2384aa38f0e0cac6048ac124a64b2c3958aa29eab38cc7fa87a30b1a4bc453d8a6f14a228542a080e3058646241a58f54a5e31eac32592dd1b0a3f6c78fd139143a3c7c52c52dd94d628448e88a4d0fda0d2c16186a915062bcc6048ac1110a29f439592d5960233ba7face33174539762a08e5d1fe94b3e15e9023259e3cfc50752cf8c960af43d592bf017e0bc4439882b0fda44e295fc7ed14394ace1a08345141d4ac60d58b369bdf0b0c6ba89628abf0b0c45288810abd344e166855b0ab237bc6898c6e9feb1504325882115ea12743548bf3219a19cc3958ff4a533028c09f80d2a4e31aac6535257941e02fc23d52478c961274693522987ca05348ab52018d6228aa8f9ca3b1f9e28fa881c0150ab64b9c2e750358282051c68e85cb0a4a190a768c7270e4a3052719c0db0bd2440c43a4ca990ea17a47198b93162a142c8fc8ca89a4f3b442b24861948e28cc89c8d26814b30a41bb8e3307ce2184570826b206a02941834b3d967a44b2052c0a501a5475e1a1835b141546fe0718e34a3770a5c0fd516d815a44b62a985e521bb168c2bb50098a823f560f28ec8837f420c0df846c963f2c7c34c4d9985a236627a2c1e5081e3b22784c05d00be13742f3901319512d7e3c38ad50fc21d1c9694329801a4a62101c1ab0162373206dc20316be080c35d80db18123c2454a864b1542274453486c114661a94541926b22fa44e41949009148d0ca689c8a83152a192c519883d21ba0ca2784c20316be080c35d8f091526192c53380db1812447c36086a5150249ac2a0858f1e8a20f486e8eca9e8b29146b282bd1fa93c261018b5f0406036c35d87ed2452080c93586c10d7644b453d8a61145615048b68f09147e285415e8f44a2db1aec3608a2b14a2103c0f28ec9142944b6101912d1fb62972896d26b0d821aec352912d1e12459e7ed8fc312f627ac4db8a27147628441ad899110f221cc5808f390fa22fca896c6c1221f192c7ed8a27149a48dc50882c3202e0d3c5818c8c9d93352c071834f1d92236287dc7ed14d53c7e1618f1e9a7b) (ReplayFast.packedGroup 6 0x7c42c086b114454be6534920b0bd21f143798a5d0e4a1c2c5308dc11fa5482e52d91678fda299a1f8c69d0c36181c8b38c2f07e1482697c879c90671e743d1878906f90fc62f487c905c21f1413683f1025e0eb437982bd0e4a1c2c89b920b106523de3eb88f7129d20ce15e8a6b12f626dc5418a7b1f8e3d642018a270fae009c4a78a4d10ee220c422834115e6152c2a68832a2cf0af434e861b0c0e0b84980885522ce2a842a087b12411459e170861b0c0e4c0497e88559502215433480412606459a42aca7b1cd21aec6648854a6071b04978c37b25e23e4a980cee10a824bf455092ff96c223448f152fd8a820af43d59208a5f313443d152e394ee314450e52dba296426a96cca6f18a22852760c2ab1d814b3e3f68a80a5772a641dd87e8a56f30b46df8df49f7310a47dc52ab9e5a2872954c787085242aa940c00d00224a0294fc35714154a06007801890670d0467682f1036220ca934c65d0e12447286ccf5314a125561d782bd18a225545034e0b853e382a392c6bb0e493b0636087629953152c63c469d9c6607e486c8ca90c962a443298a970c9229fc3848ec110f62e3450c869d1ae53b065488a650b4e3b0454e83bb057a29fc50c80bf1d320bc417a8a2f067e06ac87ac2b51b9301041124ca9a1b207e46548a91185a07e454e81f914fe299415e85410f5620ac43988c3077632a45488e331b921c2450c8f0b817e35cc78582f49b9307e453f8a65057a15043d58845121a20ac43988c3195227ec4c58a9721ea2a7c3968a1907761eac15e80bf1e5a3a6417a87bd0bba177c36a8251045a372287ac1f914fe299415e85410f5620ac43983bb22ee295460c8a18995343640fc8a651c6632a487a51b1921e2082654cca9185143d615e8a9d0f563d4c53f50d983f243d42f490d90c96194c5488e2f152d436687a81f914e629fc53283af057a15048d8882b10e6436287ac1f921ea1924325865315222a5c779914f8e121cf43f386e922ea453a87ac1f914ca29fc15e8a9d0f561504415887321ea29ca8bbc78b25561f9287aca7f057a0ebc86ccc51143110062009158a1ab03042b34e138d56384a0d7c6ab035d1ed63da917699a343d4668455f8f62157a068c6ad01a1304e2cd8c12a167371486c4fdd8d523f72792c2bb1e4942163548bf29a8f150c8424c3fa166351a606cc0d173a41ba61ecc3d187e2e4a33dc32301d2039c86a41af8cf606ba625c7b3189545de1619176a19b163c86652458d5e4aa25eec12517b9440602d92809b07163c6c150d99ae243625f6c6ab17d943de027910090d70224435435586aa49127a3c41d21ed16e616785b89af3179c6bc4ad78a823d1a370c6e115ad40f602f903ca06f079481b4f11859e3c4210dc623043548c63559268a1cb017c8724fe180be3f828f6c57523d9347e0bb8d1ea3bb15648ee512385b6448a85ec653217942fe2d090bea10b1ea48424ac785762b1a6ebc05b1bad478e2c78e90a35f1d248d751e1855e4a7a0ccc6570331472e3918edaa37b0af48de43318662031a5b2c7ab16c942e61b790b892bb1e2c4ae502d8aa640b26a0c6651a8136be1c28daea14f111c85351b98c364b8a80ac07f2029133627784cca23f1f3c88f5011859e40427b9c1651ee52b8e2408ae2809f09b402751b18f6a1ec454b8717153d45be39881e9221925b6382896ca1b702641184c9999321a3281ac3af19d93ff65358a1117462932570ca69143a29dc89c8a59058635d45d141f983f22b842f4831a95c307e4393cc2f24b617a443a87c51a8a40d45fb47258e4e1c6c39287c50cbe2b8413482651a4a436c3b44f7985e2419c43947258e4a1c6c4574aa3951e3334516468f96061a820fccaa31c6607e4347837716aa1de43bd877d1ef2420c2f385c722ea3e7e282868a9ef30c1c18481d125324b6a78fca5d150628445268969144e48dc0718ff31d9222143b891e0995715346554e7583923e7a347c1f91c662dc40fc8aa30b4e3f343478a67131e27fc5408a4514ae286c2c9834501c639d455091b11bf23c9444083b707722dfc79691c709f2178a42acffd15051a3e7198cc91f9a1a3c52e91051492298c42a8a0c8d1f38cc7bc8f1f1ffa15044e88fcd0d1e28d45208a0910ab3aec2c980e311a2161a347c5411c660eec8b78a0b14a6164c05f86530eee20ac43e88c31d320bd442a8a21035612345ca87790d1d45be1dd85411c66103c7928a170ca63aec3bb88ff11262d940839103172a444e80b8a069e4b02fc1a28f249ffb27447e6897b13d626dc51d8a4d12d229f47e38a110776065c1a2888111062f9c4468ebb129e3bd45a08ccf0a961f5c0c7822b0c2618545594f1f93a23c7c5344f799f9a1e1c1958f7925961e7c929800f001a4adc008833f1ffa3c0447791bf003139d63c38ad524a64b4a566c881032d07e65518e3303f22a042a08acd14ea36dc0208a571436408c2268a30959b07e453a8a67148a0ebc15e8a810a822a8c7198acd004e28c450d8e991d1621cc6dc8a9916bf194c4154acd83f229145408aa31c662b345af8cc999923a2a5afcaa1223e29d453383af0a8239d450d4acd8f0e0cac3f08c0925061e7c14d8b5e83f32a8c56681f91c6636dc020902322de36ce6db804120463e046d99113201329ac5258a0f20122892889cdb70082408c3f68f80a047)) (q (ReplayFast.packedGroup 6 0x3d9c1be8d0310661e7c3bc877b0efa440c08e8c01165a1a2c8db893922ea0e8c2e386352041347663a86bb00824c3468182ab17fa42b42f5811d1a3942b615586bb1802018476081cd1f66087a681cf771f6a4a0484d8f0111de2d3c7374c75a41a1c248ba927d186612ac29e8e508c531aec03e807b0246440c3ce862918ea1d2c2f5863518021d82314d20d0fbe3d3c8ba8c33222d0fee35d8f670f124c2c6db879d1d16163499c86070c32187431490ed085a4cec85683fb1a06369a99dc0ab23b90fee16a8789198642b432f812507f62062876d28121da426a99cc78926161aec7b384b1267201fc29d90970a5a39442f385eb1fca30043b482631a4a2cb4241c48309554ce67b384b10d761e243ce858d261636dc7459339085a426c96d9336a6731e2493b90ad01de4772876c011001a003c736891b0a821ac48765337950227fc4e58a9922aa3ed45188a1b0a82194c13886b1007a22b458f8cf3120a146430a8b5b16b936ce6d98a36a66b05142395205979a106c1b8863108e24adc1459204a667197411e87130ddd2a8e3b787ad14fa2a8c52053319e4a28721fdc4e91e2e0fea60cc2bb18314cbe0e89238a65b3f9483f51259fa62a52856ccfd05aa330c32f91252159300e0918c0324393e7e50d8a31089a295a7a7c7df024649dc58c80748fbf01ec03e87de98eb048c90e85c9170645d43bf8f9e980718fc27f8b828963048c03d82d5085e31d41d58f1724ee0e947f2917b096201d422281a11706023c1fdc05d07f521d62f488751e9e300c1f0905b0a162c54321921d0311320e4c0878519064242995c2990de1369e16e8125001a02bc10b814b01ad0aa65198a59152a369c1a181b705760aa2994c987138627dc4125327930626fc4f98824a64b291452b82bb148a295c50d9323868a335a990c44124094c7e15581f104454c56549864b26294c76167867f023a085a67ec66119f9085e10b83a8a6371da43b0828f056d4c665408a93093a43ba98bc6f514814c563548b36a4af495c5374e8585b63a12989c1d920054c465498a990d522cdc227c44f0ff54c3e42781bca61b1afc811530b86e635627e5c5cf1f961722984ca39144a0c54538530786820d2450f4c878682321a982c26d07f500e628784b2806f00dc01c8338a6071dec3cf530193fa0e8a797c6a91e5d4bfe27191410b9943463c38d3883af0b3c332824525fa434439f800f02460ea40eb8fa09977150465d52fd8e82090c86852f380b6074459652c38d7e0de47ce4f9b8d2202b434648fd9ae200446e28f011f3623f295dcf1704914ade3c482d5066949ee3588a2ca41b1aec74751af8c4a459e21a87e4a2371e1c40992531b7a4a043128ad493f327e459b4fdd806200cc7574f4f9e9e1f127dfc4351f7d36fe6df82dd024a32527dfc123163201ec31287df25853cce21984351eed1f7e27287de9b7f1d2412191af0cc613943784dbd8866446a63ac78905aa0cdc7df833c8d2f198c63a42d989c649ec16c444589ca091403a41bf83f2187430c8f3306ee186c35d87a31b7a18c431781bf055a11c414d8766837f1d2c22281be814b07e430e86191e66029430d86971b7d3cce1bb8789179a0b3484c83350c623ccc9024ed1855a1d048068473210649ac6c3469783f2029430d8ae10c0e150476891e30b1e234446c88d316fe22244a78bcf1fba0b0c20788a50fae192c32a86570d2e1cdc39c89f3137e3fcc07480e715653f7652b8fdd14a1441648187649da32a548be8a590c96476a6dfc37725020ab46df8789179a426431884709b7f2a0497986c11e3d36ce0fc861b148e1ec46d983f5147607e43038e691b7e3f349068a409b6707e41fa8607147e28ec6178fdd14890fd61fa8a3714b607e430d925b22ce29a21fad2b707ea3b44882865303f2186c35d8dbd1b662a62787c6bf1e1d44160fc861b0d7636dc6d9804120463b2a1fad2b724b607e430d8ae107ea192c8824ae18f561ec455043f5a57607e430d860715c236dc01386a5107a4bf448b83f4a5fb2a8497ccfdd15292b8657092f914ea295c1618ad714354be62a087ed1496283c2c98724a577496c0fc861b1dc14ade0fc861b148e4adc55e8a390fda291295bc1f90c36291c51d8a3f1fd229142f487c50de63f4c18d8fe29d1f197474741bf8d760ddc5aa87610efa1c740df8c00a4670b0c7a9515f91fe405a882d15f152538be50a8a51199332b46628ba28e4b0b0c69e8cac8d3b1e1c21b90aa8b031a741f88a7f14ca187430c861b1cd601b42c087250c96194c5488a97055a1c243a087628e4b186c54f86070a824bfa2c0c3f10d3a186c5328a7f0a82181c2c0864b0ca62a4454b87251de5160654f8a7308061ec45b0894d0fae3bcc39685e906362a5a1f8c69d05c20fc42c0864b0ca629846df8a62985b299c42aca690fda296a392c5e91c5d160630d86070b024adc3b982e10c96194c42a82e10e4a39a435d8cc925751c9602082e1152628541dd91e311a22f9c74c9303145516062c085e90e4a0c6c6fa45818c360b843258653220a160435d8cc91859441654a8a9b1b7f1aec6644c2da4662a62614c64b0b0337ac54943f18d3a186c30c861d0c0e0fc452e8a6925f216046168dbf185229846e086f31fa5160652e9025220a0b8488f858f1f1a0ae47e6878906e2108c19b833501b2) (ReplayFast.packedGroup 6 0xaec8664d039b262c8400b800f194700ec89f4c7da202240a257d22d26310aae7b392770f120b542588355140203bc29d833d1a3a1d940fa804f1ad907b630c861d22a1034e0bc82df1ece07b46db80d3088601f409182ab0e961f7c0eb84af1a3e01d49318fe51f423792155c2cf212e14f47d083a91fda09847f2922f0e51034e0f68db7059e05e416f8f6724ee0d54155821524a214ec6cd873f1a3a3c547f280d31fc10aae1678d870ec63e8493987291e2a09ac33f41ed82f20b7c7b3883318ea31f41be879f0ef61df40f6844300fa048c2e485cf1fca18d484b92dd0e961b9413283a883db1df493b835503da085496d853b1b360aac68e4c7d9ece0b7c0bc8c750962280429d90970e561cfc9168c6f150531d65408a93148a28c43148a1a980729ac7e98a6e96272a047e98a92940323bc7368329250239bc314c54100b10d5615b825b04ca0e8a155cfe5009e370a10ac07d1e9e1d2a0f6d0971b0e1d8c29d892f024604747368f770022003c194909b1e0239bc48186ab06aa246a0bccf670d8201040bc86190c3a454415581ed06f21e8c111862f05321d9a0f6cf67004e1b040bc86070c3218748a882ab00820b7c0f683fd1a7e433c1498ec10ece361c10f85350c5e09ac3ce80610efa04741d483ad257e2c4c1fd86290b1e150463a87a50fda3d4c53741ed8556187430c86c11ece07b43ce862f0ece1da47d98215043e0b6c4cec26b03b107b615586c10efa08547608d8714021df479083ab04863c520bcc6c10082009c0bc807b055626741bc8223044a433c0f681cb24ee01dc588cfe522f526760bc82ab00f61b04020802705be3d9c4ce83fd1a7e433c76087671b0e087c1118535035609ac19f8fe500c21ca408e907f245e14fc3bd83ad0f3a31f45418a77152a2964523849d0d52192c651499d82f20aac03d807f0d82010401382df1ece300c3ce879f067e2c4408e91ff133a240c9828d031f663dac10f826b1fc9340e3b385350c6a4cf41d1829d0572077477090eb1bea43646818a95093a1aa48664d03a1d637d42a088a5110235bc19280e3141d2676155807b00fe1b040208ec10e561d047d9821521d6087c15c81ab133a2a0c5508c6f9b6244924cecdf5133a2c4e9678a6a933b43642a0882b10e64c94974840913392c465898c1f1fca013c5884c1fa67a461c2e44b1385561b047608769052a085431a8b13074d300e15586c10efa08547608d87125e280608e8061260a2d2a497c77b1f2e172210ac07b00fe0a547d983ab0746087c08e91b682f31b0401382df02f20b3c69c83790ef61e8c2c68215088649dc63781cb03823f948bd88eb003224bc32585411e5d085603e81230b923f9431a82b125b905e63608041004e3d9c0bc84431a0614ec68e85eb1fca0ac46cd826104d64c1410f8a01074505e6360807d024605e40b482150e96300c60f86430ec21d9c1338fe4983f14f431a8b829807048c3608f6718061e742f58fe50efa0ac43b18261260a0ea210ac17902d20ff409186c1004e0b7c7b382150e1e240c7f2901322021904917853f0ef614d41d6879f067e382210ac17907fa048c03e86c1004e0b7c7b382150ef61df42e49013056208f496e83a90a6a18d41d687a3183e3a8e2688a46983f0fec31490fb0b1e150460f8f251cbb1fb450742158fbe1b0401382df1ece1e743cf833f1cba0ac410c82151fca404c465921d1a3e1dfc3c18445035139763ef84af24c60ff409187630ed214d431a85c91a3e47bc29f878307520eb4704cc7d150629649988a4698fb0fec31490fb0b1a267463ac2bb183f282451f80e3093a1aa4751499d8f4a163472e8f228c532a045228f2514350fee6c58a5682f3048c03e86c1004e3d9c93b8f4f01e21d2c0bc81831e421e7431b863b23f22e0c282876085bf1aec1fd86290c32187416f9251133a307c69f828d05262ff43b1871f200d307e63a811d253230047f080610a7a307c5fe4c75859e33dc1d58fa105122ff24cec61d0d760df4419879f0c5e267469f828d0ecd26763be87791ece267408e8b2d236e31f24cec77d0ef61de479083ab0bd608fc2e691751c110b7e314861d0c320fec35d8f6700824c3468182ab17fa42b42f5811d05be0eb410b877d05ba1e7406a863102a10b7e7b383fb0c52187430c86bb00824c3468182df21d60aac5fe90ad023a17ac30392bf18ea267469f90cf1d82087c37981c3220644d42e684c51fd126767b383fb0c52181c35d8041261a187430c8d0305be4afc63a90eb05562ff4856811d0bd62674379931d0ef6173426291031fd343ec3b9933905763fa299cca5323c61cb4369890b11a14c7630392bf1ece340c155879d0c5e1d9c14a83ab0572440a95fca8314b2291c6388a1ca20731d487d8d8b2206283c6388a38a2072b5c95f4d8b8fda292a63aca7514ae1024668499d85561aec3b48ec10c5e0a544ce877d07550b7e384865d05bd18a61fd86bb0c5231d403f853b088649dc6c58d1d0bce17ac7f28c01265e366c1be825b04ca43c43cf4d8b8a761aec68e85eb1fca30041588d9a9a3b190c8ff81890b92051c6c54c758c5231d41fd8f671a3a440c928931d0bce17ac7f28c53265d4c76465892f263a07240e89338a67b232c11f8235267345ec03b492f9f420f6c29e892ea4a33ddc9408f0111de494473651038d76))) (q (q (ReplayFast.packedGroup 6 0x15e02b8a8e83b7406c231804f24421e7a0ebce690d76010406b8e8b0e9614ec30c852d033e2ff46cd9061034b35f4600419f85663f9432185c708ce4c0a078cf6701a60354076819f0d4a074c0eb8df521d605e493b80f11ab6280429d803b0de61d6c78a8d03034a41841d1846b05720cfc3cd863d0ba247cc0f681db055107b68518a7a83b737d40ed8df3196d076e02b872d1fa5069602f85e7034900ee29d8edb015a3f948bd86430076061c794806083af03b4935926d0f021e0c0bc82d91e9e28020e9c78905aa0dc45e883351ede3ef20cfc0d501da3d9c5b8817924ee067c0788d5b140214ec3b3876105663f9439481a5a2f61354651419f82f23d3c500853b18fa1d820bcc6190c3a2802076c6c100824bc206ace690d76010406b8e8b01aa14f483081790ec603b4159893903a60b6c1d141798a7a418438f8c010eba3f940c3811d13120542076c6bb1a4a120c34640d58ece1d84159871d18023f948308187023a05443218b8301aa03b46f386191b4d035e1bd8ff51f25034e7b382df02f2034c03d80d7059e067c0d28741052a0a6c1478df507463e8429e85e71a3a181c0eb86a503e5075e3b48f810de60a440f641a585be05e406b819f01a63d9c0d2828d0526076c35281d7052e14f43ac8fa1200e23cc0d582b71f0237d46f590fb166e23c459d8fd9122d0ade6fa8a811542295c51881e526210a5e7b380d301ae0b7c0bc819f034a0a4c14681db03ae1a9481086f31e2a07b415b8607052d0ade14982cf056e331c10b867f04d63f9418ad1ff0c850ade7d08395009e14142e541ed9542455458941d7a5fa075c93586631f42331c03b41db9b0e1d8c7d09007198e016c15b41a580fe12dc0f68fa10a7a076c30381a50d4a0aac68741f383e60a5e48b92f9150507ce5408aa122aa45c20d2c1ed1f4214f40d241ed859e33dc1d1811d024a27f433f41a59f0201fc25b807b03da1d9c3b0860705120a9c18a8f151fca3c1c2c68291266d035e06981791ece0b7c06b8741052a0a6c14c81f32632364c87d82970d5237aa06bc0d302f23d9c16f81a501ae10b498c8d931ece4c6430382918fda245c3588a2481af069430380d300fe12dc0bc8f6705be035c29a862f10661a94155829105be37d430380d300f601fc0bc8f670f120b5463a933b253a272419e81dd122e28cc6228a1c86ab1df43bc82431911035e0d2860701a601fc25b81791ece0b7c1aa86a50556035c148d319122e364a06bc07b00fe3d9c3c482d526764a744e4833d05220a2c1d183ab01ae1d92155c24324d60c5484f8edf024a0aaa1aac7670ec20a2415383151e2a1ca498285050a1e0e8c66387810f060b6c91e43158e1a240c259811d218e0aaa0f9c78905aa0cf47b783aa834b034c0bc8f6705be069435281f3085a0a4c98c8d93062a1d641fd84450a6a1bac32490fb0f4a37ac24e87ed1ade28e218ac42d1b26408463e831483e7069435280d300fe12dc0bc8f6705be49dc0ed9115055607cc98c8d93062b43ec14bcdeb0fda289451c8a71062a292a0f9cf6721d60b7c6fa927701a601ec03f81790f120b5463a80ef23ba0cf4661829103e6199c24483a30b8e0eb42e882971506163c2424297852e250448081f721f23f1c5f94297a46a1f0437a8dea83ef23d44808dab21f1076e03d8d1d1fca08d41538765053a013c6b683a305aa07da0d2c0d300fe12dc0bc8f6705be069498c8d9303da14f42598355051a0a5c3b183fb03b6111622290fa83b7240c38781db0bd6156c83f44459bd61aa43f6930883b701ec03f894b0e1e01dc0ed866522450d560f6853d034a3d9c1aa863510650d5699e8c1f023a01841538763053a4c146b681f6855734d44a5807683db01ec3b3828d054e3f9468e41a580f63d9c3c482d5085a49dc077833d05220a2c1d183ab0ec6035e08e930481a705e416f8f6703da034c06b82cf033e06943a982ab088649dc68e85e70bd63e84980923885571d34056875300fa085425b874b02d2075c935894b0c863e8403a8de51fc9069616f817901ae067c7b381ed01a6069429e853b0eb245447d082cf024611141d485eb1fca27f411e8c530cfd069616781a50556110c93b83551a3a1d942f385eb1fca0ade135923885570b3c03e82ab02d2190c32285e70bd63f943cd8c532472071489842ab82460b3c1aa8cf71e2e0eac3b283db1fca2c8490e41a583ae49ac63e8fa124e61d9493e8443056e379403a419f859e1e2441e836d1a263174661819f1905035e7b381ed01a6069415587530e9a12bc221807d02d21d2c32186450fbe17ac7f2879501ae16f47428bdd00e912be7b382df02f207b406982ab0ea61a942588c75140214b439f8e511bea17442f581890c8a16349168a83090b218454a42ab82f20b7c7b381ed05564c646c981a507fa1212222c123119648745c185c9088a1dfc37544858fda4022155cf6705aa12c4500853b090a1d9415b826500b6096c15544858a763d9c25882d518fa3c546819305055706241d486430b8216fc89f8cc3090a00ea0d2cf6705be05e40f680d30d4a49dc1558753042a34742e88fe52322069498c8d9325b61cfc87d8deb093a36ac47c8b8d230106963c482d5198603bc19e81a503e90aae7b382df02f207b41559319095e364e5418a77152a29645238a33078a4c1c15d8e5a9adf) (ReplayFast.packedGroup 6 0x1d1496591b91b72295c8438a9914ea194c1a686ad25a22daa3acc61b0eb12e6e2a08653125a24c44958ebb16022da43568b9b248510f63bd861b0879320e3bc8f9a8c4b1e2c3128d2298fb1d145a5467fa2ca19fa093c00d1f963f14006812709d131ee5388af30c9a35d248bc4e30ef21dec49f86f1122e004c1234c559ac60c7c6558c5498eb07941064c6f823a4af212ec25d04912586018896098ab2b3c073858695bb0034008800f204a0ca4737854115ba246a629c49d1521307e5968bdd839a01825cdc31d0d3d0ec61d88ad0972339bc5c88e6c971b00c441443f988d611c4830908304da051c1fc4b4b8f1647da590ca5b20ce28e2589c72514312c3e5038cc914412b76326906695530eb46764aa391022662500c9db1c82275a4e4d1b514c1255e1478a3e92972fcc549491780fa138c7e248fda3924014504412780ba136403a812691e707247c8489788662d2a18aca990c9a2a4a147ca5123120a3a10dc553062a186c10d487588521d243f348199f7e39aa10dc73d0fce1f843bc821b10ea38cc78492a7066217945cd91a722521c248e2881890eb076c840483da10a298240cc68d131a1baa3f4c1d11c411f7e65588a48ed7195465445bd91fa1e2c78043158c360c542a985e50b8e2e6c965876b1c6616f23b5d2cb0bca154c2e38b9b08420e4409187e723d6489c3a192e7001e225c02f82491ebe39f21f8cb01126242fa18ac5530c3617942e38b9b07e20c543b585350a7a14ec71984e91a2a005c24492a70e561d143a7875721be489c320811702de163403087e500821e2c44b868b03f639f43ef915d0396087a3efcdf520f61ab463d45bd8fbe1d0c55490df258245ac29e8757022e10ac030846f07c616f23efc5530bca171c95387e703a634523b5cb9b0246154c2f285c7062a14f429d84e9244e1d6621990f2862b2e6c2f283148d032954333cba314310abe1578d968c47010410f45bf8d5a33ba2dec553207e17220e3c661038e1a32259c78b067912c680b8a2c895f2a5c54886f5153912161678ea507b209741d4448385ae2c3a233c00d002200d2227d2df2049111675384450dd90fc61f8861b1811111675386810de10fc61f886230f0e154c3f0852d0bca171a21fc2df0eea11321faca0f144a0b7c52543f18aa61794896861b1a2a171a1ccc5530bde407c3e4843f1bc215f2195c2df0ee2352a16fc1e5069e038c502901685b342444c040d381a629aa0f6c1ed147d0ade58a881884b7096c12442ab93fa0ea2154ca750812295a14bd2bb07550a46317879c851f29440cb8a14842b291c52c8197143907e69558a8283db29ec0df92d883b708f438786ea83af01746d041bf947e0aec528419f9506291c5198a1d00b22a520bcc76b1545029601d861b03f221d43c387e10e560cac21a8433014a446c9298c0922420044194800d1f6a413c48d40d5a14e4a7a052c03b0c3607e443a87871e7a0cac052925301a9029601d861b03f20cac21a843108661e1c79e87e100824c34928852d0a52394405285e70bd63f942ad932e814b173c092839d014a1e1206ac43508660ff47378dbd1e6623f47da80d511dd03c618489fd25320ea206bc6530da903561e28f2481a7292c75f8a0e814b197c330807880771e3c01d83f103f20fd46d986070c3218741bb81bf014a2974534902514c2163c354864b1da2370462a403b81a600ec1678d5d07a20ddc18480d5083603c40209299075227f436080d681e30f446ae8c41039207443bd92991fca16e42e691752419035694c8ab68077034c7b380d507fa107c20d841d01e203b498c8a0102f207b429d819f0e7e31f401d81d2833f07dc6fa90eb0552076c7f1872d14a6255c50b40f18d76010406b80f10a7618640e9852d033e366c38f8c011fca061c7b540f181e24a020e9c53b0c321d9c159845f1fca190a078c8ef1cde3c0473680e30b2602fc1a2803d0576079464f40d59ece034c078807f00f603540768c7503ae07b40e9872b0e8243ac0ed81f78d5248020edcdf5051e46646d541d381a603c406a80ed00fe01ec7b381d703da31d425b82ad03a61a941558df521d6076c379875905520854235833f00ae1cb414881f703ba089c14e42159bea0aa437983ad20c20f4c0278505042a0a740ee82970c0e0a4415b8fe2852337d4148828f089e36aa147c541051d0a5e6fa82a90c7a171c2c6853f052d0aa61548a46852f0a5c7f187d1056f1cb43f442979bea0a44147849d1fae23fc3fd428f947e0a3c52842919fa62a3a10ac23f0732486c2e641db855a1d9429e90612546061c319863900c24cf414b41d78f120dc49028bd124ee03ba0e9c2ad1b0e1d9c83092a30c7618cc31c879d267a43c206ac2ad0d7603545fe829520c24a8c1d181870efa30046c4879c81e33d9c06980f10e56075c07681d3263205e410a8a010a7614b439f90eb03b61a943a68755015a4984830846f08d6061c19f806100ae0a5c11381ed03ee31ba0f6ca4d14760aec0f641f79bea07dc48682910da90a5e56e90e4852337d46e586f5147e1504147c2bb1759076e7b380f101a6075c07681d302f20854500873f21d637d4296853b0e56067c6cd86f303b611ac19f8057051e243436a822707461e0c3be85c71af21e72147cdf5120242140f941f79bea24040f986a903ed07ce52890171455)) (q (ReplayFast.packedGroup 6 0x1bc0e9821b066229fc037861b0c4a1de43c5843d14aa2a7424b8a651c661eac161914f1ea62a42312c61b0c4a01ba2c0c34b1431125e198806f1b7e2062198c06f0c360cc40e9c07f0e8e074c48b87e08663186c037821b092e1a0419888750e2e1cf48f487e1228e10843bc80111e024094006800f250238cc8a787ab05863d4c475433180de1a0430d821b092e1cf43f08f890fce1de43be85811c660cc48a7861720263f9486985c902361d643f88a5b14d6292c53787ab24651d665f5908714ea295c1a68a930d4e31ac7da892d052644745f186f315a6248a2c0c73d0c36160238bd2d323d11a0630d878b0c4b1cf43f046178e1e26943b1458183b64cb2133c26704da11ba24bc61b0e2d074e27187470c362ca48a0932d0b9e4a146a941279b8a35c45c8406f8c36049c24b874322ee1f9c0378e3303a64512037c61b092e1d0c3f392530ef614ec34084210c2e2e0c03786c3212d01be093849724a61d0c29d877b0c2e2e0c548843d095e016c54b8a9d0f4e086c53f85410c3645dc52a877d0ca601f434082b10ece1d943528d0304d609b4629806f1e060aec521406f8436331c0374497824e1a04735892f14ca189452a82c30eb22a7410d8a9714fe15042c086531d76290c47f849714e64bb40c2914717521cac51786678d62335224bc1270d0239ac4978a650c4a29541618759043629fc2a08a97153a3aec1c8c8810ccd049e1c8861b024e38cc24b874303a61f9a24bc3910c36049c941878b24a5049e3f983910d02049c48d862514a612142158185092e0cfc1a88471056a28b224bc91b14c618942428a530586086c53e8591092e28b40f286af0f2624ac561919b0649125e48d81850856298c3128a530586086c53e8ba9252229048df8a16890b1fc45384467925a42fa093c3910c3638cc3408abd092e1fcc10d84670ef6049c474842b030a451c55284850b2215048a3872b030a10ac0a98add174a277c4b78a490ca624b4498892b1d762c045b48fcd05962ea451086af221a2d5c18f8e0c95bb16445cd8ba49573283460c8a36954b1a041c8821b0c361fcc55e84971c66119c3bd81270f7223a48a3872b030a10ac6dc8a5d149a442c356827d154a0cfc1a88471056a289a552c793149a0b0c4db89eb12f6054c496892b248a2f9c4858ebb15862da4513854b0a9a0ad423891f1142232341ba81e7156a28ec3fe8d8f1ba2254c28e86d291d3086c24b8ca2890b0cfc238875705662ae2093c61b0022003c09344678f7236e43f2848507fa15045528f7d204a35c40078f010586119c75d888115ba0cfc1a888e895bb2bcc4774aa587fa296c525865305862294440907b15e6283a474cb971cd9125e30d8c230c4a3dda242d2811efa29aa1c8c92f0d02186c1c8891b157a125c53843918fe61a0430d8abd0722121424bc421232d121624b86810fe6086c55e83910f4e186c9118a6b0a76494c3a186530a8216443bd8b0711a2121430b805f170629bc635833f21c62a9230bc61b15b91216929877b043629ac2c885410e8614ec30d922314961214461882b05760b1c1628a390c2e01e48c58b8315fd185e4bb89b3043629ac28a87cf0b4e11d43fe8616890b1d0c929853b0c36488c474848511962a947f28c6b170629ba583d2530ca61d0c29d861b2446292c3d38b7f114a0aec51c8485160e2bfe5378927a0f631aa242d2530ef6086c535861b11d2232c092918b0ba2179c57f848491d31d0c929853b043629ac30d892722862c442e88b830aca127453744978d021fcc10d8abd072214543d3861b244624b4498892b16022b0c5b4853b24a61d0c3bd87e707fa10845358a4b0ca6150445282bb147223a424b8a6f17062c1c8c58078892f292c10d8a6b12ee26cc4f383850b4e41ec24b4b078ef6186c0e48b8319063f947fb8c00892f15043d38653114a242c5f186a70dea412c59a916f092e3b9443288b7104e133407486d7064e094478948e992ee26cc10d8a6b0a2a1f3c2d384751dca185e4748616872324bc10d92810b7a0044006800f1eee15042c8842107220a5c08e8b071cde00a41a38ebb16d724b45d24b0787a2485c12e83a2957b1fc43f949538df61bf440d491b80220034007891a8c2f478c921815f0c2d1fce340861b160e38cc3f9807d24a61d0c3c587e703a610ea3f9cabd160e299c6dc868104362a643298a810a82421c4e5898f0f9e3ed43128a570586229444088d111fe2dac53a87f3228e254c39586ad18a92dae5d18a1a960f2af454c86810436194c843898f13fe2a0430d892f1f6a145429d92530e861e2c3f38a57084229d41a68b6b0ba23f945c18b0715252e0e38f8c8304c61d92583c5410d4e31ac8bf89311256125c5808b690d3e2c1c2c34b6ba4a6186c3a187e708421dec29d892f0b92190c08e818895bb3f942e38c6f0b9124be30d8435024646bc497877b25ad2af63ac843d0d02186c10d90e71ed22af492d92810022003c1948add1cde164409386a712561e0c85987928eb3186c21e87e50bd205bc88b8b1517051a0630d821b258e1d6453f8a9714aa15045b58a9d0e8a4b2c3f38a73086629941618ebb11021a025b5c61b237210f414d87e48eb3186c963821b0eb22dac3f892cb14e2328e52d8a4b14d6194c16185910a823aec46888ff125a1ab4964924296d7186c3ac92c70436) (ReplayFast.packedGroup 6 0x23bc6a580e311aa23645808889250e3cea1a4c2ab06920ca4470c6bb0b46350a1a4c06f13e21ea4006800f0022152401b8f010c960d2447090d111de39bc46dcd4b057634f21a4c03716663ddc7048f00855700dc7808dc30022003c0068019155223ac24e83490d820294736864b13e2150c15585d50aca230c59d901685570044007800d155223ac1a4864b0d8239b400c849d16663ddc01b8f0112464b1446e9033055639ba1a4c00f0022003455488eb006e3c041a480a513e2236c84d90d11cde0aec00c8f530f6e1ea446e8f671245236e008800f001a2aa44758019069202944f8864b0d5200dc6e1803511b639bc1bc9003035627e46c648db814a27c43d78011001e003455488eb003200dc78082bb1ea50d26008800f001a0d2405288da8693003c008800d1cda2cac4918f6711ba0d246068e6e869300dc78082c316663ddc1a48011001e003455488eb1bca0062595c00f0022003400c8543155223ac24e8dc30baa15944648c1d11862cec008800f001a2aa44758e6d0d6e006424e8b33006e3c046e188ef03ca024470f872b0a6a425a554c00f002200345998f77006e3c0401a86bb155239bc8118e6d1656483448d86531c1310fc4774db9891e1ff44a94b2b801e00440068b33155239bc35d8035006e408c25585070a1e017c98d4aa9801e004400680a513e2006455485d10baa36e2554c00f0022003400c80a513e2150c01b8f010d762ccc7bb8dc31656248c38d8b8515521ecc3e2891b18664832554c2bb0eee349c43e848d0d2606ac55487c6970b1c6c00886490ca61a2c48d8c3306352cae0078011001a006405289f10a8600dc78086bb16663ddc6e183c50f52382432486531656246c0d5920d19da12345c24e0996663ddc1e280371e020aec3bb887d1bcf31444774b339bce1e1c7048b551cde00dc7808d710022003c006803517322ccc7364e099ae20044007800d006a2e6473680371e02379c0f2806f13e2370c35286bb11d6192c2a48eaf01c623ba6f3cd710022003c0068035173239b401b8f011bce1aec475864b0d4a07945f88905109a23bc16f87751a95379e6b88011001e003401a8b991bce39bc1bb909b1cda2d543d187791c12168c01d4e098d6200dc78081e51b8627c46c688d516022fc468686a10652246c3958709241a1ba449b917497331b045cc4de79cda00dc7808b3391de11060f283430576038c1958cc5133100de6e28011001e35c40068b450f1239bc22083711cd22f4401b833311d6237415c842716e2367c84d86a51cda1ec40db864b1dda006459b803b11e227c42a1882a888337146b88b451cde1e240078011001a3ddc6f385a3004e20cc73686bb11d6192c704909b08823d9c5994441a1363ddc008800d1b8a35c4220833d05fa2cca704c011001e0034037903b005227c446e85490f6e3eda6f3c00f0022003400c8e091bce0dcc4778dc51ae22d14737909b001e00440068019014a27c43058e21017e370c65d4e21814a27c40078011001a00646e185d10baa248c18d90ec9c1337146b88b451cde3ddc47783571b860044007800d00de40ec01489f111ba150c3db8f7b075e248c628887310fe20ac2e886530636246a6f3c011001e00343c4803705aa4c822b1c56305e537961d78e5a9bc338e42fc826d0f89372e2fc85789b87165c4774dc19cfa36fe1bb87a29b7b1fc46dcc055124536ce61c86e89b5f0034008800f0fde1fac7bb892312e2246c396800f002200343f58923181a1fbc7bb8daf185e27c400c85431cde3d9c46e82bd1bb625c448d8c3d11d61934452892d108a253c2c8860b18d61f5c1fe91a09b633d9c46e4daf8022003c00687eb1b572edc49146598a9619644524b338fda3ed2416cab707a204a47b9805d027e20b42738ea513fa1c2437440ab82ea03bc0558b329b4f053c3024da18a0e14343214d97859a3e726c9c77506be0bc26c4ca5b0fe230345334d798efa48ea6b7c1490311358e264872f0da5356e027814f0cc61a44286848100c2097c3774d578aaa129c2be804f0d21354e1ba92928a3b27bc0378a0280071ea400180991a8e3b7428e84ce9a471ea452c806f149d34762d18ecc930308ac1c343b187660ec216cc19b0143260405082d885570b3c7a483dd0f8e2fdc8b281430555344e89c8d0f80de2e6a681c64d14a533de5258fab14ad331e1d483a302de34fa65bc3fd074632a67248daf2351328e6e58a56991b37648a48326990736c45504c7b8c161f5a637ca8515161bd45434c639c4e15a462ac49d1525314e5428a7914522a1c326849d0d6e318a5cdc5411aad2e5e53a85d514d525760f8895c97231eb43d78a86970747040304b078f262bfe1af8a1c95bb2a0c2a180a515191c663e4871917392b4e0e88060957b06ac17b48fb857623c447d8ac3101e21f44cc820b01ee0bca552c34705761acc79b43df8f8e1f141ef8b9c934b38544134203840615a24a4c949265524be3c087830915245e8f0806080db01bc03648e9885211c240cc5a324111fce0d582fb0c9219da3acc5290a62191238bc543151913461bc8a4709a21e72340c55d014918961ab83c50baa21fa30dc65d0e261a440e881c9204e125e2818060845f08bc36b443d8b2229aa198ca83093a2a5210dcc5314fd01be10d80a500dd074e5258a6f141e0b0c63d406f8c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9641e74019807a2d72006c0371cd600346d7909a801f0d440f28e94801b006c73680371cd61abc6e1806f13e200343c9892d0a920062006c01b1cda00dc7358dc50022003c6b8800d06c600a200cc0371cd60044007800d003639b43578dc31b8a35c40ae8fb5003224c43c987f1005302047bb40198022003c00680371cd60064475864b00de27c40ae8fb50f5222940148e6f003639b46e28b0105fa24945d58b8485fb1abc67c415d97ce2f8c008800f001a006447580371cd6006c736815d1cde0d7401481b713f10576008800f001a26145c2412d8f66247a068c7110cba3a32016c92b158607941a8893116021abc34d877306422da40684019803639b401b8e6b0d5e3714008800f1ae200341948f77010200646d5801b1cda00dc73586af06523ddc0068d71001e00446e28081003204b478081e51b861e4c4988b01005a1dcc34f402d805a39bc03789f11b8a00346b8800f002200dc735801b1cda1abc1948f77010200642a48dc30f2624b44168ebb12361c2439e8936805b370c03789f1006e39ac00d8e6d0d5e0ca47bb800d1ae2003c0088dc501021e4c4958b6900322d442a487a9025a3c040f28ac312622c0449688bb113600b40148999064222940ae88bd104e0a14068412d806e39ac00d8e6d0d5e370c0068d71001e00446e280810f2624b403789f117561e2c2138e6f067a00a417e87e31f6a152439e8ebb1235020619f83510692249200cc0371cd6003c008800d003216f47da806f13e217543d48543003639b435783291eee370c6e28793125a24c45bf88a31602159424688dd1cde2eac780882d0ee6020466a8107025a1cac76e84211b2120b600d8e6d1b8a2eac78081e5006e39ac3578dc30f2624ac561892d00de27c43d48011001a3aec4528321123619241fe87090e7a1a44375882d131923760078011001a006403789f10baa150c00d8e6d006e39ac3578c5911dd16f600d8e6d006e39ac3578329187a3dda194c06f13e2006c73680371cd6370c008800f001a111c1b187f1124636f438d8f67170a17445ce85f90f8e2374737801904d21edc01487930a8624b4093cb7f1c7a229200dc0371cd6003c008800d00363ddc09380190b7a0ca43f889230bf236f22dec01b1eee00dc7358fdf001e00440068127003217e4008800f001a049c00c906d1cde006c7bb80371cd60d6471c8f4906361f1446e8d451236344432680371cd619a46e18011206214fc227d0671e95049e554909b00de27c400d8f77006e39ac6e18011001e00342a181270ba22e147378359005236f4475844f0b7a23743db864b1921113e554909b0022003c006801b00de27c409385d512462e1473780291eee00dc73583590bae174c2e885431b8622ec44d802d089e1f341d6864b0d4e422c4968be317ce2294178904d0f6602e44b6444f80362aa484d800f0022003403789f1024e17544918b851cde00dc735870b12361ecc3268aa4824f006c7bb8011001a003c554909b089e24940fe878b024e00dc73587f112f2248a227c44f1552426c03789f10a86006c7bb8dc3001e00440068b3311c22372599c01b1552426c008800f001a2ccc0148e6f170b3ddc01b8e6b0022003c00687f1181a248a599caa9213601bc4f8800f0022003459987a90f662e144914b33806e39ac00d8f771fbe2aa484d801b1eee00dc735806f13e2370c0088b33170b246c39e806f0e162e143f18c390f8e0e4c8244b858ef236ca599c34d0a86194c4fac8a516d5113e008800f001a339c4918f670c0e003c008800d19ce248c00d8f77006e39ac554909b181a39bc4bc831100520d6403789f10a86113c6e188bb113600b446e843b0f6e0ebc3f38b8505e21cf41778e2901721824306891b20fa194c4479067070e230c0c782510456124a4bccaa921360044007800d0052006c7bb806f13e2150c2de88dd0f6e0ebc5c28de6889f0ff4554909b00de006c0fe8011001e00346738923187e25e4227878b024d25e67378011001e00345998bd312f204a40a189f4987f003c008800d19ce248c6b48db0970b00dc73583591b8621cc5f3882b125a194c325879312360ca43528c3f170935a6554909b0022003c006802900363ddc01b8e6b06b2339c491806f13e215241fe8dc51ae24b7c3db83af0f160cf417e88ef003221fc62885d110e61f1418d882b0e3637d2673c01b1eee00dc3f88e6a96670044007800d1cde404414b812900b60f6c6b44aa980363ddc01b87ef1cd50206008800f001a00a41618e6f175e237201ad0bf017e020200dcaa9213601bc4f885491b8a35c400d8f01006e39ac6e18011001e003401a86bd11d623bc1a98d4b165732e46354035856a2aa484d806f13e215246e28d7100363c0401b8e6b001e0044006803504460dd473788ef01c62b7e8228cb9217d2aa601b8e6b155227c42a4860b2112246c4b887eb1f692aa601b8e6b0022003c00687eb185e248a38cc71907bd27e666f8ce705dd1c6656f871891c3332447748c5909a1612226c2bd20d510fe46286a08693109c1994037806e23ba155c43f0ee2113201bc34921360aac5998f77006e3c046e18011001e00344708923137a27c42a4860b199236c2470c34921362ccc8a5434985562ccc7bb80371e020044007800d00de1e1c4f885490692248c8368e6f06820aec47088eb0d52) (q (ReplayFast.packedGroup 6 0x1d2c00b8b088a131f143e3814f0a111a6e3e287c7029e1de4284c79d0bfa018413286350ed1086635d871b115e1a6c3bc879f0f8a1f1c0a7826508c2018428685091a4a086498d469b8e361aec34d4e1f948e282451c8a3d146e28d43058cc8915f1c6c35d8769115e1de43ce86350f8922be38d86bb0ed2310c457428b85320a2c3b147298a2209ac4818c010e512a967168aa514661fac6068a30954b39dc5128dcf1c5a0cfc055c2cd084e1e2c19a80ab180a1f9c3a18fb303ea06140cd8471221231743ab85f70c8502ae3c5842717560b3415692cb1c3e39fc23586330c62051c316919f015630045528cf49bcf31f46f348e9855a23a2717ca2d0dea28aa62cc511009e3162710ce21173938b650f835f140d38861f48ffa9c3f0ab485b42ed905623c44618b3705da15a26f3c78b18463df46f34e0f8cae22940ca869e9c1312745084c338bf21f323e5c68d0d26197c61987ca8347068c8dd4891871e22442da4e0187ce1f326f3c61f001932b6071834f195a33146fc47278c0e182c3938a3c97771afc64d49c587ce2fdc391875b266a2712169c2d105a601d21f7cbfb07da0fbc5dd861b973a1f12003ccff0e223cc45ac8007029e186a064c0c900e9301630f8c049b874a641844daf8ef21df49614d2f8cba1c246fe40d1962a14340684c058c420032448c86911210b7616e8074933b3d44423416b8ea6191c0b5863c90ab1cfc3a0800c82bb01f40ae46db8fda29b224ac34318090d063fc849515a10cee384870f0e161bcc1fe872b0e821b7439f874d0ea21d3c39e800d02de05a46d788550db62a4c52b8d2f148a370c19d8a7502420d040fd899d180a188c5184dc3948a295c549816902ee0ff4239833f180a28c46e1837b1539370e1fe8a9314ae291419f8c051462286c15d86a71b7a0c840ee8dc315ea24c43c9858d08b9370e3538b350356188a6dec889126a42fa602c2bb19be30145784d2f8c96295c5508c030676299c5d38a310d563354580847306ee22140078a9c98070b3c1d446db8e7a1c2c481870f0e121d0439f800d1b5e21540b4817702de1d3c3a8874d0dba1cac1fe86db152a29643258c03067e36f419d8a690586370c5d38a330d5634ba6e1ca6906760cfc5238a1d236611748178fe50b1a2a0c7bd8a8c9b7b1c2c38487410dba1d343a8873d0e7e00340b781691b5e1c3c42a8c03067e2a54379841f02420ea453b81fb05720b3c4ce8a47078a24a43118a32980711cc19d83a90efa36f236dc73d0e16240c38787090db61d0439f800d1b5e21540b787510e9a1b74601833b02420ea40fd877d059e26746d98dbd8f3e3bca6d9c62306f9300e3d2816902ee05bc3a8872b0de60ff420f8473067e36cc7e68dbd1806250449d887711062dec5b787d70fd6370c32588450a7e173c700837b1486379c5444e0193722bc450f8a291bcf16b45b24dc3867e29445488af106f628aa601c7a50de6370c6018a3e9b870cfc3d2874f0de61fac6e1837b14860eec3e085d12365370e39586f31bce1aac6e14de78f4a1bcc50f8c038776300a6e1c64b1b8648546e2c3bb1251370e47f890717ce222457889b89b7b0cfc5308a49146e1fac532837b1f92288c50686ab19be079447d4db38ea205a4239833f083e1e940bb874f07fa2e9c1bb87eb145e29548d981e5205e3f9453f8a891522192c2a18a651b630b0c6ba8dd898071f042e88f6a90ab1bcc3a68425085e36c442a8c031b662a5242ac42f084a21526d9c42f0de61d342128db1180636cc53b8a471eb228cc0138ef2980710940b481770e561bcc3f68f6b205e300a6d9cdb71de536c65498a6714ea3bcc6db8a451eb2009c5184daf82d205dc6d5c04f1ed536463bf8d718dd614b43774d6f8dd61bc428284e69ad310b47004ce78f124c2a64bc43508660032648c5f1014931661d292110286018261fc5a3166615e473080cb819601d2465c2bb2645031e06388cb00e930e62a1859d1c4e159404180bd016a3d0a5cfc559173d0486122812097a719547074b85885610a40064b838ef63da25bec595241d2cce817909296071a3434581d109520182557c0cf155317ec2bc4aa584d607524fcce270baa2aba4f8c77d060d272620f800c8ab728741a98a5880ef156c2ac807580ea01da03cc3751ba6420c5c1407780f201dc00649858baa32ca4bec70d0a7a1d824bcd061083e11ba4b6c0bf0b3a06dc1a182bb19ae2df474d495594fe175454449378c162a2a459ce7311662ac2492cfc30b05222e2cc888a924735bc31e491f9a1a2c0c00748ef8a922eb2475c78711c33df47dc88dd801a187c71648bb836e17e46e585770162123477348958a86182c44a43e187be2eec2ff83e10f91226e305923e905b1974388869b8f8a1a2c28688ae8cff28b41b98a528bdf314460c8a4a8b7b10e400644898f9217fc56c43cf85c20ebc17783cf12aa43f21eeca6d1d6228a21e7d2d914f50d263768adb0eca122429d84e68653220c422864b13910bf65378e2f14c109868a287e30a621f9212cc50f0aed057603f8442810315dc2bc850f1f6100de1ee87c9010200dc09ac5ef014902061ee87c70f92144467f82cf0026020456c80611e22028c81e408180b605344ba403787ba1f1c3e4851119fe0b3c4be8261192e018433f814d033a25d2014c6b51f15006e17982ef026a) (ReplayFast.packedGroup 6 0xf42cb8973135e278c305889b1f2a3ce4531872b10b222a43858c8b1c16130204ec19f013a2c3c52e4397813a22ec1f5803b0d8208641cb8a790f6e30342f7439791760fac01d86c104320e5c33f8a85145229b451e8a1307ba165c439844d16d2378c31a8b1b8b06181c604467f833e1e242e2867e938b0af4423467f843200ec36088bb0f6e0e5c0cf878906220fac35286230c1617e42d1831b0f4237d44e285971f2a226c6f98fe30cfe113453849c5942a281c6f6844d14110e5e587819e83ff3a7c2c141d39452182c519419f833e41b40cf8037013a00ec360821914f6289c5268a1114ba192c16182de833f027401d86c10d4a067c0e99057144e29345088a3b21fa48dc1ad803d0576359c24c41d39f9a067c04e88bb07d600ec36086a50c96074c53c8a27142228ec52e90fd246e0d6c01e87b71635074e0cf864b1f9a22ec1f5803b0d8207fc5108a4f1492074c51a41ff8076067c3258fcd11760fac36081ff1452281c511859701c61edc4ce41ff833e192c7e681ff05be28220ffc03b033e192c7e688bb07d61b0416f8a13141a074e3db844d176e0fd20cfc03b0d82086451f8a2b14a2110450a409d91760fac01d86c10d4a08642ae81ff072e31444e28f6712e23f344ab88ff033e02740e94c5f940e1274647409d9bea15740f980d50b1e182c04e8d0d0515271601d81ff0d8208644e246378c6e3882628c1ff0b7b0dc401d85bd18931f1c61bc7c50e4f17f45c945bd8e421d6c5c98be108e50e5e0ff87872552227c7bf81ff83fe3d9c2de8c0d072d16f60ff878718fa1c9c3f28b0d0b791c9e0ff8c7d18090e5e45d83eb00761a9410c83971f9a181c5608c090e5637d431a8bac879f0ffc6d841ff981a157445d83eb00761b0410c83cf03fe067a1e7ca85145228f402c8a1283ff3d9c01d88bb07d61b0435282190c16163c2ae858311a22f9c0ff8a3f14c2285453782bd06ae0f3a0ffc58f0b0623545808c1d11a22f8c24e864b0e4e2fc425f8b3703fe1a6a4e2c37707ce27143e348bb87d622ec5cd4c15950a150c53d4b099d9e14ca45dcb0911762c3e2d18bb29177168c58487890eea14fc1f5803b0d8208643d0833f0a922a1451488bb14792c2601d86c107d62be63ba87710a9228a450982df149d26f62a48a4e92d325a4541496d90aa1d924abcdf50c6a229244fcf6900191e6612f826506911c9e2c7864b101a31e42e8831b0c690e5e1f583968c47291c54a8a6914ee28cc6f1844c8bdf29ec52e8a271476113453543eb937a02921cbc03b0d820df410c85ef0f421dec3c383eb1c7217e41cb8dca87d72e6c7b383eb0b1e3c7a2f7c03b0d8208642c685a317363d9c1f5c2fd05163f341f58a09142228345038a0f256637921f5cfcd05fa192c16f83f5161e288a145ca351442293402c8a0a83a7074c527413783ee2a345428a291426297c53c8137149d074e5428a29147a284c4b68a78813b294c5318a2d195a285a02bc07d00f61d2a01dc1d300761e7c04e828b17ee30dc3e483eb20de015c10c837d1a26067c2e2cf69052339240bccc7d0b79015e2f7803b0f3e0cfc61b87c9075a41bc04e828b0e1608640e981790f3a16345fb83eb1e921bcc02b82911736171451f8a61115e29bc15e83cf18be21ca2e2c33f17361c9c311864d0d6e17143cc8ccd189229723ccca3d165e28ea393c64d0d361adc60a89db134e25ac51d8a3714121c9c24e82c9059619cc4788b7b16d21f5c57c88491d2e1cd455945ef83a600ec3cf833f013a0a2c5fb8c370f920fac1d6906f1e921c2c10c91a3235619341488b9b0bde1a6c2e28403161228da34dca23057a287a2f7c5ef0c47281c5138f3f143d17be2e28403146e333452e45c5941e28e402c8a6a852302940e9c03b16e503564568a2c807702741458c370f9234448378f490e161bcc10c877b0b8a1e247e68df50f0e44dc01d8b9b114a208447f8af503ee07cc33a8f5321f90276145870b186e3d240e98787226e41bc0138fcd04321c8c3e48d11052237d401d8b9b0eee222443e8bf707d6051c1d6812f1c7a3ff42c78b9b1f9a027470f80d50bde283a148c77b0af215f43cc804117ae005c98940af815e01d20e9c1d30f3a168c0f6c0a51735074e1458bf7186e1f241f58f49004e0a44654870b226e1e742c6879f067e41bc7e68147075a04bc10c85a3013a21cc561882b0d36340c4ab409da26e32a40e98fcd0de6479c0f68e3d18a221143bb88471042223c444884d15ea0e1c10a8ffd12c234ac0d5818f04a2027451a85ef14150276422888f07121ddc444889f0de636c419181dd013a188c14f875d08a6190c04386071e6a3f9c34a8f028d373f34561882b0d36255a628ce3303da19345388a1718a229f2695c49d0cf10a4661b828b17ee1f240a382911ed62b02148cc05052234aa724d0ab1c8330143f24e3d94922ae452e41d383a6296a61bc28b0e461c2c10c8c369c67396451f4d258fc605dc3f04d19885611ba60ac2bd1613443c52e471794d20af4523469b8c9a4b9231ad07714c61edc54345098e2e2a0a194c40f22c50a2e3e285fd0a121e243c3869b0f8a1f1c0a7821900c230545c9905b04be09a41328ca91f9a1da43b18d9b0e5617e42f4863517361e8c7518ddb0516188c194894f0fae22bc3258d18915f182c54243299f9a0ca2145c28b03f6))) (q (q (ReplayFast.packedGroup 6 0x15c42b991110a2501ce0ea807301de2d120e2c789059a017c88481c512be3bb40504c65943628c41b08a7506b6291419f8c651cc2328c5188a1b06ce12bc1ad8a4506c229d419f8e589cc33984518834f14353986717834f1c9139663c48eed011e01cc62e4e49942e1bd450a4e45a10611b423581871c830acc0304d89980a1f9a0b6cd8902da004a6c4c0a902da005268cc77b21b92ae60c28d18935f1fc452d48dd8d1a2c0c0e881c919c1180e0b980ee8893345c03a424b8496029452f8a5d0c06278c4d78e4114b611247228ce714d2288c46e86b114c636245068a67007a175435d8db7146e3cb44618b7f167620fe85e8e6e8893390452d8a49141a0d2c1258a5d0b3a01040528a5f0a86180c8a482ab0b0e288c46888d9261a2f9c41f8889146e2ae40cb80bf08920022720c24b14ba029452f85430c0600ec7348a67149217548a48a0d0082163c2c388d111aa2dfc58091811e5a123451b920d261a298c9278a228497180c12587891b2f168c5d048dd8f1223743a44ba18d761e72125cd97146e180c35d8ba1144629240f286b1141a45241a7803d0b2e0aac81b8a5b10b222a45aa820b097e1de41254d979742288c72c8a4897432e846cb837b1492180c35f8e489b2f180c35f8c2d8b461e8a5d0cce70c0525ce6cb91611cea20f632f80748c07390461689730c060dcc72646039c8230b43c389730c06296c5248a0d069601bc52f91490a92165c2c388d511b22c04444883d0e561f8c1fe8af31c9a0de47e6460392e630b4720837b1c99180630186011e6125ce72085a3144639845248bb317422ecc51b8a0d185a2f3452d87870f420cfc53086ab00de297c4b989e3135e00ec53384b5007a39ac0f181e11cde39b6355864b17c632c47958e6c9cdf165c2a488ab11a2161c5a880e116b939b65f18be71ce23d0477a8ac89cd7283401e8a61146e1aac864885916762fc2730cc2d14461e1c5068e6117d2396451b4e618556296a616ce4114d200ec90585a31f26288c5068597185939662208a0c985b298472085a3185a2924534864b202e24144268d8d14be154c766912d0bca4862616ce411dda00ec6164e41814a396452f8a691c8229724f6c3e713d939067208a609cb7230c2b34e5994ba298472c859d141939660528a5f14ba00ec53385d5093a150c62685650dea230c5318b691812181c9444e418c1620342ea803b14cd1db60d8876d1dfd38f66c4803b1cb629926c4c03b14ca362452d47999c7a1e6431ace590c6938f653388bd00de26a23ccc79900d629a23ccc9711c7904463c58e4080d701bc385873d063617fc5ce85fd0f321222001c5430f5216c42d78003022201ac2674e5b941a01bc52f8bb714ba150c61e8a610b8a29246068a37068e3f342cf80bf12e237d431a86709b1301bc52f8a0d088e362451b85c51492452456fc54915bd17163c585c49cb301bc89b4e51858202e4179476d8eda1dc43ba85609c8323747dd8e409c93296c7228a690076299c188806f14be350c2d18a5d141a392486882ab1445392651b8fcd0c4939162238e3da41600ec80e415b82b605848a94e33a05e15da4c0c2c30ffa1fe441390c11301388606687849c3f192c0ff4ad9803e2b62430d17d10c105fe05e817e91f70d3c47d40358b3e00d244dc65311350ca63d68328987f033461f4ce1819a33821cbc017072d247e357891e9ac7194c6b14d698c3a404a2abc07720b9155616a8d688253155473040cd8aaa04a203ac0cd00e9046608c8074823f047c03a4125824a01d2053c0a700e904a62ab80748147028c03a4015802a04a2009c013025103be00980ee9c1728a42ea8a26972f2e5c5364de581c61e4c4958b692089378e16d8cb49b974c945404d2b828e04f409048c597362a2c52b8a81232a286c44380e30b26182c462468f83ca1a3c57842a985522a82688ca6d0a8629aa681cf9f14e923767dd843911b933862fd8c3e999b27045078a25069e292a647c7870e9210d421988dc8e931e1c56a87e30e923012570ca0f144a3f5452549ad935a273403a411b823601d24e8ce7501920c2245ecae113a2299a16ecb191cae2ca216dc2db05b920a635a8ffe863b1e4c142c351126224ac0168b0115862da481b901701d21dc43b988bd13ca0a14413409f8ee6163c2a188d111fe478c5a885870d321a7c306809f063a0a0c4144c8b8a9231f6329812d22bd31de2a48e2498d30aec32583430d56338255fc1e506861aac7614825821a2092218cc6908622b5455f86210c3e3eca56cc5b10b5e04c423b8ac8835331dc0d446038f92180c56c4c51857606dc7224bc1884211b25c8c6c1014a168c3d180a506f22b9e15b8d1c873308645058a3506ae292a15bd12d0bca3b6209acae700de43ac89b8135014a1f2482d82b707312b9e01d85ee924710d400645ef9b6a17bc54c48bb97222a6c3d98a8c913328c43f68a24872f1afc1cb467f943619fc54047478eb214a4491417f82fe175c57388388cff291451880591525188e5098f05142917be3d98a8a8b7b29ac5078a391df629b2226c7470e9200321eeca1314f228f45278bc114510e5e33088988433429c9598a38833f282c50490351419027626490588077067c2de8f67033e1e2445d83eb00761b043528219072e296c5308a2314be192c506809d17420f742e2862287bb) (ReplayFast.packedGroup 6 0x224c19f879b0b06007430387e70e8a1d0c00681531246067c1e7cd4b140d067e75c803b0496367c64d8ffd0b7a0f3c1ff8ba313c207a40f391951412274c509819f01ce333c71485d516a20944249492394ae282c5278a4d14423dec64d8a34907f092c7e682c321a22882409c787108e21342c186070fce1cac3cf86a5175900ae329803b04961f3c689878700de00ac40981e50586211c410884d1602160c30387e70e561e7c352910c902700ec52b8a0b13be26ac5278a4d0d62175428c8b7f196612743cf86bb14a100ae0fe865304961f3c689806f067e204c1bb8fcd1056211c41087771186213458088890b064ae430387e70e56199c52b8a351c6e00ac527481383fa194c68188131496205e16183f49027194c1da87bb1416277c4b789ab149e2934358803d0a3217540bf8b7f176a04b465987c105960b246dc47bb83ca0f3a218c813180a2b52141ceed042701cc5288a530506084c3dd8a588427168c7c98a2120ea084c2188e4c8f77282c2d18f9314421aac3968597115a3f44482848d109a44b46c68a4e8863092c7e68a35067e3712141ca5114a604d4039828308622884525864d141626ac4ef87ed14b201bc3c38a4f15f214644528be3176a19cc65884910f76204c73f8c050e86248c56a47bb9356277c3dc824b19ee0b2c3e085db035d146601e88ff107d10c62188a4b0d820de451a87ed103110c652587ed1c9a2962141c6a914a107ce2a4860d01c21612039c1f3239a1ee403987f1095d07fe34f82830d31040e02e853d0a1a3c1a039c7b900e631bc0f991cd0f7210c2039c7b900e6328c0f991cd020638bc1558e48820715243dc8073194604d46fa8e491a9623440818c8321a2423440b410383e61fb48e640738206205c1b687bb0f1207cc8e68df5182a1ee40138bb31c9238bc03981f70b4600f463280a51736317463781ab02fe07fc304860d1cb2078c58e41ff8baa37d47ee8c1b101a478c0ff8a8f13e623440f086fd19e9040e01387bb026a07cc8e68df50f7238bc03981f7020600cc0f181e11c9200f428c89f30fda320c0378c6f0a9239bc45282bd04961c964098c052445146601e81f3239a0f146fa8c1b0de61bd40db89f71cda216c45588ff041e130467d869882071eec3928e4903ee1ee40398e2f1bea1a7c483880f1d8a0b84500890516b62f6c0f991cd007a3114081820d0a320a8400c47258e4a1eee2cb8e488e4b07dc3dc8df503e647340ff854918de10c60378e6a84271e1c4098c051e7907ce72487b9042612bc3f58c8303e60a7c2188f7500e638bc2d0803d0f2624c442e820d03ca379c65141f3842610c437981f30d861da20f9c7b9042612bc37987eb190610c43928bc9001a10ac6c48f7500e607cc40b806f18de1eec6fa8e771cea0af4725c5490b2a2ab2392c7450d861d8a218c7b9042612bc3f58c8300de31bc3dd8df50de60ad4218919f259614f43038633254642e473a85950a92328c3928e4888631bcc3dc8213095e1fac64182b5179207cc40b806f18de1eec6fa800d030a10ac2388e49067e0dbc65182bb0b421ab43c98e93125907ce3dc8213095e1fac64186f303e638bc15a8431085210ac5e4800c88630ad45d49297030a14f48cf924d001907ce3dc8213095e1fac64181fd03e6328c055c369015507ce3dc8213095e07f47ba80731bea10c40f98b0112621e4c2cc8e4883e70c440fe81f288631ee410984af0fd6320c0378c6f0f7637d42188e9303ca07f47ba92f488631ee410984af03fa3dd403987eb19061ef415c82c31cea0f4421083a313fa10c4632805301620c32218c7b9042612bc3f58c83058639d421081fd05720f441d189fd175e01cc037830d1c92392c2cc807b18d63624395802c842737d43dc821308623922730c6ab057606dc177887910e62c045618cd50fa62bc2109cc650f72029463785431bea392473086a50d8238bc2ce8213093a3f5c4558f609cc331943dc80a518de150c3dd8df51836084c37a8701138627dc74588171b6e39846514e8b842631943dc80a518de150c17080ed00b238ba5dfc2bb177e306273fcd2d180a1f8273bc1850eae14f44bc4e7594c61bd45304c158dfe1bec5474bab8baa32ea3d3c7631b361d2a109ca8f0f4e1ee46fa8e49175631940528c6f182a39d440b80bf042606fc41588c31d02389a109ce751756084c07681f69ceb2eac0528c150f7231bc6328e491bea2a3c37e87a713e6260c4df8e611946084c3528db69cc3164c2ea80e31a96267446882c519eb2dfc61c4bab9c9237d43dc84319dda168c6518f931c5e07942188dbf0d4a038c16f85970eea3aba218c7b90b463e4c7178eed194639242208816842731943dc80a518de37d41098c831be62252109c78906e2319472486f3042610c46cf88171cc2092a109c4270f160b345d583691c8a0cd467a80ab0a7a084410987689cd71fb46414e618f7201cc1dd82bd0f7a21fa72cce59151e1c049944e598dfa1bd49934c6594fa1bd453d45718846109400641c58c66467a039c5711c5e39241b091cd1cc2328c2b88e491c5e0d6c40b8367095e0cfc3798073038a396240bd317147d01ce2118425001a2f343c482cd00e515c67308ca3067e1bcc5188a1b06b60d841b38a4514ea12bc16687891766319484c842500e7071403988171e9a442462e84570a72)) (q (ReplayFast.packedGroup 6 0x21e45f38b01178707fc73748618d622f9447246258c4a2a0c01d8aa1014a2a342ea8bc3148e218454a8c158d764822430ca330d622a0c3258860978718945d9893d94661ac45dd4625950600ec5508a330b1a344c50e80a50d62248c54687890baa18945238db706da1aec62e8a95066206ac3258b808c4b00ec55085d50d6200f450189cf127a3cb453b88c316fe189459d8e6f0ee607fa5ddca1d124729642cb89230ee22e3e3ba82de927b17541b8878906b63dec796824b11862f445b4893c9247296407181e51a963abc46c87731112248a5c6c18512f12d2e0b78012963b0b3c4d6824515b6048258dc6eb0dde14b42734b0d8c1629b2216c3a3085e10b40064afb97620032570c07f00f6189a56ac0a52055281607080dd156527167488ce311a1261603a830892474bbc52c48eb820e02ba44fc8c316d23c6a101cbe316fe080c33b416381c2058a425c5a317d1031e3c482d50d2e154c3c48cc31d0e031c09285550b9a38fc0068d1f1a1520f61dd8c18902b205410b85c90b9a14ac006481582462bea409c6af025a324a3ddc5971b1911e61b385a1007a2d8a062c30b0f760c3a000c0c50002436a07bc4791dee03dc25f47db8b2e37423ddc7811aae0b4a3a4c66110791d1e60291670019141e0a583a684331794052402b843200ac3c38ba0896b0184817863d0a0e15da10cc2190056350c25a8ad505361d0c3a987db001912d610c8745180910c64788b3b21090f3e3798c4885070a6c8c94219843210c40158283176600ec52b806f149e0f3c50585970f0e1e841bc8a21007a26f44d5896f1a861a9473f824b0fc2192c3038c790b0633cc16582c911a223545f18c1d196232bc26087f90a3610de45f853688630a0c3c3802b0f420de419f8bb317d239fc10c806f04960b0c32583f500760ffc76589a9086226a43258af90f7510c65148a0706fb152477542838f0e00ac3d08d430d4a10dc25a8e7f04960864037864b06fa0dec01d84310e9204d434e8747149e295c5298ca305062cbc85147478c962be44e28821109a2c046a591128d3b28d450482df143d0df60158d430d821e1c01587a1086e0df225ac7871cfe3f3421bc78707df42946928b4b001908663c384370fc61cac21b874907de086401587871a861e845e686a5067e0dec50a81bf14a228ac6fa80e303ca281466a4439830a003221bc3ef086310a4215800d180a00ac29d845d20310fbe1f78431086e301456083ef086210dc21c800d180a00ac3a3443187de2b5434e8c0487df086401587871b490f3e09a87b7191e1e6210cc78700561e841bc8a2b1766294450a8be9055629ba0cfc03b143500fe325849d171e2712015c02b007e10dc21c800d180a1e1c586403f8862092c01583fd0f9e168c689858d0f0e01bc01f819f1072220445588d111fe160c01d83ef05860f3c5dd8b95043246547fe8813003a26a44e98a130c12175433d8655091e349a1e7c7cf1a260f3c12582c30f0e2bc46668c410de90fbe2c186070f0e01bc5268a4f1416277c4b7860d0c12161c06e83ef14421ac401e84bf091e383442586a087df07f45dd86bf172a0e64491419f807e10c4125802b0f9e168c68984b5149a282c0cf881514a5067e0378a4f0f6e26ac4b789df025a067c7e683ef14ad12d601f8431049600ac1fe87cf0b46344c3c3889f058604d44528653096a285c46c80e311120c8c409834f172a28b244fc03f00562056384865d223a301460448139746065c57085bd977628e201fc43104961f3c2d18d1300de00fc5288a150586352c46888d912ae22245d188eb14dd00fe218824b0b461634037803b007e2dfc2de8a4d149e295c24e89848b7b16342d18431049600fc32587cf1a2601bc16188131636255a01fc03b0f9e344c03788ab11a223fc2c18607181212d475c85830c961aa42c381ff25362d5c4da815f104e2d7440a803f149a16f452b403f858631f46a5803e9027236444488d10862092c3e785a31a2601bc16188a512ae1edc4758a13174629b2218c02b0f0e10cc21a889e805710c401546f5a3ae28241a78a348b7b175416c44b5942e352c52943bd8baa30e216cc49d0dea32cc5c38da8833f17545bf8bb5025a0b2461c83bd0dfa1f02015c24b0e92168c2c6878700de00ec0158a99150e29f450b85d5033e1aec3cf833f1ef629048688c411b6e28b453882ab14a5067e54780731f9d00ae01d824b0e9204d43e785a31a261634037865300560c440cf82d9067e0db41b885bd096a0af483383af10e622a41788ae90d624a6c4094ae9942602fc53c48138ca6208458090bd108e21345ab8eb9114a160c28c899d0c1a025c5c644b5934e25ac4ed8a3d148a28ec50485d5096a1ac428c8b7f176a04b43e082c90dfa30e216cc6530b461d2409a802b033e07f401d824b0f9e344c2c6878700de361435286bb10262ba404782cd17860b6462e4ae98cfe28f451d8a3f107f01cc2ea8fce9027194c7ee81fd05c20af4833867f114a23c44548f8b25362a1428c8a14833f00ec12587cf0b46344c2c6878700de067c013803b1462289c5038e0b1026419c5744813943e1e7c62e808f059a2f0c35d82d8833f0cfc1b6837106e616f450f8a310d3628a45138625140d00ae329803b04961f3c689858d0f0e01bc015883f1056211c3bb8813118621cc41b884d1112) (ReplayFast.packedGroup 6 0x29b24dcc7f113652606485888d0f56271c4c58a8914aa3844086810f1bd2260437d8d628cd709fc5f38a8914524a945424347851209fc15e866b04fe01bc15e85330e061dec1f7806f0f9e2f9c1dd82bd0fc6344c4de834705e202c44ad8c05233e18ac317857892b71f9c5c28bc90a760acc22f902f0c851f8e15e8eba8e071f8c3f08429180919ae03787030fe219ac536470380de14ce3358a88851301bc13f83bb057a14cc242873d05122a2453985490e060fbe3c583ee8e0709fc44687ab057a295445283ff0c9241cc66742898e7a1eac446895b098a01bc45187b90fe229b42a488a50c921bac113838707fa1f8c3f38d890ef6181c30f82890b5e2b8c89585d10aee2e5a242c485152d14ce037827f010e22345f38bb50f560eec15e83850a6632840398a871386261c54787030f822d042ec85db0372206c4dc8956994301bc3e788a3111a2f9c3d583bb057a1cf44ad84c519ca1f8c8f48d8919421dec303861f233e0cfc571862b0c5e0bc42bb8d1315d222942d7864b0baa29ea672c3fd0852333c60282271f321f82650c73d23d2362480688e88a6709fc5f383bb05c214cc0d58c5719421c0a48dc65d0e7a1baa381ca9706be285a299c703085610a40068c05179214ec3a182b308be190c322902f0a6632043484533a31e45d423fc47f0a651c0e3dc8703259647a43f387431236339467a88110d1933d60c28da100de1d543a98ab90c8619142b78da699cb1a44408c7790fc91c0e3e78be70f560eec15e861f180a1d148cf82ad0c5618bc31984710ec60cfc35282f101622044348857f0c921c0a408c06f04fe22343d583bb057a1234571895b152e2a1c2a485951021328632e873d0dd624e460ac6bd1f51209613f898b138e021c4468ccf16ca08ac085882496cf14ac5718690963f1af415a836f04490e364468e110d9a0e324dcc5ab1c2a063c8de495b8dda1ba4113877919ca0e1a1c6cde9071919ae2a48eba8323095c84a819084ff09fc335802b09a3189436084d10f4519ae33585ad04fe01bc54a821917c6029432585530b4615dc66c92088b5b16b44ad89978b4602924adc5ad0cd709fc015866a8e07344c452466b96fe2a342d181f9950617540fc45ad982a09fe33585a30fda2f9c1dd82bd04fe1c0c53786bb0f460cfc5a082f1035602c42d647038cd61fb413f85a317ce1eac1dd82bd0c9622943818a2513220d6c1a18ded14951c0e2d182e1004e0e64178854901623b34536427f8cd6168c043888d17ce1eac1dd82bd05c23bb47c986f516820bc40d580b11d9a1c0c4c885ad150a2f4c4df89b91a9a103c13f8cce8b5b168c35d8ba10ef21dec5548b2c84ff2f9c77685a31f261bd41788099026206b405881ab16ce2ed44a287fd0bb221943e086f30df63b5c13d827f0642220c4a787d70b5a22943248dfd0b463b34457470397ce0eec15e86f505e22d045b38087111a2ed43d58a21140e268c5148d4d081e02cc5e98ccf04a2063c6f48acf0bb2213c3e086ff03791bd617086f514420d14503466d94da39a4527466b814a2f9c1dd82bd0cd619b453c8a85142620f474c8a4f19ce28a2336c66b0fda2f9c15e866d14d629ec7348a4d14222e6c1a2812d168229f40d58d2e8cdb1fb42a18b610c920eec2a185d5057a19b45378be705c203b45158e99142919b65da83bb0f561f043798be716fe1aec345868d091a06ac2b28c570b1a0cfc3d1466b8f560af43258b9b1149021e33689fb010e279c28ec7ed12b5021e33589eb0cda27ec042808717ce0af43818b410356265c4eb81b713e639a44ef89d30a3a038c90985971941265e360837b21e914760d5806700ca018c0238043008a280c28e87871b3e275c0db89f31a5e322c994495b8056280a381ceed13be0d144e9466d8cda27bc023804300ca019c02280630e064c9c3d582bd1227192c749466d8b4e19b2381c7030cd924463968b1e8e071524033806500c6011c021804517ce1eac15e88a50c921c0c5a081ab12221c2432993289223165434686a50f231e4c5ba929a8e070d7c4e9466b976a1eac1dd82bd19ea1f0448989fb0fd614742a188a50cd6150c4528997008e256c0228b7f0b362f4c09686571cbe1c0c3fe89108cd72f9c33587911ca9244e34089ef0a862ed467a83bb0f561f040238043008a0af40158a030fda279c09688a50c9627cc3818e691226277c0ef8eee99eb15742ea89ef19ea02944fd4cf58baa19b63f5851c832319b40c844f989f613e43e0419983fa189454f83670b421e4c4968be7178a381c4958a031326273c40d82bd10263854116819899c70b347d64ccd812615ea657c62506f23a8a651c9cd00e9122e24580ae99374a8c0064c8f8c4a28cc1ae8a9e8aaf01dc2ab8e1d0b99320e166910698fb1944164882a98cb200c40d88430ffa11dc7c34c478bca048c30e8c4698bb005c3328b1a961b09a40a5806081a72c340694b779436164c5bb8d7298932a1c2ea8a7c931b263403f8ae29873032c2bc4c1b85b61e12491c6b112452f0e13a86ff0e02206c40f887105460f1477a81810ff92eee2538de2903331a447f4625946618942d186b110322ecc5dd4819946618945238a1d10321aec54a864b036e00ec55086b11406264c4e7803d0b2e248c1ad8eed14ee0f14430848d225a2a345f282ef057e39b447f8bc297cb)))) (q (q (q (ReplayFast.packedGroup 6 0x21c13f8183017601a40ad81b117ce0eec178818f013206e417a81ab153e0ad42d08041068e087a0c7cbe707760af40ad818300d209fc54f80bb010e22343d591bd031e094450e8ef505ea0ad40d58041044a0dbc1388a58868f0774359879312622c045f842f583fa273c0108be30d4a01b435e8a8d152a1fd45e98cb1159109c650e80e30b3207f44e780210356010410f81dd1332221c444884d126a3bdc3c98acf0d664c3a0adc18300d22f9c0ad8191978a28720adc18300d209fc57f8a9e80d3060c13f8ef1017609fc04387ab07760af413887eb00d228645da81ab036e2a445f38e9906b600f477a8d8f02b606443e085d909ea2a245be81b3152e09ce3588653122106ce384868483231bcc37d827282b706dc0d989c700422ed44a28bd30bc21f0432c8e6280d309fc3f58a1904e20bd4517815b14aa0d14034415b86de3122034c7eb04fe28645f383bb057a0bc405f8ef51b1e271c13882f501760084043888d176a1eac52a8d4d081e333c0c7825103221f04034881b0bc221443fe85ab037a193c4524069976a0eec3d582bd010e09fc05d82f504e21fac5f38a191b1e3bd417880bf14fe223452a8d4d081e333c0c7825103221f042e880b105c20e1427685d915120d1c4208865022601a40ad8f851dae220c4a78328868f154c4e3802110a21ff40de84750cd240c20c8ca2f056a271c0d586f31f52010410f8fb302a6064437f86fb152209ce7278a9683230084401881b0322210c3fe88a50a9e044a138c7eb0d4a0bd405d802104fe021c4468bb517c61eac1dd82bd138e28640368a8904e228bc35e8a91037206c45e9864b114a32c470a8de910ca206c11885db164d09c613f80bb00da2a24352808717ce2ed43d583bb057a0d6c6c78ef5087613e42ec803d0f8213dc27882710c1e1cdc29188a9097909c613f80bb00da2f9c15e83bb036e2a445da87ab1512021c1ad8d8f1dea10ec2ec87c10de606ac37d8a970cba1a4457181b30042271c0d68bd30ffa21944468231021a1fe401e84f90d4a39cc7068ab3199e09c41398739044e003410686ed030a216442f875316f62d6c3eb8e830c0e163432242f584fe2ed43d583bb0a2a0bd43f583470f821c7c0368a888e3f09fc4e380bb0042021c44687ab07760af42ed85d90e3e0e248de82511be11c7e2ec85db04fe271c05d80870f560af42d5810f087628bc35e8a910372248221dc9c700422f4c4a243478a760bd43f5827f1432271c352851500fa02ec01080870f560af437987bd00da2a2421d810d021e042c1a386fb0dfe2a5c54888550d7a1d94517829f06b600f45e98e0d041a21645be867996d2363221dc0bb0042021c451888d0f560eec15e8389237a1f542098411031e26942d843478176095c379827f138e00840438df1104a2a5c7318855036e1d9415a8a2e85eb1fac05d81ab04fe2f9c1dd82bd14320bd453f80bf1d320bc4517833f21e90bd613f8a190a7602ec0d58087111a2f9c5da87ab07760af417a8a551a9a103c1a28107199e063c128834708762a444c88a2f056a30943b487670de61cfc3e08a970ba2172c4c043479432181c30c8d9d15120ad42a48a2f16fa32b217ac53b03560bd451781b7152210ec30c853115121d842a48346887714ec21d8d9b0d260acc254902f2366018217ac2b506de372205dc18304fe2f9c1dd82bd18ae0bd419f8ef115be02ec50c8345017e0d6c52a8a7f145e0ad435e8c491b36367429d843b8e3e300481791b28177060c13f83bb17ce315c56f843b04fe060c1dd8be718ae2b7c54880bb1d5228ba05dc18304fe0af43d583bb17ce315c17a8adf0f723bc400f833f010e22345da8be305c20e1415a8a19017e02ec4898c490a76366c3b386f316121cfc32587c10cf20ff454b88a509f2333c5b282290b561782624c2b50ae211c40c2800d00824c7a489c06d12262a2256fc35f0fd628724dcc53b1b361d9c6ce8daa92af215437546858cba3e6a21dca55068a28621c6c0e315bd099e3d5865b0dfa0e320c1c06f04fe060c1338ce4851326e44e3426792ae060c5da83bb0f560a2437987c10ba201bc13f87b9057a0b841c2843b180a1d1421482ad04ce1d9c584833f0d0a15245444b0988d6432c1fc46858d4a1dc429f86f317ce2f8c17880b10afa123434286731c962a1221dc957030614fc5da83bb0f560a2437987c10ba201bc13f888d17ce0af41c292cb0a661f9c1fe842b084e2d942d5843b151114ce965853292af343c0c145338e8610e47b541838f560af414488a5176a0eec37987c100de060c329864b18921c2453d85d51509060e3d582bd051214cc45287f1070a09fc5da83bb0de61f040c185d117ce255c3f18b0925961f9c215842708752c263038c0504ce0ab43b386a51612191c474858d067e2bb2584d00d030e30046fa4267980a10a4285875d0c5e18cc13349578ca6192c242870914dd099e1338061131215e43f1d063019910ee006853b087647248d982f1180202c42be8ea70a1e2c22299c2bd04fe1eac03783478a662a5c45287090c962a420c1c5d100de1cf43a187450e9e30140068643030630044ab428980de09fc15e82890a660d1c3f1828887e31d1460288110e8600343468cf50d210d1e1a3828900de1cac2a48a130d5a0fc46774ce58a923282559c9c713162aca650ca890fe2) (ReplayFast.packedGroup 6 0x272c3f78c2f136502ae03689c700de1fac4e7406d800e02942d1879d0f1226ac616833f1a3a02c4019802f0062267c2cb8c9f02021dd466e8836800f00cc3528007138e02ac4df864b17e223fc4828be3109a01b44db8351137633648964351800e271c01986a5015626fc5f88905109a00c42a4858b0513182c01580868157001c35d89c680db163c4b040078156001c4d3878f00da26ec2a486a5006600c475783e90c960d744df86bd1345001e00380ab8b32267a003c78f00da26ec2a486a5006600c475783e90ca6192c4e189bf000e272c3f58289139e1af405589a306a226aa1f4c79319723ae21e2c79913521edc54541a7848a08f408f811509b60182068c1a70e162d0c01d8a910f8a2d644168b930d7a03420d3c70b0f8e00ec61d8a7f093a192c3858b4314860f5c5328c2f057a09c42a187b7078a069c15a882b145e23c456543c58a7a2e4a0d3c03b07ae29946178271187629fc2a1870b1686290c354864b034e1d9454f872b16c23d920d3c3e917260f5c385873d233e2c540d342319cbe039c44f42058fde15042ae859301c60d2c75f8ad711a22364469876f05760b141638b7f114622244a78565179e0c9c3eb80330462081413880a5181a290a138c03b15110816019820484631fbc54e80a5151608162d787370e5a13bc23b8dde808b282c5268a4f017e164c3058baa808701144fd8205008a27ec02189d70a3a279c7c9858d056a1b041bd802b185a280c4e9804113d6029411289ef1fb6175430589f31976073c05f89da84133f3472541c38c96392a045c5f71dc5022673f8d2d0e861d1a042c7d918b214ca033c11900c101162ca80450d5a1e42022c04513be0d4c4e9404593a60d7c1b289db13ce010c4eb8de7008a08c2032c6bd17f9011615a804507ce072c0998b9d030e2fdc7004063884e25746c44043811627ec021836713a5010e042808b13f6010c0e1404785aa414a021c043181a276a022c2cd07ce441a021c08b13f60b84042806300ca01140338043008e1abc0fe87ef13ce30bc4b88f6713de4ca44f182bd011230f4500408990b615240964085811627ec13889db010a279c501808913fe1abc2e28f6713be278c1048bdf12c509c604589fb010a09c44f34085811227fc5018bb713d6018c032804500ce010c023808b13f61abc0fe8085181a171461e89db13be37749938a0103ca0aec0db885b16c62fb45f385628113022c4fd86af0112276c1ae83c50112276c04589fb0fe2279c50186af126221741048de713bd022604589fb0fe2279c50186af03fa022404280ab13be0d440f2820d10ba24c41e2c79313a616844fd408b8116081601d89fe81b702fc2ce8c26811714744f3808b01b61ac494d806300ca01140338043008e14744f3808b13b61ac445588b10002203c4f1820913be0dc4734841b256e4c9c0ee820484130224042834318e9036e2c68bcd13b6277c22089d28117022c2cb89d2811714744f380db13be07941e286b1011202140458c410f0e280c94d8273116227dc4078d2f035608221e2c06300ca01140338043008e4c9c32586ab01b6277c0f283c481b714744f387b900c6019402280670086011c5b88e69179a1a94993858d0c9610ec20d842714064a6c1e288a903ba2da45a28d8d01b227bc2c4860701b510ee0318065008a019c02180471cd24c9c3258b71179a1634352808f03ba0f1694d8c0f11510d1e2fc871b21410bd635a879284e31fc460689fe84cf35fc0b64205836e0224042820506b6274a12fc25f173908c650181c38fd627fa0d9cd8d151506b65509155129506662be848d0fe506468e1861d0b91056e0c2863912d902ee11e83a881330dd45ea4087810e00ec55080bb0c4a1afc56e8a830132339c2c68a1d14b2056c6ac8daf014a291c54680bf1a962b94713415b810e18946738a59143a02ec071803b15422a0c19f837906f6291c53b82bb078a38d2043c0bb014a14245468a950c961aa40ad8331150618942c7803b0d8234e45508ad5143a010452385d5010e35cc5c088c303562cec7b6822082b718943608a95017645f4689878914b232bc54186250c961aa450e804101c6352c7578f5511a103de345868d0952070c0e68ce100c102ee2d184d081331e7465787a2810f18941b98a1d11b62962034c1c3039a30fa000cbe7030601a404c8c8f03222f9c1dd82bd030601a404c8c8f05e209fc54f8a33254a02ec0d68e1b139e0084043888d176a1eac0ad81b3103e206c43388311c2a229413387c10baa1ae42ca8793126224ac60e8b69033208c400080f71bd106660cc8a1c84cf099c73141b389f217643e084f714661abc50e818f8b42480c65f415b97ce0eec15e818300d2026464782f1016209fc54f8a33254a2a5405d81ab176a1eac546815b09f2063c3e085dd09ea2a0c766858d0d7247643c9418f8df606cc54d415b830601a45f3827f153e026451992a5152a2a3403683bb057a02ec0d68e1b139e00840d58087176a1eac639815b0f821bcc34686490fbd056e05d802117ce060c13f8069153e02645198e1b010e31cc1dd82bd191e0bc40d689cf0f56178470b80b9114a19544a24099830609fc778818300d209fc54f8aff030601a404c8a95143a02ec0d5827f153e010458f8a590d7a0ad410f81dd01c636f44cc4099830601a450e82bd0f56)) (q (ReplayFast.packedGroup 6 0x38c1808776812b1dec2d185791cfa1e1c0438045015a00ec815857701620a9c09f8549012a3e4c18192e1147e282450f80e303ca1aac2cb8eae860715243c486f5008a0aec3c380ad007640ac18180e3140e28540db864b17fd0c0e18088d90b150c0602282bb0f0e021c3be887d11120bc41918df9075a0ff41d2824a827f168c05680450f121dec5428a6d147a3e4c37a89b51452079409f40958c0e182c320863d14da061c29e8094854f102401d82a70fda2a4c5458a450c96152415d8d75190d0a9e01d80e30fda286a123ca1b088229120c8d06108d502b60c880ac827f31a455140ad843202b2081c0e3069e0c9a056c3eb026a02940228787010e1e243be877b027e091c68e912d0b462e4405891ed091a42d40918ea703ee171c3038619001a13d40818fb1046a0a9c0568fa1196e1bcc47b91550fda456a056c0ad0f460c0c180826e89eb07dc87787ed09ea37aa021c0431565001e003804318c9227e021800717c921ae00380431409146600380430a31027602180070139027e0038043013d219e003804315b10a16003804305090ec602183b08683010c003834090bf010c00388b2906f010c0038944877b001c02183bc905b001c0218f348037010c00d4019800e010c00c41bb808606ea413c007008623b2412c04312a519ee021867a9047001c655470580861c122f1c0430bc5207e003886a9037010c0038b5c8833010c00384188f6b010c3da4805800e010c6f44803800e010c75a47ff800e38523fec043000e3ce23e1c00700861f0a3fcc043000e3c323fac0071c2d1fce0038e528fbf010c0038e128fb3001c0218e728f57010c0038df08bc3010c2f04493800e010c2494005800e00123c8c0070ffd1d6600387f88e9f010c0038c4a8e8f001c0218e048e3f001c3fe4685800e2b3a32cc00700862ac2327c0070086209a312c043000e208a307c00700862012301c043103d0136021804c8b57010c40d450980862b421fdc04318e509ae0218ab4848f02943bd89970aee15e485a8247015a3702123c0a50ef6265c2bb857923da42d4040826b1aba39f209fc0a51a3a44b42d18b3d216a091c09f8c00848f04fc3bd81291666071c0514191814a168c89682190ef2091c3848b3d025212a469780f711ba24e40c84247814a44b410c877b0b461de44ac8ea7155e47ec42a8d28835f240446987db210a2852022c789008a00ec52b40458f1201143c380870f4a1df43bd85a307f606bc1238c010e1217ec5298a0b15ce165c2bc8653149e26f40a581450c1619043238c7915c214ec57d8fcc848f06bc1fd8789008a168c3c3877d0ef6084c481870f0bf626c42bc814b028a1904323853b0e9e2f5c4ac8627088a005c5708bb1048d06be2d5878907f628d40228787010e1de40d7868b0d1a03dc24684a9094e24e451086b10322294c3968cef11fe24142d68b5b0496098c3b08535097612b62cb8a0a84c71de434584a9094e064434685a30f0e1df43bd805704c640bc599857921ae051428442638f0e1e243be826904c6331c1d1841d0f4d06463bd877916361bac10c88550322071c6b441af8f1216ac0228779042612b40d7897d0c2e01820d7c78914a21aa4022821307f628d42d18787010e1cac42a8bf311fe00041258c471b16293c4de8f93035d12b62d187870efa1dec3bc805d00b617ec4d88579095a3a9c0a5813f028a005c1008aab204e0e9428481770c8116ae3c483fb146a01143c380870d4a1b0435d916d14a2158e52789bd035d153e3bc90af03b640bc68c41af8086001c305864b144206dc3d2896f0dea282c01e859717ca218470f8c791e723d0424d8491058223c442c81af1786083a1fdc789008a168c3c380870f4a1dec3bc8aaf141614cc52882130c96240c1fd86a522da293c4de85970c1636347ca88d10e56228c69490af098a2d3468c43fb8f1201142d18787010e1ee46df83fa8a671aec6008b02808b1e243c38087014a293c3058a4d0baa1ee43be87790b1e203466089c514a202c424683fb008a28d435d8523a3061a2c38e9082808b1e240528787008a021a28ec6b10d3114263ac86270c8113d63258a39167e2892278cca715262a0418a8c550ced13be7d2850318b90d8e552836706c6283a268c3390c060cd21fbc4d10aed0c7602180070b2a0fdc18e44d1820612b2047cb450c06023a25ed1d514c911de5378a2524e229c223ac6f10a5635ba21dc3d117810fa60298a8086a31e9469140ab85a62742036c59d017e3a6a019c73f1a6900c61ba86bd039e43d2017c1ab1a09001e01780070056273a017c031005d001e017800700631ab44e34007806601b44dd85490062182c2c588d516022f644e1800707d21a8c32580ab06a226fa1f4c03300da26ec2a480310c16162c46a8b0117b2270c01780070e560a2435489be85131974384920d0ec214ec57186e8815700cc03689bb0a9200c4305858b11aa2c045ec89c311b2222400387730c9626fc38487ed136639a44cf89ab064a0cfc1a2834f0f3e269c22889a2805f01b44dd8549000e00cc01780310156271c144858b11aa30745808bf10d3e1a844df86490ca61cac4e187090d1612343b0853509790d4641689ca815701b44dd8549000e00bc0188595208a3f7446a86530c9630744e189bf097e1234747406d80da271c03789cf0156) (ReplayFast.packedGroup 6 0x276115822901391346807807485af0b5c26845ad80060b3c1228e208b2703342be458b80ea15e21cbc4a9072d157e0018d968a2f145c260436b8d7a0dac4b9455795a644222a7c0cf0e924bac03045238efe41a406644b98952144a21fc6650ddd10260928556872f1c743494379838202621a5c59914290c9e7d08216864b01dc09285cc8627109c3f342a7897a20aa118c6fd0df60fea112cddd145e4b3452a40ad92562da44988b0100d34a3c2c34045a41a2a6201bc5491479000e01d80ad00d22e6c02282250006074c15d86b1006d074e0698a08806f1e243c38045015a000c0fe808700d240ac01b81d303ca2e6c2c782a707d61aec21f872b0511074e0fe8b9b03a500de00181fd064d000e1128037015a01a45cd8787010e000c6ca8a811476289c467824b04fe23444924003844a00dc0568069173601143c48003145228f41bd80ed072e1afc0208a132006352c0d588d117ce232a001c2250f0e00dc04387790006291450f860b0baa163c7c991e3101a27143ca88d5147e12340208b010d161c245208b9903ba2f62001c787010e182c02282bb044a02b4815806917361e243bc858f23c638947c6876b11a2194c32b8be700062a4c54c8a310e121afc34681ab1b95000e2c78b7f179e228c30585d50002389c0418231018200143c888b91086000a112c3130d6201a401b822503ee1a941a5858f015a2e6c1bc858311a22dfc3be8779145228c47058e270aca02c4246852286271e1c03482250696163c0568b9b06f2160c46a8b0111a22dfc04383131462382c06a880d0aca102451543138f0e01a401b82250696163c0568b9b06f2160c4688b7f11b2222446a8b01008a021c68683251426286c50b85d506261594204c48d24190c960f280e3069e0c943b98eae86f31e1c0348225015a2e6c022808703a7182c0e980d31425089601b8f93006e1e243ca804106ee0ad45cc8225033646ec0fd92970532361a1a5c78700d200dc056902b17360114043877d0ef2365419392c3119e29ec125864b1f2616348ed432780d202b45cd80f7008908161028a6c84c71fb404342578d0a0fea01bc069006e095c02280ad173603dc3c380870f1228945148a070812074c2c7819719920b843f6824b037633fc7cf4257808a01a40568b9b0f0e021c0cfc0d3141e1fb40cf40f7944e2844069c6b106f100de0568069173601143c380870f1207f407b80d304ae28446ca8597168e33243f682bb04962a0401b8a3a84af01143c38087015a01a45cd858f04ae284c50a87af0c16203471287ed0ba228248378a1a84af163c0228787010e102405680690f12095c1708b4f0076231212bc04503fa02b45cd8787010e06ec5428a3d0c96157c1258037040b1fb454541bb8696038c20487af0c163c6c56b88d111b2234c3f68773058a2f8c5bf8889129e08145e783270fae174c2eb8695027e00ec549413f893a2cdc09f867281a72e6c069897714da283c5358a6f11a223543d7860b0b26127432586a91c3e2f8c5bf8c1d101a3894339867703ce360c2eb813f84ae06ea07bc0ad00d22e6c0228787010e1e243be8779258603dc0698a6d141e29ac51c88d10c16077c15d812d18e217445cb8a71075a39e207bc7790efa4b0c03480ad008a1e1c0438789081200ec3f688c4812b18941fd406984c604fc04a86bb185a0cfc01d85a3015a01143c380870f121df43bd8779008220cc07b8709180217ec2bc80690296051432386410a761d743038627043e2ec40ee824b195232346688881110e16b4426854e84c704fc2d180ad008a1e1c3c48f930972065c0f2826314122be476442638f0e01140568095027e1e242d18f930076162c25c81970d7630b419f902b05762bc444085ad0496098c1f5419783a6287c5038197198a1f6a2c5c247146112e63c38087008a02b409f85a31f26103c12582630a6612e22a7ca3d0f762822299c7730eea0aec51e8a09143e3f8c30584f58d623e5225cc5a31f2601143c38087081e092c1318789027e12e452086530d3912e62d18f93008a1e1c043840f0496098c3c480ad007640ac1f5caf907d611049578653142d0fae5038a2d01c6165c181c6531339098e09f80950d7602b414487091a5e24e4131413f812a168c3bd8779155e14ca04ac095060204fc18185a31b7e1a9401d8313808a07941bb8787015a40ac043878915f20de45098a150c16192c5f892af1c3e23fc482890705862f8c426880f0496162c5ea83130356239425c820a86f307940718597069e352c75788d90ee63e3a181c0950b460c0409f8dbf0d4a1dec5578787015a00ec8158045010e1e2451481d31456281c57c864b0b2e3e548ed889b0e56092c2a78a2c86031b041bc8c2c827f00ec3c380871132011409f8a6f0556285209fc0450f121e1c056803b010e192c57c8d03202e24144268d4b1cb9025601d8787015a40ac2d18045010e02542238f93027e182c2a481f7054e4b845048a1f0b2e4ac2153c2bb054e2854503864b255d0a9e15d82a70c96229446887da854f1104515409580761e1c0438c290f120e6404a902f0ba200ec3c380ad20560114043877d054e04fc51c8a0f0c16152415d8eeb108a0ff465488df19d63c5a04ac7890f0e021c02280ad007640ac2d1877b0af202c4153813f0a9239f404a8a3914de0e6450782bb0c96))) (q (q (ReplayFast.packedGroup 6 0x318c7408cdf18bd10de01f802b010e1fb43dc843714e2283c2c785410aba000c052808b172e226c3058cbb0d6202fc2de8a24886f00fc01580870aba000c5ca80a501162e846208e690b1a1504305858311a223545bf8b011c4e10dc241ca41017e285a21bc8ad025a1ac42998a2086e31c7c45b403f8b1e00fc01580870aba029404585d5241a182c24689c4807f0dc401f84098812000c1bb802b010e1574052808b0a82175421b8a15145622bc0698cc114a202c4166909d13aa0b5a21bc02b1fb6021a204c02b010e1fb42ae8a6f144a283c17b849d0d6e00f40528d110c963f5c5e5403f8056021c01f8fdb147d00fe015808706e21ee42ae80a50116150c2ea87ed15aa00fc7408a15017e318c33c88c2807f192c2ae80a50116150c24e803f141e281c0db88e511e220ac15c82bd05761024125403f893a192c2ae80a50116150c05f80590b3a00fc5128d2704960ae415d840982da0a2a1b8c3350056021c3f680ed1fb629ba19ac0031a710bde2ce8a0e85130534323402591ea231c43b840918be06dc14480bf06b615ac01282f71ca23d041e5882c851306dc204855d1c121adc68d856b166e3cac38086ff0ca21e1a133c5d5051107d60018da483bf29440ef8a1482db000c1b8841b04ce0cdc19a83d502da2c642aa81f48813008c00f856a86e7228476e4289814a022a110ca11142a192c3114203807601120ddc90910561b4c36a82c90996131c1148256833f1c7c432411f823e0e92036c49f0ba632ca022c289150200ac0dd806d0a86067c0228c551526286c020859d0406291433f80bf0ad2230c4648b3b15ea4c5435481ab1eda0dcc3608220840700ac0dd806d15420a245408a1b0b3a067c0228a930d520db462a85430c96080c154c8d11b1906ee14480a4833f067c5188a570512286c8c280d2833f295c1448003014a367c1448a81005601b42a18a7514361674550804518aa067c3058b7703750a261448a57008a2a4c3258a1b0f1e28c45c780d285130114549864b0056286c550898f05122c3c0138a451aca1aa4518803d0b2e21842468491093644b403689370a921ff463c8f9511520afc160873709821d6421b4289800604d488f902905aa031c62385530d2e324482388551d0e240c11e81250dda1554271800c848f013446042198c96206466a41b3a05e15fa022c24714ea00ac55080450552157c8c280a500823e7c98688c4808b157c10c802b1542091c02291a5117a2a04052858f00da06cc469894f0d760a243958c7a843300ac5508a9922aa194c2af8ce7230a029450d8a31126e13d2022c003008a16345d04045805608640368549154206cc4688b7f19ce1aec2af8a311b6e1ac48e3889b0089086600180a5225a08642a984a7018e120c20442478d76000c5ca8a3116aa2dc41238a56808b1234022419b833607d23cac65f09021a2a168c2d1100d1e1e05c80c104ad1b6e3128230862f267447f831717e119b6496892b17a62b0c33d41a98f061dfc842872b17e21bac0ee81a88cd71dfc2bc43dd83f635543a086ea86ab180c4384271951229b43f785c51519081681585ef1cfe1e1c09bc3551b11022e015806d8cda2a14102800300da212c53c849d17d216345cd8b550d4a284c1bb808b0f2a28a409b864b1ec2080c455406d84e22a2c102808b04961e54514866d150a28f433582bd11020f7443c8af514260d6c36d806d14f11b6e045824b010e1e545148eed1bf50f761388a8b0116092c3ca8a290cda2a140db8b4106b6284a102c2710409022e043827115161b6c3ce83d520c20eb44198a3d0f76021c3ca8a290cda2a140018843011611841ee8d410c520ab40fa8047149d18a632583431cc10f763ca8a290cda2a14001875516e6284c3148a7881171c3429e87a30f2a28a43368a85147a06dc3b2876910aa061440584710f36022c1ee4843a0c21c3420f841d08ae215444c479d906628f43ca8a290cda2a144218a4f11621bcc3ce83fd09291e76043827115161b6c3dd88b11206061c387879c9163021c1388a8b10661b6c3dd87950cda215c45988b1083a090c60348b3810e09c454586db0f76215420f81850f3b1e7423748b18cda1e543dd8833010e09c454586db10ae22643cec29f106628f43ca8a291086293c1a182bb0f4619b454281b70f3a192c0f2820710b62f8c2b088a511ca29e429f848d0b4638ca44cc7650a7614f45c6800c90af017c159823d18ba4532421c2711516021c36d826780060dc45e8841b04ce2fe2419c66d04e22a2c04387950db603c6167800306ee0f446ae884b01e11eee13887950cda000c63787bb147a0b3c4198a6d06ee0f444258be906122e6c2c680b118a520ce138826315151eee1388a871516021c36d866d150a09c4545879514521e8c7c588f11676021c0018d0d0ff6293c0ee8371008d1e8e3ca8a290cda1aac542479d810e04d481587191bb51e5601d878f14f200ac0438a8b0cda3f6c542478f8b46000c360879c840b081404347899272316a138c78f04e119b63c7866d04e22a2a336c02b010e1b6c3c78a890cda000c620466d947a2a240018b951452111c50984410cd91e1e3dc902b13521ea4210800319411dae49782da8deb0b3c7af46bf945e29540698a1883d7193c42b81ea80d31dd43b78b3b16d201a2197c32f095201e234ac34f15e1) (ReplayFast.packedGroup 6 0x81421b897f0cf616542a58569815a1e4a2b1c08b151211ec3f58a8d1bce293c21b87e71b12181c156827f1aee284a2aac3fd0842376452f45338a7614f40069083259610a415691fc89eb0ad41ba846a893f1bfc284427f8d4a022c54487670d72010413f8a28892b4a645fc447b981a2a2a12cc2cd00f217dc0d48ee30c7a061412c845908ee07bc077833288ef03345de81ea84b30b3403c82b508d60c1c2b881c12456033412c443781162a243f58ca1151a379c5278353142510be1af8a12880f101c32c44098f161f949468178840b08144d4435181162a2410ec59f142507b6542806f152907ae066858a81f701bc52781c314a61ecc2c680dd14aa282c4de80fb03da2da40f986530e6206565b489e516761ab434f882b032a07ac65f8b75003107b603789bd0082282c52780dd14aa23c449588a90d5a194c85f87310e5e28d46068a57086232fc3c98a21067e00c415a8a51194e06ac10e81dd1c3e3abc306813b81fa206a07dc1c314a6037452a80fb11aa2c042df40fb8386294c2c680dd14aa10dc204842f06a201bc4de8a0b149e037452a892b0b061ab482290bf0b7e181c51a8905181a295c21885db0f264b2c0f680fb01f2292408583bf027510260378a0b149e1ecc06e8a55098e10244958653217e16fc51a88ff181a242c52b86fb0da510de06e8a5506a201bc4de8a0b149e1ecc06e8a551256160c32990bf0b7e181c51a88ff181a242c52b84310dfa4b2c0f686d504522922217c06f149e282c2c680dd14aa26f44b7804d118210bc49588a90d5a41145a88537098203f43c9443181ba0d2452a442f8386294c204c0dd14aa0d4659d85be865f41b482b8fcc84270b4c4d641c381ba29543568a0b01ba29542c68213065e41e40378a4f06a2295c4ca87190e2218045248fcd14a21edc0e1435181ba29542c68213065e0d263f88a4a865f01045058a2101ba295447086ad0efa0cbc4268933217e1e4c51a833f1ba61cf415a827f22090cbe470877d01ba2954356806f137a282c527858303e62d44303832f217e1e4c51a833f1ba61cf4481895a865f21d461d8a5711c21df406e8a550d5a0d44510892d12622c047078349065e29441fbc64b17e207fc0f54349925a28d400081ed1491084e2c680dd14aa0d24528865d0e7a1c2437586b9141600f465f8931125630745b484c1042614d4303895b21610d2650580dd14aa1ad40378a4f0b1a32fc498892b183a2c045b481f30426182432581ff0031084e03789bd0b05037606e820307ee000c21783490b46084c528840914421aac4258a3512b2158a217c55f069103760158a5881670b0406e80b31cc9104e3ac87f30823124433944098f1e0d221fbca4b040600ac7a24349949a0cd6012820285ef1ecc422874e85d329fc2a1812c85b31f04778806f12a90a2e0f48405064108163dc902b1b6a1cf4102427f8a7614f494b9083174e05a40c38beb122d099e15a8a1306be2ba453c853b0a7a2e4c13190a10ba218e42378571149e42fc15d892d14f22dfc5f3847b19ae2a140d586bd0f95098e2cd86f30e161c6c5438a850d66193446b879284430d9c711421994aa28645328a7f1512290c1a28f7a80b30164101420f855a1d446c441f78efa1c0a0f6c4211b121d0c00681851cee190c81785f7056625e20efc4c70ba616ba0d4c3690a7a14ec2b88e44834b472c5ce40c78d7a0ad40d28fa8804f077c015808700b225dc01f85a30006157c0138a6f0f4237b451281f7036e0cfc01e81ed0352031c53884770e5a10c2063c5a300061e8419f81b70c96157c01580870f4a0b844ac80c70116092c13f82bd1322216c47f8873041649d49188b6f105607843a38b64835300f432589770a7e154c066808b0c16165c44f889b1b1a1ff44c88a7111aa23c41258245160206a20f6c027144a168c6f6803d00061e8419f855f14de192c015808707fa07b429f8553019a022c3058597113e3e5444d89910e5629c469a824a83db00ac043820f0fa607b2107c027144a168c6f6803d00061e8419f855f14de06dc325802b010e0b840398701018e092c13f84110826216c47f820f24ea207a0f6c027144a157c537843119bd077e015808700b200fc2d187a51496077c512855f14de07dc32586290f7e125462887d30a7e08620efc78f007d031e00182d5139a031c2d18cc307ee17dc2fd902f011a240c11e857b1cfa0eac1d4842f04ca21541a440ed83ba3aba063c5e5225a34742a980c7243101660158262807f00ac04390fb004b00ac04387ed004a10dc537803f00e61ee42ae80a51a222e5c17b8c4c804b10dc012833501d90096012828b0b1a00fc21b86810116175402c84370811016651f8a41143e1adc16c40258aba099c2ae828b086e0b840f6802b010e163401f80730f722b5401289410f820294045860b00b20aec17382e9093e318c5b888c311921a945b48af5166a4a2a02cc55d0f7200ac56a803f086e01cc14581ed014a022c043858d00b22dc43528df5044101660ef860b00b23e320f6c55d03d9009646380251e5a2852145c03f086e01cc01587b90aba2b540018be90d02022c2ea8df503ee47cc5e6828a80b3193450b805914590a2e2a1855d05163a0450a81bf017e20ac4618c628517150c2ae828b05763c1224fc28b037d08862a1855d044220ac05f88f11186)) (q (ReplayFast.packedGroup 6 0x8f436f86e70dc6032c07980ae8197032c03081130a4e40bc00185130ae644ca089c53921c1029e00182cf139a044c1e891830242029c224411384e2000c02281130efe03342d681211f420f6c58e8e57078605a448184ef1f4a13fc0b9c5a30c7d044e00182cf139a011474290ff02261124057817306fe0f0c1f5823d072625d21f5cc030dda40e47d043c3889a34fa1bfc6e718063e84281832f8a0215f2138c045000601bc2a98c471d0a09c422181f50526300c7d084dd205909c62a9835125fe138c2f690470b9e418411e817707521e0449f41f5808a05b62d181f4808b1c9410180870fda011477685a31766009c51c40458076011401580870fda0294197803b008a009413882d502da29aa197c02b065d0ce60138a3a865f021c01d8045004a29f4052806317361fb45358b71179a1a942c6889a84e300ec0228025119e016453542638496299212bc087153d087626584c704ad083e158826e840b0b3419c89d512bd075633289e883031d243419224828f0b0438f402f805e1a32089c2cf1969022e1e882cf061a0c241ba81d480e3358458c81710282004a031c08b00c601c41388a4e80e301c451e806314da022c54487f108f501c60458a8900c629b41a6807112fe1fc43f78a8b151a3d9c52f806b150e18d43298113043a022c544806314da0d345d2411387fe0ebc15d892d12562f9c4468ac307862b1c69d82f103020e2405c81590226229442085450e3d01c6031808b041e29e41028a8d1c7237844ca85f9011610a451e826300c63d242e28055065e41945fb90f7149e18d40a3864300820dfc1f5875d00e110a653c806314da022c54487f120da2a2a13fcfa109521a440e483050b25098e0318a6d01162a241318a4f069a16545d2892b16d2098c52786070fb6284a131c063011609c2107cca1151508160318a6d01161fbc54441a7a4ca2c6a0bbc29b010305dc298800c80c70204542864b01162a2435980630e5609fc51e8a1318c242fa0c1cd51214102060458a890d5a0202032c2b500c902060408a8704fe28f40458a89030642fc509418380c61cac96a89308103018c0458a89197a1cf422e8a8a80c7060c0318081018e28a40d38a8b01162a243578263040a060c03181a7151609fc51e808b151224b40008a5f0fd62a343f38d89233e18cc920420581162a240d38a8b0306018c0408c01030e11bc107845c8103018c0d38a8b030609fc51e808b15122a141028263125a2f8c0008a5f08522a1c039864d0052319c51487eb14f20ad454687e308de07dc3f38d8915d6225c31986310c5a02048cf4429950a09fc51e8183034e2a2c1028263125a022c54480630002297c22e82678fce49bc6c4420581161acc5444063834e2a2c13f8a3d00c614f48308a5f000224b41028263886e022c6808a88840b022c3568a8880c70eb40d38a8b086e060c0458a8904fe28f413186f3009e018c5428c01030e0f543238a5f0b1a000449687eb0f262a34352820f0ecd018e0d38a8b040a10dc0458a8904fe28f44bf826714520ad450987670b421a943c987eb125a192c5468be3176a2f9c4ee8cb103ee018c63387c10372293c2f082bb1b1d099e0d38a8b086e022c544827f147a1ad40db89dd125a1672131c1a71516060c0458a890eca0ab46c4845c834f069c61e8a84834f060c0d382670852098c319875d08dd10a6133818301162a2413f8a3d034a1f34379870b17ee2a1c0c3864d08da11bc323833f056a1634514828d85ea1ad40db8c3084cf022c544827f147a0eb41eb8b9314be17f429e87210ec21d9435282b508ca28a4323835d036e163458541a7834e2e4c2fe853d0e42190c2328764834f069c1318bf70eba35f2131c53d1ff242843af9168834f06943e691b317ed019e121823d034e003426b901500cd060e0458a8904fe28f4217808b1512060c546855503062a3414683fd01162a2413187650ece06943858bf70d4a2a1c45d81872366191c303858d0f263044495426387fa14ec2b88a4f176e29e413f8a3d0576022c54482630b363fe4352879312562b0c578826714510d4620e89c883070a341fe8427084210ac2148c0514be00340c1853b17921d9c0d290f70f91060e527808b151209fc51e8a8b030622044da8800851b0a341a88457085614ec0064457951a0d440458a890ebe1d747fc855486a3117c22b828d01162a2415a8a2906a230145468563150a15540d2871b0f99158e0458a8904fe28f40db86b50fd62a2c0d287cd0c8e1bcc385858d150e0bd43268c308aab1fac5454351856a28a422f845b01162a2413f8a3d0c8a190c31b8a8b06a211763f58a8c86a30ff41898421149e297c690800111022bc213fc08b151211ec3f58a8d1bce293c21b827f0e561d1439e8743180a2a1c5c2800d0ca606145d48a290d5e335458089310f261634322853d0eae420c55c427f81162a2423d87eb151a379c52784370ac610ac2148533180a162c2aa8889126a09fc15a845f145219143578f5c84ff022c544847b0fd62a342148c05085614cc0fb84370f7209fc3b287930b1a0d4431e845d14f217ec0278729060d162e0458a8908f61fac54685631bce293c21b81e514520ad413f858b111224d42cec7930b42284a2c5c08b151211ec3f58a8d1bce293c0f28a2900622a14325842114be0b0c5c2851507fa) (ReplayFast.packedGroup 6 0x18c3d48a930de62a744c783c52056032c52b80a114ea0d3405283fd086610d400685150d4e1dbc2ca8793125a24ac5f18ac32096124433d40a18142240a065c78b0da1029e39d860f1231029609b8088814310841ea8266810300441e28017048a199459484751ade14940408121022649fc56d408180220f1469a8b29002e09143328d6f08ea149400883c51696050c6958642802301bc45e80110246020416d8125048a199405086f11912075437084e306a2492422140a180de22f40508010810301bc45e8011024602043318b1110aa076a040c06f117a004408e85bb12060802008c06f117a02040528b9f09ca0042052c0810ab213947f285cc810301bc45e82db01020ea4090823d00ee3f9440a4081800601bc45e80811de6418426e8b290bce0c92040c00300de22f416d808109c61b941d583511de5020603788bd0102173c2e58077048a10fc0278120810301bc45e82db01020b747f28324810308f478b83a9053609b4377877f0102173a008d2850a62198c11e919d04da0e9c7b1829b002102860918854811f240c3b040878f5e16da01dc745001900de2cf85650ace02f4416402b8006262c5328a97021e042c10e4027800629cc507907b0b3231aa012c2c31aea2782001c003004e00dc425803b049600ac10180251422021c513808f01ba25a41618d67069e0c8c443884d0655023e0478037059a021c013800316aa0ddc10286bb0141023e01b82cd004e0ddc4ea808e810f000c6cf8026806f00dc052855f006e029405385e5010d029e4cb8036810f00dc0528553007615e490c8576806f0cd403180270076092c0158087014e28ec01b860b1dda168c50480dd1f26165c2078cad032d029e031802b010e00ec1258203000223446c68fc30056021c01d824b0406000446880631b1a163444082bd004e000c77687a101ba0cfc1bd840f15e2065a04ec06f00c501c617f8ca280b31b5404e86d2808b04341c540278076092c0018203004a0164535855f0f1e168c0138a6f0f4228e4325836d102e037201dc0710006080c01380250076233c1bd8ac4807701c4170803b014e168c02282b71d9901160318549000601c40538b730d4a00ac043804501ba0aec01d8135019637d44108b010962343406a40cb8006365c0534071808a00ec06e8003019601c452086531b3e1a7450f877503a501c61018025008a0374001884b014a233c03840cb8406009402c8045007603745388a3914d6194c1808a25141e0fd43ba80d2807f067412e403b807e00ec053c0a5008a0374101802500e32e6c07b403f807e1c2432e8203004a00ec4678f0f067100fe1018025007601c4467803e81270d4475940718406009401d802b010e43ec10180250056021c01d8a7b144e1aac022923712f603740788a3b21fa0aec1a1862914220f341e5803d11f62afc24c885901be2cec3ef80908077029c01d80cd1632154c6b08141002605940898071227900ee01d80a7008a000c742809301960b6c60d80a30dc60e8c08a902f07a63f840b6411580063a140658093014605a460d40cb8126029c00189cd0cc60e8406586ef090204545fa8e7a822b024c00189cd0742198c06586ef09020b3c2d18ccc8197024c00189cd0742029c0658bf51205032e06585a30af2000c0b540cb8076024c08a88548127000c742803b014e01140b989cd059e032c36e83a704da013c04984a3094e40040ec87410ea21d340fd8db30f3d024e2be814b0125032e00180a7007605cc4e6814d02ee057425180cb00c105de00180a7007605cc0a6816b939a0b3c049414d814e00ec0bb814b029a05141d382430dca075c2b981f5001a000c0b58b7283eb14c4294863e83af000c053803b02e627343b5852f096d05de2d18aa882e70b6c66d8c1a81971e0416d8481233902363748aab09b626c4030403b811a00ec16781f4811b032c01d82db059e029c69a823d019a000c2d1902f16e615dc2bc809315561d6c4c4403b8006029c69a80cd139a388465a8173074a0cec2d181eb0aee023401d81d702ee42ea19dc0cb047a40ba138c5491a7a16120bbc00308c61e820b9c0cb047a40bc00180a71a6a38844e680a302d3168c33540cb814e34d400180cb02d2273405183aa82d3032c05382cf05b6024c73e8506819705a406585110a061bb2065c0a702d22fd406590611206301a0b4c0a71a6a0334001857d177611120aec5a30af5032e05380611fc207d2053c169008a029c1cf8003073a273406580cd024a028c08c816f0786240c376815d09ce2b8c281857c82bb05742958ac082d3000c053839d0196273409280cd196a0464051839f072a0d448c1873f1b3e240c22288570dda125c2be40cb8006029c1ce89cd073e3a1433285531696017458d833b00063a140658553014e2d2c1ce8351028634ac33289cd073e2ca423a852502e5032e053839f00063a142a9839d139a19940b78045078635bc23a8c0902b9029e0018271014e032c7428245024205a462e8d9106a200ec0eb416984e2032c0908113048a19940b483d520c2116456d850b1cae190a0b4c0cb04e209143328017008a00ac0ae833b1add044e122804f09dd032e0658045014e05b2065c0030226032c22a8ac482270d4400189cd0cc613841cd86f102ee14a42d185c28197011420f8351019a000c16d8c1b0752))))) (q (q (q (ReplayFast.packedGroup 6 0x26546a285ff04d228ec2a18def143e1af419d86930cbe12aa21fcf67086e28e4088843d8fe2291221bcde7022223f43568a35022202742a485950f2624ac5b48a0901c64112219c743062510c615e8f7886ef28e41af8a0e83ab1b141bb40698ee601a20b1c17d02c503760ea80dc83bf1ecc0ef405b80b64cca217c5a70c4d004e2d38012802b169c00a442d8b4e139a215c5a709d504ae2d3812a80c7173403144298b8e018a204c5c900c5049609280628237046c03143f589be018a1f8c5ed00c50fae2f8806287d317d403143db8b82018a08bc11700c5047608e80628247048c03143cb89b2018a1e2c5f300c50f0e30e806287431864031439f8bd6018a1cec5e900c50e6e2f38062872b1794031439389c6018a1c8c4d500c50e0e272806287031374031407780ee018a1bfc55300c5001e00f800686f71ac428c40598f6601621bbc66909e10db661e83f082ff150c0bf42858b2a0a1212cc37504b1058e3068162869b152444d434b87d204d21a4c669107d0d0e3d8885e868312b42c142b7856e4a2219dc6bd183d077e2a181de84431ae41104339803e1e1a0c7c6b9031d0126024886a866b1ae423c432b80460d02192c021106d0c8e011882c862f0b5421643018b4232fa17fc7b31ac5092e611824a85fb0d2c03742e9887a053216ecead04c50b668438134856f3c6413142a7a3ea095a136ce2d02d1099e2e5806284bb173c031424ba4461022001c00305b109060018e66846f000c17442258006089210dc003054d086600186be840b000c25e40438006010a101c003090908060018e8883ef000c6d141f580062df20ecc0030435075e00184ae83a7000c95641c380064bb20d3c003154d06760018f56832f000c5a9418980062c5a0bbc00322a505ce001905482db000c779416b80060e0a0b4c003145d0576001898a829b000c539414980062a5a0a1c003070104de0018a54826b000c54e4113800629fa088c003148502960018a1880fb000c3c6406f80062a42035c0030d85019e3c88834804f000c033873d00de018c088803900d6004401380a500fa29cc52d8a6f14960b0c07bc6a7022501f639e8067022200e40358027014a03dc533807d14ad03de3f880030e7a019c088803900d6009c0528a5514ca01f61ff80f6804f000c01c811100ce01bc031807d192e01ac008802714aa12f45398a651522152432588a5072103563f88a6e804f00e403e8c9700d6009c4d78a66804f019c088803907fa01ac03780630a92004406a82c3026a29bc32588a5125a009a09ac2c300220d343f88a930c963bac50d41138c96152472585950225047e08583fa81ef01bc07b8062822b16542b44113914a0c5a07bc0f7021f000c83d8a550b0229ca07bc549002203dc2188a5681ef000c07b810f0d5a2a42087c00316fa03dc548898305fa29843c98609058619b207bc00316fa192c07b892b124e12f47758a1881ef000c5618b6910560a9c97b8c8c811b000c52a8b1314c901f600180390e7a019c03e861f170614ec046863d0c8606242d2900b00ba15f48188ea708fd023639e80390222187c94187e10ef2076c7b3853b205e02340a480f38c8a03c600185a481ab0d2452b408d8e7a01bc30285031a51013e5308a1514a228ac16186948073000c0468039170a14ec39e87030fba019c3bc86c30ec21d9c30b890308be013a046c00300722e1429d873d0e061f7415a8bc912061c3c0c3804fa366191481785a48073000c033897100221cf4381877b0ef207dc088806f00c647a40528d890c0e403430f8621055a23a4237833f011a375c37886e91a52252412086f3009e0f944c4814103b20354246838100722df402085790386087c35280df0f2624b45f1904b152629840008a3e81bf000c5218c771521035607984b709150236001873d1b1247a480688e9067e0ab4237861f0c0e02944b887030ef6044403787cf15c60354481804f07ca26242be8d1316fa02343568aec81ab000c19f82ad0c42181c03787cf233e1d8c89585330c561a942bb8d1316fa2bb4046c00304322a72033c73d00de197438480d50dd2023460a806723d236242958621233e2b8c299899a80cf1cf4046870300ce197438486e9256a1f744ad9174811b197439e87090dd2035403790b10a762b8c0469269001a10d495a408d80061cf438480d5216214ec32e86e900de14f424384e702221f3c05287e71b12181c317823701be023435286bd1a261afc3e78d1304fa1e5c576406781aa1cf438481d50cba1ba4033806f084230545d791e922762d9a06fc7090cba1a344c68e8e81ab1c2448d40818f160222008c0110bde01bc8754011802240ac39e8080819700d450d40a185b6047a040c01120560f1406a80a10102198c06540818102035400883c520560b6c64a8c04810300441e28081014203743bc8e7f2055037637580670dd10356008902b1902004406a87e72055035600180a10dd600441e286e90486018c3d4902b211e295c06a8a93153a0ff421a8421001a29d4270852509ae0d340d386a701ba222449a87930b1a421c2fd863c81bb1dbc5798a1a81ab0044050865d0dd20f1437582432056035421a800d0a4a037485840d5802240ac06a87e681bb0354008902b078a10843f340d580220f1481580a10cba032e37582431809028638480030022) (q (ReplayFast.packedGroup 6 0x18d405582410ca63aec7f3882b0eee1efc3de894d1186224c6a683870456044c0ae8613068614240988fc30acd06ce05585410225069e1b9816882df20f40524129879e012a057c54308ae175c08580af111e237c1c786cf0b6902be2a18e31108a196c36686cb100a2242025c04b07320444131814d0156044c0a480af03ae04d40b6809d0a86000444086fd0cd20ebc09b83ff02ba380c0e9865303ce419c2188873018204a468240af8de602bc097c39d0f8902be131814d009604441d78399026e0ffc10286350156044c0a486f30a8604bc3298237043610c4422802511fe21cc058888f01b233b40bb83870356041c36480af0cde1a62057c06f0d7a11e4346877f0f02197c057412f8156044c2a18263029a04dc31a814902d203163298dee8097012c60681d6809704dc131814d07fe081431a80ab022605240ae86f3025e031432981690d7a012c606845108f21a4c3bf87810cbe04d424683b502da027413085d50a860bdc10d88450c0e230c44788110fc215ac1c48283089904be0e7816904c618d405581130292031609b814d0ca637bc2a1809d181a05b2055c16f0156053424581370de60314102818902d20aac05240c58292194c0b786f3026e122c0558995026a00440a6815d034e098c1da83ff03661af40e78475072e0294020810f018a07140ee821f05620184097823110463baa0e2c3ff0ca634ec4408885111a2c041c386c90d4506ce09b83ff02d227040e986b103ca2204699888d2189069e0a68137031205a44e086b103ca069c04e85490431069e09b814904ae069c1208d3283131af41f440c587fe062c0f3822d00ea0e1c062888f067e220c69d416f82921bcc09b848b0156265409a86fb0dfa00440a6866902ba04440ce839905761fb412b809d005e098c1f983ff000222040b78d050356074c69d816903ce1af40e381bd072e0184429812f0c0505be131815d10e62dbc1c4838702161b3411688250ffe086a017c09d026e0aec04487790a92322c329882b02d221cc35e802e825306f442888248157122c37980ab02de062402e805f0a7a17dc599863d0a2604a41bf852b085506260b781490de6122c0558653026e0d1c09a86fb0312418410281b30d261af405282df02d106ce1348b0d0365062609b80a5068e05242cb81c5044905be379848b015604dc0a4858d014a05bc61981350df608940c481c4844b04d40698d4b02d22344018905f0221071661981350a7e1dd42a4854b0a9a02741ca857d016207142a78110838b038c1a281c510e621ec5618bdb15e6040400483fd007a05ec5dc8168838b363c17981ab064a081c0b4416f814a05bc2a4809d088a095c09a818920c2420c1318111081e000456641898eea1dc405282df031105be052816f01a60626032816882df02941a39061210604d41318111000223446a540ab891604dc37984a9068e04d40e2858d014a038c05590612106098c0888001068a2204468921304ae02742a48586815704dc05280e30ae6163425483470022129c0a480ab0312044432982bb088226740b48549013a081a055c0a50ade04dc344816f056a05a40558257013a070e2a480d282df038c2c68d9b0ec61da468a862f0c7611bc23981c306a20a6c19f825704c60034909816f110e099c4268f1a838b122c25486f30932089412b836d17922ae40e2800d0d121d143b1436d85660ab48178061180a061c32041c597922ae40e1800d06da11bc0e287e6844b12a41a38011094e04dc0a487cf048202ac10381690d6207946868907160222244a884a30cfa12ac257806104de12b42ba81890222089415d8af109630ff40a1846a895b12b40c280a5069e3a541318235113200343a9922b0c7912be0c385fb095b11bc32083fd18d912ae159875f205e353c0c38646894712a4253868d0efe198425182b3205e30e403044a38ec61e9c14d829508de09bc89342078d7a0ad460a80410f4e0a6410f40ab8f9e12a4344868301560ad460a833b0f4e0a6c6be40ab8d061a240d587cf0952129c09b814902d21ac40f28d0d120e203c05587630f4e0a6c237846b030e2c0c0a140ab853e0acc1038061067e02ac1124499891604dc24c84a9068e04d4841811120c2098c000894d029202741bf839504ae15e419486070c7a14ec73e8d1504cd126609b84a9068e04d4841811120c2098c00088d11b02029224bc3450149122e379899503ad121e0bc87e6890b042c08686da89030c2418681cf02d511fe35e87690f4e1d8c14d8295074e0e8c08e878118860cea23dc34f014911e63308d3088eb197c253868a87d3073c02581810d250f161f483c488bb0aec1318081026d115e02689150e0d0dce3528d0c84b70dcc461404788360e8c0238f4708d635b412d43c5878a018222acc03042e00fa226c0b111d511163e387c5078a2e4a221c4291f06018a21fc24104ad10de3d687330e6a1b1c2d9810d02160252022c7ad0d920114401424d8f66228c12684cb0b5d093645188a51dba0b244024209804e10dc51c8111049a10fc104443d8b2a31aa126c365141108261268a3f013a29043d981110d4e4b842e28208849b10dc51c8111087e110c21e420f8ca61cbc34c41c78d7a0ac40e38763049a0734107424d852a0932221ca37004e2904329809d0f6610dc51c85c50e362fec02a861b146a) (ReplayFast.packedGroup 6 0x95c2ae83ad02921bcc0d2826320c20f5c0eb8065048205a40528fc3015202fc1ad85d107361434796860b119a02ac43e8abd0d2506961d6819302921bcc15e9067118621cc0d281d7014a3c2c74c81a78d7a05a20d2c55d172614f42fe8196832700bc379819303ae30dc3e68b9d0c5a18ac0d282b30a6206862b8846e832730f40178de7026a064c35286bd034205a412b8241005e108c052803d00f601fc0a486530c0e1bcc21781f50a3a45c41398cf111fe044c29a80d9072a069c054833304c60da400081108343052460282570342003409583a0834304ac1e14193805e052437981a10ae2064c395872d0ec6095c1568d88832700bc37981a1029204d43298193001a0ab43b481a90c5618cc08880a92172098c0b4800111fe14720d0c53b0a621d820c9c1490c420f0c02b8257182a05a40bac6b1025707d41a640ab8d4a37fa028c7cd026a098c0a48051084e15c412b853b2366190c2ab845f0222366c00086a511fe22b2028c26302920144055826701ea0034274818508de190c3af879481eb14ec29691b322f102ae3e681350156003429d91b30aae018408882b3000211ac47f836f02d2194c28e40ab830a11a4236816906d20444000837a80a3098c02880f5030a02ac237864304ae1d5c6c440f5801a04ac29d91b281571f3409a818508da19041b4858d02220004154405180a2061408b80f480a3003429d91b300c201446278edb00ee4b9c21440a9805e052437982d50836492c0eb813501021bf437d8257048202a40ba821b17f20e8c08e80ab00c20acc11a82391132003403b85310a5a10a2055c41b05aa05d41d18bf9015604449258135088e052402f853d00ca05bc0b48249036635b40c94175815604449258081026a106c16a8447029241840328169036605d41d58f6f034107161c8800c834314f419b833d08c2118c0d381a10c8506ce052835b02ba1de40fa86530d6200f428e88ff120a241c5f38b5b101e3a0c246869103563d041aa8eb681531bcc925802f0102095c0eb8149015241840fa834d0d4a1ac45fe82b502d1069e15682990ec9068629e876524561d2a0bad0610a7a0f4c20d82d502de09240d082d7067a118c07781750c8505be15682950ec902a601786f32496075c055808104ae090420d82d5014a05245fc83a301520ad415982ad127235ac0b741939ede0cf2054c41b08de11ac0c3818506de004c49c80a90ef205be34686a50ca6152482840a9883611ac1b7816908de06140c3816f01521d9429e8061046a0a740ee85350ca63112054c07f05aa3ecc14a833d074e0054054416f9132003429485311b3618f435281058b1a0d32055c41b06d20f445ea846b03a2072415682490de9012e00a80a2805f1bcc09b80ab009600bc04e825703660714120819307a205bc082819f87360e7c7208230820b02940b7809d186a05a40f281490d624434482890717b6203c0cf829f17fa04120b7cc3502d20f44167809d04ae052435281a7120e0794407816f00ba017c052803d069e082c0d5830d25324a842dc419f807a0d3c106416f833e052404e8257034e24145ed810505660ab4030821f030e074c0064105986a05a4167816f014a3f0c0bd8187007a0d3c030810503a2487a0cfc2cf013a0e6c1cf8061056607448b982a525323e9c950889925ce01dc3a5922b04b9064e0d9804b005e071404e8257048204dc0a486f302220aec0cf819307360e7c8308061056608c435286bd02d207942588d328463366c3b4835122d1064e09b8111005e027412b81490f5a02ac0898193014a194c2a08bbe834f1af40d3421f878606140fb41d38a760e843214193805e027412b81370326105c20a83fd022206cc02581c5187a04d40a4815d0de60eb41e682310c4a14540e9421b82460f0c1d287830811074e0e9800d026206140a1846c83a70274156846b08fe050a0c9c04b036607140178c3d026a067c09b8111013a095c12081490156044c3df8192833f044424b813683270aec61e81350dfa064c60c80a48327027412b87ad070a057443c8873121e2dec56187d70642181c5af853f0ee2151c2a28429098a1b647898193033d07160d9802f00961bcc0eb839d249506ce02581b31ece075a0d9c02f013a095c025809f07c204d204fc7ed029900be025802f1ece04d2017c02f04ae090404f80ab0226052437e81370292194c0b482570a861ecc0ae86b119a6343416288ff16fe0ef4052416fa54625e43d38899001a1d4c915864282631af415a818517fa25e204fc0730d7a00bc02586f3013e0ad45fe87a720c24904103818717b9027e3dc816c805f052437e80730f66012c0558113026e0574379808902de1cac39787310d8e027c0b48451182a0444017814c813f163c32985d50a86079464586b101a60b141638eaf00d2027c07488c31146124c71381311a8d05be02580ab022601cc2a1813702921bcc0b782bb02220224228821882df194c04481130baa150c3d98137046e20ac47f88c302de0534017811108a2199c0b4416f8226074c01880a502533cb4088404b8156044c09b814902ba18d41318205009604a40eb8135036602742a186531056211c4398869038a074c018816f0221074e089809d0a863c740b441c58e5e1cc436384851a8d06ce0d98263026e095c2078149025204d437d86fd040a))) (q (q (ReplayFast.packedGroup 6 0x120c1af8166805709cc0a6872d0ca60e742fc81130a862e7412785d10f5a1b14017815d04ee2114447890d0da6035c2658f6704c6100c054822d0c2200aa141c6a9165d09de5ce872307be2e7413182bd18160442139cc3d00de1cb4362802f176e3f4c089405980de1aa43d68fee8057098c0a4802f0daa08ac369815d00b2132401583b31d56010a132c061061203c4144415b8736098484182b30e1e056c239425b85a641c403a42538f0219943318984849b0bec221830e84730e04377417180c610a40b88d0881bb037455b4231823a088c6a0812484470e0c33186e884171e0433181250751077e11e919d06a20f6c80041c787260d420cdc39300b63e940cd41b38dd2076c1c080608343477c52340e9834223f424b811081cf03a40738042816f05743128043016e0fea0d2c3710999045e08b8408834323f409b403b856a3ea46cd803a8337098403b81938726060e1d0842882ff0f4c1ea8b32829f1fac09b413385c20d74136412b94ae0204533412986a20e92022c5d70216096c2b2402f8de6014402287c5005e05b208fc3570149030e1b0803d0d621524329851d1f2a241448389010c1a18245ad880f003208ac13b82a103c60a1a057c125081102ae0fa8d8c813f1dec5c18290808b027c1ce85f90226150c5ce8149005e095c022853b0de609043298f6704c602ac1f6826502221da45b086a51ec902ae379809f0292194c0178257073a01440a685d1173a17e408982411ece150c12787b902ba02ac03781c702d21ac40528fc306c200f40bf845709ee13ec12984c28157044c24e86a91f86159455d88c28153150c3d684030fae253445181df0499027e017809e80af182c8f1404580a21bcc022862b00ae17e4817816d094a301204fc05102d9015e022862b00a2053402b809d073a030c12b40578292194c08986f3005e095c217824100ae1d843528894805f17140174045805e011412b878b015501160548045015e04d4028809e81871fb409a40af8cd2044c2a085d100a20534017814902ba1ee42e2839d173a0f8412b87b3049e098c3058403181a04441d782bd015e04a40ef86cd11c6224c1c340458152044c2a085d100a20534017814902ba075c03782010b8a0e745ce86f70df2095c3d9860b02523d9c1318403049a0af416582c9129a1f5c36487350e6610dc46f88e3118e224c061838b008a047a061c54107660ec42d583230cb220c42b58163018504a63d9884511be16c42d781070d8e3f9c1fe840304c60b5478b40ab82f21f92054c051005e1bcc1ca85f90bf617dc81781d7029202a409a80a503ea05b4911817904c6204419d81690ca600f41bd851d0d620004482811116b6074471d84be81531cac120848704ad014601780511bce10fa028c0a90252044c028902f056600bc2fc81d70bf60e540a486f303ea15246f382570c1602ac0d08269034a192459640a98252044c028902f056600bc1ca819302921bcc2198d9b04ae1a9409540518252044c0c9802f0de602940548133029e108c2b8845908be14ec619876503ae1cac29684b900a1053e09481130de626540a781490266061432980a904c600bc0c1800d1bce0ab412b846b03660da40884183829e05240eb8133030a194c0948113032602a4131802f00fe10cc12b81b302220da464184f519c6066c0e484d10665053e0a486f30266194c0948113032600bc232814f0c7a1da43b2858d0d4a0694219852d04ae0d341bf8428829f0524329853b034904ce0c980a9005e05243798643030614ec0eb8de704ae090410586430a7615c429e80a508de0ab402841298326157409481f7029e1bcc09487cd03ae064c01780a904c6157409981110352065a099c0a5030e05ec3e68135000220e411180db02d104a60a7812917c204a45ce82b3073a150c01785d1029e064c0a4846f0266106c2b8811104c614ec0528645017e163432990671cb506863b48d9b0c720682094c13503ae00440a78193005e1bcc0a486530ba2163c11c82310d4a1af40b482730e561d5428e88ff16fe04a4213841b04ae098c1a6800107360e7c2ab8110825311ac0528369025109ce1898edb04ae0d34130c39b073e018211cc53d0a7618e42b8846908de05a415987570d620184189839f069a095a118c58f0a82052432985d10ed21d8415a82ad0e5605a4358851d175a23fc48282b916fe21346598587091a0364349819b047210cc12b8231069a0e7a11cc57109661d2a111c36f0d7a019410dc041055e0182106c041263e1e9a0a7c55d0326083429d81970de6064c106821b005e10cc12b814f048208c4111872703ad08c66cd82b5056605a4030839b0c161ac48b842238a821a9435e81690a3a225447f839b20c2420c1318b610221086e3298148841b0524105c653034b082c2a081a48417064c01781490de6044c6f38257041608341f381a92106075c0fa85f7006212a432181690a460614358857d069a43a4204420d8226082c131802f1bce095c088820d0bf206ca106c1110226082c13186f3005e379c12b820d214206ca106c9952195082e83085f7015106ce120802f029204d400088ff0d3214745ec86a502d207741b782b50082088a0d2c02f1bce15740c9802f0de6095c0d2811107ce06a484181d70482065c7e1825702920e6c30580ab17fa1d84156874a834b) (ReplayFast.packedGroup 6 0x30340b3802b015203a402a8549006a3d9c5db86351f9a00e413e81b4807301bc02881490506044a01ac02b01a22edc01c803480ab059c074802b015202740f680551ece095c5238bb70b2a344c0c741678152171402a8df504ae2a54353811b181a095c2ca8166836b37d44fa418f9536193412b844f14d1059e0c786350a92095c38b8a47114a24b458340a99ece303408d860b0a92015431a80a903ea3f346fa8c78815305e40b380550056046c19e854904fa1ab46fa818f0c6a0dbc3e781b51be61cb44f680a8836b05e40b3805502360cf43568df51129046e08d802a831f00ac1b783d7083630820bccbb70055059e01580d102b1057e3d7860b04e102a60548a4082b300ac1398148806b291c5418331006a287209ccbc7001904be0c2842508e1046e222872317ee0f14615410b86a211ba054c49d01510396253811a80b719740ef839300b50316508835f147502b6250826c813704e42f1405995fe31aa02ac971005702b40158c0d0412026c08581370576027401381490f66039402a85d117f60eb438d80590226150c0a683e104c603140d3812e824f46c436a409b81ca00ac6068209013a016416b802717f6015438d83ad0ba2042c04d8a4b14d629c415d85430f66194c4098d270eee2894246887d0d7a357a04dc09b02171714015409b81ca00ac02a85d10e362fec0138c0d04120b5c04e809b0a86042c0938a53173a1ecc329881304d2349c510848d1d79049e0158c0d04120b5c0938b6a825f150c3d986531a4e1ddc246887d1d8e1a4a093c10b013600ac04e854301ca01542e88bfb075a1c6c606820917ce33b40d583e1055e049a085cc0d1ece3f3204dc0e500562fec02a83ad004e303410482d70cd2016453e910b149a0f845ce8e3d049e47445b582bb013a1ecc4bd8be7111a2f4c09682f119da0e1c8ac8551045a08ac08588050d0a0c4c417884f09ee13ec04d818f0379039601585c50056009c056802b013a04bc0a487b3040200bc6068209026e0aec07480590226150c037814d02ba08dc415884710422204461887310d2243c145834500da0bfc0bc83fb0a121fe4312816702b203940af83210b6e079c10e417983720f04676412f80561714056802b004e04ba0a0cd7b1baa2972097cdf5181a00ac10482d70f9e01646898f671f9a18d4452828681d71e2c30f8c0502f23f02056c0591f85029e32980ac80cf019c07540238a42029a010c64d0df206d433a401f8046007c0108faf12d500ae02c812f04ae044c015825f00de3d9c606811104c6192c2a08b6111a2015c175402b80b23f0c097825702921eb4015802f00b2044c0a6815d1ece098c1208141054e015403742a78a86194c3548283093a313433982cb0bae06ec478414182920904015802f181a044415e865308061eb47158541111e24347f391590da6181c08384c504cd04be02c81411506430c097814104be2a543548c0d148e0a9c02c8a8314ee1e4c4968be71ece29a438b83af25c5050617481410b3e1fbc5074141825e0ba412f8c0d1ece05043f7897714de296c51c83770d4e192c63582bd125a15845f18b7f17ce1db45b081b91c521fd41fd926724ad0ba602c87ef14d5097e385825e825f01641748a8306b21c6c09785431ece29a431a8a9b14ee303438b8a47075e194c415887325c50d6617480591506430c02c82e915062a6c54a8f670c6a303453486a70c9a264c1538717148e31ac4968be317ce22943b68c9d0e2a38a43fa83fa86ab06dc3d985430c9a1e4c414892d057e0b045f18b7f0e2a19dc1a2832285d301643f78a6b06aa1fbc1748f670e3604bc02c8a6b0a8629c43298c0d164224ac1bb8ba486ab167c50743478e5a1a9c2a187af0f2624b44988be316fe242c452876d16021c541a2834705821fec10e88631e262c8a1a3c34500da1c541fd43458a86175c86a433d84fa29f453d86a706990ba66068df500b23d9c31a87ef14d629bc51c8a5b06ee0ba435382bd0f2615047b8433787421d2a12fc7c504be0e7218dc3c312ad097e606870b1ece19745ac87c504be351419b8b9c84bf0c6c12f8488866f09a46b886ef1ab610b2175c39d0635048e09183c308110ac65f18b7f114a0bac59b42ab8672178c72340358a8600d2147c3c3001905063d88798815f01dc0574059a0ca2c1402c8c0d028217141588136850f22044968c6b051d050602c8f670c6a30342e28fcd04120b5c04e8df50d5a392a02cc5f900aa3d9c31a8df5050e052412b8241132a30340888f6704c60af402c853f00de1aa45fb88ef02810a1e4ca8287181a0ddc3568df505562fda143c6ad1bea30347b386350fde0a9c38b8287132a2fdc72581408557303451c8f6714b60af431a85f91c72392c15541418bf2050471c4147857e051a192c7b7021a1002189c7b7111a242c5e988a505fe15443a387b485ef041c58c42f38d5a1042118c38100c6052e118812310a905060a581410afa3a9c03142d786b20dda158c1f5014a038c04e81490f66152410482bb06050abe3db879885570dfc0a581410afa018c70e8408855310d400a418387ea060a152c47700c10a864e6844906190a763bd80cd03de0b5a14cc3cb00e90a56120908485231fac3c98a4506be286a144c25712564972143c25706fe05b47b387171c9509de2e28a9a82cf101420340a9942e)) (q (ReplayFast.packedGroup 6 0x44369416780221f020a3c01f1461047600f8a6682371c0424f4007800e046c0138df5023a1ab4008809d0a92229449682fd0f25046e00f8007023504ae1bf809b0256071c031412b815a026c8309001074a08f416d806107060fac03140ad87e21c341184029803e0af4095401b8fe216645074007800e082400d8029125a10f2014c011004e01cc32586a7013a2f8c5da883b166a412c7498011036206e40138073013a0b0417387c109f2176c1fd82f30d09006e00f80070412192c0c78027013a15240a34007803e05b400d8007006a0ad40148179148e059c1bf83950b2a31ac496893100022c0453490850246026c39580ac82cf05e4523800702ce28742cc8c6b002224ac5b489311602192c35381fd0a9216644158eff16ae07cc15d83f682f31fac00d41618eca226429e824320c2301a06cc5951b1902b620480631fd60e841c08c9a8053006c3f586a71536291c0398df5000e0a2459d8ac316d200a4056892d240e31aa056c6a71536291c0398df517c62cd40d581b10b7e1654179820f0e622fc40ee82b5143a42a4024836f0b1208540b0882680530044353828916d2242459d81fd0a920bfc41582bb057e28742cc81f307ed006e00f8007154205b400d801f0c961a9c4c7803502f231ac498892b16022b0c5b4894b24ea2fc46c687d10fa607741bf83950b12160c06c87750a9619ec52b800b032615c200dc01f148a006c58089310341006e00f86a70359001e01a801b005202b43f5800702cf24b485f8a1c800f007c00887eb146606dc0b68be317ce228c0008cdf1ce2239453486f30f7a1efc37f816705de2bbc3ba82bf0582001c7a08a1c82cf0dfc1ca812300d6056642a87610ec614ec05c40ad815a006a014c01b015a1fac54d8a3300522bd449883011439052e00883fb043a218c117401b803e29146b28aa10296006c496817918d5006e00f81670fde28c44c78be317ce337c47284fb00361dd40bc8c6b126224ac5808b6902b21f442c14167803e1b145188167125a068600f818fa17e286a0bcc01f24b1059e00f898f17c62f9c66f88e51c36315c27d83b90e09052e00f8aa122aa28c400f8159160224c40a541598c9614720a5d25918d5051e008801f153224b449588a520ce04ae15d812a8283182c445411787061bc2050c0a10019042e1e181168183061c01540b9855a0032054c011040204e441540359f8600d201cc01f02d900d601a806f0c96044c08881d90d5202a405c80390a82004417640b9803e04d404e80270a8617540178c4c8073007c354864b026a057412b80390a8e151409980b903621c7c08581b9018217742d5410b879a177c28f40b99c322cda01cc0110d52192c085924700b220ac7818039115623fc2ee88f10e0202e493a8b3703620132054c6a90c96044c0a080a90272095a0a0c77505c60b945c540a9803e1aa432581130eea0aec09b813502822e2459c8b8b02d21bcc01781ab0fda02a40a641418266044a09cc2bd08b904ce05f80a4823f047c0a640c5802227e2060c5470fea0c8c1fd856d170e497a02cc3cd0bbe030477c403580b228ec53d8d7b0d4e032c5418027018a3f0c00f8a8100e629ec3c9828d125a1fc451380010069013602683fb11821a1429b84910975032e00f87eb1501016600f801100b2027410480270a8637d40658a930baa01cc08e884512821f041dd8a61010209f447e81b4823b08240df82bd01022982065c059013a08240138349003e02742a18c550195016600f805902372a4c3f58a9481370474481814a80b30344356809b0c961fac198859b023624b402c411b8b362f8c5bf810b24be319c59b85450e021ef40d883390ad9026e00f86ad154231542cd8291003e192c2cd892d17c62f9c085931518ce06e450d801f0a86263c05f8c131b2613f404d410b80220ac2068c01f034102b63f58a4681530ad41b7812f215221540f8813880730044769403594ba233c535402b87aa042a008c011003f00ac61e8c0d02f200ac4b8801f00de080401a809d007100d60a4802f022604442a187b3006a00e60ac8256806b00d40b485c502ce04da00fc11b006a007c056813301a202a45168a271ece1ecc2a1869b0071034601a801f015a04cc5478a7b152a1ecc2a18f670b8a3f3401c40a9806a007c0568133028e0aec0548a7d0a863d9c89782af01a102a615d86b5006a04cc3d9864d01523d9c689814103ca20720a3c035015a04cc0c7814704ee294a0c7c02b1506379c52641478d6a02b41aa859f1416171450e40ad8412291a01cc59101a100861a8800d030a11b200fc7af006a02b400f8a2b145a259c50f8a27140e19342a1859f017e19c415e8346803f00d40568f67003e2a3c53e8a4114c6285c35a859f036e0af43c98b4919ad007e7b38035015a1ebc00f8a111412285450682bd0151007e7b38035015a1ebc00f8a3f14f629842a1859f057a034200fc6b5006a02b47e182f5125a24c45f18be7183a007c0108f5b1475008635a82f5125a2f8c010893110ba2f9c326802b088e06dc0a38677178a126c01c41478d6a0bd44968be3004224c442e8be70c9a00ac22387b9036e19dc33a83351b8e126c24882750546006c0a3886e82cf1aac62840d19eea37d455640a98a8606dc35a864d19960d5202ac6b1069900e6301803d10e23ada01ac02b187a) (ReplayFast.packedGroup 6 0xab40608c0102c1028601580108107300435e833b0cba1e9a028c05104c60044088813500022344055825680b700ac0d640518022034401580f5035900ae3568595182e3632008c039015e020c089825702220044003805b02920144120802b0ca605a42a0858f0a3a1ac467988ff050e181c48582bb01ae04dc113831507a6418407882610a7a18f2041c011015e001c0418a470072016c0158a330d5e016c54d8a831f86287402c80bf007a24c44998c1d16022f6c85e820f01b604040aa881a810700e4003801100b602bc06587eb02122de402c405b8cba1c2404d819b06a2028458c885500ee048c1cd805b04c100ae03286bd005641841cf8c01033d00460578011148e29a45418257035a000449680598d5a473a008c0af023204d40ae81110226098c15e800111a223fc4a680390a82163c4248059016e052402882410ca62f64008823704f608a446183430106142205bc113026a044400088d1000e478c303883907760af405280f110fe1744320817b030a036c0d380b6824f1af415a812f016d0466057827d0fd608b40df81b5052204743568793125a24c44958b7f17ce22345b08c1d16d2360c71486550cae478c3ea8119076e178c19c82e8823338a415e822d18ae0aac12881a082171c2432e8c991d1d02be0578038821309cc2df81ec815f001c057810b04c604d408882570002220445588ff021205a435888ad02921c2432e8169072a0dfc05281f51d0612342be86911cfa24e418d84088213042409b92130149042e00380af023208b40d681bf023a1ab42ca8793125a24c44958be7183a2c0445681ed0216051c70d81bd007a1ff45e28e830982184c27982470a6d046600380af0fd6291c07aca690d5a16540008c92815f0e54095802b072a0dfc09180f5001a0ab406083511802046403e8cfd028611c4235817f20c218ec31884a90a260f2c057411981ea0e541bf8123001a0ab4060841b05aa300408c853d095205bc8f2857c823341840308235062d03d61ca837f0a760e848d9842918020e4407a402b856a0194830847f1802061c0e9802a82171af4032839506fe197405b810b0675042615a86bd00ca0e541b780df030e086a06fc1d30ae211c205bc70902b1028604d8b190dd61ba40d9822304860e4c1ea80a08167026c12e838307260b6c09440a9815201f435e8709016611d416d40b38d7a1c2465a8479019902a635e865d0e123a3c23c847509520cec08c9254800f001c03786a9000e04d4084819d029a02cc01381d7040205240888139013a01bc05b8263010204dc2a480a91d76093c18988f110e6220448681b10516321417f80df0cb102de00381350222000447f806f0166009c10081d7021206740a68149027202741078549015209a4218823d062607fc49d82eb0922224c0dc81b1064a02da084c0070166009c1008111027202746f38137014a07d40718549058102ce05980070d5201ba06fc15d014a410420940b38072001c12b80b3048201bc32581090c1615247ca80a48167001c03782570212044406f81690a92182c0db864b026a057405281f5007a3e543fe822f113e02cc39b88f111520afc7a08e711962013206fc00704ae042409a82b50c1607840938903030e0f5423981f506de037c0a741e1800e04d40888263000223440558108823701fc39f88988213001c084802f022201bc08d816919be23c459d829482370424003824102920444037815d0236098c0528177026e0aec07181e10a9607d414a8cf1120e1f5430988890cf507860038201050d05de01a839506fe048c15a841b06de11ac0bb823b064242a20bbc2d5024607c40f7800d052e060c092411b800e04440378135000223fc14a4109806a0e541bf83030326001c09a811104c60eec15e806f021224a419981688213001c037864b026a0444131800111fe49d442d82bd088e05741998169036e26444b2887316de08dc2a5854d023604243ac81e10d3d042609a811104c60eec3ec8659021205da08dc99110e62dbc0db86ff0e02000442d811b0f560fec4368ccf10460a8c76a4333800e01bc32581350222000447f88d1210a1a7c3e881dd064604dc3ed80a486470ad41b7857121520ccc235812f064303bc8214315883633a2189ce4304bd0c0e1ca812a824f001c2a4806f0c960ad405281f51f2a037c395813708360582008c011024d029e00880a6844b0044181401f803e0892022c011008903de00880f6822b004408a408d8022023206fc01101bd009600880248007004400142fd80220df20cac011032906ee00881ba85db004463e42eb802213e2174c01f0695075600f81d485cf004477542e58022392a171c01110cd0b660088db0858300444ce42b18022383a157c011248d0a9e00f8c548523007c8c2428d803e0fe2144c01f0629035e00880d683af007c0eb428780222eb2141c01f05b109de0088e2a84eb004463f4273803e45520bbc01102ed09c600f8f2684db00447c6426980223c0a12fc0111041093e0088844847b00443bb4237802220aa118c011114908be0088c78845b007c4c7421d80221b5a10ac0110b5d07f600885b683db007c54c41e780221f5a0efc01f14ad04d600f8134838f007c53a41bf803e29120dec01f143506d600f8a80835b007c55041a180220e1a0c7c01f152505e600886d482db)))) (q (q (q (ReplayFast.packedGroup 6 0x150c2ea8005006228cc3578993062245f48bf805300b2123c49689311256217460e8b0116d20ac45a887f72486183404b80a900cd033600087eb000a00c45198993019a296450e82850601033600b8004819700043f58a69000a00c40658a5900222a0c51981e505861abc22380590b3624c4495885d183a2c045618af10816103450e8335044200f412a881f0d42146c260401180fa0042065c0010fd600140578a8303520174689917d0aae031e02c839b125620240cb40b980020e0c12640b7a1d2099a00bc001059a0da40d48dd31802155c25485f70a4623cc2be85130e9201d426986910ae20c14236846b030a02e2008c001072a00440638c0100da005c47981c90cc20b4c2548d4f1662420c159826f046602dc29d800d07863fc205bcedb066e18f2036c00106fe0e5406380b7180201b42be8749019501b600084a9094e1a2403640cb80020e541bf86910afa153c03a853d07961a1a063c001072a0dfc0c383e5019e05442be82d101c902de0008c01160611d43c086610e9207ac2be868316610046000839506fe197468b8193042612dc008405d80020da402e8187073e39140e98570815f00040d48369059a0dfc6e983951802155c25488f30a260a642be40878002155c02f865d0e260e04813406d85a601d48b94005807202bc08e81ad031e1a9c00281df037a16645b69212800b0004057818f0d4e192c0d6811d045a0da405b81b505220a0c3c9892d126224ac5bf88a3121608c45808b7b16d20bb416592750352031c002871f0eb222e43ec80cb0c1601b40f387390e5a193c267810d010d032e000864b24ea08b43ac800511720a0c14880cb02b602fc2c140cb84e607b41a1822b04e9031e18f87d11d2102de057818f0d4e06b40de85990f2624b44988be3160200ac35380b7021102be3f5899314d22a5432586a7015e296450e8023858616640718793125a24c4495823116022b0c5b4854d0a962bcc77e8281081a09ac34c8dd10e5e008a057c7eb152a1a9c32580af1a262a0c2c88793125a12747eb40af80020c443f58a950d4e192c5348993143a16643c9892d126224ac5f18bb510ba30745808b69018e152405781f3046201cc54d82cb166a06ac64183ad02ce176c0dd87310329031e3f58a950d4e28742cc879312662f6c4958b6912622c044968be30c960dfc1ca80b700e62a6c6d68b35091a15f405882f3041e2fc40ff818d009203fc2c48157104d02fe3038196815f00041b482cd1ba606a44818a1d0b3207cc5a880af025e25b2057ca1d056a02ba05bc00106fe0e540c9857106d20b346e989031c8a02ae000837f07e20e0422181990615027e635859f037902562cf85430baa389c17680b5006d020e00081a906d204bc379896d00e5019600081cb038240bc152403b80020dd4129803b0efa27c403c838105f500ee000837504a60ad43c28d1705a60f741c182fb215100d600082cd1d0e273403a909c80530b840004011870637da003c12303260032000c0070002082400882d7023d004600080071bce03a2000c00701d20cfc0088111014a0d6c1ab8169029a0ad4000812700ca1af41068c01051a061c2b889b908e500060088111000e02941ab814d06b605a412b813501d201bc0fa86a90052052414a834d11fe05dc00082dc805301bc003833f01d20ad40978111026a215401a800104c6106c014870d02c100d63548035000e03a446888ff1b1a2fc41bf839503ba064c191402988360642008c0d1000e0d7c57f87eb0379001e0148135000e06740a68011004e00bc0a482090272057404e86530a9204b411b824f04be220449d8873121a000c0b382ef05e20bfc2e885d90bb602c401d858d044a08bc05280e10b5205b410e873104a2025201dc09d0a92009c0a486530af215fc3bd809f019a123404481370316098c14589e101ce132c23e402980220824013809d007607b4014808280a31ab408a403b800e00441048027013a00ec02887f1141e119c52586530a920aec118403b813a02043f8820314b6194c15e80a08067292c51286ad0639001e0088007006600ec09b809d0a92009c0a4801f803e0292050c6ad05c900ee01980110412009c04e803b010a07d432986ad0f2624b4498892b10ba30745808b690a922d5c09685830576183450580a9144102164c38a5324f628b42ca82850f2500ee003803300220824013809d00a2028403286bd0842022409890610efa00ec04280c681433f34041c54903ea04b45b5405194a60e3450b40339bce004601c80a104ae044409a80110c1600cc08985d502663302019c0110142152412b860b00a2001c05281f51b1a234446a88a310ba3074580803302a604c420f81690d62034c01e834d1d0602a409b8149091a145c16a865d0e121a440fe82f70f1100ce12b81f51b1a235460e80a50a92020c0b486b101a60d3474181370292123416a841b0cba1c24055869100661e22050c03900a2004400380a1148e02dc0a9813114661abc2ca8793126224ac42e8c1d16022da45a880a9143902de2a481ad0d5a16543c9892d126224ac5bf885d183a2c045b48b510b0618340fc8083143a02be51980a9803200f40f182790d41020e03280a9056a02bc2fd81872546020a057c065180201840e6820681070ad435e8065001a020c29d8d9d236502ae42a800d06a2) (ReplayFast.packedGroup 6 0x30d400040d988a2000206acba7000103461b48000819f033c00040cd859a0002065c30700010326186800081730c3c00040a98612000204bc2cf0001021e1ec800080cb0f44000405983a20002029c1c9000101260e7800080830dd4000400784c20004167809b0032001a014c001059e49e404d801904c2001e03b8063000e0e0419340198002026c12281210cca3e843868238800b00a40028019021e02541b14019805200640028de71b9d006600080310052001402989a1013a011400c80870baa150c013827d00e6313200cc0010062014c014809d000a0cfc0138df5008a01244d086a70fc6010404b902f003203ec02c88f10a92019415c823680cb00048178dd300f2019425a847711ce301200cc02900320272029cde7005101260298004808b077c1a981bc806f051c1b381bc805300e40008029000a0cfc024822d023a06b40de836706a6051c0ef8031031e1a9c32585a1017206d41538291006e036430588d1101a09b40228be30ba60b2409f403780020a440da82b5025e06a40de85a10062063c32586a7045a017406381ed04e604240549089050e23fc37c860705960b245bf81970ba200da063c855220902e600082b5025e06a41668079001a0d340f688550e1a1d92006c001059a01e42fb8259053a0ad409780df0c6202e417c800d072210a205cc0ef1ede403c8e9832f04cd02a632580b90c2602a447f8bf281532f8c57b80a88173192c67940a997c6242c118867302da0b2c16481a48093012405440b78002017416682ad05660214130806103ee087c232800d0722370c133408587420a3a024c00500920212036c00121064a5c5d38e9d053610e2024c00100620ad40028083016e1fac5348a95143a15242cc804900da2a0a024c001143a16640188a950d4e1524325899303520b3419f8dd300f213b402490851fa23e5414389050922182416582c916b621343ac9045117e03f429b84c08093000450e859900622a543538549056a0cfc395876512062a6c3978731009222ac46881f302764112024c5990d4e192c5f182310cea0bcc16481ab009203b485440b7800200c415a8083000a1fac54a8a1d0c961a9c2cc80b71a262a0c1988b391fae03e44689242816f0004353864b000a0cfc15a812f03520b341ca829d04b201e406f8631017223c459d86990e561d942878505016e15f205cc005067e0a74353904b166a12340d5857d215243a40f881c504cd02a600287eb0143229c5194087a5f62932042c7eb0ab501b62ea8c4c80a728341a98a4880a3000403b82cd0e1219740438d0707ca48a418480b90191013e000890307020bec2218dcc8047000416983830f020ad46dd81170dd20a4c386828c803b0cc46d6401b80020b4c1c180b907ca05c200cc2c301ed001600c81bd003a051c357801b038e001401381ed023a02742d08301126224d442e8c1d1602083c0b180a8803b0064002802703da194c08e809d012a01b40ef401b8032001408e8de703be0b0c01381ed0ca6028404e40198d5a006c0028027013a1f3c0fa8793125624cc5618bdb003a006404a8023009e194c029404f94a629c45d18a168047298c329805080330014013801b013a07d43c9892b16d224c45808c1d0fe207d45388a25141e42f45a881f30031006e3568001003600c40028027013a1f3c6f381f5010a1e4c3298931125624cc028885d183a2c045b48bdb003a083c0278023018e2882027ca07248a282a00dc04f00361a9c06a401b809e006c06587f1141e0c0451240cb925a24ac5b489311602307442e890b00360014013804f00e602740fa82030fe2283c51282ff018f07cc054401b809e031c00d8792818f00140138df5009e02743e7892d17c620ec04a805100a71fc40298a4a80a329242a48050812b0004075824a80a7008c507404f8d5a013c0298fc30f25014e002802700e6013c0298de71bea0274496892b17c62dfc063883b0a923f0c11b80cb0586282c5268a211ce20252065ca49014e298a029c0051f861e4c00082b506ea379c0138df5013a24b44958be316d2031c59a81ab2152014c96586070a920adc1a082c3046d031e5308a511a6e29ea029c00113b207ea027c0531eea34040298f75000a009c6fa8073013a24b4498892b17c62ed44858b0115862da43f18de7018e032c027904b0a920bb411b82c30596282c5298a2100b2166485e82ff1ce217440f9865906560efc0b340cb9bce3dd44858447004e37d404e806d013a1f3c5058a53144242f417f859903e61062063cde71492329451140538d5a07d43c980051bce009c6fa8073013a24b45f180530fc6010404b902f00b20b0c2a48230812f00041ba83e323c247040d1929480db0b0c050405981f63ba48d64053800224c4580892d17c60ad41ba8a61166a010448e4005800a00e2007c0010e12197411186e905a61e1403b917511e50016029805b0002014c0d6811d000a00c40a3806d036a025c0ef800f111224d402c409780020014029811d00da06d40d4805d0aae09f414880c680db00040188147035a0dfc05781df123e07b4036807d1a2d019e0008ce30162430c71340538002032c3f58a69000a00c40668a830baa014c5198a5903ca0b0c541854300b2166c496881316fe08c454d85650c921c24246869103560cd450e40538002032c3f580cd1506)) (q (ReplayFast.packedGroup 6 0x47a006c00504ae098c0068137040a00540a4824100360ca40d7894e803700140098149014a038c03782570c2618540fa8295044a241c2a5854d111209ac7f94015800a095c006807d040a04dc052839506fe01bc32580df0d520b7c0b48041005a1e04011801b0e1a01b2006c0050012098c052806f01a200340fa81690d5200f400a8149005e090414a8fd111fe2414580890b16b6035c592822b0a2e133445a895106850056068800d00ba0e541bf803503261de42b88015021100b6002804106fe04dc131806f00f20fc41c0870d00c600ec0558107075a23c45b78d4c802b0dfc1f8804e802700140ae4009826a0016356802d004e004c0de8009036a167c00280330059004e0098005011600b2004c03f002600140168009006e0054073871d0bee02243bc813a802b0014004802d010205ac02c809d012e054407580cf00a600540b082a90145005604e809707460e9412480a300f6005201fc0270059004e002802d0842047c08080650012025c01380132532046406480f11a9200fc3f3807f055a490431980c11802467a009c02d004e0014210811f020202740048045027a05946008013002a04ac0b7824900ea03c2022c065012e11bc92082b31ad600fc06480cf1a9d00b601c805b037a017c0da859f005a01143c98931160221740ef81ad0012001403280db028e09c40f2870900e2088414f88990236024c42a402d80be00b401c405f8072016c0de8009000a036c0a3801703be070c005405b8fd60024002803901b6028402d91190f2624b45bf8a831466019450e809700be389c03380b114b203240f281ab0669017e3f58009000a00e406d80a100b644643c98931160228cc003802d153629640f2918c80b7001406d8a33143a005c491405980be0164072403780921af40ac83971802033c076402d800a019424a811c80170dfc057807d02e204fc08680610af9002600481bd001606d42cf8005005a009c019c081008a1e4c0ef81ed013a150c053402d806600e2003c007010e00b2019c00b0066002401b81ed035a09cc00581b5031e011404f892d12622f8c580809104e2077402082b5215206ac0ea4037800a00240c7800b036a00cc0ef8045013e24c4580802119f2051a010c07100ca01040104033800a0194039841b026500b604b809b0176001a015c097024e01e42fb8138801700240de8005005a002c0e38365007202040ef8009037a15242cc8de4801700b4004800b051206f400280650056020421081df0266051c2a48599256100ae0168009035a00ac01b805a80570014032813308360114015402d813a00e4004800b013a06b41398005031e06f42cc8029028e00dc00e82f5005a077a014c06506fe0e540428127026604940c183508017009c01c80090052009c0d68005031e06f40058037003a077c0fa8b2b028100a60138005006600a403b4085812e085c042840880e70014025cbf9062a034494c89fd017100ce0028029015100260198009000a026401380811b9e1fc404e85491f861e4c06a8005012e019408084212532047c4fe80c880670024002809901021fc402589770065012e0048099004e37d40398005012e0194210811f13fa032406780050842047c1138101004e02046e7809d03ea1e4c056872b0fce3624310823f009502b64988b01125a242c0bc8afc80ef0dfc04b8065003a01f40b8815513fa05b200cc01900ee019403880850165026604c80388153025c1bf80ad0136039c07f83a513fa03ac065832d02a902660028009003a1fac49e401d80ca0c544fe81108013002400e8099000a02a4040810f1f861e4c68787f101ab080c0538a4a8153009c00e4099800a025c032804102024a64054401d8072001400488cf00ca02643f58133143a106c2cf855b0f2624b45f1801c81330104002806500e2008606a82b50042061c481811a80e31074121811e801300140048071011702743f88a0f010216642a490791bca292a038c0390013001404b80650082049c04c80e10116054c0058009013a04042108015023e01ec01f4009801637d40028127011602c404c81ab00ca01c43f5813301aa2a5450e841b02f619d42cc8a590ab623e45ed80088017001404b80650082049c045815301c22734005807d013a040400a81650229002e00280410132019420d8bf91ede002c108846a80e301cc01380710071022e07e808a80e301cc00280f5056a049c04c808b00e2020c03e402980520012030c3f107d603b402c806082e3025c1bf878482db1994105400184ca00020b0c4550001056e479800082b30624000415782b600020aac2a10001037606e800082a7096c0004151890200020a7c213000101c6038800082872fbc000413f8302000209dc27f000104e623b8000826713d4000408b81160002098c1a9000104ae299800082530964000412786f20002091c7e9000104862ab8000823f1bd4000411d99c6000208cc2d10001045e1b58000822b10ec00040318062000204cc099000104466418000821b1d2400041099c8a0002080cbaf000101d603a800081ff300c000407980f2000207ecd53000103ee6bc800081f34bcc00040f7a2ae000207ad279000103c67f0800081df459400040ed9d4a0002075c173000103a66cc800081cf3e8400040e59f460002070cdd30001037e68b800081b7) (ReplayFast.packedGroup 5 0x4013808104c60294037809d0a9200bc0a485db0bb2002c0b486ab06f62f8c0968ca71b520b2c24887c2801702540004007800a00046f38137013a1524052800701a605a2003c0050002379c09b80a501c602742a48027029207d4112820500ca108409940018072001400681130016001c12b803102d200440078065001a025c003800110aa061473b8bb101e5000603887090cba019404b86e903b6037444c835108be116c29d84d70001003e01c8005001a044c005800704ae00c40b4800f002305242c78054801f0024002800b04ae182c003800d022617542a1865d0e12163c02b88d1138a228c24682150246056c2629026801b00e4002800b000e095c018800d02d205d40a4400d800e002c2a48005028605a400b80210149002e01c80050016044c2a0800d000e003c0a48029003e04da007c0190019002e0068007001600e2006c039000a098c0038257006205a400681490482194c00781130a82008c00281130a82001c018816900ba04c4052812107361ac405f8f94801f001c0578010801b0014003803102d2098c12b800d001e1cac42a80150786042c09b82050d621d4c207868f032e0cfc0ab400f801a001c007807d01a203a4028400d800e1c2432e80af06fe01f406f814f094e0e0c0919026800f00e4002806f04ae001c006801d00360014004860b02261754037854302d21aac325802b026e02947e18ebf01c6057c46882c5058e2f8c5bf88a31fae39c492f82e30acd00ae032804a803700140378007001a00740b48257014a1524305801b0043034c09b401d8012001412b8021029200bc01581130baa150c002801d022500ae015858d0d520d32006c02d000e00340194023826e103c0f2802280670014004806f02d21aac08985d503b23f0c0528ea111923074741402d800e003400480050226150c2ea806f005a081400281131f860aba016c009000a0ad4089806f010600767e18c4c801b0014131800700de192c12b80a50a92182c0068169003604dc102840f069e0b9a00dc00500de05a435580a50c960334068813101c201ac7ca872b011e0902006c005000e095c305854900de192c00681f50119003600282b5008203340988129025e038406386a9020a0522003c00504ae003400e8005000e006a014c00700ca025c0688bf9008e4a6407b402388f60b6200ec005003a081409b800d022601bc3258541014a3f0c07182c0803b00140068257002a006e0178241000a044c7e9806e802b0344098805d02ae087c05b80c6801b00140378257014a00340038029029200bc1208169003a1aac09b81e51a1a23fc483890b1112035c081822707fa))) (q (q (ReplayFast.packedGroup 3 0x9c0a480a5013a001c0a6808104c607d4061872b07dd003600280090226053413b82fd1282112c001400b800a0024009806f000202742a48007029a009c0a48653005e0294005813701c600340fa86a9044a352c1638069058a2344478893b1152242c658816705fe0f1c1e4804c801b004c00480050002002c09b80270292194c04e8549000e053408780a501c60094037802f0bb617640fa86a9044a352c75782c700d20b14468831903d223c444e890b0296329c6d482ff078e0954248845302fa010a005c009000a0294000809d000e05340138149005e020413183b5001a059c5da800b06f605a2006c0050012) (ReplayFast.packedGroup 2 0x10c11484cb0439002e00280a5001e002c0008007004e0524329802f013a1af40248095026e043c00682b9040a02243bc80d901f22cb438e80ef01da3ec40a280fb0fba07da007c005001e04dc0058001013a1524003814d004e052432980a5021e038c069802502d200dc131400f800a0004005811702d2)) (q (ReplayFast.packedGroup 1 0xc13180810431000e0048013000a044c2ea8549029a194c1da8003018a25044a1893b128e02f405a88c711a6093c48781bb02c62d4416487310926) (ReplayFast.packedGroup 0 0x14000809d004e052401780070a92003c0528fc30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h36 h43 h51 h58 h59 h64 h76 h100 h112 h115 h120 h122 h125
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u35 := (R u51 (R u43 (R u36 Z1754 36) 43) 51)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z955,Z4012,Z955,Z955⟩,Z1537,Z2372⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3574,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z4121,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1673 65),Z2573⟩,⟨⟨Z551,Z3787,Z551,Z551⟩,Z1307,(R u70 Z1938 70),Z2771⟩,⟨⟨(R Z763 u48 48),Z3922,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1425 u76 76),(R u43 Z2183 43),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z4033,Z1001,Z1001⟩,Z1564,(R u112 Z2418 112)⟩,⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4167,Z1168,Z1168⟩,Z1718,(R (R u51 (R Z2619 u35 35) 51) u59 59)⟩,⟨⟨Z619,Z3837,Z619,Z619⟩,(R Z1344 u59 59),(R u7 Z1978 7),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z830 65),(R Z3944 u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1471,(R u36 Z2243 36),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3445,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1043,Z4058,Z1043,Z1043⟩,Z1584,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z440,Z3696,Z440,Z440⟩,(R u57 Z1226 57),(R u36 (R Z1824 u35 35) 36),(R u120 Z2691 120)⟩,⟨⟨(R u70 Z667 70),Z3876,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1376,(R u57 (R u43 Z2067 43) 57),(R u120 Z2836 120)⟩,⟨⟨Z873,Z3966,Z873,Z873⟩,Z1492,Z2311,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3515,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1624,(R u121 Z2523 121)⟩,⟨⟨(R u43 Z481 43),Z3739,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1269,Z1890,Z2736⟩,⟨⟨(R u7 Z706 7),Z3902,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,Z2126,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u51 Z902 51),Z3986,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1517,(R Z2351 u48 48),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,(R Z4016 u76 76),Z974,Z974⟩,Z1541,(R u43 Z2393 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3579,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1685 65),Z2583⟩,⟨⟨Z583,Z3801,Z583,Z583⟩,(R Z1318 u122 122),(R u70 Z1946 70),(R u120 Z2780 120)⟩,⟨⟨(R Z786 u76 76),Z3930,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1451,(R (R u43 (R Z2195 u35 35) 43) u59 59),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3386,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1013,Z4039,Z1013,Z1013⟩,Z1569,(R u112 Z2462 112)⟩,⟨⟨(R u65 Z405 65),Z3652,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1194,Z1736,(R u51 (R u36 Z2650 36) 51)⟩,⟨⟨(R Z628 u69 69),Z3854,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1348 u59 59),(R u71 Z1994 71),Z2804⟩,⟨⟨Z840,Z3948,Z840,Z840⟩,(R Z1479 u125 125),Z2278,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3469,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),Z4063,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1590,Z2488⟩,⟨⟨Z453,Z3712,Z453,Z453⟩,(R u57 Z1234 57),Z1866,Z2704⟩,⟨⟨(R u70 Z674 70),Z3880,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1380,(R u57 (R u43 Z2076 43) 57),Z2847⟩,⟨⟨Z880,Z3974,Z880,Z880⟩,Z1497,(R Z2325 u125 125),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3539,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1634,Z2541⟩,⟨⟨(R u43 Z493 43),Z3753,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1275,(R Z1901 u69 69),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3906,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R Z2141 u58 58),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u51 Z916 51),Z3990,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1522,(R u112 Z2358 112),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,(R Z4021 u76 76),Z978,Z978⟩,Z1549,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3595,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4150,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u36 Z1696 36),(R Z2592 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3813,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u70 Z1951 70),Z2784⟩,⟨⟨(R u1 Z802 1),Z3936,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1455,(R u43 Z2226 43),(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1573,(R u112 Z2468 112)⟩,⟨⟨Z421,Z3660,Z421,Z421⟩,(R u120 Z1202 120),Z1744,(R u51 (R u36 Z2657 36) 51)⟩,⟨⟨(R u6 Z638 6),Z3862,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1366,(R u71 Z2004 71),(R u51 Z2819 51)⟩,⟨⟨Z854,Z3952,Z854,Z854⟩,Z1483,Z2299,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4070,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u64 Z1603 64),(R u57 Z2497 57)⟩,⟨⟨(R Z468 u76 76),Z3718,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u121 Z1251 121),(R Z1876 u5 5),Z2719⟩,⟨⟨Z682,Z3884,Z682,Z682⟩,Z1384,(R u57 Z2083 57),(R u120 Z2889 120)⟩,⟨⟨Z889,Z3978,Z889,Z889⟩,Z1508,Z2329,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3550,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z4097,Z1110,Z1110⟩,(R Z1638 u128 128),Z2557⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z3775,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,(R Z1292 u58 58),(R u6 Z1915 6),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3910,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1408,Z2156,(R u57 Z2926 57)⟩,⟨⟨Z929,Z3998,Z929,Z929⟩,Z1528,Z2362,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3373,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z988,(R Z4029 u76 76),Z988,Z988⟩,Z1559,(R u112 Z2410 112)⟩,⟨⟨(R u1 Z373 1),Z3611,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4160,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1704 36),(R (R u51 (R Z2615 u35 35) 51) u59 59)⟩,⟨⟨Z612,Z3825,Z612,Z612⟩,Z1333,(R u7 Z1967 7),Z2788⟩,⟨⟨Z814,Z3940,Z814,Z814⟩,Z1462,(R u43 Z2233 43),Z3088⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3433,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1035,Z4050,Z1035,Z1035⟩,Z1579,(R u112 Z2476 112)⟩,⟨⟨Z431,Z3670,Z431,Z431⟩,Z1216,(R u36 Z1814 36),(R u36 Z2667 36)⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1372,(R u120 Z2040 120),(R u51 Z2824 51)⟩,⟨⟨Z863,Z3958,Z863,Z863⟩,Z1487,Z2304,Z3158⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3508,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1077 6),Z4076,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1616,(R u57 Z2505 57)⟩,⟨⟨Z474,Z3724,Z474,Z474⟩,(R u121 Z1258 121),Z1883,Z2726⟩,⟨⟨(R u7 Z697 7),Z3898,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1388,(R u121 Z2107 121),(R u120 Z2897 120)⟩,⟨⟨Z896,Z3982,Z896,Z896⟩,Z1512,Z2337,Z3254⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3568,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1650 1),(R Z2566 u58 58)⟩,⟨⟨Z530,Z3782,Z530,Z530⟩,Z1296,(R u6 Z1923 6),Z2760⟩,⟨⟨Z735,Z3914,Z735,Z735⟩,Z1416,(R Z2166 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R Z949 u115 115),Z4006,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1532,(R u112 Z2367 112),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z959,Z4013,Z959,Z959⟩,Z1538,Z2374⟩,⟨⟨Z315,Z3575,Z315,Z315⟩,⟨(R u7 Z1129 7),Z4122,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1676 65),Z2577⟩,⟨⟨Z552,Z3789,Z552,Z552⟩,Z1309,(R u70 Z1940 70),(R Z2776 u56 56)⟩,⟨⟨(R u112 Z769 112),Z3925,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1426 u76 76),(R (R u43 (R Z2191 u35 35) 43) u59 59),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3382,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,Z1565,Z2422⟩,⟨⟨(R u65 Z399 65),Z3627,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1187 u56 56),Z1724,(R (R u51 (R Z2620 u35 35) 51) u59 59)⟩,⟨⟨Z622,Z3839,Z622,Z622⟩,(R Z1345 u59 59),(R Z1979 u35 35),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z832 65),Z3945,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1476 u125 125),(R u112 Z2261 112),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3446,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4060,Z1045,Z1045⟩,Z1585,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z442,Z3707,Z442,Z442⟩,(R u57 Z1229 57),(R u36 Z1825 36),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u70 Z668 70),Z3877,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1377,(R u57 Z2070 57),(R u120 Z2840 120)⟩,⟨⟨Z875,Z3969,Z875,Z875⟩,Z1493,Z2313,Z3204⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3517,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1625,(R u121 Z2531 121)⟩,⟨⟨(R u43 Z484 43),Z3741,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1271,Z1892,Z2739⟩,⟨⟨Z709,(R Z3903 u76 76),Z709,Z709⟩,Z1393,Z2132,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u51 Z905 51),Z3987,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1518,(R Z2353 u48 48),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,(R Z4017 u76 76),Z975,Z975⟩,Z1545,(R u43 Z2394 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3589,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1687,(R Z2588 u122 122)⟩,⟨⟨Z590,Z3803,Z590,Z590⟩,(R Z1319 u122 122),(R u70 Z1947 70),(R u120 Z2781 120)⟩,⟨⟨Z792,Z3933,Z792,Z792⟩,Z1452,(R (R u43 (R Z2196 u35 35) 43) u59 59),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1019,Z4041,Z1019,Z1019⟩,Z1570,(R u112 Z2463 112)⟩,⟨⟨(R u65 Z409 65),Z3653,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u120 Z1196 120),(R Z1741 u100 100),(R u51 Z2651 51)⟩,⟨⟨(R Z630 u69 69),Z3858,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1349,(R u71 Z1999 71),Z2806⟩,⟨⟨Z845,Z3949,Z845,Z845⟩,(R Z1480 u125 125),Z2283,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3470,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1054 u69 69),Z4064,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u64 Z1591 64),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z454,Z3713,Z454,Z454⟩,(R u57 Z1235 57),Z1869,Z2706⟩,⟨⟨(R u70 Z676 70),Z3881,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1381,(R u57 (R u43 Z2078 43) 57),(R Z2858 u115 115)⟩,⟨⟨Z882,Z3975,Z882,Z882⟩,Z1499,(R Z2326 u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3545,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z4091,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1635 u128 128),Z2547⟩,⟨⟨Z495,Z3756,Z495,Z495⟩,Z1277,(R Z1904 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3907,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z919,Z3993,Z919,Z919⟩,Z1523,(R u112 Z2359 112),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,(R Z4023 u76 76),Z981,Z981⟩,Z1550,(R u43 Z2399 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3596,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4151,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1698,(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3816,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1325,Z1952,Z2785⟩,⟨⟨(R u1 Z804 1),Z3937,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,(R u43 Z2227 43),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1031,Z4047,Z1031,Z1031⟩,Z1575,(R u112 Z2470 112)⟩,⟨⟨Z424,Z3661,Z424,Z424⟩,(R u120 Z1204 120),(R Z1745 u100 100),(R u36 Z2661 36)⟩,⟨⟨(R u6 Z644 6),Z3863,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1369,Z2005,Z2820⟩,⟨⟨Z856,Z3953,Z856,Z856⟩,Z1484,Z2300,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3495,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1065 6),Z4072,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1608,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z469 u76 76),Z3719,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u121 Z1252 121),Z1879,Z2721⟩,⟨⟨Z686,Z3887,Z686,Z686⟩,Z1385,(R u121 Z2096 121),(R u120 Z2891 120)⟩,⟨⟨Z892,(R Z3979 u76 76),Z892,Z892⟩,Z1509,Z2334,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3563,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1113 7),Z4099,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1639 u128 128),(R Z2562 u58 58)⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z3776,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,(R Z1293 u58 58),(R u6 Z1918 6),Z2753⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,Z2158,(R u57 Z2927 57)⟩,⟨⟨Z935,Z4001,Z935,Z935⟩,Z1529,Z2363,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z992,(R Z4030 u76 76),Z992,Z992⟩,Z1561,(R u112 Z2411 112)⟩,⟨⟨(R u1 Z377 1),Z3613,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1156 71),Z4161,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1705 36),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,Z1334,(R u7 Z1968 7),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z821 65),Z3941,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,(R u36 Z2237 36),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3436,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,Z1581,(R u112 Z2479 112)⟩,⟨⟨Z433,Z3680,Z433,Z433⟩,(R u57 Z1220 57),(R u36 (R Z1820 u35 35) 36),(R u120 Z2684 120)⟩,⟨⟨Z656,Z3873,Z656,Z656⟩,Z1373,(R u120 (R u112 Z2045 112) 120),(R Z2830 u56 56)⟩,⟨⟨Z866,Z3961,Z866,Z866⟩,Z1488,Z2306,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1618,(R u57 Z2506 57)⟩,⟨⟨Z477,Z3733,Z477,Z477⟩,(R u121 Z1260 121),Z1884,Z2729⟩,⟨⟨(R u7 Z701 7),Z3899,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R u121 Z2109 121),(R u120 Z2898 120)⟩,⟨⟨Z897,Z3983,Z897,Z897⟩,Z1513,Z2339,Z3255⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3569,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z4116,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1659 1),(R Z2567 u58 58)⟩,⟨⟨Z533,Z3783,Z533,Z533⟩,Z1297,(R u6 Z1924 6),Z2761⟩,⟨⟨Z739,Z3917,Z739,Z739⟩,Z1419,(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R Z950 u115 115),Z4009,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1533,(R u112 Z2368 112),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z972,Z4014,Z972,Z972⟩,Z1539,Z2380⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3577,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z4133,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1682 65),Z2579⟩,⟨⟨Z553,Z3791,Z553,Z553⟩,Z1312,(R u70 Z1941 70),(R Z2777 u56 56)⟩,⟨⟨(R u112 Z775 112),Z3926,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1428,(R (R u43 Z2193 43) u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3384,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,Z4035,Z1003,Z1003⟩,Z1566,Z2424⟩,⟨⟨(R u65 Z402 65),Z3629,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1191,Z1725,Z2647⟩,⟨⟨Z625,Z3840,Z625,Z625⟩,(R Z1346 u59 59),(R u71 Z1988 71),Z2796⟩,⟨⟨(R u65 Z834 65),Z3946,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1477 u125 125),(R (R (R Z2273 u76 76) u100 100) u107 107),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3456,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,Z4061,Z1048,Z1048⟩,Z1586,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z443,Z3708,Z443,Z443⟩,(R u57 Z1231 57),Z1852,Z2700⟩,⟨⟨(R u70 Z670 70),Z3878,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,(R u57 Z2072 57),(R u120 Z2841 120)⟩,⟨⟨Z876,Z3970,Z876,Z876⟩,Z1494,Z2317,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3521,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1097 70),Z4087,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1627,(R u121 Z2532 121)⟩,⟨⟨Z486,Z3746,Z486,Z486⟩,Z1272,Z1895,Z2742⟩,⟨⟨(R u71 Z714 71),(R Z3904 u76 76),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,(R Z2138 u58 58),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u51 Z907 51),Z3988,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1519,(R u112 Z2356 112),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z4018 u76 76),Z976,Z976⟩,Z1546,(R u43 Z2395 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3591,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4139,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,(R Z2589 u122 122)⟩,⟨⟨Z596,Z3805,Z596,Z596⟩,(R Z1320 u122 122),(R u70 Z1949 70),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z795 1),Z3934,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1453,Z2223,(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1571,(R u112 Z2465 112)⟩,⟨⟨(R u65 Z411 65),Z3656,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u120 Z1198 120),(R Z1742 u100 100),(R u51 (R u36 Z2655 36) 51)⟩,⟨⟨(R Z632 u69 69),Z3859,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1355,(R u71 Z2000 71),(R u51 Z2817 51)⟩,⟨⟨Z847,Z3950,Z847,Z847⟩,Z1481,Z2289,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3477,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1056 u69 69),Z4066,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1595,(R u57 Z2493 57)⟩,⟨⟨Z457,Z3715,Z457,Z457⟩,(R u121 Z1246 121),(R Z1874 u5 5),Z2707⟩,⟨⟨(R u70 Z677 70),Z3882,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1382,(R u57 (R u43 Z2080 43) 57),(R u120 Z2886 120)⟩,⟨⟨Z884,Z3976,Z884,Z884⟩,Z1500,(R Z2327 u125 125),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3546,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4093,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1636 u128 128),Z2548⟩,⟨⟨(R Z521 u76 76),Z3757,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1283,Z1905,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3908,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,(R Z2143 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z925,Z3994,Z925,Z925⟩,Z1525,Z2360,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R Z4025 u76 76),Z982,Z982⟩,Z1552,(R u43 Z2401 43)⟩,⟨⟨Z368,Z3599,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4152,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1699,(R u51 Z2601 51)⟩,⟨⟨Z609,Z3817,Z609,Z609⟩,Z1328,Z1958,Z2786⟩,⟨⟨(R u1 Z806 1),Z3938,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,(R u43 (R u36 Z2231 36) 43),Z3086⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z4048,Z1032,Z1032⟩,Z1576,(R u112 Z2472 112)⟩,⟨⟨Z425,Z3663,Z425,Z425⟩,(R u120 Z1207 120),(R (R (R Z1796 u100 100) u107 107) u115 115),Z2662⟩,⟨⟨(R u6 Z650 6),Z3864,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1370,Z2011,Z2821⟩,⟨⟨Z858,Z3954,Z858,Z858⟩,Z1485,Z2301,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3500,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1069 6),Z4074,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1614,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z471 u76 76),Z3721,(R Z471 u76 76),(R Z471 u76 76)⟩,(R u121 Z1255 121),Z1880,Z2722⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1386,(R u121 Z2098 121),(R u120 Z2892 120)⟩,⟨⟨Z894,(R Z3980 u76 76),Z894,Z894⟩,Z1510,Z2335,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3564,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z4100,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1640,(R Z2563 u58 58)⟩,⟨⟨(R Z526 u107 107),Z3778,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1294 u58 58),(R u6 Z1920 6),Z2758⟩,⟨⟨(R u71 Z730 71),Z3912,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1412,Z2161,(R u57 Z2928 57)⟩,⟨⟨(R Z947 u115 115),Z4002,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1530,Z2365,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3376,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,(R Z4031 u76 76),Z998,Z998⟩,Z1562,(R u112 Z2412 112)⟩,⟨⟨(R u1 Z379 1),Z3614,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,(R u36 Z1707 36),(R u51 (R Z2617 u35 35) 51)⟩,⟨⟨Z616,Z3833,Z616,Z616⟩,Z1336,(R u7 Z1973 7),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R u36 Z2238 36),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3437,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1039,Z4054,Z1039,Z1039⟩,Z1582,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z434,Z3689,Z434,Z434⟩,(R u57 Z1223 57),(R u36 (R Z1822 u35 35) 36),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z661 70),Z3874,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1374,(R u120 (R u112 Z2051 112) 120),(R u120 Z2834 120)⟩,⟨⟨Z868,Z3962,Z868,Z868⟩,Z1490,Z2307,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3512,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1619,(R u121 Z2519 121)⟩,⟨⟨(R u43 Z478 43),Z3735,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1261 121),Z1886,Z2730⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,Z2117,(R u120 Z2901 120)⟩,⟨⟨Z898,Z3984,Z898,Z898⟩,Z1514,Z2346,Z3256⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3570,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),Z4118,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1661 u35 35),Z2570⟩,⟨⟨Z535,Z3784,Z535,Z535⟩,Z1301,(R u6 Z1925 6),Z2762⟩,⟨⟨Z745,Z3918,Z745,Z745⟩,(R Z1422 u76 76),(R Z2168 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z951,Z4010,Z951,Z951⟩,Z1534,(R u112 Z2369 112),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z4015 u76 76),Z973,Z973⟩,Z1540,Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3578,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1132,Z4135,Z1132,Z1132⟩,(R u65 Z1684 65),Z2580⟩,⟨⟨Z580,Z3792,Z580,Z580⟩,(R Z1317 u122 122),(R u70 Z1944 70),(R Z2779 u56 56)⟩,⟨⟨(R u112 Z781 112),Z3929,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1450,(R (R u43 (R Z2194 u35 35) 43) u59 59),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3385,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z4037,Z1004,Z1004⟩,Z1567,(R Z2434 u107 107)⟩,⟨⟨(R u65 Z403 65),Z3633,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 Z1193 120),Z1727,(R u51 Z2649 51)⟩,⟨⟨(R Z627 u69 69),Z3841,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1347 u59 59),(R u71 Z1993 71),Z2797⟩,⟨⟨(R u65 Z837 65),Z3947,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),Z2276,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3467,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1587,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z446,Z3710,Z446,Z446⟩,(R u57 Z1232 57),Z1860,Z2703⟩,⟨⟨(R u70 Z673 70),Z3879,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1379,(R u57 Z2074 57),Z2846⟩,⟨⟨Z878,Z3973,Z878,Z878⟩,Z1496,(R Z2323 u125 125),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3524,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1630,(R Z2537 u115 115)⟩,⟨⟨(R u43 Z490 43),Z3749,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1274,(R Z1900 u69 69),Z2745⟩,⟨⟨(R u71 Z717 71),Z3905,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R Z2140 u58 58),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u51 Z913 51),Z3989,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1520,(R u112 Z2357 112),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R Z4019 u76 76),Z977,Z977⟩,Z1547,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3593,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1695 36),(R Z2591 u122 122)⟩,⟨⟨Z599,Z3806,Z599,Z599⟩,(R Z1321 u122 122),(R u70 Z1950 70),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z798 1),Z3935,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1454,(R u43 (R u36 Z2225 36) 43),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1572,(R u112 Z2466 112)⟩,⟨⟨Z417,Z3658,Z417,Z417⟩,Z1200,(R Z1743 u100 100),(R u51 Z2656 51)⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,Z1358,(R u71 Z2003 71),(R u51 Z2818 51)⟩,⟨⟨Z849,Z3951,Z849,Z849⟩,Z1482,Z2297,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3488,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,Z4068,Z1057,Z1057⟩,Z1601,(R u57 Z2496 57)⟩,⟨⟨Z466,Z3716,Z466,Z466⟩,(R u121 Z1249 121),(R Z1875 u5 5),Z2710⟩,⟨⟨(R u70 Z679 70),Z3883,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1383,(R u57 Z2081 57),(R u120 Z2888 120)⟩,⟨⟨Z886,Z3977,Z886,Z886⟩,Z1505,(R Z2328 u125 125),Z3211⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3547,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4095,Z1105,Z1105⟩,(R Z1637 u128 128),Z2554⟩,⟨⟨(R (R Z522 u76 76) u107 107),Z3763,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,(R Z1291 u58 58),(R u6 Z1912 6),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3909,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,Z2154,(R u57 Z2925 57)⟩,⟨⟨Z926,Z3997,Z926,Z926⟩,Z1526,Z2361,(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,(R Z4027 u76 76),Z986,Z986⟩,Z1553,(R Z2406 u48 48)⟩,⟨⟨(R u1 Z370 1),Z3602,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4159,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1701,(R u51 Z2607 51)⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,Z1330,(R u7 Z1962 7),Z2787⟩,⟨⟨(R u1 Z809 1),Z3939,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1460,(R u43 (R u36 Z2232 36) 43),Z3087⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3432,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,Z1578,(R u112 Z2474 112)⟩,⟨⟨Z427,Z3665,Z427,Z427⟩,Z1210,(R (R (R Z1797 u100 100) u107 107) u115 115),(R u36 Z2663 36)⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1371,(R (R Z2035 u48 48) u56 56),(R u51 Z2823 51)⟩,⟨⟨Z860,Z3957,Z860,Z860⟩,Z1486,Z2302,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3501,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1076 6),Z4075,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1615,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z473 u76 76),Z3722,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u121 Z1257 121),Z1881,Z2725⟩,⟨⟨(R u7 Z695 7),Z3897,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u121 Z2100 121),(R u120 Z2895 120)⟩,⟨⟨Z895,Z3981,Z895,Z895⟩,Z1511,Z2336,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3566,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1118 7),Z4101,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1647 1),(R Z2565 u58 58)⟩,⟨⟨Z529,Z3780,Z529,Z529⟩,(R Z1295 u58 58),(R u6 Z1921 6),Z2759⟩,⟨⟨(R u71 Z732 71),Z3913,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1414,(R Z2164 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z948 u115 115),Z4005,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1531,(R u112 Z2366 112),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,Z1563,(R u112 Z2416 112)⟩,⟨⟨(R u1 Z382 1),Z3616,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,Z1710,(R (R u51 (R Z2618 u35 35) 51) u59 59)⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,Z1339,(R u7 Z1974 7),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z828 65),(R Z3943 u76 76),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1468,Z2239,(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨Z162,Z3439,Z162,Z162⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,Z1583,(R u112 Z2483 112)⟩,⟨⟨Z437,Z3690,Z437,Z437⟩,(R u57 Z1225 57),(R u36 (R Z1823 u35 35) 36),Z2688⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,Z2064,(R u120 Z2835 120)⟩,⟨⟨Z872,Z3965,Z872,Z872⟩,Z1491,Z2309,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3514,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1621,(R u121 Z2522 121)⟩,⟨⟨Z480,Z3737,Z480,Z480⟩,Z1263,Z1889,Z2733⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,Z2121,(R u120 Z2904 120)⟩,⟨⟨Z900,Z3985,Z900,Z900⟩,Z1516,Z2348,Z3257⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3572,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1126 7),Z4120,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1670 65),Z2571⟩,⟨⟨Z550,Z3786,Z550,Z550⟩,Z1303,(R u70 Z1935 70),Z2770⟩,⟨⟨Z751,Z3921,Z751,Z751⟩,(R Z1424 u76 76),(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z954,Z4011,Z954,Z954⟩,Z1535,(R u112 Z2371 112),Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
