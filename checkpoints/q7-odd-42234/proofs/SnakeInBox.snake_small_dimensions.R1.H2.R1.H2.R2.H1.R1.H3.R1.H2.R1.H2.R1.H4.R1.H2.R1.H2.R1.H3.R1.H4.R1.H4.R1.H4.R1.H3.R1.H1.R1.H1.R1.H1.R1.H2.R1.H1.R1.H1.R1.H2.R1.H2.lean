import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2172509 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1657386792661942320) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 3375473) (lf 12013838499) (lf 12013838499)) (lf 1432179320012783646) (lf 999917878962176150)) (node (node (lf 253969) (lf 17249067257) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 17046683653) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 3195163) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686381) (lf 17046683665) (lf 16174686381) (lf 16174686381)) (lf 12175328519691929477186) (lf 141302345474265)) (node (node (lf 2214830107) (lf 3457353) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 123159530176596) (lf 16711622837) (lf 16711622837)) (lf 132506252353743) (lf 1117020816129196200))) (node (node (node (lf 1597603) (lf 1859763) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 3473785) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819341497) (lf 123709622493337)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 14227767303) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 14429659287) (lf 3260711) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 98967321215016) (lf 1466515) (lf 1466515)) (lf 5436448837) (lf 7181459523)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (node (lf 136901614182553) (lf 14630551642) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 7181475917))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 139269) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1153024871049330848) (lf 52232909905947)) (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 16643981319) (lf 3288719399) (lf 3288719399)) (lf 8486430125394151096454) (lf 123710025162959)) (node (node (lf 10330428900450345598984) (lf 3375413) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996995733) (lf 117659824472116) (lf 103915996995733) (lf 103915996995733)) (lf 6376005711) (lf 56631493189671)) (node (node (lf 10805829787) (lf 3277151) (lf 10805829787) (lf 10805829787)) (node (lf 105016045559979) (lf 17046683748) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456545771588) (lf 69826438324303))) (node (node (node (lf 237573) (lf 1720444884026638398) (lf 237573) (lf 237573)) (node (lf 10920688686960707141640) (lf 14362001413) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14161600707) (lf 999919527894007962)) (node (node (lf 46730922074131) (lf 3490067) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 14362001425) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 128655343566906) (lf 12819161239) (lf 12819161239)) (lf 14966972615) (lf 1044962122311188646)) (node (node (lf 10805829785) (lf 3506533) (lf 10805829785) (lf 10805829785)) (lf 12685107381) (lf 990910679573102740) (lf 131407411994799)))) (node (node (node (node (lf 286739) (lf 132506789224625) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 3506545) (lf 15235080355) (lf 15235080355)) (lf 17114325179) (lf 123709622509781)) (node (node (lf 647175) (lf 17249018081) (lf 647175) (lf 647175)) (node (lf 10994736874783114616866) (lf 1105937) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 15101305045)) (node (node (lf 7822122132367603810436) (lf 3440925) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 102264782405656) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 9445746397716005191840)) (node (node (lf 2214830101) (lf 3195211) (lf 2214830101) (lf 2214830101)) (node (lf 12416524441) (lf 131955623329876) (lf 12416524441) (lf 12416524441)) (lf 132506252353737) (lf 7449960491))) (node (node (node (lf 172037) (lf 3080313) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 17248542905) (lf 136904298930377)) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (node (lf 401453) (lf 14630469639) (lf 401453) (lf 401453)) (lf 98531217821735768159698950) (lf 69825498701855)) (node (node (lf 7895918115861830975622) (lf 3408169) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 117659019165736) (lf 31339638579237) (lf 31339638579237)) (lf 630853) (lf 15504007363)) (node (node (lf 14832607389) (lf 3424599) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399003) (lf 136354072559706) (lf 34638710399003) (lf 34638710399003)) (lf 14295916691) (lf 1639371844128178220))) (node (node (node (lf 1122313) (lf 2097340) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 10200743941) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 12765561280206010400794)) (node (node (lf 82814444134824463330082835) (lf 3244301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 10200743953) (lf 4228243499) (lf 4228243499)) (lf 44535120453701) (lf 140202833862815)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (lf 7449731147) (lf 1612345298024710182)) (node (node (lf 10671579287) (lf 3408225) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276699) (lf 139653412798566) (lf 105015911276699) (lf 105015911276699)) (lf 12544200348022960848916) (lf 110620845065368920025317422))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 15033171973) (lf 97318121824421) (lf 97318121824421)) (lf 8338874188302428700867) (lf 53332555816989)) (node (node (lf 29139004497941) (lf 3162391) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 15033171985) (lf 1450033) (lf 1450033)) (lf 128107668906121) (lf 53332690051105)) (node (node (lf 10404224882845128286226) (lf 3195205) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101167016493206) (lf 116561655005256) (lf 101167016493206) (lf 101167016493206)) (lf 1712209) (lf 132506789404873)) (node (node (lf 15100813465) (lf 3424615) (lf 15100813465) (lf 15100813465)) (lf 12685107381) (lf 52232641372183) (lf 140203773452463)))) (node (node (node (node (lf 1204357) (lf 1153054011731607728) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3473779) (lf 1351717) (lf 1351717)) (lf 17114325167) (lf 123709622509769)) (node (node (lf 9961593105864873607174) (lf 2105569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 11274616839) (lf 129204227498147) (lf 129204227498147)) (lf 954875284410613892) (lf 14832804045)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 119856968712216) (lf 3959840787) (lf 3959840787)) (lf 129207314768067) (lf 1859683)) (node (node (lf 6241361941) (lf 3359055) (lf 6241361941) (lf 6241361941)) (node (lf 12416622745) (lf 123159664394326) (lf 12416622745) (lf 12416622745)) (lf 5839167571) (lf 130857656139978))) (node (node (node (lf 1220741) (lf 25233924152) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 3408255) (lf 810742502000967812) (lf 810742502000967812)) (lf 17248526513) (lf 9150593986187843240136)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 819207) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 69825364451407)) (node (node (lf 18143619768329) (lf 3522857) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661720085) (lf 126455112319016) (lf 33538661720085) (lf 33538661720085)) (lf 14832738507) (lf 1053968771877191842)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115739) (lf 128657893703776) (lf 34638576115739) (lf 34638576115739)) (lf 14698569923) (lf 69826572574827))) (node (node (node (lf 79791760605864921497911300) (lf 17181671612) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503515811) (lf 12080021509) (lf 15503515811) (lf 15503515811)) (lf 6644359235) (lf 122610379350171)) (node (node (lf 14161191059) (lf 3162383) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 12080021521) (lf 7449600047) (lf 7449600047)) (lf 12101424440460528091144) (lf 140202699612367)) (node (node (lf 119307817394325) (lf 3391803) (lf 119307817394325) (lf 119307817394325)) (node (lf 828761849185206420) (lf 139650057355316) (lf 828761849185206420) (lf 828761849185206420)) (lf 100949364644900102929465414) (lf 131407277777095)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 136355548954736) (lf 855787295844155546) (lf 855787295844155546)) (lf 117112149942421) (lf 132507192090799))) (node (node (node (lf 1679505) (lf 1153061708313116862) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 15435874309) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 53332555767837)) (node (node (lf 83417800140907063963435012) (lf 3326231) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 15435874321) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8560262142083443769480) (lf 12986944728738600452128)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638497305) (lf 13422592072) (lf 31339638497305) (lf 31339638497305)) (lf 62127843418185) (lf 128108608430249)) (node (node (lf 3422855203) (lf 3391851) (lf 3422855203) (lf 3422855203)) (lf 1548469) (lf 1540278906820018198) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3375481) (lf 29140078370853) (lf 29140078370853)) (lf 17114325179) (lf 119311441666201)) (node (node (lf 1302663) (lf 17248952545) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 12482723847) (lf 129205167022243) (lf 129205167022243)) (lf 56629748359235) (lf 53332690034775)) (node (node (lf 10268893331) (lf 3195173) (lf 10268893331) (lf 10268893331)) (node (lf 12148170915) (lf 128653061865496) (lf 12148170915) (lf 12148170915)) (lf 5436448843) (lf 6778806307)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280857) (lf 131955757547606) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 1071985919098699946))) (node (node (node (lf 73735) (lf 140754200363224) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 57349) (lf 56628003282983) (lf 56628003282983)) (lf 1153025970829459632) (lf 9150593986187843141784)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 15704342535) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 105784551419033653416149022)) (node (node (lf 31338296188937) (lf 3178801) (lf 31338296188937) (lf 31338296188937)) (node (lf 11363446580124630417428) (lf 139649252048936) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 990906280989769924) (lf 6778560549)) (node (node (lf 6375596059) (lf 3178845) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051482) (lf 15435874404) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 51132995625029) (lf 69826572574799))) (node (node (node (lf 7379454313395251101828) (lf 210015244632126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339370061863) (lf 13422362629) (lf 31339370061863) (lf 31339370061863)) (lf 13624713411) (lf 999920078253867210)) (node (node (lf 14161240211) (lf 3293455) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 13422362641) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 9371954918371161194702)) (node (node (lf 7969822190145161576596) (lf 3277117) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416606375) (lf 119859250413626) (lf 12416606375) (lf 12416606375)) (lf 16040730831) (lf 127008828350631)) (node (node (lf 53328528777241) (lf 3375461) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 8117540287063797563540) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 17249067233) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 16107044869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 123709890978005)) (node (node (lf 117108257235091) (lf 3473689) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702697) (lf 16107044881) (lf 11879702697) (lf 11879702697)) (lf 58829979639883) (lf 1585320401323032608)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405189058262794264) (lf 136352864600136) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 101553901350691461298487312) (lf 136904835670185)) (node (node (lf 6644129827) (lf 3309933) (lf 6644129827) (lf 6644129827)) (lf 12685058205) (lf 122610110881943) (lf 7584211025))))) (node (node (node (node (node (lf 286725) (lf 141303419363561) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 3441009) (lf 15235063971) (lf 15235063971)) (lf 1564859) (lf 972895731106496662)) (node (node (lf 385041) (lf 17249067249) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 17046741118) (lf 32438613270563) (lf 32438613270563)) (lf 112713432342723) (lf 14832853197)) (node (node (lf 117110136316053) (lf 3244315) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686377) (lf 17046839422) (lf 16174686377) (lf 16174686377)) (lf 129206509478091) (lf 123709890961569)) (node (node (lf 1946378261) (lf 3490121) (lf 1946378261) (lf 1946378261)) (node (lf 1515689) (lf 14227898452) (lf 1515689) (lf 1515689)) (lf 123709085556937) (lf 1117024664621220008))) (node (node (node (lf 873787397950718084) (lf 1728691) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 3506553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819341489) (lf 136903762026697)) (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 14228185172) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 69825498701911)) (node (node (lf 10671546515) (lf 3309863) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 102265856147496) (lf 12550824099) (lf 12550824099)) (lf 6241787981) (lf 7181459491)) (node (node (lf 14832378013) (lf 3539285) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 14430150867) (lf 7181475885))) (node (node (node (lf 1237127) (lf 1153058409375531192) (lf 1237127) (lf 1237127)) (node (lf 11342766243) (lf 1187845) (lf 11342766243) (lf 11342766243)) (lf 1597507) (lf 12765570287955625001034)) (node (node (lf 3422740499) (lf 3293449) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 16644104312) (lf 4228259887) (lf 4228259887)) (lf 8486466154191170060422) (lf 140202833862871)) (node (node (lf 10330428900450345582600) (lf 3391797) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 99517816152213) (lf 119858847760436) (lf 99517816152213) (lf 99517816152213)) (lf 7449747535) (lf 61029808136231)) (node (node (lf 10805829783) (lf 3318163) (lf 10805829783) (lf 10805829783)) (node (lf 103916399648939) (lf 128658296356966) (lf 103916399648939) (lf 103916399648939)) (lf 12544200348022960848916) (lf 69826438324271))) (node (node (node (lf 368645) (lf 141304358887647) (lf 368645) (lf 368645)) (node (lf 10920724715757726105608) (lf 14362386518) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 15235342531) (lf 1810525)) (node (node (lf 29139004465171) (lf 3178773) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 14362484822) (lf 16040452263) (lf 16040452263)) (lf 128107668906181) (lf 9371950412022486253726)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096216887446) (lf 131953878499386) (lf 855785096216887446) (lf 855785096216887446)) (lf 16040714439) (lf 1071984270166769830)) (node (node (lf 15100813471) (lf 3539301) (lf 15100813471) (lf 15100813471)) (lf 12685107373) (lf 1761367) (lf 140203773485263)))) (node (node (node (node (lf 548883) (lf 1153054011731804368) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 3359091) (lf 12013887651) (lf 12013887651)) (lf 1564847) (lf 119311441764553)) (node (node (lf 385055) (lf 2105593) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 1187975) (lf 102816082665643) (lf 102816082665643)) (lf 7822338331541218279556) (lf 123709890928797)) (node (node (lf 7822230220957683957892) (lf 3178785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 109961363914776) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 3244363) (lf 4093911069) (lf 4093911069)) (node (lf 16711622825) (lf 136353669906516) (lf 16711622825) (lf 16711622825)) (lf 8265082710607389065360) (lf 61030076801099))) (node (node (node (lf 303109) (lf 25233924152) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 17248542881) (lf 123709622395033)) (node (node (lf 270353) (lf 3293443) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 14630838362) (lf 4094009381) (lf 4094009381)) (lf 113812943986883) (lf 52232909938767)) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (node (lf 31339638579221) (lf 119858042454056) (lf 31339638579221) (lf 31339638579221)) (lf 761933) (lf 15504007331)) (node (node (lf 1302559) (lf 3473751) (lf 1302559) (lf 1302559)) (node (lf 33539064487963) (lf 139652607492186) (lf 33539064487963) (lf 33539064487963)) (lf 14698602707) (lf 1639368545190641708))) (node (node (node (lf 40134926082057) (lf 17181671612) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 10201636888) (lf 15503532199) (lf 15503532199)) (lf 6644342851) (lf 12765570287405265141786)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 10201735192) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 122610245099727)) (node (node (lf 119307817394327) (lf 3522869) (lf 119307817394327) (lf 119307817394327)) (node (lf 6936804533563976614036) (lf 128654940913716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6375989319) (lf 1612349146650951718)) (node (node (lf 12819095707) (lf 3440993) (lf 12819095707) (lf 12819095707)) (node (lf 102816351084699) (lf 131957099724906) (lf 102816351084699) (lf 102816351084699)) (lf 1531274456545656852) (lf 132507192090855))) (node (node (node (lf 9887797121271134814212) (lf 140754603065566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 15033475168) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 51133398294605)) (node (node (lf 46731190542357) (lf 3211543) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 15033573472) (lf 62125695688745) (lf 62125695688745)) (lf 7969930299079227113608) (lf 53332689952801)) (node (node (lf 10404368998033204142098) (lf 3227973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465954029718) (lf 117661166649416) (lf 104465954029718) (lf 104465954029718)) (lf 53331750412361) (lf 132506789404841)) (node (node (lf 8264866511433774596240) (lf 3457383) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107373) (lf 1540282755446358086) (lf 9372026984762366017742)))) (node (node (node (node (lf 1335429) (lf 9445818464106941382832) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3506547) (lf 29139809902627) (lf 29139809902627)) (lf 17114325151) (lf 136904298930391)) (node (node (lf 1302673) (lf 141303956250849) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 11275395112) (lf 129205167038635) (lf 129205167038635)) (lf 954875284611965060) (lf 14832803997)) (node (node (lf 47830836387863) (lf 3391779) (lf 47830836387863) (lf 47830836387863)) (node (lf 11289668610479358230546) (lf 123155503644696) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 981897982156300482) (lf 6913040483)) (node (node (lf 6241624093) (lf 3178833) (lf 6241624093) (lf 6241624093)) (node (lf 16711622837) (lf 14362116182) (lf 16711622837) (lf 16711622837)) (lf 6107603027) (lf 130857656139946))) (node (node (node (lf 1351813) (lf 141303956185305) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 3441023) (lf 1368103) (lf 1368103)) (lf 17248526497) (lf 8265118743802991411352)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 1106020) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 69825364451359)) (node (node (lf 31338296188951) (lf 3162411) (lf 31338296188951) (lf 31338296188951)) (node (lf 93089501971846011145191444) (lf 128654135607336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027432133) (lf 6778806341)) (node (node (lf 6375612447) (lf 3440987) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 131956428636256) (lf 34638576050203) (lf 34638576050203)) (lf 14698569875) (lf 69826572574823))) (node (node (node (lf 110512261243017) (lf 2089087) (lf 110512261243017) (lf 110512261243017)) (node (lf 15503581351) (lf 12080685108) (lf 15503581351) (lf 15503581351)) (lf 6644392003) (lf 121510733439179)) (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 12080783412) (lf 11879702699) (lf 11879702699)) (lf 1477220814650114056) (lf 140202699612319)) (node (node (lf 119309428007061) (lf 3440955) (lf 119309428007061) (lf 119309428007061)) (node (lf 846776247694688404) (lf 109963645616186) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448523) (lf 131407277777063)) (node (node (lf 14966841503) (lf 3195235) (lf 14966841503) (lf 14966841503)) (node (lf 846779546229620890) (lf 139654083887216) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510599237781) (lf 140203907735783))) (node (node (node (lf 1286277) (lf 140203706269886) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 15436128358) (lf 128104447385737) (lf 128104447385737)) (lf 55531042021443) (lf 12839366271999406669900)) (node (node (lf 83418980732527781374738436) (lf 3375385) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914660876304) (lf 15436226662) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8560262142083443753096) (lf 1585320401457348640)) (node (node (lf 120409073885339) (lf 3211591) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 126457259802696) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192781) (lf 136905372803273)) (node (node (lf 2886000675) (lf 3441003) (lf 2886000675) (lf 2886000675)) (lf 1548461) (lf 1540282755446259734) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3408249) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 136903762043033)) (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 12483354682) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 53332690034767)) (node (node (lf 118207768879251) (lf 3162407) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 131951596797976) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 7181492323)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (node (lf 12416524441) (lf 136353804124246) (lf 12416524441) (lf 12416524441)) (lf 5839151171) (lf 7584178277))) (node (node (node (lf 188423) (lf 140754200363192) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 1105925) (lf 56628003266595) (lf 56628003266595)) (lf 1153025970829459616) (lf 9150593986187708924056)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 10330320810210796666888) (lf 3211569) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11363464594523139899412) (lf 102266661453876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 1603336999258325028)) (node (node (lf 4228112407) (lf 3195229) (lf 4228112407) (lf 4228112407)) (node (lf 11584825526706189451290) (lf 15704342628) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995624981) (lf 69826572574767))) (node (node (node (lf 237585) (lf 210015244501054) (lf 237585) (lf 237585)) (node (lf 31338833158153) (lf 13422862408) (lf 31338833158153) (lf 31338833158153)) (lf 14161584323) (lf 999920078253867162)) (node (node (lf 7748434236364146507923) (lf 3326223) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 13422960712) (lf 11745452199) (lf 11745452199)) (lf 128107132035271) (lf 8265145767599913156766)) (node (node (lf 7969822186296669536392) (lf 3309885) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416606359) (lf 123157785346106) (lf 12416606359) (lf 12416606359)) (lf 13893198023) (lf 131407143297191)) (node (node (lf 10625473221738958618640) (lf 3391845) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504349) (lf 990910679573217428) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 2105599) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 16107217008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 15101305051)) (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 16107315312) (lf 132503030849705) (lf 132503030849705)) (lf 58829979607107) (lf 123710025212121)) (node (node (lf 837756402579759250) (lf 3375433) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515701) (lf 139651399532616) (lf 1515701) (lf 1515701)) (lf 114912858317001) (lf 1117024664621465800)) (node (node (lf 87650737709102135901454371) (lf 3342701) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 119311441649815) (lf 7584210993))))) (node (node (node (node (node (lf 548869) (lf 132507192074417) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 3457393) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 999917878962077846)) (node (node (lf 647185) (lf 17249067233) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 139271) (lf 58827831861283) (lf 58827831861283)) (lf 117111478853827) (lf 14832853149)) (node (node (lf 117110136348821) (lf 3277083) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855234388183685070992) (lf 92369177608216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410282221763) (lf 9445746397716005191888)) (node (node (lf 4093878299) (lf 3539273) (lf 4093878299) (lf 4093878299)) (node (lf 1515673) (lf 126458065109076) (lf 1515673) (lf 1515673)) (lf 132505178579145) (lf 1925227))) (node (node (node (lf 1089541) (lf 15168323762) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 3539321) (lf 95119098552483) (lf 95119098552483)) (lf 12819341473) (lf 119311307448473)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 14362001415) (lf 4094009387) (lf 4094009387)) (lf 98530627489893313900199942) (lf 53332690001951)) (node (node (lf 14429642899) (lf 3326247) (lf 14429642899) (lf 14429642899)) (node (lf 12550824083) (lf 109962437656616) (lf 12550824083) (lf 12550824083)) (lf 663629) (lf 106993846205060452603936802)) (node (node (lf 12684861589) (lf 3359063) (lf 12684861589) (lf 12684861589)) (node (lf 34638710399027) (lf 128657491050586) (lf 34638710399027) (lf 34638710399027)) (lf 14698586323) (lf 7584129101))) (node (node (node (lf 1368199) (lf 17248788669) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 12765570287955625000986)) (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 17046683655) (lf 7449485359) (lf 7449485359)) (lf 8486466157489704943750) (lf 123710025162911)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (lf 5302214727) (lf 1612349146651181126)) (node (node (lf 12819112095) (lf 3342687) (lf 12819112095) (lf 12819112095)) (node (lf 103916399648923) (lf 131956831289446) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456545771540) (lf 69826438291535))) (node (node (node (lf 630789) (lf 141304358887615) (lf 630789) (lf 630789)) (node (lf 10920724719606218145800) (lf 14630469637) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14161633475) (lf 53332555817045)) (node (node (lf 46731190509587) (lf 3195157) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 1843297)) (node (node (lf 50031738740763) (lf 3359043) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465954128038) (lf 136351925076026) (lf 104465954128038) (lf 104465954128038)) (lf 16040845519) (lf 1071983720075411622)) (node (node (lf 10805813401) (lf 3359079) (lf 10805813401) (lf 10805813401)) (lf 12685107357) (lf 52232641470535) (lf 140203773485231)))) (node (node (node (node (lf 548899) (lf 1153054011731804336) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 3391859) (lf 15235113123) (lf 15235113123)) (lf 1564831) (lf 136903762043093)) (node (node (lf 647199) (lf 17248952545) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 10200743943) (lf 129204361732267) (lf 129204361732267)) (lf 918844288368394372) (lf 15101305037)) (node (node (lf 7822230220957885309060) (lf 3211553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187603) (lf 116558433779736) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 9445746397715736690848)) (node (node (lf 6241394717) (lf 3260747) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 139652204838996) (lf 16711622809) (lf 16711622809)) (lf 8855446076609906966672) (lf 13355938164155175485482))) (node (node (node (lf 565253) (lf 25233924152) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 3359103) (lf 774711505958748292) (lf 774711505958748292)) (lf 17248526521) (lf 136904298930329)) (node (node (lf 401425) (lf 3326211) (lf 401425) (lf 401425)) (node (lf 368677) (lf 15033171975) (lf 368677) (lf 368677)) (lf 118210990497987) (lf 69825364451415)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 123156577386536) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 15772442819)) (node (node (lf 2214846491) (lf 3490135) (lf 2214846491) (lf 2214846491)) (node (lf 33539064422427) (lf 15033204832) (lf 33539064422427) (lf 33539064422427)) (lf 14430134467) (lf 1957999))) (node (node (node (lf 79790579942186610048679940) (lf 17181671612) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745419427) (lf 11274616837) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 122610379350227)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 11274616849) (lf 4228243495) (lf 4228243495)) (lf 44535120453641) (lf 140202699612375)) (node (node (lf 119307280507017) (lf 3309881) (lf 119307280507017) (lf 119307280507017)) (node (lf 846777897163571364) (lf 131953475846196) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731143) (lf 131407277777123)) (node (node (lf 14966579355) (lf 3473761) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221098) (lf 136355146301546) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237843) (lf 140203907735787))) (node (node (node (lf 1286289) (lf 140754603065534) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 819205) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 46732801155093) (lf 3227927) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 819217) (lf 62125695672361) (lf 62125695672361)) (lf 8560226109437932765320) (lf 53332555735073)) (node (node (lf 102815008792731) (lf 3260741) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465551376534) (lf 119860189937736) (lf 104465551376534) (lf 104465551376534)) (lf 62128917192783) (lf 136904835915977)) (node (node (lf 1335331) (lf 3506535) (lf 1335331) (lf 1335331)) (lf 12685107357) (lf 12617996332616565440534) (lf 9372026984762366017710)))) (node (node (node (node (lf 1597573) (lf 1153054011328954544) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3539315) (lf 55528088969251) (lf 55528088969251)) (lf 12819325103) (lf 123709622509721)) (node (node (lf 1433745) (lf 17249018097) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 12080021511) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 8265136760400524181660)) (node (node (lf 10256524826167014998022) (lf 3522851) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482931) (lf 10201366552) (lf 1482931) (lf 1482931)) (lf 1053955576194228418) (lf 7181475939)) (node (node (lf 85837127663781805736280084) (lf 3211601) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973658265) (lf 126458199326806) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 130857655943338))) (node (node (node (lf 1613957) (lf 141303956054201) (lf 1613957) (lf 1613957)) (node (lf 25841275035683) (lf 3473791) (lf 25841275035683) (lf 25841275035683)) (lf 17248428193) (lf 9150593986187843240088)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 15435874311) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 69825364418639)) (node (node (lf 31337759301641) (lf 3195179) (lf 31337759301641) (lf 31337759301641)) (node (lf 11363464596172608782372) (lf 131952670539816) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 6778806309)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (node (lf 32439015923739) (lf 136354475212896) (lf 32439015923739) (lf 32439015923739)) (lf 8043744303020015894674) (lf 62129856897103))) (node (node (node (lf 6198790635083801870468) (lf 69826438225983) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 12482723845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97322144410151951708749891) (lf 121510733439131)) (node (node (lf 14161207443) (lf 3244303) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 12482723857) (lf 11879702695) (lf 11879702695)) (lf 1477224663142154248) (lf 140202699579599)) (node (node (lf 6789122479188201341064) (lf 3522875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 116560715481146) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 128108608413863)) (node (node (lf 1318945) (lf 3228003) (lf 1318945) (lf 1318945)) (node (lf 855786745484361882) (lf 139654620758136) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510330671253) (lf 132507192058063))) (node (node (node (lf 1417349) (lf 17249067257) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 15704342533) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 12839352759550854397980)) (node (node (lf 83418980840616371454885892) (lf 3408153) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524526761) (lf 15704342545) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 12986944728738600452128)) (node (node (lf 102815008776339) (lf 3227975) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119897) (lf 128656283091016) (lf 66524279119897) (lf 66524279119897)) (lf 62128917192777) (lf 136905372803241)) (node (node (lf 3422871587) (lf 3195245) (lf 3422871587) (lf 3422871587)) (lf 1548445) (lf 119311441748167) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335443) (lf 203416228479026) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 3424633) (lf 55528894308389) (lf 55528894308389)) (lf 17114325167) (lf 123709622493385)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 13422362631) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 10671562903) (lf 3211559) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 136349643374616) (lf 1532083) (lf 1532083)) (lf 6241755211) (lf 6913024067)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (node (lf 16711622825) (lf 139652339056726) (lf 16711622825) (lf 16711622825)) (lf 5839151123) (lf 7584178253))) (node (node (node (lf 319495) (lf 140754200232120) (lf 319495) (lf 319495)) (node (lf 10846892702916925472774) (lf 1089543) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1153025970829394080) (lf 1794139)) (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 846773498580123812) (lf 16107044871) (lf 846773498580123812) (lf 846773498580123812)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 10330428900450345598996) (lf 3309873) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608667668) (lf 109963242962996) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465227) (lf 1892455)) (node (node (lf 6375596055) (lf 3277149) (lf 6375596055) (lf 6375596055)) (node (lf 11584834533905444192282) (lf 16107044964) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 46734814781461) (lf 69826438324327))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 14227767301) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235326147) (lf 999920078253801626)) (node (node (lf 1220629) (lf 3358995) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 14227767313) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 9371954918371161194654)) (node (node (lf 7969822190145161576584) (lf 3277119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819259543) (lf 12483067962) (lf 12819259543) (lf 12819259543)) (lf 14966972619) (lf 1071984270166999238)) (node (node (lf 10625756950164884652048) (lf 3424613) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1423171021246398492) (lf 972894631594852500) (lf 140203773485287))) (node (node (node (lf 1679533) (lf 141304358969585) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 16643981317) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 3522841) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686383) (lf 16643981329) (lf 16174686383) (lf 16174686383)) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 981871590655615122) (lf 3408201) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622761) (lf 117661971955796) (lf 12416622761) (lf 12416622761)) (lf 123709085573321) (lf 1117024664621465768)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 122609976533143) (lf 62129856716849))))) (node (node (node (node (node (lf 548871) (lf 141303419314353) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 3482023) (lf 12013854883) (lf 12013854883)) (lf 12819325087) (lf 999917328870719638)) (node (node (lf 385031) (lf 17249018097) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 1187847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 123709890928845)) (node (node (lf 6641530511650192507012) (lf 3391773) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 98966247473176) (lf 1466419) (lf 1466419)) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 6241361947) (lf 3162443) (lf 6241361947) (lf 6241361947)) (node (lf 2039993) (lf 128657088397396) (lf 2039993) (lf 2039993)) (lf 132506252353741) (lf 7449960523))) (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 3187075) (lf 99517145063587) (lf 99517145063587)) (lf 17248542909) (lf 136903762026649)) (node (node (lf 1187857) (lf 3260675) (lf 1187857) (lf 1187857)) (node (lf 368683) (lf 14362402902) (lf 368683) (lf 368683)) (lf 98531217785703672605851654) (lf 69825498701903)) (node (node (lf 14429708439) (lf 3375401) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 116559507521576) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 15772475619)) (node (node (lf 14832345237) (lf 3408215) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399019) (lf 131956025983066) (lf 34638710399019) (lf 34638710399019)) (lf 14295916739) (lf 7584129069))) (node (node (node (lf 1630343) (lf 2097372) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 1187973) (lf 11745435815) (lf 11745435815)) (lf 5033730115) (lf 12765570287955624935450)) (node (node (lf 3422773267) (lf 3195149) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 17046757502) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 140202833862863)) (node (node (lf 84122774184073) (lf 3473717) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 12080414772) (lf 101716973625493) (lf 101716973625493)) (lf 6375989323) (lf 1612349146651181094)) (node (node (lf 14966595743) (lf 3375457) (lf 14966595743) (lf 14966595743)) (node (lf 105015911276715) (lf 136354877866086) (lf 105015911276715) (lf 105015911276715)) (lf 1531270608053633044) (lf 69826438291503))) (node (node (node (lf 368669) (lf 141304358756543) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 14630821978) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 15235375299) (lf 53332555817037)) (node (node (lf 46732801122323) (lf 3277077) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 14630920282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668971721) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3178821) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465954128022) (lf 139650460008506) (lf 104465954128022) (lf 104465954128022)) (lf 8781650092566125297862) (lf 136905372803303)) (node (node (lf 123705863938201) (lf 3408231) (lf 123705863938201) (lf 123705863938201)) (lf 1548475) (lf 47834326425623) (lf 140203773452495)))) (node (node (node (node (lf 9518817198302440767492) (lf 1085498367650955440) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 3424627) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 2089151) (lf 119311441764505)) (node (node (lf 647215) (lf 2105585) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 10201653272) (lf 102815948431523) (lf 102815948431523)) (lf 954873085387358340) (lf 15101304989)) (node (node (lf 1237015) (lf 3244321) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 117657945423896) (lf 3959840803) (lf 3959840803)) (lf 129207314800843) (lf 9445746396616225063072)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (node (lf 12416622761) (lf 119861129461846) (lf 12416622761) (lf 12416622761)) (lf 1728595) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 25233924152) (lf 1122437) (lf 1122437)) (node (lf 810740302977712260) (lf 3383707) (lf 810740302977712260) (lf 810740302977712260)) (lf 12685025441) (lf 136903761928345)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 499757) (lf 15033491552) (lf 499757) (lf 499757)) (lf 127007083520195) (lf 52232909938719)) (node (node (lf 13745439023113) (lf 3506473) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638464533) (lf 11275108392) (lf 31339638464533) (lf 31339638464533)) (lf 13758980293) (lf 15772442787)) (node (node (lf 2214846487) (lf 3359067) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115755) (lf 126458870415456) (lf 34638576115755) (lf 34638576115755)) (lf 14430134419) (lf 62129856929895))) (node (node (node (lf 79791760533807327459983364) (lf 1802428) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 11275378728) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 122610379350219)) (node (node (lf 12013707411) (lf 3326221) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 11275477032) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154308) (lf 122610245099679)) (node (node (lf 119309428007063) (lf 3359035) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163571348) (lf 136351522422836) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449862223) (lf 128108608643271)) (node (node (lf 12819095703) (lf 3490145) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221082) (lf 139653681234026) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330785941) (lf 132507192090831))) (node (node (node (lf 1417361) (lf 140754602934462) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 1089636) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 53332555767885)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 1187940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8560262138234951729288) (lf 1585320401457348688)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 123158724870216) (lf 1515577) (lf 1515577)) (lf 53331750395977) (lf 136904835915945)) (node (node (lf 2617548835) (lf 3539303) (lf 2617548835) (lf 2617548835)) (lf 12685058205) (lf 1540282755446358038) (lf 8855513644349823500462)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 3252619) (lf 55528894275619) (lf 55528894275619)) (lf 12819325087) (lf 136903762043081)) (node (node (lf 1695889) (lf 17249018081) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 12080701492) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 1826911)) (node (node (lf 10256777031044682629126) (lf 3178789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550840499) (lf 126454038577176) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 6778806339)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (node (lf 136901614280873) (lf 128657222615126) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 129207784521898))) (node (node (node (lf 1105927) (lf 136904835801273) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 3506559) (lf 56627600613411) (lf 56627600613411)) (lf 855787295642878112) (lf 9150562459341049888920)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 15436144742) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 69825364418591)) (node (node (lf 18143619751945) (lf 3260715) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363464596172608782356) (lf 136350717116456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738501) (lf 55531981545509)) (node (node (lf 4228112411) (lf 3539291) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051498) (lf 139653010145376) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1744981) (lf 62129856897071))) (node (node (node (lf 7379382255801213173892) (lf 210015244632158) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 121510733373595)) (node (node (lf 12013756563) (lf 3260687) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 12483436602) (lf 12819243183) (lf 12819243183)) (lf 1477224663142137864) (lf 140202699579551)) (node (node (lf 7969714099905612644488) (lf 3178813) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819308723) (lf 117660227125306) (lf 12819308723) (lf 12819308723)) (lf 14966989007) (lf 131407143526599)) (node (node (lf 53328528793625) (lf 3309923) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 990910679573217476) (lf 132507192058031))) (node (node (node (lf 1679493) (lf 17249067249) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 15704563818) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 12839366271999003951132)) (node (node (lf 99516071190675) (lf 3424537) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 15704662122) (lf 11879702701) (lf 11879702701)) (lf 58829979623499) (lf 1585320401457250336)) (node (node (lf 120409073901723) (lf 3260743) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279021593) (lf 131954818023496) (lf 66524279021593) (lf 66524279021593)) (lf 101553901283135817486237712) (lf 132506789159081)) (node (node (lf 6644097059) (lf 3244397) (lf 6644097059) (lf 6644097059)) (lf 12685058221) (lf 122610110881991) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 1859795) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 3449251) (lf 55528894341157) (lf 55528894341157)) (lf 17114325151) (lf 136904298930389)) (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 13422878792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 53332690034719)) (node (node (lf 118208171548823) (lf 3227943) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466531) (lf 139648178307096) (lf 1466531) (lf 1466531)) (lf 630859) (lf 6913024035)) (node (node (lf 10805813397) (lf 3473749) (lf 10805813397) (lf 10805813397)) (node (lf 16711622809) (lf 123159932829786) (lf 16711622809) (lf 16711622809)) (lf 6107586627) (lf 7584178221))) (node (node (node (lf 581639) (lf 136904768684216) (lf 581639) (lf 581639)) (node (lf 10847144904496058220550) (lf 1106053) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1153025970560958624) (lf 51133398212635)) (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 16107233392) (lf 1433647) (lf 1433647)) (lf 7896134315035445444742) (lf 123710025195679)) (node (node (lf 10330428896601853558792) (lf 3277107) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447603) (lf 116560312827956) (lf 103916265447603) (lf 103916265447603)) (lf 5436465223) (lf 61029808365639)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559987) (lf 16643981412) (lf 105016045559987) (lf 105016045559987)) (lf 51132995510293) (lf 61030076833871))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 10920724719606218145828) (lf 14228168788) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624729795) (lf 990912328639266970)) (node (node (lf 29138736029715) (lf 3391763) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 14228267092) (lf 16040452267) (lf 16040452267)) (lf 128106595147913) (lf 9371954918371161129118)) (node (node (lf 7969822190145161560200) (lf 3309887) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12013854871) (lf 126456320278586) (lf 12013854871) (lf 12013854871)) (lf 16040714443) (lf 1071984270166999206)) (node (node (lf 10625756950164884619280) (lf 3457381) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1423171020843745308) (lf 990909030104334484) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 141304358969569) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 16644087928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681079912863791333380) (lf 14832853205)) (node (node (lf 99516339658901) (lf 3162395) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686313) (lf 16644186232) (lf 11879686313) (lf 11879686313)) (lf 12175328513094859710530) (lf 123710025113761)) (node (node (lf 1286173) (lf 3424585) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 119860995244116) (lf 12416622745) (lf 12416622745)) (lf 132505178595529) (lf 1080992019110232232)) (node (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 999917878962176198) (lf 7583965233))))))
set_option maxRecDepth 524288 in
private def p2172509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28bc5164cab8e2632aa657c745195b319c50c4cab805a00ac39d8c41105d32a624e8744993f1c4c39d4c87930232165038a2098e32164636cc8514592f6e51d802513230c8418f80228a03285c48f43b391160eb61c3883a86670eb41198133036a043c0308a410056009c0008a39076629f41998267124e24a445d88b1145a250c4c88a5502d20c74280890106da14ec45083fb0832234c5408091059e21624c8cc790f6b3294528474186120ce2199c233193e0b0463c8a5100c229040008a390e82024446988a1120205a41848c9b06660edc3a1c8bb129d1d0629d87408a030c74280836c8e83290c51d838706d6103420580a4876704cc0158027076631c2280ca431476105c20a80a487670b041d98133036a043c0308a410006000451c85010122234446988d5113a2284452890b1202247c418816b0482286445d89a5141628b42cc823300c229040ee86990bd61d0c3a088571502103c1b686ab860e2072280c1b50d56321416081b500ca018c0308a41000a00044c889a513ca31f40b588ff1202241444e88a11152242c49c88eb123a26340ee82f118da1ed42808bda8d570b040308003000228e4120891d11422404418816b1432166435588bb134a26bc51685eb0a9a151442b8643190e2a02653c7690fa61d8a643c663189d0ece1d68233026606d408780610056009c0008a39022e23a447588ed11de227445088a51152240446a892112ee05a40b583b314fa31e45288ca5128622c44948c8704cd32961848ca3805600a419c4ca1870e20f2643c23318f229441848a4114720b040488c9b066622ec6438c9f87f60e1c1b54c9b85d207541eb838711161102643c2e903aa253c51683b707ae0e1c64d84408aa312d464543b394c22904015802714720ecc11c80910aa231c6133863f990e24b22a8c939121620c450c8a1d144222ec45988b51322272c4c08c7114b2018c0308a4103ba0bc434d87b50ada1bbc31f86650aa2297424a8c8a87672984119802d0056009c0028003147229c412083b3011e0b0452c84a904ce32762698c99125d326e4408895150229e43dc8858993322dc4c143b3805a00ac01483b3096a286c64588b114ba266c4ed85c7102e1cec5364c8f8d12211a63dc4a30bd6153c3a24c6f9352287c5194c6b8726225441d4937896a1d823dfc8d5076b285c4ba43b398de31ea1d6c1b5058e31ac1d683b5076608cc099810f00c601845208003000228e449b816b0f7e29842cc8c8f066622ec4d28a0b18fa024446988a1126a0a2464bc71b1039324e52c849f09a531f62cc86ab094617aa199c02b0052250450c833318fa2942648c37b18e5323e2cc82c7046629040158029000628e45388241123e229446a80910a761aac6478a7d18f229441998941128622ec45889a5141625f464b876d0bd612543b087111039323e5218a3b19022944418831514320db445d8a2d10b6323a3dfc2c70466043c0318a41005600a400180011472178c08b88eb11da23bc45088a5115224d446a892105120244120853b0e361efc6488a7d18f2294419989411286252445d88b1116e27944be89a11926325e6388a589927185c6498c95892a1d12649c02d0052322c3018a5d0b1e171a648ca43147632045288831062a28641b688bb145a2164647ca81083e10740524c8d8b26171a645c5a30c16180a644c981190f22d4510882e990b22ec641ca19105d32060158029066631fe4178c3f987e250a2e1c02d00521a5c374864118b6170c52e4c71805a009c6384c7387e2110249bc2c7046604cc08780631482000c51c8901120a228445488d311d6247449b8091051231cc5288c6d13ca22ec50c8c7d98f231ee4188a7c98f30c541c0836898ef21ec63ac3f1109131ce099802b00520ccc4a088bb13ca31b2638c4d30a7e135a637c4b50eda185c3b0881f0c0531b600180011472045c12084a30e361efc3a24c6b80c60184001800102d20a1c48289fd126d31a64a08c67945e2792632c53700fd318e23c873a98c314c43cb4c5f8b26207262ec531108d316e2d1860d0c0131562b18c5498b31fa42b180a498af09143b7876098ab0b940524c538e56008a628c7150f19313e43d8846989b28bc4934c4b86da0d941c6812898930a2c1e84c478b8212542358468988b1f64621c87710d531064ed8c3f9456286a61ecb1301da2d1261dca0713d530e660a8660986f03742e24c358b522092615c8c5185530ce20383ce986322d44ef4c2f88f21702616c5ef0b8a307660e89a498571e9c0354c29863a0f3a613c7271049309645080e71847227c0074c2181ce171260fc5c1183b22ec4cc4c1b917630664d285ea982f1d1c119836c97f3003c10f8bf8982b16cc2d8802298271a0c03f4c1186460c940114c0f90ea21ba606c7e50fc60292605c8d3181301ac463c8a1118d301e3d78746980b1e6c5d84c03913a039c600c89b001d2ffe39685110f2d2ff6396872f00452fee0078bf980d6226c51388c497ef289c44d4bf591a2289c4c94bf3862e0f841e74bdd90422f725f8c4b50bfd2fbe23c8b6e97db142c2344beb801e024444f8a2911a52fa6469809097cf282c5178a1897cb117422c879097c716b42d7802297c309143b04bdf8242180a5eec24b0ec12f6e25186a10ada15425ecc17b002201fa5ebc031019a06640bd809300fd) (q (ReplayFast.packedGroup 6 0x34b635d86009a5716243bb88149a5325f4693ca2b13b5349641681431a47288c690c9d111f5347e3b988389a2f115c2eb4d0d8912175a66ac8b3143923fe51388fe97b7216c2a78858874b02440b588d3026728a44804003836a043c099800317b607546868a69074a0fec2078403150229543518cd51a2e29f268cc02d0056009c684883d14ba188c1318a59149a134c24f8cfb14e1345e01580291a2e294418483391a32250268bc387111620ec01283f1062a31e41a6844103fa09ac15b822c99ab1a8c69043a5874a29f41c3836706d60c7c5218a3b111610ec21f883b07e60b5413683050ece09521d2ca6902c20e9468a8a5119aa0c1c1848a5507ce0f3a1d2c061148200ac0148001147221ec447882d150229e450c8a1b0d4622ec4588a2d1286216c42b82d10f7202444698ce9114229444808339067a0e940b44d0d83aa018452080010dca0774485889d11fe05a40b58d17081e2a043568d2314fa225c01580291a3e29441848d0d0671348e2078a8107f634864168cb310b5347e448802507e20c541bd8441069a0da415b81fd04d208b268bc02b0052345c53e8387112e33fc21d8a5107ae343419e4d1d8bd6153442b4d1b8f72215a68cc8bb145a216a68bc02b0052224468a8a510612334a68ac3f106f610ea689c303087d344612e8a4c9a1f0c741b34d0d8056009c4a18949116222dc49489a11a12297430f883d0716342e1318a4c9a1300b40148d009a0f0f5c4244d0589a6293424f824b14e1340e44688469a0316442e34cff862a0e041b34cfd916a24b267ac6cb0a1e1982614c3e7185132061f38848989b21ec4244bdb989a0fec5308133036a043c030802d005600a40138001147233d408b838719d223ac1b38a5111420c1c4118bdb067224044a1894902d622c445b897d1342323452e860d0c0612542568c8099f71dbc67cc39d107533de4a088bb145a215a67acc4d07f604cc0da810f00c200ac0148001147229f408b8ce911d62944450890102d20ec46694cef8d2e215a676c7d310d9338e348884699b31fe426b4c4d94c2336453e8003026606d40878061000228e408b88e911d623b444e88a1114a242c49c890111aa05a4626816a98b733b46714c4d80c229040158029004e316c5268c4d14e2077411f8a810d3a33bc11f8a81148628ec520802b004e009451c8c7919d2094c128840d17c6029429d84bd0122180c3068a5d191a26644cd88bb116228b44948861058a097211fc3871102103c1b3836b1046094c11f4c4d949a04ac0318a41005600a4013873d19c62a046268a690d3a33cc5288309067225044a188bb116228b4494886104ba1ecc3e382f099e70e1c51d8025062a31e467482e104aa00740fe834d06a20fbc213810919e3183441e4c4d805600a40138613189a33be52883090672250c458892904c531360158027070220f46778263189a28b2671c1d514760e1c440840f06ce0dac21f831f05aa095262dc38b18b629c4125876f06d22f6c25d8bdc98b70184520802b005228e46768a8103ba1a7462d8a5106120ce44a088bb145a21843e28ce298b7290c51d8a41004a28e463c8ce9048e090c2068be3014a14ec04887c710c228b445d8999191a297462d860d0ac2180a646c02d00523232677c89310b21ecc53c4ced87160754440840f06d610fc136883a99cb168c3014cd9800604cc0da810f00c2000451c811711d623b445088a5120223540b48ce519b229c2675c69d10b5336666c8ce699d30c541bd836699b3092c6688a51061200ac014824b19b133966728ce799c22932672cce5060e0c24528837d06ce103c2e18a8099cb0e0c2e18a81081e0d9c18a8cd514a1338601580270c7f18fc1314c85990a24b248ec6cf0c0d170e5208a39105a286445d8a2d10b621642a78ce286670c0c220423f948628ec11f86d50dae029211fca431476181c25e875b014a104c4384003826606d408783330b862934119802b005208fc53e838b18f20da41b58a51060e0c741fd8a55123a0cf44a188b112fa33840018a7099c32f6c01680270ede2f7424a84af1903134c52c491d87ae0d8e445884880070184520802b0052000c0008a39067a250445d894f134a0edc163823d123a247c45088a5120223540b58c7d012108fe11f8a4d04660184001800114720fec166823d123a2284480816907620ea46408a51062a0df41b1423f949a08cc0308003000228e46708ce5047e24744508cd112022944184816899cb338440d882f143222ec51689e5134a206463d830700c229040008a3919a20db4528830914aa05a420c89011502228442c88d319c71f1c0484cd999a233624a5c8b91295338666a8cd114a1337e36b87db0149337666b899a99b722ec516885899b3334c5284cd79162248650d882c91530fcc03f45c394c20ccc5268233026606d408780611482000c0008a39022e23a447588ef113a2284454890b120224840b4816b047a0b346688a510612335453e838b194a0dac4a08949117622dc51689a103ba103c2e1885b15013356015802919a720bc50d8a2b12860ce2668c31506fa0da2667c5c7199b22dc4d04ccb93b61cea664c88b1079331e2e38cc593be281c4cf4cc38b8e330619c8cbf934232f64e88948997725f465cca2b133532de19c873b196b30c44a34c718f6631c2659ca191963) (ReplayFast.packedGroup 6 0x60018a7d021e294418a837b06d200041bb8a4d037b092c5388c39105100060018a7d021e29445308ce9081e2a041fd8061148200a40138001147220b450c8a1b1442288c45d88b1116a22dc516899b130223ec42d8143037a1bac08b81dd138b23a4513890a8a83150469c45c3862a170c1fd836d06ce08cc1be8ce686670e3c199498385f210da46dc31707c20d32375c02d0052009c34b86eb0dd21a742e58a6514ba16ac30086070c1612546a648af938a08fe04888af11b5000e11f800306de222c4c18a5106e22934649c02d005620ec6b18cfb12fa29c453688b10e26332a4c1c10f047e000c1b7888b1ad222ec41e8a2d130629a43148a590c3e297467f840f15020fec01680271a12266c458897d1a51260e67f840f1502249e1fd8d5a91f315d437b474193ca28bc4bd4003804e00a4087823f0006222c1c38d0f14aa1d040a188f9124e29424a7c5911985249e1c38d0f14aa0c240158029004e0ce44a08943129222ec45888b7129e24a44be89a11a32359c1198a4d06d6099c1fd8c9b077123e611f810f111632841c3883b004e04ac0158ce918f20c546b283fb081e102c11988bb150227946b78a4d04c624bc45b8983192629c43b6892714b11d06015802911ea23e445888b5128624b44c08d050e8134b62cc86990c89249e0168027124e24bc45d88b7145a260c694c85b0bd2134a679c8210f2524c62d58d2c847f2984087823f1116357c30b8a590c2629a41b7802d004e20ec4988a5106e2293467d87751a5229c2498c36f1076357c30b8a590c1a29743098a69025600b401480271262172c4cd88b112fa135c2ba8a790eea1d9c67949318cc624c2694ca7914da15d46b68d2909ad357e1b7883c8f6b266c51589c8847f2984001810f111635cc3068a5d047e0fec6af89a1116e25241c38d0f19fe1ed452a4d5f805a00a42e58c5b8cc6211a268c81b0b8d08fe3068a5d09a22a046af823f18b513463098a690c1a297430b8a59005a00a40138d5f1aee172c4cc899b117622c4516897d10b61a5c375869d09a2299424a85ab0c0d35de01580290cc6212c1eb83f107ce294452a833d061235d64a283b91166254a6afc02d0052009c0a188f51162266c2e5866310960f5c1f88d5e9ae7222c65047598eb220926b8c7c510ad352e2ba84d69a4b0fa4427493187e2212a45cc8b9126130e650d88b113b624ae6b68a6c84c3287c4954005998e318a001c003021e00141308a7d18720fec6a58d249adb00b40158c9e98730584692837706ea29345288a43147633a4668840b081e1034121824b150202945388a3b004a20a450c88bb145a216442d87bd0d2e1ab453a8a650a1e30e21d5c40f19d109860018005021e09841fd8cff14a20e1c687836b14aa222c1d4883b19be0dc46b48a4d117627946b64261800a000c08783ab06de09845408881081e35a467f836b117629444f28371107635b45264261821e000c00283ab06de04ac4458d6911762794516826114a20dc45268d6f907633ec3bc877514e2296453c8a6d093e35263d98c9d8e261d12130c1b5021e0c5463c8cff1a6a08cc205883b1ada29346b78a710eda29640da802d0056009c42d8d490bd232741304d6f949a08cc01580271926260c45b892f1a9209826b6c23304961de45388a5914da127c6b5c7130e9135a61b7812b12f635945288371149a359e6b1883a9acb25ec493802d0056009c18a8c7919fe34d4119840b1076358c5268261192629c43b6876714b229e43ff84d6992728ec0168027004a1cf412a801d03fa0d341a883ef0212188c6494d63805a009c67d8779192629c26b0cd0914b9357638987b30e8d0eae0138029028623e445a892d130223cc45d8a2d1aba34145288cdf11ea22c44a1802b070e343c52a83ab0671343e2018d0e9a6f092c3af4d05805a00ac0138c79070208cc41d8d3704c6341452c4d5f99be29426aec897110229a45408d5b8d46216a6a4c0611482000451c885b10b21ad435682c50749001600181b5021e000451c811711da229446a80051a92290c51d8a41147234941bb8375149a2944668824b048e33a4538840f081a2a04052853b01221f1c6acc8591aaf28b46aac8bb1aa728644144d518daa353e3f3886a9a9b134452c4d4987f635246a5c36f06ea0d9c18a8a509a93000c6924d47896a1d72692c029004e34926a2c24b19a11d063a08a50800b01840da80011472045c47588a1120205ac0b48a610006043c016802714fa00141fd83a919fe294466f836f06e22934445883b107a1de43ba86130c1a296453c8a6914ba15d46468cbb09ad34fe42b8cb1138d337e0158029004e050c19e8d3111e901964368cdf10dd001653e8061036a000451c811711d62284480816b02d223b445288d513122984001810f005a00ac0148d3f06de222c41e86130c1a29a452e86650b26172c4cc899b134222ec45888b7135e28b44e48949000a2a042078cff06ce0dac528830706e20cec41d8a4d07ae09b421c400580ca29040028a390d3a190c378853d012213fc3e188609a870b840524d419166272a69fc02d0052009c0a188f51162250c4cd8ca514a2222c69a86130c1a29a452e86650b9534f647d8d33916e34ca69dc6a70dee34e62a188569a6f00ac01387791a1534d61c9883c9a67288c4164d319456250a697c57514f1))) (q (ReplayFast.packedGroup 6 0x1d126bcc6a310ad09e66bc8aff04f20e741c98acf043a2b4a13ccaf71af22bfc13c883b0f36225457d427995ee084438a82791162279c6bc8aff1bfa2b3c10e8ad3016a02cc4198c729a9711e46a54dfd816a02c413a827f04661dd43b78afb180e2bca6f5c3811bd535e613c88b11af137ee24f87489bef02d4058824b04e937ce1f38ad69be31ef43a3489b86de20b213cc279159e087456983f104f22b3c10e8ad30422226c6fb4ded88de125c269489b9be2226a6f5c3150699226e6f78279159e08745698a0d04222bdc38a8adf0b221aac44d8de987e20d3244dcaf7133609e4567821b042a08745698def15be16441bf8acb1136379e3d08ded0b8a11cc6f3489b95ee266c13c8acf0436085410e8ad31bd637bc50687a111362bac331879b1a062bea44dcadf0b22178c10886e50c6a226c39c85c091371c542c886ab150e290c053867100d6231444e889b06fe37a41a6847307d2003c56b8311103937be13c8acf043a2b8c6f98dee9bf3198c4274df7862a0d4a6f9c37b15a537be13c8acf042a086c4cd8af7150e290c0538def15961864307861515b62b7c57584790f4237cc06e85cb0b8e19c46fac5950b2e2fea6f9c0b3016204840aa4def84f22b3c10e8ad3042237bc1f883551be3174c4274def82560874569821107e201b4523834d06aa0c6c0844ded8b9617043d08dec9bd709e4567821d15a6085410d8a0d1336084457b8739106a37ac571861b0c1a2b2c56f87a10f362bec6f286630b9617046f6c5951bcd37ae57b8de915be2bdc38a879b15f6379433f85d315ce0d442cc86aa9bd31c542c886ab0b8e03741a8483595ee20d441b8c229bcf2a1c52180a701c203ac5fd4de5910e211a6f1c875108d376633f88469847373c6e549178c2e183456d847915bd09e648b8af304222bdc05a80b11bb2092c13c4c0b8f5a203a44fca29113d228645084731845247e6058090922f2bdc6e5821115ee1c5448b8de3106a2bfc4148a19117627945168de515a6085c43b8b030f7a095c54380b50162029c3a38745046609e43bb8adb093a215c42c82cd037e229604888d5114a247c11e44fd8f1a147c27e4de595ee0df46f1c715016a02c413a827f046620cc57f8829143222ec4f287470f7a21dc58149178e7a084457b8715016e02d40588097012a1e8c3d08739102220543d687f50eea1ddc57f8849108e245c13a82330e8e37866aa89e49baf02d40598db0922f0f5c57f8adb1336095c50689430e2a0dbc137882f143222ec4f287470e8a07bc24f849915c6375c33f860f15ce2b2c48b881d1bc20df45694de1860e0c2456b841906da17e44374917950e290c053881b0b42003c44d889d118a245c03582211bbf03a419b4dd795b6127c57184950cc62b7c6eb85c10b1e164c3038ae7029e19ec31d4d0181da34026eecaef1bb7372c57b4dd98ed6372a6ebc479093e2b8c36686c315ce2bac2c986650b81375634b865a9ba723140354dd18fea20426e7c0b7016a20526e6c7150f362bec3e9874515e5372e3cd8afa9b93203c57d4dc78c2e18bc5718acb1b8b16446e1c0ed0b8937063b88377159d36fe1ba882c9b7b17ac2e384951b7711ac2764c01913a30026dcc81115f536de24f85ea9b6b20a40768db3944633342e24db1881e10fa6d7c0ed066d36b62768ada99eb16ac67a4dab81221f2446c89c313fd36a641284651b2e194c4234987944e261a6d3c4590a5e12426d2c5a50cb5368e4478ce39092338c4544da18706367e125827c91530fd44544d9d87060d926cccd991b371a344234d99908e212434788a89b2f31742894d958a6e12426c9c0b3016e2b8c57586130e19364602180470c0e2a9a6c7c0b710293636423884907e6304a6c5c3710096050a6c4c5ab0cc2196430380d30d0a05ea6c3c1c3039e10f2609c68518253616207886e9b070e6c0f4815c9b030fc41a74ce799ce250a6bfc31506d133963078ce49afb0c0c21c4d7b988220a26bcca1b105135de12183689adf208c1b34d6999aa20a26b3ca07130135663d68d589acb0c541a84d63944220a26b0c25106d1357e34c86f28eb31d643034d4d9972286a69cc8b713c134be1c6883c87330e6441e4d29873220ea68cc7270eb9344665c85ca9a1708cc1b44d0586de20ea670c40f06cd1bae53e8d05000229246708a61071a00b4013883b107a18bc3168d0b14b229a44cd899f116222d44be89df0dd6135a685c6271ac133860008a490c36338441e4d05911629f2673ca2b12511bae3758d2e99c300041c68a4899af1a8c6ad8a3998de17aa4aeca1f135124b651789a49257186c66446eb8ece06f64958a70800707540ae4001821e000c53e800106ee0dd45268a51037a33422e1c0910802235c4fe895c80c308cc3a540018002000c53e8113021e0184540882d081e33a4528802b0052009c50d8a21116222d44a1892d06720c1c1b3836d070608cc6854061805600a4013882d1436288c45888b7128623ec0a180610dd62942030c82d144222d44968a19117628b40308a410056009c51c831519d20dec1fd836910b621646ad82330d6a0774485889d11a2170c0488a71058a092c6884ccb87ee2122661c49f0e89326e33d884c987319fc4274001821e000c53e800106ea335c015802912861bae652833914aa0c1c687840307060db4526823319c1) (q (ReplayFast.packedGroup 6 0x2bbc60e8adb1c6a21ec71d80b50166209c31a814f1c321df41cd8341887e21a42048e1c829f2bbc43d80b301620d040a78c23870a0552398c01d003e1cc23a6c87b104a309c6298aef0682036c611874d1c7f103c4364e37934e28ac5064c2395de21ec56f8ae310920fc45698c230c6a053e0a78dd69847308c41d8c2d81da30b260ec591093e11e42f58c1d0b8138d605b80b11c6a118c22e84ec9c6b02dc0588097151601c452384c5092213b2629ca8b148e1ca462946e38df61b8a719c15d15951b8e71a8adf15c638cc57f86e30cc638dc56588291c7b02d40598a1b1162266c70780ed19222b4a71dce3515be2b8c7198aff0dc6198c04b80930dc238dc5658e39105a286c458899b1c1e03b41d58ad29c7302d4059836f1b6138de05980b102ba055c1b780dd19ba383a71ac09701261bf443d86e09a83350450e4e33812e024c65086fd10ea1b8245bc339129222dc4d08e0e9c5b087419e4e2b892a02dc058849f15b613ac577846b1bcf087464f4dc188d612542754c5f9a6a2b4a616c38d15951b8e56f86970cc6025c0498c2d0dc21b8c57f889b90ea3282371cae3021e164405980b10dc617bc06e89a51b8222ec5698a1901da226c5654c2d821e2b7c57185910d2e198c05980b10dfa317c5698c2d15fe17bc37189a501ba03b445d8acb1432226e44d815e985b2b7c33186970dfa317c569810f15c616446f38acb01da30b26f3c0b3016201b45238119071a042c0af4c5f98be370469a8afe9b83043c57185910bde269445d8999143217042358de7003e04645658dc11c532b6c70fc47915dd370605b80b1012e2a2c27984eb098a37044174de7816602c40498a8b1c5204a262fc10f15c60374371c5911859035604b809300e201b432686e30d2a21e406a8848868b24b450c40d58c9a38b4038806d0d2a1bec04980970dc621e470f8ae71046207c56f8ae30d2e198c2078345159603541b380971b5238ac4d288bb1332317c6e28ad298bf164404a806f07d22b5c14d879715ee269c4588a0d134a22ec4cc8aef0e2a317c18787a31bcd38ae43680971b520f5c04a8a8b00de38ac56983e905361e5c57b836d06fa09543e98e3195f638be3cd8aee9c5716440768e0f197e38aa716c09300da03640be4e2b816e02c404a8a8b00de0dbc19b83090bd62b5c24a836d07aa0a743ee8af304aa127c1378e2789e22b6a06ac09315160354094434595be2b8c2c880b301620d14713815702be043c1b7838d15fe34ce2f78d3313590d1657180b301620d14714c37f02bd0d162c880b30162037470783451332388e0ae88bb021e388a713c06d148e03440854e23934a17ba70fc021003a1934038806d0d2a1b0c2da4e1d908e025c04a806f1c3a0a6c105820d1b521e4270ec09700e21e543c9864f08ce144a70cc0b7016a1f344084dd1821e33fa6e5caf704061e6c70e483587ae0cd2101caf71ba220cc13c8af70e2a080c3cd884715f61dcc56d8c6315be20d42e68e230b322b9a101c9d91176080c3b98d8f15b5080e4ef88b5133e20cc423866304062bac314861f15b62b7c23c8dbd8b221702101c833108e198c57d89db11622724372820315be188c33f8adb15ce15d4355c6990ddd080e33189df116a267c4ec88bb141620dc419834115ee1c5404b809500e201bc0368a470b6e16442e0869508f22b6c3b687791b8e1fbc569886b0d560d44326822d04062092611caf71c32308c3b98dca984736f443a8c2315ed36f670c862915d6188c56f8af716061a8c6de8e1f15f638963d888569c3f386c57b4dbd8b2202dc0588a2d146622ec4598999135236f270ccaf71c3237463cd8dd115f5386656d8e1f0b322b9c2c78af704f2386456f8dcb1c47189c5658adb06822bdc43e8715016e02d440a88110eea1d9c3d68acf15e6012c24f874513ca22ec4bd84d308d619fc2ef4e1f95ee09e470c8adf1b9620d641a8dd195ee02dc05a8097012a386c4198dcd8ece374241ac61f15d620d457b80b7016a21f441d876715e6127c40887ad1bca373433f89eb15ce22d434c89ab0bd5363e43e89e51b1d387657d8e1b910e308a70cc7151c390d0613c8af70e2a03741a08acb1c322b7c70d861b0c5e387a710c8b513be318a70dcaf704f20d045658e1915be037438a8e1b15d618543158e1f95c62b6c70ec59108f2001270dcaff15ee09e41a08acb1c322b7c38a8e1b15c6186456d8d7b9af6318a70dc6e515fe2bdc1a08acb1c32178c31884c715ee0d045658e1901ba2b7c2c88a871486029c4148a19143622ec45889a5145a266c70785c70f42198c33884730f461e6c0358afb118a379444e8b0312e21a8c42b85eb0f821ef42534e19816e02d4313860f0c42174c57f8ae315d620a450c88bb145a1e6c57d8de516061a8c42b8e178f5a385644788109c270f5c4274e11872e20ea707c5910b89363e57b8715016e02d46c788110ece1eb46618af29c1b02d4058836f1b3d2f9e40e8be7105d382e12887649c1309443b04e0580e201b47024e07998a172a702c5d30d290d0657b879b15f6223c1a04e038a2a19821a0c3411091380643b884886830fc41a04de590ee211a1a0c34115fe0f5c06e827915a60dd463f833c868304ac57b80b7016a01b4523879b15f6221c40a8de50ece174c08681090682007400f80d11bff1cc44124dfd8f7a) (ReplayFast.packedGroup 6 0x80c5774e8d8f5a1f4c7348af31d17127c744c5eb13563a1e50389eb0e89385e70b8e4b9cfe2c0a70bcaeb0cc6392c3058adb0d3a35a405b80b50cc6272c5198c2d10ae385c57d4e4b95d6209c5658ae30c72131c7428a1f139628cc7254e85943a20a2725cd5b0d3a215c1688599150e029c37986ef03ae150404888d311a228a451389891326392c50d8a19145628bc4d889a50c8617ac28c844d0aee3a0e71284fe9b73043c73f8b031b7206b634e8a87014e198c095860f15c616642f789a7134a26b45158a2f13a226c44e38a370c8a1bcc3778d5b10ae06040d6854105a2399e04888d713fa24440ed4db99cfe2c0c34e810f159636e457185990bde26944d68a2f13a2286451b8e4b15fe02d40598d5b07f6222c7364e4b816a02cc6ad8dbf07f62b4c1f8837b086d36e658185cd0cc6182c3068adb15fe36e442280b50166223c57d8c2d1396273c50f89d1143a28dc418885b06de0fec21b4db996062bfc56586631b72392c05b80b50cc636fc7238a1d15f6287c5198e669d030c544124db9960602dc05a8095148e2a2c04b812518a62ff45798af70fea1ef442b8a2d145e271c6168db89cff035473d4e7d93961be2706c3771c1a2b3a73dc87b1b0939e64e889ce97e3168c5f84e7789d62b6a73ac20b10490f2e41185110cc20f2c5ff4e73892a043c2f94e7190421e42737c881016a02cc2078e6d870e10fa735c92d138d39a63e987cd15e61c6c57b46fd8ed22bcc3898aee81ab1bf406a8097012619fc34486da97ef003c5fb890a9ccf215c732c7ad1021398e3f987909cc30f5c21b48bb8f66231237ec6fd1175397e5fe8aef1cbb1e6c57b4e57816602c4090838d02b922ee06a8097012619fc34486de8dfb1bf41a048b38046314c18f88248dfb035433186970d862bac37e8afb1cae2bfc7238adb0b460dbc45983831176322c092835b104a314c3be48bb896a1df2459c6c315d61bf457d866301aa395c57f8697016e02c430584f1092a12d45778af310561c4c50c8a1d117622cc4f289cb0e8a396e3fc86ee9cb321d469a4e5790ea37063068ca090d303744344da99a0e0cd245ac12119c921a623585dc8e631cc441246fd90ee02dc05a881110ee386457b80d5016e02d405987ad10d21f4c21f843d15e60dbc1eb83e707e21c6c40a8ad715a60c241c3838315de2bcc05b80b1159e1e0410e860b066a25044a388bb116a27944ef87451b821cea06ac07100da035437e86c30d9a1a5237ecadf0d2e2c0c37e8aeb1b522bec44e8dcd016e02d444788110f5a1f2c5798857145a22ec4ec8a1910522bfc3b9877510922b6c5678aef07e211e43898ad3043a1cea70dc61b0731373605b80b51ca61eb440a888715fe23166ab8856913b227457b48b18ece205244ecb030cc62a1c52180a71b9a215c42d87ad05a21f043de8af31c362bfc4148a1b143a22c4459899b13b6272c37981b10122234444e88c51ca61da45778adb0e2a1e8423c8c630b960ab40c4806a9ca702dc05a880e9c3702dc05a88870ece204a6e6ca2d117628644148aff110e2bbc3c280b7016a025c04a8dcd1c35392e3a688249b532c0c06a86fd15d601c403686950b56193c33186971c962b6c6d48aff1052286445d8a2d1c4a2bdc5818697012a01bc7298727104a0c7418f829b0f3239563d688569ca72c0c34b8af31c5f1ecc42b4da996061fdc34b80b70162025c04a8071148e185c6d48af30fe61ecc7178af715de1c4c727849109d612543a28e5193d222cc51988569c9f025403780210e5a1e644128e4d863a0a6a725cc2d138e22ec5168e4b1c4a2bda725c8570f5a1ecc3c8872715e5392618f829a8f7f1efc0484e47985a38d66a088289b5302dc05884b50eda185c2784c5f8c2e20fa623c0ed067130b62ba86ee8dfb2c0c06a8adf0d2e198c37d86fd0d762b9c2c98c4715fe20f441c8c5f1a6a2b4c616838b159d30b65798aef0e2608746d48afb0ee62b6c23c8c6313be22d44cf8c2d0b9136a612b8af315de1c4c3fb877f0f6602dc058838d159603b442b8a2d146622ec459899913d217246e08744996b28cc648ca1f13d1317e41c80971516291c3b38afb15de1e6c57b872719220c1c4128da917c61e5c14c8ad70612317a648c593107a20e43b68adb0ede2b3c577884907ae0dbc6488c5f043a0cd465a8c62992320f41b7873510920f5c69a8ad3066a250445d8e34988f035435d8ae715be164c37d8c9115a6198c6238e451c822b2a722c0b30162390e090838502b939060768e3b9b6620ba623c0b301620dbc1ba8c469c6b26bc5058a2d0c86207442b84f50e221e2c3d6879115ed3876393879099231bf41e34c4795961b8e090815c878f02d40598c9081ab025c04980d50dc61b820a7c1890de5035604980970dc61b6c3278adf15c638ec06a8697029e0f1c18f8aff10421a5c3318a8b148e0c840118c47105a375e1b78340988f164450c8a1b117622c44d2899b188e17aa1e3cadf070e0c7c43a883b10422b8c3318a8b148e2bbc10183c70fba2bcc60e8adb09ba138c234832100450f1e410809500de21b43cc83c705351d3618a8ad2829f03544128093012e1b8c36d86511c761d340a7434190f6375a0a7caf310f62b7c57186e31c761a5c33180b501662bbc60e8adb1c6a053c57f8203106e0d020a7c6630d2e2b7c57186e315e6)))) (q (q (ReplayFast.packedGroup 6 0x23de50f88f692ff3a9c4bf899093b73a1c51a497f88be198246ac81b0b8922ce50f897e913b182c5f8478d90061e423abc8250f221e4c2888e8e878f06b42d580d5012a01bc5238a8b012e01c425d8757104a30441d386610a2a1f2c724879286b706b4571835b15f616ac06a83c70c0e18043c684bb132220943abc74f0eae394a3c6c1ad06b62bec2d580d51516025c44e8dcf09ba1304231878c913b0d6c37ec88f15f50f1e571835b15f604940908acb0dfa125444e888f15e606b433f8adf0cc639941e3882d1442281c4f58745102e337244ec1ad0b5622ca37ecae3024204940d6867f0cf60d6c57d88270b5603542ff863b0dfa314c3b4876106be209237ecae3024a2bcc46a8121104e06b433d867f0b5603542ff863b15be0d6c57d86630dfa227246ac1ad1c062c0c2d580d50126291c54587bd1cbe2bda37ec0b70162205c37e8dbb13c922760d68ae30b56380c581867f15be19ec57581211052287450f8a331442281c4f58a1b1456276c579882701aa17fc31d84c706b62bec54380a70e8a1d1c734889d0d521a9c42c82cd15de02446f788d50e76285c2228975094939a60d685ab01aa04940498a471516397e5fe8ea49c070d6c57d81ad0b560354049809700e221dc70c8e9d10de21ac57987ad1cd220a45108a0713d61d1424a860708320d746c4882508ce14523acc01f01a6380a1adc1ad0cfe0d6a1d3c09300da1d321adc1ad0b5603541ad88291442281c4f58759074e397c2d5878d88be19847538824874f03540d685ab15be0d6c5798829143628ac5108a0713d61d644f889430fee025404980970c0e04845658ea915ee1fbc38d87af104a0c1c18e835d062a2b5c6c4887315a613d4581837501da1e3463883a7066d3aa62d58093148e2a2c7524e5f932220923acca4715161d6430381251cbd1d663888af3092a1d143d98cae86b706b42d580d5012e01c41ad81210c0e12ec4c88759104a198439385149323291c54589908eb304842d58ea70eb20e141b44ea7812601b418e874d864205ea1adc1ad0cf61d3441385ab01aa02d4059863b096a181c0928c531d4e2114412835d06b610da753c0d5035a16ac3a688270cf618ec25a8607024a314c3fb8093148e2a2c74a8ea5904a3a862d58607024a0c7418f8d890a22008a74ac095012e20941af835d0eca21bc3f84e8d8fba21aa73fc31d1049392e3d687929167291c54584bb1165387e23c85ca93030e6c21b474d835a16ac06a86011cfe2c0c33180d5035a16ac33d8aeb0cfe2b7c4148a21140e27ac4c08a1b1456266c09081250bfe2b2c24a8e4b0e9a2bcc25a8adb0aea387c267474d8f661d1440b85c5104a03b43a64e4b8e22314c7468af2835b035405b80b300da01c40d68e4b0d2a22443864e4b81aa06b43318ae70d122bac74a8aff1c962bec7508cae9d472ff44124ea18d3a3a8445d8af29d431a747238adb0e7a2fc457185990d3a391c54380a7118a20a43dd87b91436287450c8a2b143e28bc4d889cb14662694379885b0362024446a8a1712ea17ac321844d094d3a7e10e83389d3b21dc3e9886a9d3730ec4d54e99816e02c4545809709e213cc24284c49c97223c7254e979966215a725ce9515fe1a245758ae71c961a7473288c49cdb02d405983fb1cd93a5644581ad1941399605b80b51cc93a4e0878e9182ae2b2a746c7b30e893a1602582629c9f0fec1b24e418d3a391a502ca07140938f624f8e398aea133a6edc317104927964148d4d0b811c0624f8c2d1cd617aa2e6c5a30bfd06b657380d50cc606b437287010b9a2b8c6c986090c22185457f8adf15b62b2c2c983c713ca2bba65ec9a1197a0cda66ec3c7109239041f88ad293cb11e466e85c08b9b06b43808ae701aa198c2cc85cd15fe187c3148adf15b62bbc23c85c1133228bc4d789e5145a376c58186ad0c86307427a8af31caa38746e54ddb90d61eb46ed8af31c53127c64e4ddb8fa61f746ed4e178f66127c51cca3910ad31ce05a80b3072631ca702c01d004216d22e6cae701aa17343568caf9cf62c0a480c8d50121234e65788288b9b06b45738599150e029c33185cd160638144168a1b143a28645158a1f145e266c4d88a0d14662694321864510ae216c2f585ef05a215340dd844d018202444698a291202262470b868915bd385e70785c10306146c0b484ff07621e2c40e4e058b9a2c0c0d6870106de02d40598e85143e28cc42d83fb087d0f1e1ba83c715a517360d687011c7217326dcc10f02a917360d68ae70b321c04331882d143628ac4cd868915be17042e6862b1c51173656f8e3d159506b657380d5016602c403680710cc62bac34a8e051b7217340aa860f0c4a189c1b78ae315b62bfc2cc8699035a2c0c4178a1d143e272c6168afb10ee3a3443541ad8c4e2bfc3078ae3025606b433185990d3231b46ad81bb10ae0b4454380a71062286c50c8a2b145e26c44d286430c8a17ac2a280c1139f024446b89fd11de0452458ca1f143a20c22e6caeb0b9a02dc05a86631c2e2bfc311860d15b62b8c2cc86991cde273c44388b1110e02dc05a8af3093e17ac4d689d1146e204472a8b02939f2c0c34c8599012a01bc5238a8b15f615d437789cb1392273c50f8a2b13a226a44d88a370bd6190c42b8e25093e13d43d68af715e61c9c72788250f323a3e6088e488407) (q (ReplayFast.packedGroup 6 0x21f40328dc705ae1f6c43e8c1910d61b0c6dd8cc518e620426e6ca0d1039372e23c8b6c9b8f30646dd841f0149350e0228d429b771b546224c4b90fa33146258e009b5b00c401a85dc9b232d545a98b591a3f164c6174cc58c2e347a625cc4b0fb61f643e68c1910fa178c6f28cc50d9a16ac341886f1b2202940e581cf0cc2181c22f8514998b37943318cc518961f6c3ec87cd0fa6306473d86d7014a28fc55b8a9f15562a4c55d8da30e362a8c2c98ab31b1f08746aac479122d34e620f886e998b21f4657c77519f1312e43e8c1910da21ac36a86d7189531ce2c58535108d312e20883f307ea108c0528a3f00fe211c611c535102130662f1835b1bc928b620f86d710dd266e56180a492eb073c30349438e261c545e148d1944e2342487c4590a291d5e40e8e370bd5119e01880350bbd09e6577827901aa080c57f81ad0cf62bac1ad867f15be16442f180b70162198c41489e508ce286423584790c6a28bc56d84eb134a12542f586a3195d119e579835b035a19fc56f8591040619ec5758aff0cc620a44f28a1b143a286423c84731456287c517899b139626942e287570d46119c581475782562a1c05385eb0bde1bbc379853f035e06242538975142e243c0ed4467835a035404a806f148e2a2c74e8afb1cba1c9c3ee87910ca61d5a13cc35b035a19fc56f85910bc6080c33d8aeb15fe2bbc06a8a87014e198c38984670c6a04ac13c88291436288450c8a2b140e28bc4cd89eb134a17143a28c7b0e9217c42f582cf01761a944e7427984062bfc13c83419aaa269213cc495035a19fc101835b0bc619ec33180d515fe2bac23386310c6a2b7c2c880b3016209e458186a3105217bc50d810f1456266c2e280dd184509e65778aff0e7a02dc0588dd7105e286c515899b128609e42e0846b09da1df41cd834084f321ec70c82791c020f5c1f883e715a62b5c4d0c3090669245e2e08cc50e75119e5778adf08ce2c0c389873d0b22178c05b80b1012601b45458097105227945108a1908d611e45038a2f13ba2b6c4f589a509d61d242f884c50466043c00f85b108be19844bf817b091710641b644678b221a8c41489e5143211ac51789dd1831080e2338afb04062bcc577871309160d6c0d6867f15be164433d8aeb01aa0254523809700e2198c48b8ad31cb22c0c3f986a30f663a246c789dd1c4a12445f28af6922f2bbc3898adf0b2202cc058809300da291c03889a1160621d44378917145a27743a289e713d628ac503899b135617142f880dd01da3a4a516c4911b4e007c22e85b10cc220941e4817a93431c4c2c880b701621a8c3d98c1d15b63a2424a89dd09e211ac3bc85c1159e268469c8e2a891739bc245499d88f2133c3acccbb0b81122e33180d506b6080c0d6867b15d619fc56f846718962bec2c88095148e025c0388b030fe61a8c3ac883318e628cc5168dad143e28bc2358be5091626744d489c70b9618bc2f786f3025a2b2a639c20315e6119c57d87b3035a19ec5758d7906b51d661018af308ce2bec58187b3035a19ec575835b0d46198c33f8adf18e6215c5698a33145a287c517899d138e371c3ac8ada9b1f164405980b1146628b450f8a2f133a26a44e385c50bde1bcc1c980dd025a043c0aa8aca98972bec2c88af3012a025c57b87ef0f5e307c58186a310ae28cc5168a1f145e26744d489c70bde1d643798adb0c5e2b2c0968e0e983f21d4435446786b6221c5778c1f1c32372c2334c1f835a19fc56f8aef110e0d6c33d8aeb04062bcc3318b031b9e1a8c3b98c1d15b5119e57b81ad0cfe2b7c577835b0b22198c233877315b611e460f8d8e982b08cc3a449dd816e02c424a849f1ced245e3d687b310d62c0a1d3c31d06d9080e10180d5122e06b41d38823148e2a2c60a867f00e216c424885b319ba2bac1ad8adf0b2227742f180930cc62c0c3518dcd15f636b442d83fb04a2312a6d6c0b7016228cc5168a1f145e26a44e385eb185a12546d643cb85321e5a1d3c1ad04061c9c06a88251322144433083cb074d362650f899d0b81337633d81ac9823287c4ce4bf18a221e424efc87f1d1927763b68adb15de1d9c101835b035a0354331867b0cfe2bac56f859108f217044cd8a2b13921d6448bc8751d191d6657d8b030d4630b2101caf704061d9c71845e98bd21352101caf70406119e1ad81ad016e02c4331867b0cfe2bac56f88390b2221d44438b0315f61ec43518857146628b450f8a2f1352271c2f58c2d092a389a231ca1f13b9080e1ad82031bba221c6e743c7982a20921adc1ad01aa024c5238a8b15c616ac1ad8aff17e20f1c3038463104a0d7c750846715e61d8441987671d29119e0d6867f15be2b8c1ad8aff17e2186c56585ab08c6209454580d5078e024c18a8ad301da291c7508af70cc61c6c5778279122e381c39d446395c603541ad8aff035a16ac1e3860717e2186c565867f15be024c0368a47012e01c43318711104230443ac89df0212119c2314c1181aa06b457185ab078e181c5238a8b024a2ff24efc5ab0c0e2084388861b15962b7c049806d148e025c03887590a2a0424231cd8915de245c13c873b13be281c4cf85cb01da2b4c1c083e9069d0f1e571835b15fe2fc430b8a8b012e304423184c1078e1c9c6ee4c11835a2b8c2d580d512fe20925f8c35b15fe32841ad888b15fd) (ReplayFast.packedGroup 6 0x1c924daca2913e926c651489ba931328a44c44935945224d248cca291231239651488e49267289c499491b944e246a474ca2711d1244e50f8912935f28ac6e641fb945607ea0caca2b0329032651580c8935b28ac4d8495194562542484ca2f121111565178454919f28bc4674963945e26ba46ec96311b925564b1895491fb258c47e48d793a2235a4b2c9d1136924fe4e889ac903b285440e491594262072489ca0f10392426505881c920f284440e472593a61c92470c9d50e49237e4eb872488ab259422a4313927e0c4a0fdc91303f5237648a81fa832b241c0ca48d992120652064c8df0191235e47080c8919f2374064409191b20242465c8d7012101ae467806a9193232403548ad919601aa007c8ad001d22ae455800e914f229c00748a39146003a649c39d19253b2e4168bb49b9f011c6e7473181ae1cc2764c88f1b19312e3898c4a9c070c7c7014c19870a306262cc04718b10bc605682f085e702b417941df8156077a0edc0ab03b5077605581dc81e700a407940f5805203d2177c0ad05dd08860158220844700ac11141178076045a08ac03b022908f601e823c848300f412044a5807e1292254c03f0951129e01f84a688ff00b423f447d805a11f262bc72b18ad013e013804e809b009c0264579815e15e22bbc0af0aed0146013805081e300a40784e77856639da763c88b1901395e30d8e569b2b00d46ca44c5808e131225fc047097d130e02384c28983011c260448f806a123a02cc04100b1162e05b858a8b1b02dc2c641078062041a084c0310211042e018810a860b02d418240558082015202bc04100ad07ae05981ea98ab011c62a4129808604a2086c031021909560228254892300d4248448d806a1232249c035092508c60198230845b00cc116422f806608ba5f1c0b317c53a1e0188e86921f14bc4874da7806a369a762c61310793b0e18e8e089d83223c6404ebf80a6057275ec57b09d5325e25e8764941b28ac5068c969d7715942ab88129d7320342ac88149d6f143c39387df0f21012620180489c4f1aa47134eb583461a52759c05302bd3ac650c8cb11c49251650f894493e328ac4f84eaf8b322df2756c0df02793aae14983cc91a3234404846c38d8621ba754c5690ded120626a84d7088a1202753c6a910b53a960c88336919b01ac4e188cc9d471ab4750c5990bd53a560e3843e9d2712542ff4a0786061ddc406489f913e003a463c06b118e24ea4f5ca21140e27ac50d8a2b141a1c4c3a2881d089e1292679ccf3079925ae50b896a92d328a44b44e8f892a17ca743c0cd0332042a73bc1ff046139be02981549cd337e43794e5f840e08141e64e5d892a1d7272cc5851029394e3bc8617108139263de885697eb15dc5fa80909c6f1a744624e1985320f32703c23304e9317e2d5882497c707040cb81ea93d31e6c5c349a98ad213aa1f1c7751075012618e83831a1e043c1b2823304962e140248b8b15be2a8c12383e3171a2f8c5be89a910760e0c18e836504da0f9c21c49a98706225444b8e1917122e0451987b30d46287c4d489e90bde303640b874697c72a8c56f8a5f0706343c090831d06ca08cc1258b8500922e2c12383e3171a090c5f18127014a049401184b7181a184c62f8e07107538c6181880c9c0f22545c48e071705317e419826d087e10e40d081ea981b17fc34b883f0eea2e0c5c487b31ca235725fec77918bd0f96136843e87c722041f1404980922df41c1831d06ca092c5c282331052288450389eb07ca1eb44d2874687cb0e0c18e83650466092c5c28d0f024e2a8c56f8247014a0f945c68a5f048604940118bfd0e8e1c4438d8a1d170d2ff65518a5f07060c741b282431a1e04940118adf048e049c052824b170a1ef45c38bfd143b14343c849a58e262e0a47dc50d08d10f965518adf0daa0f921f1c86d10de15940e880a4809301245c68383063a0d941258b85048e08cc687810f1052288450c8a07145e27ac4d283e3039230a21f1caa315be02941f183e590e61eb460687470e362e1a1f1c6970da217bc1e3c59916fd01261c1831d06ca092c5c282331a1e043c4148a211432281c51789eb134a01245b4849f0e92205c2f8404994be2b7c551831d0706343c1b2824704860f1c3d6824b170a1ecc5c487bd170e0c0c7188b3f0bc6209c08787771c6e2c341f18b810c6a0dd402443e39132162440940499446274447d8a19145e269450e8a1f13961a8c2f9849507c607540a086f7009215a427843e395be297c21b83e507c601fc2c2880e9c6f1ddc18e83831a1e0d941238243060638c408c805317fa09fc3c98293046138c61f08bf3079a034c0e4829317fa02947188790878f0e0c18e836504962e14121831d06ca08cc5518a5f1052231451086ad140e2dfc4f587470e220f1a718c5030a1a01fc01183e502e20f3a715c7270f251cc606c87309c4f0bbc04888d1127125c651389709c33225444b888117122e045c68d791ab61ecc1fd8b851c13092c1b24e079546297c3cd8ea3170d380e128836c9bbb127c6ee88289bdf20b46eec3450be5375e3958e089b9f12fc2aa8563101d371e349869100fd1a3e346868f00fd36ee35086f70a7e17aa639c42d084e0d92625c82b195a1d220d2c351069a06940844c19881a04741b3406598960194021804518f22a5a032cdbb1832))) (q (q (ReplayFast.packedGroup 6 0x30b437b867103b53c1e65c87fd98b61702266c591043a2b9c5338ae5155229947828929134e272451885eb0bde216c42b810f07fe0ff42a68387047e0dac4cb823304be098c174843f0872075445486f70a2e1ff426685769e0b0c2465c8d31135e0ce44d087170e3203bc07383d91802374c781c66f1df711ec2e04ef789fe3bbe451898a81e321bc0784ee596861a645a04edf97022dfc34c8b7c916f2e5c3ee8b9481e33b5c77f80f1171629f45da8b3715822efc5d48b6517362d3c3328593061222dc5198a31146e304448989ad1cf23bec70748b796ca0c24332821d15fa2b0457f8a7f14fa3bdc1b78385163a03b445b40f19dfe3b5c0788b5b16aa2a6456a8b3b16b22d5c3328593105238dc50d8a19144632e44d6892d196239e470786450c8617bc42d86ef01de039c77740f19dfe3b5c76f836f070a20b450d8a19144632e469889ad125a32c473c885b10ae0ffc1fe80f1061232947728b2d165e2c9c5668a9116522cac2cc8ee89dcb215c6988cb91e062e0c56e8aa116fe2df4586821d0b3217ac19c89af0a9a037c38b8ee49e073c040768339043a2eb45c98ba10cca383a780ca8d15922c4c77a8b109dff3b5c5ea8bc1176e2a045628b0116722d9c5ce8b8d17562d4410e8599105219941b983091436279465c8d31135a26bc23d84730b8a0cd43228719017a060c77ec3d917f53b7e76f8b8b14fa29fc57f8bb5166e2b0457e8bbf17522d945cd8b4f0cca164c1848ef7146628c451b8c11122626b473c85c51df71c5c38c86450de602f40c180ed1802059477cc90b03b53bde18485930cca087442d885707fe0ff476d83711dea272c4e48c1112ba244c4d685c50bd61c5c38c8645017a15345f54ef58b26199437786f30a82232c48881db03020624779c6450b8a3bc660889b29db7216c77889cb139225144d68edb13413bc642d83fd07fe0c2437786f30a8207545f4843b13120f5c45489a10a2e25044b189090c861c5c38a84fe9dbf3b7c5ad8b5515322b545ac8b570cca164c4148e37143628645118cb9135a24b46588e790b8a191432185ef10b61bbc3798189017a3bbe0da81690a7a0b44776c13317d13b7e76f8ee7165a2cbc5938b2116522cac18485991aae3bae5488a4d159a216c1ff83fd10523ba63328a1b144632e44d689af1cf2171432286430e2e1c6437780bd0a7a2faa773c373167e2d145a186650b2620a471b8a1b1432288c65c89ad125a32c473c864510b605941fe80f09dbf20b450d8a19144632e469889ad125a32c473c885b10ae0ffc1fe80f10612329476f8b2d165e2c9c5668a9116522cac2cc85eb0cca190c2f789af0a9a17042e2844701763b9638c8bea81e32cfc5a28a9515a22d0c5a086650b2617ac2e286f30c8a17bc2a68189017a04b45f488e501e13b7e4168a191962216c1fe83ff10ae288c73c892d143626b41848edf17062ac45768bad17262e842cc85eb0cca26bc321854d0dde114c3c585191dc72fa44c484fe9dbf20b450d8d31194a0c2450c8cb110b60ff41ff8a231cf224b45108cfd043a0cd41eb83db07b210ec21c81d505d2097c1338233007a02a41b5810f1dbe2dfc5be8ee18b3217ba76fcedd173e2e442c985ee9dbb1bcc69d866f123d3b6e1d486449daf3b5c76c8b9f0d5a2e4276cc69d0d462e3a76bcbb7173a1a645d54ed5851a1e52769c6d50dae006a768c5570ac213c2767ca7d176a2b0457e8bd1163a1bcc37781d903ae3b362b9856d123d0fbe1f7834e9d8b0ddc0258266849f093c3b24e7785321e4a6f8c55d0f21373604c809d0db530d602380430c0530a63c1877d0aa21ca43958042958f15842624ac38e3637c255fc1cd02f52aee395872915452ade04f86de956715d402584d4955f15943f98aab813e1b82553c03300620d4236ec72f0632209236cc6dd01421b62551c09d01321b8254fc5a70e5a209254dc1d102512a5e24284ea80b302c402c4a93863630d2547c12506cd2a2e021804506d52a2603d817a947f011c022876485770d441a782bb045928ee4488d98945f21fc762497f904625fa011ca7b0045289e5318a26943f297c50f4a1794d6285a50aca7f1429284e5418a12942329dc5084a0f94b6283a505ca53141527f652589fc93eb29cc4fa49d794de275a4eaca4f13a9274e52b89d293a3299c4e84a2b880630a2052ca470149270e52389c2937729144dd4041805e010201bca3d006d25860128960945300cc73b4059805e016202ac02f00a9015e0178056809f02a4027404d81520132028c0a900a1013e01c804e809b00e4026405180720142052ca3f0149006e00d80a4803300640524017802e0292011cabf0045289e5538022943f2a8c0114a17955e008a50acac30045284e563802294232aec0114a0f953e008a505ca97004527f6547802293eb2adc01149d79566008a4eaca930045274e54d802293a32aac01149c39516008a4ddca890045026e04d8022813302640114047808e008a022c045004501060208022806f00dc01149619476008a04ec09d0045010e021802280d72584035400f92c2003a478c96111e124964b089248123270c04848ab938622aa461c9c31185232e4fe88ca915b27f445648a793fa229a4c6c9fd131925de4fe897692db27f44b648e1942e2382451ca17114523b650b88ec9183285c46047259452) (ReplayFast.packedGroup 6 0x3cc31388e3151a300278bc663043a39b41c3883d0c4e338c4258a4b07ae3c5a78dc57509a93c661d481db1e2f0dc44d04f0b8182192a783c7150e2e1c4c2cc89a7139228c42f585ef03763b9c62d86ef0a7e3bf477fca831606338a77ec03f07fa215c3df8091185a27fc3e44eed8eda20e23dfc03f07fa215c2a687bf094d3b9e05780ab0ded3b2e5358aeb19c51336454884881e303c41fd840f09993646389871516be1f745b04c8d975a2e4c34c8ba0938b2b9c00d801700322742481ce790bd6240c377497194ca2aa45728b2b175208741b9882d1e0a286a4b7c9c50c8911fe23f800f12dd259e4c584fe9207114429f85c50b82039c264852112cd1ff63178d2e899b3b5c3fe84cd1dfe216c5198a31146e30444ae8cd51cf2240c6c88ee71dda16642f585ef191a2c9c4b88b8a991b26b464686650b8a190c2e086ef0de6062405d844d0a3611e40578eca9ddb2e6c4b88b289dcf2efc4b88b2e9d9700fc78b4dcb861226ba6c8cb2b175225c6773882c92072cb45da8ee71d951ff676b8b5b16aa2d9c52a8a9916ba2cec5ac8b570cca216c78c8593146632e44d6895d1b2236f470786450c86131c23980ef01ce240a266ced7099a2e345c18a5d15422dfc5be8b3f10b616641848a331462257448989ad0e2e1c6438a88470cc6191432181671146262c28f85ea899b3b5c2668b93173a2ca45c78b411722216c10e85930cca3c1c51844cd8b2213345d58b9f174229945548ae516562d0c42d821d146628c47828c1106de0dc45888847107a198c3178dcb0b8113362c884cd14da2ac45d68b4717821994184885b146628c451b8c1112ba244c4d68e790b82383c2f584510c861bbc28d84c901ce25c2266c591099a2d445a28a51152a2b4442d8665146628c451b8c1112ba26b473c85c11c1e17ac2f786430de611e423d8473031202ec78b44cd904e133442d8bb71dfa2ce2266c3090b2228cc5188c1112ba244c4d68c8d0bd6133433286430a8a3c2a266cb2d043a1ff2078c0f110de3b5c2668b5b16aa2d9c52a8a9915aa2d7459d8b5916ae19942c98f19197226b46c885c11c1e191432184c708e603bc0738903127e24b451b89c710b6215c37981b10a920b4475aceed02d1240e2f585ef1d6a06d44d781690616228c4814f1996aa2d6c5ac85930cca2b5454c89a7139228c42f585ef0dde1bcc42d88570a7e06bc168823f119625e44cb89051e3619144d98c111b22170478c84c708f61ecc2bb4f1b835e03040c081689e332d545ac859316b619946c885c1098e11cc2534f0d82c605944d389c90dde1bcc28c853d03b62714485890d0bda261c604844d1e1934161c6883a899b3b5c2668b51167e2d145a38a51152a2b445a18b410cca164c6828cb9135a1704322864308f211ec239816502c6059c78b85eb127e28dc42d885707fa0ec42a48be9135e1c6444f4f178a8a3ad44d7830f1146262c4648f0d8f4613fa75ac7130e323c32682cb3f168a2d042c9866515a22a5478b44cd86123b5c2668b8d17062df45bf859915422b7452e8d05135a26bc38b87190e2a211c33186450c8605940b3889f1146262c28f85eb127e28dc42d885707fa15245f4451f8a8a147c27f4d0596fe166452f8adf1d6913361848ed7099a29b45978ab115da2eb45e08b93174219942cc8d05197226b44d785c11c1e1914321844b01da039c0b2851b1e3617ac78c89718a8a259e23f896712e2300438f84a69e3724fc4968a37138e216c1fe8ef49e3317ac2f7854509921bbc4e38cb110b63c261fe89ce9a0b16643328aed156224a44d389c9146217bc379885b021e07540d783fd1dea0e1c21f837102620dac174823304c913361848ed7099a164c7848b2d16722b345268a910cca3c6465c89af0b821c4c23c873716622c94782876d1a093c665968b290cca2a4456685931e2f269c4e48a310bde1bcc42d810f03aa06bc1fe8ef5070e04ac21f883b107a0dac1b3863305aa1db478ac31f04a93c2610e85931dae209c7848efd14d62bac3fe8eb5934e17ac2f78495021e0e1c1b3882110460c7c1908a8b1e1e22a44258eb508753c3e62e84690a6e211a3fecae914d22ab41848cb91a6226bc38987170e322ebc787836f10761db45b784790ff93c3e1848339134203bc07383d707b2228c42588c90cc63bea77ec5930612199478789a7139217ac2f786ef0de614fc37581af1dfa0dc44e28645136630447858912938b06bc0b1816703b6271408a4efd815e14fc01f821d0b263c5438b87191e1626644d189631296191432189a102c6059c28c8efc9e171c6438b8713007e1704707847901ce3c2a78ac0af043a164c1848913122a20744d98ccd129619143218e0f1342058c28c80ed07b23c4e0ed8f11915a2442787c6650b260c2465c89ad135e32342e08e0f0c8a190c38987170e321c5423c847b01de03b407381651e1a17ac49689c70dde1bcc29e898d83b613fc4c689109e1b00fc2a28f0b894e003c4bc4f09843a164c5318b9d15c62b845528b910cca3c1c4e48a3110b60ffc1fe83871dea0dc476d4f07954a2b845308309197226bc78285c10e260dbc23c8b9516d61db441d44cd9dae2eac5cf8aa915ca2cac5c78591099a0dbc1b88b11107620f43178b6d08f23c1c4d389c9146217ac42d849f09360ffc1fe8ba311961d9c4888ba70aea)) (q (ReplayFast.packedGroup 6 0x1e7758373198a20b450d8a19144632c473c800712e32e841b9882d143634c46938827061208744b8878b867216f640b85bd0e75001e42d83fd07fe3b9c42b89ad19720c242c986651e023bd44d786430b821714379800701121e2c28d80ef131933167758373105a286c6988cc51705339e3338c08998b0dcc10e8f7c8b773e04673869d16fe2ea42dd8ba0996f084c10c8df48b771a74184821d0b7632dc76d8f86996f16ec34e86e91f0e08745728aa914ca0c241b880ed1e0a0ce447a89411b1624245b687130c2e3bb45d145bb8d3a1a5c184858f0b763e1c10e837101da0ce44a38949187633342e5847916da185c7768cc50bfe2e8c5d384951a9116ee40b821d0b7616e47c18b110c3620f41b78cb69f0708741b88cb699cf0c246738b7f17520e1c41e861b0c2e211c5888b6d1742198c1b880ed043a11e419c8cbf0b95339e42d83fd07fe0fec6738b8b14fe2b0457e85930cca3c0458e8121070a0d9c1b58823063e0c840228d890c323bd45bc89cb18221704793c479177d36263018601097612dc36f809f04a9339e42d83fd07fe0c2467385930cca36247c18f018cca164c184837101da370c4cc89a312c6252c32283a9066d362610e8ca10c36185c76d8f011616272c23c8d889db70dc4660c0ed1982370a673cadf14be297456e8aa1070e20f430d8617161a2da41b8804b108e198c5c1885b07f6215c10e8edb102e3c9c4e586f303aa10fc21d82e907ae099c67389a09e4f087423182610e76099c23b87fb1e4d3e0651b8e79146226b45198c1106123e045c58a7d15822ea42c986650d3a244c6e18f8b8c8a190c0b18f8582ce05945df84530e2a1c6444f800f121a263c0ed86f50a3214f427f4f819f022dfc7c28ba09f1316542cb8c009eb319bc7ac4f85946630441848f85102e211c3318dc31f0f3c7c5884f85843a28cc2318a31135e3e1430b8c6316d93e164a28463107a0dbc39d85bd06713e065198c111f022e0c2c986651b863e0e650861b16292fde5fb81da9f0328cc6088f8106de0dc441e861b0c2e2c345858c2f8b2619946174f81843a28cc4a28f7d9a0e2682793c94504c226841ed83d91e4d3bae1848b2716563df459b8d57165e1a742c98eea9eff04840ac4f7d96561a7459386650b262a445268acd06123df44cc896319622424322864310b6215c0b3816508a60ff42a48901165e1c644514f7d9efe20f41cf8f7c9eff186c7bec5c501da2c1278fc61b1a5d37066e08f1e9e0f16844514dc181e23c1c6e08f0b06e63dce184882b1ee6286a7bdc21d0e2635c47bcc73b17d23dde2948c089eeb34c419c80dd135a176c4348663102e19127b9c21d06e634c46d449fb8f5201ac4fd4f35888a12a26e0cdc11e6907ee14281fa9ee31e6c5d34f6f95e22ad448f4f6d8f362f4a434cd271a621cec43483389ed7168c3078f69824218027b3c7211ecb167c4d74f6383b61be27b0c239046e2faa7afcd07066d3d7674b882a9eb7199c7acc56f0ddd3d5e09083669d633ac44144f5587b2086419a4f5384ce09940f782409ea31bbc33384809e9f16842cf816517d53d365e5857516e9261e48986430c8a3ccc38e85190a7a058c27f89871ba5240e2c88a33146e30444ae890312253d2e3da85c09837306c50c4f49970e38945c44f478f6634fe69f8c2c9e8b06a434a4f4398de215a7a0c0ed0cca171279fc39f10853cf65318ce29e671c6c3de8f31935e3c5e51888569ddf296c56d8ce291c3003c600897911c6129c61686690cce3c5c10c8dd2906b0dcc652885b07fa0ffc42b8817105a2864511892d1cf217ac2f78ee7007e114439f854d1e3224041098eef11c103c636c83a301e220d4785ca6f15de338a777c8a30f163c2a41ac6d9074603c477788351e613b2e5f487a1181120d678f8ed71d9620d47998f2a9e770ffc79cc3fd123d3cce1848599121228647998bd51dfe2ce2799c3090b32242450c8f3310522cda79bc82106cd3cce1848599121228642db821d1dfe29f41848599135e28c442d891512ca24fc4848941138e3ccc3ab4eff86e620b241acecb1dae3bfc7958f071e6a0dcc4168cb310693cd653f8aff19c520d642d83fb043a205c18485b71e6e34c44d68f3519c602cc05a8aff087a0dcc41a4f3590b6009453f8373105a286479a8a229e6f216c1ff88570e2a1c5c3898817134e27242f58ee70a9a316c77e4f35925a39e42f58f339e3217ba777ced71dde3cc65318ae319c53cbe09686f29e4f098c79382669e5b0b0449d82f09ddf3bbc795ca6715ce338a794c0f3114e239a793c2c1118e0bc2777ceef1d953c961eb88509ddf3bbc78f4f23821e0d9a790c8571c4a1ef45a6876716913c7e5698a5319c53c760b38bfa9ddf3bbc783ca4f159e338a777cf0718b60c242cc8eef135e28c478e4eef904e3bbc78ec85b1dfd3bbe38a87190e2e16645198a3112ba26b42f585ef0c8a190c01f86eb02ce147e777851e9e1b189c6974f07861216644138f07121224544d789c7128224fc4b285ef0dd6316c773821d0612166432286430de60ea419d812d1e193c660dd8ee7007e0ff442b854d1196234447389111e2e191437981631e313c5e18486690cce374c1ec833b134202ec1b880f29e0f1c6438b821d061216642db8f071a6226b478b864502c6059c1d4833b134200a41b78371107a) (ReplayFast.packedGroup 6 0x24044768be90266206c2cb8117027a07647db816b1f8d22867e289090e760c3c4504fc58e321c5c44f43df855e0f7a0c5c8291446348435386a311a22fa4480895711da0abc1ef8f810316063c7e28e3a9fdb2b4c5298d8c9fcf1a8c7ca43b1800e0ec47f34feb8f7a2ec27f4ce0f0a4e171a7dcc54f0b221adc48487190e2e3ee27f3caeb14d636327f2cbb30f622ec27f1cf811b863f862ca8597113d3f7e0dc81d90dd205ac2cb8eda9fbb030408b4fdb8d4638ba7eac9491a4233344a38d67186203b402584791f86362c37684d69f6b081414d4f0987fe3c2272bc82d143634c46628f91144639e450c8cb104263ef47da83ff07fa215476e43b18762001c72b8fd49fb316445ce4fd596062a0c6c64f8f863e0c845094e579cae3e3a7ddc1211fa93df61978c629caf3df472b83731f753f5e2d58fd304a2181c3658f789f5f0c24604889f07b23eba7eac619096a180a7e9c251097a3de27e8cd271972318c7e187150e263e043d387c89f8308fc480897911da045407384a71f4f11e42e34f7d9cae3e3c7e08fbb105a286c6988f7c9dbb3e9c0ed8edc84bb0c244168a1b1a620ce407680e7198a3e446518a231cf228646588a2119fa254442c885b0d521a9c1628fb311a22fa445e890b1272374c0998f8103b605ac37c83bd0ade15cc0f9804f05e209727e7c8c1009d3f3605480ad04cd3f2e14183ba9f93242438a87190e2609043e482ed04bd3f1e15383ba9f8b165c08b813c9f8711e42e0881718c50b1616282cf04bd3f06184863d0056087410982191f7620b450d8a19144632e46988cb11cf23e447df8fc11f6a3ef442a83ff07fa3b747d381db01da3ecc2a08d710f821bbc3378cb7119a237e4d785c70896237a7d9c82d143632e47d94fc1947a2a1c6c64fbd905a2864658885b0d4e1aa442c8a1b1a623e444a88cb9042600ac1848fbd12a232e410c8213043a00ac184866f1f0232dc4668be9135e1f0c3e382cb11be112c1db83310b8d3efe52280a71b193ef67d88fb90b2a170422589ae9f73229c4518905120205ac7dc4fbb94fe2bfc6c64fb985960ef27d4c217105a286c6988f9112a20c247d88fb906623ea27dcc82d143632e471d85cb1f1211ec6e94fb791a22fa46e98f8108f6172a7dac82d143634c47c88a19196232e442b88590d521a9c1fe8fb391a224045f48dd31f0211c47d888a29e0b34c46938309043a1e2c7824fb18b2e039c71d44718b2a11c42e04faf81820ee27d4c3b9074a0eda7d3c90b121a23447c08f9b8a821bba72bcf8f1f360dc47d386a31cae3e746c64fa79f323e3c1b88849108e0fcc3318c131f523e74537859108f230742e08fa7197229ec7d6c9c91859395e5658e5715c53eae2ba8b709f53292c3fe8a5a9f4b2e5c78f8b189f373e3c7cd8fa50d460c24424884707e6080c6098f9f14dd3e967d28f8e9f4f3b24539876707593e961848849108e0f5c1f986630406268460989471282252467e892d196239e442d83fb070e1bcc0ea843f05d2097c119836b021e29bc7ca8f9e9f47185c7764f9b843a3e6a7d0cbbd0f622eea7cfc849108e3e7c1f986631292304c6668011002600545318387107a186c30b8a4b141e03b470f4f9f9092211c1eb83f304060cdc60980ed1f3b298c78f8a4a9f37211c1018849108e0fcc5378c129f33080c4234f978e5e0a443c94f958b2217ba7c9c59112253e4618483db01de0cda7c7ca4f159e36327c6c1c708793de600d801700893d7e02582649e43012c26b4ef7843a1c4c3e38f789d971f0c7654ee98f362f426e0c21d137f31fc4d043b18762001a4c9c06b137e19d21d8cdd907610e9616583a48763297c56f8d8c81e31574487400781e237040038b51167e2d145288a9515a22d0c4c98b4f168e19942c9869d1052286c50c89ad1962191442d816507fa0ec47744993967e2d145a18b470cca164c34e8ad1152a264c2e289991972258c65889c90c8a190c1d68f2110b6215c37781650a920ff41d88519047e24244c7871709fd264e33285930d3a2b4454a8a511dee264c42d83b10c8a0e1c4d9883d1822185c2e084791679264e188830f0cca164c5198a31146e30444d68e790b82191432186ef08e611ec23c81630a7a30044c98dd30f4e15da77bc6650b261a745688a9514a23bdc42d885707fe0ff41c3883d0c36185c5838b3d01c211e42e0899912c6242432187170e3215245f54ef78cca164c5198a31146e304448989ad1cf2170438b87190e2a191432186ef08f6059c29e8ef6800f37040038f5f176a2e7c5c08b2d1f0f3e1c5d64f398b2620b450d8a19197226b465885c10c8a190c42d885702ca146c2a48f389f0f0dcc2c98ae914d22ab4184821d1056286c65c8d31135e3d5419c87170e3203bc0738c011ba63bee3358efa9f071f2c3ae4f5f9b82001c5c08b9f0b262cb40788f831e3e2c4c0768f5f1292333462d85c49ebf0c247af4f8386de0dc441e861b162516ee5d787b31765001e6e080f1000e2a045628b0116722e345d585930b762f541b9882d14362f04775c21d1e0916ee5c686650b262ce42dd8bc092e319942c983091982370c1098219133232e44b189091392191432186ef02c6059c229851917f516ee184821d1db63c7c58f40079b8203c477585bb000e1a744b88b7e9f0319c43378c089eab0dcc662c3091ea9))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4459b8b27160a39f442d885707f60ffc1fe87ad070a223c59a8e250f721ecc59988d11662242c393903f207a2ca4608895d0b22308478485ee9cfb2c145488acd0d2e1aa435386a3165216ac09086010c0e186424a8b251cfa2164820888f166941062ba87bb1052234451088bd1ace013426a4e7d8d462ca434b85ab0242181c24a8a4f159e0fec42a8385207e0dac4148b310466288461d874a80c7001c031885b10ae0ffc1fe87ad1cfa2b745508b8b06e6223c5c48f490f721ecc41588d1170a33544858727207939f68208afd1cfa3b9a820c8570f5a216c1fe83ff07f640dc53f8aff15822c741c2888f17a238943dc87b3179a23445e3890b0e4e40f4608895d18423c2481f8f95173540fe2d5812106ce0dac701832104a62a2c7eb84bb123940f6184895313961bcc0ed83db030240ee1dd903985021e4a81bc85b07fa0ffc1b98fff18d23bfc50d8a231a6239e46528edd0de61bbc0ed888f121a2af42b98c0880c70c2400386970d46018c5c58b0d16fa0dcc2d58121105a180450d8a230c3234c473c805916d20e144478b890aea1be40ea815501ba40d619c821d1705018e003806310b2096e12d80af01562bf4819c6f91cfb350477f406380c6402405780ab1cf9395e2d58f6884b71a8c34b8309206625144598cd51dfe2c745cd85ab024218043038619092a2de472b83db01de3e4419d825b206a135272bd03319aa3bfc3518b9b163a1a5c2d581210c0218645bc8607092a2b0453e8c11184222cc35386a90c7a0c2472b89c9111e25445e887bb0aea2fa4267813308ea05ac60483d9077140ce3d686a30d2e0c244a9903307b631a41db83b9163a2e6c14081610b56048432d86610c02181c341845f0ab618642608e2b0a2940ce31e9033163a2924546817ea067272c72bc6a30c7a395c5cd8a61154a05fa72bc6a70d521a5c31e85ab024218043038619092a09745608b79111e2f443dd857511a240ca12ec3731dfe286c5108d311ace32940bf8039153a223c78d8abc82ff0dcc72b825c80c740240bf8062a013324466a8eff20122c720bfc6a318d22c740bf8b9a98d30dcc4168c3f1f2105fe2d580ef07b60fec34b81210c02186402c83850b56048430086190c0e05fc4e58367063e0c84085815503aa1be446c81610cc2117c5078a8b0aea25fe4478a7a80c7272c351897f00c601a46348b9b154a0dcc8014c698b561a5c7ff8ac1163a048430083850c3231a27ffc3731ffd31a64e583fd0d4e1aa4468890b03b61be4634837316f240d62ba888f17a131a60348063200633146348f9a92ff0ff435186a70d5225fc5308aa5111e234481a8b989ec73b347b1497f92fe00b40148a7d0b960dcc65f8ca492ff0ff435386a912fe0e14546903111a240d6766903392163d8a4bfc5ab10aa0fec34b897f007e28f401e8ac1151a0dcc090882d06ce181c510831f06422a2c61d84bb0e962ad24bfc3fd07f61a9c3548697205e2344604890b03b61be4766856f12fe40c64478b1a92ff16ac09083670c02181c30c897f14b63b245bb502f87fe0ff45f4502d8de61bbc0ed85251e2140ae2a0854d09a940a62058722a04f1a5c3518f6b1681162e296858a931b16ac7dd472395a6005c00d8019141514f60d781da88a7059422986f30dde076c29e890b131a1c8c6004d898b4604841b58367063e0c846c48a8a931b170437986ef0a42263277ccee708e21bcc46881891df140962d185dca0472e143d98b88801f13fc4c7806b150a003a810c1b5018205aa80fc56b0936135280ec57109a931fe63f8336a03700644ea501986ea405680a8b0493371b3c365840b1335405e00c8a14a01f403c58e4ce58c1e3392062c5f30bd6031408a50158d2e1a8c7b58b28a02702ec2ce85eea0231ef45e34ce582420d9c672836b063e0c842eb84570089403e34b86a31ed62e6a756c13104cd337e1fe83ff06121a9c35186e911962fa466f890511de302415383bb02d63f74756500d95423c34546500b8242056a804c3851f35401e4a48d21027d400e1fe83ff200537be01f803b1bde2b02802c59d018217ba801c82d143634c46628c0917d21a9c7fe42418482097a800c309198a0cdc45680bd120a05aa7feca33139624347fe8be89fff31fc7aa4ffd8a82076c37b4dbb83b636ea7fdc0ef06753fe61848f91066e039c0b54ff784263f82610c59718412106317876d1081347635a8d1c9fdb15342f54f9b94fe0fec34b86a310aa2e6c2d5812106ce0dac303831f06422a2c119849509761d2c5e344718d4e3e6a1d8c8d108e22fa2003c00707623fb27facecd0ddd3fbe5a687b316913f465a587b11699255e3318f24924711e426948a18ed2351a072c829143232c46ad8b4110b61aa434b88590a9e288467e8a1b12a2349c5688a9514a20b145f4809101ca27fc7e88b3d07be2c1c4148a2119fa0b14354854f1446348450d89511972349c50c818b1fde38ec338892287bf18647b440e58b7a23445f4895711420c4405e80e507be0ee27f9c21504363f264688be91f023f247f08e3a9f9303ac07084719ba611c444f492397d202447db88a1124627fc1888fc89fe320a45118d211436254465c8d2714320ff41ff8ad1152a294434b86a70d4621545f4823f168225e47f78e3b0b8e22843748479062204f459e89eb021e2d2425a86069fdf) (q (ReplayFast.packedGroup 6 0xcda120c85b04821994338866f14ca2aa45728ba906e63bfc66a90028483216c1fe83ff10ae0c241208ba915822bf44478bd11c4a1ee481789890547164c77a89cb1392304448989ad0b82190c225851b09fd090677f903702ff288c73c8ee6810f1a7435486a714ca2aa45728b2b16fe2ea40438fff1dfe31a40bf8a2307fa40bc73c88cb1f02244444781db174e3b3437c40638612001c31e8063054a216c42b83ff07fa09045668a4d15222cdc5938671111e2cd43dc8be902663e0446f83751b7e30fc15148df90ae1ecc5988acd10b60ff41ff8a910f72232c4888a4f159e0fec58281db070a40fc594859110520b2e42b87b310b60ffc50d8a19144626bc4968cde85470f64184882d13423fe450d82a312a20eea120c85b07fa0ffc42b82cb06e2090452e8add15422e2c6df8fff111e286c5c48d310f72377c6ba8be884830dc442d83fd07fe215c31e83090ce219bc0448a7d15822bf44478bd11c4a1ee43d98bcd17d224045e381331f02140439383d904320bb46628947128233f43a188df077605ac004824091bf1eb481c408981da0dc442d83fd07fe215c1848dbf1ffe286c5118cb91a6239e465283391dce08741098e7d119a02246b887c1196e237a165c85b07fa0ffc42b83090596297456e8aa117160dcc4478b890f7220ac4658a1b144624446988e791eaa3b74752c3db1d493b760ed8ecd0ded0b2e42b87ad10b60ff41ff863d061219c41658a7d15822bf458e888f17a238943dc87b3179a2fa44658bc70e4e04cc7c089111f520f6410c81db17361644715833b01ce05ac78485ef134e254481d4e2b90ae1ecc42d83ff12822524496890919bf39e42f586f708a215d43df42cb90b60ff41ff83fb10ae0dcc7ff8eff1436288c6988e79194a3b9c76e8a3d150e37bc5468aa5111e0e1455e903f0f662ad2152c66306121a5c35486a70d46337c5668a4d15222cdc5938b290b56196432d81611d0e0b2c58283751b7e03b450d8d3112a20cdc1ec8f81205e0a9442c42cb8d462ca45278acf0d2e3f72152c3bd07720a941658f8117d1337e35186a70d2e198c1848fe306e2337c52e8add15422e2c5be8fff1dfe16ac50d865b1a6225440b08ddf111e2e247fb8859077a31c43d687b105022e147158b869fef40bc6bac52b1811337e1b886e901da337c0548afd0286348c77f4cdf86e21a8c35386a90d2e198c31e8309010e29f45608b9b0b56196c0b08cdf10b2223c5e887bb17d23e041ec8d751989337e0438ac114fa19bc33883710d4e40bc7c083d9198a25044a487431a42337a7f1c6a30d2e198c12e8adf14be2c347ef8b7c9fbb16ac09086011fba181a12ec6e70d461a5c3318fe31dfe097451080a915922b846b385ab024218043038619092a3fd626a8ad89fc729fc57f8b1d17363f7e2d581210cb2196c30086071d0e3f7630c845f0ab601642608fbd82420e140aa842b207d3ea657f8a7f07f60e1481f425d8d461a9c34b86630c7a0dcc7ff8eff143634c46528f811f5205fc01f8a8d154a16ac09086010c3209727d4c3fb205e28f45468aa5070a16ac090865906ce181c18f832108be011a76dc2890779021e35386a91cfa0ff4043417f86e63bfc50d8d31194a05fa031c63d0612001c0318fa910b60ffc1fe8edb159a29345488b37164e0dd46df80ed111e286c5118b351a6239e47c883370dde0f647664edb90b60ff41ff837100ce297456e8aa1171636fc7ff888f1436288c5c48d311cf2377c7fa406786e2216c1fe83ff10ae0c240768ff71f7a29f4560888f17a21ee481781331fba0f6410c8cc51db625042cb8fe10e860a0c1dd806702d53f765608a7d06e203b47fb812b1d9e272c60889451fc63f2e10983389f7b0dc40768ff71b7e39f45118e7908e13ea631e83090d521a9c7de8acd149a2a4459b8b2706ea36fc0768a1b197234c42e58f91066e0ce41ec8f7710b23ea45974f778d4e3ddc8174fbd8d4e1aa431e830906e23ef452e8add15422e2c6df8fff143628845118d3112a233f473c888f1712377c7e588590f621eec5f48ecd026624d437c903506e20c2406f813702d60ee41de8331051207cc1314fcb95422b7435386a907fa23447e54ddf86120f6c6ef4fcb95ba29746e987a517053ef61b886a70d5218f418480ed1fee3f7442c808714fa2b044478bd10f763ef46088945184233147c8833904260ec27dec6970c7a0dc40768ff7010e29f453f8aff1582254c3518b9b0b561aa43538be91f961eb418487b30f622f1c5e687271f7a0f6c81c83b69f7b2f1c5e6872715820dc40768ff717d204cc4e5895314fa18f41848ecd0df23ef47ef903da0720ef27dec93502660c2410e821305123f847f183bd133205ac484800b0e49021e07683710d4e1aa41848dbf1cfa286c0438d311f7a0ce27fbc0af015602a437c814311ee272a7eec3fd01da0dc435386a9061239f453e8ac1205e223c5e88fdd182225146e18ff706713f7635386a907fa39f4560890111da03b41b886a3207a0f6c0ec8f9111b225247ee8d21027940f634b86a90d4e0ff473e8a7d14fe2bfc560902f0d462e6c2d58953207a3f2e18482a107b208646098edb0cb63f840b08fcaa07b29f460487a5177d39f60768371061236fc7ff8a1b144632e46988d21194a0ce41098fc9007600e409f4063800e018c5668acf149e) (ReplayFast.packedGroup 6 0x3c042b7889d111e0dcc6988ca51a4e216c1fe83ff157a2f147bd8bbc9e73223c5d34f019b7e288c73c8ee7143224b450d89ad1a62216c1ff8857061216644d785eb106a1c5c39f87be88970dcc6df8a1b1a62377c6528a231cf228846b38fff10ae216c3dc87b31aea3a943a1889d156905fe1b9885710b60c242d2867f1b4a05fc6df8fff143628845118d311ace39e46528ddf17b6112c3dc8d751d4a182c3a14d759dce0ff41ff8ecd205e35d43774ef9977234645dd444b9372216c6df8a231cf23b9c1b98a1b1a62377c6528a19125a28846b38d271ffe0ff41ff88570612112c2b787c913ff153469d85f3025a0ec23e4c09113fe223c5de8ef71d961f226f7c84f07ae370266fc199019a041a2b7c88f1731112e3058ce70096337c8158f3a82ff0dcc225817f1059112e1b9844b0e8615bc4158a1b144634c473c8ca51eaa0a923a1cdef15490a9642b87b910b60ff41ff82a48adf0dcc42d83fd07fe215c1848089206237bc4168fff143628845118cd51a62359c73c8ca517b618946738e7d20063ff43a1856f12161bbc46885270a9a133a73ec85b07fa0ffc18483db11be3be419b47439812076c2b786f688970dcc42d83fd07fe215c18485e301121ee44158a1b144634c473c8ca51eaa2f6c3078ee7151a0a9615288cb11be244476e42a380c6001c34b869d05462cdc5d48a7f15fe169433f8659089621644478bd10f622f34120c5090481112e34b869d175219fc6d281610d462e6c57e8ac10d4e40bc807837108960c241ec8cc512821d0c7e3444b86e219fc2d28afd15fe29fc53e844b1292348473e80e903b204f46c5810f16f2182c300444b86e219fc57e8aff14fe29f46ef8e7c85470a8c1ba882d143634c45108a0512a21a8c34e869700c60c24003844b16562ca433f8bdb1b4a182c0b08b25074a2a4456686a70d520ff442a8091127a223c59a8e138aea200415482ee88970a8c1ba882d143634c46ef8ca51442359c35186a70d521a7434b8063000e3ffc22588591c263b5c5548ae5111e2e9c3d987bb1d9a2e8c480889d076a2db402584d51e6a135a709c9510d2e0c2433f8da502c20e924dcc88f1579112e7ff8375105a286c6988ddf194a28846b38cfd0d461a9c354869d0b6e001c22589b9155240bc4478c09174e1e945d049b986ea377c65283091c262f6a225c375105a288c69080ab00be02a42258143028219d406f89b911d2045a709c67f0b4a119c35186a71c262a94571902f1cfb302428b82409c27182c7098e7d1d4b00fc01c8f1b153939f634b867f1b4a169423386a7205e302428b8cdf109e2b6c4544e138d2e19fc6d285a507fa1a9c673804b19be35be604893b205e0bc401e826499cf223c5bb4cdf8256012c2b784d509ae125423586070bbe04940cc81068e4b0dcc41586970612286c698872517b7169433f85db01ba0ec670983368547018c151869d0d2e1c943518697202a0ec45648f6b15c10ec6351869707620dcc77f8a1b1a62237c65289511ffe1a5c3318da502c21a9c1848ff707490226447808891bf0c2475242a38d3a1a5c00382a30e4b3b5c7b58b108547169422586970cfe369432c81610545112e05780ab20662b32151c6a30d2e0a8c5948f6b16090a8e351869705460ec65468f6b15490a8e1b98eff143634c46528a231cf225447ff830905460e9670983b885471a8c35386a90d2e0ff481788cb122224d42338309111e02247b183db13420cdc1dd821301ba0a242ef87850a5e243c04b82419152213a044d0311ed62e62031c309000e018c5568a6915d229ac5758b2d176a2e041b9808910b6215c1fd83ff07fa223c5d98e2510561ee43d98a1b143240bc698892d1eaa3e44604851711520a8c076824106710a8e5748a69165a34c47aa83731f2230245d78aeb14d62ab41848b13070a0a8c81f8b9f0cd63ce2151cae9155a24044768cb9172216442f585ef135e114408a8fc100121c92044cb2d06e62e04184808901da31a477f8a1b1a620cdc19c83d7048337e477f8a1b19720dcc5748a69155a38ec2e58529196d02265c08b2d000e02247c38b9e83f304846b78f6881132c4c596837317022ba4556863d18d23ffc77f80891436198c698895103f221645ed8e1303730c2419b83b9076e039c0dc83a483f3198c34b8aeb14d62ba45348aad1fee1ad47ef8b90811318f4596837317022ba45348aad061231a47ff8eff1f62286c5108a1912a230ec496888f1766022442c8bdb18e21eb43d887bb175e2ec439381f9037240f20fcc95119720ec45f488cb026627040b586b9077a16440fc89ae811318f45898aeb14d62ba45348aad07f621541c280670d6a152c5c88121207e0dac0308bae80cf0ff41ff8cb9205e3c241d889011196302400683b513821ae42c885f1135e170438f8475094d018e184800700c6021c42d885707fe0ff40338acd15222cac59b8b270b2619944478b351c4a1ee481789891b6a0a8a033c85b07fa0ffc42b824106e2019c52e8add15422e2c5bf8dbf111e3ffc50d8a23171234c473c87b91bbe40bc6048ecd0cce1bba033c85b1e02019c5d486710cde0222120c85b10ae090452e8add15422e2c5bf8373111e2e243dc882b205e286c5118d311cf23d54225866919cd112e5508add14ba0a9642d83fd07fe215c3dc88cb12220c2476e8ef907b6))) (q (ReplayFast.packedGroup 6 0x2f6c3128b6f074a34c435a86b70b4a1a5c33f865b02c2196427a863d06e62bac5358ae914d22ab42db830907fa40bc46589b11222223c0ef8bb304822ec43ce867318120f6c0ca833501ba038c10985df113e11ac2cd8721092e1152120c67f0b4a090432c40d785963b5c34b82cb173e1ab435986b1176a035c28d8bae8a3b0c7c39788248a370dcc4158a1b1a62377c7aa8d2715d229a4556851b10b23bdc5d6451b943634c46ef8a231a422ba4556830907fa215448088cb11da0ed448881dd0a3227ac5d645198096362c0a080df022d035e2d18bb506e62ba45348aad06121cf444e8b6f009636fc7ff8a1b144234c46b38ddf0a322ec47b3851b10b2035c5d6451b95d229a455683fd205e240460483b5111e12a480e8bb28a332bac393882506420c7c50b84bb0c0e049c1af87650fbe1f8400d42cb976a19fc5d6818186e637ba044cbb5165a0dcc5758a6b15d22ab4184800710b6215c1fd83ff07fa1eb44478bb31c4a1ee43d9882b176240bc4808baf1436288450c8727076a33f46b3892d01122c4c1c282a50f922e7c5c88599030226ba151c1630c890a06322851d0c9506061ff83fd12020ed447680c5092a11443ae84a7098e1e0a044cbb5165a34c47aa8baf111e2ecc1b98a6b15d229a41848ddf026230240c08b9f0112178c44e8b6f009615c426a8f351e4102265da837314d22ab45c885990bd617bc4d784510896129c10981f71d0901a603185b7000e0a8c42d885707f61eb40448b3714fa29fc57f8ac115fa223c5e88e250f662f345e3872705962c741c282a517521f245cd8599050201a21d4c251142903ce41285d706420c7c2428a1480d3216c1ff83fd10ae1ee4465891103b61664817898911ca389418483a91c5601a41ec8219067603cc0058167202613fc4d389ad0c950a06184866907b6058c3228793136e0a044aa83ba875316641ff83fd119624448178edd1812272c4e4866712ba26b432285ef02ce3c22152c7270b4a19fc81f8181104a0c8418f82a5147d0b2e42b8007111e2f443d98bc71c4a2f343938a7f166e1eb4098818117520b2c2d1882506420c7c28c8a3e85970dc45e88afd06122e6c2cc83a9059608641768cc5128e25047158cfd125a3ab42f743a9861207647158dde85972e6c2cc812b10b62b0457e885717a21ee481787b314fa0ff41ff8ecd1812199c76789cb139222cc4ae8913135a17ac32184510f7e146c79041818e4e169433f88250cb20c8418f8511147d04c6393888f02621b642d1882506420c7c1d48a3e82631694393882506420c7c5f88a3e81af1f0476540898546215c3d6885b07fa0ffc1fd80630612001c0448acd1522223c59a8e250f721ecc59988cb166224443938131160a0e143768f6b01ae2ca459588290b32216c1ff8a1b059626b40ed81810cd21912376ca4f0dda1f2436c46ed8e4e293c56785a50cfe40fc4128321063e2754152cdf10a221b840bfc1cd0cbd04c6003888f166a389459988570f662cc43938a91149a2b343d685b7061236fc50d8a19125a0a9406b8b2b0dda163c2d189af165205fc09846ed9c4a2ccc42b87b316621c9c5488a4d159a1eb44128321063e275422181311652146625d860706be1d92098ca231cf228644968a211ace286c42d88570f7240bc4b487b31c4a0ffc2cc82cb135e17ac2f78efd0f7e044409886ed1f8a3d4206bc5a50cfe19646d288250a22035c18f89d4854b1c9c44782a50db2168c4128321063e27541d4cdf109761b7c3ae81d119161e0a152c7270b4a2094190831f17e22752044c0630546216c1fd800706e602241d485191056286c5118d311cf232947aa87430db20a9451e8a8d070a1f263078d888e870dcc4158a1b1a623d546528a231cf2216c1fd85a50cfe119c1528a8d0e860e146724519800e018c15180890752216c1fd90310a321b642d1860f1b5a0e146c445198b4a1462323cabf063e197c412872f121d146642d89b906e60ff41ff8eff143628645118cd51a6224b473c8ca51cfa3b9c8018519119624440ed856f8dee148c379451990ae14ec2a68d3b03b6242c47480c50ade1b3c78043a986e6216c1fe8dbf1ffe286c5108a231a6226b46b38e79194a377c7738d6f13721f2479c89ff205e302433386ef0a32190c32383a91e9e084c4d049ff8db2215c29d8d710dbe07444ff8ce70aa2223c5e249ff809640aa3e4c5a510b636fc5118e791dce0dcc50d8d311bbe32946938fff07fa0ffc42b89ff0d9e1b2c3e48f018f5a35c43e0888f15f62f2c5e28727104a0c8418f80230976006c6bac2530ec927fe33f8dbf144639e450c892d143634c41b9885b10ae0c242b789ff1b7e288c73c8ee706e636fc50d8d311bbe32946938fff07fa0ffc3e44d6f86e636fc50d8d311bbe32945118e79144233f47ff885710b61ee46ba8835807200f4131821d1561112e088889f0b3626bc0bfc4510bd502261b982a310b6018c2db8309000e05fc2258d6f01123ce441685991436286451189af1a6226b44968e79106a32942f585ef043a3c626b7c3731ade20ac50d8a231a6239e46528f55054b3b9c1524d6f951a3dac3a1444b86e6216c1fe8857000e36fc7ff8a1b1442288c6988cfd1ace39e46528ddf1dce112c79c8f0119ce012c8158f5b1add3c066df8a231cf23b9c1b98a1b1a62377c7ff85b7098e) (q (ReplayFast.packedGroup 6 0x2f445e387b314663244518812d1736164412c89ae811f2e2c5608a7d146e39e451889ad0612023c5d485930cca3e2c4d7408f8e7a2c7431e80d717362e2c5198c11011e065633880ef1c1d035e57f8a7f032a266c81f408f963a2e2c57e8ac114fa2cdc51b8e7914622544519895d128a0c245cd85910bd63e544d78451021e023c06b813320420a8c1ec821907760cec1418c2485473e04071408f898e15d402c863100061bda045c069000e018c6ab8b8b15fa2b0453e8b37146e39e451889ad146625141848f910116021c5d485930cca25c44d786431f0a1912045c00700c601a46ab8309166e2e2c519808b011e2c743518b9b0d2e324412e900904b604b40cac121070a16ac57f8a7f032a40fc3038c1906d2102c7e9419582420c8418f860709762852079c7110e8d022e59b8b8b0c7a223c5e88a33128a3e44648830901e62f1c3d9808b163a04b40ca8b9a825b0e145e38121025a09663898bbe825b16ac57f87450e8e1254119860706d20dac36786cb06420c7c205812c832b0c2451989451f22022c6628afd158229f451b8e79146225444ae85910bd63e5425180e30cc619bc7c0884f1ba640bc1eb88ff20420ee2045cafd158229f451b8e791466251460880ed066e0ce41eb808b032a37e46e14195996e16e42b986ee81e72cdc5c5888f17a20c240478b1d17162cdc51989451f22331457e8aff14fe29f451b8e7912ba03cc02c8b79185a15d43318f810dee24340ed81ab035e0e147ca8b9b0b5640fc7de812108163a1c7eb865b06d21b2c190831f025b006c50a40f3963a1cf451989451f22331457e8ac114fa28c418484c7131a2e6c2c88eeb1466257451885910bd6240c4d78f8108a2035e4868973025a129a047ca33128a03b40ca408b8b96171c3378cb680d3018c51988b3128a0c24003808b0d2e1a743518069166e2ea45cd85a50cfe403c32d888f02560dc466f8bd117b6177c305846b16f215d4790406980c628cc66a8dbf01161a8c34e8945061201a480c8b0516562ca43078bda8117018c18480070116035c5d4808f01e62f1c4478bd104b21e9c5df4259963a2bf45608a7d146226b45198c9117a21ecc1518f33135e053c12c87130cce23344fc87aa8547205c2cc87451736125445a4259946e39e451889ad146626bc0a78645130e1c7c38e816702ca2fdc37a40f3800e223c0478b1d14fe2cdc0038bd101e62e6c2d18fbb00b2183c1c281210f9210ac0ae40f381e62ea20a7c669054503ce51883090b3226bc388873d163a2bf45608aff14fe29f451b8e7912a228cc4ae85ef0bd6043c228814f06de0b2c12c80f316f215d47ad81df09361bdc0d781db1216243447488d1022a0ff40048fae81e718940794259946e39e451889ad0cc60a8c12c42cb904616a42d383a906d109663318dc70542038a11ac79b1799053e519895d0b3217ac2f78a371cf22514662814f01c6199c604890d12e604b425385750a7a1bda096ca371cf228cc4ae808d1b75038e37986ef035e076c2b98f10811f2ea459b8007111e023c5e38309146625141b88ddf198a2f443d980e30b4604ac57e8a7d146e39e451889ad1922118c11a8b790c160b2c3318ecf0dde08e4606898681c72f4457e8ac114fa28d45028a3312ba28c45cd85990bde26bc08881130e3e1c740718c0105d6374c2b98800811f2f4459b8a33128a0dc46628aff025601546ef8ba915fa29f42db83090e7a023c2d1812d16f208d61b885b7146e39e451988b3128a012c2ba8f5b1e421bbc464846b0cc625ac2ef848101ba3a7a096ca7f0aa212d444e860b03a2049436f85570aca3b4454b8a151852382a047cbd1146625141b88cc51bbe2bf45608a7d146e39e44ae826114620c245cd85990bde26bc2f5811102261144071808f05d62384109823504bd038e5e8837102562bf45608a7d146e39e451989451d9e3b3433386f71ba604b47e58c0081af355c031406980d2018a045c00700c6355c59b888f17a2022c58e867f0b4a28dc73c8a35140a28cc6488463074602245cd80e3178e1ecc06b83a516f215d424f880104b21d2a1d2c6250597175c2358de7177d035e58e8afd14fa169431e85b71466251418482cb16f215d424f8a33128a331451b8e7912ba053c06b86f7035e17ca165c6250bb603740cace9f177d038e0448afd14fa2cdc31e85b717a2038c0ca8b790aea30b440082ed0a56077c4c9419595fe169433f84670c4a06542ed85d701e6196412080f9090a1cac04e890e83bf15d4616818d0ded065623386250bb603cc07c8aba81af035c81640e3870a022457f85a50cfe119c3d687b101c62f342068727048237c4370414f946e39e4519894506120f6c46f814f066d038e57f85a50cfe119c3d687b1054a2f32045c00700c6355c2db863d166e0dc44478a33128a33146ef812b0b4a19fc2338a371cf228c44a8808b198a2bf457f8a7d0612038c42783d711520ee428b900081172f440958afd14fa022c0eb8ecf0dee15cc4c940e395fa29f42db83fd1d9e035e2958992811319fc2d2860f0bb603e408085d708ce3dac36581210c06115c323804680d328cc1b988b080c7001c0318069165a2ed4044869701ae2c4c0718f6b1dad038e5898b2d0c7a038c307872481c72cb45c885a50d2e19fc32d816116260dcc1848fff1dfe286c50c8d3112a2) (ReplayFast.packedGroup 6 0x216c1fe83ff0b2226bc2f58451094e1efc4bc80a9015a24947a9425d86e2377c1848ca3198a08747e6833901da2a8412e479d8d123c2c3a5cf251b8117a64658be913821ae42c98c0908ea19ac2e042a58e4e0a9228cc6151c85112e2a0854b09a90f7e6ef804b198a1adc35a83df10b21eec4658be91222035c0ee85710bd205021efcf3b0ae214a47904331892a0a963c1875c83ef34c41b983090096377c06b81dd0ae2050428c84d50896179c10989af03ee098a0dcc89100c104ce4808fcf17d224d40998f5506e60c242c88f91037224246048fe906120cc4073826302d607dc76d40678d5a1ad46988cb906123e447fb8c2100cd09763d28f3a83171d1440b85ea81cb25ac4644061800e222c03040898f4a3022030c13716a2001c04480e5169e2d1459f8b21105228646588a211876359c5688a9514a2223c5a6818b0d2e1a743518b43168216ac12e8b0700c221643d98b4902420a9425e8606854b2b4c5298385207e103481440618b561a5c5698a5307f621541c28121207e181c1b58b49092a018212ecb450aea131c095804b0c763a4c26a418b8aea20a45118e79143232c45108cfd1eb230b442d88570ce209743dc8f3b05da0ab476240e5826e2d3c5a28089167e2c845a88007167a03941b78377111e2c1c5a688291432288c4968cb11cf2062c5838ad1152a2b4c529885b10ae0fec1ff83fd0f661ee477a8b4912022d0c81f88ed16823e54062811500161efa072c137167a2d3c5a28089167e2d44003882d143628645118cb9125a32c473c80e5160e0a944478b4d07be062e34b869d0d46062a1efcb07070a0ff41ff83fb15a22a545698a5114a6215c77a87b30f722d0c5a4902f12022d1c81f88ed16821e9c2c880c51f02170422287be854b216c6ad86970d3a062e5a08b430b560f7a072c137169e2d140448b3f16a2001c4168a1919622c844478b4d054a2d1c07287a510b21e9c3518b410d4e2b4454a902f07fa1a745a185ab0d5220b450d8cb914a23f24604821501d6062c7f840e58d3a2d0c3518b410b561a9c354882d143632e45688a9514a221543dd8ff301c919ce38f82370e8d0a964168a231cf228646588ad1152a294442d885707fe0ff43dc8be9168e1e9c7c08e5a811304dc5a78b21168a02244148a19196228846b384c716a2001c1d1888f169a1e0c2ba82a5160e1eac3ce42a5968a15d45a8812b00963c8426a846b092a0a9434b869d08aa1d2a152c8571c4a1eb43d98b4b1a322d22120c5d702631164297848c811304dc5a78829026e001c4478b4d168a2d441d18a1b1432288c4d68cb11cf204c4583824101122c1c5a88ad1152a2b4c5298b4510b6215c71283fb07fe0ff43d687b30f722d2c1c28b49054a1bcc5a187c91cce2d042cc814e848304dc0988b07143232c40038b4f111e2d345a8867310ae1fe43d54131826e001c59e888f169a2d145a8812b0262230434b869d0d4611545a18b410cfe0902460ca231cf228646588e5b10ad04c609b8b3d168a2d4433181310d2e1a74351845516862d04120c65b0c16337c2404131943232c409b8007168e223c5a68b5115a22a545698a5114a62d1442d88571c4a0ffc1fe87ad0f661ee45a58be9169204c41208b430cd2199c458c7a718111eae09b8829144639e450c8cb1160e2a545a28b510ce609723cece4701131a743518b4301122d023a5cb430cfe196c66f85de8e8730e45a14673826e2d148138b5084bb216c42b86f707fe0ff43dc818d04b904de003888b026d191e46088c885470a8c267413780c62ce45808ac515022edc5ea8373026e2e3477f8a1b1e0a2f0228dc6ef03661be209bc007111e04da162c497075106064748c01092e031209bc06316722f541b98b01158a2edc1848bd31056286c5108a23140a33f473c81370d2e11545e0821d1b8206041ed86630cfe3b5c5d586470d361a7c5bd85750df219cc73382eb058a200209bc06317aa2ce41b98bd31056286c6988a190b6e2b145408bb7061204dc58f8bc1043a370419c83db0a7a2eac3a181810cc6391c5bd86250a3621a40b387170e323ca23a1c92d0b6e2b14540858f0b4624245ce87170e321c968098f28826f018c59c8bd506e62f4c4158a1b1a623d545118e79144233f45628a81176e0c246ef8bc1043a0ce40c086630de61bbc0eb813705960bac13347218f362f3a376c5a30c16175a339c4550d2e018c5ea8b3906e62f4c4158a211ace33f450d8d3116022b145408bb706122f0410e853d1dae2eac34d864716f615d47628f2105d611dc06b8be88c8f182c44e88690e262f2229ec67f0301146e4d68d31043a0ce406e8481175619142c78f748903169433f85da88c70dc46d744558b46169476b44538f8a12744ed8d708753166c2f543a5815a2002165c0af1d990a8e496897a85071254062425d9dce399c37b425b8be608664d58d671d4905fe2c885ea825b1db46a340038dee043c00140d786e2377c6628c08811f075c48f4063800e222c031408b88ae1364246408782fe1962034c89f205d018e0318a3319aa01a45968eff176901a60318a331922001c0348d57166e2e2c045836f06e22c74447808f0d46021c7cd825d1736096c06b812c811f2f445c5808f163a2b0453e8a371cf228c44d68a3318220c2410c8ba90b2619944d7814f0c86191461084528433)))) (q (q (ReplayFast.packedGroup 6 0x3b446f821d067225044a4894b19623334512885b0d2e1c143318eff0b8a164c33d8ba891bf226406a8bbf14de237c77f47ab8b12226406a83710f562e2c52f882b11bf2864658885b10b21a5c3d6870511be20424cdc4890dd9265e00c801b008501a624b849b00d1264e0f4815e931b1ac46b8490b86e63702470c7cb0ebd224e01880350bc1084e0dc8061042606023cec61f1941084e184879d11c2084c309862d07ae224c736890b1496298c1d684630b221d9c4a0890914de1c4c539490b87e6224c347884691c31e744708893108d1efe23585d68f3b224c4244213912632820c0c1b900c21efc3ce818115fe29fc4468d98830322341eb83ff06120dcc77f8fff1b82286c50c8d31125a328c19a83370426242c63480ed01ce2ac45378aed15de2c541f988a90c5618540f4868f0a2e161c5b88b930e16374c34b8180929f02bc05484d715b1242e68188e18d121a3433d81ad14be22a246fc3010d1d1efe0dc830900c21efc46f8a7f15fe22343ce83d711521a342c387050e1e1a5c21781e910222c743d68cf708c5237e3ce830906e60f5c3a58dc1111a03545378b1507e6237c0f4868f0b0e1c3a46fc8a9005e00c452581e9070a057a466cf3b205e149c7f085c6915f164c32247bf80c21efc56f8a5f14751efe0dc80610f572234647479d911a21220eec8eb121a045c0ee813c8e9703b46df870d987e0cda375c7b9093628e2362c029004e1bac651900714911ae641585911835080e1c28f7e837301840278203037117a66668914837322240dc425d8b222c9a101c04f00c2097410145718b4a19e42ed425d912e1a5c372853d0c2609746c98a631b3115063cd8b9684bb14f4314861f0c5a225c34b86ad04ba15041b88a4b0bd115062a085711292333435c8a4b1b311ae66cc8a5f14b617de2c880ed1f4d17a66c68b108b7b22bc35c45718a8215c410e83d7134115c66cc884b0cf6299a2a0ca6f1b31112e22f855b097d080e027806103ee225c184844b146625142a082031b3115064a2830914de087429e862d0c3e292c52f8371188d14f644b8ca08897225c184885b1cda366452d8a6f043a3284316861f0c26292c52f8a6306e203b423c894e87bf32fc2e3420384060354316861f15962b7c7928462854b215c71287b3178507de44b86291941019e1ec8336809f013c03380608373293c5678d9881131b143608f7880cf293c5678a3a809f013c0dc806111be01840fb88cd00b2019c1b9882b144233f441a835b143232c41418d67143634c465c853d0ae2022442c83ff07be1c3435882a487bf3d541b9830919461b947c885e90a82152c22584cf009611e458a851917250a961b9853d0e9502261b9882b143634c429e8a2119fa20d41ad8a1919620a0c7aa8309194632e469386e50a9e0a9435983df06e620ac5108cfd06b6286c6988f550612328c5c18aa11b822fa41ed8088854b14f41b985bd130e0a945d045bd930e2dfa2b8c3091a62328c6938a9d16e22da410e87a5067216f43df89ae8a7b0dcc3ce43a5815e0e921efcf910bd10a0e1fe81338f762162033c6e502660dcc4158a2119fa0d6c3568a1b1a623d541848ca31446348450c8cb1125a359c4a88a3d14b629bc533821d1b8214f41ef833907b6297c03380e71f722162099c6970d5a0974372813319c60a0a1adcfcd043a2bb2141c6970d5a09741b9882b143632e469388e105060a9610e8dc112ae3f0a141cd8d174104ce35683731056286c6988309153a2b645b68b711bb208745b4833901da04ca12ec0b3016e2b9c33d870a83ef0184466805906e620ac50d8a21143234c467e8d671962216c42b8e250f5a1ecc3dc828303ee15c412e80b3016e0d6c5718af30e1617dc152425d8ae201643c1825d0c123cf22b8c05901aa1e0c12e85b7131a338a12ecf5506e60c24651870d1f2215c410e825d0f4a3f3479d8a8d0a322a922b8cb7115622bb477c8f3b092a15c423a84ce8e1b2df45c1825d0a322c320fbc3731056286465888570f72216c1fe83ff1c4a0c2450d8d311946288c690892d1442359c67e86e516ea2e5c55c8af50a322fa446889011632242c47681f685070dcc3ce878306e620ac50c8cb110ae1ee43d987ad10b60ff41ff8e25125a288467e8a1b1a6232e418482830b221eac7ca85eb0076125424b8ef9043a09747e68fc085070dcc4158a191962215c3dc87b30f5a216c1fe83ff125a288467e8a1b1a622b745508f49170a2e0c48082a504ba23b414140d581aa1c324c6c031006a297c34485e081ab02cc05b80d50e1d1efe38b87190f7d25c634485a30bb514660f48518809f06e403088df009e29fc57f8d98809f0dcc4158a1b1a623d541848ca3144233f469384c700c225c47c8898d043a1e947e68339181203b42de88bf135e013c38b871904c600f43df498d94de2bbc6cc49878cf6211a46bc5930612039c0b388d68e1b02cc05b870c92e30dcc7b98f0b1705249601f803b0be104ce1b9882b143634c47aa830919462864658892d00ce04cc481c7b110b123fe7df8ae482671ab435a86b706e620ac50d8d311eaa0c246518a19196224b45108cfd12a232e403388590f7604ca3a5cb7f170619ec3a548e19b1a2dfa46fca7b15f628ea466caff14fe28ea460c06b132d1f2618483db1ff51efe1848cc51f220ce46018dd28f57) (q (ReplayFast.packedGroup 6 0x366450d8d31060e00c40178a6f194a275410e833506720f5c0768a4b191e07a421d835d02a9323e00a80130022214c0038c8e994b00bc0198ca49b330054009801106b220a450a4d9383a607341e84d8b80e601dc6228d890da21a526c4c6c7188935be436886f0fb61f6436480a49a7f1d2c4fe4cf7904600d40188015002600442ef867f0d12274434e8a6a994b0c0c13f4c5b9f2a298a1acc35919492fe63098ac7912e34d227ac21d148a28f401287a509ea318a4efc7170e3230021acc88b06b1255e10e8fd506710d664ef883b06b22fe452f8a6f1072185c1b780150022004c30d89fd01da296c23c8957158e0e2c5274ac794b60c1c1efc21d07bd277e53789df14b60044009801506b22fe452f85e308f23e740768ac706de0dc441e8a4f0c261dd4535802318b633da69dc5970b2a28e267bc5750b96267c65c8d671392135c09c86f899cf1a5c65fce7b15050f7e23c8c630672205c1ef4cbd802a004c00887670eea27d46f389d4958f277c52d835917f2297c23c8011002600541838ac7196e27f407688471092198c1eb8cbd0b95255e18389e113c633344a5833712ae172a65bc61b18530e8441e4ac793be296c1ac8bf914be00440098015060e275410e8ac713c6252c6d44ac7843a11e41838c63102e211c424866307ae30a24efc3590c2e3282375c031005e402a27ac7170e322fea1dfc86f15050d661ac8889108e0d644448a63002a004c00886630d12297c27a8a6f077e283c3148eed13ea1c4c00a801300220e3465b89fc877f0d643448a5f14c622240088015002619ec4e884f514de164433184790b82266449683bf10721bec67386ad15060d5c43743bf94c60d643448a5f09ea29bc33186eb0d2e0efa375c4f50cc6298c1ac868914be16444448011002a004c33d89d114de11e43758a730ede275456387151422277c54186ad077f0efc1c68a4a958f245c10e8849067e294a375c59108f217044cc8c670e26127c60e87450d5a1eb44358a8289eb298c1ac868914be004400a80130cf627443318889107a18b431486fb13fa296c537883b077e1ab41e4cd8515050efe2c884790b82267c6b38cfd002a004c0088c1d14e61dbc3b3831513aa008c505804b1e420dc410e87ff04cd0d661ac8cc906b2298c1df8a8314d6004400980150792306c33184f514be16443758023197e29cc68c8a5b185a272c4ae85eb092a33dc5638a6e9a331db4681c88b107532fe5358015002600440118a5f07921c04507862f13fa29bc3898cb68e03164438046eb94be0f24443883b0ee629bc5638a5a89eb0d641df8a8314c629ac0088013002a0f2460d86630cfe188c31389d114b627f42cc8cbf0dd627d46db89a712ba26b4519864309ea208400a80130022215c3d687bd0f222842375c5990792291451e80150026004467b87670ede29bc01189d50aea30b4375804b139627244e388b312ba26b46588f211bda17bc3218d5b10ae389423b811305a23b8a67bc3c910420054009801110761d7444387ad1a7e008a65fc011002a004c1df8a83005e00cc25f84c30ab6158c18a831d1416295c7388a77197e237c0314cbf802a004c008876714de328e3cd802286b3298c5358011002600541e48c1b060e208c4108cbf0cfe36b431189d1106e296c2cc8a6f19ce269c4d787130e2a29cc5088ca3097e1f7c1ac875e99cf36dc2f58a73092a328a65fca5f0b220dbc3318307002a004c008838d13fa29bc18a8a0b19820e2c10e89d4996f16441838915199a3714652c31514a52b1e2c880150026004460e847914e617043b38cb91f5a008a1dfca63183600541df8875104601cc03b840f10da159456387e9014a1b4c0e886951b5a188c25f8ca310761d4c1b54ca390420d6441b8760958f0044009801510ea103c43687ad14c6306c1df8a6b0792208c039807713ea2b1c36989d10d2a16646d6862314b6127c53787131d112b1e53180150022004c4fa8c1b077e2b1c43a840f10da159453583c9060e00d40178077014a1b6c3ed87e505c619fc2c68a7714be1c6c2c889af0eae269c24f8f95141e043c27684eb106e0daa1dfc875183e21bc17283bf0fce107c05243bf877e307c53583c90cc60c1c4118073002a004c03b801113ea32944e886950b3236b43118a5b093e36dc4ae89cb185a29ec3e68a770e361d5a1dfc87510de0efc42443c99046005400980110d2e1a8c34c8a8313a221d460f886f05ca329420d83c919460292652cc1f10ea21bc1728823148e01d40398077083e02945ec8ca38abe1982647c31d13a531a63ed8c65883a21b261fc69710dd30a619a8cbf0b81309623d847317f5306e4458846981b157432f4c07806200bc0f0811d02a9300e018802f06d6055417181e101492fe6411860d1b592fde081834e97e317c474d87488e831d0426a4bdb8942128c5f543f987ee0fe403f4ae79092211c1fb83f918c92aee2c98f40952f16440768cbd0b8d0b1e1e782b507a90a1e16381f3050d299e40c8334949b10641e64a4995d6006400b8a169473085c5fc4a258bc61d24119836506d2107c09449ff9aba21641198e4e93f31c9c7c149eb8e320c2c4d749db87020d924dbc03f181226da4e0c8811e3d1b0e44286c293731ca43958a10936f152c0df8be891bf092c1c5827a8f571c6c603458991320dc418485890f56) (ReplayFast.packedGroup 6 0x19e3d683b10cc60d5c5358d99144639e400a801300220c5418e8a57067e008c4108e4f1506018403387b3143e29cc67b8d37185a1dc450743b187620d5c5358d99143232c4008801500260c7452b831514160cfc0118359142a20845228a3d18060dcc5278e4d1c9e2a0c7158cef0f661ee4539824b1a6e1d943b884952082296a677cc031c9a393c5418d99143232c46778dd49c9b0ec45258c0306de004400a8013180e0c545058359142a0dcc527882308ce297c6cc8a19125a1eb46ea86970aca316c6f680a49bab291c039807500ee004400a8013063a0ec4525836f180e2f641ab8a6b06b228544118e7b0cb62a0c71b89d098070ec4525882308ce297c6cc8a19125a37545418e4d18b6393c1c28e7b081e15946014e4f90f638fa62dc10f0242316a726cdd519cd392e34b8e7a9bab0ec4525882308ce297c1ab8a6b1b3228646588015002600441ac8a15062a282c18e8a57067e291c03a807300ee214c0278389180e2f640338e371baa215a033c011002a004c18e8a5706ae29ac6cc8a19196238ac19f802305060c545058a1b1a621ee40338a6e8763208c2338a5f1b32286c6988015002600441ac8a15062a282c183837501da0ec2715c3ff1d4d0d5e1ab83bf9122211a1abc8911c56292c018802f06ae043c1c281e902a90d5e6cc8e2b149628644968011002a004c33d89d106ae297c018802f070a14640f48a6302aa057c7ca835d0df61ab41df4e2b86ae297c00a801300220d6450a831514160dd407688311a9a37be00a80130022198c33d89d11b5f164c2e24c9b9e36296a46bc891109123364488c9a80cf291451e8be911a20054009801100ce0cfc0118307148a28f40128fc50f4e1e944848dd31fc203bc10b833887870f0c14d40c9802a01dc2ae864f0a25019e00a801300220d6450a80c910622864496806710f639ec20786971bde21b453185650b3a17bc087811114960e146014067802200540098359142a235c53580c9067e008c4188a191962286c6988cb9062a282c18e8a5700120c1c5228a3d004a2a0c0318daf13ea31c43d988570d4e33dc52f80e718423e4403388cc9b5f004400a801307060d6450a88d714d6032419f802310622884502831d104201d40178033049609ec13a877105d20be45378a5b053615d4400879b1b5d37be008801500260d6450a88d701920cfc0118831143232c418a8a0b063a295c41086971bde2a0c031885710b60e0c3d687b307f629cc12587650bfa0daa6f7c011002a004c1ac8a15019220c450d830710f6103c36b86d50d9a21b405289d10fd21f942d089f5141a29da6ddc7e90149235e0648015002600441ac8a1512420d5c52f80150022004c46b89fd062a282c06f80c9060e32e46988c21066e198c1eb8c839122212a46bc0c9002a004c0088359142a0c54505831d14ae208c523807500e600c40178077070a07a4603851902be05545ec8a630c42043c2ce882f14be286c50c8a2301ce235c65c892d1c1e274464185ee8193004400a80130192291c039807500ee0c741b78359142a0c5450583751496301c5ec8a57104600c401788291bde286c50c8a2314d632e4496861503d21884531815514be043c61088d71b763e526eacdd513a137be523807300ea01dc008801500260c741b78359142a0c5450583751496301c5ec8373149e208c018802f006620a450c892d1bde0554087812106be0d7453182750b3a17bc17c86970d321a8c05289d1150619842af88729bdf288c73c8a1b197203241b78013002a00441ac8a15062a282c1ba8a4b180e0dcc527833f0046208c01a803103aa052c6f680a51bde287c2ef86250cc6296c2ba86f89bdf291c039807500ee004400a8013063a0dbc1ac8a15062a282c1ba8a4b180e2f644118c210cc619944e88c0d0cb537b6123840b06d50326523807300ea01dc008801500260c741b78359142a0c5450583751496301c5ec8a57060e208c01a8031005e17740ad86eb14be043c531859701ce20a450d8a19144632e4064892d11ae383c8028dbb93a2320e3318dd486af208c01a80310d12177a19fc88f19060dbc00a801300220d6450a8307067e2a0c1ab87d30fb61f643e689f5014a29dc38d841310de1b5c3698a6313a216645f3435786ae21b219fc33f108d22863e588a09b1732e44d787330b8134fe19c8c8f8e72172a19fc015002600441ac8a1519060dbc6478a5f060e21241eb833f14160e1469f4d6f83b21be2647cc830d12214c4248c81067e295c1c180069907004c00a8011062a323c50f8c8315060d6450a80350062208c2ef866319ee1a2453588291432288c6588e7910b61bcc1fd81d5087e10ec18183e7000e295a641c40f0062004400a801306b2285418a8a0b060e00bc436886f0fa61f6c3ec87cd13ea029453b871b038e1b5c36981d114c627440aa859913fa24241ba8c82991f323c54185b700e601dc4238d8b081e39ec4368d6f0fb61a5436980a4991f0054009801106b2285418a8a0b104201d401780331b32288461d8c8f06e6293c1818dbb194936be7258a10991f004c00880151b32288461d882100ea00bc0198c8f1b5e0c0c6ddc76b14de09d44fa82330e262b0c3a38a110f5a1e4c16d8e4c9b5f004c0088015062a282c6cc8a1b13aa34c41838a6f1b5308746d44c8f8026004400a83151416))) (q (q (ReplayFast.packedGroup 6 0x5400980110192287c5178a15182a27d44148a2118760dbc46f8a0b06e6293c389802f00660dd452583c9086a09d41198749092a288c73c8aa714d600d4018815f0dd6224c0ea8a630cc6127c37c89a9141d10d6018802f060610d4601815e982b0dbc00a80130022032450f8a2f142a237c5058373149e0dd45258aa700ce38242078d571dc50f2600a80130022032450f8a2f142a0dbc46f8a0b06ea292c1b98a4f14de00bc0198713105228845118c3b1cf20f24312860f1806296c5318303093e305413a43c98022005400980c9143e28bc50a836f11be282c1b98a4f06ea292c5538a6b006200bc0af86eb1126075453186630de61a5c35183c8980729bc389873d005e00cc312860f14b61dec531849f182a09ea553c6211d0928be1b780150026004446f8a0b13fe27f41b88a4f0a323a4c4fa802311161e74512ca6f19de298c38989ff0026004400a806714d635cc3118a5b093e396c4e885990d323a242f587b313562a0c61d8a2493ff222c78642ad881e3b8a064c36f14de019c00a80130022032453f88df14160ab44f38a31145e2a0c55389fd06e2293c28c8e9313ea008c3d989fe954f28bc54182ad1462269c0648a7f06de00540098011154e0fec6018a6b1ab6289c77ac61b0dd53b8e2018a5714d6004c008801514163c6409b4aa786de019c1b3810f0242298c7f38c0314d528be15689a706de032453f8067081e22041b3810f145e04845538a62945f0dbc033840f06ca0d9c44080130022005446f8a0b00e627f41b88a4f1dc609b421f81c3025228bc0f542ad8026004400a836f019229fc46f8a0b1e162a0c77a89fd06e20ab45274ef586de019c20783651102301c156886d1b77004c6dd8ef4855b22041568cf89e3715940524f0b90a6004c008801506de032453f88df14163c2c4ea83711496300c0318ec713a53c2e0648a7f06de0ab46814ee386de30fe440883a954f30fc7ca48df80ce2a9a31bc02f006609ec1198a6f002a004c00880231aba3b8a156ca6f002a0044009851913ea1c4c65c8d2706de019c5228a3d004a1dd43bc802314b611e463182ad0f4a2a9c5058217065e172c2e386631f12211c6e988890ce229aa28cc02f00660d2e3b788de819320a450d80c914d618dc5258a1919623c2c1b7801300220054019806700620d2c5058373149e32e46938a6f148a28f40128f190a32206440d830d06160ca4195873b0b8a14ac23986711146232467b87a700453c66603806700e60054009801107f6103c201840b150605ec052885b1ab6216434e8a2713a2048467a836914ee092c3de89f49e1718dc525836f002a004c008835714160dcc52783e714ae0c24210c519005e00cc211842106c209d228cca6f00ce005400980111c120d9c4fa81210e26298c2c889ae8193286449688270b6e0dbc0338031002a004c00880331e1629ec06489f50a3227f41ba8f1081930dbc0648a4f0ed63292785c92d06de019c00a801300223c2c5398f191c1203244ea4f19925a32c41b7806700620054009801100660fec207840b081a2a0c05288590f5a1ec450887271e320d8412589d506e60ddc5298a4b08420d2a78cc06706d21d940878495097a298c2f8c5910be13c461a88a529e17209c2db836f002a004c008851913fa18de1ba835714a514660178519132618ac31b4f098c56264a782c6591e0315943c841b3836206cc42d4eff90e6200c4374efd870a04846874ef985c2095277ac2e304a93bb612a836c9dd7220c71f4db987ae0f9c4d08a568193019c1b78373019118de52f8a5b006200bc53186370c62164424f81e91b7217c2771c40f150515e629f85789dbb0fa41a949319262274276dc57510013b3e43a88489d97183c8124ead8a961d126ddc7e71b75126e35a849b0bd53a9e3b7883e9d3704f40ea870892af03b44ab4c038c5a300a749c77519493a161cd8992868b0d142f84e7d911e2122736ca5f0022005400989d10b26198c6da4e5b806a00c4727c67f1c9b16942ef4dd58d3a216c32283fb02c20f3a6d6c0ed148a00946da85c70326149c6ccc3dd115a25626bec737135d33de4478d7c809f005400980111416013c5414cef8c1a326e2d18dac98070e7c4c94a97802a004c00886130c5a18a453189fd14b611e454b4993806200bc4c94421806200bc212842102a9242e028813e8763242450c435987ce0f321abc067006200cc19fc3f106a503265538a5280cf0ec4331835714d636645118e79002a004c0088359142a0c54505831d14ae0cfc03a806710f639ec2078e4f0d2e1bcc0ea80c913aa2f6421e83d7121629ba5ecc2d9060903261ab8a6b1b32288c73c83b10cc6004400a801300ce39ec34b86f303aa0324207887b063a0cfc011882100ea0e0c21f82f9053629bc3cd87971421019e00880150026019c1d8866306ae29ac6cc8a191962286c6988cb906b2285418a8a0b063a295c1838a45147a0094541806110b238dc42b89d10d2e33dc3518a5f144e2f644fe837501da377c3a585cb07b23dda5ecc383063a208c523807500e601dc603812117b237b430386610ab60292033c35714d6366450c8cb11442359c008801500260c7452b831514160cfc0118359142a20845228a3d0f5a019c1ba8373149e393c54182831c561ecc3dc88d114e622f41258d37009a1d943b884951935) (ReplayFast.packedGroup 6 0x297c53181290b2203b468785c714ae0c246be83388063224400a8011002627f41ab8a0b000e03240338031006a02941b3810f025225c452f80ed1bde3a6a052c8910026004400a83571416102c052857d0e0a1a2433d8e6c806b1a5c01a82ad87f6216a01ac067006a00bc008836706ca04a42fe86c109d6029437f82d5087d06160038c0703ba3c240c241dd80ce103c73d887b06ca21b41718f1a830b29ac0098011002a0d5c0338a831dc60d9c087812114c618dc7f389d100ef396c50f4007819200c401780150026004452d8077142a20c450c892d030a297c0038a6303ba29ac31886c31496056c0878c5b1fce339a0eec18514be29bc00a8013002201dc50a80c91062286c0038a63143224b4018802f03ba07a40aa810f18b61a5c46f8a0b1cf62a0c31b89d1119a0f5c1f38a57061237042108a4e83bb061452f8a6f14b611e400a8013002201dc50a80c91062286c65c800714c616442e38067006200cc4fe80ed1e21001e52d818514be001c00a8013002201dc50a8067006200cc15686eb13fa132c54186c31e2229ac2f18a6f08f203244188a1b19720054009801101da07742e3810f0b2624c2361ca6f08f203244188a1b1972349c5228a3d002a004c012801106ae282c07685cb0b8e14ac33888171a76318a265c06700e6103c1b38365024e119c0f5887b10da10fc1368dba88cf103c36142ad94b6061452f80150026004403b8a1500ce0ab41b3810f024227f431d86e508ce1b0c54144678bc6019c01880331e2207765378479019220c45118d21143232c450d8cb91a4e291401280ed0b96171c09e852b102e165c0d9818d18c6077410f8c08855b29bc52d8a5f08f2032400a8013002228544188a191962286c65c807307f6100c206840f02f62a0c42d869706ae282c15689d10b56196c33d8ee30c750ab62c9869d0b8e29ac0768615149506160648007002a004c0088077142a20c45118e79143232c41568c9b0c1229ac23383fb081e2a0c42d869d0309119e64d860914d60054008801312ce168c46f8a5b00ce01cc1b38365024e17e40f584cb1506396c23389d102fa198c34e8a2b185a295c53d8061111e0f92265c06713c60d92156c8df01920054009801100ee28544188a191962019c26589931352043c15683669353132c4c98a6b180e0054009801100ee285453180c9000e20c450c892d00ce20cc541840f06ca0f244d489d0932718844c949a9881e00540098011142a296c4f186970da23774052825314e5132e00a8013002201dc50a8a63019220c450c892d0996043c54d89a893c721bc43988830ea61dea4d4ccbf106700540098011030a18de2cc8a2e89970054009801100ee28540648831143232c4033836707f6103c5418893030b396c4e84077800e296c0648067002a004c00888df1416132c03b8a1f19de27fc6b98833030a14642a38d0f06ce295c20781368a8f01d4009801102520d8404f81c304aa10fc3b383048a33019c00884f586ca0da42068128830b005400980110a323a4c4fa8a25004501de5358a6f0026004400a88df141611e403b89d5043a061427a89e113c633344a585c10cc6222c6dc884a89eb29bc23c80150026004465e83df004603bc07387a709e901de53785b714d6004c008801511be282c523807300ee146474989f50046222c2ba8ec714ae0c2442386630d2a3e7c2c8849f1339132e00a80110026237c50588970f3a297c5378ec7107a295c184884907ae2a5a1efc21d07be20646314007800e340c53f418594de004c008801511be282c40d859112ae289c77a8a4a800f296c0648a6f00ce00bc00a8013002200cc4188a211876001c527827b048e092c652823313ea008c6ae8c4b0e2618dc541849f0e8e0d9c51387ad024e029436a8872800f019c01880331e22296c0c280c9106228646588a211ace33f450d8d270a8e29bc10e832704ae296c03389f914ee223c2658a73000e0d9c1b2823304a6097c1748eb9087e070c0524007864e100c205840d081e295c05287d51352001a265ca6f00ce132c119836507f6103c5418c038f7a21624fcc011002a004c5378a5b08f2287c12b806713f227d460183650466132e62584cb04c5300e201840b081a103c52b80a500c21f3c44c89a893f3296c00a87cb0e4e27e43af823304be098c174804b1b9e292c4b3c60f0dd5151e537821d002a004c008873b193e1c4438a8a7314221f2c4fc875f092a08cc267825f0ad20ba4407418584ae03245378831143626b46988d27002a004c00880231806287c46f8a0b043a1e6c3d287a71cb60614237c46f0e2e1cea0c2c011002a004c4e88a0b147a009460a8e8506720cf440d830d061606140c986450c92228c2a389669d0b01cc00a80130022063c07489a11496274c6038d0b82fa28aa60ac011002600545058827148a00946e988ad12b230540278334982b28f4012830d06163002027c3d707ba212443d804e980703244188a1b1972349c5378479002a004c00887a706ae282c10e8c63102e171c07380ef09e92a9e0878d0a945f1ab42f749a98b02202a449c6ad10b510d643b886e8793166434c85ee8193005400980110192287c5178a1506de237c505837514960dcc5278a6f005e00cc60a89f50e2620a41e48a21187610d413a82330e92224c312860f14b6127c531489394de)) (q (ReplayFast.packedGroup 6 0x1c45446b3800e3b22318c007182501fe003807e8ba706a40ce83d08b131ab442b44cd800e208c02180470b12008c2e986630d12285c2668a151052288c73c8631144e181c6458697185a283a318c007099a28542c480230ba61a2450b8829144639e450c892d19620274348858d0cfe27444e18dc70542198c0218047008200dc4dd89610bc61a646e683c9185a1bcc3778a0f03aa06bc28c861113fa0764766831d1cf6274c1418a128c2318940ab44cd8ba6270c3488007111613322e9c8470ba6213a1e1c2b50785174e0038427085a2a2a2c4c0071386368a2bec19b02f5151e3d687648a33069c34a85d50ba613aa265c2b305350bb600382ec891711e44f24449800e0114021837b1afd068e1f881a3109510860d181ea86af0fc473e42ed8f5a1ecc51f89f4857f1c9c3b2421b800e28ea0f1c6a30ddd077623d84731471061610d821517f506061c184031d850396003804500860c1c184848b13a5032610b830b067101de207807387060daa033cd4d0b8d009607680e48023225c3ce4007800e00441c28a4a8023001c008837b14a500563ee886c802721dc4364011802a004c0088181143e0094537821f000e032400a801300220e1c1c18a1513aa20c450d8a211a6233f47aa89d30806019c03980111cb60f9c515817d039207041b6823304be0ba4176897f0879013e0e48128805f1dac69b4025802200540098a6f000e03241c38383142a275410e88311436286465c8d31135a32c401283351342206c4e983e700ed00960648015002600440038387142a29bc1c189d51062288467e8a1b1a62349c10e8181005e29cc0338a45004a061419c80e901be013c2c788170e7614a42248c09119224ec4b5847d00963b1413182c105e21e6c6138a10809f032400a80130022001c1c38a15070620c450d8327135e0f5c5378a3d004a1c6438b88ab12b639f4027418587ae032400a80130022001c1c38a1514de0e0c4ea8831143232c450d89ad1a6232e410e881b0612274c03bc013002a0044033807710922744427887b1122198c5418dd514d50606537800701920054009801101da0e1c1c18a1513aa08744188a1b197234c419c833d10360c241578dac81cb11e466383de814b18a441c4075893e00ce2cc86990bd500c675484ea805f1cf400380c900e600540098011070e0dec1c28383142a282c4fe89d51052286c50c8d271a6232c40178a27006201d44e8803313a6100c68580670026027c0938eec80672a0c4c68015002600444ea8a0b042600cc359885a80eb00540098011000e0e1c50a837b14160e144fe8a6f0706275410e80c91052286c65c8d3100ea01de72d8a5f01da0ce419e881b061236b201ac12706d900c643d8030805f29bc00a80130022001c1c38a1506f6282c064838313aa08744148a1b143224b45108c3b19fa0e144fe85e3005e2a0c03b803513a101de03b86d31cf501de2078015002600444ea8a6f0e26019c094836d046636ec3a3825f10da1fec4418a7a806b103c53787130b3227ac4d7830d00ee17bc089803480ef103c34b869910de221453540358e7a019c5228a3d002600942f785eb021e2f6c1b682bf04a900be5378015002600440038387142a20a450c892d1962286c1bd8a0b070a27f45228a3d004a01dc42d885705a200bc4e885990c6e27ac2f5811302222f6a017ca6f002a004c0088007070e28544148a1919620dec505838513fa0e0c4ea821d0192286c01780771a4e327c2948a231a4224b45108c3b1a622914012803500ea044c0d98ddd0be63e5409e84a108fa03a40724077802a004c0088007070e28544148a191962288461d8a1b1a62349c1bd80c907060e144fe86b50d5a1adc4e8803594de005400980110e26282c4ea821d148a28f40198075006a1d1c42c82390b8500d63d9803480eb00540098011055e0cf40768076806b291451e87c717d226d43de8a6f043a327c29487a88067214c00a80130022285453789d51416291451e80250426377c7aa8ef710b100c6537821d1b722122017c6b51ae1001e00380c914de0054009801106ae282c0528a83006a340c50a882d1436288450c8d31187632c4496818513fa00c452b8309005e27540dc8061043a06042c483390c3a03b452f402f94de00bc00a8013002200cc13d8ca5049608cc0ee8022806300540098011006a340c50a8a6f01920294541882d143232c44968185144634845108c3b1436019c03a84031a1e28ac1f383cd06ca072416d823300622f8c21d8437111e0c14011824b03bb35744fa4035814a2a0c0098011002a0d5c5058007006a29fc3b98779111620f430b862f037214644e985471a1d00d60528a830026004400a8357000e03244188a19196224b40c2803514d607740f183fb0806295c03087770ee2008c63889f483c701cc0f580a5002a004400989fd06ae282c033836706ca04a42108a5703c6287c3058c9a8843019c03a83e7079a10ec21b82db111e09b418241e3861201843a5826d1cc107760528a8300ce10341b3810f024e298c4198fe714bd0296033840f1cf607740e88366806b22440648831143232c449681851446348450d8a6f0026004400a83571416019c018840d03c60d9421d843f07ae0f9c1368a571b822752018c0150022004c4fe8d31197229bc1ab8a0b000e0324018861d0c22) (ReplayFast.packedGroup 6 0x2540498097030a1c8c06285430f72133c57d846b0ed6176456780dd0ea9031654380a714862fa4480889f11da085c062873b06ea11ac06480dd0bb101a606a8af315de20a450c8cb104f218441568a1b00d22b6c0d6892d10b6215c16887ad037634c454380a7012a024c5218097093617ac4808495092e06143b28723049627ac56788a306e6087405d830d067106164148a19196209e430881ad10b60fec0878ce882af043c23c87bf15a604be42d807187f633a2034c1ad021e0ab456d80d515e62a1c0538a4300e21c4440f872918a62bbc13c848d017218442eb882915be286c50c859108f2349c65c8cb1125a17ac4d787bf0e76216c24b81f100d2229c18940b7835a043c06a8af3016e02d40c5882d143232c4097872715ee09e430888571c4a1eb46e4412f855a2b6c06a8af3035a043c0c5882d143232c44968a211ace33f450d8cb90bc6025c57782790c2204bc56f88570f5a1d7425f85a71a2d04be0878a87016602c40538a430b2211e42f585c10b8e125424b80dd0322404c0ab8acb025e135c29187610466092c567818504c51efe05980b10b22171c06e80ed1d2117461198760831702cc058818a835b06b456f88290b22286449685ef04f218420d6c7bf055a2b6c05b80b50ba206b433c895b15d62bec351882918163a5a2e8c7bf055a03545798611068217bc2f9858f102e167424a88291d2e270c12585d1159d270e3d6876293230d042f7495b8cc606b433c8aeb0d46391a3dfc2ad01aa2bcc03882790c2220a474b8a190f5a24b42f985ef1f2a163c40b859d15be1744567876b15f61ec457b85d717ca12322e8c829143232c413c861110b6286c69385d10bad1d561b98e9e8ba32b6c5778a87014e290c038846b091a1cec22e821d042a2b4c0348ddb15ad0ab606a8af3150e02dc0588a43098e2bbc13c86110ba21dc43b48829159e2bec50d8a191a4e24b415685f30bde3a5c24a88170b3a166c3dc84eb094e11ac4b9873b042a227a156c0d515e617444148a19125a32c45108cfd143634c46938771159e02cc058810f055a0dbc1bb8e32855b043c57982790c222bbc3aa8acb016202cc0ab80dd02ba1dc456780b7012a024c04b82ad06fe13ac391846b043a28f23aac10f15e61da457d8771159e09e43088aef098e02dc05880710226044415684eb08d6256c3df84910bd6110c5798e2515ee1c9c54380a71486215c42d87ad0f721d941198a2e855b1d542578991055a0db24adc76915f6389457b8771159e11ac24284d910ae1c9c54380a714861eb43dd87b90eca2fa41288fc513861cec10e8a9315a51efe54380a71486205c2cd88570e761eec3dc821517d5174606a82790c222bbc5798a87016e02d405880a7148601c427884f3092a115c23584910ba220b450d8a191a4e32c449685eb0be6205c2ce859b021e215c42d87ad07f60b440dd899106da092c567873b042a203c44f8afb0f722fa2308c0b701661a5c351870715d5174605a80b301620254049809706de3834565815d02be032c08189c304a21c8c13e8373159d062e1b7815d1c1a2b2a06ac27901aa2bac3518aef01aa2bac4148a19125a288461d8a1b1972349c2f18853012e024c3708a471596293c0c580b30162163c4ad8db70bde277456d810f0ba218420c5c7130f7e1cec522821115d61c4c39e85e3016a02c410b821d159e062c24f8adb1d321ddc57d8d5d0736381a0c5c92d19622a1c0538a430bd617cc3a4818b0b3a166c16787c51ab6228c525c1bb1201035644880d4948f2bbc4148a19125a286c65c88530bc6024c04b8aeb0dc2293c5238a4b0f7e04ac4148a1b1a4e1c4c04a8093012e1cec52989c500de01c44278da517ae0fa466f4a53905228644968cb114361c4c54380a71486166444986371c6e26bc2f582d1022604440f88bda949f0254049809700e22b7c2c885eb13ba11ac2488da70b82116c33286591389292e2ed8a47905228644968cb1150e029c04a80931486025c2c785a90b4a169c4ad85ef13862714089811103da224c71b82d117b529165698a3f8206176a51ec73b10320ce251dc82b1896288424f8c3b15b635743bb8afa94730fa418b83cc945f129c4b98979113e08fc10a82c304bd0cae2e2832b105928961b48ef906cd27e600f81088a9b0b443518fe70b2206ec2f5854d1b55278e35188570bd615342534133858604ca0c5cc67125a062a4dac965146d232e2cf8f0682d3065c0be40bd935a190c457885b0a9206dc05e818305a2232c4808be9120a228c7e28169061e26ba4d4c69d1052286c50c8a231c6e27944d68cb11cf211ec23c88af10b611c437781b705a22fd24cbc8470d1e0fac42441878c96190c0db81871d69264e2c98be692ff21ec3f48c6492e3223c18188148e6b1cd4533496b8b4a30346d249679596006400d801713f915ce2b9866f03c513d641184f481a30d4406881a4875311141d4495b812a024c04b858f0b4a17ac34c89c4800f001c57343f9800e0fe2044c007011124ee00389969263001c67148df800e3392455c0071fa522a60038f789097001c7eb409b800e026a419c0071545026600380988087001c02147fb800e2a2a04ec0070139011600380448f3b001c61a4047800e011a382c007147d1bfe0038dc68d1f001c34741a5800e0692375c0071b451b0e0038d8c8d83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6a671c0690032005c00d89d285bb1e4416e879491cb239447542dd8e5e0b7414d4cdd80d21a0c1fc8848998f01a444586c2997f30ec51a8fda8ab7156c22f8512997b0084286829c926f1dc449b4ca5824a0db264dc01f025132563f48872935338dc33285930f6626a257bc1c915ed316e25885fe98a71ef45a54c41981a2d3261ac593135d30566c58a1a98271e6c5a34c0d8f362d2a605c71517cd162e18084408aa7154c2c54c0780c22cea5f2c2471b392f6e4d78a3110c11526658896310b6215c32182d10a9236aa5ebc38706c92c0e298851495ff2d7410e8b2295f7198432c819d02f52bde069817a95e72dcc577c4791c712bae034801712752b9e2a9852d0b192b8e123836495bf0b743c94ad7883a2b5a56dc6d50fc621aa56bc7e510d90a8e2c8849f08f215d41518db695a7073c62a4acf843a330213fc05304fd2b2e17188a980d222a2551c0690dae3b4c00c8017008a010c1b64213864e084a0dcc2570371255e1b889568e970dd43a54a8f90a62a8a031c32700c51fb61908a8e8fd71fac05187ec81c73b9c071421384ae084a0dcc8530371077601581dc95470c9c0dc406390a6018a54dc03d1ec12a5e0558e66952729c47b748df8b46237a545c5651be12a1e38d8dfc849f1cac12743cb8e5e0f2a541c7dd057d29fe1c18dec949b0c7452644cb85b63ed2260c55b09810f0e10583c283ff07fc26549b98e4e26e253dc4ef0aaa13ca52dc0690032005c00d89f4809f034c0274a4b9dd22f32522c069002e006c00c8704948701a46a148a9803222a2426c3e7109928ee18a837b081e0d924adc3fb10b101a60348aee8e4b037c19c46fd8d4638922f3c31502420dfc1b4454d82420e145234543862a06942f3801d144911463538d1a84f31a9c6b8420182060e541a84185871e0d3209bc3a1107d033e22f8e70816b07fc11640b3992a13aa058c6250bb5029e06e8354812f090c1b24093803a024a034c0690a862c0a04ac01d040e024e0fe81a480df103c6ce4069812e02540498a7f0e46256c4298069026e033a036c3e7109d01a65228a191962286c04b8095012629fc39180cf07460c240348713135e163c1c1873d016a02cc036885b10ae0fec3d986fd087d01b613c895b15d602d40588095012601bc03680970d2e1a8c34e8ae3138a196c32c817b003a049411886010c0e09fc26e84c080d32bcc4ad8aeb030a2bfc5228a191962033c1008e2b012e02540498a7f0e460c240348acb06ea286c6988d27150e02d405880a700de290c1c18da11bee1dc43b5821104622b6c57d833908de07b414180df17d508064ad8aeb016a02c43538d7110ae2bcc3dc8da10ed62bea067cad707ce29ea034c06904022b8c5228a19196229fc0c2895b10a602d405980b100de01b41c28e450242055430c8d0f02162b5c00e80cf00c208c41b38df704fe0fec3bd8859111e3992100cadf148a28644968cb1012e02540498a7f0e46256c57586a30b223e546ad8857138608040dd82d10612296a100c59112b62bac3518a45143224b46588a1b1972025c04a809314fe1c8c54380a71ab6215c4d787130e2a11442a64069948a28644968a211876025c04a809314fe1c8c0c28aff12b62bac05a80b100de01a4307862515c62b6c35182c514761c941b78373159e080452581ed0e3208c46fb827515e608cc6fd4201925a01bc2ce9013200a36dc4678af3021e092c6fb8369040208c2525c18515fe025c04a809314fe1c8c392837306de256c57580690c1e2b8c3518a45143224b43128adb058a04ac6588a211ace2a1c5218c01113e22f4026901f1ab62a1c05a80b3014e0fec8178df3086d1c964ad8aeb012e02540498a7f0e46291450c80690c1e2b8c351892d0c4a2b6c1628a3b0b6e04ac1c287249477256c57586a3125a32c454380a71486206c186830b1ab6215c4e185ef11460b44525472592b62bac3518a45143224b450d8d31012e02540498a7f0e46214c05a80b30e4a28ec5678137043a2b5c19a84031cc11c9604b809501261c8c543806f148608441188335067207b40c787249477061457f80b5016237dc13f827515e608cc51d4069830a2bfc05980b100d2390c5714a45830a291253fc3f114f709e44274107803e041a53bc6231ae529ce65a885e94df0dfc1a64a6b8e261d1a4edc31513b5299e0fe822c94c728cc4ae8f9494bf09fc13e81fd0461130622f84c094b72a1c05385c294af216c0dd85ee94a716444f24a4f82be0574065810a948f0d9c78a836a948b20a457f4a2f9ba217ba4eec3831c11153e2a78fec938724b46588d1c92b722444ad44518b2224b42f585ef19622a1c0538a430e26114442b885b0f761ee40dd8be91f8a04447e0495b99ba211a3dfce030fe51d5665988588c23223c42345e786a2032c0d244d186ea1d2c07684d08bb3075c379459b87e2213a137c36d04de0d9a2bbc82918821cea2a1c279189d148e0bc83d2899f3534414449b90420e0c1b34313943628644d68cb10c861e1c42b42ad831223042bb41f1987628d46bc41ad8b223a2a0c5c45d092106164458f9882af05e432f40d588ba1232062c30b1f9502de6588d1a80d306b403485e70b36167440d88170b1e035457980b715de20a450c8cb104f218441568a1b1a4e2b6c65c8a211ace24b40ab8adf10b6215c16881bb1a62) (q (ReplayFast.packedGroup 6 0x3cd65cd86a317693cce17f82bc9e53355c42d4f258e56209278ec6a317593c6e1a68353072a042278cc7150aed3c566028bac9e232e0c5c3879b171115065c9854117313c2e6098b4a9e130fb403f42ed85da1ecc3d889b913e932966528a6a9cc300647304f0785f23bde205843e9dbb0c0c3b5827c9d9318c41f986850cf628ac2018177087210f41c281ea9d370c5c76e496b8b4a25ac487865e9c1b177c06e8c7e9bdf36f42e08593171d373e03f83f91b9d36361488796994b32b44174c958fba21ca551c22b06a924ee45f804c90cf040c765416382c63c72432c6d70daa22a2266c321063e13323f4c865006b1b5c36a87e910ce218c01a8aa31042291201ac6d70daa24ec129803510420c7c74f8764806b094c1b680350bfa093a49dc321002e094c65247e990ca1b5436b87e9024a0c8400b841d1a151fa671f88650dae1fa43e987dd1b1a383474d4865927621946c2493b803a396c49d841d083e38ca49dce5b064221cc3ad8ca490cb21944398c951bde380c74f86071bda208c022836c90cb107420f88651c1a38cc49d809d0e523b241b08764927724ec3a74ef582420e141b540138fb6004a62dc60b18b53bb620e841f00353ba60908f6b07123634771c24706d53b4e3b884af17b93b362a08b929d93006c25b8dec9d87107c75ac11d06d53aae5d08ea99ee22e9274fc4bb008d37be0938dee9d37275c6518a10806b00d41b68ca51bde37f47488042806b107c01a4e99824e10341b64e43897a10342058e429d2721a450d4e9189761d92745c3831b993a1620183ce9cdb1b044284e67824a37f2732c68b13b939467288bd28df71bec4234e61802e006c5094e519ca22f3a72dc1250b5e181a728c79b178139162068a43062a0dec2058aeb06d1390e00c8e329c771f843ef8aea9c730c541be8e089c6712ec25e8017008d3836128872b00321f9c64b4e078036005c00c8a268e9f1b8c522874f103e181a455c2531156181a2bcc4d30af2135a571c31506fa2b8a6fec72b0e52010a6fbc1a5021201e41164df386ee012c691c8311a4604fa6f8c377009618fa182c2b706091a1e31086870bb537be3f387e915d537b66c685ad0c0d37962c887569bbb0b54182420d8f2a1e44106829a9bb70e146874dd1882621b21a2c591068a20a26e7c0ff069d37361258368900f201c15e4dc98b26199471d4dc787d63aaa6e0c7790c460e2c41f44f589ea090c0224dbb9092211c34883f89b73199423c8f4b0d553166125840f00ee367408e882117ba316469b45cf8f7a3944561459b911624c214ac2270699083e14a8018830f208c2cd818707e2173a0c3c5a30b361bac5cc8b930b52169c5138823103e2d040c383731652090c107879b172e24c41488c731b571bfc42741878b46061c5ab86eb172616945c785a90b4e289c411858f1b562e746d6c87b126136ae5a0830910562a3c50d8a19135e32c43898b95048a086c6ce8b91137f0fec675459b8b36168c0c38b570b52169c51389bf0dfe1a241f98225109221ec03049bf8b46166c0c38b571b56213c5a0821107ae26fa6d5c5a30b362d042d485a7144e07f44118373165236746cbc84f084e211a2cdc5a30b52169c51382290dfe166a692c7e910d9173e1a985cf109d061e2d181871725236e1e981cb02f922de427888d87da0fac03f47bf89ee247a0c3c8db143232c42d185a90b4e289c2d28823030e22dc5ce888d173234943cd8b971b2e1eb442c83fb07aa066c0be80a1013e07243df4d258b462e645ce8823103e0f341fd88590f5a1ec4692488d916e061c46d8a19196222326cbc81f0f2522362d18b9d0b4a2e3c2d485a7144e208c40f888d17223b5c675885707f61eb41e683d51cee0fb45cb817d0f7a07247018b94916f22dc43b8de510920fac37f48b78b46061c46d8a21187616a42d38a270b4a208c40f8b990f362e5c3c983cb0f5a1f943f188b71b2e0064535886504660f540e4836c9a4b1e4c5cb41878b46061c5ce85a90b4e289c14c8b97051e1bfc6f2879b1731061e2d185a90b4e289c14c8b970e2a16945c7828f11b628646588a1b135a0e8c5708aa50b1e214c4848dab0f821f0c3d88b990dfe22345c88ed71a4a33ac5a0830d0f0e061a6d5c8530b4616a42d38a2705322e5c3cd885717321154446c88d00d1236e416836f0b4616a42d38a271046236c5a083731652090c6d148db86de168c2d485a7144e208c46d8da388060d9246dc36f03fa236a6d0c49f0ead265e5da8665175101a60348996800f01a400343f980d20fe2044c069011124ee034893a926301a449848ab80d222aa425c069109500660348018802f01a400b401b80d2006a6c6c0691da51bfe03486fe8d1f01a434746eb80d21baa361c0690d85086e034821a8d8301a436046b380d21aca318c0690c6131660348c5880ab01a402a405780d2015a62ac06918a901fe034807e9aff16445f34d7d90f632026a6c21f055e0cd26a1c7690faa12cc3b146e380d222a400b801b0032011c3b1468187121b8a33ec0690d0219f403f4d3b9046169c2d48351044e010a68ec3891ead345e034801b202d342e4368acb06d92b4e63688928ebf01a400d901a8d1701a41b4876115a61d7a2b5c49d0ad61352343c0690d0e1a2c03f4cef8642007463c838101960aea673c67d0cbd33963cb879105be) (ReplayFast.packedGroup 6 0x3e9c5dc5021967e0874593501b8a0208f2117c807045e0f3280cc5911b6d0b9e14582e70579404e2ab8565102113d62d8808709ea409c00d4e1986463862804c7b31eb9400652988569ff71f6c4418ffa9fef010c02290129fb301b408542e784d60b9a0a9c35302a60d327cfc791204e1fca085c10b1ffa306a55fcfe717292abe3cd8b5c9557028c55547318cb2197c0438aaf157e1b8400e90210e613e6e2d2900f0bb53e6612983649eff02847bf4e63a04e13d47314ac78c5a2b1a6cac10b10ea37646ca88469ef70874782c591122d3c0624a8a869d6f0e0c21c4c4f823a2baa266c4cd10492a263108a3e923b22a4575836a90e72d8c5478b4c8e9b2d845478b4a8e7f01845ad47078b562472382cf3517a919767ec8b8c832f065c3a644f58a1e3c1217bc28d05ee0af2272c50f1e01123e5ad86a316ad061618a818487771cfc42b42c98b56196c7cf8604849b208c1b688a9049a0112154c2a910010a261dd83b905920a22246c3830ff50936411824d06d90efe5c28b7d1b6e2da20e4c0ed00cd066e7738ae882173ff40cd881f104616942d98847109e369c1df809902161e5c1028c728323019c0c889e482173ff40cd85b30b4a13846d3849100f6123c27183bf0e0e026427285ab0d660724423884f07e210b4219810b02be13d481543b1876220a20e4c09f0142369c1ae86d30cba21cc0e48e030fdd0efe0cd85a5092201f403d8da70b66207c7fe83bf0f221e5c8148ce4877f3ff44238891033616947fe85b3092201ec24784e3108e213c2d586b3077e0fc421684332056042c75984f4877f066c2d28da71ffa16cc248807b02f6197434b88471f3616ac411858f103e1acc1ae86d110c6093c7c3877d1052286449685410bde043c137424f948a093c382419b9ffa066c0508087121e0b6e2848f728337086c0cd8ffd0d660d7416d877b09c613641df84891ee512060658042877f3ff42488da700f6196432f874d02f6409400e86d115121f9480442db83363ff4359835d1d6e406424687831ef6138c26c901b05b61b820cdcffd077e3ff480086b303361dec27184810922369c03d8f990cbd25ae4f48b8283373ff4359835d189e213c7fb896b0336138c3a689dd0f05313e6278ffd0d66123c3b8902b909e0fc47da4c4f9ffa313a383c6bf0e0d40a60bd820f0aca1972813c79105be1e5a812cd950922369c03d807d0cbe021c57b8abf003a180c55786e120431e54051829aa03b1ecc35188c49fff0e6c0ad4ff9813e1fca246c7711d6e1c9c80c8131091a3ffc3c88ce700f61f840e68ff885b732543938eb7002a1b4c4318a830f260b6c522501b8e4e3adc2ff85510d9e2bac71d87930eca0a3426550198e4e3adc6ca84911b4e01f43cb8087041e3392383c65d0e0e07040bd501784560d3280ac3191e493fde7fb896b2006176a809c36f06d536363978d8ca023180c41281250e5e010a807c6592006197a805c7cd1dd540266d38a890f2a197c16d8af706d9401e1b3836500860934575448192d61204801c1cd1efd400632c8ff71b4d3ffe098848d0a6e19627fec67f1b293fee17e88109ff3005c0bd4ff78cb23dec050890e94a7294c3d987b11785294e5e287bd179508be18b822e94973c442a08fd514a6292a7f9c2930f2d3fc62b3801a86bb100c1ae422f864608ba7bac6cd1ee93fb632787910aca1fca671c06119c53fa63318f751fb73dbc7ed4fe3869a0d5418d81089fbf2e2c5b28bcd17362f1c5a785911b7a1c6c18485e89fbb0c243a54fdb9f963f4e0308b551ec627927b7c3151edd3b565aa8b8d151e2cfa6cbc87b0d8535961bf8d6486bb0d746cb8fd30c9e3b540e9867f0a6e36540c58a8b00353f4e6cb867f1fa50d766cb867f06b93f5e1fc834e9fa3092c3b24f998e6205ea1aecd970a6e369c7cd84e11b2a062c249801f0b62138c7e886611ae60d72776c88b1e3d0d7677681d30d2e18c42d8835d003615947cc83011c290d7633d81d301461b8462f835d0c053bb63688eec9fab2e0c5298bbe93c327846188ccd144220a45c58dbd17353f4e6d38d950b62007c3308fd1833a072c0bd4f7b8b4a196432d81311efe3dea386cb6716a220ac184870c9513369c544801b0cbe124440f807d19c93b561728ed505b9055e2d981569f9f3f445a84fcb96ca2f545478b4e9f8f01845b34aff95fe2cea629cc5316913f0e365801b002e1e727e0c38b10793efe22b84be9f7b1e744194f9987f63e627dcc3151b013ed60308faf96c22d743cd8b629f5316c42d9809c9513006c00b8a8909213e9e24f8de49f3f066c57b4f999f3239427bfc0cd1efd1386270853309253e7634b8f289f37136422b848e9f33216c5198cd51f1720a47c3cbd1046a2efa79ccf3917893e1642d88591e921ecc7a54adf85ca2b7a7c1c8991021041618f8f6f020a08a403f4f7f833205ea6fdcb9d179237ec5bd4f7b89c6176a033c06710513de638d87469eef2e242c88b989eeb16ac2ff4f738d82213a7b7c3f91ecf0dec1a64f6396ae16445aa4f6189c613642ff4f599466216a7aac39117ed3d4e8088bcc9ea32eec3de8bb89e9f0d341a9837f02113c7678e8b929e972ebc3518b949e932f4c5cc86a317653d0608783688b9f2f4c5e285cf17953cf65e2849f16ed3ce63cd8bc29287250c5dd871b177132ce4148cb30df9))) (q (ReplayFast.packedGroup 6 0x1b043418509010e14e4273857b1f3e207c423900f08663aca156c2f5055a1afc30c8f4911891afe15682f50736014c043884f0e261a0c31882ff1052288461d8a6b0e8a08cc24a827509d628a4573858d0ab21e52156c2f5176629e457c8713098e1afc312861917123d247bb82ad109d1afe3e387c50f5a0bd45d9839b00a6213c55e8af9098e198c33f863117123e5c4148087143628645118cb9125a39e435f810f1fce2e642d5835d0236008a35fc15b02ba03740ea85cb0de61be423d86a917e90bd61cd80530cf622440f4862b1b060bd435e86bf1e0e2baa7c6c79b16c102ce38987b3000e02ca7c5c55f0fe53e1e1f88f869edf1acc7b7877c9f0f213c1c783f10cfe18c4342822b1fc53dbe1f8884f0d0618c41cac22b1edd079e315839501fe079c7594f7b8b06187266eccdd108d138604882cb127a138274bc7b31d2d229642c89af059a07d4452419f833e06841a74a3f8c4a28fa7bac1d31f193d8618489089e130fcc4284a49803629223c5cd271a621e2c4d74eff803a0422688cdbf01da344450d4ec9812e1fb42464e8596ae0c245a04e8196b60c245a24e7796d61a8c5b74df5815e02ac37c4dcf847e25e42274da787f61b041c18cf69b2b001c2eb4d7587f601ca04bc31f012d345e05780a915c2127c26a4c9594fe3f0a62fc5cb0b8203bc6fa4c4985260fac1128a14981f16942eb4aab845606124cac8bf132a01342bc40a78422029a544ca7f002d089611282910579292e40f86531fe5278631883011d9126de3978e7692bf1f14251874486bb1cb4288835c855b20a45118e79144230ec50d8cb90cc62794377852112be0ab23afc0170ebd257e3e2853f0e890ab633186310b8a1bcc37782a10559200e4018dc71e1120ce1fc884e90070f3c1e681731005201e1bd8315096212b472287ed200d08e611c87c714d5200e149807e8fd700fc01e87488c3b142429c422f8b4a187411740b5856602d23c6c7bd1189113e2a585e5089e1292200ca870a962b0c4158a1b143234c465887a30f42300c0df82cd136e02447c8895f08011d5650c8cb120011c265e28ac317951c1e72283668da72d7c3de8b608cab0fec6ab845c8c9b046402145638e3a1d12291c60709ba1802270c2ef1001136604c809b06f6247206fc0df1535124e1b98377160d12462d2867915111176529885888b30c7474243eb864a148a1e2c51108d21e442b18f9e86bb12b423442f58e16139c38442e78722373a15ac0171a2d0a7e2029024845f19e42eb418b91a224e4178410b8f7a3a22045c50b0035021e003808b010e14dc33f84d88117001c1e280870a6e198c1ae846b0116325477f867f1ffa124c2d88f611495022e00380870cfe14dc24987710ed2138c33d808b0216115c34285b1078a11643308af7003e05ec38386310cc611ac5258bff05663fa2045c0870cfe18c400383c50a6e198c1ae846b0caa022c6d3818b09263fcc27187690bfe292a003c3c506ba001c6078007078a3f640438537092612442d8877908ba369c330867b0d0a007c0c5835d045e2bdc0bd80a11f3e33fc7da422f9fb2021c29b84910b62062c73f40079fb2021c29b8491078a18c424984e30116198c1ae846b000e3dd477f8a4b17fe0ad462640079fb2369c0438537092216c41e286610d0a007c24984e30316022c331846b045e17fc0bd80a1000e3e7c52540079fb2369c0438537092216c41e28661003e1a14117817b013e19ec045849309c617fc318818b0cc6001c5ff82b50f19001e2498777092200842358943053e2784173800707f2201c108873b0da50b9e7e98fde845f3f646d380870a6e12442d883c50cc218c4270818b01160d741f58ff302ee08bc3be87eb0ace006c17a82e6845f3f646d380870a6e12442d883c50cc205dc31883eb09261384045835d0eee2124401864d045d1b4e7ea8b928da30e0c21f46cd90521ef43aa46559046195416346bb8e361d22326c28b1fe115f602380430c0913963518b9689b31db4249445d8ee6124a1e2c4e5010e1944327864d0a6e0d742be83c50d761b3436586cf1fb2117427184d90ef21db4301818b15d63e7c3688c5f062a3ed2368cc490c6111767ec80870a6e124a1e8c88d07a10f162be84e5010e193429b866306ba11ac1e286310cfe21d4003884907d60ad46ca8bff08ba1b44412830709261de42a089430da625ac6de85910bd11b4e59a8b89177a3dec5a643c58afa139404386510c9a14dc1ae86310cf619fc1e28aab08ba124c3bc876d1fda3f6c7408fb4878b021c328835d02160f141638325106515f604384e50a6e1dcc33f849289cb139481986cd0afa40b4359845d08ae3e1c3698697105228646588e5110ae1eb46ba46d38d2e1b4c7c55035975a30145d946d3943232c48008e508da31b443698d25003540ce0438fd90d661394331846b149540c618a8c5e98930fac6244f4f862a3d3a814c3151ea93f6e18e82c689cb15f422e8021010e193c29b8bff09ca409c814902d00361b4c7ec903119ca07fc15a878d1f3e124c3b885370cc611ac7ed478d8f1a2122818c2930c613f6633f80868afb3ff404343c586460a3c1ea40879fb2007c2d8845908ba213c32f8087104a0f142be502d8d961b3c00d502b8aca1fc2814c6bd0d7e006a169c3cd05a610e2812c2fd08793e9e5b88b831726) (q (ReplayFast.packedGroup 6 0x250c0018f6f0ef6131c3be86630cfe19ec79c8a5304ae13a40ee83c5055627a21e2cad1152a20a450d8a21143230ec6588d49078a3572274ca531882012420082ab9052286c5108a191a4e34c461d8cb11ada1fac6a482ab09bf1e6c58c440195f229e455e8b1b17960dd46df8a211eba30ec20042ab86ea03b46da80c91fc20a944b9844e800f021c0018f6f0d661dec263877d04ae001c5a48b1706ea20ac50d8a23197234c469084df05562e542748f7300f601f4284853889d334c465c8f7b045e2e146808591116e2d7c1848dcb0e6e311a155c6b30efa095c3bd84c70006001c7b78b49162e0dd44158a1b197234c45118d2109be28646588bc514e22ad457880870dda2e1407680c901722ebc155806d16bd0aae1ba83091c560a0c6ef84510e96311c1558fb289bf2c5c1ba8a71156a2bc4331867f0c6219ec5c282a1175e03b46da80c90b963f847c4847b117e374c02881d90285001e04386b30ef6001c26f84e900f601f42848f7b0a7318742bd8f9f103e01b439844e9800e3dca1e2c3c51189137e00384db810e1acc3bd85ab06ba3dcc284861d1cc6136c27388212021077657c8a79157a2d3458d8bb317122d8c6df837501da0c2450d8be70f1631fc65c85950b2e085c10f83db11460774464866f0b9502e64488986800f1c4c0018f6f0d661dec263877d04ae198c33f86830c6219ec15080b91052286c5108a191a4e34c45028c3b196235b43f586c105fe001c3d98d5d1a920e94513827310ae34c465c854b078a137c5c88b0f16ae1aa4076837505063e447db44df9b8a1a8c589427385262ffc13943eb95ce16342ac8790817318c433d86830cfe198c389808700063dbc359877b0efa178c2d5835d0d820bfc05c84e91052286c50c8d311962001c3d9827310ae20a45108c3b1aba08cc50287b3074a352438987eb1436286465884c704ae0f141f58211070609d21f5c829144230ec6a4854b140a1ecc1d28d5d0e261fac50d8d271ada28646588cb9098e15dc3d28445094a25cc4bc896908fa308444f823b10b206fc11f43c58a962d1459d86a905060af66e788a484e70bfc1128293009200c415e89fd141608441ba8db51036311a003c829143632e45a68b891842001a05cc6830d821acc3be863105fe08943bd80870b560d7433f8f6f00061a14086867b01721b2c328864f0d9e16347cf88211f7a036c00b85fd05ee09cc27540b98d061b04359877d0c620bfc112877b010e16ac1ae867b0cfe198c38980031ede15f405c800710521afc26f85fe85932cec1ba8b0880630a4c1f5400795f22af45a68b1b17120dd46df80ed1b6a286c40d8cb91a621e2c2e5821103ba0af46ef829316c5000e359800317a208d40018bc70e263dbc5a7800717361acc3be877b05ea3cd45e38bd10f66014c04380310c4a2e2c2c880b316ca01b4156c3e70c620bfc5258c490e5a0f12018cb9b1e6a2f1c5e887b30062303c5c5859100da2d94059cdcb1e2d00c65cd8f3517a21ecc5da86630cfe1a0c3188b8b0b223a2424a84eb0ad22b9c2c681e30ab227243ca8dcb05262d92003c6b30ef618642d580030efa0e6c0298f6f010e001c15686b30efa1dec7b78003010e213c003c5ab06ba18641cd80530cfe1a0c31886c105fe089450a811b02b6057474381e119ea2a22001c6b30efa1dec0018f3905ea2ebc5e2812b000e139c271861910522e5450d8a19144632e44968e79059218747b9400785ea2ebc5e2839b00a604ac0598f4b172a20a450d8a19144632e44968e790592001c6078b851f2a164408785eb02ba12540ea8030859329c4331867f0c622e141508c94816716ac1cd8053010e0d74059884f055b0f9c36083f50a12197c8078af702b502ce1cd86830c621b0417f822513ea046c0ad815d019a078467a8a7f14b5000e29c82ad0f661acc3be877b05ea0b2400186251052288450c8c3b196224b46ae8a2704661e6c5d88b970d463f9c42f810f1ae9000e359877d0ef60ab429c82c9010e0bd41cd8053142e303c4f48829144228645118c3b125a39e43cd80b317622e5c2b486a300063f9a50bc539055a1acc3be877b05ea014c50b8c0485930bd40298619180a285c42783e71052288450c8c3b1962352415284950d2e0b2250bc7b30e26095c33186830c620a844148a211446281461d8e79074a1fac6ae80b30ad2163440086ef0a760b047134539855a1acc3be877b05ea014c7b7853909ce18942718619142e1b04341861c942f1ecc4148a191962288461d8d5d0466286c6938d6d144639e44968713142e213a513cb811af22df250bc39b0256198c31882a105fe089413a8a2917fe289c50b8d791701285e65c8c95142d289e5138f8507f604641b54c958d463f9c70786f30312038a50bca1717222d141f585911b962d6a29cc6b30efa1dec17a8c9507ce1b041f983f50d061424043853909b615ec7cf881f0e62197c57b8602992b3254427426f885609ba64ac2ad0d661df43bd82f50736014c7b786830c620bfc4148a2118763574059823315ce163413a855914521e523aace5703c2325235fc5ab144230ec6a480b3092a16342ab85fe855b1acc3be877b05ea3dbc15686bf0c3220a47a487548d7f1acc3be877b1ede0ab45e582f50d7d2fd62d2867f1b291afe4148a191962392434b8e571e910ab61cd82ad07ce) (ReplayFast.packedGroup 6 0x14cc2c64b0398f2290c67f474196ce2e345db8b5106121d02330c6611606196a6bac1211aed35b630b8c949a73290c1b44d17808601141b44d01887e10e40d0c1a103d517a62f48dc2959f22541d64a1396722b3c58f415782ae284a163c2c705392ace18e83648ac712842b147ff893e2aca161c2c30ffe2fa40d886f699f319c467ac1d90de504de3178779026d339e42b87ad136d336e60885c497af0c1c5eb4cd7864204a2665c23313b532f61c48ee2992b0e743bc884290fb103c48e4411882221f2620c0170036310243ec87d0fb621b2507c017003600645074c418032287a12cc77919f102e605c8cc7178e09646638b8b18822d9262dc0ef0ce21712620cb9b0b222f1c6208d9717aa1c143d980b2989303bc2e24c418d662f4205ec59301792ffe0298bfe986f214c7c24755803a1d52607c6e500c529163ee8727002a354443586d714893016665868f108d300e3ee887f10d61c9c363886d03a6291656f8a4483bb1e9c0ee40bd805202f25ffc6251ffd2b9e2c88db8816f1ad405b421390a6084a3aac3210ea9062e056818a85a71014169474f95d61d3a0dcc327037108ee38f823a89b3027426c46ab8cca1aaa425c25310950d76364835c95131cac7054a718b46316a527c3831e0d292e2d28ce6818b0dcc06241a38856068a514c88f1e11289e1bd8fb8942f028c65e41978382065a0b4c1c102d128566048dd317d208ec600427f873609fa11dc7b704761d1a466ca33182223323a0c7411781282e7b0894083ff409c0ff8796814b225c05249fd912e18b479f49f58b2200961b88024930f0fec66d4969819a066408448cd860e206c61b834e916f1c4c23c8730902b14d440a48a58b22127c2ba899c82ab20f40aa86328eab0494512474196a22dec59c8957163d1cde3cd874c8e6317a42e0470d96a22dec59c865d1b1d1b0e7c68b5c8d7f181c72d80428d0321cc5e9467981423fe2329c5a50cf2187c2eb46518e821d12327c4810575187623c8b7a854b005c15245bd910236122bec62d1a5d14e649f8914814f11e40028307121227644cc8c63014e171a002c479069e0d3406e82110009148e0fe80448a37127c66b425d84ba2ca227ac5a50cf2187c04385d689d32d746e58b4689cf3d445e044e1970e1ef45c644db8c62194c6c640039b2e000a219cf9317350fde1fb8aaa88032d1c3898b48878b028404f87ee86bb221469c4355871e089c1aa42f5871e3f5a15ec2ff086d0ab64418d8485572bc468b8ad8854b006400d89d684e72dc45dc8b8320322e4a137c39b087d08d6396851109e9043608d804281b70f5c1f3833706122d9a001c0030d663944043810d00063dbc5a886b317a62f045ea8ac515022c043be8b8d1052286c65c8d3101b62c7c0768375046a01b45b3870d0612377c1ec81dd8f4a07746e9423596a22c7c1ba8b8d01da03245628a811602198c34186311b6a172c36082a104e63e2423d8b671bbe374a06dcf6f0436000c5ea86b30ef61df436180db0736014c0438f73109e01ec30e843309ce293a0eec0c906723e2439c85c681b72f4c5e486830c621b0415082ff044a1b0c5db8b8d1052286c65c8b510cc630840958a231cf228644968a211876021c5e08713158a2a0458081dd0b82171423980dd01de036c5ce8c7b01c63c0c6048dd30d4a08bc6008be9047629aa071c0e31f2908be3db87f90a362fa206dc5ab06ba036c50941dd80a6163c32e835d0c3204843408f8f04dd00c6149803117fe284a003c7a518bd000e359877b098e1df412b800315da2ac45de8bb9177e1ecc0038bad03ba250c5dd88291436288450c8c3b19622a1c3d58e491806114435482cd05790776359877d00062ef45df8bb90f661dec0038bad03ba20a450d8cb91a6228845028a1919623e1c5a3822f162a0dd45588aed14da095c043806d16ba0c241418e2b1bbe3d7422884e11e3a0f64376874b170508be58a8b4706ea2ac45768a6d0cc619fc341863117061b0415080ed04e6172c5ae852908a221647c88f3a83bb1acc3be877b00062ef45df8007175a07746ab8bb9177a1ecc42b86971e3a16ac16d865883bb0e6c029812b14da198c33f86830c622e0c36082a105fe08944148087143628645118cb9125a39e464a8b930b5618641ae89d702361d540ae400797722ef43d98ab115da095c31e86e5000e250c5dd82f5162a08bc5a3837510563d7450d8a21143230ec6588a870f56300c2a581bf059a0772117c3f11199077645285e50b79001e448867b010e3dec73640038d66001c5e88235010e000c086c5a50cfe39340368f730a12403a001c21b000e2f1c3598bd10f661c4c7b78b4f1716000c0368b65045e136c001c003000e086c5c58087178e1acc5e887b30e263dbc5a7877b0efa1a0c3188685021a1b0417f82ad044a2d940ee822f9e6a2e6c2c880b283bb16ac1ae8a1501b716ac19081250a46194406d400780063dbc359877b010e001c4a181dd1e72131c1178c41078a0aac7268cdf1b4a20a434b8a1919620a92155c8290f36288461d8d5d0fd6281450d8d271ada28646588d3119722c645d88b8706ea0aac07680c914a60e94152845d08a21b9c35482cd05523f221e2ca5316360f141ba86ed1e923d72117c22f18820f1442783d707ce1e6c58c8b871fba2d821e2ca5308022e220eec6b3000e)))) (q (q (ReplayFast.packedGroup 6 0x27244e388b3135a32c479084d50c8611d42368545095225cc4c48e828cd303ac2e244e38cca164c70d866908f2138c2e08b1f19721a747d646699f4619942c98e1b16f61a7433486ef0db60fec3708a331822171406e8a268dc31fe442e46db862a0e4c4ed8ce904a2032a334c69d153a2b643328593139627244e38c11196217042e28473017b02f442b44e38cca164c23c85750b82267c65c8d6713923c842718b388cbb1dbc18a8d451cce37da313c8970c5232522dac5570115055e11a81568ae32b946cb8b0083e31ecc0f886a3102e385a0f8c1f1198514ce30f857085771d9c63540cb8576032c3cc4523972216445c0451b8cba365c1e3c3c71b2a2df2084c109034e21421e3cd95078d138e34e8c2c8957222c25544dda02e01fa255c60d1f8111a63d28c2a88cb22242be4399849624da1aac66919e909fe2ba81df0dee06bc0ed88b1121901a6444806884e31dbc41d421584fe0d5410a8bcb062a0e3434c85e30c7a18bc313827116ee2e244cc8665196230745e28727104a381415d80f7029216d467f846507f61e443ee885b17a50d5610a8bcb062a1a6409b8b7706aa189c5c48665183a2f141cac7270ede37da1aac13716ee0e342cc83991d4e21d45e28f3d17a60e5438989ab0a3630ec1fd8ccb0e9108561aa8715062a0e342cc86990bc629e455e8af9134e11a45e988751a5e1ff46948f0d04e22ddc5c4899900ea199423c87a1000a258c5e28f0507d2190c322876f16c613ec3d18b35042a058a234ca31134e166434c885b07f628ba1cac315071a04dc5bb8075178a0f240878dcc86ab178c65c827104ff222c1cc42718c7a18bc3138b77171211e43328dee84d707442784269847e25e42c88f950bd6273c00584a682a709f413d82ff0461054636d83950c4a09c41f8815109c613740a98aab00fd054e1f8839b02a636041aa831b089209a4298884e82a703dc1f8815284d32084411846882a73d3c1358cd082a30fc436d83950c4a09c41cd805302a20bfc17c807f04fe03dc551844909560c540a98269081a0daa276c87b082610ea13fc3f104e20e6c0298d811cde0d5418d81e1095611220a8ca270db609fc115807f0736014c13e83f1072a03dc0a885230a661b84255c483003612ac2764763905232b46b546e184d214da36dc271073603fc0f28e6e8a6f10343b144f18db6365c370439580a60e6c138815b01ee040c2788aa3089205ec0f08395095629fc00d439580a60e6c138815b01ee040c2788aa308920fc429b839500fd14de24184eb0a6a213a278c39b01fe0bd60f28eb284e313c47e1839b00a6046418a82f5144e03fc0a283f115463d3c240822b04e201fc21b84831c8a12ac75e42f59f860e6c0818d3b0bba0bd429b8a3e9e370d041e44d958b2616445c74aa3844e0c641f88f1a89e304747e1839b00a62a8c2788d9515d612ac08c8fbc9b2b0e6c0298d9495473f0c1cd805301ee03fc0a28fd109022a8c27784ab15d6365617c8d949fa300847de4aa38902120c1fc807f05fe2a8a276c57b09d93f265d38bb307922e627e1c149144d2a8e13e8361086d14ce051809f05f209f4521843689e30e6c0298eb309e213bc0f2853307f22a8c03f4fbd80863ee6113824304f53826704824b0d151c961ba830d0e493ed62c98baa86c70fc41b14c0591123012793c8211fa1384633f868916b21a745ad4147828e181257dc8911bb118765c6861d178128467938b8a8cc3006c00b8019142109be0f0826e8a2b1dbc708407b802e198457d801700f61452579cbc515e62ee2783cf9716c5311600b8f0698831cac15d4435971210d4622841f18811a8625186a08be300fc01d85f115491a86350817e9f5300fc01d834515493e8623c80669f3f1e6c5ba4f279e4e2de25f7cb8117de2eb27cbcb5516b62d745778b5299471c543ab46e3854a22a45418a110dc6328a76dc03b139d3afe38a8f6084931dc412445278afe202a17dc38900a60bea1adcad106b62b32282c24700dd05ee1cd8ebe80f701ec282809902f5148629385210ddd12be2578468858315d41548edb0e2632943d287450582374c24e88d09c532e447148bac9f27321c26b4bed883e290a4c0c72917da006a3b1c1e11301092612487629e4b0c7c7924f8f8c463252732c40f070e291a371c7670dc537de125838b1cc91e666fb82ba8ec31f843cc4045808e011404d87610ec61c9c3f846e38fa61b8a4dcc79b13713e1e04f8099064a0b1a7c2c2b105393dee32e8ee28ebb15842b2875c858f0b1c1ea4f6f977a2c6c59a802516ed39b67368b889ea32ddc3d88b749e7f3e845e04f3989be2c6a79ac47916d53c5e3b38ace8ec30114023876097db12e45f64f09911633ea37ecb6b16de2ddc37e8b749e0f006c00c8da48117028c05085b101161962771cb8d16f62d4459c8b1f004a2f02736c7b1170d396e7f28bb68e1b1c543864e578ec22b2c3ae44bf8ede12fc62b84bf008a1d82726c6130a7927d64b3875f054a381c5078c4113ea1c8a41cc62d18521dfc41c424d8b623ea4021824c881310244374e27843a1e2a705c0ed0675340617e840b1a01373e2708b84923f29d455c8af5123d36e65368ab115da247a6d2c0470086181a1f1c39d112a0f8a69cc121071a34e47ab42fb85f63656123827c9b1b206c0124d8381da050a6bbc4f109de) (q (ReplayFast.packedGroup 6 0x7a4447839107e21104180887d8d1e21f213fc27f1619235e56d8ad7145a005a458cb411dca1a8c6cb8b508e031a643804349936a1912084c34902110c6e4238f4510910c6618c831b013122a607f837f069d21f61f88c8283af1b1c43e40df86e2050409f81d701bd225e437886d078a1b262b284f0886b1fdc6c48c69002e1b2421a487d8d92005a192c32501311f461c48eb481eb05040a180bb01e913463e787d1002d07762568bde832736fc50d8d31197203b41ba87a70326019c268881b03b9064e076837501921ce4392833d0326309242ec7930abe1e5a2d7c7df192d16b62d785ad0131210e1cf8cc8906f19945d547fd9116096223dcbdd1b99031e389847308f600b464885931aba1ecc6a489130fd6215c0fa8a31135a22bc32180c70a8a228c4c5879b09fd011e5e28b73008e2ee23f0c7b30b111f5e6a8886f1a4a1b5e36b801681f703ec04c47b582320d9a0cfc19f03d51d7e3e383fd10b11c7638e8f648ebb2c7c3d88b188e9f0fc446b47238eba395a068c82301a11b8e34e8b808db72dbc34e8b7a8ceb2f045d6869d174116ce3ef87e1002d027674f8765013a290a2d8c5b30b620262330c6070c0212d431d409d83a625d204dce451c71026604c809d0136005a2f0c5e10bbe168c31c46298ed638c20eec19303b912fe125876b097d14f61cf861b108514863eb87d5002d1456044860689b32244360843a897f1c9c470448d961e2ca45b58b7d004a2e4a224c37f1ead107e4498c6f0c6d0eb642b82d110b50e9e1cd8d1285d724d444f816705110ad635681ac82171ab408542a5883e005a13fc479161507c618b83e903e1093e1fd8f5683e3236c51c40e59da235da03dccb112c6375203bc665008f30b43da8d1e8037220456b8adb145a00da00ccf9f16e1005e152807b1cc2006400b801b00ee008c023827f0cea296a03bc07b1cc2365c4e280190036005c023827f14b622a40f880770ebe00dc15a8ca7141e275c4178a1b197234c443b80e50e46211c6dd86631a3e287a072c87701ca36a203dc2eb00ee1d7c00d8019002e274c03d83fb04261364391407b8036005c00c8037056a20a450c8cb104fe296c023885910b61eb434b874f1c0e1ab44e8824f04fe296c00d8019103e1c9c03d418f86720cd40c782af1b310bb629085c084ff006c00b801904fe0bac4e9427f806e0ad403b875f002e006c00c84490e460dcc4178a1b04fe39846078309149222444988a1f13ae1c4c71342eb95d622a420183a6858733a4030427f806e0ad400d8019002e365c4e281f1105e286c13f85931b5a287a0f8caeb115207c213fc01b0032005c4eb871304fe1c8c07289ae84ff006c00c8017089107c61b7879880ef00dc15a8829143232c410d8a4900ee398400d8019002e12341fd851480ef2bac4548076808b0c0c44c8d2a806f00dc52480450a79023e31b86ad1e8501062cc8040808b00dc52486db15d6187c3168629008a07c4730808f0ede2c0c4fa41f1808a20dc43e404595d622a43ce83ad0036006400b8e61008a023e36d8e070032006c00b80371492187c50f85910c52283c1d6802314b6331c4e280418d5a385a01bc03700821b8c52d4041806e2bac454873d00ee399201bc037141e006400b801b075a008c730808f14b61ecc00b801900360eb401b8a0f011e010452d408f8eda0112020ce61006e283c372873d011e1b6c70383ad0032006c00b8047008216442cc8a1f13a2188c5fa8d76811f1b6c70386a30032005c00d8aeb1152215c518808f18f21c8c6e589af13a60c1c201836c811f1c4c15240378db6381c00c801700360eb4011803714b6023c0f88e60811f006400b801b075a008c01b8a5b0aea1b6c7038d97138a1a6403a895d13961bbc3318de2806f006400b801b075a008c26386db13ae00dc4ea89b9097d00de00c801700360eb4011804713ae22a401b86611cc100de13f804b0032005c00d83ad0046275c2ba86db1c0e26ec4b080370d460bb43fe82c31e4211dc6bc8a35146e281473c82a91002077c37b82eb011d0b0e351857512f6359c4598cb1139a280c42f81df05521e944008c0905851ff605b897b203d09fe3718e610db6381c351827e8dc7006c00c8017008e1b8a33ac8a90cc32a0c330427f8032006c00b87fd075a008c17688570032005c00d83ad0046275c2ba86db1c0e26ec4b08a33146a28dc4ae8a051cf20aa43d281df0dde09fc4568637137a19d23fec019002e006c1d6802313ae15d436d8e07137625842c8847915ce27446cb8e610d460bb442b8a33146e3044459895d1cf23c0c790827f1fcd1e761c38799881e0daa36dcaeb11521b6c30980190036005c1c38d1706d6208c622840f198e1b7a36dc89b0036005c00c879d0b56011c57586050d2e163c36d8a1f075a008c73086df05da225c78f8bf9107a259c391839d01da2a3c42b89d3146630442e2866310990eb6575801b003222a400b8c790e4622541c38d1713ae0c1c1d683e30ee61d9c3af8a0f14b608743898799143e318c66389d9138a164c484479995d622a41c3836b081e343c63c801119c51b8634c8da08db718342d1879c8cc31e6c33045158036006400b885b1ab633ac34b8e0713a216ac6d244e3893e32fc6a444a98cca164c70d8fa30a2a1cf42f184e316e22f0458a8b2f0aea1a740258c2d1396) (ReplayFast.packedGroup 6 0xe34090809d104635842d6409d871a186c7b48bdf097a10240e9809d104234e2204c7ed0811027630d8bdf097a3da40e98d3918aa0c7c190809c88133a7c2fe8e0287db2aec5c443d5975e3fac5db42318ede0e2c118434b8ede0e2c5fe8f2500ae08c61a58d9f056e08c21d0c4410872071421042df8e521cac04c4271874209c2069c31d083210244368565078a1fbc68582df149a0f541f680d302f9116603284651765108e1ce8422886b198c60d44258f760aa2211c5ad18ae17d475340778d3a01da012cb5516122d4c591802516b910463f187e5002d0bc641b8b8c848b091449b41fb90ca40aa0a5c4f90f7d042639380151d1a074c06fca8b09e1019644389311d8e0424443806501be331c56787730ece2e0c5b48b7f170a2cfc3898b550612052c2be8f1f17021b845be414b80ca3b1c5aa810917062b3c3ba9021167e1d9c5c28b270ee62da456e8a5d110e328406f87f7161a052c5c685b5086a18ca0a5c37100960c243898dcb121224a44f389d91282099c11c873b198a377c1788477118d04261c388871942331c5678775144e07ec1f888511bd6052c0d28a6718f233bc0a4810885fb0c2448a41fb910e36ea0aacef10c85052e38184d880cb221c424884700ca1a343604065910e2b3c1c38847194216dc66387670eea052c78f824d0636317429a8065148e17e409385fb002e10842b38805087d0196567877301be221c0a58f1f00ca1dd42db83870ece1d540848ee3198e3b1c423866307f610340fd87ad09a2250c17e8675082224543988ccd02aa2fba208c20b1d021a745b6858b16850bf65ed88611d0228cc5188c110b8213a40aac5b708f209fc5b68abb1679052e66385b7034a0e1c4438ca100ca2b3c3b98ed70db218cc0aa82fd02960474486801703f6221c1c3890d159e1d9c2db80df0ee61dd4763843b087e1b044048c5d108e08342b3866312861254261802104aa2f5c7d387311bca3cd217ec155070e16dc6638acf0ece1dd44438847063607ec29a8a4705fa38520fdc5b7198e221c42488470636108c6114155910e328456787730b6e18cc66380651dae1d9c1c380df0eea01643d6880506c63b1c42488470cc607ec07487cf128611642088a4707f6109443081551466037466d4411821e052c21f83fb17b621845318e8483f70b94171890d02960daa074c017023a10345234065959e1d9c3ba888700ca10442de8eeb016239943ec826a81bf331c3758887078e3c7c3a08acf0eea1e343b9880f00961d9c42587b500ca0fa440d882719420e1c3098755049a04242e981a506e21b1410e88db15ba2dfc5c086e30b42167c074892912fa28c406f82630ad6208418e831f15362d5414d83ff10c21eb43c984e081d3331c3758b7f15422b7456787750f1a1ed410e83710ece212c3b9880f1036205c3fb8d271a621cec19a833908ee0abc0748ec716aa206c40b89fb1192232c11b81fa81bf0dc402588f5125225f4131856b04663d0406f48db9036164c4ab8b9e8dc71b8c5bf484b9746164c5c2480f96da164c5b447b59742164c5c1478d9656164c5934741961a164c58841a580fa01e434a8a288213289c18a8109034910be21781e109a238520c5c7a303151c3633287308ba72d0c2c98b3e8b6b184c032874084172c8c1848b20833b06742e983cf04160a722c5c30916aa0094584412396ce0c245a840438246010a2a6ca1316a111665e08b8d0e1a2f3a1f4cfb5171906663b78bdc819b0c5c1f48e9b07a603340cc81f085730a94437428f83d22264220425d862a179c0908c191095093604f8d00846b0c541b38d150386067a058cc6911c1021e12e8b2106ea2c141b780b1010e2c8c0308883081e08d45948c690fd2153211ac40f0bc639ec00988da810f0974596840306de2c841ba8b05063a3d5c59480871656376c0878f1a810f09745908375160a0dbc6cb806116460c7420187b504ba2cb46cb8b3916420184591840306de0dd4582831d1eae2ca435180b10572162c22c83cd02ee08d4599878d1f322584180828f002e14847fb824d1302021c2da880e8f1b365c59c878d166125867cc836504a20a722c5c25d1b2e01841f38b22857309746cb8061164602c444789e0816309745968b2106ea2c141b7858b0162365c0308b23063a3d5c59483e7145605e415c8dc70c6208d215ccd9716722cd46598b32846b386411a8ff682d320a46a088f881632c842c580b102423bd46ed8b2300c21fa452382e310f621b2058cb2101620c7459180610b1621ec73d886d0aca13c40f082b881632cb45958b291642162c4b089cb02d2018459183e7016105a643d8e7b18320366364886c81632cac34c8b3514561c3c0ea81690de623e406c80cd0cc6199459280b1164d25864ae8f2307910976590836f06ea224412e470f863a10dc38782b107991c3e18e8ddd06c9097658281e9164209742c582b9887e10ec2c582b917b23774387886d16711c3e2c58a8f15662c8a2c5c40f08062ce45478b2284bb2c140f4825d09b3162c347425d964207a448684d90b16005c2c0870f0e161854310855d0aca09744b0843b07ce2c8c106830916660ec438a8b2e8b170fcc2c5496190a2108c80944d983d210346cd84d8921b0bf477b48e183ae3612363c40f1cf60d7443686c705b2005a46dceeb0fa61f641358a468723))) (q (q (ReplayFast.packedGroup 6 0x92118c76f1bee0e544fe831f062a015c11841998e2a2d84388873516c6166c5aa8435035a1b941928b230ede37dc1ca80fd03322d4c24a84bb08f23e5c5ab8cbb1b790c962cd8b55086a205c37281ad0e6a1c4438a8b6104ae078c5a9832515322b545ab87330d46205c2e08999197232c449689c908e23f9c6ad81bb075a170a192c76d013a185c25a812d00aa0c920f1c73516c6166c5aa8435035a11e42ba85c1133e32e46b389c91e42078c584809d16ad1cd678b81ac8e1b0e0418a836518f2073c64d4701839e04a21cac32107291ad635a8d1a8c5f1994380439f9cd601d20fbc7ad1c7d06b62cd8cc716b218bc5b381ad16b61a745aa8665073e2d7c2c98b5d0e260e1c0fb8b5308f23d1c48b8b6304222254657854315fd07de5b38b5d1992185c5ab80c716c622543b9883a818f1a7433285930fc228cc60880c70b8106b63178cc716b22d7c1c381f716ce2d545ae8b53035a2d5c3098cc8873f18bc5af8cc7073e2d52317cb5d00ca2d8c7c6862f0e1a2d6c43a83631676006c56b8b570e6a1164584473596aa331c5ac866510ea37144cc892d070e103c12c83c9021e291a386c4cf016118be6638b5916ba2d7c5a9806516c62d543cd8b61099e2d6c317801b16ad18be33288a4873f2d645ae839f16ce11645a981ad12562d5a0d6c6ad0e2606b43d9862e8e07085c32789ea8dc707a41c2843e81633ebc43c80b08dc3403c28485fb8cfe3dca044c5ad0bce17ec12380888d8b11e45ae45fd881e3ada2a3c6970bfa151c42b45d98d5206cc379433d8d521762157c373018a0cf41578c248cbb0dcc39d8f1913f60abc39a4339861a039c19c464f902e206c3c5463183ae21ba317c06516c51856394872b090117ee30a8f68899313242e045f590ea21b22e9c7eb142908560148214895316dc25440d39b2e034a0abcd9702ad00c66cb80308b7b03f480845a99b2e398a28ac5ad0a2915ae18c864e8a770c7c6ba451f82ea3e1a276c3151151112618a844889b71f7470e442389b616c2190ced301f905f62d3832081fb0c7c0be409981fa02620b8c171013105d60ba8098824b049404c40f981f2026207bc0f7013105e60bc8098864316a404c417d8642026200fc01f02f9007600e817c82530074094434b8cba108c1a544e1941a2482267c88515ae2382221c58f0b2639fc5ac441381822c6a01bc88115ae21ac43787e3082600da198c69d17450cae589869d16210b5e22082d708750c963ef8d76862729742678d08856316444e1428b86460c920e0c6972001008e0e08b4d07e2213c18381c1169a0fc41a682111b022f4440d8819157a29e4331828b16c60c44187874f17660ac434886ff0cfe3d5480b80fd020a0a8415b8ba716362cd401183a1177a0ddc221887b105a228c5e9857713ee1a7429483130f510ac65c4830703822d346c0866301ba2f4426788d48517037463a889110f62ecc5e98403051507c60d386ff0cfe03f415981f08517198c40d830706b22fcc15981610c621bfc5d38b890d3a3bca0e0cbd110360c1c57c8abd06120c345b183e7080628ac1ac81611902224443d8bb317a60cc4331832b05620a2c21b81d503822f8c00b812b1eae14ec5cc8f490de6272c4e3895d196217bc1d6851f10b50cae331881b0c621bfc5d38b890d3a22bc4d98c1119aa0caa198c30906610eee2f186e50d3213847a4433180da2d8a097c3310c4a2e242768a19125a15ac0878a231cf232c450d89ad0bc63ddc3728385025e05445a685bd17a63d24493817f00e6092c5e283bb16c60f9c5158e871cde075473443bb8776372a2dec385021e178c7bb8b890256365c73d8ba71a1e1a5c3328b6312de1bca097c385066218945c484ed143224b42b5810f196204bc50d456b8dca178c7f38fc91b2e2f4a097cbbd0bc63ddc5c486e51a1e04bc18383150d02365c5d386651b1504be1b3840f17a63d24097420990420da41048a2481ff03fc51344ed818220a45e844218cc601b216bc2d706090cc62de811996ee03045e886e50bc604ac57c8abd02322f1479e856a82330e140608bd10dca178c414811914322f4c4968d97081e2e9c7e48033021e12543cc8e0306ce094c410882306421fec43d8e7b08423c3c39186c103c213b216fc103144d0466351838501822f444148a19196224b4097810f023223142f982df0f5a0cc2097cd0f025e21ca2dec0c10dca178c5e8858b0b3a2f4c7a4824b0b3e277403985b5821e2f4441488c514321eb44968e8f1e4d167e1fd8d571ab516762c5897f10f60e6c2108c588b172ddc79e80c117a22f1437285e302562be455e856b905228644968075174e365c5e98f490dca178c6db85f3102e16742298829143232c461b83ad0a3f06ec4e740c181822f1422c8b7713fe2e246638ba71086186c3168b991766199434c8c1d177913a624f810b8b321c6c08544e19b2e2e9a261cff30cf911663178842842b19143218183088e2fea060c88b177a02745cc84590182085466e8ba681830e344208271166a027426184651e9211645de8b771e1a2e2423c8b991eee2af453c8b4d043a3b1c5b1830909b21e144238cc70cc62e9c6de891713321c5c38c892d12c617bc0bf8643115e030428f44d99796331c38a870d174d130e440839f12fe340c210c40f10da1d4c3f38ec31239046e08d8dfc813b) (ReplayFast.packedGroup 6 0x267424c849d12c6359c4a58b67122e1e943d384d706c621245a8812307ae03b410b833702c604e409a88cf0c922364007469b86061b42344c71317251a064368e650fc609aa335ca211ace253a310c37306ea2b345648303081e1b8a30fcd971551177644889308b9f16b47dd45b5862a179c77c8f56868b12541a24107890a041c2ee459d953e02622bcc12916720dcc5ea456d82ee30ca2a6c76b0005144e2b6869b0ddd13d646a8d3e82230d5408885d2880b101481385091005136638c830f1211001e65c800689873e64627836689832cac5a181b916b1110607c85dc87270084397826685af2e9c34e8bb2846b1bec5d941298b362ce41b18b51025208d41b88459163d08d61b182351d8e048a11acbc106c62e3466383e9043604a45db82f108b215320c5c76d076504a610d8235088213045a883931782062c5e4871305ae25ec6338dfb046631e44ed870d081a04a42b542d789822d4459c8b7b043608d42208b1f03162f245db8b9d0ffe0b5a0c5c2bb0b36062a260c441046a0c9c2cd8f7a8923130c0ab4441846a086c4ff841580ca062e5c68b9d16f62edc5e98575198e062a11aceed16f6086c5db8b39163e08d45c68065198e2f4c5d582f10aea2f0430e8d1f19763c82204cd8d12ad0b5e0328bd284cf1e4c3cb855f0a2506b620b8415002d044e089811117d5068e21c8441038a068c0f5418b97562b9c5e0415f81320d3a075c8210e561ca404c8c40818331942bb404b876606b442982d70182222c786804b0eba104a025c1ad14a60b5c060888b1e1a1dbc02587b1070e0044763815f0e99012e16b80c1046a06b4529876d1ea2214c66380eb05ae03043b78b350022012c79f8bcb0e2a1f043e18abd11163c345cc838702be3f3c10e83711d8e00946e58929134e099c357818a85af331c0d680eb0b26166473682d7046a2e5a16bc1ad198e03ac2c98e6d0b321ec45cc82358c1a35ca075cba70f622e92060c1ad1cda030442982d71f9e20645298f3f0eda3d441c080a787e2029a060c1ad1cda214c5298f3f0eda331c16b8fcf018208d45e58ab914ea2bd45d28b75163211e42048cb9135e1e9c2e387170e32038445185c101d619ac4644409835a294c3b78b330eda2dd40608b190096214c79f8479179625f466c4235835a39b44298a531e7e1db43b78cc70f621c5453c8af908262e9c59a8b77135e012c23c897d0f461e8426c87310af219b446040c1835a294c3b680c10f622dd46638ba50256214c79f888b158e08d47d242d7835a39b4529876d0ede0c9c16b8ec7035a1ec4529876f0e990b5e0608f6e846b396c7a68ae6803300645bb41ad835a1eb420785f4835b2f4c5e7879b1e7d057e18a823505ae10340cf415d8c3e13d441f41198e4e40c2037c4730e7501660608bd1070a01645cc88b502423dac24a8561072a0d2c77a8409169a08cc5e284c100de2cd41b98c4b177901be45a8f6b0ac20e5477a8233070a3d5c07e8409024229fc77487f31ce2173a02cc0c117a20e140378ba71b2e2f4c02c81191766162c125859f06d616d46ce411980de2bec5d3405980de2e9c6cb80c117a20e1459a805902322ecc41481e90c42124450c815d02be1a045a6892d021e0374201870f06e617bc1eb881b18fd01be0608bd1070a1664037805902322ecc41481e90c42388c50c406f81822f445bb85990e6a2f140378d69146616745d98621035916760608bd116ee166439a8bc5070a092c037859d17a6167c2da836a835b1a240f480fd1046208412583850e66176c2438457020201fc3b282ff0f5a06b442b8bd280df2ddc2cc8d6914661cd45e2824b13ba01bc1fd889317a51cd61a08db68e67208c2eb42d787e20b5c1a64631910a18c2391c7e1196a3572358c7b90d623d72388cdf3154e37c2383c6991e5e0f2237dcba708262aec5a640898a76022236bc01f05151b0e361889a8dab1c4c23c8ccf05f91b0e20786c28d8b2c440768b7e8d8721fc37d886e8c63349431846b78e520492357c5990d5e044c2f742cf8e920b3c3a2457d81f2056a2bbc6d50dad0d86544812506c21ca43b2452b901a3ae43fa45278712149a08dc52b0c0617fc08f811b0e4514ae40f8be10b59149e090847b1b9a12ec07e444380ae367a1d3c6b714ad09ce398891508f224fc6468272872b102c206801686970c5438343259c8a1122118c1d710e1078e3b48526835b22146d841999ae21f14756412d8d160d92084c479102e15dc10e821f042e3e2445e8dd30a5614942e584d701da0132068c7c5195102960f48899074d00961c381ad1a32009472681ad004a02741a5859b16aa2d4c5ae873502122d9c5ad81ad16463ebc0f18727198e110a012c10916ce2d4c39a8b630b362d5421a8b57004a2d6c3518c2d139630443628dbc804b166c5aa8b531ec6029439a8b63086a06b4444857d16ba11e45578731122e2d8418382110e4e08c4412802507020342084c73516c606b40848c030d85042639a8b63035a21d43618a450211029639a8b630b362d5421a81ad014a2d9c6cb8b5916ba1c546c88b61180604b45a98d1f133e359c7cb849509b62a0c2fa8c1f0aba2fb2096c0a516ce06b45ae871516c2300c6c88711025a21d408440a596ba06b40cc8b5b064a1db4052432583322d6c0d687110e2a2d841188817180a00962cd8b3b08ca)) (q (ReplayFast.packedGroup 6 0x1cea178c06710590a3e03380a9015e11e47c9882e84632b24033804b159a02a405582311a8a043c69e81408463019c64482aa83ef012c5668017072a2b8a033c1f715f2019c43d8b0101ff358c056ca051ace02b2033c06701fe2ba2056c0ad074908062078e7b10da09bc2b286c915963bd20fbc06715d2223c07fc0ff03cf1a5c73d8b010d3a23fa07fc0ab015e07da033c06715920dd456880cf80962b340a4822b10f9019e0258acd03d2019c57c8829144228146b383a50f5a02b45808885081e293c11840ad8f5a012c56680a9015e1ec43d98af515e2092c39387651a6e12543b88ff48113033c07e406786de019c568882700962b3404280830102017c02d805d06062264052828f0c420fec201839507ae2c0456a8eb906121dac2a688291b722a4c5728a1b14321c4c4a88cb11b960ee4320885a80cf012c566808915c20c5441380850106020402f805b00ba019c05680ff03ce18ac6dc82010eee1dc44148af91526000c50c8ae519621e6c3f0831a8403014c7dc80f708b6118427740ad8402089c0be406780962b3418a80ad00ce079e0f38aec80cf012c5668315015a03fc06e808915c22b742c880850106020402f805b00ba20a40338a1b144211ac65c8a051c1e198c6dc82f10eee1dc457c8a93074a1ecc3cd831b9602133c57a42f180962b34315805309e6160c41940ff95ba012c566808915c20214041808100be016c02e8db903ce03fc6b241e795ba040e56c882908f219aa07fc22b044e18ac02981e702b601fc087864d0b06120c1a284ea815b040c100822b0d0d012e07f8ae100962bf405680ab015e086c57486a303ef38d437b40ff80962bf40fb837715920dcc568832306de03fc12b85e70b6a07f419b4265863a368a0fbc04b05e22bf20a4c31507e23d9a056cb01015a2be443b804b15fa09940568af916021bac56e857104362ba4332804b15fa02ac057882f144639e472586f0815b2c040258afd015a02bc43d8c7715a20dcc4158a21140a07dc400404b80960d34580404b91160f2c56e8cc715ca012c05580af0d860d8c5748ad10cca35cc6c281490d2e272c37842dd84362ba2025c34d160221d46cb821b00ca0e443d6804b0bea0f2c424831b00fa31743ca83c105b90f2e1a68dad16010e461a68b010ae2086c574806515f20e945048e7907222b74311889a872302ac05786650df10d361a68aec86b71a74800434d8102020c02e808500b6017c07f8a9300ca2be43d983a5140232c45018c9104ae3574119834d15a22a3c7638ad4869b256c4ed4149916623dc07f80a901560aac30d860d15922b741b88d8281ff0214041808100be016c02e80ff123e05241a68afc829305241e58ad082930c540a4433f890a175a191c373062a2b420a4c05d010a017c041805b010203fc48f8db907d20d6c57e833f04220c8c1ad8afd067e08440a483771592289c359839101ba040c5728ae915ba101641486650b2636ca1f4c79b15f10cfe19f8ad106b62bf41e5c37300ba021402f808300b602046dc821d02910d6e02e808500be020c02d808101fe247c1a6c06506b50cfe19f8afd01fe0d3415d8af8869b0174042805f0106016c040834d123d0d6e57c834d8f362bb219fc337067e037405480ab1052288c690814315920fc4537433786de37a2191cad106e605264158c851f9903fe0a480ff07662bf207fc25701fe09944158a2119fa31d41ad426586e631d456840ff8e4e095c448826506de0ddc1b98ac915a203fc18a8a2707e2213c4128103069a108c05a8c610d2909964488ae904ae20ac5108a2319fa39e41ad83f1109e198c6fa42618e4e1f2c3c8880b0a5a055e3608e7c8293052457e821b04c105260a4836f0e4e095c1bb837315922b441f88a27062a0d3460c80b502ae0bbc3a8879284c309841b18ad084c31db456c8ae90292017402f80810106021402d8db9015e0dc4564809d0b36331c5708add15ce2b920a4c2f115fa1db456c805d00be0204041808500b636e412b814904c20d6a0a4c2f115fa1db456c805d00be0204041808500b636e405680a9029208cc1328261925e32644a784790b362b720a4c2f115fa1db456c876715f21c9c05480af029224bc1308c991406135424a87650f5a0e920a4c2f115fa3f343b68ad9042202a405580af062a37ac4ed838118f2073c1a8810f05de125426a898511fa0504564814918e63282178c05d00be0204041808500b636e412b882b144233f41ad8fcd04220c541f8835301ba02a40558739105e286c5118cb91a42050c564810315ba37e42e542ef8e4e1d9471d836882af1c9c3a9825104a603dc50e8016826b02a40578c8909a904a609982ee80d31c9c450403180d21cb439781790252055c525867d111a00c2094c72d0e5e05e4410878f0a1222341e9406980d2101409485090a1e22342b6801682530f2c248406985160c8c2888490801f04d4094838b025201a43b7800f111220ea034c06517922dec1788b8d198e0fa45e0800f066e01a4602883916ce2d4458f841581da1b5219bc889001d0bc6008800e82af0f2c0ab400f801e04a409cc39d1991003e2cd800f026b1ff4094400f801e186c20a400f96f62e345db812915022b145808b1f198e01944458bc10c3a2eac1f482f117a6394467d8d1f0aea1e145e48999133e268c6088ec70e26) (ReplayFast.packedGroup 6 0x2ac454880810c2618345568aa108122a5415d8abd0f362ae4522811909522aa2040c067156a222c7d18a9d156201dc5468d35152a0dc441a89291a4e0e1c6788aa101da0f7a03bc067013a2ad2033c0670e262ac2033c0770116020455287eb13ce27bc69388b901a203845488067106a0dc429e8a8c81c31fac55889ed193201dc0458081154a0e2c7298a9d01022a9403b808b007200fc07040d18fd62ac44f68c9901022a9403b808b007200fc54a80d11ada0e5c54e80e199e2248c55040d180ee2a543f58ab113ce349c0458081154a1cf41c08d3501a233c430b82111542318c54e40d19c360e046788542819f361463485768173131c057c829190e3a92056c3890a7502ae3d688d28117222c03b4085916a03d425680fc81071ab434c800f0d862ab2040c0811552166401e803b007e2ac43898bf08103331c03bcac1007a00fc3b18ab080cf019c39e8a910efe20d41b884591519019e55887130ee61dd454e8a91106a0dc410e8c63112a403202fc315049638e41be8d450d1618541a7405d91622d1202dc299052605d40b6850700fd0146032888f18ea2d3c02e805f00b60144424405f911e21243e587270f22223c62e86c080bb01945df405b80ca223c5bc884900ca223c4988b8b08f22f1c3898c75169e1fdc1f38b650d660c24025859300ba016c1818909166e27646f3405d80ca0f9c5b287f70d821acc025888f12622e2c2c98c75169e0c2423c8bc70e26161c4cb873080b7010403283e716ca1fdc36086b30096223c4988b8b0b2631d45a783090a2e0f5c5e384790e261e1453e8ac100ba38545ea87ad1b96242440e89e713b2255406887450e8e1cec24c81ef043e058c175902f0771014636080650b0a2efc0288bc700b62cdc3bb897080b70194360858500ba016c5ea405d87e61b041f3888f0f9a3fec62e820c80b7087402d8065111e24c45c587f70d821acc025859307ce2d94184851707ae1e1402e8b9b12122504360858500ca0f9c5b2830907ae223c4988b8b08c60cec58e80dd0c3210bc101405d808201945b2821d0e7a0c245c58a7d0fee178c2c88433017224246e58953009625044d389e70d5a1f24231833b0472257c4fd80e7054e3e541db81bb1db50146447805080b7223c03287130e2a2f1c5e680518ed20982025cba700ca2ea2013c041004e191c028404180ee2b840338afd00822b940578dd911122ba418d857100ca2be40cd80ad13990106057807715c20204041805d010a016c02f80ab1526019c57e804b159a010458086c310ea2ba47c78ad9073e022a020c0af00ce2bf40328af900ee2b84040808300ba021402d805f01562a4c0258acd0082370456c40af80ce2bf444580ab198e2b9403b8add00ca2be4570808101060174042805b00be2a4c0258acd019e2ba431780ae819f01dc570808101060174042805b00be02ac549806715fa012c56686c30c4e2c040208ad8815f096456c40778102020c02e808500b6017c0338afd00962b341ce8077160215c4361888115d236e47298ad919e22b7423c86650b261d644a7407780962b340338afd073a0214041808100be016c02e80650956331c6648bfd15f236e456e8ae50c262b6403b8ae88157012c56680671e122bf2054c17100fd022e57486990335019e16e8067105e288c73c808b15c203842b886991dcd022e04580fd1046017402f80810106021402d8db9015e033c56480fd00ce012c56680a9015620bc5118d21028203840878b0114fe37b2067c121116a180c56e8619020502be0338495095a04d456c408b80ce20bc02e805f0102020c042805b1b72075c58080af15d2019c0258acd015202ac50d8a211432288c6b3892d1a4203fc1ca8891019e2bc4745810f02822b2409081e915c218dc572867b0d7a022c385864d0ab2155454440cf819e2b442018ad511220fec033873d0e26372c638858f15f20e542c0804b159a0c0c20680451f06404c56c82ab18aa0a3c2ff860915b903fe5118d21019e2b44033814301fe2be20a1c04b159a02a405580a51592050c07686eb15b9075e0578ae900962b3428281cf83ae39ea057c067105a019c05480ab015e2864511892d1a4239e40e7810f02822b240908ae1079215c435186f6839f012c566838301c2338458040e19446288405680e115f103d60908d1d19163dac2b0839481c339e405580af111e079c37b40cf80962b3404280830102017c02d805d06fa0c54067815115b236e41478add07e22fda067caed15920c9c03380a9010202ac02d80cf15b208c414785e3105e288c6908143028203d405d88e5022d033e564831500962b341be806701520214041808100be02ac02d805d098e033c0e78a93105e038450d8a2114462b846938c3b1a42050c0a080bb0441073e18a804b159a0df404280830102017c02d805d049638e46a287710d16073c39381f7123e350c1f440e1864e019c02580a90106017c055805b105e1c4c50d8a211446349c61d8d21028603d406e88e311ce0d4448d896d04221cec23e800d094208f46b540cf819e2ba45648067015202ac1788a1b1442288c6938c3b1a4239e40a1814101c208845708ee706371a64351857084430204041805d010a016c02f804b159a043c6a28a93064e2a1452085e3022e334447588ef046624647e289771ad6129400684450442))))) (q (q (q (ReplayFast.packedGroup 6 0x288461d8a051502391c289869f0cea08fc11087b7015d03e63d9833081ab2f445d98ba71c6e2f4a01cc5a3126236b42ee859b0c1e03e406a81450dfe1a4433f8845021a00e47e388730cc601847e58b5316b63844723410d85263fcc133855b0a1a0c6c2e640f99262183c6d685dd02b601b41f386ff0d2219fc1488293028e0a2c07c810d079a10ac2148158828f183c2d18485095a1cb41468ecb07d60c6c0a384ea82b7183c0ad85a316762d8c0ee82db01f20a441cf42db9b5a2d9c30782db16b217745ad869d0b362d942d185db052204342a88b5f0f663d741b98bff16450516498884f084e10b446f40398b46035401c884f0bae176c36084870a5e03e473a879680730e6c2d180d505b636b42ee89310dfe1a44148884505fe00e42ea80f9051a14dc00b86df15be409c15e855b028a1812146c4b711f500e61cd85a31d9600e4146845717bd0a360868267051a005c545860081ab1cb439780f901aa11020adc3a305b6177417a839b00a60e7c14883990e5a03e4086815a873f213c4cd86c087331a4414883eb07323b2c0ad848502190e6607c84ad0a310bd66d685dd00c1040608082f485b719fc16d8f9a872f0e0c1c9c3211c110a4634886ff0cfe0a441c9427b86e609ea1c8c599135d0bd61cd82f487033a4c415427b843a334a123c05307120d3400b824704f601fc24484f30a6a175a08ec11d02f50d360298389069a01fc53d848504f6090c326857c84f709ec15b827c869b12242bd84f2826f012c4148ba8809704dc43a804b069a00dc1c086c118ba136c1c543819d9e04da1a6cba100ca3aa2138c7b901e904de007804b104e01941b18380809710d40258b7f11163caa025c88b069a2c4409b8b6d104e012c1c88b9f174209c465b8ba3114a2e3a1c8c34d162218b44448c28869b0d341b18b42869b2e8407687fd16da387c4cf8c3107c62e9c3cd8ba5073a32e44e48d671332319c6588479025616dc12b88271116332410d8cfb0c662e7c1a68ba300362bbc0128713001e127439d833d1aba085c141833a8717006c56b86c3081e1a021c0c34d09810d463618065081e39ec65085f5112e15dc2fc82e30f390d367638ba8868b028c04f84f08683069c1f7433ba03602e219bc6c11e650c961da80b8807b0c7c01e432381fa049451242df85be13fa18dcd930dbd035606a86910bb50bc61dd8b9885d71ca425742df931203d2152c41d05490b7639787968597028c1c1839513050b0618e8017082e0b1a088c36906ce08cc08842bb976a2e6c38286991b2e2ea2157c14f02950aae08180b8854f141c3c8428f934a2e12134c689172904461fd811081ff03fc02f426380ca2ef2130c0af00bd04465398a6a80830104088401180823c4a003c0410022001a084c01100820422089c0110082044a0a5c0410022052a12ec0410cb9096e0208011055d096600880410b85085600880410429064e0088041032508fe0208468817b004402080bc846300440208268845f00440208c24831f01040c7422180820044160421980823b6a106c0410ba5080e008847e83ef0044020822e83df01040088c5e82c70044020816283d300444ef41e7802201042a441d7808200444d4419b80223f820c5c0111f1105d60208f8081af010406b417180223f120b6c01100823eca0aec04100223eda0a1c011008240ba0a0c04100223cea09fc011152d04d600882ca8237004445341198022227a081c011114503fe0088c0081eb00440208be8817300440208900815f010400888d081230044020823e81170044020809081030104456406b808201aa03bc0411191019e0208c0880bf01046e9403f80822a6a01ec3690e020d9201dc83b107a185c3bf403983c2047c0ac401180222ab42ee803e802300fc0088ac1007200ec548837706e62a3416f8a94807700445608067156a02bc01d8a8d0a4e2a941a08076807700445608067156a0dd454a83f100bd00e6558803b152a0044560803d00720204548821d0c7d02060088ac1007e019c55a86eb157a20ac05c8a19153a24b407080808077004456080390076022c5468a2701ba348a045c2df007f2ac455080111582022c5488067156a20a47d48a211ace00fc54e80e1896a1dc41c1839908f6375c35b403f807200fc491408b954200445608fa901162b140088ac100ce2ad4070837706e62a3454a812104ba0c942f384491552028c25e825107f614545568d5719d503860088ac11056288467e80e1106a2a52070c039007a288467e826304220522045c08b154a019c3f48ab48173004405c8ac0815f00445608067156a1dac3b880af157903463b884b50c32046a045c5e3154217c449f8a23002220a45604083881e18c2040c077154900460338ab50022062c54e4077807600fc2f983c90d46022a008c077154a020c56280d1098e00ec01f8011155a1a8c12d401180221194546401181062b140408077154a00e401d803f00221ab43518aa9155a194c299846b01ba134c4c288fd027e0dbc0ae4011810203840088aac81c300fc03b8aa5007617cc4d58d6701a2131c752408381a2131c03b8aa5007600fc6cb86c315522ab42cc8083043217b2068c0651579022e30f8ac4810301dc5528aa10b2200e401f8ab108f2134c4bd892d124901de0338ab5111633ec03b8a8d00ce2ad44458fa3153a) (q (ReplayFast.packedGroup 6 0x220c621824d0aed0d360258ba9024211241d583fb0d9a2eaa1a3c7ab067f30ec510813685df03e41ab8ba681f30dec51d8bab04360cdc1ca83fb062a3a643fb8137143232c4481885910b62e9407c84bd05dd0cde1bd831506c9084e1fd836d00e633a418e8b2b1686084c5ac4335962202160428b2a866721ec46b4331821e380a18dc6eb1d55008610d8dad0042115428e4021826e36b40108a1919620c6c195c6eb174d0c6e5d58e2f1745008617d831b07f6012c5d4821b17561cbc195882d143232c44968021099a163c0c384550bd6217c24a87ad15110cae0258ba9043600841b7831f04a213341b4858f030e1154087899086371cbc010831f1c060944087836506de012c5d4821b099a163c0c384551a650bee207887b002a33b475542e590ee33b2075c0eb10490746207887b0f32074406c42d7837606fc7ca428b8f461e8402f40fb82fa0cfc07d424785ca074c2b28016815333cc70c8ba10096202c40882e906062cac3c0821d04be1c9c119879100b60f3c145845f0ec9016e14b829300b6005c2818a170151070e181838f087104761bd8315072a10dc0cf81c3069504063128101023a0b5c0298247069a207c2d385a31aee0e5c26242d78c4a1ddc16b411d83c2047208dc11b12210bde2d6860685eb1e5c3c986790abe2b2a07dc17d0bae176c24480fb00fd0b6e5118e79058e11c412c41c5860610e41998e31038a1482167c7131ad60b3c19d42d9862a309a06cc0d91b0909761bb8f5e84b70874338825d0b7e096a045c08b12790b5e1a682fb002d0b1e5118e79143232c42ec429194a60a4473e8a530f5a214c1f886c107ce314c29a868d0da638541ea8303181d0a463088a5284fb2d2c0768b1884cf1cac39480f71881027604e838d10c61b2468287531d8509867a38bb88443199445b41f78232050c43040bd934e257465c8a331b7a171423980bc83e327e46ff41e983d208fa0f5d015013107763b687730ef200ee4408387007607741c5803683bb103c44086c3112d05660fe8254828f027c20d82c6828b0bc45d9410d81ce03bc07f40d599361202066c00307e2213c37f80cd05660522066c003062a000c1f8884f0dfe1a4c6d682910bba1bac7aa80cd01aa289a07cc5bb01f20b5a06ac0990e5a1e4c3cb86790abe07ac00b82f705b20d1c21b40cd87e2213c1488dad12621bac2148d8101321cb43c9879715be3e2a018c3f112620c5c61c806d0dfe0a4c6e380cd085207c46c040038b361774375803100060f9c61c80d5176a2f445bc8bc717521a742108f4681ab000c1f38c39006236b42ee86eb1052286465881470d261bfc348829301aa16ec42c83fb19e6371c1e886790dad0356375859b0bba36b40a2803100060f9c61c8829143232c45118e79028e198c37f82a101aa2884502810d187605645b68ba3162229940ee87b306ea0cf41108ba082b339040ac40d594f22ddc5d98b1b178a0b5c5d380d51eb60cf44c683550f8e09820a3c06d000504365a28fef1c6e1d0a001c031028a24c46d6859b0bba1bac0018267021a2d147f78e3716850436375859b126217746d681450062000c1338829143628645118d31196239e40868a7916ee2ecc58d8bc505ae2d8c5d38ceb04f20dd41aa8f5b061205046a68bbc821b1bac2cd89310bba36b40a280310006099c0fb810d06ea17744988dad0b3600c437581450006099c0fb8159028e018402b877b02b6213c33186ff05fe0e0c13e82331c8216ec5d68ca5175d051e5ad814716bd099e02b8bb517a22de45e38ba90d3a15d43d98f4710ae198c51a8a0510020ba442783f3085a1dec52f8fca8007051402b867f0006213a0fbcb9f16da2e8c5d48b4316222d642ba87b31b7e0dd40dc8f5d1442286463886a90d4e281465883fd015e0aa440089390251000e49888450d8210b41fa859b0dd6169400185091496056c2d48af7041107761f3806d1872198c5cf8b6d162215d46b7415b87e610c42168a5e82b32dbc5b981478f6638da086c63d065622ec58b4031828a015c6d686eb17a62d4458f8031175604342cd8dad17aa2f245bd8dbf144639e45108c3b1ace28141ba86eb17a617745db8575150201b433186ff0d22391c28986f905420a4c34f81d9028e2ce47908bc108ee088403381f6828f0a845ea8bc91b7e288461d8a1b1a62349c5e98a81066e08443928bc10e2611bc3d2820c8063166c6d689310bba000c61c803107e610c42168a5f1f8d05166d685dd0b361bac01c8147028a2f545db8b7b17922e744148a211432359c4968e3d00ea11ac5d58e4f0b4a19fc01886e0828f2e642c58bb2828b1bac01c812b028a2ee40a3859b11762efa0a3c5dd1e3905162cd85dd028a2ebc5e38b731e962e544148e4702d228640c68cb1016e23143dd81b3027d05162ee859b028a2de473b88ba828b1ecc2ee859b028a38a46f08bb4828b1ecc498859b0dd6138c5cd81871c6e2e3c33f884f0bf601b41fa8427085a142452585a915ee3cda086cdad0b3617743758bd5176e2dec5d58b6702462d445e4882914362864698871d125a01d45ce8039163e0dd46ef810d0cc6199c5e48a8117aa2f043898d4d076201dc42785a102060f5c10b8334821b166c6d68bd516f617745db8829143634c45a886eb17922eac50c892d00ea2e7401c8b1f06ea2d9c6ef8a231cf2) (ReplayFast.packedGroup 6 0x71c34d8003174600840178b8f006a010c10d806119022d62034c063174e223c0018ba3004200bc5c7803500962ea40218b4304361c9c3e580690f2218a42a9855d10522cac03089c514420dcc5ac840719fa0f9c05440639742000c5d18021005e2e3c01a821b0f362e94393813700062e8c0218063004200bc5c7803517561fdc26081cd1455018e0178b8f00062e8c01080351756018c05580f3174904de54586de815738945198cd5026d00be10d8003174600842f182fb0db1008603180031746012c5d48043168604f45d58021171e02ac1b98b2b1aae000c5d1818104362e7c0258ba910ae356c3d683fb13ba2084017814d1aa502ae0108b8f00062e8c09e8bab00c6012c5d480431686086c5cf882d143232c449680ab10360c246ad83ad074e270c12c40ab80962ea40018ba3105a28646588021171e04f45d5806301562e9c7128ba50e4e05341f38403063a28ac1e68e1900b639543c8414d99622e9c7128ba5125a000c5d1804304362e7c26088571ab6092c3d683fb057e39cc03940ab81561bac5bf40ab80962ea40108b8f00c61ae424a80ab174a35fc38a8ba08157000c5d1813d0086086c39384bf0f961e440308a890f262d6402d8a2a8043012c5d480431686000c5d180ab105a286c6988cb91a4e04f45d5806304362e7c532814d165601845ac8efd00421fdc3758b7f0d8a2e8413d881b061a2354781825a8043086c0018ba30086012c5d4813d00c62eac0a6806116b2100c1f380ab105a28646588ba71c4a00845d2414d80962ea40018ba3015620b450c8cb1070603841258ba110b607241fd821300ae05340fc406380062e8c10d8697027a3b5c03180ab80062e8c0218b4300962ea41b7837306ea2cac588824b024214ec77a85ad1c86181a031c21b00062e8c34b813d1dae2eac0218063113a2e847b58057039201845ac80ab063507260018ba301e60e0c1258ba51dba3dc2031c00317461a5c10d813d1dae018c5d28ba116fe012c5d48043168620b45108d67143634c465c80031746086c5cf8a650e2a0724595818101c22d645b68f910212372a0e4c7151a6232e4693821d0c9e1cec19c87030f46316c117413d90f625fc6a782b880c71a5c0018ba30436018c09e8ed680c71a5c0018ba300862d0c10d813d175602ac5ac80f300c504f643d8e8c81e71c9c12585af072a277403980fd024e38ec74840ab80062e8c10d8b9f1db20f9c2018021863a38642d68c268007000c201804b1752086c5cf800307461cf40558ba71052288450c8c3b196200845d287af1ef235f45d58e2508ba09e4042c6a904bd0086010804b175202ac5d3808500060f9c0218b43066638645d585ad11762eac5d38ba10d2e2dfc10d8b9f00962ea44148a231a42288461d8a1b1a6232e453280071a922db424a85ff0c0e18640878b110d8a0dd409e86e909e902ae7608002810b000c7608ba700060f9c0428c4d17550216429833480431cf418d80cd0042000c3758ba71afa2eac3d9804b1752086c5cf833505de02146388f5d144206fc3538c3b0746096473f82cd01e5000e39e8043174202ac26381c916fe000c1958ba48393012c5d48829174202ac23c821b173e012c5d4871316b2010c5a18a651436349c631821f042e072445e88bf031605d44f241c98e26286c6938c63043a28846b38d31197211e416d804d06ea07246ef810885b71c4c50d8d2718c6085c10f8a211ace32e423c84d709a6149424c81ef021a19c408485c6800f11e438988290aea35ec50d8a21043a087c10b8d67000e135c0c98175127502ae0218b4316b20c245d08713067e02ac1e3804b07622ea2055c04b1752086c5cf833f16fe0ba45d28b6d17421c4c5ac80431686178c09b8a1b1442286461d8cb106662eac0308dcb0ebe38ac13c82db0b2a02445d38979111e12940558a0685b722ec3af8e2b04f20b6c6a4433f85d22e945b68ba10e26012c5d4804316862d64184821b173e00846d686eb17562e9c0dc87b3066a182c177838118e23d74652821707fa0ffc353833a866b2eac10d804b17523b5c45d42e997420ba4195c79b06550bbe0218b4300962ea41b98375066902160258ba900862d0c6df882b16220dcc04242e997421c4c0258ba900862d0c5ac83090762012c5d4821b173e1e140218b4316b20c241e382e91756033c75542e98f7a1c6c41483b111a628646588e490ebe38ac13c82db864a113a12fc2cd04b109361d682da804300840be41a587c20c5c1a9834f071e08b207cc05b0f21010e0218ba500962ea41ab8ba718ee2eac0a481a501f208cc0fe85ad05b22e845d18829195a35720d2cc771756010c5d28357174e086c5cf8b8f1dae04dc50c8cb1125a3a5c5d182d90b1e17bc087892719d102ee05d81188087012c5d4821b008620a45118e79143232c45c78785173e0fc4755888f1c0221445d58ed70cc6356c37983fb03aa3452067c883019d068e23c8b7e80870bbc11981a3092a010c5d1833f0d75010e1bd84bd097609441298e3300860d2a0d1c785049a068c755419f862a0dec2248ce9086e049c0cf41a384360bbc1258b2b04a208cc447814903462c4445a81a50459068e0a4821107e20dec10d804b175204ac09b8377144233f412f82e9034509365d182ef04660d1c5d3837b04360d3409b8a2118762b0c7bc8bab0f5a))) (q (ReplayFast.packedGroup 6 0x9543d187a10e2a178c15c82010f5a1f6c3e987d90236005c0d580bf134e279c1158ea1008e31f412f84a1007e1d1a05fc2670b32076c1008cb9135a26bc0b18e0f0b8222bc18380a9017e08540b081ed028d08ae12a81db0fa6046c13385e30572269c2cc85ef021e279c3ec87ad0e2a1d1c11982a500e507c613385e30572269c75084a118fa1c5411a8665008e279c1008eeb0f5a1b243a381ab007d074e11a82670cca21dc74e82e50fa60d140e9801703c6155c0b5880b1b1e1dac12f4163935a058c27d864282c726b44d788af061e058a0c2c37d062a213c0c2834f0682089c11585ad0dfe07c212ac1db02e21e6c07c42138e561ca418a837f0c9a373410941158a7e1664253897911e204548028644847712d46eb85ce823312944b98979023208ec048420784360e645a68139040e0e74416825507320ab45a6439d8732033c5a64207944639e450c892d143632e410d8399169a2d1413386eb1cf6033c59f8b41040e199470783850e0e2c1a1ccc13910520e6440c830710f6288461d840f1cf621b43d6856518262d2c46b84cf002a09ac60b8b488733286c2078f0b10f6099c4988015167e100461a425586de081e4418345081e0e64278826b038e0dac1b3843f040e0c0c67682548733103c44187d910d90e5e4148a1b1972383c331883285e724b465885910d46383c4e183a7075a05d407a412d8e56094409642e18bce0b8422440bd8d5a02f2094c12905e506a63b581a8833b100c0ce411380f2044a01bc9b7006d0e3631e8694803b18f400e401f8c7a007a1c5c63d0db1000e32f80028713196c001417982f2000a1c3c50b00050e06342800286c7195c001416f82de000a0b9c173000505de0bb800286a719fc00143518d06000a1a6c6cf00050d2e33d8002868f143c00143438d96000a19fc51100050cd62848002866716c4001432b8b56000a0e2c5a5000502f62cc80bc83530e3c0e2419d870a1c3a06cc40f01b1041e2d3810681d30e14074411383520672086c029021900060008112845f00b41174203805a080a18fc40b17c9019618f806480870dfc021428d8e5a0a32171c7291d21078e3ea81e283f70b8c0fd431b90f21b1a174c7270ec10a661c482e880b70a6402d43138d22266a122c72b04890bee189820085930b2405442ef99560802043c08704bd0ba609080ad0b5a091a16dc1b104b10afe32c8002848f092c6e6836b104203f425d8e91048e181a129c8210e56094c39482be8587048465e42bf824a0db215dc36506f60e0c030400f801e3d4a15cc00f057509ce00785e084db003c3304023801e008a131c00f142109860078fca84bf003c59b4235801e2ed2100c00f14f90776007863483b7003c5e64171801e2f420b5c00f16f1059e007863882cb003c5cd414d801e18ea09ec00f171504e60078b4e824f003c58e411b801e2f1a07dc00f0ef503e60078bbe8187003c3c1409d801e1df203aca7f08160b0a032c1271ac1011e77085990186401448a89650c8900ee0b38170806f03e43c940258cca011a007c3630436003c763802504be003c1c387e90766103c09e85f50ea6074200dc3a110a1003e6638827000600dc03a86e50b362cfc07d800f0d3a028c440803a801f00dc03a859b167e1b9407d8b85013a01944458b89029a006c423800f0cc63d1a07dcec7004a0c245c2809d078e2df476f82b880eb086c01b859b170100de001809d1d8e164c10d888b006e2ebc7408847175a198c45b40379116019410d85b7000602740b58037178a03ec4cc892d00ea2e6401dc01b06a100de04e857502d6000c332803b03ba00dc00d869702362d045a38c1d1691046e2db813904360274263863302560e74681888b00063b1c0128309046a09a4649811b1f2a043c3cc826d0401046e04e86650b263b1c01289a712ba32e44d689cb0b82347c6108c5b115e1bc42368bb902ca076c38f811a846b02740018665043616dc2c984c704e507760b5888b06a100ee0b58065007505ae0018665001e1a740b5800f0d3a027433280650b263b1c0128d1f197227246168bc5082610545a6416b813a0984131409d9d8e00940b581dd043601946638b770006203c04e800f0db60d8c59e82bf16e61ecc11a80b2857f3b1c01283630436027412fcf0900c10276445821b070e103c1d98e7b0bea159412f89c1013a0364135834503a207841f28a4684bf05ac0ee8d73081e0e1c445821b04be18cc3eb835083bb0afc1c381dd187d0afe3fe83631d8e009410d806082d729dc4458eee811b02340b540c1818221aa15cc49f051e1d5a133cd970005097e41e88d70c65096e1a1859c846b1c4c5b842139042099a0fcc4950ca1072635384528347043c20f414d80ca3c4209bc5990a7217ba07fcce7200103ee11a8b8881572ebc55f8b84815300945b240a3801e2f52049c4fb09ee03fa034c6ff01f5018e18a836901262892006c23d03e6003427e404b863a39fc613872b0e52147c09288ab06d9010e18a83f909da137201ac4b1002d00be42783d71c19008618681028007000c5d1821b004200bc5c780350086028c55b404380062e8c010802f171e00d40258ba900862d0c10d8ba100c62e9c4478069174a1c5405486df0a4202ac59583731056087450d8d2703c61bac39d81a316d902ae181876b1d7502a6447802103a6) (q (ReplayFast.packedGroup 6 0xe2415f860f19be04c413942a78e5a0a9a144cb4b167a2d042748b48830f39442a086ad0b1218dc7518599075a3cfc7a8854f092e27ac0008f3881ff07140be81870512224c356863707f60cc407f428985122f3a120c1c504820afa17dc07900d10a062cc85890d5a0e9c3228255050226c433b42f78f46017a160c691038a03c416085da85570c441d78c5109f613e415542eb8e122f4a078c1c501e2176a174cc6d05cb162442b869d172103c60e2816301e2175a16dc81b0c910b4e34c869d17390b46675889317210b0619a8162855f0fdc6d54243848600f2144cbc10dd63db20c4c2510079060e2ee800f0dd62ec40c48a5303620d4c0c18bba83631a747ae41898dd62ec40078bcb14ea2eec3d381830cc60d4c0c481b105522d820c1cbb1001e2f2c4158a191962074c50d89511a621e943d38a75109e01b41eb8b611342114418482a90286085c0a0893503060a22154c309105631fc50c83db196208fc715828308a202ba0d8c1811762003c5e58327181e1d34036882b0cc60d4c3588a1914461a746588e791eba074c1d687f905b61bd20c4cbb10d3a2f2c00787a510561ac47ae8a1914461eec3fc8cb11cf2074c37a81890362247a0edc79b03b5000e03e884f0e4e0f9c00142959e5228643e082d104b232c449683a6850b1b04348814710460e141b384271261074e67581c506a60a1436083e707ea216c42c8d5b0d2e0afc1c4852f066a2bdc2eb85df14a6074c0a2428599d6083a13bc48505d505160a28903172d085613a82770eee015a04cc319052a02620afc8210e5e1cb40af41e1866a1e5a08fc1e1023d07c62c981ea8397072c42e81ac83972084396817907a5000e0d7833519ca000c15f81cd03e106b61498ff3035a0d8c1e8416f839a05bc0e582bf057a0852040c6710cde0f74040895884e319bc29485ca84ab1eec13841af8e4e1f7c0d7423b930e286210ac33500fd084e1f3820f86a6213a0fdce37046d07c600b820f05d107ae38987b31e6104a619f8002823f047c30c817a81171aa4353885510020aa4099808b0251078e19a82be827f11447158283027d04663d9882911a60ec445d8a210b2a16442cb854b0d5230ec08c41af868e1e4205bc1191a9100462b986a3105215d40ef81691442286417d8a05125a02dc7ca81af0022109409f41d98b3216241d683a713c6153c19241b58c161bb443384b5113a015427585350aae1632020c699008106a61938373010d069e0d38375163e2c5c58d901d1625069e0b28375161d055670182f6829f198c6d7834a829708cc19b400f8436003a039c24b00e502961fd80a4818321ec73d840f018207ec77a4071870201c2007c00f01f102fe40d869d0692215a007c255001e3b04054408d88060f3413282d30872397c7c2407186a201fa035c0f513121c5462884fd089a2a1a023c88f1099003e0238255001e08d4051869d0549003e0ed8255008e02fc0f585b70e2a003c0358139011a01c2077c34d0686005a046c88f07e205245138237035221440d3838d00fa08b453385e71dfd01c605181650b22245449f8f95021e01c44898f5880d7028c3d187a10e2a08d4100823b00d61f043e1808d02ca164448982fd12a6333449f8c5b1f2a019c0a080f5036a0ef2046c7c30f821eb43d187a10e2a080404680ef111e076412f821d0f92019c07a81ab1d7e2764631816b03c61da46a3839504a6005a077c715141502362c982a480d708ec05187a30f421c54100828501de052c0a785970b2a084c4308217146628c44a2895113e21f241de806b0102263c482808d09f9053e051871517b5052e38a8235040207c2077c7a30e2a08d410083fd07fe0a942c98665042a049c0778abb02960552077c6650b2603bc4d9814e854b223c11b428581461c5411a820102ca1644651891305fa2f6c4f98ccd18a2316c2a281408477028c3d18715046a08043c4888f03e208de424884706a21b0210ac29904be363c0b58769047503be0778c11128a172439c87c8842708d41008bdb10c2062c519805f1822251433887c90e7207ba0ecc88f0c51003e10081db046a1c543d18047014602fc3d0825503d6003c0f8811b06ae04e40ec82fd103a3d844838bdb199a24fc4a589d918760fec11b8213042a097c10e8c9f14d61f24119822f1dea0ce41b88126846f08d410081650d42316c0a041d9840208d438a87a303e21e842ca8213021a066c0c5897300be19c40ec825f042a21845198c11128a08ae64787c883b319c42c881650b2a08743e48947128225246188c3b196239e46318a6b193a218411984a507f614fc77a86f103b2049a109c715050a085c109825f046e19cc46e89ee84270a14447821510c228c44a88212842b223c6d38351108d084e68383b683e3164c332891317b626cc1fe83ff055e190a0f6c6710cd104963948213024a09b20f5c30906ae04e205fc0bf04a9074e307860719be12ec0f54163857e400c00140f181e2243c7bf8388828f1894686404b9cfe012c39582530e520d0c0bc82c0808f095402380bf8dd604f2023c1db04aa02fc0238146817f21dc05f869710d502fe05f8147819e059205fc23504ce19942c988770f461e8438a82010bc621b44358dd1068a005c2ab880b18ee04e40e9811b183a05ac3bb825f03e2058c20c80a8808f08d4133866503b6) (ReplayFast.packedGroup 6 0x349c50c8cb1070601e404f81bd144230ec6b380a1092a05344148a191962027c0c186a30d52041c24788b11e962df45878e8505060dd40cd418390522864658809f10ae22ec0428fef06ea2c5a083c6970d3a0cac2ff40a19a922bcc5c2408590522864658809f144230ec42b885b11763fbc8118085162e03b4154404987ce0c740d7807b0091027e0798181013e1a8c458848f16fa2c3c0768a6106ea0aa204fc0f3070608f4393824b10ae216c3d683fb0eca27742258e7080f3095c4148a191962288461d8a1b14d22c4c5a28b8106ea1c0c1a1823d175e16ec3898c71194a22ec0cc82cd037e0cea015c21b00562eb458a8b471b7e286465880791776389434b869d1e3a11541a982410dda0afc538890e80f300ac10d807900c20a4c5ae407980562c5410d8b471b7e28646588bad00ba03345dc80690f663c7442b405d87060604163402b830600ac39b821b005640d402e809f00f2027c10d802b206a028417d83fb072a3e7453840a18b46294c10d88291c6e28641a98cb10382090204fc38304ae086c01590350076090c414817d144228645118a05196239e40e983fb13ba01cc07e832119361bf40b380a1013e15d43f8808b0dde3c9c3318fbf0bad00ee12583830436168c07082471052286465881d307f6277476488210075017612b821b005640d44158a211432281465881d307f6017480086a301161e6c7a682fb172d017610d8183005640d44158a191962074c1fd8a231cf224b450d824b13ba01cc410882301fa0c8401d805d0dfa059c168818701e100ee2a382e30f5a38dc16f402b8306086c01d802b06de021c16380cd00d201e60d38b49116222ea034c5a305f6182c28e839500d212c403c81070b790b1e10d824b01e608f401e816702fa309c14087ad1c6e0bda015c03b0306086c4158a21143230ec658892d03a61144015806115fe2c8c5848273067208e416388ba84e7114410d81d3062e123c5ab83ad04b206cc3578169038a09cc5a943178e4e168c61384cd09760c5c44e855106be151a18bcb2316a6030c2e88df0805700ec10d882b143232c40e983fb03060c5c06682fb04ae20ac50c8cb1144230ec042802b162e4074587402b90562864658828308a238ac0578a1b1a4e34c40148a21140a0cb47ae88b10116377c015432d9a4e34c4014832d1fdd058e0e28353090a0cfc0b185de864b32c414184511c5602bc71b869d0f660bf458b42fb8706182c764809705f6041a18bc38301e608f44ee816705021eb40d882f68503208c3938324810b11441408b5f1aba021445d42c78d520962140c3fb01e62774039848f01fa326c1d681ab04b100ee0c1821b14d22c4c5ad8b451d0201841ba882b143634c46ef825500762eba12ac82b143232c45108c3b0f4e1c4c63881990f4a050201dc38316b62c4c2db80f3047a059c17b8b9106ea20ac50d8d311bbe28644968cb1135a29a4174839105021abc01d82548307086c5158be303060b1c043418385261e6c0c18f0a858f100c1f38383057a0b1a149c31d08060f9c6e38daa835b2ef44168a1b197229e45bb822f0e061e8c3d084790ce207ba00ccb750032205c7d0406d8e4e06b4036407b8b26199403d4225832623520d2c31717e6371c4b481a483ef07d408c41cb96ba2d8c59d8b5f0f6607da0adc84702b6213a0d7c06d07ce0e041a8807f05260bfc11281ca835b0d4403f81af03590d0e4148a1b19722eb45d98b1317de2d1461e81930b950cb66ef823e85ef0d4c098c1c50bae04c42ed42d18436198c1a982e905a2396c42a8c2c85bf0d4c12042c78dfe01b2043c493010d0aae5c48bcb178a2d8c5a68593061206a427040db81b62142073c0e70b8d087e0738fa083d31ab41d38893075a0fec12c89dd151d039e07381e883cf164c757416d8b32302a08ac6650b82171434c803307921aac38383a909920452037c6650d3a164c50d8a1914460b1c65c89ad1962079c73c82ab0b82190c1d6898d088e0b7a010c713105a28646588a211876286c69381990e06066c05c816d0042087c03742ed83c60e241c0807e83371c4c4168a191962286c13c87030762066c07a42ab8cde0bb2145c071109d08be14587a319721c54381818b135e0c3411785c7065a3c62129c32b062a0494412825301dd049680a8315024a20920f1c35103c50a8625a8a890b9d07de0038829144230ec6ae8a1919621c4c09ac6a90d4e216408c82cd06120962016d0231c6d00ae3d38134805300b4014802b147a294202ecfcf00ba3d7202fc18b00bd044610e85930e2a20bc6058a1b06160c346938cb90f461cec0a7822e82171ef4356810b09461284150882f06de04440878637026e25741878311146607da150ca1b143227c44d78cb109b221841fe83ff05550a1e3de8593105e286c5108cb913e226bc3818c3b0f46053c150830d1586024c499828718a10a860a7832705ed053e2c9866d18910436331868f029e1704150847302190d065c38b8516fa13a45b4433996be2a3c5a443319b6a2c7a11ec7270ee20e4a0fac1f504790b165e58f77169a2d8c38a8309076104a6411812901f902ee4968591058a3e547d084d901750c9e2c98efa803335ec00c402186160082192c0891e4d0c665b18ebf17950bf61aa823e84e7309c07e833f04ed02260448824826304c40b142418482)))) (q (q (ReplayFast.packedGroup 6 0x2ee401280299e3a22ea012c0ad024216b453f88291c6e28840778c3b1e02181a008cefd1e3a3ac2006c00b0006002410d801100c2095c00f8a53128600944148e371436288450c89f1187632c41418e2b08a2400405c80910d463d2c280898f172e00346ae4025815a04842d68a7f105238dc51080ef1ed6022200fc12b053220a450c8cb1003e216c6ad8144803f20a450c8cb11442281412b83fb13ba0c8437e8575011605a4723818d027d004600580030012004439b8efd003e294c012401f870a0f9c515831d033a376c1328c1903ca09443268729003e0ccc73f40118006002410d80111f1a000c529800b00123bf4012c829143232c43cd84e510ad00460c0829916c2123c758400b8006086c81a400380120e1410d8003175a2d1c0058b5d00c206e40128011177220a43d988bb1442286471b86971e3a2814658832b02422164300808b0c323eaa008cb83175a04ac14c823d17262dc44148d41002100965d680391e3a2e4c45d8bb90b3e016a005c21b00062eb401580088007002410d80290006002c0128060806b048403f811f14fe00d2012c07904ae04ac4148a1b1432288c6938cb1125a39e40de82831c5611440128087013e1a8c7a5826911620c240038118813f22ec5ca80110461021e0438b3e804b20a450c8cb1144202b42d680890d2e22ec0128b848113048461d8d671ed2181c30c84950141009609080ad0b5a0e1445d885b10ae0fec3d68d1d1d92126c7388089067e01fc0124087943232c422882831c5602e41da80af1272288461d8a051436408c5c2828f10ae3524709844f1b9501e612b838502560a64393823d1052288450c8a231ace32c44968e79050638ac22880af117a013403c80811a9639da040c24b10b6215c1fd87ad00e61d9408784951f2a2bbc5b5407996fa2da435188f903be04fa005c00304360024014802b070a295459d8b55001606a403c8b5f039622ea03ccb55105228646588451144639e4496812b0e7a01e42478b571e520eb400882d7046101e639388291442359c09080790f5a1f7c2d981b1072a0d3477a875b02a901e615080c31cba3c1a005cb551052288c73c8a191962288461d8a5500162d7c003871300f2357203fc0ad0c3216b45ef40798f6604d442b400b96aa04ac14c823d16ae00445a9400384360024014802b025600e44148a19196211440e983fb000601841418e2b00b60334263862500160d4c036c2c11ee5002e4148a19125a32c471b869d0f662e541e481d90016086202dc9dd049601cc3e88e3b0501000e10d8029001200e44148a191962074c0158451144639e44968a1b1a620e1452a8b3b091e2d5c45d83ad16be096400181b3074e06a457f856f1036063a015c3a3080628ac18e8efd005a0d6471b869d07160a5c02d88290f5a1eec3dc87b31e5228645118259196224b473c81ab036606ec00b81690dee0f245b58569172a12cc2b340298012086c5a2802916b6018401583851052286c5108a19187632c40368baf0b761c4c6ae88591b9608cc1fd8ef50a4501b64148a1b19722e045348299047a148c5f78dcb0322039a015c21b168a00a45ad8061070a00e45c888291436288450c8c3b196224b435a8003175e1c4c6a488bb0bca372a001c72700560d4c0e28003099a309c360833f02520afc0cb816f01bd00ae2cc82e51d4607a43d684951e4d00a610d831d1dfa00b45c888290d5a166450c88bb196224b44e181e9175d002610d802b005229b45d68b15168e2e0c6df80ed06ea286c5108a191b9232e46988a0519fa32c40048b5d005a3cfc5dd8e2512061144354825902660b340368b2f04e220043cf80c504ba1b9c7d88dc303de1654101406d805a025a004cdbf1446348450c8cb1143634c465c837501da29b40dc82831c56377c184845101ea02bc05c874b188e246445e88ed07b2088c6dc817505e600242e5811708ea242a016c3e7080628ac18e8e191b8e0d6414b805b00fd00a610d802b105200b481a806d00c225ac6068a1b1a62349c043802919721e6c13e8b3304f638b404088d480db00b40368079181902161ba8b1880db086c0158829143232c40169035010a025c8008a1b1a4e06f40a6806d1819025e1c183e7080628ac18e8be306b20b2c15e8097053902160c08f8d181a01b403cc37509bd01b64148a19196238ac2288283143634c465c8d27005227a47c8815d006f08bc58c402d843600ac4148a1b1a6232e46938a1900f2021c0308029010a01b41f3840314560c7470c8dc706b200dc14b805b00fe01ec016407f82ee05cc0bc8333002e01fc39687910aca078a036c08715fe3b545848b3b188e03b41124037945601b434e803680db05cc036403794562864658872710ae1eb401b40859a62349c043802916262d145c08b2d043a193c0c98db481031e9c0404079843600ac4148a19070601e40248107098e286c6938cb1013e06f412b8a211876114404282c9050638ac05c85010306061c1ba8309162e1c4c08c41879692100408c81f51ab9060e5868375167d021610d802b070601e44148a19196211440248107098e286c6938cb9013e06f412b8d31010a1aa40a68283017214040c181870612066c0ae8b16830f3fbc5a4840103ee32920aec3091f2203b43a583d902b9060e5868b3f170a377c12a414d83962d52083c8291436) (q (ReplayFast.packedGroup 6 0xa640104011800600241c28023177a086c5d9801105e22e640978019178a1c4c1d88f770b320d4c016806c80330e145de8a79030208f45b18b7700b220a45c48f2914320ac405d81428023095c5a68bbd007203cc0568efd024216b45c48bc516c629fc0eb88290e2603bc5108a190c02181c61d8cb10c321254715827916ee0b3c10b8d7a8013000c5de821b17662c6c00c831506f6008c0048b3510520ddc50c8cb100222f2c605858f00520bc47bb80eb200100a60018009166a2ef458d837700320dec0118315029200445e58c0b0b1e084478c846b1052288461d8a2701ba1c445bb802905d619540a54029944e037410d8bb3036a2e246e48253024a102c0774011800600640a4800906f6008c1f8821b177a2ecc03c8bc501221c4c5cc83b10b3202647bb400980320524513821b00062ecc12b822700120044010c0291051002600c8149044e0fc4555800306f6008c513821b177a2ecc0048bc510521c4c50c89090056213c37f8f768033086c0018b1b177a2ecc53c8b4d1b7e0dd450d8a19144632e469889ad196224b473c8019166a21cc030821d14561c940b08cdf00422f2c3d18f190f4211ac0c7881b061601245c4803b01fe177c5cc86631a5a0d4a01dc5a30bbe00ec1ad8352809336fc50d8cb906ea07b4117403b9456058420185a30bbe012c331869d06aa024c16d4021805a0a4c1f640198436000c5d98b1b169a36fc50c8cb1177a095c1c1802300322f2c38a89090052060401082f117323ddc42d859906a60fec07889dd0642059a014cbcb143232c45108c3b143627c45de8a53178a0bac1ad845d200209e416681bf00d607cc19d4021800600645e58b1b169a0dd410d8bb301c206b401d8b888033000c1c1802316362d345de8019173200845e2871307623ddc2cc858f06ea03340148353005f1b04244802e8053166410740218706086c0018bb3163636fc50d8cb9177a08f402e8b770bee2e2200cc21b00062ecc58d8b4d1b7e28646588a1b1a620dd45de8a7901e62f140058b8900922d8c6ef875f1c560082005c0f300d20332001c21b00060c541bd800b005200645dd8829143232c47128903049e3c7200cc00307e200a4814812b001605241088a2701ba0c5410d8019098e054405a800d00ca1e6c4148bb1170e2d845cb8a190d460ac4658892d11760eb4715823080cb179c01e82510b9d00663cd8019170d00a6005800306f6052418a83f1043600a40328b1517762cbc1bb8831143232c471289031e3a0fec0cf836505aa0c12032c00b0436019404a821b000605240058029062a02d400680650caa3e3403e81fd057501f6014806500060dec0a483f1043608b419182b7023a12dc03e40658436000c0a4821100160c5401480b5001a3e3451380dd06f60fc4032879b105229d45d88b19172e2ccc50c8a230d461c446588e791e521bf422883ad1c560fec0578f9905760d9c17e830504a2032c2b58333023a0e1c13b406580060c54014837b00fe09440968065066e0da4061880707f635641b0407f8052000c0a483f1043608b415b811d097a01f610d800307e20524014822d056e067c1fd85ad00160c541bd879b10523ca45d88a190d2e32c430381d3019500a600580030292289c10d822700fe00445dc807d005101fe0018149044e002c513821b002201fc04ac79b17622f0c80e8b9680ff002c0018a270292089c008807d87e20612008ce391a8a026c12583fb0c2a120425c8d590ec9002e001814907e2086c00f800b175a2c540088b2f00f202441bb8bb91e3a4022008c21b0006007c005837b0292289c113800917721ecc0088028803f0524513831507e2086c2769029109e007c05a804304520b7429882e6808702d407b822d0e5a01f43cb838d067d00f617081590bcd00c601883950985007e1f8884f0292289c10d8aab0086089c41483510a6203dc50c872d054e32c467287ad1dfa0b92005c00306f605241f8821b0016007c03c807f012220a450d8a191446349c6588e79037a30dc1fd83250132027c04a803c813f02d418a80cb04120bd41b5409987e2083a048c37b062a021c41480631432032c65886dd012a0cac4df8336810f052451380cd0626041412d407f84362c4c5d785bb165a0ddc6388ca507f6052a03cc37b062a00c41ca811d1f320c12018c727016a217200fc00b0746000c51380dd06f605241f88aab044e002400f802b1052286c50c8a231a4e32e4658892d1cf206f41418e2b08a202e407a83b5064a0ccc018896905da1a5c45d8b95170a164405d817f0b8e11144f1403187e203340b180988057289c0a4822700120fc455580dd06f60c542d68011063e096c8118969080a009607782ec803f289c0a4822700120fc4555837b04362ebc2dd8011172222ec34b86ad109e0ccc176835312d1004611383150b5a2094396882904763b22005c0030292289c06e837b062a0fc410d800b016a00345ad8829143232c4496801116be1ecc71b884f06a60e041a88b551dfe27e41cb832316ad00460018315029202d40068b0916460ddc10d8b5b0422289c06e837b184e09cc5aa8dc906660cac0c4400d88060d62005c149144e0fc455582270012002c5ad8b5f0f6638dc145400b880600c40d240099c723514079840d01a9000e10d80090006002c0068f3f177600445ae8061003e) (ReplayFast.packedGroup 6 0x25f44f38a1b13b2266441781bd002e009458a8dbf168d00963fb8257004a2cf45a48c63158608441198214804b0c9c3d1814f06ea019c585827f1329005e0428b4a802300143758025000a1dac181888f0022034412284b51cb216b436080270a42204c124857f002d009e6c38f7504d90046002876b06060042012c00506061dac022801187060a6422140058006003c008800501e6021a002c00301f200441f88c4d004e08d4051838f02e204f4079811b000a0544010832b062a289c555831f12d20092010c7b30d3a008433288cd10ad001600180f902361c4c1f8838f02d6213c18a8aab000a164c03840278e9e004610d8003002221ec46b800e8023000c0078007800e000c11a8011027a000c051813904c20f9c18e8efd005a01ec093899915750046003800305260982003c00302e2028c079811b0f66001c09e8257046a04e407c871300520cac01680a900760044095803502420de40b58075129a15d407788c30c0e01340fc4011800604e411a80a3000e04f4079811b01f200a401680a9061205c412b85e30402049c01b80ed0022131c2cb8595007227644cc89c7128223cc138802701da19c4115402786561474001817101e6046c3d38597098e03b401680a906121c4c1c182570bc6080411f802711d2062c10b873b1c1611ac2dc83d7067a213c08b807102760bfc0ea843705960e5407784b1051a1afa01dc003014604e411a8007027a03cc08d80f9005200b4054832b0e2605c43d98201007600d4090816b00ea072407787a50f4e02244a38a351f22050442c403b800604e411a80a3000e04f4079811b01f200a401680a9061205c412b85e30402049c0768037098e00442cb8595007226644a087a704e23e44064805e807332c463382791c5602da008c7130f6607ac48985e90dce280c5198010806f000c003813d0272049c0768235014603cc08d80f900520cac0b8816b01f6015c1c1815b0a3a198c0a98e1f046626646338d5c80531c4c00181710f661a742c98665004202cc05f80a902c228aa010c69d03e1002e65c89af18b6039a003c0390015000e0018c770006081c43d8853004206a4014803b1286034c01b846701620c24003851b17cd00de01d800310f600a4069840f10da0f1473d8021040e099c36480c11b5a0aac0d4882f1436349c0de8cb91e2a3c442c986651b6a053c01b80308077008401480031cf621ec207886d0aca1eb410381a904ce214c26788d71b5a2b5c135851b01d220bc5108a19187624b401d8031975a2e0c0188b14807700cc0ee8055013a1a5c0d48713193a29ac24a823301ca0db41df848d060e35fa019cbaf170a2c5c018c6651b6900a60018e7b10f6103c4368565040e00840d4826712fe1fa400a8017039a20bc5158a1900522ef45cc8599063100a60018207004206a404187e9105e288c73c8a19125a286c4d68cb91cf621ec207886d0aca25fc00b81ab002a1cf41338f151d9a166408a800712d50086001887b081e00240e7831b08ce00661ae850514fe1b8c66b40099cf621ec207886d0aca002400c83c50fde1b2416182f9149e06842fe401990f60e0c2078e7b10da159446b8ad70822211c13581c706ce126c21d83c30f2e14c43604009870639ec3f4824b03a1001e6d68003800e0fc410d8003176e2f4c5e08a2702920dec06e8009171a20a4202879b14362f3c65c8019003e213c33180710702383c1148b9d008627e4191401f86f60c54018807880330fc4555828a801305241bd83f120521e6c5e7815f109e1bfc15982b710ba0472003c0031ca2000c10d8bb7003e2e344148a1b135a00640038fc7005a28ac77e866502c234b45ce400780062f4c5e0821b176e007c5c68829144639e450c892d143632e400c838502562d445408029005a048c0038b7b00a600d411e8b9d0a362f240108663005a0e1411b884f084e0024396872f0c9a126a010c829143224b43508a1b0f4e1c4c65c8f03032a288c73c8a21187630844f280e308e61a941064007905228846b38a1b19722a040038021179206540798b9c805304ac5408c2f029e19945bd8035173a0b4c3d380e2803f000c5e98bc10e420064001821b00520d4c0e2802d1f8e00bc00f80cc805f016c613840d0b660a02014c0030436006401c8829144639e450c892d173a2edc01983c9092a043c0148ddb1f8d00a610d8003176e008c0668625050a213c0bd866303aa357a00cc0031ca2086c0018bb716a22c7c6df8a1b197200a45c68abb1a620dd45e98bc1150200b409180188053000c728800316a22c7c1ba821b176e2f045e982931f8e048c005802906a60714015802f109d00ae1a98167026100a65a88b1f1b7e288c73c8a19125a288461d8a1b1a620dd4540800b0f4a2e742cc86af00660f2424a810f00462f243898d4d18f6128402040239d163c9c039840d0b650086084821f0761007e0a38f72803303b40c98d3e8023022c42c40098d820fcc21881e1066a132c0ff82748007000c5de8009070a008c00883f10292007c814821117962e2438a8d7b16ee05440328f77076100460018009070a008c5de821b176629e45a68011166a21cc03081a9043a0f9c77e819d10560bc40ea8a1b144634c473c856f031d00460018009177a086c5d98257002200640108bb305e2060416280590ee2040200cc2571766))) (q (q (ReplayFast.packedGroup 6 0x96440d81b70c95002e0008ec100021bac00480cf000600140038c070352003c5e08bb702462e3433285930015003e3c287f70e7e303c01c8b54801300044478009001e0f9c2018a2b063a00340138385009e2f8c1b6829f087a0814180829c801f001c00480030002223c002800f081e004c3758eeb040e036467681e70f5a1f640d481ab128603a441780310066286c5108a1905de26bc61d892d1d0a082c186856314d631ec01f400f800a00440078bc1173a2f3c5a88579024605b2008cbad165a2ec45c88b451d020dcc0b6400f800a0b4c0308b3b16c22d5c0d4882b0b320a54174400980060004375900b000e3b040f3800500122f045db8b510af22e340918665001730544154009800a1cfc002806116762d5c5aa81a90031001e15280008007002c000c003000a097c07c800118ee04e410e800f1cf621ec207886d0aca099c4298235000a097c56b8dad002a235c074851b027a35f4093866501520dc41848cc08003000c00780030146001c18a800502920dec51383f101f208d40b8801f02361ecc0008165010e00f4031813d01960084195851c80031c4c06e83f1046a001412f86a310ae28cc608895d192208e4339856312be00247aa8099024e000431b4009827a37e47074007800603e40b8800902ca001c0ed4009800603e40b881db000603e4001800504c200b42cc80a31456058418e83e7027208d40b8800902360a4c09e866500f602f469689c7135a144c51881e8801300b406382930279001610d801100120c0c0028383004a2e74008800500120c0c1c180251782008c00b8bb705a6223c2cc801b128600a41f886eb03862e341ca80a71d721ddc5bd4029801200ac2cc802317920c0c4478123026e1d5c087849f14fe00d45bd4025911e0ab42078e9501b1006e181888f00a21bac1ab900b005e2e345a88bb709a21994206826f066100663568665105a2b4c636824c802f0a940044011802200240028383003600ac01480231286006402282a503ce0d040128bb9172a2d7c5b986ad014e0a4400b40258052002401182910036004401480090046001400c8045054a0d040f3894300560e0c01b8a6117262e5c5ab8b6b004a029c5a040259ec2009436a89d91ef900de00d801100520024011800500320114152834103ce250c01583830d5a0ad45ba8b5316e2296400b83150215005e1a081e70dca250c18182890612005c0528bda803300240118029003600444298303111e001415281e700322ee45d78b85172a199424580bd16e602ac3bb810f14fe14aa00cc0090022006c01482a50046214c00c83d509ce075c6e7402386061dac01b4019802200140148009054a006401d80231c6e13a45c8403b80120c0c01bc88f1cfa1b0440a8846806b1ddc2954029801200ac447802f0f5a00a411b402f843600ac181888f1022281c2a987910f2a20843978e7d063e0fcc14d402b87060f9c2018cf680530044004821b097e0d5c00d8029098e38dc01b8b8080530044004821b097e0d5c00d83830606223c0118eb912e20e5421c86c10b0a00dc5b440238eee38dc5b7401b8dd6002200cce3717610046004800b80a2003a004c003000a002c051887b0012103c18d8019039d002e001800f0036000c0b8800b02361ecc07c80050022177415c802310ae28cc6488a6b0466084c0b180fd06a624c4639884e80470014001801b01f2002c0b8811b0e2605942cc87e10e4628c411989af0706008c09c83f1055d008e18482650151006e001800f000a000c0b2813d0b2205c4005811b0f6603e438982010022086c11a82b9018e3a240d784a1015202cc42b81eb027228cc51b8311061e05446088e790206049c78187a719f201da008c003023605940b8816b019a04f410d823505720a8a005c003001e086c0048003014600140b2800b002200bc02d8823038a0fec0d18e8a802300141c1823d0302092c02b8243005605f461382d902a60044087808f0f5a0a02008c0230ea20a02005c21b000a0e0c11e872700060024051818101520ae411a80f902ca08040b8813d04c616440088cb90b8e037451381390612002a008c97d134e28c40404005800a0d5c00286eb0436004400280cf111e006c01a8029176e2f045bd8b8d17923bf409182370b260882014c005111e00a410d8011052200ec02081fb1701010610d8005111e006c01a803b002200a41488efd046e00de71b80368077003c014c21b00220014067805100520a9401d8bb716a22f045bd8b8d1792199461785930e26355465c8a1b105e0ca445b403b800a004410d801b054a00a4028878507360c0c44787f700762e0434e8e371e521eb41fd8ec908720a9c360403b9dfa00e401bc037175900e60378828806f164c5a28baf16de3a045ad87130daa264c483832f1c41006e002801b00530c0c3bb888f1cb2055a00dc005019e223c00d80a316a22e3430e8b1f1b7e34441ba80ed1436198c014401b80360a94002401b8036086c0088005019e003c04b80371702373c71b401b800a223c11b8011000a014410d8303111e0e0c00d86c107ce00dc5c0869d1c6e3ca43d683fb054e3b2201bc037168a2d1c0eb8b48806f164c019803103ae2d6c5b78c3d0da900a669880da804f0f9c0464025905e286c65c83271432164c3818f61021a0a1c0238b5e802f164c4a189af1212) (ReplayFast.packedGroup 2 0x2406780030fee00140d4800f17822a045e78b3916ce048c38a8111043a2e342d1882b14362884698886919fa1e8c305860f0f422dec58f80d71d8a3cb46f8400f80060014003800b00020024067873f000a06a4607869d16ba29545b08aff10563d7450d8a190f861f043c38d31135a32c43d08ceb031e)) (q (ReplayFast.packedGroup 1 0xd5c000888f0012002c00183e7080628ac18e800d1dfa0a945f1829f087a0c0414e8e5f1d32007408980468007000400480cf000a301c003800b0002) (ReplayFast.packedGroup 0 0x21b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172509 : (runProg 6 (evenMask 217) (s2172509,get4 s2172509 0) p2172509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h52 h54 h58 h59 h61 h64 h91 h96 h114 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172509 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2884 u52 52) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3826,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1555 u27 27) u32 32),(R Z2219 u123 123)⟩,⟨⟨(R u7 Z285 7),(R u96 Z3297 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3937,Z1004,Z1004⟩,Z1718,Z2362⟩,⟨⟨Z460,Z3443,Z460,Z460⟩,⟨(R u96 Z1204 96),Z4013,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1877 u5 5),Z2473⟩,⟨⟨(R u6 Z635 6),Z3656,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1405 91),Z4115,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2045,(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2943 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3862,Z866,Z866⟩,(R u96 Z1614 96),Z2262⟩,⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z3957,Z1057,Z1057⟩,Z1760,Z2387⟩,⟨⟨(R u91 Z510 91),Z3503,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4032,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u6 Z1918 6),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1421,(R Z4133 u114 114),Z1421,Z1421⟩,(R u57 Z2083 57),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z924 u27 27),Z3899,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1639 96),Z2289⟩,⟨⟨(R u1 Z379 1),Z3353,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z3973,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1795,Z2413⟩,⟨⟨(R Z552 u44 44),Z3563,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1301,Z4053,Z1301,Z1301⟩,(R u7 Z1967 7),Z2610⟩,⟨⟨(R u71 Z714 71),Z3754,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1456,(R Z4152 u114 114),Z1456,Z1456⟩,(R (R Z2138 u44 44) u58 58),Z2820⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3237 u59 59) u61 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z974 u52 52),Z3919,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1681 65),(R Z2328 u125 125)⟩,⟨⟨Z425,Z3408,Z425,Z425⟩,⟨(R u71 Z1153 71),Z3995,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,Z2433⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,⟨(R u91 Z1365 91),Z4085,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u71 Z2002 71),(R Z2644 u123 123)⟩,⟨⟨(R u96 Z771 96),Z3782,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1508 96),(R Z2169 u122 122),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2904,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),Z3831,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1564 96),Z2250⟩,⟨⟨(R u7 Z294 7),(R u126 Z3302 126),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1027 u5 5),Z3941,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,(R u126 Z2367 126)⟩,⟨⟨Z469,Z3454,Z469,Z469⟩,⟨(R u57 Z1223 57),Z4018,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,Z2484⟩,⟨⟨(R u6 Z644 6),Z3663,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1409 91),Z4119,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2054,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3868,Z876,Z876⟩,(R u96 Z1620 96),Z2266⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3324,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3961,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1772,Z2392⟩,⟨⟨Z522,Z3509,Z522,Z522⟩,⟨Z1271,Z4038,Z1271,Z1271⟩,(R u54 (R u6 Z1924 6) 54),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z679 70),Z3719,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1431,Z4137,Z1431,Z1431⟩,(R u121 Z2100 121),(R (R u54 Z2777 54) u62 62)⟩⟩,⟨⟨⟨Z141,(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126),Z141,Z141⟩,⟨Z931,Z3903,Z931,Z931⟩,(R u1 Z1649 1),(R Z2301 u61 61)⟩,⟨⟨Z391,Z3375,Z391,Z391⟩,⟨(R u7 Z1124 7),Z3979,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1800,Z2418⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,⟨Z1312,Z4057,Z1312,Z1312⟩,(R u7 Z1974 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3759,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1466,Z4157,Z1466,Z1466⟩,(R Z2142 u58 58),Z2829⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3923,Z978,Z978⟩,Z1687,Z2333⟩,⟨⟨Z433,Z3422,Z433,Z433⟩,⟨Z1163,Z3999,Z1163,Z1163⟩,Z1845,Z2439⟩,⟨⟨(R Z601 u5 5),Z3633,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4102,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2011,Z2679⟩,⟨⟨(R u96 Z784 96),Z3787,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u126 Z1514 126),Z2188,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2909 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3839,Z845,Z845⟩,(R u96 Z1569 96),Z2254⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u126 (R u96 Z3306 96) 126),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3945,Z1037,Z1037⟩,(R Z1744 u114 114),(R u126 Z2372 126)⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨(R u57 Z1235 57),Z4023,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1895,Z2488⟩,⟨⟨(R u6 Z651 6),Z3680,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 Z1413 96),Z4124,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2067 57),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u114 114),Z3882,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1628 96),Z2270⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3331,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),(R Z3965 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,Z2396⟩,⟨⟨Z532,Z3515,Z532,Z532⟩,⟨Z1286,Z4042,Z1286,Z1286⟩,(R u70 Z1940 70),(R Z2537 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1440,Z4142,Z1440,Z1440⟩,(R u121 Z2107 121),Z2808⟩⟩,⟨⟨⟨Z164,(R u126 (R (R Z3210 u118 118) u122 122) 126),Z164,Z164⟩,⟨(R u91 Z939 91),Z3907,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1656 1),Z2306⟩,⟨⟨(R u65 Z403 65),Z3382,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1130 7),Z3983,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1821 u44 44),Z2422⟩,⟨⟨Z566,Z3591,Z566,Z566⟩,⟨(R Z1319 u122 122),Z4062,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1979,Z2626⟩,⟨⟨(R u71 Z730 71),Z3763,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1478 u125 125),Z4162,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2152,Z2836⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3262 u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z3927,Z990,Z990⟩,Z1698,Z2342⟩,⟨⟨Z442,Z3430,Z442,Z442⟩,⟨(R Z1187 u32 32),Z4003,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1850,(R Z2457 u44 44)⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,⟨Z1389,(R Z4106 u114 114),Z1389,Z1389⟩,Z2023,Z2683⟩,⟨⟨(R u1 Z800 1),Z3803,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u126 (R u96 Z1520 96) 126),(R (R Z2194 u44 44) u59 59),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3858,Z856,Z856⟩,(R u91 Z1573 91),Z2258⟩,⟨⟨(R u71 Z308 71),(R u96 Z3310 96),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z3951,Z1048,Z1048⟩,Z1749,Z2383⟩,⟨⟨(R u91 Z503 91),Z3489,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 Z1251 121),Z4027,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1909 6),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1417,Z4128,Z1417,Z1417⟩,(R u57 Z2076 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3895,Z905,Z905⟩,(R u96 Z1635 96),Z2274⟩,⟨⟨Z368,Z3339,Z368,Z368⟩,⟨(R u70 Z1097 70),Z3969,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2404⟩,⟨⟨Z544,Z3545,Z544,Z544⟩,⟨(R Z1293 u58 58),Z4047,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1952 u118 118),(R u54 Z2560 54)⟩,⟨⟨(R u7 Z701 7),Z3742,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1451 u61 61),(R Z4147 u114 114),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2122,Z2814⟩⟩,⟨⟨⟨Z190,(R (R (R Z3233 u59 59) u61 61) u64 64),Z190,Z190⟩,⟨Z956,Z3915,Z956,Z956⟩,(R u65 Z1673 65),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3388,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),Z3991,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,Z2429⟩,⟨⟨Z576,Z3602,Z576,Z576⟩,⟨(R u91 Z1350 91),Z4081,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u71 Z1994 71),Z2636⟩,⟨⟨Z752,Z3775,Z752,Z752⟩,Z1486,Z2165,Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u126 Z3293 126),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3931,Z1000,Z1000⟩,Z1707,Z2356⟩,⟨⟨Z451,Z3436,Z451,Z451⟩,⟨(R u96 Z1194 96),Z4007,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1866,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,⟨(R (R Z1400 u27 27) u32 32),Z4110,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2035,Z2693⟩,⟨⟨(R u1 Z811 1),Z3816,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u126 Z1526 126),Z2203,(R u54 Z2862 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3828,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 (R u91 Z1561 91) 96),(R Z2220 u123 123)⟩,⟨⟨(R u7 Z286 7),(R u96 Z3299 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1009,Z3938,Z1009,Z1009⟩,Z1720,(R u126 Z2363 126)⟩,⟨⟨Z463,Z3445,Z463,Z463⟩,⟨(R u96 Z1207 96),Z4014,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1881,Z2474⟩,⟨⟨(R u6 Z638 6),Z3658,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u96 (R u91 Z1406 91) 96),(R Z4116 u114 114),(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2048,(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2944 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3863,Z868,Z868⟩,(R u96 Z1615 96),Z2263⟩,⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z3958,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2388⟩,⟨⟨(R u91 Z512 91),Z3505,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1260 121),Z4034,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1920 6),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3715,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,(R u121 Z2093 121),(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z926 91),Z3900,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1640,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z382 1),Z3357,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z3974,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1796,Z2414⟩,⟨⟨(R Z553 u44 44),Z3564,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1303,Z4054,Z1303,Z1303⟩,(R u7 Z1968 7),Z2613⟩,⟨⟨(R u71 Z717 71),Z3756,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1459,Z4153,Z1459,Z1459⟩,(R Z2139 u44 44),Z2821⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3245,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z975 u52 52),Z3920,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1682 65),Z2329⟩,⟨⟨Z427,Z3412,Z427,Z427⟩,⟨(R u71 Z1155 71),Z3996,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1839,Z2434⟩,⟨⟨Z590,Z3620,Z590,Z590⟩,⟨(R u91 Z1369 91),Z4086,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u71 Z2003 71),(R Z2645 u123 123)⟩,⟨⟨(R u96 Z775 96),Z3783,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1509 96),Z2170,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2906 u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3833,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 (R u91 Z1565 91) 96),Z2251⟩,⟨⟨(R u7 Z295 7),(R u126 (R u96 Z3303 96) 126),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z3942,Z1032,Z1032⟩,Z1741,Z2368⟩,⟨⟨Z472,Z3469,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4020,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,Z2485⟩,⟨⟨(R u6 Z647 6),Z3665,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1410 91),Z4120,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2059,Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3875,Z882,Z882⟩,(R u96 Z1623 96),Z2267⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3325,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z3962,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1773,Z2393⟩,⟨⟨Z527,Z3510,Z527,Z527⟩,⟨Z1272,Z4039,Z1272,Z1272⟩,(R u54 (R u6 Z1925 6) 54),(R u121 Z2529 121)⟩,⟨⟨Z686,Z3721,Z686,Z686⟩,⟨Z1434,Z4139,Z1434,Z1434⟩,(R u121 Z2102 121),(R (R u54 Z2778 54) u62 62)⟩⟩,⟨⟨⟨Z161,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z161,Z161⟩,⟨(R u91 Z933 91),Z3904,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1650 1),(R Z2302 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z3980,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,Z2419⟩,⟨⟨Z560,Z3570,Z560,Z560⟩,⟨Z1316,Z4058,Z1316,Z1316⟩,(R u7 Z1976 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3760,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1471,Z4158,Z1471,Z1471⟩,(R (R Z2143 u44 44) u58 58),Z2833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3924,Z981,Z981⟩,Z1693,Z2334⟩,⟨⟨Z434,Z3424,Z434,Z434⟩,⟨Z1170,Z4000,Z1170,Z1170⟩,Z1847,Z2444⟩,⟨⟨(R Z602 u5 5),Z3635,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4103,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2016,Z2680⟩,⟨⟨Z787,Z3789,Z787,Z787⟩,(R u126 Z1516 126),(R (R Z2191 u44 44) u59 59),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2910,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3840,Z847,Z847⟩,(R u96 Z1570 96),Z2255⟩,⟨⟨(R u71 Z301 71),Z3307,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z3946,Z1039,Z1039⟩,(R Z1745 u114 114),(R u126 Z2374 126)⟩,⟨⟨Z481,Z3479,Z481,Z481⟩,⟨(R Z1237 u27 27),Z4024,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1900 u69 69),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3689,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1414 96),(R Z4125 u114 114),(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2070 57),(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3095,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3883,Z898,Z898⟩,(R u96 Z1629 96),Z2271⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3333,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),(R Z3966 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2398⟩,⟨⟨Z533,Z3517,Z533,Z533⟩,⟨Z1290,Z4043,Z1290,Z1290⟩,(R u70 Z1944 70),(R u54 Z2547 54)⟩,⟨⟨(R u7 Z695 7),Z3737,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1442,Z4143,Z1442,Z1442⟩,(R u121 Z2109 121),Z2811⟩⟩,⟨⟨⟨Z187,Z3211,Z187,Z187⟩,⟨(R u91 Z942 91),Z3908,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1659 1),Z2307⟩,⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z3984,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1823 u44 44) u52 52),Z2424⟩,⟨⟨Z569,Z3593,Z569,Z569⟩,⟨(R Z1320 u122 122),Z4078,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1988 71),Z2627⟩,⟨⟨(R u71 Z732 71),Z3767,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1479 u125 125),Z4164,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2156,Z2837⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3263 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,Z3928,Z993,Z993⟩,Z1701,(R Z2350 u62 62)⟩,⟨⟨Z443,Z3432,Z443,Z443⟩,⟨(R Z1189 u32 32),Z4004,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1851,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z616,Z3644,Z616,Z616⟩,⟨Z1390,Z4107,Z1390,Z1390⟩,Z2025,Z2690⟩,⟨⟨(R u1 Z804 1),Z3805,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u126 (R u96 Z1522 96) 126),(R (R Z2195 u44 44) u59 59),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3859,Z858,Z858⟩,Z1576,Z2259⟩,⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3952,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2384⟩,⟨⟨Z504,Z3498,Z504,Z504⟩,⟨(R u121 Z1252 121),Z4028,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 Z1418 96),Z4129,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u57 Z2078 57),(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z3896,Z911,Z911⟩,(R u96 Z1636 96),Z2275⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,Z2409⟩,⟨⟨(R Z549 u44 44),Z3546,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1294 u58 58),Z4049,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3743,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1453 u61 61),(R Z4148 u114 114),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2124,Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z965,Z3916,Z965,Z965⟩,(R u65 Z1675 65),(R Z2325 u125 125)⟩,⟨⟨Z417,Z3390,Z417,Z417⟩,⟨(R u71 Z1148 71),Z3992,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1831,Z2430⟩,⟨⟨Z577,Z3603,Z577,Z577⟩,⟨(R u91 Z1351 91),Z4082,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u71 Z1997 71),Z2639⟩,⟨⟨(R Z760 u32 32),Z3776,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1487,(R Z2166 u122 122),Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u126 (R u96 Z3294 96) 126),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3932,Z1001,Z1001⟩,Z1710,(R u126 Z2358 126)⟩,⟨⟨Z454,Z3437,Z454,Z454⟩,⟨Z1196,Z4008,Z1196,Z1196⟩,Z1869,Z2462⟩,⟨⟨(R Z627 u69 69),Z3652,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4112,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,Z2038,(R Z2694 u114 114)⟩,⟨⟨Z814,Z3817,Z814,Z814⟩,Z1534,Z2205,(R u54 Z2863 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2892,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3829,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1562 96),(R Z2221 u123 123)⟩,⟨⟨(R u7 Z287 7),(R u96 Z3300 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z3939,Z1022,Z1022⟩,Z1721,(R u126 Z2365 126)⟩,⟨⟨Z466,Z3446,Z466,Z466⟩,⟨Z1212,Z4015,Z1212,Z1212⟩,Z1883,Z2482⟩,⟨⟨(R u6 Z641 6),Z3660,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4117,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2049,Z2700⟩⟩,⟨⟨⟨Z35,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z35,Z35⟩,⟨Z872,Z3864,Z872,Z872⟩,(R u96 Z1616 96),Z2264⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3322,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z3959,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1768,Z2389⟩,⟨⟨(R u91 Z516 91),Z3506,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 Z1261 121),Z4036,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u54 (R u6 Z1921 6) 54),Z2511⟩,⟨⟨(R u70 Z676 70),Z3716,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1429,Z4135,Z1429,Z1429⟩,(R u121 Z2096 121),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z3200 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3901,Z928,Z928⟩,(R u1 Z1644 1),(R Z2299 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),Z3977,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1798,Z2415⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨Z1307,Z4055,Z1307,Z1307⟩,(R u7 Z1971 7),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3757,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1460,Z4154,Z1460,Z1460⟩,(R (R Z2140 u44 44) u58 58),Z2823⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3246,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z976 u52 52),Z3921,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1684 65),Z2330⟩,⟨⟨Z428,Z3413,Z428,Z428⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2435⟩,⟨⟨Z596,Z3621,Z596,Z596⟩,⟨(R (R u91 Z1370 91) u123 123),Z4087,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u71 Z2004 71),(R Z2646 u123 123)⟩,⟨⟨(R u96 Z777 96),Z3784,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1510 96),Z2181,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2907 u118 118),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z837 65),Z3835,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 (R u91 Z1566 91) 96),Z2252⟩,⟨⟨(R u7 Z296 7),(R u126 Z3304 126),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,Z3943,Z1034,Z1034⟩,(R Z1742 u114 114),(R u126 Z2369 126)⟩,⟨⟨Z473,Z3470,Z473,Z473⟩,⟨(R u57 Z1226 57),Z4021,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,Z2486⟩,⟨⟨(R u6 Z648 6),Z3666,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1411 91),Z4122,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2061,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u114 114),Z3880,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1626 96),Z2268⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3327,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3963,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1774,Z2394⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,⟨Z1277,Z4040,Z1277,Z1277⟩,(R u70 Z1935 70),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z688 7),Z3722,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1436,(R Z4140 u114 114),Z1436,Z1436⟩,(R u121 Z2104 121),Z2806⟩⟩,⟨⟨⟨Z162,(R u126 (R (R Z3208 u118 118) u125 125) 126),Z162,Z162⟩,⟨(R u91 Z935 91),Z3905,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1653 1),Z2303⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z3981,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1806,Z2420⟩,⟨⟨Z562,Z3586,Z562,Z562⟩,⟨(R Z1317 u122 122),Z4059,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1977 7),Z2621⟩,⟨⟨(R u71 Z727 71),Z3761,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1476 u125 125),Z4159,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2144,Z2834⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3259 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,(R Z3925 u114 114),Z984,Z984⟩,Z1695,Z2336⟩,⟨⟨Z437,Z3425,Z437,Z437⟩,⟨Z1176,(R Z4001 u114 114),Z1176,Z1176⟩,Z1848,Z2450⟩,⟨⟨Z609,Z3637,Z609,Z609⟩,⟨(R (R u91 Z1374 91) u123 123),Z4104,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z2019,Z2681⟩,⟨⟨Z792,Z3791,Z792,Z792⟩,(R u126 Z1517 126),(R Z2192 u44 44),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2911 u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3841,Z849,Z849⟩,(R u91 Z1571 91),Z2256⟩,⟨⟨(R u71 Z302 71),(R u96 Z3308 96),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z3947,Z1043,Z1043⟩,Z1746,Z2377⟩,⟨⟨(R Z495 u27 27),Z3486,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4025 u114 114),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z656,Z3690,Z656,Z656⟩,⟨Z1415,Z4126,Z1415,Z1415⟩,(R u57 Z2072 57),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z899,Z3884,Z899,Z899⟩,(R u96 Z1633 96),Z2272⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3335,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z3967,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,Z2399⟩,⟨⟨Z535,Z3519,Z535,Z535⟩,⟨(R Z1291 u58 58),Z4044,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),(R u54 Z2548 54)⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1445,Z4144,Z1445,Z1445⟩,Z2112,Z2812⟩⟩,⟨⟨⟨Z188,Z3231,Z188,Z188⟩,⟨Z947,Z3911,Z947,Z947⟩,Z1661,Z2309⟩,⟨⟨(R u65 Z409 65),Z3385,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1142 71),Z3987,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1824 u44 44) u52 52),Z2425⟩,⟨⟨Z574,Z3596,Z574,Z574⟩,⟨(R Z1321 u122 122),Z4079,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),Z2630⟩,⟨⟨Z739,Z3769,Z739,Z739⟩,⟨(R Z1480 u125 125),Z4166,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2161,Z2838⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u126 Z3291 126),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z3929,Z998,Z998⟩,Z1704,(R Z2354 u62 62)⟩,⟨⟨Z446,Z3433,Z446,Z446⟩,⟨Z1190,Z4005,Z1190,Z1190⟩,Z1852,(R Z2459 u64 64)⟩,⟨⟨Z618,Z3645,Z618,Z618⟩,⟨Z1391,Z4108,Z1391,Z1391⟩,Z2028,Z2691⟩,⟨⟨(R u1 Z806 1),Z3811,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u126 (R u96 Z1523 96) 126),Z2198,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3860,Z860,Z860⟩,(R u91 Z1578 91),Z2260⟩,⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3955,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2385⟩,⟨⟨(R u91 Z506 91),Z3500,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4029,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1914 6),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u96 Z1419 96),Z4131,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u57 Z2080 57),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z919 u27 27),Z3897,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1637 96),Z2276⟩,⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1105 u118 118),Z3971,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1789,Z2410⟩,⟨⟨(R Z550 u44 44),Z3550,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1295 u58 58),Z4051,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1962 7),Z2594⟩,⟨⟨(R u7 Z704 7),Z3746,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1454 u61 61),(R Z4149 u114 114),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2126,Z2817⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3235 u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3917,Z972,Z972⟩,(R u65 Z1676 65),(R Z2326 u125 125)⟩,⟨⟨Z421,Z3401,Z421,Z421⟩,⟨(R u71 Z1150 71),Z3993,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,Z2431⟩,⟨⟨Z578,Z3610,Z578,Z578⟩,⟨(R u91 Z1360 91),(R Z4083 u114 114),(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u71 Z1999 71),(R Z2641 u123 123)⟩,⟨⟨(R Z763 u32 32),Z3778,(R Z763 u32 32),(R Z763 u32 32)⟩,(R (R Z1505 u32 32) u62 62),(R Z2167 u122 122),Z2843⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3295,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3933,Z1002,Z1002⟩,Z1715,Z2360⟩,⟨⟨Z457,Z3439,Z457,Z457⟩,⟨(R u96 Z1198 96),Z4009,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1874 u5 5),Z2464⟩,⟨⟨(R Z628 u69 69),Z3653,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1403 91),Z4113,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2042,(R Z2695 u114 114)⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,Z2214,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2903,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z832 65),Z3830,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1563 96),(R Z2222 u123 123)⟩,⟨⟨(R u7 Z293 7),(R u126 Z3301 126),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),Z3940,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2366⟩,⟨⟨Z468,Z3452,Z468,Z468⟩,⟨Z1216,Z4016,Z1216,Z1216⟩,Z1884,Z2483⟩,⟨⟨(R u6 Z642 6),Z3661,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4118,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2051,(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3866,Z873,Z873⟩,(R u96 Z1617 96),Z2265⟩,⟨⟨Z315,Z3323,Z315,Z315⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3960,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1769,Z2390⟩,⟨⟨(R u91 Z519 91),Z3508,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1269,Z4037,Z1269,Z1269⟩,(R u6 Z1923 6),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z677 70),Z3718,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1430,Z4136,Z1430,Z1430⟩,(R u121 Z2098 121),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z929 91),Z3902,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1647 1),(R Z2300 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3373,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1122 7),Z3978,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2416⟩,⟨⟨Z555,Z3568,Z555,Z555⟩,⟨Z1309,(R Z4056 u114 114),Z1309,Z1309⟩,(R u7 Z1973 7),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3758,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1465,Z4155,Z1465,Z1465⟩,(R (R Z2141 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3247,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z3922,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1685 65),Z2331⟩,⟨⟨Z431,Z3417,Z431,Z431⟩,⟨Z1158,Z3998,Z1158,Z1158⟩,Z1842,Z2437⟩,⟨⟨Z599,Z3632,Z599,Z599⟩,⟨(R (R u91 Z1371 91) u123 123),Z4089,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2005,Z2678⟩,⟨⟨Z778,Z3786,Z778,Z778⟩,(R u126 (R u96 Z1511 96) 126),Z2185,Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2908 u118 118),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3837,Z840,Z840⟩,(R u96 (R u91 Z1567 91) 96),Z2253⟩,⟨⟨(R u7 Z297 7),(R u126 (R u96 Z3305 96) 126),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z3944,Z1035,Z1035⟩,(R Z1743 u114 114),(R u126 Z2371 126)⟩,⟨⟨Z474,Z3471,Z474,Z474⟩,⟨(R u57 Z1234 57),Z4022,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1892,Z2487⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u96 Z1412 96),Z4123,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2064,Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u114 114),Z3881,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1627 96),Z2269⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3328,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3964,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1775,Z2395⟩,⟨⟨Z529,Z3514,Z529,Z529⟩,⟨Z1283,(R Z4041 u114 114),Z1283,Z1283⟩,(R u70 Z1938 70),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z691 7),Z3733,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1439,Z4141,Z1439,Z1439⟩,(R u121 Z2106 121),Z2807⟩⟩,⟨⟨⟨Z163,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126),Z163,Z163⟩,⟨Z937,Z3906,Z937,Z937⟩,(R u1 Z1655 1),Z2304⟩,⟨⟨(R u65 Z402 65),Z3380,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),Z3982,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1820 u44 44) u52 52),Z2421⟩,⟨⟨Z563,Z3589,Z563,Z563⟩,⟨(R Z1318 u122 122),Z4060,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1978 7),Z2623⟩,⟨⟨(R u71 Z729 71),Z3762,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1477 u125 125),Z4161,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2150,Z2835⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3260 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,(R Z3926 u114 114),Z986,Z986⟩,Z1696,Z2340⟩,⟨⟨Z440,Z3427,Z440,Z440⟩,⟨(R Z1184 u32 32),(R Z4002 u114 114),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1849,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,⟨Z1375,Z4105,Z1375,Z1375⟩,Z2022,Z2682⟩,⟨⟨(R u1 Z795 1),Z3792,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1519 96),(R (R Z2193 u44 44) u59 59),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3854,Z854,Z854⟩,(R u91 Z1572 91),Z2257⟩,⟨⟨(R u71 Z303 71),(R u96 Z3309 96),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z3948,Z1045,Z1045⟩,Z1748,Z2382⟩,⟨⟨(R Z500 u27 27),Z3488,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u121 Z1249 121),Z4026,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1416,Z4127,Z1416,Z1416⟩,(R u57 Z2074 57),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨Z88,Z3098,Z88,Z88⟩,⟨Z902,Z3885,Z902,Z902⟩,(R u96 Z1634 96),Z2273⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3337,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z3968,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2401⟩,⟨⟨Z538,Z3522,Z538,Z538⟩,⟨(R Z1292 u58 58),Z4045,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1949 70),Z2551⟩,⟨⟨(R u7 Z700 7),Z3741,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1450 u61 61),Z4146,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2117,Z2813⟩⟩,⟨⟨⟨Z189,(R (R (R Z3232 u59 59) u61 61) u64 64),Z189,Z189⟩,⟨Z951,Z3912,Z951,Z951⟩,(R u65 Z1670 65),Z2311⟩,⟨⟨(R u65 Z411 65),Z3386,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z3988,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1825 u44 44) u52 52),Z2427⟩,⟨⟨Z575,Z3598,Z575,Z575⟩,⟨(R u91 Z1349 91),Z4080,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u71 Z1993 71),Z2632⟩,⟨⟨Z746,Z3773,Z746,Z746⟩,Z1481,(R Z2164 u122 122),Z2839⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u126 Z3292 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z3930,Z999,Z999⟩,Z1705,(R Z2355 u62 62)⟩,⟨⟨Z450,Z3434,Z450,Z450⟩,⟨(R u96 Z1191 96),Z4006,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1860,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z622,Z3647,Z622,Z622⟩,⟨Z1395,Z4109,Z1395,Z1395⟩,Z2034,Z2692⟩,⟨⟨(R u1 Z808 1),Z3813,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u126 Z1525 126),Z2201,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2942 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3861,Z863,Z863⟩,(R u91 Z1579 91),Z2261⟩,⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z3956,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,Z2386⟩,⟨⟨Z507,Z3501,Z507,Z507⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4031,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u54 (R u6 Z1915 6) 54),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3712,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1420 96),Z4132,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u57 Z2081 57),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z922 u27 27),Z3898,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u96 Z1638 96),Z2285⟩,⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z3972,Z1110,Z1110⟩,Z1794,Z2412⟩,⟨⟨(R Z551 u44 44),Z3559,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1296,Z4052,Z1296,Z1296⟩,(R u7 Z1965 7),Z2606⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1455,(R Z4150 u114 114),Z1455,Z1455⟩,Z2135,Z2818⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3236 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u52 52),Z3918,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1679 65),(R Z2327 u125 125)⟩,⟨⟨Z424,Z3403,Z424,Z424⟩,⟨(R u71 Z1152 71),Z3994,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1835,Z2432⟩,⟨⟨Z579,Z3611,Z579,Z579⟩,⟨(R u91 Z1362 91),Z4084,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u71 Z2000 71),(R Z2642 u123 123)⟩,⟨⟨(R Z764 u32 32),Z3780,(R Z764 u32 32),(R Z764 u32 32)⟩,(R (R Z1507 u32 32) u62 62),(R Z2168 u122 122),Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3296,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3934,Z1003,Z1003⟩,Z1716,(R u126 Z2361 126)⟩,⟨⟨Z459,Z3441,Z459,Z459⟩,⟨(R u96 Z1200 96),Z4010,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1875 u5 5),Z2470⟩,⟨⟨Z633,Z3654,Z633,Z633⟩,⟨(R u91 Z1404 91),Z4114,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2043,(R Z2696 u114 114)⟩,⟨⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R Z2217 u123 123),(R u54 Z2875 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2172509 ok2172509)
