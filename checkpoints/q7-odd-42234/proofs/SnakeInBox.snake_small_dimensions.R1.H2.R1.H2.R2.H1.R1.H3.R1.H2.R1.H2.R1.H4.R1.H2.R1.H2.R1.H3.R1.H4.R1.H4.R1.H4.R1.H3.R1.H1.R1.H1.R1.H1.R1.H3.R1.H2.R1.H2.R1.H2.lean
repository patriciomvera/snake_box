import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2463099 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3408169) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 138550679928886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808193998979228) (lf 12986944728738600452128)) (node (node (lf 663569) (lf 3318163) (lf 663569) (lf 663569)) (lf 11611234469) (lf 1597507) (lf 61030076801099)) (node (node (lf 101715631349911) (lf 12885426181) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608667668) (lf 14027448523) (lf 135255098540210)) (node (node (lf 12819095707) (lf 14630469649) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 121510733373595) (lf 141304358969537))) (node (node (node (lf 1122437) (lf 3506485) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 128655746220096) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 7181459491)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 15503843527) (lf 1639371844128178220)) (node (node (lf 102815008792731) (lf 16912449541) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835849238) (lf 15101206733) (lf 140754200477880)) (node (node (lf 123705863938201) (lf 92369177608216) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559979) (lf 68725987057741) (lf 3293443))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 128105521225897) (lf 14630649946) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309471) (lf 1900708)) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 58829979607107) (lf 140203773485287)) (node (node (lf 2214830101) (lf 704519) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 14765670548) (lf 1711436586065559612)) (node (node (lf 12013838499) (lf 102265856147496) (lf 12013838499) (lf 12013838499)) (lf 35738222026781) (lf 139103322218653) (lf 3162383))) (node (node (node (lf 647215) (lf 3227987) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 136355146301546) (lf 129205167038635) (lf 129205167038635)) (lf 11806208974138999439392) (lf 66528037642343)) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 6241755211) (lf 7584161841)) (node (node (lf 1302559) (lf 17046683655) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 8120885273) (lf 141304358887647)) (node (node (lf 11611185315) (lf 123157382692916) (lf 11611185315) (lf 11611185315)) (lf 139101174472891) (lf 69825364418591) (lf 3195163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 119859250413626) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244511) (lf 123709890896033)) (node (node (lf 1712273) (lf 3440993) (lf 1712273) (lf 1712273)) (lf 12684992677) (lf 13624729795) (lf 131407411765419)) (node (node (lf 720660063086346376) (lf 14630469637) (lf 720660063086346376) (lf 720660063086346376)) (lf 103915996881045) (lf 13893198023) (lf 17114783975)) (node (node (lf 14966841503) (lf 15435874321) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594024) (lf 120410684874907) (lf 141304224555201))) (node (node (node (lf 188423) (lf 3424567) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 139650862661696) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96114251527134608856825886) (lf 1859779)) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 15637995657) (lf 69826572574827)) (node (node (lf 120409073885339) (lf 1187975) (lf 120409073885339) (lf 120409073885339)) (lf 7010591510958326464662) (lf 5839151171) (lf 8523849851)) (node (node (lf 8265006124671624773776) (lf 105563317338136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399583387) (lf 123709890977997) (lf 3482023))) (node (node (node (lf 1286289) (lf 3473729) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 126458870415456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 13208364209916567371814)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91882494649641645491191824) (lf 120410282221763) (lf 140203773485231)) (node (node (lf 6241624093) (lf 15033171975) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 6376054867) (lf 140754468700348)) (node (node (lf 15235080355) (lf 123156577386536) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 1826911) (lf 3293455))) (node (node (node (lf 1695889) (lf 3473751) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 16912449648) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 16712016103)) (node (node (lf 819742003734659206) (lf 1089553) (lf 819742003734659206) (lf 819742003734659206)) (lf 12148170899) (lf 14027432139) (lf 1007699)) (node (node (lf 6375612447) (lf 11274616849) (lf 6375612447) (lf 6375612447)) (lf 106115288719513) (lf 52233044189211) (lf 140204310388927)) (node (node (lf 12148088997) (lf 136351522422836) (lf 12148088997) (lf 12148088997)) (lf 139100906021037) (lf 123710025195679) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 12483166266) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956087) (lf 9445746397716005126304)) (node (node (lf 3422724115) (lf 3359079) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 1017928978064261315) (lf 130857655943338)) (node (node (lf 828750302635262088) (lf 15435874309) (lf 828750302635262088) (lf 828750302635262088)) (lf 846776247694688404) (lf 16040714439) (lf 2039929)) (node (node (lf 53330676293661) (lf 917521) (lf 53330676293661) (lf 53330676293661)) (lf 9150449853405299277976) (lf 990912328639266970) (lf 1157564759124213952))) (node (node (node (lf 1237127) (lf 3440955) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 15704342614) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405471) (lf 15504007331)) (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 15570878600) (lf 62129856897071)) (node (node (lf 120409073868947) (lf 11275395112) (lf 120409073868947) (lf 120409073868947)) (lf 9076653869361651826838) (lf 12470404365078690807826) (lf 8523833451)) (node (node (lf 2885984291) (lf 126454038577176) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 16980353243) (lf 3211529))) (node (node (node (lf 1679517) (lf 3227975) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 138553498501216) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 131407277777095)) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912544912) (lf 129206509461699) (lf 1144045712696983726)) (node (node (lf 14832345243) (lf 15704342535) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 6376054807) (lf 1720444884832075870)) (node (node (lf 29139809902627) (lf 136350717116456) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 69825498701903) (lf 3178773))) (node (node (node (lf 1433759) (lf 3293529) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 136904835915945)) (node (node (lf 2214797335) (lf 11274616837) (lf 2214797335) (lf 2214797335)) (lf 12550824099) (lf 1695823) (lf 679987)) (node (node (lf 4228112407) (lf 12214255633) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 104575551798932480008470554) (lf 1153061708850118846)) (node (node (lf 30239321546787) (lf 105565330604086) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472885) (lf 140202699612319) (lf 3178789)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 12885606464) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34638576148511) (lf 7181492323)) (node (node (lf 82814444134824463330082835) (lf 3506535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 56630687948871) (lf 8389484621)) (node (node (lf 50031738740763) (lf 917509) (lf 50031738740763) (lf 50031738740763)) (lf 34638307581975) (lf 62128917192781) (lf 141303956299961)) (node (node (lf 106113677910169) (lf 16912449553) (lf 106113677910169) (lf 106113677910169)) (lf 94905178124558541550665770) (lf 68725987057755) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 3211583) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716705222821) (lf 17046683734) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117047) (lf 1900770)) (node (node (lf 10268876947) (lf 3375481) (lf 10268876947) (lf 10268876947)) (lf 1450033) (lf 50032947060803) (lf 61030076833839)) (node (node (lf 1286173) (lf 12214919222) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 14698569923) (lf 8255266875)) (node (node (lf 6644097059) (lf 138548666662936) (lf 6644097059) (lf 6644097059)) (lf 855786745484361882) (lf 15101305037) (lf 3244301))) (node (node (node (lf 385041) (lf 3440975) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238779568176) (lf 9076870068535266394278)) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421747) (lf 1053955576194228418) (lf 7584211049)) (node (node (lf 12684861589) (lf 16643981319) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 52232641372183) (lf 1720444884026638398)) (node (node (lf 95119098552483) (lf 102266661453876) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 52232909938719) (lf 3211543))) (node (node (node (lf 1187857) (lf 3473755) (lf 1187857) (lf 1187857)) (lf 401453) (lf 9445602264933595545760) (lf 1908905)) (node (node (lf 1677893641) (lf 12214255621) (lf 1677893641) (lf 1677893641)) (lf 11363464596172608782372) (lf 7449731147) (lf 2023603)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 122610379350219) (lf 141304359002361)) (node (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971869) (lf 1843297) (lf 3211559))))) (node (node (node (node (node (lf 286739) (lf 3424553) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 139650191573046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 141302345490653)) (node (node (lf 1187977) (lf 3342687) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 5033746499) (lf 61030076801067)) (node (node (lf 101715094462601) (lf 12885991488) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447589) (lf 14027448519) (lf 17114800375)) (node (node (lf 14966579355) (lf 14630920282) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 122610245066955) (lf 141304358772929))) (node (node (node (lf 1220741) (lf 3522869) (lf 1220741) (lf 1220741)) (node (lf 31338833174565) (lf 12885819456) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 13060772241828601151522)) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 1035941177349128326) (lf 1639378441197944876)) (node (node (lf 120407194837147) (lf 16912523388) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 1008921229322190992) (lf 136905708339384)) (node (node (lf 123708011454621) (lf 98966247473176) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559963) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 630801) (lf 3375425) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 136354072559706) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 1892455)) (node (node (lf 10537345173) (lf 3506553) (lf 10537345173) (lf 10537345173)) (lf 62126769446953) (lf 12175328513094859710530) (lf 131407411994831)) (node (node (lf 4093911069) (lf 1106006) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 1720468) (lf 141304224522429)) (node (node (lf 15235063971) (lf 105564391079976) (lf 15235063971) (lf 15235063971)) (lf 68723839311931) (lf 16980353229) (lf 3211535))) (node (node (node (lf 9961593105864873607174) (lf 3359063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 138554169589866) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421881) (lf 62129454243881)) (node (node (lf 711652314142883974) (lf 3539327) (lf 711652314142883974) (lf 711652314142883974)) (lf 12282405043) (lf 630859) (lf 7583965233)) (node (node (lf 2214846491) (lf 17046757502) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 8120967193) (lf 141304358887615)) (node (node (lf 12148056227) (lf 126455917625396) (lf 12148056227) (lf 12148056227)) (lf 103916399665325) (lf 105784551419033653416149022) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956091) (lf 1153045214564942032)) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (lf 846773498580123812) (lf 14161600707) (lf 129207851638955)) (node (node (lf 828750302635278484) (lf 14630821978) (lf 828750302635278484) (lf 828750302635278484)) (lf 846777897163571364) (lf 14966972619) (lf 17114783927)) (node (node (lf 8191210140627843104918) (lf 15436226662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594008) (lf 999920078253867210) (lf 141303956119745))) (node (node (node (lf 319495) (lf 3473719) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 14630469718) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96114251522628260181950494) (lf 1859747)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 15570960582) (lf 62129856929871)) (node (node (lf 102815008776339) (lf 10200743943) (lf 102815008776339) (lf 102815008776339)) (lf 9076653869361651925158) (lf 5839151123) (lf 8389615723)) (node (node (lf 8265006124671490523280) (lf 10201251864) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911276715) (lf 139103322218715) (lf 3547567))) (node (node (node (lf 1417361) (lf 3506497) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 128657893703776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 13208337187768711561254)) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 129206375243971) (lf 140203773452495)) (node (node (lf 10805813403) (lf 15033491552) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 5839151175) (lf 16980345020)) (node (node (lf 12013887651) (lf 126455112319016) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 53332690034775) (lf 3326223))) (node (node (node (lf 1302663) (lf 3490135) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 17046683760) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 1908967)) (node (node (lf 1253401) (lf 1187973) (lf 1253401) (lf 1253401)) (lf 12550856883) (lf 14832738507) (lf 1007667)) (node (node (lf 2080595991) (lf 11275477032) (lf 2080595991) (lf 2080595991)) (lf 136902151184567) (lf 51133398278171) (lf 140204310257855)) (node (node (lf 12148121765) (lf 138550545711156) (lf 12148121765) (lf 12148121765)) (lf 139100906021021) (lf 140202833862863) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 136351925076026) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956079) (lf 1153045214564843680)) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 1630279) (lf 129207784521898)) (node (node (lf 1269787) (lf 15436128358) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 16040845519) (lf 8121032761)) (node (node (lf 53330676293657) (lf 1187952) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 999919527894007962) (lf 1157564758855778496))) (node (node (node (lf 1368199) (lf 3506491) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 917590) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117051) (lf 15772442819)) (node (node (lf 10182728842672787832836) (lf 3473779) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452263) (lf 127557309087880) (lf 69826572574799)) (node (node (lf 837756402579759250) (lf 12080021511) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653868811560468630) (lf 1794259) (lf 8523833435)) (node (node (lf 6644080675) (lf 128653061865496) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 14832853149) (lf 3227913))) (node (node (node (lf 1679533) (lf 3342663) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 139653010145376) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751483038) (lf 131407277777063)) (node (node (lf 47832447000599) (lf 3506557) (lf 47832447000599) (lf 47832447000599)) (lf 864788446912512144) (lf 129207314800843) (lf 1076488969238724782)) (node (node (lf 10805813397) (lf 15704580202) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 5839052823) (lf 1720444884832075838)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 69825498701855) (lf 3195157))) (node (node (node (lf 1695903) (lf 3359067) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 141300197630113) (lf 15638257833)) (node (node (lf 3825410071) (lf 11275378728) (lf 3825410071) (lf 3825410071)) (lf 12550824083) (lf 5436465227) (lf 1666398938913718322)) (node (node (lf 6375596055) (lf 12215001142) (lf 6375596055) (lf 6375596055)) (lf 106115288703145) (lf 104576584825608357357961242) (lf 1153061708849987774)) (node (node (lf 56627600613411) (lf 12214517814) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472877) (lf 1008928926708908190) (lf 3227941)))) (node (node (node (node (lf 73733) (lf 3391797) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 119859653066816) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 6913024067)) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 12027736546106338197510) (lf 8389484589)) (node (node (lf 50031738707987) (lf 1089648) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947558) (lf 12396644407632502292496) (lf 141303956185273)) (node (node (lf 123705863954585) (lf 16912621692) (lf 123705863954585) (lf 123705863954585)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 3195139))) (node (node (node (lf 11342651529) (lf 3244351) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289445) (lf 123159932829786) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117039) (lf 15571108004)) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 58829979623499) (lf 69826438324271)) (node (node (lf 2214830107) (lf 12483354682) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 14698569875) (lf 8255135803)) (node (node (lf 6644129827) (lf 139648178307096) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 16980386013) (lf 3260685))) (node (node (node (lf 647185) (lf 3457359) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 138553901154406) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779568160) (lf 9076843046387410583718)) (node (node (lf 84023517438318590189256710) (lf 3408255) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959857203) (lf 1053962173398221003) (lf 7584210993)) (node (node (lf 14832345237) (lf 16644104312) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 12617996332616565440534) (lf 141304358953199)) (node (node (lf 99517145063587) (lf 105565196386356) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 69825364451407) (lf 3227927))) (node (node (node (lf 139273) (lf 3490139) (lf 139273) (lf 139273)) (lf 368677) (lf 9445602264933595480224) (lf 16712016041)) (node (node (lf 3825410069) (lf 12214902838) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608782356) (lf 6375989319) (lf 1859795)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 122610379350171) (lf 141304359002337)) (node (node (lf 56628540137507) (lf 128655075131446) (lf 56628540137507) (lf 56628540137507)) (lf 7084401006900703232156) (lf 6510338141) (lf 3227943))))) (node (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 105565599039546) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 141302345490641)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (lf 11879686309) (lf 6644359235) (lf 131407411962059)) (node (node (lf 88520954912905) (lf 704517) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447573) (lf 14966989007) (lf 16712130791)) (node (node (lf 12819095703) (lf 15033171985) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 122610245066907) (lf 141304224751841))) (node (node (node (lf 1351813) (lf 3359031) (lf 1351813) (lf 1351813)) (node (lf 31339370061861) (lf 136352327729216) (lf 31339370061861) (lf 31339370061861)) (lf 96111964126363120197550110) (lf 1892579)) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 15638077639) (lf 1957999)) (node (node (lf 102814874558611) (lf 17046683653) (lf 102814874558611) (lf 102814874558611)) (lf 101717107957927) (lf 1728595) (lf 1153058410315186360)) (node (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648939) (lf 12839366271999406604316) (lf 3416479))) (node (node (node (lf 368669) (lf 3408193) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 138553095848026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 61029808365607)) (node (node (lf 12147957909) (lf 3539321) (lf 12147957909) (lf 12147957909)) (lf 91880723694654925561987088) (lf 120410416455883) (lf 131407411994799)) (node (node (lf 6241394717) (lf 14630469639) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 14765670548) (lf 17181941980)) (node (node (lf 11476983971) (lf 11274993704) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 16980353181) (lf 3244303))) (node (node (node (lf 1302673) (lf 3408215) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 139653681234026) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421857) (lf 66527500754985)) (node (node (lf 819738705199775878) (lf 1105925) (lf 819738705199775878) (lf 819738705199775878)) (lf 12550840499) (lf 663629) (lf 13577312605488242360368)) (node (node (lf 2214846487) (lf 10200743953) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 189124053827608) (lf 141304358756543)) (node (node (lf 99517413531813) (lf 128654940913716) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 123710025195727) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 126456320278586) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211759) (lf 1013431976714698912)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 15235342531) (lf 130857656139978)) (node (node (lf 828746454143238280) (lf 15033171973) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163571348) (lf 16040714443) (lf 16577781943)) (node (node (lf 35736342749209) (lf 15704342545) (lf 35736342749209) (lf 35736342749209)) (lf 9150418326558640242840) (lf 999920078253867162) (lf 1157564759124410592))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 15033172054) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405495) (lf 15772475619)) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 13960265864) (lf 69826572574823)) (node (node (lf 120407194820755) (lf 10201653272) (lf 120407194820755) (lf 120407194820755)) (lf 9076653869361651925142) (lf 6107586627) (lf 8389615707)) (node (node (lf 1335331) (lf 119856968712216) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 123709890977949) (lf 3383707))) (node (node (node (lf 1679505) (lf 3522881) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 15033303136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 13208364209916567142438)) (node (node (lf 47830433718291) (lf 3391869) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766697) (lf 129207314784459) (lf 140203773452463)) (node (node (lf 10537361557) (lf 15435874311) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 5839151127) (lf 2089087)) (node (node (lf 8338730055520019054755) (lf 128654135607336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 69825498701915) (lf 3358995))) (node (node (node (lf 1433735) (lf 3211609) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 138555109113976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 15638257833)) (node (node (lf 18143619768341) (lf 10200743941) (lf 18143619768341) (lf 18143619768341)) (lf 12282388643) (lf 14832771277) (lf 811091)) (node (node (lf 4228112411) (lf 12080021521) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 52232909905947) (lf 140203773386943)) (node (node (lf 6641602578041397330052) (lf 139650057355316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 140202833862815) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 138550948364346) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956063) (lf 1153045214430625952)) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 47834057990211) (lf 1071985919098699946)) (node (node (lf 50031738724379) (lf 15704342533) (lf 50031738724379) (lf 50031738724379)) (lf 34638441930775) (lf 1712209) (lf 206716307046456)) (node (node (lf 87045020344130017658339344) (lf 16643981329) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399003) (lf 1810525) (lf 1157563659344150720))) (node (node (node (lf 1630343) (lf 3522875) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 16643981398) (lf 128104447402149) (lf 128104447402149)) (lf 106115691372719) (lf 15772442787)) (node (node (lf 86321931657363) (lf 3539315) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 15570960520) (lf 69826572574767)) (node (node (lf 981871590655615122) (lf 12080701492) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 1728707) (lf 8523833403)) (node (node (lf 2886000675) (lf 10201464856) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 139103053766861) (lf 3178765))) (node (node (node (lf 918828892453732484) (lf 3162443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588483047582) (lf 135805726941351)) (node (node (lf 47832446984211) (lf 3539325) (lf 47832446984211) (lf 47832446984211)) (lf 864788446778294416) (lf 129207314768067) (lf 1144045712696787118)) (node (node (lf 12684894365) (lf 917511) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 52232641470487) (lf 1720444884831944766)) (node (node (lf 10773096719422698307588) (lf 139649252048936) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 68723839311901) (lf 52232909938767) (lf 3227925))) (node (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (lf 368683) (lf 7121298999747529801888) (lf 2040041)) (node (node (lf 18143619751945) (lf 12080021509) (lf 18143619751945) (lf 18143619751945)) (lf 6863008549520194945170) (lf 5436465223) (lf 2023651)) (node (node (lf 6375858207) (lf 12482723857) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 104576584825608357357895706) (lf 1153061708313116862)) (node (node (lf 30239724216359) (lf 119858981978166) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472861) (lf 1144037465621381278) (lf 3309861)))) (node (node (node (node (lf 172037) (lf 3424565) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 123158187999296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 6913024035)) (node (node (lf 10403094675) (lf 3244397) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 13893165251) (lf 8389533773)) (node (node (lf 10404224882845128286226) (lf 16643981317) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947542) (lf 123709085573325) (lf 140754200477928)) (node (node (lf 123708011454623) (lf 17046683665) (lf 123708011454623) (lf 123708011454623)) (lf 94905178115550791936065562) (lf 68725718605901) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 3277119) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 126458467762266) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117023) (lf 15571108004)) (node (node (lf 10537312403) (lf 3424633) (lf 10537312403) (lf 10537312403)) (lf 62125695688745) (lf 50033081278531) (lf 69826438291535)) (node (node (lf 1946378261) (lf 12885426183) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 14832787605) (lf 2072701)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 35738222026805) (lf 15101304989) (lf 3293453))) (node (node (node (lf 385055) (lf 3211601) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779502624) (lf 9076870067985174806694)) (node (node (lf 87421443301523) (lf 3441023) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 1053962173398212802) (lf 62129856716849)) (node (node (lf 14832607389) (lf 16912449543) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 8120967255) (lf 141304358953183)) (node (node (lf 11342749859) (lf 12080300084) (lf 11342749859) (lf 11342749859)) (lf 106115557187757) (lf 69825364451359) (lf 3277079))) (node (node (node (lf 270353) (lf 3539291) (lf 270353) (lf 270353)) (lf 499757) (lf 9445602264933327044768) (lf 1925227)) (node (node (lf 84122774184073) (lf 12482723845) (lf 84122774184073) (lf 84122774184073)) (lf 11363446580124630417428) (lf 7449862223) (lf 1859763)) (node (node (lf 12819112095) (lf 704529) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 121510733439179) (lf 141304359002305)) (node (node (lf 56628540203047) (lf 12214730806) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401632412) (lf 53332690051153) (lf 3309863))))) (node (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 12482953274) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 141302345474257)) (node (node (lf 1450129) (lf 3408225) (lf 1450129) (lf 1450129)) (lf 12685025453) (lf 6644392003) (lf 131407411962027)) (node (node (lf 101715094446217) (lf 1089622) (lf 101715094446217) (lf 101715094446217)) (lf 101716973625493) (lf 16040730831) (lf 16712130743)) (node (node (lf 14966579351) (lf 15033573472) (lf 14966579351) (lf 14966579351)) (lf 7084382990303170461848) (lf 122610245001371) (lf 141304224751809))) (node (node (node (lf 73735) (lf 3408183) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 138551351017536) (lf 57727649128485) (lf 57727649128485)) (lf 96114251527134608856891422) (lf 1925347)) (node (node (lf 14161240211) (lf 3441009) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 14027382921) (lf 62129856929895)) (node (node (lf 120407060603027) (lf 17046741118) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 6107619411) (lf 140754200363192)) (node (node (lf 7084274890716363292816) (lf 102264782405656) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399648923) (lf 15101305051) (lf 3449251))) (node (node (node (lf 9887797121271134814212) (lf 3440961) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 139652607492186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 13208364209916567371846)) (node (node (lf 12147990677) (lf 3187075) (lf 12147990677) (lf 12147990677)) (lf 91882494582086001678942224) (lf 129206509478091) (lf 140203773485263)) (node (node (lf 6241361941) (lf 14630838362) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 1802388) (lf 17181941948)) (node (node (lf 12013854883) (lf 119858042454056) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 9298167940976811278492) (lf 3260687))) (node (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 16643981424) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744829) (lf 66528037642281)) (node (node (lf 819742003801809030) (lf 1187845) (lf 819742003801809030) (lf 819742003801809030)) (lf 12148170915) (lf 761933) (lf 1007715)) (node (node (lf 4228128799) (lf 10201735192) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 1794139) (lf 140204310388959)) (node (node (lf 11611218085) (lf 12080513076) (lf 11611218085) (lf 11611218085)) (lf 139100906021045) (lf 140202833862875) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 128655343566906) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 1153045214564941984)) (node (node (lf 1812111379) (lf 3195235) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 14161633475) (lf 130857656139946)) (node (node (lf 828750302635278472) (lf 15033475168) (lf 828750302635278472) (lf 828750302635278472)) (lf 828761849185206420) (lf 14966972615) (lf 1144050661371723958)) (node (node (lf 53330676293663) (lf 15704662122) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405433495704) (lf 999920078253801626) (lf 1157564759124410560))) (node (node (node (lf 1122439) (lf 3391803) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 15435874390) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 15504007363)) (node (node (lf 29139004465171) (lf 3391859) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 127557309087880) (lf 62129856897103)) (node (node (lf 120409073901723) (lf 11274616839) (lf 120409073901723) (lf 120409073901723)) (lf 9076626847213796245654) (lf 6107586579) (lf 8389615675)) (node (node (lf 2617548835) (lf 123155503644696) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 14832853197) (lf 3178761))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 13208364209366475784230)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (lf 797232803100295312) (lf 120410416439491) (lf 1144045712696983758)) (node (node (lf 12684861595) (lf 15436144742) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 6376054855) (lf 69826438225983)) (node (node (lf 1351717) (lf 11275206696) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 69825498701911) (lf 3490067))) (node (node (node (lf 1695879) (lf 3227993) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 139654620758136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728441) (lf 16712016103)) (node (node (lf 1677910037) (lf 10201636888) (lf 1677910037) (lf 1677910037)) (lf 12282388627) (lf 120960239378634) (lf 811059)) (node (node (lf 6375596059) (lf 12080783412) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 104576584825608357357961290) (lf 1153061708850118878)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 140202699612367) (lf 3293473)))) (node (node (node (node (lf 873787397950718084) (lf 3309873) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 139650460008506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148527) (lf 1859683)) (node (node (lf 5570256915) (lf 3457383) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 56630687883331) (lf 8389533803)) (node (node (lf 50029859659795) (lf 15704563818) (lf 50029859659795) (lf 50029859659795)) (lf 31339772698647) (lf 62128917192783) (lf 141303956300009)) (node (node (lf 87046200935750735069642768) (lf 16644186232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576115739) (lf 53332555817037) (lf 3162371))) (node (node (node (lf 1122313) (lf 3162431) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 16912449622) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372703) (lf 15638225061)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 1663051) (lf 69826438324327)) (node (node (lf 981886983818403986) (lf 12214255623) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558581) (lf 1728659) (lf 8255266907)) (node (node (lf 3422871587) (lf 136349643374616) (lf 3422871587) (lf 3422871587)) (lf 846779546229620890) (lf 139103053766813) (lf 3195149))) (node (node (node (lf 253969) (lf 3342667) (lf 253969) (lf 253969)) (node (lf 10994736881380184383522) (lf 15435956326) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 1581121) (lf 9076870068535266394310)) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 981897982156300482) (lf 1144045712428351662)) (node (node (lf 14832378013) (lf 1106032) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 47834326425623) (lf 14093884496544365527102)) (node (node (lf 10773132750418740527108) (lf 100067638165556) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 68723570810925) (lf 69825364451415) (lf 3277077))) (node (node (node (lf 927837191354318982) (lf 3440987) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703013) (lf 9445602264933595545776) (lf 16712016041)) (node (node (lf 2214797333) (lf 12080685108) (lf 2214797333) (lf 2214797333)) (lf 1482805) (lf 6376005711) (lf 2023635)) (node (node (lf 86441664369572614550798358) (lf 12483436602) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184565) (lf 104576584825607806998102042) (lf 1148553160883421374)) (node (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 1144036915530023070) (lf 3162407)))) (node (node (node (node (lf 303109) (lf 3473717) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 126456722931776) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 7181459523)) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 15503777987) (lf 8389533741)) (node (node (lf 10404368998033204142098) (lf 16644087928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437233557518980268054) (lf 15101206735) (lf 1153058410315186360)) (node (node (lf 106113677893785) (lf 17046839422) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559987) (lf 68725718605853) (lf 3227907))) (node (node (node (lf 237585) (lf 3326271) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 128657491050586) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309487) (lf 1851556)) (node (node (lf 12147925139) (lf 3449251) (lf 12147925139) (lf 12147925139)) (lf 62126769446959) (lf 58829979639883) (lf 69826438291503)) (node (node (lf 6241361947) (lf 12886007872) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 1802450) (lf 8389369917)) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 139103322218701) (lf 3326221))) (node (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 15704391786) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238511067168) (lf 1908841)) (node (node (lf 100615582834835) (lf 3473791) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 5436448843) (lf 7584161873)) (node (node (lf 8117414157133615939732) (lf 16912539772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719541) (lf 6510272537) (lf 141304358953151)) (node (node (lf 99517413499043) (lf 119858847760436) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 69825364418639) (lf 3162395))) (node (node (node (lf 401425) (lf 3277149) (lf 401425) (lf 401425)) (lf 11879686315) (lf 9445602263833815416992) (lf 7181459499)) (node (node (lf 101715094462613) (lf 12483338298) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 100949364644900102929465414) (lf 1728691)) (node (node (lf 10671579287) (lf 1187926) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 121510733439131) (lf 141304358969569)) (node (node (lf 88858040197222780681601030) (lf 136351656640566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298010295745849426076) (lf 6510338081) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p2463099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c45258737147604c4571894b121e162c38084c915d318ac00b4ae78ae2292c3958a5107d21e76571857114961cac3ce4ae5888e111403b4ae38ae2292c3958a510e6e16c451d4adf8c561c02562c8cf11752ae606b80d515252ad641588979156225a051c0a30e0115c656f8a51156a15c41308987121e2ae427585c500a92ae656f8a511572294c2b88ab50d16099c1348261130e252c487874b0e8a2b141d283a907420f841f5801700aa14dc263870100ee15143ae809b017206ac0c54ab995be294455a857104ce09a413089871296243c3998ab91476135426984cd156e005c03b805502620bcc2db8ae095bf2ad42b8826704d209844c3894b121e1ca43968a531476135426984cd156e005c03b805515be04c4179844702ba0eca570c3b30312163256fcab50ae2099c13489871296243c394872d14a628ec26a8ad7002e2b76098858c957f10c41d94ab5957e1bec55a868c959b034c18e4ac383f20c6a55ac90f129615c41348abf156e28ec3998a530dfe2b0c4c38ab5088e0ecc0538535002d2afe2b8826704c2261c4a5890f157e2b3452987290e66294451d812f026204a403b8aab00aa1a342da85130b152b3655f89871296243c5668a510e5a28ec0978131156a2aac3464acd95861d2c55f857104c2261c487815115b12afe566894b130e15c45618abf0b2628ec3998a530e5a29443a582610dd6243c34687470dea1bf43168aab0efa1de43bb8a49143a29345278403088627dc1a18a8911721eb4412831d019602a40ad8ad98b860152566c94b130e15c45618abf0b2628ec3998a530e5a294413486e7121e1a943438ab50d82111c5268a4907660bac17282f30e8e27dc4f080170efa1de450e8a4f066e198454488b90f5a2244323849309212afe561857104ce09a41308abf14761ccc3968a5314a22b3434687610e8d2b3637e87470eca0eca55fc9871296243c2c88ad714a61ca45288abf0b6e0152561c57104ce09a44c3894b121e0ea45618a53159a29443968a3b156e164c56bc5f10bde01da566cac314a615c41d083a9074a0eec1338261130e243c1f583e107ce015450e89e1159a293456c8a4915ae1c0c3bc870115b71a1c3b84ad98e1218b43804ad7949e0d3c1dd86eb0cc21c5445d87a510360bec0558ad70dea1a343ad8ad495af261c4a5890f0e021a1c55587770ee202a43a1818700ee14142774acd93c229345668ad58b861d12569c67b0e392b4631f86390cee07b2567c65f0c712b363758779149e29f41a788bb0f4a206c17c81cf15971bec31f4ac38ae20ea41348261130e252c48787290e66294451d83eb00aa2afe2da8591156f14ec29c80168ae3261c4878571157e1bec37e83b715862adc52987290e66294451d83eb07d21644564c5b500a92ade5618571157e1bf41dc89871296111c55b4ac38ae22afc37e83b70772261c4a5890f1572294c223844500ee131c2698ac2957f252c4c38abf14a62b2455a868e95932afc52985711296243c22383b507720bc417980170d262b164c3890f09aa132c561ca3b0e5a29441f583e900a92afe2b8894b121e1ccc51d869309aa2ae41db8abb85e20bcc00b4ab98e5229441f58aba8ae3261c4a5890f0ae2053c55f812f02622aac3478ab514a62aec55c4abf957e15c62b880a70f9b02742a145719296243c5558571155a005c1788ac48ae315c409a815114761cb43cec74b14a115c651d872d14a21ccc5298ac3149e243c4a58aab02261bac37486e7130a25244868161088e0ec455c868f0dfe0bac17882e5096e1a94360874b13ee005c4f08a4d14921654240833d0cc21c5451688b90f5a1f3443988910ae2192432385d50ab207ec0fe80630f861e743cd800901322b1e05585429587243c4a58ac90df20bc41d68017155a28ec56387330e5a060c5298ac314a12b26487894b15562b161d88ac50d1d2b1e51d81350e661cb40a88a5314a21de43a44ac58302261c4a582b500ee143455c4abf94761cb4528873314a62ae44c3894b121e0eec1d1814f074e0f841f483e7143a01544f084cb098e2afc0958183002e18d434786a50d8229345248ac1149e1c0c561c7790ee52b0637586e7069e198438a88b911761eb43d288911036192417c81ef039e073255fca3b0e66294c4c3894b00ee1b2455ec6270d1d2aee4c3890f0e521ccc5288a3b07d2133402a4ab9930e252c48786930d2218cc31a8017026204ac51d8733156a294a55bc691156b1b24363807695671f0c3dbc0470f3a1eda558c6a70c912abe3cb8008955b18cc26a8692955718cc31a8016955300240238797118e1ed2553c8c70f2d2a9618d8aa391722a8646c8824953f0fa43a54a9d89a617bc2c54a9b85ca0f6c1d94a998dfa1be45434a9788361d4a54ac49d099e1242549c1fb03fa2a4600480630f3623243e14a8f8f86018a546c7a711a12a2e1b6810e9513198438a4a87841e196a541c1cf0c7d29f64a5890f14fa1bec54185350a6e005c38a866713920774542c65f0c792a0e4a5890f066a0d641ad834f139226bc4f086ff0a6a14dc06280171503076c1874a7d94fa0cd41a1835b069e27dc4d789e105c603142a08743061929f638a865f14fa18e253fc0c50a8529f63308625149129ee4f1866113cd29e61a789f094ef27c41ac89be94eb29cc4f8834f13ad29ce19e834313b5) (ReplayFast.packedGroup 6 0x232a5aec0f111da23d45d48319066a2ec448e4b5b866a2ec218cc91d06322eec47a80f111da2edc00f801d06e20e0c1c288f9120223c416c82fd10361e944008b670e3a1c143818911124a2d260fc841116750c6648e8bbb11ea032c4828319169224343c587850efe24044908919124a2d6c2018411081623e447e870716b92d2618c8bbb11ea2e2c4808781124a24642e78bb1003e0074383870511f2244416c86ad16912e2e18c8bb506322eec47a801f003a0b6417e881910361eb43d288d7100221145e089250e0608a45c5872286332eec47a80f111da007c00e837107060e1438c871b11f2240447882d905fa206440d87ad0f4a22b446b8801108a08a44928bbd0822155459d87530de607bc0fc86a50c2e19644884229803e006c48c82c304520c643bc8b9f08b12f062e78bbc977f0b6447c4bbd88221d52433c8bf10cd218e46c8862977703c44768bb986fa2ea45d84bb78cea1c9a5dac8f917671c1c5d8c6750e452ebe5b388f0975b03c44768bab86fa1c8c5d4c0c515e52e9e0318425174b1f1c451883c9747189c3804ba18b621d2a5cfc3d312412e76313863a97370f0c1cd48838f5623123e5c2e507b60c2a3d1c88300c61e8c3e54b998e0e1c825cbc3c907352e5629385cb0ae52e4e37e868e97231af43a84b8385b20bf2079c3650e4503c6078890501a603cc2b0855f170623e25c7c3e70e952e3609883b8900722fc4014b8b8cf623c25c4ca8d0e812e0e48e890d161a2e0a598c70b08722cc2546ca8d10392e1e2168b5c970b083c32c4b6b85d6110c1d945518b9e1d52079c0d311f2032c00f801d0ac2157c2a880f3123a24343838b830f161e143bf8b6b1202248448c89250806102c5a988fd11ea0bac1e9832d06020dbc40d88f10f4a0b0c422846097071c1c5c0c6750e392dae3c587850efe24044908919124a1d5446b87ad1086116c22f83d305862dac47a48858ea22c544424b7f856201da5bec84508b52dee1b2872096f321145bbc8cf10352dbe5b7875096332a243568b1896eb16e429f4b73904a23644214b718f4e22f25b7cb1715111f7e46387de96db22f445f884696d723c45b4c67b164113f63aa84fd0ea51f0e031811f0f861f8646487e096cf197c00f801b04660b0c48c4b6585d60f841d94b6385d61c2c196846f07652d86359875096bf0f9c1d94b5d85d60cb25adc01f003a0f4c180881910361eb43d288d7108a1d4c36d845896b307a433c863a96af23045aac8970c912d4e38382e306ca0cb2402c3c30e811ea63d4880496a316ec5a7c77b0e892d361f0874696971df43a3471f8ce20e0438f4b4985fa2d1e40c87ad11ae1d425a2c7e111921f625a1c741168322ec59fc8cf11992cf63c5871c9677007c00e82d905fa0c6c59ccaa110312cde2198a9a966b1e944494b338b9a1d52598c2e306be0cb2587cb0f10092cbe1f38746965b07a431d4b2b8a66169c2c64b298f56208a593c3f300a92c9645d88cf10360bf2591c7870e412c2e3c0878716152c861bd8722963f1bd431d4b1d8dca1a9c3514b1b8ef61d1a58cc753162f22e458ac8d911ad224644888b896271b9445e88bf114d2c462cc8740961f22ac4604b0d8efe1e14585c9250e5224823fdc8b70ff52c261b5871e960f0e64416c7ad10592c1616d8b03803e007417e4b0186d61c8257fc6690e392bf62dd874490a322dc4284afb8c4a18e2562cac510352be63be8af787e21d1a406c8a310192bd616d83c905f1224646c889095e71bdc2a14aeb82ba171c574c4eb0d252b961f6805495c713ac3a24ad785b2235c46e87ad0f4e2064421882905f6116c076831c8ebb14443ae4ac18d9a144403b4a7d84d21a523cec7050e011d7615a80768e9318c400b458589aa09a400b45718ae2292c3958a5115c61d2c2c2874915c615c4525873114a61cac52887371476261c4a5890f07d60fa402a875d0b1a163c37b84c515ca1dda3aec57114961cac52883eb130e243c1f4805507c228743ae85850e922b8c3988a530e6e28ec4a583a302621ddc37a86f70e061c242c58a4f1492293426486a71582005a3aec58515c615c4525873714762bac3ce458594fa16141d3879c8b0b15c45258ae30e5629443a2857114961cdc51d8a7d0b0a04c43988a531296243c3ae87010c522ba253ec57114961cc4529894b130e1cdc51d8ad7088a243c53e86ff156e098c1dc4a7d8ae2292c3958a510e62294c5718745149a1de43be8a1d149e29f445d87a510361bac3a583bb07ce27841a78af185f602ac2a24aef8d4e29223a4cae30ae2292c3988a530e5629443a487610e892b9e115889111b21ffa3a4cae30ae2292c3988a530e56294439b8a3b130e252c573876315ca14342c783a30e912b9e3528ae30ae2292c3988a530e56294439b8a3b1296243c57386cb0a1a29242c5858f149a1bdc37d86ff156e1dcc3be8779143a293c3a58ac18ae2292c3958a5107760f9c1d48ac113c12b9e571857114961cc4529872b14a21cdc51d879d15d62b9c3ad874495d71bfc1d3858c95cf15c4525873114a61cac52887730efa28743bc8a4f0f3a29345738987121e0fac02a8ae30e6e28ec4a58aeb0b1a0ee437d8ab715db06fc31f4aeb8ae2292c3958a5107ce27841dd86a50e62294c39b8a3b130e252c48783a9025e01dc3668a4915d61bec5608ab695d7)) (q (ReplayFast.packedGroup 6 0x2f144b987ad18121d9c4cb870318160194026804b009225bc20087a712ee2dac17584430af604d45e985c70022180c033804b0e020ec456d826c8f4f302c4cd87ad12f60f4c5e2897318121d9c4cb8703132625fc2ca880505b6233446887a50f4e211440e8c1b130e180c390833506e20dbc17d896712d60b0c07b846098370214041855f12ce0dc439181110cf602ac4b5834b05f52f163d6897b0ece265c605899b181225fc2ca806900ca012c0248b5d0c061d943b089870be614cc2bc857b0abe259c5ff896f08020f4c16c8337178a305e46887a7103a2b1c17d4bff810a020c1be8bfe978b20143a089770e560ecc4c786fd0d192d763b38997181220963818b808f5b30243b3899716ba25cc3c087031816266c4bf8595182e100c21989770e5e0b843d68c190e8225bc1dd837718351eb646587ad104a1c8419a8383178a0c7260bc97f18121d9c4cb8b5d12e61e046058087010a012c024847d08f60cd41bb838107060eec1ff896f12d6259c16c80d3182e232c46887ad0f4e209440e831f05f207e40e7898b0cd22c2a60bcc090776302c4cd85950e821cac396898f1306189c2bc8c17074a1a4a5aec781010e021421c836b08f91d9e4bf876712f62f645ae4c1b810e021423a876508fd2f6604280830ac2259c062837502212d764bf896f181a1d9c4bd8c090b2a302c4cd8b5d11761e944668c1912ee10cc04380850b4e180c4c1847b0e5a2f6260cc72f07921d025aec97f18122f6c19a8b5d0c0630323b3c767119a1e9445d8c1912de0d3c5ed4c198ece305646687a511761db45edc71517af197c608476d86860d6c5ed897312ce037c0628bd68ecf302c4cd8993181216540348065009a01244028977182a2c343a0869712de0eec4c782e50c4e305c3b3868d09ae004c29a81350e021dac600476785ca1d9c3b6870117a6300260bc5330af21c043b3868c982b30242ca8c0b133620144bb872b0e5a263c4c185e70a6615e44c3856312ce0224041804b11d6189c34985430c7e12d413480c50cf207b2609c55d132d201639788049823022404184b4981f07e418f4c0d8aba261a605c06900ca16c42dd85f2954f002455387e8981301a403285f50b4e17da603c6ad0ea1301646b88d91149300e4b9899f0e52019c032897b08aa2ef446b87ad11961d041dd83d3078625bc4bb8c0185ca0eca5ffc0c502212ff65b3874097f71a5c4c74bf98d4e18643234bf785b20be25fac2eb07612fce201877097e302fc1884389871203141c74bef8d0e0ee25f6c3b312ed2f3e3988bce97d707e43244b3583f21bcc3248b35115d2fa62088bbd17cf0c6c5f2c8dd105322fc4144be391ba2f8645f889497bf1ccc43988ad11ae15bc3798751096e185c34086a50d1a263a5eec62d0d191d2649488eb0c5e1d225edc08501060cd41ad810f12cd2f661dd874097af021404180651252038c074836302212f5643188b897a701940248bd1814e04d25bdc72108c6019c03283e716f6113259ccb3906392f3e3548750979b14ec0994bcb87761d2a599c4d90b2521362058b328f571eac4264bc98d6e191a5e3c5cf0ea12f16069896697871adc3244bc18636088422c4bbf8a521e625ddc0d3176b101418e4baf8ef21d125d6c5b10e891e6e464879a95672acc0314ba985b20c725aec087010a0d3c19e8b5d12f52e7e05882fa97170ef422d4aaf869e0b6c1de82f88f6b1ed402347998f322aba5aec973087211f2586c3d30e811306380848f161a15f43a2425184a2094c2b9856f022a046c26084bb15511d5e205875690ab231c42a4327837a0c9c1874b498a66163256ac74715aa0fd2593c20f04950fd61fa8b2696772cec2df874496771d143a385c1164d2c3657184d69617189431e4ac98e8a1d1c1f988e78b6e2b22472c4390ee5220e1bf81a5021d208e1f8830c8e2f128432b4609977e0bf2239c0c502150c6641188830e290c563048546845318ac31d40f18df618ea060c41b0aa1006648e831504520cd400c87210e0e1c0c47c89250e6a1ca447e8921165e23d419b8b4d120100661148335062a247407888ed11ce0064585890106321be4383870311f2249419b833f0e6a1ca439988f511e223f4490890907ce0c3418580c103ca01542da874a8633247411483350cea0c62114c315123a03c4476822908e61c1c382870311f2244449287350e5223f44908b2f11ea2edc1c1838512022d2447844738dd6007c00e871d08da23d417e881b0f4a1c844008383070a2ebc480446d86fa1c82114c3150dd6247400f801d16162404586890d04521c1c38287030e2e23e44828911124a10442e789190d5a1d6446b87ad10320bf45d688f48453247433a891d04521c8a18cc72312390c5e31686568453247418a8b0b12021bac07888ed003e00741be8371070a23d447c88f105fa206440d87ad0f4a235c40088450452249439487310822248448a8b3b0f0a07bc0fc890d122218b432c86a50eb2173c4824315923a0c6418a8675066a1c9a18ac319066a247400f801d16ba2d6c37a86f90e0e1c14381871711f22414488892505b20c5c18a8339066e23c4480878b0f0e243449089190aa21ab446b88dd0f5a1e9c40c889505fe0eec1e488fd122203c447680cb11ca154c327861900762454087846d08e618f41d8824b03ba099c10e4b67962a) (ReplayFast.packedGroup 6 0x31360f3863a9897052c23c471f8e0a1c7a624c7030ee1311e0c183b2988b09841d847c18f82018a621c5a318830f643a0429d853e0a7418d4c3f81620f6417d4c3d828e0bea3dec04711021ef23cdc79b00112e4e5c983b098771bd431c4c398cf61c9a61bc5950e95071e0e381c5076130d601d810e986707ec30e8648986314843064ba58d5e1ac40318ba5085130be35b8750985b09a41d84c2b83d21f2a614c03b11051c9633d8724984f19ec3914c258c5a1a3a611c2ab0d1d3086107832a912b22fc44a864888a3102c4f8444f84260cca198c45100e2113a194c3310df20ca25c2c70d1709307e2118c1d8bc21d5260dc9c9149a294c5058c158586102c22c4bd185d61c041d883b708822f42608cac505f12b662e28ad88b8316fc2e08054847b08fc11e84b4981711bc233832a9813014402983fa980706242294bff886e03841964bfb941e0f0c5104bed867e0b84202831a915f22bc3794b7f80662dfa5efc0230a852f6e16d82d913dd2f664ad8076891f16342c7848f09b11f0646387c097af008c2a247dd80c603643e388a30fb92f4e16d82f8978f110c1994bc58ef21c0c3b74b7b8e522f1a183c3070c792d76134869295b7169c0244ac789aa1a3255dc6c10edd2ae63c08720931f186435b8bea92ef189c31c48d78c4e2d62466c7310ea522f6352868e8edb2c5c3a8457f8afe1d523a4cbe30ea11bb6382839f8cde1c8a073c80516821c52026c4030655012e1728ba280931d9c0448085009201341cf85c70c26266c2ca804b133e1dfc3c180e7132e25ec4bb8bd7100a234445f88bd0e2a0e5e1a7876c8097260c1cf859500960eec4bf85d713361cb43a088cb11b2235c3a88c110cd6262c3568992809725fc3b38089010a0124026839f0b8e184c4c18595009625ec3c5899717ae0e5c38a8bd912de30441a98748809725fc4c185d70e9a149c3b38089010a0124026839f0b8e184c4cd872d0b2a115c02588db119e233443a857302261bb4402897705d62c344b7878f0e0e0d94391830d061614f4475c6370e011bb622b8c028097260c4cd872d00ce0194025804900d201343aa8751177a100c20586a512e625dc17583b1076604d4008801304da135c313868c873f264c2dd839e8aff2c5c38a43978bae149c45d88bd1172233c45f88d910ea23741cb439f8afe267c1cf89830b2a261c608865f0cd61bb44c5457f9556265c3b38089010a23ac2bf43978e662f7c2b9875505ae044c201839717d91bb6356808901061ccc2e6875111ba236c45f88cf112a21d425684930c8e185c37686190ade263c55bc4b70d192aae33a8c109153237c445c6e5098322ac454439f8ece019c0348aab1116265c55b839f0dae118e3348638873f012c02480690ef21c0c3a387210ee6118c5bd83fb07420e7c2608692956f019c03486d50da61c243bc8afe9557019c03486270c4a1b4a494c66b0c711db63b6896e91d71dec309488b8b7615fa3e2c62503d219b431e47ad88161d4a3d3c31d15720c6a3d2c7c500c51d2633c896a8b0b1df4472457d911a222a073c0e7088625cc219897b0ec61d7c2ca8069009a01244cd857d1306171c396877f132e264c1a18bdb11761e944668697161a263c4b786270d1a0b9426b85350e0115f64cd80e70ec61d7c4c98585133624a447587490afa2adc53e8bfa8e931d9c49488eb0e022aec1d6859309aa2fea343c9930b0b189c5fd43a7802604c459940e78ece013402480e7074e1de4381877f1336264c3bb85c717f614cc3b3892911d61a1c2c283b08d0f24a447586870e0216163288aba8aff1e9c4c343a781ce264c1d386f50df21d6c1d883b30afe16144c786970b62266a2c2c3a701ce1be41d986f50eb60ec42bf85810d1915fe034806700ca01340258049026a0044009826d09ae1a321d3c0e70ece019c032804b00921ddc1d383b1076615fc09a8bd300221eb4380457f8afe04c43a48700874f1d9c3bb8993132e039c2ca806900ce24a402588eb0dfa1bfc1758abb05e20b94179897312de0cf42c2877b0f06266c4bd8aab074e24a44758abb0ece1942555c06700ca012c0248983026a1cb41da8b0d04da233436087a51316206e45d8a888b0b265c172896f05d625cc19e82f305e21bfc37e82d70ece1ddc4c980e700ce019402580490b0a16c409a83b504da1b044c58a8911761e9440d863f039e2b1c17e46518dfe19422c2c92911d62aec37f8767009a01242e385850ca313542c983af15591616178892911d62aec37f86fd00d2019c02583a78da609b41da85810c72194424840e78ece01a40338929009a012c02488eb0e86039c37c86fd0dfe2aec17882e5074e1ddc20087830b8e164c26a86d30c7e18e433681ec81cf1d0c3b38069009a012c0248adb12de10043c0878308de264c4cb85c70a662aac299874313360eec2ca80850106019449488eb0dea1c2c3ad870912e6262c16c833d151222ec3d2881b119a0bec3a080ab0e56263c347868d07521614054811101cd2b6e3a183bb07b625ec56d877f1336265c2ca85a713061cb460a874095b71d0c3b38069009a01242e3853315b61c0c555c7770e021d2400981310b260ee434484d88e9301a4033892911d61d2455586d295b7261c4cb87a78aba25fa3b3c97f0ece265c3d38bff12ce2d74301855f130d1eb6343826c8f4f))) (q (q (ReplayFast.packedGroup 6 0x32ec4918ca5198329bc65fca53195b157451c4ca5990632646528a35138a0d4c65688dd16e232ce38a8caf8cbe199457d8a2e995b25fc4838755081632b2652ccb31906330c30b8c99194a23745b88cbf195e330265fca4f06a62b3c38a4caf8aba238c3d58cbf105e2ddc16d891d12b232bc205834b077a317c17d839b07322f4c22c8115023606c40e982bb01661f4440387990c3e0952662c5350921329664c8755081632bc3aa840b0aba243c4c38ca49987330c659ccb31391330e16d8c99197e216c2938a3b198315745214cbf9176236c3aa840b195e0d4c38a855d197b197c3328afb149132ee5288cb994da32de2ae8a36996b107c20e8ab2996715744e84cb18dfa0cb2657ca25123e265c56a4cad95aa2862655ca1b19531c1c5804aff8e0a2bfa653c7070e420dac1b889a8994b2b5450e4ca38e0e0dc43904ca182362aa2227c983001e002c006844e91670b0c4594c9f85b6216a64ec3830e41326e3818772991b323408e4c998e6a1cec5234c978c3a126a3eec41d0fb9325617682169927216c46d4b5583f22d52648c9df0b962772647ca310d8228ba646c7e1151d322e6458359069e26f2645c9c306a6276a644cc89068e0d4c4eb4c89937a0cf44df4c8788a2321639a87331411320e6418c851476175c5164c858b9a173c5154c8394a628e42e58a4699030b8418d4c7f949e16645214c7d8a0a143c2594c7b939231e62ae89c498ef146428b8ab298eb031c1f7830c98e731cc4df835d134931ce1a48347134131c65298599148d31be15782b3039931b64ff8a1315de29ba635c2690d1d31a6285868c98cf1cbc3958a0e98cb143c2514c638e5a1cac51f4bc38c322f0a5b2ca4b0b3228fa228c45116c93186205841b13e111463aa8aef08a12dce57789fd179e27ea5b2ca05177a27ba577c41b0ea9258e31a82e70e01257e037806b0be9256e3978729142d255e29a86330e01254e0c380e2924f24c4493494f95de292a4a5c94b137e0d044d0494b86ae0cfc4d249478c4e2b1a4a1ca2b0b3228b2498c931145a15844d7493f9276171c29f493b8a86056c29f493985d214dc38049358e5a1cbc50449318aba158c4d5492d913615744574927949e28d42af89b6924727844ee855d13d10bd617a803100660ca247fc035006619722abc85b0c96155c18f48f793fe223c0e2832a91df18fc45ac1bf116923663338714919f268c1b889d69193189c347863b039622d2463c405067e116245fc4d5092122de0c9835708c122d614081ec91670b84202833f03f20c6c5b9845891631e2459d40179236005a457c907116122b648188ae915723ec45648a3924622aa44dc90f1145223e48f889a911b249c4474881922e223243dc8f7110121d6477887a90e7244c43a487191e621ca420c8ff10e1113e4858840810f1c34227402f885a2d92010c021005d01de1518086807b008401e401b80f6009c00d400f801e01da006c00d00ed002e0058076802f255c00b48b19286005a457c93f002d22b649c80169157257c00b48a39296005a44dc95b002d223e4b18016911b254c00b4881926a005a43dc92d002d21d64a7801690e724c400b48719276005a420c947002d01b6036801680d701ac00b4035806a005a019c033002d00be017801680df01bc00b40318062005a023c841008d20fe420883e80c72204031400991020022437c88110e11fbe44087ee8f77228c3dd47a191461e82298c8b70a611e7e45b879e90d722dc43747f3916e1fca3edc8b70fb51f5645b87d48f6722dc3d946239192188a430c8c91135202646488088fa723243e94837918e20da403c8c7100d1fde46387f68f9f22fc3e7485b919e22ba42cc8cf10e920be467882e8f9323643e4484f91b221ca41ac84f1069026644680989023223443d47e7911a21aa27fc8ab09fd0a8645582a08de722d437947cf91621bca3e4c8ad0de51f1e45986f28c47223c311453190c214c227fc85b09fd1efe42c84fe8543204415041778fce05da04cc7cf0131018e3e480628f771f1c03140478f7e011a3dcc7b9008d1e863dd804680131e84004479f8f3e0022610c6610cbe19944e781e90c8129f631a8a7c84a31ce41284ad786762b5a5d2c6ad17492a4e0158a92874f14ec1d34797803e1e5a193c2ed064d1d5e39a875681831cd40604b6388862d8a227c2ed089d2ffe3868c2096bf0da45ff4ac185ca2d7a54bc0351581036e01480da859301fc16442c780fe0b1a0cac07d0329065e03e819681670074059451b8e6a2a5a162c07f0589075e00f81d683ab007c0ea40d980520362100c02b040107fe01581fe840700ac101449b805a126a01cc0810a35006e00d803898571ca43a945858f0e2d32043c08718c10dce1b98c2a8a471c2c2c244a3806a128a064c0890a45008e01180c8859f021c16742d3810e0b4a16ac08705a9069e04281a6807b00bc01e41ab810a06aa3aec0350eb9038e01880e281cb00c4072421b8066086a074c03101d10b4604382d0835302140d442198066086210ec0330439085e019821683db00940f647978c36187400481d50f2e231c3f84c6184fe0b4262fc193069a116a62ec053080130e63c583811871316e602875298b3134c3464c5789a618b4361868c98ab19c43914c5386762b32628c03b02211c963828724989f0be440ec8bf1039) (ReplayFast.packedGroup 6 0x2c244ad88f71a16303c4848945130235a45218af110322ca458a88d50d761d52578cc0f130225144848d0b05b60f245e98ce303a22bcc4d68d030eaa237446d8b3f105e3064578839b0732139c29287bd1a6e1f3c407805d1aa52bce6078af311962c542a88a2a95e7303c4c089451212342c57886bb0dee2f0439048f78836102c47b8af31652235460c859919552bce47b840b083a106c20f82db07922c0c67182fb1ade16642e68c1911a615f45798d490abe03dc6ab860101023562579c0ab15e633ea6b7c40b083632aa47bc40b0836100c16d83c91ade166460c88d1119620745b8884f162a2f4c17d81cf015635cc6a18a2513fe17343a886a5136e0da42a186fb0a4a1bdc37f85370a6a15bc3e788f7096e1a0434a8a609ae71c5432f8d7181e2150a6b7ca431ad315745154c0f8b32173460c8b670ea9000600089d5181e353e19c835306a2280c5378ca3137534d60b58095023d305e17d80ab183216542a04c0f8a660b6c58483c9182e34fa43fc0cb181d088e0b68d368127023c049839d10b60a5c6a940018ace0e4c584895b0002272429982230f860ce41a9834b06a227dc527887f14391f0e4c2890d12920b6c1e48b0711a2232c40e882d162a0bec1cd87530eaa13f409e808f1a6a05bc3e14b0785b60f2460c84e7160e169409f814707360bec40e88308447106c20589f7143a088c1a98351149e21fe6a789ae8b4b16943d0887e84470b6c1e48c171ac10006584839312b6088c0008d171ad135b600688709ad734443dc40018726256c000833906a60d2c1a886831ad31d5446d8b3f1a7d359e006888e8d07173c6688d5a800314cc2b382db0792342c57888d1119620744168b1516062f4c67182fb07360e642a887530eaa074404782990ba6047c3f187e50faa203405982550d061f3c298800112fa340a578c2db079230642ca8d650eaa2bc446e4b3980322c0c59c88f89a170b6c1e48d0a9acb17ec60c4d0b98862344465881d105a342a6a4cc43151a30fa681c5d10ba60b6c1e486bb11a2232c40e882d162a0bec1cd83990ea602b468146bb8ba2174c16d83c91832168458387b70f7a2a3c44f86bb0ea6237446d881d105e34dc1cd46bb8d761ad43504b0785b62c1a111c41b0816088c4df89c318f2329e65489d08447102c20d83931612256c6a5833506a235246a88721194e1c9c38289f913e6088c2e788cb162a35943a842238cbe173c20d897111f214cc20e841f05b60f2460c8c430b2a16842a080ab1aca1d4446e881d17c20bfc0e982230f6e193424c8a8e9acb1ab44fe4d4996120e4c4ad8d4b06a60b6c1e48d5b1a7e2344465881d162a1d446a480ab05fe073c6848d6394c21aa45334d619832357e2ca853e9abb074c17f4d5b8b9e28d26accc771465355e49e89371aab0dac5d94d47883a107c16d83c90ba2351a6a9c67f04a9354649e89371256353e3838c9c9a9b15744be4d4b87920b6c69f88d1103a0bec0558d498a66150a6a3ca8f0f6e1a643f04d458a6615026a1c0eb124d35062ae89589a7f30642ca8d389a7b2f4c6718d3b83a22aa269cc5330a7d34de16d8ce305f61e8404787e5023d34d635a8a4c960f338c13a8b0710311f1e44b87c69a67329c4d24ca584aa0e72584cca516122eb44f54d318b9e2772697c9e70d5a278a584cca516122eb45284d2d8c7618943138a490d6e292a695c2b908f9334e35681f919a61d4a3eec41f0fb934a65148405140523a603d807f046501e647480791591349e48f8997159134962ff845a9a471ab450f4d2199ea1ab45114d1f87060dac4d24d1d8c2e18fa68dc8fb1591346630f87ce9a2f173c4e2425f8c6a097c3474d15877a063c22d4d13823e1f8c688c7f303a9343e19a8337173226fa584cca516121cd45d68a70961332945848bad19713436007800b0065342e17d813d07351f863f0880904aa0e74047811e9a13189c31f4ac78c5a1c0417682ef158e228a683c551146d34160ca860095e320745784b09994a159c5d68a711612173c51b4b0993a6341c6828b089a0f0ce41a58d0696131d44584866914d21ab452d4d05946e341409dc8e30f56236c41788dd103a0b6c20583bd0275341e1a88ca7140134162af8ca714022bfc66b8a5a9a070a643e14d018cd229243568a4c99ff0d4c671c2db19c533f6356851a99f71c743908ca719f60e0c4d2866919ae26c267dccf519f3335c4f84cf7954e065267ac669143d33ce676885b0a5f14bc3cf457f88160d642bf4cf1931225345594cab995627d2677c8b7118e26ec1b88a0299db187c675c52d10b51db63b6871499d32abc113845899cf27446658a6699cb0b0c22c4ce3878a33860e982f899bf08cc11881af0405336e66d8ad90e893376297852d02322a4266dc6270e8e0a2431f44df8f9e15bc2b98cc30c36137c2798115098621543da4b098eaa2bbc2058a011612289a643c25107312f0619a82db07260dc41c189f51436321c63083bd11ba238c40e88290f562f045e94ca5999e329266cc7ab11c5335e577841b067207e46694cd5839e18ea669cbe51901334665389f2999f19d4666cc3b0e39332e161834b08b133261c1872696131c1c584413b85f60e6c62f845b0276023c0b1811f01661f543f14cc788360c72661c6190d6e216c46d8750997719d431c498b9226262c56a8a1e994b)) (q (ReplayFast.packedGroup 6 0x293c1a98af2925318fc45a869289bf22d431d4395872a356c5cf8395832a237440e82db00020e5455b89d114da247c4cb8a431a8624a452c84df04e20f140e98ad905fe32b60558546992f201c12a44df932a256448e88db10b21cd43c9845718f2330c1e384df0b2e1ef444f86a298f3149c51a44df91c215f446d885911ba1cd442d83c70ae6137c30e861b0236046467b8600925328d4521852712510f1e2cd83c6954f149c470857d11b6216446e882911be1cd420d831b063a07d42a980d501ae31dc63c85970ade32b42438aa698f31edc3da8a8f0f321acc25e84fe92531cd446d82db10b6185c4944c6d88162b7e1de8c5e956f31e40ca88dd16e20d4c38a855d195d243e1de8ce8872b222465c413b8e6a0d2c09d4195832a29441ca8c8314a222262d88d3890a318d438044e185da2b7a1caca4f13920d4c4878985121a252439a8aef0eaa1d444fb841f083a1a945268667179e1acc3568715149632ac3d28a49117622e44288b7710b2218c67f8d431a8228ec5168527072a2e641e3c1150ae50e5629387d305b61edc44482fb072a15cc2708576832b1cd416d8393192e2bbc3aa87510806107c20e840b0d4a2adc536891d123e265c4ac899518da28945338bcf0d661ab45308cab14b218b43868d43136e0da46a08a43146a149c1e3819504e22b6429f86ff0a6e14d41958213111d22260598005011a221e24d855a8fb70b6c5bb885905fe02cc002811b098615da0cac5270f761fb43d288510fb606543db8889110e165c43387cf10b215bc2b984870236126c06c855a9a9f21642bb43c785b6166c1e381150ae61a3c43e824f106a0e726a0c70d0c5a14cc2d88cb70e020bbc1768d0511fd32de386862d0a6616c4380858b05de0bb426a88fe956f32dc55b8c789a0b31a426a85f51967060c2c84cad98ee3412653c2db17352ade64b8ca70ac632b41a98cb30cce1c5445d88c316ee21642be8cff1a9a2c1439a87510d5a1acc5e786a50eaa102c20e841f19561eec3f6855d146228bc515862d032a166c08a8ab70ae9065663b87b7032a165c3004d2d84220caa663c14d013a008a653c35305b6329c6564cb39a822502656c55d1465329e333871511762ddc5cd4c97973e356a61ec14d0a892f2e16d83bd18be0e6c4178844973f173c51b85cf138a0d4c65982db11762ddc6418b9b8a6616c42a080ab17960bea5ccc2db078e30f2584c4e70f6d2c065478aa59012095239fc2db078e2e7a1e5c39d049e1a3a000c3931612256c00089ed13c20f2c4ef859912461cfc65388da8e7f27844ef85cd16010f2e0008b090726256c4f6896d11ea27844de8567154a325c46e88db11c620a44178ca70b42168c5cc89d705c2106c13a87b50fbe0f2c1a2873f06390f2e170841b173609d61e5827507312e6e4d1841b0b4616844b688f50f6a1f7c65682e1066a0e0c18e89db1a6a2e6a656c5a111ea25b42d187b50fbe106c17087210e0a278c0fc83230e7f34d439f839a97331eac3838ca313462e643904cab883e10745474b99866a0dac5cc89da994f2cfc4028ca70abe2772653c9db13460e0c5db4c9780022c241c9895b13da2a944f08d3116032bbc3aa89d708161c1c58089da97830b846634b9988162322552c001124525be33281f9154a1c52464c3c30326116a35dc96f0016003c006887a8d07232438044f99902275a000cb09000213e44ea8d4f13aa0f246388c19119620b41c9895b05b61a0c523839b022a046c46a87ab109e23445b88829103a294c5e98ce305f6073c0e88af114de320c5cc86bb140603bc18e4b99933a258449280b30fa21f5c51c87990f42149c25cc4b90add2bc638a865f0cca2c2c52e468393aa353c6388c1911a2207452982db07920bec0558cad14de1a0c4dd87dd8abe28e235dcca9145222dc1618a6a8d07328c2a18a030dee101464e8a2889f300041c98b0912b61aec19a84f91392271c607841b137e31ec5cc89d089f31aec0008b0906720d4c1a884f90fba0e4c4ad8c0f0d06290a27cc6bb06a20d4c19c84f90fbb27dc5278ca3135d13e635d8335176e13e2341c9f5194626b227cc6bb06960ce41a9835116120004341841d083e0b6c1c9895b148631fc48e8959132a306446888cb10ce213c58a8751146a149c3e7856f0ae613e4243811b151e1e943ee879b10a2325c2ad46bb80022c241c9895b0d7627244e38c0f0836102c4df89c318f6329a35dc00105b62c241e4839312b61aec51d8af117822064594882d162a23541cd87550ad230625e0caf117820f241c9895b17a6338c0e781d11a5a28ec4c2890d12920b6c1e4839312b63064273859f0f72320c51687550a4e237446d87cf105e185c1cd863b023619a43cf861b14912f0651d82db07920e4c4ad8a4f1a5a30646558819105a2f02696c8cb162a340e641875499570f2416d82fb01562f4c0e78c190b2a32ac38a865f01e303c42a04cab917622e44178bc1962a0e6c2b4875495e30e4c4ad841b081627dc50e8ca9149e2bc459488c515e732f438a4af18792293c5e981cf15e223445b887150cbe19945858a4895e30f245e981d1039e0b6c17d8ce3149e28ec20e841f130a24344a48c1909ce167c3db87bd151e203c44f85db15e223dc69e8ced0d42199c359876c95e322ec46d87150ea2197c69648f7905e024a35dc0010726) (q (ReplayFast.packedGroup 6 0x1cd416d83930f0e2874526840b077a0d2c60d8847108a210c40e882f162a338c5e9839b07321d54112c4fd0ea607440b78299151e1aa4552413b844a04ec17a89cf0e6a303c55b89c70a6623c44b483c905b6237446d881d167e20bc60c8c4307360e6413a85950b421a5c089824f0f721e844e687f30fca189c3478b490b2214342e8811f0006023c0ea82fe8ba305842fa42f5832a089409d87350836102c4df89c30e0e0dac4e78d170e460bd460c88cb162a1d44356866913950bd64e7841b137e102c20e841f080624bc47889690e6a0e4c2d085a30b32271c17a88df09821a7c34b8cb518da1ef44e686b3102e189c1628acf0dc90bd629989cf11e61d445e786a50d5a273417a89ca89372a3460c4451951a0bea111caf50446305a112c13b0e7a00041128790878b14cc6414225832a04ec228822519050e7e34e839e844b173c2e985cd07921cd416d85330d062a9c24d82250672359468588d111962074414882d05f60c741cd808f01b62d1469a42258b9e17442e985cd07921cd416d8d1f12fa25041128c1911a2232c40e882d162a0e6c1cc87530d6a1aa403187bb101e1f941e2811f008a04f412a81d105fd0f16001808f078a0952112c5cf0e7e25044be85d10ba60f2439a82db0b2a16842d185fd0a8202ac3e8875311ba237c40e84c105f60bfc11286e48fa31ad43568a8f17ae1c8c34f87d10f6d2a9e2e7841b14661a5c4a1c53313e628c438386270e020bbc17688af11de2ab2406c01d003e0bfa39fc65f0cc62f5c39146838ba617341e4873505b60d446a4849b0d06359446888cb103a20b417d8af519c60e6c1cc80ad03a2047c3f2880d162a1d4c35a86a904a91a0e1a8873505b6352422b83c9083617ec60c88d1119620744168b0305f62bd467181d11aae173c2e6873512fa351a24dc5cf1465114609d83c9032a1cd416d800108a2250c3418aa70e7e237446d8829167e20bc60c8c430b42166434f890913021ed43ef8b73073634d45d9849b13e92dce2cc841b176627d25a0c8670ab51cfe34187350ea21ab457781950276114400089430e7e2a9e39a8d1f0706106c60789ac8d0700040ca813b08a2250c4da8a410706166460c88cb162a1a0a4a1c35116822dcc55388db167e30642af8942954f1cd45778aa699ab166460c4b7387920b6c38d836b16e6237446d881d167e0bec57a8c19199702ac0e7859501e12dce39a8aef16e627d4313859918322344659c81d19aa2bd25a0c7351482303c20d8d5513f911460ca813b0a6611445a088db167e3582612c24f0d4a1ad412a880f0f7a2634612898898db020463b4c17873a074412a4bd78e0a1c1c4fc4b418e6a2bbc68f8683154f1d44356873e8fa319a4488473f8dda2ecc4fc46838e6a2bbc5d989fc88a314cc09d83c905b60d4422888dd11b6207459f8c1688a306542af873515de35544f942958cd21a0a09dc13b1a2e04ec000819513a61e1c4e1840b125e23c439a875511ba236c471881d0f5631b44d08889138e0a5442689be852b0b6c39a83bd081620bc1cd811b022a0e6419b8be917a60bec14a81b504e6114224dc33906390c96242849a857719d4320413b8e6a0b6c09d832512ba248452285cd0e7e289c20583bd06961d5446e88db11c6207441787ab17a60bec6718399073631b422c81d1022a046c15d84508e7f065409d83250002291439f89b90706173439a86ed14b6335c659473f8e7e2374414835105b61f4420d8ce88fa328045a08bb28e7f29a42e6873515de1d445008b4117ad0e7e1a8873f19c61eda192c19500021e1c192839f11ba236c471881d0f561f445538cb788162f2e1de8cca954f1e1c46d88dd103a238c3d587d110520b6c50d89a9109a31844f883390636338c0f885cd127a25e448088db10b2237439a8a190a4e1f3c1e38aa6909b1c1c1b88bb08fa320bc39a82db1482255448c8a2308160ef41a5845b08b20bec5e9839b0732338c0c882bb011e0744228c0b30fa2201c3cc8ced04a90e7e39a839f0816340a1cfc001032a1e1c42683250e6a0e4c50d89a90b9a1d4422886ad0e0e0dc41cf8a1e909b1cd4520884d14452b1e2058754864b00040ca8787064a238c3d58c6d1207157c50c432586a21e1c481832518c1240e39a82db0eaa1d4c27e85cd0ba625144c08a1b14820ef46368bcb0d6a211c3dd881d0fca1cfc17d80ad023d0c9638387870e6a102c50d8903144617345e7875114421a943568a1f073e18b4383871b0cb20c94109870112ae14dc019413b832a0b6c2b38ac7111232dc46e813b1052289c67b89b907062ecc5008339063607e43768a5a99ef0b6c1a88d55140233a618e8cb981a628da65bc7351a0d2b1e0ca800108362b1c65b8ca7140132de3c38c61194f1c1c5ad43c585b60f146ae4ac78002065456388dd103a102c20d8ca7144e2d0420d8cb3976628025ebc7070d5a0e7c52d42f58c5a1c0434682ef05da135417a4ac78816106c39a8393158e173c50c8787146d2b1e29987510d4a2f5c2d88ac697af1d44352853317ae32cc51384510e0e288c5e786ad1442287c3168cb70e020bbc1768d05115932ce35285330f0e2b1e5348a01179e1ab43838a63158e296a5cfccb30b152d061b58787140106560ca80010e7a1e32579c2830d1d2ade2a889c4872b2d0460c4195832a23745b883951392) (ReplayFast.packedGroup 6 0x1e2c39a82db1952280420d833915de335c46e8a5b10521c1418e8721070632e44dc44df955613e2085c78b15fe06546548b3b0e6a244c66b88fa81ef1cd400085f9021627444e787671386322c20580f70ea61a9435486ad139a137c4e540f7877a0b6c46e88db11c6207441787ab155e0bec1cc839b08b606c4139813d02c603dc0ea81970fde1fd23b3c10b13a600043c488f312d62b52112c22510ad17fe040807f0dc915fe39a841d0a331ad43a9451789f228fc48b8ac889f322c4313898a832b06544c143c18b76151a0cac08501121d9c30a410b8002042c487819514d2289c27c840b16da215a0cac90f032a1f6c42588cf0a310656487819514ce19bc5124195921e1cd40ca866f11b222e458a8751179e1a941e04195921e1cd4511840b0afe1d5446e88e3103a145a085c10b032a247c2ff8a6d146a175c6938a428bff00042ff80011216241a546c5ab0e89262e012863e920f241c0004983810a02243094907920e25fc458490b8bae242a03cc07913011ebe3d7801a92170d4c46c88bb16ee0b6c5cd890b130622c248fca6907e728cc48d89930bae2b24520419582161cd400083f3123e25744cc8a6d09f20d4c33388c111721ea458a875515de1d44201841f083a280435686b30f4a1ecc3fd81951372006c0d283691a56337a48fc0011316265c48f88b093171cd41a988d911722c543a886ad08ae0bd44c543f38e6a299c534835307e61d5446e8b710f1f1c5432f866515f6295a1f9c91b1326100c20d89fd0f6226d40d2836908f20fcc1fa85c10a421852337c7350816215c66c875482170004085866f0f1e1f6c467890f109614665948b77118a211428c490f86a60d2c512484b8fb6233c39a884b151a1a9435486ad121e23143d588571431212e3ed88cf0e6a212c546c75311ba238c5b887ab0a33236428c484b8bae1f6c16d86a50d521ab45cd884a921f236453084df14b1233e2058a2506a6199c50c871511762ddc20582db0bae2e6c50d4225908e2114421881d105e2c546718bd3073608941cc4857877a3392425ca3f09be28f23edca330bae168c52047b18ac228ca28bc7ab0a2d19be3c485ff946e175c52285a38b4e34e2085c73502161d5446e88e3103a2dc43d584f90f1214641a9871506a6199c28b4519944a0ef4673451794ce243c511410b8816042c46e8b7109f21e245128c8b11b2288a27cca6d14d20d4c46c410b88161cd43a886a50216288c5e783c18d5a288426f8a1e82171cd43a886a5083a106c20f840305b61e244ae899914da29a450083530cce2f3c35686b30e2a298c52d87a511762304316870d0f661fec5bb87a9032a26e400d81a506d2337c15c847507760bec055866b0216196432b80df0426127c45141958ac228da000c19513da27846988000877f1ad415e83be845b1a7c116869d0f6908b62d183cd0e81063e1768d2c800306544f689bd031e145c000873d0f22279c39a896d126623d41e0875511ba200c4148be109f217fc34f8d5513ae0b8428c89e30d0607e4326864919020c8c242834513ba035c06a849900121e6c3fa87b1151e075c00d82bd0459146617086ed066a0e0c18e8519134517fe39a83c10eaa2374414866313c61c145d8833507060dac4d189d705c20c7428cc0d313b913e635286a90d5a27944f1862d0e0a19bc32c81ef0dda0cd41b584f88783106c6aa89d6831f06544f689e1000227ac28b878713ce34c40c743bf91521d4a0c7c9bd13b627840c789db067e329c4eb418f88161cd43aa88e30f5626f4161845f031e11641df83c10fa2237c26088dd100617fc161896d126623d43ed86e50a3231dc3db87b1003608c40fa81f7119e1bb44f147db8cc60bd44f147d186ae064c22f47c383f23202341c61d03e619222ffc6a50d521ab44f289e309bf18b433584df0d1d145e0ca892285eb19ac57d4195827606544ea82f514de145c19c8ca71405145e28b8b2911aa30642ca8d3918e1145e4ea82f514de2bd40e783c905b60bec271c0ab078f19d46b842f586a60bd460c88d1103a2dc457a81cf15e10bd61a98d4b18e1065609d800114e2065452983c713aa1e1c5148a6b05860d2c1de82f516ee21142ff846085eb294c1e389d50f0e28a41a583bd05b60bec05582f519050f1e4ea8787145229ac16183bd078e2ddc42287c2878f27543c38a2914d60b0c1a583bd133a258449282db05f62f4c05581d105ea326452385470b2a1f444228843109620bc42c857d09c6064408a80af078e18041cd852d0a2e101c2048a9089c70d2c1de82db05f626744b089250d06138a3e8c9d50f87231c6778bb31405138e1a583bd09c51a0e05585250a85138e16d884f0ade1f242b984870236138c69e45fd8c3e1e7a06dc08d01b5065609d819514dd174656585428b430a4411842f58a6616c42a04195997e04ee09d8001032a0bd452889c9149a168439a85d10bfa0cd419c89f70e0e1c8c6418d3f11962c5468087528bfb174439a87c30ace320a2e9c81d05f517461e48985121a252439a82db0eaa237446d881d167e20bc60c827507360e6434e8697027e16943dc87bd008e292c3da811b0ad61f5440788570c4e1f3c0dd82550f32018430d8a490cd218ec0e78af506a21f6a111c7bd101e0f2416d82228b430654000813b05ea1e4420d8d5513ed0bd64e489851292))))) (q (q (q (ReplayFast.packedGroup 6 0xf2439a82db18321a7c34e86970e9e1d9c08582230b3e145c3de87b50d66203c3a8873f0406237446d8be1105e1a0c12a839d0973046c2b58799090b186c3e7422388360f2434b869d0d3e306407c841d083e19bc08587670e9e0cd439a82db0bf216940a3813f0e7e080c356875111ba236c40e8be1105e0bfc341839d04462c02101cbd706a20cd439a820319f5088e0e883510e221cd416d85f90d661d4446d882f073a0954407886f0ac9080e391878b19e903e620e841b083e19bc1e4873505b61d3c3b3810b01f22344465881d105a213c58a8af505f6338c3a88bcf03a21acc547880904aa0e7409e808f0f6e1f843cd859d19ba12e2085c97901ee25c207cc73507921a5c34e8c190d3e19bc20d87670e9e107416d810b196a1e843dc87bd0d661f5c3fd880f0ea2237446d88df100620744178af505f6088c0e888f70f3e02cc29684bd0f9e121430d84ff04061b7c37180f904611d9e47c80f712011d3e49e80f7126d042e20e841b083e1cd416d8b99027e207c40c87a9105a2c541ce87510d5a1acc36d86d90e9e0954407880b0216018a3a7c1d1036a08aa393c3c90e6a0b6c2fc895512322644311875511ba236c59f882f183209d41cc839b0e4e17f61a583390bf91c9e09f84e70f7a227c3dc881d05b62bd435081d10cfe33cc2d246238836102c2fec9fd144603de3c58ca8812701e400080f701250f2e2ee85db07921cd416d8c190d3e15a42ce859f07361edc41a8a8f11c615fa07bc7db01ee28d42eb87db01ee168c52143bf8d2e298207bc3c90e6a0b6c1a9866711b222ec46088b9167e2ddc41784c1162a306434f880d05f215fc5cc869d0d2e074407b83990ea61ab461240f797320b6c1e4880d0e6a1d3c2ff87b50446201c2b48ca4812701e41e4873505b600042fc80f701260f2c3aa88dd11b620745b88b3f105e306434f839907361a7434b85fd027e0b6c1e4880d0e6a2bd446c81cf03a2265453087b70f6a189c42e88070c76095432f806100720efa1e5c3cb0bfb0d4c51a43cb879623745b888d914690f2e1e587350ea225f451a86b30d5a338c16d8b03083a106c33388d91176230459f87a918322e6434e86db0f7232d4085c7fb004e337a049c00100f203dc1e4873505b617e4085835306a20ce448e8959132a024c3aa88dd11b62cfc4178c190d3e0e641cd869d027e1edc3da87d90b4a219c293811902361f3c06c81bb0ab612143cc409382160d4c4ca8959123a1cd4049881916522c5446a875118321a7c35985950a2e34e4521409382160d4c1a8899512b224741e4873505b617e42d18a430a4e17f446e88db0f9e2cfc417861718321a7c2ce859f0f6a1e8440387d715060bfc0598003012517f620e841f0e6a1d4435987a510d6159228bc59d0b3e32d2085c10b07970f2439a82db10322ca44168b1511aa23143aa8751179e306434f88d90d4a1acc530869d123a25644ca8627196a04fc1e5410b87921cd416d82fb0156137c08585170ea9042e16d83c905f602ac085851791b62cfc60c84f98b2a151a085c41d08362bd40e88ce305b60f2417d87350ea22f3c35686b309f2042c29385170ff2080c2fe8cab005a00a44ac855b17aa23622fec07b00fe26542aac66711b22c3c11845178fa6202412a8395073a20c441987cf1022188c2438576872b046c08a80b282172bd40e88ce305b60f2417d8a43021623645cc839489f31cd43a886b3179e107420f8af503a2338c16d83c905f62c0c61f80ad0216149c27c88d111962dc442788d912b226543d28cb50f3e167425c44f985b630fc35986ad18321674671841d083e0b6c58182f519e1042e20e841f0e6a290c4a2898111b232ac45d882f0fc103de533810b01ed0fce30b863a82170d4c59488c50f1d03de1a983c905b62bd417d81cf0156151c2a185950df6306431e88d10cbe2dc438a4079800203dc03c89d302161e1454689c70bae27121e0c2bf08b108960d2860e8217042c4e187851a1e042c4e183bd08161cd416d875511ba207417d80ab0781042e3c288f312d62cea03cc0f70e6a0b6c000810b00f20fcc4ae899914d2289c20583bd069608921f9c3f30f0a2a3427c85550a2d178e20588568aab0d2c1a8833919a1145e27c85c90f0a2bfc2dd860b0a2a2864517840b0586215c33186ad1116212227cc73505b617842ef85d7143625144c0840b077a0d2c42b8847108a210c40e882f162a2f4c17d8ce3073615fc3a981d1027a2a3c35487e087e71e1454684f880f301e4534878b07e5137e29985a70a810fce39a8ca915fe280452d841b0672334a03cc07907e507d63d185e280f31e2c654819508ae01e41a8833919a2175c39340798f162bfc654819505b6137c46e881d10522c0c03c81f5083632040fc8a2e83eb1e2c65489f280f320a439a85e10bbe175c03c85170e4e106c18e8c810052155406a81f503e21e942fe87ce89bf137c3c58ca9032a1d9c2eb8a310d52146c4f947678a2e1aa428d87279a3627d21f9c78b07e513e652082278bae28ca085c0f70002042c1138a690cde289a113c4f9044d19be1a5866e89f31e1439a8aff0cea1c743938707066a19bc67c8a1e844f1e1439a8a2308160ef41a5875511ba238c40e882917c21eac5e98459044e088464089fd0e0e246c4c9871d0cd2295c5e18cdb14bd042e07b80010216) (ReplayFast.packedGroup 6 0x3be077855a97bf18b4362880c97af1b043b84bd582fe038a5d9c5d7179d2e6e3c2871c81630f6405883009717177c5c84b73842e0acc611478d8f1a11e25b3c6b711990ae615c845896af110c3b84b458e66175c3aa4b3b8b162ce6289868c82d3059c0b4875485a30a9c1684b358562085a594c70706d62c8a585cb3f10892c1e0ce860c8ff31fe40ff428f85360a3a580c1b7035e0be2147c28f08b12aa60468aa895ff0f9c1884afb879e338213bc3cf05f209dc22c4af18aba223a572c72d16192b1613383b8956f13ec3234ab1908a2cfc5864aa7856a1152552c267088a0ee2546c5950c1d264e1e9841105b20cdc46e88e31317207441487ab05f20c6c110898387a611624b5c2d9066e103c06b831c9287074c69d491f866e10145c5491b8d522332012cbdf004a2b2a0fac75509fa07d2211c6250c7d05ce211831d02e61d5248bc2ab04d9244e21180cf0639242e33c8640920f1a5c00b48fb8dee1dba116c72f045923de38a88f38f9222e2467c1f9068e2d5c46c48c788660f841d8489f87b60ec2445c6a70c322cd2154c2a9059d21be2048d1490d71e243a3414388be050c22c48578ef61dba425c1a51259207e210829d0ea52036133868e901324b444747ef88220c6a3d6c7350f591f863948b0c8fb7069423e47d38312060c1da47bb870a1c823d1c2c3118d1e3e088810d02f606a23b3c7c911951d3e28585908e7f07e430d831f01aa1e7a393c37d0e270314186448b8916140c25146e3892e126454843f987ee0fe402a46df87660a0c1dc46d9878622ca337c2c30cce1b92317c6ef05f1188e1b28363124d17f622183b08ae315c439d8a0a8bc71cbc2b6c571141513ce4c3800d0016226a25ec365065512e63178631110110760ba8a8e87970c7414d831e873f02b416f82fa872b31d457242998cf20a5601d84b084e718645584227801a003c01842238bb62e42101c53f0a8e1bdc37f810701fa0cb20ddc5db0ea106ce52285d7146d042e45d871481b316ec2d38a4480f3000403c8093139e0364085416f958a0bea085c92f11e225a41e4873505b617e408589d103660e7c46d857f0ea613f435286a90d5a27344e5870503762344465881d105a0e641cd816f0f76018c3eb880f03a22bd417f8335011e04f40598721069a1e2c4e141d1836209cc12a41bb8e0a18b449788f112d20f2c4e38533052906ce478896907921cd416d875511ba236c40e8b3f105e306434f8399073604fc34e85a50f421ef42b587d70fea1f3c0dd81d515ea0bfc07d8394821723c44b483c90e6a0b6c2fc810b0eaa17240d988cb105a0e6c08989c50bae2cac4e341b3925e23c44b483cb03a1042e1e482db11ba236c40e8b3f105e306434f839907361a7409f87a10f7a16943eb87f50ad61f3c0dd81d505f20bfc1aa839481b3106c20589bf138603dc06c89c50bae074207cc1b303a903664e7873501b2232c58a87510d5a0bd44e540d993a2273c07c835518321a7c34e810b138a074439a875111be130446d885911ba219c205841d0836107c49788f112d2167c3db87d9102a0b1428b85270e261b9427a84f30ab615dc08d80d883a3168c4e3410b8b2a24bc47889690d66145c69c89c681f30f2416d80f911a220745b882f90e2a2a240e7865f1616272a07cc92f11e225a41e4873505b6306434f8697139a189c07c875111ba20745b882f90e2a073c54240f98d3a1acc36c8cb50e2a2b145cc409380f2000404980f90406042c0e8833506960d4419c873504460a64113897912ca2f5c27f4223920223b411188f8853312f439a85f9073e236c3a9829909710e7e1e4873505b62cfc4178c190d3e0f2c1cd869d027e169214cc6ad17ae13fc690872283a30e7c14c81d0873f1c4416d8b3916060c4c5bb8767108a178a14cc735044e262457f86690f1625e42f188470c4a32ca113c6630d5a316c2ff41d187921cd416d85f9044e0a6446888cb11aa2074414882d162a1eac57a8ce307320e6c2bf87530bc607440b786a904aa203c0318029063a1d3a14cc735160e175c4a083ca844f1cd42ed84fd16ce2c1a085c0f90216102c20d83510ada175c2d18298821703e4205841b04060f2416d87670e9e042c11388d1103a0bec05584df0532176c2eb8cab073e15b650c878b19a10a6650d80f713e9089e20d840b02161d3c3b3841d07921cd416d85f918321a7c34e8697044e167c5cc813f103220b41ce82990bbe32ac4048255037615243e444ff8f16327225cc9a90f1634ca14cc41b128628aa113c5a50bb632d2101c0f90c4617f410142238f16328a101c991123225541e4873505b617e410188d1119620744168b1515ea0bec671839907361d4c27e81d10156023c0b782990f4a018c3cf84df101e290412a856d1a31080e4c889190e6a089c58340f987921cd416d87270cde03e43aa88dd11b6237c40e8b3f105e13044068c190d3e0e641cd869d0d2e04fc27f82230cde0ce43a7813f09fe1ed45f0873505b617e410185a50cc61ab434184b889ff1cd402b805900b625e4085878b19ae2bfc6784223903a0b6c1e48af503a2073c09f880d0e6a17e43de87b7101e217412a805d00c21ad415e8d370ad61f3c30b863b0cbe00e437240f98e4e088c39a88cb162a1d4435680f9083619bc10144bd927a1e2c6a8422381f20cd420e841b0cde)) (q (ReplayFast.packedGroup 6 0xec40c08c109b5701242d985af00a936a637f85350a6e0c3c0ed80309b4f03140aa81570e261bfc2a04da5869e2a22479c8f3151100961b180c50049368e1a6839e9b4318a4315888e9acf01240078d6697b301242f785f117b1367e3b88d3b066536765358411144506d61a181b50e29339e0248ce6804b0124389830f004a366e144815d07f9366620281b49adb01240078d6c9a7f0124386832f0cb634fc32c4d978d2e2952623c189188d365602485b90b7a01526c9c5af0b21364620887589b1f363429d853911461ca44464d8d9b1629c43968a469b171ca43998a449b1329a43948a6a84d71a4c34682af04d52106024800d0016003c42047a7880a0d0c3d34d879b0a1bd433d86389b0b0e046134c558e0a315255cc7031571360e00a84d104d9360602484cd00aa16b4091858c9aff0bcc178887a9afb004c0714d7b8d9a1dda0d3c153034d325e35b89e48fef1fdc3f84613834a184a640c69713c906d646287ab11722a8445d882f167e1cbc1e182e1100a1a7c640839b0732139c09f86970f6a0a3c0da8c969af310f421d86ba9aef236c28d4d7588360b841914d7381ba01aa6b8c209049135be14483b09ad317843aa81710ab535964ec82e113ad358627584d8976b0cdc5da4d5d866e0d2c4df4c7193b627641e18c709ab7164c2c581510265089e024800b044d31de4f38c7713c5140628084e901911f1e39b87c717f13566105832a9aaf05642004d5586de0ee40e282169aa70ab43474d51830e34ea6a5c4491a8d3526363876e9a8f1b243b84d43856a1b4a6a0c049001a003c00588a29a7f06143ae4d3d8076093269dc2b318b7012462d488b8cc6222a049c21f012501e63a6807882770bdc09d4d038682340a368c049029a0152367c6cf00ea1b42049c74d0125233e33288ce8dc700b4371407985ee01e213ac72f04e904ee3a6813a99871cc46614cf1922233c2563c735158d2bee1a58afa99db1cdc6764c698a2631a25e4c61917911076040841c84471ccc1114aef8e6a2bba5aec63516b917f617585fc998b18a46624c17837e305a25cc62d097134de2588d358a0612d2699c049001a002c00788729a630124006800b001e22b238bc71711fd2f560508bd491ff0124005800f001a23fa5bfc04916fd316e0068c5a9a5b07b431f4d2b8dce1d42032c2e1063d012602480649a4f0f4c5fbc33717ed349620881f9194d34161dd84f6993b0bc43804c53815a0bf2606c5cf179d2c2e38582eb08860caa26dc4db09212b6e00880228f470f0c3d14aab818a0de4187499f85d62e8a4cdc7030f0232724cbcb0b0f4525fe103832a92f702842c642c786f20314628429188b6118414882c692cf10cc3b845e785b20c7a25ec8590add0e5e16c8c52832b004c011408997fa1d4a042cb770601020e13c827d08c101a617184bc80cf07e444a404992fe303402480659556265a024c99f1a0a266c0428adb011218342e481950092020c033806500d21e0c4bf85e712f6113c1cb85271a4a124c25a865f0e2a22ec45c8b7710c6156c2b080cb12ce042405580c50d760f4c54183009a4b022404184ac9a43051422d4d1f87a60b6417d4d1b8b3e16743db4d198dae1a3a68bc37d176134561b8872286430d0c1904395857e0e5264ac32d192a0ca2472c70b11c9343e29c87009a1b1ad42108c2a9a170d9c5ff4add8a762b72683c6bf185534160ca87850ef6267c4cb4d0388222b32609c4d50b152a1e3368a86930f0b0c2304687891a128a259c27908b108de1998237065901264bf8c13130e065425989970d0e266c3bd8048982712cc6094cf582620eda4cfc99f19ea25fa680cb0b08b533fe0988590896719d431286290112020c03484a30965028e05280a299f714cc3804cf98222043c04d80e899ef1c343804cf58e9a0126044808500ca01a42ae89870b4617dc024860c99e703142a047fd8ffa07fa677c3e705ca0ec25ebc70917ad2cd61978b35065933a6172830b19cf0f8c1f2805499c71ddc670c6f50d1d337e13383b1056a1a3a66ec2910a31336e3388b20879b1d0434e83cd0f69335e1bd837d0079238640888e099a718ac31f452f8a7614e4455452d8a5a14ba668c2e50e2532fe3a285c107d21d1a646c5770ade05b409f8c8c9973083432c4cb593f61a5c4fe4cb3887a1dca38fc7810e3d25ce4b9800d0016003c4554cab8c5218ac45545fb995617ec3a04cab91aa1eac69242938ea613f40b48293151d32a602388a10d411d3e299874f1691254e052895290eb259c006800f001621d2653c2d9066e0c6a652c6ff0dee0cac197818501c5122e25a848b096131de35389e498e326f44f189d713ce276c45989d88f8728bc3e18a06872b0b045594025804a0e521fcc02507f1089e012822695ab009456a4c5b804a3432612c02519b501b6012806c80d700940354031804a00c2037c02500dd00ce0128032806b009401a48ff804a23fa56cc02515b1170601285c09593009456443f5804a0fd2473c02511cd2b460128ad080ab009402a4c2382ba05441da4c1b8e66175c3a8495f804a257a57bc14f0265202657b87870f12202260bc28104d5303e0128c0e9823054409a44f7867a0b646088714883b13dc20e4c0f8d4a1ab447f8872916300944584bc7804a00cc01882d705b20b6c45588410e162f1a24dc49b15e9) (q (ReplayFast.packedGroup 6 0x28223e8c7470e8a170c1fc474987a60cdc16c875311ba236c471881d10522cfc3d5831b063a2c3413b82fb1602051c2738aa88c7b066c22580e1031517ee35b8749178515fe59f8b108a2f0b0c3e844fd8f0a2bf220fc07913b90c9e3c38ad481eb28cc1938a391b6e28dc07a8a070a6628ac4be8941120a18f40dd87151b7a17ec50c41bb8e7622ec45c8b3f162a15fc27e841f0d6606ea20fc41f0d3e1cec28b87c1079913f645c8b150afe22ec59f869f0e761d5427e85dd0f822a3c68d83cc8bf70c9c51c8db7146e14cc51580f5140e1cec29b8535115e25f44a089050dfe1bdc37d833511ee27cc2fd832b080610dc21a800d09e222dc4ee83c905b601e447d8399049e07740e648fb8e7620bc41a88db11aa15fc3aa869f0e8217742ce859f156522de37f8537194a14d445780c50fdb078c18745fb91ee27cc19a8327147203d450385370a6a22bc37f81bd040e271403c835d1b762772193c5370a6a22bc37f86f70bf61fb44688b71146618f438a833511ee27cc21c832b065a081c4e2835306ba27744d580c5064d1fb62fd88b7146623dc4f984390fd923de19a85370a6a22bc37f833d06920d1c4ee89ab138a031454048b7946617ec2998a2b01ea281c39d85370a6a22bc29288b7087610e421e89f3001a0b8447b8a2d0f06371436586c7145e23cc51848f79b6e28dc2998a2b01ea281c29b8535115e1bec47d48b78c7a17ec6db8a370a6628ac07a8a070e7614dc29a88af0a4a1bec3f689f305c223dc45b8a2d11f7166460c89dd03c618fa45bc6f70f0637143b985130bda00343648daf1462186451747ed8bf636dc51b8533145603d429b8535115e281c37f869714621fb45168599162230641dd89dd06be078c18547ed8dee1e0c6e287731a96144c45b45fb9b6e28dc2998a2b01ea281c39d85370a6a22bc0d6897d1282241437f86f714320f0c6de85fb0bf228cc31e81b513e636c43218a89117623044628b3f16ee20bc26088970f561d0434f86970d3a167c3dc87bd0f421ed43f987fb101e1fb447d8403080e10243e084f10d5e128c542821f058619bc2308515032e03ac643c03d09592a160d689c503aa081c57a832b06c2277247dc459057e0b0c36d81ff04aa19243778398836b10140da463d8a6e14d44578667138a077454245fb8bf636dc38887948bf728646de8db7146e03d450383c30a6e14d4457853314561bdc29286fb11f628b458888d116e217ec517863d0e2917ee5158a19140e0f0c5168b111196213c41685990e7625f44a089050c8637243b9876f08060ad464786cb001a112c4f982e10bf6321a6e4ca19140e28ac6e485f300ea1b2c28787710cba084c2264dc98b92190c39d897d128224140c381890ee2021c64789f304a20b8420283989b7b14dc29a88af069e0d644ee89c503b636f247dc0f5140e36dc51b85370a6a22bc50c88fb1b8f28c434b8a3291f725f448286f70cfa23ec36486c7191e003451986610bda1dcc201844b036a27ca47dc6fb11f61a3c2f585ed04cb09940064dc58dee23ec3b881890bd610ec0064dc395b21d2a6e0c77d15a936f637f8dbc9b7f19cc32c4dbd866a0d6c6ddc30f018a26aa6dbca3301ea281c29b8535115e2b2c0f189dd03ba27141a981cf03c22b643a583bb17a62ddc45d88d891e718644794daf8dee22f63668770916f17b400644b3876e060409a40f58dee1bfc29985370a6a22bc2598daf11762cfc5bb88c10f5223143d58a33117a22dc51b80f51595231e34b8a3084670f7c1ee805481eb28ac4be8905039e06f40df81dd03c627144ee866701ea286421983b107720eec1ef813509ee05fc19989f281eb1cb434f82c307a62c3434e823308b2118418085990b3e1e840b380f50fda065a45bc8bd146636bc46287ab11762ddc25985370a6a22bc29986ff0dee36dc4638a1916a228b456581cf037a07740f081e3138a2b644ee82c30e960eec1f58459116e2fdc20189ab13e60ee419980e1026936e61f583e900a936de29b85351b7222ba542c6fb150922f65198daf11722c5429b8535115e28e445e8a31179e1aa41e288cd1b6e36e60df8aca897712ec5594db7880614cc29b8535115e1bfc37b86fb07620ee40a7813502fe1a5c51b88b11432104431f89f3037a0cca45eca390a6628ac3998daf11722c5429b8535115e1bfc37d82691b6e100c45e87529b6f22bc13483b107721a3c1dd814f026a01cc038817f0dae021c31f863913e6073c0f1865f09ee27726dac74707d22b626d9c30b07120c426d7cdaf0c7a36c617a8a2e8c7b197c29b8535115e1bec33289c503ba18f26d7c4b30e2936a637b86fb0d961ddc287865c896736a44f9833d096627726d4c3350a6e14d445786ff0dee36a44ee8353069e271450c82071b5b10b41954da9866a14dc29a88af0dfe1bdc6d6832f0656329421680c5143236a41ac89c49b5b0cd40de82070f9627141ac8a1889670cd41a18349143226ac1ed8cd084fb09f42594cd7826a01540c083e904ba0ec2588c567126a2c42024c04919ad33a60248ce8997f012465f43f980920fe256ac04915a930960248c24801b0124006400b8092002a007c049001d2b660248ad88b8301242e04ac980922b22458c04911610fd602483f491cf01244734a9780922a5a01ec04900791d76024875c80ab012402a4c11876e) (ReplayFast.packedGroup 6 0x35fc4478017111a228c7758ee69deb16441d486929dc30bc47704ef3830e02a2778c6a90ea13bbe4fd841114413bb6398876c9dd700c40198335067a0ca44554ee986a61db2773c4b91db93b9653589d514060b644454de19bc2295a6cecd9d13f93b8e50f841113f13b8613483b89dbf0b941ed8e0a9c5f00341088e2f00193b76394876c9db72d740378ed98d1a3a8436b4ed7842a0caa76ac09b16693b4e5f28ca686472f941914ed1944227ec52a88b313993a2e2998e8a9d9f294451b855f13712fb60fc8bec871b06641c64e6d8e8239b44ec8b0d14093ac67368eb113b13b3607082269d971d045fd8697142220145114ec98dce1cbc4e08a0d1422233c4f74ec799b21eb2762c0d3178103fe19580ff06653b0e0a284609d8329ac5378a6514ba275470c8a029d7f284403c89e69d7b02840184d299a52285a700ce0114dd2cee2698b3a9673134c59c4ebb93da0d3c5144d239a46288a75cc2e306c20c2a75bc28707fd3ad626985e50b152c1e2f48b0682db0e640b6811e930f287c4c389ca9d670e741cd829704a93a4e3978e929c4b19e47124e998016049c74c80549d630f4c5024c4b829e312a757c0d3135d3ab650989d114b2299c51286d913fd3aae511840513f93aa617089fe9d4f0354371416f82de1c5204dc09b00613a9674f89dd1d4715844d14ea18d1a0abc3494e9f867a0d544d241d983b2090a74ece9100d93a6e03886d69d331b2412d868e9d2f04b40354de585de37926dfc7091b7d3a56502841113dd3a4e1e4839c9d2318d4132868e9d173a2c2a04e8f824604b474780549bd70ccc1958deb00613a2e2c58e8b0b213a3e12f806a9acb2f6c6b24e879462292c74385509d1b0cb419580310422089a745c1831c4d29ce5398a7913ad3a2650a840b144d3a1e507840b14413a1600581328d533a1435686a914a93a1652b86b714bd3a0e38387009d0309843494e7f94aa273460789fa95e328dc4f58a01072e26e2279c8af15e213ca733c2e51ccd39f66a982611cf71a3c34984d30dad39765378a6113a229645338e5d13fd31c663889ea9833284c60c89e89cf30d1c4b74e778b5a01526f3cde71ceb30646fc4e4586c23912739c2b50edd384e1718e1295931df456446138f06184a738c2e1111539be1b18e449cdb0f241e189da9cd725bc4e04e6985da0bbc0374e6799ce0c42732ca391cc715844dd4e6186861c5272fc00b125939761398be397c62d9a483c00f120e350267fc00b0a162c0629d8cfe84032c041004e5b94de390c38a4bf185d22fc272cce4914e1395e5098a6f00f227a23e1c9f30f86271272aca4d1492292c4fb82731391394e3a483109ca3322c38a4e4f942a29c403c89ea883f107c5034e4d94421a5c5114e4b85b60ef41cd4e4994ca1a5c5354b05960a23f2723ca2116ce287a226c07508993916171830e992f325c4f14e4394060cf44f64e418e0e0bac3804e3f86b235b2139c1f904e529e653c89ff066e289253cca7314f138f629c853b00dd38ee57b874a9c7338e439a8731141d38e650b873914c9389e04e8e269c6f319c50a873914c538d61df8a6c9c6723745b88e0e9c63158c4dd4e2f84c60732716c445088e0032706c8f70e291cae3958e0c9c57256c39a8a149c0f1d543a98e050d5a381a6a9c2b51aa538367068a709c53112c224800c9c4f05340994b9785b62e5a712c701039a1c2c10d4e238d2e2882710ca611c3f1a5c5364e1d8c32192270dca6d14d2298c4e98a0114b638663538619119d385e34b8a4a95fb1c2c21c8afc9c2b0fd43a54e138e9238461af830a9c1f322438a4e0d8e521cc45314e0b86ea1c4a704ca370aba2942703ca490b9e28ba702ca6b1466173c526479d8c621e72701c7310bf51cae394872b14c90efe1df8a669c0328d42e78a4e9bff1d2c3a283e10f2537f610381cc9bf727ac6fccc8113cd37de1a78c0f85b225ba25ccc0f0d5a1aa425c88729beb0cd419e832f12e537ce549831a9be313343464def830a05fc1dc4c138a72304a35cc1f70d7219226e4c00d1b9137b6165843508f92bfe1728afe9ae3076c6b84dbf8d821dda650c6251b7d045608a8ca099cb0d646724deb81be0e426f4c44b0bda1dda65eccbd1391379e507869714213796176806a9bc70da41944de18d2e296a6efc4490896003a011c5431276008a54cc673093e2a626ecc36d1bb137762f588569bb71a5c4f54dd98896375e07083289b9b294c6e68a289bab0f4c22d4a878c4a2a1a6e9c69714e1374621683b29b9f34fc6854dcd916229c26e5c4b70add3726005800f111937162898189056a00326dec6c50d86089a6ddc7f30f7136de34b89cc9b6313541354daf85c60d845ff4907920e2202457c00f0016003445748c98cce272a2bfc3c3119215fc4224d818d8e1dda68dc2e306c23562652c285059d323e6e38a3696f336542a04b098d961b341134afd8f2a1dba559c4430eed260e2f48d80910b221430042a5854a0b3a3fbc369170d1d261f783ed00a9191629982219692162c09484cd00a908061e9828f08b20be413b822104021fdc0ea42938e521044322861b0e9109e61e98729108e234446e898308b62c3413c8293028a2c22554c45916f20be2542c37106de00f2540c3e9188923ee33d836f0e4523de47b89a90686269247bc35b069227c245bc7390e6e)))) (q (q (ReplayFast.packedGroup 6 0x17942f48a25121e17ec005891503de27fc21f8dea85ab19e415b86370c5618a437e82210cbe0b546ff88e707d21d1c3c983a310121f2c09884690dbd0e8e35483a3080610b46448e0f11722c54466858287471bf47868f0485ab18ac31486fd0dea1aa42d58745171e1d2c3c483eb07d2394402a88b90a422c5427782d50b92161c62387590806245a16ac6fb15ba16341d18f04856f19e443d8a6114b2088431f878d0d9e197c45a82b71bfe239c14481e10e8e22b43c9852f111d0ade4e8878d116a27a42d587450e961e241f583e905aa2894487805503da245429081bd13fe13bc26282b71137110421f800c90f719e4110863f0f1a1aa4367865f116a21ec0f081bd11ce1d146ff874b0f120eec1f58c8b05aa015438a8521117223142778b150f56131415b8403119a391c52f8ce5139921ee31f878d116a1aa436781ed05121d2c3a388ad0b561e4c297888100de01ac0368871113621ec39883530eda173c457452f916a07b414488ad0a722a542978431085e003a48bc3b9122e37aa623cc8b1df23bbc2c14b39887e372248ac1f9131e0b6455a87ee856f0bc41dc82b7025e0032456c2f319e91e365c781eb11cd160e73f89e48a5f07b41448285116a0ec478382eb025e3c42110c65f122a189c3c6852f0442257c44682f30a7604c44568b391db213342c18d53031237224afc5391c7d14be2978b391db213342c384d5111e0bcc4af85838b06339c1d9495f9aa606246b3478d8c4e0bc45ae826919561334269868f03c2015436b81291aa63b82297c52f0a7214ec447452f9c7e22b44474221922a189c29782e50c7e07ac0f185331c7e088459c8ed9099a15e46738cdf188e33fc2d1895e8a5f2454313865f0a5e2ce476c857909aa160c6a981891a6633fc00680170d5a19e4774458396723b6426a85870b0615e42668ee11a3235fa297c9150c4e197c3c688c10a5e225c3738d890e52296c356864903de3bac29c853b1b1e3b6c13484d30b123412775c6271c7e22b476d88a3099a134c17882691dd607323c6c9150c4e197c38a8f150a7214ec76d84d30b123c2c3c64f158cbe1c5448a86271c7e22b4684878d03c208866d582208f1b21ec1a9867910e114be48a862711722c54684852f1c7e22b43c688a31db6296c534826903c21334356822100aa1d4c2018c228a5f14e429d8edb09a616242978f0b84d23416770868f1aa61b5a297c5390a763b6c2c484d30dfe1bdc0e7865f10f601b40188873002e1b5c356868f0ea622d4201823707663414297478d922a342445c8b1511762cfc3138e3f115a3b6c3c684cd09a609a4775c1e10d1e088402a86d71aa6308a456c2f302623c7456e85931cfa354c26684d300aa3c54005478d9c7e21ec037806d1db621cc00b86d7099a1ab4347875304c222d4201822100aa39dc11f859502ba055c586878d115938fe26a84910d1a144476c4cab96ba09a40e684d30d1e0acc36b49159cb21cac48a8f191c7e38d439585c91de223745b8863705ca1aa432f876d066a1f2c18786790c5218ac04d83350dea2cd47758e0d016e32aa71fce350c6e18ac31486fb05ca3c9419a87cb19d2014c785806f00d601b445686791c7d3c96354865f0cf21c5445c8b150ea6100c78e8f049e332454299863f03d63c62791cdab0a893c2e17281311e162b7248ac67912293c8629c858d0b1604a426480549e3f298c5fc8a689cbb367434b8eee922b1aa4395865f122a397437a86fd0c563c140988f1d07721b7c2e4826d1de20aac46e8b711c6a1db4707833506553c167828da09e3b04c44098adc9e0b18ac31486fd0dea185c782801710e600cc4388333119e32aa72ec65f122a3974097863f116a3c1c17883b8922b1aa439589151c69397631f865f1cba3c6e2998f199b5614fa72ec8b50d521cac36782850512078472e8e349e23086415b800e9cbb24541d886ff05e60bac10c8e0f056e230444b8a95001e35b46998f1112e52a5654a806e9c67100c2168e5c88e3182c238860c922b100c48a8753085a38ca78bc63f1e0f22d478381ec9dd317240068d4100161aec3948ee910e13c560c28f149acf002c6b34f1582b602a273bc5a91ced35be6b781ec9bc710b46f14e6785ca14cc008813115ba02fc78585af03d6399a409c6df1b550b263e0881305913c4e2d3853e9e23263c4404f0f899e003a786c131076524566458e5111722dc458a89149e17164c2758ce718020edc156826c992f3684380863f0a72078c44749159c8e1d4c64b891516ce26244a6891104f2296a48ac98d12a2245413c8a629bef296c4e98a6d144e28046fb89ea9e130a242004c0f868e303a783c28907693c16314862b00613c0e29c800f025e164a780ca2507a627a2630cc611a5138764e28a2f146227cc0fc8e1c9deb399c17282811de90e9674082610b02134c77e86df074a0ed277fc23307693bf6178825d077101a638380689df7144c36a48bd8e1222f277cc71511722c54398876d0eaa1adc7714ef781a6179a77acce707613bce4ff8411144929de53b8eeb86860d1c4e14ee78a722e7c59d8edd9d42003a454c8a90ea130b61788c2c9a333bd42c38ee1167617241d283b904c2099c02a81591a323bcc67f4d19911e21ec4398017111a228c77586ad1db90e9617983a500da34626bfc5c91db2161c1d986f905e6) (ReplayFast.packedGroup 6 0x119c36386c90cf21a9432f809f0e161d6c3b48e0d1d9222ec59f863f182e1a4c2668ca5038207ac40441c18a66357c736838d0e81027e36386c9082e210429986270e0218fc0e0806b013e150a420cd751a120a0455644178c4e3b9c420800b1b5635b4684841703d61aea5a4c5331afe29ce0f38d0888cf088457e846714e619e470d4a738c4e32aa3e1ce911d3201b2233c22115fa119c3ca87750ede2d2437a8595188e38dc76588d116e229ca233c46704422bf432f86790f861ddc37a8e0d11762cfc2998cab0a7e11ae2ca846b1b5532ae299853f188f36ac68482810d1d1f0e2998b49087a10ec2d985af1e1e2cca233c22115fa197c0398ee70b2a36ac23387750ede100c78786f50cf2311c468882917c21f0c2ae8e54988f32ac65a8c470c7d119e11080731dce36ac2ca8afd0cbe1e5433c846711a22dc4706ccff1c1d119e03a84670eee1bd462c846b8c7e07ac6f34467880611ac2338f0f195632d41378c4783d639d46b28e6b14192bf63858afd0eed09be684863f04de0a2a539c65f0e2a38346238a729e471b1c62c47a785c21e9a1fec68f05060ff20bec17d030a043a78ec8c11b493c6616684749e0b3c1452c4477888e3054035438d87763c4423d838d08ed3c5627585928f871f0c4e2834713e53c4635d83c910811f2e39787ca804b0b8c0124b49969235140c08e2684df18ac1374f0f8c4e354c3478f0d982e18fa785c2f310253c165f689fe9d0b11246b34e218e7238822abc8b91542230444b88bb068e07e41708556902715ec4094ab38e162aca599ce85001e2cca77ccf0f09b13bce22487709dd70dfc23e4ee998d601b26a5c70b1a953b9e299858d1c4e151276dc26119c13b5631984d51dcd22fe29c88be9cfb098473e8aad11193b0646e88291a053a9e4d88561145d39fe28080c90a0e1a3273ec261115939ee098806e993f1cd464f424385120a1c1214e63899a36e272dca1f069e278a728c7930e89391e06484ac9c870cf45d44e3f84d207320aac15302aa0c32719c2f1076d0ab615683b29c430b6c3e44bcd8b162f342c74deb84b20ec26e8c085117530be3988c2e9b63281c16d89dc9b43282c16d89e092ff0bb44bf495f8466257a6c7c3e303ca0b941854d7f9b560adc2c584cd0da235126bac0150c6636c2690c37f034a11fa68cc4cd16b931ae31a8c6a982b0bcc78e46459b5619125acc56312c92ce603e807f08bd25ee0058d6c92df0fe43a5495f87660ec409488cc8adb1cd42b648bf8c6622fa466c26100a9217646287ab11762cfc1ea8d210e81105e1a984170e29107e1ac835b1341095637e863e845b08b4144862703c60fe4266826a845b07ac473874a8443222433c822d04aa08845378e59083e28e442e83631cc521763138cf503d6078c13584cd1013233402a441f9672285a116c25514e2088450b865f045a39643138b5914de27b47218e5b082f245445d422d8442095450b8a0305c2197c5378a7114d629744b08925133a27541a3871512de22ec20c8417167e107c35787c1045a168c529441f94ba07e41a38a1705c2197c38a88b915420c7c460889712de105c20c8925133a30cc3268ea71471095633c82550442107c5098a6d14ce274403c89e91012238c3d5885d066a0d7c51283c31829217640488e30f56095420f8221142601e44f482e313a221743138a6712be33d40f581e304d6223c266853b00aa02ec093830d01520eec1f780df144a26dc161840b06ae1162404c25510ba189c20f8221142601e44f482e314b2299c3568e2b0ea61eb43a88403144a1724700835f12be33d440481eb03c60cac1948e77111e1bdc4bd485d883e38d212ac41f14b2299c3568221142638ac32f89ff0836146c46e88db17c22cfc4178c3310ba09540f48d091c4109565098a6d14ce265448e8e3513d2306434f867d0c4e2e5c3e584e7027e093c34786930f7a134c40786d7051a095242ec41f13fe296453386ad0cbe0884509851b11ba2f8461988df0982236c59f882914da26544ac891d1c5627440fc869f1aea1924326861b146a126406b80d50dc61e6c3cc82bd10ba08b41e686e509ce00e220fc41f0b4633fa682c0df006133fe623892699eb0b8c31f830f0dea18a43158ed499cb186c3234cab996a0d1c6db89ce988f14cc53f441f844219e4727841f1673168c000441f8cbe19e420f480996e620241088e7a883f3afc50686ad138227641a9871511722c5420f8b7b0b46282a48bc1dd0c7d24565bb887a919b14cc0638f2290f72a0c57a4809838a2dca3e5c3c905b60e6239fc61d0e7d1e361a9835d134516860fb85a08bf72a0c17e458784660e8a2c1c52f1b121ca452d8a01144e1ab46c8452f8eaa1d446ce86ad1dc50e96354875287470bac6e842d59de629ba15bcdab1691088611082b70c4e18fc4af82d511ce1d2c1f58055099a2c0476d42d58c4e0a2473e83a50e950ade33c82d50c560adc314888d02621bf437a822107461d146ff8b8f0e962b743c483e90bca17a47608b39122d0e8e47385ab07d21d1c3c9802f1d810b5633c82b7044218fc3c688b51d820bac2d18dff11ce0a243a383b1085a1e4a15bc2210cbe0adc37a86fd0c5218ac16a8da10cf204c45308a590a5e16ac5c783a28a5f37fc47383e90dbe1d1c7198792874727a44e887310b561d1456e87890b92)) (q (ReplayFast.packedGroup 6 0x39b628785130cad317673683b8874f04c41d38adc80a3014462e4ef593261d4a774c25d076d0e9e78a83a69dcf3b9c5bf875d0cb11e76178879c895f2b742c58035004214042574ee78cb634ec32b4ee58e061dfc5c044178a1a32742c981311d96105a6acc36f1ab13b5e28484aa976f1e2c1bb8bb69a4b296c5388a69144e28044f58d2513a6239c74882d91056198c0fc88970c921b9c5f348ad855a22b4178806c99270b646494ed18c5218ac0364ecb8c5218ac0374b8d85e62e32764c26715793ae60fc86ad17cd203637a880c81131ca4044415f8346057a74dc6271d013a665328ee513d93a4e7408e7682d305a422d445185b20cdc2284cc99416332450e4c9d8c563272156c2ad076d349652d89eb144e274c6928a0090a30bc44284d618b2635842c64d5985d610fc6ac4be397c62f22748c337067e26f25d4c3371751160e39e872917fa160a019c28919bd00c60188033065d2f9e5f3875288a311443a04e3d89a638f42c84e8f87062ec24bfc44312fd3a1656e8f21110111de34a800d1c5a11da73fc62705ca078c71f4b0183d618ea446cb01111939d613989a09cdb1b7c1364e0f8dd62c32672c84d14052b2624b8ce485270b6419b829315912a9622384768d2b1a541798131154911de0978ee100e217c423b84d51e051a5636482671c1e18cc26a86949aab1c1c175832d1aaa0cca564c72905b2104419b8ac89a1f18cc6874b218cee2c82735c72f0e6a29c2734c9c304e627c2149c2930fdd39163c287449c771c0c3c08b809c5f283c34b8a149a8f10ec6a34ca38ef2328a715c7030ef22e02703c2cd03ce34f21e6c69f079937d63a68e068aff0e4c2bf4137802204da62dc22718b509ce33182729be71b04381877f0ede18b42f587710312354c47f4cd7863a035c06a8df29553104455443cd8e5e0f322abc6650aad0a4e01582928f8f18643e3480980422022633cc671d9504de66b813698b7316c6fa4d9f8e16367a39cc6250e710b2603f82c881270bdc0494a959c7a2a5270fc0531de9386e1768e2e8d73186435c4e0f8d923ba207ec5ed01f91f0e32187c29c1b1c3476b4ded85b63a4a5cbc72f172d18f62f6863c9bd30d9c6f64d938a66364a6bdc7091af531861c98c60992f115c64b45b78c5616da53cc2f714f12a1e3868a868fdb0b9c3f648fb8e0e23ea6c1c0751b0537963a68e2a9a7b0dfc69e4d7f80fa01fc230428f8d620a3c3244d758d5e2a3a6b6c08f1d651d9e3b38e6c9abf293468aca330abe26d267ac55f1345206617d8e211031334e3bc871c849b08a40f4824d04920b2c10e4cc993ee2fb44e44cb39c2e2932652c1e91d712efe2958bbe8453078c1144b21994a2c82655c49713e5329637a8b2c992f2bdc1a089a2990f1a943724c479d42305e60b869298130d945d84bfb870a2ec25e6c7030efe1c725ddc37d0e452aa6170833715512ed63c58cc896670b841a08bba95ef0cdc19d89a895931f3c13c4aa984f220a45da45d38ba609e254ec7071a291366009853b09b2164a539c2c3155123ae75f8a6a85630ac410e48e794d21ab4538488f80e63a6a420c06b00de01b45994809806a01bc72347c38d521a9c53247398c6e33d2248c1e319a5119e2338a0e813f19d404f448f837a00ca235c07300a216a42628bcc82670a14144847a825b0ce44f4409f813e299c0968a610266387a116c0d3068a0c7a099c679025a04cc1c688088267027c4e8822d04422b24512812d14262984533865f08d612440998ee6845b027c5338221159228940968a1314c21ce452c86190a4a1bdc37f853b045a2fec2478c9713d1123e16d8bcb0f561bca235ca5913fe3c1455a8272845b1bec29c809f0a76223c2db88e70dfe0884564812d071a08b42868e3b0b1d08b61c685b711ce1b4c63781e30e96302457b848e825b027c5098a6714b20884313812d15923c8c31f8a25045a27a41de846b13a222d44598aad0d1e1a4c4ff86c9099a1c2c6b384a3089637943b987010ef614ec73f888f190e06f4070833288d7189c31f8a7303ba239c6ba888f04d614ec266846a825b14cc04f82211082304c54e858d0b1613343e186c91ace04b409188ea8f870884420858b099a163454e8c13013e189c3e148419082027c1108b490cf2284c53686c70d92359c21e89d10b2a36ac68481cf05120a140f589e909360cd41a88475033226da5a4c627188d23ae447805503c23422420c221013e29b447586c70d92359c3138b4910823ab43858de50e0123ae33c809f14da189c1108ead1e4623aa5fdca25080610143bb870b13fd1f0e74787c31acd24c621d843d1acd23ae3858afd1bd23a143bb45b783c218fa26cc50d09b116d63a5863f05120fea169ca4b032626ca137c1e91c8904ce47385b70b6a2b243858491099e1dbc59982d30e8604cc1378e6911d520262d88ee68ed328bc3538a32889b01cc22644cf8e1611243bb44918e16112c3bb413380e6004c26781330b2511ae3a5858d0512053c02a409f9a7216c404f446797f63b4220bc5110a1a1244037438d80e601c436941c18f06239207ec7831965027e2d18467013e0e3436982b300e2350c33c865f1dce16bc06481c109b218a42448e090a6611ac4688b711c1a1c5449883350a8612b407e8328871b119c039850d038314cc2c98e270a85027e70482210c4e) (q (ReplayFast.packedGroup 6 0x22c4699801712f6372469882c310131ccc2eb86ad115113ce4048a8700de01ac03686390cea13ca404c5c3101135862dd853e986316e46184d5b81ea15025a1cb430e29355e319863e911b3b544464d3f9302008c4ce4d358e5a34d269ec5cf0b9634d6501802313e934a64d28cff8abe27ca66cc04f0b8d3326518855f13650b4e1698a20998b28744fb89af1666282a630ca2d146e16645154c538a1617d261aca2b0abe26b260bc3b7076206045534c159a52318474a4c0793ea104450d4bd98dbe355c1d94b8d977a104478788dc96ff278450e89f708222ea25a4c7310e6628fa592c2f11dd12c5e66c8ade95fb280c52e81f90bcd2b9e0f580549577073c1804a9789da2a1e37d853e8ae329345248a3b0ae2301c52945d387a6174a393c727018a1d0c2a3475d8c5a19c469f45f5830e12722f9c625170a2a1c21b875c81bb03741bf803b09430314086449d8be6008c2fa4295833e3142126c49d09590886011822081bb19e406e837f00760a54070824c852b00ec14a84a11a6a089a250c29501ba0dfc01d82cb1a7a092c0ed820b152d03761bf803b0ce62aec06e822709420a5206ec67306fe00ec6b880dd00d6127c2584abb841a0b2c1254aa580ea01c4165824b16fe11d254bc21d00ea01c425180e9802603a254ac35505be314a549c675187529e6063837d1b4e044253ac33f03f22b9c5f549978dfe14fa4c5c3d308221f8413c898b11a925be1a684111a06242e414827884d7189c31f81eb03c609ac275805482cb059c0b2831c920f398458b8d9091ff0d044db48ab8e122aea451c6c9099d1a6634c869b0f71224638584430ee52206007800b001a2202439c9c306ba26a2420c64711223982409c1991dd51f364178e4a8da304bc6b04695999229222f8c1f9046100c6385844b1bbe002c01845ef850209b2295c2e30a5515ee3848a87041e15e46ec8a968af3083c650452b81c23cca284ca0b13ee101450e45018786265a26cc70b1de512be29586f106862a4c66b44ab84da17f223bc03b048d0846385844904220bb419940238b46136429980231e4e249a0d4ca37137227ac50083551ded008e2578d390956008c47f85af0352027c4bb41a9804606a423b8aa5114512ae01188ff0b5e01d434a80c9013e140400984aa8a03008c03a80710d2a1b246ad8e9c87170e2c12244ab894612aa257c023095e34e42bc8627169234243648c16898b29e453a89e8895f17c42f7802309b21a5423b8bd91cf6397a011c5a30045041628f85090c1a041425643898b6225ba011c0231a7216bc1c482f5013e18e431585b30a6618a442087cd0b2612bc28084aa895f14242448d60882f0e340c08776874f0dfc61a4389804613641d38e6705ea15ec1c484171c690e261728dab0b5e0f8c1c48907102635ec451441780460e9c2bd841705ea399c17285330b1616346a2812f095e014c1f1890710263be2257c12f0da213142488f211d0a22ac0368873002e12bc30c86a70cf2233c4bd4907888a37aa2bdc5b1171d0e9e01184d91a7216c420b83a71c69105e17a84d90a661c2c57e82eb08861c0420b86d3182a3b421d3c02305ea34e46d585330a860e9c40981310172164c2808509095612b433c803c874f14cc2a180ab004634e42bd85af074e32d46fc833d05b2241c31586291011241e31c863f0cbe073c59287149147003c404481380ea14cc7658a950c72078412e82f11c4915ee17a85b11b5614cc5318a6914b6186435384a913a6233c500870b05d6110c2708701182a18a445144a983ce242a1c4c447025e1b7a12cc9eb09ee2802011c4d9004634e42d88e348047136467f84d9124e008c26c8d390b6215e42d785950a660bd42a180b904b23b4431c865f0cf20e2438a892306a631ea1c4ce371176230459f88971bce298c52d8f1f1e16124c2708cc500d909662f885ef1cf6003440440239a7215ec2d78dab004610cc77f881305020952011cd390b6236ac2f885ef0a660e24483844504b22e3401143899a720e242218ed6871334e42d885f10bde241c2998543017215e42f884d9088a3b4477e8639198a19e4254838902a53c2e51b8a5b1402274c50a86190aad3bf62bd8dab1dfa3c2a78dc74b07d23c6a79ac1eb1a1106a636384d314fa06a254fc5b1153d3cce1b1832c9527103c5494f31946e3cbe2b089b889c31c2c2704f2d869e3caa6bdc2f1001a098c71683b091ff1b04384876f1b7e18b426c85b118b235ec3ca843d11fd35ee38486cd1af61dbc21d87949e171114785806c9e570f4c0b74f25841a328226cc2f509b106460c8845a904b1894231415382a633e226cc4d9104a1dfc3818bb10cea2a1469b8f249e532f541994ed785d6204a73dc5ef0be2003a71dc3d308a1136626c88250efe14cc33a86391e4a17bc76581310b26140476b41a98a6617bc36384d318b2164c3198e7a82a706a40a981570a811366794809f104a1dfc71d87030a6614fc79286390b5e150c039844d0c4e3b2c71384d90eed3ca6412877f0bde19d47924f278172150a481c90314393c96299853f0c7216bc34380c90955363e1bd8d8e920f002c0068906917b10ec45e4cb98d8a32e269fc20f06de34fc5ff4d5b8a7213546ad4f2386fa1bb278ac4ed01913c3e4148ba89e0b01c403582f318b92ff63948bfd0ea13c0e51384111401) (ReplayFast.packedGroup 6 0xf1e0e783c697132e2417c4c4f84f20f4c6274dd783123b9a3c7c0c50f1d36f62af8a3095ef2bdc4d289d7069a27c26dbc9db082227b269ec9f71a7a27ca48dc91b1d0d336e3828cda9b6b0dbc62a43fb82b20a2418483fa99ef33dc011872b1c7216c478d4d8f94421cc45144cf79b1e318a392c3850e49318e6318cf714c5369e3bc86d29b1f38ac39b4d7b876e0ab413646d39b6a1d12050c2eb088622443b88513071a1b4c6cf82af0bfa0ee41f580a102691cde5a48a650e6e291a6a4c9db05b235226b8c697147d359e1348ac49a93270c4458a2080cf190c4ed89bd13da34bc208806693170b641a5898a9a830e0462a4d31896e311a67bc7371489325e36386c900152bde64b8af713b512fe2e68c2e897712fc25d48ab8c5a2f5c455818918d2127264ac00b01c210dc64a40319c5200c263dca390a4e291a58bcc15140e28b44d589dd143227cc58b8bbc95ff286c2058a08815302a403549678ee206243b748b7887a11ea0e5c15118460ecc0e5826c8fef22dc507873b147d1c66381878112cd053617283e715fe0edc04e814d0319147621e800a81bf037c63d42a597e21dc206fc9bd06aa26846458c89066a0694152878319ee275403c89c104fe0f7406f83df8dee1eba06fc9bd19160cd46448355054a1e244e989cf0f06275403c89c119ee268417581a504fe0f7411983df16be1fdc19580df0e3204d46db851d05d6343c746451d9cee14742f2860c8e330ee40e282ab042e3174316871884ff0bac23a8d3104fe0ec2698c2eb059e0a8c1d842a5934206944de8cf708fa11e467b8287059e0aa41528d3113aa34ce38587709a6333dc4e7807913820bac1f0832b13a620346db4cf7887210b44ea8079138133ae38588e501fa33aa0dbc61d10b606dc3254cef8c5a33da675c5eb001532464ee8c910b9e008c4f64cd191662722649c8e10add316e31581ec956b2ad456142e985ce0ba40354c4b96360fdc609c5c1169d2cbe1618a7484d72cbc3a2874702ba09aa05dc0bb00d52f7e2f58bde98231de4600cc9b0ee20e345f8c513093911fe7608752854f11e423f82a7059d2f7e2f6800a915b22b415681cb05e70bcc0354bc7830e002a5c0c36d1bad123e00a8011091e2b96329863a9307260c5cf41a180e6068256ec2e5076d2b1637d8a878d1e1434349497b99262ef24b9c189001525be1b38b86925b10fc562492987062c8a0a9c67b125223ec6668787125a1c8c37b896f0076054c03988bd0a7d25be33d89290fb924b633d8929070a1f764dd87dd14a524a63c28ccc83030edc1d8818108a922f678a84b4915f0e1462a48a98d5a306a441c447088a002a05ec0bd00d522066098add00d521d61348e329043186c67547cd8a6e14d403586fb122d1ec63d889b48f5f365429f417b82f6183238ccdbd0d1a2f7c263800a886310c4005453b8a7614e403546bb990a1d42091c1230b21196e5368bfd14dd181e23c847d18963ada23bc78311790e2e23b838a8ba709fc16745a19452008c50d44fb909e232a14fc751053e1d5225cc6790c7112ce00585eb1a9112865018c1b13e50c1e33a810915262e0402484b50c0e14fc2a386fb060d12364e6836f13f5113636d84608813112c005439f969e1a3c34885bf0c66135a18ac44d0ee2144c3b941a180ea1152037c75900de1d52036c06d07ce14dc05f8bf103d62b642a0406d80da2e3a037c7330d5a2902036cb2f0ef21e1c3c2806f05ca0f9c2d88c1115b217146c785c30502097401e830b062201ac1b287190a7a01b43808073091a391a037c3e706fa3342036c2e5026a0ab422a8c0080d701bc036806b0015063617283e7096633ba0bbcb910d7a13ec32641198c4e24a2068c1151d65033645c8aa103f20d1c46088970cca1924377831f063605c430d864d0d061ea406980d50dc61e643d785a0815b1c2433686250cb502661a7827880cf07e43a98be711ba1bbc03340358e7604640c684090bb203443e6817680430b6c293811b019a02b41cf80991041005e16c896e801f104419b82d90ba5003674d80548017005c006800f001600d401081a1062a1c6c2584315862a2e0400b43159526005a0d0c01702132a4c5d8401789421bfc37b800d0016003c00b8d671152008411388af125a158443a8533089e042418a8dc90bae12e4399875111ba2dc438a833518b6043406286ba8213030c0d08108862b359c006800b001e128449688af0ac221d401080350a661bfc37b88a9044e04d42568b511a82220418a81089103003c006800b0156031435d8c5b178e05bc79583bb1e2234c421983b289e7148425644a19ace1284006800b001e005c45480350042089c457892d0ac221d453f86bb09e61c5444181a5117623044bd810f02122ddc44b8369015625cc16c84b105fa073c3358d091a6609cc44044f39a62359c006800f001624b425088a909e521c62dd854089e71c5445d8b3f001e003400584f30a7e168c6a0859515ca113a425c5bb0e951286006800f001600841138335109634c41a7835b0d76128443a484b801a003c005884b10e2220e007800d0016008411388af125a1584441887490970cd4006800f00160084113835d10ea212c08748a98016003400780350cbe008425844f3806a01ac037806d004213cc2d185bb089e12c425688af0cbe19ac33c8515169e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc6de87030e46266c1c2837108cd1b7657086a714f218dc772894f0046235438186750d4a33dc38c88e7177631dc36e83d3161a26cc468881d0e460dc46ef89fa977729e457086370d4e1c0c33a8d7b177626ca6bdca7915c218dc3538d7a9b7b2b8435389b314f22b8431b8d7b9dca36f44a74b279b2e2b8246ac94f16ca16643538a3c91a72c3434b8b648dbb27945108b0d069a234c46a857d0f561a941e981931baa118420186dd0eee17243004ae194f229ac7728d5e94f30bd435448e7944628843538a1e8f1f286c2cc8a2686fb0df453c878e8c6f1f0c52e44d994b629a43538a62886b239c52d4387870e0ab42c685910a16002a1c3c12f15c1090e21a800b1e32082c12142cf8ce62c9a154c43906d206943fb8479050e0b3c15484d885773a2c51282bb0dea3a2c51286290c561bec2a180b915ee027429f85951276276c31386fd039e18dc391838703ce2b645138401093635ec0244e8b943218ac31486fb0a8602e42b089a88b43172c2e785a09adb02cc0018d6c8a0717542ec87a4819319d425a84b10a06032267dc70519f5394639986b30bb61db271cc55f13510fde314863e84ab2b641fb82549aaf18ac6ab425595b207ac71c8255062138e656c81eb1c7139161728b8f15b207ac1888e398c7e16dc6ab4d2d80a634b2717c73300cf278c4de874d13ce198c0334e159b1a2e32033c9db13c6275c74880669a4b399c6924de58a6e0bcc1dc8011013a029c2a04ddd8b3e1ee26bac6b11ae934063b8876f088a2f7a5c2c671170932c603c89da980b301460d4415998e150a0b4c41502d11c4e1b1871298b734043a04c418b3e31025e6cd95044910d621a843700152e465ef877496c32d840bf801096c33af40bf8012956f1bd46584a97833a22da35ecb910d7a2ada4d3c66d044105ce19e82d902e50266208809892c7177420a8754830b0614071482b92c601aa024c2f500911d76177875c8d0f177c5b0426f8cc62b0c3778bea80930124137884d08ff19d401e8283896a12c428186870c71032606486390c82014c62d4049850611fc084867500921dfe25a84b10a06032454b863888ff0c1c141ca0d04de270450889ef13b20a0c50b8451140a333c73587871c5d1146356866310550a0e13789c113de276419c8d650046282466787790f021dfc50a839f140a282c758845084df281c47d810906f635941c289a70702281450689ef0cee28442af8a0b05062f3450b8c150d5a11fa114cb2d04de08a46abc62900d52d5633b863a90570d2c16c841103f22b0c5f3882b0dce2d523fbc1a506d211f2141c39f050616ae76587f6873f28544ad802312690a0e2d58a170ef6008c6ee85c10b7e189c3a3839f05060a2436386931aae135a6eece150b5732142d58e451bca284a609c70b1d810e7e0118935142a1d1c0118c1305060e7c34786f51bb938565a78a169bcb1cd43a68e39190a379429985b11c2a282c458874b0c4e18fc1fd88709c2b32146f2874d1c7216c42fc87111d16133470a8e509dcf083c38682ef06653b5e5658ed183c604d235fc6bf1da1307620a8c1c9da71ad4768c4130ea517ce33685f31a153b2e0118e389d831dec2258d4b17be1dca75cc5410a6e02e2624c77918912c5e09a870092170cdc48545298e9a2c5a257c529095d160e3a685829c8f115c72340a180460282297c74d0a5d1cfe377873e911b008c4464e7d804639f275bc1350f5d105e0c184169d57008c76c4e3382563c12173c2e71c65194632882f2925b0bac4964a998d822f7229bc5350a7d0bbe54c80be826b14d417740bf85da04d2035c0bf00d50496092806a825704ac03540b5816a01aa05cc0b900d502de05b806a826304c403540a7814e01aa177c53700d5027604e806a826b0bbc03540a5814a01aa045c08b00d5004e00981348023004409a40e38022038a74eca890e2a19944e74e9580ea01c424e88a299d71e0c6a58cea9d1b030c2de8546951700ec5454d5f9736357a743c2f317453a1633b89769cf72e6c4da4e6f938e3ae451e4e6b8cea25da733cf0314e136de6db89d69cbf28bc33189c48a3b005425144b38f021c0c6a3876f0ee61b1c28e40e582423b82051c0a301c9112e6a5844b0965391e36c8a328aff10142bf494b929626a44e1834513e138de5348a4d142226d45118eab0afe290236cc9f3146e28bc50389c50db22862719c1e3039924e649c895700d532e62eb89f30822286238bccb90e2d260e73b8982824f049c03544f589ea19324adce6b12b628526e2cee11b8a29f2179c2f105e52aee1dd8aba9c0b0694306471780161b0c38b418d82b62b642d880bf050206326f9c5f90b9637cc70241c98dea1bf419781c9166913be2e184ee9c4b2e6c2ae8a669b1329a43968d891be7008c5204deb818a39ba5a0cb4111b9379e7408daa97372e6c653c38302112e6e5cd8bab870a04225cdca23109a27f45cd8bab004629043968703139e0cfc33a8d17179a279c52683d305b211462cc84511bb22e225d5c9cf05ea295c42689fd03f2288c19f8b9b1322255448c8a6b1b3a19d44858bab13cd242e4858ca697cb2f945614b9b94d22e6c5dc89e692f71ccc4bd4b9b94460bd452b8a930cea2fec42688891c562e6c4e789fd1b3a29ac70281f91da601ba455cdf311551bb61b886ec9bbf11445fb8dd98156) (ReplayFast.packedGroup 6 0x25e00f8b3f0e5e0f243a084e70d3e1a5c22e882f05b61e843de811f0fca1fd4407885b03aa074404b81b102d9181e59f872f07921d04273869f0d2e11744178b7705b62f4c17f8355003a051c3ab457b967e1cbc1e487410b3e139c22e882f05b61e3c34c424f8792093c5bb857b0fc20b6c31e42978156181a0e8c72f07920b6c1cd8ded052e07423f0c2f7069e322c511869714421f7e31384b88af71f7c39e80310af638d23efc031049e289459f872f07921d040118a430b3e139c22e891d14ce1a7c3de880f0f421f5c34b882f16ee0b6c487834d1ada0bfc3ef8699823e216a1ffc7831a8e1a62127c031044a299c0688783105e1cf41c987e10d2e298467589ff067626dc1ff89310d8e093a1ffc3350f060bdc0d2847d08f20a1c1ff815d10862f7c30748439a960b2c4ff833913a11fde3c187090d821f2a3f0c3c905b62ddc31e45d185f602ac2e846998f061f2c07e834b8d8e002a112cb7707920b6c3978b3f01a20d2c112863d85f602ac57a8607839e1742112c78305ee0cd41a9835501be1d041128bdf08760b2c23e81a51366352c74f42258b2a1e0c47282251d3d0d2e06887830e7a0bdc1c9869706960cd41a9833d06aa273c4fe89b5087206943fb860708f237a4166863d07fe2f7c0058b9102ba141c308434b8d2e24644aa802314822ddc57a845d167e1cbc1e487410b3e1a64273845d105e1cbc1e482db06961e3c42d434b8e5e188434d834a8fbf03442fc802300621f7c59f872f07921d04273845d105e2ddc16d834f155e2c0c5cc827b0b4a1ee429389410f1d1f7e63c8a428fab256448e8a908f971dc43b7843b17bd093e201843b0f962f7c1278ce10edd1c1e37a87728cff02ac383434b905e33b433f834a8f1f15ac29681b11bd9034659f83c907261e3c5888a4d07922cfc397874101a2008c34b8b650af7189c48a40d187920e4c59f878f162224344a4872f0e82167c011803118fe1cf4273845d105e0b6c17b8353067a0d5406f89f7135e15ec5248a4d18c2208434b869f0a4e1ef442d880f0c3a03423c7c73d00462cfc39783c90e8200c463f8a3b0aba3182383c5250a810e76348868d049e1bd45f98398869704541ce411f84f636ec07c403180ba2cfc0a980231dca00c45268cd5148100c608f8b3f0e5e0f2402e81530e82165477280230a6e1c1c41782db0d2e2d943138bc51d2a00c419a8914806304d431380bf009a2b14018832b037a18fa026c24f038a01341cc411f96ee2cfc39783c905b6047c1a58723066a1d0457a8ccb05f50d2e1a5805d16ee2cfc39783c90e7a0b6c33b866902a6377c3a08ee50faa0bec6ae878f14391f5639787410b2a32b23abc7bd0f42203c3eb8d6c89f31bec2a1434b96ee0f2416d805d02a62ae419a82fb01562cfc39784f90e81047e02e870302a5017608f805d04eb1e2c667405d80ba2ddc59f872f07920bdc51187410d2e165451085370c4e09d419a80790cee309c47d863b0dee2bdc0ee899a84eb0bdc57a81cf0c7619dc658411f8e7a1d341bb405d967e1f84417840b172e04fc27387cb05b609d422e8b7707920d2c00e808f0f7a1ee43da87f5101e1f543ef805d17a60d34059405d836207543f0813f08160bdc1c9821f1d7e1a5c5e581d11086017435a8b15023e15a43ab434b85f60bfc1a5801f036235aa22ecb77167e1cbc1e482db00fa01fc69c899510f625e4720840b08ba26444218697162a263458f862701560bec17f834b039e2d544b44e41933a34fc7728cd513092c7e4be8551168a261426f898090f72c7c0558d39132a2cfc4c88e4112e2264469c899516ee2cfc39783c90e821a5c2ca898d0c4e21ec19c833b12d225945fd86f70a812c7e69c899516ee2cfc1e482db05f60bfc19a81cf132239044b8833912d219dc58f8c269c831cbc1e4839301ee261458887410d2e26042ca898d0a66189c76a8bc49c2302ac17f8e0d839e190269ccb3f0e5e0f2470687410b2a34e44c04e0d9c1a149c4be4e0d8e5e0b6c42d8617122a0d4c25c89689bcf167c5a14ddf8046054c1104dbd804636f401181529baf054c4ea835314dd374e73b8cc09b7b169c6604abf825e2afa6bdc2e31c2133ce5ae81ec92bf10bc75084cd12bd19ae335822099cb3b5c12a8cf2824714ec0ae8159024613540544cb98e1a3834766832c98f7271c4ef80931411312605c8542980b005431a894e97cb0a240ac8054978b02fc7414bbb8a7604c42c88e63070d2ca63a887531972301a593c52109692b86179870094eb379c446499b81721502473c7071c820bac4ab813504d2253c56288e682a719d44bb8152929f1a3c349850d09ad239e028843e91ab31bc36b47dd980a1b9221fc3b1088210fc00546dd80ea01c42fb46378e9a0c4c4f189dd13be36dc4de8be516890fce5c488d1039e0fcc3e743c79cbe38721bbca93199e0ddc747879082a7054c27e8e5882a7299453581531ba50dde66781090f220ddc1c0837d807a03220a9c2f50fba0df40a989d486fb29744448c7b043e2994233837d165218da1beca6b0cc61864514837d05862a4c5d88ce5020e0f1c53a437d843e0df40644637940629945358cf713aa3a64738806d0091143e3828bc51bae3122233c2f508cd02de05b80a889b3143c5e2446794f22b8431b84671c561362233cb270dba2b84353867514f2)) (q (ReplayFast.packedGroup 6 0x2aac0ed813481f3031455581e516f1037603d896901ba25e41ad8343069e25944b8896d05c625f40af8aab03b6079407c40dd92fa0cd403d89690ac2259406e803b034a30a44b68111067a030c4b880e103ae14d429f8d950486147c12641d78136081c0eb80551862148427984b50ce631920ebc2cd03b101ee1e4899500f6097c1a9834706b20d744b6897112f225944be855d02be26141278712839b0bac6d6407b80f6015c02c804100b600fc02182f519e20f244ca8665043e264435685ff114e2dc474e41a38ac225f203dc991133a015c02c804100b600fc02182f519e20f244ca866500fe020412d899900f625b41a981cd02161a5c54481ef03f225d44c688c10c4e25c422182eb09821c2c37283330d4a1a3c3468ab304ce142c5e3407b8792265412d8999133a0bdc0d18979033e0f244ca821f0f0601ec1a3835d12e20aa44b2407b8792265402b80590082016c01f804305ea33c4332807f00f61a5c544898d118233ac3d482fe83470f244ca825b1332015c02c804100b600fc02182f519e2199403f807b00fa0d6454481a3118223143d487ab046235fc22f81f303f20f0c0eb842b106e1fc212dc99d04b6312c4b6825b0e7a1174458897884b7267402b80590082016c01f804305ea33c41e489950cca01fc040825b12f21df457c896d06a62a2446084c10f521b9413d86a512e210e4699425b8792265439e805700b2010402d803f00860bd4678866500fe01ec1ac845d091e08c412d82e6891f0f244ca835900ae0164020805b007e010c17a8cf1043e11ae3d488c11d39096e4b683c9132a0d6439e805700b2010402d803f00860bd4678866500fe01ec040823111d207cc0e781d70fe62274235825b1092130458e446b930a0b8c1e4899506160d8c5ac445d879226541ac805700b2010402d803f00860bd4678866500fe01f40408da51182231426087a90f561b9413d8d7f08be1a9c1de86a3085620fc45043c98792266422e8e2b1339117622e898500ae0164020805b007e010c17a8cf1079226644c886630d5a17fc4528b15111239ac4c08cf70b9a3bc222ec97d1dca26741e489990f0a0bd45d6898100ae0164020805b007e010c67889910d5a198c03f80810fb90f264c886971cd6263217fc23105cf07e44b842c587a635fa13dc05700b2010402d803f00860bd4678807f00f60ce42f842659696267212fc353068e25b4171897084b70eec1f88d7f12f1093e3a485b90a8d077e0ef8964844326140efc55f12f9073603f807b06a615520d1c715161e23a20cfcd4d1309057e2b080c512c902f63a9875102ea02f40938a8f1302306c4be4127928a306c4a040bd8bbe176c51540bb99ba0b12018c15314de399401886350df636f476a899a806302ec48b8d091b7a00c405d8ed502a629bc62384cd03ce015409380bd147215844dd837f18a1049e0a98a6f0346067c7188a52817736f40188a1702a629bc4ea8a6b1982199c08589ed02be088405d8627024d02ee313815314de00c450b89d514d6199c08589ed02be36f4660888f039a3aac26687490dae0abc69d82211daa0b9c12780ba839b3b5417484d31d6a17942c786fb08d6389c6238e5282bf36f476a815314de00c450b89d514d6199c08589ed05d233043168c5702be1b14005825b04be260c13281df039a1954380425f82a629bc333810b13da14ec24782e684b7057c362862d00623c320afcc570c5a054c5378031142e27545358667021627b46608dbd1daa1a3434784cd0e92057c13d86f704be09946e4825b0175099674b85e90b19097e12f898304c909ee316868f18ae3b5417487010a7609940e2865d094a2c1a0afc15314de00c450b89d514d6199c08589ed0c5a36f466081278d1a13343a4868f1daa18ec12781bf0177015405d812702bd093e3138b008217001c1a9810a83a301ac2a0416d82a6330209fc63309aa3a4c76a4031827e18cc31a813102da00c46c98dab046639f20b6c6330c6a04c437e868b099a08cc1db413f827e257c0b684cd09a608cc55f800a82db2d7453a413f85e60bc426a8a7481f7189c3358638809b1bdc5ba403196ba2232003c24f012e29ac04b8955012603ec0038097149a29040188393049e0bdc47583c916ee0b6c4d38e1109bd001e04b809312aa03ec59f872f07921d04273804d04f604fc00f845d05b6310c3dc811f10b61fcc13d81d50006001c7128530827f025c0188a6712aa26d404980fb167e1cbc1e4874109ce013413d801f08ba2ddc16d8355187e158c2d240fb809a2cfc13d872f07921d04273801f08ba15ec6ee40f9826a2de2026c09707922ddc5e9803114ce0cf44fe82db05fe2cfc397824f0e8216541c982f711d602ac19a882f0a821bec37b86ff026a07740268dfc812f11744178b77167e1cbc1e482db0e821a5c34f84e7012e167c07c8bd305fe00743d087bd0fae203c07d8d6c81f3025c4178b3f0792093c34b872f0d3e1d04273845d0b3e007c3de880f03a215ac3fa81cf16ee0b6c42d80f9043e024c6eb85d0812f2cfc39783c9049e1d04273869f08ba2ddc17b813f0c0e007c04b821f06a600045cc85f90b49025e09f8607167e1cbc1e487410d3e1a5c4178096827f0e4c17b8b3f0062093c39783c90e8216545bb82db1486395c4d38e111a89025e04b813f1bda07440d88d111015) (ReplayFast.packedGroup 6 0xcbc0c2832a84533aa450942219c520caa103c6730c5a1c5a02dc05b073d077e3328a5683b70a8c2e941d9818a150c3f68134834f32bc4e24127818a151a086c7291a6900b601680d18dfe29fa016c375018a0c3c7688542804f009c17a894c80571e0c1544027804e2502014c68f04d20ff2013c029005a03444a285270056049c4b0810d034e3b94381855b1292219459f80270ef21e044ae8955127a1cb42cc8663161a24bc5b48932804f043409389610e06009c38e410d821a25620afc64103ce2b62093c02d01a2251429380290bae156c43388dd03b6049a015c0d1128a149c0158029005a04344ac815f12ba069c2ad886510d2216444b864b0c9a185c30c86a512a207644b081db8d5a25520ecc72d1dca252434685991b95069e2eb85cb02a63b944a4415f821a256406889450a4e009c014802d12aa07640d3895102be2fe20ecc95501a225142938029005a1e143bc896119062d0445441a7804e25da0afc8990fce1c742ad87030bae2582086c5611256009c074c07b00fa18e2068c0d112b2168c2ae894881a314cc789802312c225242e780d110d2219c44b88dd12aa00ac01686ad1a56193a068c02312c225242e78027005200b42ad86e90de2157c4958a9d126e329c4b0802b005224f45de84110645009e013867512b1009e2b0892b0cf2009c06840dd818a0b1c07c803b06f2066c17482e301d20432068c561125618fc03fc6fb00fb18ac3148c48804f197c0e780271266078c0628058804f24bc015802706a611ac117407b8df618e2026c6f71b2a01342a0861500aa030c0d3405b926a1cec522405799222782021c26904c204ac09084cb00a901060cc8d73074d005e45786710c5a1b040218ee500b6015c02d8ee50046005c51d855f1455005e02d8ee50d8218b45c2801719fe27da00bc05b0e3e3b94481805b1dca19c4360862d0e0a19640f782090682010451680d319b62c5c4f080170bce012406888268083016c77286710d8218b40218023008216642af8193068219c438286590412195c66d8b1713ba127c1e98c5b05e61014024405b9dca19c4360871f0c5a2e1438286590412010c0118041135226bc4d689a5137216643e289a31c7602ac02cc1350a85010602089ad0e5a26e2020c04100af28dc2af8a5080871c1432b84d90a1d01063968c350bc5005e31687050ce20bcc00b81530d82195c2448a98802f28b46a08a1d002e28742b68313177a23744148041115e3aba020ccdb16fd005e01f862d0e9a24344a485c9190633ec457864505ca0bac4d78a9f13c227dc00b8a50807f00fc4c085a30442076a01fc1db12fa076403d8969007e165412d403f932203744ca8ee5133a01fc4cc872d12fa015c02c804100b600fc021807d19e201ec4b488a903be057c46d837b12f22cfc586896c83b7076c4b241df81ba04244ca41db81ba265403d8bab12d101fe03f8889130101fe4be80dd132a076c4b2807f133a3b940ec407f83b6259406e8995132225f403d89690e66175c03f865f11f625c461d8d8516d2034c4bc8b8d12d9076e06e8995132201ec4b4838503b6267403f865f15261c8a0edc0dd132a01ec4b480818e061de43dd407f92fa015c02c804100b600fc021807d19e201fc040880883b3157c4c2415f81ba265403d8c3912d101f603d896901ba265462a815f00f625a406e899500fe01f419a837b070a0e041b7896d12ca25e44b8841105b2117c42388291a0625f20afc07b12d203744ca899d1dca26140af89990ef21c940ef415f82be25e44ce80dd132a3b944c28d3f0e5a16640ec80dd132a01ec4b4833506f625b455882c483b303744ca807b18aa25a20afc99d01ba265403d871f12d1037611481db040e25e406e807b12d201fc04089910cc2090c0af89991512230446284c10f561b9416286a703b225b20afc66102be25c406e807f010209345448405082223044ba899d09821dec37286a51a01096e3e6853e8487090c12d899884bf355c2a2425b932219844bc815f12e2037403f8081049a2a242018405118223144ba84c10f561b946bf86a50d4e0eec4c6824f972609846e14243932219844bc815f12e20374388807f01021cf43ca824d1512100c20888c1133a1304643877083b7081c06e807f00fa02040ed89751322198454488c1118613042be86e50d4a1ab44ce8d3f08661dc43bb877d0f0617244cc89850b3218020edc1db1332264406e807b12d201fc0408661151222ec4608007098225b437286a703b1076e12181db0776093c1fa42438efa2644121899c849f2b8c4c8815f12e20b8406e8661151222ec460882f098217fc35286ad0d4e267469f898d0e760e720edc26502be25c406e87350836076a126c15f12e20374126424381ba01fc0408242849b39845b68b3884871ab43308b131511081e03d819f12d107ce6dc8b1a833f19e461d4125824a01520afc19f03e625e40af896d01ba081c46287ab1afe0b141dd884b1331081e103822985ea2622103c1f312f2057c4b68da51321056e0d283670cf230a401d8c511c0e0384593805502b2056c552800b0a3e31f470241f392fa01ec4b48d4d0ac226144b287cd0cf2381c3d741db963226420d1c6790451057e0af81a312c9057e171807b12d225f42ae898501f3057c07c41d991ae263206ec0dd033d075e17785f282bf))) (q (q (ReplayFast.packedGroup 6 0x36e409b8b24886f320c2b8429586fe0a520e4c0370aba27240e4825a845f19e425a41c98e22249c33c803b049622f20d3c711124e05f60628ed70a8500de388892701ea00dc0be8a7f124505f64f982d9067a03d42a180ab00fa18e433c89c51466236445d8b770bf500de519817d138a072450c83590e22249c07a822f1246236445d8b77006e150c49d853f0156069c4448ad90b6e02e400986290c7e073c45a8289155e0bf450382d7076d08be31181d883931c444938369006e28cc0be89c501ea0bd429f81d90a8624ec49180ab06a6236445d8b77034e222456c85b701720724009863f005e073c6d882fc834f28dc34b8a3101f6189c34c863f038607b201bca3302fa069c4e28711124e038439f8369033210dc087847306522adc01b892303de0d4c46c88c10f522a0c117473f82fa069c51989c50e2203d44938a1906b20bd429f8a2f0a86165405580c51246369445d8b3f16ee1cfc51b8e0f1e551cfe06280ab138a0d6456c85b7017218a431f81cf155e0bf450382d708821c720bec6790e7e1c4407a892702fa13b239fc711124e030c39f81571ab513b601d836d0496002c105824900aa12d4276853e82fb1c44493803b06da05f40708ee705050a160708a8a849700ec69b424984920a14125473f86da3142393c80d172100a631a80288a330f441cf44e3884214621abcccf06ae286c3c587870f020dda1abca9306ae054c77284e313be19d468b8727007a1dfa393ca9309c62da44ef44e389c615ee7358cf689c7333c1ab81530ef229141e9855113ea15ec468881d17ee073c19b84e31a3d15ee667835702a61de45228a411dca39ac4694551904a145e549867517622a14141435794822a4c1ab8b5b0aa10d5e22b851706ae291454989090d4a119c3568627147a19a47918659153a277c0f789f5180e15522a8c4570a2e1d341ab85511b1a1c9c426857a8e4f0d5c2a889c70a2e29143a68d8d08ae19a47918a9d13be27d46038ef48e3f19d4141435788ae1d3428b8d8d0aa2271c4d6835714820bd42bd8a450d2e28fc313871f05ee239c63d471f952630244ef457b947a1ab44e3866313ea301c0fc8e6f0af61d4a38ec8b51add1c4e31388e68aa3145c5228457152624245fd89ad1642277c1a688fb13ea301c16c800f1bb214c228bc7131642333c22b871300da2bfc3c28a3b190a28ac2a888e30f5629044e38517177226b2389c7130e2f0bd451e4713999e1e144ef8a410e26271c22889f5109a0df2389cccf0f0a28ac51d8a930abe2fec4d642ed91220bb2382c69714890bb66a58a930ede0bb464d4143918a1eac36d81428e070b9444f445380ea01c424e41ff86461fec0ff440986ca07ac673830a85db114c3638408830b0bb40c246e995260b941348b168c7b2a4c6004453911e114a236cab504e50346549846d01a21c9a245c1090a7e19d424585470f9a18f2064ca8501911b8e5498ee518221de43278d4312cd1b4633c815e8d4704d42a241c98c5234140e4469980a63362345c2e30e2519ae2218f2916d519766f98a328caf05643a5465599ea2772327ca93093a002c7398c9a8c97151c2a18ad90b6e04d231ec107007908f6276823d0c81181e5738e128813112420445ff8c4e311c31f45f387f618fa2bcc62709720462264c4671ac50f5e386857883a7074c1eb84f6824704bc03886df076631740918400856f04bc29984c90bfe17cc17986010dbe0ee437a8dab056e2e7c0c3860715da38ca303c12f07661b7c2668ee1024601522f9c5f3155a3b541308daa8be718a400a84c90bfe04bc0388c5d05ca18e44d38f16899304bc0388533152632742f98dab056e2e7c0c485450c02132426a805504da05643e94601993a3a1c71945f38a662a4c64e812f0be61b7c37e82e50c7219dc78b45f38a66062433a85f28bff0624299866b0be701cc31c89770c521b422f8c53b026216422edca4f146a38042e580231485166e2bb857508ba166c173412d9912274409689fe8ba71df45a645d18dde22e45508347019a10ac14e832283230f440c845a593ba149c4ef42938cea2ed213cc33704f220a414945a1861e0b122c7ce2f13bd15f64828a37001e27722bdc8dd0dde22522b6cee3143e272c51e8993168900fe01f87d4823f00fc08f4099807e32a2013c027007e0262281c027007e140a0fac027007e07d22b5c027007e35d225dc03f004e12ea2b1c027007e2e9a2aac027007e242a298c03f004e313a296c03f004e250a066c027007e0332007c027007e003a257c03f095d143e01f8cd689b3009c5df448f804e00fc5544293804e00fc1494395804e00fc1ca4489807e009c3d342c9804e0b2208ac027007e045213cc03f004e09e20dac03f036906ee01f8027037511ae01f8d9888bf009c01f8c8c88bb009c29643cd807e0f3220ec027083910ae013873e87fb00fc37143c9807e16921cfc02718d900260138008873b009c3cd437b804e1e7a1bcc0270f310d06013803f151d0c8e013803f0f490c3e01f80270f81018e013803f00c50bfe01f87a085d300fc3de4047807e011a173c03f0f710b1e01f87b6858b00fc3da42a9804e1e5a151c027007e2e92128c027007e094213dca1d0b422862132c5130bed093601f8027120a27744e28a19146e262c4f941c3838606fc5748c0484872d742758c04830b) (ReplayFast.packedGroup 6 0x29041ab8a431b4a1c5a3b3ca410726115c57f8a470bf21d9c206876e8ecf0e4c22b8aff148e271c3b380f90edf2d44522476786ae290c33087168eaf17e401b47498c3a0dea07cc02306ae290c48481b513ea19fc45d8715069e0d6c4ef89ad05c603e233fc023000e1a5c4ef88d7147d10361e1872f06ae290c484866705860d645a18715118a1eac34f869d0b060f221a3c023189629143978357148624243a687f719d628ac33f89f505c2235c20683471cf22a2420c85570e7f033435785d08e330b9431383130c86008c1ab8a4312121d342068219019a39fc352813512723b6c3d7434b88661e0c1b983db0e06099c0ed8b91152e0d2a379c02307fe35c2371cdcd004628ec50d86db9162291233fca5d004628f232ec2f11c7d08e623c823908f51946315891682f7061c0bd4623826a14fa0e8c13503a117ee2d885fb05e62eea2f1c3150dc503a641285e301d211fa2fdc5b11da9178e4128a930bc627dc2878d8516d209344eb45e381d234a220fca9307022c8a074cccf01d21c6c08442a58e160a94472440f883e21ca206c9c7004627520fec1fd081a0c6a0b2c8c50f5622e4550840f02ca116a2e5c6db0ad6059e22c816708c116f634f864905ce06bc688432186b219940fc871515460c822c1c3d51d8515fe0cb84608adb22ec04b81bb13bd0d264d68a0906923b1420d82e1122607d225ac07b096a26c203dc67500f512d67728a490abe28ba15dc6f90f9509e625a86908193093417b8a9304f223ec0648bb084f30bdc15d8cba849b0934772815304f21cf447d807900920bdc2d187131c9909e612689f104f2270c19c8a1f03f20b6477281530e520bdc549873d1a4601e45f380490806168c7268627091a04d458b8e87132e16f46ca863f04c23c1c347888f002512361348c2d00a2301213cc24d14463a14711424d849a3a14772824d11f62a4c5fd83d302a61ca424689b513fa367413c448d9dca054c39483d3049a087c5498bfb11f6309c34b848d1dde26cc13ccad7074909361268ee502a601e4024873d05ee168c389848b1dca054c53c85a306ae0f4c2ca8bfd0bae371a126cee502a6168c12689f90ada28ba126cee502a60f4c17b873d06ae09e42ca85830bae093213cc15300f201246ae82f715261cf429b82f304f227f434b89fb0c4e2c5c1348c050d1e014460b427987a60b64208800f003e246453988f0801f1044007867f04f115c620885548447258c111830e8337023418e410f8336038408742198432086c1598c6a8abb26842bf89c287e719d401183570e5a2a4c5cd8bfb1cd632d416c8d49161a0f4c1f9413d811e04f408e436b8e321e04549836b112207345c385131aa1143e27e81b2862f2a4c352831708cd0a7e4b1829f068112d6269800a807300e4023885e83670bd428b84b5152606cc5fd8d171d1e34920d9c4b5036619d41bb8a93167906ce5008a371372034c25a8a71144e3b3c18385a313d606cc70a44b59dca0bd433a8ecf00f72a4c5d88283020e01ec2a14469837a085a21ec6290c710e6e34e82c6813f39ac2344057813e0d5c33b850f0b9629341cd805703d215721cdc09f06ae143c2e58a4d0e5a09ec1cd88d11d0a234a1cdc27b07a612d421e850f013e0d5c29386770e5a207447d8d3d05b22fdc3e781cf0c322e741cd4569829e2d82287c09f0cee0d5c396827b0e7a31842b4850f0c4e2cb402b8b0d11a2207469388fb1a79143e2878a328ad328cc33b81cf0abb2e74287c697073512d604f8c83002e11a61cd86971abd027e04f873d00461e4221eca4905da28ba1cdca4b05da28c204fc09f19990bb62e785cb02a6008c1ab409f952617241cd82ed1906054c2e7865d0d2e28c4334809f0a6611a2176c27b073610f401183570b96172432e8697146222ac33b873d1c8e0bb4463443d80460d5c2e58a930b921dcc3b784470c9e1b1c463865c87370e6c54985c9149a10f464185330d2e292c234c651174510f65268a930b921dcc3b784470c9e1b1c70b439b8b920e6c6418669013d0e6e13d80490786178c51685c900460d5c2938669149211a421e89e11b42357c3b387c90de615a446588350736234c176850888d3292413d85c90c32292c1768677149a334469e443d949a190c13d83c31526172434b8a4b05da34f44598b69139110de21e8812831b22ec45c88211542143a0a6c3f11b8222c456a832705ca2e846ff8ad904c22a040a68469031a208a14acc99190a285a0e4c0c30529069e1b382ef041e373a07ac0371ac22d4437d853301ea3b5c31c865f0e2a070c45c89df13da2c5417a80fb9a5e306a03ec84b006f1c4449380370aba069c49181c9043e0d4c65e8a4d01f6192c38a88bb11722ddc58a807c8387192c05586fb0a7a18fc3a581cf0776374438a407d911228ec05582f5149222a4529807d0df614f431f8abb0e9501f629f807d15b218fc14481cf116a0bf416c8da10bfa27da07dc711006e157452681c9043e32f40d3892306a6249c70485e302161c5450588bb11722ddc58a81c30ae20b644fb85fb0b2a12d45a1869705ea22d41dd8a4b0bfa03ec21b45fb818602ac29f86fb0dee14cc31f81cf116a0c041dd8bd08ae3070c055871511762ddc17e81cf096a2b2c29f44b58a7a01f431f41c38a8e150c37d8533026a1a5c52581c30c7d04de2e18ad90b62)) (q (ReplayFast.packedGroup 6 0x2cb44ef419987a6155416c820082c70d5c52180b11cc2286a09cc74d0d9d04963a686a50b920bac09c8a451b161d4446e8b71024a066451e870d02c506660e4835714862a245204139817632fa092c6dd1df502ee0588a1b06ae290c3b0860301760a546c68125069e2e3c4ef41258ec202ec6c68a4716920a5428986a50b9202c450d80fd11722c546c889f505d6049413b81b10dae002c3168183030e2b047708f0715ca0cca092c70d111e099207ec35714861c5405ec65f12ed02ee52086a506ae290c3b08a470b921d4446e8b710c06144c0588a1b0dba099436b80bb11b204e205dc35714860d0c1ac835b01f902c61ab8a43024a1a9452080b10b9202ec523835d017a1e243018a451b1607243b686670273096c4e34127856a25ca05eca4106ae290c05d8a47024a02c428985c90d4a049c4ef86dd04ca1b5436b80bd0ea223745b8813911b21f7c4e3413986ae290c19e835306aa03f64fa89c706ea26b205ec295197e363205dc0b1148204942fc874d17be1b2451f84570d2e1b8a058c127033204940588a47024e277c1ab8a43148202ec51e8a89117622c45228007141228ac48486a50f0622444fa80cd138e02c452388b1148a29040cf86f2817702c407e8a468163290409286a506ae290c09389df121222c45228d8b03921a5c34f869d147e189c0d383ed0162069409c8431046602ec51e86c3087a27d416c841d058e02f461588dd10522dc472188d901960e9c4e3441d87b22d0c5c4865f1c1902f64588a4514821a5c51f862706ae290c05e86670972271a05ec127024a1a944588a4514821a5c51f8627034e0d5c5218d8b03920fb4058869f0d3a04e42188233017628f438a88b9162a02f205dc1c914820d5c52181250d4a049c4ef84571212198458c8a890eda2d0c0ba88c111720f642608897162a0b1c162881508b627d4210841d061e1b940bb81f90175116e0d2836902b609fa05ec6a50d8610f44fa8421017910f61b482eb197110c60938125148222c46c58a450d2e28fc3528627034e02c40d2841580a6365420a860c827322c45228d8b0162069409381250d4a290434b8a3f0c4e069c34e869f0bf224242ca83c90c1a14dc09c831900a6105627487af16ba04d218cc8cd129d02c61ab8a43024e277c0928a4103921a5c51f86a50c4e069c1f6869d0d3e17e448489ad082a10c41dd843d079218fc31c81cf0cbe0c64058443d83920d5c5218acf16851056093843d185a365409a8261082a0ed221ec5b9046510c609381251482072434b8a3f0d4a189c0d383ed185a188a1f6c3571486100c1a58b190d8628f20d3c1c914820d5c52189df1212282463d80070ada236c38a8a890a36197c51e81a713e90dd61078b8086bb0ad41a4c1890a26002a092c1251481089633286b90c321af44c78b67185e05d42b141258db6049c4ef873d1ae208945238d8d06ba22ec59f8b7706921a7c092434983920f643a08147060208ee0e78d08844b35c41a483571486049c4ef878317220ffc106880d1176089450441259ae21cf41a481271212362c1ae88bb0ada2cfc5048c6b0c4e1a34347826706ea1d041dd804307660bcc21e84d1001618fc0ce8f07047e08ec23a404384ce0984021800b098e360c092437592121a742fc83c886bb0d5c52181c9068f2a2438b420d86ae290c0e48a89068e236451e820d138d0d26093819906ae290c1a48a4706ba36342018a4116321c5a1aec35d10d61e241fa84650b7e18521aec86b0a420fd21a5c42f08610d26201812713be10e42198bdb141222c44fa83571486049c4ef8a45044a209c45d831b03de0d1e1ab8a431482236454489c7147a1c2465042858d3a1682093c127148107d62b089ac824f0d5c5218347148e1b6c0e4834b147a0d2438a88b9162a1cf46c6828506ba100c504812713ea17e476f89ad03ea307c51541f586ae290c0e4871511722c54686856103e90a1609389f506ae290c36d8347148e07241a58a3d06921c5445c8aa10e7a36342fc839317820a140658375034a11ca1aec6db141235c4381826107be282436d834b147a35c431683db185a0b9449c434b8696049c4fa434b86ae290c1a38a470db6072454488b9162a33f42d58a0881fb1c243c1847701fa0d2c3e542bb8e121e0c15d847701fa0d2e365800a868f1b6c1a38d7086930d5c52186670f8a271a1a3c34706962822142ca0915422c541ab8a4306920b8440f412786be0b8c63a81270616181c2dc81e30c45049e093845b1359092e0a283c8824f0fb46ca812683930d5c5218335033207244e3835d03b226b20e4ca410332235c6b8419986ae290c4ef834f06a60cf41aa89c7135a27d450d86790392066401d84ed04961bec29a84b1034e128a0ccc19905091b365ef80368d8b2f7c3ca45ab88b63b7c4d6445b86ae290c2b08a2a873b185c25c41af95920aa43248647035e0ff41ce896b0ff109de17582af056624b41d88569066506c635282eb0b92144c3a8873702c61b7436b41638a26083c3628bc7066502863bd870b1826340405087730d9a2f7a047c08f0ece05061ab80371485023e1ab8a430ede22ec5bb8aaf039e23143d58a4107262f2c4e3808f0b5619e45ce408f877a0d5c521834f0ede23143d5845b05b622ec5bb82fb028229045e58277155e20bc1cc8e4b0362058c0478d128edf) (q (ReplayFast.packedGroup 6 0x36ac2c9823304c20d741db86fd18b1026e5498533056e008c201806908aa2a9c04d859109aa3a1a04dc02302a62a4c29988510bf606cc39485950b4e251c45683bb0e82232c58a809f0ea901a60848a8500d20bac54985330e02189438f406985d62a4c079844300d20dbc6ac897f065a026c62e8b61009e053c255409b81e62a4c22182eb00d20dbc196897f026a255c04d854280d303cc6d380fd026a07cc079844306d63b941758a930d3208040ae821100d22d4c5b083b90556085c6778c5c8403110c17585fd16d605445b083330556085c677826c81fb07cc079844306d63b941758a9301a61a6410080fd041a08445b5841702a20042108c15d08010836079844305d601a40f28b52840330b431a826915d507ce079844306d60bac5d781f3040231ac1348c971bde2d4c246420195260bac0f981f5826a2e8a0f9c62301e6110c1758a9301fa07cc1998211038e35540a78417002107ce079844305d60794585837101c60e340c38ab283cb071407c81c681fb03cc7728443010e18c4109879d161636a42fa80fd112206fc38d863a81e72a4c17580f3162e189428b40f381e606cc17580d305ea122a07bc6350cb903ce39e837705ea03dc39e824d01e61c4c6fc40f391f62a4c175836501e61ce40f28d951d6e078c042830a83cb0bac029840883c3007400f83008393012450941b182a629ba0d3cad90c45067e66f86930d1e0604286843e83370f4417d40918122066a0b1c6fb04aa097a0a1c453099d050616f837a827310cc6df41378efa1d1c1fa8ae30bfd049e14d856281bb108468340d980861a32069c5c5026d025e04b881a8177078c68440b1985a3b840c180a1829e0042026c04d0281023e385844b0ee5021631f81e306121a8a026c2f5147a02140268a4080df12a46ca404d86ae290c0588a1b13ea0d0c54488b91542028452380d914560134504808f16662fb44ef89ad01ba271a026c357148602c450d834315121a943538a3f14561ac435788c50f5601bc2fc81270806111c22280bb0016035c069851f061e1fa40268857148a050c0cb87df0e3237544ef404d80de049c22380b10ebe3b6c026412798d6338c081c2611d6d02ee51588b915420d5c52180b114362ea419089df0176271a06cc357148602c450d83431512242406c839d138e033451540d986ae290c33080b114360d0c54488c1112e22e455088bb121221045f586490926271c5158ac90932040c257885b05b20362081c90906ae290c0588a1b06862a2445c8aa1148e28ac2448a090ac226b401d84f303e61f7c63140a186ae290c50d89f506862a2445c8aa10cc2301c3568b19120e1b9c3758841063a1564515408585ea290451e8357148619840588a1b0142365412d853f0a8e271c37d813501560d6431f81cf03c6277c6d281c31176021452240a1947a02c450d8357148612a44e38359020618fc37a86fd0c5618a427c809b01422cd2081c0b114360d5c52181cf03c207ac09a89df1ac2150c6d28a45015622ec042c3d3010903664ef80bb81ba07d2050c0b900d60e42037ca2b06ae290c0818561135a01bc09289de80df02ec51f810301b2291c0588a1b148201bc0478a0901421c12092c36303b102ee1ab8a43145615844d680d9148e040c3858bdf148202ec0588a1b0bf2352c7608603148a265c10688bb024a2824206867f138d04963858c6b026a15044ab80b882070d5c52180b1143627d41a180d9148e17b45ef8a41145601bc05d890902062914106846b1412049437b85611a0226b430181351d1a098c6f241258162286c52089f50206291406c8357148624241a18a4717be02ec106846b141201bc29f86031b2a1a5c3b88edb147d040e06c8a470ef6049206cc103024e036429f410386ae290c09c8a3d0b92290435686610e9a1b740588a1b00de02ec37d86f70dfe04d429a8c65120e27d408181ef038a380c3478a3e82070ccc195818701c6089c0818505095904e60588a1b00de058c09381391489058e1ab8a4306860d641a789f5138e36bc4ef413986ae03d4521412786ae290c52081c9068e1ca40588a1b148202ec2e488b9162a2b1c5e787550ea2282451f8c070d5a0bac6358a3d0e1a18b458b40fd85d610fc07cc569077101be0c4806f00ea17dc520806f01761dac3b28445141203f44e38357148602c450d8f25024a28f4522866101f103f60588a1b148217e42068125148901be0c4840301622f7c2278c0308aa142c52082eb06ae290c05d85c901fa01bc3338661138e0f5c51e40fd8162286c1ab8a43066a07241ac834f148a271c4ef83e7061607942e0874a80df0d5c5218a470e2a22e458a8bcf00de28fc5ee8a3c8177144c09380bb01fa291c5ef86c9148228fc38281258162286c6258cbf13be023c50440fd81761a942e480b114360d5c52180fd138e0d640928a410cce1d343b68cbf052904960588a1b06ae290c1ac86a50b92362c3b68667148103f60588a1b06ae290c35285c901fa282435d8aff11ba238c5b887ab024a29140e48715078611643708a40824b02c450d80fd1412023c4ef874d017609ac3e286ce81fb02c450d835714861a942e4812513ea301c1a1875911ba2dc407e80bb024a27d42e486a50162286c603875911ba2dc40b1865f11c61eac40e8139197e29141ab8a430c860d0c48486250332) (ReplayFast.packedGroup 6 0x26e02c806d00ba03ac1be406d91f601b402c8a2d00ba03ac00780490a12331441488dd0136054c39a8df481370174075800f00b228b4662882700da026c02581b28137003c0248a93000e2da44f0404b8ef2012a036ca930ce201b46698059036601b400b8cb280db01645168153001e012450e840b0e6a01740758a4d00da246c46e88291b6a3312036c059145a054c0078049143a102c338805d01d62a4c316875d040e0cc466280a3105223745a287ad158e013435283170b92196424f82091d2e14ec0c5858d02ae06aa02ec059152626bc5fd806d00b226bc0688059139201b473d8a1d001e012438889e101362924034805d036101a60348cb681370164036800f00922a4c3348cd3000101b602c89af143a06cc04f806d0136211452480b10dda03a2058c9c9001e01243d18a4c813f01645d589ae813701644d781b30c86003c0368827109a1a52036c059135e003c02480071772278202ec059135e1de43218ca300973094025405980b201b4590800f1dca23ec60a80e915262fec57b850f001e3ac439e8ee502a6012450c890513ba26ac0ae805d091e03b45be406d80b22a4c5b480591dca054c287800f00922a4c47d8bfb01d230546b28af70b4601345a288dd11b620a402e8acd134501a63568ec680b3003c024850f0e5e3b940a9830705ea093428b80668097003c54987790bc5003e04d804b00b2003a025c585001f027c04d806901d201b416c800f05ea012c5498a191442287c0648a1d138606cc19c8a231cd211b444b840311be30446068152813f026c007809f0366107c50c8a1d01620e1471c40b180962224026800f083e286429382f5143e288404d827b00d203a403682d915261c843bc8cc302a5027e036800f05ea2a4c6c280c881370bd4287806d04ea0932036c00f013601b418389da813701b4772815305ea012c03480e915260a4c5db89dd13ca278c59e8d870cbe26f40fc8e030b92175c02684df198e2caa036c00f0096027c5118a2113b601b404d409f9526016403689dd13c224a467a405980b20dda03dc1bf0bdd016617a804b0f0210cc31e40198ef22b4a007c2f50e22003c0d884b50e22003c0d8804b1b4e06cc6e38711001e06c40118ee51b4e006433b82f5091604243e6823d127d0066388800f0362008c02685271dca369c0d9804b1966157c73d8019013e01a4074833f0e22003c0d88023009a369c0d9859908ae012c5dc83f31901006617a807b1341003e17a804b19ee003c287806901d210440d98df511c61eac46e8be1105222246af874d1906119c22b8a930e2202c416c8ba900320cdc02c8a2f145a0f1c0fe819117f626ac62f891303260eec1e7839f186e221202cc00f0366143c02c40b180da222417a806901610166036888908ae0bd403480590163163c245867502bd0166444804d0a4e0bd403480e90e9a320c1c9871100b21654245400f80d203a4208804b19ee02c446e88db11c6207459f87ab01e604f416c8b0d066e2c0c0cc8595001d04f60258df881e70bd45498bb916d211fa058c2f5009633dc1d2409f8096345434b8cc881371a5c0d94095890e0dea02cc73305b20cdc5de8b8d12f62fa446e88db003206e440e88590ae615bc04a816b090e0dec3f1813d03360472025c06900960164352809b0a4a14cc02681351dc2044c09f809f064e369c0a983c516ba1ccc59484b71a9e236a04fc13f0096026c09a8ee10a66044c058804d0a4a01640d980f3091a12cc5ae8153013e1cb435284b7032a15da079c04b013604d47708533185a053c00886fb01e601c402c80691526151c18283090e4619743298b69043504fe025809b026a3b842998c2d029e00440bc80f3016213f4306860f0f16123467384e916b9026e5498e8703e6012c5498957075e026c6118c3c813707cc5498957075e18cc34984cb096e214404d8113027e14fc02680590d4a16542e38da702a6320c3998575032b23843a8413f9526255c1728543015604fc0ca41f38a862a4c428804b00b203f404d893b12ae0b9431980ab032a04fc10081f30c660ed4575853e8137026c55642018da614dc3a18ad904c20ed20f9c26115a104fe549895705ca0164352806901d23b9427e813f09fe054c0ae804d09fa3b946c681530bae2d1c54982e500d203a40f9820117f63a42100c1f31dca054c54984ff0a1e0b9416b806901d2347c4128bfb0c6d07ce54984ff0a1e0b944ed88250499068628985070c1903f61798bef15c1016602c80fd05e61bf46358261026a1a34265893b00a905762be8a1881fb2a4c63581f48137099c13082b70c8a36ac005850b0e9e17c41d78d0e80b30164635862280b30164025809b18d62e4c3478ce71b7208cc37e8633013a2f6204dc4eb0d210166635805880972a4c02583ad03ea2a4c04d404b9526012c04dc8510c6a09a46358d53158a38b404d40f384d2090a025ca9301e6255c1d5863301fa01a40258da70342354c347809b904a1b5a025ca9301e6255c1d586330d2606cc54980f312ae18cc07e81350096026c20184cb09a2220c0a98997127e165425b804d0e5a05744ee85a50bae324c5a2415d88c6093207ec0f306962a4c4ab863309a20eac34940f3826a2a4c743404b8136012c37d81350dd221d4121808480972a4c025409b952614cc428809b0a660d2c71e84d30b5e))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c3354059800200a4026872d1b1a00c4360805b192e111c02e8d8914b61a9453686e71402016431f81e9119e274a02cc029009a1cb45008d8d0062016c64b844700ba18fc0008029009a1cb451b800f002a363401886c114b6016c64b84470d4a29b4490808113a61c7406680588103079c0008029009a1cb4536800f006e01b66ca8536801f0004014804d0e5a28dc02d8d8d0062325c223800f1dc20bcc36f8a6d0ac226e401b813501722de2007c0010052016c179804d0e5a36340188c9714da060c0bf812102f204ac007826904862d74274806d0eb61844704406d800200a46c6803100b6013439686c1192e111c02e8c2d0776296c5368d890cc218fc0e781bd03c60ccc12c405d8dea1bec31a8633025603f202cc001005201343968d8d00621b0452d8a6d1b12198402d82e505d627ac500833d0e29010e06c868e806300a4313868d00b61a3c1338d8d00da111c00584c709a20c641d5805d1566016401880430c7e07d4000805b0756100c026872d144e29b450083431b1a1bac37b870914b636245448e791172274c55081e9063a2bc406580b5015101b60008029009a1cb402c8a2714da363402d805d156628041a186270d1e00c434680430dd61ddc6df86f70df2296c31f86390766073c32f83bb09ee39844f588b919ce07a41848aa10996274c43f80a880b301740008029009a1cb46c6805b0c4e1a343478031008601645008b3713d610cc536877702721be452d8d89076619841dd8a8309ed01760008029009a1cb4536805b1b1a189c34782670d990166559803319d6314c5b1405788863b24024404b82e20a8a024c0010ee21b143bb40338e162d5a018c02918d6016a014c02312b600a4018813104d218d434780290046256c018813105e604bc094804916ba162431a8d1916760154005803318dd00c601480491da900a6025802312b60bcc01483b710ea098429d8dab070d00a600080570046256c02c8729006200a4011895b00ae31ac011895b00ae0164394803100a20174179806d110238f4040892d001606240c38122810338f4440853b00461ca44f68a2907760bcc375810d010201540ac80a90196061c00582670772100c5d4882716ee08ec17c408184c22af2036c0590e5236f2018c0230061017601180590e5206c402e80311d750176000802300b21ca402b895b07b600a61f18ce707ca13340148dd30be1016600080570046256c1798a6d0136289c02c835b069e0d0c4dc89eb14020174036853b016d0166011809b00ae256c02c83e319ce0f9426680290101026e02b802312b60f7411984cd14fa02066d585f080b3015c011895b05e60164496805d0a7601b40548bd90742110413c406d8002008c4ad805700ba29b46828f3080bb29f477084d31135016602b802312b60bcc7338059000229b426f8e0880b3000402889eb14da0eec37580ab02b22f945ec816f00aa00a41d0865f050e1a3c31682b1071637da02bc02312b60bcc02b84d30d0a1a241dc8d53056e002a02bc02312b6015c2c98b5d0a75015e000802312b60bcc02b86a50b9237142f885951cee0d741d983bb006e196a02bc2610dbe0ad434986fb0692164a025c02312b6135429c85911b5618cc74040498046256c2c08049026218cc346802312b6012409886330b0204bc76e802312b601240988511117d01262c0802316ba256a00cc7330aed005e1f38e44801f189c18c400185ea00040848381070611fa000c05d000228640408e38800300045d5801700ba003c02485510e22015c0d8806d077a03a42028001152626ac62f8845000e00640d940178aa203a40368337001e0124025882900ba03cc02c871100ae06c40118d5f009a1014000821f1aca15ec54983970a4e0c7406a8017010226c433d8cd30366166434f849b05521f3a040cbab0001005e00088af0e22015c0d88001002e19c400780490aa203a4202806d009620a41cb80591abe2a4c4d9869719a606ca025c05d01e6003c024855100b21c4402b81b10046357c02680e900da0cdc1de8405000235942bd8a931062211c43b88d107322b7c4378191123e116416082bf162206cc3bc83150102193c176852712ce1a9402580170e4a0b4c47682510976094c1cf859701360e5424a87be80971c4402b81b1001e01740368049077a008c02688d11622012c0d940819356020400040578aa203a4007804900ae2bbc05188dc80af1d34000805900ae320c44481b281471544074806d066e03cc0078d6510521fbc0f7881d018201241de8405000201642bd8aef0a52238c05187ab057103062a880e900ba01b400780490002030446d8007036602c6368825a814719dc0078049070a09140e78bd280db03cc000805d15262fec32a400180020bd425a80f3001e154402c80231abe0134074805d0c86028c0d98c710db2166406485271d220fcc03640a38c86012e2a8804a8137045404d4001801e012402c80f30001027e011804c8137166c2cb857480db06cc02e8599129603a402c800f009238dc2ae85011009017602c800f0092287402e80eb00da27240848a4d145a026c1b280e9198a20a442387a30366027c3bc87d0813f042404d836501d20164526800f0092287403689c900ba03ac5168cc51052211c3d181b311ba14240a9873515de146c48d8df519061a943168df10711) (ReplayFast.packedGroup 6 0x23e0478d4b17bd083e06c8b5113c104e6032813900e5083663b86a50c4e0634347419d8c7218fc33c88b4831b189c3ef88ee81b31d5c039406581b20194675818c80cb019403a87f7031b22c46fd4065831a0194039819d17be048c7528783041a0b345e6418d80ca01cc0ce8bdf1d4a35e428f861280cb027c4ee89d711ea279c1078dc100ca003c4f58403086635e46b284f1031a278c3fb8df8841f1c54039419d82461e0c21d82cb041904de2e9813680cb22c44ee89eb001e22ec59f878300ca083c38387751bf6325c0ce821507762a343a04215833a1e0c23c81510472090431d406593ae1e0c03988f5137a01943ba86a5019a278c6df8dfa80cb26f409189d70f062f7c03289e317ae37ea032c00f11722a84460889700e623d413981f9019a279435286af07fe20344ec80650aae084606b85d0841f2f7c03982cb041e0dfc751420f97be10ec3c1807308fa0694751420d866a1f6c752420b85b62062087c4e50dc900264ed83551352322c0008037066a002401d810f0016147c1174207832a06ac0264189885a0622082c50b0209010e63580428403159c2fb41f58ace171a008c5670021004e2b3801283e7159c26b41e78ace1372026c58b009907962c6804c826304c402641d18b5e01320e5c5b3009904a6094804c825f04bc02641c78b6201320e2c5e9009907062f2804c837316b402641b38b5201320d5c5a7009906a6269804c83431354026419b899a01320ccc53b00990656299804c83271cf40078c4283231cf40078b0c831f007c2de418b8e660a7a0c4c36904fd037e06f8e54830f1ccc111417f88720a920bdc369192905ae0d4808082bf0bd4141415d8e1608820abc73312c5054e00f852c823f007c08f41518f062a5a069c2f101a504fe7538058827b3aec0d840df997a02da03aca7b00e5008e06f80b88013322c51187df0012124c50c813d1cb619845108bf9112e237c4498c8b0002082c146833500ea008c385804d08920cac29382d70f8d01d609e8e5b144218644ed8001062604fa004c13d1cb6288430c828d0cc2276c1aa89a9006e322c0008313066a28640048bf91126225c46f8075027f3aec6c78be3185e2e2c0ba8549193e158a004c13d1cb619840008c8b006e276c1aa89a914322884146813d1cb6240410f8313066a01d475d854f1c06125c2a5854f19860b7c16e80090ff901d610580750076008c3858449031e0ca41958d050dfa1bfc27984da827b276c1aa89a91916000419a803b0ce6083c17782cf04920b445ff413999161f7c6fd412d93d602041a78a2682571984324400180021312091c0010259048600085da821b0004114403f800200fa084c0010cb5040600082d481fb000478040f9800238d2079c001183103c60008eac81db00046d940e98002395a071c001121d0366000892281a3000449340c980020e3a060c001072102e600089d0816f000452740b580022472056c001144902a60008792814f000453040a3800227fa04dc00114cd02060008a6c80ef000451a4073800227a202ec001136d016e000870e80b3000452c40498002008c5368a1318fe00c427d88048067000447b89ff11fe2892018c0010046013451a85270bb6003c5368c7f0add00a622182eb0e1600a41998031038e17f4155807b0066108c10b403380520bac221870b066600c42fe82ab00f608dc320403185d6110c3858029066600c40e282ab07523172018c0290062012438582eb08860cb41998653042a026c0194049800200a417584430e1600c411b83b9029e0cb41998023082e01640098217014e01d41598d9f156611bc3ca86030a7d00c617584430772053c3858029065a00c41b0896f09521002018c2eb08860ee40a7870b00520cb419980230092016c20b8059002634ec6cf8031013a2acc24e860301e1016e17584430e1600a419680870c4a00c431d404988860bac385802300e601d402c82170d9618947368ab280630c0c38e402988860bac011802901f20ec2014c0010e160bac0118443005200c41578033055601241d98c0b16162acc3ca860300ba346c1b68bd900b5017602e800100e235f40e88390809300a4011808080633174136804f16c100a622182eb004600c41318028806337bc02c402985d6110c315825d009200c403b817f00520eca03bc2eb0046110c0f28b0b00620d8c071403180922f7c0e08ab304ba0bac011844303ca2c2c03b80e1020200c4005407780922f7c0e08077156606fc12e80a3071a038a051c00105d6008c22181e516160e443858b09015a19b433582470422129c0bd40a180020efa024c2eb0886008c0f28b0b00922244000892706d21e52024c2eb0046110c0f28b0b0e16061c5f880e306d2012204dc46f0091020675e8b6102a214da02ec5371a09016e4a9854280b30ec405083b88063068410881cb00222daa014cd950109003e0078c6300461caa007c0010dce00a40268d8d00b61cb453680310d4a325c36486c1088e296c6c4866100ba003c00a805905d61c2c04089eb01360ccc19681ef042e0d9c3248a27112e3c7204dc0291b1a016c0188c97088e0164175817f076600a46c6805b0062325c223805d0c7e00a46c6805b0062325c360844700ba003c02c8081002a0a240f68639046a08fc58540818e160bac00a84470a5618fc0f48b731616)) (q (ReplayFast.packedGroup 6 0x1cc05b80a905ea005461286271a12067425c81cf0d1e02e4352875b192e1b243b180e302c211a407a80a3007e1bfc195833301c2030201fc0a9013e02cc03380ad00fa01cc00a8627033a1a3c64b8c250eb612e417a8d090d9211a43b180b7039e1a9405c80e302c203d4051815903921cec1de80770a4e048404d82c30af212dc56780591746138405280bf03da165424082710ade21dc43c887d103a2f8426087ab0c5e0c043238683051e043c24c803e81eb026c25c80b905860bd45678059016a0b640a181f9045620043ff880316ee2a84453862f15f607f428c86e48153019c07a80a91849058e5068a0f138238644f7415985d637bc199414185ba0502082c407078103fe01b801481f71d543a884030d4a093a07ac0b300290016002848308bd02ce01b806780ce16ec03e89971ac21bec37b81350a8e16dc0598e8d0b6a01545658521037a13bc07f8105113502ce2dd85471ac204d403e865715b502ae0598b450e662c64517409393da03ec4ee4009869e0022033c5bb169e024c03e8067015a028c0d8809b00e60bd4034805908a202e2033c07d0076019c4f68d610df62b3c0e14067812601f401d8d6105ea01a437d8195159e1ccc0e18066812701f401d80f5015a028c08081b100ee01cc16c805d0b76340c413882916ee23745a2819510e202ac0ac809305f505663a5815907d22b6c0d340f580fa00ec07a40b394d62d14519407d80fa0fe42e1816280fb01f405941a9888e004a0b1c3e71dae058c2f985448177255c41583108167095400a80bb0c45024604880b282bb066c349404380862a6a09dc0071aed048e3ef806e8077048c034803a82231174242837a818714dc0ca8c9d026102be0d48e9b16ba030a01dc03b1d4a04ec039403f816a0c3c01f80af0589030e0ae8199009b06a40e0804c80830f743d7403b81463a9401d8037014500ee02081230532048c01d83350002069405181b30a420444252824901860152020c12300020cd405181b30a3e06940df81b90082147410e41b9824600ec0dc8673096106e60918001066a06940dc81bf807606fa0d9cea50366048a0dfc07119f106e6328821c8083069401d8209093e010467c41b3807608ba0c6c6630cc202e2069c0d100de0054011803d08ae0bd4458815f191e197c38a88b9162a034c53286a9025b306c07cc1ab01b1034e011871511722c544608897001e378406986971e5d034e53589cf00f20892011c2f706a6008a037c0b10f9a14fc037803701f1025e52f8097141d01a633c82f500760a0a012ca010052285200bc00f0102296c534812d16dd005600b80a1010200543e68d60802b005c06980a10102026c17a80590b761d2c5a888b1015a06c426480b90cc60b0c03b8d610dee1bfc09a8ed7032a005403987dd00d214540e48db9004a13bc2a3810503cd04c609881e482bb06cc0dc805482770cec02e40d38146005c05382f500b2028404d861901021a9c2dd8d610e8a1bec3c481430159005e053801703620bd402c86190142026c04086a71b8202b406980a3028601fc09d41438136016425c863f159e02e40e78b2e827701740c680b681a7029c058870b1b82016430c809f017201dc29380d119ca01fc32580730156030c071813b017e034c380853d0b6904ee3858dc1015a005409a870105d607241de820a814b1d2c1fd854481270ef40e44065861a0c440f480c8802f005c07c402f83f208b200bc02f014e005c05b806507c21d2c0e385cd05ea024c02c406580ca0bd402c406580ca036400b80a7016e1734049c0a5198501960e480a7002e2b6412a807300ca016409d8093017104ee312866d189901960e3813b00ca236a09dc4bf016d019630c81c70e62029442d402f814202043a6802f039202a4369402f810200bc12a80730da204ea017c0810e9a02a43a24017802e0342012c135159600540de81dd0182019200bc017004a03e416b802f01a71c2c04f844302861c0409a8acb01a606f40df874b06660ee41f580e10021050e38586250c5218ac682832d06660db410b82b30285009601280a1015201fc04086d309721f44074402f83920b6c6728072802f028c08682d900e6005c07c4025804a00bc3a580f8805f0344012802f07c203e2017c1c9021a0b6c1b48073018a1fb4351402581a20b5c01781c703a2009476f807302ba0b6405140258392043401282db00e500be068802f0392043416d836903b201ca017c0d11dbe01cc16c80a3039600bc07c41cb824201dc2ca86f10dd6029c089857310b2236c07c8dc103622ecc04d418d8abe01da0c2c3f700d5057621681d1039608cc2c3805507620a0412e813987ee04c203dcadd055a01ea083c35100b903960e380d9832a14fa052c52700ed01960c280a5065d015e10789eb1bf20834039806513ce278c02b800113ae2a244ee807311ea03343ef89bc80af189c06c89d9041e019404f870b08860bac02b86c7192e255c3008135185a0394028840103e63a0206cc8f5041e27ac03a806513b601cc06c89e113ce376c4f282150272039c2ca81b513ae228c1c98627013e1f7c29f8997031a14dc31f85470bfe11a409a8ac5094607cc0ae8521095a041c060421581b2278403289e7041e27ac6ed89e511ea01cc03a89db036a275c04785eb0c061d94302853709461f7c25682030079) (q (ReplayFast.packedGroup 6 0x149c5648141001e070c0d38187011a000c21584a113f60ffc37b86f90866010461683b101160984036400380060074173814105fe1f5c17487f5058e20e44df81d503f6035400f8b82811b000c00e82e702820bfc3eb82e90fea0b1c41c839308ae087c0ea81fb05fa023400f80691349024654488bb167e1a7c330869d046e2ddc00e82c710720b9c22b85f9072602cc45c8aa11182225c2608a3913e60b64619820f08ba070c0818a31192e0584048826f0852018401c409185b20bfc3eb82e90fea0b1c41c87d903aa033c5c180db003f02441e58428803b007400f860883ef06fc01b809708ae17e400d839301661a9435381030a4e032c54488bb167e08dc34e869f11722a8416382e70ad6048c0fb8783086634045c8880d13f6273416c842b034d07de50189d501ae2bf2081ca3914621e0c219872707fd032e22b85f9072602cc54488bb167e08dc330869d0d3e22e443188c1112e130442c831301ba28e44928527058e0b141738839100e215409189d502062b24341814106f6070c12b8187084e032c2ea8341057a07dc15040cb8a4e2494330803909321584326855b019626ea01cc341057a00e20c3c52700be176408b84c302d1040e35287c318d6189c081868e81672a2445d8b3f046e198434e869f11722c5446084c10d5a08b44548e51030e05d448282c710720d0468680b2837f03e401b40cf85b20b1c33080cf03f5025e00d8037012e23d402b807513da276438a81bb01f1025e00d803708ae048c11288bb11722ddc0038aa1160a28344e08a07012e35944f7804b83f239e4066804b0bcd025e2fc84570626025c0df423182b604fa0dfc661151222ec46088b916ee001c2608897162a1a7c5828a07142e08bc356822d03a217842b181bf053604ac3778087007102ce33086ad045a07442ee80b30849089646c8a891395025e6758697012d080e054804d001506de1c9828d1d92158c352817e82ef069404f81950356010475c818900b6327206ecceb0051006e3d88a5713ce048c0118e9d11722a84460889702160e4c4e786651176246401b8457003629ac04f802b13fa0b640fc8e791466083c2f380cd0aa603542a68171053a06dc1bd883b0851006e0758a5713ce048c0118e9d11722a8458a88c1112e1ea40858393139e199401b8457044a297c10189fd03f2074c06e817302ee0c8c16487b3003608c2101c1a5085a062411985b9082a14dc1018c6509e507ee17482e70fea07ea110c70b133e00a20fdc1d5152a0dea067c1fb18660c7c067856a842f1c2c1b4802905d62c2c74a8b5f042e325c635410b94ae28444e786650215087609881b9845a0392083c78d020e01ca012c09f01fe056409885270c3200920a3c1cf044102c616c802e80c70f4c45d88c11172231459f8b77112e2c543d581910d3606e4113821d09ce018c1e48817028e051417d829105ba0b7c33280b0808b011445d407d96ce30bc03e8bc2847710b45fa4239962a218c1178886817f166411c400f801e02fa01fc00f09c500160078004802f00fc00b4111801e044211cc00f172908de0078c4083eb00fc0fa4049807e012211ac03f1d9d00c601f8030805300fc014422f801e1a1a112c00f044908b60078b1882e7003c0b9422b801e1af2114c03f1b35089e00786be844700fc21a4221801e2e2210ec00f1839086e0078ed2842b00fc733420f801e20820dbc00f036d042601f810882ef003c0bb420d801e2d0a0b5c03f02d5014601f80508417003c1d24209801e155a0f6c03f1e11079e007885c83bb003c29741d9801e3bc20e8c00f0ed9072e0078eb2838f00fc74441c5807e393a0e1c00f11e507060078d68837f003c66e41bd801e222a0dcc00f171506ce00787ce834f003c42d418b807e24820c3c00f0ea105fe007875282df003c2b94169801e15da0acc03f14c5053601f8a00810300fc0404149807e289a0a1c03f13d504de01f89b8826300fc52d4119807e29c2087c03f13a5020e01f8a14808b003c59f819109ce22e44628b150f562e2c60e86bf06820c3c43087e90d4201140418561032d023e01f82db05b22854500808f00510436007871511722c540c382c507aa379a012c00f007e298c45d88b910b6388416c802481ff00fc51b40fb801e175c45d88b9167e2c54620869f0d0e0e6c0c540e5807e29a2070c14702920c02060c00f02d102ce007806119ba00e2058cbc917862d9c14d83fc810f003c1ec8b43028e05ba007c00f007f00fc45880b30182339402e8121016604dc01f8131018206c40a681c9010e028c57788dd105202c420d80b9021a0d145668076816700fc6e08037016e02c40d880ff0c4e043c2e680770a4e03a40728733007e0f843a580fb0b2a2b6446d80b31d01021e0a180e1007e2d2c1fa85230e161df421c87710a2602c408c85f50c4a021c69640e18182038400a414385c600fc1f88e0b01a1038606080b101c203a209bcaf9007d04c60608014824f28c43b48e1c823300fc458877d08721c2c0bf8771026e0e32087c1c7007e1f7c3a583f50336046207ac9b31cea26c2065c0cb03de378a070c2eb007e10b41f08a811b85030601b88b1007d02fe410874910b502ce25b84bc815304bc0e281e4814b36744fe89cf181e295a03ec175024d00e608780390dc9019e0cc8130807f01f403380b3015a) (ReplayFast.packedGroup 6 0x225c330813d124a04641e9820d118a1eac45d869f0d3a00e45648b7705ce00ee0a08f2d052e0be201cc44d0b96051416340178056000c01c8223002e03fc2eb80f88073000c01c8123191500e601c89e713c61a5c4f286271a5e000c4ed807500561c5411681d11172102c2e48b1513b20bac04981950356081c0268203174607940d0880d04ce04a403388d503da067a01cc313005617e40018009024600e41e9803b044a22ec46088b9118a2cfc5bb8897162a1eac34f819103c2139c0188a2f130e03ec125403187a6030410d86ad0cc2043401883c90586160a01dc0030012295c48c8a33139e3a7402286650d6e3bb42eb80628073000c0918079001200ac2fc8a1f144602cc07c4031821a0f2404386ef05ba04ac11581fe805705b401b805901361ab405b8081000603f4090803f17f9008e00182150439006600189e31b6e08b44f34003800600c401d80410032008c15d8039017200ac0834023803200c401d80030046041c0eb80b88047000c00c8041006200ec0eb802301d1006602080310076000c040801919d6028200cc00300620064083808a8033010400181b1006200ec0ad801901d1010617a80030082005431380310076017c08384b90171017e74a86270e1610e4034817b18d23602020c00300b2000c04d81b10d5a02dc0908003010201cc0d8807716f6236c00381c90062010408380d30fbe02e2020c0310076000c040803f00fe010201cc4391a1500c617a800300b200e404f809b00e600c403b852700fa037405182d900be029c0de808a80bf01f401c843300620ffc37c805f07ba311202fcd9500bd01f600180810142000c0e48003007200c467580a3010201cc003882705b6016403b805f1b2a01f402e80b10117048c05c407d99d6028c313878300b2069403e80b91586100c099863e80fb1e0c16684371a42325c579406d810201cc0e48a830935018640381ca80bf0ffc37b853e8063000c04080a1000602dc018807700be157c02e405f800600e405b809f0102166431384b9086601cc10b80a304320b6402f8135185a03dc1dd814680bf189c29f893b03ea014c2758cf30c7d00c601c809f0006020405b859900b201cc0e480f305b62344465884f00ee00c429384b7036618642ff80a680730bd401c404b826a3ae201cc003036200e40408077008e048c05c80190142000c02e804700b206c404d807301f222a42eb88dd1052012c05880a28097000c31381b101360164356842d0082165429f8547026a331c77040198006026c02c8077010205dc45485270bae236c42c80a10c4e06743498a870c7e12dc1a5801902263b847834047824603a201cc2f5000602dc0d8809b00e602d404080590d5a00e405c818d01d201dc0908b7b11ba236c4148be1167e1a0c56481930d3e1a7416282e709b205040d986170856028c01f8041800604241dd819d047500fe2ca859901b100e6001807300d21f7c0694023834a1c341b48189039a0104109813480070bd4001401f85b21c5404388bb11722ddc58a8aa10d3e007401f817300173944142400583f222ec45c80cd034e2a843578211063d000e00180e50262050c01b800b026e0d5454488b91542048c087801f000a03740a681f902d50016002801f8006048c08780e50262050c005813706aa2a2445c8aa1006e071401280ff19d602c40a6401b8ac203fa005c00301ca04c40a1818b006e115c0918023021e089445c8aa100160e4c00d878301ba023c0a6804b01fd006e00580058726000c07281430246008c11288b9162a230444b810f026219840c5803708ae088c08c81d102fe05d407f85d7045e033403e80050299002e00180e50286048c0118225021e04c40c580370106071416d802b029a39e420c80ff0e7e0822002c00502b1000e0058037000600ec4f182310045002e001803b003600dc00580570d2e2794313801f05d610b44ee85611346069401c80f9031208cc020819d18622b141dc8183040100e60ad8036803f00dc0058057003627b434b89e50c4e34bc47a866113b2277409189bd01f2024c2eb852711ba236c5f08b3f10b22b24341869f0c7e007c2ce81151a62006200fc3cd02de046c1bc400b8006048c01140038006015c03a871511722c54049800313c6006c01b805713da08b403a8d2f03a205d438a869713ca23d404b89dd0bbe00144eb80cd024626f2002c62711722c5422b8313036e002a001c0970726006c01b85f908ae000c4888a2f037e149c0028a5d0f0610cc06e89f905b2048c11289cb1176230445c866703a621640d384c11542218c34e8087008e0b1c429801f00be01842ea803880c32444023885300be0bfc41e87e505ce272c16c852700da01842148e43063603540f8811d012a05a2036c911058e272c333803880bf149c02f85d901ae0c942ad401f92220b14352829d1a022e443ba880d0b92295435586210c3e1a046788379022e05a2002c1bf000628bc00d85d7000a048c46481d0800b06fc0018a2f0bae1d342938911012e0e4c00d86b50d66048c11288bb11722cfc42c8b1510c61a7434f82370156011c678817110a607040028238801702bc76c800b033604bc2c34003812e0e4c00d80370bf2115c3308a891176230445c8b3f16ee216444b8b1515421a7c0df869d046e02cc065801d058a0b9c0fb88550122)))) (q (q (ReplayFast.packedGroup 6 0x232200cc0010246000c19a800f007a31cc1718c750c0e003601b80010b720bd429084f30c4614dc63281e308e235ea005c1570015000e17a8003000b003c00440038002000c01b8123001a089445d8b3f000a00042ca8d951e6a319a006c0010006295c5088a231842039c2ca80059dae14fa001c001005a048c01e80030cbe057a001c001000600dc00d8123001a00b438a88c11172225c550801902c600746cb88b915421a5c002401d81ea269200dc00107fe3cd41ef401994ae28444fe89b5139e0b840178a32801b00043c18b31024a003430380530b7214843d789530c15003e0be8000800f37ac34580c503c608a4351400593f6273451882e1005d000e0028003026204640e381b880070004002800314ba249450b8a2914d619840da8a03024a3992001c1bf000624445068a5703760102001c001037e0014003800f081608b448c8c210005003e47e8a110cc208b434e869f08260432003ca051202288c0dd8a888007102c0014005800a04c408c80070446039433081d10bae03fa004c01b026d001e07c8005000e08d2002c009142e06fc7248a5d14d62a240b689250fbe275400c8a0305c228e429380048013000400481bf003a003c38a802d184204fa007c8b9001e2c5420d80aa803b00dc00cc00106be0b8c63a8607002f00040298ed70f5d00560ef89ce801f23e40dd89fc801b00041af82e3009e0fbc0aa8ca5054d00260048715140e283445c8b15006e03e44548a10801328343308a10800f00b40004003845a1c5407388b9118a000c58a87ab16ce09f427380988007102c0f3400185ea003c02b8009001a028c16c8003015a020404f80770a4e0004468881d0366349c0e78d1c80030034007809f0102000c0568057032202843138595000214fc0ce89970a6e04d46b38693110607cc02883b08003003400780570012020400180ad01460b6403b800101e207240038405104e2b34034805c801b003400180090002003c02b809f002a062c09880e5029a369416c80ff004a149c31380050972043a00ac0170032005433381231395005600780570012006400a89f88033005c0078057001a0f4c00180090002027c3308da50d3a083445d88c1118a16642cf8b77112e1eac34f801d058e0b9c01c87eb0032083c17c801f0586054c23081671b46065a00fc11f031d006637782d9028232ac323401794ae005c3328123139d005e0078057001227f400ac2d9001a0f4c796829709ed003600780570006052451180090002287c54488bb0d3e22e455088c1112e2ddc33089f105b2021c04f820f0d3a240450c8527000a270c067806913510026004800f00ae000c056800d069a0174071806901710036004805901360064006800900290036007800d001e027c00480770a4e016404d8081000603f405680b500ae072416d8007108a21944498105002e01740108035003e234440e81b305f6187408883fd0a0603ba00fc00900ee016404d8081000603f405680b5001e015c04f869f032208dc34e8039058e0b14564834106f2126430e8646802f0024040800301360164007809f00ee149c0e4805705b6189c07e867d016a005c46888cb036620b430d861d0d3e01b42ce859f058a0454030401781d600240408003015a026c02c800f013e01dc293805705b6001c4498845003e17e407e80b50d3e064411b869d0072165416382c51592012c3f5880710aa06b408a8379039620c4419881d0366204457a8017023d007e0078009000602b40068015009212dc2ff4017830e0b0c2bf4009802e000c00780570012027c006801f0262039404180ff1b4a0ef416d8527117600940d38b770c4e2a0c317401f801e000c02b8009001a005c00f8023141a048c00388bb0449008e007805707a6000c004809f0cc2369434e820d11762304462859f16ee001c44b87ab0d3e0784503803905ce2b2401d401f801e015c00681230215005e001800f00ae00240a48a1f14462a2445d8007140a003617580030052110c385809f12ae088409a8c6b185a3b843638051029e07cc006400f8006005c04080b500e602b407e809b00b206c4356800f0002028c08082d90ae21a5c09d817f011214c40f780a703922b5c2ca81cf00ba03dc025400f802e01cc001800f01c6022a007c0170362026c02c86ad005601dc023812d11b6003c00cc1230319003e00180ad00e602042fc8b3f16ee064405085950c4e003c11b80e1032a02bc10181cf0152386c09c892c801f020404d8003015a01cc59f869d03222ddc34f86ad01fa02d41e482c705ce149c454886d11ba2f845648141001e368c2b240178006005c0008019023227b452e8a6b124a28a450186611b4a0f4c16c88c1117223140b2820d09ee021c260889715421eac34f81fd0d3a00e417382c718661fcc1a081d503f213d43374019802e000c0008023003200ac2fc803f003e00c448889f9004e2dc4020c123044900c61e98003000219846d2869f045a083446088b9118a104444b8b150f5623e434e8030807f005c00180010032048c052401f802e000c0008023003200ac50f8a2313e2198400f80f8802f005c52e8003027a29ac4928a2913da04641e98661041a369446287ab11761a7c34e803911722a84460889716ee28e401f80870b06038416f82c3057e06ba01fc003145227b45358da51182) (ReplayFast.packedGroup 4 0x6e7248019801e3994005871511722c540078003004a016c5d1802b0f6200640ee85d7003500ae0128199007e09a410c8205005600b401a81808057189c0ae400b801639240058dc70e2a22e458a86a9183606fa005c00f1cca003c09f83130056012438a88b9162a089c00787b1006e1a7c07c88a900ca241400540498e2a22e458a8003143e28645118d23045a22a411781d102ea065413d81b70356080a015c003005a00aa018c053004200c200cc003005a0064015c00300c6008c0078049005610b41d1846917aa0ca200cc05b003101962cf83d50419017e012803908861c2c616813500bd018e21782670099006e4f98a19145e1044116401580360052005c71511722c54005400180f60002030c4910001017e05d80008087010c000405d80ca000202cc9390001015e042800080a33cd4000404f8c0e0002026c7030001012e0d18000809335ec00040479aae0002022cb37000101060358000807f39fc000403b9c3e000201cc0ed000100d66738000806333a4000402f98ea0002016c373000100ae1af8000804f031c000402585ca0002011c3db000100860f58000803f078c000401d83d2000200cc00105ca189c10c8e7f1271001e0c28000800700040018019003a29dc003840e803b0004001801900d2068c019401b8cc2)) (q (ReplayFast.packedGroup 3 0x2c002800f000600943138037001a004402e8027002e25dc02a802104c200c4145824100bd004601284430e1630b402c400d802e00d2005c003005a0014219804d03b60114011809f00161e0c0a8847b029600440098135008200ec5bc400b801e000c0168005086601340ed800b005231cc0228113013e1c5445d88c110b2225c09380bf01bd002e2198045004600943138c2d00b2010c64b875b02f222da002c0050016003c006840f009600ca006c00b066a003c0018025005a00bc01e8c73001a013a005c2f50e2a22e458a88c1112e000c00580190036082c0ec8e5d0b92016c6e3802d0b9e175c06f81ab0185) (q (ReplayFast.packedGroup 2 0x14475b4001801600140078003004a0034014803700021bec023805d0a8a16e401a4001801a002c00180050052003c01b801100020074012805d00c2001a008c0350b72015a000c003000a00a400780c90062027c012805d0072009c00f8011000206a404e4011813e00941d883b304da02740388012801b) (ReplayFast.packedGroup 1 0xe000400280030141001e00780d0800b0204000c2f5000200140378014800b02f4000c2f5001e0004004400380c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463099 : (runProg 6 (evenMask 217) (s2463099,get4 s2463099 0) p2463099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h106 h107 h114 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u98 := (R u114 (R u106 (R u100 Z1733 100) 106) 114)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463099 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3509,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,Z4075,Z921,Z921⟩,Z1533,(R Z2459 u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3756,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1089 70),Z1640,Z2712⟩,⟨⟨Z559,Z3913,Z559,Z559⟩,(R Z1295 u58 58),(R u71 Z1988 71),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3997,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,Z2311,Z3297⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3569,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4097,Z952,Z952⟩,Z1552,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z405 65),Z3817,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1132,(R u100 Z1778 100),(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨Z609,Z3935,Z609,Z609⟩,(R Z1347 u59 59),(R u100 Z2048 100),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z778,Z4015,Z778,Z778⟩,Z1456,Z2343,Z3325⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3613,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z995,(R Z4136 u120 120),Z995,Z995⟩,Z1572,(R (R (R u114 (R Z2593 u98 98) 114) u118 118) u122 122)⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,Z1178,Z1869,Z2843⟩,⟨⟨(R u6 Z644 6),(R Z3959 u107 107),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4034,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1484,Z2371,Z3382⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3701,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z4159,Z1039,Z1039⟩,(R Z1613 u64 64),Z2652⟩,⟨⟨Z506,Z3885,Z506,Z506⟩,(R u57 Z1229 57),(R u6 Z1914 6),(R u54 Z2872 54)⟩,⟨⟨Z686,Z3977,Z686,Z686⟩,Z1403,(R u44 Z2233 44),Z3245⟩,⟨⟨(R u114 Z878 114),Z4055,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1511,Z2401,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4081,Z928,Z928⟩,Z1537,Z2476⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3760,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1100 70),(R u65 Z1679 65),Z2742⟩,⟨⟨(R Z575 u108 108),Z3921,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1312,(R u71 Z1997 71),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z732 71),Z4003,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1423,Z2320,Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z4101,Z972,Z972⟩,Z1558,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z417,Z3829,Z417,Z417⟩,(R u71 Z1146 71),(R u100 Z1835 100),Z2808⟩,⟨⟨Z616,Z3942,Z616,Z616⟩,Z1369,(R u57 Z2078 57),(R u57 Z3106 57)⟩,⟨⟨Z789,Z4019,Z789,Z789⟩,Z1462,Z2357,Z3335⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3617,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z4141,Z1001,Z1001⟩,Z1578,(R Z2616 u59 59)⟩,⟨⟨Z468,Z3868,Z468,Z468⟩,Z1187,Z1883,Z2847⟩,⟨⟨(R u6 Z653 6),Z3963,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,(R u44 Z2171 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4040,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,Z2382,Z3388⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3721,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,(R Z4163 u120 120),Z1048,Z1048⟩,Z1620,(R u114 Z2675 114)⟩,⟨⟨(R Z526 u107 107),Z3901,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u121 Z1252 121),(R u70 Z1935 70),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z695 7),Z3981,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1407,Z2280,Z3255⟩,⟨⟨(R u114 Z886 114),Z4060,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1516,Z2412,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z4086 u120 120),Z935,Z935⟩,Z1541,Z2485⟩,⟨⟨(R u1 Z376 1),Z3784,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),(R Z1687 u98 98),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z579 u108 108),Z3927,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1320 u122 122),(R u71 Z2003 71),Z3052⟩,⟨⟨Z755,(R Z4007 u120 120),Z755,Z755⟩,Z1427,(R Z2327 u125 125),(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3593,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z4127 u107 107),Z976,Z976⟩,Z1563,(R u121 Z2529 121)⟩,⟨⟨Z433,Z3837,Z433,Z433⟩,(R u71 Z1153 71),(R (R u100 (R Z1849 u98 98) 100) u108 108),Z2813⟩,⟨⟨Z625,Z3946,Z625,Z625⟩,Z1373,(R Z2086 u42 42),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z798 1),Z4026,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),(R u106 Z2361 106),Z3352⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3645,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4145,Z1013,Z1013⟩,Z1583,Z2626⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,(R Z1213 u120 120),Z1890,(R Z2854 u120 120)⟩,⟨⟨(R u70 Z668 70),Z3969,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R u44 Z2177 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z847,Z4045,Z847,Z847⟩,Z1493,Z2390,Z3412⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3730,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4167,Z1057,Z1057⟩,Z1629,Z2682⟩,⟨⟨(R u44 Z534 44),Z3905,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u121 Z1260 121),Z1958,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z703 7),Z3985,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,Z2298,(R Z3259 u125 125)⟩,⟨⟨Z900,Z4064,Z900,Z900⟩,Z1520,Z2424,Z3488⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z948,(R Z4092 u107 107),Z948,Z948⟩,Z1546,(R u57 Z2499 57)⟩,⟨⟨Z391,Z3791,Z391,Z391⟩,(R u7 Z1126 7),Z1763,(R u54 Z2761 54)⟩,⟨⟨Z596,(R Z3931 u120 120),Z596,Z596⟩,Z1339,Z2025,Z3085⟩,⟨⟨Z771,Z4011,Z771,Z771⟩,Z1450,Z2332,Z3318⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3608,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z988,(R Z4131 u107 107),Z988,Z988⟩,Z1567,(R (R (R u114 (R Z2588 u98 98) 114) u118 118) u122 122)⟩,⟨⟨(R u106 Z451 106),Z3858,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1163,Z1857,Z2819⟩,⟨⟨Z633,Z3950,Z633,Z633⟩,Z1377,(R u121 Z2107 121),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z808 1),Z4030,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1480 u125 125),(R u106 Z2366 106),Z3375⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3683,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4155,Z1032,Z1032⟩,(R Z1609 u64 64),Z2642⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,(R u57 Z1220 57),(R Z1901 u69 69),(R u54 Z2860 54)⟩,⟨⟨(R u70 Z676 70),Z3973,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,Z2188,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z872,Z4049,Z872,Z872⟩,Z1500,Z2395,Z3424⟩⟩,⟨⟨⟨Z315,Z3738,Z315,Z315⟩,(R u54 (R u6 Z1073 6) 54),Z1636,(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨(R u44 Z542 44),Z3909,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1291 u58 58),(R u7 Z1974 7),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,Z2304,Z3291⟩,⟨⟨Z907,Z4071,Z907,Z907⟩,Z1526,Z2435,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z4076,Z924,Z924⟩,Z1534,Z2464⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3757,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),(R u1 Z1653 1),Z2713⟩,⟨⟨Z561,Z3914,Z561,Z561⟩,Z1306,(R u71 Z1991 71),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z727 71),Z3998,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,Z2313,Z3300⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3570,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z953,(R Z4098 u120 120),Z953,Z953⟩,Z1553,(R Z2511 u50 50)⟩,⟨⟨(R u65 Z408 65),Z3823,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),(R Z1798 u107 107),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z610,Z3936,Z610,Z610⟩,(R Z1348 u59 59),(R Z2061 u120 120),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z781,Z4016,Z781,Z781⟩,Z1457,Z2345,Z3328⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3614,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4137,Z998,Z998⟩,Z1573,Z2594⟩,⟨⟨(R u106 Z460 106),Z3863,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1181,(R Z1875 u5 5),Z2844⟩,⟨⟨(R u6 Z647 6),(R Z3960 u107 107),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R (R (R u106 (R Z2167 u98 98) 106) u108 108) u122 122),Z3200⟩,⟨⟨(R u65 Z828 65),Z4035,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1485,(R u106 Z2372 106),Z3384⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3716,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,Z1614,Z2654⟩,⟨⟨(R Z522 u107 107),Z3886,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u121 Z1246 121),(R u54 (R u6 Z1915 6) 54),(R u54 Z2875 54)⟩,⟨⟨(R u7 Z688 7),Z3978,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,(R u44 Z2242 44),Z3246⟩,⟨⟨(R u114 Z880 114),Z4057,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1512,Z2404,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z4082,Z929,Z929⟩,Z1538,(R Z2482 u108 108)⟩,⟨⟨Z368,Z3762,Z368,Z368⟩,(R Z1105 u118 118),(R u65 Z1681 65),Z2745⟩,⟨⟨(R Z576 u108 108),Z3922,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1317 u122 122),(R u71 Z1999 71),(R u121 Z3038 121)⟩,⟨⟨Z735,Z4004,Z735,Z735⟩,Z1424,(R Z2323 u125 125),Z3309⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3577,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z4123 u107 107),Z973,Z973⟩,Z1560,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z421,Z3830,Z421,Z421⟩,(R u71 Z1148 71),(R (R u100 (R Z1846 u98 98) 100) u108 108),Z2809⟩,⟨⟨Z618,Z3943,Z618,Z618⟩,Z1370,(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨⟨Z791,(R Z4022 u107 107),Z791,Z791⟩,Z1465,Z2358,Z3339⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3618,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4142,Z1002,Z1002⟩,Z1579,(R Z2618 u59 59)⟩,⟨⟨Z474,Z3873,Z474,Z474⟩,Z1194,Z1884,Z2849⟩,⟨⟨(R u70 Z661 70),Z3964,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,(R u44 Z2172 44),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4042,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,Z2383,Z3390⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3722,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),(R Z4164 u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z527,Z3902,Z527,Z527⟩,(R u121 Z1255 121),(R u70 Z1940 70),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z697 7),Z3982,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1408,Z2283,Z3256⟩,⟨⟨(R u114 Z889 114),Z4061,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1517,Z2416,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z4087,Z939,Z939⟩,Z1543,(R Z2486 u108 108)⟩,⟨⟨(R u1 Z377 1),Z3786,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),Z1746,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z580,Z3928,Z580,Z580⟩,Z1322,(R u71 Z2004 71),(R u44 Z3072 44)⟩,⟨⟨Z758,(R Z4008 u120 120),Z758,Z758⟩,Z1428,(R Z2328 u125 125),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3595,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R (R Z4128 u107 107) u120 120),Z977,Z977⟩,Z1564,(R u121 Z2531 121)⟩,⟨⟨(R Z443 u42 42),Z3839,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u71 Z1155 71),(R (R u100 Z1850 100) u108 108),Z2814⟩,⟨⟨(R Z627 u69 69),Z3947,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1374,(R u121 (R u106 Z2096 106) 121),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z802 1),Z4027,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),(R u106 Z2362 106),Z3353⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3651,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4146,Z1022,Z1022⟩,Z1584,Z2627⟩,⟨⟨Z484,Z3878,Z484,Z484⟩,(R Z1214 u120 120),Z1892,(R Z2855 u120 120)⟩,⟨⟨(R u70 Z670 70),Z3970,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u44 Z2179 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z856,Z4046,Z856,Z856⟩,Z1494,Z2392,Z3413⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3733,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),Z1633,(R u100 Z2683 100)⟩,⟨⟨(R u44 Z537 44),Z3906,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u121 Z1261 121),(R u7 Z1962 7),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3986,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1412,Z2299,(R Z3260 u125 125)⟩,⟨⟨Z902,(R Z4067 u107 107),Z902,Z902⟩,Z1522,(R Z2430 u107 107),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3564,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z4093,Z949,Z949⟩,Z1547,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3811,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),(R Z1769 u36 36),(R u54 Z2762 54)⟩,⟨⟨Z599,(R Z3932 u120 120),Z599,Z599⟩,(R Z1344 u59 59),(R Z2033 u36 36),Z3096⟩,⟨⟨Z772,Z4012,Z772,Z772⟩,Z1451,Z2333,Z3319⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3609,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z990,Z4132,Z990,Z990⟩,Z1569,(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨Z453,Z3859,Z453,Z453⟩,Z1168,Z1860,Z2821⟩,⟨⟨(R u6 Z635 6),Z3952,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z811 1),Z4031,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,(R u106 Z2367 106),Z3376⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3684,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4156,Z1034,Z1034⟩,(R Z1610 u64 64),Z2644⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,(R u57 Z1223 57),(R Z1902 u69 69),(R u54 Z2863 54)⟩,⟨⟨(R u70 Z677 70),Z3974,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,(R Z2196 u59 59),Z3242⟩,⟨⟨Z873,Z4050,Z873,Z873⟩,Z1508,Z2396,Z3425⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3739,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u54 (R u6 Z1076 6) 54),Z1637,(R u100 Z2693 100)⟩,⟨⟨(R u44 Z543 44),Z3910,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1292 u58 58),(R u7 Z1976 7),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,Z2306,Z3293⟩,⟨⟨Z913,Z4072,Z913,Z913⟩,Z1528,(R u44 Z2436 44),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z4077,Z925,Z925⟩,Z1535,Z2469⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1095 70),(R u1 Z1656 1),Z2738⟩,⟨⟨Z564,(R Z3919 u107 107),Z564,Z564⟩,Z1307,(R u71 Z1993 71),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z729 71),Z3999,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,Z2315,Z3302⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3572,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z962,Z4099,Z962,Z962⟩,Z1555,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z409 65),Z3826,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1142 71),(R u100 Z1831 100),Z2806⟩,⟨⟨Z612,Z3937,Z612,Z612⟩,Z1350,Z2064,(R Z3103 u108 108)⟩,⟨⟨Z784,Z4017,Z784,Z784⟩,Z1459,(R Z2351 u42 42),Z3331⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3615,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4138,Z999,Z999⟩,Z1575,Z2607⟩,⟨⟨(R u106 Z463 106),Z3864,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1184,Z1880,Z2845⟩,⟨⟨(R u6 Z648 6),Z3961,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,(R (R u106 (R Z2168 u98 98) 106) u122 122),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z4038 u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,(R u106 Z2374 106),Z3385⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3718,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4161,Z1043,Z1043⟩,Z1616,Z2656⟩,⟨⟨(R Z524 u107 107),Z3896,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u121 Z1249 121),(R u54 (R u6 Z1921 6) 54),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z691 7),Z3979,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,(R u44 (R (R Z2249 u36 36) u42 42) 44),Z3247⟩,⟨⟨Z882,Z4058,Z882,Z882⟩,Z1513,Z2410,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z4084,Z931,Z931⟩,Z1539,(R Z2483 u108 108)⟩,⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,(R u65 Z1682 65),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R Z577 u108 108),Z3923,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1318 u122 122),(R u71 Z2000 71),(R u121 Z3040 121)⟩,⟨⟨Z745,Z4005,Z745,Z745⟩,Z1425,(R Z2325 u125 125),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R Z4124 u107 107),Z974,Z974⟩,Z1561,(R u121 Z2525 121)⟩,⟨⟨Z424,Z3833,Z424,Z424⟩,(R u71 Z1150 71),(R (R u100 (R Z1847 u98 98) 100) u108 108),Z2811⟩,⟨⟨Z619,Z3944,Z619,Z619⟩,Z1371,(R u57 Z2081 57),(R u57 Z3111 57)⟩,⟨⟨Z792,Z4023,Z792,Z792⟩,Z1466,Z2359,Z3341⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3619,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,(R Z4143 u120 120),Z1003,Z1003⟩,Z1581,(R Z2619 u59 59)⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,Z1200,Z1886,Z2850⟩,⟨⟨(R u70 Z664 70),Z3967,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,(R u44 Z2174 44),Z3211⟩,⟨⟨Z840,Z4043,Z840,Z840⟩,Z1491,Z2385,Z3401⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3726,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4165,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,(R u114 Z2677 114)⟩,⟨⟨Z528,Z3903,Z528,Z528⟩,(R u121 Z1257 121),(R u70 Z1946 70),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z700 7),Z3983,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,Z2289,Z3257⟩,⟨⟨Z892,Z4062,Z892,Z892⟩,Z1518,Z2418,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4088,Z942,Z942⟩,Z1544,(R Z2487 u108 108)⟩,⟨⟨(R u1 Z379 1),Z3787,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),Z1757,(R Z2752 u125 125)⟩,⟨⟨Z590,Z3929,Z590,Z590⟩,Z1328,Z2011,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z760,Z4009,Z760,Z760⟩,Z1431,Z2329,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,(R Z4129 u107 107),Z981,Z981⟩,Z1565,(R u121 Z2532 121)⟩,⟨⟨Z448,Z3841,Z448,Z448⟩,(R u71 Z1156 71),(R (R u100 (R Z1851 u98 98) 100) u108 108),Z2815⟩,⟨⟨(R Z628 u69 69),Z3948,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u121 (R u106 Z2098 106) 121),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z804 1),(R Z4028 u120 120),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),Z2363,Z3372⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3661,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1585,Z2638⟩,⟨⟨Z490,Z3879,Z490,Z490⟩,(R Z1215 u120 120),Z1895,(R Z2856 u120 120)⟩,⟨⟨(R u70 Z673 70),(R Z3971 u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,Z2183,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z868 u50 50),Z4047,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1497,Z2393,Z3415⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3735,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u54 (R u6 Z1067 6) 54),Z1634,(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨Z538,Z3907,Z538,Z538⟩,Z1263,(R u7 Z1965 7),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z706 7),Z3987,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,Z2300,(R Z3261 u125 125)⟩,⟨⟨Z903,Z4068,Z903,Z903⟩,Z1523,(R Z2433 u107 107),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3566,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z4094,Z950,Z950⟩,Z1549,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3813,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),(R u100 Z1773 100),(R u54 Z2767 54)⟩,⟨⟨(R Z601 u5 5),Z3933,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1345 u59 59),Z2039,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z775,Z4013,Z775,Z775⟩,Z1453,Z2337,Z3320⟩⟩,⟨⟨⟨Z188,Z3610,Z188,Z188⟩,⟨Z991,Z4134,Z991,Z991⟩,Z1570,(R (R u114 (R Z2591 u98 98) 114) u122 122)⟩,⟨⟨(R u106 Z454 106),Z3860,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1170,Z1863,Z2823⟩,⟨⟨(R u6 Z638 6),Z3953,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u106 Z2150 106),Z3158⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1482,(R u106 Z2368 106),Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3690,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z4157,Z1035,Z1035⟩,(R Z1611 u64 64),Z2646⟩,⟨⟨Z501,Z3883,Z501,Z501⟩,(R u57 Z1225 57),(R Z1904 u69 69),Z2869⟩,⟨⟨(R u70 Z679 70),Z3975,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R u44 Z2229 44),Z3243⟩,⟨⟨(R u114 Z875 114),(R Z4053 u107 107),(R u114 Z875 114),(R u114 Z875 114)⟩,Z1509,Z2398,Z3427⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3741,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u54 (R u6 Z1077 6) 54),Z1638,Z2700⟩,⟨⟨Z555,Z3911,Z555,Z555⟩,(R Z1293 u58 58),(R u7 Z1978 7),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z720 71),(R Z3995 u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,Z2307,Z3294⟩,⟨⟨Z916,(R Z4073 u120 120),Z916,Z916⟩,Z1531,Z2437,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R Z4080 u107 107),Z926,Z926⟩,Z1536,Z2475⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3759,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1097 70),(R u1 Z1659 1),Z2739⟩,⟨⟨Z567,(R Z3920 u107 107),Z567,Z567⟩,Z1309,(R u71 Z1994 71),(R u121 Z3029 121)⟩,⟨⟨(R u71 Z730 71),Z4000,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1422,Z2317,Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4100,Z964,Z964⟩,Z1557,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u65 Z412 65),Z3828,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1144 71),(R u100 Z1832 100),Z2807⟩,⟨⟨Z613,Z3938,Z613,Z613⟩,Z1356,(R u57 Z2076 57),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z786,Z4018,Z786,Z786⟩,Z1460,(R u106 Z2356 106),Z3333⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3616,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4139,Z1000,Z1000⟩,Z1576,(R Z2615 u59 59)⟩,⟨⟨(R u106 Z466 106),Z3866,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1186,Z1881,Z2846⟩,⟨⟨(R u6 Z651 6),Z3962,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,(R (R (R u106 (R Z2169 u98 98) 106) u108 108) u122 122),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4039,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,Z2379,Z3386⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3719,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,(R Z4162 u120 120),Z1045,Z1045⟩,Z1617,Z2665⟩,⟨⟨(R Z525 u107 107),Z3900,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u121 Z1251 121),(R u54 (R u6 Z1925 6) 54),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z694 7),Z3980,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,Z2276,Z3254⟩,⟨⟨(R u114 Z884 114),(R Z4059 u120 120),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1514,Z2411,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z4085,Z933,Z933⟩,Z1540,(R Z2484 u108 108)⟩,⟨⟨(R u1 Z373 1),Z3767,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),(R u65 Z1684 65),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R Z578 u108 108),Z3924,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1319 u122 122),(R u71 Z2002 71),(R Z3050 u107 107)⟩,⟨⟨Z749,Z4006,Z749,Z749⟩,Z1426,(R Z2326 u125 125),(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,(R Z4126 u107 107),Z975,Z975⟩,Z1562,(R u121 Z2528 121)⟩,⟨⟨Z427,Z3835,Z427,Z427⟩,(R u71 Z1152 71),(R u100 (R Z1848 u98 98) 100),Z2812⟩,⟨⟨Z622,Z3945,Z622,Z622⟩,Z1372,(R u57 Z2083 57),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z795 1),Z4024,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,(R u106 Z2360 106),Z3351⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4144,Z1004,Z1004⟩,Z1582,(R Z2620 u59 59)⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,(R Z1212 u120 120),Z1889,(R Z2853 u120 120)⟩,⟨⟨(R u70 Z667 70),Z3968,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R u44 Z2175 44),Z3231⟩,⟨⟨Z845,(R Z4044 u120 120),Z845,Z845⟩,Z1492,Z2388,Z3408⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3727,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4166,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1626,(R u100 Z2681 100)⟩,⟨⟨(R u44 Z531 44),Z3904,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u121 Z1258 121),(R (R Z1952 u98 98) u118 118),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z701 7),Z3984,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,Z2297,(R Z3258 u125 125)⟩,⟨⟨Z898,Z4063,Z898,Z898⟩,Z1519,Z2422,Z3473⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3550,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z4089,Z947,Z947⟩,Z1545,Z2488⟩,⟨⟨(R u1 Z386 1),Z3789,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),Z1760,(R u54 Z2755 54)⟩,⟨⟨Z593,Z3930,Z593,Z593⟩,Z1330,Z2019,Z3083⟩,⟨⟨Z761,Z4010,Z761,Z761⟩,Z1440,Z2331,Z3317⟩⟩,⟨⟨⟨Z141,Z3606,Z141,Z141⟩,⟨Z986,(R Z4130 u107 107),Z986,Z986⟩,Z1566,(R u114 Z2571 114)⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1158,Z1852,Z2817⟩,⟨⟨(R Z631 u69 69),Z3949,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1376,(R u121 (R u106 Z2100 106) 121),(R u57 Z3122 57)⟩,⟨⟨(R u1 Z806 1),Z4029,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1479 u125 125),Z2365,Z3373⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3670,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1029 u5 5),(R Z4154 u120 120),(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1587,Z2641⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,Z1216,(R Z1900 u69 69),(R Z2857 u120 120)⟩,⟨⟨(R u70 Z674 70),(R Z3972 u120 120),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,Z2185,(R Z3235 u64 64)⟩,⟨⟨(R Z870 u50 50),Z4048,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1499,Z2394,Z3417⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3737,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1069 6),Z1635,(R u114 Z2688 114)⟩,⟨⟨(R u44 Z540 44),Z3908,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1269,(R u7 Z1967 7),(R u121 Z2937 121)⟩,⟨⟨Z709,Z3988,Z709,Z709⟩,Z1414,Z2302,(R Z3263 u125 125)⟩,⟨⟨Z905,Z4069,Z905,Z905⟩,Z1525,(R Z2434 u107 107),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3568,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z4096,Z951,Z951⟩,Z1550,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z402 65),Z3816,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1130 7),(R u100 Z1775 100),(R u54 Z2768 54)⟩,⟨⟨(R Z602 u5 5),Z3934,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1346 u59 59),(R u100 Z2042 100),(R Z3100 u122 122)⟩,⟨⟨Z777,Z4014,Z777,Z777⟩,Z1455,Z2339,Z3321⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3612,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z4135,Z992,Z992⟩,Z1571,(R (R (R u114 (R Z2592 u98 98) 114) u118 118) u122 122)⟩,⟨⟨(R u106 Z457 106),Z3861,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1172,Z1866,Z2824⟩,⟨⟨(R u6 Z642 6),Z3954,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,(R (R (R u106 (R Z2164 u98 98) 106) u108 108) u122 122),(R u54 Z3178 54)⟩,⟨⟨(R u65 Z824 65),Z4033,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,Z2369,Z3380⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3696,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,(R Z4158 u120 120),Z1037,Z1037⟩,(R Z1612 u64 64),Z2647⟩,⟨⟨Z503,Z3884,Z503,Z503⟩,(R u57 Z1226 57),(R u6 Z1909 6),(R u54 Z2871 54)⟩,⟨⟨Z682,Z3976,Z682,Z682⟩,Z1402,(R u44 Z2230 44),Z3244⟩,⟨⟨Z876,Z4054,Z876,Z876⟩,Z1510,Z2399,Z3441⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3746,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1086 70),Z1639,(R u54 Z2707 54)⟩,⟨⟨Z556,Z3912,Z556,Z556⟩,(R Z1294 u58 58),Z1979,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z723 71),(R Z3996 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,Z2309,Z3296⟩,⟨⟨Z919,Z4074,Z919,Z919⟩,Z1532,(R u44 Z2442 44),Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463099 ok2463099)
