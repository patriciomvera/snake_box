import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203706269886) (lf 286739) (lf 286739)) (node (lf 810742502202318980) (lf 13422362631) (lf 810742502202318980) (lf 810742502202318980)) (lf 4228358193) (lf 1826911)) (node (node (lf 1302673) (lf 3391773) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 123156577386536) (lf 129204361715875) (lf 129204361715875)) (lf 12101532530700077023300) (lf 7315431461)) (node (node (lf 118208171532435) (lf 3227975) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 16913186902) (lf 3691421747) (lf 3691421747)) (lf 7449731147) (lf 13355938164705535279146)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 122610110881943) (lf 140203773452495))) (node (node (node (lf 172037) (lf 3162371) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 2064519) (lf 127004935774371) (lf 127004935774371)) (lf 6644359235) (lf 105784551419033653416149022)) (node (node (lf 1450129) (lf 3375401) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 131953475846196) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 119307280507017) (lf 3342673) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661720085) (lf 16913317990) (lf 33538661720085) (lf 33538661720085)) (lf 53331750412361) (lf 7315742797)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 123709622493385) (lf 16175194345))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 14630920282) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747289283) (lf 9371954918371161129118)) (node (node (lf 29138736029715) (lf 3391797) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 66527500754985)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 8855446076609906933904) (lf 62129856929895)) (node (node (lf 725166411895472272) (lf 11275378728) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 12765561280206010400794) (lf 138555109834932))) (node (node (node (lf 630829) (lf 3178773) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113812943986883) (lf 15101304993)) (node (node (lf 47830433718291) (lf 3522875) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 16913072200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980293) (lf 136904835915945)) (node (node (lf 1946378261) (lf 3359079) (lf 1946378261) (lf 1946378261)) (lf 66524279136281) (lf 12544200348022960848916) (lf 110620845065368920025317422)) (node (node (lf 29139809902627) (lf 16643981317) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 51133398294605) (lf 2072797)))) (node (node (node (node (lf 1204357) (lf 17114800369) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 14630469639) (lf 30239724216359) (lf 30239724216359)) (lf 3825606689) (lf 53332690034719)) (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 136350717116456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013063) (lf 1603340847549022244)) (node (node (lf 7895918115861830975622) (lf 3424585) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 131956025983066) (lf 3959873587) (lf 3959873587)) (lf 14027448523) (lf 131407546245291)) (node (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 118761685827734) (lf 8855513644349823500462))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 11274616849) (lf 100617059360931) (lf 100617059360931)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 1812111379) (lf 3506473) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 102266795671606) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 127558852591782)) (node (node (lf 119309428007061) (lf 3473749) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464594523139899412) (lf 16913350762) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62128917192781) (lf 13429734148749316948012)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 4094124085) (lf 123709622395033) (lf 16174948529))) (node (node (node (lf 79791760605864921497911300) (lf 3195149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 15436226662) (lf 101716705222823) (lf 101716705222823)) (lf 954875284410613892) (lf 53332689952801)) (node (node (lf 46731190542357) (lf 3522869) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 128655343566906) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 8121032777)) (node (node (lf 10404369013426501148690) (lf 3375457) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 855785096552431766) (lf 5704933395) (lf 69826572574823)) (node (node (lf 2885984291) (lf 12214902838) (lf 2885984291) (lf 2885984291)) (lf 1135011022027194524) (lf 121510733373595) (lf 991288))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 58827026554915) (lf 126454038577176) (lf 58827026554915) (lf 58827026554915)) (lf 127007486189767) (lf 876643)) (node (node (lf 47832446984211) (lf 3375425) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288703017) (lf 123159530176596) (lf 3288703017) (lf 3288703017)) (lf 14832771277) (lf 132506789159081)) (node (node (lf 6241394717) (lf 3506535) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 121510330671253) (lf 132507192090831)) (node (node (lf 3020234789) (lf 17046741118) (lf 3020234789) (lf 3020234789)) (lf 105015911309487) (lf 12839366271999406604316) (lf 16980353213)))) (node (node (node (node (lf 1335431) (lf 16980582625) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 15435874311) (lf 56628003266595) (lf 56628003266595)) (lf 1441185969645944864) (lf 69825498701903)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 114912455598217) (lf 13208364209916567371846)) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 128657893703776) (lf 3959840787) (lf 3959840787)) (lf 13893198023) (lf 130857723322538)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 136903762043093) (lf 62129856946257))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 12214255633) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734412128323) (lf 122610245099727)) (node (node (lf 3422773267) (lf 3244331) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 119858981978166) (lf 15906349229) (lf 15906349229)) (lf 12175328519692063703115) (lf 7584161895)) (node (node (lf 7969822186296669536392) (lf 3408215) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (lf 123709085573321) (lf 139104127639757)) (node (node (lf 53328528793625) (lf 3506559) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504349) (lf 9150593986187843240088) (lf 679987))) (node (node (node (lf 7379454313395251101828) (lf 3326221) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 16643981329) (lf 128105521160357) (lf 128105521160357)) (lf 56629748359235) (lf 12986944728738600452128)) (node (node (lf 86321931657363) (lf 3473719) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 6107586579) (lf 69826572574767)) (node (node (lf 3422904355) (lf 14362386518) (lf 3422904355) (lf 3422904355)) (lf 4228341791) (lf 122060556427418) (lf 2040025))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 16912678936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 84023517546408279781031942) (lf 3547567) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318524526761) (lf 136353669906516) (lf 97318524526761) (lf 97318524526761)) (lf 8707854109071898132676) (lf 1117020816129196200)) (node (node (lf 85837127663781805736280084) (lf 3391851) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8120639529) (lf 1761367) (lf 132507192058031)) (node (node (lf 95119098552483) (lf 10201653272) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 123709890977949) (lf 210015244632126)))) (node (node (node (node (lf 1597603) (lf 139654890193120) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 16107233392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 401425) (lf 3162407) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 119858847760436) (lf 4094009381) (lf 4094009381)) (lf 7969930299079227113608) (lf 13208364209366475784230)) (node (node (lf 10330428900450345582600) (lf 3440973) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538661834789) (lf 139653010145376) (lf 33538661834789) (lf 33538661834789)) (lf 16040714439) (lf 1941613)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 123709622509721) (lf 13577312605488510992432))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 14228267092) (lf 26940786663461) (lf 26940786663461)) (lf 5704884293) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 131953610063926) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 66528037642343)) (node (node (lf 32437673631771) (lf 3539287) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 132506252353737) (lf 1080994218401956012)) (node (node (lf 87046200935750735069642768) (lf 1089553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 50033349713947) (lf 2039989))) (node (node (node (lf 368645) (lf 3260687) (lf 368645) (lf 368645)) (node (lf 8560118009301034123428) (lf 17046683665) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687883331) (lf 15101321437)) (node (node (lf 6641530511650192507012) (lf 3391803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 3424613) (lf 120409073901723) (lf 120409073901723)) (lf 3825655833) (lf 51132995510293) (lf 69826438324303)) (node (node (lf 11476967587) (lf 15436128358) (lf 11476967587) (lf 11476967587)) (lf 8523341879) (lf 1810525) (lf 16712016089))) (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 109962437656616) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489704943750) (lf 7047241765)) (node (node (lf 100615985504407) (lf 3490115) (lf 100615985504407) (lf 100615985504407)) (node (lf 797232803100295312) (lf 123159664394326) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376005711) (lf 61030211084331)) (node (node (lf 14832345243) (lf 3539307) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 1540278906820018198) (lf 131407411994831)) (node (node (lf 6641602578041397330052) (lf 12080701492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196298414) (lf 139103053766861) (lf 17114718431))))) (node (node (node (node (node (lf 548883) (lf 17114833145) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 13422878792) (lf 1368103) (lf 1368103)) (lf 4228325425) (lf 53332690034775)) (node (node (lf 1433745) (lf 3440925) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 126455112319016) (lf 129205167055019) (lf 129205167055019)) (lf 12101532530700077023240) (lf 1603340847951921220)) (node (node (lf 118209782145171) (lf 3342663) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 122609976533143) (lf 140203773452463))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 17046757502) (lf 100617059377319) (lf 100617059377319)) (lf 97322144410151951708749891) (lf 123710025195735)) (node (node (lf 1712273) (lf 3408169) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 136351522422836) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 130857454854342)) (node (node (lf 119309428007063) (lf 3375445) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608782372) (lf 139653412798566) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 62127843434569) (lf 7315742765)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 103366643761306) (lf 123709622493337) (lf 16175177961))) (node (node (node (lf 40134926082057) (lf 3227913) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 15033171985) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747322053) (lf 9371954918370892693662)) (node (node (lf 46730922074131) (lf 3424565) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 117660227125306) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 8121098345)) (node (node (lf 50031738707987) (lf 3342685) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168998) (lf 5839167571) (lf 69826572574827)) (node (node (lf 1008894837821505680) (lf 12080021509) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1135011022429913260) (lf 12765570287405265141786) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 15101272225)) (node (node (lf 30238650343447) (lf 3277117) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (lf 14832738507) (lf 128108608430249)) (node (node (lf 4093878299) (lf 3408231) (lf 4093878299) (lf 4093878299)) (lf 3825639465) (lf 1531274456545656852) (lf 110621361574202983892762670)) (node (node (lf 2751766563) (lf 16644087928) (lf 2751766563) (lf 2751766563)) (lf 69823216705567) (lf 51133398294557) (lf 2072765)))) (node (node (node (node (lf 1335429) (lf 17114800353) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 14630838362) (lf 56628003282983) (lf 56628003282983)) (lf 11806195463340117327904) (lf 53332690001999)) (node (node (lf 1695879) (lf 3391779) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 16912810024) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107132035271) (lf 1603340847951675428)) (node (node (lf 7896026205551489900678) (lf 3457353) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691405347) (lf 136354072559706) (lf 3691405347) (lf 3691405347)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3457393) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 999917878962077846) (lf 9372026984762365821102))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 11275477032) (lf 127005338427555) (lf 127005338427555)) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 5570207763) (lf 3522857) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 109963377180726) (lf 15906250925) (lf 15906250925)) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608667668) (lf 139653681234026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62128917192777) (lf 139104396091627)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124077) (lf 136904298930329) (lf 8892402629997261095088))) (node (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 15704662122) (lf 97318121824393) (lf 97318121824393)) (lf 954875284611965060) (lf 53332555735073)) (node (node (lf 46732801155093) (lf 3359031) (lf 46732801155093) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 131953878499386) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5167996997) (lf 8121032745)) (node (node (lf 102815008792731) (lf 3408225) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 6107619411) (lf 62129856897103)) (node (node (lf 2886000675) (lf 12483338298) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 122610245001371) (lf 8121024568))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (lf 127008023060679) (lf 811075)) (node (node (lf 47832447049751) (lf 3408193) (lf 47832447049751) (lf 47832447049751)) (node (lf 7583703085) (lf 126458065109076) (lf 7583703085) (lf 7583703085)) (lf 14832738501) (lf 136904835670185)) (node (node (lf 4093878293) (lf 3539303) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 14832803989) (lf 132507192090799)) (node (node (lf 3557105701) (lf 1105937) (lf 3557105701) (lf 3557105701)) (lf 105015911309471) (lf 123709890978005) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 16980517089) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 15436144742) (lf 56628540137507) (lf 56628540137507)) (lf 1441185969377509408) (lf 69825498701855)) (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 109963242962996) (lf 3020251173) (lf 3020251173)) (lf 128107668906181) (lf 13208364209916567371814)) (node (node (lf 31337759301653) (lf 3244363) (lf 31337759301653) (lf 31337759301653)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 119311441764505) (lf 62129856913457))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 12215001142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5167947843) (lf 140202699612375)) (node (node (lf 5570256915) (lf 3260715) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 123157516910646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 8121032807)) (node (node (lf 7969822190145161576584) (lf 3424599) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772796951) (lf 16913465464) (lf 31339772796951) (lf 31339772796951)) (lf 132505178595529) (lf 139104127639725)) (node (node (lf 6509830175) (lf 3539327) (lf 6509830175) (lf 6509830175)) (lf 4094074925) (lf 9150593986187843141784) (lf 203416228479026))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 16644186232) (lf 128105521225897) (lf 128105521225897)) (lf 47834058006599) (lf 1585320401457250336)) (node (node (lf 99516071190675) (lf 3506487) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 62129453998121)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 1744981) (lf 69826438324327)) (node (node (lf 6644129827) (lf 14630821978) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 999920078253801626) (lf 2039993))) (node (node (node (lf 253969) (lf 3473689) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 98967321215016) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3359043) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 16913170516) (lf 132503030849709) (lf 132503030849709)) (lf 1695823) (lf 1117024664621220008)) (node (node (lf 10805813403) (lf 3441003) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 1540282755446358086) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 11274616839) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833775) (lf 121510733455565) (lf 210015244501054)))) (node (node (node (node (lf 873787397950718084) (lf 139654890127584) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 16643981319) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 123157382692916) (lf 7315234853) (lf 7315234853)) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 3178833) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661834773) (lf 128658296356966) (lf 33538661834773) (lf 33538661834773)) (lf 16040845519) (lf 7584194667)) (node (node (lf 12819112095) (lf 3539315) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 136903762043081) (lf 13577312605488510795824))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 14362001425) (lf 57727649128485) (lf 57727649128485)) (lf 97926090784102505085681668) (lf 140202699579599)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 62129454243913)) (node (node (lf 50029859676187) (lf 3359067) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579116744491030) (lf 8265082710607389065360) (lf 1135037413930401964)) (node (node (lf 88521357631641) (lf 1187973) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665309) (lf 12765570287955625001034) (lf 2072789))) (node (node (node (lf 630789) (lf 3293455) (lf 630789) (lf 630789)) (node (lf 8560081976655523119240) (lf 17046839422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 15101321425)) (node (node (lf 7822230220957683957892) (lf 3440955) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 132506789404873)) (node (node (lf 120409073868947) (lf 3457381) (lf 120409073868947) (lf 120409073868947)) (lf 8120639543) (lf 1531274456545771588) (lf 69826438324271)) (node (node (lf 11476983971) (lf 15704563818) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 53332555817045) (lf 16712016057))) (node (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 116559507521576) (lf 129204227498147) (lf 129204227498147)) (lf 1646665) (lf 7315677221)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026328720) (lf 126458199326806) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7449747535) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 3178861) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 774711505958748292) (lf 12214255623) (lf 774711505958748292) (lf 774711505958748292)) (lf 1144019321196298398) (lf 139103053766813) (lf 17114718399))))) (node (node (node (node (node (lf 548899) (lf 17114833137) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 14228185172) (lf 30239321546787) (lf 30239321546787)) (lf 4228325409) (lf 53332690034767)) (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 128654135607336) (lf 129205167022243) (lf 129205167022243)) (lf 12101532530700077006856) (lf 1603340847951921188)) (node (node (lf 118209782210711) (lf 3375433) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 14832607389) (lf 3375473) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 122060287959238) (lf 9372026984762366017742))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 10200743953) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 16912908340) (lf 15906218155) (lf 15906218155)) (lf 58829979623499) (lf 130857454854310)) (node (node (lf 88520954912905) (lf 3391829) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782356) (lf 131957099724906) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 62128917192783) (lf 7584194637)) (node (node (lf 12819095703) (lf 3416479) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 119311307448473) (lf 16175145169))) (node (node (node (lf 79790579942186610048679940) (lf 3293449) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 15033573472) (lf 92919941079177) (lf 92919941079177)) (lf 918844288368394372) (lf 1843297)) (node (node (lf 46732801122323) (lf 3473717) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 7584161865)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 6107603027) (lf 62129856929871)) (node (node (lf 1008894837821472912) (lf 12080685108) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1135011022429913244) (lf 122610379350219) (lf 991336))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (node (lf 58827026571307) (lf 109961363914776) (lf 58827026571307) (lf 58827026571307)) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 47830836387863) (lf 3309887) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719401) (lf 117661971955796) (lf 3288719401) (lf 3288719401)) (lf 15906480331) (lf 136905372803273)) (node (node (lf 2214830101) (lf 3424615) (lf 2214830101) (lf 2214830101)) (lf 3825639449) (lf 14832836821) (lf 132507192090855)) (node (node (lf 3557072931) (lf 2064389) (lf 3557072931) (lf 3557072931)) (lf 69823216672815) (lf 53332555767885) (lf 16980484317)))) (node (node (node (node (lf 1597573) (lf 17114734817) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 15033171975) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969646010416) (lf 69825498701911)) (node (node (lf 1433759) (lf 3424547) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 139649252048936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668906183) (lf 1892455)) (node (node (lf 7896026205551422750854) (lf 3490121) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405331) (lf 16913219674) (lf 3691405331) (lf 3691405331)) (lf 14966989007) (lf 131407411765419)) (node (node (lf 2214846487) (lf 3482023) (lf 2214846487) (lf 2214846487)) (lf 94902964506261946789871642) (lf 122060220711062) (lf 9372026984762097385646))) (node (node (node (lf 1613957) (lf 3293443) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 12080021521) (lf 127005875298467) (lf 127005875298467)) (lf 1613893) (lf 140202833862871)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 116560447045686) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 130857387475110)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 136355548954736) (lf 103915996881045) (lf 103915996881045)) (lf 101553310987325458780586000) (lf 132507057873101)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 4094124061) (lf 136903761928345) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 3260685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 16107044881) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 1585320401457348688)) (node (node (lf 46732801187861) (lf 3408183) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 6241755211) (lf 7047028777)) (node (node (lf 120407194837147) (lf 3440993) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 5839151123) (lf 62129856897071)) (node (node (lf 3422871587) (lf 13422862408) (lf 3422871587) (lf 3422871587)) (lf 4228341815) (lf 122060556427466) (lf 8121024568))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 131951596797976) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 811043)) (node (node (lf 84022336846697872777953286) (lf 3440961) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703081) (lf 128657088397396) (lf 7583703081) (lf 7583703081)) (lf 15906480325) (lf 1117024664621465800)) (node (node (lf 6241361941) (lf 3342697) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 14295802005) (lf 140203907735783)) (node (node (lf 3557138469) (lf 1187975) (lf 3557138469) (lf 3557138469)) (lf 140200551866551) (lf 123709890977997) (lf 69826438225983)))) (node (node (node (node (lf 1335443) (lf 16712081633) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 15704580202) (lf 56628540203047) (lf 56628540203047)) (lf 1441184869865881632) (lf 69825364451415)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 116560312827956) (lf 3288703013) (lf 3288703013)) (lf 128106595131529) (lf 108202919607636519910162470)) (node (node (lf 10330428900450345598996) (lf 3293515) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339638579237) (lf 136354475212896) (lf 31339638579237) (lf 31339638579237)) (lf 16040714443) (lf 129758144315562)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 123709622509769) (lf 62129722499121))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 13422362641) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5704818755) (lf 122610245099679)) (node (node (lf 82814444134824463330082835) (lf 3309867) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 7047274569)) (node (node (lf 7969822190145161560200) (lf 3473751) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835947558) (lf 139654620758136) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 123709085556937) (lf 1135039063399416012)) (node (node (lf 6509830173) (lf 1105925) (lf 6509830173) (lf 6509830173)) (lf 4094074909) (lf 9150593986187708924056) (lf 2072825))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 2064401) (lf 128104984289417) (lf 128104984289417)) (lf 56630151028807) (lf 1585320401323032608)) (node (node (lf 99516339658901) (lf 3522871) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (lf 7315529805) (lf 66527500509225)) (node (node (lf 102815008776339) (lf 3375461) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136309) (lf 51132995624981) (lf 61030076833871)) (node (node (lf 87650737709102135901454371) (lf 15033475168) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228309039) (lf 120960977551514) (lf 16712016089))) (node (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 100066832859176) (lf 102816082665643) (lf 102816082665643)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3391811) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849705) (lf 139652204838996) (lf 132503030849705) (lf 132503030849705)) (lf 5436465227) (lf 1925227)) (node (node (lf 10537361557) (lf 3457387) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 12617996332616565440534) (lf 140203907735727)) (node (node (lf 99517413499043) (lf 11275395112) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 139103053766869) (lf 1720444884026638398)))) (node (node (node (node (lf 1089541) (lf 139654621692128) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 16644104312) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 69825364418639)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 126455917625396) (lf 7315365933) (lf 7315365933)) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 119307280507029) (lf 3211601) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 131956831289446) (lf 29140480991253) (lf 29140480991253)) (lf 8781650092566125297862) (lf 62129722712141)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 119311441666201) (lf 13577312605488242360368))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 14362484822) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 84672462880915) (lf 3309873) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 16912924726) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 62129454243881)) (node (node (lf 32437539397651) (lf 3391835) (lf 32437539397651) (lf 32437539397651)) (lf 105015777091735) (lf 8855378520966094717072) (lf 1135039063399170220)) (node (node (lf 123705863954585) (lf 10201636888) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 12765570287955625000986) (lf 2072757))) (node (node (node (lf 368669) (lf 3326223) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98530627489893313900199942) (lf 15101321377)) (node (node (lf 7822230220957885309060) (lf 3473723) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (lf 100344827939109294114947140) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 3506533) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 1531274456545771540) (lf 69826438291535)) (node (node (lf 93469629776035) (lf 16107044869) (lf 93469629776035) (lf 93469629776035)) (lf 8523341855) (lf 53332555817037) (lf 16711884985))) (node (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 117659019165736) (lf 129205167038635) (lf 129205167038635)) (lf 44535120437257) (lf 7315726373)) (node (node (lf 118209782161559) (lf 3162439) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026295952) (lf 131955757547606) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 5302214727) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 12617996332616565440534) (lf 140203773485263)) (node (node (lf 810740302977712260) (lf 12214919222) (lf 810740302977712260) (lf 810740302977712260)) (lf 1144019321196232862) (lf 9298154428528259072156) (lf 17114587327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17114833121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 14362402902) (lf 56627600613411) (lf 56627600613411)) (lf 4228259873) (lf 69825498701915)) (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147973) (lf 1603338648525766692)) (node (node (lf 6715326495144419672198) (lf 3408201) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187603) (lf 128657491050586) (lf 3557187603) (lf 3557187603)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 3408241) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424628740264) (lf 122060287959190) (lf 9372026984762366017710))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 10201735192) (lf 127005875314855) (lf 127005875314855)) (lf 13624713411) (lf 140202833862875)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 139650057355316) (lf 11879686309) (lf 11879686309)) (lf 58829174300739) (lf 1071984270166769830)) (node (node (lf 101715094446217) (lf 3424597) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363446580124630417428) (lf 136355146301546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53331750395977) (lf 7584194605)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 136904298930377) (lf 16175145137))) (node (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 15435874321) (lf 128104447402149) (lf 128104447402149)) (lf 954873085387358340) (lf 53332690051105)) (node (node (lf 29139004497941) (lf 3506485) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 7584161833)) (node (node (lf 10404368998033204142098) (lf 3342687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 5704933443) (lf 62129856929839)) (node (node (lf 2617548835) (lf 12214255621) (lf 2617548835) (lf 2617548835)) (lf 1135011022429847708) (lf 122610379350171) (lf 8121024568))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 119856968712216) (lf 58827831877675) (lf 58827831877675)) (lf 118211393167559) (lf 843875)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 7583703087) (lf 119860995244116) (lf 7583703087) (lf 7583703087)) (lf 14027432133) (lf 136905372803241)) (node (node (lf 4093911069) (lf 3457383) (lf 4093911069) (lf 4093911069)) (lf 8120639541) (lf 14832804037) (lf 140203907735787)) (node (node (lf 29140078370853) (lf 2064517) (lf 29140078370853) (lf 29140078370853)) (lf 96114251522628260181950494) (lf 53332555767837) (lf 16980484285)))) (node (node (node (node (lf 1204359) (lf 16980582641) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 15033491552) (lf 30239724199971) (lf 30239724199971)) (lf 1441185969646010400) (lf 53332690001951)) (node (node (lf 1695903) (lf 3522851) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (lf 128107132035269) (lf 61029808136231)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 126458870415456) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 130857723322570)) (node (node (lf 2080595991) (lf 3539313) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 123709622509781) (lf 1974385))) (node (node (node (lf 1105927) (lf 3326211) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 12080783412) (lf 127005875364007) (lf 127005875364007)) (lf 4899512387) (lf 123710025162911)) (node (node (lf 3422740499) (lf 3195179) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 117659958689846) (lf 15906218149) (lf 15906218149)) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 7969822190145161576596) (lf 3359063) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 16913399920) (lf 846777897163456660) (lf 846777897163456660)) (lf 101553901283135817486237712) (lf 132507057873069)) (node (node (lf 2214846489) (lf 3473791) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 9150593986187843240136) (lf 811059))) (node (node (node (lf 7379382255801213173892) (lf 3293453) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121808009) (lf 16107315312) (lf 97318121808009) (lf 97318121808009)) (lf 47833655337027) (lf 1585320401457348640)) (node (node (lf 83417800140907063963435012) (lf 3424567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 16912957498) (lf 11879702695) (lf 11879702695)) (lf 7315497035) (lf 66528037642313)) (node (node (lf 102814874558611) (lf 3473761) (lf 102814874558611) (lf 102814874558611)) (lf 3825655861) (lf 6107586627) (lf 69826572574799)) (node (node (lf 6644097059) (lf 14228168788) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 999920078253801626) (lf 2040041))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 136349643374616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 84023517438318590189256710) (lf 3522881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 131955623329876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906611405) (lf 1117024664621465768)) (node (node (lf 6241624093) (lf 3359083) (lf 6241624093) (lf 6241624093)) (lf 3825541145) (lf 990910679573102740) (lf 132507192058063)) (node (node (lf 88253503491431971867082756) (lf 10200743943) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 139103322218715) (lf 210015244632158)))) (node (node (node (node (lf 1597587) (lf 139654890193136) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 16107044871) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1597507) (lf 52232909938719)) (node (node (lf 270353) (lf 3326245) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 117659824472116) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769540) (lf 13208337187768711561254)) (node (node (lf 10330428896601853558792) (lf 3342667) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638579221) (lf 16913268832) (lf 31339638579221) (lf 31339638579221)) (lf 14966972615) (lf 130857655943338)) (node (node (lf 6375858207) (lf 3473779) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 136904298930391) (lf 13577312605488510992464))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 13422960712) (lf 1384489) (lf 1384489)) (lf 5704851525) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3457327) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 128655075131446) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 7047274537)) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 17047715966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132505178579145) (lf 1135039063399415980)) (node (node (lf 6509830169) (lf 1089543) (lf 6509830169) (lf 6509830169)) (lf 11658617006051033448476) (lf 1794139) (lf 2040021))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 2064529) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 123710025212121)) (node (node (lf 117110136316053) (lf 3359035) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 108807751488355205487591464)) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (lf 3825655849) (lf 46734814781461) (lf 61030076833839)) (node (node (lf 11208532131) (lf 15435874309) (lf 11208532131) (lf 11208532131)) (lf 4228309023) (lf 122060489179290) (lf 16712016057))) (node (node (node (lf 647185) (lf 3522841) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (lf 8486430125394151096454) (lf 7047241797)) (node (node (lf 118207768879251) (lf 3424579) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 119861129461846) (lf 132503030833321) (lf 132503030833321)) (lf 5436465223) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3506539) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 1540282755446358038) (lf 140203773485287)) (node (node (lf 99517413531813) (lf 12080021511) (lf 99517413531813) (lf 99517413531813)) (lf 860289795624386718) (lf 121510733455517) (lf 1720444884026638398)))) (node (node (node (node (lf 73733) (lf 138555110064352) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 2064391) (lf 100616656707747) (lf 100616656707747)) (lf 5570617411) (lf 69825364418591)) (node (node (lf 1319057) (lf 3309863) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 128654940913716) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 101715631349911) (lf 3244369) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339638464533) (lf 136354877866086) (lf 31339638464533) (lf 31339638464533)) (lf 1712209) (lf 62129722712109)) (node (node (lf 10671579287) (lf 3449251) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 136903762043033) (lf 13577312604388730732592))) (node (node (node (lf 1630343) (lf 3178761) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 14630469649) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111478853827) (lf 8265145767599913156766)) (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 139650191573046) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 66527500755017)) (node (node (lf 50031738724379) (lf 3440987) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 8855446076609906966672) (lf 1957999)) (node (node (lf 123705863938201) (lf 11274616837) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 12765570287955624935450) (lf 1745077))) (node (node (node (lf 630813) (lf 3522835) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217785703672605851654) (lf 15101305041)) (node (node (lf 1237015) (lf 3506491) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (lf 14027432139) (lf 136904835915977)) (node (node (lf 1286173) (lf 3539301) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 1531270608053633044) (lf 69826438291503)) (node (node (lf 1351717) (lf 16107217008) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 53332555816989) (lf 2072813))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 119858042454056) (lf 102816082649251) (lf 102816082649251)) (lf 57729796874249) (lf 7046996005)) (node (node (lf 100615985488019) (lf 3211591) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961228892078224) (lf 136353804124246) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6375989323) (lf 109411845445267746617638954)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 136901614297257) (lf 122610110881991) (lf 140203773485231)) (node (node (lf 810742502000967812) (lf 12483354682) (lf 810742502000967812) (lf 810742502000967812)) (lf 1144019320927797406) (lf 9298167940976408625308) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x214040806900ca196432188030bfd28e66188cb0925f07ac616483d85da09023e5ca390c021764042808100d2019432c86430bfe32bc51e80df170202fc63b80df147a150c051809f013a02044f68577125e20f4491855b085a1f2c0858135069a0e0c66347cb885a331400b80f5144e1f2c21b8a368f97028c04e808513da128424c86af08f231b43e54cc78f9628ac35786d5094228da662c09f013a02044f68109021a0de409a4b818a862e02661c0e70aed32e665c832499830bb43cc4cbf8a86156a65ec0a1013a0dfc62a4cbb9012293a65ccc2f117d32de4018a56996b1d0c3f74cb387961fca658c5430ab906c60d8865298eb028404e834d06c231d2657c80314a532b611686ac995708b43544ca9898e175a5f0c3d317c123be4d9840f107720ec4774ca7898e1752652c7530d21328e3a18ca18c1a1fba64fc309066d3276295879e9937028404e837f04c1326635987c4992f1d4c3494c958d961f12649c0e7079a0cda648c5e7191f151c2a48b6a991b19a439084390d05322e18487b2991319a438d86c30d05321e003889b104b268c4124849909201fa642c2950819320e05180a100d2019c3b688050e761eaa14cc299052a1052640c301066d31fe38286fd099e12b263ec1b307ae104a5f7c0cb17dd319e1d4840e98cb31943de8a2f0f6a319a63dc3670f9531e6113834a908f211c0314c77938628ba63ac25f18e7089c5194c6598ca1f445294c718a8631be065855c98cb01a4033873b18ca028c05087c30f8a1abc35986c31492293c3d5876d103131b63718375145531ae21b868298d31b243e24c679386294a632cc650fa2294c3648a370b52309c5134c658fa2318e3e28a5298c30c1c410482397aa1a0a410c8231041317e22b857298bb032c1924981886e1a0c5e9855a8ec301fc3b0885b128a260262dc26704da16f42dd813f028612ac2528b6a98b32f14342490f9342243a1e2c42709c211221e1c3c500d60f0a62bc6670cd22c7c3b28b2698ab089c12f4c538ee208ac3524c4988e63122628c4eb0891313662686c50d8e29e2627c36900860462626cadd0d9a2a1a244c587091216325bdc5fb16f5310623486a2938f1b6c35249c386ce1f224dfcbe9188226fc5f48c41138e270a625c21f068d271e5f48c410f8a271c5f480df17b2089c35989d69217263448549c386ce270a4e3c35b138d26fe1b889be98931dbc3514c47889a1ab2622c2030669310e1ef8c1098831f245f44c3f87b21fc261ec83d134e1fda61dc83d125e15ca5f4cbe913c130e63068c3787b21fca61acc1118672edc2b94933933e24ca618cb7f0ae530be4d4892e985b0bb4121495b9756255241bc95b0fe220dc4d74c2b88ae1a42614c36d0f91309e1b987c889f713e427d494786c21f2242ec947106301fc418885c924b24944d2894a984b1d743f74c2382b60e92455c83b115522964cf88a498432f0c4aa4c1f934e20f44aa8686983b1d2460dc6670d2130663338696982f199c3a486b10d25305611386a498270fb41cf4c118c1a1fca607c46b0d4530361138bd898171fbc604cbc31291301e460886e980b0b6c0494b7d96fa269a601c8c111d513ee27d87ee918326944604c018c46161a4abc9a512ad21d64a9887497ff11ac2c546998ea61a62465c8cb135223a243cc9a110f12ff60d483fe97f71fcc28387f090ab01fc0a3885510f7268c43d4bf98ae614143f74bf78e9e1fba5fac3bd073d2fce1bf834497e300940108bef8a86157a5f6c37b0689229e41b88a697d718c426085d697d31ed44f24be7978622fa5f2c227068d2f8e5b388be906720cc4b14be18c0e1fca5efc6010b0d18b62c7862d0b0d2f761bf834697b7130c2eb4bbf8bd61742464c83b1191235e45f883d11ae2efa5ecc377068d20e641c892a97af20cc4ab868697ab157c5e9c95b131a24a25e8c327179f24ac5e6c953118d2f2e4838bc9934a24925e3c687178b2e1c4624bc39352269a5e0c6330b1922764ce889c977f0ea41c74bbd907a235a5ddc02300420c9a486c83912192ee622d85730a0e1a425dbc933133e26b25dac46b0d5124064ce8900976711343484bb186f60d1a5d7c87f116725fc4594bad917e2eae4d48960975310dc3434ba78cce1a125d2c5450f652e8e15b826e972f14645cb4ba18f0614640494b9f850a1c5a5cec6690e361bf25cdc2210dc21aa25ccc7650e2d25be4d4896e972f0b7c0494b958cd21c125c9c4e50ba92e4613a83a0971f03ac0748b54971b23444b3c98d12cd2e2e1f8863d10012e260ad85d0970f20dc4ad4b8581ce0cda5c1c4370ab52e062bb855d16ff24bc5bec83d12452da600381ed16d12dee2fc807096f30f043984b778e221c5c15884e500e12dd616d81dc90932154413c063104e21225b9c7410d252dc641180c5104320840034b6f89861c525b6c0cd16d7001c5b4c063104226844234b679352232a398c7330e6201c25b2c4c116c718dc2e64b6187be1fc25afc46b0b092d7621b8ad696b711845acc4bd08552d5e3f085cc96ab084c10a8b53800e01fc41289a310a92d4642a807e969f109c3874b4d84421aa25a5c0fd0b112d2635c87c6968f11ac11386a8968b1b0c3e34b4386b61f225a0c6b90f892cfe54e86b915412cf61b88a7496770d6c1b38a8e96732ce458f86b116592ce635986c31639) (ReplayFast.packedGroup 6 0x210a488c9a3122122be4d188ae9127268c44948ad934222b244cc9a1113121964d08864911f267c4474883933e220a42dc99f10b523e64d289928847269421141d5934a07520b8c9a502e123de4d2893c91b3269446c488d9352223242fc9a910bd23c64d4893a90b323c442c40b591e202d2470c8f111c121de47888769103254c44048f592a62502479c953126d0b2e4c682ca8f67266c3d948b793321eca447c9950f6522364c887b29117265c3d944dd92321372211c8f50845220e47b8422910323e4211485f91e6108a165c8b70595075644581d490b722340ea4859911e07520b8c88102e121464418170816b217c05a407f90b601fa426c85900fd018e42880629097212c031482f909a018a003c82f000d20b64168006905720ac00348299052001a662c6cd1989256e333895a93031ad44c04b8f80662e3a5aac03516a9142e01f850a9a13004c68446998cde1a6269fc03f1a7d354e1c28d528caf1adc32b4d5d86aa1f225d0c03f174103be01980ee85df026417741b9812e06e20f7c02303dd03c601980f081db00cc0764219806a086210bc035042d086e01a821a88bb00dc22e445f806e117a21dc025087514b604d852c808f007c0234045803e0112297c09b0a5d012600f8048819f00840674cbd85423572628c0a11b0915063708cbc805b00b4628453f8146150223cc03f08f111d601f847488ef00fc23b4447805a111a028c03900a114ee051853a8a7b028c29f40d9814614f2014c02901b1036e01480da85f3028417c42fd81420bf217fc0a105fd070604f81c0838b027c0e2404d80720132027c039009d2e8e1488ba2972f00fc5cb41078076041a084c03b0211042e01d810a846300f4118410d8076043206ec02901b90bee05082fa840300ac10041c3813e070a11ac03d046908ce01e8232889300b42244445805a1112225c02d089507fe01581fe83f700ac0fd41fd805607f20fcc02b03f1357e0148d5e9a63138469843c5805a0f126c2c29f05f5360e0db8365081d36060c285ff1aff01bc1e44d7d898217326bdc4730d5935e64d387f09aef1aa41018ccb866a332c3f84d7589821de43874d738096127a6b8c4c10a3925d64c689749adf16542c24d6d809604d2461c99f118525c64d289709ad7068c1cf4d698e5a1cbc0384d6784fa0e72429c85300fd0b1e16482c70669213e0318945109d359630a854b0ae5358e3d6868298630c040738353067230c42bd4825904a001a6b0c2830739357e05c817501b535760ec81fe9ab7012c0954d5983b60e726abc73f089a1a8a6aac9a70f31354e02585ad0265354610986730d25353e3038d4d8ea61fba6a5c2850739352631988009a8f113428f849899cf1e5c4b0cce712c135162a58ae696ef147c24f4737874a0e740bb8b768e6b1cd4037873691fb268447e4d43844e0d0a6a0c30907be0e4239cc22d06950fee036806b0e710fe61fd808d07f1344635f87c49633187c3f949659a222592562ca8116262c6456282ed07a61032285c4750a1614643d54d3f87d62e5a69ec60b0ca613dc2b949818cce260269dc357061234e61e683349327264c3d94c05807a30125c1c545170534de181830115512e9621b8ba50d062e1c4cb4d35943a024a645c6670cd22c6a5c0cc8b1702330a429c9a110a534ce5e283229a63109c263495b8d22256c3414d2f8f662e042b94d2d8c063402631cd1718c534ae03f80ed10b225fc4354d2987962002693c303064534962ad8bd30d0d348e1f6834a9a43200c52d4bcb8d6210dc2408bcb0ab5347e1808b849a3b0bb43cf4d1b8d621a0a493c99f124d346617686c70f3125664cf89589a2f1ed452b4871933e21c2687cd0f135d34563dc8a2e99b7199c35b8cda9213267c4844d138cde1d4c66848d591e22352688c99f135a1fc2687c9670d2134363b28c649a17005c05d8ca89a13005c23881070b19341e21b85629a0b14ac0db865499c7204c4088ce3149d340e22b8d018ae61a444b3893499ff08843524cfd8e7e1c3a4c5c98d13152f362958480925724ac5e6832499f70f4c3f84cf98e3633ca67bcc330fdd33d6073835919860f64618833699e719a43424cf1866e2e3c19a485790ae01fa677cc090c9d31d61ba8c75145525464a989508ad7005c0ad8ca880cb01942b587b714a533b65a18a328ad7309c5138065013e027461685650ad604d2675c6af0f8933a63cb89a7934e339e4d4898499cb1d04337869098e70c04191465783d62e9a032c0650cae33946398a4e99b707ac3434c7398e6203c5294c73814202743e287c90d5e0d3436486b30d9628dc5248a2b08d6097c66d8c7299cb01943da8ce394a6338636187c4906b259441a8cdf935a1fba66ec7190d05336e051809d0f8a1f243578361093e16745134cd98d9e1f1266bc0a3013a11ac36f859b093d33560db864e99a7032c1934cd1841a1a4a667c52b0c9920ce10687b30d2620cc4c94ccd87b230dc19a8ccb935a233e4cf88ce999326b4663c99f12c933160f58323178a2ea23e5c9b11072156a2fec0fd0265019632b806900ca17fc31185fc8caf02140408cc50c86195c3e54cc580d201943f085ff0c4e17f263bc3a9072130c649b895311a52e0649889a513252dfe2a18457086e15cc5bf855a8f972e0452987cb013e02746138a27026630b61a687c89703)) (q (ReplayFast.packedGroup 6 0xc0c2e8813707a60ea41c88bbd11d20d8c2074c299c5627b46148a8914421f22614cde91c720da46148abb07be37f26f4ce310c1a184430985b71b622aec1ef835116c20ea46f44e2b9c5638dc6148a889c6f38dc71ccc2915e138de1b483d31bfb0c0c6fe4e2b9c5638d65448e3394461f22715c9ed1c5638c66d88af09c570f4c3f88e2b1c5f36c45284e2b9c5638b646189b69c571cfc30686010606236c71583b11b620e3c1c88b3314de2bfc131813701fa17442eb858d0fca17e421485110e22131a715c8ed11b6184430985b706060ea41b1840d07220b946d88a1b16a221ec0a38e15179e384a714c4df0a7528be517800f002600444a94e27831e02b40a34e258cce1adc3434e23802224f2710c0111325387e053854d0aed38763a98b1e8a4314843294e1b8a9a02b42bb4e1990fe051a194c0cd0651385e2cf8db69c2b0c0c6eb8325018a051a709c549018a1572708c96711152fe630e8bf88a0b14142b94e0f8c3a30cc6124bbb8c222eea706c3111041382e36d8c0e9c1311ac3564e078cda19ac4124e058c1a3772701cdc318de21d62a385491049192e4638875107223144858b870196010c21b8ded189e192c242443190a62d4442b8829108e370c2184e0183b60a1a6ffc8bf11822f0c60887f3160218042cf858717be03f455e4bdf919a26ac19b87f301be2f7a6fec3a91bc137ee2a18b029bf30f3455f4df7925632c26fac147072137ce07e8df18b3a11ac2c44def845a11cc6e94ded886e1b342ad87ad175137ae4298b51108e370c21c85628863151c218855a9bd30c0c50d8a511bd222fc5b38bbd066e362c05683909bd30c0c6eb8325018a286c5288d8b1bd223326c5c337058e362c0774de991b20e4442a838e977713ec326423b935a230c1d78dd706062eec4d9883b135623641e983a91bb610341c8838f1a4e0c94172823b039203143e28147143622ce43e887f105222cc6f182709bcf10dc3454baf828e2ebc1384de5840627c26f1c5470cea223a6f0c0cb1b06300c1924ddf84f61c426eec5430aed376e1d481b3081d37662a1888e9baf0c0c1d88dd5819a0c92628c9b3107626ac46c89ad11860c0c1e983a907220e3c192840d0152051c15b8c509ba7004c007803c872721ec4578271072602a40a34dd1808612126e7c7250a521e5a6e6c1eb0d15215616188549b97144c6984dc98d961f1a65ec5e11979371e3b286a29b8b23844d94dc38bce179441343af86060eba2abc3270f5a155c3434dc18e922d825e8c0cb17a231ba6dfc5470a922082293c5e50a4d36f63668ba88aa315444144dbb8e52018c4be4db9948e284442445938b2636de07e85869b6b082c1038b529b671774293c5270c9936c61b587c89b5f2a246ce8b2c9b5b0bb42064dab81fa0d121d7c3af1b53079c1914241848609040e3821a9b4f0bb43ce4da5924a156a6d1cbb70fdd368641d89b29b3f0c241ab83349b3b0bb41b1840c9b3719bc3a98d9991f2365e4d587ee9b2b1c7c4134d9387c60f844244d918136025c3294a419482004c0078011126d363e18188f89b1b20a443e4d8b90d2215a4eac9d51b1323e44d54d87806e13f422f8007120536162f28cbd8872156a64bc82912252f9e1e989b717ce1fca628c87b16a130762a5857694470dc41b38a72944328841af836b151d2886539835514e926de1d489b6943b0c2419a4a1984ee1c4a50ac63b0c7a004a509c50d0a2e127a507c2850e6d282e29485251091281e16c82dd03b9281611586ac94070a146b4871093ff35a438749fd8db61a8a4fcc03f00761622085c1a7021527d6286853e93e319bc64b49df93be27b61e987f293d7275455c8cb5156d27a63a086fa93cf068c0ae49df986e2aa24edc6690d0527561ef87f293a7023432149d18116021c32149cf8f421e8c38749b9834e0422027c09d009d019603285f3137127360818344939701b40ae49bd807e00f435649bb8e1e26a439e41f983b207e2368c6d10f8d26e62e285f7135201c24dbc30306c607ac19149b5898610aa4d4c70f054a1c5a4d2c1b706de10520fcc2a103f1268e465840c934307a45d3499f8d62307200dc9df003526764e8899e9337273c4ce49999392266a4cbc9e7133126564ea89969327278c4ca499193d2264a4c6c9db132125fe4e6898c92a727144bf4945937a254a4a0c9d9128924f64e089409277272c49e493793a624ea48cc9bb126d239e4dc89188073009c01c402f936e00ba00ec01d11cd024e0158cbc80a30b34628404f804e0142026c02700990126013804e806302540184045812a0112023c095009100c60188046808b00c4022404980620122009c013012500460088092801f003c049401b9432006a4cfca0700352676502801a933727f400d49999442006a4cbca0f0035265650e801a9327288c00d4991942a006a4c6ca03003525fe4fc801a92a727c400d49459426006a4a0c9f5003524f64ff801a9277282c00d493793da006a48cc9eb00350226044801a810f021c00d403f807e006a01ec03d003500e601c801a805f00bc00d48e7936a006a045c08b003500ee01d801a80c7239c031400791ce001a44bc8e7112d01fe4a2807e905b25144164915928a2452422c945108921364bf884c905f25fc417482b92fe20aa414c99d105122564ce889490d326744344843933a) (ReplayFast.packedGroup 6 0x3c3e3dc89e2987326b461c4f0d85da3c2e295879c9e131f740954da9876636a2783c3ef073932161d98c8506453c1642c83b304e51aae11286aa816b031405a4f038ece207a77fc00d0016002477f4f018dba1a926aec009001a002c6ae89e31dff1ed44cb4ea386020d3c7514efd85060e9277dcd0f00893be628186909def2d1400d4ef585aa1c42779c89d04313bc616f83fe9ddf0a0c1f783a49ddb0c041a783d701d60cda6eac3b51ba9319e1a783cd18cd3bae3a187f09dd310d44144e79904a39e26aecd5d13913b9e40889968c97032c3254e6583d61b347324ee584621ab247dc75910a510ee47d883f0062032c21d4ee38a221ab2770c39d05aa0a2276fc6070fe616f41e58137073d238e41788e29dbb199c6974edb866e3b665f183248837106c2564ed79202117a76ac0eb0aed3b460ac8ed10bad3b4e0ac85d09da31c341d24e918d8e3a42419c7410cde20ca6edc3d11bb5059e2098167081905be26884d3197d05a60b5840f02d20594658416b82de05ac6584ecf8b3a161a766c1e510e93b2e17382c70f3133de30e8cf69d93180c6674ec785061c42762c3d906693b0e3b28e0a9d8336fc44881ee9d7f19ac33688208c9707ac32583269ccb10dc5d483270f5a399275ec45719c932e62a180cb1972330a747c1eb0d8e0bb474788ed08193aee0db8c711d7324943274eb7886e07ac6924eb59006265a759c439086a2daa758c5130ba93abe0d083f69d5b04ac755c19d038533ce0f68cf29d5301b4035873a9d4f1b942504ea588b2116c5a94ea3879a0cdc750c8d50f653a7e2a180cb125724ac2af4e9d884a11e274dc39f05460e9274cc2bf039609ba74bc6c70cd21d0c3418e959a323a4e4ab89869d2319a47308cf89d1f256446186851d1b1ebc1914e8b87da0e72744ce610d0526565228011001e2652743c5d10bae061427180709d0b19b4182888e96d307945b44e838cda0c1447c4e8186f60d0a73fc037104e39e25e7c325179e157273ec63b0f02200273dc19f020d39e6281819716a10ce619b82c5067103060608307064939de025849c96e719bc5b94e758022004c01d4e738c323092738c7650d4939be2a285bc85270724149827099ef1d3c2298cf6875f26b44998ddc83272b141d7819310222a2a736c55f1cd720e445b4c5d85ce1032368c36518b9064e1d78303158a1b444088a1f14aa2cbc1e983a906c6064a734c487084a111242ec6c719f1188642e86208da30ebc56288110da22cba733c4290a2211d2368c3630da138de4998e3699f307ac67c4e65979e157a1d7c3af15122a1c5118b449cc718bc3158dd2991332246d6cc211969064e0c98dac9cc32e1c4454e5f813602643ce4e5d8ea21fc272dc66f11f13966031892086530c0c1d8832896e32dc44234e5788721c946e64e4d8cd236be38d86828da30f4c6d68da10fe50ebe72683d306c626dc46088eb0da236ba0c9c8ed11d623a446188d917860ebc693839103260e3a6d6c3a91b5939366d88b2c9c8316545af4daf875236ba71bc4570d221eb42b94e359266249c6ee8111196138563e28aa2958b2b1455287b51c2938c6392879e9c5b0dbc0db84129c2b2b145518a23158a1f245514dff8ce6081c3494dfd884e13842224ac583c22cdc3da8ac49a1f210c4254b0996121202562c1e1151a36c459a46758a8a156a172c675105108ee0da816d0c9d078611d82e503c22c5a540ce4103712836461832483c32a045218a0d06060e2c4078b1307a60ea41b18ac511da23ac47488c311b22f0c1d78d2707220e3c3f9819397f61fc40f0819305862d443a18e3098a31d7422a8d0f1849282e04d8a0a961330bc4824a0986ca37f24eec131026605ec0e142e584760b943da8a8a85cb08ec1818e3705ca287c52a8af307a60ea41b18dfd14e22f9c30386130c2218345808dff1c6a167c6eb8abd18a22d845ef88d910a922ce2a1857287271b7c60742e58606203c17288b307a60ea41b182ed081a23b447588e9118623645e183251a4e0ebc1c887f30fe22fec0b081e10326181c3a88743141228fc1c98b5091672c243038be685cb16dc7168e4d135a26ac4d988d91076390c461830315de285c4ee83d307520d8c6ed840d064a349c1c8838f075e0b9405481e111663852726c5b7060639344f6861307a60ea41b182ed0fe210343a8874311da23ac46188d9075e0c946938391071e02a40b081e1175d39362db830315de285c5268a6d07a60ea41b187f318221fc45fd860115fa385c2cf8ab917be230446c8dd710a938b671688ed1c99395638787e50b99394e2cd8b5e9c870f4c6cec3a91b3938de3db823a9c6b18043068e17160137a672185cc847738d47198a8906c608ea614c5e7019a32c211dce33151208ec6f48be6847730a471b8e3315122bc42db823a9ca311c44c94e379c6e38ea723c5df1c8d393e3348b269c9b0f4c725c3a91b0539262958ccf02d2194a723c13f0b7913362de84cd0b85391622f857c9c87068c2ea4e41909a222271fc65309a6193a71ec22f0d5938e6251870e805305d405c8028985330a471c8e3b8f762cca71ccc291c6f1eec6d88a8a985330a471acb151b622a0242ac303064a0e441c780c503262152614cc2913da37a63038a7f1b622c2a614cc2913da37a471a4e31915e09c2715c83b082537a632386010bb2))) (q (q (ReplayFast.packedGroup 6 0x2edc6084a2b81fa0de41a34a2781960d4c192498f8c223092471c475169901a61ec8f5280cf019c52d8cb700d10ede47183b693072ecc24c49478f1e207a06bc2850e2101a652987c514a601a451386af0d661b2c06b40819792255c0404763843e0d0a1bac3cd193d0db62e5839e81471edc40f406980d2295a04ec6eb094101a60338a5b195e29240518a530ec628dc03486e314560dd404e40819ac6156a034c0a314a602043b18a3700ce296c0878c7500d21db464d40a39a2a019c52d8cd700ce296c4a3877701021d8c51b810f0f860db4034809d8db6326a034cce30146027403486a3181e11942d884490941251e0408763146e019c52d898314a60db44a38a2b0dc6320c64d49838146027403486df18ca318c250494786d23722040c763146e1edc529894701020dcc1138dc91455251e3db8a53128e28ca3b1ca570ec6294c0338d208ec71d8c1b987cc8ec7019c52d86c90d8a32ec52945418cda071c342408593061d8a041cc87042d02060408a5318da019c52d89c7149e33b4040c06714b6271c5278ce3148a020c04080850a821b7c51586a505da1b1c39f877714961c6c3cc8989131e256441d8e2d07960d0c1bd8cf9145d33b65a28a5299af32dc5294c9b968a293a4e3c76d138d318e24f842508910dbe366804306de06dc176852b0ca625344a788a51212262c1218dd10d0232725a3c1091ed1292664c8a48947b136c26a8654852f0a5c17745218c221482050c613013f0f743f9406799da318c3578067147a345c52986cb0d661b0c04f8a2b1492293c6868c1480cf1abc03380a1168e294c66b8a490d6e28ac1bf8c9b1f1607fa66bcb4714a6150466b8a2b0d9a28da5a3c6af0d961acc3648a2b14922d1c51b40a18d5e028404e87b914a61b2c3598a2b14920ddc62a4f938cce1a4a7c8c20103b93e3e1c081089f1b1c9c4234f8587b2199c35b820d12ca1a4a6bcc7431af23462676cf85149e33b4529880f14ad3e2e050809d04c2075c12f4f898c0e30da7c3c42908ed3e163c78ce30fd6345c40e4c39926630e2636cc6d18e93e0e1808324832b1fcc0ca85769f03187c5a84e8785ce3a1a06bca4914562d0c06b8a329eff229412140e581ca187c2bb45058a0e14125fccc2f17862fe2671cce314ad13e627c85070f2d3df61ec8b849ef7130c2e6424d8d5a1a8c12686f28813102464e47958f2a194a7bcc34b049a0d126c1c3cb1b053dde0ad83a29cb339642974f75923a14ba7b9c5431a0531ae3628c6a9d3b056c2ea4e938a5610dc3cb8e930d05035e050809d044e0df412f40b784061aa204fc0d7146e3a7452485710142027c04e808119d61f143e486d5069a31d45158a2704be04d40998227016d3dc609a8133016f02dc08649198e7e1a8a06bcceb1d3a29242b880a3013a01a424f84a1084a11243e480a1013e02740418081010a0d3463a8a27026604d405b810d01ae24641168a2f04be0dac5154e9d8ae21f1434680a3013a021435786bf146e127c74e84a09edf227c10b4c598d9a07ac62c89b69edb0ef41ce4f6b8e361bea7b4c3471e260d127b3c2850e290eee1dc83bb00e1260e418898296eb1c1c1578b750e6d39761f7877f10010aee15d8e5c9ecb0c1c5b54f6391ea26c2635c71b18d51546277818500e1153e2a785509ec323dc2dd8e6f0fe614040c880a902c20b24426885716a221fc4148e07028a0c3c47c4e8d92b2230c74686869ebf1b747aec2250d493d6e5198011001e004c4cc4f59804a008c3454f5788ca00fa758ceb10ba13d560668f51124a32c24a2ca270022004c00789449dbb0c0476e4f5386020d3c19a4f51836a179c3274e8785d62122004c0091d0d398e0048e629ceb002473a4def801237ba6e9c0091ba5280e0048a02941f00245074089801202224e8c00913a127fe00489fe80cb002403240878012021a01dc0090075022e004808a807b002401e49f9801227e201fc009007d26f600489bc8e6f002439b4d69801235a25bdc00916f501c600480708e6300243984b7980122de2701c0cb036e3cf479981191c0621040234f4f830a05e41d04f4d8c2a1fba7a5c5a502593d2627084c49e8f05dc0ae42a185420a1a7a2c0090e7e1d244de89409e87187c1ee87f496d310e421a8b689e8315e428185769e7f07a40f18b6a82d7150c2af81eb1e7a10d4193832b0f5e0c1c0b5868510520a744254f3d83ca0c141934f3b8a863ce60658bd49d8f1dec7634f37833e042279ac6dd18292f56366843717aa3992799c3b303da0caa798c6350b0d3cbe23b858c8c2f039430b8ddc9e5b0f4c7944f2b820a0d2a77ac23305ba3bd2006c54b001939960f58e650f5e2ea2794c7530fe110be217866b0d0d3c9e171840c9dff080c12e40278f520982006c6150aed002e0db811480130034004800b1dfe009a792c73f0e213c8e6ea8846938b037c4e249e387ba21224ecc6150fe5009e0138992938b0f2c1a249c18a96180c2bb40278f92009c77f89e2805713043b4870e804f0d344e28027005632644ec8c951382089c675825c9e43173478fc51b0e1d3c763be863710013c6e16882fa9e331e844004f1781fa16646004f1587da2002789c2db04653c46119834a9e1f0b1415c840c9abb0c342a488f88f2b1e5420a49c981ce37724e2cf111aba27144e4835b1e1d3c466ae89c50f92) (ReplayFast.packedGroup 6 0x3c163dc87b515491d863a98f848a032f0c47887f30fde16ec16485010ec13b7611581dc9db31f3c3524ebd886e115c75cc6b512b53a962a189809d472a441848a8e9d2f138c2634e938c06193273dc1eb14ed39de1a7836314e938460d283f69ba7175c2e6817902b933f603585fe99e302ec0ae4bcd8d8a10dc5e64b6d8d6a1ac456e485f80ce003c73a479185ae1c5a2bec6671a3505ae3db87b50f722c845798aa513ca287c52a866710162c5c40487cf0fa22cbc358816b0afa2c3442f8ae1086e14ac3c88b010b0a113463684810b9a241c2ec8957179202045e58ba91c26158c393872516d7151c0f28b6c90bf1ed43db880b10122c840b58b170f9e1f44597857d161a1e5435e87b9092e128442f8511085211e42c38cfd0ba2067c05d8db900722dac036806f02ba0f246784b6b833e36e405d84c70efe20045b583ef0e7a01ac0ae4cfd8fa2161c3da8809162e1ee455287b715e61f0c27185ff098e01ac39e8b6b0ff61dfc3868f4f1b722b3c08280fb07520c0c5d98a71069e0f346f04b6b90021c440d282d71b71217e2268b210d622c5c5528af30bae17342ec8d8102f217fc2778b6b0a32374c3878b0116521d0438d8ce512b6258c21a8bc910bd2dae5b5858708c6067c05d8db902ba00e4678c3ef196309fc1ce4b6b889a2c843588667160211e420b885f12462eac672869119fa2ca242fc54300821ac43338a55143e27946378cb1197e384c53880cd16d2012c54582ed06c6090c4508bab185e1a5c2b98bb90c1e32ea3cac53d0bae17340bc84e90bfd14f628484df0a791e462a186b10cce115c21b852b09022f2c48389050bb2179c2f2895717921734343855f094607940f680c510be2daa35ec3c50bae17340bc84eb0bfd15f63da86b10f722a943db8af30bb615f42c28b010c062dfc75d8ae114e21af44918929179230bc5c3894b1382193c32680df035a147c6a98497151610b466d46bd9d7629c47aa8a55143e32fc709842d16d2127424b80410096147c545864d05da0d8c7bf894c8afb15142ed86b10cce295450f844d0afa2af435e8b010c063d546808573126224cc4ab8bc9129a32fc709864d16d21e445d346bd8a8a176c2c38db701be1e522bec44d0a8a176c3588667143e2794180834f125e2ca42be880107961af467886030c122c042c380df1d460cdc56788cd11a2233c1f788c112ce23b46dc8dd50d2232146e9874d14162f2c5704cf18cce0c0435e83cb069e15142ed8a55143e27946788b010b0e037c7518337159e234c1f789511b72333c6e98ae099e315142ed86b10cce34042b9874b126224e45e488d5197e2c2621a8cf08d7b15140d285871602180c697457d889a15142ed873f0a321dfc3488db912c625a45e488f318de29c42be8603160203ec2c3457d8afa161c2b98b008afb037c07d857d160105ae3da8809165e1ac43e887d30f9e2c5c33387b9154a1edc57987c30c021ff43fc816b0c7618cc31e8db9161a176c2a286bd068a16245d9844d060221dc538888d129223a445f8ccf15c224bc5948737159e26dc6338a8b035a354a497ce1119c921de0db8eb918dd1af62a285db01be160c35e879594e231bc527800a8d7b151435886671b562ecc1808ea3159e1cdc59487410e36343435e8e8915c22a2c2168e7682d718043da8b2f0d622c5c33387b9154a1edc5798b0116122b8473d80df034e37744988935127224cc4ab8bc91182229c43b883b129a3d440058a711d2605ac49781ad038605f43278173073e1564567868307521e52749c34f06c62af454583430096088c5098db8925f05ac05f8d6d026a2a2c020892e82d7069c580854314aa287c4f2855d0abe3cf479985db0bca10d4586816b108e18dc54588211b7202940868e8f84460d0a005c0cb06ca002a73dc7b50f6e2bcc597860114aa287c4f287b9154a1f0c1a283d7176539960e181c502f6012c098473780ce0a0c39b4e5783020f221ebc34f0602150c35886671dba1ecc44588f91c02116c22c88c912ce24c41e683d507ae377442b807f01d22e3c41488b51f2607943a08f05064538062a18d2f0f66116c22c88d519e12c262a186b108ae10dc2958b0918bd374e31d8dc988ce16125c2ced9170936e603380110026003c4cb4db5893a127c27384489b5328245384d87834a2e5a6b1c04b04bd348616e8a569a3f04142c34a5780ce295a419c0670c7a2854008800f1eb600f401d834a8d7b1af44194193846e064a325c3690c95345e38d8e9699af1fac66b41e18626078268ac3591ef932e61808cb899e70d4c68f47878e4633ca3c2c78501221e1a686c6c51d2533e61b18e8e83271fac0c94ced8d9a3992325c6cd0c95339e0118f3e96d3008c5b44ce3806e3a9266bc313032507863f581e0997700d46da4cb986a632e265bc9d71b7132be3348f6a994b0d8c6d44c9f8d8e395a4d0c6b71341326e20e8d86990f19bc6524c6b8cd231aa641c7711ebd31d63bb86ac98e70b547004c6d8a223e1a150c1d90541319605d8e7a9283019c008800f00262502620cc411809318e05d8f36980b019c0078013002226f25d9cabd0f6a2aea5a6ca89044e2c7a52dc0671809295e0088dd294a72bcc59b8e051601293e43b892c94970f7c50e4a49869e31ca522cbc9197d28de29586bb0e82339c75e4a3387da0d0a2bdc60d0af6)) (q (ReplayFast.packedGroup 6 0x111475885a10b0a1efc2b684950736054c332810d00e20704098838704a609441595059951e2a8482bc35b168941563dd8448a0a70f040385051869a0d541a38f5aa09f054c0c083a296ab2d5419a504d89de1c3a825c071097627fa824c2db07fd411e0cf80bb0219411638d86691d11410e10587570d2540860089020925f19bc4974b6b9752384c2b18b6b0ab541067588d310ba940fe3b4876b10bd3e2e0f98f8a9df71ddc40048e5836a06dc77d43e791ca0f9a81ec2db046140ce1e2849aa04718f431d8a56a027217438d8e948547068c1d28d6b05460a22419d0130c761ff43fc8833045e0d2c81185831409404e8098015203a40cc1f983f5202940ce80e88010d423eba809d013100240b439c902f0b19404e1f983f50ff6404c80a8c05011640cc81dc3410d5940e62ed8c6ea06f088c1a4503186fa40c281ac6e31fc940ae80e863d205540ce009846d142903fe1fa80ff06953f963c08fe4a0630fd407c83489e031db4780502f88e200fa816c105201140ae80e863b001d408e795834b1f5e4024811803a9e570fd4795502986fa013c0964d3f88e634fc1f483eb1809409e69086a8a04b1ab43b787710021408e23886aca043003c0098990a03f1c6c74a8684a03b040c2c6501b8ef61de442f50198ede1dc442f4895912a212a80bc63d020a1a842c640c98192282a1bbc3771a8540562388473001e00fa809c22d00221e046bd499d8026003c008899ca023097c12e82a705f5403e1bb8e8ea01b1a941178c40a01708bc1f98342a0131e043c1885e942b28542c64663826204ac0b9866303853ece3148fb2a00f0bd43d54c0b9816194247dc75b11f540163d387a30565400e2e885cd02a612ec0384c03881a300c191500187020dfc0264d67877e359a530c37306b629826d2c5db086e36947494fff98fa282a41ac753106a27c2716c2ed1c590a0614080109ffb1b8c23a4ffb87820efc0384849894a21227fcc3d9155d3fde11683fe9feb0fb4519880106960df44dc4ff38e8620da7f8c39b1f7d3fbe3b4876b001d3fb6387871505b21da471145518d661b2c541406780ce1542004c0670011398e0338e629ceb019c73a4def80ce37ba501c0671405283e0338a0e93ff019c4ff401180ce0042007c067001d004e0338012942b019c50a4d3f80ce34fa6b4c0671ad12dee0338b7a9743019c5d0404d80ce0132024c06700912e5e0338b9680e3019c038473180ce1cc25bcc06716f13fae2a3854916a93fa6033839d073e09f40a980709fcf1b6c3b78fe588d21a9a7f1c06714ae003c0098011007e1a9a7f0c76d138e1a8c2348a5a8bfb0df42fe4fdf80ce17dc2f9807096930d9c5a4411f8686047c1a54fdd909604e442b4fdb855a07fa7ecc37d1b5503061b280c09c43019c0098e209a6b019c31b86391a693f5e4128827060a329272cc3d9066d0eee03383ba878f06141e3423b8c9a08ec72c4fd580ce1b7c24d84970b5a01327e9c0670e621c427e8c5850b1a16740834e2380ce004c7114d8780ce0d1c3548d870d493f3e3e18fcd96721f127e5c5151f93175c5e085cd1f8f05e46784d6b835235aa200c351041a1adc33381eb0d0e25544af8b671156232419a823f08020c8a7e2c7f51f8733247c94fc18e2a1c3c16c82869f7f0b5c1434fbd92ce26bc3a48ca09f73144421484c4897f006425f82889f67019c25d80710be205342e84fb18dc21a925dac6e317693ebe081834a9f4f1e0c4004cf1833e33c27d2c15307451b563748d6286c33c1455187c51f56019c1b082df0daa2a5c7828aa30f8a1abc3e48fa5172e28bc28d8c490b0a2a7435f8a930b3a2cfa7d2c34d1e0a2a8c0d481a50b0e16341b98a5f0b3a2a4c35f8a9d0d420d1c7d9436186c21b5454b8f0515461f143e48fa5153a1afc3608a9314e62cfc1a6859d00960d6c5478db701fa06a473281329f4b3c1455187c50d5e3e9c3e443618daa2a5c7828aa30f8a1abc3e483611f5d2cfe1b98a5e86c3019c59f8aa11e0a2a8c16f8fa506c22a7435f8a930b2a16146c3858686c30b7c7d2834d1e0a2a8c3b78a2f034a161c2c685990d42297c1a38361151d2cfe3578f0515461e3c3678b3f1526303c2ca82df1f4a2d7a36acf0515461f143e48fb11f722a7436a8a9b154a3c1455186c310262a8236ac73f0d5e3c1455186d5154e0f2c30687f5135a24cc55287bb152a150c70286c30d9615cc5508a73089a1d943548a9f044e19a45478333111d3eee0d481a10ba13ee67828fb799322a8a61ac54318693e9e7d38c1514453ed65518fb386b62a3a7d8cf0515461f243e286af1f5f0d6c5118a8f182a3eb664c8a9c9f571b0c5504fa999c22a827d3ca8f1e0a0d6c5514e159d3222b442346d58ff63c1455186d507ea3e9a36ace150daa28ba70acf0515460fcc7d346d59c2a1b547828aa31f4f2d0c54746d59e0a2a8c36a86b315391b563578f0515461a8c60a846914e61b545494e159e0a38527d2c62b0c5e28ba7d1c101010d3e860d280bc9f3f0e146b64e298a1238a27cec3df06120cea079c0f3010d3e6e1bf8d429f33055c39c80869f2f069c0d483449f2b166c6364f8b844209727c3c10102ae02f27bfc5970b093ae621b8eb89efb08bc3524f6b91f226ac3fb4f5f8a2e296a79fc7cf0d453cde156839c96eb019c26184bb02a6056c0388b750111) (ReplayFast.packedGroup 6 0x1122128c4eb089637f422285f70bae005c12850cb8f8a34d282fc6ad1915328e651856703f5415e04781a11a62175a651c1fb0fc2328a7c8c95d10721f145788cbf15fd328e0fd84eb089600b41e2842d0d5e415c86581a91f22004c83a86250c621b946514f918c020f2c3578f910dca417a837d06f15053e4604881a91f22196432150cb83f6424e01683c5002e1ffe3ff85d6a0af005c3ff87fd0bad3efe4ab90568fff05e4128c1a102b907ee3ff87bb0ffe3eec7df90932196430c0fd8251219a10fc4cb50cd9bfa17541cd8714a1273eec7df81fb04a23dec5c490030b9a09f46fe90930e22022404586af21a64332849c1fb1f7e400c13e87fb0e211ffe7df81fb04a20f148498e9d0b9a434438787ff0a36004c357844701164314869c6e50dbe1e32868c2df169e02227dfcfbb03f642641fe8fbb03f609443fe90990ba235f40ae806b1f7e1c443fd83fca19f06a48674d7d9afa003a867c7fd07f943363e28e20a19742640fd4a0d941a26b2864c2df0e1d431e6648f28a18b1f144c950b9971242e42e650c3801e144c74e4d1396522af45908d13151543062c685850b3e319285fca2119ad42ce3c58c04a103161c859858499af2b3459a8cd71545330e5668aa306060e42561cacf166e335c5524a63a1022b0c6618a6298ef0c0c63b50bd825a0cf409a508981220fda0fdd08903f542ee3a987f6a17334c4213808a9cf739ec54850b788ae256a85ac6310026003c4fc50b3820642c6236803ea15f10b483050ab890e109423a507f81760422838cb290ea62c824dfcacd168a2b2a0fdc7cf078a26fc128842d0d5e07ec2e687fd0c02424c40e862520fe41720fdc1fb078a42542e687fd0c021ef44df909304a21e843d3881307fe42ac00985d50c620e6c1cb81531abe070c1b09071087a1ba403890ad83fa0aca838d07b0d5e16bc8568c8b1a2334443e2907115e22c9c56f8aff0ea63dca688cb351646344457150ad8d5e1b74356804f068204b483b8af115be2a2457f8a6f1e770d8c79d50ab878a111c24985d502b642a64fc89d0a12f1b84772507f8026003c710898d1912006a4dfc1fb078a424c83d83cb085a1abc04882df05b60fbc1f485cd0c0242543de87b506c21ab464590a51b5e180483d86af1026190c83f80df006626fc2c48493089613243e38a5115e22cd45938abb163e0c047949097106a366c4d68787042636fc4618f22a14b0d9c1a78abaa0ff417483f909f919e1f1c6408abaa12b1abc3e7907483f70f1484981fb07fa0f148498b63212a272e009800f13961122651cb290cd2328a0fdd09f0f6a02341e282510baa427c2e687fd07f24244249860105b60b7c048907b079610b435781fb214a322c6d7d05d0fe626b44ac87c5164e36bc59650a782ee33c2852d07b0d5907ee84686af0dd2204c3218589067a33c4035817703f60cbc850cac50f8a2b3284fc3c50baa173484f90a0a147150c748508d81724232850c3c50baa17343fe808d212218041e5842d0d5e205c82fc6df20bd427e0469091092a124c16d86e50d5e1ff459983f91032188c32e87c7069a0d1c05d8109211a04d2848c4470896005c4e544e7891e139c225507b890e1094223425184a21edc83d82509f23188c40c4eb184fe077268bc3ef07e20042128d0911d6200641e5842d0d5e11241e2844700da01bc7b38493092a17340d4801114b609fc1f78d1704a21bac372909b0f7a3e4284dc60120bf322c59b87f3135a256482bc68319eb2ca438d8b2e84a306a400883e907de09fc52d86011ece005435790790f7a036c0ee820104a21ba484d810d0262417c82c9057213a2bfc55d8a6f0a860c0467a509d94c21f1a84dc6231039415e59a8b3120ae2afa68bc6af0db61b7c371905d0f8a2cb45448d17164d41be8378b1ca1330b7c16b8710a123006422483c500da424284bc95517861fcc3e38b34a12b1ff42e75091a122424e0d481a10b9d424600a815d0ba9423e047809107f942360ba815ca1172b145674eb19d6242263dd87b720f1421e098813302f6036a842c66f0d25420e577854315f942065618543158141f624984870b093ac67588091011e006400a8449078a01b40ae83fd0ba718dc2e94eb19d621edc83e507f935a1fca83ed07b1d61288651087c6a0f71eec83cc6af20e941ce83b8b32983f322c60f87c51c3b38745934eb19d62006483986e5088d41de51187cca0e73ac400c86af08920f14223806f0db61ba48394c1f983e1fc2839cf670baa17341cd86010c6e41cc0ee82010f7a41d63e28b32a0e70f2c101905d20e23f143a987c5164d41c63e28b1ea0bb1f1459a4eb1a0ba1edc758506d96422a2c55e8aa508030c04200506b966e2c043068b169d63417475880190d5e11241e2844700de139c24386df0dd641b4835506f9a2e2c6a651cb2f166e2c045948b170e361a0c6108ca2a0db3d9c2ea839b20da1ee4100506d8c02077410187b5166e2ca441a8b20a0d73d9c3c2851ca0d32bfc3068b14a0cf2a1c5968db1154141966108682a0bb3ac48318eb10032417440b50638c4a2072830cb2f166e2ccc6448b28a0bf2bd45768aef19122bc2758c0190c6e417475887b70c6e0f142e6505d8b9a12cc82a505b8f76111a758d05b072e3ac282cd0591545416e31b83ed011e006400a881f0b9a12cc2888509078a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f1a883c5431a492f1e56787b916422a2c552866703d62f1c4db436b86d61f1a69dc20d1a75441607c885ea1cf188c2e64d139a26332487350bd8686046c1a54ac98fe62b2485e4acb94ae217c1a44ac98ea6438a4f5c9eb15962b22881c0bb007537e66fc8ad0a20341a459a4dfb9bf62bd2565ccb515953c862608f209e3f130478f50fb86ce2a9a853c6230ba2429c2c550f1a1de18a487885d0a1df130431285cc8ad31c4469085690f1942fe2e885d50c6e34c21c6c38d177a2412851c00f02a243ea82bc2290695225644a81ee94c70f3455647cd86122aea1ebcc0505ff28144de410ba0f2415c08587cd1bd107165318aa88217042c83c87bb20ae0f140e285cc821741e482b810b03f610b435790ef0c020bfc31386250c4634c42ea87bb07ae36be3778c8b213e41746d790a307be2b345648c8915950f5e3578449088e272c03686e319e21ef487690be85ff41e482b90ef021607ec35782ff0dde1eec1e285d5103a1eec30086370c66427c3de83d6a1ff32e453743d7a0b21f144f08a1b14a22c7c5d98aff15e20f5c59650a3956e2aec6448ab885ff0bfc085881c85ff41e482b90ef021607ec31b86331a6217543dd90ab0d5e112422389cb00de1b8c3c182ff140a0a2c170822f0f7a1e9c82c87c5164e2a2457f8af121462cb287ec70f05b21c5287dc27700e107160168449078a01b403781c494331dfc50c50f9823e022287bcb0115e62a945f78a70a1eb07c40ee50f1811a1e340c342778efe09dc38850eb82ae021a84fd0eb20ff088c1a1834b06fa41fa82dc783044a1ab281fc8011e2217327f7c6230b093f0685290589e2314546984e758c4e207a58dc6e920b508d646c838c8217042c82b82350f7611241e2806d0b9a17546f4870f1fde279a32ec3d915510a066e2838e823f0a04388410b8216047c58d8818823f08d408f90df0dd201b403784e121c207162ea89e7002a3f0208fc10b046a07ec0e286db023e1e841afcde90976061c73a85d0830f05340ab835f00e1047e08f873f0ed63fbc3b48d21207e4084711894106963e147ad411f8e1e1c4426084bb078a0a043df856d0786047c044827700e220640a885d10cba061a73ac629103136c66648cfa98cf173487a85d4838b37f437887650e1d042e3b0810a823f003c7118e211b6228ba085c11f03f608d47888493090e435c40686e9092a1d9c357870f1e320f1431c85cb0f7e15b41e18387038a3dc40c3810b209602f46ef90f112a507161c381ad038a04c406f8a21159a2a2455d8aa3079a0d5c633909f11d90d7e6ef8086823f07ec11a835f1e2220343748b650ece3c6431c89cf0e220f142e587bf0ada0f0c08f904b1bbe09dc77a800f1cea0d2a08fc06b030e31cc08f81c4a1e324f46d889929e2308d43b38dfd0e1d3a8e5808b2118be2b823d3cd371d450d7e36d8dfd139d08d683c881320f2415c87790f109261eec224806f078a175403689e7002a0a2c36d848f19161ba4243860103f61abc788823506be1e9c3de8a211546278450d8a51159a2a2455d8b1f15fe2bc469b835107be38023d3c1a30c622d3c3d087a69e23415c3dd83c50baa112403689e7002a068c67885890c86024478850f583464232879c7bd158943c682d9078a1df17343e6c7bb07890d7e59a8a8d157e0d7c3e650ed845e0d2a875c00f1cea295c1a550e9959e0f7c55e50e7959e2c845948abd0ea62d8273dcac91cf619a434350e58b1e3002871c3d3158d43866fe844509d61732867c3d3159d42f61e98ac8a13707ac55250578bea00b25a7c00f02b92c6e2f5802c8f4f1e9c170448f8d5e10fe402907484a309443a487431635094658e8753164907ee0fd856704a2433c21f9057084a109c24781fb09d610b4357844b09ce1b9437586df169e1e1484d806b0f6a17fc87083e92179438600990cd8c4a147285ecb3719163efc4b18d12a1370f2c5bd807102a6426c2eb4b4f80320fbc85e82fd0bae05e41cd839700e20acc3dc81fc8ec313ac866448f84a2433c21f81fb0d5e123c2fa9074887f109c38a9099169e0e6c2eb81a9087d123e0fd84e70ec2433c212842704a2415c83c85ef103a0fbc0098637091d39367c887c5164e393459650dd8d06255c4c38799165d42f61f7863700251d860fd87610bea09448678427084a17ac40c87a521c11d86867842704a207ec83c8b7b0ec22d1e13e87148ec341e412881fb0bf617bc275844b0dd21b6c24a849309ce433c212842720ae4384357876121ba0ffc00c801707d6070c3de80db217a0e245a3476187d21f1459a8b2715122c7c3b08abaa1c30fbc1f880130c6e1dcc28e50df8dd2111282bc1a920ad437686e83ff034a06a42c550dd87d6161431890db802242d286ccb01154a2af46798a70a19f07ec2b390cea1af18cc2c250d5a13209f4869c7110e2a13043c650d18736175a867c02d03f51ffe00b84c30ffd43262f88070a1272bcc2a18b009ae32bc45668b2715fe2c7c5518543197e19bc1818e6a994717bc40e456983ba0222247c7fb0a3910fe28d801284a3328c0fd82510b8a4324867425183f6094484985eb0bea10fc40d85f50bd61b9440c443f83f6328c1289093087e15a424784eb1cd217d46b887fb1fbe377c86881a5034202f404350d1a1320fda6b8c3f507e635c43be8db89ae335c46dc50cd8ace) (ReplayFast.packedGroup 6 0x29c2249cb2915c22bcc4a98b16888b01b44f385d48883091c56289ad12b239ea0fec7cf03f90bce4b38de483fb0bcc21385cd05e61094213801703f61abc30081fd20f217546f482ff18ce279c0b987bb0f7a424424984950882111431b86330ff2272c4df86ad045e13824dfc6af0dde427c270d0ab1f8241641d489be888b10b46f485d52122110440e86010d5e1894311905d073211143719076888b1abc6d744418d5e201440986e92141091e56487ee83fb0bcc21385d502a641e43de80170f76036c6f48601084a00640fd86af088218dc319862700262014123878320b61ab475586f303fa0b54167822f0926125421e90ab088a01c2123c8050dda1bbc21e8071077e0bc43fc824688831104270881c92a719a43a18d0c89c341e40fd82f3084e0bfc27085d5087a110421686010de61ef46f486af0c4a188c009905d073241fc7e087c68e1b0a242b4c2d505b21ab2220c2f309c201bc213907905fe109400c81fb08821f8c3d08ee10d59138617984270baa054c83c87bb1bd207ec038844b077e0e7413a80130c4a138440e4399964e2cb438d839889c31b6c220c2f3084e41e43de82ff1bd2180420b86af19161384264843d08821bc411b856900260ad440987c513c2286c5288b27166a2c7c56f8af115462c543a988350fde26b44d589b112b225445d487871ea20794425889d1052357410b4569991618043188d1089c30bcc21390790f7a0bfc300842d0d5e1eec22586e920ba41dc5938b1f15122a8c3a981eb0fde30847124447a0b61bca222c3a705650e665938b2d1b5a276a1b6c27507390dae2a18c5e848f09d412382b286bf0d6c59e4355986e2ada17fcde91e4243f400942f38f9e0bcc085911303f61abc22282ff13c613841aa42ff85fe0d7c17984451e420dac5e387f90e1d0dae0fd810b06da11121afc10b05e60dac1af90df09c217541cc87a10e250d7e1b581fb02160bcc222844722261abc1af44479ece172c88c435f93c613847fd856913c6172c1d282830e1a111c1af90c286d70bcc085911303f61abc6a5836b21be1384830436b888a0bcc085911303f61abc1b54569890e111a1b5c36d06d50d564f185cb22320e9413e828300e206041aa856921850dae74e8de91fda264c1b5895293c717541cc87148ad3069c05e44878c72056c77790c2888b0bcc17f810b222607ec2e685d120061384260827d088a437c1ce827d02b22e24156856902b239740088e21128228bc5a4801a888b444c179810b200609f42e881590b9a13040fd86af073a2e241568447141e281c00842f3890e41e458d9079021611146e58de90c02121c17f82f320f6444c0fd842d0d5e337c82a839d1ab2132482e881303f23ac483b84f30c62278450d8a5115462c9c5448b1f207e20d40f5820b076a0ecc4f18c1e99bf180421683a720ba41dc5518b271512337c58f503fa0ee447a222c487021641ec88981fb0d5e438422286e904f20e741df9072890f0bcc085907b222607ec2438dcb1bd240fc1ce8d590126418c75850af8a86366a81fc10b03f6444c17f907b05e6121c6e585d502a61bb46f4903f077e01c42218399074e125424987850dde207400a80db0c021abc31286230022427c10e904705c2094c84381c1215540fe30090ae9bfb09443f74487a2421112179d07b021607ec85f8159090e0bcc3748dfd16c600443ba827f043a0bd417042f3890e042c83d82ff222607ec357903f100a42fc0a9842d21961dd413f839d07920bcc170822920d940fe0fd903e890f042c85f815302b241ec00a82ff222607ec35786ef0dda124c24a848721ae40fc30086370c4e004413f839d074e41d41df80710386110c06d909f2157411c82c8fc1025a1f1c5788abb21fe2bfa83dc10b222607ec35790b91b96418674e83559326254c1aa87c6a083054c1e444458b9a1744270815300e10d5601d803d069a0d541a4899885ff042c0fd82ff1aea3b1c2228285002226460ac83a4888b0bfc0858ec71aea444c35784450dc637f474e8de91326254c01e803b20a21f1a222c2ff02163b1c88986af088a111c0ad8e9d21860f140d3856d0179111e4c9895306d624f2222cb8921890bfe4c886db088e1eec08589910db643846fe8de90d5e444c36e8e9d05fe4314222806f04023224312881885ff1b6c6fe8e9d0d5e2d8c3b6863321560bfc86549918216444c0fd842d20f641040ac815b223a264489186e320c243826aaccb50e863552892c5170a361ab2830c6010f764182891d04102a61bcc2218071224309e41ce83bf102d264621690b90c02264288ed03f0c6618dc855911d00221e0c1eb511d8c6e447283dc10b222610b42248447078a41ec03786e31d3a37a42e682010c0244844c8906319133ac411580109323264c00d898d19122642890c637223a3ac434e83d6a23b264c4a9803d0076022488e511fa0ba2a245518b1f164e440466fc1eb06c61d4c7468cde848f091c170511d803641445a2509ba1362a2a88dc0890116021c8595119850a0e92889c7b92225445e00882291d6144563de881ea2271ef483c511187b22aea887c1590c52173a758ceb1002144367b3808b178f1c3c87e878c8217042c3da8bc693a702444e9510b8e923e125e3cbc7021544261178342978f2f1c36f87b7088d2f1e08587b7021610b435784470dd6)) (q (ReplayFast.packedGroup 6 0x2ae5bd85c5168d017e83c8ceb00be204c834405f99d62c7c83c86010e56081c374805f1ef617442e684bb18da1e840c382b3132602ec2c6405f8dd22b7c30087bb15e210dc5288a1b13c208dc35785b70bb22dec2f7828f162a184430981f1159a017c1e986670fe226b44d58959124e331c46c86870ac6156c7c980ab0f62151c0b181c710560c84066887f1be9017e3008b7b0f762bc43748adf0bde2c543098611051e1764333843714a2286c4f086f5046e1e3c35787ed0ebe2134418807f16a221fc431897d116a22f4177823b11b6237c4ac892712a21a1c34185630ab61ca4055887500be28f40f281b7019d08ee0f88acd051e1ba456f87bb15e210dc50d89e10dea1abc2db87bd15460c0c1d4823b071e23ac1388001075231dc20881b5028d08ee4ab88f91d9a1a1a0f8c2f70e5608ec1df81f09bbf04dc63b47a589761e92647c9ed1599318618e855e96d710dc4ab8bc916d52f9e2b1855b019a323a0f8c27d1eee07c44c947a58f4a13c2469c08b098d058e3d885491d82071c0e48f930fda1d7c1ca838f109a058c70c42b380560acc00846f18b6a1612159c76b023d07c60f8827b05650116022848485c738847d0800e8477130c0158d111395082e0a985d6840f1e8c83c87bb19d62c7c11d8b270ea641e454486f10d5e234c41a87ef0416081c4d689b112b2230c663895103f62bc46468a8914a2286c4f0847b0f1e204c58a87bd15460b8c0f583630f0e10d448ecf51123a211c2ac8c60923b3d44326882709ee194648e865091a718046758af1163e08ec593875320f2199c5448a511436278437886af1f0a2aec3de8aa303d60d8c4098b152202123406f80fd14de032c005886f10e621b44ab88c112ce2f0c1718cd31e7a07ec8218f29086a0c1c73c423ba0f21eec67586f120f2377c544823b159a2f9c200c7bd154508ee3788ceb20f2377c08590bf08f61e3c3de8aa30802204c58a823b20a606a41f4802b1b5d100667590790de2042c85f87bd1546377c23d878f10262c5411d90d120a508ee544836303d62bc458f8a5113c22aec7f68401041a0c047c28f5308721d7446688d3118225441938ca50ab208ea6efc601102644040858e7b1bbe43cc5664ddfa1420efc13e8f771326352c6ef90d10746056477850df82b23a6c7e050d187d60fa46d784c10ed2434438950dd82b638845f583a50c6a0a0c00741b180c6209c49081b08a5f1d7422d869083632d4429781b0a1a70fac1f48dae8ca32d4429781b30ca1432e7ef90029cf7130c73d50c98062090a04cc0970132104a711c00f1c45430e27b8690a17f1cac25d85370bf213c2829cfe91ace414a85cc91b0a5d42ae6b38b7a806f082c3af8f92806b00dc01a8696a1432dec801509187b61fc266ec4bb09e108ce357842d19ba08ca83ec4ff083531866308326a0f70ed4207506f82e60702831c10308c600fa52ec37106e62972830c6290ba141764ba89aea0ab03d401d4449965e1d242244ef58ce21a42281c4f90a0626246638c8684533bd482a822921a512362c6848d0b0d05e60bc85d6a0b305442e84f2591b626b41c787f104c63c9282ac1db1de92eb65d68324a07f09443f84feda2222cd27e0cfdf0ba13efe2638e9c9ecf172c21580889e5f430c5c44c2198422d8a78fc3eb07d2004278cc3a505c205640084ee1a13206a46d74eb1898610ac3878519178d1e367b3828503ba130438882dd0f19254e0ad8953171139ee231842a9cbb17442e68153096e01c2710c15b17123a6c1cf85d71fbe344c0c284e30bfd37960a9846c9b973a6c004839e96b72d6c0454daf801e38826d6cd132005358684c8d609a2717b48644d11a132336a67ecd810741337e636858c99b71dac39b4ca38026217c7974c21897a022a5c8c4bd00252c6e0378cfc92a7175c27183bb0acf0e7c1d182d70511139e357905c88db0ab41e441fd8bae056c13c8275007e11b44e541fb963e321c593410b83fa13ac119810b0ace254a085c233021607f427585d903f610b435784e71df63c6483c85f5089641f472649cb802605642eb44e7846607f483c85f509d6112c36d8ca28893433c3f8444192b22532119c1fd0fc208ca200cb1f08022a22171cb1f1512336c55142339396042c83c823310161af2119c2e3139607f4275844b20f21bac22084490032005c1e2810b03f61abc35e85d70be233c40ae808f011a2f1c11987db166e0d2468942e3939607f4275844b20f21bac220844909ce0f14734810b03f610b435786bd0bae17c40ac8071168e1e1428e801304ea1e1467a8c8b166e3efc128906f12c61a4c10182e105c64372564c3d31bf1281e574852b15a5278e3338c2a937f00fc01d858a92a71b7c22544418dca112a085c7cf021618cc220410b83fa272c08589bf0bb210b43578e4c888307f483c85ef103a042e4df848f03f607f42e3907916f6042c4f1895313ce17bc4e5860109d610b4357844b0db61ba43e28b350f7a11024f3c3bf1721278e0fe907916f6272c4df85c709d617640fd842d0d5e112c36d8e9b0f8a1ef46b8440188022aea4e5c56703f926fe08581fd0b8a3c7c87e84e1002618e44e7881c821707f40fd810b09d611242e38e9b1fbd125624a8aa4892733d42498b2e92a718c431a80128c97146c3c544e18c4a18a4009449595c22bcc5458b170c96) (ReplayFast.packedGroup 6 0x23345288a1b13c235c45dc8b088fcf35a401547a59a762aea3d0c3f31b5d1bc639189a08b9f18cc0d281a10bae123466f448b87de283c04442ff89860bfa162c7fd1fe2175a15cc6330b3a26fc07b848c837f259c4c5874d1f260ae43cc4083818a2da202fc08300be2cd42e78b3116461ef45a48aa6831b06340dc40b391de3ca2041cceb0d5e017c37686ef046e173c0df8b2d0fda2a8c0598083103907ee1b28957179223040408ba718de384c5b480c18f623752041ca6f0f762bc40658b1f0e920d940418acd06060ea45068cfa810717bc5938b1f0e92020c31186f102a61742041ca6f0f762bc406585ef0c8a2c9c38d8b1f0cce294450d89e10b6e2bfc2a1848b10460ed421a80c10a8620d46aa8d9b19720ae41828307010503061da854306ca2c9c58f874914a22784300861f0b9a128c657897312f2249c4618cc71d0a20ec0b480c103f60b1460b46f18e36439c311859509461744657815912e207044c386f10cc916963338ba716d21a0a20fc543057d02ce3d08ceb163e017c59687ed154606fc2e786ef046e107c39980b30f762bfc398815f0e3219145378a511436278435785b715e2122e06586670a86208c21c8749091624c44b1898701ca305c3cc82b905d6211c297885289170d940658bc9118231c479985e881671bd4551862321422b341d480b2883f173c2f78ceb163e017c59687490cce1fb455181bf0dde1bb408587a5083e1eec57f8af10a863ac479090f11b5e42648298acd1b1e0afc4d5860116c2174483f8aba858b0b14671441f821639ec3d286230b2a43c42e8906f0cca122c2c2439984fa3dda15fcd8f1b2d0a4e664899e8467056c04541bf8fda017c37686af046633ac50d8a51163e2cb45518b270e3606fc58a82930b4a1674578906915fe0e646fe8543135a26c46cd895912a20c1c5d38f5116d10a4e0df805f19d62cb41198b270e362c7c12886ed0dde012c1498d4d1e5218048808db71fd906fe02f8ceb165a08cc593871b163e094437686ef00961fb42e786af0bde16a41498cfb1e522b341e58fed1e2e0df415f839d1ff614d43f3810b09e206fc24c42bf84c601440498b9d04ae25cc1018cc713e10a4e357897c84671fb42e7805f0dda33ac58f8b2d154608cc431881c81671d243338aa31436278456683d3060633ec4d689ab1186331c44788d9182e267c20f8cc3071e02cc0e582bf105a227c45a821705262922431c5a90fce17bc3a4866702161e943dd8ffb15e22b341818cfb135a331c447899f0a8611348538afe8467017c675881d00be2cb458f87490dda1bbc02585cf0d5e17bc2d482330e321cc43998863159a33ec4bec9ad135e2564663898b12f9218e0a990030c4a18a46d78283074508ce2e785ef163e199c3f68aa300be2cb4376810b0f761e945788eb121de43c46d78d61159a0c0c4318959198e223c4cf82330a86113432d8d6f15fd25f63cb851f04671abc33387490466260a4bdccfb187e2aa24a1cc7b1541237e1b38a9c90c70f4c1d483031e491fb63de85ce837f12cc25b847881ab16a41c180d5037e35b23d2c53519b91e8602f881c8e5326a486546f18a3e1e5a2f4c063128617a22e7c05f102d09e677889ba83eb09e40fa900489cf43ec3e3405f80be139a2abc27d07450c863438bc514910a6e0b2896284e33e940a9823b85ae0e7a103c303111907c625185ce838f004c4ca416592ae23042ab88f880bf41e43dd805f19d62c9c58f8753040e1ba456f8a51143627846459079046e1abc2db8af1086e07c43008d4d106a31444d689ab12b2249c6638971191a2ea44ed81fb1856071c391845115fe188c58a823b02ca2b3211dca51143627841c587bd15462f9c2f38847115a243c05541f18d5e081c374907900be33ac56f8af1086e2c9c58f8a5114362784645823703e22b344098b15047626b44d58959198e32345d489db03f627c40e3872308a205960b281ef1d82224470688f884773cb456641f18d5e081c374907900be33ac0f88adf15e210dc5938b1f0ea6294450d89e119160e2c1388b150476353441a89ad135625644938971191a2ea44ed81c70e461ef455185cd17ce128c2f38e150e0908ee5788adf162a07c421b8b27163e1d4c5288a1b13c2322c11b91010c22184c2e684a318da1ef4551829b1e52307c4d689ab03da331c4b8823b13e21c146e182bf16a10a6e1e58fed1fb21bc2138c81320f107c65788b2715be2c7c5288a1b13c208dc2ec8b7b0bde0a3c11d83cb04e20f4c56681f10b8e18c431a89e71b5d09c68348b7f15fd08ee21b8c8b1e52307c4d689ab12b2249c6638c8d0ab627c45b581c71d8107c62fc8ffb16f617bc1e58fed1fb23a6c1ce85b50b9207f42c24165860607945b58c9111f1058e6348ad881573a6463f40459082011202fd079040e1ba43c786af0dea017c6758b1f15be199c0b180ab159a05944d689b112a21ef455181f10f762bc20f8c959086e2ea4341829b1436278418181e5111e36fc2a1897b15fe1ca431185271629059664780ab8e56042c05587a50e563fec7f4802b1dc1058e10386e919d62b7c02f90790d5e1eec5788163159a059464789ab11b2174409b87bd15460f4c63b4165886e29444f086f50f1e17645bd85ef051e2c544f689ad135626c4493808112a2158c293864f02ca36ea0b1c1f12141))) (q (q (ReplayFast.packedGroup 6 0x2cb41d4830315e22bfc2a18b1f14a2286c4f08b390106031419288c5117e231c4608b8712ce30bc41c88eb1772157c6ed87a1174e1c9c34b8dea8f4307b434081bf1bd5020e1d485430106231445f88c711822e1c4b38c2f107223ac2d28bb91b0a376c393884710a61a5e3a68f0f0d25020e1d483030a860c9469381ed03ca020c34b87250bca1e8234bc3a9108e209c487882108b2220c4768ddb110225a434b86911e1e30a63a58b50910323cc44085730c1612c2441c4591266331c4418bb90961057e2248af115462bfc2a18b15163e2c9c3378207124630a42a18b1f0cde081c4918955165a294450d89e116723c840008e130bb2057a790cb2d163e294450d8b390e36169276dc449103d2a762248a9d1db53c5e1ed875f0fe92a762248a9d100a16dc3388eff93863eb2338c9e114362c7c5788b1515fe2a8c59a91010a860c0c1d483d313da26b44d589b11266223c46c89511c0a19c43398cc31ea2389c70d8d8c8eaf1d5c10a90849dc318346a64a9d88923b847db8a9c9dc3270c5994edb959a3b364e18a9088931ed42244dc587a633ec6e28c769c97161c7ca858c9b63166c2c390630b09343638d8d0c9197392c4658cf290f321e40a34d3d89ae17a25c2c0cb06a62e12468c5ad1f3d229e46888a7047d1ea61d483030a8606dc065836514121b446fb83d1079e22fc46388c1185e25444758d3d082a2d441758dc2835732a4400417f82fe06aa224c7a90892202c7bf844d16422b3c40a8b37165e325c6d8899e88932bcc58085431642199c56787a91d9a2cdc40a84491356363c7824ecd90161ea2649c30906b2324a758c44d0a3e125a753c3691e7139ee0ef8efe8f5305ac3d44e79801e004c6e98cdf00da138c0ae85d08f531ea440d441f966e2c04835841e8f531ea458b4e37861223e44668d149bbf0d3c5ef47a99c6e1ee43d48acf15e62cdc8678aa5060628245388e170b3e2af41a78bdf0ba223646ef4e3796421ee45678af3166e2c048358aa50cce38562a18da993da35b66c789aa8f532c8458b87a90f721f443e98f050806161c0f884e30bfe060c0bf8acf158a35b45798b3707a636a23d4cb1b0bb2017c57987d10f721f4c35e8acf1c6e2b1470a804b1d4e127429987a908f2098400c81fe9c6f2a9470ccb0120d63aec5384e1595e62c048358b7f15c1383633384371be92f2e22b852b179537f638d8a9e9a0f040c7b44b7d96fa341a6face6b0ab535e638d8d789bb33ffc68e4d9785da300a4d1c9a31ea535c642f800f210d062e0f2818a994332847de8e3713592f8e5f189b69adf17442e68c6d218107ee4f28a55165e2b8458081fb192f2cbc3a48b36961319840974af5959e2bcc59b8b1714e22a94553d0cf1411260e4c18a70925f13bc39e47ed84a21d04595448d95ea10dc57141fb8a8610dc4f190b712c61c9c39281fa8807100c2c3405f8f9e017a0fdcbc9197e07ec2af44038b0a31b40f841fb82da17a20f8c5cd1f8e175a0afc71b0cce0c0c0f88207125e0f3c1e889551246116c6718b510f0e370c709405f99d6017c41a8b090d5e2cb45668b33100e2c54593871b02be1cfc58f8a1b13c207ec2e885cd0f7604dc251851515e227a43c4897312f225c415a8959118623844c38ba70f321e5c14a840118ee0f442018dd7141507ee6758b330f7a1abc6758835159a2c2459985f50bf617e42ec805f100e057c648873f0dda2a8c0fd8abb154e42941e687ec83f70c0c2db86af106a2cb459985f515e2176458a8b270e362c7c33386ed143627840fd8aff1a1639342a18973086a10e449788b713d22e7422d8839083609b47098c9683f7294450d86af091a037c07e8a6f03f63586437800a961341e43de8b089a773dec87585d0961341e4675815f00be1dfc3be8daf163e199c41a86ef159a2a8c1818b091a7617447dd8137033e1eec7bc8af11576342c1e688db18ed2c2641a86ed19d62b3402f8b09091a03ec40385f5020a29bc58a8af1157626161e68a0883e30c0c3d9888b11c225d463b89e9026e07c22e7c0cd0105057e02f883519d62b34596815f166634a4593871b163e34ec2e885cd026e128c4f4897911c231dc20044bd92de261215cc0e9018a3b6a0afd0790f7a33ac02f8d3b16ca41e42e88acd106a201c25e8abb079a0c2409b8f7b0f762bc458a8b1f0cce1bb45288a1b154642941d48a0914de358433386af0b9e123415c811f01be33c438c833702be23344ab88c10d062e9c04183249ac3342c46d83908f433e442d244bd897a1e8269dc7e120f11e863d088009a17376457f4cdf8a2a131a66ec0d3010d2a9e6288aa69953023c8444aa7891a2a9c2ce8d0b020d2ebe1f988008b9f173c6a444bd87ea200215bc08f002e12f40ae85d68317103420782b703162eba648c08f011a1e22647cc1f1a261732638cd131f661732628c5191f9530fe05d8d0b0bae138c2e84c2b823e428c04449e98cde27a260fc4c113512dae26089ba9693066c0d28132961317440cf848c955312ec8264aa7891a435c6788463195128360d08800934342342b7499589de17324c1caf3160231c455247a58f4a2c7a4bec3f11c42021a477c19902e62d3a431c5431cb51ca627185d682f313043f3817916c90ee6260872883eb0ee40fa4835891e017a3f6cb1f0cce2bfc5788543159a0c2447c89631262) (ReplayFast.packedGroup 6 0x39ac63743af87963f12186c3af1a990c2e493888f0ab60c341858ee88a1b1ee42864b93966e41c45c94ea396522af43a08421151528e62a18a3897272c8459b8a8b1f0a2af2015c15b07fe003c797839f00ce00aa497c73d125e2e4a2b3c3bb00e2054c2b342e58d763c2a0e9c60b0c1e215c418891708361c0437d81d305c9348e52b885f1a463d6a162c2c50e2d3a5674d82889c570f5417384129c4f14ac743879c9c33116477a41e7907e211c01881e7048538560a983a48a1b1ed42864e019d0e38aa18fc95717920c7a0d8c1b71c7e06c26d4ce950cad363618083d9069e2d526c1c92710e2230c7014ac785ce1e62286c50d15491bfe29287410d62199c2a18b51141622bc48880cd0ce6115c411888312461bfc5d58e9916e525f61f8897c8917122c0ad8eee92fb056488c808d0c7225f4509c4c31395122e3bf82830916130c38b49d78c6e3c74260877d16c6175c58d892f07361c4a286c50d16022c5c5908af313ca287c52a816b192e2cbc2a18667166e41ac35886731a02116435886670fde26b44ac89271d0a223c0af8d851ec9274e58d892e923b35ac74d8e5701791f9e3f987ef07961cfc50746f18b9e0c8a286c7b516021ed47828809123a1bc42868517166e144c30084f30f86020c2db89d70fce00ac0a987190baa176458b8b2115e63864752866715c21b942d68a13092e2a2c84d842d13a5275e6458b1716422bcc4f28a1f14aa41c459486730a861fbc6cd89ad13560c141838927126625c46c2857308b220a4489884b095a1c8c37d49d38d6e441a48ec7b516021ed478288090de21f0c04186bd04162cdc48e8b1716422bcc4f28a1f14aa41ac59485431a9a366c33989ad13660c141838927126620ec6c28ea314a615cc372853301be113422c849b092e20a480085ad10960d1453883b31b05082e260820b0fcd24763788091011e1ed44048f050f86020c1ff8dcb02a61f9c6458d8d166d1bc640487b50f86020c378864313a635ac0d181a7035236041d28e9b0baa0f240368181017a275a378c7b510123c143c787c3010628645638b371b720ad41f48b0f1b96322c84f8b01162e2c8457989e5143e2954838906b16522a2c84d85430fde366c1b186b7135a26c41828f731a022564461895108b23234378891d0d0d2b1e3e180830f6a28644048f05158e36e45878c8b1b1b2c045908af3157a279450f8a5520d60f641a783011c012c3e688872f1ad2400c6c08270958f1ed44048b3682fb070c0be8270943302340ac85d10bae138c6c08b1b0bfe0e8c0c182e313af275c26380190511275e2618285010d27563ce87250a59258618489d48107258404189d68b8b17145bd87e51431275e55187bd166525860418f0488431ac468c896119a1020e1c880830842189c5668af115fe150c58f86010cce36a459a442187222c7c33384208ce30df481b442187222bc458a8acd010616dc18986711666201459686011a6a0ad459c8acd07520c0c57f8543163e286c52889e10626342c45b888d1a5e236c41c88f312aa116c6ee831f16a20f440c78cc287230e4470a88111ea90dae5db836a8723020c30085b71c2a1eb43d7866714222c3c57589d715f62b1c7aa83a910062c8c87189ed0ce626b44d5893311b238142b98391071e108470d8e2703a636327aac66716413c963da881a99730ea465c4edb801e004c76d4e159c2a3c927a4c803159d3c963da8ace9c2b020c792860102d61ed470a4a138b5a012c3758a130c86069c0ce8d529e73200c5804f2d8e8234324bfc00f002600444bf4f258f6a2bca76dc011133538565808e15166d2f2e70985a48107112458f866701062f2c2248acd15fe2bc42a18b1f10262cb44038b351b1e1d244d58cfa9ae716a429c8d7297971124599408388922c7c333808288af03342f3855c863f36140af88271b8609de066855c82bf1c9c0f68ba68107112458f8aff159a0c4c13b8adf08ae16dc58a8af10a86286c52889e116663b6c596815f0d761bd421b8bcd1796241c4ab8bc91752157c062816d063e020a76dc5b708922b3440286709b2315146c84bcb8a862f2a749c85f1d252e161808b849a0f00546834ec18c6a42d2472c09711c90a8e0d482a293c71ad44f140b5860e02d23f6c78f0fd92d5619b80eb01d22d52701c3651c0536460108f6090ab141c42a41b19b2206c2331d08d0cc50b8e0ad82e29b4b150c6d24de186ca37824d1c34f13453a4e52b90509c1f116c70741bf8d6206fa6f7c0231d812dd6046907e91cb007c47242a3811a0a8a385c70b16e919ce2f38f5483270c4c0c942118ce608420bcc63702f100de35b80369bd740a40974d7d8bb63a4a5dcc6331f912b2636d8fe0816b152405a448b8efe122a3f6c68d0fd9121e2438b88953b163c7f747ff8ffe3dea4c9c5452071243e1178dee918f0e2c5644883899641f225fc091097d106e265841a884f109c7a440678562019a3d0c827108e2d44108882084ef2a7476d844900be16dc4f08a1b14a22c7c5788b1515fe2a8c3388b2d06060ea43d48a6f02be09dc15b86670f410ade06685e71bed09de551834d06c64294544804b110609dc07a834507ea0fcc3f08d7c84ef264c7bd84c30bf62dec2eb81f10e62036c15b827711de356a441c763043e0fcc80848818366193a108c74d04221a4a3d0c6f50b6e)) (q (ReplayFast.packedGroup 6 0x43545cb87191b521bac24b849f085a012c6b742298f6a2c8464b802b0a1a07ec3dc8dcb1abe19846d4871904520d2c50983428cc30dfc84f834521de19844688c6283f71ed4579802b0c8a16dc0fd473787d21cdc1418d2118460d2c1a1838113710aa678c839d074a0aa48204e4b99ea2bcc70bcb3720e22b8475c8b208f230a947bb43ff8bda12ec8878ef10f220ffa17fce9d05fe443270ac66f0df934f659b8b2f151635e459449bf87fe18a40ac8ed3137e31c2679d09921aa0ffc68986292005312e25b84f0841b2c8459b8abd154a2a2c64b8a730602083466549839602279459b8a55157a2a945388c4b19e60ed41d988cd1792260c69e90f69bcb33d46f0c2511b532c845978aa51b522a2a6b8c3011b11312e1ec8c4a88c314c42308b91219935be5908b2f1306346e3338bd31a35349e31487529a2307e466dce1508d932965808af315c22a945458f3b14e10be617c829f05520e720ffc2af03fd328e1b6807084b7023404882d91a420e941ce8de504b5312e5808af3154a2e145384b7d971209fc13a8e5d01112d1e1bf8bdd14b60d12513c301144d2c3e2618f7b1a26019c5a34a138702318a4dfd0d504fa019c1d141fb96422db40fd8b208ea716040ac8e212232021a2c0c08d011e284a286c15907d63a6c6899060805705ac015435386a6332a24ac03f007616321aacfdb07390bce1a98cd2805700ac3da87b92116143401584490c021ee43da82f315ea167c3d38f050c6a18c4792838506aa322c5908af3166e433c8388abd1b721d4c1a78ccb05ea12521aac7a70b6e1bd41aa8b20892b080c36a435595e62cdc8678acf157a277c33383a9069e25844d689ab1366152446188d91076375c6938c85064331dc0c5838e85e71ed43dc802b05e6422a100c0fd07020802179c7b50f72143401584490c6a18c41bf82f304460d1c07e8af485e70ff456542b385ea088c12f42019dde36aa09acb210cce0bca015cf2500561ed478287b9026a2cdc5c986f50f1e39dc19041358f6a1ee479281350dca14342cd802b1dea013415982010c023e441f48f7306aa118c24f851f166e2c8458b8b291f3e29c21aacdb513f2160c82b42018f721ed42cd8db11b92286478f911701263cdc10042b385663e442c0423b84760e8a190caf3164227945528a8b14aa2af48368301041a10e476288cd12ae230432b8dd5194a36ea09ac02b0f6a1ee409a802b0a1a3bd43dc87b504150ace1f48cda84172bcc5388495154a2a2c57087b11d4d04d65798ae1086e41b2015c02b01b71ed459b402b8a1a3c94105847b046e00ac3da8f0503620acc30086310c6a036c58b8af3164227945388a55143e3ecc1aa40db8b361ee41c2804b1ae20bd40be86d51aa604d416a80f7209e036a159c7b50b361ee47858dc90b0a161c1c28a1908c603dc42f89f905ea087436a402b8a1a3c94105859b0f7211ec11b87b51e0a06c41908b170b0218d45798a71157a00ac1ec8301050a0acc6f08d69074e3e922c0cb0f1b92161c50c885e86431ed42cd87b9070a012c1908b0f1b9228646b84321809618c431a8d7119b60bd452d86d48363166c1bf858119463de46e48101820a217a015c78f15e62c844f28a71154a2af452a8a1f06020f646c18de1129a26b41d383b3076a00ac3008f170fea1d740d8402b8b0e3da44df810121ba00ac16b8f7684173c944078b370f72082a179c6b51751082e1798f25101e143410583210b3e3c145798b2119161d4e4f28abd15c2295450f907116521ad41ec8301069e332c5ef816511f2084c4ab88c103da36fc6468f2286432c8457980491e4a1b9c28683210bb22ca46b7875314e22a9430086310c6a1fbc1b28fb6864329c45528abd15c241c406583d916fa1fc2105c6e7101e1434782820b0c0218c431a8af316420c841c28c4a86432af45708db90cce1ad421b8cdb05060bd46888a5b1ad209647d281df074e0c82105cb0f0415312e0248a71154a2af41b28fb7186d0bce792880f16423c944078af30a1a328c06f8f2506fe3de440787b90b02082c6258b1705e626b44388e16994716041bf8bdd0b1a392c1a2821f0bae0fac52d815b216116061bf8f790b023e42105c20b1432328a70bca7100162a922c0c37f1ef21602179d07114e22a945708b290fe2002c35a83cb10e60bcc1a14c4b86fe312c70b4fb7935a2af41ec8af3119e230c5388aa51b720c047a982f519a6080c0ef825a962716142c38f6908ce3eda1aacd4d06a92b5e5898ad718d62c427e4c9710e362e745d382671bde23e27e3c3a911da25346ed840d0a4e3d447434fbd94ae40427dbcc651d2f175c74b85d09f67360c4d64f0b8b0e372461f8f0a9f5b2ca45528b2f20262a2a7d0c71b1e5a346453c4f9f836e30222c0c6310c6a160452b8bdc9f2b269c7864f918c6218d486d4f7987d23a3a539c34f06ae29ca546ca8d16561fb48094ab799162adc55a8ab315723cb45554dfd9bfa2a82640c34f190130263298c091a993dce0ad8ef502060fa405e839f03020372603cc0700153da62c28587085231942eb4f6587d20fac6dc4f61855a08027aac58518da1732785c5871b9228640834ec185a6097a1e4c2b1079124be158892e989703f46254e178b3e385c6d583e91d813bd670b80fd070236ac3188f1f1ed13bbe52d83469dd300ec01e83469d4b) (q (ReplayFast.packedGroup 6 0x1cd408582a9223600ac370802d102238841e58d3c855f00b4408802b04561ee415685b703f207ec2e685d70bda056c04582af08de10ac351873f0a1e191422585a7093e0b8c7d642ff92b21a2418e888e85c7089c02582fe855b13043bc8c8e845700b440a822a84b709f4397871083b3075c0ec86a509de0e72115c25b005a0ab401587cf00323a5c0ac801104fe1ee4408850b073a006438684c70b9a175c2f8815904550abe8178f7e84b71f3c12d4275966e0abc55e425b855a00b4408802b05ba08cc01f8493085211944e5808d0a160b8c01688111a2609d42f8825b07390bfe59b8abd07b2260a12dc02b0d4a1cfc3dc846d1f5a0966169825b04b20e1402442e38f8608bc1128b3717660abe1ec8d3c855b1f3c1718285005a204401587c31b5a1ee478282af0796142c1f5815907460e9c15681dd04421ca2157c75305fe0abc64442e38f9e0b8a1ccc9bd098626ea171c02d102200ac3308dad0f7201ac286808d0b02349c04382e3034a03741cc859f180114362858e21007a130c009877b13750e66015802d102219843dc8dad00d6143404685811a4e021c7dd82e30732176405f83a70a311ca65978bb31516426c180834f1b2d146678287c316022bcc5d98301069e37da286c50d0a160bfc1e48fe88a1b0fac693423382b614645c4402d80563c9436c802d0466314c286808f1fee07e2386c06d1afd1c2e5598f53153508ce0158f250db214343b781fb0d46175c23782328a1b3c94407802d00561b64286850a830b2c6c2ff8289030a3dda375c4c10ef22e7a2b5c5150a2232b228cc7290ad514363dc8a188a1707f452d8b970d4913be16f878a89d31d0c38d8669092b1bec82e87f088930b6c356402d805600b436c84951892112224ac02d101e388401586d9092a023c048876f03f23104351846f011608840ed8d59074a054c36c82f90a161ee41e444e3a0d62c5c5808abd187215ca24ac02b0db211262248c53002211860ac8dca8893203c710802b0db2118401e8493089210a44e585d70ee2054c35285ff059e13bc27487aa807b00f401f86a8892717342e8815903fa10a401f44619c420bfc3b28d69137a054c5ed4449901e2c6c01586d90d521a8c3b88d21051205643dc8cfc855311bc5ac402d805600b415487b51c42274c35e8449011e11cc6ba85850b1a11842cf81070faa32aa224c02b005a1ed471086bd0552274c22484610f7228646c08cb12165118658d911b205e10ac27185ff0e1a3d3a224ce210ea63b1c1ffc01300221252154cb890b9a1744154847307ae14548608cad09290aa65c485d10f721ed40a98159055242cc5be839d08da322481785850faa0b72154c5d102a605642e68b891ef612ec24a8fe9045711b4644402d84560244047802b05521b7c2348c410a1e0ffc3da8e21089200645cd802d1fa9112635e8b5a87ff08ac01582a90dbe07ec2e642a9845600ac3da82a907fe0e42154c7b505510ffe6ba90ab13a50aa6015822b05520e421ebc091011e2e442e642a997121de47bd8a0f011508ae01587b50f72388450c822b0dbe0aa44e98d8105fe0e7485982dd04fe3d5a154c02b04561b7c6e581530f6a1ee450c8e21055242cc16e8b7d08ca00fc1ce846d1db908ae3da83d713a608ac1c843d78f6a0aa41c8c493166d0bfe71087531d8e09e60098011007e09e2115ce2100561d4c763801304550b7635486a305ba1e2a168c6e1044a1aa2154ce2100561d4c7bd822b0dbe09e401f8a0f0ef6004213cd02707ad08ae23a83d70ef636e2106c6a50456076c4c88fe283fb1aa469086a283631b8423a8b9b036107ee28a85110d4507e635285190d5106c623a803d0d5100ae0d8880b005506c601587c31e0a06c41c88623089106c6015881503f600ac2cb862303fa37242c381f910be06c47bf84630f721ed413c83cb20923bc416882a91626083437583851ac50aa63308dad21aa26ec03583c90e1509e6311858703f2217c710878d092a1e1413f82a9043a2e4a0fcc159034a372a0d8c7b90f6a36c40d881051e3e445c0fc8d11073907f60fd802b0c463dfc22685970f721ed47aa8c6d0bda07f440a85d702b2392c13c878c83fb00ac40a802b03f6188c7bf8c6d0bae05642cb8f551a2607f42c387b90f6a2bcc17f8f65172e0d0484089a921ea26e217fc7b50c463dfc22687b90f1a33d470b41fb805620540fd422985fe217c5a341fb8f723c143da802b15e607ec31286291b7208a44dc846105ff0dfc7bc42298c521ed43128db90f721cdc141822907fe33cc77888d084530e741d281530b8e172c1e482fe83f71ed45798f05045207ec230cabd06022cdc55e8c8b1602150c44783d9135a40fa0fdc2290f0a07ec3da87b91e0a00ac286876307d23d9423087611bca26fa3b0c02b0f6a3d9429885a70dd61d840ad839b1426265c288821f0b9a43d468947618ba2175c3b08511092d1d8e01587b50a1a08a43c281fb0f72372c71087631371284e29885a7219a0f143e78496937f2c8c5468b30937333d46f08b368ec70dfc84f8b750ec611844cb42298f721ed401582290cc21e344df8cf305be234639e82b113761c2e385823a8f1b19846e58e2102a63fa458783c908da1e344cb466180de17b4801422980561ed428681fb0b4e1ee45908c9704523d9429890ef098217642f68d131376) (ReplayFast.packedGroup 6 0x284e4008a1307e6089c7f185110d4d28662478801087e1e442eb81a1182a284e4cb83f6941f10fc24789d110021db41e449d18b9a07ec4e848e391c6021a502c6c3165d27462e881a10a15272e5449013154526e65978cc1151510fe357843f137126fe00a83c3051926f604781a107ea3a5c2eb801908523b9221fc7b7087d26e63db86af0792201c83a49b592e223465978caf1651123e46888050eda1edc31c8637091e3f8c4cb907511a62b7c3668a888b671464027801709d61a8c3528c670baa1094117856f02ba411c3df83870b6605cc095448f8f6e123c468469f802e10a434f85d505c20574035828a932f1e0c7ae47f98ff224ba4c8c8d9130731dc567492f8c6e18e460247918f220d561aa87b7100a247636e86af0f7e41ca154c2a900251e461aa87b70de6234428986af079217ac5df85cd171205643c8825904421e047714791984224721aac7b706aa260c497876d100a20043df8361214a1f2459942b18116056c2eb85090a221a9c11882f70f560ac43c8492f86aa24bc1e449838a260cc478a83ed0f02437c691492f8a261edc2f58bbf0b9a05640fd897f1b5e1b2448ec7c51b5d0f263dd80a286ab18dc31c862711a21db47f188050ffa1efc1578355074a0e740a983c90e1a14ec3d548d38d921b2c53c48d18f6e1eec73a48cb92b21a1451081eb15451f6e4db8bc510b91f5e0f884c71d2e01b467845198c6e18e428c47d5836a103a3c6c80103423a5c2eb878588521a8a3b1c08d1002068474b85d7003210a484b41ab8f0206aa146c28d215915ae6e98b910ad6234a3b0ca8b159e2a9417681eb07520c0c60147378c6e18e43fe8e8f15951ca631b863900251a6e0078013007119867de8d211d8117c655e83cd0be117b667a8c8b0bda2c822f8cacf162e2af45388aa511962c022f6cea3165d169e0ec81fb0bad16063bd8f5c8aff1de45b5451988ea07f2287c22706fe14366c38d4289d707ec21481fc88db1b84113837f1f621aa45cb8d428897130c6e9437b8ef61c5a0c2c02d030a18e41f88460841b05641f8822a830b00b4404802d005611b4106833107da1434275801702b606141cf86371a46200c805848b06f6112a286c3ed0e7208b48048a330fb61a92275c02d041a0cc401584eb0a3218dc69187db201513ae1068331005a00ac27586371a461e0c7be420d8f9e083212cc019002211d43c18a04841b00b4286863700560834287800f07de0962106c0111a2e1e0c106450f805a200c236802d0a1a18cc2bf810d0c6e00ac2c0878307de022435184290d4a0abc3dc8225009e169c2878ca48b4f33f42ea450f82a6357c2878eab1e111606009803c8aff00b42868637005615fc3fc8fe28aff1e0c04484650d451436236802d0056144c0c287cf0a19146601586df08da0614015802d0a26146400981c7180a3b6c4bf801b0e7e1ddc4c685698cd2343228cc02d0056022c15488030d790616015802d0a2600540ad8b89001e175c26084b310060612289c3ef1f4d14363dc84eb002200ac01687810d4611cc08681f904423104401850c8a1f054c6af81c30259143602787d10fa6421c65244eb805a00ac01e84930a163e9c00944938f0211bc351446d901600b2225c70d1b023efa224cb7b1b0109d638d8cf884570234236417d89d6112a016c02d005605f436c880f03b208ac00c8c53002218a40ac81a91ad644643dc8d810e1a329a115c02b005a05f436c81d9101e1ee411587651b8e096c825815304ea18a4286803d098637a46c08d6a85470f6455e42758a16124c7f1422b805600b40be822b011a05640d4846c84571b640ec850b045600f40078259855e308a115c6d903b2005c40a850e83b3145c28d86a282fb1ed40be418196621b14571417d845600b401587b902fa060437087d703b205640d48f97223209d20ecc02b005a08ac3dc817d03021b840088c8904fe15a47b0839d1e3e09d20c0c181011a05640d491190f1608320c0c50b0022322413f856919b607620bec02b0f7208ac01682590a2605f42b48db902b2143404384c31bd2274c387810b0d3626d20bec51304b200b439a810b054600ac36f86e1009e1ee4115802d0c8642cc224857f205e160c0ad80bd0fae05f411d818102660372224c4490055144e015822b005a144c28c85699d8e1dec14187170b9624bc11d45198c5236e2289c02d0c5200ac12c86e1045642cc289869f04ea1f5c1f483428a270964015873502161126115802d0ad211246118f6707491126277844884b3096440d450f8c8640bc0fe450d834e06a448e446d9d2a0e9212cc02b045600b431481fd0a1611b412c84938ef60a0c38b8c23098600fa236c62909c2003c01e4259805608ac01686290a16188c85982af1846096413a91091f1e43b21aac2d3059e1a92157c2d505b21a9212cc02d005618a411590b30a1607f43dc82251f620b64611803f08ca0b641aa825884571ed4015802d0a36145c35186e1224a08ac375846c845700ac3dc802d0a2e146c35185130c4a024404787d5045635d44dd89d309da3cbc15490a8845718c43128091011e1cd408582a913a23cbc58d8d8105123dda016c02d102a08aa156caa115de420c5368a871d4e2b72115c7cf005600b411582af055a20440fc822108db08b413a42e388e63dfa157c02b045600b41568811055e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34bc74488f312a2255422684d1086a37747a8868504aa03a46738a8882e72c9c596871b15e22bfc2a18b1514a2286c4f0847b18d605cc4aa895d12ae17942f38c2f12a2261c15285728217445408542a58a56114c64e84450ca5042e014863302160a945938b2d162a2a8c58f80830d620fbc1c58b2d163e1d04337802915e218043198aff0ce6150c15a85b71a02000414fc7410a8619bc680845908b629444f0893112c6377414f8b7280032cb438d8b1f0e8229444f0895712e23c843c38c8d0002018c4278917116a09bc1b742a582163f32145c0df0ae9042e3c1810b005218cc3008271164e2cb45518aff15e20a94363828a854b1e0c3c88a88851721740f5836305da25544af8c2f115608fc1018543188e15ca138c7c513863eaa12ac6e30d55042e014863304e2042c04182af0f89042e0148601021617640b987c50d5e265c6264253940e2bba0b9cadf164e2cb458a8af1199e1104635410b82e61ff408541738c66265c02786390f0600a42d78601189a1a9428c822f002e04341c3908706c20ab2085c6370c6618e412c878304e200a44fa86010de6089412a810b0d5a11d434f842918960bc42ea807102e6094a12ac6f3044a1e0c30083fb1d56094c17082a50515094e37986af0b5e094c12a900b1ee21f145518acd15fe2bc455d8cb914dd0dbe380841b13b50abe2b58ad90d9e2c72138c3ef103e0dbc13882ae86df2dec2e389e6855f18cc7e680a284e309c41f7881f055e1f8c1ce43618f8a2b7c58a8a8906de29ba138c81f07de27d43ef810b04e213c42e587e3047509ee56b8ae884e33fec13840298f7e00a440287b7087e2cca0e0cc9911bd049e1138fe4824b24742eb411b87e2200205cc3f320ad01961be804b056500a608d83c90c4e17ac2e684bb0f6e01944038bbf16ca16840148151090e02e40ab856f169e1efc3bf880106c20fcc34d8b33214a2ce43e340298f7e046c1e48627177e019440385eb16ca3dec09287b70b4200a40938c71010e3eec0cc819f04f63bec3328b39166612442b68f4b20ee43d410f909c824f295c008803f18ea14ea014c11b0792189c5df8065100e17ac5b28f7b024a1edc2d0856f005207044be81a1033e3bec3168b3900be11e424e8127068a164a0e0ca2f1b5e00447498ef6824b02343bf812503811a763658a868d37296c2858e690d5917b67128a8a8a772ce48624443811e13046e941c1811a122c0ae4175a14a3ed2092c06d00d626ec39e84c321f1046e03283c90bd6189c2d08bbf100e173439a811b08863c44698810b011e024429885110cca127c0b981c100e21efc02582fd03f604944df815c824b3c542f6411b8792189c2f585cd0f6e01944038bbf0b4215bc3df81750052046c8468cf1011a06f429d81a10cca200429a8cdf0032119434d812516651a6e85e83450d3a049c24e412596761f1c35786a9093a012c118411b80ca0f242f586270b4217342b78bbf0f7e00a43db880702b2049459c811b0b271a6c599411b8b26046a34dcb3b0f8d04963138bbf02b201942d085eb0ade1efc01485cd0a260aa434d84c70a6211a4332812509311a6e3138513096614d434d8c04923b14442148e9691df01b425b808702b90db61f7836c91c72df4783469b8a262e84008869b0931106e27e841a89a3135c268864c8f231b8c7ae45f78cd22ca2138c271194517ce4038b328b6725f46d741879ef617342e884bb029a35a40c345a39ef6174423b819f1781163e4028b328ad71ae435f8adc8acb237c3e4453b9922283208dcf1507da14547888d210686427c1a583890236168c2b7406580ca1edc71d44bd85ee07dc130448f96862ad2223c983154911160d98e86887f270c552406580ca058a1dccc991281058e64c816286ab3264590429f81be080c5c7834b157509fe59d87c881b3004413f8d170739028e5938b2d0e362b7c57f8b27162a2cb451b8b1e80cb0194051835502f22034319880501b21ddc3db83b90bee3f7c2f98d690a761c4414f90790f550ee60bc8efb0ffe1ddc2e685d113a212ec0d087a3185630121aac0a300ca18cc77d80d90ffe43841e485eb21ca2efc2c781a5134103663bb86330a260ee45c58c04817712f43cb40a380ca18cc051876d1a9202ec0468a210dba26f205dc0650176028c3b680d90be60d541ccc633012211cc0d5901d0ad50d566a48a5b0c661ab423887d70aca161a06cc0a3100a01943b68d490c661edc48e89d081770d54051c065079218cc8728bbf153a02ec0cf847308e22e8401f87d71a2e3522032c0a300ca17ac3138bbf16ca3dec77d81a108ea296c63a406581461ddc3c880651df61ffc1e4817908ea31d43518a5b05b61b743d181a107ea1c447e0827b0461019605187770f221edc31b8639125e019406c8c830b661ddc4e784c308ea31d416a87a30e21036631b863904b2028c3bb8065125e1e443db80d908ea1eec00b84c3088a0e6206cc44703f9028e21f848f0f221edc05185eb177e201c2e684a313a23e9c400880d0e7e1e0467a89b51cf223bc4c3815701b231343e28b2d19822a2206cc5eb11c610a425b86a901b2089c33285a31666283e53087c88beb1db440f40a3941e17d450c876d0145286650785f50f6e28643df8a78951b20040d5850a94f338cc5994a19891e10fc510879114262862510c08f0f19) (ReplayFast.packedGroup 6 0x1e0c06c82db15be087463587d712ba2f044868121889a2f3206cc08d01223e9c3c1846b05b62f0410e87d6816b019c1f7880105b202d43f18e8a816b00a40868af100ce0db4551806d15fe201458a8abb214a0c04090892910e623146ea8513157600a45788b2d163e122c59387410cde02441198a51143627840468b390e363cb48098adf1c0602947e88a6f1d2e0224226859d026e0364672895b0b0e0e9c4b580df149202d45b4412180ce144c086806d163e2bfc402802915e22c544c589670241043603382f50eea2ebc178806700da043416682f50eea09d46a442f5821a207a05cc0910fae02e404442cd903e1dd45d782cc821b019c0868805063e1dfc17a808d01221f7c08f42f587561dfc40082d705ea42621d5c08d0896022218fc31f1f990e1e5a18ab8863f0c7c086808d0122019c7d3878305b608743eb8bc108d60dbe670836198d22b7218fc06d00ce2bf418f8b4115f50c7e7d383f30599043603383ef063e207c03387e3021904861f78d490e7e0244033848b0466144c0468c8b16721a442268bc10b0a3f440838ab70dda04840918cd10cc22a147d08a86814b118c7e8406d80da2ccc052806706c21dd45d782f086c302947e6431f8eea2002152c60f1da90296036808d00ce3e9c289878307e62ccc3e286af151901b6402806d0ae200a40528fcd01050a7e5f882a516a10296052806d056a019c2db848b07de0d8458a8b2706da2a8c000cb1f165a1d045288a1b13c20e2c2a18b390e360004307860b16a20c7c4c38dcf0f2e1e641758e870dfe115c41c897680032ce458f866f165a1d041c585431a02000414f436d877a0432000cbc91672115c000436180da3f3212cc0671001077629e9032821b238c1b68b7a814b01b40148af119322baa036c0910f06019c7d382db011a144c10e806d0a860fcc16b83cb100a0ad41b7810d0c1e182c13a89e1143629445668b2d15762d4418481dd014a381c1b08b27187e3a5c8468151111a23e40e18955124623a44668c6b1b0a0a946498adf069a0d5c5378d5b15110776305860f056a286c528885710862d4404885710f060b6c1f98abb13c20b5c1e5808d0112142c12c86af08f61e4454482ed06ae077447589870826059c3248e31013107761ab82ed143627842a18bc91b0a0a9447688a5119e077464981df21910a960b4809981323a1c41383ab081909d6048808d19d6142a10ec01704ea1ab2086c36f00da15c40338fa707e60b6c40287830a2600a41c38acd165a2aec086844d18ea1a9c593905f0d5e1c6c0b982a515bd04367d383f31576144c5668309100a2cb42a18573126a24e4485883b07922c9c10e810d15110f263348d2e870f2d0c6708ab886df019c7d383f3162a2d0c55943618e220bd67e987e520b109d62148dd280db019c7d383f3005209d2033c6370c72019c6dc88030c7218dc0338db900ce34d417a86370c7201b44a0432d945e2f64711406d8c6e18e40088729001e2d0403642f580ce1fe2036c8050035019e033806d05ea00a4015877f045e3b62019c0331a550bd6033806d005200ac085880309162b3c55e8a8b079a0d5c40480290056200c597810b09161ee43b0410b8dc21602036c0290c6601b4085806709160d5404142f19932123a085c80500da2ce403380290c6601b424587c5010501b603688051666019c641877f0f8a1f24357835b0d4a08bc59e406d903e00a40368af10c662bfc2a18b2d00ce122c5668b150efe1804085822f0d5a171422682f115121ef455189b7187622fa178c067045e1dfc356844d0d4a0fcc2458acd00522bc43198aff162a18dc3008377043a1b8c5518907120a242c2d78adf08ea0ea418188c1185e253c29584c30da20dbc3298c6714de037c0d68dea821700a4578863315fe150c2458acd0c022aec08588e9120a0bc4544905b089a0872178c48b021a2b3210ec5810dc62f3456f410d879a3674200410b985e2d9c57f8abb0ae60f342268c7520b6080c6cf8a8880db019c3e286af0b021ef471940678216202417886330052019c04183c9021620d41c387c90f8a01b436087c9184e0d6c5458a7100ca2af2036cc2706b60dc45348ab500ca2a0a033c10b100a2ccc08583ef079218cc17888350eea18e41fd80670f921f141a6855105ea0d84507810d00961b5425e826105aa08742b3839d00da0cb475643fb9c661f241a6873716750f26085880516660bc40b14387900a042a1b0c2231fe90bc6085880516660abc616900a859b2d0c55742af8f920d6c55e40678eea0fbc0ad8c23073e0b341dd85370f56019c2728e9c855b234c3e2427595e22d0c556410b82160e1c319810b005200ac17881850f720d8415783c90d5e1804156878304e90f2615686c714ed0abe57682af15810bc608582f1070f200c59742f182160bc41b0c80316510bc60858029005618cc0c282f10f721e0c30083610dbe3d2415682759efa09d21b7c5430ae909d63d38387079a0dbc54b8a7d075209d21b7c5430cd20dba1c3ca8f0fb629d21b7c3cd14e634bc3d9844d11aa31143534361855a200c5708cf518d6255c4c38b17193a0bb454542f18052042c0c2802b15da2b043dc82af952a1e0c334871b055e2b4c36f8f7d152a0ea45318cf914f60b861128fb0855f316453d82ad8dc2265a152c54314a2286c18488b7111a)) (q (ReplayFast.packedGroup 6 0x9641dc881f080313043be84430bae05444ff43fb89822e6460f89cf18e61a921ebc0bf1ab50ee6033801700020f5c1628259063e0fd41dc43d787ae0bc2090c74d02410f5e12c81790002005c0338efb0eee30143ff8e110336207c1eb8dc70d4a11d413f87c9141e0d341af822119ba356a1ebc7770db61b743d184750e2231d41dec1db0461096600082590efa019c2608e5484b300040338805002e09647e682c59df61ddc1fa8c0484b3000440282590eee3f3212cc259002e05e41fb82b18fc23eea0bcc001002e019c014817902360ef42d9411b858a36bc1f88ed1023505e6000801700ce0ac41c38178877b1df42608b630bae2c6c0a98aa900e10e1e19883ed1e3a1d4c6914179856200041c38179103d0e1e1c383f1002e2d0c7ad43878562019c000831f9e062002162c77d05890ac60338001100a005c1588fcc858b13045b190a10fca09f438942b19df61ddc1f88c0509821bac60f82c4853f15a457041d39096211c41481d301d20ce201dca050f890006000803b166508362fa8800807700ec00083548077000401d8ceb103e1db4033880107ea1f1460a8ac911a505ce40083f514262d8a01dc03b05e1028e106815900323a5a01dc0a3002e019c01d81ab070e1db440083f70f8a1abc3c6403b80761f1400b876d00ce20041f886af1fc6124c5a189c30d962a3c53a81f901160ac44a940a38002251a01dc81f000300ec14f8b1f100a2cb4358829f005205cc01d808300ce3c5440287bd15461cfc57885b7165a0fb458f8b2715fe2c545288a1b13c2028c000847b0e36404c17381bf15121e644948873118a26247018cc714de2dcc1be820314650a7e14f880501710a9678a88050f110a7e01d87bd168215920b9c29f02e620145964173853e05cc852840082e700ec14f802901062bfc55d8b27063e23344988963130e10045938b1f162a00a45788543054a019c00b878f05b613cc5288a1b13c20c040b9892d119237543588741043a1d5c5058b510f2e1c74413417389e61e3c59c8172866f0ecc20641738a86115c18082a50e8205cc19b431f863e100219bc74116aa0cd400180051c3208542188cc71312087218fc029163e2bfc578830110c50b6e3c4811b1b5d0a7e14f8b43100a2ae214fc03b0f8a1ae4247421d85d61c7c3cc41739cbe2fc42a182a507aa2d440b7871d1b2905be72f8bf10f321e5c0b78e86824308547c9403b900a00ec59680b98f7a270c550403b82e602e416d8aff164e1004566802915e22c54346801700ce16dc3ed8a89169a0c7c1a6836514de40c46d78781053e087456f8c6b17ca257407a803b121a0484656431f87522c5418182b714a2286c4f08227063e36bc81887a914dd0c7e1d48b1514a2286c4f084f30f020a7c6948adf0ad231ac4aa895f12b22ef446488551f8d0b6e3e48367100a1ef47d4429f844e40d20e9c853104203a47a04173900a05cc1c38b2c82e700a405c80670356201434680170b6e0bd44f08a1b14a22c546d78af115fe2c9c55d8acd0312150c18486690e360f343d988b7111e222c46a883911e625cc5c38c931b0a31ac5378adf053e0d341ab8a8902e6012c371873f20221bf437d820304d609b4251833b01d237a464d85d91166074c65f429f8612150c4478973116e23cc41c87b3107623541e6833705b603a437e86fb04d609b464d829f0c1622ca17ac7bd04fd0b6e18483cd0a860b1c282829e82e71b8c51040b980ce005c05c83311e2a0fb43c084611a4502e617a83f1100a005c05c8781001e0b6a05cc80505ea0fc405c817307ae1ef418f82f507e202e40b983bd13962c9a18fc80505ea0fc405c8173063e0f5e5968c95150d0c7e17a83f1017205cc1e5831f077a2c5459387470cd21c6c3de8a8905da2aec1ab8a1b13c22a8c4658cf911da26241d983b51bb10ef617a83f1017205cc18f87c482e7005c3718c4081730bd41f88805002e00a405c873f0f0201b6007806c821b239424240b98f7a043440283bd0052005c40282f507960fc405c8fe309e609d41eb89e11436294458a8aff164e2b7c55180d902e631ac8528e4d0c1e257c2f385e50c8e38021ebc2750f8907e611081f881732bc457786c3017104363de8805021a0ef613f8b2c821b00a400b8067100a0bd435780b90de60ef42e885d9021a39321dec3f102b605f46d78b3b168905f60be808b04421ab41d5c51116ad05f601483d702fa0aa21b6c31f0d3a2cb218fc6c70d862a2217ac06710021e041198805002e118416dc7811b5e004c0088d2306b63bda166c275165a1b2456e42758d861b1456f410d8f8a036621b8ade81731f1457840b596ba2ba2036cedb038e004c008897f131a15a400d40178052005c0158067030a02343c18fa707e61f3c5464017821a2ccc08680b5159a019c402806d15fe00a45788b15011a024400b8baf07e61dfc3c18d2100be3ebc6e980b90a7a34c42148bc10b0a037c07e8a6f0b6a126c026900f15460c0c1d48c070da102965378a090801005e086806d15fe005c3bf8d490fbe426200bc10d016a019c402806d15fe2c545668b2715760f341848b2d00522bc450d808d012219a438d80d9163e2ce43a08f2d08422b7c00b87d71782161c226859d19ca29bc4b1896b06b228244ab88d5066a084c7e44017802e029206ccb2700522bc404680911f4e) (ReplayFast.packedGroup 6 0x125a02fc0c9162d005605a87fb0002202402f8014817710a423a405f8052020c03386bd0e7e000403681850056005c02f80bb0bae128c4da898701ea1aa43dc82271f5903d667a86af0dc226e205dc735033e055c0a68bed0e720f0c043842b11de01c405d80a38dc2143a02fc00100da00a4041802b00ce1a840928e81033e028c1a44015816a1cfc0418001101233d4036802900be17646f484a3162e032400a405f805200044048083016a1cfc0c28af3159e017c064cb2f053e2ca205ac00100da019c052c80107ea023c014802b0ec61e32036c02900020614015801700da1fec05281d7180902960368001005200ac00b87fb014a1b7c62040a58052000401580170106019c35e82a910121e540c2806d07ee1fec0528cad019202d428e808b096617242ff81830f7202f41a080f50d4e1b8410540b5801e3a5c05a8dd281931cd401481850ba2173405a808b0966054403880c90f720f0c05d40c98052061401586e102e502ee17e828c816b003c47784c6814b00a40008185010600ac00b80670d7a0aa403683f708ea049428881f10f72028c0418001005206140158be5009e198c10540a387020dfc105406d800200a4015801700ce2004404873f0f0201b40078013002200f636f803c8107200c000405f95660c2457c8b11016a150c3348df4802b2bb4577825315a61b1405d8cae801323cc2bc400180122ccc0048015159a00a45788b150002017c4028b2d01063c743be84c117d62d943de83cb177204dc3f28aa3089a119c38983a906062b7c131838d1799020e02f801500122c54000801700ce36bc04182c507ea352439f81051782113458f8805159a00a45788b390cce0bd41fd8a6f0f7a3cac1a28aa304060d341d480cb06062eb434a40839b5e2b340148af11576020c5e080fb14de1ef44c28aa281072aec56683cd089a020c58f8daf100a2cb40148af11672199c051873f0d2225a44868bcd15be0fec05240a39b5e0ac46a4408384b236ba02fc009002a2b340148af1162a0004033805f18a235241e582b707562f0407e80a480bf0024000801700ce36bc11a8d49100a1e2402f8105202e2f0439c80ff1ca1017e00480670002005c6d782351a9220143c48b2d0e7e2c9c00a8b15157606240148af1143627842b48adf07f611ac5378bc117720d640db80df18ca128c2e88caf0bb22dec4b9897712f20a3c43889511076045432a8e2b019100560048001002e019c00a8f1500be04740338017002a0004004805f070e020a02fcf150236083478a8daf054a405c795401580122ccc0048b150002005c033880502362c9c334802915e22cb438d80151782017c0518b1f1e5a05f456f40a39b5e03dc632817880bf037c0148af107e22e2c0ac80fb0e7e175c2e88bf514de128c3f48aa30742002c131886f12e21c0200acb2d02362c9c334802915e2005458f82db1e5a119c56f401588e611c46d781591d2d002600480670002028c6288d490246066c40f840103ae017c014808f002e1af400a8bc1177240ac07e833d096614240d0849b009a05742e88b1b078e17fc39d818303850576026908d1e8e057475481c38f56093c1978efe82572364223401598a2352440f840103ae023c01484670a2206846e985cd0bae07c400a8b1b078e42340a887c1038628ac1bc832f0256091478941d7811e11cc1cc84b31771048e033800101460adc004c19b0146019c0048f15023b1dcc40f40098336028c000802900121df42608beb1e3a275c5cf815302b60e6c0458d6916dd002617880290002066c03386bd0146023c00b8e7d08e61e041548bc10b0a207c1448015204a075c08386a30f82048c08e81f5065e0e5c0044289802e019c014808b17122c6c144895308923dda15bcc51195235220bec17d1fa1066e402819b1f99083628a8b568337028c0008e7d08e61e045e0903b0002019c05184731782023c00b81ab01ee041c0bec7e1171103de239858517821e04402808f01ee16740be86f30d45028e000801700ce028c10682b703360fd418f41a1805216d4201419b8336083403380170002028c15b897d063e1ffc0d28bc108ee0fec507419b841a019c00b800101460adc0148efb0eee06940cd81a1103e382c5e085870bae17442da84bb0bfe060c7c3902f07fe013c616812a87ff088478042b7856e20147e643fb81f63b3a17ac7e10b450ade033801700020834051825985623bea106c00100ce005c051820d020a08d46168344841b08341784233866220ca106c00100ce005c05182350466083211ac1a5034204945e0423380ce005c00080a31a9220143c482f5205a405c5e087391f5e40ba0bcc7e10ba1028e00783fe8107000400b80670466028c1ff400180ce00a4000817904b22c540418efb0eee0adc2608d75183e0fec38b8b2d18e61ab4226846915be207c260871704c60f2c566802915e21ef43f28bcd1546174c4838303075204dc11a42b7800205e4033802904b2020c58a801716660b1477d8daf03421ffc1e58777159a00a457888050bae2cb425187bd15462aec1848aff0a8642941d482b708360ae41d488c106460c945e48a51143627846c289b715120ee40f681e50b9e17644238d3b10423afc1108c470845106e18488cd11d634e46ce820315121a947fe86ac87732f2446086f10ab509660bc800100ce))) (q (q (ReplayFast.packedGroup 6 0x106e358874b21861e5a20cc6670cda0862201c8250866209a200c3091d4228721ffc7110a2a1c521fdc7791af50fde388871709ca13121f9cd71186d0fbe1f48efc878f0bb4363823e8787199c21a8439004a331c2a28c170e92267c44780350fde07344d589af11ee25c44c58e6f0b76397c05884fd105222c448984af0e3635545ce8c5b17450eae0e686b10cce17842f1815d10963acc44e8687112a0c641d5415d8d62057c393815c8757073444a8301062a1a5c10b43a197062b721cdc7491e990e662a28876872f255c5e48bca871b0fc41f7800e870f18f400742f386020bca0c1cd5f03050d7614283a286b340440468660869311c419ec5850c5607f62c482890b0907660ec81fc83631ddc0d88c74865f13947dc832e847316342c3846b0b69022e3a18b2c8113152c11c4087810e022c044800e865f1c1c351432d8eca1cb43d584df0e1d0c7e11386dd1ce10bf606581eb06a20c046698bc519d90bd63b8876f001d0b6e731858c8593185458642b188d227f2118c6dd04610aae3638a8a85530de46d5429d8e7e35da008c5a90096004213cc9d9176e003211cc615186627620e3c82510ea10642af412787e60fd4093800e836331cc38b40c7809636dc07e85fd033a399204ec7ef05921fca033c5450c2a340a02fcb6d0d25010e2958da4807f012c04e403d978623c476f4039924a2e0a017c7af060a0c1c4148cbb10ae1d7c349401b85560bea009c5db0a8a2f42008c5390dd2127a007c00f00ce36ba007c011001e004c00d8ee7038d007600686151b45006e021803f12fe004400780130552006c810803d12821d24007801100260aa401f897f007a250400d86b100722674810860d0fde26b40178cc7003900be01c899d0022004c007854313361eec6dc401d8072267470c860d0022003c00982a90036239c00e802f10be295c3f78e0f135a26ac4d789591266262c2bb86670d262e3c4cc8bb1145e373c741815f11f202bc5ee83471042388c1a68381108e07ac0a680c7128900fe01c899d0022003c00982a9003600fc4a086bb0086408430687491941010e008800f00263ad201fc011001e004c23d8039007e06c449e403f8022004c0078043133600fc11c9020807f0044009800f007e1efc51782a90036295c63a827900be348c3ed893a847300e44ce860d047109e61808039133a004c008800f007e0aa400d8a57000231d4520805f0a963a4211cc0110026003c154801b1e8a1fbc008800f00260aa400d86c51f29010e008800f00260aa400d86c50a5600e44ce8da5126e0004810860d1e8a3e543f7403985b61f640218f5b05b6165c0e3859f128a166c4bf80110026003c158899b0552006c13c8941005629042ed80391c460d7411c40398022004c007829d055200e47de429d8fba0b6a13cc00f04f1010e0088013001e3ba416d859f128a0044009800f0562266c42f8a57176228bc0658597038e0aa400d859b12fe14ac473801d06fe388c0db82ed00861b4c627887310e2262c48588ed129a32747868483134a38b43298a3d053a0b241da8e7e85b7004c007801113f10b162a287cb1f110ade36c8dc6856316444fc42a9901e36e2152c6151999019e0098011001e1f245a1837106ce019c4cc406b80d609f47e9420b962e055c105429f8b2a2ffa14ac09300a2095a146c1f30cea2c32144c583034e07f2102c36305da07ac1ec8c37060233344d68c03040a2564461888f07660ed464f83270cd62dc212ccd910fdd094e6f88e0b01f64062127c4a90eaa1bea122ca3f0002296211cc2ed0d7614ac02181b70caa25344a788a51212262c41e84830d1e0b9211acb370c0e2c3210fca45126108367f3885e841729c455e8b37161a06dc3038cef1f1106ae3068c3481eb37ec00081ab01ea2b920facdf9118e19720f9c43715c1075e21b882283870f6455841ab81ea35120d0c8c71439066e31785970b0d0666527811883073a6c72b839e82fb1c947c6417990222cda0b9c45108aa2d4a0aecba70f32150414a82391129055e5868b170bb62bca0a8cdb7068e0d14317862b14b5053646088f91d060cac183812f90420ed4423412383f6131a08ec8311206150c6ee85731a56000c22f411b8c7e000432140ff965a2c7c5b98b2681eb15142a18af6819307cc10f825c816b350c1138d86815714b40f788971241029606c8af0802f19a438d906519690006000880b002d020e1ac8a6e80cf217c52b832c802f005c2f9800080bf004c0078011131900ee2968796805322c448980aa802f0004403880d0075005617682091502104a000c00100ce00a401580150eee3bec4048083030a005c0528eaf1c22017c2e88587016a1f64352405f805200040c2801700ce00ac00a8efb0eee020c40480a51d5e017c36f86a50ba202d658d89d318e61c42052c2c5098235d44ca857e80bf00a40008067005600543bb81851df61ffc02f84751e7d01b64618a4880bf00a40c281ab0055005601480010056019c0368015014a1db40418e530e7e017c5794015816a1fec00a8083000220240368029030a00ac03386bd0f2a03d406440f79abe04ba07ac08f01ea1f5c7cc8e9681eb1b7c232850f1fa90326000880900ce00a404187950d7a0054036808f030a00ac06487d71d2e06643dc87d30fa2357c09785f1159d032636f84650fa2) (ReplayFast.packedGroup 6 0x2c0458b8ae1161a0b846d287b715e505ee28a87b5166e1f4c3e787d10a1a3c143da87b90e7e1a8c23983930d4a1edc000880b034a18f41c38289121e0894027827b02f604ca13dc1570a3611e4223827b08c20e8457941a58d4611cc2c38801034a142a23ccbc9129611e228dc95d10722c3458b8aa514e2264c579450f8196075a286c0f70a2a143c401850c8a33151472d451581ee1d0c3da8b288a23106c5db80e48a1f1fb4591450d96422cbc3a08b288953325c59041878dc2042c3b28c490952061c00745098eca1c42283c4350d0d13fe3a18cae89d71b8c62a439b8736332460b44e58dc630520bdc13102f63aaa271c18506d5136e3a68c2889b30ea45c244d38dc23052268ccc1134e3d32064c04b019214e42d48d730942109406990550261131e3178d1e870f18ec1c344c58f6e061225bc62b0c5e003a259c6dd044e1a9a257c76f056112a631a8631001d125e1be849683b316242c280fb03b1125e07e8be4832b187c0ca449182ae2dfa247c84702fa07b4345448d984a1d7477c404580c2136c26982fb1b9a0112236c1e50d0d027e30d809e8657303c235832b16bd112e07080c3022f157c5278116888718745fb441f88d63fba0c0c59f030105960f281651d050af628382bd10a5020636284370e4e0bac0408987193907a6362872703d2379a20dc3dd1631100e3a8909087231edc1c081090b3e03f46d5802b0b1236dc28b81a90c81076e0ed871086d72b3c3da8acd0f7a3b321a9c37d018f16740634327860e031419341658f5a1ec40b24309913e086217dce070d0a1a0c0f2840285c716646db419983321572170cb170a562cba00ac357002900d601a87a082bb01840ae41818212060216ec7eb09c50b4e1a7848e85a3199c20d405f8cce017a0d0c33103410ae618082b883571ddc0d5424f8cde093a167c777188108ae0aa822a82bf1ac40af41218d6204820a7c7770e1d021e0a7808682ab055404341038206021a068c0d1010d034e069808682b7056c04342a3966e325c0fc87f0853b176c4404201961a2c5c3018b0083f30a8c59b40bf817e037c09841f18c2a3fe20eec35b157106c60078779188106ae4d481b0830303f41c0804f1a0e1ee4843415181fa0542095c61506d62762092c6df08d60a7460741098702167c6db8b4b024a273408441258b3e2d2c2398db703520802084d02f0b061ce2083c6df024503de3da8b2e8037098412e8051059e0bec00d806f0e2a3ee40ee402d8f6e006601586e102120b8460a8001005a00ac370801901ee003c09281070f721ed40008c490b4e04dc09541258dc20e142d5862503f6169c2e681f1211a2c2207bc019070a00ac3708001011e06042d58815037a18a43dc82dd024a067c07b4181800200ac00c81c502121b8401687b50f72000459b81f50d4a1a8c101844d15e606044d688cf0e1606ac580418183022cda095cb3703ea04ac4d58181a0d6277a084c0190056000401687b50e7e060440a87b905ea04240e2c59f01f63cc20c0c02b01460004016810701b600040fa87b51e0a25ec4d589b51322128c09b85d70cb21752091c443181d00663da87b900320004016881515e900660158001005a1ed400c80a301b629c42fb8acf21262c0471b8abc8033006401581070b2e188c60082e3187d041e3da800110350066000802d0056041c00c81f90dc2048c351846503023ec410187b90f4e1ed45948a71165e2af48748aa50e860d4a091c0010056041c00c81c503f200b43dc87b50e7e048c168846506120602091c02b0dc2048c000802d09c21e2c0478dd283f300ac370800108da3054047808d0f15006600c86e1205e124c16886a9044e112a0e2c7b50002041c01586e1005a07142328390838b1aa411381c4821317dc5798acf083e2a92083c02b0f6a1ee43708001005a021c0fc822117361a943c582d309de0234083848d08d6042439c81c4891b1ed40008390820f00ac04382210dc212342cb8bb518020124083837f04bd123601586e1010e0884352873f000200b4084873901b60c260fa87f1135a233c86c4123800212dc09141c5966e41ac4f589ad126607142fb8a71157a424c5c08b0083032cac56880f5157e0c245988181091a4112091c4910f0a048a249c4710d45124628a878b19be0234275448f86020f64601448b94e22bcc5708aa51d4e2a2a243ca7118de2bca23ccb2f14e22c5c6828ae088c31184588447794e22af45528b1715e6261456744678efa1dfc00743a18bb6264c1d08c6b14c911862308aec88c72494682446194d62c1c4c98a9e88a708845da444b88961e2c0478d088897408c32544498952212216bc2d71c7a02ec1bd4401860622da1e6c3cd0801111e2238ab0858b176c162444795aa29fc54c8a6705fa2b9a05ec0bd010d11161ef90ba8887166c36f846b1ca60cae28d81fc83c732548098aa31522078c2218a9883c7404c6bc83db07ba27dc51686c70e3633044c38971173a32bc2548b51115e0cac0f481e304dd110e3f587b70059110627f826f116a245403f861b11050cae334901e825f3cf4799812f065510fe7b185bc88671b4c78641a78a2e069c0074009801222da218c2270dba1432214c7690ed6003a210cf33064e3cf41958307076a3aca0a6c36303d61adc33389571182195c3438f33064e136421a87b10299)) (q (ReplayFast.packedGroup 6 0x19402986508913014c03286208907014c0328be688eb019475f443d80ca014c47d442b80a601947ee442580a63faa1fec06500a614021dbc053076d0fe602980651fad0fc6032854e879b01940298b68870b014c671435980ca21d216ec0651b7d0b5e0298dc28593019470342a580a601946c942a180ca282a122c06500a6362a110c0651059001e032800683ff019441541fd80ca20920fac065105107660328820838b01940298b508387019402988568377014c0328852836301940298830833f0194029884c80ff0194029807e8337014c417418780a6213a031c05300c5060e029884a82ff014c413413180a6211a085c06500a6316a068caf30bee07cc343408f8f9a2b32032c0d1143604c40688a1b00ca338450b406581a2286c0328c691401019608589f301a2286c3e4808f14221b740688a1b06ce0d6c4fb89fb044e30340328fe72209042e0688a1b02161f22098cc2713dd042e0688371143503ee371846b0b3a0762047c08f01a31ed450f408f9932286a046d08f07fa0b7c16b404387e20e741cf809b1ad6010c1f8814b0e621c3c3b38efb1f9d010e1f8839f073a026c6a5815502961cc43878d6b100e200c3b3873f04fa01c40cf8efb000202340478b2d16162c7c58a87e10f762ce4578866701a2109421e8a1515be010c57f40d195e2151458a84f1085614fc244844d1a5a2bfa04dc28504fa05540a584b900e1024e7dc89ba804f0b24580401d8dc2009c3518779003a07f42cb859f0135007637080270d52080c051801b0f6a1edc6e38b2f1e0a036c00e8183026216b4025849f1b6a206c32f865b1ef5009e3da801b0f6e028c78286e1004e024c00ec0db003a1cfc352820301a2131409840d186d607d455e8a7115e613645804093804e042c370847108e6048c00780490126026c0cd8fa304421f4c808409b8146006c3da87b90f6e082c0c284768127042c00780a30f6e1ed400d86e10eca39c41108fa30336024c0c28635030e43ac1fc8aa902fe17fa049c7b51f46066c3db820a804f1134051801b02161b841c2802701361a941018221012620540d88493202a167c0e280fb0b0e068c0ce80bd0266034412589ff065a3ee20d8c7b50f6e025c06d40938f6a036c597809303071ed43db8f05026206141b581f51a6e014c4f28a1f157a2bcc5708b0121260ea41a783cd13460ae46668cf71c0e0b9c7c04131961a2af45808301069e0a92049c0932029026e22687b50f6e3c1406d873f0eca1de4007809308ea026c4d689ab12662364285818503ea025c4c184e1026e2f6a04dc1c3030a25ea04bd09305b9024e3da80fb0336206a013c3850dc2012c2328469004e1d9401fc6a106b1009e02583850b5a1b8408581b116921edc3dc87b500361a9411080f31aa604c40dd81bd0306206c4ff8d69078a1c4401f82a1004d006e08586e10002202c3bb86a30d4a113411080971006026c3db838510121ee4122801b012607fc38842458002202c063c1571602080457981f3043d026e37087771006042c26986a5012e080c351844d101600040638b01162e2c3455e809b034b1ee455240c7900629c204dc6031861025e3bb83870fa2069200dc04b00350256029801f1a1e011a03bc0e707b209e2029ca5500a6144a03ac08700e101ce0f7868680a7014c3e440578c563722029c35b146214545148095149a014c52c8c99148e01561138f0080a70d9c516835b1462120c521807700ea01cc02b809700a6026c02a80c71476183432989491786091464c8cb6848b14545148cb306ed031e1b38a2d06b628c41b98a2509060d3428a8a2900ee01d4039805700a601545158227196e1f1435f80c7146902561b38a2d06b628c41b98a250a2a28a403b807500e6015c0298055012a147451d4095848a0d6c51884831486025c04d860d0ca6253c3618094848b0d6c5188367145a120c5218515145201dc03a807300ae025c029809b00aa09142928a3b0c06194c4a689331382037c606851a8a4b0d9c516835b14620dcc5128515145201dc03a807300ae014c02a851d9456089c28dcb41196d02564c5890b012a397a241c48306b628c2241c48306e62892241c34d0a360d9c51640958e7e1454514809501361d2452382270d5a305422686e3090628d228dc51b0f8a145451486af01921b0c526451b98d228d228ac515145a38bc3da8a548a2b32543dc8a508a271ed4528450d820a406a285cb0d1aca2c0220fc595083d138e08180bc88f3286c4f08b5288c3028c01544478a4a1814326429d8c120a721d0c66d061e223213dc0fd069608bc13d800e87274424882834484f7166426341c38fde070c3f8401d94e207e455e8b010fe2039c4d6801d119e2c3464984e283e300dc3af83db12c9070e0f881c2845b32fc216864d1d6222ca115c36b119226da112c6d91ce105ee1ce83eb07d2003a0bcc6451035049e64d85ba81eb145407a880b02f103d60bd851501ea3ce4581411b824e3e6a048c091011a046c28940f79efa31043e983f51f2e200207ac2250a1a03dc3e7873f01ea09ec4018b291e0a028c35186a51efa310454587db08ca08b41fa822b06d50a26093837684f7145406d40f58e7e1f3c28a850d02f603d210fc21f116503d63e187b70f6a3c145d986a301ea2cdc2fb8301089a00041008d2e844b05ec79280011006) (q (ReplayFast.packedGroup 6 0x2cdc83880671602060401640bf812e1edc57980770ace151401687b9091602fc0848b00817f2b843db8af3005a0e0404b8a8b0d9a013c2fb801b00ee159c2a281f3166e2a9484d8eb701a2055c4aa895d0b5602de6178839001a02fc2af4097805a028c016837f0bee006c03b856715c21edc5798b37164241c435a80671602025c2cf80fd1b6e18041d7409795c22c8435a801b166e41c43dc8aa5005a0dfc2fb87b715e601dc2b3854503e629c402480cb0a1e157c67a892312521b9c5d58b871f2639ec09a4077805a2b843db8af3005606141b587b9154a0c0c2308a8b21361b3403b80d112be232404b810914e20da46694097a1260a3203bcae100361edc016846115161b343dc909b030a0dac552830300562bcc0f98b37219e0d8c1d489b71d1a231446d88ed170e0e3c7218dcd04c62cbc38c8508805b1ee43db8097030a0dac10480770b5600b400d8ac4812f082403b85ab0036167c83587b721262c04570802d15161b3455e8af30ace055c0638b7f089a2c8401c87b90db22a9484d8dc706020a3203bcae10f6e2bcc55e802d151629c417e81a4805b1edc00d802d00ee025c105403980722cba04bc7b7005a01dc0c287b908ed01de03b802d04121edc2cb8097161a006600e8018812f29c455e8b0101ce006c59b81f904f101de0168209157a1edc01580970b2e01dc58040978f6e00ac0b5402d84122b843db8af3003616ac2cf8b0120d600b4590802b092100b610485ab0036167c83587b721262c0458b810f157a2bcc0f98ae1166e2794370802d165e0b843628da5161a06141b590e9016e258422480e912aa248c4a484750abe36147248861091e033a016c6e10f6e424c00d8b37157a1ee45528301005a371c2268096805b1edc579802d0bee055c6fa420980362cdc55e87b715e607cc57083f704122a2c3dc8aa5003a0c04594802d0bee159c2a2888d12aa31ac1de8b2e8413006c59b8abd0f6e2bcc0f98ae113ca1b34782830106a207ac1158225030a159c0fc82c5162e205459782ed040a082416980270c3618641d983b517be07144ab8c9f02fd0a362fb8e6101a100e601c8af2844b3c141fb8abd06d607ac1a8830115c21b3400d8b370f6e2bcc0f983a9136e331474688bf0bee23b45b38e4314962cbc1018224845707ac3db8af30f5a15143438b0d12be06141154123851a06e201cc1570072048a1fbcabd034a1edc579801b0056159c2a28b210cce2cdc0f98ae113ca0c0419588f91c1a22344b181570bc2255440a8135165e07b40f2899f08a214da1dec815058a2c5a03bc01b0ace29c403b8b3684131d441048cca86571edc5798b210056199c2b385451cd90b5621e8130852713ec0dd90b8851b067c44440b7957a1b8400d8b3706d643a4621857b135a113446780b71f3908b60b382018a5a018c49041db9b6e2d2c300844d05261fba0d4c1a914b503de00d8b3701ee2bca0b5c01b0415048e58b8157046a333a08dc41f005503de0c28aa706d5006e0b5843303b600042b3880b02461ee42d68aa50f6e055c57980f70236006c55e85f706020cac58b800104022c042a5888f11f222dc4a68931107208b207bc1db0f722024219828d0eee03dc00087770d4a1a8c234846507ee0b541de41238f7229c4552843303b6202c58b80010f6e048c0ab8af304023aec580443383b61b7c0b5428d81ea3eb20edc80903b61a340b541db96421edc5978ae103b61b144058a7105c200040ab8af3051a07cc4948b87121631ac6e88b2900362a2a0edc16b0f6e202c58b8b2f15c22bcc0ed8a8b00362ca407a856883b72b844058b1715e600040ab8b2f05c2159c11b86d30aea3b243268b010c02042414681f312522e1c4c5890b18d63474219848116521c6439f844d18ea3bec0ed903c8aeb2534493828c8adf22bc0e24537818a033423c430984420c22299c6e90a6e128224fc86903850a9e2348533093d097612e82a704bd032637480c88adb159c3e28b0a82ef05dc1f7456b8e9e07122b3c7b5161915960508da118f914ee49389330a7511265e18c2f0fea355c45942cb9f861fc20e6c1cd03a20b2a096c1c3113a085a079c1bd01e604b21e8c26b04ce112219fc3d1089102f619f80bc8a9f06cc27845038cde1d2428187ef135a26ac66389710d2213f44f4408b81ea022c59343af868e0d1410183ae8a832c5457f91010c060004585453f9c8e11221f8c5c30b7e0fc42ef81828a7b06d40d98879026114ee4a8822c866f13c419b41ff83fe21fa292c3b50fa911e60ec813080cb06ec098405380a611e2022c06500a60112247c053091d136e032805309b51126029806508910bee029806505f50af6029806505791106032805308810576029815c838f01940e343ab80ca014c1d5417d80a605f21cbc06500a60e5a097c05300ca04ba0a6c06500a605320b9c06500a605ca210c05300ca108212cc06500a60962017c05300ca00ba042c05300ca021208ec06500a6047228ec06500a63aca102c05300ca08120e9c06500a6074a04cc06501310056029806500290ee60298065077105be032816e8067014c019451b80ca014c713403580a600d228ac0531b75079e02981e68a27014c6c6450180ca014c6c1430b80ca0c2a278c06500a63a1a270c0530bd1136602980650b49134e03280531c0513160328dee8927) (ReplayFast.packedGroup 6 0x243a09ac0df06e9028e05184ac8267119c3874125860e07d208dce8b1e2a0a0c1c340f58a9a23e204dc3cb1dd501d6141827d0136003c25a84bf00e9039e07380f4822732b481d82da81cf159c58580e706e229fa073c113069a159c585856d0d5e1acc582811b15620ddc0738c0c8237159c1ad8b0a8227159c58583671531044625b82e282133bcc0e1410791720bba07bc2e701a103d62b387c91615039e1a08d8681a301fc1f340c7818e2aec6348aaa8083199c3a486c7135a26bc4ac88a5198e262c3438243133e1e7421680411a8d033e21c843512ae05340af8536818f1ed455e40bf97c61e9205dc51915e1008e10a83d50669007e00f8023048502de1808338814707d4489409783f602ea049c1bd01f204ca02bc4370d9a276a01bc30107b2377a017c8f11cdd00b63668eb6805702a40b0814480071ed400140278bb6118c5c1401d860633ec6e289ad1356223c4b885450b7213fc576401b8956129413384788007000c40a801b00561ee45528b37005e00b401380a3003a00da016c02b005a006c3008e5320d500be015802d0f6e041c8494027805a00bc53885ad00362cdc58b80030f6e00ac3dc8aa50d1a1b9457980571602078456781850ace055c0134057805e29c400d8b37000600ac3dc8aa5005a3b0c08480378bee0fcc55e402788f601dc0138f4d013a065461b8505023900be00d8b170f6e1ee45528af301ee159c0ab8235073100ae00188150f6e2bcc00d802b0ace151401680030dca2cdc58b8157046a00dc580802f154a01dc0498a531822037c1e58bed03f100be3db8af3006e2c04015801b162e08d40ab85670a8a2c84333802d00061b9459b831300ae2a2c84d86b71a4a10d401783f300ee024c55e8a5318220e044e2402f95e62794538848701963a944918a39175630bc22d80e5005d015e3db8af3006e2c04015801b162e08d40ab85670a8a00b400186e5166e01dc0498a531822037c0fc83cb17e500de3db802b00362c5c11a815715e6159c2a28b210cce2cdc0d2887707e629c41c88abc8007006c40d802d0006166c597801b0f6e2bcc59b811b0ace151401b82370f722a9404b833101460dfc5908151098e29c40658365015a0c0c5678057045102b6358866711f222344b189ab117e123460b8403013e3cf40964097805a000c3dc8aa50f6e2bcc00d811b0ace151459b8abd03f20c041a78097024a2c8204bc6671b120a8a01bc003005a041c3db802d00361ee4552909b165e0aac5458af30006046c2b385450c8a11ec59b89e5164212a400c89571d0617b40af8c9f086a14dc0a640198cce258c4c389ab091a00dc3f7861b03763464176891b13a9000e3db8003030a006c00c87b9158500663db80190055024e4d88951135a00b43db8af3004e193c2d68e3514e101de4988933179226b465f855d086a0962013c9ad0a7626c2001c01b166e009c58080030036159c59b802d186e27b47a687f3157a2b3c39f84a901ea0f2c3f386df0f7224647be846501263104386804f82aa0e7a001cb01165e006c59b89ad135626bc49989711316142c001874f08b613dc27e8b2111a2007454582ab1b4d000e3db8af31602006c2b389ad124e01dc8498b37004e019c499850b089a26bc4c58959165e00b423d89e5009e05fc39382eb012e2c8436f800308be23f448d89190f3605e4296400380362cdc499850b124e1edc8498af313ca000c00284350cd602b40e3404f8f6e2bcc580801b0ace26b4493807721262cdc01380671266142c4d7898b12b22cbc016847b11fe013c393809708be10d4335855f015b0bfc0d24097965e2cdc4f28c9702ba0e6a03bc4390bc232fa033c9ab11ee26b449385e30aba05842de404f91fe2c0400d8567166e26b4499800d01be142c4d9883b135e009c3db9093165e2bcc4f2813100ce29c40278abd03f203a4075847509e2258444783f3076e0ccc20640678262249c28880e109e2071423a875107b6223c0e6851d0abe044c0888412809f256400d87b7165e00b423d8af30702013c590845f01461ee421a866b21360aac343404f965e2cdc64b86b1075d00b63dc802c8093027c04e81c48073151465f8923178630bc478809f013a00342de80ad006500b6552802d00920e0405f804f213600e4033859f01fa36ac5a58db7068e2d247af4067812e01dc3db8af303e62b8400d8b371602009c40a815716fe087c590844d056d00e65708a8b0d9a013c016804907021edc579801b00ee159c2a281f3166e279459780390b56019c0848b01016e327c343842f03d219b429b836317a902de2a28955016e2572033c04900361edc57080770ace00e42d58a8b0d9a00b41c08af3166e2c84254866700ce031a05fc02d00920e0400d80770ace2b843db8af3166e028c59086670d6a02fc254803900ce16ac063c151160102fe0248077005a2b843db8af30036205458b8157046a2dfc1c88b0080931edc579801b00ee159c2a2802d03e62b8459b89e514e201243dc8aa509163a9c065855f124624a44968bab170e20ec0518b21065604d433386b5060a0c1c0ef81ed06320c5405f8203182e306434984510ebe07f40b988bb035e0f74177840a817f0dfc1a1825707963c9a04bc7b715e601dc2b38545012e02fc3dc848a817f1edc57985f7003601dc2b38ae1012e2a2c36680bf1642))))) (q (q (q (ReplayFast.packedGroup 6 0xafa03dc38500da036c39187210cd22fa41cc83d3075a0eec2a4854702721fdc0f289ad1356230c46c897106520e54031819b122e21fc03d8c7e8777036c3348f6a875b19a411a85450bb60d440ce8993187a248a1ccc0db0cd208d45f482090a860f2444784011ed625cc41c8b9508ae13f4152438581b60f4c13686f901b61c8c390866902710d4624b8249005a37cc10542bf846a28244db819d092e092210cc0cd124e230c2b08681065104e611a8be91ed61fdc16e89ad0262249c46185e706521a04241406d8d1a036c39187210cd22fa45d983df0f7a068c03682bf04d61be47b587f70a92150c1ac82dd135a26ac433889b0262230c46788d90762375c6a08a2706a204e410c80ef06750afe0d1828197660f7c1c5828113bd01b60d18bb3071607944ef83a900da26b2123c22b0e361c8439181f9030a0e6c1dc80db0cd208d45f481770006091c5d9844507be26b44d589b31ed6331c46c883b07320c4c7c283bb057e0d6416e88bb02620eb40da8385071d0afe13682be877719f46a884c487332ecc3348445135a378c46183df1ed626cc391872117d2068c1dd82dd004204c41d88398877719a413681e5057f084c42c424783f208ac3348723030a0e6c39083b90f7a068c5f4822b046a036c00183bb0716091c56282bf07a60ea46e289ad135626c42a48547141214f415888d912a206741a9838f041609ac136852103ea10aa1ddc5450bb6223c7b5893f07c20f8c29f85ba87730c0c1dbc7bd03450ebe4708394873707e43dd81a68733068c5d981751f050b964f186b504123e4c10182e48723335411a4065836a06cc032438d83460aac1b18f3504910e260a081c4870b104413582ee830b06141c0421f88b210d410f40c381860c521c0c22b0e3608a20e9c5dd03a50dfe0dd817c8423117447f890303fa08440d84357834607060e087c883a7177c278417b86be2ecc1ab8248819f1e6426a879c80ef16a402584990a6a14c414a8ffb02f5016e3d681d2808b016c022405d8c2a01da012c025019d016602e805883d3035c0f440e78baa039a1bdc5cd01cd0de62e880e682b7056c073436d8bf6039a0a9c15301cd05660ac80e686d317e407343558c6a039a1a7c62901cd0d1e31280e68683188c07343398bde039a199c4c101cd0cbe31880e6865b130c07341e78976039a0e9c7af03a500e630a8038808b135c022415d8d620f0a03bc54b00ed016602c815c803f007c0f3432b87722f3a17dcf5905f50c96012842083c71d0c0f140678a8a019a18cc54908950086010853681930de40644315804a1472153c6db054d0a263718288850b176c5c14075850a01d20eec1dd04510bfe46f817685fb288c12442b384423dba106c04b0b52024c113804b041907061b381c084bb012c371825c83533f640d482e48383288c0ba834d06e6297c17f82fd18d22a4c02581c1041b1b8c5f2825d0566083217fc1751446089c0e042fd838205d41b3837314be03e4511834d17c90be62eb80e684bb089c275825d1e36350a111c2e3096e088c17242eb954a0d9c0fc42e581fa0df41a342e1845208d40bb82e504150a061d482808007000c70e40bf800602fa05dc003017505d6001817485b7000c1b642d380061502047c003011d08e6001823880a7000c02942cf8006393a166c003059903fe00180fe814b000c05240d98006036213ac00304e90b160019066856f000c86942b18006342a157c0031fd90aae00190a48547000c726428d8006330a133c00319ad09660018b4c849b000c12642578006315a125c003071109260018a88846b000c58a423180062072115c003164d08a60018b2c844b000c40c420b80062b7a104c00315fd07ce00185b4834f000c57841a380062a8a0cec00314dd05de0018b1e829f000c379411b80061bba063c00316710246050809d037500ce04e80328003000c4028001041101be60e854b015e386c45b88f50b79013e2a887c4800302443b3800100de035c763804f17160e1c80a81771e2a08c463a404f8006201459987670122053c0638003012201bc763876701ae053c402880d00020ac44e386db13fa0b3c232838d084e3ee40278801065a1c3426f81f3034e067412582490f7e14cc2d880d31ab5031e6758097812e1a8a037c091029e1d9c38888050002031c639806f1f7242546e340c78006201483c8e70812300043978091018e1e8c1978e7118e62e62048cd690ece00040c280911716046c3d1817705e1024604880c7900a0d540c24091830a203439688050ece02443d180c7071a3f8c40081a3055e304c18f83bb1c65031e3b387a30d46061428b82b11e2a2d0c06341858006163a0bbc1851892003a08dcf15023605dc1c341d38cd619b40e94083800629840418aba84130d5459941fb8006331c3e380fe83f3000c59941f385f21eaa0f4c71100ea1c3a0f0c367167d077e001881680f701ec0a341cd8002039a0e3c1b50a9d06f61f885dd0b7d06be37e83d10df5048e47689ad02ce104c5fd809f024506962b7826e830b0a0c763832f06f506060d983dd081d036e06d8b3482f312ac252847882d71d1c56341579c7e193c098816d076a0c920aac3a71ff6105426481b5026105460bf8f7481eb0e1418380f48253085c0e5800518fd02f607e8db70b1a11c469f8dab06961ce409480bd02aa) (ReplayFast.packedGroup 6 0xdcc532427987a609e214dc221113d006e37a80e317d21bec00d86fc8217069c2a286f501c62fa4445888f1ed625d449f83e30dfa06bc2f1810a851b0ccc1bd426f84ae1c42135c7030dfa1d64256426982a6096c501815a84b70cb4387421587ca1d7c10a82ca848f1d442b541cb83961c3a0fac70f04b6072e0f3807081d703ac07480528363148c3a78ce9088506962a585db1bba157406f83d68337199c0bb4191860223e4446888b1d12261c4d5895512ea1e6465a8b610d0a1e1c37e84ff05760794220418f8cce1d246cc418983ce0dea0c3c1d902f906160a980e683033fec1cf40298bc604fc014855a82e30ce41bd41178196045a080d10902020d120a4c15b06f104f635a820a822b05b427040e3800a07e440983808153082416990ae80c70b040d2403384121ec44a6894912662f0c5fc81950f62082416980330aed00be3d88607087e1fba014c02f1245001600287b100c60dac1cd822b030a036c1c081f90e461c84334823517d200a40548301060a0c1c5d980e3135a26ac4d989271266331c4b8883b022a0c6c18e8317019a032c0108181081a103c0cd818702620c540ce843d10d622d474680ed17461abc7028705041212ac253841d027a01940bb8f0f0d31045611a855d0bce0c542af40e386262fa479487f101422fec3f9818f00da05dc3ad80650c0e04c443d82d7041e03341da814902e223aa054c3b703f101b63f8875b01422fec0e2402981b608ac1db87b1046a2fa4182830707ba0f6c01480650376067c0e2813110fe0b5c22b80cd076a2f244938851129605243038f5080531d6430887ef135a26ac493897108ae061c09888b503b209bc2538b94800b07e41cd822b030a036c39187210cd208d45f4806d02ee000c00285490a86082401483cb055e0f641ed83dd015206741db81b7048e0d94065886f135604544c7849f01e102a607e8fd9055236ac1a5824903460d3410186b703d60a6c7c9402980522ecc1cd80050a8e15241158669030a036c031806d02ee000c054872317d23ca44d689ab124e230c663897101c6092435b8dff1f26306c0fa88b112263a645ca84fd18fd038e1cd80050a8608240c280db00da000c0bb80e306a60b9410540e3873607e411587230e422fa40ce8147076d00a61cd8005030a036c036800302ee018c11581f90e461c8411a8331005218443fb89ad1356233c4b880e3066a05863de817481c7036c11a86110a8e1524001817704562fa410982dd03ea04c445885e71d322e5427a81b5181500a62a182090a8e152433480a90e4608d45f481610c261fdc4d5897101c6084c0fa802881c708d430987f7135a233c0c48fc506760cd435a86b701be038c1a6820b049206742ce804b13b905860548be9084a431c2a185470e4219a434c89f10d6a19f422e88ff120624441ac81b1095a09a45ca885912f100160c280db00da05dc031839b04561c8c334888f135a3ca406d8235045605dc0018d9b0c22184c306866911f2258c447897301520f641ed81c5038622bc480816104de072c002869913e21ad422e4161838a24443348b9518fe001420e8c870d321adc09640a9846a181c2a28d9a80db018c1cd822b030a01b411a85450cd239ac2ed854501b6181c39187210cd22fa42ae888f127e39bc0b0819b10fe02a20a2cdf3033a032c1db40a98a8a223c49f89ad0b7639bc37b80a9028a06443fb406d873608ac0c280db0e461c84334823517d201b410482d30a86223c4a689ad08363d4416a87ee80db07e4031836b073606141c0822b0e461c843de806d079609ac157826d817a03f4876807a84d71ef40d18be9033a09ac157406d87020e6c0c280db04561c8c3908235034601b447689ad041d09ae117807b001621bc123cbc91182051a117cc8307d208bc10cc24b0685083e0d18be90fe22fec0c7873f0eb60194098838d20f5063e050843d0fe101b639187210e362fa449388c300da06740a3c0cb06ca37546698f3d02621a0416e855e80db256406d8669046a2fa4129820b00da179c0988139092e09240f58dbc827b02f403d87711ef904e646182ab111e155479e82dc80db154c052820b021e233c49389590ae208d45f48e130906158c0f280cd1bda066c0c3824910d622f424b8bb300da0bbc1558c810aca03ba036c66904d20794107885a8017154c11a819d0472037c0054063873608ac0c280db070207e439187210cd208d45f483b900da180430386130c221ef40d1813907a604f4461818f04320714135888f0cd215242a3824700c6066c48b887f18fe051c1d78978848f151c2a4866907620ca41c781e511ba001c4ba891718fd086646182d702fe086419481e506b1063e46186690eb6223c6f18549031d04f60d1822b17d2236c4b9813d071e091c1d882d4827b068c1c5823504562fa4135826d038a0d6416b817f019a0ec41468137027a0de417c805306d2105c66f838d179d04e60d1823501b61844309822b0cd2000c09c4247872a1c1409b84a305f1063e5f481c500a605fc0f28328827333ec1e983a9135a26ac4478de311b215241c7826b04da014a036c22b03f206141cd83b9048e01b41db407b86aa0cbc007406d80da036c39187210cd208d45f4838500f61d643ad81390412150c447840111b620e447984571bba05fc15281c5031e0e5209cc3d311ae)) (q (ReplayFast.packedGroup 6 0x244444f803712c603fc09681291d0a25ca01bc95711f2276c21a812480130e2c138822b01b608a40d3808b059e08240d181e3049200dc02289ad001101162a189271186223c1808bb301f20674065836517de19fc19240098492150c06d822917d211ec775840308863d0c1e582af0376350c63c80f9001220fc1a680df033a10d40238116806f08240d3854304522fa40c88bb301f2067428880cb104610d400489ad135626bc4478e8512e2262c0928b9d0f3222c45d140098d1a11ec775840308860f2c0e18c791202049406f845f001100a648d81b0802f1eec1b781a70452036c1058be9002e0b3406c8029006e0f2c15783dd07a60f6c1b58d67032e1ef40d1808702ee1d2402287490a8a017c0c78e0d0c32178c1bf405f8cce0c1418381731836258c4ab8bc901110116333895b174a11542288305060e014a01bc02906de1eec0d380d9059a08a406d820b17d2005c01b81770e921ef40d1805f06720d041bc81371b8a0dac022808c80bf199c3a485450fe226b44d789b312b2249c663888f131620ec5d4805f060e0c740f583ab0ac1023619c816d032e0d041bc828d065a0efc13e8159001e056c1ce82df023d01163a48719106e15f201bc02906de1eec0d380d9059a08a406d820b0d1a02341b587bd03460c0c1d48037008a099a01bc3a906060ce41a08379026e31dc46d88d9118626dc3688249033a16641118037176501160d186450a8a0114111819d01960d94495408d802e1a34014836f0f76069c06c82cd0452082c32281530f7a0114043c7bb011a021c0808ec701ae07a425b839f017a3fec1e080dd04d2138a046c3e9056e1de4239811307f501160d1854501b62fa45d981750602011474483f30f6622dc4478df50e4e1c9430d8619119220e44d685e3028e13c42018122808b0c042a2866d0cd600845e18b67008a2fec201809f19022f540538052804319ac3368545124623a445f855f037a3214010404597862d9c5fd8403013e0424034402986de1eec0d380d9059a08a406d820b17d2005c104854300520f2c15783dd07a60f6c1b587bd034601140bb87490cce278c4b18957179223e4044cc61175101162a182cd00d6185467b81bb010e02247a6873f0e1e399c0228096811326b40338959124e06f424740878e622de46a5839f073a052c04387090506003c23786a3008b09346a1814e80531eec1b781a7041608242a180d90452036c5f48645005205dc3a4812b13c63af44b187270e4a2f2465f81150abd00a63dd836f034e082c104854301b20b3411480db17d2005c0e5836b008a276413c8615011226b4014844f12b2249c2af81bd014e1ef40d18e85035d01161b787bb002e082c06d8229034e0b3406c820903960dac3de81a304ce064c046823b0e4a1c9c3dd820b01b6069c10481cb06d6068c1d483030a862fa4322892b008a03342708df484771eec10580db034e08240e5836b03460c0c2a18e89011a01163dd820b01b6069c10481cb008902361a6836505562f946a1808d033901161b581a307520c0c10582090a86036c74f892b033a0334022822706fa2f940468342808b19ac336836b03460ea42a18cf717d22ecc0ba8b8504020ae44aa8923120a076465f8045091d0806335866d06d62f0c5b3841b0806070c075889d08323e720e5c54317d21ef40d1806b13b2185404489ad00ce113c4ac892712663a142af81bd1c3e06be0ec848e80d70ce4035417990ca06ec1ea80ec82a70d040bc406b839601ac0bc81af069e0d1c1e081530476003a080c77b0ef20404007827b0496041463c41cb8ef61de410081ca854313c40be879882df05f40b74201869e003a0ebc16f09e21c9c0e9c2010f3905e619c81cb00d605e20e5c77b0ef2003c0ac8378836305f40d841bd8a8a32f20d8c52d09e21e7a0d7c7310395065e1a08179867205c40f3832d1ff601c40a4815306b9005e00b822b15b63364592409b92e202ec4f48063894605b200bc0170f760b34031836f01c6036c1b581a701b20f4c7f989da80c70d84114401786de036c04587bb034e08a411580e3002e0e2c16680d9059e276c4aa895712de261c27f821d0946026c0d1816d0a8a276c4ab898712aa25bc5e18e89060a018a0b6c34102e1026e1b7822b0452036c04580e3059a1eec0d380d913b625544b78b9d04c62f0c04d8f6c81cb03940ce40178f760dbc00b4063996a3bac3a184f9032e018a00bc2cd01c608ac10580db059e082411481a7014a31ac04581b10a86005c151895d12ae075c30f816d1072261c0b74125860a049203cc1770cce0ea4181823517d20824169854b11f222dc44588eb12c623d45c38ddb0286391c0af82a100f21c940be817f0376136c22d8c1a80f3199c45b88f511f2261c4b18e8905a21e7c0e984f1099616ea00dc52b01c60b3c00d894b130e1024329401b8456038c5f4895711b223dc4b886850f0e391c03c81e50035050e1e78c5c80f301e43a381ae803708ac7238be90036050c63b833f0379006e11580e317d2006c0bc82fb0e8a0e242e142d78cd60c22090c121171a008a16ac64f0c9a111c294806484b30d5c1a6817506c6096451942cb892e0672160c47f08fa276a134c4b90e1d039e0f380e704bb09a40ac842881f30df412e408d81f20232031c06317390aee16d8289018d0aa63d885c0854b) (ReplayFast.packedGroup 6 0x25641e98209034e150c1148be90dc6089c07c86a9033a01f422688b30af2187406f80e1038a06ec60682c9008201140d1404986d633ec4d9883b135e262c4d688cf114a0f4c5f4808f1766332c4478e591a2a073c333866b01d20b2442088870062012418486c705da330433d824280930b9c7158167031900de01082090452003400b873f0e921d3c3a88177006e26b403182090f76069c2a18077119e023c5d9888f1cb219b4024403784521d240bb873f002e00dc031c097076d011e04180d502f500de11487510e9e106c0dd88850386210c1b5824707a61d2439f87bb034e150c5f4801708f6191403f8bb300c600dc47486c70f26104c0b38099008e06e421c8319059238da03fc177002e01de272806a806f08a43a8874f083606ec12387bb034e00dc11b806b8f7a099a031cbb3011e0dac5b383a1111a3964024c66b01d500de1b583d30a862fa401b8955124623a4020c8930a8605a40be809900c210e4341855f0d1619b416480c503dd00de5d9808f04022232010c037002d0036004801708f619143dd806317d208a40d382090a8601243de81a3012626b44d589af136625644678cc7131620ec01080c702ee199c60d8c171c3214bc22682030a262ecc03b80f500d63a0c158800d060e16a40fe889b042e0bb40f5804080ef068c3dd834d06ca0d8c0ce8249009601dc14a842d078a1a0c38c871480d7068c11487bb034e1bd423d864500d501f60d382090a860392035cbe9198e08240bb86670a5e03d470c88cf0a26305c4ac815f0a863a0c03f82b107ba0c1c0fe889b042e0bb4043402180c6082402487bd012626b45e189ab03461eec0d385430012005c322806b1d06022c006807d05b6011407c87af0cee0abc010407d834e08242a189ab1d06022c006810f0c2a1a344d688cf114a08a423d80ad00fa037419880f904920bb40f583c70486086c0188845113d00361048615135a24cc4618927034e0674006806701962fbc0708f33062903762a18be9055e2ecc6408f53040a0fcc07482d681170d94155836301160672056c9b3107626bc4c589ad1266233c10481a704522fa423d80ad07ba3bb430b8bb3033a03e412482ed09a2059c06e40ad88f62fa411482090c2a02b40d340f587b60b9c0b3879901bb1c9c06740ad935e262c4d68927037a019c0eb409383461eec0d3854304522fa400480171e9a01ac06381770cce02b41a6836505560d8c0ce82490b52012c04980dd09e61874297845b056e003c4b4867111e60a2a06ec01700123d341a682ab00d6031c19c87bb01ba258c60d8c17089a080c03b83c502e206141a38731178d03767a18f4d0dea100c03f40ad8dea2fa47a6806b015a05da067c0cf03a502e60e281bb02fe05f421c857c815b199c7a18f4d0a86100c22181bb038601fc4b189871c3204944468923117e37540b7407f838a24440e186670a86255c74188f901ea049421a84230d06133c25840498f76018c0d382090a8608a45f4838b0012005c322873f0e921d3c3a8817700d6185402489ad11861ef40d18e85012e01fc16d86c7008a13943d7866b0cf22ecc66683270611025e155836309ca092203fc1a70412150c4d681a31d0a26cc41d8933119e22944ac82290e9205dc3a8873f08f601fc1ee8eed0c2e2ecc272824905da07ac64f8167078e007c44c821a80ff26bc4c589ab11ee26b449382090c2a08a40d3854317d211ec033807e811703e4124407f8ea21d3c12381bb10f600a421c85e1099a00ac2b040498c2a05dc3dd81a70a8608a423d809f13b230dc024807f03760f2c157889f107e1ef427281a305b6092417681eb06c6022c4518241078e00c4101810f0431022e5f4895711823a0c19382c90a0e014a043c79d019e08b2031cce10171007621a8ed68013005c3dd8009010e00dc11580db0452022c167836b012e068c1e984e9003a018a04bc7bb002e0024043803701b60dac1e982cf0116069c114822b01c611ec322831309d235e404b84a30492031c72080ad02da1804047810a815b0ddc055908f09dd025e1e98cfb09d235e44d689ab135e25644b8898b191a025c34240ab88d6095404dc4b71c8100de3e280c705b61b0c01b87c8812f2e743cb821d09ea0724055408780121eec3de80870113036c6708b30810f09c40d3808b059e08240d1836b19f6150c6b6405f861e0c441594037869a07741b9820d14d9002600480db16621b0c3de84e68013005c00487bd010e031c01b80e318f637f201bc01700121ef404380c7191616541c5805f0112025c0d18037069a0d94155819d1ef2044201bc22b02ee1eec0d38be9046e00dc4d689ab135e25640fd809b02ca06fc3418301060e085c21a829a806f08ac0bb850317d208dc12885710c8a1fc465a8403055e0f741ec86010912070c1718545033a00dc0658963015a03fc182812c812f031c12887c703c20bfc0ed81748113031c4a18228810f0e2c01d805f85b60b1483b822b03c6092201dc46b0b2a390422986e30c5e12dc1a4858904aa440c08182d91de20e92004c7bd0f76191400b800901c637f41b387c901c500261c5847b0012322c0638fcf17d208ac06d8229034e022c10481770346078c281854300be26b44d589af12b200dc4c58c8d123e00ea02fc22b0a8608a4045819102ee140c5f48f4d1e86100c0e2807f0386))) (q (q (ReplayFast.packedGroup 6 0x6602080db000e000c0bb82cf045600243dd8005034e08d401985710f7a068c0238331003206740228601065e35344d689590352195c124404581fa36dc2c6859d089a3ae4105401997d2032c02880451a9a26b44d5892710e2230c00c814d0091014606588f9111a21bc4aa8923117e195c2af8049886e134a022c6130c2218041b281b7060a01241ed8f29092a02cc4d684a3076a249c022837a80930c1418381c300a621a421a80f100323582023c0db176635c401240458bb20db41b4855b0aba01c414780c2806708d45f4820905a602a41868ee11c1e02bc4d689ab124e24cc4b88d851166385437d845903a2028a003c041059e08ac01d80090f7600140d380070a8608243de8033008e0dac022832f00f60adc02440478346036c11a83d3158a282416540338346069c2a182090f62036c11a8be9055e05d401987f3135a26c44d98959124e230c4a8883b00523214023819d04a6082c06c85270d1204c40f282dc808f230c11a8be9036e0e4409c815680672ecc15781a70a8608242a487b101b608d430086110c2600cc087825301b2011c0f2868912aa2f0c5b382450049011e2a485430a8e2fa41ac805310ce01b407789ad119e02da019c1a7001608e443680df16ce3202003c05900820b3c115803b00121eec00281a701b608d400387bd0346015c01989ab13da1fcc1b583cb008d0126136822e8067069c4ab8bc9118223e4741801900a2115c18380a5062a06740a283651e65001e34680db0f76069c004823500761e3c10487bd0346015c1f98007126226ac0ca8e0511661fbc3f9809d089a1cfc3ac83cb033e0e34259804910d6092408780ed023a029c5ea4007841208d433983f317d2255c5e488c112e223e474180191b0a0c1c21a8437079a0c540928007044207640fe8685122625b444f86d704d60d8c1748265025e086c2ac80cb087600cc11e849317f2228202cc04100120b4c30082cf04561eec0d380db046a00ec3de81a300ae01141b583d3040e22fc15f40578346036c1578bb302ea0c0447c888d11d626ac49188bf190a3614107405184a6125c10580570491013647b855d005639ba024ce051166037c22683450966092a023c04504da08bc03d4045817a08e4117810505ea003c705847303e6161200bcc8d002d01063de81c080770024118403986d2062201bc235034e176c104854310ee017408e8437007100a60608456804b0abc3f8400990260022010c1ed0a2900664ab8bc911f2318434440178f0e04c200ac5450bc609da006c35b0d922aaa004c00d0042002400a83b706ca0d8c0ce8223049100560b0800980421eec0d3822901b62fa400b8009001a01142ca857108f6191400a8331008e05dc3a4866700320dac67d89ad135626bc4ac8cc71316267c60b844d0406016402885451b1e223c0d18a2b004a08dc176811b009a2ddc3ce4025862215143a48cfb135a331c60b899f136620ec4d7898b135623dc4ac83ab00bd006602381770cce069c1148be9008a11ec32280410a8a1ef40d18019111e063c4468989135a186430d8955117e100c6ea80288033199c3a48645060a00dc00c802503d62f5a01bc307060a15141988be90c8a0924111819d019600dc60b896312ce331c4ab8bc9135e262404f8e73080600a402985e3009100de18383050a8a1d2401d89ad135626bc4d98959124e331c47b898b1076057c4cf83ab00ee158401b812d0c36057201dc09f1ce6100c096401580421eec0d3822901b6005c006859500120abc5d9801506d6023c01d81770cce37044d688cf198e223c1ba899f0a8a037c22683410b1500ee047836b01b62ecc01d87f1199626b410188cf026a018a01dc73f015601aa00ac02117660abc3dd81a70452036c5f4801700120034022857108f601042a2807d0fe226b44d589af1366256466388f7131620ec00a81770cce442c10a899f182e35444478d5d0756016418080770076186c2dd8e6f02ba107409d81870d0500ee33381bb0422224421a8072802b008415780db001200340208017008a08a45d9807d0fe226cc41d89ad119e230c3dd81a70a8a2fa4322803b0f7a09240d181eb040a0c046ea806905e6186430d801480fb036c39f874902ee00ec3de8e090492068c10182ed03d6229c034405f80ee017c30d81411cdd01de30c84fd0b75017e188830f025a0844173841d019e04fc154405186821612023c04700be0142031c29f1c12017e3bd84b680a3011c286829e809310d42b0404788d638f404d40458b2a1abc063846b067901060cb8733011900fe2098297081d00a60dd80b900c200a2006c00d011100de1738f0f076a033a006c009002e19143dd800d0042069c104836b0a8600dc67d89ad00820d3401f806b066208a467d89af131626b4663895913562fa423d8237008a031c0bb8667182e386402c852f11f2363c187831103b20884448891b113e07bc10b8ba705ce2752022c6e3016900fe1a687bb011e05d4041817b111e011c2d4804b0cce1cc40bb86e3008a1c4438a83c5093a0ffc01f404580a2097c13081f718e501060108229001a0dac01b8cfb136620ec10487bb034e150c00b847b0c8a0124035804102860ea41db4041866208a467d89b3107626b466389ab0412069c2a18be9046e010406381770cce305c70c805f11f1010611b8933124e) (ReplayFast.packedGroup 6 0x57c5e280188013069c2a28301002e04843338be912ae2f2405d832b072e057c709855b075205f418a83cd115a084c13981d48003000c0e687bb0082069c2a28007046a1ef41ab868d001209640ba836306ca0bf41b58233033a201416980f90452082c166800100350026001800700821eec3de8357100a073411a81a70bb608a4011886f1146233447589311296261c004823304120b4c3398ec91d76002c105819d01f20b6a005c2350452176c223829d17d208241698ec91d7635f4327820b033a14a40e380f9049207ac121801f047e00c40dd8f0f10820ecc0bf40098452073411a81a70bb615145d98301002e0024357827505b6008407d819d001618041c840218a8a08d42ed8bb30602005c14e8be904120b4c4e48d7d0ae6067428f8529089a012c24d842d197e24b4464801900b637d200bc0cd076a2f3a004cbb3046a08a40e681a70bb6111c14e80170011007621b802d0a560204086401786021a345f481cd0fd6005c37a87770042373c28d82a1041606ec70483d51889005e180854517d2038c11582cf1d9606ec4468955002d00265d98301046a08a40e681a70bb6111c14e868d17d21fac10482d3139235f44e088b30a5203a422680090dea31d40108203054205e47a94009834e176c11482091d92111c071822b05460074004402384521a340e682350bb615145f48bc9118200540de8993050a384c2ad819d04160f3421a8023066203e412482db05da0fe4420886711fe08cc018820905a6090c45088a9185e254414e844701da3912011c8c1039a15145d980191d060c52010c2c7010900660f683b3149100060008229039a176c10580d9059a0a14295808112522f24493890b12962f342428655089a23940d5872509461372004c16b053a070a003c807000500161b782bb0f89000e3dd80090076000c00c80210f7a01040d3854501b6068c11a8be90dea1e3c011800506d62b145f08303063e26ac0cd88f8800b176c303838b004a26ac4d88007000900961c585db0a8a181c04f809d0fe60014475894b1776193c3268091080e0a4c03081bd124600f42028154800b2f2470980048047176c2a28607050a248c4948bc917862e1c4a5809f013a2eec3278db307fa019433386b503da2ea2002cbc90a8a156c21a8e8303fe0012010c0190076000c39580090f761ef413f823501b6069c5d981a31f12181c2ed854513560fcc47b82571c7216ea00cc0030dea00ec3c780090f7601045f4823501b6069c00c802506d60f4c3de81a3060628240ce802b00460d8c124831f02ee1fcc33389ad13620ac44ac895106a6082c06c85270d6a3d4434380210d05008e012836b07520c0c06d83d3046a1bd401181770fe6199c4d689ab1366249c461888f11b220ec0148c8506461524190402b8082002411a80db0076000c00c802506d60f4c3dd81a70f7a068c504819d0606180416986110c2603f46db858d0b3a082c06c802b06c6092418f817718da199c35a837b05f2176409b8e0d1b8a31dc2a385490ebe236c029895908d900ae105802506d60ea418180db07a6008c0bb8c6d0d6a0dec17c85d9026e38346e28c770a8e15243af88db00a607947464023804a00bc1b5401980821eec0d380db0076000c39586f5055e2ecc3de81a302ea0c0400c802306d60ea43f98281135a26ac4d982631186236441d826f149237546428d411aba062a011c03b00061cac015800300761cac12e8023030242645fe401980822ecc3de81a3060205d415787bb034e036c004823517d2000c01d878f0c020b4c3088613006e00640bb866700460dac05f83a90066236c47689ad071e103467d82c305220af408340238e5609747fd85570045006601d80030e5600243b280191d861c44387836b1c522b1436e8c8319fe1eac17b8286806f180401c4033919e223c21281a0805f0c7c87940258e560974012802b86d2039a012c3ef1ff60e7c1d183eb04fa003c038833306da0612011c03906f20db40384019800600ec39587650e1e079c12d825d1d8e035c0fa8ffb073e2ff41b68148800f254414e40058a8a2f2402640038012010411a87bb034e001c06d822b059e00ec002878f0032176c2a2860704562fa40bb80031a9e366c4c0802f135a26ac4d880670162249c4b889511b0a156c1278e15053a193421a815103a2099402940198f76002411a81a700320cc42ed854501b6181c5f4868d0f7a068c43b819d06a2082402e88b300de008c4d689ab124e3a1447b8285024d008e11a860701421fbc04e8759006d00662ed854501b6181c5f482af17661fcc4b089ad135626c4493830b11ee25442ae887d1cde0a7401540078082036c003800302ee08ac00487bb000a069c11a80190f62151c2a185490152008c19887bd034600940ce80450c0235344d689b112b2254432b8f51049213641a9813c804b2fa40db8365019600cc0128d4d181226b44d58959124e21c4461814d02320b0426940258c22184c012403386ca06dc1ed81f11e5202cc4d683b512b2140435a84d8804b032c1b2819f00a621ac79e80f1180d008e3dd81a70a92150c3d880db001208d45f4803b0f1e0abc5d980251f0a26b44d988cf107600cc08787bd034605d46408f530046084c1ac8867117603bc0d9803e80672ecc3d88be9033a020c0db8ccb004600fc10983591175)) (q (ReplayFast.packedGroup 4 0x24c44a58963002a0d4c105852b003a195200ac2350bb6111c14e8177003e199c2a28be904120b4c62f821f0ce6193c10581ad034a24a45c3815f00de00d2009c04100061ef41ab800b0f7607340038235000205dc33381a70bb615145e4855d062e23e2005c7bb000607343de83570082001c11a80010452031c0048331034e176c2a287eb0016228c47589311296258c4c3829d088e005400981b50a4a0ed400b8415060603da009c235045207342ed8447053a05dc00f8be9003213c400d8013030605fc0ce884309b6146c170803106a609240f58242803f1c9421c8d1b0379006e0af81ed076634ca009c5db0a8a06dc0658013004e066414c81eb012900660e6844706622fa43f5830306d6006478a8601070e193415a852901a20cdc16a401997d21cfc7c98dcf040613c4795879908ce038a00ac235039a176c223829d17d2082416980791d7619cc4e08d7d06d6067406f852907da0d141a584f106fa080c12481eb047d002e00187bb039a1ef41ab8041000e08d40008229018e00240bb81a70bb615145f48957179223040af8015037a384c2ad8183072e0f3421a81250e32038c19183a707520dac6098e8b008601d4099400982ee069c2ed854517d22ecc0ba83010242005c004894b053a111c0dd800b026202e45e981bc8017) (q (ReplayFast.packedGroup 3 0x436e80d5001e35a400340038f920d3400c84310005006600c82f080270d6c0094019809e1f2400c80119932004200cc001002a03240b1401186e629a2001c3710005001e00085390b520e0c02584bd094213b4003400f800214e436d85a90706012c0088f8b054e119400780d301e5003e17a9007001d002664c80088003000400c401b85ea403200cc7c90015000600082ea802f00040ef401580020892009c0011579002e00081f880130004590400780021cea001ca8b0003000c4028041000205dc3338003039a001c11a87bb034e176c2a287bd06ae08a40638009003e002c1a6836306ca0bf40ce8013120e) (ReplayFast.packedGroup 2 0xb0f9200140008c69054900060008003000a1f240418a5d05120042002c00100061f24003835f000a001c15687c9000e000c1af834d0f8a1abc2a8801b095e0fd41c940078f92004c003836f000e000c02a8162800f000400182890011000e00b87c90006006400a835f0106001c00687c4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h50 h58 h59 h61 h62 h122 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3263 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z897 u114 114),Z3955,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u32 Z1589 32),Z2382⟩,⟨⟨(R u71 Z301 71),Z3452,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4040,Z1043,Z1043⟩,(R Z1820 u44 44),(R u50 Z2560 50)⟩,⟨⟨Z513,Z3645,Z513,Z513⟩,⟨(R u57 Z1220 57),(R Z4130 u62 62),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1974 7),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,Z2203,Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3317,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,(R Z3976 u62 62),Z928,Z928⟩,(R u1 Z1656 1),Z2404⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3508,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4059,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1851,Z2639⟩,⟨⟨Z562,Z3696,Z562,Z562⟩,⟨Z1286,(R Z4156 u62 62),Z1286,Z1286⟩,Z2016,(R u50 Z2759 50)⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2260,(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,⟨Z976,Z3998,Z976,Z976⟩,Z1724,Z2432⟩,⟨⟨Z424,Z3564,Z424,Z424⟩,⟨(R u7 Z1124 7),Z4079,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,Z2656⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,Z1365,Z2062,Z2807⟩,⟨⟨(R Z786 u96 96),Z3906,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1517,(R Z2301 u61 61),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3412,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4017,Z1003,Z1003⟩,Z1773,(R u128 Z2477 128)⟩,⟨⟨Z478,Z3596,Z478,Z478⟩,⟨Z1158,(R Z4111 u62 62),Z1158,Z1158⟩,(R u70 Z1938 70),Z2682⟩,⟨⟨(R u6 Z638 6),Z3784,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1385,(R Z2142 u58 58),Z2829⟩,⟨⟨Z847,Z3933,Z847,Z847⟩,Z1549,Z2334,(R u128 (R u122 Z3196 122) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3295 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3961,Z903,Z903⟩,(R u32 Z1604 32),Z2386⟩,⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4045,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1830,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z522,Z3654,Z522,Z522⟩,⟨(R u57 Z1229 57),Z4136,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1988 71),Z2730⟩,⟨⟨Z686,Z3828,Z686,Z686⟩,(R Z1427 u96 96),(R (R Z2220 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z3981,Z935,Z935⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨(R u1 Z373 1),Z3514,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4063,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1866,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z569,Z3712,Z569,Z569⟩,⟨(R Z1294 u58 58),(R Z4160 u62 62),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2025,(R Z2777 u62 62)⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1482 32),Z2267,(R u128 Z2905 128)⟩⟩,⟨⟨⟨Z164,Z3373,Z164,Z164⟩,⟨Z982,Z4004,Z982,Z982⟩,(R Z1744 u114 114),Z2444⟩,⟨⟨Z434,Z3570,Z434,Z434⟩,⟨(R u7 Z1130 7),Z4085,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,(R u50 Z2661 50)⟩,⟨⟨(R Z606 u5 5),Z3758,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1373 u123 123),(R u57 Z2074 57),Z2811⟩,⟨⟨(R u1 Z798 1),Z3910,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1533 u96 96),Z2311,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1017,Z4026,Z1017,Z1017⟩,Z1778,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z490,Z3614,Z490,Z490⟩,⟨(R u32 Z1174 32),Z4115,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1946 70),Z2692⟩,⟨⟨(R u6 Z648 6),Z3791,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,Z2161,Z2835⟩,⟨⟨(R u50 Z858 50),Z3938,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1571,(R Z2353 u62 62),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3302 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3967,Z911,Z911⟩,(R (R u32 Z1611 32) u64 64),Z2390⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1838,(R Z2615 u59 59)⟩,⟨⟨Z528,Z3663,Z528,Z528⟩,⟨(R u57 Z1235 57),Z4142,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1997 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2252,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3328,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3985,Z945,Z945⟩,Z1698,Z2419⟩,⟨⟨(R u1 Z385 1),Z3521,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4068,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1876 u5 5),(R u50 Z2648 50)⟩,⟨⟨Z577,Z3718,Z577,Z577⟩,⟨Z1322,Z4164,Z1322,Z1322⟩,Z2042,Z2787⟩,⟨⟨Z746,Z3885,Z746,Z746⟩,Z1487,Z2272,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z190,Z3380,Z190,Z190⟩,⟨Z992,Z4009,Z992,Z992⟩,Z1749,(R Z2459 u64 64)⟩,⟨⟨Z448,Z3577,Z448,Z448⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,Z1377,(R u57 Z2083 57),Z2815⟩,⟨⟨(R u1 Z809 1),Z3920,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1537 32),(R (R Z2325 u105 105) u125 125),(R u128 (R u122 Z3090 122) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),(R Z4030 u62 62),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨Z500,Z3620,Z500,Z500⟩,⟨Z1190,Z4120,Z1190,Z1190⟩,Z1952,(R Z2697 u114 114)⟩,⟨⟨Z656,Z3803,Z656,Z656⟩,(R u32 Z1393 32),Z2170,Z2839⟩,⟨⟨Z872,Z3944,Z872,Z872⟩,Z1576,Z2359,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 (R Z3313 u96 96) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3972,Z921,Z921⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3498,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4054,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1847,(R Z2620 u59 59)⟩,⟨⟨(R Z553 u44 44),Z3674,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1274,Z4146,Z1274,Z1274⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨(R u71 Z714 71),Z3840,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2256,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3337,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3994,Z952,Z952⟩,(R u50 Z1710 50),Z2424⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4073,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,Z2652⟩,⟨⟨Z583,Z3724,Z583,Z583⟩,(R Z1346 u59 59),Z2054,(R Z2802 u114 114)⟩,⟨⟨Z761,Z3901,Z761,Z761⟩,Z1512,Z2294,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3386,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z999,Z4013,Z999,Z999⟩,Z1760,(R u128 Z2464 128)⟩,⟨⟨Z468,Z3591,Z468,Z468⟩,⟨(R u71 Z1152 71),Z4107,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨Z622,Z3778,Z622,Z622⟩,(R u32 Z1381 32),Z2135,Z2820⟩,⟨⟨(R u65 Z824 65),Z3928,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1541 32),Z2329,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z4036,Z1035,Z1035⟩,Z1798,(R u50 Z2545 50)⟩,⟨⟨Z506,Z3629,Z506,Z506⟩,⟨(R Z1210 u96 96),Z4124,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1967 7),Z2704⟩,⟨⟨(R u70 Z668 70),Z3809,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R (R Z2194 u44 44) u59 59),Z2844⟩,⟨⟨Z892,Z3948,Z892,Z892⟩,(R Z1582 u96 96),Z2363,(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3291 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3956,Z898,Z898⟩,(R u32 Z1592 32),Z2383⟩,⟨⟨(R u71 Z302 71),Z3454,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4042,Z1045,Z1045⟩,(R Z1824 u44 44),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z516,Z3651,Z516,Z516⟩,⟨(R u57 Z1223 57),Z4131,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3825,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,Z2214,Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3318,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z3978,Z929,Z929⟩,Z1661,Z2409⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3509,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4060,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z563,Z3707,Z563,Z563⟩,⟨(R Z1291 u58 58),Z4157,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2017,(R u50 Z2760 50)⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1479 u89 89) u125 125),Z2262,(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z161,Z3353,Z161,Z161⟩,⟨Z977,Z3999,Z977,Z977⟩,Z1730,Z2433⟩,⟨⟨Z425,Z3566,Z425,Z425⟩,⟨(R u7 Z1126 7),Z4080,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R u50 Z2658 50)⟩,⟨⟨Z599,Z3749,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2067 57),Z2808⟩,⟨⟨(R Z789 u96 96),Z3907,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1529 u96 96),(R Z2302 u61 61),Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,Z1774,(R u128 Z2480 128)⟩,⟨⟨Z480,Z3602,Z480,Z480⟩,⟨Z1163,Z4112,Z1163,Z1163⟩,(R u70 Z1940 70),Z2683⟩,⟨⟨(R u6 Z641 6),Z3786,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1386 32),(R (R Z2143 u44 44) u58 58),Z2832⟩,⟨⟨(R u50 Z849 50),Z3934,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1550,Z2336,(R u128 (R u122 Z3197 122) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3296 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3962,Z905,Z905⟩,(R u32 Z1608 32),Z2387⟩,⟨⟨(R u71 Z310 71),Z3479,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1055 u69 69),(R Z4046 u62 62),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1831,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z525,Z3656,Z525,Z525⟩,⟨(R u57 Z1231 57),Z4137,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u7 Z688 7),Z3829,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R Z2221 u123 123),Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3323,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3982,Z937,Z937⟩,(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨(R u1 Z377 1),Z3515,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4065,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1869,(R Z2645 u123 123)⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨(R Z1295 u58 58),Z4161,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2028,Z2781⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,(R u32 Z1483 32),Z2268,Z2908⟩⟩,⟨⟨⟨Z187,Z3375,Z187,Z187⟩,⟨Z983,Z4006,Z983,Z983⟩,(R Z1745 u114 114),Z2450⟩,⟨⟨Z437,Z3572,Z437,Z437⟩,⟨Z1132,Z4086,Z1132,Z1132⟩,(R u6 Z1912 6),(R u50 Z2662 50)⟩,⟨⟨Z609,Z3759,Z609,Z609⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2076 57),Z2812⟩,⟨⟨(R u1 Z804 1),Z3912,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2317,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4027,Z1019,Z1019⟩,Z1780,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z493,Z3615,Z493,Z493⟩,⟨(R u32 Z1178 32),Z4117,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1949 70),Z2693⟩,⟨⟨(R u6 Z650 6),Z3792,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R u122 Z2162 122),Z2836⟩,⟨⟨(R u50 Z860 50),Z3941,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1572,Z2356,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3304 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3968,Z913,Z913⟩,(R (R u32 Z1612 32) u64 64),Z2392⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4051,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1839,(R Z2616 u59 59)⟩,⟨⟨Z530,Z3665,Z530,Z530⟩,⟨Z1269,Z4143,Z1269,Z1269⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),Z2253,Z2866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3331,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3986,Z947,Z947⟩,(R u50 Z1699 50),Z2420⟩,⟨⟨(R u1 Z386 1),Z3522,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4069,Z1105,Z1105⟩,Z1880,(R u50 Z2649 50)⟩,⟨⟨Z578,Z3719,Z578,Z578⟩,⟨Z1325,(R Z4165 u62 62),Z1325,Z1325⟩,Z2043,Z2788⟩,⟨⟨(R u32 Z749 32),Z3886,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1492 32),Z2274,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,Z4010,Z995,Z995⟩,Z1751,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z450,Z3578,Z450,Z450⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1920 6),Z2666⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,Z1378,Z2117,Z2817⟩,⟨⟨(R u1 Z811 1),Z3922,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1538 32),(R Z2326 u125 125),(R u128 (R u122 Z3091 122) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3436,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z4032,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨Z501,Z3621,Z501,Z501⟩,⟨Z1193,(R Z4121 u62 62),Z1193,Z1193⟩,Z1958,(R Z2699 u114 114)⟩,⟨⟨(R u70 Z661 70),Z3805,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1394 32),(R (R Z2191 u44 44) u59 59),Z2840⟩,⟨⟨Z873,Z3945,Z873,Z873⟩,Z1578,Z2360,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 (R Z3314 u96 96) 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3973,Z924,Z924⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4055,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1848,Z2626⟩,⟨⟨Z556,Z3689,Z556,Z556⟩,⟨Z1275,Z4153,Z1275,Z1275⟩,(R u71 Z2004 71),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z720 71),Z3841,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2257,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3339,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z3995,Z964,Z964⟩,Z1715,Z2425⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4074,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,Z2653⟩,⟨⟨Z584,Z3733,Z584,Z584⟩,(R Z1348 u59 59),Z2059,(R Z2804 u114 114)⟩,⟨⟨Z766,Z3902,Z766,Z766⟩,Z1513,(R Z2297 u61 61),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3388,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1000,Z4014,Z1000,Z1000⟩,Z1763,(R u128 Z2469 128)⟩,⟨⟨Z472,Z3593,Z472,Z472⟩,⟨(R u71 Z1153 71),Z4108,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1925 6),Z2679⟩,⟨⟨Z625,Z3780,Z625,Z625⟩,(R u32 Z1382 32),(R (R Z2138 u44 44) u58 58),Z2821⟩,⟨⟨(R u65 Z830 65),Z3930,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1543 32),Z2330,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z4037,Z1037,Z1037⟩,Z1799,(R u50 Z2548 50)⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,⟨(R Z1213 u96 96),Z4126,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1968 7),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3810,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,(R (R Z2195 u44 44) u59 59),Z2845⟩,⟨⟨(R Z894 u114 114),Z3949,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1583 u96 96),Z2365,(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3292 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3958,Z900,Z900⟩,(R u32 Z1593 32),Z2384⟩,⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4043,Z1048,Z1048⟩,(R Z1825 u44 44),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z519,Z3652,Z519,Z519⟩,⟨(R u57 Z1225 57),Z4134,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3826,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,(R (R Z2217 u105 105) u123 123),Z2853⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3979,Z931,Z931⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨Z368,Z3510,Z368,Z368⟩,⟨(R u70 Z1093 70),(R Z4061 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1860,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z564,Z3708,Z564,Z564⟩,⟨(R Z1292 u58 58),Z4158,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2019,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z729 71),Z3875,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1480 u89 89) u125 125),Z2264,(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z162,Z3357,Z162,Z162⟩,⟨Z980,Z4000,Z980,Z980⟩,(R Z1742 u114 114),Z2435⟩,⟨⟨Z431,Z3568,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R u50 Z2659 50)⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2070 57),Z2809⟩,⟨⟨(R Z790 u96 96),Z3908,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1530 u96 96),Z2304,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1008,Z4020,Z1008,Z1008⟩,Z1775,Z2483⟩,⟨⟨Z481,Z3611,Z481,Z481⟩,⟨(R u32 Z1168 32),Z4113,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1941 70),Z2690⟩,⟨⟨(R u6 Z644 6),Z3787,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1387 32),(R u122 Z2155 122),Z2833⟩,⟨⟨(R u50 Z854 50),(R Z3935 u62 62),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1552,Z2340,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3298 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3963,Z907,Z907⟩,(R (R u32 Z1609 32) u64 64),Z2388⟩,⟨⟨(R u71 Z311 71),Z3481,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4047,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1833,Z2594⟩,⟨⟨Z526,Z3658,Z526,Z526⟩,⟨(R u57 Z1232 57),(R Z4138 u62 62),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1993 71),Z2742⟩,⟨⟨(R u7 Z691 7),Z3830,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1449,(R (R Z2222 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3325,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3983,Z939,Z939⟩,Z1693,Z2414⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4066,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,⟨Z1312,Z4162,Z1312,Z1312⟩,Z2033,Z2782⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,(R u32 Z1484 32),Z2269,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,Z3376,Z188,Z188⟩,⟨Z986,Z4007,Z986,Z986⟩,Z1746,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z440,Z3574,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1914 6),(R u50 Z2663 50)⟩,⟨⟨Z610,Z3760,Z610,Z610⟩,Z1375,(R u57 Z2080 57),Z2813⟩,⟨⟨(R u1 Z806 1),Z3916,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1535 32),(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4028,Z1022,Z1022⟩,Z1783,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z495,Z3616,Z495,Z495⟩,⟨(R u32 Z1181 32),Z4118,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1950 70),(R Z2694 u114 114)⟩,⟨⟨(R u6 Z651 6),Z3800,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R u122 Z2163 122),Z2837⟩,⟨⟨(R u50 Z863 50),Z3942,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1573,Z2357,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3307 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3970,Z916,Z916⟩,(R (R u32 Z1613 32) u64 64),Z2394⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4052,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1841,Z2617⟩,⟨⟨(R Z550 u44 44),Z3668,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1271,Z4144,Z1271,Z1271⟩,(R u71 Z2000 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),Z2254,Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3333,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,Z3991,Z948,Z948⟩,(R u50 Z1701 50),Z2421⟩,⟨⟨Z391,Z3524,Z391,Z391⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,Z1881,(R u50 Z2650 50)⟩,⟨⟨Z579,Z3721,Z579,Z579⟩,⟨(R Z1344 u59 59),Z4166,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2048,(R Z2800 u114 114)⟩,⟨⟨(R u32 Z755 32),Z3896,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1493 32),Z2275,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,(R Z4011 u62 62),Z996,Z996⟩,Z1752,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z459,Z3579,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4104,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1921 6),Z2667⟩,⟨⟨Z618,Z3775,Z618,Z618⟩,Z1379,Z2124,Z2818⟩,⟨⟨Z814,Z3924,Z814,Z814⟩,(R u32 Z1539 32),(R (R Z2327 u105 105) u125 125),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4033,Z1032,Z1032⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨Z503,Z3623,Z503,Z503⟩,⟨Z1196,Z4122,Z1196,Z1196⟩,(R u7 Z1962 7),Z2700⟩,⟨⟨(R u70 Z664 70),Z3806,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R Z2192 u44 44),Z2841⟩,⟨⟨Z876,Z3946,Z876,Z876⟩,Z1579,Z2361,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 (R Z3315 u96 96) 128),Z35,Z35⟩,⟨Z925,Z3974,Z925,Z925⟩,(R u1 Z1653 1),Z2399⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4057,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1849,Z2627⟩,⟨⟨Z557,Z3690,Z557,Z557⟩,⟨Z1277,Z4154,Z1277,Z1277⟩,Z2005,Z2756⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),Z2258,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3341,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3996,Z972,Z972⟩,Z1720,Z2427⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3550,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),(R Z4075 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,Z2654⟩,⟨⟨Z586,Z3735,Z586,Z586⟩,Z1354,Z2060,(R Z2805 u114 114)⟩,⟨⟨Z772,Z3904,Z772,Z772⟩,Z1514,(R Z2299 u61 61),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3390,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,Z1768,(R u128 Z2471 128)⟩,⟨⟨Z473,Z3594,Z473,Z473⟩,⟨(R u71 Z1155 71),Z4109,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1926,Z2680⟩,⟨⟨(R Z627 u69 69),Z3782,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R (R Z2140 u44 44) u58 58),Z2823⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3931,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1544 32),Z2331,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z4038,Z1039,Z1039⟩,Z1812,(R u50 Z2554 50)⟩,⟨⟨Z510,Z3642,Z510,Z510⟩,⟨(R Z1214 u96 96),Z4128,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u7 Z1971 7),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,(R Z2196 u59 59),Z2846⟩,⟨⟨(R Z895 u114 114),Z3950,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1584 u96 96),Z2380,(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3293 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3960,Z902,Z902⟩,(R u32 Z1595 32),Z2385⟩,⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4044,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1828,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z521,Z3653,Z521,Z521⟩,⟨(R u57 Z1226 57),Z4135,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨Z682,Z3827,Z682,Z682⟩,(R Z1423 u96 96),(R (R Z2219 u105 105) u123 123),Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z3980,Z933,Z933⟩,(R u65 Z1673 65),Z2411⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4062,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1864,(R Z2643 u113 113)⟩,⟨⟨Z567,Z3710,Z567,Z567⟩,⟨(R Z1293 u58 58),Z4159,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2022,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2266,(R u128 Z2903 128)⟩⟩,⟨⟨⟨Z163,Z3372,Z163,Z163⟩,⟨Z981,Z4003,Z981,Z981⟩,(R Z1743 u114 114),Z2439⟩,⟨⟨Z433,Z3569,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4084,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R u50 Z2660 50)⟩,⟨⟨(R Z602 u5 5),Z3757,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2072 57),Z2810⟩,⟨⟨(R u1 Z795 1),Z3909,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1531 u96 96),Z2306,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z4023,Z1013,Z1013⟩,Z1777,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z484,Z3613,Z484,Z484⟩,⟨(R u32 Z1172 32),Z4114,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1944 70),Z2691⟩,⟨⟨(R u6 Z647 6),Z3789,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1388 32),(R u122 Z2160 122),Z2834⟩,⟨⟨Z856,(R Z3936 u62 62),Z856,Z856⟩,Z1560,Z2342,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3301 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z3964,Z909,Z909⟩,(R (R u32 Z1610 32) u64 64),Z2389⟩,⟨⟨(R u71 Z312 71),Z3486,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4048,Z1057,Z1057⟩,Z1837,Z2613⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,⟨(R u57 Z1234 57),Z4141,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3832,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2250,Z2859⟩⟩,⟨⟨⟨Z88,Z3327,Z88,Z88⟩,⟨Z942,Z3984,Z942,Z942⟩,(R u50 Z1696 50),Z2415⟩,⟨⟨(R u1 Z382 1),Z3519,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4067,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1875 u5 5),Z2647⟩,⟨⟨Z576,Z3716,Z576,Z576⟩,⟨(R Z1316 u89 89),(R Z4163 u62 62),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2034,Z2783⟩,⟨⟨(R u32 Z745 32),Z3884,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,Z2270,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z189,Z3378,Z189,Z189⟩,⟨Z989,Z4008,Z989,Z989⟩,Z1748,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z442,Z3575,Z442,Z442⟩,⟨(R u71 Z1142 71),(R Z4088 u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1915 6),Z2664⟩,⟨⟨Z612,Z3761,Z612,Z612⟩,(R u32 Z1376 32),(R u57 Z2081 57),Z2814⟩,⟨⟨(R u1 Z808 1),Z3918,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1536 32),(R Z2324 u105 105),(R u128 (R u122 Z3089 122) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4029,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨Z496,Z3619,Z496,Z496⟩,⟨Z1186,Z4119,Z1186,Z1186⟩,(R u70 Z1951 70),(R Z2695 u114 114)⟩,⟨⟨(R u6 Z653 6),Z3801,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1392 32),(R Z2165 u105 105),Z2838⟩,⟨⟨Z866,Z3943,Z866,Z866⟩,Z1575,Z2358,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R Z3312 u96 96) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3971,Z919,Z919⟩,Z1640,Z2395⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3496,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4053,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1846,(R Z2618 u59 59)⟩,⟨⟨(R Z551 u44 44),Z3670,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1272,(R Z4145 u62 62),Z1272,Z1272⟩,(R u71 Z2002 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3839,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,Z2255,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3335,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3992,Z951,Z951⟩,(R u50 Z1707 50),Z2422⟩,⟨⟨(R u65 Z396 65),Z3540,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4072,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,(R u50 Z2651 50)⟩,⟨⟨Z580,Z3722,Z580,Z580⟩,⟨(R Z1345 u59 59),(R Z4167 u62 62),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2049,(R Z2801 u114 114)⟩,⟨⟨(R u32 Z758 32),Z3897,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1506 u62 62),Z2276,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,(R Z4012 u62 62),Z998,Z998⟩,Z1754,Z2462⟩,⟨⟨Z463,Z3589,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4105,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1923 6),Z2672⟩,⟨⟨Z619,Z3776,Z619,Z619⟩,(R u32 Z1380 32),Z2126,Z2819⟩,⟨⟨(R u65 Z821 65),Z3927,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1540 32),(R (R Z2328 u105 105) u125 125),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3439,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4034,Z1034,Z1034⟩,Z1795,(R u50 Z2544 50)⟩,⟨⟨Z504,Z3625,Z504,Z504⟩,⟨Z1202,Z4123,Z1202,Z1202⟩,(R u7 Z1965 7),Z2703⟩,⟨⟨(R u70 Z667 70),Z3808,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R (R Z2193 u44 44) u59 59),Z2843⟩,⟨⟨Z882,Z3947,Z882,Z882⟩,(R Z1581 u96 96),Z2362,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 (R Z3316 u96 96) 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,(R Z3975 u62 62),Z926,Z926⟩,(R u1 Z1655 1),Z2401⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3505,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4058,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1850,Z2630⟩,⟨⟨Z559,Z3691,Z559,Z559⟩,⟨Z1283,Z4155,Z1283,Z1283⟩,Z2011,Z2757⟩,⟨⟨(R u71 Z723 71),Z3861,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),Z2259,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3351,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3997,Z973,Z973⟩,Z1721,Z2430⟩,⟨⟨Z421,Z3563,Z421,Z421⟩,⟨(R u7 Z1122 7),Z4076,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,Z2655⟩,⟨⟨Z590,Z3737,Z590,Z590⟩,Z1356,Z2061,Z2806⟩,⟨⟨Z778,Z3905,Z778,Z778⟩,Z1516,(R Z2300 u61 61),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3410,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,Z1769,(R u128 Z2475 128)⟩,⟨⟨Z474,Z3595,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4110,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1935 70),Z2681⟩,⟨⟨Z633,Z3783,Z633,Z633⟩,Z1384,(R (R Z2141 u44 44) u58 58),Z2824⟩,⟨⟨Z845,Z3932,Z845,Z845⟩,Z1547,Z2333,(R u128 (R u122 Z3195 122) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4039,Z1041,Z1041⟩,Z1818,(R u50 Z2557 50)⟩,⟨⟨Z512,Z3644,Z512,Z512⟩,⟨(R Z1215 u96 96),Z4129,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1973 7),Z2723⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1410,Z2201,Z2847⟩,⟨⟨(R Z896 u114 114),Z3952,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1585 u96 96),Z2381,Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
