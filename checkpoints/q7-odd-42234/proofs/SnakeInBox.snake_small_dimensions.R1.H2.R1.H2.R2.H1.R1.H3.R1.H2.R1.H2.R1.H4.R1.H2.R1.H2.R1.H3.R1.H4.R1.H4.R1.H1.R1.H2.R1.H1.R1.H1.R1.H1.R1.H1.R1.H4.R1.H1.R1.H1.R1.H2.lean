import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2457882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040960177) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 3441021) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 136903762043093)) (node (node (lf 253959) (lf 3162371) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 14362001415) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926090784102505085681668) (lf 69825498701911)) (node (node (lf 117110136348821) (lf 3424553) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450159) (lf 109962437656616) (lf 1450159) (lf 1450159)) (lf 58829040083011) (lf 1876069)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 1515689) (lf 128657491050586) (lf 1515689) (lf 1515689)) (lf 123709085573321) (lf 58830516477995))) (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1187845) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114325179) (lf 136904298930329)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 17046683655) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 118208171532435) (lf 3473717) (lf 118208171532435) (lf 118208171532435)) (node (lf 1532083) (lf 123157382692916) (lf 1532083) (lf 1532083)) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 2214846491) (lf 3277149) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399019) (lf 16644882552) (lf 34638710399019) (lf 34638710399019)) (lf 6107586627) (lf 68726792478821))) (node (node (node (lf 581639) (lf 136904768684216) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 14630469637) (lf 1368103) (lf 1368103)) (lf 104466222612656) (lf 122610245001371)) (node (node (lf 5570224147) (lf 3178773) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 14630469649) (lf 11879686309) (lf 11879686309)) (lf 127008023044291) (lf 1843297)) (node (node (lf 101715094462613) (lf 3244351) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996995733) (lf 138550948364346) (lf 103915996995733) (lf 103915996995733)) (lf 14027432133) (lf 1044962122311188646)) (node (node (lf 14966579355) (lf 3506533) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 46734814781461) (lf 139104127639725))) (node (node (node (lf 237573) (lf 69826438225983) (lf 237573) (lf 237573)) (node (lf 31338833158153) (lf 139271) (lf 31338833158153) (lf 31338833158153)) (lf 14161584323) (lf 6510256205)) (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 92369177608216) (lf 11879702695) (lf 11879702695)) (lf 119310502125765) (lf 7181475939)) (node (node (lf 10404224882845128286226) (lf 3375433) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465954128038) (lf 15436775508) (lf 104465954128038) (lf 104465954128038)) (lf 14966989007) (lf 136904835899593)) (node (node (lf 15100813469) (lf 3424627) (lf 15100813469) (lf 15100813469)) (lf 12685107381) (lf 12617996332616565440534) (lf 16040943791)))) (node (node (node (node (lf 548871) (lf 15906709713) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 3359103) (lf 15235113123) (lf 15235113123)) (lf 1432179320012783646) (lf 123709622509721)) (node (node (lf 647199) (lf 3227907) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 15033171975) (lf 58827831861283) (lf 58827831861283)) (lf 117111478853827) (lf 69825364451415)) (node (node (lf 7822230220957885309060) (lf 3195179) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450153) (lf 123156577386536) (lf 1450153) (lf 1450153)) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 270365) (lf 3539285) (lf 270365) (lf 270365)) (node (lf 16711622825) (lf 125359358771296) (lf 16711622825) (lf 16711622825)) (lf 14027432137) (lf 13355929156955920744490))) (node (node (node (lf 73733) (lf 1728691) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 10201636888) (lf 99517413499043) (lf 99517413499043)) (lf 17114325151) (lf 9150593986187843240088)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 11274616849) (lf 4094009387) (lf 4094009387)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 1253401) (lf 3211577) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 136351522422836) (lf 12550824083) (lf 12550824083)) (lf 5167996997) (lf 1062975421309026468)) (node (node (lf 2080595991) (lf 3375457) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455804051498) (lf 138554169589866) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14698586323) (lf 68726792478765))) (node (node (node (lf 1630343) (lf 8658067565) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 15301640197) (lf 96218610196643) (lf 96218610196643)) (lf 103366442483872) (lf 122060489179290)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 8486466154191170060422) (lf 12987084341976450596896)) (node (node (lf 119307817394325) (lf 3547567) (lf 119307817394325) (lf 119307817394325)) (node (lf 6936804533563976614036) (lf 119860189937736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1695823) (lf 136904835916005)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 119311307530389) (lf 16980484301))) (node (node (node (lf 1286289) (lf 14093889002892771967038) (lf 1286289) (lf 1286289)) (node (lf 10920724715757726105608) (lf 10200743943) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 15235342531) (lf 8389402653)) (node (node (lf 83417800140907063963435012) (lf 3277089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 116558433779736) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 7181459491)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465551376534) (lf 139652204838996) (lf 104465551376534) (lf 104465551376534)) (lf 16040714443) (lf 16712016041)) (node (node (lf 2617548835) (lf 3375481) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 119311441748119) (lf 17114718415)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857723298000) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3473791) (lf 55528088969251) (lf 55528088969251)) (lf 17114325179) (lf 123709622493385)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 1884167) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 69825364418639)) (node (node (lf 10256524826167014998022) (lf 3178801) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187603) (lf 136350717116456) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (lf 1728595) (lf 131407411765419))) (node (node (node (lf 1122437) (lf 206716776947768) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 12080685108) (lf 125905692598437) (lf 125905692598437)) (lf 12819308721) (lf 1794139)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 12482723857) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 140202699579599)) (node (node (lf 18143619751945) (lf 3391803) (lf 18143619751945) (lf 18143619751945)) (node (lf 29140480991253) (lf 116560715481146) (lf 29140480991253) (lf 29140480991253)) (lf 663629) (lf 131407277777095)) (node (node (lf 6375596055) (lf 3514795) (lf 6375596055) (lf 6375596055)) (node (lf 11584834533905444192282) (lf 139654889193596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14430134467) (lf 13429788191944845393964))) (node (node (node (lf 79791760533807327459983364) (lf 2072812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 15704342533) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 6510305357)) (node (node (lf 14161207443) (lf 3375385) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 15704342545) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 123709622460577)) (node (node (lf 7969822190145161576596) (lf 3178821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846776247694688404) (lf 128656283091016) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 15638257865)) (node (node (lf 10625756950164884652048) (lf 3162479) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064504349) (lf 118761551708308) (lf 9298226494919463764140))) (node (node (node (lf 1417349) (lf 17114710206) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 12080021511) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 12839492374438240485404)) (node (node (lf 99516071190675) (lf 3178789) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 125354526933016) (lf 16040583343) (lf 16040583343)) (lf 128107668971721) (lf 15369789635)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119897) (lf 15436791894) (lf 66524279119897) (lf 66524279119897)) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 2886000675) (lf 3473785) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 122609976533143) (lf 131407411994799)))) (node (node (node (node (lf 1204359) (lf 130857454665904) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 1105925) (lf 55528894308389) (lf 55528894308389)) (lf 17114325167) (lf 119311307448473)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 16643981319) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 140202833862875)) (node (node (lf 10671562903) (lf 3277107) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 109963242962996) (lf 1482931) (lf 1482931)) (lf 129206509461699) (lf 130307497681093)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (node (lf 16711622825) (lf 136354743648356) (lf 16711622825) (lf 16711622825)) (lf 5704933395) (lf 1071986469458493610))) (node (node (node (lf 1105927) (lf 136904835801273) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 14227767301) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685090977) (lf 6107586587)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 14227767313) (lf 11879686315) (lf 11879686315)) (lf 127007486189767) (lf 9371954918371161194654)) (node (node (lf 10330428896601853558792) (lf 3178813) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464596172608782356) (lf 125356808634426) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 893005) (lf 127008828350631)) (node (node (lf 12819112095) (lf 3375461) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 8043744303020015894674) (lf 15906726061))) (node (node (node (lf 7379454313395251101828) (lf 16980476092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15503515811) (lf 16912449541) (lf 15503515811) (lf 15503515811)) (lf 6644359235) (lf 8389353557)) (node (node (lf 1220629) (lf 3522841) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 16912449553) (lf 4228243495) (lf 4228243495)) (lf 1477220814650114056) (lf 123709957996704)) (node (node (lf 1269787) (lf 3162439) (lf 1269787) (lf 1269787)) (node (lf 12416508055) (lf 117661971955796) (lf 12416508055) (lf 12416508055)) (lf 7449862223) (lf 128108608430249)) (node (node (lf 123705863954585) (lf 3342703) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 1761367) (lf 1648378493627121710))) (node (node (node (lf 918828892453732484) (lf 70927023841401) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 13422362631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 1826911)) (node (node (lf 117110136283283) (lf 3211559) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369121227842879504) (lf 138548666662936) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 8560262138234951729288) (lf 15504007331)) (node (node (lf 120409073868947) (lf 3195219) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515701) (lf 139652339056726) (lf 1515701) (lf 1515701)) (lf 12396576851988690042896) (lf 59930565173291)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (lf 16980091053) (lf 999917878962077846) (lf 140203773452463))))) (node (node (node (node (node (lf 286725) (lf 16040927441) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 3473789) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 119311441764505)) (node (node (lf 385031) (lf 3187075) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 69825498701903)) (node (node (lf 6641530511650192507012) (lf 3457321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686313) (lf 116559507521576) (lf 11879686313) (lf 11879686313)) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 237595) (lf 3424597) (lf 237595) (lf 237595)) (node (lf 1515673) (lf 136354072559706) (lf 1515673) (lf 1515673)) (lf 14027448521) (lf 13355938164705535475786))) (node (node (node (lf 1597603) (lf 203416228479026) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 1089553) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 136903761928345)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 17046757502) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 140202833862863)) (node (node (lf 14429642899) (lf 3506485) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 125356405981236) (lf 1466531) (lf 1466531)) (lf 1053962173398221003) (lf 1062977070778040516)) (node (node (lf 2214846487) (lf 3293533) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 16913318012) (lf 34638710399003) (lf 34638710399003)) (lf 6107586579) (lf 59930565189709))) (node (node (node (lf 1122439) (lf 136904768684216) (lf 1122439) (lf 1122439)) (node (lf 25841275035683) (lf 14630821978) (lf 25841275035683) (lf 25841275035683)) (lf 104466222612640) (lf 122060489244874)) (node (node (lf 5570256915) (lf 3195157) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 14630920282) (lf 12685025453) (lf 12685025453)) (lf 127008023109831) (lf 6510338129)) (node (node (lf 88520954929289) (lf 3277119) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447589) (lf 139650460008506) (lf 103916265447589) (lf 103916265447589)) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 5704818709) (lf 16980484325))) (node (node (node (lf 368669) (lf 1720445434923434078) (lf 368669) (lf 368669)) (node (lf 89462576903014139050622984) (lf 1187847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235326147) (lf 8389402709)) (node (node (lf 46731190542357) (lf 3178785) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 98966247473176) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465954128022) (lf 128657088397396) (lf 104465954128022) (lf 104465954128022)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 15100813465) (lf 3473779) (lf 15100813465) (lf 15100813465)) (lf 12685107373) (lf 1540282755446358038) (lf 17114718439)))) (node (node (node (node (lf 286739) (lf 15906709681) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 3383707) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564859) (lf 136903762043081)) (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 15033491552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 125355600674856) (lf 1466419) (lf 1466419)) (lf 113813212455107) (lf 1603340847750594628)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 16711622809) (lf 15436873824) (lf 16711622809) (lf 16711622809)) (lf 15101206733) (lf 13355938164155175485482))) (node (node (node (lf 172037) (lf 15168323762) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 11274616837) (lf 125905692565667) (lf 125905692565667)) (lf 12819341497) (lf 9150562459341049888920)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 11275477032) (lf 7315234859) (lf 7315234859)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 18143619768341) (lf 3227961) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (lf 630859) (lf 1062977070777794724)) (node (node (lf 4228112411) (lf 3408225) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051482) (lf 139653681234026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14295916739) (lf 68726792429645))) (node (node (node (lf 1122313) (lf 70926889492541) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 15301910628) (lf 11342766243) (lf 11342766243)) (lf 1597507) (lf 120410617757850)) (node (node (lf 12013707411) (lf 3211543) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489772093574) (lf 123710025179345)) (node (node (lf 119309428007061) (lf 3424579) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163571364) (lf 123158724870216) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436465223) (lf 128108608659657)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 119311307415701) (lf 16980484269))) (node (node (node (lf 1417361) (lf 1720444884026638398) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218145800) (lf 10201653272) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14161633475) (lf 8389304397)) (node (node (lf 83418980732527781374738436) (lf 3326241) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 117657945423896) (lf 16040452267) (lf 16040452267)) (lf 119311039013061) (lf 13060772240729089523746)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 119861129461846) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 15638012073)) (node (node (lf 2885984291) (lf 3408249) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 122610110881991) (lf 17114718383)))) (node (node (node (node (lf 1204357) (lf 130857723297968) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3506559) (lf 55528894275619) (lf 55528894275619)) (lf 1564847) (lf 136904298930389)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 1884295) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 69825364418591)) (node (node (lf 10256777031044682629126) (lf 3211569) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840803) (lf 138549740404776) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 1603340847750348836)) (node (node (lf 10537361557) (lf 3490135) (lf 10537361557) (lf 10537361557)) (node (lf 101716973658265) (lf 139653010145376) (lf 101716973658265) (lf 101716973658265)) (lf 5839167571) (lf 129207851638955))) (node (node (node (lf 1220741) (lf 206716776947768) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 12482723845) (lf 125906229469349) (lf 125906229469349)) (lf 12819308705) (lf 6376087627)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 12483436602) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 31338296188937) (lf 3440955) (lf 31338296188937) (lf 31338296188937)) (node (lf 33538930286629) (lf 117660227125306) (lf 33538930286629) (lf 33538930286629)) (lf 7315529805) (lf 131407277777063)) (node (node (lf 6375858207) (lf 3195235) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 14430134419) (lf 15906726117))) (node (node (node (lf 110512261243017) (lf 16980476092) (lf 110512261243017) (lf 110512261243017)) (node (lf 15503532199) (lf 15704563818) (lf 15503532199) (lf 15503532199)) (lf 6644342851) (lf 8389402715)) (node (node (lf 12013756563) (lf 3408153) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 15704662122) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 123709958062288)) (node (node (lf 7969822186296669536392) (lf 3195205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163456660) (lf 136352864600136) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 15638257833)) (node (node (lf 10805829789) (lf 3211631) (lf 10805829789) (lf 10805829789)) (lf 68723570860085) (lf 972894631594852500) (lf 1957999))) (node (node (node (lf 1417373) (lf 17114579134) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 12080701492) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 12839492374438240419868)) (node (node (lf 117108257235091) (lf 3227941) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 15436283928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769540) (lf 15369789603)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279021593) (lf 128657222615126) (lf 66524279021593) (lf 66524279021593)) (lf 1712209) (lf 61030211084387)) (node (node (lf 6644097059) (lf 3506553) (lf 6644097059) (lf 6644097059)) (lf 12685058221) (lf 999917878962176198) (lf 140203773485263)))) (node (node (node (node (lf 1335431) (lf 129757943038128) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 1089543) (lf 55528894341157) (lf 55528894341157)) (lf 17114325151) (lf 136903762026649)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 16644104312) (lf 129204361715875) (lf 129204361715875)) (lf 7822338331541218279556) (lf 123710025195679)) (node (node (lf 118208171548823) (lf 3375413) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 116560312827956) (lf 12550840499) (lf 12550840499)) (lf 129207314800843) (lf 125909316706469)) (node (node (lf 12684861589) (lf 3178845) (lf 12684861589) (lf 12684861589)) (node (lf 16711622809) (lf 138553766936676) (lf 16711622809) (lf 16711622809)) (lf 6107619411) (lf 1062978719843958954))) (node (node (node (lf 73735) (lf 16712007896) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 14228168788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685025441) (lf 12765570287405265141786)) (node (node (lf 3422724115) (lf 3358995) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 14228267092) (lf 11611234469) (lf 11611234469)) (lf 127008023060679) (lf 9371954918371161129118)) (node (node (lf 10330428900450345598984) (lf 3277117) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363446580124630417428) (lf 15436562490) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 131407143297191)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 1744981) (lf 139104127639781))) (node (node (node (lf 237585) (lf 16980476092) (lf 237585) (lf 237585)) (node (lf 15503581351) (lf 16912523388) (lf 15503581351) (lf 15503581351)) (lf 97322144410151951708749891) (lf 6107602973)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 16912621692) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154248) (lf 1013431976446263456)) (node (node (lf 50031738724379) (lf 3211591) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819259559) (lf 119860995244116) (lf 12819259559) (lf 12819259559)) (lf 100949364644900102929465414) (lf 16712016101)) (node (node (lf 15100813471) (lf 3482023) (lf 15100813471) (lf 15100813471)) (lf 68723570810909) (lf 47834326425623) (lf 16040943847))) (node (node (node (lf 253969) (lf 70927023841377) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 13422878792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 53332690034775)) (node (node (lf 99516339658901) (lf 3227943) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 139648178307096) (lf 11879702701) (lf 11879702701)) (lf 8560262142083443769480) (lf 15772442819)) (node (node (lf 837756402579759250) (lf 3227987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 123159932829786) (lf 12416622761) (lf 12416622761)) (lf 12396644407632502292496) (lf 59930564976683)) (node (node (lf 11476967587) (lf 3375485) (lf 11476967587) (lf 11476967587)) (lf 16980091037) (lf 999917328870719638) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 155655) (lf 16040927409) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 3506557) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 123709622509769)) (node (node (lf 647175) (lf 3195139) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 14630469639) (lf 58827831877675) (lf 58827831877675)) (lf 97926681115943859833552900) (lf 69825498701855)) (node (node (lf 7822122132367603810436) (lf 3522857) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686313) (lf 117659019165736) (lf 11879686313) (lf 11879686313)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (node (lf 2039993) (lf 138553095848026) (lf 2039993) (lf 2039993)) (lf 15101206735) (lf 13355938164705535475754))) (node (node (node (lf 873787397950718084) (lf 1859795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 1187973) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 9150593986187843240136)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 10200743953) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 140202833862815)) (node (node (lf 14429708439) (lf 3522869) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 15436513332) (lf 1466515) (lf 1466515)) (lf 1679437) (lf 1062977070778040484)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115755) (lf 17047535742) (lf 34638576115755) (lf 34638576115755)) (lf 102157552558725185994768402) (lf 59930565189677))) (node (node (node (lf 1237127) (lf 136904768684216) (lf 1237127) (lf 1237127)) (node (lf 1324083581899038726) (lf 15033171973) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 104466222547104) (lf 999919527894007962)) (node (node (lf 82814444134824463330082835) (lf 3227925) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 15033171985) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 6510338081)) (node (node (lf 119307817394327) (lf 3309887) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (lf 15906480325) (lf 1071983720075411622)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 1531270608053633044) (lf 15906676941))) (node (node (node (lf 630813) (lf 1720445434923434046) (lf 630813) (lf 630813)) (node (lf 10920724719606218145828) (lf 1105937) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624729795) (lf 6510256157)) (node (node (lf 46732801155093) (lf 3211553) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 102264782405656) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 6778806307)) (node (node (lf 10404369013426501156891) (lf 3424585) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101167016493206) (lf 136353669906516) (lf 101167016493206) (lf 101167016493206)) (lf 13893198023) (lf 128108474212521)) (node (node (lf 8264866511433774596240) (lf 3506547) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107357) (lf 1540278906820018198) (lf 16040911055)))) (node (node (node (node (lf 548883) (lf 15906513073) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3408255) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 119311441666201)) (node (node (lf 9961593105864873607174) (lf 3293443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 15301640199) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 69825364451407)) (node (node (lf 47830433718291) (lf 3260715) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959857203) (lf 15436415016) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 1603340847750594596)) (node (node (lf 237589) (lf 3408215) (lf 237589) (lf 237589)) (node (lf 12416622761) (lf 128657893703776) (lf 12416622761) (lf 12416622761)) (lf 15101206729) (lf 131407546245323))) (node (node (node (lf 303109) (lf 2039929) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 11275378728) (lf 125906229436579) (lf 125906229436579)) (lf 12819341489) (lf 9150593986187843141784)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 12080021521) (lf 3288703013) (lf 3288703013)) (lf 12027628456416746422278) (lf 140202699612367)) (node (node (lf 13745439023113) (lf 3277113) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638579221) (lf 139650057355316) (lf 31339638579221) (lf 31339638579221)) (lf 7315497035) (lf 128108608643271)) (node (node (lf 6375596059) (lf 3440993) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455803985946) (lf 138555109113976) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14295916691) (lf 68726792429613))) (node (node (node (lf 40134926082057) (lf 8389500989) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 1884165) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 999919527894007962)) (node (node (lf 14161191059) (lf 3227927) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 1884177) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 123710025179297)) (node (node (lf 6789122479188201341064) (lf 3457347) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163571348) (lf 125357748158536) (lf 846777897163571348) (lf 846777897163571348)) (lf 6376005711) (lf 128108608659625)) (node (node (lf 53328528793625) (lf 3309933) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 118761551708356) (lf 139104127590605))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218129416) (lf 11274616839) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 15235375299) (lf 8389304349)) (node (node (lf 83418980840616371454885892) (lf 3391779) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226791) (lf 119856968712216) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 15504023779)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638497305) (lf 123159664394326) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 3422855203) (lf 3424633) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 122610110881943) (lf 140203773485287)))) (node (node (node (node (lf 1335429) (lf 1071986469257216176) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3539327) (lf 29140078370853) (lf 29140078370853)) (lf 1564831) (lf 123709622493337)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 15704342535) (lf 129204227498147) (lf 129204227498147)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 10268893331) (lf 3244337) (lf 10268893331) (lf 10268893331)) (node (lf 3959840787) (lf 139649252048936) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 128108474425541)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (node (lf 136901614280873) (lf 15436906596) (lf 136901614280873) (lf 136901614280873)) (lf 6107603027) (lf 1071986469458690250))) (node (node (node (lf 1351813) (lf 25233924152) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 12483338298) (lf 125906229502117) (lf 125906229502117)) (lf 12819243169) (lf 6376087579)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 13422362641) (lf 7315234853) (lf 7315234853)) (lf 127007083520195) (lf 9371954918371161194702)) (node (node (lf 10330320810210796666888) (lf 3506491) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (lf 630853) (lf 128108608413863)) (node (node (lf 10805829787) (lf 3228003) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 14698569923) (lf 16980484331))) (node (node (node (lf 6198790635083801870468) (lf 2072764) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419427) (lf 16643981317) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 6510305309)) (node (node (lf 14161240211) (lf 3424537) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 16643981329) (lf 4228243499) (lf 4228243499)) (lf 1477224663142154308) (lf 1013431976446263456)) (node (node (lf 7969822190145161576584) (lf 3227973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819308723) (lf 138551887888456) (lf 12819308723) (lf 12819308723)) (lf 6375989319) (lf 136904835915977)) (node (node (lf 123705863954589) (lf 3285391) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860077) (lf 117112082825364) (lf 69826438324303))) (node (node (node (lf 1679517) (lf 140203706269886) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 12482723847) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 12839492371139302883356)) (node (node (lf 99516339626131) (lf 3309861) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 128653061865496) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 15772475619)) (node (node (lf 120407194820755) (lf 3293521) (lf 120407194820755) (lf 120407194820755)) (node (lf 1405154423310975000) (lf 136353804124246) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 53331750412361) (lf 61030211084363)) (node (node (lf 6644129827) (lf 3539321) (lf 6644129827) (lf 6644129827)) (lf 12685058205) (lf 999917878962176150) (lf 140203773485231)))) (node (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1106053) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325103) (lf 136904298930377)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 16912449543) (lf 129205167055019) (lf 129205167055019)) (lf 8412634141899923931268) (lf 123710025162959)) (node (node (lf 14429659287) (lf 3391797) (lf 14429659287) (lf 14429659287)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (lf 129207314768067) (lf 130307766132933)) (node (node (lf 846764701413228692) (lf 3195229) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136901614182553) (lf 139653278580836) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 1071985919098699946))) (node (node (node (lf 188423) (lf 16712007864) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 14362001413) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12416589985) (lf 122610245066955)) (node (node (lf 5570207763) (lf 3391763) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 14362001425) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 10330428900450345582600) (lf 3309885) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464594523139899412) (lf 128655343566906) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 1071984270166999238)) (node (node (lf 10671579287) (lf 3424613) (lf 10671579287) (lf 10671579287)) (lf 105015911276715) (lf 5704933445) (lf 130307900350669))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 17046683653) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 8389353549)) (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 17046683665) (lf 7449600047) (lf 7449600047)) (lf 1477224663142137864) (lf 123709555343520)) (node (node (lf 50031738740763) (lf 3227975) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819259543) (lf 123159530176596) (lf 12819259543) (lf 12819259543)) (lf 14027448523) (lf 15638241481)) (node (node (lf 10805813401) (lf 3359091) (lf 10805813401) (lf 10805813401)) (lf 11658617006051033448476) (lf 52232641372183) (lf 17114718443))) (node (node (node (lf 385041) (lf 70927023808609) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 14227767303) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 69825498701915)) (node (node (lf 117108525703317) (lf 3309863) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 98967321215016) (lf 11879702697) (lf 11879702697)) (lf 8560262142083443753096) (lf 15772442787)) (node (node (lf 981871590655615122) (lf 3277139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 125358956118106) (lf 12416622745) (lf 12416622745)) (lf 114912858317001) (lf 61030076801099)) (node (node (lf 12013838499) (lf 3391869) (lf 12013838499) (lf 12013838499)) (lf 139100905971885) (lf 123709622509781) (lf 16040960233))))) (node (node (node (node (node (lf 286727) (lf 16040730801) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 3539325) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 136904298930391)) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 14630838362) (lf 58827831894059) (lf 58827831894059)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 7822230220957683957892) (lf 3162411) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450157) (lf 119858042454056) (lf 1450157) (lf 1450157)) (lf 58829979607107) (lf 55531981545509)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 12416524441) (lf 139652607492186) (lf 12416524441) (lf 12416524441)) (lf 123709085556937) (lf 13355938164705535279146))) (node (node (node (lf 1089541) (lf 1859763) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 10200743941) (lf 125905424130211) (lf 125905424130211)) (lf 17114325167) (lf 8265118743802991411352)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 10201735192) (lf 3020251173) (lf 3020251173)) (lf 43435608825923) (lf 122610245099727)) (node (node (lf 7895918115861830975622) (lf 3178809) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 128654940913716) (lf 12550824099) (lf 12550824099)) (lf 5436448843) (lf 1044961022799544484)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115739) (lf 136355146301546) (lf 34638576115739) (lf 34638576115739)) (lf 14430150867) (lf 68726792478797))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 1324083581831888902) (lf 15033475168) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 104465954111648) (lf 122060489244826)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 6510223393)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 117661166649416) (lf 103915996881045) (lf 103915996881045)) (lf 1062963875027697860) (lf 15638257893)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 119311307530437) (lf 15906676909))) (node (node (node (lf 9887797121271134814212) (lf 1720445434923302974) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920688686960707141640) (lf 1187975) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14161600707) (lf 8389402701)) (node (node (lf 46732801187861) (lf 3244321) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 109961363914776) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 7181459523)) (node (node (lf 87421711769747) (lf 3457353) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954029718) (lf 138552693194836) (lf 104465954029718) (lf 104465954029718)) (lf 14966972619) (lf 16712016073)) (node (node (lf 1335331) (lf 3252619) (lf 1335331) (lf 1335331)) (lf 16980091067) (lf 1540282755446259734) (lf 16040911023)))) (node (node (node (node (lf 548899) (lf 15638077617) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3441023) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 136903762043033)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 15301927012) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 69825364451359)) (node (node (lf 47830836387863) (lf 3309867) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 128654135607336) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 1603336999258325028)) (node (node (lf 499741) (lf 3424599) (lf 499741) (lf 499741)) (node (lf 12416622745) (lf 136354475212896) (lf 12416622745) (lf 12416622745)) (lf 8265082710607389065360) (lf 130307900137643))) (node (node (node (lf 565253) (lf 25233981561) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 12080021509) (lf 99517413531813) (lf 99517413531813)) (lf 12819341473) (lf 9150593986187708924056)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 12080783412) (lf 4094042157) (lf 4094042157)) (lf 12027664488512300269574) (lf 140202699612319)) (node (node (lf 18143619768329) (lf 3359035) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661834789) (lf 109963645616186) (lf 33538661834789) (lf 33538661834789)) (lf 5436448837) (lf 128108608643239)) (node (node (lf 4228112407) (lf 3490145) (lf 4228112407) (lf 4228112407)) (node (lf 11584825526706189451290) (lf 139654620758136) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698602707) (lf 13429720636300764741676))) (node (node (node (lf 79790579942186610048679940) (lf 1711438235534458940) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745435815) (lf 1884293) (lf 11745435815) (lf 11745435815)) (lf 5033730115) (lf 6510305365)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 1884305) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 123710025113761)) (node (node (lf 7969714099905612644488) (lf 3490115) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 828761849185206420) (lf 15436677192) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449747535) (lf 16712016103)) (node (node (lf 10625473221738958618640) (lf 3342701) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 972894631594852500) (lf 139104127590573))) (node (node (node (lf 1286277) (lf 17114710238) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 11275395112) (lf 97318121824421) (lf 97318121824421)) (lf 8338874188302428700867) (lf 12839366270349736509468)) (node (node (lf 86321931657363) (lf 3457315) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 123155503644696) (lf 16040452263) (lf 16040452263)) (lf 128107668906181) (lf 15772459235)) (node (node (lf 120407060603027) (lf 3457359) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279119913) (lf 125358687682646) (lf 66524279119913) (lf 66524279119913)) (lf 16040845519) (lf 9150634525732254580904)) (node (node (lf 6644080675) (lf 3449251) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 122609976631447) (lf 131407411994831)))) (node (node (node (node (lf 1597573) (lf 130857723101360) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 57349) (lf 55528357437477) (lf 55528357437477)) (lf 2089151) (lf 136903762026697)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 15704580202) (lf 129205167038635) (lf 129205167038635)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 11289668610479358230546) (lf 102266661453876) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 120410416439491) (lf 128108474425509)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (node (lf 12416524441) (lf 128658162139236) (lf 12416524441) (lf 12416524441)) (lf 5704933443) (lf 1071986469458690218))) (node (node (node (lf 1613957) (lf 206716776947768) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 13422862408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685090993) (lf 6107586635)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 13422960712) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 8265145767599913156766)) (node (node (lf 10330428900450345598996) (lf 3522875) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608782372) (lf 123157785346106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497029) (lf 131407143526599)) (node (node (lf 10805829783) (lf 3309923) (lf 10805829783) (lf 10805829783)) (lf 103916399648939) (lf 14698569875) (lf 15906726093))) (node (node (node (lf 7379382255801213173892) (lf 16980476092) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 16644087928) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 6107603021)) (node (node (lf 7748434236364146507923) (lf 3490073) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 16644186232) (lf 7449468971) (lf 7449468971)) (lf 12101424440460528091144) (lf 123709958062240)) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416606375) (lf 139651399532616) (lf 12416606375) (lf 12416606375)) (lf 7449731143) (lf 136904835915945)) (node (node (lf 10805829785) (lf 3309935) (lf 10805829785) (lf 10805829785)) (lf 68723570860061) (lf 118761551593620) (lf 69826438324271))) (node (node (node (lf 1679533) (lf 140203706269886) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 12483354682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 12839492374437837766684)) (node (node (lf 117108525670547) (lf 3162407) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189365801) (lf 136349643374616) (lf 26941189365801) (lf 26941189365801)) (lf 8560226109437932765320) (lf 15504007363)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405189058262794264) (lf 138552827412566) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 53331750395977) (lf 61030211084331)) (node (node (lf 87650737709102135901454371) (lf 3187075) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16980091061) (lf 972895731106496662) (lf 140203773452495)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 139269) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325087) (lf 123709622395033)) (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 16912539772) (lf 129205167022243) (lf 129205167022243)) (lf 8412670170696942895236) (lf 140202833862871)) (node (node (lf 10671546515) (lf 3424565) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 1302559) (lf 3244381) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 15705358442) (lf 1531963) (lf 1531963)) (lf 5839151123) (lf 1941613))) (node (node (node (lf 319495) (lf 16711876792) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 14362386518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 855787295642878112) (lf 122610245066907)) (node (node (lf 1812127763) (lf 3522835) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 14362484822) (lf 15906218155) (lf 15906218155)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 88520954929301) (lf 3162431) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 1071984270166999206)) (node (node (lf 12819095707) (lf 3457381) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 5704933397) (lf 139104127639757))) (node (node (node (lf 630801) (lf 70927023726655) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 17046741118) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 8389353501)) (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 17046839422) (lf 11879702699) (lf 11879702699)) (lf 114912455614661) (lf 1859683)) (node (node (lf 50031738707987) (lf 3342663) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819161239) (lf 125358553464916) (lf 12819161239) (lf 12819161239)) (lf 14027448519) (lf 15638241449)) (node (node (lf 123705863938201) (lf 3391859) (lf 123705863938201) (lf 123705863938201)) (lf 11658900734477227884572) (lf 1540282755446358086) (lf 16040943823))) (node (node (node (lf 647185) (lf 70926889590881) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 14228185172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 117110136316053) (lf 3408169) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702697) (lf 102265856147496) (lf 11879702697) (lf 11879702697)) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 1286173) (lf 3375445) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 15436824666) (lf 16711622837) (lf 16711622837)) (lf 14027448525) (lf 61030076801067)) (node (node (lf 15235063971) (lf 3416479) (lf 15235063971) (lf 15235063971)) (lf 139100905971869) (lf 119311441764553) (lf 16040960209))))))
set_option maxRecDepth 524288 in
private def p2457882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x325c5178cd90616324c1b143fd85ea1112030c06110f20ff452c43ff97be2672030c02d005600a441989eb13e6224c44c891d11ae04f40308ccb145d018641989f1112e240c4f4889d1412018450f802d0052285c18c8c9706f2100c1b2886710ca3434120869103a2238c44188af011a2934169825319a10ff61fe8a2f005e00b4015885510a20f343cf87c30f6a0cfc5248a5112421b8469a43fd9442009c42a885107fe0ff43e0426f8dde20aa0d1c7b510ad000651e800114ba105c6414001821634ec52a826f06e2018450f802b0052000450b8d411126234c4f5813d1066068c43e8cf49a8300b4015891d1997312419d8a330616333c2058c9387020da45158241192509be69d8a55021628bc18c837906ca09bc1b98cca84df34ec52a810b145e325c20b8a5d005600a46a2887910fa350452c8a45027a072c1374d459a7629540858a2f192e105c52e840300c2287c01580290002285c41989e913e6227444c8a0911ae219c09e81b10d8a33d608981d1119227dc471454d8a9a33d26a1c38d192932361c68c8c9a83235c44c89f3106621e44828a589a7f15cc26b4cad86360f841a548b9871a32b2448c08d112222e269ec3d3075531d62c98c749a770e1466e4d39904e1e5a69bc1790c9933c62d78cf09a6b225c4df87109a6720842e24d318816110a697c45d098d34b633c88669a571f1403c490587ee215244dc89b120924064f789009a5331ac4dc4d2798ee307a692c79f109d348e24b872298f70dcc1b88a2b18f628ba690c7c91035347e3e2881a9a3b09041344d1b827a346646b8d17913227cc41a4d1588160f125e8c7c917a1344e20b8c9699bb337441e4ccf8816333a688c2530e7d343e1908421078934363408866999333bc47f4c7b999231ea685c56d1031342625d873c9a0f282444e89e9105d34164318c6b1351340e016802b005204f419f8d0199e6234a67fc2ed014133f644a89ac99f71a7c4394c83944228646414cf990fa1a0c67bc6c919eb153c4314cf393fe2472678c6950be933be4ff89ba99db04f4675c9f319d326c446b4ce78ece20ea672c45d0b99338e24985cc99c322544f648db93ee236a2acc8670ab2219266fc08d02c622c446ec9f911b933763a78a4c990721c443986b30d62320a66dc86305ba102266cc02d00560cec48e889313d620cc43e8a5d10e21f8c5264c1198da219a137ca211432104c20a80a1004e0fdc18c837908920d2c1b282c103f209bc11c825d0f8616143a38c111021335e2ef855710c533564498cd393d620d2668c2631455333e1908362999b00bc0158cc4999728ac664c2531499331e3ad883a998b164c2e24cc386320dfc1b14cc1912e240a65fc87310e21a8c3528c82997b1a9c28d864c99770f9c65cc321078932de24685cc996b1f3c03c4cb38eae32c61cc883c995f1f8c4384cad861210fa655c9eb195327fc4fe4ca798d6246a652c6011081328e300883e99430dfc41f4c9f8e9e20ea64ec5a70bed326e2088bcc993321f433e8866992f0c641bc8362992b0c242234c93805a00a4648cc3304d1317e62f8902991f1aac2fd4c8d86121122645c5a90c8d32264498c8793d620ca492c89b124931961cc8c64990b1f8c4374c838fd60282640c3f900f131fe3b48c4e98fb27ac4ff891d067531ee18c837b06c931e644c898698ef17144df89db130931d62e2833b18e7261c638c9b1124526064ff898098df2fa44904c6d93d231ae5058a0898d30c2413c4c6797ee20d2632c30904fd318e4f8883698c3259c62fc9db13e131762c286d898b710541b44c5990ca315e504889d18ab27a44194c539432009c628c3250646009247dc9e711f5313e1c2883c989b1d6c41e4c4b875224be44e892e98930c34623c02d00560cea622c385107d30de25d8c36986730cc4814c438eba310624b84fc987f1eec4294c3d931e27bc5074c3b872220f261cc4bb0e8125764f3895c984f0de46134c378b4e17fc2fb4c3592ce30ce44b89f1106930c63e1885a985f27a441a4c2d8fc62062615c83517eb2fd448e4c29811a22bc441891105f1309e1fb8448984b0fdc429490d93aa2432611c30d07a60cda610c8791061307e23e870e983b03e42e84c1b87e601e24a8c5a70c0217d2294c44f0a521424241896913ee254260cc7270e4a15143e38078982f1c9c3928545093530262b68c08982b1fe42b680a098270a7c3ce4c1185e21f940504c0f8fb61e72606c87910c9302e37087a10f05271650589c498130bc40504c078df20092602c6e10f15300e3e4885098030a641e54bff8a7e21425fec47108dd2fee379882a97f31fa44374bf793762fd64ff89ea97e72bbc0728b2097872f0c0084bf1841a1ca25f7c1790c8d2fb620783c497d711dc3854be9912e26fa5f3c21916112f9637a882a97c722140084bd38022086c5e94be18f2e1e74164853f00f12f7e4fc88e497bb22c45edc067110e22925ecc88100212f5e37d851d0f352f560088bd380ce22044fb88a297a31f2c03c47c18f9201e23dfc7c10f7e01e25e7c51b0d5a190a5e6c31b07c20f125e5c827176d2f2625d85f2978f11f45a54bc58a2e11ba5e1c08d110a27e44584bc1916202325dfc89514012ef64ee8a0b13d12eee231845f0f292ee61268740976f094c3a04bb581fe174a5d9c0330192064c0bd808f00f1) (q (ReplayFast.packedGroup 6 0x36061b988349a2f1f044f4498b9a2e264a44ec89d1316178a6adc0b301621f743da881699ab30b456749bb879a0cda449c3851b9a20f2084c88115a61b8406c8109154e26ec55d88930c1e188c66a489395a622040848aa713762aec06c86e111262b1c304861f19ab2afc55b859308fa349a449cad702122a9c0a580b1015e224c43e8d8091272b4c4408109154e036466a8adb0dc2224c41749bb81b2335456d814b0dc2186c30a8ad7158e356c449c9eb112626ec6d3cdd10e1935ee3e988169ab720bc43e8da715bd335637087a119aa2aec30d861515ae2b1c43f8dc099ab198c56386090c3e2afc55b8593112d22563318ac6821322043808109112a35ec66a8d5b15ad376e1ca883c9bb3198c55d4dd7839a1b226adc0b1015e112441c8d5a99ab2b4c37080b1015e1c3422489bb06d633526eac0b1015a0dac6b44dd38dc2370669d870c9b7f2fdc3864bbd90462ef441a4daf84b21d126d5c2590e8135ee0848854937f1b84386489582121e7c56987a110a62b6a084cad3112a1e8456d83f702122b5c1e680d911022abc1b88c2b067d22560848ad7079a03644408ad30dc2225455783711aea0cfa44ac3cd15a61b841a2870d137a22545008dc0912f364c23e8c76821304a406c888115a61b84049806d00d228946bd8abf0c0236bc55d8109020a0d0400f8021019a03242908dab0e2226fc44b89850b8a16546df4dab8e0202cc058879f10361d3c6e74d7b879a35ec6d58dd18f3e21426e7c6ff105536ae6d58dcd8e9e2b3a6d5c88115a61b8438689bf112e248441e83cd01b20dac1a2833f155d35ee06c888115a61b84380806d00d62b6c3e887a11af62b1c3318abb1b56280444a89bd0e19372e34088629b5702cc05880af00da01ac6dd887b0ca62b7c5618817103620e4223841110da2ecc6454d7b8c3a184c55b8abb0b2611f463b87109103220456b8d7b07320e445558219155d35ee4408ad7107a08344408ad71af62aac10c8aaf0e0202c4057806d00d6112422383f70fa21d3c05980b10126024440b84170ff535ee05880ad0ed20a025dfcbbf13792206440889313d635ea6c4c0b1015a094c13b4d7b841a36246bd8dab155537261f38ab29b7302c4056827704a62b3a6bdc0b1015e086455783f71af536b61bc84489b13362456d48819b5a2aac44082191b71371e23d870a9b8b11d425484d89b6b16745ec48819b5a2aac10c8aaf041a36d41e68dad15560864557888115ae27f46e0c3f71b81370e18c834e9b831c0456980b3016202bc036806b15b61f446dd887f10f22b1c56f86d9088e21b440b4dbf8c962b0a6dec79f10b536ee3d0884e9b730de45574db586320d2a6d9c5970b322f526d8c31d063e0092451c6e10f4611fc385488193762b4c37088810e161e7c3d08db2910703641a748819b5a2aac10c8aaf0422085c4ef820d15a61b845318a21014601a45128daf157e36d455b86170c3a188c55d8ac708fe11dc2c9866500ce228c4418881002202d40828db11b6f0dfc1a74db59b5e11c46d68aab04322abc108821713be083423e847b08ea2aec1c88613158e2afc3808093011e01b403580691b6e16442cd8db515861f4442a85d507da0d0407c817b0c961484236882a9b6f186c56986e10122023c5338db1069e172407c812706ca20f4415874f040a09726daca631442028c2cf80111102220c45180670cd236ce4288ada9b630c2c4114daf8c16180455b847d15752f8e3e9873c910b27e44424887910e11dc5f14bdd97ba02326d6c20d1b572b3c05880ad0ea6094c13d4da987ee2aba6d3c0b1015e35fa6d2c0e1067133160728cc49b47105c4384c2d816602c46164da18fc6205a6cfc6790c8d367645180669b3719e436c4d9986e220ca6cbc7fb1029365620884449b2711f43854d919a761c2a6c7c9eb105d363663b870a97b3220c5ec4d8b88060f342224d89816202bc417883510f20dac6c04d878162356a6c2ca011b0722544f688329b032b7c6bfc417088d35f607283389af720d41b58448997b16bc65e4d79811a1f6445b89a713ad35de06181629aeb31bc386496993ee25a26b9c45f0a7a12826b8c1f906b20d3a6b7cc03190135b63708ba10fb62e9a68fc58b1a3d35ae1c08d6984a609fa640c3fb1901359e2a185410e4535963f382570e7d358e1c08360999b130c6664d618b62130439e85fb0fce1f9409280a09abf1f9c40c4d5b80d601b405987d110351f3e42887cd0f9e356a6aec6ed0e4d1f2e42887cb0f92356e03c83fb10a935661b68d57809a04f26aacb790c022da26a9c41710e535461cb81e302a9353e30f86da9a9b0fdc1a64d4b89721cf248ec7e30e79226644c891c993b180c64e4d498fc620426a3c69d0da535163a8873e920709a4481889718c5350618484409a772fdc4174d358b1a13ea67ac81b05ca204266ec22f06060a0266cc24b06c9259e4ed896699a31a7425b85f8999b1f9439e4c8999122472665c2410e8932fe12c836499271f8c39f4c83930227aa63dcccd14792f7e1208364943322744c585de9413105c1b1498f94aa0004513839b19b9250e3ee886e91af22745048d0c913327fc47f485793de263a3e0ca0b131500060858d3b14aa31ec0004061811a102445a89d5128500060008d3b14aa043c0858a211432018452e84170f8232fc52247c1882e) (ReplayFast.packedGroup 6 0x24da46cc94911b122ee4d888ba92df26c44c9455b93b6156a22dc9db08b507de4ed81f690472794411494f93c2208a4a6c9dd1045252e4f188228dd726cc3754919936a1baa477c9b70dd516964be85a491db25e42d248bf92f616922adc96f0ab5116e4a6845a917b252c22d48bb929e116a18bc919062d07de47781f6916f23b40fb40c5917a031245ac8bf018922b645d80c4811b22dc04648a9916a0232033c8ad00cd229e4538066911f22a40334011911e0042446c88d0021222e4458010911322240084c138dfa304a6b0c01d1ac13a464198b8e9d1b01247464dfb81a637ea6b8c3231ae132c63a58e908ec71d8c6584e9786463a5a744c3831d11359637c8d64982b012460a42f981520be2607c6f5181d073e05381ce83a3029c0e840eb805603aa076c02b01d908860168220843b00b410e421f805a087a089c03d0225044601e8110848b00fc1224247807e091a257c041095d12b602084ac890700bc2414529805e14a2240c02f09011216017848480a300a4028404f8052013a2bdc0ab0af515e6055857881d300ac0744df18ec237c2783c3911959150e05985429a5f012469744cd80921332262c0490989132602484c88997012426544c78092131a24fc037093d016602180588b1f02cc2c741038066040a082c0330209041e019810680ab010c02a40578086015a0f2c0af03c930260248c08824f0114093449b806e126a11fc035047d0976023825c894300dc250449d806e1272251c037094508f601a823c847300d411c423b806a08ea11bc035046d3ad60578eb49cc714f47314d73806e35ca782c3211d313a962058ea49e07014c0aa4f018a36190a77fc6d90da6078c3154efd8ade158440c4efb9026158c40d4ef98a361bd43f787949def014c27d49cb93b6272a777ceef10653bd66c28dba9de7014c0ab4ef184620a0276dcc571b95247e4f7891e938f27fc4e348b18322110a452c6690faa023445889f9114a3b6c3d487a700cd3bbe4fe89ea9ddb07041e24eeb8b362d62774c58b0db13b9e06d81369dcb1edc3dc80789dc70a5c1e148af915e0232770c2bf05453b7e26985e69dbb136c26e844d09093b6e42783db07b2199c0334ed98d0a219a76bc0e107b60ce276ac18d067122ae03389a711553b4e3448ed18b36177a767c65316b53b36368881a9d9706ec2234ec983c21112442c885002134e669c83c292ab279c4aa4ec7879a0f0a4a9c9f912a53b161f388529d8712942f34ec180a60532101c20304020f0a75fc4a50e7927f64ff89fd109d3af617383ca9d770a7c1e14eb98cf2218a75bc6a910ed3ad60da819103c93ace184875f10253ac63b1883c9d5f0f344274ead84e6111a755c4bd0be53aa628c846e9d4f166c5ad4ea587020c841b0825316c13a8e2c688189d43125439149ed93da27bc50788629d3f090408583669d3b0f2c1e1819517c134ae3e38d2a9bf703546fd495993ee256274dc70d0e261b8c2404e9984a60d8274bc25906d13a562d4885519163a4e32182c9032a2ffc03c4e918dda12e43a04e8f9066345c2f34dab8df236aa746c4c50abe15b440a467f8cfe1b242a585de9d170d3c1a5819b02093a2620a811906c5305e60b8e87806e1c9a2a1c5430b1d3a163b48dda93bf277c4114e83844e1c9267fc04719fd3a063f58e7f884621c273ec7eb1cf7109c4384e79806600dc2e94e779526028273ac5af0c8d39ce68083389ce3169c30085d09cdf0f9c42a4e6d95360282735c6b31cd310a4439446b8c8e192423585209ccf1b845cf4e65832a192a457c9f7115d398e22f85209cc32e0c30b8b489cbf00cc0cd8bd09bc7208c6f185de9cbb00cc01b85d49c731d4471c49d193ee274272dc08d022222d44ea88ce9cb30c3419b4e5788420da272ac32106d136c65128a671b61394e3ed873c930727bc4c14e518fda21ba2eec5dd09b5393e190882a937b27bc4de48d593de23524b2c9ef12c9385e2ff8e169c9b1d4c5554e4b816602c43cf881710361f6c3a38ad30f422b2a724c0f90699391e3c983ca98a328945338c509c8b0c940bd4e43863220aa720c397087d38fe10c833a9c7b02cc0568a67012613ec27e84890999384e05880af1c2538ee0a78aa69c7302cc058879f0f4220543ed8ad29c6f093439f4e3588060d82719c7b30f29310605980ad188138c60ab8aa69c5f0c7c4154e2d8eba348a715c67d10fa341c4314e298b4e17ca713c7c3184931c637682330e9a1c9a4c3c98718e20ce2712c7c3016602c440b45b9803e008c2dc4e238eba206a459c8b301193886655882e9c3f1d1c3914c2786e2309a70ecc5710c5386e4498ad69c331d3c6274e138806384a613cc27155d37561b98dd5155526be4d889ae9c2f169c5e44e158f3e1c92709c385088d384621088709c1f1dac5554e0d8ea22b3a705c31b078938261e6843e9c0f03fc0ab4e058c023112701c40b156533f667e882e9c030c841e14dfd81b237f26ffc11d193937f623885d29bf737944154df99b4637de3f18ace9beb02cc05888189be71f4c4314df18c1621026f7c0e5067537b610c833718de307a6f5c11d070605526f4c6f50f29309e05880af184d379e3e187249bcb007c01086fe9bc726344ff89de980f299c51286f7180d378618c8ddf8dda20aa6bfc0b1015e0dac6bf4cfd99fa27b26eec219067d))) (q (q (ReplayFast.packedGroup 6 0x1d3c39e4f7b870a3d4e41e874f171529ee53d8403082e3d4a7b8cb8916de19ec5be4f659586007400c801b132d3d865208a8515822c1c5c1821906de20cc7ad89ea9ea73d347b28f531eda219c5078ce11ee23dec3278b031ec22d927bec30d12f53dee5838b831ec33d844194f7196122e3c7b08e909ea73d347a98abb16d228ec5af8b5b16b22c6c5b388670b360c345078f7b129d3d4e7a68f531ecf3dc45b54f63873620fa7a9c5931ea62e1c5be8a4315862c7c5c28867061a283c4a786e11eaf3d7c5c04f539ea6193c5c44f539ea6193c5904f539ea6219c3278b929ea728343278b91161208647b34a7b9ea621cc53d8f6482c33d8c0b0438b871620f253dcf59061a3d347ab8b5f16b22d9c5ad859b14762aec53d897b1ef71b847bbcb631ebf214442a83fb0f7d29ee5ad859b14762aec53d4f579eae3d7c7bb864f16113de6191825c9eef08642ca8f4d1ee2193c5c88a47158e3d9c53dc98d0bbe178c252810b070a0d8c413882906460c9453d8f77190221527bbcbff08de3dd62a288509ecf33bc6798b8b1eea0dac41e8755169611f47b34f759cb20f3442a4f73839e223c4744011895a00444af4f718c9e2db27afcf4d170e2dec5838b8516d63d7c1b58f6f907a1d3c5bf4f679ba21c4a7afc59304322b0c5218ac1150a29047ad88ff131a26ac50685df0bc6219c431810b080e10142ab838511220d9c4bb824104ca09a417a84470882072c64086c90a4a134c2bc4f5b861a33cc4bd833b1cb21b8c37280e701be0f3c5ec86611b393d4e4398f671eca3db47a68f5306d60e0c41989eb13d233cc3e08c6b10ce101c2028f59061a31247af886319e63dbc5af8ab914fa2d6c5ac8ae90432166c2ef833b12f6155c06d86e31eb53dbe7b780e5067608647ab4f6f95de193c5764f6d97263dae5b4864f170d3da61e78bd49ea73d4c7b3cb65171e193c5c14ca7994e219a7a9cf531ecb2cdc598864f16693d8e46e8bc09ea73d4c7af8f6186de3d627a9cf591ea63d7e5848f5d9606193c5834f5b8dca2f0a7accb1b1642193c58f4f539ea62d7c7abcb890c9e2df27a9c83313d633cc624830d13d231ac4338405080e27cc4d787c113e2330410c8337079a0f441e784430882072c17a826504da090401f80a506ce042c7a98b5b16b23d562cd85e29ea73d445bd8b6d0b2a178a7a8ccf90cc22f727a6cf4d1e9e2dec3448b6c9e9f19f43408b6a9e9b2e4c5bc867b170d3d2e14887989e932e3c3298b829e8f1ac4359801c9e8b15842b584fa9d3b0a7c74e4f4382020fd41a64f41838205f279fc373009a09b279ecb930ca62e1a79dc1bb03c93ce6695807909321ca279bc2eb05de082a79ac2570e893cce5cc8dbb174d3cc614f8ee50f2d3cbe77287949e5b027c2b3879d13fe0a82795c7510e793ca602480450bed3c9e2b584cc9e4b2e343298b809e3f3c7c791cbab0f422e72790c1c102f53c7e5d58f1317393c76049808f0d793c6e0848aca9e33399c78bc7a10e153c564ea89a71e271b843854e87806a3a1a788c03500660d3a787c6fd0d730c7441546b58d72027435a4f0d8132025435e4f0b8b561bec4154f09838a049a6e5c49309e9358637b873c99770d341a9831d04712a8e0568058953f16a437784910a3a17543ca89ff0c961ef45d94a9b9712194c5be4a8b8ca62db24fbca8b13ed2a5e01b849114f52a4e18f85ad10552a3e09183629517213c1e98a879642194c58f4a8385721e5a53fc9970ca6277a512c01f063e289253dc045008e0d9a53bc07502f529ce02480470e8929be41585d10b9a0c2c06580d909220ce419189b494d71ca44fcc1fb13f1299e10c8c2294cb16a42e84a2581f228761a7834d058a08e2505c6170eaa21024ffc795057e1e724fcc2bb046d27de59b8653166927be37b8d6093cf21ec6e54025947e00924f1ca3b13c5278652d89e093bf291c4ef49dd94ae27724edca5f13b5275652989d4936f28dc4db49b5946226d24d9ca29136526c652789b0934f292c4d349a3945a268a4ceca351339265e521899693cb102c65d40a1944a02824caca251329251e5118946808700c40214039943600e202cc03100b10156018805480af00c402b4051814a0142027c0a5009d014601d8050809f00ec02740a1943a028200ec01d0141006e00d80a0803300640504025950600924f1ca7f0049278654f802493bf2a2c01249dd953600924edcaa30049275654b8024936f29ec01249b594e600924d9ca6b004926c65498024934f2a3c01249a394de00924ceca770049265e5438024932b299c012494794ca009204bc0970049025604a8024809301240124047808e0092021c043004900e601c8024813302640124045808a0092033c94700cd00464a3801091d7251c475408d934e0232446c9a71119264e4d389a292eb269c4ba48a993aa22a2447c9d5111d222e4ea888a9233279c48c48bf93ce22fa444c9e7111124ae4f3892a91e7279c47948cd93ce2332462c9e7118922864f388a08dd727e437548ed93f223b24bec9f9133925ae4fc896a921327e448448c393f2230a49fc9f7127d241e4fb890691ef27dc47b48c993ee23224a7c9ef129d22f64f788bc92f727fc4ef48b793fe22da062c9ff018925e64ff8996926327fc498494d94162532456ca0b115925265058994916b252445a49379292) (ReplayFast.packedGroup 6 0x1d1c7e14fe1823a0d8a328c6030bfe16ec7f087470ca13e661e78215066d195646186550d8e2f6c09d82151f3119463808ba116fe2c345668a91149a2bcc5a7836f105e38ac02687c313e227a43e987d70faa33044b38c6b10ce101c5e0808d12a623f43288573102e0bd47f1c26d04d607a412346518ca23b727f0c74708a93d9e0ae81f78c02331a0aec15d03ee3d9c7eccb67170a3db63278b909ecf3db47ec8f6716b13f667ac8f4d1f9e3f647f2859b1fc22c245c7836f1d223f8c5c54fe596b62c1c5c1859306de20cc5bf8fe393d21bb43e08c6b0bbe218c5f1c4a517c53f867f08a0f19c23f6c419836f0c9e2c0a7f0c8630fa63f7c7eb4a19943227a27efc6ed0f86204c39f8725060e096411b4fd99fba3f643a38b8a9fbb1d1c5bf4fdb8c9e2d927ecc7471faf193c5b04fd58f7621427e9cc3d10c507de0ae8fcf03ed3f461cd88449f9f1d6c6274fcd870a21127e5c749189d3f260fc8dab0e7e3f1e2b684c49f8b293c7e1cacf0f953ede5a88a37156e3d7a22aca4f159e3d7c5cf41f78b7605743808f4d03ee2e145c88b2b175a2ddc5898bb10b360c341b7883313d627a4679897912f631ac22a41f783ee3e3e5188aaf0f9529ee3a38b2483ef07dc3becadf14be1f2a0fbcf4d03ee2dd4582836f18ae218c3e98f8f16e107de7a681f70efa2c4468386df10c61f4c58687470f8629ea3becf4d03ee1df45078ce11f723ed656b8a570f953e6e2d5849108dd24663a3873c8efb3edc4bc8cf3103a1b7c38088630fa63ed41b7877d106627a43e08b7f0bbe1d1c75f477d86de31244338405080e218c40e85bb08aa2a245628a47158e3d7c5c686e70dd21df43ea863b1166057c444445586de31244338405080e218c40e883313d227cc3e089af0bbe178c7c2804108b2155c7cd88b3041e115448c41f7861a07dc5888b070b363f064bd8d8e83ef0c347db897b0b3616742cf8a41150a2b045218ac317060dbc41989f113d231ac4338863080e10143e98f5f17021f545bf88b30e8e1bb4444873f041e0a2412081f69f6f27ac5068fb91f6b218c3e98ba11f1f1f0c3a386ed14f71c8c408873d092e12642af858e82bb3d3435a839f14f605745cd8b23173a2df47c78fb397320e147d2c83d0e9e2e527c7cb6f0b360c345c48ac9151a292c5858a49159616ec7dc89eb13d227cc679897912f61f0463589af0bbe178c43388630aae11640d7840511663e6c7af820f172e1156444877d1f1d057635a839f14f616ec7a6815d08aa2e145c88b2b175a29645bb8b131762166c7dc82191f6d11567a6845516ea28fc5bc8b05147a2afc55e8a81163a0dbc7dc8219061a27ac4f48cef19e631ac7af833710ce218c5b983d1079e101c20286e10faa26ee3868bc10f462f6a22acf4d13762cb45908a2f14e22ab45948b1f0b363e944178e2b13d627a44bc897b0f8231ac18983150bbe178c4338557035e10141d388b30c76115444449bb9e9a0c347d989bb1f6a2e1c5208a851582290c5838ac3170608641b78fb913d627a47af8cef19e631ac5c0870d066e3efe43388630faa1e8c3d283d11f7b101c2028bdc9f6b0c342cd894d13d23ed45d78fb916293ed6186859b129a27a47da882f16213eee41383629f6b0c342cd894d13d216ec10c8fb914aa0c342cd897b141a219c411896f129a246c4d48fb51bc53ee61b7883293773ecc7a686e11f0626ec5218ac31ead26ee37089bb1b4f2aac5168da691af235c4f44fb793d627a44f98cf30f8231ac4d785df0bc63e6c43349bb8dc23e341b7883318da26ea7c6ca5715ae3d7c5d349bb90ce100c10c86e1103a0c342dd8fb91f1a33cc7db8f5f015e02c456b844506de26ea7dbc867004e295c1b7883313d23edc4f94f8d90ce101c43186e1103a26344d585df1f0a155c7c64fb990ce2e9c528836f106627ac4f489f319e63ede3e089af0bbe3ed67cd85e29f670c345238ac716122dec5c7859b06de20cc7af89eb171a3ec6370897a82bb3d340ae8faf870a3e545b8415d82ba3dba7d6c0eb1116231a7b7c3851edd05760ae8f7a9f57216c3cf870c82bb05747d3c3851f4e20f27d4c10b06c53e9e3a78b249f4b2abc51886e11ebe2c9a7d1c15f17a905760ae8f7f96263da65558a2d0f95369e7af8b0e82bb3dfc0ae498f870a110a0aec30d0b3605744a6897b137228344338da682bb194432a82190b361b8c372815d153a2b6452c8bb11a1a283c7d0891f10ae2be42f1836d021a3da472c415d8dc23e0c37286e304320c342cd882d1a1a283c506891f10ae24c42ef85e30082263c42a83cd067a39641d580b706da057444288cb02213e8630d8f629f3f2bd45538a291ebd3dfe10c830d0b3620b42dd8f7f129a208c4bd8de3137226a448d896f141a178c4c78f9b1b4f2ec410c8da69f3b23144534f9b835e3e14020840510c6155c45488af118e3e6618686550ca236741e7833d1cb202dc1b680ea9eff3dfc7cbce1917453e563a7883c9f230bd40e584469eff3dfc67986e10432384c1c2883f107a186c7ca8f5f10aa28a41e68f909f2b1d3c5cf4f938aae35e27c8c36d1cb13e3e05f863a9f1b01042028f8b9af2218a7c4c9d70fb13dfe2cd898d1efe177a7c3c75510753e1605580a70d913dfe2528a0d0dc23dfc7c1cbab1f031ed44284f7f8dbe218c3e98f7f149e2b3c7af8e669eff)) (q (ReplayFast.packedGroup 6 0x904132501390c6404c3ea901997462ea47d5c6ed0f663eaa809cb6714b22b6454e8bc1115e2f6c47190152025405e3d98728a02b1f4c52d8fd5174603dc37687470e7e1c9c12c8491008d404e5b385a90c6219d62ea8471092e19d45aa81cf201b15dc7fac04d09b93f5656d8a5b174634ac7dfc6ed1f571d1c3924f1d975a16a41b7883313d231ac43187d310ce100c4f58cf319de296456c8a9d061a0e7c10c8e9506763efc1e680d917522e8c37a882b06460c944f0851d0f2a27fc3ce879f05421c4c16f825b08e2110439f87450ba60e0c27484c10c59367e6cf8bb293771b843eb89ba9b3f16a472e8d9f1d260dbc7fa4e939b3e21541e688511d263a543e185a91cba3eaa74ac21919123962749c5a91cba3fd2732c79f08e21c4a5ffc2190e250fee1fd8c8117fe15143258e650ba9367e2d48e5d15561f2a122c15d048a3e5a3ddcfcf173519d652c8ad90d9214c403389a50ce909161cf824515be1eec5b44245848a2eca66fc2d719bd329e42a88511d26191a5d9ca3b15761f2a122c30d073e16a442a885105921eec0368f1d1ce209145d98d9e8f77215442882c90b52397474a8ca70f761f3403c81950336192c2ea8f598ace398a78ec855079a2afc78e8c8b1c2605646868fd50755329e42a8851059216a472e8e95194e066c03c8bff0c9639960648f20994f0b242d48e5d0ba2175430b8545093a01e422f8e64848b0b241e68e5d0c0239c42e6883f01b2066c2a2836b00f20ce47098ca682bb09140ae8f589fb725c42bc415d848a05745c88b091fb62e3c1b78c8916ba40345bd50118dd222148088bc0a01b2c247cc8ac5148a2a245c986570cb62f6c7dc89e9201a31ac346868f1f022f045c69011880a403e3eb8864a01b2b145448b9313d231ac43388631f02101c2028b8d0faa2f027edc15d1ef53f5649b8a149ed7183c64f4f619f9e2e227aec4710b890576122815d1ed53d5e10c8f5a82bb09140ae8f5d1fb60dbc7ab867d0d0a1a0c5ad8a41150a2b045c28f6116fa20cc4f589e919e631ac7ea8bc11f32402e332866117b53e661b78f77861a3e627abcf5d06de3ddc41989e918d6218c3278f6116fa2e143e98f5716fd3d861b7883313d633cc677882d061a08647b08fdf8676170640e85c10e1d3dde7ae836f16ce20cc4f48c6b10c63f7c7bb8b5e9fbf1f4c5b087471fbd3dde53e8ab9147228ec55d8fbf1eed40263278b84a00f183c6634fd5880a21943eb8fd51701401610782151b653f6e7ed8f6f17053f6e7ed864f1ebf3d7c6274fe78e9235727cfc5970b322f627c7c60f1ec53e0e3ad8af09ecf2d7c7e58b609ebf1d3c5b04f578dda1d1c7f34da7823a054245bc0e515c1194670c8b0c848b05742d38651048a2e4c5448b91148a2b145238ac716122dec5c48b2104320c347028b8f06de20c44f589f119de33cc6608e5907a20f3c7af8b8d0dc23efc6fe870d0d1a1a3c30185ff0f462bbc5a588a71b3a3cfc45b82cf115d09161228a439f1e2caa32ac5a3111109167b3865102ba09146d38f831eae290c10c836f061a20c44f58cf313e626bc67489e918d627c466085a710ce100c20384051f3e2e148028ad9153a0dbc1868337079a31242dd86030bfe2be45aa804d1e7e0bd422281cb19f21b245e088af0aee1952802ccf320070cec7ffc0d90ba13e7e10c836f19e60cdc1e6833b0b4e17647ff86030bfe3e147db8f9f009a3cfc06d826905ea00fc22281cb19f204ec45988cd02253ffe679833b01b233bc2e984711b7a1c4a3d8c7b100ce273a7abcb9b15872b2c5258f5f172d290e33e8a4315863d5c5c24f8d889a12ba7c1cfff1c0a3e326d3c2451b4e2c4a122cf670ca205747c18b0b160e09147028b10848b29b45158aa91c5620bc80187d711f609144f588b78dc20c344bd8ff30b4622241098289116d400e33e8e2b105e1f5c3ea89e9116631ac800c40710cd3e0e7b3865102ba3e0c5c28b9b0cfa296456c8a9d1f7e3ffe7028bac9f7f0864370836f106227ac4f48cef19e631ac3868fbf1cb13fde300883a9f073e0c7d982190dc2169c7fb892117d21c3c2388fb51ffb18042e64ffb959a2a445ee4ff79fee0c3419d80d91ce23ed27fcc307102d3fde1b58ca31f693fd656b87ca9f572b2c3e54f8386de20c44f58cf319de3e0c1b7830d0dc2086438683370f3e0f3442d4f839596292c3e54f678ca205745968bb11ece38145d74dfd99de33cc3878dfd06753d9e1868b9d162a08641b7883113d633bc67983371f060f343708faa8ca319447b34fef8b4e180c7e1c11d0be919463288fc30cfa2e145618b7f0e8e3fba7e1cbb11f862e927f9c6e70b4225ea328c6511f8b1df45d84fc38e8e2b7c7f746518ca23d9e5c88b8b0e8e2b1c7f746519ece05743288b2b16262eb41b78ba30e8e315c3768adb10c61f4c684873d0e7e2d5426184c10482096c12c8fe513c220bc192801913e23a246608af9009a09ac17a88188ca33e3c3288fc5141e33847f586ed1f863fc670b8c371a1215bc0e286ba9f871bb47e18ad71fdf1bb474387c30e4612647f6cc8110b53f0e55185a7106636641b5836f15c2180c08e85f502aa33347e14feb97423ee45864fc58ca2218c3e98fc50dda3f9e684873d09863f947f34fe98e4e1c8c16382369fcf1f0c4084fe59ace163a7e1c1bb0d7519462d386511cf2) (ReplayFast.packedGroup 6 0x2e3c1b78e9517123a444f589e9195224c4635884f075221943cf877705061f4c30587971719183e2d7860f1f85410e18682450672037c0b1503d818a40f4820c6631ef5335e3488cd6a07f1d9c421503da07a198c584503d880a101c3188663151229145628b8f06de20cc81ac36f061a0f4c4f589e9195233cc498884f1f32396412283390a72083c06f85bf1b3a229c444894d11b6241c3738163051a0eba062c0c514850fee42888550b520fec65350298dc22c9a80fc47d09b134263a88d089eaf0aac1d748879ea225343878313110d3d4637286e311091df63408cca818b03140aec15d1721182e3768b8a82bb2b1c52387ca818b0574062877d16262ec47ab8af91ea22eb480f860a9eb7165c2cc88848c170394186836d1ea22eb47ad8339124633a448d8c6b124233048148d0d10ce2ddc33c85af0d8a356409b8b550216182c2fa5033817e044a814c403070a0db4627876716aa01346ac8f9104d9408e4918ce91242259c072804d08fa40866ac86c709b93d6e80f836d01ca0c3419d892319d2246c635892119820f347ad8d0d16ee0db41c2883f0c162d540268d5904da072c17a84489eb7100c1c2844108860bd40e582651d3e04da7a8c0e506da296456c8a9d061a0e7c6cc89eb13d227cc6798f5b18d626bc1228f7706720cec5cd83cd2052408c2018407080a1f4c8108f510faa072c5d18ba9088a1bb418383010f661d1c3cb873f205708041504f5796263d5c1b78f699f2e2eb27abcb131ed22eb47ab901f84321eea7abd01f1eae396280fcb131ed22eb44918c79123631ac3e0812915b22a741868f8f16ee1a042c98d0d0bbe178c7e78863129a101c20284591736155c8154f5796263da45d683cd14b22b6454e8f8f16ee1a042c9901f10ce28347ab87baa03f3e3c5bb85930736296456c8a9d0806110422182f5188a313c0a2875b06ce2e6c1208f5711fe09927b4ca5915b220cc4f58cf31eee2a740948f692066101420389e918d627cc4d78245203d3da641989eb19e63ddc12289f3135e27a4635903520511df60628f690ef940ee2c98b78a06f25344dc870ca00b0c8c19289da9ed340147b45019823a40da802d00520320dbc7da50398b5e40c412c85fb0d4e19d281bc60d097617da818c259098619d2815c8911166257c466811101be12b4813c47d0b89401680c830d1ed240147da883313d627c44f489f319e6330463589af188e09147bb833b01ca40c4813902b206640d62038405203f407c0e78f50a0670c3441989eb19e63ddc62389e918d627c4660886510ce1a14341902d204140c61868cf3188e40bc7ad803b007e09a2817c0a5015209b2816c2d305b60992812c2d717b94016186802d0432083c10a9025106627ac4f489f3130233cc63589af048a409c81590232052101c2028f51203e073c07290210faa198480288ab12f6171422988eea057286c53187cf151940a641989e918d6219c341868510ca27ac67982451262260410a820f043200b41868661201640144558bc112f61f5c16b88ef08a60ea419a85c4a04f288c05187cf1591409652b8ad70f9e2e62811c83313d231ac43188650d0a1a0c2029021a0162f027adccf319de0c3410c8fdf1eb5407e80588e4a0371d5462746238c46311280cc89320221f2a80bc47d0e25404e3058f86a02338645274fd58b5e329a78ec6231f0d38ce3e18a4a9b3f1bf414a87969997164c2f14245861a0f440738338818b05741228d9f018a2ec2476c1bb088919d600e8019008d031633a8b6716262eb466586810d061a1433c836f106627ac6798f9913e2330418680c516ee2c4c5d6836f16ce3c74679833b0fa62ddc5b385a90c623fbc57c80db11da2ea4377882b06460c944f0851d1c6523b65bb8ad9153a2d9c3eb8fd51782003c37488ed12f53c765898bad06de083410785a916263c747eacfef15f22b6454e87d7174622bc0468e17122223f45aa82f9048e14b6026826a818b2ddc5898bad16ce0dbc41989eb19e63e644f48c6b138e24c43188a5915b22a741868865080a2f047f78af9018a0cdc19c820f01b60384484888517b6140437385390f0503165bb8b671fde2be456c8a9d10ca10145e0840316262eb46798f99138e0dbc2d48a59061a0f441d183a117b6031419d80db0a5a2ea4377882b06460c944f0851d1f3613045d1452d8a5a1b9c80840c58b520c341068335018a3c765d486ef10560c8c19289e10922405a062c9c714b2296c56c8a9d0a5a20743739011174602d4062810b0bf63a5c26080488a5b1e14296878a99971a045bb86830d0a19e45898bad0b520dbc41989eb19e63e644f88cc119de296456c8a9d1736086474a83d11e3a1f4c4dd8ba917461bd44158e1716aa3fbc191832515f2278402684c1199609a278ecb7713d231ac4f88cc115b22a744328405115e24447f782f915f23cfc5aa8e17174519d65b38b13175a3c745cd8b6716260dbc41989e918d6219c202840710c627ac6798f9913e626bc4f8896719820c3480d9013067203647ea86752031242646e8909051a0ebc80ec0b902c519d65b385a914b22b6454e86310faa2f044578bdb11c619d27eac17f1fa9404e4338405080e0f44809501b8fa616a4589820d0676036480d8ba90dde27e43cb87210ba9406e3e98ad9153a1f545d188af0e8e1bb4488873f05f2)))) (q (q (ReplayFast.packedGroup 6 0x311c76b86671b3a22bc3418907041e183c146894f114a1dec2ce845710c628442ad857519ee39c47d74cf796be2d645a283851be11bae31890490cd21baa49acc451087180430d8aea8dd71bac50289af13f631ac48f8f77061a311c2028407108623de341854d0cce3dcc3644843923e0c347bb8c471782199c5ed46eb87a6247c72c820f061a0ce47bb8c47080a101c334884f0cce410c6ce8bdb111e241c47288c7039e03ac00280bd115e253c341860f075e24d449b89af142a33da307c779051907ce3188933135a28045078a971242246c4918be919821f04674860f03e6010401e803b14fa04e409d80d90d8a39c42f38a8083e7098c33383d3109e19a43188ee703e5098e0158029000204e20f9c8630f820f4c427879f0cce19a420284070c622294375854d0aae1b2427285a9080a101c1e981f3042a0ac47028faf0bce04bc13641f3861a367445588a711b623dc48b89cd05f21ebc10c81f31f5e179c2ef810d025e16740b18263111207c41d741f38c021734238826503e61c3a272cb63070a1392375c405080e22a45e088e10dd513963e9854916c21bd43a7873d10221e54421853b09ca163a773c405080e0c3434186810d8a22a45e08d0311c2233c5ed82ab075e058c8198ee68c1f183c824ca7d1f4229a2307c631152e246c500866707a6213c3348a0f126610142038e910c1e385443190490dd63e8451346eb8cce0f4c4278669080a101c1868bdb114a0aac3d683af02c6030c005800d0dd62532824c63114722ba482490519f1e2d62307c405080e0c341e986790d061a045e0860f20a2289c7c78a3c8c1f2ba43078b58952f280433383d3109e19a45078933080a101c1868c471cb23ddc19c8c532086083c6ce80d914fa0ebc4838e71051a2a043bb89e6894f2a5c500891f19c2215c4b284a6a0c3125c395505f823a054a82ec7d50519129e3348667094d2a5e334866720ae2a5c48f896510ae3384253505b94ca2d92253d057061a311c7bb888f118e0f4c19c80d917b6299c202840710662d9454c8b990b522f0434185d10baa11c424b8b530aea416406d804d209a129c26b505996ca03ac57b80bd016e180c2f18b74a0af0c341e98ad515723a542d48ac920a70294055883313d627c46798967067203642ea8471092e3fae26e8ab4952f0c3454b8feb005600a40008c47208f248c67481389fd72a5c50789330cce0f4c4278669080a101c318830d1fd600f4003803b153220cc4f589f319e633a47bb9043027622ac1d786c5121e218c3bb828c9fd718c4629892513ea24846608a0f12660f4c427879f0cce19a42028407073e20cc5b28a570b52414c43187d3114a2e9c7f582a50f5a2e643778a9f10561e5c1918325012e0a827f5ca0f10c61f4c499879f080a101c318830d1fd61bd43cb8283208e0eba829c405080e0c341e986790d062f04828cbdb05560ebc0ac8c8a98a7283c49986670cd21014203830d07a639647bb9043041e2f6c45583af1782243c341828d114a218a54bc6670cd2414454b8af714d2289c202840718a54146186868120a6414452a90559912311a829c041007a3a3c54c50518cce0f4c42786690c624122827c4970b99413672c8f772097083c5ea50498d0224cc2028407061a3a4470a8bdb1eee0aac48d83af0f82058c6bbc59f017e178a54bc6670cd210142038a9716ea28f45408c53906627ac6798f7717b62f043418e14952f100c1e985af18a635dc54c8a7d1d2a0e0c301811d151a0d8c1918325152e1732629ca5514723a543018383023a29241b18c53207b12442e64d778c6235dc81e41f383e6091a823cbdb1156223c47c8913139a23840b182f90f5e002c10c824704c9410e1868f770672223c05c88e102c540f620384050cd23a442d78a0f12660f4c427879f0cce100c318830d073e047481e88631c2a1f4c4528bdb1eee0aac3d6891b124a0ebc4a689f502c61b7c41980b516ca295c5d38b990c060e0c3cb8a9f1e5208041b34d778cce0f4c427866912661014203830d1d2240f470a8bdb055635dc1d74e15941e26b44728e15178140f620284070cf21a0c7f78bc116ca2f6c7a9cc891f313a4650789ad11c2236c45488e30d0638562a681cf0d91182e062860b0cc62e4a305c30d018a0f4c81e8663148a2b14584860b1c2a021c748836d15de3e3c5b685930d2641244334e91861a0f4c7488867141e283448f885712620ce453383ab01ca16fc5c481a915de178c8038b6c9d230c341e981ad0d260eac5b68933123e0ce453380e51712401c5774e158c162c243188e911c2a0dac7a94e15958a291418683d31c2a410c4324e15861a0f4c3eb82d7171a2e2c1d486f50e9e24cc49b891f140e3964533884f041a38545c44e918c162c245628a45151218c418683d31d220db45778f8f16da164c8239049941e28344a78ca91262213c1d4866b0cda1de40fa82ab1156243c14650479512291456283d310ca1564454808d115e23844879047109e19ac3368d9d0f5a3d82823c30d140227ec48f894f125e0eac1d481f50efe0a34031821502c6411606f833c9d230c341e98e910ab2410e5078a0d123e24c41228f77075619ac82188db1b393a4618683d3115222bc4708e91109e19ac3368d9d18973ddc1558c4b12353a461868a0113f6247c49790430755182e584830d07a6) (q (ReplayFast.packedGroup 6 0x3e145ed8c9d114d254636286810cf20c341e989a919ee029455e8fef1ce2254455280d9021639cc09d4cf78d8a1a04342867907a6213c50886670cd20c3450a888f000a00f401d8a8111c23fbc0b18a69075604ec46a8932993b410c4b988c519391bae318830d07a61bac50089fb11aa247c4978c6b188e39647bb833907560ea4686886510ce083c05c82d70d0a058c46f88e1118a233448680eb02260a343bf894f117e002454f80a7014a04ea375c631061a0f4c42786671422415c3758867141e283450988d5123e24c44d78c4706720eac5ed888f0172410c4b988c7193b02240d481a101d61b2409d804d0af11bae1e986790d021b1437589a99a0628f47f78a268dd7098450a8833153119fe318830d07a628e455c8a7d0cfe1bac1b68ae91f1e2d643408d0d141e283448f8857195224c4334884f0756199c4d48c4b9b3a223c45388db118e1d866bb80eb02c60cf40d4820f0bce178c22b88888dd729f455c8a390c620c341e986eb0cd22a7c4338a0f141a235448f893114ce0eac1c28b5f0cce410c41e81a9034204ec3b0804d16892a7e3418685061a0f4c50a8a0113f6247c4978c6b06720eac1d4886501b6337a50ac6830d0a0c341e9884f0cce28445ed88ab1782273450a8865141e283448f893120860eaa50ac30d07a61f5c16b83a90f5e24cc48f8a6694230c3462546eb957228e418683d30dd61a046868a0f123e215c7bb83390cd226ac33389ad9f3a03aa375d05115d119fe55c8a390c622d941b7883304c30c341e989eb13d233cc4988c6b0cd20eac43386670d0a410a0f9c60b018a07cc13086518ca22c42130c63104c20dac1b88405080e100c7108b0315c213942d48a6d145a28ac554830d07a619a442786670dd6218c5078a13123e215c4d78a05160a19fc4618bdb056a26b233fc8cb11ca2f040e7867e940b180c49b46eb8f3e19a457084e514da28b45158aab15521f4c4528b0f0dd62c144808bdb0f5a2c2c377879713f21c943a38b0c9203232c70a8bc110ae155c088c5e70bbe030408844e58cf21a047f78b0484c329b45158aa9080a101c18683d304c220cc4f589e913e632a4679893118d633a4334884f1cb20ce433382b501b63b9c4478d9d1156218c4708907139a22940b187af075e084c146426194da28ac55483d3106627ac4f489f3195233cc63589af0cd2213c72c8667056a23da0f9c60b018a07cc13084e506da0dac8248405080e0c341e98c45107a186c30b8843154a289c5738681120228044fd8a05123e215c63589af0cce19a447b8a11042a230c4d6c33d135603aa480c681144e2a942028407061a0f4c334884f0cce26b45ed8e15123e215c4808d051421240645589cd0d02229448087ae935b1eb47c144e583e60db45748f8f16b21a0455c8a3920921014203830d07a6139450089fb140a247c42b8c6b135e218c333866911ee085419e89ab01d6230446488af0222155c2f349ab816e167c2f148f797b623dc5e044e58d022ae451c9049080a101c1e98669109e199c3cf89a917b6232c4728e151782073c42b84e5142626bc33fc6c90cfe152c2cf81110bcd139655c8a3910c6229427249a98f5a3d9a3c1c8630fa62e843a886f50ab7204c39f879705c20c1c12c82a084c3031430581f306de2d941b68af7094e2b5454c8a5506d61014203830d07a6156c48f896510ae1e0c50289af0cce19a450a836f16ca16a413082191ffe0cf23c1c36b06de0db45b2855b10ae259448f8af7094e10142038403061a0f4c334884f0cce26b44d589a9126231ac3c18862935b0db41b78af715aa2a6452a8b65135a285630c8b531422230c5ed9059042a0cf2508c8e51782073c2ba86c8935b0dbc5b285a906da2bdc56a8a9914ae29541b5893716ea098410c87ad067a2f6c44788e51782231c0e780eb0b3e19fa130c36f16ca16a456a8a9914aa2e6482d904f01b217345a9833d08e208541308bdb09ba15d45e04937823a0d8c64e836706460c942e6845d008d1e0e1cf83d3109e1e7c333866916ca156c42b891f15ee129c56a8a9915ae295c52a8405080e100c18687d3114a2e9c3758b7512022e643c186ef0c321e5c3ca8aa3050627e428d83af0e5205642e58c8b0d7a07140eb814c920308643d6833d17b6223c5e088c70aae03ac05b85e68f072d942d48ad714ae2e6482d86ef153e03f407985cd0f2e277424c829500f11bae7f7811d0d561a9c1b18367104e0c8c3cb82e70ce9156e57b84a70b522b5454c8ad714aa101420384030c620c341e9839f1266280450786691c2a213c4318e910cce1e7c3e988a517b62e9c15587ad075e2e640ac81630dde2a7c645864b016a1e5c2b389dd04020a6c1b381190035129e33c86811fde2dd20f9c4a7080607cc05380a501522ae41c2883f1f4218045528abd0d023e144d688d5120204ec74f826a83e7100c31881f311aa24043758501007a00ec01f813b070a072c22382f504d514061e9830d123e0ce406d8ed71cb2083c7bb8c47080a101c2ad8a0313f6272c4978c6b0a02218c33390431b3a0ebc483905d115d14062028407061a0f4c341886111662f044448bdb121214043d386e70f05156e1e9830d123e0ce406d8ed701b2299c7bb8e59188e1014203884f0cce410c6ce88ab209a22bc4e686830ab60ebc49b8a1510c622943d7455b923e) (ReplayFast.packedGroup 6 0x2c9c377879713f229ec3924a138cf21a047f78b1c9423198c59049518a76163a305cfa7165109865578019003a006c4da4009818a002479e8009018a09840d48009018a0dbc1b689510ca62e0c30581a092a32dec5c78aef1f421dee32c8b5c8c173e8457641a9801203140d482619612194c58341a980120c3406283d303522dec130877b123624bc305477b84c21dec4218b5d061a0f4c72c833914ce083406c8b8912a227ec63588670eb63fdc7a6495196f60c341cf89f70f3e39c47a68b6d10ce166c507894f0dbe1c943a48b8a908719645bd477b96f62e3c1e9830d106618d64f589e91262182e63583ab0c6a219a130cf7b171e07cc13045778dda348a130cb8f04c214065008ce1184109861e98e59041e0c3419c8f77171e3a545bd8ac5148a2a241cf89f70a72197c455890f139a115c130904d1fe61eba22bc9eb1841098649888428353002406281a90cd2194c5208a85158209844198b8308ae246c4928c6b140e285443344578ca62b045428a410cd206842dd8a6716fa115c5768a9f10ce2834654895088af194c22b89fb18d634348038b6a88af194c2dd8950835306841cf8407080a06a44168457124224944b38a0713ee19a429c865314822a145608fa1070a2bb441f86011cc22dac026889917b6327222bc1a10352194c2dd8a8515822a5c7d0850115d906a632981a883ef169c2e941a9970636145608a85148232246c18c528343198c76740098c16002458a8b6903420dbc1b6877b175d0686305800916d216a458a8add14ba2e4c318830d018a0f4c0fb866903422ebc22b89211236248c4928967125e33a450383ab0752213c1558667111e238405f8fa115f6284c30b8b57009a04ec09c81cd203902fe0d480bf02c5115e5b481a1175e19a456e8aa114ba0c341e98e591eee0ce4533820f173a115c50089fb12ca24bc1d583a9017228442bb88ab208641344878087051a1b9c4a783850b3a355441f4a1196d21dee7d08afa88af0f4c186833901b219a456e8aa114ba213c3338e710ba217545bc861b0c2e11c457d8b5701b60134826859d095228447bb88ab121e3964107830d07560ea48218087035a183c6f141a199120f4c186833901b23ddc5b48e95173a19a456e8a5d0cce360c2ea88a71266125c46283ab10662d5c82180b913e606a40d080eb19d2013409d41f78c1600245b485a9162a2e4c318830d018a0f4c22b8baf0ef628044fd891f12ca24bc72c833914ce2e747d08afb0aee19a4186891f06722bec06d8b151cb2083c7bb8add1542297445d88ab209a0ebc48782d5051a1b9c4a7859d03ee2de22bbc0d9041a2da467b861716ae01342bb8d0108e21372680cfe7174933de2e98471092e40345ab477b96d22c542d48457175e18c41e98669109e199c3cf877b1242248c660896719d233dc15287a90f5a2eac5ce86ef0eb61c9411b81fd105533de5b48add154229745ed8fa115f6284c6aa861716ae01346258c9d05b20b441354c9d978215d62ba84ab09b5312e0d781a50275284e2e885cd142603642388b57009a4082509cf8717491dee56e8aa114ba0c3472c8f770672083c45580d9121e39c42e885d516f2186c30b847115f62d5c06d804d209a1674254877b11760ebc508c93312ca215c26b86c30bbd22ee0d590428ef70b54146860f0ef622ec41144579b0a0f4c334884f0cce32241e98b691d2a2e741868d8312662b745508a5d1cb23ddc19c820f114e22ac06c88c5121e1754238849710662d5c4f589f112ce210c075904d009a136422c845712f5210e05c80bd075e25ec16a860e8013182c31880c500122c245ae884306de0db45c789a99f422bba421cb5d158a29144218b8f070a313c41f8fa10c2e2bbc5a5804d126a280448f8a670eb62e2249ac30d07a6213c29c8899117e06240c68ed71a0204f245fc66f111e268244cc2151eee0ac444c826c908736141e98ac5148a0c3442784e5031a19fe644833889cb14e433789a500ce3ddc0f9c92513ea3082004c60b0c6203140f98009160616a433f84e510ce283c670882f0ca11d8600d89a289cb0dac3408b0509ca328c58844e586e21394570467f94562aa418683d30cd219fc4338a0f141a247c65489311cb20ce41d583a9054e07ac05c8667114e22ac44788f3121e238410f81631b76021c146467f8cd229b4554830d07a61a14341867f140227ec48f892f18d60ce41d583a910ca02e466f467f8d022c1434186850cf219a45368a2b15520c341e9884f0cce1b0c33f8833162218047388ff70b9a38a406c8471094a138c19c8b011242259c26a467f861a27ac4f48cf3126231ac72c83a910ca0ad48124009861a0f4c33f800906d60dbc1b684a710ce283c5068a13123e215c49889af07560ea46548631061a0f4c334884f0cce0aac3b09049188a186c4218f85144e312a3b0c63114aa2a6456a8af7114e223c46288e1117e1d845ba48bf95ae295c2d48fef140a1aac35384131cd91bae00d89dc894f1a0449a84a715ed002633f8631061a0f4c33486eb12a228044fd891f125e31ac6238e591eee0ce453383ab075234344328867041e02e416b868502c6237c47088c5121a03ac146877f129e22fc0048a9f157a2b2456687491fed2546334830d07a6213c3338a1112a2219c5078a0d1426235448f8931135e311c19c83ab0172))) (q (q (ReplayFast.packedGroup 6 0x218c1e783d106de101c18688c9132626ec8518e931be1264e20284071f1523ae3ec8862919327ac6798863079a0dbc203830d0aae232447582190676036442a8b771b4e2be2475c8eb099e215455188cb96ee41bc57c48c987a20dbc18689e90f8227ac67981110bbe232c467859f0b3a230c629888a8ce319c47dc4455919211547db9067158523ae4c98e931fa919c65078863139226641d083a3079e0f44202840713d627a44f98cf30f8233a433888eb20ba3ef444889d91cc220743ec85030a721e2282eca0f10c626641d183cd080e1f542a9863b0b22168c2d0905d01b2174484f505d87a20dbc18686c10676083c442811291d7166c2ef863b0aae14ac7de467190c60f44360909d0ce223ac5094e9390b63a4c3e18b7c9fab2e145cd905d16a919c64c983cd0ce20364851499396ce2aec51d8b5b16b21a547ea48ef848e0be413248c997462e6c8338b548ce31f544f5836f080e0c3436088c90ce225ea464c6c1214119c64f58cf3061a0cec10c820f07a2232400688ef132619c2850c9f319d20f4446480c1026e074447288eb92fa19c2464c9f319d20f4446486708227232c47281129193266c4d288c911d6044e08981d1026d42761e883cd06de1014203830d0d82427450988a911d2074485080d921462ece5d98b66a147299442a8b84a14327cc67489e90f8227ac679833b026e083c682509d93d21f0443187d50aae179c2ef810d0b22167484e909f96ce068c5b1509d86de1b044f58cf30ce2266c5ec820f20052fd60728d9917ea0ce2153c1eb054e0a3284dc1ef043d24de2d38936a133178c68b88329fcf3f9c5e0509781ca04e284ac8bf0d1a3ef2499c933141e0ea43bb8864a12727ac65483d3109e14e4679836f153e101c2028fbd0d1a40d42724da783c6369a848c405080e3ee432c9034a11f197432f8fbc9b4f0e0c6d3508d8b360dbc61089eb13d232a43e08c6b0bbe218c0c6865d208b12ac822494f8dc2253a845c1e30dad42262c98b02a10f138c22e849c9307039481348d5809a164c072836d061a260c46a891f129e171409c833b14f63ddc23c8453021a412a842c4650aca131263ac36d01ca11f463a4c7398e61712841c6a10d3a19d2840cbe9129541fe01d803f151a08641344cb581ca35623e6c7cd196941f68178219159141ee574907983c60e0c2215077806600dc2eb8a3aa0eb02bc05986dca0e7169c2e8507183a239ca837c1e30c1237aa836c041007a1792297c52f1f7941ae136906984d20b3c17c415f8c76057c0ad865717a9419e24b86ed0e9635747f481f90e7d419647481d0a0c715342aa84da8bbb177409d41f183e20a3282ec5a9209d2f263028bc89a070c8c68150598cd2199c6ce42db85a60b6c135505798ae3032828c2f905620f54427504984d609a415682f8a08b101420388911f7a27641ea87d920671ea442750258b9a408622f901d8a7a12722bbc74b0aed40563738888a01b12a47d3500791922f6425481109f5b26ac7d64fff81b217527fbc5a70bfe1732307c1f50c1d3f9e10c90451ea122ee455890f07a60c3445d4f8d8a7a192a6bec36d1af922ee61188bb1f193ebe2d385a91e993e9e2ce85de9f3b00ac016833c9f1b0ebc107828c9f07164c2ef4f7b86da29ec7bb8bda9ee73c843254f678aca14826f1cde30c853d4e3d987229e7b22145094ee78b6e3b56192882a9bcf1d1c3768de69d9f2e9c3708b989d3f33847dc4e9186461bf44154e73809a356409d80db02252fee1918bfa9cc314ac31d4e15809a13624ddc7d5137537c606c833b041a086480a8b9a9bc707043254da5809a24026aac25b0e89341608688850b3a25ec22c85de9a0709541b04d01832603240814cf7809a136c7c684dc99bf23240894c9d9fde2af2629c20f01d60cea54fc30d153d26ee10c89ba96531b94371853917a906b6186833907560ea406f81ad19bd2a7e1e88ed4952f129426d8ab4950f083c19d4a7b861a0f446d24a6f8b5e3f0a46ec36f10662fd412240c586de3d4a004c0c5001223745434a1587aa213c15583a89427101c2028bc091bb00247d388dc920315342ab84da91bb002446e8a0f19c220bc59448dd80122ca4062839f165a284458d8aad14e228bc5908afd12020dcc41989eb13e227a44f98ca919821f044d788dd10ce218c3348407080a1f4c3338a1317822f6c1ea884f0f3e1eb43d482b1056a2c8c5938f3f0dde1e5c58c89f90eba1c92509cb2d10c61f4c43384031642211c2a48cf90aae1f540e58b25164e1bd450983cd109e1e7c3cb82bd0802066c0ca8c8b142a1af404d81c51d2e0a8250ac6f50d56098412d87450bd62992509c6f5155e28c42228301060e09845098b1d0bce042c74b82a10f2e303c772851d02d6025407b819c942716a435581250c86322c74b851d02ea025246ecafd06e620cc4f88cc113d624c46798ca90c622ab45388a2f0cf21a143418681163a199c3348a1510ca284c5e088dd17b60f5442782ab07520eb418a816294270dcc5094a1586e616a45568a71145e10145e08bdb07aa213c3d687a905620ad45918b271e7e1bbc58c85ff14dd284e16982db164a09ac70b804d163124065948e2115c6284458d85a9155a29c45178a311642199c3348a1310ce218c2018407080a1f4c1c18a05163a24045ed83d5109e1e7c3d687a91646) (ReplayFast.packedGroup 6 0xc344a686df0f3e1f0420386c10e4a1c8c2488d3f01b2036c53285d1170616b434489dd0bbe079c0fc84a50e82266269fc92513ea3ee456a836d124633a4131804d0a7235640c481d111ca22645ed4c75809a248c674836d1ab204e40e5810b088a3a5c183823698a716442e885cd08e2036449289f5124633a4490896706da101c00486c111a6314c2ec8c7499bf16146a34c75809a0db46ac8139031207440608cdf11c5314e026836d1f72356409c8b750396176c69f86dc91a720cc5a943fba0ea16343ae84fb0dba206c40883fb0ada076c1808307003608da3ddc00920ea04a402a836d07420f4c201830d0d82308c7ce8f770672083410780d901b61eec46a8a6511a611547df85d1139323541b685a7139227a452dcc21174127263e08b4f009a2dc447789998d12177c02084a909562b3479e48ef86da2e0c56085011269115683a845491ab0db45b28ab914fa2d14026883313d627c44f490931952259c6358863126a369484748d38b2217423ddd075080616343ae84fb08aa0fee7df881b10221c94180856d0dde1fea1d0c30d00120e8c1fd898f16ce0e841e68c450c42181c30e8af916ee2d540728d7d0b26248c63c85c508fa1eea1d0c3fb131e2d9c1c28adb14b2296c56c8a9d08060c344cc844308820db40e581e1060e01e429280e5188a181c30e8b7716aa23542c98d591392283c469898119e625ec2e28d7d1ef60cec36f847d0742284c1068b9b18a61a44477498f8c2631121fdc3fb1c2640446b748878e9e293a297c4710b990fee18683fb188a187430386210806384c618852f149628a451f8a37043231d2297c85b17a207844c743fb988a184c7af43a3861a00241d18887079a0fec54e8ad914b22eb41b78fb913d627a467987c1066e0ce410780d90a5e2d9c5fa80df15f2187c30481e307062a8c5aa8b77029a164c0858ccb0bca1a442548f3c8a5f3ee44f48c6b13e2259c66089eb19e603141b7861515f229ec29743fb87f63ed26f6c36d1afa039448d892318f239cc40e85931bda2dd43028b529ce725342e28d6d08fa2e84408875116a5389660f8b52926f126470f43fb879a101c186836f1f72031474a89eb13d233cc3e08c47066e0ce410783fb11ba039406f8ac3151a292c5648acb15e2320430f860903c614942c58b4d16de1b646ce8679200d233e05580a51fd50fee1e6836f061a3ee44f58cf3066e083c62389e918d61f0474a839f15862d7c5468a4b15922b2c2fe861507f62dbc5788b7d119e232443148a9812602443fd8e24910f1014201830d10aa2a7456c8a59175a26641b78fb9018a27ac4f889e9130233cc4e38cc112ce31ac53d852f16ce03945fa888706760e845cd820f126e314c10688a898a71e7c3d98c53175114be52c8ad9153a101420386110bfa2d545bb804d0a5e12ac459808d11f6245c6f8c2f91fc514be26d84d90a9a14ba629c7d510c615443c348cf96be2df42fe868d8d122dba1d1c00907461a34201830d073e0dbc46783cd17ea314c56d8af900b3078c1c18447058610040cd86dd02ae163402c4c53861a0dbc1e68bf51d2a2b0c83a8af118a6078c682c58b0db9314e6408031006628a4621c1e30706055a561c7c310a1233e1b78403061a233c74a8bf5133230c44c9d07915e1233e1b78405079e221c42a8b9b1f7227ac67988ce91df218c3e988ef174524de7de8a130a6a3d6c2e248ef8e8e1cf4408872b0b1a162c22e849a919f100c4cc80e5061a0cec1068adb14b61154454cfbf1745115669581e108a9221e1b7830d0e02086441889eb13e227a46778cf31982311c19d907f01be1704443897b11f2244c37288ee87470e8c346ca5715ae1f2c5d645a3818e040a1d1c0090746168c5d946718b161b4a2d1c36f0b463a544dd8b9b10622b6454e867906de1014203830d0d8227ac4f98cf319d20ce406c8a65170a1a3434488a916ee233c47485a71fde174c57c849714f641c45aa45a386de10142038403061a0f341e883cf0b4619c449b8219106227ac4f88cf319820cec81788551332036c1868cf3067603645328b850d1a1a245098b771ea2169c6fe4937879a168c1b786c110aa2b6456d8b9b133204a402a88cb16aa013441889f113d227cc660896718d633a483188a9011a23a448b81d105f204f419a8f3e87470e8c3e7ca2301461f2c56c43a386de00241d18e95126e2d9c55d8a3b0f9e2d7a49bc40300120e7c4c989bb14b62b0c57c81e30706111c161840101fa1b7436b893714ca05442c281190d7d2b0e1b78e9517362b6c52c8a9d080a101c18686c1025201544658b55009a20c44f589f113d227cc67989670f8231ac6748a7b06720cdc431890101b2083c4548a65119e23a45c281d1119239ca4ddd07720ea1f2a4c9c403061a168c338899310aa266683c8af893273ee41b7830d13d627a467987c118d60ce419b886301b2083c85188c910aa41cc5bb48cb8b1a310a464c59b0bc6177c682855714250e8e18683cd0b4619c474f83a28ce30dbc82a45a390aa2a7222ac445101a1b721d1cfb908060f34338907b141e218c4cc83a3079e0f441b7830d13d633cc464845514263ef44618e610b4616840758a87110911563e9836f0faa154c31d85910b36115410c900288ab11542678aa31196216c3e18ac2919327ac6798cef08060f34338907b141e)) (q (ReplayFast.packedGroup 6 0x308c1068a5a83e710142038fb903e622ec062cfb913d633cc1b78ca9153e0c341e983391f3a213c06286c107f61404304861516b22ae453e8b4509ca424c846450187f63ee44f58ca907a6213c29c8cf306de2a7c18683391f3a03143608ae914d22a9457385fd212a13948468aea87f7187c3088ae883e70f4c7dc89eb1952213c3cf830d19e63e744f48c6b018a0dbc3608bf511aa1634308875d10222ae453e87d32126218a02cc1f300120e7c1d0884708aa41d41e9840307f6016446443fb83e60e8400487830f7507ce004839f0742211c22a907508060fec0f9805915ed07ce1d088dd06de0fec004839f0742211c22a840311a62a8c477850103e526660f1815691df2ba41c181e3088e055c161891083e70dbc0f988ee9223066c20048ef87a6213c3cf836f061a3e746118339041a03647df85d114ca169c5a78c431c25234e00483d3061a16346298a01123e0ce406c88cb11a62ba2465c4970bad0fee00483a120ea0f4c2028407061a1b04094836d00aa232c5fa80e51afa2a6456a891b124624943e08ce9140e0fec32c866d16a62e0c6ac81cb03a21b5c47186790d2a22bc5ba84ab1f05232e00483a108aa41d4094805506da0f4c18688ef16ca232c5a98911140227ec48f885718460ce410780d901b629945c18a55126a41cc5ba493598d6166c344894d1332218c2ef86df0e8e2f8a488d075025201545b288cb12220f4c427879f073e211c094840317423efc16282370802007c74b81991e121b5a477c00907421b0447788d49223169c1e98847073e213c3cf85d10b9a066c0818401018e0b142fa85f71f7e1a7469748d59222031451c88d491df002483a812900aa0db46c283fb87a60024427879f07f511561d083d3080a0c34004845511de34fc1b68bf51afa24d45cc81f1924a07c4503858d109e1e7c6f64d3f880639cc20284071f7222ee69f861f117534fe4f58659061a0f4c6798f9d14d22a9481a493587a6101c18686c106da2fd40728d7d1236248c4928c79140e213c335879f126a27366358ad515321c04267858d0c0a1d745ba88110b261f4c2e2894d10c6114c241869112a6284a477c45507420f4c2018009139a23bc3c1c3d3080a0c341cf836d17ea35f448d892503e231ac503858d109e3ccc3cf86d30cf21e0a4e6c455080600244e68e730742237669f88bb86de0f4c2028407061a30844f589f1018a23746548cf31262259c4278f9d0672196433585bf0b8625ec467904311761de41d74d3f86de0e846c28c53801241d42c683d3109e1e7c36e81e300aa0fea4e6c45507420f4c203830d00121b04094836d17ea03946be8ad7124a0154503884f0f3e0fec49acd3f16a51dce24d872a88ab0e841e9800908aa1dcc3bf88c90c2a2d941b789cc91932bdc578889986de3a523bfc3d3080a0c34360836d139a18442fe81f114ce3e747bb833917322a345648b4d16de3ee402689eb212632a484689348ee70f4c201830d0d821dcc83d8c531ce6185430885fd1f7203145348a27154a2b9c57589eb212632a4679884f06722a7c84684e48ee70f4c18686c106da1dcc5b28ab914fa28e47dc80c5212627ac4f488d5195233cc3e08c6b0c0a213c53d8c2310c62d64272820f11911dce1b683d30d8218442fe891116a62dd4026877f124a281c42788990ee531d63ed873e8ee7249450383d3109e14e43cf891b18d62b5454c8a550e02100c1868ba11f7e31d407088bf0ee6166c4a6477f86da0f4c186833901b60c341e9833901b2308c107820d14b6213c4fd89c918d624bc56a8a9915ae295c52a84030f6634ac5d381e1088a067440681590db20ebc33c88630faa1dfc509894d0b3a221252dc79f13933efc5d0491186da0f4c2028407061a3ee406289eb13e227a46548cf312ce31ac4278f9d14f6308c19c879f0a72083410780db1f7e2d3c026891110c6418c52d85910b52272252dc30d07a63ee44f58cf306720364654884f0a723e744f88967018a175482984711f7a010426c49119b4a3fea22ac00907420f4c20184550f7623be4c98c531d2a39ca3ddc00907420f4c202840306da27343dd88ef03e30db41e9830d1242246c4928cc1125e281c4fa884f0a72308452a8ad516a62e6402682191b761eb4134826d20a22444489890717b6060c0f883ae91df0f4c1b689cd061a1b045338f9d1eee0ce45cc8a8d15922d3406c8c21009a29942e888ef2126169c8468b6e939b2d9474a8b5e8f7716341b683d30da619e43dd891b124a31ac50389f510c6213c3e9879f10221d4452d47bb86da04a41e9830d14ce0ce406c85d70ba212242d385ad1e12269c74b8b9488ab00241d084030f7641ec4e68d4718a639cc61089eb19e61152739d07915ed314e1b5836f0886078c57b4455861a0f4c7ce840318a611546118339041a036453285d1104a169c3928e1303c6111440786dc9c272bdc5348aa515da2bac344908c9a8f41e45734c53806600dc2eb49cd8b1a41d4465805511a7078c36e47bba0ee0db43dd892513ea234c4198b6491a7002483a812900aa0e843dd8925140e0f4c427879f07f627d41b686c118a6234c6a385a70ba203641e98925140e213c2038d3e8ee714e44559095139a218c3b987ae9a8f0f4c4928a07109e27d47dc8d471adf1d1c5d04d47924a27d47dc8b7506da248c67482631236) (ReplayFast.packedGroup 6 0x40444ee830b1052209c01b80351cba28ec80189e110f220cc4f589e9130232a467990470e52292c3818a2d071a0e5c4da89b31dae19ac82247039496005c00a80132022277443c836b106627a44f58cf3130233bc1858db3129a351c336866b0dca1b8c1b5830b1446286c013884d0f5a1c143818d9d066e17145ec8a3101ba0e3c5144db3802e0054009901113ba21e441989eb19de20745118a1b004e19ac33685bd0e161c3c3d682111b65411e00b80150026209c01b8035208e292c39390518e8e26c2823c017002a004c80889dd13c221e41b5879f1dde20cc4f58ca9031e19ac4f48cf3130233bc18590451a8e268a822c36b1446286c00b8015004e004c1c68397136a26cc3dd80e51b3a0cec1098f9f129a1c1c2e24d478616351c5ff82192087170c19d5003802e0054009901113ba17044828851136a1e7c3e187b51496294c1c09003134540d63708bbca0471f6c6844fb7906627722e0c017002a004c4148037006617042ea89e29d97105c0098017002a21c4719c7e3136117062e08a5f1c66105c43888730fd61fa44008ecb014138ce4288e329d0f105c6574e339c66209c01b80350e52292c2e08a5f002a004c00b8319136a40444ee807100de3a1c1b78a2d06120c8420b840108813a1e00b8015002640444ee830b106a27ac679833704323a1a719c5c114be00540098017063226d41e6885313c20f4c4ce84111d0221c443984430fd206ec05045c1802e0054009901113ba0c644da830b104e00dc01a85c110f227847db89a306de38cc394885314960f3410c900798560cda719c017002a004c80889dd0f3e1ed45298e3320070dbc7f6c2191fd71b847f3cc670e193ede00b80150026384a2e0c017002a004c80889dd063226d42e0836f1d0f28b4709ce871ca5170600a8013002e384c2e08e878ea626c22e0c0150026005c18c89b51f6e27ac6798ca90616209c01b8035134617041e683370432292c394879f0f86213c4f045c1802a004c00b8319136a3edc4f58e13134617044f98ce919e60c2c22481cb1d0e26cc0728d59067626dc10c875d14953a1e00a8013002e0c644da8fb713d6384c4d185c1089221747f345c199e632a46778017002a004c18588271446286c01b8027006a202c3948a4b04320cdc19d83cd01be039c2e0885313c21eec4bd877f0dc62f643358d9c9c2700540098017063226d47db89eb19e60c2c413803300623a1c5258e531346086419b833b079a03945148e1303c6110c1ae814c9c27005c00a801310ba384c4da4fe783c6384e0d48e129fab1f9439f4e53806200d47294fb7802e00540099011105e27726dfc2191b7e20c27dac6a501413e766658a3e98a71fac6294f8b8dc61b945ec4f758432408c19d4c73843231ca45ec5990b2e22f27abc6791e7b354c52f4c7388fa307c19d881d18e53cce43886b30d6210640504e9f806600c482f4e93903a1712739c7ad0dc61b945ea4e5386120a02709c321133937b6823833a9a8f0c645184d3f993e293a1adc35b0e89314e3f480a098371d3c4d84be388fe11dc5ea4bd38ace192a52dc0330062075c08c814c940f17f483949bf843626fa008c7c1129a17942f18311061e11342aa8010939b03fc1a649bb80ea01cc3e8499b8ece13f24c3c3ef07e23dd403c493582e2192a491c59301ca261c2e244cd88ba133248fc3c5057a0f2a484c2330e4914be36f88250a5e1c2a477c9bd123e238e38688dd903e0cda46ac4210785234e840870a91932b1c00d801913bd22f61098bd291771bd472947bb87b21e0e3d6884e8eff1b94187897a8a4f0dfc1b04455871e32b21fdc6f70df227521d0c59d095217920f9c253071209f20f8c0db06220ce2062cf43183502fe1b6830d0b1a02fc0f980e503e20864062833a83e307c45cc41f38b1a0db406281f3079a396410c89bb17350316062891a83e7163442a81f2817f163483a875d09fa00dc24a80bf03e72eb40f8cfb913d2031663588670cf21b4a05fc7c31fd901661d083d3108e10142038403061a00241cf845500b202fc0628a5514ae2b5c54c8ad5173208640f888c90c3e182430a81e307062a8c5a98b65088e11f416183010802066c0a6810b023204541fd85011372246c2a48fe70e1d07c60628b9907a61014186836d0efe07c453340c587a622645248a8d159242443bf80c4817f0e7c423840303e6295c56b80bf15ee187c304861503c60e0c5518b65088e0b0c18084010336053408c81150cb22e0c28085850d2e3bfa280c01b003a01121fdcb6516ea164c3e0894d0bc6179436f8679094a3bfc5d0880f100e1cf205fcad514aa0f4c203830d0d820db41fd80e51afa246c4918925125e31e46748a07109e1964335866d0f3e27345a9804d1ab204e40e888e311ca236c5ed80bf1ead0fee1b68ad5153229541e98405080e0c343608b650c2217f45a98b75009a0fec50089fb123e259442b892f18d6308c7bb833914f6083c06c80db126a2e0c2d485d508e2139426b854d14263ef448488850a4e167437388bc89cb12a42558f3c87f701341b68ad5153229541e98405080e0c34427853907f6246c491892f0f8231ac67484e51ab204ec07085010b361a242ef904510c5140629c866f117e266c15588db017e0eba272c18903a2238c47288af12fa1a442558ed10cdd0fee1e9884f06da))))) (q (q (q (ReplayFast.packedGroup 6 0x400c0898a3f0352293c78889b514fe278442a83cd07ce28d474a842a94ff005400980172146292c51b89dd200620dc4f589e91e2226d42c98cf314fe2ca451a830d1846351c382894c9653102c83c4a7f908e428c5259003106e27ac4c0847d0b26171400a8013002e26d406f818d195233bc038806f079a1004427840b1e0a1eb44d18219165106a64cc8a3b2146292c51b847d002e005400990f913ba400c41b89eb1302044c51f85930b8a0d5401980351366039486b4113946e266451d81a9002e005400990f913ba0d54019803514fe3a7c4d98ead14be22f486b8a470bb2428c525847d200620dc4f58981002e005400980e5022617140858595216d22f68518a4b08fa400c41b89eb130233bc5118a1b002e005401380130cc6278482289b501ca3a4c2e285390cca207445e8c1e9d5b0d54037841706c60d840928cfb03ca21c422382731b6533ee20b8cfa94ff28dc4cc8a3b002e005400990f913ba0d5453f8363021604744d9862f0d823ab467d8a5e9d5b17641aa8033006a044c86b4cbd85de42ca089d0a3149611f4801883713e633a44f48c6b13d626046778a23004e039474985c5026e14e440e8599034a062460f811304362f6a53fd0a3149628dc51d847d2006005c00a801313ba20dc4f48c6b13d6260403784030816104c20a841702f6028452f88670cf229fc4f09045136a32f473a8996997b165433e85c5148e03943048a2894ff400c41b89eb19de428c00b801500263c5465e8659132d266680181a9002e005400990f913ba20dc4f48c6b133239e42fe8a4714fe100c20b8a5f10ce19f487d4a7f9cf217f400b8013002a43d4788835500de0d8c1b081250bda07944398a7f13c239740be89e5146a3ab40044a7f802e00540098a7e93333c448018017002a004c87c89dd106e27a463583551e7a266487e810b21ba0d8a87ecf3d1332291c52d8017002a004c87c89dd147e400c41b89e90f820d5487f8a5f082e0d8486f90fd132d266630a8998a1fb105c43986ad0142096c5274f3d802e005400990f913ba28fc801883713d21f0487e810b1e123cf487fc017002a004c87d90eb8b3643aa87ec017002a004c87c89dd200620dc4f48c6b06aa0d8c201841714be438c87dce5d132d43e644381a8a1ef0054009812701361d3c12e50f386aa004c831c36106ca10540934c73843231cc40f8c1e835306a441e8a568353418c1aa8033006a435c51b90032146292c41b89e90f8227c44b38cc113d633cc6548cef002e0054009821921de43cc23e847b13c606a43868a4f0dc243dc4ea87bb21f21ed44f041a9a146292c10c825f06aa1e7c52781a906c60d84120825b04ca0bd477d8447036e02820d4c32b0816104c20a8417146a028452f87e521d206a287cca37002e1f6c37a88bb0e7e0904132826905ea013474690f5145143de8518a4b1446286c00b8015004e004c40e881f0dca1b8419b833b149e27540c588bb1b3a12945ec80db016e28a42f2802521eb180c74f50f3a146292c10c8017002a004c5ff870f0f3e1b7c3708a4f13aa1f6c45d873f094a090426a826521e315cc17a8814a1df11d4371870ea1db286c0138311061e2f625efc10b17bd43ae34485e2a1d31614408457b8a9a15ea873c355084221c41b0887305de3ed2872c10b08060d8a871c68910cd43868018836a1bf166c33d85e2a1bb105c86cc40b146a291c86c80089b6700546d990c8a0f715bc050500386d6400c83d8a56a1b719e44394f1186aa3c420f9c75703e543661aa8017002a004c201841714be3434012811d06ca094c4d8442b945a10ac00b8013002a0d5474c89b0885700c401a842d08560d7c13b5003802e005400990031361435e1a78a30a1ab1d4c129827ca0070dac8018a2d0ea6394a869c5930bc9434630f8998a19f190c2b78794834b06940d38866a19b0e0c08e8cce99e304743048cf0a1970bb412e50c985de09726dbc355006600d46db50a3806e00d485150c78706078c21f50c584ba0da2861c3cd07ce396451a50c186aa00cc01a90bf86f20d3a801c35506d60dbc80150bd81ca26ca85dc54b0af53a4e23e8e931b2542e6351886e9f6b1a8c7da50b799e2265a45ac0df116907de30181f6a16b0a741e54db38fee36ca859c2e70f2d42c614e84230795412e10a904aa15f1a4425585dea15b1b8c4444b299446286c013871316521c3a855c13703961b5a7bac0e51ee941c63109070a1531da472950a78fce0b9c39f4f159496005c00a801314a61e8478a50a58faa22ba851ca4f0e8e3572850c013002a005c6de89e0a13f1eac29a8bfea13b20cc84acd170bc9424e01b80310b1a181427e50918b521752847c0e51446009c2e2818f0a6a42361ef888f12754206383897aa0ef004c00b801513c6185483b4e798b4e39e283dc887107941c61cd8998835b06b445f4999806600c44cc50678c422662831ce531459154e2a9844f889e142282fc301088910ae0198031085e10ac0a64a7f94fe39762d48e5ca0bb223c49d83dca0ab1a944395053929a27a2823c41107ce0f0a822c355006600d41fb8350a0073c445184f9d87c20f0a76cc10b023a3e72719c4071db10ede1db82a09b671fe40504d4787a63bba381c24f08260d9a2e0c29d0f2d0d562e08017002a004c3818a5f1c660d5443847038b820dac00b80150026) (q (ReplayFast.packedGroup 6 0x27a444587c1134214e48758672910f004443e8a2c84e709cc5148887071528b62158a5e84e7005400980171b6e26d48518a4b1332164c0728c7f13460db465e407181ca32f2037c013002a005c4f089990022428c525806f14be21e443d8a57148e263c1c290a920e228ec78889a31366164c4da836d01ca32f44db861d207d01be1398a47082e004c00a801713c2428c52590c1136a28b44ee806f06d60e044d18219106a27ac6798c23133a3a047da887280df09cc5238417133217641aa807100de004c1b190e70802110c83c81b7024d28b64cc85d906aa0e148388c4f21520d8487b836284e7105c0098015002e2784008835510fe295c1c290a906c209cc1b149998026005c00a80251332291c008901113ba21f452f8d530d66314c7994999802e00540098999145a0e047094999802e004c00a803120de26cc00890a31496097c69f89dd06e6266452f88791ca6278441a85fd0c0a41144f58a3b146e26d46778db381ca31ca4ccc69f082e36cc4cc8c5310e9394e00b8013002a00c483789b306e6428c5258011006621e44f08835208a41cc4f589b5147633bc4c08cf30432039419d833f103e2084186870d056e423a6d9c69f190934fe3038d3e817f1da44224011817e00441c18a28949f1bd43f885c094631fb44384011817e00441bc8a3087fb01347fa90bb09b1004600b8015002636cc4f18011149e28048518a4b043602fc8018017002a004c1c2838113ba268c41b89eb13e233cc6608f99133a0ff43dd89e087fb102c1aa806f002639741f389e502fa06f40da836904820ff41324a4f817e400c00b8015002633841c28fb6947f06f40934a23837a05f2429c7ff0db10d263a98d108023004c00b80152146292c52780bf2006288c50d8027070a0e044ee89a3043220dc4f589f113d233bc6548cf319820d2419f83371cb2038440f8821133a1c34387879f0a6e367487690ef136e214c6dd89d50dea1f6c3a88d090e7e28fc1208011025a09a2429c015002e004c4f083e710a50d268018017002a004c05f838513ba428c5258381134620dc4f58cf30432394c19d80e101b60d2273ccbdb114e244c4aa8481009a41a479f4349a006005c00a8013017e0e144ee8381134620dc4f58cef1cf20d248518a4b0432288c50d802717fe1c3437286e3111214d44534e79a006005c00a8013017e0e144ee90a314960e044d1883713d633bc10c8a231436009c426870d0dca1b8c84f8bd49ca70f348018017002a004c05f838513ba428c5258381134620dc4f58cef0432207c386879f109a214e00a80170026214c4f04db3a146292c05f9003002e005400980e5070a0e044ee89a3043220dc4f58cef130233cc19d833f103e2084186870d056e21348474cbd88fa31dc6394b298b3619ec2ef4a7f88fa385252dc58d09e926661aa80150136049486245818d1e219a1d1c12506d10d261e690a085a7105c86d411387b6038419f40bf86aa02fc52f841706c60d84089827390e221cc0e28db2822709cc08940bf822602fc139c76b1ca502fe00b80150026268c08980bf0ea226c20d4ccbd04b902fe0d489f1017e044c87083a2835302fc089900306aa005c00a801304e6188c4ee81a9106626744f589e908160d246548c6b06c226d412082d321a2291a139ccc1017e044c80190a314960d5400b8015002616044ce840b199e0d84120827313ba43844f589e9195231ac1a489b504320b4c1328a4705ea424c09381db088d0d261aa8033006a0f841a442d3a146292c6608be91446009c10c909f0f7619a413288ab122e0be416982d11819160605f811303520e8e52b8273a07e185c30e8a3b0cc6291a0d4c0bf2146292c801883313d633cc5338f11146102fe08990032146292c0188017002a004c4f09045136a10ac52f8273107a277441989eb13d233cc63587c1035226cc2c08a35061a394c4d1800904320e8c05f833b0c22039451d4581802e00540098273107a2774801842b14be20cc4f48c6b0f8206a44f98ce913d6102c66789e507ce06f42c08eb5088509ce08982730ece295a139c42b14be41140899003106e27a463587c1035226645238a5b04e6102c51a876b001109ce03781e50856005c0098015136641144da835506c60d840938a7f146a09cc4f185ff1cf129fe1f3844284e70c340048bf504e6382252dc42b14be0d5420a83630216049451f90ff0efa28ea215c355082e354c21581c506c52666801883713d231ac3e081a913e633a44f590a3149600540098017208a26d41aa8581082a076c1b08443088e0f341f38273146a3a544d14581802e004c00a89b319e626048518a4b208a26d408990030b0218443028a3b147e049c2c980e5199e171451a830d21020cea2c0c017002600544d99045136a044c8018355006626642c083630216049c8398a3b01ca42aa2c0c4130142160436949998cf22664201886693330d5401b803100260d8c1b081270be21a7427a80a10d9e22f617084468353044c52d842b21a206a2215c355082e354c1b0887105de41ea0d4ca47002a004c00b904506aa297c86c83630216047451f90eb0efa265c72e89e28227400c0198031002e00540098a3721f2277441b89e90f82266451d8113147e06a45238625117a28a40a9810b1db21df47ab41a9933228ec8518a4b002e005400990f913ba) (ReplayFast.packedGroup 6 0x2214466821302221c3c1b88471002a03642e743179f4e2b3c565882f13d231ac7188c4113d60c5c55b8dd50f82219c43182dd0fa606bc6798a63014602440478a21012642bc2ef88b3094a12a4603874504c2094c3bf8aab11120dbc10c80b706220cea603cfa7105e27a46358e311baa219c2018aaf8216325a272c10b08fa38ec55788670806325a18bcdd50216310455b8acf1f4e298c0518a2100da1b7c41286ed0dee301c565849d016a38c42e6882f157627ac4f4859308fa33bc4c08c6b0f82177c4bd8e3b0e1e219c25481ed09ca222c18b4ce59baa042c6208ab7159e3e9c05980b100da393441989eb13d233bc6358ce50dbe209437686f71596127471885cd10c62aec3e990031b2533966208ab71f4e2b3c6ea810b1c9a20cc4f48c6b0f8227c44b38cc113d626042ec80931fda2b2c71890111576218c3e9873d098a16ac67250118216298c05780ad014628842c9847d0bbe171425284a901b206344d5814f154e04b426e85310e8209041298aab004e09a27f6cc411f4e2b3c6ea810b1c9a20cc4f48c6b0f8238c443187d31fda2aec2c98ebf0bbd3fb67f68ffd8b5640f27f6c5d90126131439e4e3b815e02b42c985c501b2039471d4e4d815e02b47fe4dd59baa2aec7d3882f0b2627a43e08e310bc537567268c41159e3e9c71890110bc6179c2c8881d0b3e12947f689ed0fa64074129873d15561bb46ea501d8fa61d0a808c96f13e63fb2726cacf0e8e31045678fa71c6220bc4f487c10bce178c6658591103a167c55d8e4d1bab3e9c41789e918d638c443389eb19de37542e64e3f86de38fa6eacab71596298c0518a2100da11c424e870f08c608641088aaf09ca2acc18d882a98832b3c3a88c411c622b2c5678fa7016602c4056806d09f613f4252845d08e212846ea883313d627a46778c6b0f82177c40e88630fa61c2c801c79f102938c605980af2005375605880af015a0244047809306d63754553815502ae031c07f899504b2098413f836f155531065678fa7016602bc056874b188213ec27e8abb094a11c42c99011131a25bc4c089f30b8a20cc06c836b1baa38c2808c593016602bc2ef90038cf21a0436a8ac69ffb0dac0aa8dd5154d3fb67d3882e9f6f06bc4594fb581fe17427d8c70f103e0cea266c4fb099a13f27d3c87d20ea2b1a3dec7bd091e1e542b6846e9f27102c7ab819317993d5e1bc834c9e7b0c244094f3997764072799c36521960d8a798c29f0f353c561a7834b03363c52797c31b06960fa61f483eb00f13ca618e86f3069e0d2c39287270336151478ac2c900f13c4616e86810efa164c0d78f930bbd3c36340887d10c6177c2ab84ac9dcb169c7fe46558de61ca22d0c5a10ca93b660c8817c9d971f9434e857082c318ec0d5818302c13ab62c686110da53a7e3a98e9d84a21cfa6e3c7ab1b8d24fe1e983d9081224fc6ce4e958ff239ea745c309103539762c686dc939f00bc01687128f5f019c4e787ae9ca71c1446e4e1381f204040be4bd38b522f4c6454db781a23c2269fcaa70036007400c89b29a5720a48314ca78b2a225a641c34f019a28ea4c3c44d1f4d00460088986818b00440624c818022420a280c0110a011f3600887cc98cf00446534a0580222812629c011206119d600886749833004481c4be180223ce25eac0111e612f460088e9c812f004404b4a7380223c3252fc0111e5d02560088094808b0044022409980220262023c011008d295e0088f28809300440244a53802229ca525c0111a55291e0088ee4947700447454a3780222f4251ac01119011f2e00887ca945b004460c4079802201e2514c01117c11efe00887be93cb151424e49998d12218a443c6190205155629e851e876f0af41db442b802226543e54355832a05ea139c2bb054102860cb844480df1bd43a240378b1a1d4427b40318bca15542f14027842e08445ea40178702102c782401584260c3c19d401387020d9a008c0150026005c4d880270022406c52b401193323b2c52f802700de00448518a4b06aa00dc0188017002a004c43e8a470b1a1d4482284f709fa26d425c86110c3e28ec4d9859306e209cc3f387db0e76028452984150dc20da45de81bd061a27944ce4273802a004c00b806f1d96297c0089045136a21f45238027006200dc2c684fd0c3e26cc1b890a314963a8c40883090f3e1ed44d18fed14a5009e0098017002a01bc8518a4b208a26d4013836b070a0e044ee89a3106a08644f58cf321862152013c013002e005401389e304e641dc7d08a47110e2772139c0150026005c0379045136a26cc21589dd06e209ca215c9990bb20d5400a90a9107a43cc87b83630e9e432a139c017002600548518a4b00de41144da8999004e278c72e89970b3620d44f5885510a20f9c3da8a3514a60c347d84027946e428c5258017002a004c13989dd133211f42c9806f004e0dac41a89eb130217148228383217a26d2013c017002a004c13989dd110e428c525899908fa164c0379045085626d452f80271366286e1b8803581ca20d4019cc830b89009e00a8013002e01bc82289b5148e09cc4ee80330062078c0a6810b006a268c1b78c67004d00d60188035061209dc1af8446804f428c5258017002a004c13989dd133211f42c9806f108e286c013821906de2ffc8778c1f197a20d437280df01ce))) (q (q (ReplayFast.packedGroup 6 0xdac0368ac7062e180c55f86811c9a27a43e08619156e40340948c6b13e2259c43e8a6314422f64442889f009e15d47bc8adb1a1a298c05880af0146100c5098dc9087d3de672689eb1952024c048808f112a09840368ac711262b5c43e80a314421eec82c4e0980da2b1c4498ad710fa024c048808f112a098472689e9062e180c55f86810f82186455b900d1e3616ec09483831c113c6e0368ac70d021f046358a63014628844108311061e34344318bef0bc6222416e8fb69c1301b456386811c9a27a43e089eb19e6024c048808f112a09844498ad710fa217438080b1015e3c6c6dc8aab0012086455983370816382278dc0930122023c1308a6300d62884106823d066e0cec0f3818b1f590c5e4498ad7015e02b418b8deb157d225644a8abb120a2b6c0368ac70212024404780930ca63d942d48e428f070f543c1489580da241444a8ada9c9b224c56b806d158e21f44174e3f9f4232840814e3d8042040a71dc6171f0d38c6084882a9c3708e41a54e0f8b523d92293c3190a4d38361908e038b5e20aa6fccd07181937de3d086e11b761c341e68dd5841a0d2a6d4c1f904712b4e23284c68d7f19e470e45db94c6028c03040b3803e05ea036cad300da2aec2ed8adb016602c405790750db2184c33c8ad70d7e1a6456f882f13d627a46548c6b10c6219c3e98403102e11143cf8eae8d7f01b455d90750bfa023c04980b3015e1b646fc86be95a701b455d85db15b641d43098ad710f237e456f406d8bb62b6c569806d15be36a443c90750c422b5a6e8c8671b9b06bc2f14da98bb62b6c56990750c422b5c30f806d15be20bc4f48c6b0c1216ec05980b1015e3bfc33c886708062b3c22284471c960f341b58eee9b431f4c2018c0c99ab0d8c7bc836680db176c05980b100d601b466a8acf0fc61d1c40b87d119cb105c5184ad38b76176c56d80b115a61764672907511262b5c315887915be2b3c3a887e31d45365e3a4883c99cb02cc05786d91b2e2b7c2ed8ce515b5365e83a8ad30bb216ec05980b1015e1b6433c8d9710c61f4c40c8dcd1c1a18aa6cbca0f19c2224c4178ad69aff16d44154cd7821e1a4c2f14c2787023a625f7c7c118d6335a5dbc5b717dd2b4e55f85db15b602cc0578091011e024c36c86951bed227608283509103147432145db816602bc05690750db219e4428879f11262b5c2ed836b184e2a9c304861f0c2a2afc55b8abb0b261f0c3da8acb11023c6c23e814d0e26042c44e89b88bb72b0c42a8da911262b5c5658855079a21443cf9075106a27ac6778cf311c61ed4440452f8e9a2eda27acc6d10c904266d0907502122aec6cb8acb09ea2adc23e889315ae14bc56d85db0dbe35fc41b89eb19de2b4a6bfc52f15b60dac56786f91b2e176c05880af00d635fc4828447047a102c6c48009156513d66d08acf00da365c0848c41016602b427e872d09e9368656786f51b2e2b2c440889315ae176c36f8dc10a5e374456d4d9188fa26526adc34f018e28ea699c37117ea0394699427586d209d41b14ad39ba21c2a084c10908e2224c56b8d97159614bc56d85db0dbe21443cf8d90932b20bc5fb870e8213365c565852f15b620942ea85cd1f020422297c89315ae176c69d806d104a356c6ea8abb0b9a14bc6cb8c071596118c2388da10dbe024404780930e1e1c2c3d08ad30dea1bf44ca80c701f217d41308e3d0432383a6fbc6591ec9375629780af0166356c36a88949b4314bc05780b31ab61b5456388250ba237626bac7a10e19356e6cb8d751ab5361e67983db031a0cfa6adcacb11262b5c2ed86df1ab514be4498ad70bb61b7c2978d9715962b3c37a8d5b95a622043d08dc08bd7209c1c083628a5f14bc55b889315ae356c56f8317157e19e42ed88250dbe024c2f589eb13d233bc63588630fa6361c2e68abb1b2e2b2c6c987a115a61bd437e86fb098e265409185f69b2f1bb45674d87816602c40368c070e2a1c6440a45eb91262b5c2ed882e8a5f35d46ad80b301620244049852f15961bb43ae85eb1b2d14be83a8ac71aea2b4c3d08d870a5e37626c3c89315ae176c69d4d758dea2b3a6adc8471ab635d456745eb816602b4378875d0e3213dc27e85eb1e4d35d6035806d0dea1bb43e84d5b816602c46fb881699cb024404780930cc6196456386991ec9310623184a0985b05e43254c0788c612722edc5db1c3522a623189e48bb7176c56d8c07185a1bb437788a8985b301c56f887d158e3e9c2ed8adb0dbe02440478093159621544288905079a0f9c3cf87b504c22acc4408c41138630b44928abf1cb218241b88aa698831b7c3864c2d861a26e44e1894d124a164c72c8abb06e218545534c07959e176c56d8d5b104e1b7c05980b10122023c03580930dda1be461687e315960a8c3a9881710aa2aac3cf83cd1afe24148238261156608646ba8e588bb702cc058806b00da211c2ed8adf159e1bd437687d11b41176e423887915ae2b3c37a86ed0bb52a1e1868e028bb71d3c6c345cf816202b4129838704fd0c5e5678ce50e8e0c5a272c30f150d0c5e6ea83170bb616742cf8821103a16447d38acf19ca2b2c41789e918d638c462089eb19de2adc4c089f112ce1f042728abb10ce218c16e81af19e602440478093180e098471d854f09aa11c43a985cf1556036471f4e3b94c6028c5108bc11166) (ReplayFast.packedGroup 6 0x1a403c4a2980d228a23dfc0690f7d414e2c990531065435e3a887e509721d0a868c0690cea006400e801b00921d0a85bc37d216d35d63708d74a18b0b1411e50c38df21bdc4ee50c18de21bcc4ee46eb80d200743754e6d80d21ab43578e6c921301a411989090e4e151478a50bd98ae438a1f4c06907d142de03480c5139942ce16482c706a542b607d838f197542ae03487bf0f2d1d86034801d0ec13c4603483650e823c4439f4eed838e3bb2854c5d10baa184424e50a38f361e5417582a0a14301a400d8019003a2672849c7950f321bf4847c2e9054102fe1cc80bea1071594232851ea103008c28c82a2a0f701a428a807902d6191a61cc759187141e60918368a0ef089c79b50758ff221da7c3c1bd1f0d3b2e26185851d9541ce23e84d4a0e31b846dd87a10fae1c346e3818f0566223c5ed89a117821a14347866ea0d31d2c39f5063896e17ca823c30504fd41163b584faa07f1dac7a24e9f8ed63a7a81cc1e30db540c63b5881aa0570c1c224501d80d220442c58a3510b50486090809492a315744a8501183b61b5a801c0690d9e078452388169ff7093c6b14fed849a09f27dbc25b0e7d3eb616283c29e2f1b8478b4fa799de21243854f9b9672086457f4f87819e05ea7bcc06910e63c44437484380d2006428041a18342210c5ae4f759ae6190a79ac24f06c13cc61e5820104b93cb62138f2c8fe71ac43f9886e9e5b1fd44384f1b80d2006c00e801913c13c6627c84fb0a821282788c1c318113c3602982809d3f014c13f4e7985de19d273bc1250be919d603486749ccb1e843ee8b729c9b01a43598f4700360064725c047008a0da247bc87b11ed016619580589c730db47ba4bf586e22fd2704c32b1c111ef637d87bc9c631dc478c49bf8f4a26fa547c325151d383e034819300f1057e2ca815e927f0f6c49f405984be0162013c02d004d382642e80088f7b142c3de4dbf86de36fa6faca4d1ff524de3e28936940b169c5024dd98ade3cb26e4c7e71d3d36e637c8f349b631bf47984d898fda01ba381c3810e05235619088d48c1f0aac3074d778de23e6a6a5c2e720552b4e2b28ad291531c6445443b7840e0eda139c1fb04e50fee37a83fa9a8b13e42af84fc99ff01a473b4c939a9630f2638c4b91e5528fe0678a3e987b01a400c801d0036294a56fcb1115b7094c5d04ad780d233fa33ac01b0ce92b3e5b38bb10efa2dda4c4cfff0675236646c898895970834238872a958f0de420b83609577007c1168a3a80db0c9c415406980da2b6c034885080db01b47258ace956707e43a04aa7864210841b0491d8d02179c61e8d0c8bb70c6408e837d06c9173e08e838319a9023e00f810280d301a4565879f0f86023a084c3191476356c00f8f32811f2b6c036c06d158e023c6ec40938eb630ea048c0ff07260d3a047cacf1576023c0348acb0e9a042448e8abb011e024439d806915961d346fa409180d22b2c3a681091925023e2ed8adf00da2b1c43d8abb00d22b2c3a68091011e024c7188c7104c235145598c631966173c5008ad7154e33846cc4d45864238c2638c069159636c42488c7098c70f4c4274c51871a0d2a420c39d10812aee55d8ace957f0acc1578264957701a456581090bb638c46288323063212443a38fe8956f1d1c39f4aab8e922102543c1fb04710fb61f6885894c70a7c3cb4a219c42213a4adcbe918c5238e1258360915b007c083489599de33cc471489390fe20ba2edc06d158e024404780930cc6194c7078aba80d301a456744518fba384218bc01f03f228ea058c6e503d21c32034c0691d0e2b7a057c4171ac502b63a9827e81471f8c6a240699c9a27c466089eb19e6024c048808f112a09844498ad700da2b1c43e80a3144201a45538371015a2aac10c80af103a20846df8995066e0cec6f782b70a6e11440708e78815f2b3c0498091011e225413080ad155608644498ad700d22a9c1b8806d158e39344f58ca919de21f453180a3144202bc56d86690f76427c3bf88a70162207c1888dbf111243bc71c8ab681632884051889315ae024c048808f112a09840368ac700d22a9c1b88e4d13d632a443e80af15b61eec3348cef015a2aac84f88a70efe08646798a63067625ec06d90ac815f224c56b80930122023c44a826100da2b1c43e885d015a00245598aab043201a455383711c9a27a43e08c6b13d633cc6778a6314420f9c057833b1bde036406d8abb1b7a21646df8e650baa175c3718f510b4e256c55f862d099e3c32057c89315ae024c048808f112a09840368ac710fa2174056800915660f9c05880af150e1112056c0b1015a2b3c3a98d6a80d725142044069862e176c55f889511262b5c0368ac710fa217438080af015a01ac0348383023a053466781071566007c6bb80088bb72aec72689e90f8231ac0498091011e2254130889315ae01b4563887d0d02164c6658d0d10c62fbc45681af05ba0c342ed48ad8b2601b456386811c9a27a43e08c6b13d6224c56b887d14c6028c686886312f61b8478843179c9a27a43e080930122023c44a826111262b5c0368ac710fa1c0403583170c06186455f8ab70d02403478d8e0906d60dbc55588ad1b92079c6bbc23d1b7122b63e0806b0b3e26ac6bb88ad159e042c1298d8906ca07f411e4dc991262b5c0498091011e22541308e0906de)) (q (ReplayFast.packedGroup 6 0x205a897c19703c944b600c801d13b544ae09185b30bf544a620a8ad706320de4209884306c9449e00d9118a24b1fc43f78842a2471f943f38842a24323cc453511f8fc621d288ec51d2145446e18c837b1d31446626084c30032012288bc01d0032006c012511586320dec86e472da1a230f439688250bf5444e12d8c530bf544461fa81e48a031fac3f48500a177136485d84dca21f01e424c85cca21b1be437b8044a21728ec0828073047133ae1b9804d106e33ac09c510998be0992481c373009a240a883c73f04b6324a882c55f0989440e30a85d0a20308b41a750ff8fee1fe442150fd954605527a3cf470b6217ea87dc42110ed41ee34d907aa1f30bfc40a50f7872e078c0a850f58f321e5410482a0a14b1f5c85250ed8706333a745c7531d1542562c99095105d438607d834ca1bb094c1b250b98c3e0c642ed811d1fc23a246688ad6a0ab0fd41f980789e833d043234fc78b52322c7a0c64302e2145403c4ed993fe352a763c5b50b6e26c26b1c6011c51339e695824b008d2a2e30b8ce69447089c393468f844a0d2a338c73f1f8e1d02319c22d0e510aa634789eb1952169c3198b7921ba1f2c5bb82a9166620b42d685ab004a20a44128a23040207e4338824b160a016458e837906963d0c1e683f31d8e2f845b746718b4e16b42d580250b522dac1548b330f962ddc3198b7921ba1a3c4f48c6b144607e44148c9910ce28f45b68679163a0de41a5834f018a17243384a238d1e27a463585a70c662de486e87cb16ee16a45b582a9166620b42d685ab004a20a451184030826105464c886700362db433c8585147a2c741bc8d2b0c2a40e251ec3d3061a18d2511cb7906c2358c1bc8b05163a0f4c18680590c691a3e2d3863316f2437441746338b4e1f2c5bb85a916d616b42d58025151618cc3f587e90036106c82a429b8536006a319c86f10e2071c35184190035171e3fc887085530aa42d390dd16f216b42d5802521da3a0443f8b6d082221c443987e90d4a006a154c5a70b522dac55e8a81147a209487089eb13d232a463582a916de288c5bc8633079a171c20183b310ca156443387cb0fa61a3c5bb884f0f3e14e432f879716e61ea43eb8bdc8b8f43844f589e918d6169c1548b6f144618cc1e68ca90b5a16ac01288290b8e0fc40ca8b770796213c0fd879f2171171e2d382a916de16a45b585ad0b5600944148ed907961f2c0be8f4116ee06f40da865316da171c0fc83688b8f292c41287290b8e1b5a76cc82521e918ce2d38b790b5a16ac01285a9105220943198ed9078643d60fd829317c13b6620188650fa63b641e481bf02f918ce2d38b790b5a16ac0128829104a18cc201886510ce1f4c33c8faf1db20f240df819118ba43ce206801a9db3080487a46338b4e16a45b585ad0b560094414882507860f14101829903f605a40c8801b0c662ddc3298b6d18ba15bc76c46338f8618ca76cc56b0e8a2dc2511c5a705522dbc2d685ab004a16a45b58829144643cc76c807908220f0c1e2829902d239bc00d8b770fd221dc3518a8aa1eb2adc5b850f388220f342d382a916de288c87089eb195216b42d580250b522dac414882521e60fc40ca819916ee0f2c42781fb0f3e194c394872516da171c43888030db943ce0128a4b00f208ac85ccfbf16e1288e2d385ad0b5600942d48829104a01d403b8be103f207ec210836914460f2a76cc07305260f0c1e4842502f939961f283e300f1384e3a58c928c672094394849910b20fc41f780788553169c7328b790b522dac70990e113d231ac4f589c719522af45408a3d0b5a20a441287cb16ee3b1c1e683c9078606fc201817d1db221942ac886700ea05fc3e986791f5e1a3c85c8b730dc21e843eb865d0c6622bc3c482a91b3942e62d385ad0b5600942d48c1318ba147a763cdbb109e2dcc3cf87970fb62dc2732c5a721da384c87089eb1952169c2d685ab004a16a441490b90fd21fac732801b109e109476350b996d620a441290b916e61e5c3db8c130a3e159c43750b99b760f3432983c907862db40df84232172006a709d0e113d6271c2d385ad0b5600942d48b6b05060a6414f8b730dc2384c5bc8e6f16ee1e84329878516da1f4c438886f084a1a8c00d4e138b4e43844f48c6b13d6271c6548cef21e643b441287d30b4e16b42d5802504020a7c5b98b710e8a1cfc3a884c5013a2d1c3a98b050faa16a40fd8abd150228f441485bb1aea36ec8388219079a219c58e84031c16384c1a850f38b4e16b42d58025053e2dcc37082830f0a1e84876ce6f16ed4386419836b0b4e16b42d580251052438458e836f160a092c87350e186d6169c2d685ab004a20a487090e788160d82870c36b03f232b286ec5a710f2436e3e58b769af321942ac8d78a1b31f7c3f080189e2b3c5437d86fd13453c563ca879b05d61f7c3b0406980d23c52797c0691e5d3ca60348f28802301a400840c580d20312640c0691901140603485008f9b01a43e64c6780d2319a629c06918a530660348c1897c301a45f04bd580d22f525e8c06917a1297e0348a5e803701a400d401980d2006200ec06900393d1e0348f46949701a45254a4780d2291a72fc0691cbd27be03489ee946f01a451b4a3580d228d23e5c0690f9530560348c14945b01a4516405580d2015202bc06900ad30260348c0880f3) (ReplayFast.packedGroup 6 0x1a5c896801d1de93c5e33c8f169a5319e434a86a7225a007478d89df13aa269c43d8d289e2f11c478b51319cc6117c04c443190a210c265dcf9b162d10c62189131086647848d9840308e2104c4c78cbb0cf21a5c896801d00323bd678d89a70dd6275443c8d298dc21e846944cbb886610c42d48ead241d2f9e1bc8a1c886344c421991e12366100c23891ff0cf246dc2e58ef50d7a15bc2b084311e2e1da43a7861b102e0c1c2168cbb23962e8c8e791cd138624945f38b9d16862bec58a836d14cd3bd620986a70c02180c00e801921423c6c8948261238234fc4d386eb13aa0f4c1b88ef4a36f19e49088c45236d484e353801d0032295a908c6790e9e3c5e8e091a910ce283c4de8ce11e2d483e8108642a41b138c900520b8dc22cf2904d16923da2992903c6cb102d48168f69168a403117426251fb819e049a898c4330b5245a40df91ed24021ab44368699240644c400e801902f601d48fd520389da15042c75201886647fe8b491fd837e47b42d486430a7a117c8fdd1c9093947e663588668867102c21951d99ae62edc32191d90b6a27844ed91f390f227728eccd7308e22edc32185b5093e27844ee89d5134e1d4441791bb97ee38c2219d1b3082621442194d4d86323532219cd7323ae100c23891bb0866476453b91f70c861d9c8f94433a36a35cc3258649105216d42d785b7093e0114539804709de10cc1b251bb9ae647e453b91baa3f31ab432191f78b6a16dc04c51bba376192400e80191e3647d634c89e30cc6232253bc01d003229dc25051cb8012472c5a051f38cf21a5c8d4919b10ce283c670882f23e32d945d68663171d47be1aa8858a3db03248e8443388661b728f5cf1f1761476624f84a3004229da8dac4ed0a82128a8d9d1d9236646d48f090f2a3d308a416551e78ece205c2a0849ca3b346cc8da91e10036476438f8ad700360ba43798323041534f641789eb13d224c46358867168634f459651e1838e06fc64551d9a3b247828f2c1e100f1478e30986bca3c3026c8da85a9003e478427785d123a245a28f0c09b236a008c00f849d00ea05ec8b451d98dfa476a8dad1b3004646d48ec86f30e3e478400d8177038e192473185152379478619382ed23bf0a6410551d9a36a46cc6b991d9038e43ca8eec82510b20ed432551d98c9205dc87951b5a36646d43ae91d8a3b70bc41748796a3b346cc8da84ed1ae6475c00d82e305e2205a8dac023093e126c379871f00ea14f48da91d7838e06fc32451b5803e006c56b817b05d2192c414820aa367102c8da91b309de02742d4801f17a647442e851d59c122d0457f8b3923562cf28e9c323238604041148078a3a3064c0bd51b3a36a46cc2d48bfaa383466c5d791c1176146ce04e840b236a008c00f849d00ea05ec5e94be790f646cc5f38b94a39f3c7c8d8887b17114736590887b1659472e0048b1716863e6c8d951c989de17428dcc30d1a7946d601191b9236a14348de51c78b5e17ca019c033105d46d68dc875b2369471651a8858a38741548dfc37906951916011801f0b5e19140bd8075093613bc27185f2a36b027420591bf2372008c00f84030eba1d1c3e5849b00ea05ec32486790d2e46d28e0c87f172546fe8dc840b013a008c00f91bb02f601d48dec75d093546e6011849f0ece46e28c3d18716bd46e6205809d003e008c250807502f646e28ddc6ad0c9146e624f8d7308061d448c186490cf21a5c3e591b5a36a46928dbd1a9236b466c8d751b3a366399c4de870f172946ce507886710f62e2a8d8ce670e1e38c45938219161d46be8c68ba09e2f20bc5d38b991e2e2eb2218c431102d466e8d7919b175946be43c887d172146b61c789cca3571e846df51a9975e2ec45c9887f105e469e5fb8f1ea34b46445d851a3905e2e828d0d1991745460e35687e92305467e43f8994a33b08644ca519b90f62e3a8cccb8b232f198c5b0519597622ddc3408b90a31346245b7519397161a045b84e679cce2e528c8cb930cc62da28c7cb750d022e3a8c6cd0710cd34a64338d290e15462e125820aa3131a045c451878cc62e228c2c6e11329460e32185a90942127c2a084e30ae14606275917f8a82126a8bec36b06c945ee29888bea2f301e428a8a5ea2ef070c0de83caa2eb2e8c32c8b7ea2e701d403b8400910316d4440517186e220d2896c01b225945be2a086dca2db0bf48b5c413088d02b618480aca2d316a45e98e630c95459e2ea80d90cfd45963ef87e11085438603c905521c13fb61128fec9a9f16346a75163862a25328b0c7ed10ed457e413834ea2bb0aa48adc6031f694566117835283ef03fc0fb4fa38dda1d3439f415b82b63e8a8abc6b30d6219d2709c6ed1c2510ae1928323085545560e0832107963bb415e82a2a2a7013424043a38d661ac48a9825b0746209c19190ff0e890e8e12d8369074617c46dc5153864a006412d9078a2a30c8c04a514f87060d9a8a6c7eb10e1452e2ff9062a2931d6425a8bcaa2870e1c8a1514785fa09da8a2c01d097a3d1a8a1c429228304641b350ff898201221d1c3a306d241e487f910d227601121d1c429074544fe73c87408a5f1bb4297513d8df21d143f287e70035316e0928c5aa24f130c20a8413224d44ee2608744a2730e0486e513784a60e043a99132a26b30dc091910ca2673c44613513185c6)))) (q (q (ReplayFast.packedGroup 6 0x2e8434d920908e21a6c34b91eb1cc6128432580750cf23e1c8ee8301102e1f4c73c8d8390c60d9c507836b1b05486621e830110860d8a8f5cbaf23d62c545f489f10dba078c6c08afa95273dd41d980c5093a01d454952178fce47d2549c6971cc61a6c549876f0c963e1c38191dca16f31ac6f94a938c963e1c72291dd144b096c1b443b39eea470c0628a9309de138c3a8876b08e2485c249921923aa28941d990b7086147568e091d5167e0de400451d59cce47048ea921a944b11c490e83b3086228945398f0906ce07e41a781011e4245a290ec6a70d5617dc54788431a06295a90dc3791649486623891a8a42f12846b9864b00ea3c847c381c1003e17dc35e809f04ba0d9c90ac37908612a4e8e084712042127424f80750c963c847c380d315261d4c8eb4a938ede0da43978a930861484e417803313d6164c6778b6f16ee38c45b951d7974220bc4f58cef172a2e8c7188b9e9eeb475c7ba521189de13b4369520d961a2cec02c8b24a3ff086459551f58602205a8f0c6ad0d5e0fba8eec01902f5476e34c86d2a3af190c7a5809d1cc5470e062847110e61abc34c86ad1b461fac73c884306d21f2c1d9c3b306460c944ee8097012a0f044f050938d2e15c26b1c5a91ac6424c2fb4df9863637e21f8c75b07e146de2da84631c9d46ce3af876b0939424e35388429f1b20ac194832714ad37e6193823a90b30c6c42c4dd980122d0a6e9cb670b262dda69dc09723e934a61bd8dc29883470461fc00916752f9e18c91c290db0df46e1463d86322f9a2aed055069910c68e08009167a2ce45a08b3f19761e846e943f18ece12721f7cf1b1cda0f0600e801b003223244ea89a710fe1e841decd3b1e250ed636f87451ccd0ece19183250131031620191b3086203141e087150e3e476c1d9863d092247841de83b50aba026490a43b59f8e322c14b83b50f2e0efe40282ca877b16a41df886d0f2e0ef441543bf8b52322c1df826e876730fc1f783f1076601e429e879a8c7b0f043ae8c41038e031421883c10e2a476c31e91b30806472c908856f003a485231ec3c10e2a03142188c4110da48443cb863d077a09ba620c0c508620f048db8c4090b30fa41a843c1818a34a42d483c110b20fbc1f883b51f1a01e21e0d0931a5247840628dd91bf2157421891b308060f042448767235d0f068f085a920424844325856f07821e6c37a8cfea12734a48f08dd91bf210c435486ad241a2b5c8ff4df9883a03126eccd2923c216a40628431236611c44408bb71f8e322c3218097134e026403b8297076a408442c84ef09da3c6c6ec8df90f2e1b7c2e887670dd63ab48494df993b6025c04c8f1b08061f4c3b386eb10f237e26ecc411018934a606284312366100c6b991d7086631046ec921110da15bc00e8d2923ba1e6c1d988589a5319e424f87671a7a34a2908c7950f3220941e0864a9bb30bc45dd80969883190c324882507821e6a062cc41242212648e28c41242212448d991e108621c548ed871f093203146ec8403242648563ad8019235d484e90891e10862310438a91db23661c7c2488499018a376443686990f2e480c15082b9102d03162d491db0806322c3218f0102b205ec28d899d00e6065484788590f2e27843e987dd13b6031413091b912622834606875b13b948462188c410e2a476c8d99213038e376400e9210a3eb006400e91f4a42710c4620871523662204908c75d1e713c062db8f01003147ce0df80950b6e191a79cd1cb23e6126a620c851082646cc2188c4123c216a47a59211004200645e9856f23da472479c52118cf2104c8d984311882478490885a9080648542778489242602644ed8a73131e34f48c686eaa42b4084325817b00ea01cc60390a2a42346cc2188c4123c2104c2d48bcf003a006456b804923ff362467f5093803a232400c887f132a1dac4d1821904c2040478b4f399e72424c24e4f4b8b52190c323902123da4722620cd7323ae3d2c53b91f70c8637642b78c41212701dc8494a779ae629dc00e864b094220948f9c07721453d2e1788f4b212546be4ed867913ba34f48c64431881610c2694c9dd231a276a616cbb72262190a2aec0190ace10ce2db8c2c88632144218875b082e10c43a3875f08661264694871f2366100c209855d0cf234f406291af168644b434b8008818b0c641bc80c5069515768d98431086612642d4864322d2398c2b4855d226205bc78b51cf974220bc4f58ce119522e945928b9f17462cec18683d31266318a8e6c879174534f68e08697225a007400c91f31e3510ce218875b08621c7c20b84332366473438a875d0ebe1d1c76391cb0cf2104c694840310560c2c192864b02b205ec03a849b003a1a5c8e08009174234f45a051cd863244a41bc834b237b15bc2b0842d102d10ce20b8d2908621c7c8d98433105216d42db91bd13b626744ee89e313c2011c02289b507a60c3443c836517ea0e0c4d9443388621c548d98432a39714f422f849aa37b470c1bc853d1b8647b432451b78a7a117c8de4ef5a0aa0d42131c263144d38fe38a8e429a53027473191d69893312451944339056191c32180d3226110c68d9840308e210cc2d491e1086245a40bc83b502e221648988643081a10446948ef5236e184c71f85d0a36f1af4539856f0ac2123478bcff900f13bd633c84711e2e) (q (ReplayFast.packedGroup 6 0x41426fdc6971e6d22768c780d3093e03146fd876b113949667188bbf1b75227621984a100ee01d492c889c9e6f006c8ee8f3705c2205a8f8d25b132a47c292dd1871735496618d823903f63e72919c17723bf1a6c3244ed599860dfc76a91d4a3bb477c00d518f8e3e034c0628dfb08661d7424d8075113b0c6c1f08455113944c63ee91789bf70c6c29e8d7307d21c7c1e18e0b10b205e47078297052644c2069c0d30e9e37ea71fced5024d37ee91980d3231e16a471f91dd0ece0fc4810807500ee495c30086430c96378c79086bd003e37ec04f87df05421e6292bc5a92352174292ac25b06c148ce069918f0c26299471f85a90ece40848d4520da4523cca731c5a9235245a4731809d23d9477606280d3231e38fc2d4876707e221cc81080750c9621c435786ad0fd647728f5c31906fe370c41581ff1439463e0698e3f1c8b1d9c24f4e3f8eb6034a61fd23316ed19169138ba288572e2c43f8ba2876704644214351885620aa069c7cb01a5081e2d786950c85034e06983b30e8e1d7c3ae918f040e1c7c06283510c8a47ac62083b306a216bc71f46458c8a1a548e08c3f06f20c647f081088c8b126c03a91cb0b5e19143248f871c8a17ec1b484c7013e09721a8c0d30766081c1a88747241a494e5d091cd174948363a3875f0e3e12645f391cf974a48348e752518c2a078c33c86d6a49f1a5c369414186c205041b4524d8c2a3ed21a8c3b30e8e0d448d052458c9249140bd524b975249265c6866316c50d461d9875d093615048e580d30e8e463c38f8715018a0d448b98ba51dfe19e434b921b174a2e849248301102e11043e9836b1c39492600d8019136149162db864286a30d448f686490d2e0c641bc92370602205c73c8f3724520d9a91bc67510860d9a1a8c31910da18ac1a8520598c23fd28f5d205140d033e0678044a31f081c06983b3018a0274731875d0ebe463c2d48de2a3873fd4579518f813a398c24d8541231d323e2d78c8ea31f3b5492491c1192e002486ccb41166e198c5984ed5838a3b5281dc9f115f6259c7fa4f39a31e2eba76ac1bd0c910a4681d8b68840f0ecc38a82070b52433c24c80d30ebe1c7c0628f39052247045f3800921b2428490c8ed5012d0a462d490cf17ce43643cb92190522322c8e18ff9057a0c1c3678444a3870a848e18301240e174286cc7d30fc2436400d90a1225a3c6c3b0826113ba0dbc43c805918b10a4691b8be10522477279cc3b3040e126406987470ebe1c7c79c91c117ce30fa79cc69b191648240da88030db1081e1d9875d0e2a03148e58f390f2a1e6c10087df0536081c8f5924506d1492634d8649036a1b62867c51b219d491e0228047002549160e28648a4872cdc3408b3298a30c6462840d390a2034a920c6470c961ab4731523b8356058a402c82906d219d491d804681a72014069523f875e0eac16a828c9a77284458d48058d5e031443940d3818a34ec2d480d30d32190c34c8805247b1f7443a522f988e28ba069cd3b0b52034c5e7920307661c543ee92190f2e205c1838301054122c60ca88b081a70ecc69d85a922d21c543a3882b01a60c8c4d84d3b818a48bc2db8d3b10e548ee414825506d148e643f8f1a9a771ab469d914d003502860cd80a0a46f01cc0b78097054148d67c28ac4a4672db43318b589a771ab469d89e0a463110422283971d69201673188050d5a21d2917c3b30e2a1d748e5849b0c9601d4722882aa45b448410e522b831a00ca529cc3d1b72294a914c0c70089489e3318b8aa44b0e341a752238f2a0bac3cd522196ee2d9c5958cc515f1487e111820aa3d305d404a5151864a45427bac877100a190a6bdc22f069529de6318b209477164c46948058ad2398a1a8c34f06a210e436e43b38f960ecc0628a77104a20a42d485b70942127c6b980770ea21dac3ca879b21461f7440287df03f60a6c51d869b242128ee6208379088e075c51d4a779af60ecc53b8de30a2a35cc81091b309de1d447ba88050f22487462091e90ba148760ed8e5ca3d3040407c905500f247a404a4f75876629dc6f190210ea213bc28a91b31ae635ec9048c8b0ba21a6c620810101f23dd28f2d1c1001129de1d980c514ee46cc3b5807500ee14f4907864b1e42033c00f85eb2145360e1e983ae94ef35ec1d980c523ca1f4c3f090d90fbe39e48b2801b225a3c6c4ee8a7710f23d2c33c8d82a4270dac1b351e5876637a427684e309de35ec90984931e9617448d4851b2432295c35e8e5d1ff2479252bc5f7018e295a90cc6fd05361e5a909c4a11ae601dc3ca87990dfa47d4150520982d605d47bacf7500f147ae0de817506d2080404a51c380f20a8407b8096a353190c549864a9bd340843b787db1bd13dd66cf80949af70ecc218c7dd1b450ece062847123860ecc2c888290b5216bc2db84a1093e46d46b984ef0ea21dac3e580751eea19e48d484310d361a5c8ea8d7b13ba1bac1c18255024e0da26bdc36b239a387472e92191af547561b18361008a095442144319cce4704539843123aa0d8c1b08d7116c203649098b99174e2eb43d08d8ca35347ac8d44f758c9205ec7c381b50daa325c21843b38f960eca549c1c123d909c6397876f06f634a413883668e5f20ac39783688767470c0628f7507662a4c27784ed0ea21dac23891eb2412486e8e68ba0a413) (ReplayFast.packedGroup 6 0x3c821aac01108be16d41aa864287db111440786d886ab004422f85b5004208241aa864b1bc647ba1aac3550d321ab490180110b6a117c6f18e0300390d560628011041216d422f8de308c60094325802106aa3c840c883f107da110c27687510ed60de462044ed888613b43a9921487db1a5c1f644ed8ede127e1848381087d0fc6248802108be16d43258f210322378c1aa87471bd20fb682f801c877f2c6c10c8b0285970b8416543b98fb2274482c427184322c42104d1b70021040e2b0856f102d034e73282ca804b16d46f190cf24460072008c011004a0fb40698025077e3d646f1801107e2040c3568e810035040e1df80c501a609c4012801104120fc47ac864b077205c46f184330eb61d9c24f81030ade479c21b8e4f040a0d82081cfa10206174473891e284130efc008802501a603141f883270786082472743f18e9e1d6c37f8e4e877f004401283bf07db190c29e83f0877f03140698a5700221d6c0698767204210cc60d401180220fb401280d3018a0efc27680c501a600941f68011077e295c3c884330c96378c04b83bb0f3221443ee8d3c8f2314f473243bf89c6216c1df8bb713ba278443c923d13b50efe27183bf0866378c4ee89e1012e21fc69e869913bd0efe2718641078a0f1c194829d0f2202544388d3c8023004406280d307da0efc52b80250f25295e6d8864107811e4e69d88270e3e10cc725471f904e19047234011877e19e41f6802501a603142718011236601d403b853d0866378c4ee8047008a025c04c889d106227a463584ef0e2b209c1b444efa26245e46f9912c89c70c9c75d40118e2a0efc1f680d304e2031423880110dbe209c1e183c51dda1e4c0bc8f1513ba26d48ce89a68023004438a876f09c613bc1df83ed004a034c13880c50e3e1f74438471f8cf238fc29e86411ae60f141e385d106520a5c52b8a7300f2078472e47158ebe1c7c38a83bf07da00940698271018a37e465c8327053e080c1054cb99a1e19e471f8641197138fe2198de30f2a3c544ee89b513b61f4c42c4d0f8fba1e543208d0e9bf31c541df83ed004a034c0628d3b9a7614f41908d3b0c820f2c14b83e500f134ee32583bb0f350f0619383c0877f0094321853d236634ec1f680d3004a3d0414b80c507c60f0c69c8df9077d34ee06983ed004a3d0414b87150f2e1c7c1df83ed01a60094276c3e31e810fb642883ed002213b492943ed87da004469d847123ad37ee5ca89b38f422e7a276c9b31a76009406980c5248205dc276876b2042460c00d87eb0532092417f82f289db34ec008876f09de13b46fd885123b611c48f08e038fd647d26fdc025018a3dd269dc7151a7626ca6f4c697234134ee069802500d926ce008802501a630b47ac84331361227602280472425004600887470ea21d4c6f4485986de3872008c0250e8e034c3a8920f2042378c13887530866031465780110df201b2008c47113ba26d404b89a713aa268c370821906de1c3c5f489f1106234f4008885a8e5f15ac2b787448c7f095c00d40258b520094722875b004b034c762872f0b5200946b985b701a6216406280d3004a1cbc31f85a9094201dc138849f0ed608fc2778d73236a16442388e67113a26cc8e08d3a936748cc4d94d3b9cce496c8f88c01236226e44a6924b1a760cbc92c4c01a3fe2c4a4d9c829104a493c79b489d8b52127c3b585b708e227744da8097134e02544d191d91a7a467231fc5a9093e13bc250807700ea46d42db8829104a11c48ed8873226226c431f8c0123c11cbe2d480250ea2127a012c5b71052031472580d30e3e009427785a92302472c2d7862524662272012c7470e3e16dc2d785a9105209c4238875d093601d4083872f1bf6277402189e3136a011c022802522fa20d44f58981198a26cc0f1814e9bf7034c2d491cb2466126c2a085af113b20a44128dfb1dfd1cbe2d491a107db3b1406943c1853e0f2a138c89d0b52034c18d827107820fb427785cb107212741a7882b00ee07fc3b4823887db22742d485d101f2034c13883c1063603143b39021241e0fb43538ed487db09c4069889d0b520f047da80c50ba21d9c81080f91c7e330a1e0c31b0e2a20aa138c0d307da22742d4831b018a11c41e084ef0b961cbc810849d086601dc138905117ca380c04b82a31f39380e18d86f91c0618b4861c31b07c246b2828c31b0ede21647339051041a08944ee89a713c2467c4ef5051a44a1dba42ccdb1136109c644e85a9078213bc06985cb0e5e4084219831b018a49342fe8e3f04e11cbe38f849910b10f0606983ed113a16a406284710ba2040407c872f20a21d1c8c790211bc61d4c6f48e4f0df2430c04b83c0a31f0c6c238849307d201e41e18e0b05260a5c147817713ba0f064f0809907814146069889d0b5211c406283ed1f6a174408080f90e5e41448c7853d0c963ad4249876f07c222e28c7c31b07d201e41e18293052e27744d389e113be27548dd8892a0a30c6c38a871f09322f841f4918e8e5f22742d485d101f23ed4069831b018a414492e87512042081c71f872ea4bb16a42e8905101f23ed492e90210ede015c9078de30d2e497c04b837b246d497e18d822500360a6412482ff07860d1413b525d8b52174407c81010636124c1f48079231f0f0c14989b0a0a303e4080831b09320fa403c83c30526))) (q (q (ReplayFast.packedGroup 6 0x3b1c5c5444f8aa2113a6fbccef195237da76ac31906f237da6a7c1e31a9d3b1e2c686050da5392e3e58ba30292392a75dc9570901392e5cf8e67161a2c948d58b949c8f08646ba44ef938e13bc6054e0d8bfa17325f8c3790b16203c2c29055225211025dad12906c5276e2c5807882931f2c0a4486181f242421d6c61907591c7608a8044875b16a45da41ad99e632a46318c230f3e2fc20a4c1490e3a0eb437787b3035a38343948235045a428c28e886113b538be0268afa9c1b2ec43af8baf0f661c7458a8b2d16860f4c18686ef0e520dbc106900690c316dc72141ad8e3a06b41d687b30dde1ca411a8149045a428c28e886092a7025404b8379246d21867638e2f136113d62d481010ba906c60b78646835b2e840a4875f239a06b20d3c1b1034d06b63188b3b23ca1b0441789eb13d232a4679893118d62b345488a4d17462c3459283d318c601641b78f770a7213d44338559153e06b23bbc3d3061a0ea238bc36f06e62b8a1d6d2530759069e0d3813a875b2e941d68ba2890b16a492643ad9c1a05245d0882f0ebe2c343ae8b3b13d21f0463589f112ce27ac4988ca906321d7c3808b4f173e0de438b8b711c961f543eb8e47109e14e43d48777090a219c1d68693030637d2242c7d5149a2a44566840710c2284c7de90a5201a254c336866912e22d842428b8b0af616a492691c29c8f2dc41e683d507ae0d2c1a68235045a3b1c72388670cf21a4c6fa85251c1e191a723c3d707aa29345488acd0806101c7de86671c8e2e2a725cb71149a2a445668701181a218c4f38403080a101c8c986911122255c4bb8e47109e14e43d48df50af619b476e8b61009a16a49268af29c8f0f341ea83d70696110c6fa823503c2149403c4717863216bc72186f10de61c5c906915e8e3b1c740084e0d82921d7c92991ce8f1f3d0432488290f1e0f2215fc3e3057e0f0a0a4c1490f8a292c0b88e0b9cca34561908d149a7b2d143318b4a98831ab45fc4a6b8fd2205a4eec57f102d13fe20f90f282931f2c0a444f1a32647e2277c4ff0c850d0e36c84f10dad05265d281490dde1704687875f0022277427786eb02ee071c0e283c104ba29ac70583430e5129ae0e387290c8327e4620823689df27740a486ef0b821d7c008864106361ca411a822d04ba13bc0e381c51dda0d0e1a1836689df19e437785c11a1e007400c8d3d235e100c41789e918d613bc0b883eb1c1521661c790e08c831bbc2e08d0f14d62f5c3cb879b0fa6190442c81c706420f2a42cc679003600641308d3d10b2268a4eec1490dde1704687875f0022383437589dd06361ca41168e4a93bb1bbc68785c10dd61ca40bb89f917ae277411b841f07812776162822b07920ca44ee46eb80321baa706c1490dde00447068729045a0c6c7238e4b84de16d42db80949c8f1bbc2e08d0f19fd38368e681490dde1704687875f00223832722c4030fa613d2706c6ef105e1ca44fc87970fa613d42018e0d1c8a05dc41483ca9c8b383471fc1770c8d38364fc801b046e0b1470045c18fc217026fcc609207137ce7d682369a1f146c3ef8794829305245d243ed9a020f2a165c40b229d0526165875d00220fb40a48ba12436343a6b1c40d20bd343e68785a91ac635ca687c679073e468434b869b16c22dc48d18cff0b2627a41668bef18d61f044338a91159a2dc466581af00c105261f682cb0eba2e848e680110cf2343c2d48ba3105e27ac4f48acd152229345cf8b25195231ac431886705ba100c6b18b8b114a067c2e685d50d7a18b40a585610ace05242a38de99cca110a6b1c679105e27a463588630fa616a434b869b0b9a33fc18092069a1f486c5d0882f13d627a46548c6b0f82218c4338b9f17462d845928b7105ba1f54665866b035e19b46fa8c1b87b240ca1f6c0110ebe1d7416586790d2a1a9c35591c107da16bc6b143ed974246842d78acd152229345d18b0d169e2e7c5928b8b19fe0dbc16688351c3a27ac4f48ca918d6229443381af0b9a175430180d919d62bca165cba507da0b2c2d4875d0ebe004460d8d0f1ae717342ea80ff0c59343e5d091c1174616a441789eb13d232a463587c1159a2a445268b0d173e2c948c98b7117160dbc8fc886308061f5c45281af0bc620842e685d522ce18b40a583cd0292110a60dc75d059616a470686f10de6343c8958c1a87db0b2c2d4801119162edc32185cd0baa18546808d73174a47341f64d73a1821ca411a822d1c1e14444ee43ed8eba1d7c06c882f13e633a45868b4f15e60dcc026813d03960f8420583ec85970b2c8d04d6386f2390c38b8cac9973145c00e4c1b983617ea165c75d0ebe32e477f858b0b0a11ac0b882cb00f134ee5f78df4997316bc3ae820715a62edc65c85fa9a6f16147fc42cb88160c1c73284450642431c0ed891f078647ec14982bb05960da2687cad31a6e012265ccc1b1c19310616283c698371bc4379804494af0e4450e49df8b6a00740bb864c85970b2c12e48398b0a424a3c9c049008a17e23c8ce65052e138c11d80d3860e034a3aace65078d0b2e17382ca818b0c648d640118022031422f85b50c8513b630986d688c718046b143f18eaa2a8a1aac3551e262c9a1aacf1317fe2c3a104c3c305be1102062c01108be08241aa85b5004203143b3875b07e2128c03a8f7287e3495c41c864b1162) (ReplayFast.packedGroup 6 0xc344a649358022151a483cee91cc9240618087e12005238e42a8f8110a228dc72f819522d24242464c38122d922e630a908a8ffb30ac72c46d1803a232233fce65081a1112069c7cb01a5153e6778cf31fbe25ea277c01f0209034e8e680d286870cc401940d38f96034a103c38103631354547924682932cdc1868b2082670e046a040d3974205245ca8ba302920d0c3b580d30266081c0d88e67159a2a445268b4f173e2cec3d0882f13d627a46778ca918d6371c2778dbb18c60f5c49d420797462e547338acd152229345a78b9f16e21e844178dc113d627a46778ca918d61f046e384ef1b7640340c7893b1b3a084c1978bd90b3e25320d8c13301a60d0c3b5814903622e540a4820717460e7c7338631159a2a445268b4f173e2e2c3d08dc1105e27ac4f48cef1952271c63586691b8e38c42778dbb10c624ec23a90590fae1f54109890712d20a2c284878889df1eb46e082b3109d06c60d88b94826704cc5d044d58646238a099c149172a341c2778f0101a6218c43382dd0da204cc41789eb13e227a44f98ca912ce1f044d79235152229345d18b3b16e22e2c71986690f06199c6fa88f70aae15d467c812f0bcd04ce36884ef01a6218c43382dd08061f4c78089b1068620bc4f589f113e632a44b389af246a0c245488a4d17462cec5c58e330cd21e0c1c086671bea23dc2a7855719f2240426a81cb026604c4238843f0ffa0f34592830d0cfd1ff62ec85a922ba424408091a9148e14543fe90551e7622e2368c0d310ce218c3e983430806392a103c20720421b42277cd0709de26c4069834310ce100c43187d30b520c246eb87b70a2a192c3cc83bb246113be4d880d302920d0c68384ee8da316a470644ef8ed616a449a84ef10c6219c3e984030da239d249ac011204224d45234f0186861dac5a746d18612399422286d103c23c5a73ac5a90b9926c64d88ba09c970e04184876b09de111c22081e103b6078c03c8f1700ae0b142c28277049e19d24d8c77101a605241a1876b13622b345268b4f172a2d845d18b25105e27ac4f889e91952259c63587bb0cda218c43382dd0cd636744e887d90aae153c8394e0f866217126ebce651ee926c6069834316c220bc4f48c6b10ce100c32284ef1361367e3c1903293630c241c69055088113be2c58f7281a7034c5d04191937e2efc3dd40d382922e545d1819101a60d0c417876b13d62e7c6548cef0b5216ec33c87a109de273c3ea8acd152241c45a7419182922e5406981491cce0d0c3b5882f03222e8a0d8cba3105e399c0c8cb6113d633bc4d981759b262d3a069c0d3148e202433c814906861dac0ba85a91916190c0c99021212105d633c91a10da61b640ef81911cea18aa069c175002219e40d880d3174506c62d48c8b0c861454707909081a7034c0ba83430ed606c48cc41d58f7636720d8cd9f002219e46eb8079036219e44d88e4503aa05ac36b8647105216bc744862a9c8b1bf468785c18b82006a6cfc0230df644720d8c5b7036117063f0921882eb034c33c8343110201cc2e089b10b6e191c7c381750e063c022e0c6fd052a367c68787e1003645442e04bd7872e277e0f184488f1f076c64640d38cf2034c3dc8a4702e220bc4f58ca917461e7c42783cd0f1d088e0cc86d881a719e411180d30b522edc6458643136205dc28d8e4a8b83092c90f40d381a64682111c6fb0a3a343c2e089de81a7004433c83431bae20bc069807911022edc7a081711362209472240d39bae0a5c5eb8bb71362088c0694e45853e0f0472287969c971bf42e0801a9baf162c78a434386862e825e8c17719151e4637e832717a1113e0338bdb12ee2f042bc8dd6868705243b7844f06861e444048a471c963eb40048b3b02e20f9468a4fad8b5213d408091c89c97184436e819714c91e4686781490ede113c1a190c70022392c5868fad00122c9459d836f106227a463587909f5b00441d68af306e620c470e89e90fa631ac4338403200e0c641bc905508863d0c79d87fc94e739942058f748f23218c43387d30806431c7328fad0f22138c41383291fee3f1c3ca851d14e5392e00881491c961dba867c1490ede113c1a190c70b5219e475691930bfe433c3dc8c8b1c1e1742867c1490ede0d0c33c8ead232617fc2d480110b99431e3db85150b12124c2a34f7586423eb23fecc8b11022184848920923a10d0e22781490ede3dd43e58ba316c2191441789eb13d20d0c8638ca918d61e7c40587fd10ce213c8018d8aa18f16344f4834318d61a6c34b886319fe1f4c8fa50c180321d82828c5890a8d40ce3348fbc9e2f291c78b502d8fc20c0420690030889401e1f4831b1f5b0f141e181711e413dd63e58149089e1dbc5b08f750c893e768168c0d05a20b641324f758cf20d0e2c68f7306861f7c3f08cff03b61b627b9c7b700223c5279bc5390e150d0e2c683430f723fe21a1c07903c20d0a790c29700f13c563db85150a8d392e2d486110b992a1e15d8a86889f113c5cf447f88fe1eac385444f9c9605243b78b0d172a113c6c78edd149a2a44566832b19de32a46ba8e311b76085c29a818f1a0e24ee447893b10c6219c3ea8fbd07b9113e5ca8631105e27ac2278edd8f962e8a227c679149a2a445668cef1952271c6ba8e311b760acc29a818f00ce36744b6844f18164294349868516e2)) (q (ReplayFast.packedGroup 6 0x1e8459351b3824a210a8d8c84f24961e848c34f358642107479a4cd9823a33628d7c545094546ae2238441033207927d4c40b1f51468e4ec87d89d431f147504f2f80e608d451643e986360fa4797834d046a03ec03c519f8e5200443924e578cea210c1908e56a33b247c151514f86420d82858c89f1b3a014410a826ca00f10944394de59bca3b9a3fac7f5065205e485847f58fea0a7480386fb0a3a1e72018c031095935fe433886308061f4c3c848bd8df635fa082c1050d361a5c1c88c45063244a41b086cd117a48da8a6ca47102d42b68568c411cda453c8a64f538dde3d4a2aecd8d0ab944c61cd8ba09d630c043d987e110250e6e898918307361a5c34d8cff06020e147e784131cce2404223476d87321db4422439ba262460c34b869b1dba2d845b8859316760c344a6891b104631e419583d3020e0e6c5798b4f01ca33146be833908fa2c341b58eb117290e6e08387670c3a163405f80550999041e52b81e30736188431187691546055c0aa81151086041c1808413014120f61cc883d017d463e3b3861d1f9933d63b3858d19e9150e40c85431025460e5b0915d8f9619128aacc7f0011278e00c801d0036278a898c1051741431e0728cc515960cf277bc61f0b1a3bda856d0c710e534862c48d20914b1f5c45243a3884e0e8a83cc1c722613e4e1fa90ac916b0c4445a4f85864a41e21f5c3eb1f25113e7c2844e9b3f21ec6cf48a590f622928a5c5a91ae53a6e4e78e9a80b3217402c4c29815230a2104c40d04110e8e3fc83a28e5b210c396513181364552726c6b11c9942b603990ac92a702644a9511d838e47ca880c32723b942e61be90b8916b166445a4c1984b6306278bc6151e2d401e3fa90069b070c346c14daf8df236ba850c5a7229541a63769068a11317648ae4da78c12369a83bc6f320ed42062d4864a89cb0dbc2724f9386323e4a629c25b18a52f5637e8bd49a9b0de46a64fd1863a44027b1c09f210124de37689369b6f17bc6db455588be1552786c3971e193ca63d991309d9b02e491f4e3190363bec2c74dc596ba21ec5b44db58b3e36d26c6c6ef1c8534ae1168f28908318844204d278f8e1c8a687c22d182d2aee91182730f35295e3108fd09407164c038c36d00e120f6184827f050207e4862823d08920b1c7664105870a26dc41e40c98192064c08248d39676234c5d149cb92ce13724dbc7cb02111ae637986b892d716a430985cc92470c7455d44ed88fa2d5a0dac0191c61042688e875b0ed213b44a18b3b174604242d481b50aba234a084cba3223a13b44a18b3b0ed21d9c08489232142234a491cb3b164a0f4c186911d0eb62e543b38b4f16c211f43b48b0d16e2234c477896b15e523be1b6892291a72e945c584c990f60022084d11d0eb61d9c2768769021244743ad84ed0ed2234c264437f8c423d8a084d0a119420dfc2ae86210b6e16d4477810892d7078c31086d692c711f41a6834b01b2083469348ef9a5620260fc80468c4f422458244c987221da43ad8767188a0c642ae8627104a16dc2da8e89099223bc28d87df1a1e20242b848ef863244a48ea48d38b5e15761c88f0f063247ac4158f330df648a2276cd53223a1d6c73387690ece18c4276855d16762c345ca8b8b174a2e7c5a78ba310f61e84469919300121e8443d839111a62dc45668a91149a3e8418c8af31bee01344b1898d141a37142ba86671a1a100c5098d9f06c625ac501810b0a12272c2f187890b3e0a2444248d390f6180441f836b07222c941e9821918c623bc500455da34213b688e87690eb61d9c850855d036a2dc47338b3b172a2e7c5b08b4f174611f43d08593070a234c6c6830b061a03641b18361164a35c452b41b58b52322c30984ed036a17422aed11d0ece42843ad91830aba26dc2098415222d428630385af0be62b4c32149b79cce104c20a912921423c6c00d8019003a09844f189b7134e2754186859308fa1e8446951838eb6322c8fe90ce8abb44742ae8b710c0e16bc8e391818aca190a2aed181223a1d6c4c783851cce1d9c59d8b95173e2d845a78ba30f42164c23e88d31b1a0c2c18680d90aba2c928c0c09d00ea1434922517d85820b142224c678b52319a8bccb7710fe2db28b6cb4110fe2cda8b3c58b20a9453e20c914e9a5308cc6944f378a6a3cda8b1c38d0ab9453e21486eaa28f109c43951318dde343a069c0d3223a41c635786ad20e2368a895c44708860c1c20041b5836a47b288ecd5301a543ce13083d32141433e6459091037e47b22a9ccef1952271c2a949ff8a3627fa863c429084e3104375508b86de299a718c01b003a269a2a9ce311b761e846ba802f0a6a0f340c782b30786367414189690f0a154c3c450718fd633fa82cc1e10db140ce1cb8446a00f108c3c880969e973d2c8034761803242841308761134e0f4c44c50078b52191c8f685d49fbf1a646a940258df614740124fad822e01127bad1a921213dce68091689e832c5c1b88ae49e2f03f45324ce78b5e339a4ffc9ff1f8d09261249146934b019c4d2867299cf16d42db8ce684170a7c1054f15832e06641a64f01817a03aa73acd17105d397e42d844903ba28da069c0d31749392e30c8fb49baf01e41178be698573e7c8b18bd8951f0c9c1e442239012088c51b48ed838e23b24d8c2e90789034e0698ba09277) (ReplayFast.packedGroup 6 0x365659a8c63163d34fe376874d22c913b65b484ed173913ae2758b6495071ee454188129883058c91f40a19fbe028260ac7a70f52229a4eac01d0032006c4ea4bc783ae40ca55bc411195d29de3ab8dda944b1194262417b8c8e190c00c817b0a4127fe4b785e493c71f1c40a49198dda24624d1c0192385221e0b181eb075d02860508d5290c303c469447f78df2287215dc2bb05450e4e119839306951aa618c86a88d5f14bc12986ad22863052356c2531f451aa608c8a768d33010401e90d31501154e020803d212a2a0227ac47d006513ae5a9847d173111b65ae8bc7171110ce3768ab6884728b4118807881431abc3568e7d0da202844f187cb0cc63c6a1f7c03d1cb50b2622084471cca415416483b5833210021d6c82f0aa627aa17dc759242906fe9008fe8814306fc05086991d59028621880a11aa5032e5c4887f173502864718c4101421ab43578da30fd6032a0a3c445028e1102065c7f7215902866a980cb1eb206fc24986ad0d5e028400c87eb18820ed48b483ad02de01e417d881909d6495a1dac75101a5032e05088610142032c35686af003206fc3ae87eb0042007c2d483ad212203dc8d48a4b0a421cac03b858921f208da065c0a10d5a1abc00c9091018e032c5128de4875b00840df84330a42162429f8e0281431abc35688e3037e31041d68471092e0fbc1d680a1037e122404b86a90b52392c44343ad81421abc35681bf188213d41d692130cea006c024920d0846034c27b858900f227fc2d483b51c85108e3f187510e850eb60509091037e0eb43548f090b52108c8d48e43032611b404b442388460c6c1b18369068a0b9c1e140a18d5e1ab447181bf1882028423884971cfa0fba443cf090327109c12a832306d1028635786ad0cf2238c0df8c410b52028473692130da23c6c00d89d5009248344d181b50eba13dc2c485210c96221c0c990909347006c906804904c21b843d08dbf13461dac27c84f70c3215cc69f8d9906e227cc77789af079a43cc36481cb0612365273fc38700a646ea511caad20fa2aa2050c1bf110e4244180841901411d963b28a229a4f1d2c3768d269cdf0e5c781417b80ea144404a817a8cab08b432a4e5785061e1a6dccba90dc22e6a6c4c4b508dd221e2d485cd110e42425e8c75904f10b7e16f8272979f48ec1d74bc5a04212743cc854105be205253bc37d06c527fe11a87c70e551fe61818ef0837f06fc6a9422b8de608ac39241bf837e41c23fbd2390da10c161828281058e205237fcc6109b90ed635786ad2426006c37f41bf876a1aa42d487f70dda1f8c3a38eb7199a06fc8f547f78fee0ed43f18eb70d5216a43219021219d1fde1da86a90fed1d865cd8b2b1b7e2c4a1dac3b50b521d848b08881179e13146c4842915ad1d861da87ed0dea1ab43578bc50ec214742628d8915ae28c23b0c6f523fa0ba451843b5990a0ed43a389fe876b1abc35687e3076a3a5486843b58ea6238c35686af0ff21a641da8c410b523a5473692130da2006478d8a7710fe35cc3b04a77802245a44dd817a93ff1ab435787f90dda452c24892188feb29dc59b43b5876a1bd43f687f5178a27fc8b0842518792f1635686af18790ed61da87f6936b1bdc5e2801c876b1abc35687f90d322f443a987470fc631042d48e6f1cae13147408e6d003219d461e81b50da2430478d89d5076a36e443f87a11b7e35cc4da4e578b521bdc7274bd19cfe1fde83a90fb0fee2f4472b4e4183ae390273fc6ad0d5e1f8c73f521b974e2e643d08baca2971a6435786ad18821bb46938727243245948a58237242630541288fa2a4331ab43579206a42b09443a14e7f9cfe43420dfc877037e191a512c4271449484e35686af0039483600c801d008539a6810879911534084454879c9b7322a40084c419cd2310473e8c7f108636e4904c417070a33526dcc74f1b7139a63578e689d3b1fc474e5207898a4592901c253071244ca8ffcf3108ca4592885d10b143947f63f8879c9b731f8c86847f98046006c26287f91b7141d62119074a3f7096c3a151f98136025419482e49acb359400d51f785720a8a8eac29123a946762b5856f0e790b968ce83ca85c30b94170873ea3eb11f48f9c219160147c614b87b90f2d47866ba91e0a3df15a42b28daea3d7459456b8c090e7d479e70c8104a3c7011c0248740978b12fc5e251c3803a006c8e151e1a02e2d4265cc09f013a16d465c8642a3ab2da45ab8b2d162a2bec0388b9ca27f44fc5294f0587123c128b2c7411cf21cf2798c5690aca1cf2420c76910811b6e1c48f34820b460c082860718890e6e8b28a470f3104168c1918f0209041e0dc86da820b460c4168107073604145924107a306041c18d83e107220d3420583e1179a110c0f180c8820f102c8c18f31013e026c083838523aa333c5db8126a3bb3b245254f31a3063f3c41e8321070a0dfc6678361147e3cc241ec769107a210402b4a0396ee2d9c5cd8b5516562c4c5018af8a3b70b1c11e51d980463fa28ebc1e103394756622840b070a1b34223914f05c248da8e8c0570501473e69387230a7e01e2402c5b523ee011440251cd882221ca8e4c0e5067946ae180841323552f765288a9515a22f728e3ca49151a2b245ee51c3809201142fd51bb85fe093c13f406d8de601b24d8c9b1079146de4108070a36b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x476286ac7df0fc2006a83dd07b1bc543068478dde837306e40db8368a16b105400d508f8b6616c404a50838702333a83bc41d21692f2e5e590dc8d671acc00d40f781ee025278ace6507892ede4408bb7012901a63768d5d0e4a151403441e59e2a0792547c29f151d1fc62d685ab012a20943b2c4970ec9095e00d825705361fc41794f5b8dee130476cc5f30d3a17dc2f885f29ca31c943918235093201e26c4c1010ba133fe163823899bb46748b2478f8e9a1e3a641c8291905325637a853f210633fa484c9cf149116de3f787f100350ba684782e9081e006a2dac5b70b6a02523c7c6ed1211025e18c80990a8a1e3c1c68097049a0894634c75318d11e3e07c85ad0ba9025e04b83190132151429f838d012a1bdc2d58d89192a03fc1a3805721a90bf6894911a812f0c641c6834d069603e411280950ea60bf204ac095012d0bf61c68319069608941a680f9139a02642a2853f0dee16ac6c4846f0b9a015c25f90ff05fa006c69f878f0c5902661c68f4320aa337204bc099012e006a67fc78d0e7932568b185450ba931d62eb85d50b4e18b261ec7db0dea1edc40a853b0f2930260b5864a968f1edc2c5881094a73994207844493c3094c3a9894687171d3c1c549d596ca19645c1499d8fce26724d6c6d90dae163431549a7990217ea4cec7e50035265e51a844292a71bd43f28e5108a2159c3978ed9181d251e37a8c748e5b2bac5828b4716b201c45b746eb8d621acc25d82fb003519d61be8fe0889b084c0058015066e062c4d643fb910a3d6c22685c487bb1ab479182530a5e30240e1836509824542130c86305ba219a0dac397192905ee438856f10e501262a285cc807311f4573401d8ce2119c3a0401b99fe0064743912c803341dc375801b003a006401c88790f96278201cd0770dd61f2c78d882f13d633bc02190c1007205ec4ea8e47036a33fc376801b003a00640248747227d05ee67f86f50fb630f201cd0770dd620bc4f48c6b19fe006413088650fa600e41fd8c3c807341dc37587cb1e3620bc4f48c6b04c2219c67f88650fa619e439691170d26006c00e8019009219d43a1817b073e27ac6548cef008643044a38039214a24e43a389a71b7635d40c7821707b90986879826082f741dc02190c1003a006c00c899d02f6100c02c895304c105ee00e8019003641dc375882f13d231ac67f804910ca219c3e986790e5a445c344899714a633fc00e801b104a1bd40bd508d86760cdc0c582b7211943e63d98796a1e7007400d80190806254a696c4031a5939562058e549a6b184469a4c2f927630ba822c58d2089434e184876b1d45010e67f801b003a006402181458ea60512867c879105d3f4e87586891fa542b620b836698cb1da46325077989e1d3c67f47678c3a1d9c69a4dcb8b0e372a83ac59d0dce25ea60ec1c5024e36dc60e50718c0a12ec2fc503d8c2a40f281fcb690cc62ec27f6c31912113f7e08d81171aca01122f8c5f1038a45927ecc05509f93e16410837106713c8e29784c104a61d343768fd50d5a3e148f183231d2e41dc8d94f19855217423b6c61d0ed92fde41a8bf71ae93c0e2b08cb89d832b040508adc9d6f184c5324ea79cbe028472d4843a1ae210a74fc5a91055031e50e80c722153a564bb90ba85230a440508d519aa23a545ac4e5f9e462ec272dcb7d170a1e845c04d7b8cb217146afcb5508fa2e6a6a8ce951d4d0b861708d5e9a7f1d3c61d40af849e02ba66ecd7b00f130e611a807892bf094c61c480983423f62270c6f50eae480a24dc4e1093613142e58a06895b071435b400d9122257c2c98ccb0bbe396c00684ac860709fc13e830304791e4e3768d110a5e133620a8c08849312d424584f6828b0c246b54047872e014c0a284cd04921d6417e8fed1fbe01e418480ad1e1a1e4c33a81d7029a03c402384b510111e4e2c490330fca3ada124c24907ee0e5c1848e5e8493092430c861f234113360a2839701f607747604047872e014c66e8079072e014c18485891d3e13dc2438046849305141cb805302a63c0c73780f103ae354481f82490f2641c42669071207e051473781d700a60e5c0a980ff0eb234fc17e801d1e3113363b584cd09f2150466e8078a0e305147378053072e054c078903f03ae092483880488f2717e42598792a07f0514029839702a603c43b5839700a60c242c1827f1e1a13ec0fc84b1008d3546029903f00a60e5c0a28e6f03ae09246a886b720e241d2124c2250492006a83ac053072e05140a980f1008e176a838c70300391ade35b80a10d793f7e11783030ed63c32781c39701f63bce0ee8ef2828b1dac0a24e958b2a164c5b54145823205141cb80531fbe3c0c73f88430962045474a4fdf828a0e5c02980f101f604fc83892291fbe13e425891bb108541c60118e949fbf48a4243905500f20c0c7ef42fd84a20bf413f5033897215f427b4eb78a8a20520a2c145072e014c184876b1e1a3f7c82a8225022a011424380530ed6162475b84f6a01306848044fdf84fe0d7c21f4f03872e014c77984fb09f207742a08ef1a0aa456403c4eb7872e014c184827f06323a2408a824f108612c474ac0451cdb0894125827c9bcb0dc418880db0675376e6778d75042626fc65486e11b763cdc19783db12f6229c2d088be9577083455d86df0e1d268e2fa811b1345) (q (ReplayFast.packedGroup 6 0x17f426185f2a3433c441b0421b88fa20744ca8d930436084c7cf85391b3945fe0d281d0a2eb1d34069516b894a41ca8b1c7531e79456630a85d6a087078c0da4cd58e0e410a270c7572406138452b83230632015c66a4ee78dea3b9a8abc1c3024d3c3e7878094993f184c64f51519c322cea8a5c1f9046d138619284e091b3043406e85c511b204e28a4c123024a35928a2c1e11f0d450e7f68d291a564506378809491070834441513f842643fc3bf512d83c60e0c2234c81a11e176c7ad824f1901444618484171a26448c6a181b72221448e20b8381088123b6184858d0ed6434c40d8a3720b207842b788ed088a0bc402150718d42046c838511784b201120e7c1a5039d44363a68793184d442e18880df067543fe40e88210a9d43f637b86f9245143d62ff904ea0ef443c11580f2a01301140b380d69eb718247e14bc58b7640223f0c7e11789269e84789a69b6f20b402c4cd986463362616c17323f119d62da8c2c8b6316c47ad45ad864241da2d5c3190ce90c968a480f882fb16ac19240f9864605f204ac0f9012905b60b6809482cf059c04a417382e60252091c123012903be077809481e703cc04a40f181e202520bcc1790129035606a8094819b033404a43258b5a02520bec325012903460688094816b02d404a4021804205f200fc01f02f9049e00f812690c32c4c4818b548d732ba4576865915f116ce57c8b1319d62d52280c3190a0219d408e85db0852109c8a2915722261ae412e8861012914064148a09024a16cc08e8db7082e140443b48cb81fa232a856c32904dd40a68ba8b609eeb100c2214ee79dce3a4404a416f82de025207acd2b01ea0d327b9c5a90a3a12447ba4a198b2628644194f2d8b262fba194c3270651324e00d87ef192533463028cd08b7b20742de870a9e13209c1b282051e653c0e07d8d4c90db03fc4364eb7941a219a750c10b21d5392604380890fb132ce2088442907f186c41f4117822e44324b5d127082a1d0466e835f22250e760e391ea872b1da46598613108a32cc1ce839512d63ada60ec8271c923072718c5550605380e4ce8742847b476c11e80771c6133563ab838919a925ae7b9896a89f7160c27d4cb39966041266ac1f31ad20b0411e4c1d8dee1be404a4c19898235824d8c3c913620a8a4c1c98315c126d65ca89b5169d300e1b183611e12007c12e49b5964a2c340388af2929f31bc6f7489da1aa205a402c47d169d1cb63968b1c8d9f1bdc8ff40d781ae0252366c9ff10e51af68148b22823f006c35b9146808b047c022468d8d1a2df22e7c3190bb604747448c188a7b026c8d543ad8eba3a82161c319082e0d8416189ff10ea1fa473c81db088e201c36c42c3882e344c18c8301228e43cc68184410d3e1b3c36681991c0630745258cff1ab50afe73e9004822b0dac57e837115c20b0c58481151e5a21f408e8b15215a354c73e9156822b0b0c57e837115c20dac08a8aff0012105c15f8b051cfa3a1c2e742bf882e176466a8d52822b0b0c584840b06d62bf41b88ae106423f845828115160e43b40858e7521bd04561618afd06e22b841b580a100122bfc190840b057e04541b142bf858602840048aff08160dac19086310a7a34541e1817102ee0afc4a78b0d24aa1af418382930036267444e8805136a00447818814857f102c1908aa9146e0afc5238a4b16262c3c58586e1075a1af692a836104b20a8a29ec2c31612028457e800915fe102c1b5837115c20c847f0882d079a39941f38b13180628843cf86bd0a2a14f42888b0f012a1e8458589370de6034c39146bd8f3e16a405086430c96378c35e85610ade0eec2a38799093240ae58787a11615300e3318b02932f1244394494f89c6009444e43f99aa63a245e8887085872bf41b8836b20562b840f190f315fa0fe44a7801b082a046422184470586265c30f8aa3029a066c8768400932f078c72e90fc929f2c4c0f185850dba1b6430a86970d472c0c32c8b0687f3078c8798c0307f2006c2c286dd0db2182430a86a30ace15bc3138b15129e110c4cb83e70f922bfc80e90f5061a2c3c7e08b0d0dc21d1c585494f8cf2100c20590ff10ce2bfc3e187b5141e0c34585894f161d40ae57e837115c20dac8628b1510f23dfa1fcc3f9205543fe8de885a9807078c20a8c03132d43ce180916aa18b078c20b8447060240164ff8d529e5b2c2443e8b151aa6105c66ace7d1b461f8c3f484ad19a939ae0f183f7191a3e4c612ca371849387e0f1861f0db900e601c8ae88fe71fcc7968e6b0035343e01186f31a1d0c7e3768e1e863b0c7418f809481eb03d404a44df89be45fa4ffc6a313fd342e064834c97a315bc35b49ff8d4a006a194c3290129208e26291051a1519c62b581c500350c163389005218a0e0413e42ff93fe208a13ec2530ea63a6486e81c31e22448c88686f90e86048c08a82ff220a015c182823d04f90bfe12987530e86435c00d82ff23762f4427391db10294316338900504a61d4c1bd91152236070c7889123221a1d0c08a80ad05fa12e402b467184a61d4c37b867106f60c64788911a8ce31d4c12986f70e8212d439f899d004619c2720c387228119c6129875306120e04181841518d2015c8628e408aab008c37c867081db04ec09e80b701d90b7e40888130b0a155416f87989fab3f543a086712402) (ReplayFast.packedGroup 6 0x266c849921b039a00dc69a84711296164c01a41cd9e36211c74c813f20561d447d28d9913d633cc0e687a114ce2cf20e6c1cf176a211c7b881cc93371d446d5841f185924d61bc874111ad12864ce8ad70e85030631180c103770e0c07c874112c60d8a060c4a50c463c6c5da88471d3204fc81591d90376073c849921b1f4a20cc4f489f318d61f0467489af1652098c72d80a11cbe24d450c86690bce177c7539235007a030440e859d0f5a1eac01380671d7626520ddce9900aa03e43cf88470b1a27b4505921b19ea187464f801b133606ec8b784a0941716343a8879f141527b62c680f9108e1d443cf89ed2436282e4088741108e3a6409f87d30fc61cec72f836910f2100c62c49ed8b1a187436947418e8212d425c84a51e36211c74c813f0ea21e7c4b189ed2436282c7ef858d03b637c60e286d89417042c5da8847039e12b488f8e5f126a21ec74749ed92c603e41c28df1222e0d823a0c10b1e362ed44238e99027e1d446d59183023206dc0e2804500aa1bdc6b087410fa61f8c1ac8e5f23f2073c49a887b13da3f4c4198e5b2436282c8f351f98ea21d9c69a89aca3071d443cf899d0e86096c8e1801a9e371d4425d8dab2306049478d51838ea212ec6d5908f186e17dc4a586050cc6073a74cc79f0702139e12990d7064a1d4474c90dd0386006c4ce82e323760bec27388148d1b21e442384cf0d1a20cc09f82532306478e20a8e40a307211c09f836b0da91a3643c882d13d231ac4328863080619e4346918908d6460c0ed8b0b036a0e0412986d580ae02b2235c32102ee0b946458e97246611ac08c81b70a7618ac36a5183880621e44168b3903b601648da837911ae1aa44d681bd1915452620b85ab222144a635586a7003543a64098efb0ff5424e70c8dfa8993073c2648e5e839b2b245cb87a714921ea44238fa51066073c3348d9d13e626bc4f487c118d61e7c753812f039a397c2b98d489ee31a047b880a11cbd3a9e5cb87a70f522b2452488470cd2019c6ce8977039a15e42a5854d16523a9a0e6cac9151a2e5c42386c90ca6073472d80a11cbe42944f34fdf933a43a46f847398982449c07c83690e7220aa7c7c41b223d3c6e4ce8c19024537c64ce801b0602204a08dc4c10986452208bcbb90bee17cc08d811719b92ee64128bb9211d35a626084c31fbd15d612987428773015c6b4412f825e073e7c78b88825f24d443c88330a7227cc4d7923513d231ac43187c113e2259c33483b90faa33e42558a51172e179c3d6888f0aea23a409781ce877321e441989e918d6218c130886713e626bc3e089f11982277471981a5035e1b242f384d307722e5c5248b9516721ea460a8bdb002e23ec4898df120550ee63d087ad14a20ee24eec9dd172e1eb45ee49dd8f521e848e349c18b0a424c34b8ff90a1a116a49ac5d90d02460a41fc54708db3fe422dd05900f104fe22d89c1243626cc41f846d0b562ed418c8f1b1d120dac92a801b133a325c1b082590e3a12fc6b0810b027e41542bf850b126a32bc72f49358f3e21e441789e90f8243ac49a8e5a88db3c6c4d9845b107e0c64744899d06d61e7c89491c3154627744e6846d0b9e41bc0d0446d8f3e20fc78d89b308b6270490d83191d12267489489dd2386105c72f887908060dac5da882f13d231ac4338d0d0cf211b40f191839f1e46224eed055085a2772236c319139a11b485ac5851dfd11b64a58bb50b2621e4551862502ae0364331846d00653e96065887f1f1f1e845c6413f8886110409f830723f13c6e6fd845a9ba3187c72e4c798d2637425dacb730f422dba4e0c83f136634fc1bf8fa1230520fe22d902b06d646d41b7921b1f2a116c4d9902b236a0dbc90d836b107e252c08286591cb5252e5b187a116bd188e5a887a11699116e4d9836b1b722e6c589845b165630041b7921b0c462d5441f8b671abe307c4e08be918f23e3c5b38dd30b8a0cb44a5445b86d626cc18c845b12c6235c08c8f1b24aa2e8a4b1c4132169235e18c8bb4907344a42d5445b88b620e404e899d174520e63cf91c31745116e5d1845b1d0e2ec222dc9b306d6478c5518ba31f4a2ddc18c8e89133a486c6dc879f11ae495464b83610036042c12c871d097e116c5b380ff1439116e42e921b0b26116c5c891c1105e345c3be445ba43636e41b58585237a142c41c85711cb619e4875898d08b625ea46bcb5516ee0c64744899d06d62e6c8f184032252235c2c28817085a27345b38dd312c547e66d4835291af21745c891c111ae20ba7d2c5ab20de449c2e78dff101126ce8fc91d920560dcc90d836b1f2a26cc8fc902b23b20dcc90d836b1f4946d68da8b22a3f32c4c57c837324360db459591e39a7e2e8a8eccaf50f422bc28ded055088611040f08991860e01e24b7c9ff10e9116e3188b1310420c2c5cd8ba90f4a1e8c6dc8a5915b22a743cf898d1322215c4b78979141e27cc41a836b06de0dcc5958af903c643cc5d191bd1d122d0400d899d06260c542a48e870b0a397c40b845b06c60d8412c871d0896056c442863b14261dd4435445b86262d54410830b17361e9452c8ad9153a100c216886b139a1dd45b38d5f02be12a422d51c38ea2160c4084c6d98da32628dec3e106360fac1bc840b199e0d848d583c705ce080415d8caca35746ac0de801ea357033c0de8020a353))) (q (q (ReplayFast.packedGroup 6 0x393c527817d1b620a7c8f784ff003645dc74b453d8dee048a293cc4f18fe1d3c5ca8b0d1f42263c6278c7f188a1804256874f0a4e2e7a256c74f070a14f49048d531b4615bc2564527989e1d3c6228601070a3e844c7853d18fe2a2c5d2838515e62e2c5a78b712326013443d86b1063237dc4c68a0d10ce100c2938cc3180609740fc810b1e0e437c4db8b7e8d630e144238b2511a60864723836d0816270c8a7889b1a391a2e2cd868b021e178a348c0531cda163430f8ef709fa1174346c0f10e3a054a311c6a11ced17762b687fa8af71db441e446b81e6054a16cc3810c1a014c66c8e7f1bd6423c0eb8fc31e8a006a168c6b10d65073e184858d206106ee2c28962825f16145354035806a37ea08dce8113fe21ba088c1db100e162c52940638d4a3e3a01ac79f108e00d4267846b02362ed40e78e5f0aea04fc70c921b10f23084097806313d2067c3498c6b0f823f7c4338c79080606bc2c9859b0bce252c72d84a50022270400d8d550c4643f4848406385a2211c3cf8035099e11ac08d8575027e40ac5da81cf1cbe1a3443c8c21025e27ac4f889e913e633cc6608c6b0f8233a403191b5144641fc0dd811113ba0b6433c8a9f00c2219a088c82d09561a442ac811100b210244668940837730844f98ce913d231ac4f8896710f21a3402681bb13ba12ac2a684da837703840c48d5880c71e7c01a84cf08d6046c2ba902b108e073c72f813f184227cc67489f112ce33044f48bb5025e21e4168868d06f206ec4ee80630bba4764026857b041a3cfc648803f185117761bc83190f3e00d4267846b023615d442381cf1cbe04fc61089e90f8231ac5da812f10f23a240f18fdf21e62fc400d85dd0cf21a5c4338e5b0d53100c55790ea8bbb078c36c42d1908e1e7c01a84cf08d6046c2ba813f20562ed40e78e5f059a386490d887905a2308409789f113d227cc6608c6b19d209847ce86790d12083472d82d9236a0c641bc857b23b23a2400d8fdf138216142b28011107d15ee0268dc301b212160c4813c85b319b44a58189031a22e46ac91d885a3022c041807d176a1a3443c8c21025e12144f889e9236a330463582610cf23e7401682b5043236745cb90a5181a100c7de82d105b22ce4135804d23b2264c0f189068aeb1d4c1a4830906b21bdc7464485976a21e441989e918d627c466083790632022c041807d0d1a12143d487a10fae29246068fbd05a20b6459c826507c23752242c84710f220cc4f48c6b04c21a2472d89f319d227c44b3812f0d820b3403e868d14a22e5c3d68bdb11ca25cc0e8857b090a476402685dc890b0c643cf8e89090a006c4a5916b138106ee3e08847095615d40dd468d8f561e9c5cb457598d612ac796854d09b6252c026848523b10e8e2b59180839f11ac6d1411b88d6211c0e784c101f215d408d8e5f10ee0e8c726411b839e130407c8575023604941b4825320561cd41b184a508d600d41c280f9024a0da4120836306d61e7c423921b184227c466089670d1a3a248ec468d809a09ac87884da82371a342ba81cf098203e426184a5006a211c629801b06d20d84166810b023604741b5874f0ea6476490d902b009a21e46108ceb13e227a44f9896718d633a426d813b189614cc2a686a88d1b15d40e784c101f2130c2528035108e1a34629801b06d20d84166810b023604741b5874f0ea6476490d902b009a21e46108ceb13e227a44f9896718d633a426d855910ce04ec29981a70d5306144ee468d839e15d40928e97211e1ce22bad127039d13266d7812306be1bdc3a2435b8d3a1a8400d43598ea615d20e7c46b1b5e00d442381cf0216047409191d90dee30641a487450e9e40ac09f824106b20d7c90d804d106a27c44f98cc119d209ac7c8813a839f11ac6d7908f0f3e211c2fd85f70992073c346840312c6105c2b086a71cbe396c1ad9139027e1aa490d874f10211aa66368c2086b7209c1ad468d8f3e11ac6d7908f0bf617dc26481cf108e188c89486531cb5188e12d87151aa91326350869d0d96485c00d446b8fca26742358bb5024a13240e786a10c4617ec84789631d2d188e2358bb5098203e442387e31cbe424c90d8879133a11ac5da81250fa61cec1b2836906d6100c82b44c9908e1f8c72f9093243626742358bb50fa6188c09280f909821322311c8472126486c4ce846b176a04943f18e5f0fa6316c39d84c9991e38ac72d446b9c32211c3f18e5f0bb226740cf87e70fca1f4c01a84cf243621e434687a10f5a2a54568882f13d231ac4f388651332218c0e784031cb619e4348846b167a101445988fb09921d4c1298e4122360e0402b8e30899310142018847243621e441789f11982067c815813f00b246d461486a923b201347f141bb9da6396a01ac79f0c4600d4060c7e5238500d631187411d321d4442380350dee12d46b091650fc6030469f81bb09924544190841f070a0d8a0ddc7671e3a0152060c847096a1d446b087e31cbe1f4c37b91651e362ed474c813f243603048ec81cd0376073a0e6c8791db506ee30f921c8183211c25a87511ac21f8c72f921b10f23c6c5da87d30e823a6409f8129106601544f589e9130231ac4f38c0d039e100c01b8d3508e2252c6628c97236900d63118751018200d44ce91fb003500d674c81bb00aa476478d8bb5108e04fc3a88935236a) (ReplayFast.packedGroup 6 0x33cc19587010e9e295c2bd8ae90c420db458140398c3604141ca898119de0c3419583851b2e07cc3a78a57108a18743038763144e29a401c8aeb107a164c570866b0b8a25ec3368bff01be39ca3b1ccf3070a0c341e9874f108a181c30e8d9713020cac0728d7d107a189c8138b0083e7186c0828cf3070a1d3c6cb83d3061a295c4228af10c3a47246be8057041a07cc585461b870a186a310c3d3061a0ce4611832b14ce22dc1df461b9f2a211c81443f18dea1f9a1cac3951572188456a8cf30ec6308c10680bf155208641f840bf817e1da41cc83090c36185c8e847639f4231fc552836d1551188667983d3061a210406c83390ec621e443f8add0c422b123b1ccf307a60c3442080d906720dc4552805f00b601f403f805d00f61d8c8e3833d042608341b5908b155220b41ca8ab914c2287c4988ca918c636ec3cf80350e0a25ec1848953158218e42d0890b247d254e0128bb501e6092c13c484199e6017c02d807d00fe017403d8763238e422c5548395157232a418688410f3e318c43c887f15ba3b045628a07157a166c4bd86df0dc22b3456889530ea6018c8f58a30908333cc02f805b00fa01fc02e807b0ec6471c8458aa9061a21045608653158a31841b88aa51b4e2af42cd897b0dc22b344f08ad098c332a44208ac10ca62b14679805f00b601f403f805d00f61d8c8e3908b15520e5455c830d184631844bd859b140e2af2630c7050dc22b346318ad110f22b743f6916290831d8c1ca8ab9195218c4760887918c600d401285a900fe01f403d805f00b601747738df48f9b31844174763905a0e5455c8cf319520f4c186839f0f9a2b04760887918c61e7c3b18e0922ea21042d485d5092201fc03e807b00be016c02e80f9221a37d2420c0d9067a08348cf872b0dde398a3b1cca90f9a3b0443c8c630f3e0e5455c8ac10b5220b43b1836f06e22aa455291750c2a40f478b907714c91d8e3e68ca91d8221e4631879f0ec51f363298ac51082166c55e8395157233cc1e9830d0f9a036450347cd8bfa164419c8f8506de2a943e68aa890830e5455c8cf319520f4c186897b0dbe2104631887910fe2b74562862118460ce410680d91902281c6478a4b03c22b343a387e30e7a357422e84c5220a467436c4c8f9f7e2b32420c79f0ca62104562490d93e2259c46748418ec60dbc1b88aa9154a1d7c184912d1df6258a3b1c07f00fa01ec02f805b00ba33cc611820d1f7e37d2310c36f06e22aa45528309082e44b2270c07f00fa01ec02f805b00ba1d1c6fa43f19f9e2b221cac5bb19e6198c32c8ac51582243456a8105072a03640728aa50c420fc46638ac887e3188467988411552299c1b5906707e23f321cac5bb020a01fc03e807b00be016c02e83d3061a0ce419e836b072a2a943108aab238e0864554875714ad0e562dd810506da2aa43b183950dea1382486c6591d822b043318ac507a60c3443c8bf5154a24342c98cf1157924364868aa9061a0f4c32c8ec110f232a4631879f105a2b04679898112f6323c06f833d041a1c1456491751eba1caa647c30d12f632a4760887918c62b0403e807b00b624c464788df1216058c3078d82991f0c344bd8aa90f3e298450f8c8f11121ba43bf8ad1159a2b2401280f92219323e22586e301f22b248868acc99131c1484d490d99521964760887918c620b403e807b00b624c467983d3061a0dbc02c83390eee46e406f85bf02c625ec470890d0c1d320624b86110bad31b61b683d303e229ec12f832b1ef641344728c6d106a020401e836d13e633a40e8813a98db20b442386c123ca316e3298c5981422a12121c94b175e0dcc41a89eb19e629ec7bb89f112ce013456e8a5d15423dec6ce891312e62e94121820d18b1090e1b9883513d633cc7bb89f1198201346f28f3f04d22f6412182f898b31bb43a38fbf0f861c9c5d8847110fe42ea625c3190bb6432c7f04c4586323d5a604c0a112952fe633f801a97db252c58a836f175d19d62da86751eb2192a5efc74701a52ede0bb8bec976b1d4c0694aaf863a20aa535c319237d00c6159922d1b3a0dcc0138959021a00c484e4a519bc61adc3214a238de203c2505c6e5062625324f6c25304f127762da819b1812147406b49c1a4aa0ecc1b14187830e062c09e49b781e6174a1d1c3810e060d8c8948963074617ea4d8c49509f9266e194882a932746dc71c494b9c322e924a0c1db14a524d63cb879b0ad2147a483c3c31207107c20e801a91a7043c0868bc2919b15ac3a148bd904e1be437b80950fed18fe412908f0e7a1cfc261863e8dd71bac70b48778dee1be404a483f894a3b4a41dc10b1a25184e3098ca08e3f0c8445e85a91c9e3a445db81790b5a192c5e9801b223a1c7a401c96324aa006a3f3c7db0f2d1f3608e86231fde1c0c34e801a8f8f0dcc0268c9088a703ac0058ecc825b12a422983a1025a13623b6ce9f23cd1d9e6758bdf12051d0637991408e77322419f47398f9a216a38ac9ff200e006a366c7270e561bcc3788a4b0f8e0f940b689b08d97336464045418cbe229a213c0790da615042e641078852109c41d86cb10e60bc43f48803020e006a365c4290d671fac4ff45c781aa373a214c86f1cf627fa213c5c7084e10a400d89ff17f1171e2e3861301422dfc5b086b18f9619645d145c78b8e1b3227fc6f50642)) (q (ReplayFast.packedGroup 6 0x6343cf80d91cb20dac423832b0d5e0dbc1b8897b022a03ac36f88c111b6058c318865300722ba4821880880731d7c1cf80390e4a1c8c113849101f2035c38e804515de2bd486a82de8d5f33cc18683d3067a24c46548c6305560ebc05c8a15031a396408f8011175e1abc07588c312521d8e02c83768d5f32a463180110f522e9c67983d30d5e39620f9c1d519e60c341e9833d195206346318e59023e00441ca8931073e16442df80bd03e61ea41558a15075e06ac31c816311be23140758371174e2d945c186ef1ee61b4607c882a83e702f42df85910e02063429c879f01b200ac1b5888f0f5e231c3b880eb02520dc41b68b6516220c243af85d50922125c07c8057221a46ec87441d599e60c341e9833d19520634631802b1cb2004401a81d50b7e02f40f980eb06e21abe1b68b1113c22e82021c88f11c22d942c881590c7222fc0b18b830d82067c012864717a6391435b804302461c0a0f9cca907a6318c29c811f072a24c418688c1118e236c44787bb055628545ce83af080e18e40b141d599e60c341e9833d19520634631853900563964008839512f607cc1b880db15322e647c581d483e70c346548c63006a1dc467983d3067a3964008832b03e62e641b7811513c22e52352c65901d507ce65483d3031a318c29c802b072a24c418687bb0efe223c45588e1118e243c229923f0cb207ca01cc825105205f41138039231518de36088be8c1f1bbc8cf41f3995219b46318931061a16fc06f897b02c606ac3bb91b903e6183a2adcca90cbe318c29c839512620c342ad8636854f0a9c3bb46378af625ea310c7ed0851159e1ca8ca918c6197c2b38c148c3b40544bd461b9952318c2dd87a907a636ec29c86c1072a33cc1868c4718460ce454f88bf01b230547f985d111e618542b38007007629a4636821e8acf14e41ca893107a60c342b3855b12f5159e37487a90acd163e2209173059110ae43a90590b0a47aa1dac6a510dd047e15f811e835b2a6452a8bc28287018c7ef411f828633cc008861b171e047c5c483b51f7e2e2a0a1c61b02862c246798011171e0dbc611820f1eee047c5c48a45151202840d681ef108e0e544bc893107a60c343d98a4b1e4a05fc32e8ff3114e056c2ad83ab1b0625ec201842b0f02447c33c863a8287105c42380110612047c30d8b8919e62e3c1da83d3061a0cac0a183390b1e1f141c082c88b1f0c243af8f3d1df6163c3f586d116ba2f1c5f9414386121d7c1b583710502111c577814303ba17ac51643b587a6211c195839f041a39641b78371022a2bbc1848231082e448c1da81b48c37004405081ad0ca607ba2c7c75f06121cac77d881b0932125c2c746178ebe0c241cec381050107be5c1887f16f506b608f80a1002233cc6548c630f3e2a6c7a481ad03de308c1068fbf16fd07be050832b06de0dc408a8aed0ebe0c2420b8f3d1df62f1c3f58f64835b02840088f49023e2a6c42388090656194c0d6836f06e2045457786af171506b61e98ca90ca62914544865f0b76318c29c8395126233cc1868c2306720ad445588a7121e23142ad897b0dbe15ec0f781ad08e2125c5a5883113e2259c2b38453247e01341ce815a8acf24c47f987790acd156e31c85a103d6360a1cec45909b1047e0508701195200441ce8b8316f621fc63180350fba1e7c498811e873b194c42380110ab602846778b8f073a26fc20b8f25146210aa1cec39d0cba197c5228a8901420e544e3830d114e10c479286e112f618dc2d082890f110e76380839c8acf056c1d7455b8e0232a4631839d886200d208fc7f30ab500467e7811f0a4e004208fc39d020e00447e78931023e2a2c4a187dd148e21c420181c70eee0a0c4548ee50d6e159c3ce88250df61bf407b85d4823f0e740088fcf1262047a2bdc2b5224232222adc57b10dd047e0838a8b12861f744388403038e1ddc14187991cd2159c772811e802300444a5855b108e041c404457b90e2100c0e387770d6e0a0c2b387988ab70044604439d8022252a05fd19d073900e614182011c6a0ea2008c011131e00e2008c03919e60f4c0088fcf171202fc72c855b18fe2c222adc36d135102fe1068219017e2c22008cfcf19520f4c43d8c630a721e7c334865300720e54679830d006a1dc42ad8b7d14921ebc15a833d01b242440088c4e8ab732a443d8c63006a1dc429c86690ca600e41ca87bb0ab62904455888f121e231c2bd820d043202fc583457b8b7624c467983d3061a396419e845306da31fc583455b995221ec631803507a61e7c01c8cf3061a0e7c2d480250ab60cf406c85d51ce217440088617093a40843f0920f00ea01dc52890811bc615bc05982a11cd1156e654887b18c61e7c1e98025007216a43dd87710a7219a4329839512620c3401682131156223c48788e1247e3a4405a8163010e101c146877683e7021c0b14039807207cc2ad86631ec1156e65480390e02186c0828cf307a6211c2ad86f50af621ec8d8455b99e6186c0828ca90e9e1c0401c855b10f615ee7ca8c7f06d6299c584455b87a6211c1cf8c6323621e7c3ed855a83e700e430d810510ba32a41e98847073e3714631879f03e61c048d886f50fb61d3c2ad41f399520f4c631879f020a33cc5af87490dda1c941068e5906d6365a01cc61b020a00e40f98fcb16bd07ce01c861b020a) (ReplayFast.packedGroup 6 0x9c667983d315d20dc40f88180804b16a42dd8ca90022211c069919b18c61e7c01a80250ee2010c7048bb50c620c2429c8039056a00b41068395061a0e0407c8279049602d40c08a6915de2bc433482130e0a229c444897b0b3a2bac09183a2830332a463183d30a7200e415a802d072a24c4679830d06e23b5c44788ab117e1ebc470890f1b32084c91f89e902c631ac71940439952004442380d32336318c1e9853900720ad43cf802d041a047c1ca8931061a3d245c782710cc619a45b288ab121e0604588857b061225ec1c0828104f2015c12590611732486c1098dbb004a48fc05a8042842b0e044f641818656097c8f240d3807200441ca83d3061a034c0c085410ada2bdc1068219173233cc6be8b6506da0ce406c8c8103e23b5c10a85250cba281c5c1905b2122124424d85770a4227245258719174236ac0b791df240d15de3d9860e842b08645cc821515321b04016820d209622fc7f98ba11f562e9a2b6c0110a820604069884706560e7c58883810d5d15060c080d30d8233cc423839f10f207d42a08a9f05551506195836b0d5e0452155c30d072a00e40168ca907a6318c29c857b12f6164415a88ab121e1b044988cf3067216fc45f845b0c72001c53e861b247d07d601c8ca910f2318c15a83d30a7200b41ca893119e60c348458db706de46e419c8a9f0f5e0aac2df86d483031b0401c802d072a33cc65483d3061a07d443c8c630a720ad40c0908b1b6e0dbc54f8c210f5e3384499418190f200440c08a6915c2116c5da8aec88b700e46548c63056a14e401683950ab615020c0c039195221e463182b507a614e4016839519e60c341b88bf51dae116c45f88a7010a156a069c6c10302034c0fa427197be2ed41388b9883eb004401c81f50d4a2c420fac2191ade2e62069c549007200b40088395195221e46318539056a034c0fa85bb08b629a457685670cbe1ebc45382190ab5116e01c8ca910f2318c15a83d30a7200b4008839519e60c341b88ed7184222fc31a840700b23ef42028a6d067b1d4c6fa41f5807232a443c8c63056a0f4c29c802d072a33cc423830d0d720dc45fa8ed7184229f45ad8fbd0c69034e3cf8bdf01a63be401a41818b0a02743608039041a0044654839f030221e4631879f1df6204418483070fbe15bc2b4856d006a41640fa872b00f2123c24a8eff067a19242d780b3019e17ea19ec039195221e463182b507a614e4016839519e6211c18686b90d460dc45fa8d991b6e3b5c51e88be8303161401c820d002233cc1e98847061a0cac1cf8af703022d940728d7d06722c441b58309050209e440d805704a6163c1af89d519a244c20c0c01100720c341068181162208645cc81f50d2e1a745c18b750b3625ec5d086df233907d62c281f51df61cac183849908b50606184838115b609e201cc11f002233cc1e9884706560e7c72c836b007247042bb8baf0c8a060457b836d16220c243af86af1df63bf42c281f5a0b2292a0c0c645023e004418683d319e6396419e80d9007215dc5d7884723820dac0f1818102a2369c8798119003207d43c0c5850fba1e0477f47dd8b0a387a0fac5850c2a310c81c8aa30ad6125c3ae84f28303211c08f8011007247040f18645061a0f4c6798e59067a03642bb8baf153200ac1b5839512620c243af81b50ec6100c3bb91b9030202e40fa801915ae3ac413c8ba7044e0a14144861d16ca05f4881461d805619ac2df861d114d07d614181e3036a2a640cf81c321ee18543048b6516ea164c4bd86df03ea1f74444907517422e9c3ed90f88fbb237c32c81628c8b0c34008811f07a633cc72c833d01b200e42bb8b99175e211c8e0836b0c8a2c441b68af703c643cc0a88119003216143ee4151829a054430f8aa28fbb078c36e86d90c2a1e0634b89d48ec7078c0ea4645823e004418683d319e6396419e80390aee2ebc42391c10d8200ac1b58395126233bc195839f0612191457b80e501c21a9435785851df620643cf858f0fbe35b43888403174e25ec29a877723720a1436ac639117d1abe1848963088e163c0ed81cf0032015c8dd46a58ea62e82322c011023e00e4184825f061a0f4c6798e59067a15dc54c8847238200ac4988cef0252410c0f183770806258c493892923720754461818101721dac0758f8b1c4915de42391c106560dbc1b88879022a2bec18482dfa086078c4b181d503e71d4c5d241d58b0a3bec40c8efd10a500e6679830d07a60cf40158e59072a24c46548c630a7206340ea870103e600e444787af11c2231c16f837112f61de41d483af035602e4352816285bf0c340088ca907a6318c679833d03aa2e843cf8e5906d60b7c57b80e506da2d945888adf0aee1b5216fc129023e00445d78ca907a6318c29c8cf3061a0cf4015818d072a00e45ed892903aa1c043d781f31cb20ddc155cca918c60044498830d12f601643bc8776807333cc18683d3067a32a40c68c631cb2047c0088931055628541d781ab017200e432c91c902c6237c49582df0ec62eba16fccf3061a0f4c654893118c6285401c91c90cc616ec3d482a503aa39641b5811f108e0cac1b781150ebe0b7c57d8aef15ea1ae47948ce71d6241ec00c42df8806410c3318847171a2784322403999e60c341e9833d126232a463182ab075e02e40ac8a150356100c3d481f303aa)))) (q (q (ReplayFast.packedGroup 6 0x86405480a504cd0dde0f9894684e31bd412f89f904e208fc16387e685bf1ecc1f8427184be27e40f98f530e420fc2121cc5f205d07d60f986f50fb61ed43ca88110a7628d40d141f386ee090c16f836b0e8e1bd412f837306de2a9455683f71a9a3e4c18c834b0f7e3a2454381f303ea1cc4855424385be1d1c121837706e60dbc5528aad06323a2456c8ac510fe20bc4f989af246a19e4329866315822ae48618f4a84872b6416f836b00ba017c03d807d00fe016c3a391c704be0294055874f15aa0dcc1b78aa5155a18847c98add10f2090c30f8615105e2ad455c89f108fa272a121c3191d12078c37a82430f3e1d445f890f3154640e400d8c4303e61cba121c62115ba21e418c8e8904e228044b287510486291c55181f3188509c618c884f079a0d2c8d68ab90cb22b045f2882f0b6a27c40fc827085bf0b7c1bbc74f15a90b7e05480a5106a27c4660896704d6090412142ab95ba21e456c42a795ba1884562427192ce090e37a80a501561f6c3a88a970e8908f624485d283eb1bd43a2912506c907ce37a873304b2096c078801b0a321e520f5c0a5015630d426d41b58baa11c455d41ab800e0dbc6434183a0aa31120b1c6f52045056e1c789de825b001c6c740258b522204321831d0a2a026200cc39906121da46328e85050207e411e400b8f26410a003c3d3108e0c341958cf30022047c00c8baf000e2c545f691e521160ce45ce80d9001629ec1228afb16d218546408aa31885002e67983d3061a047c00c800717da0ce406c8011175e2c548458b9d0072083c7cc832b108e4794550802d072a24c400580250cba22ac453890f118a16844bd865916d232045ab8a0716f220d44f889e912ce1f040b1923f08a604b40ad416381b2281c5bc8aa1005a0c347f9904b048626ac9288afa80b318546214043a40a3602012ccf307a60c3408f8019000e2fb419c80d900222ebc58a908b173a0cac42391e5170e009429a866b0a622da46408a6516ae185481d8834804b00e40168cf3023e004400c8baf000e2c547cc8395111e2384455890f21162e745c38bdf0656211c8f286c107a60c345f68339041e2a8449888bf01be18745d5923f174a1ecc0b1819f1fbd002e008832b108e047c00c8baf000e47943608cf307a60c345f6833900722c541078f9921162a8401683951952318c29c888f0f5e26842b3866f01be1872003c0590086097c08f8011003200e40168395126232a41e98847061a2e4c8e0865318c60ad429c888f0af623844bd8025000e002c0f58bce80b3047c00c830900222ebc02c837105be2bea02cc11f00320c240f9818315f601648214183861a047c01c801919e60f4c19c81f3041a06ac1848129030506ae184876b21a63c3457d80e516d2184490e899d1749060e02b839c8303184472e4043823e00640088baf126233cc1e9830d0cd2060c54f8b9307560dc4201904315f5009601c89310eee46e40f58639000d006601280050032010a02cc76312c5010e0088adf00222c441cb8039041a31a45d04019804a0e0c0128011000a010c423811f2382097c0f190f300b20cac1cf80c3154600642c2878101a7185436e401983c643cc4b18019225a110c08c830712220532061c1e31ba101668378aa31a9e1f743508018808700440028a99004a00e40168395126232a463182b50a72010c02c877703d6030c12f82190f5e1de401c802d1952318c29c82b5072a367408f8011108e0c34195856712f647947cf8636818732a4631853900720ad40168395114e004454c830d0af6156c003897a80b300e40168ca918c60f4c29c82b5072a00940028043111e24b44638011025233cc18680590af60ddc19c897b0b7e3c02021c011126233cc1e98847061a0cac1cf817f0cd2060c54f8b8f07560dac0f18403225500160128039041a00444988cf319520f4c186832b10f2318c3cf82b50a720014334866d0cbe060c54f81f50756360c1b58115080607ac184912d15122dec5ae8bb5140a0a047868b6d00962d2c021882f1712087c4f8872b11ea259c238897521750016654887918c60f4c29c8039056a00b41ca8931061a223c45388ab11c223cc48780d31c12097c2bd897b000a116c003800b03d60ea41d7840702c5001e01c8ca918c60ad41e98539072a00b4455890f114e23cc44788e112620c3410f8dbb247e030c0b1808703560a9a002c0050102001c544821f0ca636ec62040d3807200b4654887918c614e415a8395111e23846ce802512620c3419586c103c607d42bd82ab12f604540da84030eee46e40f580c30c7222fc0b180811f3d010e15a802d126232a46dd8705247e25ec487859f0b3a2232012c011108e034c8cd80431c12097c01281810ca62a2422d418199520f4c0088847233620242dd8e0904be318c29c8039056a00b41ca893119e60c345768b7b06e23b5c0f88d99111e229c0c089e911c223cc6dd849a804b034c00888472336010c7048ca907a6318c3cf8039041a26043188bb5004a1c043958471074609c483080570c2d09c600888472336382412f8ca918c60f4c29c8039056a00b41ca893119e60c345ae8ae904e219a41b881f11b32305444789e911e6238424dcc6b043e38cc44340258c62010c65483d30022211c069919b18c600e44c080350ee200948c3870904e20e8e3318d3315dd) (q (ReplayFast.packedGroup 6 0x2ab41b88aa505562b141178add07320eae19e866315710e661558ac510fe029c05586c905562b1443f8cfc867b19e43408c9c845f21743298ec0804b009415580a91552452418c9111082e0fe2012cadd01522aa41b582ab045e0cf456c8319158a21f4416807f00fa01ec02f80a700b602ac02e86530cc62b0455c8bb52286471c44989eb13e637dc4d78ad10d9219e4012433d861235341fb8d4108921054897422f95ba0aac56280a915520c241b5831907322b6411d83f71e0635041178a3712c621642bf833c873302a455480470732100c88d8acc873321f441789f113d2259c63588cf1a1a11c455e866303ee2ae219ec82d01522aa440b881b0fa62ed47158ac085570dac1558aa506e22ab419e80a915520afc1cc8add15b221e41d583c9105d0f4e3f282fc87930c244f589e9195231ac43284031a8646f422081db079a43544278035076f1d7c68f43ab81522aa415f8add07322b6443c8309067a20bc4f589e9195231ac4328403237a11042c583cd1a4a205a19ec0a915521f4c19e90d3156a029403f807d00f6017c02d80ab00ba20bc4f8896709b612941ac8df487330c241fb8dad03c2309219ec0a915520c6419e8add10f207d219ec417015e25ba161c32522190aae0548aa900fe01f403d805f00b60174184904312c60cf43b1415382a6078c0548aa9191a0afc1fb82aa82a702a455483190732209404881530586187c3b580531cda03c4230846709f10b0e0548aa905862b242708fec81230244112817c873302a4554924d02a60e641618ac909c2343c5118fec873302a4554876b01521a445544153957202a455486cb157a01fc03e807b00be016c02e8d29238e0b0c30f805302a6042c0548aa9212a129482242c395722ad4417847d12190af667e86c884cf0f8469842438642439a11dc31907ee46fa11ac379218a0b0a0f9c319158d02a603d807d00ba01fc02d805f1bea099c55680a900ba01fc02f807d00b601ec0f98bdd04be386456a8235238e0eac56c839903fa08ea11ac267155a386456a80a91052209c11a87c315b20af40d58e4f156108d670c8ad5046a3efc1068243057a214456c42bd90fe21e415e43af8912173215ecac515ba09c63f1842884cf0c640544235815208d41388ad4846b0dbc18c8aac815308d415e8ad501522ab41b78c3320f902a605481f5920a2b62054c05d00be01ec03e807f00b608d48e382bd15aa07d410681f317ba02a40528d7513862fa444d89f1205e099c1b5824106c2105c8678adc857b07cc02e805f00f601f403f805b046a471c0fa820d04e2017403f805f00fa016c03d8bdd205e0af447f43a9958219f456e42bd99de35d43e74235846a386456a4235846a07d410682bc846b1d1c0fa86ed06de0dcc5568aa5046a3a2442c899d1ace1f1440843a3a2fa08da0fac05d00fe017c03e805b00f607cc5ee81f5155a386456a83a315b20eac1d48ac887570dbc10c8e47199240ba1d4c6ed0e8e28b47df8d5d1c322b540fa8aad06de0e8c56c87470dda02a405283a913e2308456e87e3156e1cfc5588241000e23fc13543a988e21e7c37681f31c322b540fa8aad06de0e8c56c80a9014a33044b3826b04820ea455a849721ae2ae40518add10f230844f58395156232a442783cd0cb22b045db8171220219d21d4c0a5015613721d1c1f5155a386456a839986de017403f805f00fa016c03d8de7238e086415ecc33205d09c61b58f9483eb07d469f8ad483eb017403f805f00fa016c03d81f317ba42fc06c82bd15b20e648e380350dc207d443c887f1d822b141d18aa5071e09c482a834a87470dcc68c83a284e3036407f82711572329c55a43a3814a029c1b9813c83eb017402f807b00fa01fc02d8399238e07cc15e8ad9217e2f740fa83cd069603641d14399857a2b6485f80d9014a029c37683990e8e01a41b5883313e633a4516813d01f62a921d1c0a5014e0dac1c7883319da2a921ccc6ed10f221fc56e8ac50fc61d1c51680630e7a1c9c080842b08ba137c17089fe857b42fc06c80a5014e0af41fb834b071e346c55242bd86d60fdc1a542a7871e0d3a138c5871c3d07d64178cab1b7507ce0fa8ad903e609c41538d3f15aa1bd405280ab057a188456e882f13e227a44b387c11176129426d8ab5063212ec55e8ed3158220ac2da87db04b21cfa15ecac5105e27cc4d792350cf2194c3318ac1157216a44408aae8487090c41842a795b230ec56a887f10f20a9a138c271057a3eac56442bd857a2ab40fa8ad903e6251c120839911fe0e545588321198227c437a8ab70816345456e839d15aa1db41c28ccf06ef22c48d542bd86ee09c455681f30dea01fc03e807b00be016c02e8fab238e0af485383b6857b0af40f989471a960e8c2288adc874707cc0fa8ad9079a251c1208399198227c447f8ca90fb61bd41ce8ad50eda2b041d1887b158a2d1c73243a3909e19643cf84ff15710e761b78c2086ef1f6c55681f515b207cc37a807f00fa01ec02f805b00ba0b7c8e3839d06ee0e8c1cc8241128d0e8e47f839515620f94514439d80ba017c03d807d00fe016c0f982df238e07d456c88bb128e303c232824106520e64558800711fd0dde02e805f00f601f403f805b03e60b7c8e387db155a07d456c86f506ee09041cc88ff072a2ac41e48c0f0f2e291c0b88c948733) (ReplayFast.packedGroup 6 0x434c350899c80bb004454c8085010229b40418aa1152221e443e8a9d15121d4c184805d00ae35aa042c08114da020c550801115322a44042842b10f221f454e8a8906122f5c51a87c90149021653e89f112ce2a440408a6d13d21f0434c808514f21124546839707b9112601d8041203d10ae008882f15310fe654883498dda1d4c12983490f2639044ce43919d120e2e4ce91068103020c5508a7d00222a640408a810aa6164c0f5887910fa0dcc1b78a9d151229a45388f0307ee1ce4735408181062a840088a99152202041b9836f14d229c408e85cf1072176c2d58a85013e130c12c8403134e2a24156c87d1a0e3262040c011153220d453e803f007627ac4f889f3198233a4134820d010229c483f82ad14d22a448668a75000e379c54e42ad807600f484b4081801600ec01f89f1198209a4106826b055a27cc6748a7d1522020401e8a1706f208ec54e838b150a173c53481390276038c06c835320aa1494331888f20c90e2e32c8a7c822f1d4c548410789761d645dc8bc8810b1d6425d860d022d020e7438a9080232a44008901b14f1006601e80410bce437c340842a802300645408a91007a01043e58a9d01062a840508f95150a166c08385e1131a0e4455b8a71002229d2041c00b00322a041c58a91193e2a243e58a9d010a020c040803d142e0104340887b0bce24744c688571952283c33389e707f22a3469f866914e21eec5ed893f13a636ec3ec43f98f962a7454886ed1a7e29c4008915106421db43298a8487170fe4534838b152110ae62c8aa087f32a441fc836b1b2e0fe41b584cf0252015c00c8a91085629c41b68a6d0eae094c71843f980322a0453e8a9107f2164c01d803d01ca04e446887c120d90066548901308a2015c224845314ee0062229c45114d22a448098a7908922a3453684530c0e18045448a7d13260fe2229ca91202629e42248a8d08a229a46508a7106da41fc47f8cef070a328c6d98a7c88a33dac5484449870a2a443a48ca50892479c542444995222aac3038a890e9232943278a7c885734fc54843f99a7e29c21d5cd531cfa0b421d4c38719b10a062b984da846708cc628838d0ebe08cc18482811a5641541fa87c5145a1cac378915f092a03c402b435d8de2390a185c0d9027229a215ec49101f1041e344867b1296041c544422f8de61bc44db41eb906a345c83641538bbe2daa056c31904a6446c1bd91151e2243f41a640ab853e0a5c0b981690a2601e200cc83d003102a6393845d182d002e0058ad5015231fc55440a793d627a46548c6b109e362c60640a58b163a2a03fc58500350076412801c80fb046c74087e90e2901ee3f8904e80bf001c643405d839e23b402dc7c9146900960b680788017016c55e800b158a10ac15e887f0f9d002e0558153155a00940548aa9014a029c0058aa500ba20d44f98ce9027a03640728ab90fe2125c30885d280bb02a4554838100ae2b3412980ac801702ac0548aa9159a1d34005405b80f601f402e807f00b6017c05580a915520e041ee8df4800b001422b40ab82a62ab4012807f00fa01ec02f805b00ba471c0558829064203e4558883513d627a40038ad9045e2b147c08bdd0dc224ec1858abd19f607ac56e83a906ba258c34e85fa8617166c2c98ac111c62ae2117c0ab06422ac40a98aad004a017402f807b00fa01fc02d91c7106a27ac0038ad906160eac55e822f1d82166c4bd86e11f022b421d5c0ab01f220a402e805f00f601f403f805b238e07ac1d58aa506422ac407c8153155a00940548aa9014a029c41a89eb13e6001c6748ad9027608bc0858add0e063d1a1d5c11d1bfe17dc55c860d07f22ad20f5c025094a12cc0f58ab4872b0e0413e86f7226d02ae0128835072a2b740558ac5004a02a455480a5014e27a44f987c119d20ea44b18acd2272042c09d8aa5023a078c55e90eb15821a5c65c86d90e3a158c2af8dae875327ac0548aa90702054c55687cb15b200940548aa910f2001455883090882111c1e68e6503b63bbc2c583998f3e227401a439581562b140548aa9015e40120fac00719a502ae0128835004a029405380ab13d227cc3e08ce9135e07d4085813b154a047455e90df1d8221f434086c883eb07d456c80a915520e041178a0915b908be4f9887d045d0cf62b58962845f26bc05380ab045e2a9419e86c8845f26bc6748153155a009405280a7015604f436480e50cf22ae46a98c67075107d60548aa90702054c5568025014a029c43f81f5154a36644f589f3072a33a45588fa9027507d643f8025014e02ac117883315ba27cc4d783ab0d91054e0548aa9014a01fc03e807b00be016c055805d06f60c641cc8153158a011c55a81f513e2259c26e84710892471c1fc8ab9012203fc2ea444981522aa41bd839902a62b14119886d04762ae43318ad883eb0094419887f03e910ae33d86811d810fe601280a5015611f437f883487332a9401280a9155202940538acd222a042c68c813a85571d7c8a1402585562b140548aa9061200945568371154a0e6443e8add1aa6105c73e8871178e0fc61688bd087330aac5628025155a0dc4552839915b20cf415ec0a701560af219ec07f00fa01ec02f805b0156017433c8d5315ba21f4340867d067a2af45608ab9023a16bc5378ac30bf618348e384a5156a1f348394399804a))) (q (q (ReplayFast.packedGroup 6 0x45ea279c0110016234a030c011001601821fdc01107f51136005844c801b0044005800c89c300440058be289bb002c0088dda89b7002c84644d9801648b21f7c00b07dd135e0088db48937002c3d84467801642c222dc0111855115e00580111b3d114e00589a488a3002c82e444f802230a2224c011089d10ae00580111af10fe60088f8a87bb004400590a482c300440058160872b00442d04349801624fa013c0110016009a0afc0110016057a185c0111f3d0c0e005900a85ff00447a842fb8022002c50942a7801600447de426b801622fa11ec011001623da113c01111150856008888483fb004444441eb80222f620c2c01100162f020a1c011001622ca09dc00b002222ba09ac01100162242046c01100160232090c00b111d045e00588aa80cf002c03341078016229a052c00b17b502160058d9c8107002c00888a480c735d45cd8b671b72357c387405d86ca455c1b040418ed613ca01fc6f70df2048201ec1e30c1a397201dc1ff01e21bc411c403981420e3c1f0831b1936104401c88b103ae008400f80f1069900e61f08cb2803318648d6831d105203fc11e401180ba00ec01c836b0032004454c8a91007a29a41b98a6d012e139a01ec03b0632017400c861901fe46b482a84930bad00ee01c836b0032004454c8a9114e20dbc1b88a6d14d21d6402983250586094c6138083060500e601e80390032029454087cb153a2a440b18034807301745488019007a2a0470b8679014a12ec0088a990f962a7401c8a8910fe02144f48c6b13e233044f58ca9007e00ec3298a85014244a4550884f10c60f343e982fb14da41fc6488a71041a29aa01ec0391512021411389e8807302144f487c10032017401e80410c2200e4052904f0b22179201cc03914da02144f88cc100ba00fc01d907f14e209a4106810700c620a453480ff054d041e04289f1198200e4536907f14e2006402e80631c9629a2031c03914da2a3404289f1198200ec01f8269042e083402e907f14e2006430886c1152204a402a8063150212ec6e58be680c7002c04289f319d227ac6778011153201742dd803b007a285c0f5813b027220742cd81851e6e22fa01cc01900ba2a44869899d03b6060200cc0111532018c41a806300222a64548801900ba00e4538809714da1f2c1b5837314d203fc18c886d235a42cc7a19055149615146d485d703e620bc30a91c080c7004454c8a910032017401c8a71012e29b43e58a9d13d633bc031836b06e629a418c886d1e8608345258a47151a35d454a406393e633a44f88cc11522006402e803914e2025c536803f007609a4106805d007229c401d803d06f221b41858dc280731f2c54e8a9100c629b401c808500c629b41848a910ea60cac00c801115320dc45348349042a0e540fe91da810b004441a8a9880c7004454c836f106a018c534801115320dbc00c87cb153a0174548803f007627ac4f88007198229d4135907f05ea24dc525840b070639940ee843e80c7004454c8a79152200fc0208d810f8e27c4106821912ce2a3470a86ed010900e64f58007002e29d200cc039151a29e40088a990f962a74548803d00820064544810710f2050c5508753014201f43108063150a29d454a8a810b361b8417f830d046a29c2083ca7900322a240088a9900ba00ec01e8041020e2a0441789f113d227cc4b387c119d2136c26c85e50bce15cc238859b0cf22a1484888b90db2036453481cb0269041e53c8019151201742fe810703b61a8436b410794f200645448117020e006a08bc05d0b4e2a4434e91a8820f2a4453c803900322a247ef899d00ba17f42d392170b16173460390871aa9018e02e85a71522018c34f91a9228e006a00cc7cb153a006462d8aa08033004454c805d0f962a7443f882f13d21f0400c82a9150200ec02089f112ce136c2b984d908e231ac0838811022e29b402e8011153200f42e685d50c0603646758a68820f1f2c54e8011153221fc3e986c310c500e653c8a910076010437687470e4611c41ee8a890072267408385731fca135c66689611502089e3e08018820f2a443a3881081eb0c7407a403987ba017454886ed0e8e1c8c2488fbf126e02747f2803908562a8411383f914e2041c728442b9a922a421fcc20d00ba089c1fc8a6d046201e4083c1d3085500e65488747028601747df820d126e1f2c54e801115324154732881114e229d43f1803923ca27ac6cc810687bb2a443a3814300ba1bb439184911f7e083449b87cb153a004454c8fdf00c6076c55083dd00f2089c0be80f70856440c82a8e6514d229c453a8d99007227aa113c20d044e08b453683f914e110ae07b816703390fe63e58a9d00222a6401f803b06de09a462f8c2087bb076c04e896322f9050e3e58a9d00222a64548887910fe2a840a18a88820f0fe453440a580222a6402e82a921ea2a02042c4710e8e1c9a041c6f91e21020625d87590702257c5e58dab0a79017602e8011153220bc548808114da1d4c042808315122a3453e89f113d2259c3e084490d3229e425d8663153a0c243a982150702139c6d5890523b5021602e808114da29f4548808513d21f0434c838107b9021654886ed00222a640428a69010229b46cc883314e20dac7f6408380ba004454c8a8d105e02045368a7d152227c44f489670f82112434c8a79020e) (ReplayFast.packedGroup 6 0x11ac1138aed0e0a08d4357470595da186c59a85bb08d6089c195836b1ede2e0c12f86cb008e0dd46a88b49125211f4915882f0f4e27ac3d683d513f9186e113846b0c360dac1f0840b1a81186e7b78b83160e0dcc1338aec88d7186c113846b1ede2e0c583837303421bfe7b78b8316fa0c6457681ef16f6290486180ff235a21b431e8b3520aa07e429281f30bb62e1c7a6882f13d627a44f98ca918d626bc33487831c66098411e461b9ede2e0c2358b0706e62bb45bd822706d61bfc82a866316b603fc24c8fd10c351bfe1138f6f170611ac583831906e62bb45bd8847235a2f145ad446b844e11ac1198b7c8afb3ad424f446b844e0c647b781ef06d62e0c41789eb1bee2e044f08b7e844f3dbc5c18b1f06de2c1c1138705163d075e30c86ff03ae18643b5846a83af075c2be47059ede07bc3828b8286671c34199884e8e0b2dfc00b8704844f3dbc5c1837115da0dbc58382271ede2e0c821840b0e0b04b459a422783c63dbc5c18879119240145c342218612277a0f6c22711d102ee7b78b831dde0ad45208121118e02944b9879f106627c44b389eb13021b04423859304421c2438087050b8a396c7e081ed017613640748b7f0fb60ff45a488818ea216344084221856a045c47a8031044207b437490528e133dbc5c18a411dde0ad43848117006223d411081ed0dd23f02193cf6f10662e0a074c5c5245603a20d6c879106627a45f7866b0359082e193820a908b12ec84785fa81471bb442280a3064a20aa422c74b0dda125c422885786320c8c7f448458dda028c41541b9933a10ca051c7f1092e349c3a58d5d108a452c8348cb113f216a40be88290dda348c3cf88570f8624dc71d80a31aca1ffc40081b9110213f41c1805491030dac30891e52382258c5298b411e9220cc77789eb079a32a41e189f690af1d2c37691a1092e349c3a58d5d04a609648a5817d1bc1214e2018415082621943e98e12908b125c0be822d1ab91d9637987648c0305f430048418e821ca206dc311021a036c6f6483d81b2175a3f9c31917c908be30c822e8f4f1e9c32e8659147202923d3ca4116b619ac05244e9948e43544088ff909d201e428785708a831e9c32c866d148215023d3ca390f4e2d6a3f6c6050fd900a6014802d04d914b61b9852c84cf078c1be82668fdb12ec3a88dab0b62423c09185f68fd7091c47d81068fcf0c04400896e8fc3073c821862a80f71d7424b86110b1a01ec7ec446b88d639fc00d47dd8752423a3e7c3790b1616144b191bc8f9b08647f347bf86122f5a3d8c47d07791ebe3af830923ba3cf2082cfa102091e9e32f854086ff3f3c1bf4781818e235a2d6cb2701ca2bd21bfc37f1a7e16ec08286591edd0dfe820837f0b7616b43c08e19020a3dbc2ca89b48f273cc451247819d0a41042d6883c83b31be437b80f10fed05560ec811902a91de600d85850d3a37e22d6d18f20810dde1c2840b06ee0d8c1b083e523560f042d6825c8eef27e41e3476d80ce3a523b4c3d7054d1d8e3e58f968eb7260c5804757848246823a7c1730789181e4d583f88a9b1534303474d9a523cca3a4c1f904b91ce668180c6884b026c21282e488bf1bc422f87228e6711f463b90168abb06548d540df81be039c27f42d3820a16a42ae41098e66313c39982d3108e3d3433c874f02121d6c082852714e601dc7e34733908e0b4c8e0473188362f1a37fc0fd0dfd1cbe70b84bb0d563372393c381064a094c899422f892e38b4412822e8e330dbc10c8c7d10611c5641285d08dff0e5c77946d585f213ee08b8916897312e427d457d823239ba235c053070e15f403c8d450912411c125871d08d515f6249857d09f91ae633e86791e9e2d6c7f78aec8d5f0e3c5c28f6f17062e1c43c86a513d21f047b78b8310f2078c5ad90f301862d24551847d20de2dac6a8803301b2054408581190bc6006c33c90b48d4b3dbc4178b828d470db46d94699902e16142c5894100350dde1c28ccf08160ddc68a469193f237ca33dc09f01361ada33ac6ed1f921c92322cd4b0f321ccc8644485831a12122f8cd091c2e30dc3a887e50be118e63e18937238918de33c86491e9918d60fc805c8c67019c4ab405d86460172310c0f902463cca30ec9690109186e0be85d48c1f169c721460d875a01e2303c13b1fb5180604a85d08bcb03fc7da8fd102f9178604f809b240d024641480908ba705f42d3801d84b200722e7c4c11aed15560be824d0aa9168603989e3058228b22c7c8c5020d15fe2d3915a8af730e45f342ab86f60aaa2bbc8250c6605f22b9cccd133a3edc00d4287850e0a24279456d96ee17f45c8456782f219d22adc6f10de603c2290c56110290d16159814b831e09aa047c14b011e16a428e8de28297023c011817701360c8420f82e4811f05dc645808f065216a40e381c50ab6378a047c5a90652027471f81c71bc6148403a8177079630b41008eed0b5205dc8b485d5038a071c047834506cd023e2d4817722d217342ea81c5038e023c0a583668ac72eb46dd8b988ab705dc1e2891f0a2a0f044ee80788aa701b48568c2c8a831ea43d380848a7b2e3c5ba8f390cf602845c1453b9f5a17d222ac22d08a90a5614a80788a6307f40a144ff83d602120d6c13b0109002e00581ac8063002c3d740118022002c018421b8022002c10d44f98016)) (q (ReplayFast.packedGroup 6 0x4f400888170f3e30844f58ca908163652097c11f170e04f420181bb102e20643e187c9146e2df451a90590cf2050c3828b06823f04f4208841b083227fc59a801b023e161409788190446215208fcf6f1706004458f8b85023e334a09ec2e3027a069c20d807e834f04f45c382e300222c7c7b78b8306121614407880d160e006c80e840f170a2cd443c81aa827b10b4171840300222c7c7b78b8306122c1c09e867913fe2e1c2058b3502862df46188b8510f2001c75b41439ede2e0c0088b1f0432050c5c2885b0f3e1ed47f58b80828721e4608839c827b10d436c40119ede2e0c0f286cb00221aba05dc6e100d33dbc5c1846b106227ac6778b7d1b8e32a45208b81006a36ec1148d74802307942358f6f17061f3c610801106120d14384401196fe07940878b5b027a2bb45838f6f170611ac61089e90f8231ac4f88967198227ac654898119de0cac3608a4100d22df40a18b49034e2dac6a88cd71e5a19b433580111f3a35d40d6842b0f060182008c46b1ede2e0c52080bb0422213400886e317d5050e0878b5b027a2bb45838f6f1706290423e81430cd6171491583fd01ba25c44b983f9014a364c15a899480d3079409e8aed160e3dbc5c1846b184227a4635837906321d1c3768069041a10fc5a487570f8d10fe376837910a60eb48de43ff882a46f21e4c309071a11021a2c38d07910b1e15982af1e7d08a66c9834483d3078452340c9819234520f2c9051709069e3f68b7e82873dbc5c181e50286105c5c34143880601347b78b8308d620cc4f98ce913d231ac4f88cc113d624c46548143034e219a0f2cc97021616fc6754143809a3dbc5c185990b2e20842358a410806102c2ac8c0d166a0b6c50a8143089e07f479f81e90a5904f67b78b8308d6043c41989e918d60c6409e85911aa2176c08e85ab1d12344c2018b8710ce19e48898b7e827b079409e8aa31ede2e0c235810f106627a46358379108e20240f1823520de2e1c3e78eff1a5a110a0f2cf6f170611ac0878b5b106627ac09e866b160e2a8c4f487c118d627c46608ca9065629041e68663109e2dec336823520de2e1c5b58f2d18f202ec3e78eff1f3a19e40d6813510c61ea48d1413d821e211c0618808821f0de418c8f6f1e86043c09e8aed0dfe21b42f2857f045a15ec30c817d093235ca09ecf6f021e07bc5bd837906323d0c58381e5169204f410683ff20aa15ec03c8c4516fa2a1c163822901b2121404a43ff9ede2e0c235810f16f607bc58381e51692013409e820d192219a441989f119823cfc1bc83ff093204a418c8c7501b21d9a1ffc52500ee0b3c7b78b8308d6290411c81e707fe3bbc15787ea87ff0ac436a413d809a3dbc5c1846b106627cc67489e918d627c44b389eb19520de418c8a41069632b46e18be7079a2cd406c8525109e33ac09e879f02161b1c3628d131fea2e1c238886710c6100c6d28fbb08ae1ca45be41e59ede2e0c235810f03de20cc4f58ca906f20c640f2834b1b862f9c1e68493109e1e7c7fb83ff012a21043cf80350a2641421ffc3790252017412c8b7e83cb04a41bc81e5188a415424985d51fee18d40be41e59ede2e0c235810f03de2dec41989e918d60de418c81e503f207cc5c383610806258c686886716d619e485041e5868e0de418c8f43012a07943a083ad0af50796244817d041a043c7b78b83025211ac5be823917ee0b045c086fb036e12c475441b786f20c644b1843f03ca06dc46b410f86f20c647a18b0707fe2734622834b15da015406c820d021e474c2bd8079012a33fc5be8a87058215042428b4909121f3c40b8a5b099a46f2242cf6f17060de4235804d0f8e36045fb824113e62e0467486fb090915067b78b8306f211ac308883517ee2d244f98b81009a1f1c67486fb0482121609c810b06ce258c28c879a821f2bb4292810f041a2bb41bc83191ede2e0c44281f903e62e1c43c805d0ece169c6718b4887ff0de458383cd20aa14942a08aed00aa121406c810f0cde169c2e6849307fe2d22337d055079a1494576848501b2043c442802306f20ffc5a484930b0e372c27e86d300ba1cd479343ff8a4a043c2358f6f1706360402689f319d204f40e58d04821f1b042dd846b1ede2e0c2fe861116d62d246c0804d13e633a409e8139021e062433783ff03a1121657685250d8216ec1bc846b1ede2e0c5208dc3140e08343d386111692360402689eb13e227cc3e38ca9198233a41208f3f03e62e1c43c884f0562121413547a79b8618d44424541a0aa078c07f86151c0e175c2498aa288d7089c23587a70a822d6c1b58f6f17060afc5c3801915da0dcc58383190f9e0c24155809916fa20bc4f583c91bee205c3db8b80910b05f465b86008033078c30a8d051c0e4154646801915451e9e2358f6f17061b2e43c86af857e2e1a2a0c2271ede2e0c3578b7d0a820dcc1198b068a8311ac113836b15da1e9c2a086cb0c372a8c837454195da089c3578b7d046616ec6a88b6b0f4e11ac0f182270c362cd452082350d4a2e1c4f589e9195231ac3e08f2d0cd619b463c87cf110a04ec09a808513b20f5442785410db219e447548859ede098433c8efe8f4f030c23546af88d6089c7b78b830d5e0dcc3e782bf170e2c1c184846b044e0dac7b78b83105e0f24384c8190e0b1d4c5bf43c98fa60f22357c8470b76) (ReplayFast.packedGroup 6 0x19e40088153170e1aec2a482ab16fa2dfc7b780110f962e140f7846b1706043c58f8b7b14820c9c0978e1d13d60b746778ca9000e1eec3338669166a045c4eb8017160e391c3ec42ab8022054c35d856f05562dfc261891885573dbc00887cb170a07bc2358b7f1706043c58f86b5047720cc4f58007075d07961308c7917de01820d1c4e306520f141e18173053a3d9202dc29f0dde1ecc7a9849109320ca402d816d1e2906863928815061208da087cb7f03422e140878b810022278420c41a1821e068c5c040b7816e0852087cf6f1706043c5be81a1105e27ac6778ca903ca3b545c241e59ede2e0c0878b7d03421b841fb823b041a36f46e041a19ede00440f781e4821f00447b7841b021e2e1c0a9ce8716fd043e0088153170a0684155810e82a70f9c0088b7b1e9e1a944f48c6b0f82218c5bf87d30e8e1bb431c873d1aa212940a944258f520acc777441b83de389c5c243e787ce2dfc129890500222e1420cc10f03410f9e1bc81f3170e3dbc5c1801116f621f41db896308060c641b286a513d231ac43287d316fe130c26441a387ee068a1dbc37906320d821a8cb8100222dec7b78b8307ba21f4431432788d60c9a14fc29f16fd0d160ca801e853f3a1c0088b7b1ede2e0c5c3887d053e100c1a28b8508d620cc4f48c6b181a219c3e98f4d224e36ba1a2c29f08063dbc5c1801116f62e1c43e86fd068a20cc4f48c6b0f82008c1a8859105523ebc2ef8869094a1f4c6d743459ede2e0c0088b7b170e21f4011836b064609641a883650b220aa47d7810b1cea178a14fcb870dfa008c1918e9704b2042c1b0836b07ce2e141db8b350f220a7c1a243e79ede2e0c0088b7b170e21f41a8859105523ebc84c43b786d63dbc5c1801116f621f441989eb000e0de458f43b5838210921d7cab716690e763f190fa868b45dc89242e38fba3d6a14bc2731f7d08a629985370085089e0be83af0c0106ee1908907034f15741e5412f9ede2e0c5c28c11184101a61c183211381016e79089348023016c00887ff00d21b640ed899d16fd01a602d867900d21acc5c3406980b600440978b8508d61f4c7b78069170504be3ff88010f9228dc51a81e1088a1b6405dc2f1038e15bc00d406990f23872008cb7f0f962e147b78b8300222c7c0348b49039e2c1c1b7858d00b61f4c3f1899d170e076c43c86bf0db101a65bf805b00222c7c7b78b83133a01a41b78371160e2bb420a904280d301a405d8b851ede2e0c5be8011163e216c8e283cd07ce162c59a8e8b025e2c1a0a1cee9238902ee7b78b8316fa016c3608143170e21e45bf87db01762e020a1c05b0fc62dfa034c06915862e1209ec309076d01a602d87d31ede2e0c0088b1f08d62dfc3f187471fbe2e1c0ed8879106238744f58679000e2cd408886d880b7004458f805b027a2e140a180690f5e06ec5c087b30dde069c4f58007166a138c69c879513f200941e2832917761ca2111c58d0eba20420ddc1bb16fe016c0a180690f5e2c1c09e8b8500222c7c7b78b830e8e3f7c4088813076a162c1838b8700f221e40d58b3502d21ddc7df41e998f20f740c2886300bf219416a805e83773dbc5c1813d170a016c0a180691496078422287e7170e21e4405880d06021dc43d78b0700222c7c0d58b350db22dfc19083c31dda3b8400d8203119901a609e8b8500b61b047b78b8316fa06ec5a481e917021b84034887910e22e1a0f4c011163e04f45c2805b16fa06ec0d389eb000e2cd44f88cc1028611ac0f48d3904460a7414b85850b16006c03c81691a29088e69c84e316fa3dbc408881705ea0c24583876f0432099437a82410f2a00941e2832908ca1d120f4c011163e016c09e8b8503762d240d389eb19523dbc5c18143000e2cd41118b8710f21eec67786c114821e7c523884f03c211141848b070432427c80b814a8377050c09e8b8508d6016c7b78b8300222c7c3608a410b1a434c5838219037627ac4f88cef195233cc0038cc11c8e2cd45c084e304462e1c43c909f0f7607a4113844505ea0994114879f112a1c345ff881f19aa052a114c24109c634e41908d15004a1e5437d80cf06d1089e869858d00b607840ed8a470036205c7fc91c3087a01e412e850f14be209c1b041e98602358c0f48816844721d4816896e837704f40d38b84828704f45c28011163e050c2c58e65166a001c4f581a788d63dbc41a8b8282870f340a1879f027a2e142358f6f17063bbc43c8429170d050e1e6813d170a11ac02d8f6f1706004458f86c11482204440b830906022c1c4b78b8710f230840d589eb166a32a46798e65109e14947ee8b7d04321eec729873b1b0e26542e1826a827b04f45618b7c827b04f402d8f6f1706004458f885b0f3e1ed451b8b8103c21b84221844506d60c243e68b06827b3dbc5c18011163e0f341f38a35166a162c3e4881706122c1c1b7812f84321ff2055c0ab146a162c3e486d90876205a055c0ab025e28dc4068ec8825f162c8e240ab90b6416451b4025853a0a5c055801b0a1e3d8c012411f853a0a5c0cf801b0a1e3d8c0128e0a80bf1e143c386e70a56154430e850880b73dbc5c18011163e017c113836f06e22e145838aed12c60c242c2881700b61efa02fc011163e3dbc5c1811f170e04bc5c28879027a1614481805f166904f67b78b83023e2e1c0978b8510f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c41380f9098244ec05d85fa89ff193400844698ea6094c1ac8fa31a2211a4413827c899b209c37c825b0dee1332275c6f10de6048a266c12306d1023e04787e0895b023c29e4489811e158a242c08f18e9002e047800a88d7023c7674463811e26b222dc08f09d5115e047921a887f023c6b9442b811e3bfa214c08f2381108604791e48837023c8cd4419811e35b2204c08f0c490fc60478b8e87cf023c52a43bb811e18a21dac08f174d0ebe0478b52873b023c3164397811e2dd21c4c08f0c550e16047862e86ff023c5b24377811e2bda1a8c08f17410d16047876e864f09ec1cb805685cf1c0c2098c9700110b460928cbe853f2cac13ac653164108163c9873c8377013483541a78b0a1b4c82c84e8832707f448a40a18142004433c82d11eaa2dda08dc11b08420c8405081a7013606ec1b4819305ce096c1e183cb0b8e065401041bb834e028404f842103760bac6d141a7834e38448e681c513fe0fc20d3d083064210841b481a71056081455b825c834f0c8421083690142069c12e8201053e0f2c0e091cc834f0c8421080a11d2e0b9406a827505460f0c0ca81a68573161c27b427588423a5c19080a100e6069e01083b50739046e08d832108420da4193820311aa0b9c77082a300ee01cc15c832108420da40d3827508462094378855300361fa429090fa864f0c84210811b06d20c9c10082e707760b92193c11b21060eac03e832108420da419381a705de19ec87d4327864210841e580a1053e070443941a784ba1f8c48c874721f615ac83c90d08237108419080a10236069c1e1411b864e108419080a1068a0bac87d811b0cf6048c2f786f11c9d0d1617282a300e646aa193c421064202841a28299064d0d168bb829e864f473419080a108420d4455381c505a20b4e1c18126853f0f0c1a283ca81270ca43a740258f2e00943ca408f864e1f2c7cb808f1a7e3a14049829f05a6149a193c29f011e34fc00886130f963e5c11dc6531715023e70c823b16c220b404781c71f42381419386c1189e31fc256408f8f96217419386c1011e45447cb887b22a90c9e5c5823b131e2d8215dc0a10021076641381d884ab09541ad410583f60aea047c29f064e1c7c1c2829f064e0c842d4882b011e041437986ed0de23c249148567064e424414f41058f963e5c293829e811f102c36d8389064e0c8414f85a91056023c78284d506c60b940bc846908c6041451f43518402069c1014327864e1d8a105c6fd04150c9e1c28c4d1c320a7c1908c7f06ee149a18bc6ed1c9d0aae1908be4853f1f2c7cb837f1ebd08ee1bf876283df454459f41c792962eba0d1c5070a0613fa0d0c31906ca0c5c79941538dfa298a087c3211c9e2f9437c86f7185a048c889836881d31bcc376855b0e3a0df43a64033903a1c1c019408b820e138446280e88113282c23b845a80d714d4240405b8de2265a018c31103f900465bf805b002232145c340118f962e140188b81021e2c7c7b7801103de2e0c2358b7f00b620cc4f58007166a27a46358cef10ba01ac3eb8261181a3d342018017160e391c5be86ed0e8e15cc4f781251d2e30b2035c01116f63dbc3e58b8503de2e0c2358b7f106627ac654810f163e00c43348a411702199c60d806712ee045c48b810711f602940038b3513e626bc4f487c118d627c46608cef05f201ac0cf80890d0a069443386c9035e005c2bc8b071c8e3f8c5be84d30dda1d1c2f3857316d501ae0978683030900c60878b1f0f962e147b7801103de2e0c2358b7f00b620cc4f58007166a27a46358ca916f629043b8806b170e19a40a98031109e0f6408b89d7023e022c1a4842a81172dfc02d810f163e1f2c5c28f6f002207bc5c1846b106627ac0038b3500d629040a98b7b195219a45c38031109e0f64083895d0cc627a463589f112ce022c1308f4d0d021b0c0b18b490d72005c67b8b06823f1a147248862806300443e58809053e043c58f8b851ede07bc5c1846b16fe20cc4f58007166a1f6c37a91f119521e7c3ca80310f762df43a380a312a20682018c10f163e1f2c5c28f6f002207bc5c1846b16fe016c41989eb000e2cd40358b870dea1f6c3cf879513d231ac404829f0f2e047c5bd81530cd21dc45208117006225140d184090855068e0878b1f0f962e147b7801103de2e0c2358b7f00b620cc4f58007166a01ac3ed8b8713d231ac4f88cc122c62c1c10c8f9c82a71f2c5c280110cce2dea035c41122c1016e7b780110f962e140f7846b16fe043c58f8b8300b608ec5c3405b80d60aac0e38f6f00221f2c5c281ef16fe043c58f885d0d6a016c59a8f231c11016e008885d0d6a1f2c155819f0cf23dbc5c281ef021e2c7c5bd8a4100b62e04193812f93d627a46548c6b0106218a02dc06b16fe1d1c37682ab038e070408787b30782016c3ed81630f2a472c8b186410e5501ae155819f0cf23dbc00887cb170a07bc235810f163e2dec5c18a4116fa0c9c4f589f113d232a40038cc118d6068c10c8153170e199c0978f9d0f7619a408b806a8347043c58f87cb170a3dbc00881ef064e27ac0038b3516fe2c1c0d18ab7170d068e0878b1f0f962e147b7801103de0c9c4f58007166a27a46358ca916fa0aac0e3819f013a19e45bf8b7b1482217433386b50f7619a443180850fa60d441848753187a306473281a28557) (q (ReplayFast.packedGroup 6 0x246200fc397024e164c00f412786fe049c1fb90550d66115a093c37f03f61e7c07b80131d5a049c8e2845706a21d1c18f8fbf0c5e4804162852f046d049e4289172803f16ec00980f70f3e007c30583f70f9e115c05fc6d9085610ec711401f817e07bc00f806906a102fe1958397079a258c00980f70f3e0e7c186893b12fe246c05f8457024e0ddc0f18383225a43cc183801b0802046445881c8824f431c6be875f0ca102fe2dd83cd146a162c36c86d303c6023c1bb8d7d0ca1004e3cf801310a2115a009c0cf01ee1e7c1a886ed1fbe02fc0ed81c5192e3a5c00983a30e49004e1298012804316142b4846c803f03dc3cf832108163b1422b801f00421b2c68a83c302e2049c03c8307051e0a4c34c801b0b5215bc101c5690a41049e205832100420f0c68a86cb00ee162c0de82a30036080c31c850d06d21b4c29085e9147d008608d840b064239942c58021079605dc0938a3f0b6a119c175852105de143400d41278b160d8c1b4843708720bbc09386d88227044c27d906a803f1e7c762845701ee007c08d8321041244343af8309064643a2104ce650b163b147b4820905d60bbc1ad86d30bfa10f632c837e85df0c04177881685d739942c5840b0642090c1b484391a0a17b436c42099cca162c104921706a10826732858b0236082436c81db08761bca104ce6508160c840938437199e300c0e282018e8e3f7a093c58b1a3e205c08187470ff50086732858b07c6102c19081bd05460084100805d06d210e46f88126837b0c04175881680430f8c151835b04021b6421c8242803f03dc3cf8ec508ae102c1908d150786007c18383010546080c1048369087a06f451f801b06b6317200fc40b088a07840ed801f081611140ed81e10de6008440980cf8e8e0d42010c09f064239e41758369078e008406746f38d32006c3f283508db71b3400d46d582ee19040ed864708ce118a366c5850c721b62365c1770c820f1441486468d8f358c00d417382e607220b4c07902d20f1235dc58d1c451a5e3af830903b6347c529446588ca3d9a13dc7bf0ebe0c24759805721d20bbc13d40f781ee0d422f0c3ad1e5e438207bc0f71d0e071a2aad165024a158a193c3290036359485386ba845727bc321857281ef03dc11542f186120c9c634422b8f3e0dfc1f8866310a23da20c1c75f103643a440982f105d60f1c1e18171104e359c21140f78d2e3ecc3cf87cb03f60d4437680a3126e1d1c36181830aaa0c2421186c501ee08ac746852e84571d1c36286ed199a37242f7801a83073efc0f7885d030608b421041838e8e1b0c49b81ef10ba108404a818283f71a5c7d9879f06a21bb449b87471f7e3994361855f199a240c0fd85e10ae507ee7df8747045607ec6b2807902d20f1a2f0c09b02e604141e3455f814624dc3a386c31cca3efc3a386ed081617843178105078e05cc0b6899d240e01e448c855f0b411b163798e828d871bc424887228d7f1d0471646bb82f20f2a35cc5110d4d0d766f0835d0c411ad62c489b08c1f0de47a1857b093217542e687411c5a183c1ce46b3926e0d42036c44d1a021754248806d02f1082620583c304860824220820323ed1abe32185af00351aae1b683768d4f148454980108d4b1be47c6469b85ca19ec32346978e021f2c22b4695897e2462342c4c90bf5076637c86f706320df438e90dd03b1187630e8af88ab72ddc7b48a1916cd08be3a586ed09762acc860407b80f6156c525822e8ceb105c6578b2482f7105c0bd453386560dc4299800715f106e656b81b886071f0463585930d022fbc63c8261060606120ecc6ed03b119be37c8259234119361288e0285db176c17685aa85c70d6c17140638ee2018a001c30f0005192e40f8cd48c6316546bd402582a600922e3c8270b8d03a637880e88acf1a742b3401f8c62007a010c631004116e631885b88a4718c4291451f8c62147a008c64b0021191e32380108c9347a4008417982f200420b7c16f0021145e28b801082d705ac008417182e200420bbc1770021144628880108c871aac00846418d36004231cc697002116d634a80108a37146c00845af8d4e0042286c50d0021147628e80108a2b145400845a98b6a0042233c5af002111362d48010805300a423340638e02018a053c879014d000e001844c8c6b1bb47ea462f804619d2316cf530d9918ae42391b08c5318c4404462587aa1da2143c72f1fe10006000828687231d441c8461f8b32236230ec8611ed116ce2d98f6884fb03e413e46198ec23da2309c4291bb1108e3af84228c030dcc6ab40df8056037a2f7c0f9201117961be8c4a89e7000427942d98ed60b622f1c6f51925177e15f911089c300bc27045c78dda1fda26cc02d09b116fe4178f688647104c7fd42d186460b42074c31d01d101a64b1806880330e3c00c45558b4e155225cc7510971161e3ac87268af30c8448345678b4e46a22b1c37911ad157637688bc8ab7186446545538fca31c21c6c38d1de109263a582488aa31bd474e45418dea47f205dc387017514f63f184328197032c7d945339e8207ba295d16d03dd137e8bc8396864b117426f4115822a1942029c0530c3e05541924469933a11a2192c25300a60c9205dc11d0752423c05d45278862046a290c6430021140e3248010864b0c943ac90dd2376210a05dc25321ba) (ReplayFast.packedGroup 6 0x1cbc335802d014a2c2c5788b6f169a2394072859319ae074430045ad8f96109439580890bf216b45af8b0316c61c145b387a10f9917e63e58bb1173a2c542fc8baa8b5b1f2c212872b0c4e2ea45cb8b0f0b5a00d443c87cd103e1c62313c7cb084a133c3c6862714922e6c5858af116de19ac43c8fb90b263bbc3368d4713d627a432c83cd07b22ce44c089c70f822fbc042832108160f0c6628cd70a520f7472b46278f961b843e68b130c4e21e44198eef13d60f64388878f977a19b4187831109c11e363e5858d0f3e00d4060921717362c4c00d84050f13190439bc1db08c502263e58b2b16461af45938b2d1636153401a8088884b1d4418482530b0e0e04869876f0e6e380a044c7cb165621e4517872b106a19b43358eef17ee27ac4f4842519de021422880891e250cb619688968d170864186893b1372246c60f8def075e030c1bb42458dc220d44f58cef19e644fc1228f7c8b1f08643708cef19e600bc3878e59067611ec1e8858f1e010e964f487c10dc21a2434583dd07490e9e34483a721791e1e332802c8f0b189c10c90fe8d0721f434187d51c391df65968b1710fa00223bbc68110fa286441984a513d242dc39e445b9f660dfc22d8a3a8ee72b4c290476f83b61054223476986120ee23b1c90308890ee61c080bb07711d560b887548ec33f5c5c547598c2213f20abc38f03ba03ec0ab475792c603da3a4c2ed0e92176a3a7c96313811d3633c867d08ce17ca3a5c4670d5e1cea3a1c51d09fd1cee1b087358c8e05dc00d472f972e2d442d68e9285ff0bfc385472b8e2e0452393c68921d64394435472595c62bf453f8b188e2b2fb41b8847715f519ce5f6837101762bea23bc1e311920b8a10ac97d106627ac677881f062a3cdc10a84770ce5153658d859316390fee37c89ea83db1654775410d809a180409c81d1021a07b21f7d0fd0e290cc62cd90348067037c019833a82570c641bd878e805b33bc01689bf13021b8489f830b12f60c4427085c506624612017c6e10f4a00ba030cc6b04c21f044c0859318f21df47c1897b0cc206140308315062602dc1f783fb0a9a04ac36445078cde16a2017c2170e1900b64518506805700bc015802d1f6228ba388ccef130225ec7078710848b228c4df82450616021231dc31109c2383c3874405843216543708835206a27ac187831119de26fc387865b09c10e964f589e9138e25ec6358a0b10d6101420383a48a0f26fc04243a7880e10143708595106a40d44f58313062a0e9c4bc89c70c7639841d287750a0e196c013885f1b811c7e3a187098dee208a382cb630dc22d7a37fc1770c82191a37ec4670b6a17ca37dc46717911be6677898112f6383c60f46cb80620cda05bc7c10b26403466584f5141602da359c641003519ce9158672817f16a405f4031861e00c2352c21313291a7e0468f88883f31e4030410f9c9e1be4087441d8be617d426086a51f59043e727810f0dee107420f8123223217ea343c515002215062a0817721a914c60b886cb0baa173407e839c8123169c2fe869f012114162da844d204a14820cac44d0336065436585d4874b0c541d28c050a0e141429844ab89561a1c768434186821aca379c95b0e251b2e0088f590c8d1ace43b882a890b0e7424285d108c22792048c5f51ef217ca02ec5a702fa0244125805c8d1f144404a462f83c6185468245f984322fda0d9c1b31b9917de12c805c8bdb19f470e433d9fde281419e8dfe8a4704844d043618a361482169c0230652102c12c836105a60da228fc02317aa304c03a851e8547008c04f87bd0545117e37891cf08be01d43c685228bd31bbc37e8e1a8b6321641c486dc8adf078421a914c84f31e243c287d50a1109de13b82790ed6015a2b4c31d0d1e02522a0c1710a762f540bc453b8a3a1bec3ca429b8df238da0e0c3f70a2a428c008852103820a6a264c60909910956304835b211e095429d43638a3636c41b1452f949e1bd40a987950a36147428a89030036399404943f78dea1fbc1fb44fb8cf2148226cc79523e2145403c44c986b6268a236c70b0e261b9415984d888bb1964366429b80360a6c2a0433399de32a4199445782e22a3c0ce85a901de10e628e8010885f292c0ee83e508850fde28d879486df1bb466643638b520bae28d82c58c721482149c3e307ca443a12ac6090b61082628a852083f70cac1b781148287240c1e240f7a4aa03da093c5f706d217e412a908e81ef46cc1b140cf8dda1d142648daf1aaa269a05fc1790c8d023e00d899d1aa9007e37687470ae5004e3cf88510f3e03dc22b808f003e0dfc00980f71d5a1e7c36c86d702861f3c2c285fd08ae258c1a88747063e3efc31792010a5e0e8a00fc01301ee1e7c2dd801f10b63da405f86d90b1616144b1844508860c1c180838300f2006c23181250cb205ac0e440bf803e1e7c07b885b08ae023e0ed808e8157015c3fc8078803f007c2dd801301ee1e7c05580bf06a21fb43768573082a076c0928f230db2325c74b89ef0b160e8c3b940bf819e02ae00980f70f3e115c0a181db085e02ac4ce8350803f16ec00980f70f3e007c2c280bf08561b6422b842f087628d469080ab242215a42a3408f84020d4200fc5bb002603dc3cf8963003e1b7c23583510e8e02fc7ef81db0dae118c047912d1d12201c07c885708ba))) (q (q (ReplayFast.packedGroup 6 0xe5c2c98f6913c2194410c83b301b21ccc3cf865900dd0ece4f08aa303c60e0c879814d0232117400d432d87660a6e029837f072e164c3058fb3005a004c235829b01860ebc196845a8537014c1cb860b005a189c3e5846b06fe164c7d98f6904aa19640f781e30d9a01a212ac93b1236299a029c27100a506763e58db9185e2d0209dc007241625ea029c7cb00a62d9c5b4887916360fec5af802d095e20cc4f58007166204ec2c88b5882771f2c58d8b6710f20fec41989eb000e2cc475289e90f8231ac4f88cc10252030c5a287cb16ce21e458d8ca90f7633cc6778a3916060efc84f8d871f3a000c04284d7215e31e409d4053805a0674029807104aa186a0f4c7cb19e633bc5cd8b551abe44fc0f442558fb61d4c2a8829b04a907a63e58b13180231cc5ff8c1f21de237429c82b701bd077e41989e90f8231ac63c81ac833b07a40ce83fb00a61f6c37a89e1106a27ac00381df16720aac8f886590a9616a20efc19d03d20fec20e805313c220d44f5800719de00b40ef887909da2c544248bfe83bf278441a89eb19de1f6c32c806f0f3e291c77781df079a115c5978cbb202d107602983b3805a1f6c37a8f2b096a03e41c841e98f9606741fd805317622ddc6e987cb173629643b889e11626300441a89eb13d233bc67987c103d22d5465e8c1f202e039c7298539056e126a0f4c7db0dea07a441f8f2a833b1f2c5958b2d10f22c8c029802d105e27ac4f48659033a09162da84671eb506762a689e10f962cac59688790cb22bf40ce836b03d2078c58c90f309ea03640a886cd076506763e58b2b165a31ac3e08879163a31e4654866d0cb233bc3e58b1d165621e451787db03d22c6423e84f501b201bc3cf8a47109e1c4c0ef83cd042e06740d6816b059a1b6a037c3f70a76131407c8daf00dd07a63ed86f50ea23cac4a384b504b203e4037c5a917c9014e03783fb005a014c3048245006a10745ce88791a8e2ce432c81e8883b00b403783fb00a6091405d80c30c3d09163e58ba901760912202c5b508ce17d2122c7cb173629643048b13048a10145a081e98b6a119c20e405380a600d403785c314922e5c5ce8b6f10f2164c33588331dde27ac4f483d907b6271c32c8c6b0f823cb405281e90109170e029806f0b86044c30fc035106a27ac67791e123ea0d522e1c0c30059014e3e5806f005a2ea46dc8dd300a60fee08981fa80a71f2c5cd86c10b86014c6af8b55070f0fec41a4053870e014a2e1c7cb173629645898c01106a10143e689eb0f461e946778cf30e1e114c2e1818f1bb901be0378b2c80e341c43a89019133a18fa037c7cb165621e4016882f13d633bc30f80c3163100b6138806f06ee0dfc305802d00e20db4313c1130ca101c63f683af0c163ecc0898651043201c43518821129d12be3e58b67006a2d7c3828dbf1606351c7528b30821f16d437d406f8f9600b4360806f021e28e45af8b6915d22d9c43c8d9913d613740038b630b222cc2087c7ed021e2784395883513d616443e584af1672001c5cd44af99de12bc0038cbb15fe2b9459790ff00e116463ed86f513c20aac8f8908f0a9708fc12c820a895f1f2c57c8b550d462c4a087c7cb0fda152c2578b9b15e221e401a83711a8e196459c85b508ce043a2a5c673021912be2578879006a152c57a87b115cd152e01a887906e2366477789f307b20f6c674866b04c6005600a8084895f1f2c52c8ba915f2357c1b880e5106a09144f58b411302171431885910b6a043a037c7cb005a1fb42ec86c116562c8c5968b1b15c62c6443c847d105e27ac4f88cef12ce19ac30f89e10dea1f6c57e872500860ff4252854b12e201bc6aa8daf12b2269c257844b0245187e3e58b23165600d435e8d928bc70f943b144a98fb61bd43a8858d1d462d1c541830100f2078482c86cd0d65005641989eb19e62604072801506161714325878e85eb19b4270410d860a17e2016c7cb005a3da47d9860b06fe0ddc1cb80e50b26044c328810d06da32f437a87db075e154c79587510b1a258c25a89471f6e204412c85e3148e01140b381db03921964320411386120e043b78468821b1f2c235837f072e164c1bb80e51f663da402a865106da32f41d787510b1a043440c8811060e0c043e8868b0a8a07bc819801b0cb21b52086c99d03b619643208462805b1f2c360802d13c21f6c39582f51406475443c882f13d627c44f98cef195233cc6608ce904c612a40868b5f16062ba41df8b450f76427c0268112821b1f2c3958a0310f220bc4f98ce904c627a43e08c6b13d633cc4c0866d0c3e2c2c5788b6f169a0394662859318f21394239810c8c3f1f2c50188790cda1cac41789f319d2098c4f487c118d627c466089eb195226043c2875b0f7619ac3968219010a31e45f78f9d027512a63e5882f13e2259c501872b16462c6c5718b1d16322bf4392866b009a19b423e84a50952187c037802704821f1a17ac9e10e561f6c37a87510b1a154c79589471f6e20644088963096a090412c85e305ea291c0b3804503b6072432085ad0e2219645af862716051c463e58b9b1626189e10c9109106916b63e58b2b0113196458d402d8f961b042d68057028a280c04491d510f220bc4f58cef005a2d7c5818e4716c500b601a8879105e27ac677890913e633a44f487c113021cac77783db07b2) (ReplayFast.packedGroup 6 0x1e7c027800d0b7620c44f589f113d233bc6798cc118d600ac0b0865f006a1e843d687ab000e045c08388fd122e25144eb89550006003c584867d1932047c66d400f833a0a6a001c2191f3a0be41328247001e000c3728f3f09021c3a14dc7db0dea2bfc580832108160094527812d0f2a34547058699160a143c21b80f681c31f2c06c80e100b3016457c404b8f9633cc67785bb0936045c08386e1122e1c3c835847100960a6c5aa90ef009a00c426d858f12990a6e3a8858d0eb105863e58c01162620c44f58cef19e600ac4f48c6b13e233044bc879f0a72063414d842117222d0426d867d0bda3264410831104c21f4c0b08ba909361bd40a98025149e0ac43ca8e0b04ca143c28982410036011472a41618cfa1a0c3ba816085371f2c0c685390b761b040ce8b5521de19dc13e899f056e1b2a0c6c18d031e0cfa13ec5230ced07a60f085e281db0134076413b98d604b41ee8998809f013c014c0290065013e3e5883113d632a46778b2d164628bc5958afd02761084590877d0cce0c8420581e9109e194c33483cd08a20f140178171009e2c9a0f4c7cb16561e7c01a87db053e14ba09dc7cb15fa20c44f88967198227ac6548cef13d22c8c5178b2b001a16ec360813b109e063c0ce8b19154607a411e828115c609f43898f3f08f60abc13542818706078c30a90f30d9a055400d427d831e0acc38384f91fe908f60c7870d1e6e0acc13541e98f962c640c786c1106227c466089eb19de27a45178b2b0cba07a458e906f15c6013416380ec83d331ac09690e3133200bc3ea82a708a106763a886110186487402a899d09723a8c0b1c301003504ee3e58afd16462cac006879f006a1e8437a87db11022c64551813b0bb204b403741498c92072209dcb19163a0aa42fe856720de188c0478ae3003612940268281242d03b64f98ce913d231ac052810711ca23148bf80ec825b1f04635859b21c6266463c90af05ba1a7a00ad0cd15e100363e5800d1ed20dfc00a80e78cc60fc2019c381006501462be8d1480530e04028400d8f9600540148b5d16362d9c43f882f13d6001c598829b0f9600a458d8b6716be00545ae887f001a2d14257877108622da43e58b6710fe2c6c41789eb19521eec3348a390cce02944e98913000e2cc44f989af13d231ac4f88cc11d4a2c0c1df807fa0d63e74026811f047900a600a802906d6003417181fb00fe489c019c1450066015a03fc7cb00520054171837103f60dac57c8ba30067094c8f1846880531f2c00a925b002a00341718033057610c42ca807f0c3e00a4053c7530fc60c242a188190ac221ba03fc7cb16aa357c6dc83868067005417180e70f96005421482e300fe20cc4f58cf319521eec0198cef0056029a019c81f006501fe3e58015001a10a441989eb05c607a43e583090ea60ee44f080171ba60672006c7cb002a003403f8b5d16362d9c43f81fb1d4a04b4598407f802a00341b582e303f6014476e800d002a0b8c0fd836b244e01462c386f704f900363e5800d16ce00545ae887f16be2c6c26784af08622da43e58b67163621fc41989eb195219a43338a390f760294489810711f622840428007166227a463589f1198233cc7528b03077e3e7483582f900a209946f283f900fe003c123400d8f96005492d801505c60034073c0e7057610c42ca80299cce2ef415d85270051039e3e58429106627ac6548cf31dba1eec073922f0066029e41989eb227e029a073c83313d6207c410830a801b0054171800d057610c455b85950052039c09d8cd281cf1f2c81a8ba88053193c0a4400d8f9600541718429106627ac6548cf302c600a400687bb0066020407340338dca00ca073c7cb0852414c61f40df8fb614ba006c1630052005417184cf01021f2c5c88bb1085220cc4f487c118d627ac8ca8dd316ee2b3c2ad82610efe25ec7968c7908b213cc00640298f960054214883313d633cc91782e3099e00a43e58429106627ac65487bb19e644fc05380338dc619ac01940298f9620cc4f58cf3245e27c46608b911626300489f8719066e153c6f7910b01ce1b8c33083f900520abc06f4163802a1f2c21482e3065a058c3e58821103e20cc4f58cf319de00ac1858b910f0e2ea2196c7cb085220cc4f5898118f6208440f89f3135e27a41858bb1232a2e445bb918d00c33cb403042e38f962844595424f83c641bc87982e3154500b618490d307021dbc13b824f049639e41ad908f20c5005600a802d06a10c2e6778981195244fc4bd87bb0cda18ea14dcea503f5005600a802d16c1086e2ce859f00ff019c042895703d612043524015805a005435882ba80cb05c4027ca470a8100560168b9500fe00b436080151dba2e945268b4f10f211f4417804f13d6207437286e3195213d433587bb01bd013e4178d9113d627c410c821319de1be44b3882104360c2c032889f12e242ec0c78bf5009d0056061807f005a00520e9c6050b1a3b1c36e890106b500565d28edd10f2293400a80bb86e22bca00ac82f13d632a43dd866d0cd6005457940a7905e27ac65487bb19de19b423f808506163f0418884e10686265203fc02d164901c618483810ede09dc86a824f00fe205a029c1cf0612434c3cf8a470fa643540e980a6805b00b402980710176186a029c05306fe182c7d9802d05360cb43e583af0fb6)) (q (ReplayFast.packedGroup 6 0x3fcc8a98f00802b0d6c714400f8f96013c00780151762010c5c9805f16ae20bc4f589f119de32a40038cc10cd22d0c18287cb17622e743dd8a5d162a17e410c909f022e245c835802b1c5d017e00a84cf060a1f2c00a8043172629745ce8bb1001e013c00685bb162a184c10c883113d633bc65487bb0cd2427c083895500963a6a021c7cb002a29745ce8bb1001e013c00685bb0d8220c44f58cef1952001c26e87bb16862eac02189e10f3e2c54427909f0295010e3ed83f70a76293c0a986b3017d00560148014807f1d4c2f88e17097630dc01f864d0d5d00ae06f87b7148e39940ee8456802b1f2c006800f009e00ac585804308422ce43e58b9b00962e2452485bb106227ac4f889e913e6199c3348ca9198231ac674884f07b2045c48b806b054a2d341578b9700be021c03782f9066a3cfc00a405f8f962e6c41889eb1952213c1ec89e918d6271c334866714921a0c097808300be471a037c1a50c020052035ca490242231c08b8917010a20c44f989af13d231ac4f88cc113d633cc5c48b6f2312098417c806b09ae167c10784e501d641ac0988cf91e7e1122035c7c118d631e45f791c680971e7c06f803480871f2c5858b9b149211342dd86c1033a2d3461081ab13d62ce4654804b109e0f341ec83db029613e429a804315e2078c45c86cd1ac61aca025c79f00de00d2015c7cb00961084007804f00d601fc006883313d60a940c389c719e633bc77783db07b211342dd802b0556045c083806704d6243c4aa896d050e0a2c3798dc108e2207c4c4428b8432084c7cd828b055f037c3a587b7148e103414e875485170d54587870708ea1a0c13c850905161f5c6054287a3e63a6a0c3c00d089a1e7c01a86f50fb614ec368407f8f961084006800f089a013c5898c01106227ac677807f0c322ffc40f84711ffe1c6203fc7cb106227c466089eb19e633bc5a08a590f3e037c5d487a309b601fc5aa90ef01c31f2c52c8031122a433457c804d1e7e0ac4835407f8ea217fc14383ef186d01ae3e5804b0842003c027800d0b7620cc4f589f113d227cc6778ca919e6330463589af01c21eec0c3884f031e01ac01582ab0296021408b822913a2245c58282191c8e01fa155c667213e2c22114c83313d632a4427818f0f7627a43e08c6b19e633bc0a58085020e1a04806803104521c34303833a8453073468682dd0426135c63c834883fb0cbc26b897a80d720cc4f58ca9109e063c3dd8cf319de00ac0358b050432427c3198e9a80d720cc4f58ca9109e1eec4f487c118d633bc0358bff0e162c2440e86671a1a073463c82dd069101ae0c785350296041c3408955130e01aa0c3c83313d632a43dd89e918d627c46608cf319de00342dd879f006a1eac3ed852f166e2bfc6248669022e041c47e891712aa000a070c7cb009620cc4f487c118d627ac6798421001e013c6008b77232a218c130886701c2186440e86e118f22fbc34f40e18f961f4c5a08a590f3e14bc5d487a30faa136c410841e80970034007844d009e067402585b50bfa17cc2fa80b18da622e436b84c10b16078424e85a30bad01be2978a4f0b6e190439d404b801a16ec0ce804b00de20c44f58ca90f76001c6778cf300561b040588eef047a0f340a586df0a4a11ec84f835515fe1f6c8f8807902e23452037c79f006a1f6c03740b1906227ac65487bb19de2c0410c909f1b0e09aa025c7cb106227ac6778cf3005627cc67489e913e233040ce8aa3162630045aa90ef01c20a0457c861d1e7e379402580b117fe22540fe847b055e041a025cf3f056208a402540e18f960a040708af91bba01340c342a58bb217c42ff8c3721fa3c6214fc7c118d6166c344899917de31e4130869e85371d4c3cf80350fb63cf2007c029001d024e049801a817344d42f8400f809e00340078b9d01721f2c5858b9b149220c40d589eb13e227a44f98b390ca6197432f8ca9198231ac6748b89109e06741e683d9169a045c0528085122e23948bf81b316de0aa42b3828d15e20134300833520d50a360f18d63099106ce3e08c6b0b3604ec0d990e2817300343e58b9b006a1e7c58581ab167220c452789e9017209f63298b8881731f2c5cd80350ee206745a6812d16de17f42b3835b2022006a007c7cb009e00342dd800f1762297458a8219106227ac4f88cef1952330432f87bb213e045c083891712aa02e46df86f30ca63a6c835881f08e22e4c026871915f603648ac40b98f962ec458a8a5d01722d5c0ce8653172502e641889eb19de32a484f87bb0cbe041c679821921de00c44268336801f013c006800f017216ec41889eb13d2194c6778ca9000e273c42784dd079a082c5848aff161e1f6c0ce8b01025a0aa458285fd0ace147c11f85f30bea1b4c26092290b1612742eb423fa05a0d6a105c65f106227ac67789cf0cba32a43dd810712aa045c48b88fd13d231ac4f88cc119e6000a05cc7cb001e013c5898c010c3220c4379881f1b721b8437286e313d61c6444a85350f9620c44f48c6b13d624c458980b90f9620c44f88cc11626003415283cf157e08fc5a08241041609960be82aa81731f2c0c58a59022e0214487893d03d60f7c05c8db70762219416b828c831b1f2c52c818d04f905863d6883113d6197c3d5811f822e245c083895511fa27a463589f1198233cc6778002801f) (ReplayFast.packedGroup 6 0x32c0c883e7001a199c3348653022e245c01f8d751386226c05c83af000600a4866865103760dda01fc5a7041a08643288753007e0bc4128824d0d5e191c29080bf02ee1b3a158c00305610ade001800d07e2032c15b865300850ade0018351056307bc157c02902610aae3e58f6c854b1f2c30e428d8f9614ca050c7cb01410a2e3e58628850f1f2c244427d8f9615b2031c7cb00c504fe3e5813e84d71f2c4d9423f8f964692114c7cb0b65086e3e5863084271f2c6af420b8f96374a0fec7cb207d07c63e582c883571f2c6dc41938f96492a0c6c7cb09bd062e3e59194830f1f2c2df41818f9610a20b0c7cb187d054e3e590d882631f2c21041218f96184a08fc7cb244104363e59172820f1f2c20d40eb8f9626ea070c7cb14b1037e3e58ba881971f2c7b440bd8f962be2053c7cb16a902463e5840080ff1f2c5cd404f8f962d02021c5a7009e019448185af008501f6226852080bf113403f400f8bfa017c2da86d70da622e475681e10b0a34bc2638e3d0bad000e001800f1729013e03e80651cca0f1421c832880071f2c007804f00060aec11d8ba2810f084c0fe407f80ca382c03ec7b70d0d01c60328d148087146c27f40038f96010c0278429001e2e94643800d0b76003c0278b2500e22e2c03e8a4d1952199c3dd8669020e2554052891311f204840038b3b19e633bc2ec8c2113e633a40018b0d0ca60e0420590cd03622bcc841844b0216169405e81f1026e0f340e5849e800730844f48c6b13e23304001407d801a16ec007804f164a01c45c585bb0b4e293461089eb13d232a40038c6b0cce19a43dd8b3b010a041c03e8b0d0ca601fc4bd86df1cce0fe403280870cf213fc28a8e0a810f38746bf87d3016a14743ce84ff053a1aba03fca4d0062112c1c0840b036101f661089eb1952199c3dd8669023d01c65268b8b23262dc441989eb13d232a463586690cce1eec130806f104220cc4f58cf30cd232a43dd8667010a135c10983370b36207410d884d045101be3e08c6b18f234ea027c04f001e19d466987cb1746001c2938b3a80d7205c34c858b053a399469c40538f5a213c159870c809f01ac02783090086003c0068b25174a21e441989eb000e014c59d844d0dfe019486a86470022400c31c851517f1014e021800f174a2c94035804f001a001c59d806f15e621e4654865f0f7633cc5268771106227a40298b4f025a2dc415485fd00fe01f432e808507f201c46f2407d800e2cec6778a4d1b8e01f4083407f8bfa291c0f083e5047e1b5a03ec06f19de293403e897b072a084c6fe407d949a00c48778071841a01c200ac5fd06420c8c00a406b801e010c02c806a80df1efc3178e6480d7010c007800d0b7629345928b9f106627ac36084dc80bf17f437e404f801e010c027805990f22e92027c00f174a010c0278059001e003402f85fd149a16ec58681d300d6141202fc83113d629344f48c6b13e2330465487bb000e33bc2dd8b0d16762dc410c909f1f3a01ac22686ff00be43545a790ef1b0e08a405281070f3e244c462803102a614ec17c8719016a3cfc075406b82c2082a02fc44d0dfe3ab40c086391202006a02cc043001e1b0400685bb009e016443c85f880b300d473388311b7e27ac51584dd161d013e0078b2480871f2c5d1800f8f96003c0218b9b019621e41388b9c80871f2c007804f008610c42144043809e2784027800f086200340ce804310f22cb458a8b57086221e410c8a5d106a27ac4f88cef19e633048778059103e1b9446e833b07b2212c06c806b17fe2bec238915880b321243e640438f96013c218800d165630043e58b13176206745aa8aa300b2169c2b385fd00862d040378d8115f218bc02f406f93d627c46778cf3198243bc037870d17fe207c238883d067501be3e58b4114b2038429c84da80871f2c2fe8a59106a27ac4f88cef19e633048778f9900861b940358af903c637aa035c04d1bca064c83540598f962d542dd8b77106a27ac4f889e919de33cc66087c121de01645a0806b103e237419d83cd01b201bc06f8a4702e2475a037c7cb0316207485786e514b21a2487589ab07f2230449c80eb07be3cfc17b84f280d720d44f487c113e233044f58cef0f9a1c3c021879f0562037c13684d11da501663e58b5516ee20d44f487c113e233044f58cf3061a3e6419d80d90086207402c90af0f8e3cfc66b82cf089d010e41a89eb19de1f3438785370085013e01487cb001e01ac0278ab70a5619d403e887f171a01bc584407d8f96013c33a800f00d62adc295830d05762ea41d587cb0662137a037ca6718de391a035c271009f003c0278879021a2cb202fce650519013e3e58db9175200a43e58b2b001e10a40068b1318021f343d187a5106a010e36085bb13d633cc0c6400f8f96003c15d80431736013c13e40438086003c0278d85057610c401a8653156e1fd2027c271001d010e3e5800f0cea00342188db90086013c3e5883113d2017c3e587e3057624ec2cd8b770dd6029a027c7cb086236e415d807d1682013c2cd893b18a9013e3e5809116ed010e3e5800f0cea2c4c021804f00bf2adc5a0404f87a22262021c43102361f2c52c8431175236e430c87a30f4a041c4aa8121118e045c48b867518022c4c41889eb19de1c3c4f88cc113d20aec00685bb168241ac186893b0e32)))) (q (q (ReplayFast.packedGroup 6 0x4c0c081210012050c09781ee8107020c0ae809b0ef6020c001801303022e4c04d80fd0012050c5c68a4502ba2c843a386ed01462d2c41989eb13d232a432f8c1b02a606cc5b68105199a173c60c849108bd054e32e8084820b169c376899b166d03f60ae81210ef5026e041815d1642000c00987470dda060441989eb000e2cdc07e809b02d903f60ae883313d6001c00b8b368107020c08280fd029f193c5d940fd81063f14082867d0006004c3a386ed030220cc4f889e912ce31ac3e088630fa602fc07e90db1d7e2ca207ec0a315463dfc05389370e8e1bb4666843312323f9425285a100f2452c6ae84711c2a02f430181dd01fa35a40a7410581063f1400180130e8e1bb40c08153176620cc4f48c6b0f820414004804f0136436c0c5820b1e5a3434130841e820b3f143a3830917661bb4082877721b5054e04180130302000c0908009028604bc0274121817e000a041c653010503ce32c8b688107000c00980f302a6050c09087470dda060404d81fd02b2000c41989e90f8231ac4f58ca90cc649240b08a39039a1a0468687d3010624640d78ec282db102c19087470dda0c5c2d482590cde3a5c31a8383147e0eb4705409b999a08ac48183270136190c0b6415382420604079800902a5048607980030026050c0908653025f028c226812f0abe14c4525412f8e8e1bb411583291bbd0486001801301e6050c0c08009106627cc4d789e90f8231ac4f88cc113d632a4051874702422bfc3be8a33165e19a459e86671836194c052891302e2490c5998635025e46341308241034a06bc8248edf0d9105c63a380a30ba61bb400f896b0456049432180f91d2e17d47f486490b96035a0a1c2df13f23eaa079c013030203cc00b814282db33342338734828720cc0a181598cc62c6a0a1c9eb000e00fa082c2c3077103ce0018013017f028c019401397163b74009919681274574752406d80ca0f043cb879509b214ec14e851b07ca024a028c46721060934028820709d6399428b84bd091e11ba028c40b219a014202dc06509fe147428d8329028500fe5988663009d004e0098350802b1ecc3778863002a219a009cba51dba0604009800900b601b45c5800310662cec4f48c6b007e13c4592883313d632a433489f3135e27a43e08c6b13e233045269193169e2dc45cf8b0d04c2199c60d812f010a029403781a5035e135c48986c90bce083c269906a807f00fc02f406d80060604009800916762e2c3ae84970642102c329862d020a07fc348405b8302004c0048edd17162cec0018653219a102c19085a71c9e2fec37884eb017e01b472a8ebd0d5d00fe33e87b30dde326443180159afe100c3e991f1004a08dc02d8be106520f941e24013964a3b740018013081600fc02180b101e61fc43b28014820b348c1d68a4b02e2382a079c0b1008600fc205838106121d7c02b839d04fe46ec30b81f9020a05f42e6871b09321244732842302da0f1a058c32108160e043af842f0d8a1b0c0be871d01e617ac06b872302da126421140438ebe1bbc3d98f530d8a1b0c24c842302da382a01fc32108160e043af85a7219a06c479a84d504de1b0c7708a4b07ca127c75a83c6802b0c845c5865300da1a6a009c181001f20c4005c9eb000e2cea001c003057e00fa001c003038e003c058804303de00541cb859b0d1200fc305800d0226102c328819d01b6002c3ed879104c9002e1d78fb304320e5c0658013076a11ac72390371372270c18787c11136403400540db8816078c31783831bd1010e0018015072e166c00180cb0c16001c4c688ff007e3ecc00681130ca2067410c8255154611ac20c86e50dc6002c30a81e30c5e310c1c180fd02aa43cc52380791a6e006a00ac03f000600342d385fd0ace00540f789030c46267400d84cd0602355412d82f30982395414c8122802b003401f85670bfa169c001860b1f66032c01486510432299c4908be91aea0ed437a862312c6023c00d84c118a60c0407c836904ae048a008c0150816093425e8206801f00fc001860b1f66032c0068043076a003c05880290ca2067410c8e47075e2a8c4e1889b124a308c0f7844d0dfe102c190828105a60ddc026826904820da451f83cb0022382c172858b0a7e06f2058c00306a1003e00680b1001d010e006803f089a000c3058fb30196010c02f81ef000e23fc4c6835109520ebc0ac80290ca20864533892117d21c345ff90ef103a1b94238800b0c2a1732005c3af072e0ddc02690af19ae09a413680db059e002a0acc4a90fb61bd41758fb301961e7c14d87970f2a1944141908514ce246c4978d8302b2191c320808e8323102c70040b1801a17f42da810f0dfa02c420240438bfa169c2da80430dae191c8a285f4807f000c01f83f1019605e632982ba807f000c01f84ad0302071c1f8860b1f66032c0068351055e07bc12883b50376021e7d9860b019600341cb8251076a064423583e7050e199c334808502f2283c50689bd010e35d20bcc0cb1f66199c305800d056209441da819107ce19a404289690ca60a1c1e6846b10ce218c2018083033e00a41908d1505a619441e181791c8e0a0c22589b9138a09e2158c0cb0ca6012a128c65300bd09361909083064646ca01fc18100060fc41a882b7076a00fc15841bb940226f472380290ca100fe0018fb30c16) (q (ReplayFast.packedGroup 6 0x2600190cd023a001400481fb0ec2007616c83a9211e047435787730bf500561468d8e801f2c9400680090176000a004c00306d60cf2002c1810e060b9c0fd8b168007001415d80030062001420b8caf0011000e00283ab00060d4400283ab000600260048edc8007000c00284170fc61bb43a3853d223e028c3568919233a09640df4009800a0afc00286750862046c15d883513d6001c3298b36800b0014010801500060024007804300d610540ed81130e8e1bb431a825907463fa47df8c17015211846b0882b10020d5c3b740058006002400780150042010c03581db022601542c6824901f2001420a86ed075a294c732830702d10016004858d0006003c089804300aa092407c8015004201ac20a81db003a01b403d817f004a1634001805504921d1c376882b0b72034406a80b51fd2072423886790106001421e408383da0384521804f21b62ecc06f8f7f017a047c18688ef12fe25341e789490dce1ba40d1815e800b0014044407b8006002400786ed14961aec183860c80d71d1c376899d220e3edc48c8389003612fc2b591050da5010e08981e3070643cc021809d082a04643b7844302a20c1c0cd80690121010e3a386ed133a006c39f89190b0a096425f88110e3a292c077815080430084001800f0e8e028c37685d317f620ac15e8fe88043000c05f800e802b000c007801d00120054010803186fe196406540218006002400e800f002a0084012c0f31f89008600180150b5a000c01086a103b61d1c1b78025120627bc0928e9702e5009600180210e8e009452586a103b6105409289ef1d2e059c0e44025800600843a38015000a2ecc2ca804f061a041405e8cd301ca260467985c5159637ba010c0150e8e0dbc376801b22ca35941708dc9064a3fa200ac117003d003e1a88ba5164a003c00e800900f600c476e802101863b7443c8003106627ac654865f13e633a44f48c6b01b6098c035869703b61bbc3d98015004a366a010c01d1dba030c00e807b00623b7400780090006010c00180db10f220cc4f589e913e632a46358ce90cbe098c010806b96e22d3c5cf81b31836054a010c6ef0f66435400a806b0f2a19e42878020808704f402183091cca026c0f0867f0105026e09e8a4b00f208c413d408386121d7c09e801b0106161477e9058806301ec007801d00121b0400187010136067c34b8117020a030c05e80e1014e3dfc5d9917101ca16544f589f3143633cc674865b08e613940188cb4804b162c08880251c15041635081db0209045e35081db0bfa1b5a04dc1171db900c60e8809b0062239a08bc07b001e007408b80c280d7435400d8903060207a4525806a822f002400185d9055217f41498cdf1ffa3c6400d89030652131c180814703d2168c093407b9dba0024001801d00f6030e32c8b60813720d44f98ce913d633cc0728a1b1bde0ce423c82b3014a045c47288f503a232d410f408394961d7c21186ef21d1001600280678cb22cc200ec0090006019c0a1800902b21904033808301361cdc033800902b2026c00180c3003a19043a386ed00da04840ed84150c6a1b5c12c8fe9074612442e585ef1459020e001800900ce056406180030dda1d1c041812e8187028c087864101861cda0acc00300ce0564033899d00061d1c37680091f6e006c00187470dda161466686390e7e1ab4102873d04b2140c25f816f0b4208dc5164159933a1d1c3769106803b1d1c00e85a8828705240a186d50e8e26740ac81e102c1050e0a187470dda078c061815902ee19042158503022208120acc747133a05640b0ca4b1022204c2c5899082b30f9436686c68293113418b41438e8e1bb42338ccd04561bfc3a386ed03720c9a041c4670c12020a097c1e30d9a0e0c87986b30706078c36680130db2258c4e08807105208142904121926e1bb421181e10d9a0c242268747032a191c290844502d61194250409b80061d1c3768ccd0b6a007c4b1822b03b6049474b814881073b646b4840480db1d1c16f87b31d620a5a033c351174a2c94007839f0106002436080030e0201b404d8a4d1dba2e7c5868b6110f204845b885930cd620cc4f589f113d227cc4fa89811952271c6608c6b0f823cb4674866d183631e4052808500ce06b447288db07ba255c0e88165181a0b540a18aa3169e32d47ce8af3041e04bc08583a1116a07aa0a1c4cf01862bcc662852909061b9c3c541219dba21e45b0806d173e293436080fd048a2d3c5798c2113d627a44f9866d195231ac674866b18360482097c40b03c60e0c16590f3029a110c12e819b115901b637787b300ca0d8c481806d078243542d486fe824332d405288e522fd041630486d6801f003c5968b43038e07d47e2400f86a22c9476e8879001d03f62da8ec68157119c2da82eb0a422b4c28e85fb024a1704091408386a23b7400180090156020c43c8b2d03ea2d0a055c05f013602aa041c0090006020c055800f164902ae03d8aa30156113437f801b060207a4140840b0642292c07e858b093206f41f685d481fb399403c828f0af102ae22685850c7241642908a4b0a1a0082041c0090106000a04dc309027a39940c18a4b03c21b342f1408386121d7c09e807b0702004c0f181e10155004e3668963088d0026041800907e2194c06540098106032c1f880090cc60dfa004c0030106) (ReplayFast.packedGroup 6 0x2b400140e980061d4418c83790cde1bd445d8553071612d4072c0450ac5036e001875106320de433780d30976020406d800d018e21142d7856281b7000c376836f0aa903560c0800b0006028c3a880d5079a415477785890f3e00d43ed881081ab000c069875106320de433780a3015a3074535855304720b040db40d380060c640ec839081a305f418c80e9105502c60f98d130143000c07f8d710c79002e00582bf0162002c0018d130756354c085867b1316028205fc00306fa1402058c00b057e002c11d82ba81131964574407d803a2ce403ac05308a1002e76e800b1749017e058805f011101a604e863900f9002e034823b0016030a039c00300ea01cc0f085b0817731ec51c40ab80061f3c1bc82330eba024402a80ab00ea0fd407a91bd0916258c25884f68157000c119809100aa1d743e78a4b0af6088c35d8495060213dc7a985dc8017002c049c00306320de43e78f43149615ec24c85770caa17542a38741012a142c3948963068e110c22081db02c501a60018c2113d231ac0348879001602ac3e780b1016a292c049842b0cf218e4320886312c6006c3e9830105de06f417940b580060de403a81e1237a1b344b14093800608cc048805501261d743e78a4b0af61aec111849506020ae42a385650ff502c600187cf06f20c642268f43149615ec24c86550a8e1a3c2ea40ab80d2002c054c0892331026e00183791a5603a40ab8a4b0af61c8c247868c80df1d7404883bb00aa1ad4001809100aa1d741bc90550af603d4378848b09fa351403787228127000c1bc875d1a5616a46c6409180060de43ae831901d21782044c00306f20c642268f43149615ec24c85d50d7e10fa03dc003217211dc30d406980f601a40614087800608cc2da8379048a1f3c0d089230c4241642bd8f870a22140a03dc0690016000c2338379046601ec041892306b9020e001807506320bb441c85e51d121abc286807d8166140a03dc00306f2119c5f3822d06b901be40681b680d3002c00182330b4e0c641bc8f430af6292c24c865506b9017e00180590b4e0c641bc8f431496183a02cc57f00050146001844d00fa147428a8f0f2151002e76e8059001500f60018611044d002e5ca800300162cec5268ba516e200f45b088330cd6198c2c989eb13d22e2c6548c6b17de1e0c33682a703be219c43282cd0fae19e45cf87cf0da61b64215905903b613a400d403d807a000c5b88379063220c44f589e91bee0a7a01ec00306f20c6441889eb19de37dc5cf804b00060c641bc883113d637dc5cf8b7113d231ac0038ca90f061f046778f43149a2e2c8c989e70cd2199c6868261010a37d4201806f0aae135c2f38a4703ce042c01e83671f7602640d4404b80061134175896306f20c647a18a47237a00f6001844d0a2a1a9c0da834e8057100c4b188670cf20d82005cedd172a00ac01e8b3b174a21e45b0883113d632a43c1800b161a000c41889f112ce29341bc86c1001e2bcc32c80fd169e013423e866b0cda1db2005c00b06120122005c01d04be20c44f58ca919de1964427866b0cda002c402846c8093000c3e783790ede0e62021c03503a61e7c0558034807b3b7401591988067146c2b8402b805600c62fe803119be258a018c0030f9e0de42d385fd1b120edc8de80770092109c177835a80573b740158181106227ac2d38024805b000c3a4886c804b000c18c8379004a000c18c8e911e16025431e402b830220c44f5823b0053000c1bd831901320c8c3578005004b2e5400181811bee2e7a010c0030bfe0c6419180090d5e38a200ec32b000500561f18ee28023101c2c0400d8ca61dea005c60500121bf2003c6932001001623382088007001c00280030226045400587170d56182a005c003000a001c089836b0086078c00690f3033a185455181550036161436e4007800a3a1c0058003000a001c08a860b06da0ddc1b580110e8e00540f7832100d243b433787e50d2a1c7200ac00b000a001c30581c703023822008c00b038e06040018005000e0454305836d06ee0fc4065800d1f66129c10c82af03de433412883b51aea2efc043400b800a000c00381fb0cea000c002800703f62c84521872b06d606040988b1700d2090c87687e504b21c7437b84bf12320034591882f02fa27ac3298cef0056145c0258bfd06a9001e01982c30051001600382bf0009001e00180050cea001c0fd8350800f000c1b584170862046c1849123088e04340cc81f1000e3cec439400786120eac6a9873102061ada002c351164a0014001837103f62bcc184904303c6258c0ea85850ebe034c006400586a22c94001837115e6001400181fb001607ec0498006801702c4003c1811dba002c4174005800607ec1b88005001a001c0eb8af2800f2e940c0882f13d63b740038b95006a399c19940078ee220bc4f489eb000e2cec5b88b4f025a017a002c351164a000c1b58005001e1cac184876f00221d7c09e801500ae46ec3fc835b003601e42c29058802b163430281cf001200b439080408023000c002871506d6003c1b880bd10f21cac00680110029003e01e824e800b0d44007800504ea290a002c003000a02ea007cb250006003c002872b0042060400e40218816014200ec0150005002625984b712c6081a002c003023a4334002800914862c843be86530039))) (q (q (ReplayFast.packedGroup 6 0x403c0c24051976620cc4f589e913e626bc635815d00fe3f1407080e90356014486d818b00c23432028c0030ea20c641bc866f0b5204b4040812121fa171a000c003004601fc7e2804f00160354053883113d627a467789c718d6028443388650ab219e40b0844d028e0234360801900a202f402b80df03563c4c3eb847108f611d42e685d504fa0364003813512da051413c800104510236001801d1f8a01fc41889e918d61564432886713e233044f589c719de05740c58e33022e037c0d583bd07ba1f5c386847108f611d4478808d026a07dc47e896d017a09e41428289089e0874123852c82c331ac64c90e302ba00c486d40a18006100c18c8c2706f20edc64b82590216028450e80d90451051e00180d5089a1e7c0058379020201b209cc085054e04e2090c2e70d5e0222080c75306120ee409040d58006002c06a809706f2034c05c80ed81da17dc0be40ed80060de403640d58016000c1bc80d30172139c2ae85f702fa01f2036c55d00f9008e00580d502023a1c011887903022da432c815880470074001883113d231ac4f58ca90202002c011811101aa01b40a38161001a213c329865f0cb219741e68b63168a2da451c8b31160600441ea80ed02a62ba41ee838f03c63dd460641618006002c06a8023028e1d1c0808d0f0f3e00340afc20103b6000c1bc80e5082a110a0acc1550159051e080800b01aa008c0a1c0030e8e343c2d48de0827707142b140e580061d1c376872320aa359c24788110fca03944ce412d80060de418c8ccd12d603da04dc00306f20c640888aa30e8e1bb404d874f199a1022088c12b00050406001800b0202008a084c003020324dc82a874701f2040403c40238212008c15d800b04e20032084c023001604b4088883513d21f04138800305760634084883b1ea904461d580228113000c1bc831906ca325c2fd841518a501f672180028047008c06a811100fa21e427691a7106901f60888023006a035441889eb13d233bc6548c6b121201f442783d707aa056404481430cb219740088b4516b204ec0424143822203540448023106227ac6778ca900fa002c05681428233000c1c7815b03c60c0418386cd0886006c0e18641029a10ac07d89da815b000c18c83790f9e10ac32086391005022601180d5015a20c44f58ca919de01f401a89090222051c0af8653023202220afc00b01aa008c088883113d632a4677807d02aa050a0acc4ed1e3d055600185b508ce0c641bc87cf0db2076c4ce815501ee46f42868eca82ab449c34241479546051c837800c828f09140a1c035106227ac654884f07aa0f5c677890913d231ac11f91871a7a064c3708d93047a3cdc3418e33010a189409cc3dd10c902b60058753004600d40568eee8223000c011800b022204b443c8181173a2eac58a801915f636045fb89eb041a33bc78f847102720de45358be71b8617dc44285c9068104e62d38e0c825b035409681118006002c06a8097024204448448002825f036430081390396042c3668562825b008c01a883513d633bc77783cd0006031408f412180060f4c2ba40ad879a02b208fc00306320de45358c45041a036408f8d75169a2c2c3b38af0823f000c18c8b5115ea1d9c587407d806a2424427818f167a2ce43708f3700f9044606a8057028a002a011c0230ee203540058ce5022204b400181210222002c67280230ee2035408f812d906a27a407988790cb22d145b4812d16b1047e005811f022233940988181022203540058ce500461dc441889e90ca604ba098c00306f20c647a187db00321f3c2fb92171ff218f41508079012a144c3cc412f96da2d2c0968b928223000c09787b720aa291c088800b00461bd41bc800d03c246f46d68415101615ca097c003001604bc08887db00460c641bc800d0f9e003c7fc8817242e04c41a58d5b027b10b464b4131950e08e43cc82d123de006a08cc01d13d632a406a86590cbe19745a28b6916622d7c08c8b02825f1f6c8b141218f6e291c82a810182023112088c111001504663c180ec8223000c2d387f28047035400581190046044441a89e918d60484093c0030f6e41545238aa305760c641bc80b5030210248c881570bee16a41a6802b032e110a090c10d001504464f0800a8047000c3ed844d023e04443db8a470f7241540808f93090a0bac2ea90a903c239a401182a105d2417a088c0030dea04443cb853b150e0c7477a8101052a025208fc0030fb6025c8b14119822e002a086c00306f20c6408683f70e9d045e23387f30005045600183790a0e3782089c0030b5208946414111889a1bd403b81c0821b000c1bc831907ee258c2b183b724aa03dc51f8259003616a402281c50e8503e600186ed1e5d035606a800b04e203e2082c751133a3f7c75180eb06020c1c03c801b0a8a40ca081c003033a025c0e740f981aa002c21280e90fda067403580f910f22d0c5d58b1505222da45ce8bf7106a1b8481a8217042227ac18a82f51f4d01ae0018425033a034c1bc87ed0dda01ac1d683fe81f310940ce80e9006a3bbc1e680c180061d4418c83790cde034c063834b0ac633fc06040f580062cf46fb8b3881ab002c7438181001603540018319106627ac65480db01de443403740ef800603a406980db07761d4418c83790cde00d442783cd015a015425c8780815b) (ReplayFast.packedGroup 6 0x141b58093007a37dc14f8b708057000c00280250032030a008c00300320c04008811922ce10aa012c00300160024002800106d61f3c05a8013005a21e4015882f13d627a46778ca918d600bc01980251496205c3e98eb90855009600187cf068a0124012402f80020dac0098093007a024c52685bb06d6004c360804b04d6399c11e884e80570004005836b000a004c0168009015600ac019802f007b2c2c1b98af08067000c00980b506320c04183801100f2118c3c4843b003614346858502805f000c00e8879005620bc4f58cef149a27a46548981063200041b580490ede213c0c783cd16c211042de866b0826258c00881a71cce03d4586805312f6282c1b98315011500ae001844d0c2200f42e685d10926474a009c0030f9e078c87986d9002318e4359400b801200140058ba50186000c43c8233061201243e783190132149459d882f13d627a46548c6b149a213c32f8011079a0f540428c8d0792100c60690e30fa60f742b78b72801700140048ba5000600041b58233061201243e788790056002c41789eb1952213c1e6842b005e0f22005c00321a61f4c0e780130226002c29f803307920b144b140338026044c1e6884f13f631ac27d8862804b21e44f589e9195231ac42783cd0049002e05a800a805f18e44b1402b800621e4119830900920c6436085bb013220bc29289eb19522934427814b07aa2cea009c30903c6004a004c009000a0004018807b005a030c015402d962a0dcc57d402b800600c4043804301fa0d142da80b50f9e00041b58879105e27ac4f48ca918d6213c1e686d9004a0c041838435005e01e41db850d00d20972012c8191b421102004c0091749002e6eb80028013001401880c3000621e418c8323005e00c41198309009203f4233882f13d633bc1758e6716c205d45ca4005847600140548b8b0012060441789eb232e1134012400997162e940018233000a0604000836b0012465c001831900ba0264005839d087e1e9c81086a68017000c18c809900ba0c2424985d500160d1c13b824b0d720252005c00300ba0c6404c84930baa1ae42b44009803a097c000836b02520dd4494882f13d627a46548c6b149a002401f86690cce02943c18b948013000c023831900ba03144368099079a0894427843f006a1234015871d192d001600080050012000c005802d0b5619642018b69055a2d72005c653004100260028b3b00020dac00480210016017c8cb402988ce16bc755400b8006119c18c8181105e27ac4f48ca918d6009400584670a9216bc1b0802280432c241b98aee8017158c4b18739005d002600180050e92020c5f340058476000c0c0823300022cec004882f13d231ac4f58ca906320c8c017830906d6119c3578029000a0e142f985f5097a06c4091835f044a09da002c00306320c8c3578467005e152408e83a90bf612f407880d702de0e3400280231715002600183190012002c010800c805f000c8d985628043000c2ff80990b12124c020400b80060b64004876b04660c64191846700421abc2fd81250036160c101800300160c2440a857101d614fc28b838d09de48a2011c035030219a442781fd0cc6492433383d51c6628e409c400b8fbe00ca000c0011d0e002a000c003001600bc0008023009e3f140c08051009a1d1c37683190f9e0de4049866f00e6292c721831f01ca11840668c44809b000c86d80a700fe20d44f487c118d627c466089eb13020c641bc80571efe2a8c04687270b361a2425590eb14164034085808f017a013416d84f2811f000c00c81e31766053406c821a811b000c02b8f7f06f20c64053883513e633a40568019017a17dc026812f1439015e00183190ea6094c89b830907a61c7a017c0010302002c035802300a200040c0800b1f8a21f4027807f0206082c5d990db01c2109406980e91efe02f406f883513d627cc6778ce9005e228c02b83a50cb6021202bc00301a602f4212810317661d4407084530f12038c0c4899d026e3a8c085813d0181014600080231f8a21f40c0800b00060c641bc883513d627c4677898112ce01443a3836f0ead01463f6807b006202f45d981550436195c07180568003002c7438000800f000c7e2800721b61a2441b89e918d61f043548866800f000c0958fc5000e449c62b840310ca32643e980cf02b9001e00183790632325c1db85ab021609041148883054900060118fc5001600043a3800700a2000c011800b0dda390c2e98d0f106a423c4f490db0f821aa485e40518016000400183190e8e0452003c0010016000c088831901461bb41d6806b17ce08bc037400180463f14027800b00022ecc00380510516000c03f82130b2a48ac41a89eb1302086c327865713e2259c67789e901c20c6402b81d900f644dc86d8f7f074e0a7a02bc213014e01fc07080bd00ae03740a28f7f07fa25c44b983f905fe029415a8c1e80a305645d980a7106a27a44f8896704260144030c15d18d601fc7e280e121b6062c68680b71e5a0bea028c00306f2029c23381210216047409280bd00ae0e140a28f7f0452385406c84a50b8e023c2d785f2800f008c0008bb300fe3f14027800b000e0aac5d980e101d21fb421280df21b60e9c7bf4007976601fc7e280e100a21b04254810f01be06ac86d820b1066414c4f4831318d63cb4003821505f6)) (q (ReplayFast.packedGroup 6 0x16ec00ac001002a00140648034807700cc5b0805f012608ea01cc01d001d00ce0008039002a064454380328073000400a840b0265000e1db8002806f1f3c00140198032000a01acc45000500ce5358002805b0314001402ba37a000a014c55d0005009e4368002804b343c00140238c7a000a010c3eb000500761bc8002803703fc00140178632000a00ac3e1000500461f98002801b0e3c00140058006003400090c31766001413382aa801b000c00090c3000a099c00640058006001400083e1063602441c783e9069a1154078848f0f8a0c7c00184550b520e3c18d83e1069a0e4c1f48077069600ec078848f0a2211bc86681910546132a002c0030002430c1cf8039000a3f1486682670416436c0c58181030e46344f48c6b0f820792002c003000200e4861800504ce0042002c003003a000400a8039000a430c1f0839f01a6099c0c0882f13d633bc6548a4d001a3454032813f1cce0084510401580060004861838f07c2011c1108ea50036060400a80e11f8a01fc109815d105e27ac4f48cef0516009406f8f130f4a0c0c86690da802b000c00083e1008e430c1c78221003600460c0882f002e27aa002c0030002430c1c783e1000a00e400a8fc51efe01fc0118aa3106a27ac677802703c6056c6b18443081e1de486d80290021009e00180a7176600041f0818102ba0a2c01280df00c6228c106835301b213d42cb85990cca009a012c00300020f84038402381a63b7200ac0030002001401c90c3071e0f8400a8aa3106a27ac4f48c6b002e078c0ad8d630886100c2078779002203cc43c865921c62d6200bcca919de00041cf8023001a005a011c01d030200d43158909230e34f40c792490dc2014c6e38450802b000c000800500720e3c86183e10636102c1f580d304ce0604011801509c6291c2f4834d03520502011c01d106227ac6778a4d195200041cf80351cce3bbc010d1871e6e063c03a401b80060c241f08c9b082248c200bc003000206041f08065179a2a3c8c884030b52463433c805a800b000c00090c307c20e3c1108ea5002e4572000c005057e000400d8023000a002c0bc80208047000c00d80050046009411a8003017e0c647448d131aa619ec5e88edd0ce22462012c0030036001411a82bb001a000c011800106d603fc7e880d10005008e001801b000a0aec0118235003e053c0ae40238006006c00282350046001400682ba8047006c002801f8162000a00dc003000a177c0028003063202bc744817b003500160018319000a00041b580230f9e003c00f80250e8e01ac0398a4b102210ac3f2813b1339009600f800500020dac011800f005e00947e2802d01e6004a012c01f000a00041b58023001e00bc01585f700aa002c018802502b100c600180e9020a027420a8563237a011424384b5006d00ae001801f000a00041b58023001e00bc3e7831901a607643a781e300262a8c3f2802500fe2ecc86d80a70d1200c44c68f8321d61294085873d1b5e1d140478151130a03ec0788be90056291c28c8ff90c8900c60018bb301a6084c000836b001e004c0f683190e9e1f9404f802f15461f3c4c0808f0b8a036421586711b5e18f2015c13f0356364a014c9eb13d226043e08ea1011d009643c8067105e27ac4f48981195202ec32f865916b22d145af81b30f06054a00fc003000a00041b58023001e00bc18c8103012600647a1802d001621e441789eb19de32a400f8a470261007e005813f1d5e047a007c0030632003c018802b006602743f284c30d3a007c6d7908f018e0222011c00500020604012802f00463f145c9802d105e27ac654919100060c641b5874f0fca027c0ec80c510da0f3482a8273109e194c49b850d0f3a04fa011c005004a00bc0008029004601bc04d800b001a050a011c029000a009401781810002008c0278bb3001620bc06989e900c2029a011c029000a0094017818100020dac01e85f70042010441789eb13d200fc3298ca918d6010c2ac8023024e0432021c0030632100c0638c9680833884077403d80520014012818100020dac069882f13d6260405d800d007a4634001802f01a62a8c204815706321d3c744804123de02cc31b404180060c64744874f0c7a000c07891ed0a2e18da01ec003063200041b5874f03b2100c1db8c9704b21c742d48003097e32a42a4831900020dac28b846f235e128c086852501ea1894315402f80060c643a98253226e0c2417e83d306b2435c384402980060c64002800106d63d0c01489370af500a60028009004a060400080290016062c06980a1231900a6004836b01da000c004831906d63d0c3a78e8901fe0314436863d079a2a1c417825923de27ac1b28ca9073604fc42740098006094c17e90d7001100960c0800500020dac012802b00661f942618daf211e00a47e28b43005a2da408e8659024100a6002800106d600ac0c0802f0052002a019c00306321d5a014c00500560004012818106d600bc0108033070a194c0148403224e1d348c6402980060c6407b83b7192e00a412c812280670004002802501b500be00183191fc23a242ed811d080609648c6908f0cf2444a015c75301021da2012c00306d602e42d3800900d9002e7bf83730179002600180970201001676e80250186000c015800b001200040168879105e27a44f58319004a) (ReplayFast.packedGroup 3 0x28009000e00043a38003002e01ac01b802500e6292c0af4005801200e40034001800a0004001837f0cb2000c003801d0012003c009802f0bee0154018815880130004002800301ce0dfa001c007021200240018007003a03b4003801d0052169c03e40098012001a001c00100320fc4006801b000e005c01680270012008c74480111b52007c02c913d00060d940e38181072e1294201810b1239001e0008350800b032c000c0070002046c00240078862001600a8021000a00d40198111001600040a480a31f8a001c00e840b020e24dc01540359dba008600a8033006a00043a3893701f2008403c40358076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457882 : (runProg 6 (evenMask 217) (s2457882,get4 s2457882 0) p2457882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  intro h32 h44 h46 h51 h52 h58 h59 h61 h91 h96 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u27 := (R u91 Z1322 91)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2889 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3876,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,Z2252⟩,⟨⟨(R u7 Z292 7),Z3317,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z3959,Z1003,Z1003⟩,Z1715,Z2388⟩,⟨⟨Z466,Z3510,Z466,Z466⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4036,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1858,Z2541⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4135,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2042,Z2719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3900,Z870,Z870⟩,(R u91 Z1573 91),Z2268⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3977,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2415⟩,⟨⟨Z513,Z3568,Z513,Z513⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4055,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1901 u69 69),Z2586⟩,⟨⟨(R u7 Z688 7),Z3746,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1430,(R Z4155 u51 51),Z1430,Z1430⟩,(R u57 Z2081 57),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3921,Z898,Z898⟩,(R (R u96 Z1635 96) u128 128),Z2317⟩,⟨⟨(R u1 Z383 1),Z3412,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),Z3997,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1786,Z2435⟩,⟨⟨Z556,Z3609,Z556,Z556⟩,⟨Z1301,Z4088,Z1301,Z1301⟩,(R u70 Z1944 70),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3782,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2126,Z2788⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3231,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z965,Z3939,Z965,Z965⟩,(R u65 Z1675 65),(R u46 Z2340 46)⟩,⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4015,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1827,(R u57 Z2493 57)⟩,⟨⟨(R Z601 u5 5),Z3652,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4117 u51 51),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u71 Z1993 71),Z2687⟩,⟨⟨(R u96 Z781 96),Z3837,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1508 96),(R Z2192 u44 44),(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2897 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z837 65),Z3880,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1555 u27 27) u32 32),Z2256⟩,⟨⟨(R u7 Z296 7),Z3321,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z3963,Z1022,Z1022⟩,Z1721,Z2394⟩,⟨⟨Z473,Z3519,Z473,Z473⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4040,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R Z1874 u5 5),Z2560⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3715,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨(R u91 Z1410 91),Z4140,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u120 Z2049 120),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3904,Z876,Z876⟩,(R u91 Z1579 91),Z2272⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3981,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1748,Z2420⟩,⟨⟨Z527,Z3582,Z527,Z527⟩,⟨(R u121 Z1261 121),Z4060,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1912 6),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3758,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1450 u61 61),Z4160,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2096 121),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u46 Z3172 46),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3925,Z925,Z925⟩,(R (R u96 Z1639 96) u128 128),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1796,(R Z2460 u44 44)⟩,⟨⟨Z566,Z3620,Z566,Z566⟩,⟨Z1316,Z4104,Z1316,Z1316⟩,Z1958,Z2675⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,(R Z1479 u125 125),Z2147,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3236 u59 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z975 u52 52),Z3943,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1682 65),(R u46 Z2345 46)⟩,⟨⟨Z442,Z3472,Z442,Z442⟩,⟨(R u71 Z1150 71),Z4021,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,(R u57 Z2506 57)⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨(R (R u91 Z1374 91) u123 123),Z4122,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u71 Z2000 71),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z795 1),Z3858,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2200,(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u120 Z2906 120) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3884,Z849,Z849⟩,(R u96 Z1564 96),Z2260⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,(R Z3967 u51 51),Z1034,Z1034⟩,Z1727,Z2399⟩,⟨⟨(R Z495 u27 27),Z3545,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u57 Z1226 57),Z4045,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1414 96),Z4145,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2064,Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3074 u52 52) u58 58) u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3908,Z884,Z884⟩,(R u96 Z1618 96),Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3987,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,Z2425⟩,⟨⟨Z538,Z3591,Z538,Z538⟩,⟨Z1277,Z4079,Z1277,Z1277⟩,(R u46 (R u6 Z1920 6) 46),Z2626⟩,⟨⟨(R u7 Z704 7),Z3763,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1454 u61 61),Z4167,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2104 121),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),Z163,Z163⟩,⟨Z931,Z3929,Z931,Z931⟩,(R u1 Z1649 1),(R u46 Z2331 46)⟩,⟨⟨(R u65 Z409 65),Z3432,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1118 7),Z4005,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,Z2479⟩,⟨⟨Z576,Z3632,Z576,Z576⟩,⟨(R Z1320 u122 122),Z4108,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),(R u120 Z2679 120)⟩,⟨⟨(R Z763 u32 32),Z3818,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1487,(R (R Z2166 u110 110) u122 122),Z2804⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z3947,Z981,Z981⟩,Z1693,(R u46 Z2352 46)⟩,⟨⟨Z450,Z3488,Z450,Z450⟩,⟨(R u71 Z1156 71),Z4025,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1842,(R u121 Z2522 121)⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,⟨Z1391,(R Z4126 u51 51),Z1391,Z1391⟩,Z2005,Z2700⟩,⟨⟨(R u1 Z804 1),Z3862,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2214,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u120 Z2910 120) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3896,Z860,Z860⟩,(R u96 Z1569 96),Z2264⟩,⟨⟨(R u71 Z310 71),Z3337,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3973,Z1041,Z1041⟩,Z1736,Z2411⟩,⟨⟨(R u91 Z506 91),Z3559,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4051,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1890,Z2573⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1419 96),Z4150,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u57 Z2074 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z88,Z3098,Z88,Z88⟩,⟨Z894,Z3917,Z894,Z894⟩,(R u96 Z1625 96),(R u46 Z2283 46)⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z3993,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1778,Z2431⟩,⟨⟨(R Z551 u44 44),Z3598,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1292 u58 58),Z4083,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u46 (R u6 Z1925 6) 46),Z2636⟩,⟨⟨(R u71 Z720 71),Z3775,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,Z2112,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z190,(R (R (R Z3209 u110 110) u122 122) u125 125),Z190,Z190⟩,⟨(R u91 Z939 91),Z3935,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1656 1),(R u46 Z2335 46)⟩,⟨⟨Z421,Z3439,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4011,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z580,Z3642,Z580,Z580⟩,⟨(R u91 Z1356 91),Z4113,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1978 7),Z2683⟩,⟨⟨Z772,Z3825,Z772,Z772⟩,Z1499,Z2170,(R (R Z2829 u51 51) u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3265,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3955,Z999,Z999⟩,Z1704,Z2382⟩,⟨⟨Z457,Z3500,Z457,Z457⟩,⟨(R (R Z1187 u32 32) u56 56),Z4030,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1849,(R u121 Z2529 121)⟩,⟨⟨Z625,Z3699,Z625,Z625⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4131,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R Z2034 u56 56),Z2707⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1522 96),(R Z2221 u123 123),Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2891 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3877,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,Z2253⟩,⟨⟨(R u7 Z293 7),Z3318,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,Z1716,Z2390⟩,⟨⟨Z468,Z3512,Z468,Z468⟩,⟨(R u96 Z1200 96),Z4037,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1860,Z2547⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3710,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4137,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R u120 Z2043 120),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3901,Z872,Z872⟩,Z1575,Z2269⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨(R Z1053 u69 69),Z3978,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,Z2416⟩,⟨⟨(R u91 Z516 91),Z3569,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4056,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1902 u69 69),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3747,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1431,(R Z4156 u51 51),Z1431,Z1431⟩,(R u57 Z2083 57),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3103 u123 123) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z3922,Z899,Z899⟩,(R (R u96 Z1636 96) u128 128),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3413,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z3998,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1789,(R u46 Z2437 46)⟩,⟨⟨Z558,Z3610,Z558,Z558⟩,⟨Z1306,Z4089,Z1306,Z1306⟩,(R u70 Z1947 70),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R u46 Z2135 46),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3232 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z972,Z3940,Z972,Z972⟩,(R u65 Z1676 65),(R u46 Z2341 46)⟩,⟨⟨Z434,Z3469,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4016,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4118,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨(R u96 Z784 96),Z3839,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1509 96),(R (R Z2193 u44 44) u59 59),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2898 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3881,Z840,Z840⟩,(R u96 (R u91 Z1561 91) 96),Z2257⟩,⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z3964,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1722,Z2395⟩,⟨⟨Z474,Z3521,Z474,Z474⟩,⟨Z1216,Z4041,Z1216,Z1216⟩,Z1879,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1411 91),(R Z4141 u51 51),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u120 Z2051 120),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3905,Z878,Z878⟩,(R u96 Z1614 96),Z2273⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3982,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1751,Z2421⟩,⟨⟨Z528,Z3583,Z528,Z528⟩,⟨Z1269,Z4061,Z1269,Z1269⟩,(R u46 (R u6 Z1914 6) 46),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3759,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1451 u61 61),Z4161,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2098 121),Z2770⟩⟩,⟨⟨⟨Z141,Z3173,Z141,Z141⟩,⟨(R u91 Z926 91),Z3926,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1640,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3424,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,Z1797,Z2466⟩,⟨⟨Z569,Z3625,Z569,Z569⟩,⟨(R Z1317 u122 122),Z4105,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1965 7),Z2676⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,(R Z1480 u125 125),Z2158,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3237 u59 59) u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z976 u52 52),Z3944,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1684 65),(R u46 Z2346 46)⟩,⟨⟨Z443,Z3475,Z443,Z443⟩,⟨(R u71 Z1152 71),Z4022,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1836,(R Z2511 u51 51)⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨Z1375,Z4123,Z1375,Z1375⟩,(R u71 Z2002 71),(R u120 Z2692 120)⟩,⟨⟨(R u1 Z798 1),Z3859,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2201,(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u120 Z2907 120) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3885,Z854,Z854⟩,(R u96 (R u91 Z1565 91) 96),Z2261⟩,⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,(R Z3968 u51 51),Z1035,Z1035⟩,Z1730,Z2401⟩,⟨⟨(R Z500 u27 27),Z3546,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u57 Z1234 57),Z4046,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3722,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1415,Z4146,Z1415,Z1415⟩,(R u57 Z2067 57),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3075 u44 44) u58 58) u59 59),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3911,Z886,Z886⟩,(R u96 Z1619 96),(R u46 Z2278 46)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3988,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2427⟩,⟨⟨Z544,Z3593,Z544,Z544⟩,⟨Z1280,Z4080,Z1280,Z1280⟩,(R u6 Z1921 6),Z2627⟩,⟨⟨(R u7 Z706 7),Z3767,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R u121 Z2106 121),(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z187,(R (R (R Z3206 u122 122) u125 125) u128 128),Z187,Z187⟩,⟨(R u91 Z933 91),Z3930,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1650 1),(R u46 Z2332 46)⟩,⟨⟨(R u65 Z411 65),Z3433,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z4006,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z577,Z3633,Z577,Z577⟩,⟨(R Z1321 u122 122),Z4110,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),(R u120 Z2680 120)⟩,⟨⟨(R u96 Z768 96),Z3820,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1488,(R Z2167 u122 122),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3948,Z984,Z984⟩,Z1695,(R u46 Z2353 46)⟩,⟨⟨Z451,Z3491,Z451,Z451⟩,⟨Z1158,(R Z4026 u51 51),Z1158,Z1158⟩,Z1846,(R u121 Z2523 121)⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,⟨Z1395,Z4127,Z1395,Z1395⟩,Z2011,Z2701⟩,⟨⟨(R u1 Z808 1),Z3863,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1518 96),(R Z2217 u123 123),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u120 Z2911 120) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3897,Z863,Z863⟩,(R u96 Z1570 96),Z2265⟩,⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3974,Z1043,Z1043⟩,Z1741,Z2412⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨(R u121 Z1249 121),Z4052,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1892,Z2577⟩,⟨⟨(R u70 Z676 70),Z3742,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1420 96),Z4151,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u57 Z2076 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z3918,Z895,Z895⟩,(R u96 Z1627 96),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3401,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z3994,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1780,Z2432⟩,⟨⟨(R Z552 u44 44),Z3602,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1293 u58 58),(R Z4084 u51 51),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2639⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,Z2117,Z2784⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z942 91),Z3936,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1661,(R u46 Z2336 46)⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u7 Z1129 7),Z4012,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1824 u44 44) u52 52),(R Z2486 u128 128)⟩,⟨⟨Z590,Z3644,Z590,Z590⟩,⟨(R u91 Z1359 91),Z4114,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z1979,(R u120 Z2684 120)⟩,⟨⟨(R u96 Z775 96),Z3830,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1500,Z2185,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3267,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3956,Z1000,Z1000⟩,Z1705,Z2383⟩,⟨⟨Z459,Z3501,Z459,Z459⟩,⟨(R u120 Z1193 120),Z4031,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1850,(R u121 Z2531 121)⟩,⟨⟨(R Z627 u69 69),Z3701,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1403 91),Z4132,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R Z2035 u56 56),Z2710⟩,⟨⟨(R u65 Z824 65),Z3873,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1523 96),(R Z2222 u123 123),Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2892 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z834 65),Z3878,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,Z2254⟩,⟨⟨(R u7 Z294 7),Z3319,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z3961,Z1013,Z1013⟩,Z1718,Z2392⟩,⟨⟨Z469,Z3515,Z469,Z469⟩,⟨(R u120 Z1202 120),Z4038,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1866,Z2548⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4138,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R u120 Z2045 120),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2942 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3902,Z873,Z873⟩,Z1576,Z2270⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3979,Z1057,Z1057⟩,Z1746,Z2418⟩,⟨⟨(R u91 Z519 91),Z3570,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4057 u51 51),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1905,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1439,(R Z4157 u51 51),Z1439,Z1439⟩,Z2086,Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3104 u122 122) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z923 u27 27) u51 51),Z3923,(R (R Z923 u27 27) u51 51),(R (R Z923 u27 27) u51 51)⟩,(R (R u96 Z1637 96) u128 128),(R Z2324 u110 110)⟩,⟨⟨Z391,Z3415,Z391,Z391⟩,⟨(R u70 Z1100 70),Z3999,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,(R u46 Z2439 46)⟩,⟨⟨Z560,Z3611,Z560,Z560⟩,⟨Z1307,Z4102,Z1307,Z1307⟩,(R u70 Z1950 70),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R (R Z2141 u44 44) u58 58),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3233 u59 59) u61 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z973 u52 52),Z3941,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1679 65),(R u46 Z2342 46)⟩,⟨⟨Z437,Z3470,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4018,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,(R u57 Z2497 57)⟩,⟨⟨(R Z604 u5 5),Z3654,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4120,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u71 Z1997 71),Z2689⟩,⟨⟨Z787,Z3840,Z787,Z787⟩,(R u96 Z1510 96),(R (R Z2194 u44 44) u59 59),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2901 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3882,Z845,Z845⟩,(R u96 Z1562 96),Z2258⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3325,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z3965,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,Z2396⟩,⟨⟨Z478,Z3522,Z478,Z478⟩,⟨(R u57 Z1223 57),(R Z4042 u51 51),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3718,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨(R u96 Z1412 96),Z4142,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u120 Z2054 120),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3906,Z880,Z880⟩,(R u96 Z1615 96),Z2274⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3983,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u51 51),Z2422⟩,⟨⟨Z529,Z3585,Z529,Z529⟩,⟨Z1272,Z4062,Z1272,Z1272⟩,(R u6 Z1915 6),Z2623⟩,⟨⟨(R u7 Z701 7),Z3760,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1452 u61 61),Z4165,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u121 Z2100 121),Z2771⟩⟩,⟨⟨⟨Z161,(R u46 Z3178 46),Z161,Z161⟩,⟨Z928,(R Z3927 u51 51),Z928,Z928⟩,(R u1 Z1644 1),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3425,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1110,(R Z4003 u51 51),Z1110,Z1110⟩,Z1798,Z2468⟩,⟨⟨Z574,Z3627,Z574,Z574⟩,⟨(R Z1318 u122 122),Z4106,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1967 7),Z2677⟩,⟨⟨Z746,Z3816,Z746,Z746⟩,Z1481,(R (R Z2164 u110 110) u122 122),Z2796⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z977 u52 52),Z3945,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1685 65),(R u46 Z2348 46)⟩,⟨⟨Z446,Z3479,Z446,Z446⟩,⟨(R u71 Z1153 71),Z4023,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,(R u121 Z2516 121)⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,⟨Z1389,Z4124,Z1389,Z1389⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨(R u1 Z800 1),Z3860,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2203,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2908 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3886,Z856,Z856⟩,(R u96 (R u91 Z1566 91) 96),Z2262⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3969,Z1037,Z1037⟩,Z1731,Z2409⟩,⟨⟨(R u91 Z503 91),Z3547,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1235 57),Z4047,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,Z2570⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1416,(R Z4147 u51 51),Z1416,Z1416⟩,(R u57 Z2070 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3912,Z889,Z889⟩,(R u96 Z1621 96),(R u46 Z2280 46)⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨(R u6 Z1076 6),Z3991,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1775,Z2429⟩,⟨⟨(R Z549 u44 44),Z3595,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1286,Z4081,Z1286,Z1286⟩,(R u46 (R u6 Z1923 6) 46),Z2630⟩,⟨⟨(R u71 Z714 71),Z3769,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R u121 Z2107 121),(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),Z188,Z188⟩,⟨(R u91 Z935 91),Z3933,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1653 1),(R u46 Z2333 46)⟩,⟨⟨(R u65 Z412 65),Z3434,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),Z4009,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1820 u44 44) u52 52),(R Z2483 u110 110)⟩,⟨⟨Z578,Z3635,Z578,Z578⟩,⟨(R u91 Z1349 91),Z4111,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u7 Z1976 7),Z2681⟩,⟨⟨Z769,Z3823,Z769,Z769⟩,Z1490,(R (R Z2168 u110 110) u122 122),Z2820⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3261 u125 125) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3951,Z986,Z986⟩,Z1696,(R u46 Z2354 46)⟩,⟨⟨Z453,Z3495,Z453,Z453⟩,⟨Z1163,Z4027,Z1163,Z1163⟩,Z1847,(R u121 Z2525 121)⟩,⟨⟨Z619,Z3694,Z619,Z619⟩,⟨(R (R Z1396 u27 27) u32 32),Z4129,(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,Z2016,Z2703⟩,⟨⟨(R u1 Z811 1),Z3864,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1519 96),(R Z2219 u123 123),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3898,Z866,Z866⟩,(R u91 Z1571 91),Z2266⟩,⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3975,Z1045,Z1045⟩,Z1742,Z2413⟩,⟨⟨(R u91 Z510 91),Z3564,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u121 Z1251 121),Z4053,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1895,Z2579⟩,⟨⟨(R Z682 u110 110),Z3743,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1421,Z4152,Z1421,Z1421⟩,(R u57 Z2078 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3919,Z896,Z896⟩,(R u96 Z1630 96),Z2313⟩,⟨⟨(R u1 Z377 1),Z3403,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z3995,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,Z2433⟩,⟨⟨(R Z553 u44 44),Z3603,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1294 u58 58),Z4085,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3778,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1465,(R u46 Z2122 46),Z2785⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z3937,Z947,Z947⟩,(R u65 Z1670 65),(R u46 Z2337 46)⟩,⟨⟨Z425,Z3443,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4013,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2487 u110 110) u128 128)⟩,⟨⟨Z596,Z3645,Z596,Z596⟩,⟨(R u91 Z1360 91),Z4115,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u71 Z1988 71),(R u120 Z2685 120)⟩,⟨⟨(R u96 Z777 96),Z3833,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1502 u32 32),Z2188,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3270,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3957,Z1001,Z1001⟩,Z1707,Z2385⟩,⟨⟨Z460,Z3505,Z460,Z460⟩,⟨(R u96 Z1194 96),Z4032,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1851,(R u121 Z2532 121)⟩,⟨⟨(R Z628 u69 69),Z3703,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1404 91),Z4133,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2038,Z2712⟩,⟨⟨(R u65 Z826 65),Z3874,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1525,Z2250,(R u120 Z2886 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2895 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z835 65),Z3879,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,Z2255⟩,⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z3962,Z1019,Z1019⟩,Z1720,Z2393⟩,⟨⟨Z472,Z3517,Z472,Z472⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4039,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1869,Z2551⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1409 91),Z4139,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2048,(R Z2724 u61 61)⟩⟩,⟨⟨⟨Z35,(R u121 Z2943 121),Z35,Z35⟩,⟨Z875,Z3903,Z875,Z875⟩,(R u91 Z1578 91),Z2271⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3980,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1747,Z2419⟩,⟨⟨Z522,Z3581,Z522,Z522⟩,⟨(R u121 Z1260 121),Z4058,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1909 6),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1440,Z4159,Z1440,Z1440⟩,(R u121 Z2093 121),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z924 u27 27) u51 51),Z3924,(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,(R (R u96 Z1638 96) u128 128),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,(R u46 Z2450 46)⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,⟨Z1312,Z4103,Z1312,Z1312⟩,(R Z1952 u110 110),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2145,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3234 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z974 u52 52),Z3942,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1681 65),(R u46 Z2343 46)⟩,⟨⟨Z440,Z3471,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4020,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,(R u57 Z2505 57)⟩,⟨⟨Z607,Z3656,Z607,Z607⟩,⟨(R (R u91 Z1373 91) u123 123),Z4121,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z1999 71),(R u120 Z2690 120)⟩,⟨⟨Z792,Z3854,Z792,Z792⟩,(R u96 Z1511 96),(R (R Z2195 u44 44) u59 59),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2904 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3883,Z847,Z847⟩,(R u96 Z1563 96),Z2259⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3966,Z1032,Z1032⟩,Z1725,Z2398⟩,⟨⟨Z481,Z3524,Z481,Z481⟩,⟨(R u57 Z1225 57),Z4043,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3719,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨(R u96 Z1413 96),Z4144,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2059,Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3907,Z882,Z882⟩,(R u96 Z1616 96),Z2275⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3984,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1772 u51 51),Z2424⟩,⟨⟨Z532,Z3589,Z532,Z532⟩,⟨Z1274,Z4078,Z1274,Z1274⟩,(R u6 Z1918 6),Z2624⟩,⟨⟨(R u7 Z703 7),Z3762,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1453 u61 61),Z4166,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2102 121),(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z162,(R (R Z3180 u58 58) u61 61),Z162,Z162⟩,⟨(R u91 Z929 91),(R Z3928 u51 51),(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1647 1),(R u46 Z2330 46)⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),(R Z4004 u51 51),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2470⟩,⟨⟨Z575,Z3629,Z575,Z575⟩,⟨(R Z1319 u122 122),(R Z4107 u51 51),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1968 7),(R u120 Z2678 120)⟩,⟨⟨(R Z760 u32 32),Z3817,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1486,(R Z2165 u110 110),Z2797⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z3946,Z978,Z978⟩,Z1687,(R u46 Z2351 46)⟩,⟨⟨Z448,Z3483,Z448,Z448⟩,⟨(R u71 Z1155 71),Z4024,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1839,(R u121 Z2519 121)⟩,⟨⟨Z613,Z3684,Z613,Z613⟩,⟨Z1390,Z4125,Z1390,Z1390⟩,(R u71 Z2004 71),Z2697⟩,⟨⟨(R u1 Z802 1),Z3861,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2209,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u120 Z2909 120) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3895,Z858,Z858⟩,(R u96 (R u91 Z1567 91) 96),Z2263⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3970,Z1039,Z1039⟩,Z1733,Z2410⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,⟨(R Z1237 u27 27),Z4049,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1889,Z2571⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1418 96),Z4148,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u57 Z2072 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3078 u44 44) u52 52) u58 58),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3916,Z892,Z892⟩,(R u96 Z1624 96),(R u46 Z2281 46)⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3992,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,Z2430⟩,⟨⟨(R Z550 u44 44),Z3596,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1291 u58 58),Z4082,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1924 6),Z2632⟩,⟨⟨(R u71 Z717 71),Z3773,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1459,(R u121 Z2109 121),(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3208 u110 110) u125 125) u128 128),Z189,Z189⟩,⟨Z937,Z3934,Z937,Z937⟩,(R u1 Z1655 1),(R u46 Z2334 46)⟩,⟨⟨Z417,Z3437,Z417,Z417⟩,⟨(R u7 Z1126 7),Z4010,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1821 u44 44),(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z579,Z3641,Z579,Z579⟩,⟨(R u91 Z1350 91),Z4112,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u7 Z1977 7),Z2682⟩,⟨⟨(R u96 Z771 96),Z3824,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1491,(R (R Z2169 u110 110) u122 122),Z2821⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3263 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3952,Z998,Z998⟩,Z1701,(R u46 Z2355 46)⟩,⟨⟨Z454,Z3498,Z454,Z454⟩,⟨Z1164,Z4029,Z1164,Z1164⟩,Z1848,(R u121 Z2528 121)⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,⟨(R (R Z1400 u27 27) u32 32),Z4130,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2022,Z2704⟩,⟨⟨Z814,Z3866,Z814,Z814⟩,(R u96 Z1520 96),(R Z2220 u123 123),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3899,Z868,Z868⟩,(R u91 Z1572 91),Z2267⟩,⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3976,Z1048,Z1048⟩,Z1743,Z2414⟩,⟨⟨(R u91 Z512 91),Z3566,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1252 121),Z4054,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),Z2583⟩,⟨⟨Z686,Z3745,Z686,Z686⟩,⟨Z1428,(R Z4153 u51 51),Z1428,Z1428⟩,(R u57 Z2080 57),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3920,Z897,Z897⟩,(R u96 Z1634 96),Z2315⟩,⟨⟨(R u1 Z379 1),Z3410,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z3996,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1784,Z2434⟩,⟨⟨Z554,Z3606,Z554,Z554⟩,⟨(R Z1295 u58 58),Z4087,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3780,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,(R u46 Z2124 46),Z2787⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3220,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3938,Z951,Z951⟩,(R u65 Z1673 65),(R u46 Z2339 46)⟩,⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4014,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1826,Z2488⟩,⟨⟨Z599,Z3651,Z599,Z599⟩,⟨(R u91 Z1365 91),Z4116,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u71 Z1991 71),(R u120 Z2686 120)⟩,⟨⟨Z778,Z3835,Z778,Z778⟩,(R Z1505 u32 32),(R (R Z2191 u44 44) u59 59),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3276,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3958,Z1002,Z1002⟩,Z1710,Z2387⟩,⟨⟨Z463,Z3509,Z463,Z463⟩,⟨(R u120 Z1196 120),Z4034,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1852,Z2537⟩,⟨⟨Z633,Z3707,Z633,Z633⟩,⟨(R u91 Z1405 91),(R Z4134 u51 51),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u120 Z2040 120),Z2713⟩,⟨⟨(R u65 Z828 65),Z3875,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1526,Z2251,(R u120 Z2888 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457882 ok2457882)
