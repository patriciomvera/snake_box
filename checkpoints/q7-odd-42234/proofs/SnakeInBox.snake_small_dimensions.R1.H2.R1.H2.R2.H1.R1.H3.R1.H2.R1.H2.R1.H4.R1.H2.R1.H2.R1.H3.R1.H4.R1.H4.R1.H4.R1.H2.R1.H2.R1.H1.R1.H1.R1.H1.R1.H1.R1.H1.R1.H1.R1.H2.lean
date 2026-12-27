import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2437428 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (lf 92919941079177) (lf 292766964886405152) (lf 436900847076180048)) (node (node (lf 117110136316053) (lf 92369177608216) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 126457663250626) (lf 135805726957799)) (node (node (lf 4093878293) (lf 116561118134336) (lf 4093878293) (lf 4093878293)) (lf 279253966913847318) (lf 7449731143) (lf 925773)) (node (lf 11476967587) (lf 104466155389082) (lf 6510288969) (lf 2023651))) (node (node (node (lf 13423149193) (lf 3195179) (lf 13423149193) (lf 13423149193)) (lf 8560118009301034107016) (lf 6644342851) (lf 1153045214564843680)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (lf 11216124835161333678124) (lf 128107668906181) (lf 62129454243913)) (node (node (lf 6375596055) (lf 139651399532616) (lf 6375596055) (lf 6375596055)) (lf 3825655861) (lf 53331750395977) (lf 69826438324303)) (node (lf 95119098552483) (lf 35738356244535) (lf 423388948615282714) (lf 141304358953151))) (node (node (node (lf 1543675923) (lf 3309887) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 55531042054213) (lf 15369789603)) (node (node (lf 119307280490633) (lf 109963242962996) (lf 119307280490633) (lf 119307280490633)) (lf 3691421747) (lf 120410416455883) (lf 132506789404873)) (node (node (lf 53328528793625) (lf 123159932829786) (lf 53328528793625) (lf 53328528793625)) (lf 3825541145) (lf 1008921229322191048) (lf 131407411994831)) (node (lf 56627600613411) (lf 96111964126363120197550110) (lf 53332555767885) (lf 141303419248833))) (node (node (node (lf 46732801122323) (lf 3277149) (lf 46732801122323) (lf 46732801122323)) (lf 96768634470564) (lf 1026932878649893058) (lf 125909316706469)) (node (node (lf 120407194837147) (lf 125356540198966) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524986916) (lf 663629) (lf 7181459499)) (node (node (lf 123708011454617) (lf 139653412798566) (lf 123708011454617) (lf 123708011454617)) (lf 864792845361676440) (lf 414377900465750036) (lf 132507192074449)) (node (lf 127005875298467) (lf 140200551866527) (lf 12913153249393756454942) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (lf 128105521160359) (lf 106115691323553) (lf 436899747296051232)) (node (node (lf 954862087519248530) (lf 105563317338136) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040583343) (lf 3837319128084159971396) (lf 131407143526599)) (node (node (lf 10537361557) (lf 125357211287616) (lf 10537361557) (lf 10537361557)) (lf 135802505339063) (lf 14966989007) (lf 13429734147099646853164)) (node (lf 15235113123) (lf 33539064504349) (lf 123709622493385) (lf 16577781943))) (node (node (node (lf 1679517) (lf 3178801) (lf 1679517) (lf 1679517)) (lf 10994520702001000833058) (lf 13356277955) (lf 6913040483)) (node (node (lf 2066179465188917542920) (lf 116559507521576) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 132503030849709) (lf 8560262142083443769540) (lf 57731273269289)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (lf 31339772715033) (lf 12396716465226540220488) (lf 110620845065368920025317422)) (node (lf 125905692565667) (lf 35738356211759) (lf 122610245001371) (lf 140204310388959))) (node (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 11953940565911115702338) (lf 15772442819)) (node (node (lf 7969822190145161576596) (lf 125356405981236) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959873587) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 53330676293657) (lf 139652607492186) (lf 53330676293657) (lf 53330676293657)) (lf 101717107974297) (lf 5704933443) (lf 140203773452495)) (node (lf 56628540137507) (lf 106115691405487) (lf 6510321693) (lf 141303352131776))) (node (node (node (lf 46732801187861) (lf 3277151) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 1630279) (lf 1044961022799544484)) (node (node (lf 102815008776339) (lf 139650191573046) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524872212) (lf 14027432139) (lf 129207851638955)) (node (lf 1008911880453079192) (lf 34638710399003) (lf 118761551593620) (lf 141303419314353)) (node (lf 1035927981128999074) (lf 9371810785588751548590) (lf 123710025195679) (lf 3293453)))) (node (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (lf 128105521225897) (lf 1153027620231119008) (lf 141302345490641)) (node (node (lf 1252017190694215698) (lf 119856968712216) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 62125695688745) (lf 114912455614661) (lf 8781695141208057757862)) (node (node (lf 2214846491) (lf 139650862661696) (lf 2214846491) (lf 2214846491)) (lf 855785096552431766) (lf 16040714443) (lf 69826572574823)) (node (lf 55528088969251) (lf 35738221977645) (lf 123159866671304) (lf 2089087))) (node (node (node (lf 647199) (lf 3178809) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 15235342531) (lf 7181492323)) (node (node (lf 88520954929301) (lf 125355600674856) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766697) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 14966579355) (lf 139652204838996) (lf 14966579355) (lf 14966579355)) (lf 35737953542169) (lf 132505178595533) (lf 132507192090831)) (node (lf 125906229469349) (lf 69823350956063) (lf 14698496154) (lf 1153061708850118878))) (node (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 117111747289283) (lf 6778806341)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 129207314768067) (lf 1080992019110461608)) (node (node (lf 88521357631641) (lf 131956428636256) (lf 88521357631641) (lf 88521357631641)) (lf 106115288703145) (lf 1744981) (lf 8855513644349823500462)) (node (lf 96218610196643) (lf 106115691372703) (lf 1826911) (lf 3219847))) (node (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 12027736546106405347394) (lf 61029942616103)) (node (node (lf 837756402579759250) (lf 1523770) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167217803412) (lf 1695823) (lf 129207784521898)) (node (lf 3422855203) (lf 279256166205571098) (lf 118761551593620) (lf 1085498367650955440)) (node (lf 26940786663433) (lf 9371806279240076607646) (lf 140202699612319) (lf 3244303)))) (node (node (node (node (lf 145140367032329) (lf 3211559) (lf 145140367032329) (lf 145140367032329)) (lf 8560118009301034123428) (lf 1597507) (lf 123709622460577)) (node (node (lf 100615985488019) (lf 128653061865496) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446957) (lf 114912455614601) (lf 1908841)) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (lf 1107989974220062870) (lf 8781650092566125297862) (lf 69826572574767)) (node (lf 55528894341157) (lf 4094074925) (lf 1794139) (lf 8523595838))) (node (node (node (lf 1695903) (lf 3277117) (lf 1695903) (lf 1695903)) (lf 129204361715875) (lf 46734143692867) (lf 7181459491)) (node (node (lf 119307280507017) (lf 139649252048936) (lf 119307280507017) (lf 119307280507017)) (lf 864788446912544936) (lf 58829979607107) (lf 7047028777)) (node (node (lf 8191210140627843104918) (lf 1884262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825639449) (lf 123709085556937) (lf 132507192058031)) (node (lf 1026919682362613922) (lf 69823216705583) (lf 6241869909) (lf 1148553160883421374))) (node (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (lf 499757) (lf 125907840344261) (lf 6778560549)) (node (node (lf 10404224882845128286226) (lf 116560447045686) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661834773) (lf 5167996997) (lf 1925227)) (node (node (lf 123708011454623) (lf 131956697071716) (lf 123708011454623) (lf 123708011454623)) (lf 864792845495992488) (lf 51132995510293) (lf 7584211025)) (node (lf 127005338443943) (lf 105015911309487) (lf 69825498701903) (lf 3350935))) (node (node (node (lf 117108525670547) (lf 3309935) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 127007486173379) (lf 468430992672604198)) (node (node (lf 4093878299) (lf 128655343566906) (lf 4093878299) (lf 4093878299)) (lf 34638307581975) (lf 5302214727) (lf 876645)) (node (lf 6644097059) (lf 12752216234) (lf 53332287332377) (lf 811091)) (node (lf 3837174995301750325256) (lf 35738221944865) (lf 1843297) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (lf 128104447402149) (lf 106115691389105) (lf 436900847076180000)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 1646665) (lf 131407277777063)) (node (node (lf 6241361941) (lf 1572928) (lf 6241361941) (lf 6241361941)) (lf 279253416822489110) (lf 7449862223) (lf 925741)) (node (lf 15235063971) (lf 35738222026805) (lf 53332287234073) (lf 2015458))) (node (node (node (lf 630813) (lf 3244331) (lf 630813) (lf 630813)) (lf 1400875) (lf 5033746499) (lf 9445746397715736690848)) (node (node (lf 18143619768329) (lf 102265856147496) (lf 18143619768329) (lf 18143619768329)) (lf 11216124835161333661736) (lf 119310502109321) (lf 62129454243881)) (node (node (lf 6375858207) (lf 1736788) (lf 6375858207) (lf 6375858207)) (lf 35737953558569) (lf 62128917192781) (lf 69826438324271)) (node (lf 99517145063587) (lf 35738356244527) (lf 423388948615217178) (lf 141304358887647))) (node (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (lf 1053944579064430763) (lf 55531042086981) (lf 15772475619)) (node (node (lf 119309428007061) (lf 116560312827956) (lf 119309428007061) (lf 119309428007061)) (lf 3959857203) (lf 129206509478091) (lf 132506789404841)) (node (node (lf 53330676293663) (lf 125358956118106) (lf 53330676293663) (lf 53330676293663)) (lf 94298575369917379513745432) (lf 1080978823360118984) (lf 131407411994799)) (node (lf 56628003282983) (lf 96114251527134608856825886) (lf 6510321749) (lf 141304291786976))) (node (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 1026937276696404162) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 126456051843126) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524986900) (lf 6241755205) (lf 495454789460115498)) (node (node (lf 864779649745649816) (lf 131957099724906) (lf 864779649745649816) (lf 864779649745649816)) (lf 1531963) (lf 414379549934518292) (lf 132507192074417)) (node (lf 127005875364007) (lf 140200551833775) (lf 12913288357382577569822) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 141300197744817) (lf 123710025179345)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 3837319124235667931144) (lf 135805726941383)) (node (node (lf 10805813397) (lf 126456722931776) (lf 10805813397) (lf 10805813397)) (lf 135802102669463) (lf 16040730831) (lf 1957999)) (node (lf 1017906985415508131) (lf 4094124085) (lf 123709622493337) (lf 139654554501302))) (node (node (node (lf 1679533) (lf 3211569) (lf 1679533) (lf 1679533)) (lf 10994736874783114616866) (lf 13624713411) (lf 7181475939)) (node (node (lf 3246879176145877778452) (lf 1376296) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 106114751783081) (lf 7969930299079227113608) (lf 7584161893)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (lf 3825655849) (lf 12396716473473078771788) (lf 110621361578709332567638062)) (node (lf 125906229436579) (lf 35738356211743) (lf 14899962058) (lf 140204310388927))) (node (node (node (lf 3422773267) (lf 3342661) (lf 3422773267) (lf 3422773267)) (lf 3288703019) (lf 112713432342723) (lf 15772442787)) (node (node (lf 7969822186296669536392) (lf 126455917625396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405347) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 10625612834976808796184) (lf 125359358771296) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288719529) (lf 5704933395) (lf 140203773452463)) (node (lf 56628540203047) (lf 106115691405471) (lf 6241820749) (lf 3162371))) (node (node (node (lf 10182836931263069331474) (lf 3318163) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449485359) (lf 56629748359235) (lf 125909249589412)) (node (node (lf 120407194820755) (lf 105565599039546) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 13758980293) (lf 130857656139978)) (node (lf 1335331) (lf 33539064487963) (lf 14497259668) (lf 132506789224625)) (node (lf 1035927981531660455) (lf 9371810785588751548574) (lf 140202833862863) (lf 3326221)))) (node (node (node (node (lf 40134926082057) (lf 3293473) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289417) (lf 1153027620231053472) (lf 123710025113761)) (node (node (lf 87421443301523) (lf 123155503644696) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446959) (lf 119310502125765) (lf 9076843046387410583718)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (lf 1107989974287311014) (lf 14966972615) (lf 62129856897103)) (node (lf 55528894275619) (lf 4362575925) (lf 123159866671256) (lf 69826438225983))) (node (node (node (lf 647215) (lf 3211577) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 15235375299) (lf 6913024067)) (node (node (lf 119307280507029) (lf 126455112319016) (lf 119307280507029) (lf 119307280507029)) (lf 132503030833321) (lf 8560262142083443753096) (lf 7584161865)) (node (node (lf 12819095703) (lf 1785946) (lf 12819095703) (lf 12819095703)) (lf 4362543157) (lf 123709085573321) (lf 132507192090799)) (node (lf 125906229502117) (lf 34638576148527) (lf 122060489179290) (lf 1153061708850118846))) (node (node (node (lf 10403094675) (lf 3342663) (lf 10403094675) (lf 10403094675)) (lf 4094042157) (lf 125907840311491) (lf 6778806309)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (lf 92484965266054652776169490) (lf 981897982156300482) (lf 1049465172316979368)) (node (node (lf 106113677910173) (lf 139653010145376) (lf 106113677910173) (lf 106113677910173)) (lf 106115288703129) (lf 51132995625029) (lf 9372026984762097385646)) (node (lf 100616656707747) (lf 140200686117047) (lf 53332690034767) (lf 3227907))) (node (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 113812943986883) (lf 61029808136231)) (node (node (lf 981871590655615122) (lf 123157785346106) (lf 981871590655615122) (lf 981871590655615122)) (lf 12148048020) (lf 5436465223) (lf 1071985919098699946)) (node (lf 6644080675) (lf 270248416591036442) (lf 1777753) (lf 1153054011731607728)) (node (lf 57727649128487) (lf 1581121) (lf 1008928926708908190) (lf 3260687)))) (node (node (node (node (lf 110512261243017) (lf 3227943) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 4765294659) (lf 1153045214564909264)) (node (node (lf 86871620378770) (lf 131951596797976) (lf 86871620378770) (lf 86871620378770)) (lf 62126769446953) (lf 128107668906183) (lf 7047274597)) (node (node (lf 4228112411) (lf 126457259802696) (lf 4228112411) (lf 4228112411)) (lf 1515577) (lf 1712209) (lf 69826438324327)) (node (lf 10773132750418941878306) (lf 4094074909) (lf 52233044189211) (lf 69826371108926))) (node (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (lf 129205167055019) (lf 55530236715075) (lf 15504023779)) (node (node (lf 119309428007063) (lf 100067638165556) (lf 119309428007063) (lf 119309428007063)) (lf 1080961229026328744) (lf 12175256455500821782594) (lf 132506789404901)) (node (node (lf 1318945) (lf 1917034) (lf 1318945) (lf 1318945)) (lf 35737953443865) (lf 132505178579145) (lf 140203907735759)) (node (lf 1026919682631049378) (lf 69823216705567) (lf 51133398294557) (lf 141304358904033))) (node (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (lf 11879686315) (lf 125908377215173) (lf 468429893160960036)) (node (node (lf 10404368998033204142098) (lf 1490998) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140480991253) (lf 630859) (lf 7449960523)) (node (node (lf 106113677893785) (lf 139653278580836) (lf 106113677893785) (lf 106113677893785)) (lf 864792845495992472) (lf 414379549934633028) (lf 7584210993)) (node (lf 127005875314855) (lf 105015911309471) (lf 69825498701855) (lf 3178761))) (node (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 113263121064130) (lf 495453140528185382)) (node (node (lf 6241361947) (lf 131953878499386) (lf 6241361947) (lf 6241361947)) (lf 279253966913945638) (lf 6375989323) (lf 876621)) (node (lf 6644129827) (lf 12752216218) (lf 5973385289) (lf 811059)) (node (lf 3837174995301750308872) (lf 292768064666533936) (lf 53332690051105) (lf 3227925))))) (node (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (lf 128104984289447) (lf 106115691389089) (lf 436900847076114464)) (node (node (lf 810733705035423890) (lf 100065759117336) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819226791) (lf 44535120453701) (lf 135805324288167)) (node (node (lf 6241624093) (lf 119859653066816) (lf 6241624093) (lf 6241624093)) (lf 105015777091751) (lf 14027448523) (lf 827469)) (node (lf 11476983971) (lf 4362575931) (lf 6510288921) (lf 17114783975))) (node (node (node (lf 147339658756124) (lf 3260715) (lf 147339658756124) (lf 147339658756124)) (lf 58827831894059) (lf 5570617411) (lf 1153045214162190496)) (node (node (lf 18143619751945) (lf 105564391079976) (lf 18143619751945) (lf 18143619751945)) (lf 97318524526761) (lf 128106595131529) (lf 7047274569)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (lf 35737953558553) (lf 62128917192777) (lf 69826438291535)) (node (lf 125905424130211) (lf 35738356244511) (lf 414381199000682522) (lf 141304358887615))) (node (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (lf 1053944578930204834) (lf 11953868503918762827842) (lf 15504007363)) (node (node (lf 6789122479188201341064) (lf 1474612) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187619) (lf 120410282221763) (lf 128108608430249)) (node (node (lf 35736342732825) (lf 128657491050586) (lf 35736342732825) (lf 35736342732825)) (lf 106115288719541) (lf 1080987069898670284) (lf 140203773485263)) (node (lf 56628540153895) (lf 96114251527134608588390430) (lf 53332555767837) (lf 141304291786944))) (node (node (node (lf 46731190542357) (lf 3162463) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 1026937276964839618) (lf 127558718603460)) (node (node (lf 120407060603027) (lf 128655075131446) (lf 120407060603027) (lf 120407060603027)) (lf 252230719546621972) (lf 630853) (lf 131407411962059)) (node (node (lf 1008894837821505688) (lf 139653681234026) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638710399027) (lf 119311307415701) (lf 132507191877809)) (node (lf 819750800968704162) (lf 140200551833759) (lf 123710025195727) (lf 3244301)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (lf 128104984289445) (lf 869299194036617376) (lf 141302345490649)) (node (node (lf 30238247673875) (lf 116558433779736) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 3837319128084159971336) (lf 9076870068535266394310)) (node (node (lf 87971467575444) (lf 128655746220096) (lf 87971467575444) (lf 87971467575444)) (lf 105015642742935) (lf 13893198023) (lf 62129856929895)) (node (lf 1351717) (lf 4094124077) (lf 119311307448473) (lf 761917))) (node (node (node (lf 13691617436) (lf 3309873) (lf 13691617436) (lf 13691617436)) (lf 102816082665643) (lf 15235326147) (lf 6778806339)) (node (node (lf 3246879176145877778440) (lf 119858042454056) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 132503030849705) (lf 8560226109437932765320) (lf 7047258185)) (node (node (lf 10671579287) (lf 128657088397396) (lf 10671579287) (lf 10671579287)) (lf 3825655833) (lf 114912858317001) (lf 132507192090855)) (node (lf 99517413531813) (lf 69823350956087) (lf 14899962010) (lf 140204310257855))) (node (node (node (lf 5570256915) (lf 3162439) (lf 5570256915) (lf 5570256915)) (lf 3020251173) (lf 117111478853827) (lf 8634112179769926238370)) (node (node (lf 7969822190145161576584) (lf 128654940913716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405331) (lf 129206509461699) (lf 132506789159081)) (node (node (lf 10625756950164884652056) (lf 126458870415456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288719513) (lf 6107586627) (lf 9372026984762366017742)) (node (lf 10846928735012546469922) (lf 140200686117051) (lf 6241820701) (lf 3187075))) (node (node (node (lf 10182981046451145187346) (lf 3342687) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3154468903) (lf 56630151028807) (lf 127558718357668)) (node (node (lf 120409073901723) (lf 109963645616186) (lf 120409073901723) (lf 120409073901723)) (lf 12349513892) (lf 14027432133) (lf 130857656139946)) (node (lf 2617548835) (lf 279256166205636650) (lf 118761551593620) (lf 1153054011731804368)) (node (lf 1035927981531652258) (lf 9371810785588751483038) (lf 140202833862815) (lf 3162383)))) (node (node (node (node (lf 145138219417609) (lf 3227941) (lf 145138219417609) (lf 145138219417609)) (lf 128105521160329) (lf 9445602264933327044768) (lf 141302345490593)) (node (node (lf 100615582834835) (lf 125354526933016) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 128106595147973) (lf 9076870068535266164902)) (node (node (lf 4228128799) (lf 1638472) (lf 4228128799) (lf 4228128799)) (lf 1107989974287310998) (lf 16040714439) (lf 62129856897071)) (node (lf 29140078370853) (lf 4362575917) (lf 119311240331416) (lf 8523726942))) (node (node (node (lf 148439304618014) (lf 3309881) (lf 148439304618014) (lf 148439304618014)) (lf 129205167038635) (lf 1017924579749298371) (lf 6913024035)) (node (node (lf 101715631349911) (lf 128654135607336) (lf 101715631349911) (lf 101715631349911)) (lf 132504104607917) (lf 1663051) (lf 7584161833)) (node (node (lf 14966579351) (lf 1835104) (lf 14966579351) (lf 14966579351)) (lf 31339638497305) (lf 132505178595529) (lf 140203907735783)) (node (lf 810742502202319010) (lf 34638576148511) (lf 53332555817045) (lf 1153061708849987774))) (node (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 401453) (lf 125908377182403) (lf 55531981545509)) (node (node (lf 50031738740763) (lf 105565330604086) (lf 50031738740763) (lf 50031738740763)) (lf 1482805) (lf 1053955576194228418) (lf 1080992019110232232)) (node (node (lf 106113677910169) (lf 126459138850916) (lf 106113677910169) (lf 106113677910169)) (lf 101716973658265) (lf 51132995624981) (lf 9372022478413690945710)) (node (lf 127004935774371) (lf 140200686117039) (lf 69825498701915) (lf 3260675))) (node (node (node (lf 117108257235091) (lf 3162479) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 127007083520195) (lf 495453140528414790)) (node (node (lf 1286173) (lf 125356808634426) (lf 1286173) (lf 1286173)) (lf 101167217803412) (lf 6376005711) (lf 7584178277)) (node (lf 2886000675) (lf 279255615845777434) (lf 53332287332425) (lf 9445818464106941382832)) (node (lf 3837174995301750325284) (lf 35738356260897) (lf 1144037465621381278) (lf 3293455)))) (node (node (node (node (lf 11275534473) (lf 3309863) (lf 11275534473) (lf 11275534473)) (lf 8560118005452542083208) (lf 5033730115) (lf 1013431976446263456)) (node (node (lf 100066162573463) (lf 139648178307096) (lf 100066162573463) (lf 100066162573463)) (lf 11215908654132681343016) (lf 119311039013061) (lf 57731273498665)) (node (node (lf 6375596059) (lf 128656283091016) (lf 6375596059) (lf 6375596059)) (lf 35737953558581) (lf 53331750412361) (lf 61030076833871)) (node (lf 10773348923201055662114) (lf 95507501207548606221221916) (lf 51133398278171) (lf 141304358953199))) (node (node (node (lf 13825851550) (lf 3211583) (lf 13825851550) (lf 13825851550)) (lf 129205167022243) (lf 55531042021443) (lf 15772459235)) (node (node (lf 101715631349909) (lf 102266661453876) (lf 101715631349909) (lf 101715631349909)) (lf 1080969475564880044) (lf 12175328513094859710530) (lf 128108608659657)) (node (node (lf 35736342749213) (lf 1966192) (lf 35736342749213) (lf 35736342749213)) (lf 4362543145) (lf 132506252353741) (lf 140203907735727)) (node (lf 1368103) (lf 69823216672815) (lf 6241869901) (lf 141304358904001))) (node (node (node (lf 46730922074131) (lf 3211601) (lf 46730922074131) (lf 46730922074131)) (lf 11611234469) (lf 125908377247941) (lf 128108474425541)) (node (node (lf 87421711769747) (lf 119858981978166) (lf 87421711769747) (lf 87421711769747)) (lf 33538930286613) (lf 5436448837) (lf 7449960491)) (node (node (lf 123705863938201) (lf 128658296356966) (lf 123705863938201) (lf 123705863938201)) (lf 833265998702641304) (lf 414379549934632980) (lf 508967238012370992)) (node (lf 100617059360931) (lf 140200551866551) (lf 69825364451407) (lf 3211529))) (node (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 126457260597442) (lf 495452590436827174)) (node (node (lf 4093911069) (lf 139650460008506) (lf 4093911069) (lf 4093911069)) (lf 279253966913945622) (lf 7449731147) (lf 876589)) (node (lf 3615787041520735256611) (lf 104466155389082) (lf 48933972287513) (lf 679987)) (node (lf 97318121824421) (lf 292768064666533920) (lf 53332690018385) (lf 3277077))))) (node (node (node (node (node (lf 141841429446674) (lf 3195163) (lf 141841429446674) (lf 141841429446674)) (lf 101716168335497) (lf 141300197744825) (lf 436900846807679008)) (node (node (lf 954848893111279762) (lf 102264782405656) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040452263) (lf 44535120453641) (lf 128108608413863)) (node (node (lf 10805813403) (lf 123158187999296) (lf 10805813403) (lf 10805813403)) (lf 105015777091735) (lf 14027448519) (lf 827437)) (node (lf 15235080355) (lf 33539064504365) (lf 5973286937) (lf 17114783927))) (node (node (node (lf 1417373) (lf 3309867) (lf 1417373) (lf 1417373)) (lf 58827831861283) (lf 6644359235) (lf 1859683)) (node (node (lf 48930482233365) (lf 109962437656616) (lf 48930482233365) (lf 48930482233365)) (lf 106114751783085) (lf 128107668971721) (lf 7047274537)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (lf 4362543159) (lf 12396644407632502292552) (lf 69826438291503)) (node (lf 99517413499043) (lf 69823350956091) (lf 423388398255423514) (lf 141304358756543))) (node (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (lf 1053944579064422562) (lf 11953940561512800755778) (lf 15504007331)) (node (node (lf 7969714099905612644488) (lf 123157382692916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 53330676293661) (lf 131956025983066) (lf 53330676293661) (lf 53330676293661)) (lf 101717107974313) (lf 6107603027) (lf 140203773485231)) (node (lf 56628003266595) (lf 106115691405495) (lf 6510321741) (lf 141304291655872))) (node (node (node (lf 46732801155093) (lf 3211615) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 1026937276964864197) (lf 127558718603428)) (node (node (lf 120409073885339) (lf 131953610063926) (lf 120409073885339) (lf 120409073885339)) (lf 270245118056103956) (lf 761933) (lf 131407411765419)) (node (node (lf 1008911880453079196) (lf 139654083887216) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 34638710399019) (lf 14497259716) (lf 141303419314385)) (node (lf 1035923583082487970) (lf 7084410014100092207262) (lf 140202833862875) (lf 3260685)))) (node (node (node (node (lf 13020446866) (lf 3211553) (lf 13020446866) (lf 13020446866)) (lf 128105521160357) (lf 1153027620231119024) (lf 123710025179297)) (node (node (lf 30238650343447) (lf 1245208) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 3837319128084159954952) (lf 9076870068535266394278)) (node (node (lf 1302559) (lf 131954281152576) (lf 1302559) (lf 1302559)) (lf 135802505322663) (lf 14966972619) (lf 69826572574827)) (node (lf 29139809902627) (lf 4094124061) (lf 123709622395033) (lf 753724))) (node (node (node (lf 385055) (lf 3162419) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 13624729795) (lf 6778806307)) (node (node (lf 3246879176145877762056) (lf 123156577386536) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 132504104607919) (lf 8560262138234951729288) (lf 7047258153)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (lf 35737953542185) (lf 123709085573325) (lf 140203907735787)) (node (lf 125905692598437) (lf 69823350956079) (lf 122060489179290) (lf 140203773386943))) (node (node (node (lf 3025491222364862709779) (lf 3211591) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 368683) (lf 125907571876035) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 131953475846196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840803) (lf 129207314800843) (lf 1080992019110461640)) (node (node (lf 10625756967207516225564) (lf 128657893703776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 101717107875993) (lf 6107586579) (lf 9372026984762366017710)) (node (lf 10847144912193109418018) (lf 106115691372719) (lf 105180088500219139439820828) (lf 3195139))) (node (node (node (lf 10182981059645553156114) (lf 3178861) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4228243499) (lf 1468216364308684866) (lf 1892455)) (node (node (lf 120409073868947) (lf 116560715481146) (lf 120409073868947) (lf 120409073868947)) (lf 12349513876) (lf 114362968260804) (lf 130857655943338)) (node (lf 2885984291) (lf 279256166205636634) (lf 14295793812) (lf 1153054011731804336)) (node (lf 1384489) (lf 9371810785588483047582) (lf 140202699612367) (lf 3211535)))) (node (node (node (node (lf 145140366901257) (lf 3309861) (lf 145140366901257) (lf 145140366901257)) (lf 6789194545579406164104) (lf 1153027619828400288) (lf 141302345441489)) (node (node (lf 100615985504407) (lf 126454038577176) (lf 100615985504407) (lf 100615985504407)) (lf 62125695672361) (lf 119311039013063) (lf 9076870067985174806694)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 1107986675685179542) (lf 16040845519) (lf 69826572574799)) (node (lf 55528894308389) (lf 4362575901) (lf 123159866572952) (lf 8523726910))) (node (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 1613893) (lf 7181459523)) (node (node (lf 119307817394327) (lf 131952670539816) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607913) (lf 58829979623499) (lf 62129453998121)) (node (node (lf 14966841503) (lf 1867876) (lf 14966841503) (lf 14966841503)) (lf 3825639465) (lf 132506252353743) (lf 132507192058063)) (node (lf 1026915284316102818) (lf 69823216705591) (lf 6510321755) (lf 1153061708313116862))) (node (node (node (lf 84672462880915) (lf 3195211) (lf 84672462880915) (lf 84672462880915)) (lf 368677) (lf 117111747322053) (lf 7047258181)) (node (node (lf 50031738707987) (lf 109963377180726) (lf 50031738707987) (lf 50031738707987)) (lf 31339638579221) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 123705863954585) (lf 128658162139236) (lf 123705863954585) (lf 123705863954585)) (lf 106115288604825) (lf 46734814781461) (lf 1974385)) (node (lf 100617059377319) (lf 140200686117023) (lf 53332690034719) (lf 3293443))) (node (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 127007486189767) (lf 495453140528414758)) (node (node (lf 1946378261) (lf 126456320278586) (lf 1946378261) (lf 1946378261)) (lf 1499191) (lf 7449747535) (lf 925803)) (node (lf 3422871587) (lf 105015911211163) (lf 6510288981) (lf 1153054011328954544)) (node (lf 3837174991453258285064) (lf 35738356162593) (lf 1144036915530023070) (lf 3326223)))) (node (node (node (node (lf 13423018121) (lf 3162411) (lf 13423018121) (lf 13423018121)) (lf 8560118009301034123400) (lf 5570601027) (lf 1153045214564909216)) (node (node (lf 100066162565266) (lf 98967321215016) (lf 100066162565266) (lf 100066162565266)) (lf 11216124826914795126824) (lf 128107132035269) (lf 7584161895)) (node (node (lf 4228112407) (lf 131954818023496) (lf 4228112407) (lf 4228112407)) (lf 31339772813337) (lf 62128917192783) (lf 61030076833839)) (node (lf 10773348927599370608674) (lf 1564735) (lf 423388948615282762) (lf 141304358953183))) (node (node (node (lf 1204243) (lf 3277119) (lf 1204243) (lf 1204243)) (lf 837765199746654370) (lf 46734412161093) (lf 15369789635)) (node (node (lf 119307817394325) (lf 105565196386356) (lf 119307817394325) (lf 119307817394325)) (lf 1080969475564880040) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 35736342749209) (lf 2080894) (lf 35736342749209) (lf 35736342749209)) (lf 4362543129) (lf 132506252353737) (lf 140203773485287)) (node (lf 30239321546787) (lf 69823216672799) (lf 6241869853) (lf 141304358772929))) (node (node (node (lf 46731190509587) (lf 3342673) (lf 46731190509587) (lf 46731190509587)) (lf 11879686309) (lf 954875284611965122) (lf 128108474425509)) (node (node (lf 102815008792731) (lf 123157516910646) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 6241787981) (lf 7181459531)) (node (node (lf 123708011454621) (lf 131956831289446) (lf 123708011454621) (lf 123708011454621)) (lf 864792845495894168) (lf 396363501956268052) (lf 141303419363561)) (node (lf 127005338427555) (lf 140200551866543) (lf 69825364451359) (lf 3227913))) (node (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 126457663258823) (lf 128108608643239)) (node (node (lf 6241394717) (lf 109964048269376) (lf 6241394717) (lf 6241394717)) (lf 252231819058266134) (lf 6375989319) (lf 925797)) (node (lf 11208532131) (lf 12550750362) (lf 5973385241) (lf 6577340466)) (node (lf 101716168335525) (lf 292768064398032928) (lf 53332689952801) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p2437428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ea58dcb1b001d038e071800e96df041c2084b6d8f0a1eca5b3cb590e421fbe01a87ef0fc721fc3f18b6696d71bac3b88b698a0a13a42a04b678dfa1bec0124b658dd613ac3324b6382620dea5b0c7330e6200f25afc23506f12d76081878e8fdb1fb401a4b5b89861baa224c48d091e106c2244b598b922d5e1cd878e96ab09d413982fa96a70efc5a8c5db0f312d3e031839b05c52d36160832116970e6c3c78b4982060b8a5a3cb4300792d160c08378968703a41bd47e9804a21ac3f440e981d2003a5a0c6f712592cfe2db8924967b18a449447cf8f9e001a59dc29d0fa300943e8882a909321ec4244b3984d2099c17d4b3784760de2423c87f108d2cd600d80c4966706141bc4b318c7a19041208378965f09741bc4b2d8e7e1ee2595c1c90c6a19da41fc7130e2a00d441f83c2965317545584b27847a0de2592c51700792c8e2278664964306c41764b1f824a041c0b24b1d8f8214fc3ba4b1b81c60dea58cc4590cc92c5e01a87ed1051213643e884c962b076c1894b1385920edc1b74b11874e23521f5c1e106310fa61f5803707d128263c48a08961f17243c780fd0c052c3623d85070a2a1dc2585c3db13812c261418240960f16d4582c5d515392c0e09b83ec96031a6c33c4aff87a2025c18a4afd91f20e144864afb85922be61d082fa95ef06943334af58e7a0f7c3d94af3855a1cf43ba4af187ca1ed2577c2c30582234a576c6290c5625723f6c87d0fd92bae21584d495d31ee43d883cd0f9121d643e887495cf0b0c1704ae58e7e1ec2571c6e90b652b8614d83fe95bf18c438d8a9295bb01ec1774adb85820c8417e4ad98c7a199256bc6e907012b56220848895a718ec3c14ad18e161bb2567c35708192b361cf879695970e7c1ff4ac9832e0b92563c01303ed2b162c38ac38026122a560c57b0ab52afe31d81b10d7e19a255ec3a70f2d2a7e54f866a95770b0c1714ab98d8e1dda55bc6bf0cc91fc63f88034956b1aec3324ab38c721dfa558c71b0f292abe1db8798955b05243044aab85de0bcc0d8835e95531ea437549bf8c9626fa553c5250b021802552c2c105c12a8e1cf87b2954301ec1794a9f83621b5254ec58515152a6e1ac808106bd2a663268782945f28bc3b949cf88de273c01a4a978e221e5254ac06705c92a4e0e2867694af15fc52b4a918c861baa547c0c30176015a326c00900161932546c431085a12b2545c1490c052a260cb82e8950f071414d81f8950b11042ad4a838e161dc2540c1830f0529fe387879494fb1ab44e34a7b8282181a53cc1e10d2d29de2da855c94eb1c6c33a4a7385920bf2538c71b0ced29be1a2841694db17442d54a6b85a21dfa534c1c50cf1299e2a4854b132d29961d082fc8f9f21fc3e74a63828e26864d0803494c31b8c26d84ba94bf050c1d583fe94bb018c1714a5b86660b0c1c182e08fc31f840124a598ba218823e6c38b0f1d1f2e3e687ca94af019c2ae4a5587a61052529c3930f1d294603382e2949f00d439487f510d621e242ac87d10a9293621584eb08c9292e29e877694930d2c0ed821e948f13b43324a458e72077c3474a4386960c4a520c15f0c3d28fe00980ae947b049c099841294771444282877494730f4c3da4a3786ae05840664a358b1e188a519c4770d1926f639c89bc94631c2c3cb4a2f8e161e52516c45b0ae128ae1d6879694530eb43cc4a27853607ea512c035078220fe3f98877107d288e0d886c90ccd28861d38798943f18f43c14a1d83621b2450dc63d0ccd27f627a89fc93b70d444ed486590fa219250cc2ab08191fde1a882b708191f6601a87d90fed285e1c5836e942b1df42af4a138e4a1e52508c45b0cc9283e3c383d313b92836314867894170f1c18a4a0983b61a3a503c3dd06f528163a487b094071c9c3cb4a01850a00f24ffc5d90c0e27f627b87948cfb1c6c33e49fb88ae159a4fcc2c905f5201643e880493ef17443cc49f5826e0fba4f9c7990a061e5a403c87f100d27c638b879493df0adc20a49ed8e7614dc3b949eb8c6219da4f4c45d0059279e1c2878e93cb17443ca49e385820b924f0c3cd06f5277e2ea879893bb0d1418a49db856e105a4ecc351036208624ebc7110f2d2756227800e93a716dc3c749d188da19d240dc87b1035273e3f8885190f621424e6c6310efd272e38d8796904b202c43b882493930b0c1c582e0938f110432d49c58aca0bca4e1c5470efd270628a89ba937f08f437949bd8e6e00f24ddc289007926e63208782936f01642ae49b581be0dea4d9c18d0cd526c607785ac935f0f2c1bd49ad838a0bea4d5c5f1135317bc01e49a78f0a26963218782934701842ae4995800e06644ca49a18fde267e01287d18fa21f8a4cec70d0ced1f2e3e580069337192426886f0933301a44cbc007132b00943e5887d0fc1264e42a887d10b52646267898f8bde16aa4c6c3b70f2d262e2658434931307240e58987800e00d43e7887f0fdd26163f78034930710b421586ea93030d3c066497f83b61a4a4bec0810ad925ee465869f119d25c64b8896e92eb0ccc46a497192e225d40d8897991aa0cf4450497792561a7c497497592e20cac19381b1114925ce49a8581122925c618d82ed12df25b446a8333117525b61908327117d1aae35589550d3e2562355c69b0d56257a4b5c9230aee24d24b4c1090059) (ReplayFast.packedGroup 6 0x32c6111836c995f13440074cad826216c2655c14b19531f9c40844df8c0e137c3014c998d72004c64c4ca783c61a5a652c1dd0625328e084805301093286072800e969307144fc438985860e22434c7e710d217821c4c3891691327e273899e94bb0b0c1c48a5c993b0e34127836c97f71c645fd4c9b87760ee44c24c9993fa14042464bff85922ffa64bc079021932563cc83b907761e3c3008c4d071a13844d04c9386da0dc416880da9923163463c4c8f870a05241fe4b3f8b862cfa4f8c9f112820e2c16187cd19130dbc2cd879893e30e2c573818f05860b8c1c38c3512820ee41dd87cd09ce16fc4cf87e9130a209c43885dd191231dc60989f10e1132162dc87cc98f731ec6478c8498f731ec647c5b70f99046608c804901b5323608f81150159322e314869d0cb531c608d8c709913010c02383730efe09bc640486185861f342738387169e173e2e787d710c1321e1c582c30f9a2d24431c4e70b9e218c1c38024890b12140364c8585860e2c3e68b5906de1e642e385db18e114862e385209907267c4c285d9189a27f42e38bef0c0d3206370822a98ff13242a04c7d88b619b263dc7cd0b8e2d641dc83bb05860e2c573838718e2063c4cf87e906e6261441385d904562d9c3ca4c7988b6159a63bcae7070e31d60c7899698e711542b34c7185860e1c17187d70086202c06d4c6f900a1f82636c8af05860e2c19b8c3512960db43cb86dd04461c2c63186ed129d31ae03080da80d30cdc161838b0f9a30a4573806905c6139c0c780610aaa1f843f287d30efe20143f9863701b631a6115837298cf170c3e64c4d8bb231322e2c8cf0e22232a02fc5770fda26142e28c5d0aba156c221843d0fc2017c3e74c65903e2612631c63b0c7a2534630c71b129d317e4a8870f129d31762a4854b0f9d316e0c2823e98b324441d088e898af03442d64c5588821ac42ad8779138d314e135827303e91086210877e9347152c4d14bf185fa2d545f8809098a3156c3138c4f886e19aa626c9fd0c01312e387893a98931c44485482581b620941154c478c5624ea622c64b04661bb2621c38302860ff2034c2c3071201a41714c41802607e261fc4db0dc530f631e866a9877004c2474c398c761aec3334c3783be00f260dc1970c521c9c60d4c35832e2b9a619c50f15d530c63918796985f1cb43464c2d8e1e2632615c94d0e2225422e2c5c50b82267a614c337070f0b0c1c3455785ca1de42ab865a94cf063c0ca8a66984f15242a587ca984b17042904c238a4a160c3004c2180ce220260fca21117d30762a787d29837196c60cc98509ca267a60bc2a103f5305635c8918982718dc608c54d0efd303e0a38602981b2ac44a645218a421802605c13b082530265238540980f0a6c1fd4387870e06541704c0583f607e40b681ce9807258c292891c98030edc4d6432f85360cbc1fd4bff876e0bf25fec51508f52fee148875c97f30eec1dc89a097ef18ac3bf4bf581ae265a242c7fb0fc911c621384f30aba156c030848509ba11c25f9c799127d11c62238845109a1f2c31a847097e3200c3f84bef82961f5c4084bed8886156a5f5c8ab066e23125f4cbe9067a0ccc44f4be9914a0cdc45f4be797ce0cac19b88ba97cf227c19088a097cb24fc49a85d512652f8e11786ee97c3142428984b097bf0e845eec38507f5148e291851f13412f6e47c890d07420dba5ecc49d09421dc25ebc08305dd2f565ea88a1068222125eac32d065622025e9c8e50df223825e8c341002607ea5e7c95b0d5e22e25e6c12b02c92f2e016845d0cd52f26141828703152f1e0ef8696978b08f43764bc38a1e1baa5e0c6c10d192efe37b889a977b04d404e4bbb8a261202538c63114e12ec65888bb097730e9c1db88d496231e645578b10976f259437c895a976b2abc4738a7f11c92ece09880f0976323ac51488d297372e6c4b186f912b129a64ad88b912c223a43148a68975f145c3a980370be92eb6325878297571d7c3754ba98c921e0a5d3c13501352e965d285810b0e224a5d2c9170b0a222a5d1c45709552e8609a809e973f19143464b9d837e0bfa5cdc6f70dfe255a5ccc27f00792e5e4708857117521fe2db893490ef21dc49a487d857621ee12d86ec90ef1614447486b8f9a1bfc464482f830220ba42bc1971391210e26884c908c2159a41dc4d1086920be12e81b486470b241d0832313590fae3c483ea90430f1c1bd42bd84ee0af2012c843004900d64358034800f21ac003481390d6204a3f3c8770fcd1f5e43b87d68fab21dc3ea47d390f61f4a40ac87b1029200e43d88028ff721ec3fd47df90f61f7a40fc87f10ad1ffe43f882085a721f416947f590fa20ea3f9c87d103d1fae43e87fe85a720bc16940358fea00d23f3c7f3006900963f580248fcb1f9401247d78fce0092003c7d7000d1f563ea80068fa71f4c003483f8e2220fa580c62916012d9631e8b648cfb18c433e4b158f122c525cac34d15fd2e4e3c48ad2948b191c5224b9186a22c82575c4eb15d50af612d82bc971f052419883fc971b006c0664b8b899e16aa5c4c52d09552e1e310861b02c216525c2c4cf0dd52e0e28b85090ee92e063b7850b0eed2dfe26786430e821baa5bec01b09612dee267851896832d044974b79877a1e5a5bbc01b019d2dd60d7822096e706bc0164b7190aa)) (q (ReplayFast.packedGroup 6 0x186a6fcc5210c02180c28e80fd134137de1eb87b49beb18fc320800e9be71e3c2fdc5fb07f937c63cb89f31b3a09ac4c24def81020bba6f6c53f0f8218926f5c02510e61c226f4c6531a4d34d669a85ac9bcf0b0418e82fa9bcb1c344664de3913e232c45d88bf064622f26f0c939169223c26efc4eb09a5377612382609bb7097411f4dd98aee15726ebc10b082532161908aa489eb13d46424dd58c861e1434b4995888610f44ca4dd38c861cb43484dd18a7e1b042564dcf8386314c33b4dcd86960f1c58a4dcb83260b141724dc986960c426e3c0670d61371632187431a81370e39f87b29b671b0c50446b18d6236ca6e0c3971b7f16fc3c74dbd8bbe1e62031c39b00c60ba26b6cd6d03cd36ee0ac84149adb0a1c6b64db98a8e36de2dc855a9b6b104420687690f8536ce0cb8ac90ef6271a6d8c51b051a1dc221dc43b0c5a196a6d7c469160136b629b876c9b570f743d94da98762268251cc7871471369e39886ea9b4b18cc6d1c6350fa536862d58d9f8a2e1baa6cec115022e1e626cdc7b90ebe1ed26ccc3dd0f71365e14281e69b2b04b404d4d93858e1dfa6c8c7bd07a61eca133c27104cd363e0bb816d05c1099e13383fa9b1b0b342a5877e9b17182427a85289b1310e44cb4d878b861e3a6c2c5b90f1d360e2a385b90ab93606292875c9aff0f7c1bc439187220b8412883fa9afb051c1fe4d7b8baa28a26bcc2c1063a29926bbc23b070135d640a819c9ae713fc33a4d71900202426b7c5c314a535b613f86ec94630eb45184d6b85120fba6b4c23b07be0e026b3c5b914a535961c983fa98eb065463a4d638f3227cc4344d61875a275a6afc7210fd935761df82fd02421e626adc04301b135661df808f05f9355e2ea87990b420e7c068837a9aab101430f48398fae20e41ce4d538be216aa6a8c0671a15310e1d28c4296a30eec5a84d4f867229426a6cb390eb9352e1ff80fd07f535262a38a569a8f1c5c2ec87949a8b075c1e783109a870ef45aa87969a8308ec3764d3f8caa157a2acc55905c919463bf86510ab534f617286590ac52b4656887969a7718b431787ca9a73033c065812702cd34de221843d132d34d628785b09a6704ac0b34d318a7e12c2697c429090109b6092861c845309b40ba82289a5b06c43334d2b85361ad43ae4d29872e05142004d278ef60b82692c12b02c5348e1a488769a430f741bc44d989b211124cac193132930be3218c2e9a3f18bc162877e9a37106c2374d19933e3262685c38b05c534261a982ec99f31914671c647001d326627f8c858246261261ac2fd04e20bfa614c05b058e0b8a52ec6cb003612ba4cec631133921c633184ee90c3177450943878b0e2452034c38707720eec6428068870f0e2c65d8ca9070e218468d88710b160cdc68c48719a3a2252430c573074e17e443889010b161624430888890e30edc1cf87c110e2338c2c5888e90e3248c2b985f90b122182431c72d0d1d218619a83b9077630a43e68a5d1392139c0c68c3910c2004c35c88630f2a337c3e684e718522fe2431cc991341218648d8bf910e2284a1c3c38b074e32ec65485f910c20cdc61a89090f9a27241c3838910c633d40c68cf914263422430ccbb19521f041c583a7076e0e7c4308d1b1a16347619b8c349a370cd442b89369a3330d44944861997632a43e083b7073e2184671833705860e2c67f82e29a2f056468ac2af007921866548cbb0142007419a838b058617e44e4838705c6063402c8d150ad60cd4489858719f21e543e68861193233d268ac7c10a7e1b1c2588c390eee1db433382af0a2a18f43aa4d13886e159a688c45d1569343e2ee87949a1b14f43124d0b9212238467088949a1330e44854d07856a104a682c5470b41340e2c38c3a9a030ad43b94cff80b215aa67ec161082133de15081f49977166c455424d82de09341154c7182e60672634c18d0ccd21c62e785dd17f1166e6548cf710e20e2c16183370f9a1c0c1708ceb07121c0437b818f0b360db465d87968b370e24161838b0fc231c43f9859b18d121c61c582c30bf20cdc61a8c290f9a0e2427387e910e21c2467c8cfb86da1b743cb4cf98f9a139c19b838907760ee45fc85dd00d2218a67bc93d0f320cdc3ca8717070e1f341c4870117f133d62de85bf17f133ce14983fa99e3058430f4cef892a10a42304ced885e143423d4cb199621bb2675c3b919d31c643cb4a758c6229d2673c1fb03ee099c15045278a4e3396012885e99c7223446c8ce182c20d342084cdf93fa13fc2464a2d8b1228b266ec58918f1336e23a800e99b31c0c61187010fc1308e2e48583871e1e3a0a0c5250b06308c29086070b92050266bcb0f0a421f8266ac26b04e607e2669c14907fd334631a81c10ced333e2158ccd89d61182665c5ad1993328c2b74ca999522312663c7df0fc9331630081170c113146628877e9987151c2ad4cc18efe18dc3e94cbf80b215ba65ec041012132e613481f8995327c449f4c81995205320bdc17b190131c63f4882707160b0c4e48c71197132ee38c822b0fd2209a65cc373031e08aa197c383065d05060a089a0996f2ecc2d84cad995a16aa643c45b0d8e1992636c7fb00d927c663d88af066e27c42cc8c87124e31b41dd83b900d1321e2a883370b32321a63dcc7b196b0cdc4554c7b98f622aa659c7f30455) (q (ReplayFast.packedGroup 6 0xdba7d1c3471d893e86016845d0acd3e7e59f878e9f3b0bb40438027036d2b1e1a08ac69f371a3c0f18a329f33279c4784f9784be0aea7cac50708f53e4e2c5856a9f2306ac1784f8f8f921ec253bc57714ed3e361e389109e1f17a47874f8b855a1dc20c4c6ef0dd6062411f4d5f8e46357a7c4c34d14153e1e1eb87b29f0b01f41774f8383b61e2418b4f818b72169215fc03b005a3dfc15f82609eff1da41304d658b5a16ac07384c90059327e1c98d6507fa294c12a8df101fe327a7bec34705d93dee7bd8889064e22127bdc33f065a23527bcc899067e2432692c6251a4a186a7bbc1db0f1239ca167c37506e20b3c168838f071a265a7bac1a50cd13dce49e871112713dc60d182ec97fb1a3c5fe86929edf0d141764f6d80d2231272ec93319eb33ac72e8cf51ed71c5c6874cf587761c0c67a87ed1c01397667587030f3227cc2ef87ed130a39747004f698e7600f27b3c3451d3d12ae00e84aa9e470e847914f65847200f27b1c1370bd63ae27b0c9df12693d7e3a587b29ebb07840e986d49eb717b401e4f598ece187a7abc71b1271388e71188da9eab1af45194f53964e003a7a8c4370ae13d3e2f5803c9e9b0bb454d82f29e9704c401e4f4991561abc49b4f4791563d1619e89029e871e5c4f98a4e9c77096471d4f4184620de279fc7b30f6a0a0c5924f3d8e6600f279dc0751d013ce679b88b10d4e255279bc69b0d5e22ca79ac25910713cce1bc837b046a3cc6073802c96c72d8c01e4f2f8d821cdc796c4770d213cae1a48dee9e530cc46144f2792ce0eb44874f2591be07144a64f23864e32ca790c3a119653c7e26285aa9d6f1e2418b86931d6e1a3a5b1c13716c53c762b5856f0b12118278dc6f10dd60a0c11f4f158dd63c543774f198f021eac3754f178e5e1bac37787b31e2b192c789c281047d3c4600684cd04813c3e2648f0d805a03842d64f0b88f63c26005809a9e0f1d2c3dc4ecf825a3b3a782c10b02c53c0e37b88cc9e0304dc7794eff8d761a3a56ac57b0d5a2b5277ec6bd0d1d3bee073837e9df3275c4674ef78e362332759c6cd1d653bd619688ba9de704bc2d64ef1870a3612777c3e507c600f214cc39505320fea659c3850592279c38189f906de0db427380fb0dee1f84133817519653bb62e189e69ab716942cf811d1ab53bae39d87b09dd31b343bb4ee787ae3ae2772c093001d3b8e0ac803c9dc3096c15c4edf8c261dca521c1d71485012e02580d89dbb075410e4edb83c61a3a76cc51314013b5e3cc87950b3e09d427e8a4e9dab23d40cb88a2972f2e5c4504ed391f63b4637f88f49d9f01540784ecd917e22ec44188bd191f0c941d08c8e9d97294c4874de5919e37944654b3f967e249c2dc89409d93141427485449d8f29342d54ec583ae0c4a761c3e31d7d3b063a287b09d7f1d1c3d94ebd89023aee25784b109da119275cc3d500793ade09989c09d6b006c1104eb38036087a708c287007932ee37c86ff12761cbc49e44718ef211c2034c2d500d1166e0f7859a8e9f1e4465d46958c923842348c6950d211d363a6803b0e9d01a60f78068942b15fc50a459b8f22166a758c6a7152532ee16a8cba9c2312fc7084d5185863542612c57518493abe28b8bc297a31ae45e84bc78c8e2f1a703c64b1c0d375639f8dd49a8b0d2c6a244d9883a13620bdc24f02f5316e13f8c5a9bb706046ed4ead895e141c2594a33946600f2755c73f0dd9365602a8d949d531e1c3c14ea7831a3a9621b866c9d470d141e983129d430edc4fc4e9f83560bb2552c393063a2a9274ec0590ac5298e0a18a629d3717542db86009d330b8417482c700d9016e02d82e49cc333a47304e9795d616aa74ac013067607ea749c82f06f13a463c383dd06253a3e3bc855c9d1b15bc22d8e8b8b2e15aa744c5d914253a1e1a882ec9d0b1e143c14e83830206da740c58d0ad539fe04082f29cfb074c1894e7b86aa16340408b76853f0ff42008269053d39e639787bd079a1eca73bc2c105fd39d6217847a9ce70f4c5214e718e4e1e5c1388e649cdf139c270860884a7094c14f4e6d8bb639ae1d887989cd31f7400b4e67836e0bb2732c6290ced398e3e387729cc31c643ae4e5f81fe0ff265fccbf05c539762df85bd133d396e00480f09cb30e5c72bc5cd0f1d39561ca82550801394e2e5843f0ab5394632884469c9f1c645bc4e4d86962c52725c1ab05e539261d78a02944f1adc009833b144d391e21b86649c8b021c1794e43872a0fea720c4d10b5525fe35f897e9c7f0a6c2004a518e1e28aa50ac33914a2019c50a4e3d8862120271dc25507f538e618c8209062938de24084ac9c6b0d4c2cb4e3381de0dfa718c0591b052d761cd8b5d05d138be3c0834b06291b6e2cf86db0f2938b603a859699cb33942944e2b885a1192714c0ef0b61389e0f6821a9c4b10b42304e2385822732710c5b914ad387e1c982e29c3b033c0668051013d1a563c086949c370cdc5644e198f121e0a70bc0810ad538562588d2f0965384e01a881d0399384622986eb0a2a10d2707c34505dd38361c288d29c170adc3b74dc38f0a370a666c9831999382646988fd15be23e26cbc3171b2e0c52703c23d0de138161ef823b0e8e1ee4701c7810dd933a61348ce89c031e3c380838f0fc137fe320866a983b153460e4dfd859e1dfa6fdc53f0b12) (ReplayFast.packedGroup 6 0x404a187c0891e0200f41878663140200f41408641031541160af802c861f0c3c821c64b20750c3e01b830f001a00247f680f1204e00a454dd02d08c10c3e044800d061e2a6c3208663207a410401e80ed026e16bc57584c9047a117c37686bd0d8e1d4a820c285207f08dc0c5503d87be32de1f0803c95370c3c0448a4d0b5604dc01e83df073e381c15f430f801a0024187865d08ca29340148cb70b550c3e0448a9b0cc60c3c575903b007a04dc81d8ef300793dce7b98796a0770a2481cc2810dd940de45c88d1066e22e44b089ad11d12a6e0068465149a40140148009153540d63e08772861f0c3c802c137025e16ba187c03d14020a040c5408981120c3c80284a10072002469a90270ad540ce4f8903191ea1be447c502f9ede020c0d3802ca04f042407850058072022401d902707e2002481786410cc63864818850f0a2e1bac8025031971600e401d83f10c82386400490059a6a03c4013824320093ed636a8f5d0696062c7da8216a05f00e4044800d0012118401480f11a69409e1878089007600e400485ef132216ac69a84c101e2009c08481070486409c816c4a10ad540a61618a16a04f003423086410cc6409c74290290da940ae4628a1711e140a63c1818b0f0e1e841048205082e0f9a813c6410d921aec806c78303161e1c0f5430f801a0c3c80684c1099e117c812c6c72011408e3d08782a04324d463388c4a03f24b4318892aa03718c47584f259e4a22ba7c7c78707a63e3a806c30f0c8240342d585170dd6402280acca911e1403601c8089061e003400486c708be00a454dc0f10b6111f68068928861f022401c8009001a119401480f1149a16c215fc5d12021022601d80891a6a0ddc15f86410cc61b2435d818b0f060c3c0f542bf88fa0afc2878e0701122a6c80a4cd3880e100c3b94a8186a637ba15fc08908fa34d454d80e706ee00341cf84370d3216ac26084cf0a22141423084a10d821b34540861b0f820afc0c6901b176d2a06016839f0ad6334c1e382b50f162a041304cd38f8e1dcc146825f176e334c5f487971ffa1be44868c9f1199334e04082ed0636334c80ec9cb1271334e486894f19a6226280dc6830f2e196c7fec9570e36255254dcd3501ce00e400685ef131e13042828461094212943668a9b1ae31eec30d4a9b87ba00b41e681670ad62a6c70e8ca3034e0bb223ec089001a406c32086c70d921aec22f802b09da407423e85e50a2e00ec80b83c7201d11f6044901b203a0034363845f09d6381c27680290d761b243318641007600241cf84370d3216bc23e83770e161d7c0c58ffd03d60f1c6b8862102761e5c48888d117d23ee26b8c1bd1ae22efe5df89389ae335c4498501d8d8e17bc39d847ca037293470385ab0ba217bc8095019831a1e6432d895aa02f0ae473150058f06062c187878a9ffb00ec01c82ed05e6021c684834907dd2efe538893a95db2efc44c468395da255c31889548113022401c90050c82198c3418d3508b611741bb80e70f06062c01686851eba3ff413082b10da91a0e341850f1c0e4022341d00501121a0c24a849f0d7a405c2679008a02f381c3a685188d07198c3208089001a117c23e84eb1c0e16bc3a683770d06062a802d0050112381c2d590158ba2404e1cf90118f322eda807c78b0f0540362e1894aa0170bb41798355010d1bd637a893a8af324d44918579111d402649e90078dee24ea044d0070c82198c0448d3508b611741bb80e71d0a1b540c5802d0f4b08141304089a00e198c32085ef07ba00ec01c87a5140a022436581eb03160ddc2d640898cc619041e683dd001a00241cf845f0daa00a427584ed1c0e16bc1bb809f031606f4104820b05da02248058621027623144b89008a01716440658ae11ef63c0c16082fa9e07239c37b88e495c33c0c46747a58cc619042f783cd07ba00ec1cf87a50f9211f4250849f0d7a1b2c22c861d03d604ec0c58231005a042c1798ae117d240267dc890295c322ec45f88cf113e0cac570447d8cc61904006845f09d613b42d7851906ee11f4343818a940b1e1450250078bde16ac802c4cf1735400e276845ea00327942d54fff805a13243754ffd850a0fba7c6c12d00aa027a79bc1bd03c2074c4b08f371cc935c6468816b037a254c6b888e903a632a447e8d8707263e345994d718b8615dc19082c11346156c2b18e7705f63174033811f1ae13fee1d983b513093fe60d8835105e93fde0e18ff58e3e19da67bc1c119ed34363e08d0c9fe70aac7f8c3cf08293fbe15b86c3043d3fb669a8aeb0b613fae3b9876d04ee096c36482b89fd3151c4994f859f0a00b27f3c1a31db928d629f8a349fcb18ec34686970d7e07927f1ce4709113f860d682f49fbf18ec35f868e97eb034c5fa4c07867a301a7eec28503c93f6e3768bd29fb329342564fd784b237e27eac5b714a53d5631d8f549fa714946954fd1915e1ad44a84fcf81da00f27e6c01f042d3f2e416829e9f930f9401e4fc78ade02cc2b34fc58c1a159a7e1c2ab042d3f066a888969e5b1d247964fbf87ca3ef604b83109f7715fc2bd888a9f730e4c1fe497f8c7625fa7dbceb71c9926ee28b813713753ed615882429f670f441e7803c9f631d0c3a0803c9f5f20543f24fad8e6a1ef43db4fab89a23c6a7d4c34716293e9e1a38f829f4b1bdc49e4c5798ae)))) (q (q (ReplayFast.packedGroup 6 0xb241db8b13131a357464e89f3071e2d544d050d391ea0e9c48450d1916623dc03488caa19f333c2d550cb91f20e9c486464d8c9a128424f8d7121961ef486489ab0e7a433615787729ae3179c6b850cba19217c46c38fed208615aa864cec7218f16ac659803915d5431639e803ca18723d446482c3217f2fcc1b94d879b0e42f637c89369b0f2bf44968d87129d193604490bf199e1184369802909da16c44c78d530b5603c401e864d0e7a0ab43b9879f0f052bbe06290c31d9a2bbc4788bf3217a2f6c47250c39d9a43068149030a17f1b043c28735199e11843d987b9005200ac2d887690be217bc0788009007a0914145867f8cfe1e0a85ec6f917a642ee1d08908a17326ec3c786f915f93b3676688c6a16f42dc388870f12b942de4af871b12c542d648686f7121d42ce4708321119142c611a86f0a15f256c37f8966a15b1b243668460989724f46258796a1571a043c14c47988e24da80ed01d127542a63258b249d971bdc7654b7b8bde1d145bd50a78e5e1bb2852ca531189428e3c58a1ea14304cc01e509f93ce240284ec0c7042a032284dc3d70079426619589aca12f23c484ac9e71205424e8329072a12322ec77b898ca0a34144179508b868e0bc2840c8c5127a1f3483fc6f711f141ee32e8e849bbb00246ee505b8afe223a828c08706920bb2825c28104f6098281bc34905e138ae76a865a9bcb1a045d64bf387160e1445f4b2580ae003a4eac745007926ee47a89e712110afe6549030848f06b413040898112091c15f89bb0cba40ec4ea84551e022fcc82049d5848e26ec32e903b057e022481b81371352275481b8137057e091c4dd865d2076421459249bb93763c0415f90371bca26a412380891c563c046678b25964a40126f2c2bf048e02241408e331bc941064d8800ea06f022412382bf136238a24ddc2bf048e29342d589bb200b1bbc1bb85b09bcb0a244c1800e857f091c15f865d2076401409b8de4a03304dc01e5005848e0afc32e903b1d5f3bcc6664cfba10a33ec22f4e299c82003a6f2ceaf007933362d584cf00790afe15f82471c523c046598de5001600f469a8517208640b46664de58112091c7148f011bca38ae226800e9bcb333c2d880f10052009c7128f1a999b33346f28460996716ac2d68ccf208640b215fc089048e38a4780843700760a2481d82bf1306333431387810c86132400784a1094a127c79d856b208616b42e88cb30bea15ac13d828505120e7c34c8e2b07d240d482086d12032085a78ac8e1065a2252715c05100f609ec1408285079e0c5c83d820f06c132ce79d827b05020a241cf869907c60f543d3877320f606347bd865b11ea24244708cb312b138a65269005057e00f42d58eaf0a2e38ac6f2c02b1e2933ee0158f1a857f0a245f18f14848f022412382bf20a20fc25f9c00f135300f42878e2887e326c483185aa857f41b41ef89a907be41b44d890632095091e83f839f048e0afc2e8908a857f0afc5f9907f20da091c1f886631ede0e7c812893f2102379467d895d0e22258a812c65d1c31091e15f902508aa41fc3318089073e1b2435d8247001e416c2e88aa1206d416e83683f1a0b60fc2123d07f057e1b245f9906d0cc60e7c1e782470ba23dbc3cc88fd007a1794654424781122fcc1e78247057e409422e86630b563fb483180e5005a0ad4130508f927e1e5c77b893b19f7272c47b82c3071633ea846c6dd06d942263c785c31681409683f906d204a0fc401d8aeb057e198c1cf85ab0b62174482182f32112422e3cc9072a113174436486bb206f1e6481b50718172085a704c8f71c12228a81bc8fd11d20b2481b5025a0fe41b415f8663073e41c41849089204a42142d880d120860bc42e8879911fa40a446850898b5640948424d55880e3552843d065127d4216275842b08bd420e47b871111f542063cb9072a0ff2fcc83682bf0cc60e7c1e98fed01a2410c179902b20fb2bbc4624de191b63784455497592a225344a788df12ea22ba83dc07920ef0984016506591e21d3c4624bf3a0ee17448328bf2a0f301dc02b4eed926223f44888eed12a541de836906520b60fb283ac8f90dee23ea839c9650dee259a832d0650f5a41c615f906f8cba1e0a836c03915d64012835cca911f9419683285ad0b5604bc575906980760f9a832c2bf061f197475442bf861e02247f680ef20c616ac780839f20ca0afa833c7c70ee61b3a832c3df2095418e215800ea0c300ec2fa4ed59daa22f277bcef711952a6e19082e28f5f23a419088d0861f1ebc187839f057e2a6a82fd0431fd94176305860d0ee5416e01d8e96a0b310a423d505380aa026a731d0551cc51ebe7f6812f20a617bc3d787a70bce415401e827b0ee62e6a82bc35505dd415624f84ed0a81414e1878a9b9fda04bc82185ab09d610ac54d504f8ed21b3482750518ba22fca827c1b904c12fce1cf8bf2a09b16c44cec0ef001d15d62ba893492eb07144ce496d92da25d2187c30f149a40141cf904d057e16aa826ca4d2097263c01e430f949a16ac1878b9aa083101c820504380a6409a187c27b05120c3c3b9839f0f4e0afa820c4050c49404e48e857b12590c3e24f84ed08cd02260448f01007a0c3c82090432025410632086632081412648483931191411e0d38260a0270c3c0448aeb0b561744780803d07be) (ReplayFast.packedGroup 6 0x96c20990aca15300dc016823f00f242a437651098ba2192c62286ed18b61e0c3c58dc9215b42bc3cc90ad14423b4a883c1dd17561e8c6f286cf09423b1c24a84650bea133c882d0e50ad5418683090af2207440438888e7155e23ea880c8f7155e238a87ec1a1042d43ee38590618f2a42ba232c465149a00a401585b1195a2ecc0048baf20c13cfe3a3803c96f742fc01e449583ba2eac3d18de50d9e128424a849f16f63b1c2f880891e7e115c2b590fb21fa00b287fc1d1031543f6044803d0e8e0a94117828b0406098254dc8e11536232287dc07921f300f487bc74721d33cdc0074f3f8be211945268029005616c487280d1176600f400487471e361bbc3c082231e7e43a43e490f520fa21ac769878d06e543d61a882eea1e706840c550f1806e1d4c7154ed1806e1d4a435d0ef10d63b42877c8fb0f9a233a85fc747045e1bb27a5c0eb001d3b1e5d585ad0b561e8c6f281dd0d9e128476384570ad642fc4b480530dce1b9400781a10f4a062a6f2c6c516fe190c66790cf0dd616c43a18f4a965b1e1459647a39756077436b86d1094212548768457011237943d190ef0c8615ac3c1807b01061a0482747a38c862dfc6e185f10f4637545cc86ec9bcb2eac2d681dd0dae1b4425090ed08ae15ac85f80531bca003a877cca91da543b63218b7f08ca293401586f1195a3d9478d50e9807a43860eb831306320d3c82950d78f7234942d550c7835a0bb2861c7c50c4204940b150ada1a6404637f890e9cc742dc3ca4bd397a6431a692c51115d52eae0ee8b9a88c723ac15fc3ad11a507760ee8bab057e10dc2318cad0992293466790ad09421b0473187630dce411c69290110ad5411e0ac8deca023020c03d802d208e003a731c2bf08c632b466786c1094213248568a4d17564042231c1dd17560afc73190ad0d9a0adc014802b09d6118c86785b121ca2ecc2b5800916c24174830c6ef20c208fa822c38b06e5398e15f8b61057e435c24f84a103ba2eac7318457196615ac87284cf0bea1f046f690179a02411279bc64b1eca1bb2731c465149a00ac2d586eb0dde192c11f803b055e40d42fa41dd97560afc0ee90ad0d9a00a401584eb08c6433c2d890e5195a2ecc0048b610dde08fc2b5803b055a41747314e2b81c203ac82741dd97560afc86b86c103ba38ac79b8cad0dca403a79bce2b057e435c360849f09422eac79b84572023430c2b54f37806e1194526802b0b5617a480b4e2b857e2d8415f90d70d822eac0ee84a101121a6471584570ad6439426790ed0c961ba4870803d03d200b4154828a9c5710dc2328a4d005216ac2d886eb17661744313803f176240420eecbab057e435c36084a101121a6471584570ad643940ee90c30e161b9c3af86e521d217442f490ef00f63cdc00750ef99521e5447e4f3781063cdc01650e988ae1a642d690d512d2014c00790151e6f069c0c581bd12063cdc47a8e6511ed3cde55e8f3712b5430e21b90bf0bd243a4692cca92185077615f90d709422eac0448e2b0ad643942678457093e32cc2fa8f3d21d243b43c0864b0dd207740dc802d1efe189469280b1017a0c52876c6ed1eca4374875d0df005943a6041807b209f413c01650e58b5619342d850d7999e1b4c3968a909c5711945268029005616ac2d8813117663b3c0048b611e361bbc3c08c5b06312eae15f872f011226445d5849f1c561ef43db87730be23452861c8f511463b5464588f69c572eac366849f09420afc3978e2b0f021bac37684c9149a15ac85f879f0ee609dc77050bf8b5a25a4029904f988a003a715c089057e366c2f8872f0f662eac36690d709421a643c186270c9643848728e2b08ae15ac0169043209e1ba42d84e2b886e293437785b10446034483e90c3217e38aa872d0e521cf43642b550e588ca293401585b1036e438e82182f2a1c300a4232856b21bf01e400750dd845e00f286bc089057e1e1c6cd85f10e5e1ecc6c88bab09421b344c887830c96077486b84570ad600b482185b121b21ba482750d980f6003a86bca4d007a1bbc2d8827f1d9e0c620eec02908ca15ac03f808300f20d840ee4bab81120afc5d5872f199e118423190cf0da61bac37785b11aa600a401585e70f02088c62d80d11d9e410c78b83190ad61ef42cb905720fa42fc4784bab8d82190c6e18ccf17550776189800f03ba00f2864c3b711b140464ad88fd12c222e4474893105920714195877f0cb615245348e6505f606443e78ef78a023fea5e9cfed0ad619360989042857f193486482bf17a6127c2f485e5176e174477b87c1145f34545174ef7a1b240425e9c64d21920afc0448461005200ac77b85d117a5432e39c82af20693bde2f28aeb0bd2174477b86d30b622ecc01e8009055a075c122828b0e1640ce3ca893e9def1e242d88ecf007a078c18c42bfa1921744326808921ae127c36086cd17a6174486e8bb71dee432c79582be9def40cc77b50cb857e2b740078ba7062205fc178808317663fb277bd0110f2a3ff477b83450df2432a86ec465149a16c4014802b17663b3c09880090bea00ec28b81e7202e0c441a282bea1af17446678461176e00a42d88ecf21ba1b0c86b50dd97a61b4c3c4867f0631436e8188936a1b3432c37c90d2a1af1e547fe90318df224ea5e9cbb720222f4c1db9030a1ab128424f861a9627)) (q (ReplayFast.packedGroup 6 0x1e5a6eec5f50b59368603f856a9aa700b403f8f9298031f14815858b0c352f262678da0854f08bc153826095770b241958c0090fb21f4209812b0b5909b60ee8205017a197480741538ba23f3205ec20503ba198c32e808919662aec36a826d017a0d2c22e8bc90f8636d420782ab056200b45b781531a6a00f25e4c6d51a66354c6ee800f1eba3d940c54abba04a077205ec0bd196608140ee86630cba022436a826d1efa117455d8565179240cc2fa8d9f899e367a819c039006e04ac09a81310ea6015c086904e979316b42d584cf21e2165c1a7803d03ae0c4402a800f17923cda55dc56b00b2439426790710b5a174455d90331ee61e5462483a7066622f2819c8d10666244255dd03315763dcc62483a721053126624890e957723f44688bf3157541c68789042817b077432e8e19040a1f1465981dd0cc6197404486d504da11746998d530a8602f42b2858b2056183c838803ca1870ccc64f50719bca16a4086802d045e0a94130502b8f8a16b43108107218502f62b586251e0a02f403a80b106223d740074cb3840a077435e8cb30d96198c7b7908688bf0e242e7426da10a117c67d86eb0de23794014800904da00e43a94fcd97623a5e47e8e9712cd3c867c9835e9d2f244479188e89bbb0d2c01e81d71a8a0aac04a8fcc9aa734cc2f490f10b5934ce26785e50b5532ce49f8f7312060e9c4784bdb8b5a16c42f78aea97330dcc547c36d0236036a4c4c04108da11ac4c44a1784aa1d723d2d05b1245090e1b9836f04de08aa102c089040a17c40ee8243165a00dc331865d1aa616b427580e101d638ac016800f0dce062c3d2900c893f236c7908902848717c401c8e96840b0774331865d0112127c22e82050bce16b4121899121f21ea601e80e5094b42fc01642438bce16ac121904301a2435c84e87870f7e285a15ecbf3118a0e4c47542438bce1eec84e82138e5e1eda102c1dd093e116c22e86630cba02241028991048643ec3c28aa90daa0af4109803d0e8e42fc85482ab0dda00b42b58b9901ca1292109c08903ba1974331849f08b6081412190fb0f0e2aa43c286d5057a264404f82130b5a1ea48744213a08603c42b581070426165a15ec9910f9243e401e8747217e42a437687b718b615ac15e85a9094b165c547907100ad090e24f8205132241540ee86630cba1cbc79b86ed21f6090c2d6879f0ee63fac15a82af047d090e3978f3719422dec5e5420583ba127c22d845d0cc602247f680d1208615ac252906f0f0a1e1c36a8597142e0d5c10285ab0f3e2dbc01682b1081d081636a866301122bac01d8205005a03c41588ddc840b198c32e8107048608142064a1785e641f450b902a84270d5c06282130819285e781907519662fcc37b8bda894b077424f845b0d9200847f690430ad6198c32e8089094a17bc2cb90550f061e1c3cf87a91f1a1dcc6998d15142d34ce5e582a90079285e08382f312e30d6406244a588b61b2401086bb1fda410c2b586630cba16ac86b8aeb213a1e1c01d87bd1f1a07ac2cb824302ce031418d84a191e2236c48183a11bc1127e4b885e703ba198c32e85ab0b5a421482184a1094a127c36590d50c3a1efc08381631d9e032c3c1878705e60d624b8c1dd0cba022450b89911a6642b422c90fb0f0e2aa4870879f0f5216a479b86ed001e00f485f8277005a25c46eb8057177a056c209510980ee0bca870c65d132242b422c85ad21c21e74883cf3719422dec01650fba0de07724b8c97121f6441c2e19096a20f254447989071e42237a87dc92f11b2240479088eea1db24d42e18922a1c326440448f3f0f6d2aa655485aaa15b421483dcde5007934ce32e86c70e5e3cdc67d4a178112077450b8d3312d61a6483d86630cba1e0c3c390ad0942129436589752112438457585ef0b5a410c17988f120420e2c461424395d600ec01380e50486062c83150e18f0e16ac2d890e50ba21e7c7c682f321c204ec3c68602a1c31044063835ca15b421436a85ab0b6217bc3cf803d05563b36207841306ae2c7a699d07b0f924274331865d0f061e1c69984a1094a1b2c766509d95d634942f787b69d9b16c487280d11f1a0bcc1ac80cb0dad34ce842845f0b221b542d585b121ca00a469980d11d9e0bcc84e86d6942f0774331865d0d8e1b24842845f0b2200842d585b121ca00a427685ef01a200f4767873d0f061e1c3cf8773055e059c17980c70daf41f44788ecd142e408436b50619f5e066a659c90f0742239a36bc6d711b12eae01e8bc7001d2c464788b11127d2936028800e8daf0e8448046cf8592236a24ac35f05dd11962e1894c84db03c47b285170b5d077623281dd0bd2433c2d684a1093e09b20eec1dd1756119424a8089196617442f286d70d9e1b4401e84a1215a1e04325800f149a115c2b590e500f21b94374802d054a0a2c0eb9060949b174452685b121c24182856c03d1bca293401e856b21f642a66f284c91e6e1bb411790ea9bcb1bac14186f08daf2eac2328cb30bca07748768de50dae128422b803d1d8f190c3a18f370dda08bc875856a996716ac6598a4c8f470c8419c8884892b179c86785ab0b5a128424f8a4d0c3a049465944659756077404487a31bca1b3c76385d1092a119422b9107007200dc09a812b02621d4c884800f215242b43c08e3920c142b63e185d10dda) (q (ReplayFast.packedGroup 6 0x45748ad9161a27e37d28afc5d11cc5456e841915b22bb42dc566515b9d264566044866aa2af2ccc11851558c42129c30f515386a63e128a8cd410079420e841915101da287c3c583db06f5454631e8d41229f369c01e4d418e6635026d3c4cf1b4d451e6518380a107420c49f4f5987923d62841d083228d45361ec803ca2970e643c751498ace15bc040859690531fb441482a0a28f16ac25a893f127224ec318871b13961b8c1cf822306f1451613f8310a287132c0075141899600f289fc0ef06f544ee498913b12a544f638d893aa21743b4885513b91a235bc488513986f60dfc1408240a26f34040165135873e4072899cdf50f0544c60d5800ea25f23445298910a25b00f407685b2a2571cf43db5127a24e1eda5dccbb918b125c601089709a0f341c01651298f0e449e3859125915624e449d88db038a27aa891c9270a4a244a890c8a9038a236288fc8cd14a6243288ec72f1305446e3188678a23307448795117870a23f2889c8f313ce241a885d0a51205424e46f85c311b14156849894e9ebf0de413b840e9eb30abc20940b9915624e456f88da811302e421580890b552ece15b834b08192bbe45889191876225253fcf590c391b5e19588d8811302e4216842b17920224804420b8f0a3d7a044ca7f0bce17bc82a80b9085632b401e800d085a2f24885800b0b622ecc0138245020e4394044903f0dae082c2268d8684171cf40689113055a0a2c10182090416075c17a8f8d15dd444e74286d2a17742ec47a46d78e7a10b40068663089e115435d86c90dae1ecc3b4828b1d5207a236bc0210b2203443c382f31f1a0d6406686d6994f1e24653510f9186065c454510b817210ac2d880e7085a2f2453f8cad0bde00f486d8453005a402411686630552098253fc0b9085610b45e4910b20e6174453f510b817210ac2168bc9222e1aec86d507b83ae0a2a4bcc9791e830c9c19588a4979332b45e4907a95af16a456b40b99e8202e40448b27221d43c6885905ea19b22cc38d88b49e833d0486d503f8e7a1ef48664f418172444c8788089207e3d0479891178ba209b449f4f318b5616b42758f30a22b23941d6890ca07f02e432e91130cc602245ed80ed222a16ac2f78b33207d44565ed80e709d642a2889c0b907e230cc82650f1817202248788b7f1b8a443c11e9111807a03b41c0510f81720224886d041209a442e2d4837aa1e343c486d50fb92ae233445a88e5032e321261bc647186e40fa118c231031543c635d900894ff24ec53f893ca1c3080c14550dd993e243a793cf2711cd43563e08b869eaf3d5c49750d1a03a240c1d688daa15b08c401650ab847a0e02597cb2f05e542a67a0802ca127170c496508f9b8a00f2841c5d104d940fe81f803ca0e31cbc7ff505f8dd637943a9505383c60c4a819ca4d1b2d409644f8a93117540068728fed15d63ed601c90429ed30c8c45d4575922a15d44914f578b862542704c15506b9312639e8f6895fb0af43c74ad1812e00f2536c78f15fa1bdc102c8fb13ce243a0eec22315a102f65108c490f2902e610281dd0d3202f405c86bb0d9229b449f893b1c1224e44e58c01876e236a536c20503ba02e435d86c9017a198c5368fb5180224fc49d8f570d013ed634c86c70d761b242cc86631f6a24fc2fc893b211e434438d8a7514e21e5413884ff20013ed62fc85511ede24fc79e8fb4870f0e1c4474fb592763ed453a8a710e36272c1388ff308da1e54800c12310d13fce47683a711fd3ed647b88b312163d7444b833d070a279c1fe8e3b0df605142e74f3d8b16385a5dac0ff080129b610281dd01721aec36380bd210a24fc536826d8f2a3d5c49d40b984da02f410281dd01723cf4331908720be0bca0a9cbb502a623e279ec6bf1e7932ce4c688da8173081413680bd03ba198c32e8cb3204a1afc8009033069641c482f856b20a61f0c2cb80b7012a02e47f98fb5001d414e2c590531fd941c60ee8089040a02f481286bf206624fc34c8dc9177f06f45df5033927e42dc3405001a10a24fc85b9000a04b07743318205017a4092815c055001d409643e8f6f2125316662c88fc9f9b23cc2e188ee9ebb23dc1d3890a84db02f41364f3d927e377685b8cfb91b62634478487d927a41cc49d870f0d0109b601c8aeb1959054e53f88fa817b054c0ee865d040a02f435d900e82a7077432e81531792081405e866304da21f479e86ed1e6e33ec6ee4ec78c26104a43ecbc91e7a21f267dcca121ba2f2a43ecbc91e6e1bb401e800f215209dc117856b20ba2f2c07285ac84db077432e81531792117410280bd0d92198c136905510fa30067b7901490fb09b43e3887d1fd61bb243ec70b127e1a064818abd11e109b62f485ad1c5604943af87610c41054e0ee80bd0d8e19748428cfb0dd61bc43988cad1ec902f610281dd0cc6197405e826d0d7a1afc5bf8f5d08ba150c0a9887d0f063b1c34085f51e6e30042d64ec796fe150c0a987830d023cdc60085ad007a3b1c15390a90c1e04340164df3955e22ea600cca1005a0a9c01e4aa19542003a43ec1dd0cba198c10280bd04da1afc5bf80890d7a3d7422e854302a630043e190ab006e38ac43e4c018bd216b48558e2a82a73d346f98153180137ce5f48ca911e622f447e88d311d63f341c983ad1be53d768428cad21590afe4818abd057e) (ReplayFast.packedGroup 6 0x120c34c843ca303003c8bfc05305e510f63cc839f0e0a1c1c21e91711e6645f6479917997f2160e2e68582a2cb45bc02f80550da6120c3ab869905a6459449387070e0a284c3cc83b1130a1fb442d9172a2df017c34c916f0bd217948bc87950f321c2c1cf8903007a1f041578edf082545e649191658e0e45928b7c05522b61b4c02f916f0a7e02a43ca870b03e2240a8b7c69914420b4c29f80a922de23bc38287070f2a284c3cc870b073e0ec44c2899f01ea00b4622837b046a03bc72f516f8e0e1a648b2c2d314261e648aac7051b51314e0a485851cdd017e02f893884d3314c3cb826904e207d27a2c53f01521f040f8870b0ec61cc43998797007a0e7c0ac841281530224721405f915602a48b580550da6248c38386990906017c49a483b8c9220ea02fc2d30c5217642ed805f22f21fc26e4c5d90bb626144cf841b8b920e5c3c740a980aa1b4c8b5915b0112106c16a80a885a7070c3938e64815314fc72189230e0a1a6473885f90ba216646e4879713e61c2c4348d9d03e23d142e881f102421c1c2cc91650152240a0f8c53f0f823404016815f22a902a638386990c52120c72c83ff07fa267c3f08385109e45bc613877f05a6011401f800308de19e40f880a90f1a15742b988f1111e45ec016815d14fd45ee11a8c451cbf266c0074d93872e397c3c7441b8d32106c2cc85f91b9227cc24188c5087b18a43828707032e395c32d899f0fc21f9421e884f22de309c6c987d29b9318a473887930246372433a441b8d3239c429f86290ba2120c461910f066e215c382865b11de106c3858793193e24043e08d011ac9390e26484ee852b0a547214e578736395a8bcc85122dd45de012899f10be26142948d9d0c0d45d62c48566a2e7267c29485c9028e1812741c25d1d0545c62bb85c3161e325479a878e9b5339646d4405f8bb6017a8b2c9ad038a0b2c8b2516f800a07042378678a2cb0c040909164a2db051c304516b80aa24da8b4c7c1146b058451a5167824a041c0b148478ade1634651441b8f2a19d43cb8c990836211c222516580be21a260dc7251835458e1e38378a2b724ec02a90bc9f773eec44685871225450e7d98314a2070d0444c50878a7a00b2819c8ed0af623ba80dc33d067e2202807c07b0add37764778abd1201372627f886892fb239c4508c0711a91d4e1cf837a80ab015449f43658b9a172c3f041dd8b1a25f205ec1b11ef9015602a80bd0ea60d940ee474d812a003a185c66b05e21e0431f864120650776804863d0112456c33581b303563c6c264830b005902f602a875306ca022434c81dd09061b2c05e874d1b92440c3c98ddd11ce1c444714ddd8e160b2431e915b0cd61bb437581b30356088c2648375001e00b4068807700ae0bbc045831b17fd37264c687970f2a228447388e307721c0c66888e311ce18f4380915b0cd606cc0d58f1b001e132401f802d01ea1f9468c87d3139f18cc33a40bd91ee23ec45188d322be1c44758877b01791d3685b900f11ee228c47c901b11a5077602a875306ca022436a81b1187a377202ac75306ca01543659064817b23dc45188d30e223ac40e28e4f1aba1e54319867b09fe273a02ac75306ca0154478863d017a1e5c0ee82c30b8902f6044875306ca015436a874d11e218f41cf8dc90f2a02f42e2834b18020ce48ad866b034a080c0078311012a223a6e4c63d0ba2390433585ab0b5a06940d784c91b92003a600c9b313911d361b280550c7a1d4c83e874d180207726e4c0e5005907763cb85c5071607723a6c75311e101563a983650e9a421c6ee9075216e1e5c1cf83a7118a398c48182c30716174404485ab0b5a03441b982231b9219ac6fa80551c5d37260d28203041a3724145812d00aa450c01e500fa16e26347814c3f91860c8446c4365927e022461f83650c7a19ac3a9900f0c7a06cc0d58f1b099200b4268830b9942003c3c1807700ae0c2c1774f6d810615ba212c7d910be10920eec1dd06d930fe3a983650d9223c4455863d187e1c2c37682231eda231465cc38b05860db261fcf6d0f2d12ee19b83411105122e0e18cb8884b122c24684dd0a550d961b2893e828b05144d043658ea61b244558699127223c449d85990e3618c453a89cb1fee1e5427f83650f1e139c37e83bb0fb22fe443685c90bc10d9627f86310e360d941b389cd0dc630fc21284bb103e326a8afc8a30656234a878cd5f0fc1408e48985c3122d26a64d489b0959b02243359023035606cc3638753227203bc073898f005a003c2628acca047022433586c90ea620bc8af90f120460de28afc6c9105e1d4c0d48e33131e457681e8378931f450c4c7515995ea00f2775c5ef1dd5453639d8772a1e30dfc1bc80e707be0f3481e802d05721cec2988772a1070f2c1e4803ca033412c01e4d9f87b64532566c47f08691d4e0449083159a18f43a9915b001e367c4d847538c7a381c11e91590992133c37681a9005a1d4c073903b2155367e6cf90f120764062878cd9f21e1456e26884350dd6145482f51599c0e08f40c584cf0dda0a1c3a94acda10641cc841915b2106457c8ac80890cd6420c85b8acd035644fc0d98f1f9e3e16b28acd08322b2456e85b8df5159a44fa8acd083216e457c566915b22ba45640d2913f06f63c7e073802d1e3e003a8aed15b011206bc335515ba106))))) (q (q (q (ReplayFast.packedGroup 6 0x21d4394850109ee2b524abc9370d9a1d5c34c8ffd0aea39c4509895712461e6450987050c52110453e825722aa32648b888c69ffb02a48b74fcb87260ccc771ca530762173c01a80ff1f95381e3e0903506f2104c29b823b1dc5326672b81930fc2309c3bf82db0abd309664c820300aa017c3668c251c0e246c49588f70af61c1c3ca8799073e09d47ae83bb1e8a11944a68df90f1d309616a86cd123224a447a879914420e7c8698f45129630948b84e0799320b5410186991426381c3828e710f323ff449388ef20431c1c8b24ffd8f321c14383915522e245f2703cc990406017c0548e07005a03d450987950f321c9c1cf8f450e0a1c1c5fc8ffc9c0f092450987950f321c9c1cf8e071ffa2884480870522f13ff6477915511d5381e1598e069e8b0adc70340a98a7a02a2703c3511b6b1f042074c9980aa24dc49c820300be326449186990c52284c16a8a7d031a1c140448e710f321c1c1cf91551e6645c46da8e87120d326602f82030d9a1d5c34c80891ce2284c3cc839f1e6636d42ba8957a046381c48b420380aa017c36681ef0d32166410186831e8a25547fe891912ae29c453a89cb04e213fc64c846b02461fc43ff881f103629840ba81cd076e1bf41144f45a062080e1018f450ba2154c2d685ab099200b40708fab81ca2c4e00782a78c96369c1534553801a19247d543e9801e0a9e01e87331e6d083e3e089da8407015449b85d10406022402f85ad2312014c2b7420991e61f3446342039e8a1744101805500be1b3472082b3004e00ac104820f001e16b42d580d11d9e03ac2678b61199a15048338d4511e2408461f88d90e0a2c4a107c2b321e50826720805f056606b48c385ad01d63334117826084073d1402f82090566009c2e886cd0d3216648bd918b0b5a34cc76780eb007a2d8411786ed0c4e1e041018d4520fa1dfc47885f904920a9c0c6865b09ca154c4618c3f08bd080e1308203041e0a2c18b83e8a31717448c4ce410566461e879800ea2f739041598afd21e6003c2d68d3301d600f45b0822f054e1bb40c6862711e21f344608a7d118543ce0d0823304c108262e88209035a45ac1538ccc8413174472086990412003c3258233188a43cc38581bd0f2e39947ae4209835a0acc2d68d3300a603ac01e8b61045e0bc4845820907d20a2a8bac35702c2105a8b9c8f713ce242a8b5c7c102b2276a84fd09f11dd456e1cf8380a05b19242688da71a8244b277dcefb00593d162e8805f1aca0acc11a899b04c238cc0d0800e9b6b14f47214247856608d41234da981da0dea60dcc9f182f0ebc6d44a7b804a267c42f89850a5229ea517c1e70621017e02f916a85a73db4041902c80bf28bc02a86d322b6017c53f8c1b05a6305c6548f4511ed305e04481dd0f2a1c2c3cc839f1e6644047ae83451b6a2f5c5e6902685a71a6402a87570da6456c02f8a7f145e022460d82d3115e305c65488a31e8b1e641cf9186982f120c0ee88810b0a2c3c3828e71142645dc1248f6d00590b4e34c80550eae1b4c8ad805f14fe28bc0448c1b22e632a43ab8a7f1e8a0fcc2418799073e45ec8c38ed5117a0cdc16987050e0e45d45ac80a10fd2305c3f2518794fe3cca8bdcf3311e545ce34c80891e8a120c0ee869905a61e641cf8f3314261c14383917322eb1c1c3828a132312221c2c28b0f22ed45ce1cf8f3311e62abc5fc88df01ea0d147b7802d15ba09740d38e5e9e8b120c8b988af114a3d1444081dd17d21e5444f87250e4e327c38283b10e0e2d644d05173890645d45f487950e4a1c9c8b98907117e065c5ac87050e0e45dc3f487e50b0a305e41687df002e305a8b9c799076226143f6885b0e0a1c1c4cf9173072e231c3c7819702060ba28bac48303ba284c3cc839f1e661c143839175120e45944755175944223cc4438f45953a16143ca85c90b8e1c94393870722ed306e044805522ea1b4a517c0550da6456c02f8a7f145e24e253fc4c90a76115c2774a2f9156022431480550da6456c02f85d1145e1a642cc82d314fe0fcc7a28c1b0f2619d454987070e0a13fc091803510820f048b2886898371e5c8bd8ca9117a23cc3838b590bb6306a8bdc7970e1645ea7a2cf450e16461c3cb4a7f8d320b4c04480550da6456c02f85d1145e120c3ab8a7f120e1c1c38285d90bb626143f6899f10b62d642e48529117e1e3c0ee80fd111216143044a7f81120154369915b00be17445178a7f23161e4c340518b867a1e5c385917b1952327c45e517b8ba2409e2d68e41201e15bc715902694ff456c8c3915b0ba21e5c3858a7e9e8b174453fc9b122f63592517c5890b5a37ec53f8d331c821d7c3e08107024a02240b18f370ad210f603a800e80bf456c02a86d300be10f44aa8a2f099214ec04484ee945f24ac24187572316242c517894d08ca15dc58787950f323134382870704ea45da517c7c10a7e3d142f485e5145d462e51088f722df461c3cc4e078c0618046ce87ed10b61384294443d80aa24dc455916f00be456c21e8e06a3131c143838c231fff284c5fc87989c0f249c3ca870b0e4a1c143838799073e45944779189005200ac2648fff1c0e19248865189924e1e5439287050e0e1e648b288ef230f0e7c799516598462fe221ed16522de017c02a915b0da61e543928089087a4616264853b09dd460e1c78bf8887b) (ReplayFast.packedGroup 6 0x1d9c5bd86d3135217bc2f887a7054e2b5c721803d001e2f2401680790add2f263b48bc9045e43824d4c76b0ece02a404480550e5e39042d68e4313512dee02a81f10f7602a404486cd16f617bc2f882a703722b5c01e8a7f001e2f240168c7f81ca01e42b4810d0b1a05a25e4c22f1efd2dee0548a7f0ed6022402a872f1c8216b44d4ce2b0413410c2b740a980aa1cbc10486cd0ed602a43de82b70ee62b8c4d489ed93da17bc2a04ae3805200ac5a449ed8e5e1ec43db87811e32369c63f49a98e5e1ef42f389ed1dce1eda054c76b20ce015439789a90bce02a48104ad78c9213445e449a980aa2b5c3b5c0550e5e1dac4d487b30f6e1e042f785f122a126a61ef83e11e2e1e048a7476b8ed60de411d89ab164e40b4886476b87c21e843d382a7205a003c3c180ef15c638ca104c1f100aa1b4c3b58aa90e5e1ef47228b7b13521ef43978e45054e1e043768f13047e1edc81f85d10bce146c4b590ed0c0208225bdc72f0f7a3914680853522aa1e045bd4aa99e6601523b5c1f10ed601543978aa9195e1ec42f39066995f01543b58ad78f76419a554cbe90f0e12823b5c1f10ed60154397905d01ce32bc55485ef15ae015455485f10bde1e9c1c0823b007932be3c08da71a8232ba56bd03d0f652aa602a8d9b207a133c2d9476b80aa1cbc62281b915ae0ddc77587b10f6617c480c43778e5e00ac3c08aa91b4e1bb485f84d106ee1dac01e4ad780aa1cbc62281b900563dfc1178ad713563abc6cd4ad78e5e1e043cf8da71c8216b4715803c87d31e0456b8d9a83e307c404483e91eda022402a8e5f0056132482e90169cbf00b439781ad188a397c1798efb80f62ea40074e5f8f021bac17984d121b10fa60f886d314fe0fa4169c2d300590fa602a81f10da602243978e5f14fe1cbc2b78991201e409c87285f109a20fa24d4c7b31dd63ae22a9ceeb1ddd07c60f880550e5e26a43de8e45054e154c36682b70ee63bec01489910a813bee39787bd1c8a3ccc5a4900502ca276a5a4d071169200b2722c3d70ed717c43db455380aa26a43b58f33004e154c0db9109001d1dae4d480890da6461402a87bd0e5e44dc3b5853521e64594016872f0f021bb485f825d1df639128b2c7bd1f0e455675c87b2a1e70d4c20b840f02aa3ae2799c3cd1cf23ccc3c084c9155126a60f889a920cf43b484b502397aa1282802c72f188a06b48118da70dd642fc802502386aa192410a82f0a00b13440078efba2fe32be01e85f10b590dde3d6878706ed26a602a872f204600a401380e71e663bec6b483e1200a08f44d48caea047015482e824720454176044872f20e200b43c084c91c8640143b387b2a047022402a872f0da646140168e5f988a397a78bceeb196d2d263c084c91e2d183e46a88eb1692229210ac073001d07c602a872f0bce1eec05487b70f621e046d3903b0dda408c1e681f11bb61b4c17682150c1d408e3dd872f0bce40863d887870f021edc78c903b0dda13441bbc5ad1c560ddc1f34ff380fe3a02662c7150eb233144c24e5f846a3fcc72f5017a1ca15ba7ffc8c70b0a220a7fec8bd0672221a7f9c2351c653f2e13f818503d93f0e2c685669ebb1304262848082e31f940b8881503350b6e16d865a9dc71bfc4a8404f80ba013a0e8c1d11f8537ce11e818a9b6b326449b4cd78666220a085c10b05dd017e44389e71111015602a893700be326264dc6ff125d326637f893c984b152c0354c1f8b1a385a0e0c1c119a22834280846e94d7309c53587ca95ab0b1c3e9405f80be24fa53ec2770ee5255e140837a91170abc3998ede8c1f0adc0548f45041e45ac500815f0e5200b2255c60f02c212aa3ffc3c90825155e2ab877e8f9b0024043472986a206b410b426d8c42080e092803c80bf080c02f826c89ef03fc14f405f80aa24dc3ff84f70db2080c02f86cd0e5224e4044914914261e6438287cd204223c23e6c8f30f9a231a394c7ff04061e6427b805f11160e7c88087291eb9222e05485f90f320e7c3ca870b0aa21b640f787570b32284c044888b12ae1ca453e87cd11e129f66f988bc92af1c1450987950f3209d44ab87cd0e0e3f2c4754957983e22f2445c5670ade020c0169027056641723ffc88b12ae1ffc27b820300be1b340f78799073e25cc0448ad512721e543cc82750aa21d5c2cc8a130e0a23143838a7c95ab1b3415b85670b2e0d5c20680bf0add29f653e8cd70fda0ec44814a7d9f96241a4abc4f700be1b344ab488b84063ff23ffc20300be1b343ff888b118223b448d86d914261f32445c6cd11da246c3838a130f320e7c7f98f45122e25cc61191650b8e32523ffc05f0d9a246c27b82030eae1ffc460888b122e1c143838b59122e284c3ca872712e645da445c6cd123602a438280890e0e17e4460855103de1d5c2cc8a130f2a1e643858727073e159c2c5888b067229f447f82b70f82104c30c901694fb0e4c77147ff8d9a091c3ff80a912af02248a447ff805a02247b6472986960adc6da44f78db2080c02a805f0d9a1d5c61284f712ae24dc36c84f70db21ca45098a7d11de230c3e6c2c307161c143e687070f32326c5fc87ff020603ec1738193048529f63148a130af6110453e87050f321c1c64c917911791ca6476891311821c143838e571ffd13de48d89551256232c3838e570f2a1e6413a87050fc2)) (q (ReplayFast.packedGroup 6 0xc2e32e830a958f1ae45634f5f8a8e3e0253cc78914f12f4e2a890ec908f2f4c2b347a9908e1ea2034c79100d112ae30984aa861718ec1854edf87923d7a30ac6151dbd414e34d8e708b370b542cd41c78c6a071a445c61511153fde3188ff685a717b4169472985621ca2822c78920a53c46161904494f3191c53c4efd8c763bf2739c7871ce53c1e3c28f06978b192c5e24bb986c62ee21f4c7bd07d125b616a896c92ff1e244bf4ddf80763c42688c63b1a2110ae2158dde9d6b0d5c75a41c78e2a071c33b51518e26261238fc71f039627aa8a7c043048544268848666a27b1ddc5c08540a26344c435486a1116d44c648f86a3114d44a674f81b10442087415581eca21b06ac3335109a10a43fe6f28ddb0de13b8e086812902d1371e19a8dc699373b8c4a54109993624a2043c0530212021a879c77d21df26dc1774ed1995223da32fc0391da10c2e32f830aa1c3293417750c982fe003a838d0c911dd41a689e893ea0bb24b438d8930a083255437c895c9bc7378c722502d835e0982813c1b12115408649c870d12793df601c906898df1e1c1f187b8904b31bc08c426587f60ff4132811110493c5e481833311893b0e0d68f7c9bef27344854de3807200dc3a84239815208e48044d338f7e28e2169c7bf1bed08e602a8d330e8e08e46f1863d05a62e2c0448f170f0e00f42a9866b03662f9c8104d339bc634cc04490269a6701546f18b8b0c7a2b8e37584c909a228f688385ac908f1d145c245539e1e16aa169c2391bc602242a98e411a6616ac2d684c91e1e00b4072863d007a003c0d28f6521fd08e611c80a9201108e61698de31d861b2c11c80550e8e1d1431e808901523c5c3c3879d0f5600f43358ddb1f2e266c37884c9108e06ac0d9800f005a03ac03b8057012628f424a484797ce211c5714f17943e378a423cfcd18023c5a169c0551bc6022431e82390e8e3b0c3358ddb0de2132442381b305a5211e63c88470b592b8e5718afca04323c460088c49d87378c11c808900aa1d143a380a90daa11fc41d863d007a19ac0d2800f1d5f03ac2d64553835e30f211cc0a9201201546f180a91f1e154c365899101123b0c31e86eb0dda3abc33584c909a208bc11c8037105e441c016800f00ee0bbc02b835301393b0e0548de300aa022476145538aa601540548de30daa40848768a6d21da0224816878120821ec420387b8a083197c49d904105da1bdc87750419eae1bdc82a502d8cd606c484050219bc602248109027806e3abe31e8eaea043022402a902108fe20ec31e85ab0b5a13248834ec38f923b0c3db50218c7a2e122a9c055015202242a987c91e273bac3db45538aa6378c02a80891e263b9c3dc878103e2022463c85ad0b5615bc2c680e101d6328c7eb802d098a44c43354fd7836619aa789c0551bc602a47c780891e261ee43c0914911b623141908c0111e13e3e3c38f8f0f713f263c387b505123f227e3c95f0dfe25527b4c95911ea242479188e09e3304a409980cc9c0b26ec3c78ed30dfe0e144874de3815236d26d3c6ff126d2b36158840c8aa7022401c81f087d31cf41ea87b6815302a402a85531b4e17bc2f883e91bc638145664eb987be0dea1f4c3e9007938ce2b3856f00fe165a702c0550f0245626f1c0550f4e45845664da780aa02a42a98da7159a18fc32090409b4f18f43978e05205a1bb4307823d007a366e1f0910c8c1f18f46d3455380aa154c2f380a90d8e17c42f785d10d9202246cd860f11e2419c719803d04c625cc49a90ed122a236c802878f076a3f5a307c5e70be217bc3078eb90ade159c2cb80c3017e1042307c5e70bde45246f187871dde183a6cdc0550aa6179c3de90670152015404486c90d8e154c3de85e71b3645246f1cbe915fa41f43c68cbf1bc5366e02a85530bce02a436380890f4e1e7c307c56f0ace165c7e380c30629154e05486c900aa1a642a98d9b0c1e1edc397912884db09b42d64e098b8624aa571c03d08263824207460f80aa1eec3de906700aa154c6cd80550f0e02a436480890d8e1eec3c0866b22922f9c83e818d0f7a183c2b7805905ca22f445d83a1117d183e02a8787015202243c0866b031a1ef4364907d17ce16b42b780d100b22b8c172860f117a3da444f455380aa02a478c839f0d92154c8024ae3921623dc471838515c5154e3c38552a03323bc89089f911b140166f08f7f91563d4e19588da9e671cbc7614f1980aa1eec78987bd20cd3c5e46185c3118d3c4e0448eeb8b5a15bc09790429d8718f481d8eaf8dda397e6ed866a87d308ec39e83df1a820fa43774e4397aa3782719c03d0e7a36426ccc39f0f6d36463c38d909a3b0f340768caf98921eda63fce4503e12f26486839321f52dee3c38d98969300e401d873b07ce1eda571c2c906dd2aa61f187b2815302a486d49ed88fa1be482a49a987060ccc1618cbe8ed7057c310476787be3d4a104c03d03731e1c76140a983722aa402a872f03721ef472280a901122b8c4c881f10bce082401e903f094e159a1bbc38b1a39082602a87bd0e5e1b4c4f682b70ee507c610485ac83731dac02a81f101521d9c4d485f10bce17bc571872f01122dec366803d054e06e456b800f06ee31fc5a443778e5e0ddc82587b296f71b4c2a08773055a00f24d4c0550ece2b8c39790208ecf02a404480550e5e) (q (ReplayFast.packedGroup 6 0x459a51dc2b116e926c615981ad044113ae28d8a828187262c00740c183be402405490491e0e16b42d580c109d61ef451c8f8d01864004575909d147615ac20182b70812165c01080c481873c1c2d69149018604bc0f840c38f7a16b43db873b040615bc2b38ca301861042275c0c103be402405490491e0e16ac4d89001199e349457585050ad6165c2758bf321ae3df47548661206d2fce3c091771352263e15c877089d703044d88f070b56333c575850509d6349480481df015216b40688c4921ae0e7c7be8fdb131e03943b8802d051a0acc5f48afd195e22f445f8bf307f532be814878d07f623aa624c7810f0e23144b788f1179331a44e449b1a01203040ef80a91e0e16b406891491d0a26c41cf90c1118926c6804914903be02a40608e851e0e16b40f8856f0ace016465180c31c3e2f2483e89b121712f2634187871f7e1ee40de870b20821a6c33b49b18f1a2f22060c1df201202a478385ad0b5603b44d880c10f7a0f3465749b1999e0fc4798898b8c8242ea060cf071362077c80480a91c5a40248a48f070b5641242d680ed01ce26c40ef80a918922dec854803d098214144c7802d13160acc0d087750f4203020c3c69b0d4a2462060c56f0ace1e0c65181870182086a854cf070b5616b407680e7136200f426090a9131d42ee0d486669e3f3c7c1bc504980763c1c2d58aeb006e07c46bfcf1f1afd3f6e3c389b8978f2f1c01e4f07a012077c05485e721b63a147f6845d0be217bc01e85e70bde150439e876d0ee21e7c154802d01ca44ca742c56f0ace165c03a8e2d9bea199270fc909119223d41618cb78666387a5e4c96f20920b8c8bf4bc78e7a1ef45d0c2af0edd2e7e159877095a7071445549a986aa2c824b8cf231215211e1c588ca8f4f00f411b915c8ed323c446289a91205077e4d3878515a6077a0f1caeb0cc9077e0f181df0f0a16ac6678eeb0f721cd45cd41ff856210340ff82608ad31e143a58f0706b31ec41ea87c883c732dc0f186bb1c590916458832b11c1078e65b85f10bde1cd4122803d0d0e179c7428785178e077c0f1847b0d2209e48e6846109da1dc20f1c021001619148d88b9f0d1e43942d8842903c615a40788f8d22920d642cb810701891a1e3de91b4848b17bc2f8803d01121e142f785f1178e091400785e703be2f2442342458112179c65b864500161b0c39a87850bde17c45e381df229209148da91c10f662e841428697085e43942d8856901e2165c0838970848b191436187350be21e143de87690f4e2fa41228ca70d2e41f40de827f21723f6c3c682fb21f61be485d4245801610bc34385b1051603c40138244996f32dc7168b9a9d0b1e143a581d90d1e470c3484e2d8f0a18ec8e88455238d338e31d8e84996f1e142f785f1178e179c0ef8e850c8a18ec0448847001e2f26716856e83bf077c321873f0ece26ac5c28cb71659262e4628bc9126d077e3c28ad303be433c4c581df1362338c742498b83be46ac322898b209b00f45edc3e11b51077e0ef80890f0a17c42f78bc70bce413400780ef17b646867168566a09b1e148e541df8f0a473c56990cf239e1e142f785f11866077c82c91a10c8a41325e4c6f91791473e8e791ab0f0a16b42d589b101da00f48cf8647131d2b3e0aa8acea39b15bc2b3859700ea4732824d0491535474e35686af114d474631d8664a39f159c2f385970f0a17bc2f881df0ade01d43c291cd801e472e3228782a39311d425451c78bde17c48d951c585e609741bf51c38c8a11ea647cc8f121d47061f1820a9a5f34bc2a251bf9b2a0c628dec5ef0e8a133c5c285b30c9226728ddc22f054a0a2a647c89b11ce254464788faa37320ec807800e97b72f6c2b751b78bde28128dac3d5041546ce23d91a0a363467c21791a09f3b3e7417751af8cca2e6a3a1c7430de52f1e006803d08f61d2c5e341df8c8e00f481e874b03bd46b63a5800f08ea2e7a8d5c3df1e0d2916522803ca353144c28b868ca34f09f413c868ea34b09fc141868e8e1f1c3c49751a3846a1bb253cc5110a1a29e2888d1a114022704347498b88f2262a387c70f1259317e62f895283bf1a3c0ef8185222146863498e110d19467e288850d0d19467634785150d25466e29b85e50eea46662048620a32f088c145519584b60de278fc9b1046e08b478f51939136464637f8894a27f36741fe512da25a03b489f90ab001d44b601b80392259463e04382f2a31b019c173518b855e0f3c207505da0ba24aa18fc31f15294626156918783ae087a4abc95706fd46163bb876d04fa0ae28bfc6f9119927b64f6878ea2fb0ab410f517b80ce02ba898c0251096111a2a2c4b1095e13b42a24ebba262257c45986b7123510b6257842d1d753b161ec8ec4a2f30b343e94df38c7a06ac6f951778366199a8b8c02d01ce44e28b7c2ed05de06cc03e802c9b0319ac04486668d431a846c0429387520a4c1ff516d87c21ed28b5d16d133d459601e8d9b87c2366a8b0d03d1b3635a601e87678ece03bc6b44d9b81da42ac01b85f11b3644b6268912c8ecf1d1c11d87670c921344379431d875a0c7464f5011a02224228acc221043a09e40f651558592237a399c7c1055e1ccc3b74ebf87aa3afa7c0c70d1259380631e903a96fb0ac40d78eb496cf163c29f8b7c8e471c8c5b347a98e06380232ec0eb0f51) (ReplayFast.packedGroup 6 0x3b24115802d041217c42f79009002203ac01e800f045e192c88c44a583ae06e473987c883ff1bac26890e880f317c42f7803d0a4215bc8729009099213442f885ef0e8e07fc3c090e900f2129241dc6cb1ee907fe8048a1f20121d1c36885210ade43941158ec90992134400885670b1a17c42f780eb21d201e45e6802d045e0a943b483d503fe0a2a3fac7a31dea220a372d07d12de231468588f08da3269c80445218be217bc6b490088a3b1e142d590d71a4a41b41f387b1080e0bba271cadd001d13762198010894306bc10c448986ae2e32219cfc319950f8e0d58dfe878b1e043da43838f0e0f8c3d98e0f0f9108ae2178bba8407138c26e860083bf11d421a40eb8da2030e00e84ac818309dc6ed407587aa1d1c3db40118022030403a85ad132239042d584c901861cbc3dd83b30f621e0488340c38456030400880751c8216b40ef820304720e0c2a980eb01850e0e06089911e7e00442d585ad045603044c884c91c8209b631e91068457030403a8991002216ac26485431c8216b411580370aa603ac136800f0466192c5d6879d0dd908ae0088203070501d600880c103be01d439780a9076608ac31e860f15b22d9488e8a3c8767390428e85aa845701d411580110707433c0f8422b818200443978d65078a468c3c0903d0f7108260d98c3c840703040b5c767078a459203ac1df02d608ac03a84a1007a10cc1048ebb0d562dd459083510405082611580c1002205ac0ef823900ea128401e8433021e0e0c48a89731b6a18f410488db127a23c449a852519b2122423687ed076634b48024433802203043c38f8f175a2ea43c1800f0dca03ac2d943c58e8a133c4df91bc845708ac1f9816b03be004411c807501821e444b984a1007a043c2198521123e245c46088ed19b20e2c3fa86ff123216b431e866701a206348148f11190a09bc1e24521821e08e42cc88f116ea24d449e8c230e06336437f870110ca267c40789370c7a14947f1866708da063446285e31392181c19c814a8867077c060801102d608e44af84330f0e1bfc50f89548a3b16b42648e2a89432644060443392be232c47b884711c632140c686ff14362552115c1df002205ac3e480c1045610cc11c8e410b5616b4264812f01c203ac3da802d001e1e1c4c58cbb1ed110ce03a80c113aa08ae0b587c900ea00447c787b71de60f9a101c95f11ee25c4471416b80ea0044060816b079a44b459391bd007905ae03a87c9018205ac3a2916482d703040088ae90f6e1e041f08b85007905063f68cd880eb01d400880c10e8e0f543dc878101821d1c01b803b00222b8a03ac01101821d1c3e487b10f6e1e0481d401180ea077c2f885ef002202a45e340118be217bc01e89150ba2179c4b980750706098c06087670e8e080c0ef88f122922dd436c8437130624d449e8521184614943818cd90c0e1224247899f0fe604ec235846d00221f744c28141022a04444478015059e02041a981ef04560314802816b0e99082621b914884070e0c5ba85f10bde00f406087470bce080c2f885ef0b32082448f8917118223b466c8c2307160b0c40286ff15ae3cdc48c800f0c7a00fc3768223173108262e885e712e60e0c060820304c608244788437126a24f446285211846149438186070912267c2368985022a044481442098bce077c06087470bde11fc2f8883b1e6e08221c1c1df127101d62f785f1007a240c2f380c10be2077c03a83830866080c153800f00f615ac2cb845f11560cf4250878707c60254202443395ae03021c1c383086e03042f785e703be25cc2f885d1040624e401e891512061a9413189350a4223c44628c2314b60ccc12b8c43133e261428e846d09110e0e06085ef0bce01d40ef85f108fe20ec1538209801e46842b740758bce01d48a481df018208241c187810f0e236c219845f0b2e441442180891a59117e040905688673d0425043838bde17c42f387c9007a03043a387b3143e0a0466786ee841317c42f78d69018101d603a85e712e6077c06085ef0be21f24101843308be10dc104838280eb179c03a89898b2e159a22fc91f11fe23b401e8f230372235a03ac0c103be17bc23f883b0be2080c80b84c91e7e15bc03a807f209d10ce4af88f7007a25c40dc88e2880b0d2418a43838d4a25bc83e88db126a240c49e88f1118a35e42928c4307420e0c2448de713120b8a101c7671355030606084330f7e3c1c2d681df080a02a41f4845f15061cec101826d007a1d945f9c3d708252a0e3df85ab1e261edc8cd8aea8ea3162c678445f8f7e3472202c0c11e0e10cc69987bf0b5616b42fc81df0aa216646f187512086117c0f8909d15d6141417784050c41117e47888db1506258c46683210716321412b870108be42025bac69f0d4a247a541c8f121022314190838b190a0e2412b86fb0b9d1d463df85ab079a1edc2888f1f0ea110ce78380c10b56077c5ba823917e64024541853d0a6e2bac26a8f6d086600b48bb90da97e72dd478380c10b5616b45f987bb150614dc5758f130e7a080c30f858b19912fce0608b750bf215442cc8bf30b1631244788963119a3de43818a6d0e02117a624c8f114da2b8437d86fd12060ccc22f4bf38ad640042b34b7592763c1c0608fa50b5a03b42d587bb150614f429b84d522820f7c8954a838f7616b46b886210b16)))) (q (q (ReplayFast.packedGroup 6 0x146e1c28c5689bb18ec77f44a5a012128e1f49066893b03bc6bf43f1929a1a7c4a842a796e6199a088cec91fb103be2f885ef007a03bc3a382a702221e1c6c883b3927a0c1637f8a1f126d0446077876700220ecc15383d512d61d1c13185d1126a23c487688db02220c1449e411185921bfc49b8b0f0c7a1c0c30086030a461bb41da811104460dd21d9c2a70d0e1b42153c01101de1d9c83340ef854e00444b580ef07aa174449a90090e7a0c163de82af01521dd428d8c0b0c0d0a9e0778687201103be00880ef20cd08ae3c38aa881df0044804822b03fe02a449d890321da294c46290bd01de17c42f78df5163245dc3d39170845f25343528916845700444b582630ba224d4481891521da1e3c3018395028637e20c3c18712361ab44aa41ff99c6436a0f8c011124503c6146919680f7448c497405796ea246c359895e8023004402b807b0bce1eec6fd40eb8f0a190c519407b81d62644078807b00ae1cbc1d9803c81e30044078805700f616b40758e410e5e1d9c01b904314fe15ac7d584a481e303ac3b3803703e201ee008805703fe03ac2f785f100f603c401e4169856a1dba078c0570f7a004453f872f055e0f5411787751bae15bc24e856a80f717c42f7807b00790396146840080f703ac078801100ae07fc53f872f183e01ec0dc822f01063db42b5849d15e6125203dc5f101e2004460f816901d6015c0ff8a7f0e5e1e7c5d6822b089a003c03d856b01ca1292115cbad0ece00442b7900f237243948d6822a81e303c44d5422f805a0aa43b741dd84ee1bb2078c5f10022015c07581dd089a0fc40b480f1054e08bc072800f0c961484182422f8022015c07581dd08b610dc53f802d045e42fc13086270c86063449b89390d36196a1f8cf3b16250a9e53f82a9054e00b40078ff302d20392182c6e500b204342d48de481cb039464b41dd8ed203c62f885ef1ad203ae02b801103fe03ac07889bf01d6015c07887bd002213740ee8f6d03fe16ac2d68b1f060a21ac77587351a0e14ec7ae8777095a0adc00e43058022077402b87bd07d20f3407687f71f5a1edc2099141003a1cec3b28e3681e31374075801100ae07fc2d585ad183e275422d8aeb007200ec1f890010ad6128c18280f121ae2a641f390631d52060c17940f1a002004422b80570f0e1254575803b007203c407290630346438a078c02d01e206b415980091c4d0c1680080110b562bac01d87850a3a3cb486b830505dd0fc626e801101d616ac4ea8aeb00ae14d469281ff07e23cc45bd81a7173e3d324eac4dd0022015c0ff900f1c5a436a4dfc5ab0f7a349457589718a6a1db226ec01109ba116c86d486b80ae1ef463f48478f6e1a5e39d904c8cbb0f841bd44dd81d61372252c02d05522f621c1c089126d081e0ec801b043507fe36080a881d7015c2f785f101d600f400881ff08ae3fb4072802d055203bc619873d17b244120ffc0eb201e03ac86d85ef0be200f402b80110d8e1cf4005800901de15bc87284d50cda00ac29d8f8b036903be0778eb881d7015c00890db1bea321a044c69b127102161a7801b231101e6156907a80af015c2f380110b5a162403c80530ad501e680480570bce16ac26480110b5a39044c8858900f2003c0928bad0c3e1e747154079807a00dc3a3800f0c9607fa02bd00900ae021403c8eaf199901e6008807908ae021480480570949021603c808500ae02248048011089a115c5c580eb007a366c0078f0d0472192c11981a705da0bcc0c5900d0aca081c6974089a01200442268b8b006e43da02bc085002201e422b90090bde17c4423807b007a1d1c1c18f3b177a015c2d480e517c600b2042c65d0112402466680891d5e021232ec07900220224804808508ae12963a382090f0219742d640eb8022115c22d90090f0a2cb4321873f13223c04075435980363852075ca01222233bc34b4089a01217bc2f8803d002201e422d8437134e1aac0448ea9094a189c49b865b1182065c4b8408980f2004422d90090bde02142f8803d0ece03ac43b89a70d5617443a3800906b20f5449b845b06b23f1c2cc808910d61e8c4b8c6ff119d21ae21b845b0c52196c12b818d1da6098c2418551118a065c46082ab12e206f443586770cf2139c1c485cf0dfe140453d889a92e3115c22691bb043643ac50d48c18dfe22da1accda7191d03ae0088f3b010b40244238b8b002201e442388c108ae113480489711b36003c2908f0d004e0d6404280ea86b340240088079089a25c400785211b36211c460835881d7115c786823908b61aac7e38c450e1603ac0de89d5137e286e251856a93ab2f547698ad3172d26fe0d0821b043a0ac41ad43598472116c3558457086e16347f98d2f005a006c7e38c450e160d6402c8e8086b341f44df8359119126fe5f3907d0c52409432d82e307163b524b8c01100f2113487c90089183004422b844d08b640243c28b2d0c861cfc4c88f01222233bc5d54847a01201e4008844d0be217bc87b89aa908718a449b45218f0e2eb21acc8f507162a6a104c3590f7101e603c90090022264472085ab0b5a132476482091eda403c01685211f9e3bac0078b2d0c96069c1198239090240340c584ad040e0bb2290c0370ece03c2104c07909b903ae732893680f3148480480110da201e460f8f6d201e15bc87284d10992) (ReplayFast.packedGroup 6 0x16342c7857306ae006c0e88073007a181c2a982ab0bea15a602a85688beb087c7088db50a761dc20e8c1d10bea015401e876780360d5c2f345f5841a16342c785730ad117ce1ab801b136217cc01641d180360d5c0e8820d0b1a163c2b980bf0c0e154c2b4858f07ce163400d80550be604442d545f3803614ec25685458896003a106c09306ae006c51b820d0bea1d9c2a285f5012612240aa801b06ae1b14311803c8a8b17cc70a84af0a8a13b44d8802c8ecf17cc049848900360d5c0658073041a17d40aa81d1001e11d401e8d451c2a456489481ad005a14ec6da4729835a0ac475a45f58126006c1ab80cb00e617cc2fa89a91b6917d61ab801b056e14d410f8eb5096205fc239800e8be71b2c216c6cd1b6907460d181d100790f9e2f980110be908361ab807d0167056c5bb40b18e5200b2049c01b06ae02cc1f38093012a1d9c3b4807d016210b48288a4d035a0834016840d08963ecc2398b888ed3383c049c0930ecf020487a409381660d5c00d80931c3a02c4177405580220152049c3e701660d5c049815516ee01f4099840d041a402a2b4c923085f3fa459f855c885b068c80543e7885a02cc1ab801b07ce00e404b8155225239ec217800d1d7910be059835707ce05545bb807d085a025c00d9129007204b40998a4d0ad245642578e3d085e1fdc1bd90ff17350f9e1ab82ef085a02cc1ab801b00e601f405883e7149a15a42578473007a027c2f8c2ab230d15a6526844b005a0ac42f8442d81660d5c00d86c51fce188c3b3803d08ee15a425884af010201cc526850b089e10b4504809e8ecf1b141ab801b1fce02cc049813302aa003c5bb847500fa12c425784ed159a00b2311c1d90556087a303d0270d9644a2059c0b3047117c62f3821f081a0c340f645e7807600dc155821f140210322b4c35700362ddc25884af02b613b42a9cfe100590f9e04f82658346074c10e423986ae0bba02dc339058e016a0f8c63b0d7a199209cc18d21fe189c32d41138a16145c31140ef857209dc13d8378815326542af4075822a044c17e4011815203bc2f38b8b0152099400880ef0bce04e403a893d0e5e1d9a09cc0a904ca00442b480ef0bce0c148b08239127a1cbc3d887b70f0201242a9903b07cd012643d876e802302a413280ef0bce0c142b491610472166402485f10f0201d430387690f5607c401e85530492004409c869f20fa043c38586d90b32236c29088c506ca2cac1c582e31cae20143f98c6b048504e63ab88e311960c843bb401181de179c2a9815900ea0c14008841308220ac412f825b05e60d4c806899b149a021c09c477791962f247e3476981de179c2cc91610ad2012403a87679c8a00f2303d16111e117c62cc80ef22c2181c2b480491d7e17c2303d16107e616640248569837215a2182c78515c90996054899101de1eec49e80a904ca1e1c18243df8e8e31ba132c0ef0f7602a449e80ef0f7e45842cc80498db2236c48183df064e23c41c283a10e062be45328d9306da0dbc0ba804904c9146e35f8d2c87bf0b2447840a99276181c1ef91b701523e921efc93b0c0e0f7c28d85690ece00f449c88db120618c46f18e450e161da475888aa8ed300f4077815907ae0adc209476787be146c07787850be300f416989028a3717c430383df0a3615a62b4803c8a3723c446d82c9074203bc2f3851a8be324ec1ef86070dee17c45ed803d127a02a607780a90a6e1cec3b6474b8df61bf43f246978f0e0f743da45f197b617c2343c8a5068222222f8d1b700790f7e07785e70c0e1a5c07785e70c0e0f7c3438239200e17c41f4893c8be317c439e87b70dcb09ec3b743df8c0e03bc2f383df0f6e1b4614183788d2f00ec7e48c6e8d0f1e143a587b08c0f03bc3dd90088be323c449e89031e46236a2f7c8f917ee23d22b4c7870be22bc2291c73d04550d9e363854084271bfc49442098c761aec346417d851a0ffa0a1c47d137503be0a189910286084c0778787143d05ae06d816f06e503be0a182130c7a00440b5896b041203bc29185690472248c49a90ed11e200f449c88db07ae0b2463381ff118a24f43c78cd90cca34b43338437115640140c6855b038a0d9c3bc817d184d0d9638183650f5115a684d8b2c8a4700440b59066842700440b5820920ce426c008814302d6419c0778db503ff1ef41094185830a07920b5c16b0287050c07781ff14721ef480441ff83fe050c008820901de148c11c8923126a236c49d893911e240241648c670f7a231485e856911561a9c84c839f224d178e75a817f03d915a615b835113b23a7c0f645238286082407783cd20121ef4423452191b60c84462451d81b60dca252c7850e6a1ef43d841438022419c0a18787041203bc5bd83dd0f6a1a5c3e441438022419c0ff801112d6401c49e80a904121e442cc8923126a43b446d8903127624e419386311b1a1e3c72c83950df61f9401287e1100621b45ed803d09e21cec0a187ed0bc60ea40e58a9d01220c020a1c14314be36c4304425d84ba0902202c0970809128e35986b5114d127621f89a084db23bc2bb88f284130824008849d01de128a104c0ef094a1d1c6378011093a00dc01d8569041208e43c08923126a23c446d893d18ce3c8c46286ff120624dc5b28f37217e38a47209153005a09b404e9078894b127400880ef0949)) (q (ReplayFast.packedGroup 6 0x19143238a4c9b370564310457d836611648a9449d8132003c592427d8b1615ac639843c83bb15f424e414586760512075c73f01d503ce13e81dc81bb1cfc548400f81ba003a038c071001d014e029800e807f00fc007400b801603ca004c00901e5026e004809a813f002404f4d8d911a36144484d898be624121efc03b006e0f9c1ef4caf8f7e06e46574981803626026bfc10717b50a1614288ba94cb24e435188aa87cb06e41f28a648647236c49c88f111560c8c4814d2f8356062a20bc4171a5e10426bcc7ab12a505066a38ceb16a205026bbc7ed06c935c654b85d919d62ff26b5c79509ea1e5a6b4ce9f1acb01dc17744f389e619ea6a2c44f239134ce0b0858f0c3928ce01e8741146534c63be8dd884f31e1c1898279195d34be13d8f969a5b259c00889469a4b020481b4d1d879a1042217c92f128e25442db828f085d33e609b9110994f020469c4c61929a31844a94add95ba33e261dc9bd0d210a1645f83ad11a107ae14281ea893b0a4424e8c3a8e8b1d1479f42818c860a046538e750e852e9e18a8313174e00240f34aff95fe00f2685d07112612a6654c88c49a0f00e401b8754813302640074cf1850e09e43b74cef82c21f0420b4b198d8e2c62291c523195d336e15783d50829333645a86f91161332e20691950576332613b837899770abc7f84caf8f0e28e41698f4e995b05842c7862482ef18d43bf81770cf1325e3218e18991f19048864c7f88a600b204ac095226531be12f82b8956b18ec55a4c6b80fa0d24177407780ee003a523ca4723093166248900298af17ac7ad4c49810e0bba5cfc51707cd1d8624982ec8933104420b827b057506ee0ed86c3162a3e0c0998eb7137a33e43238691012a12647ca801f173e06ec10e449983b61b0c3488f2f007a0ab48c484990ee11d7e1a78fbc815f19842b7406f815a02bc020806e81831db43b7853708560304377412b8ec21d7c312812b0c3531167878cac988704a4093831885330a6472c8a36987b0d2c5054c1187b235da605c03900760fb203dc07b124d04be1bf8379025e0fba18fc2c1063d2ff62ed814082cb042c0b24be38a8e15f46c1855b1ca6019402e8d8897b708f41bf47278e4e0ee43cb4bd991be2abc479476b8f821daa5e6c633182120ee22d883a979311d422684a8978f049c30e4bb98f4a2eae2b98c79070d27a63338665036627a25d1c0830ad52e6644d857f125d2e5e7d886eb1b8a130c01e4b8d924615ec48a407b80f61802345c68b0f052e2e1e58378971316e44994b858c8a191c5bac21505dd2dce44e832d11d12cd6473832d11352c4e36182b7043115161a88bd70a892be649f88f11cba24f2579c72d0c861dc4274c4e90dd52bc66b3893095d314f43b64ae58796104a571c1610b1e1222569c78903b61b0c4314949926216e44a44acf8c42187c29f8594957f190c39b87bd17860c12554c4771781218e3218862953700444994a99911e22ac48a89231b8e24da546c7bf23692a2e12d82ba8d9f1b3c4784a83810600b253fc90b0d4e22924d5c58f003626aa53dc17f03c912160c980011b960b84080848494df1e5413a879893df0d5c4f74a65807a17ac7604a5f8eb6100251ecf81125d28de380899e8407080c2ad44258026109250dc1c513b3284c39284ff0cf527562c48d308c57064c60e877e88d318ac23449c39aba21a24e0c7230f2e1e541de85d90fd926fe6268cab0c0526ee2db914a935714fc36684b093470adc3668b1c93371b0c6e94995805646124c8c07f02ba031a436c539174521ae2b98566908f1af434844ed89da18823d5c5c312611e9e8d387390edd1b7e032855c851f151c6c2855b04b2040427287e10fae00943fe884b10e61b7c3d5806b05b21e9c147877e8f57000c0228e508dbf151c2ad84e5088210e438487a700d60114021877f0dbe3d7a3d3c55b09ca268c11c87ca8f3f000c0218f5f1a0a1dde27d84bc8ed324d42db893280a30bbc0288f9c8ecf445c4884729927e004430346699c1a2352311c37f06f204bc6b546079fd2248a231cc591772118a2fac88f126a2a2c48145f38b7224022f1c03b057115a62808a168aa71e3c26d80f91e691516863802c892706cc016446d82fe2ff2235c46b08da261a234c2c113850a3e69d86370e1108e668f82c515661c22106c49308f505161fd83fd051e05120e8c13507cd044631d8a0912fe0f444e0409388ea113c256407386ae006c049877703a21b143118fe7047200b408882b71fde3ad4106803d02aa031403985f308ea4322106c53b0e6e1dc2088c357022201cc17741118eee08e401681d106ae006c3628fe70a8a336c0e8835700361b147f3800f041a006c0e886c50b1a163c55f811103bf19140ef423983a21b1439441fd87a20c420e8c1d100b208e20e8c3570036074423481fd0c0e36d415b8eb3037a24e4580893683fb08340e884970926126c1ab801b00e602fc3b385530ad2068c0078473007a07f42f1821e83fb07f42fa81ec8ad3178c75a455383623a7c3348a8d001d07464d4820d047202fc03987770ed2074401d858d0b1e15cc0498357003615a42f1821f0aa63ad40bf8a0f0be61f0c537477781260d5c03e815b16691da61ab8b21006e08342c6858f0ae615a42f185530beb0f4456745e3856e36d22a9c3570036178c10f41d1841a) (q (ReplayFast.packedGroup 6 0xb0c27387d70ffa0b8c3f488271b0a3cec61487e513923fcc3bf81730fa618cc49c47478e7a24ea155c73d127600ec1c58ff10e7a06e43df80110e8e3afc3c0878f171208e4008838b05862a8c2158cbf180204220dcc7bf06360cdc19c88ab0ea2315c1ea82ab082a058444c81b90f451d4619087bf00220b5451c87a311ba1d446c28c3e8e7b3fc43df82390dee1cf418d83210672239c44d83d319f91cf600882390dee251c4e4857187161e3c2df8d9884733fc4008838b05861d5c3c784e7120a15c436c86fd21b61cf44e482e307121d2c01288731b7608e41618cdb124a15540308cc084731bf4273823919b615544924dbb9fe224142b886d921b6371c39ec7bb06360cdc45582b70d923a143b7873d007a0f5c6dd4dc78aa21bf41c5878f09ce17e44e483890b9e36663a58cdb89ce0e2c1618e031fe61dfa4b6ccdb18ad24164828dc707161e3c273875705860ccc52d877f05c60e247ad8de902e61f946f586370dc20dcc02187d2920b371c1c5878f09ce3fc43dd8011058624143bf86271bee380c48686ed044625b46cc836c92db0b0c1c58ff10f76371c6fb878f09ce0044482877f1c0624345518d890bd6315c0dc842b12da32fa701c6390dfa3eba6fbc72f0e6a37dc4864dc792060e2c3c784e71fe217e4161833314b60b8c1c482570aaa173c7f987e49087210c49c45238f76148a6b9c7bb0f6e35cc773460b8f663d8c3d8422b8f0e08aa2b8c57121b63fc43dd80110f220e2c16182d50e5e2a8c25a8e031b8e07fc73590030ba217ac81f82af063610ac3058ec905c6159c1ab87291e023c1c3bf859f0c5216e44944e03873e0f5465c8c570446380c3d850038e5e1eec0ff8e6b1116336a2b8cff10f760e2c16a8571031a2b9c80187bb200e0ce40b08898a01b18f48535007866e0c8419c88ab11ca22641e989ee8ae33fc43dd857107ae0f5401e8c571ae73a1429b91988ec710a428c45719fe21eec2b883e90f6e1cec01e8763078a199a3b1c7bb0ec635ca2b8cff10f761e441c582c30bd6315c39e903f055e182c309841506360b8c02c90070cd615c4313900b8e521dfa803c01107160b0c2158aa31275400e31e872f0dda20bc800c6c91c15088636482b7069608827d7cc130dc23eba7f9c59d183a05bc7884ff180220e2c3b4878e9fd314942244aa38dde1bac111878115460db27d7cbf506e518ae1c582c30666296c6f4862a9edb095c7d7842099f3117489e4c21a35233e242bc02f01b50cd64468857066a22a242bc38b05860b8c4e482d510ae30848874c718c863db2329c6c31c1510863298c70883f107c21044db933e136c2728d5b0ac13f8e3ff803c9fc31a9c45c4fdb866e22e27ecc8e9065622e27e7c6bb00a93f2616c8d30935f03b44d74fc78d86015228fc51f0ba6180227cc46f09f213fc2cf4fc38c5e37f27e0c7d70fca202c3e9841d1ab52b463c4904515a20c527cec00d0c963e72774c6fb1dd125164a285b912593efe22c84b29f7b376c01d842a9f733cc43764fab835200b27d2c15915c93e7637686f10a22134a6cfcd9f06f13e0e01d80370bed3e0601d90589efb00ec01b83e723553de61d8813f1f71282e5058d951041317e46f895318be26327bacfb3208a00f27b6c72d0dd93d7603b8b249eb70e6412b8d269e9f0f4c6704dc78f0a1efc8da8dc698630ebc6184f3f951a343e3f68d5f1a1d3cee0368001229d3cc68d28ee10ee138b63208e2c9e5b115433540af85e602bc3c14f1f98ae45b401e4f138b7e1f9238ac71522a13c3e14490a084571ec41158c569e1b247437b891e9e0f232c7e0892a97c716e45f14f019122019c4924ca78b720a3a5b3c355194d099600d82650a7e163c5b384b308523bfe10a874d01953bd633c82730ce93bce1d8913e9dd710f40654ed58f820adc76a4ee98dfa2ac44e58d1914e93b5629f8ee896af16fc5ab4ec9a07e1cf429f86d30edd3a1629b8e849d831eec57a8c570f611d960ac87c10eca2b92632cc6509793af62a38ebb888236da75cc6c303b61a42757c9bd14021a42742c7bd229936b63b78b810ea92e863e089bd1b5a26f45d0803c95670b2c5594b1383462c4a740c58f1bd93336666834111321be444a4e7b8f821044207815f1ce70ad40164e6b98ae1eda4b8c6c112e12db63de8735079a2db2678c4dd19e229ea732ce65025a0022732d02b025a002a52ac7bf14a935ce0ac8bf294c7180430184e114c5284e389875922d63312392ca130e4a35ca1f2c3e50f65397675b8312891f1b1402a419988821ab42bd87790cb6065c0cc8193184e1f6c3f084e709c2158c24780670029053e6ce814e9ca70c841608d5c9ca31c944e84e458d860adc70587710f822da2546c5df1cd519560b087c113dd156632a855885a71efc54682d29c8316e47024e3d882e0bd271bc13301352eb65d690d88d471a8c4d6877b152538b631f90d89c57064c2ab8d1e940b05841a6841485a7315c3c28a0505a600f2281c1db0f120c62135c50304d61fb2018c5470b42167c3cf80d9006212f2714c2b71c4f1ef470fc3d30696103a708c5cd0dbd383672c86fb0fc2305c6ffcd5f0f2d37e63829053134137d638c8de7875e1e5a6f1c5db1b3a180a6ecc6bf022239326ebc8390202158a147c28f1b05374e163806105c9155e3bc877d0aad371e62b87b49b63) (ReplayFast.packedGroup 6 0x226c2cd878f02e60ce46a78b4f1852095c27387d70fca03042e7404780aa27c40f7804702e60e2c3c78b3f0aa227c40f784e7000e095c161889112820ce45a78c290fae1f94060c0c11016205437c816a808f01544f882b707161e3c003818d0b323f1c023864f0cda10dc17381930ea231f422a845d0cce30e400f8641043608847f681ed194209fc83b419393e207bc1c5878f09ce001c12b82c3124e22340c98b59067230a43a587d7102a202c0b5c19d16a205aa023c599071601543c7800721b61b64023847d0cb2064c173c5c3142a224a0c9c38b111a0ce461480c0808f015486d86d90b3227c40f7838b0f1e139c0038257058615440c987a305c60e243eb87e91eda1ff4413877f1e76011c06041938aa2015486d8ad70db227c47e38599056e001c0c6834b0432074c01f888f01830e2c3c784e7000e095c0dc82c306722d3c3eb87e90b9e37ac40588270326090c5a880da80ab01542fc838b0f1e01a4060824987120922060c7c106361e8c06088aa84930b0c003838b0f1e139c7b6877f04ae17e4171855502e6173a034c00704ae0e2c3c784e703720b0c1bb8069066e40a417183891bd609242aa82e682e7001c12b838b0f1e139c0b98f1280ab17e419784f1000e06e41c5878f09ce095c02a860f0aa2109c44885710b7e37ac3f2819702e5109e003825707161e3c27382c306722d3c21385ce8c1f001c12b838b0f1e139c1618d8d0672353c5a78925084f2fe464440559f9e01545bf90da865f14dc3e08007031a2e043b682b50e62145c86d876b065e19b40168459170d0cbe29b87c1170219b415a845d0ed600b2064c0c50192163c01042e78b3a173a060c2b71f66103a003c2c307160b9c57381b90f1e139c08180070c9e0cbc06087d71bd6202c3fe83390efe1b841b683730236010c21380da84930b0c3bf80690dc232e2060c2c307161e3c64e80c1231a170c2a8839f0dfa0924003823915ce0cdc52d88ab0d92093c313889311323634444860f0e66311401e4627873e2f4c3158902849f0cdc45583210e790306161838b05ce093c1b9804301a2327408d839f0dfa0cbc003878f020608e402c8ae7066e296c19083390efe22ac03686270ff2201406d859913a6030439ec8df11aa19543d140c1818222344808b3f0c570adc28ec7c11409030636483630cce19940d28455164a1d3404c8893113222245b087c101810ee604c803c865f0b0c1c582e70f1e040c5738555008e0cbc1278c9d06e6046c2ce80db10121fec1dc432f808e155408184e70fae1ff41dc400785860e2c173878f02062b9c0038555008e0cbc1dcc33900d90cbe1c5878f09ce029c16187f90ffa20143eb8707049e32744ad83730776167406d400787162b9c19c82c30efe436c36c838b05ce1e3c08184e704722b9c0dc80a705aa0cbc4ad8deb066e42cc1278c9d11562b4c1b98955008618d431987d5000e202c3fe88270772109e6c2806c865f0e2c3c7810309ce0b0c3838d1f0fae1fa440587fd104e3cec12185b90c5508e649e81b987160b0c3c786f70e06139c11c85510a3a16fc1978ae705ce1f5c3f487fd104e06e2197c51d0716029c3ab86f70e061e3c27385bf0fd2209c19780d70b3a205c3eb87fd0472154437f82c305aa1dfc21081ef0b3632a47ed895b0d6a31dc1718427083e016479d8a2d158a248228ec2390aa20e2c053878f09ce1c0c16a851d03de0cdc65483890bf2173a28ec51d0dfe0e2c3c787030dee1cf23a8c63d1b0108e611c80a70eae1bfc381838b0dee1e3c28e87511262166c39ec73d01f63c44197816f1aea208a39ec6ff07161e3c27387030dee0b0c3eb87e91eda202c40b88270efe0674197804d0e791d4628e86ff07161e3c27387030dee0b0c72b83650fd220143f98817065e18ac1718337033a000439ec16f151d18ae72b838b0f1e0b0c2aa80610efe036c08d862a8a3b0e2c053878f09ce1c0c37b82c305aa2b9c173831b066e0ce408188ab0fae1fa43f2880b0ffa209c79d855500c21dfc315839f07721ebc58a8da512c10ee61dc83bb02f61472315ccb92052215c0bd42398716029c3ab878f09ce1c0c37b82c31b0a16fc49887d70fd21f943fe88270b3605cc57382e703730ce479d417387161e3c2df84e705863fcc39e40a787160b0c008823903721e3c273874713920b8c1c482570fae1fa44058827014e36240b986f7065e010c31580db1b0a248a315c02f074a09361268cb882e7251c6c2892e814f3fc411c81b90e8e0e2c3c7838909ce272412b802510e61f942fc85510b9e029c48785710c561c22053c38b03721e3c7f8874707120b0c27389c904ae17e42a885cf0fd2209c40b87d70ffa0b8c02c86f70dfe3cec197859d02e61dfc2c380a7084238fc46e432f87160b0c1b78f1104de09320b9c1b91fe21d1c4e4825707161e3c1c482c309ce15442fc85cf0b3a1dfc0b98bf507163fc40dc87471392095c3c783890586139c3eb87fd0fd2209c17185510dee3cec6148751102e108435a86ff133e206402c8633083e2b0c46e8f2305360cbc20083a3014a301246ec909145a23fa3a8c1b90e8e272412b838b0f1e0e2427387e9102e10842138c768e8f0ccc481473d9eda1dfa155c7bf0f0a1cfc30541b99fe21efc11c838b0e7a06e41558c570e8e0c1449e801112660e2c381878f0712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9623b85350961085e63c842d08ae0a9410b8da100590a9663c8db4842f0acc19082c105c60b940c68eb50726240a0b3cac9115505464b5887712e615cc0a88167118a31e44558937032e085c64b89391a26322a10bc937032e1abc6238d130cb507b61c982e91a4e01647a8865a82cf348c6f7415182a221ac4b5415192e6059c366893d0d9624dc152815110ee006c1a7896b0ae6115c226802d03da10f40e981a1042e096c7ce86f483db0d3c0658d3903da1d320b3c2a512d621dc4b9857302ce075a152c87712d615cc6d0421d8ed2294a0ebc01b069e08740eb803c82cf21dc4b9801b069e25ac2b98f19012e140c3af80cb127231e40de81d3126e10f42268daf095d054643b897300360d3c4b5857302a2123c0eb821d02ce00f410fc0971301087600d834f054a00b4756844d043a074c3a68eea843b087412f821e854b115c29684b283af075c10f82a5008d059e4b9848f0ae625ac43b815100360d3c40f803d0be2059a40fc57312e621dc00d8011127e25ac0a8881f02aa23c44818b67074e430c462415180fe28b408381510b5a34d41f34a2d869e2dda135c26b07fd0996366826494331b0439a876c942b2cdc7354a05a06a14dc7d2803c8e2f1c5c4c249fb872e267a30cc03b006e0f9a30bc9eb1275031e0ab8ee5018d11b631d846d0ccd105e30b8619082d27c619489ac93df09ac3f045af8ba216bc5f249c9826e3b624dfc03b0e76263a4d7c63d13d125b60d1908a92930f748df8a06928f00ec01b91b292833b9459245e381020d540d882f48a83461489e85e30a811aa648a86a9127124963b8825f0ccd124e2498f6e920b020c7168fd7005923760d886cb18f9230603f810c9123301c45848738c7e190410a485780760d2c7d98a18832b06541cc8c84904f068c743481f903e36a2411c9b91685207e07681370b59069e0d3834916e920263de83d30f6d200e61187d58dfa1bec3f047af835634223d1c2330059094659e892a83ef07dc0fc82511051154e2d0859f155e154a3a8c9c704ae418239ec31d11891cce146840e8dc32304458462ba3a6305445840c38b1e030a313c3171c6e0c4a307ca831e390f963c3872f07c9136e8808960885f1a9c4af41838306085431f81b684c7136c46d8263150201cc1a980a10906147421786070c1e0e7c1ea83d7007a23c44fc81bd1e5e3782307c0a100221ef43ab8b3f12d61044207813b02aa0abc01e873b0f6e17443018927051e2502303c7bd00220d4c4f083cd1a3a2dbc0aa800b00122dd2217c96b002210bc30786068c3f09dc545460792d6004459f860705aa0fcc49189330aba361408087011e69183e7cf82c9167e25ac3038703071e1c0449180251096183a28ec07306a605842c787bf0a3a126420b84112096315c30f42639502098c46d84db00e60d4c0508483127e43b44b5892321e624d46a18d5d189a1fb43f88985108a200c455860f0a9631740488b9c8c1f156c328841f09ca111a299c05905dd0dd65378b0f137d0da61cf840e84c7236c039816104c60dd401584d70a7214cc3e08d330ba23e0c15d8a8106a60b541f98af906c610341b4839f0f3225222f3c9470b7224ba2cdc8ab0d6a24f21b4c93f12461e3c499893d1e6a393c07c83691a0914ce1ba853919590dd62c781611bda0d4c8b78db484c705842f3858f04c6136c46d85f906ea00f4299861c86eb043c4d788f10b320b2449f8d43076e358a131c8db09b605842fc893f06a6166c131859911e20b241db8d5d1ac504661b6837501f204622f3c3530bca17a401e81610ba2236c49f8aaf11e2166e1e4857186f209dc20645558a8e29da28ec7bf02c225b451a44db9ea601cc455442782c23a021f6d0df001f003c08643898f122e544de8f9a86ef1efc7a74373859645e21b4c5dd0bbe361412c85b90a8e1fc44c28849103e0dcc01183971cae040407c83690ac216942bd841d097a1be42234373900e151c26d436984b2151c2ad855d09ca04044cf883906d2177c2ee898486d316841b487988503302c1f6828905010cde0ed8fa9068e3e9c75b8db105dd037e11e823501d2037c263802c865f172c5f642e7998e0062161c785053b1eec7608af50e763c7a127c2b706ae3aca126c08b15b50926071802c8487162c7c9807f1f4108e60b0834b0b1e1b2c571801b012e179c01e853317c234ca110c6c9149507b615881d321f906e63c38ea2832711342b3417399d20a7209cc56f086e04e20b5c74d164903ee31e917681b7362c30140c186a633ba053c9530aee24c2034c8fd0002234202ac0550b7e16f43f440558f1e0e5c38287e8809b16244fd404793f600b2000c0a7000224fa003c5891bd90006000838b008e1e3c16a8c7b17d227c4034824880030e2c023878f03de00043a3838880030e2c3c784e7000e095c16187d71eda202c0004047808e0fcc1c582c30f1e08e402685c901f60e24034836f11560e7c15b824f0a3a24d2026c38b0f1e139c003825705861f5c405805513e207bc7b680018efe05cc026800102de0db41b983bb01b50136003825707161e3c27387e9104e1f9440a87d710160b0c0ce86f90486013406d802f0236093202ac00707161e3c27382570fc208e402382c30bf21f040b080691eda1dfc45589ef073e32e4814816f0b3a309c2e74047800e06e41c582c3008e) (ReplayFast.packedGroup 6 0x445c483e504fe0f6420486c90645027e04f830f201a1cbc5e2863d0dd6037c4f0430f82a2193c00887910db21d5c1878729167e248c4818ac90ab50c3e50f900d0e5e027c5e2863d0dd6037c26f87a106f5027e04f850b0c7a1cbc375900d0022102435d86c9061e07fc6c8839f1c850c3e31e872f0dd6004480685651bb619ac20486c90d76027c18790228acb18f439786eb0022403420486c716d2027c2cb803b207e10ac5f49096881318f4204409f8c7a1cbc375900d0022027c36384098cce3ef456c409f8c7a1cbc375900d16d2027c3b882771bb6199a04fc63d0e5e1bac5b4850b201a1b2401085e703fe1ef46c8903f1586340466987731bb608fc204866b013e033484285650189179e84b80110ed1168614789228a1718f439786eb201a004428786190856397a1f2c78504121aec347427f8f760f92096c0b521b5034629c84ac816b0f743c380b506322ccc690827f01a2338c0f340d1816a0f743c383191666348413f82410056009c12d80d103020c540de81db068e38e461e866d0f661c2c2f3845b025903461ee87870632034471c82a70c7e208c01e873b16f614243b842378ab6248a096cf0d127a1bdc359861712b903463c381e70e6a08245bd851316c502d61ee837907ba0dec00883dd016a04b41418b7b0c3202d4008902b01a20f74096828318aa2dec2e889330f221834639872915161682096c37b0482009c73240b587ba0de411b812d18ae2dec1ee8b331d22251404b80b50176142c01e494587ba2ccc3c389488bcf00442f38945223d179e0088ae10dee179a570cecb15c104b65b38b7b12761bdc49e8a070e7604b401e4b6787ba2ccc748813501360d341a4821d8022240c10e88c48f731bb406f86ea8f671ecc5b387b8965b370c5b38b2c98ab1e1c6d543d98f76285203cc23b07b201e2623c53f0b1e315c30d4c458e6a08aa620c57f0ab615740328d36987f117c7a64bfd8bb22ff2354cd4b07fe27cc5468c8084bb192478d41818302097228bc6a91155142e28b850b0c391cf639e890296b710ac2b74997915624547e9893c89732d6c01644b7897212dc4cb4c019d063482199c33314a617242e386fd193e267c73683af1801137e31e86ed190e1bac5b48fea8603395417ec7ed05fa2c3c26f87e085fb39bc6e4427384e61fe4022806b020235f2022c04505f909ce3f587ed197a09cc1804bf18aee1574698854b17e1201e1d38df107f2201c4cf824b19251d861a48c6b0ec117ee1d385fb14411ad6716866105e5123e320863b0f0221cc3a68349091d07ee35a81fa98531de469f4c1598aa036c00b83f903f5301e31f8f2c94033db45004c018e4617644c24bed832e09a2391c7230f29280e33b867b0c6611ba437c271144920de53789da8e271bac1bc80df06f51c263898cc4873b0ef4501402384b220dc42d886f073a008c08080fd17da1c225fac2f305de0d440db4bed8ac6110406d4be98ace2cfa5f2c34506251976098865c827f04fc04780aa97bf309c3bf82db858e34dc16d855e97a71a942244a3f8b0e28fa5e3c2f305de06c4790486b8d9621aa50cc53f0f7628620c9c19321cd2bee6c78e1281e30e8407846118ede18443b840f185920e1457d8bdf06da06f40784bb58a7e1b1c3ba4b9d869a2b42110c2b704412e3e1608d42971314fc363876c84931a9c7fb86310e4a2b7c4e58ab10246289206fc23b046a037c01e84c31bbe09221eac7c10a6e00f41f483d5055e3b1a5c3c3d11cf52dfe382899e82cb021c4104127868a3ecc2068165024e00dc8a183110f1205fa42fcceb1aed163642f80da843f03f430441d78c521c946fc40b38b1a02cc0eb8155043d2dbe15b8cee96cf315c3e44839820220e24a1c9430022256a5a7ca5312012cf635e863b142110ce2e8843317c90c361868eb69077190441d4b15834a1afc76e4af98e5a1dc257ac135178d081e00d821b040e075401e8ae7887a031a4edcde3189a28921bacde306e904a615b840f13b6382c09489bc8417082c62b4ae58b6e2a9a571c78509b92b6e58786010f1e32542708f3495af1aec61c87350f0a33c2343d01b0d0d22b645680111171000e001913095931e3c72c8259075313946f542fb83960ea417d43ab875601d41fe4ac58eb61c5408ac3fb022a1002500c7030cee1f940b68d74816314dc29e87c11e8a276c094815f140202c2561c3d703fd126e5b0876d1a02126c01684c30a312a8e31d8c710e5a3cc2547c39717692a2e4998a838b72248a53bc14d0801296e1a08c40872305841a483c708221f0466542e390e60bc2020c32705820b8c1c88adb171e1f940208c6c94970c9c1d685fb145128d660e85a6945b0ad45724999868a14f429b8fb31cf5260615b917490d706bc63e481f951a21843f646f5919a019c44c468fa33e39d217ec04105f917c611d915a8a5b1bb4770877283d7055c04b80cc83d307a40f58b2681ef391c2ad40d9886e3a72021c04301ee0362281c6030292329a257cd3b0cb51116222865a891f409c6cb442d8c861cfc34786ed030b09fc0c2417f82fe079a149c2930fd901860308998869f243c19388e6816701fc05942178696076c7db40b386ae02ca0b3c00111e1054643b896b12e615cc0a881671c2e23120b3c8db05820c8463c8217126e33fc0b342178ace15ac02c821711b5)) (q (ReplayFast.packedGroup 6 0x34c36e82250fc21e6c2ee87ec928b1b244a24991886e2ad24bac7c1056a0abc0168c571481086e3e089810d920adc800801f1b5a0a1c10d497394f61a424a3cb1922ee3e1239ccc870d920adc67c8664896f0f9431d87850d7630e421587350cca06ac7ee81e5041212dc8d3877109223022368c6bf0c761ce40ec82ad0d221dc41ec86648a0f1b246d6876f05121b42236c459089e35a4249440b8d7618ec153897116350df659e8d110d7625b41be8c3908da0f2c1e489bd14f630ec7ca8b0d08161db2236c6bb18722d144b6863b1d260dec07189e886fb30e435d863b078e1e244a3846d03020df407480e3137a46cc01682090a0e24924b8c64115ed25b631f84550cc9252660b89ca928b06c451186b50cd924ce3978b2491230bbc1768879810e208a43ac5d515b521b63e68e4a8a7714ec7df484399463a32411c37f12ae06023f5c9f3130919361b9864d0b611f3e6198aeb1f6a16b23dcc72f06f51eb63e6896c8e930e1c7958b8c896f1d2425b82088947128c45b86b9123d12de28985071f5a0f9435d9177137d0e962dc8b4086e30d245c242d185a22e4c86d42d18f0e2692125c8911211089e1c2901084171e1410587b4827b11bc42788530f9e071c3ec4117874a03541b8836f07f60ff412582270efa0b4409e8117096e169a3d0c63104ce3fd23cfc6310e3a27423b4c6cb0cd90c5e16a80011ff90c1e360869d0f120c5c18983070c8a438234ec7890c8e078472e420789c21d720d0c9ab08ee006c29f8bc90566081c0d08771087a031c4de42a382ba187214bc23b1b3d077614b81dc82e705cc15141c18d3a070213cc34504f11216162848480971df402547638b92303a395c6bb154504a636181288ab31dec2ac45f7878e1caa2fac8770be90c365e287b8860f0c1c186448f8c7e123a2ccc5990bed00262cc80088017166400544d38b32134a2d8c5b1126516b62d689328e873d2c499472f933a24ca35bcca11265132e26589328b5316a449940e181c224ca073c0e7126503b60768932898b131449945e98bd224ca2f2c5e51265133e26789328983130449944d189a224ca264c4c91265077635b81dc806316e401841c1800a0702190c321171d04a61a8812888db0034236472b869a332a389c5b90f3d1b167e889748d1f16dc4f3467f871a460a1c4c6c107110cc61988f788c1b1e2433f460b869a2bfa2f6c57f1c210836214820c8ba72f3c53440478b12011a153c6c9054d16ce35c8a5a864b0d0451f413f864a04fa216c785085912a635c8d028187030c2544265869209922d5c64314650f3e1e78a428b4b3ecc5ce42a58d820a9210bc6c5042d15963de8a388a370d148a145198e6e25c2285c6bd1a89140e3c48eda894b1cdc554449b8d962df2049c6bd012512562c4886c8887162c4c841118d7e0442042c6cd010910c6321874281bf08f406f442b8e6a2b8a210c257084110663208d2e8813004449f43e58c76146a1ecc42918b10f5e2278a5c860726f418143738b5624ca187c5b312650c1636680850f76311a181c6c303b61e2475c8fdf141210c40dd40b78d3e19da04fc7710eda0abc3e3402f805a01dc5fa4011813e02dc01783030f221ca40088b3f12661d5c4b58923126a140c49b85d3150a1e3c2ad8397072a110c1478ce51559012e2cf85a5023a012a181c9a7016e00bc04f80110eae0c1420c86490ed224dc49c801112661e4436c86290f1e0e5c1ca80550e0a3aa443c87e511b60c9c1b98302860b004405b8769060a42940174305813e02dc017872f060a117c0088933016e027c01789a712721d5c18782d50aa21da449a89371086223c34d833f02922a743c78c530bae174c1cb83950fca1f8430487fb0fda339403784871de90c3e43b8c1f12e50c16008876907e600441828f99178a436424a8c0105e50c160408f2b187e3a0c3778b5b098615bc60f846086071a6c3bf82fb183a07245958b010a021caa13fc68f0d1907fe6768dd4805f240c017872f079a39e43c08163964e1c4a048c2c111b500be05b8935120623c4078872f1b22027c00889330f221b643ab81630efa153c2a688db127224dc34d8c2313a61c1412c87e1133e1fac43a87cb03922cac50685011ff61cac18189f9005e0cb4048416381e21cbc6c8809f11b60b2418740f18f7a02dc3978785094a2afc7c383e6816f07fc481872f016e0f64078827f11b503c63dd8e6b064e03c447840b7816e1cbc3dd89390c860c1481c8c56816f027c13f81ff073e02dc81e816286b31b341ac41638022058c499432391b60c9c48141638646058c49b43238efa23c448183850f1e16741b741638c5202fe367877e816f07fc39787bb04fe027c01c85eb0a6e2d2430d8621064602dc0b185951e0a00a42b78f1d199e1d8a05bc72f0f7617ac3d8878103fe09fc5a480b7017e2f1437587b9099a2c92191c0390b1e02740b191671e0a35fc59284cd08e614620ffc7bb0e5e182c0ff83d70f5a3b9c19185370c361dac24d4323864607fc1698ee70a6e1cbc3dd809f0da61db2191c1ff1dce0adc74241ff8f761cbc0ff430f90861dfa04fc72f013e1eec187832303ff07fc73585ed07aa40fa191c72f013e1eec187860b0f5a35ca187c09f0f7618f439786eb201a00447f5853708560c3c700803d07c23cca187c09f0f761cbc806863d0dd6) (q (ReplayFast.packedGroup 6 0x24540cb86b1087601825a2c32117da2282574cc9721b50c5646290db00c6325c0508757194e0c5449f8a9992060c7446d446988d21d1a39ec35716dd11a62908cdb1969018e03182c3118a11a42f7c00111dd11a654d87bb058600444628c450a4241f42f78895113211a444245ef8a8e35442f7455997ee23e219ac5b91a9102a605487e080c7248c86d8409118a018c86d888f00ce0cd41b0c73d11b50cd63e087a50e5a360c18a865315310c563e0872d0c861b0429f8b1d15d20124157802d02be1dac4e88b9c8153019c6e58c270abe156461d406399ae2d1486d8ad306c223140548901125224c444688a9221e0cd41c98707062a1abc031805b05c21c1448982c50b571f9421d87d28153436c46287a5168a395c2d5891112b61ca444e8393015116ae569800106c22a6418ac72d0c861e243608bc110c6140c23a81e10b56026418a839f07b6430c4754cdb8f820adc1a58cb90605335e86d8ad31532332e39687c10d8214fc3b64a49856e1b0c5244c3b8efe17b416282c71a6d1a2636087c1056e076c10b834b134632e43448c3a9323151c4c84cc78af2098c2ba4cc59ff626b2660c6af1155155e45581970aad32e60ac83d1082926ce841841283f724ec810912482b7162425940cf86a6056c03e80ce83bb149400984a903ba10dc4d981fa995b115435b44a1924e151c8774407880e1282568cfb315a1328e2928172994313441874bd9862616b4076803c954f2f645578aa711ad2df65be856a98bf317c47944bb925e15ec48f40d7897622aa027c2c90a8e035c046804e87af0d5c1eb4c9584e216ca649c547124530b649e893b11e224fc61688da99131a9448946038e52273203ac5d700ea180a640cbcd1b461dfa614c06118520b9262bc2510efd22461af88908bd71e1c2f58c571dde3e8a51ec92b1152407c51e8eb098ff18f43c2873f01ba0f9437681851baa3bf46764c658d9e27324c9c5b5040717542a38de31dae080c2ad859f14de218420e8c648a53264c2944c7d875a3d8263dcc710da2376a2e0c8d90aee237a101c5c1040531de563806a932326442ad4c6f924e24046bd88d898db24b42bb894e9457240482e8a2a981b30344a74c6b920215dc48340a980ce3ca405482e88a2b10fc21c851498bb13142774c59951a314e6a18f42988f1b0c2964c3f8c4230ce8b385ac981f03b42f485ac9813358449c486f824621ba1ffc14d1ca9094e1ff825307f9145628a87e08a4f081c2934c018e1e3772515ca2b11b12fa6073802c979f304401e4b9d8bd200f2293c5270eb91b7e2fc8d6285033ea47d38133050108f611e8b428b7716ec36f460d8d66245213fc63d0e7e1bb406e878504fe33b435f8dd50c1a06125c7c50d1fc92b561628ad487470e8c6794b85802224f2269c50d09a5077e26881de96fb333c3264b7b92961ab448b4b77920e28a446f4b678c92131c3754b63899216c455fcabf01da2d825adc6c303aa1a425a4c0e7162e38ca5a2c903067e335a5a0c5ad162e3f1259fc967074e23ea599cf6b127d1bce26986f296371e542ea8934962f16c461985ac94a3294448147cf8c9a1f3c2b343e187c2002a2fac9350bea175449f467d899619f2528c93b11b6294449e427f81ba1cfc13f4b1597522eb41794b0d92062c0619f888e95ff244419e88b88c4f074c3134af7898a4362571c1610b163432036c1e10c4d0116022806c889b298c2eb898483bf11340ef4ae1a1060dea189c4cf06e5026e1e3878903c20c4c18c834d01352b3e006803b0d2a0902312d1530b2a1892566cf7121b1138e325864909c50bd687f864d05e91bc626486f0959313ec6e29083007a2b0e076837a957f2ae45e2872e952339145484ab989a219243754ab78992417a218c4fb09923c6c2d88373026210c2556c4cf210519de31d8ab683972cac33b8675039611aa554c373210a199210cce4f1ad506960d281d504312a8e158823520592a7631e8161142e420c566807182c22a2c264807100592a2e6f28a85807a17a41b94a6b806617823a0cdc50c862f1437584cf09a2420c5a347178e321c5a27dc6430e8213ea534c5d106e50f5e0b0858f07ad29766558e6e94b71bac8d184c9005929364b689710f6913ae3ca84eb0c0112261de83bf190510c601e8f65086101c60738bdb021a01c426885b087af006c5bb8489162a293423a83d6948703842d64a238f7a0adc7058b812189285e267867d8bca0dca0b9c5db0bb21e4c3ae8a1719d22c5c0b9454b8baa16dc1ba413d8e221a7c33a877f152e15242a584ff0bb604f227dc4cf0dd50cee07385b0845338b42b741f38672223a0bac0330c6213fc27d8a750cfa1b8c1148175070a0e9c0e6833b03e60fea156c6c9055a1dba3dac72f0b5908ae3c387b504561cec7774289944614fc3639177230909ee13d82890c210fb64b683ec948326f46d98503007a14dc63787708a2b37f453544b18962145470a4a3b803e28ec0164a3f82b226f2288c7c10a6e14443b5913684431f041104a39855e0a1c3b94a338d762e82141c2af05061dca194c013065207e2506c7c10bd2056456749d18a6e1794310463786ba104206ac63701a926fe07382a998fe1cba12dc25b055204ba4d2cf590079267629f8ab88f371f0415b8fa48c73038418742258ba216b206ac63900c1034e1b7836d01aa) (ReplayFast.packedGroup 6 0x1e634d86290e0e1c940f688c516ae37e40878e5316c20adc3e088f111b601e450241ed83da0e3c6df41ed8e0e1a6c31487250e0a37e45fc8dbc839f303c55f8b610b5a18542f28fe28383010c49c4007927e436c4628db500863ce4030800712721c1c45581970382162c5ae81d712060cc444741c1832e07b4481411b8f822d843b6876f0a6e3452003c8ab1e7224e438286290e4a1f041f9875700021b642a8819711e2001c3698915087608640cb870716ae1f844cf8855105612f40e78ce6800f065c64587050e0e00042a88483000e2d5c0eb87e10fca177c42688490f32070426c811b146908666078abf16c216b43b785e51a29001e00388f083eb207c6e087e0800f1f046078dfb000e1794445803c82d305a40164043926e1bfc02180631279074610c875c834323c46e688da8087369c49f848503ea010c46281a1121e0e4c2ab89510f1e17ec5258c9f11f6239c86d839f0f12076c27d8dc5063207445ec4557918a010c0008b9b11f614b660784fd89f6423a0efc00111f5068624281f50086231403086c303421f1c0ef90db0c861cb4238c4710ed9077e00088f121b6077c39686430a32296c1868bc50b5a437c0e88b2488fb241c46f83ad193d06860d0847d21b5068603088c5057a068486d8ad308c641f44fb8373199e32fa0d0c1a10b1214fc27e846313ee30cc30e44fd8b122b4c3e7856a890b24f40fa8043090a12be3e38277a1b6190c39686ed0dd601243608b6914fa14b2024c6ed00921dbc13b82b8890b231486d847d02cd03ce321872d0dda1b0429f877101e63b8223ec72d09f62ae46e28bc5173a1ed20fac043118a07d449e44458bd22f620fac00121b61cb43a088f0808724dc49f8043118a07d4222893c88e32da43754465963605447b087931d362dda222d0db05432b4c54c41f5918a010c49e82b70d8607d458d81511ec21e4c49a82698b6e13aa0fac0010df224f436182b70f8224ec47886430e5a468c2324043926e010c49f41cf8e0a1c1c5ab87d710161f9400081970876004c56a84851c360b8460e81bf8f1a356a0adca8d03e9010e46280610aa2073c66087050e0e19bc0008b57133e1f84402815b0726327c54683af130a17743ca84fd1156065c54482e100861df42d3415b8e0e1c145ab87e510921fa4416881d114a056c19081be83eb357c6f38f3e839f231433780610aa20fcc66081cf168a22ac0dfc70716ae1c143f4882d05421f94424881d133e1be40cb815b03ea321472981bf0f1a261460e85dd1dad073e17b83f3118a19bc030855116ae1c1c38287e90fca207441688491156056e0cb8269054207d40e78005090a18bc5e88444820b1b0429f815a8207040c08282e88343162429f86c30036068425984571aa511a62f48a4288cb2bcc3ba802d0a6e0d660af89b2865f0edc6ae8c52862b14fc3608fb88113022405441eb8f820d340b0858b197627440f5803c86071b042c48427208e00744de82a51a2a2c7216bc547190107ce3508a02839b15540338ca68333305c4cf872513fa276440c86351a560732089c797024615ec0198ce904e21d7405b867b08e216e42f040e5806633a42934061926e018464c40a9869602a2044c34b02250186491893700c23c5c290831b01ca231465a80890153292400f81db06060f443af406180c203942ba8757015211f44a588c91232294c633890911ea395c86d878f0db200441cc8deb12b610fc7378de3189a080c2b18abf00ce2084655832111c102a6031806101ca15d446281f30332061c05441f381522dec35685c314a623fa0ccc06101ca15d44628757000202a45bd86ad0b861be449088ed21b6080c0f940a98e0e02a43bd819881cb248c49b806101ca3c5c29088c5196a0adc4b58e2700c2039418d8f170a42231465a811305ae254c4b081bb0c52402a16bc0e500c2231478b8521196a0c6c08989350b8624e472b8de3042f1c1c7448df88377170c16b8d308227085c32281ba81cb248c49b8061221601844628483022625ac3ab8315153600442a3868301ca1dfa18ac3f30e0e395c072819901521a6c4a6846512c21c146f18c4d1a7a339403382c797de1822072ce570e0e1dec3be82c5058e039469b869b08ca156a089c06112d6231408980010e0e0c540ccc7790c5e066218ac77f11e2151c16dd0db03e71cb43a041998c5a0cbc614411380c223143be82c5058e1c1c72b8d3721da156a072ce2b0efe1c1c72b82da80c3248c03080638022436a030c93700c223140318089971a24e431481871cae0c5468f81991229018e46280890226163c29f806100c61a6479c869b00360d642588be11346242c30e8771072604ec07241138e8e32d48b489ab049e272432a406380c624fa054ce2b0629018e2c7853f0e0e018c49c86290e0a1c9460d890311561f040b089a302260d62044c8c500c21e9404481f30e0e395c71583150ef21dec314832f0ca202a444b43158e0e395c3828bdf0fc10b0e646879882e3196c12b817080c3018446282c30bde018446282c3062a000447a4315918a2a6c2a387bb05860044622907d00021562030c92300c2231423490db0e5a2e3449b893f00c622ac56989a306c1018e35781971c561c1c72b87051ba61f8469b84ae80c324dc5748315118a11a4031893f15321f044c087070c56155c715832f1156)))) (q (q (ReplayFast.packedGroup 6 0x2342020c0070146010408180a9049a25ac04d89310f5623444b287290aba1e3c37d82d904b203543bf409b918a24ec003809b04df04dc46d409b8d7618ec3c483c710420de407691a5137a026c01e820908f21cba126c041000e028c054837d020506862db85d50f2a29bc6f18c4d149e1c8c56d410380824052054cc71105e30e2020c0a3015224fc003896b056e1aec02081030a520d8c49d81a1026e2312081c72d0e8231ec61c40a9856e001c05186bb0c76344459e82a70152054408188d111d2000447e896d12e2437c20580e3073e0934592410381ea001c59e86bb0082040c5a48167117a22ec4668b51131a1bf437d90f082071aec31d872d16d5028e08180a304de44ea199c7ab225d09be49a8757000e193c0818333014709bc08180070c9e1d5c1f980a312c224c44a987ab11a222e483580a70d4e395c3c782591f9211c44b286fb139a3fdc3ea899f184e299c4158cf68147028c49a45a38b72151c16fca57194d028e081826f1952028c1f980070c9e1d5c16f88c50b861e3c12c85770c9e2d6423889390aaf0fcc11744eb80ce1bd4124c24911010b7e2bb85c30f1e09646268de31952228c76888bd0d4e09245ac8deb09ca39bc2ad85630ef2019c16f8dcf1955028e1f987571186249c49588ef11521a9c5ac82491d1224b44b584eb11b244841ce8e53032a39dc3f687e1105220340fc8e6f0146052a275c3f305ee10cc10c426f8206001c327826f12c224c44a987ab11a2029c6338a5311fa244472b878f04b23f24238860312c911c63ab86d91bd6138427286010ab617442a3855684df24d43ab8007020609bc327833392d60ccc003864f0eae170c6f1878f189a096423888cb117e39647248e0d0fda37ac3fc84e51cde156c2b18149184911c66b789028667230c4958901169e2d6474483930666392473685c70fda37ac3fc8e5504ae052474c426f926a040c4b5852912460d8c15b83f3000e1b24327875708e213ac020826f118913ae4b587570db2264c2e184eb0b1b17442ab4471820614a4491896b06c60fcc3ab82f7078e11c42e1878f189a0964462893912760e6c26c86fb17660094352813b0b1911c63ab86d91326086211dcabf21561bb43758ab90476133c5a3426f8b861e3c12c8577189a378c72b8fc908e2168c318871b1396273409b8269144a152442a826f14c1168e2bb85c31bd623942728e6f073a158c0338caa8aaf2afc18784cf15c114a647880011189072e31e879503961e6227bc529214509a65ac87d4826f2d641344103927e040c09b8ca9000e23c449a8061120624ec19988c480c31f1c030449d919a4454861890c80c3137c38587950f2e17541cf8060820724fc09b8ca9126a001c1f988f1020611f649c822f9156092449d4103845e040a238cb5912ba238c134c6fd0df609a43f044338baa16dc41b89de845f175431e89df0f2a072e1cf870b02c504de46281cb000e1b2411789531222000452988fd0b6e29344b8896d0e5e16c4287813707cd08be21981cb000e0004478822f0f1611f450f901d12060ccc88a422f8f8e1b240f782f708e24074481822f073e294c2db897112da1ee2238c6c90c7a2b64333847112e225b422e81af16c200b486f849c8867072c003800111e2116c3e38c8710d610cc3ca87990e160e7c1568b30887b22fc46388bd057a17ec57e422f929a3184606822f129e245c483879713d6048c3cf83930f422bea0e5c8c5000e13dc0b385570f16054421e845d08aa287c0e5893e887b13dc2ab800713121b243c589b912da10f42b745598b6e01d43f7440781ce2c5a0e5c2b70d9225c489e803f03961cbc1bf895706f63f2c2038240839701044a68c61181a08bc4a7891711be177c31881ca8aaf24fc00384f702ce1e2c364845b15b220ec15b85570f0618fc39784330ea61e622abc1510082318458d44f7800e059c1e384f70a9b0f1c364897112da1d3421e8e2f164a1994071845d054d14a6364863d15b225c44b6845d054e038c41044f790860dea26cc9cb156221bc53844b9a34612e2242cc0f157e285c5e7444382c22b8c01684431f1a230221dc3c719c1106e01d873114090e066078a17007a420c59b43318e5a190c6e286eb08e22da462343199abe2de43f6426996a62702129c70716fd07ce08a8a7683832cdc5ec41978fca33a4138885103e5040e55f8061155a16c2003c007126d018655f837a8083175413440079932018c6da80431272070400380610aa2040c4688953122200045ac870514a62edc47e85b7157e16c42d684cf008200f409bc13706f5010600088fd0726304411d88e907020e7c02041038d36040c46388bf0e0e39b420d81d682071a6c3ab87070206075c49a8e6d1205040e5ac839b120e1e3c01a8197020507060e088c5127e1a6c0008707000e414c49a8b5903ae176c5a98ab10f320fcc0a889db0b6e24ec46d88f104332afc41041cf8b9217542a685a3161e181425e85810a5101e6267830e802f160400b40079932018c6da800700f2070449f875703de073c01a88bf00021be4475890d181e2afc2d685d10bca1e642f8803c806b1a6c73887050e0e00d46ce83b11b261f4412940358d3618a43928e7103ae00d41cb882d09ee1e3a0e7c69b1ce21c1438381f5120501e649f81c12062001c15b87c100f2231400081cf11e1) (ReplayFast.packedGroup 6 0x27c40098c13158e153c646818f130d02a605180410b162b8c4ba8e8502c21ef47738412814b028c0038041118a059c364879b1445028e051875700822a6c4628c9302a2248c2dc82de8147010446280a316da059a051c00700822a6c00888c51276026c1f987910146059c05286c9079a1ef439c8a230cba0f12052c16706c624e40a88231126a16dc37d89bb16ae267c46d88ab107a0b0438f8075078626b2051c8c502ce24e4003804115360044462893b02a2026c31880a311b62d5c160893511561a9c7fb81c5152619e42808558814720ec1e686c7144625b45a1409b808223140088069825a059a020c0a300d2010413d804104de0d82020c93f00d2028c153826f014601a40528041000e1cf405480a10eae0ab465388c3125a23645ab809b0fa90ab60b085731bda2e32153cc93118a223c710892284f709ec46841cd937a0732151c5ef11850a863c486bb0c7626f40e685030412165401e84790a263e5430d429f87a21042034c26f00d20d8449f426f800e2e4c0524069814a001c02087c104de056414f8b9300d21e6c1e5863680d3001c052826f17260a84151870b19f601a2151c03700722cf435d896d187211ec4b942a1800e02945c98069008202943e08cfb0e16194a14fc7c11302162c59e86bb0042090c4b6898b15cd09be05280411466001a08dc0670abe3a9c54a40a5814601042fc80070c9e1d5c08d826f118a0a7c5c6890314a616e449c80a512610a7e49f8939120615442fc864f0eae02941508386814b0e4c529829f0b7a16fc4308e49103e211442d87e10a56095c72a891505d202945e942a181420a7e5ab8a53151a392440f85bd101a0ffc3f0426f8236028c020800704de231213dcaf1122109be66e89031ace248a117c4e5072a37aa0e5c1cb05ee06a20e5c8ff114a235448686a515bd06d635388808237046c49f41af884a004c0e18cd50cf5046e4628529014601043ab81b5023606bc5c685a3124506be003879b00420fcc1b181af08fa1e6c0ac87c10c7a072c1178a58835f05643e0843b145a110a08dc0a3036a14a402081af1272046c11dc0a104432e343ab821b994e248a0d7c1b50a52010400381af000e0fcc1b1847d0c7a2d840e5827b0dd617442618510835f1f0427b82b7035e057c3ff823a835f088401681af043508ee15b86c904421f0401e823b0a6e2e0c3b5422f879605643e08765061a1044410835c82373eec003822f0f821d5c137863d02362d8413d8699061a106c2d18821051a244c45488d922420ca4446427b96c200f484182af1c0d09be1f98363124613ac6c1422f8eae248c39e85b90a8e3eec16f41b58082001c294822f00820f2c003879b02b21b1c3e0841317120ad46838b27168606d4227866c845f24e4363811b07e60d8c76a822e84771b24153863d1b59078e3c7838f0e4e3ba20e6c7891f35028e00380a3008214a460781cd04de007c4de823b0d7618ec14f803d0a060d6c15080a904f6078c1b942a183b245f214fc6bb0c7614dc2f282a30b5a34440738925005909be29f89bd0d7618ec137801d01262c640548925005a039c19d82a10b5909be59e826f1e5e179433e81d50f69073660781cd053e0ab44de86bb007a0a8c13dc6bb0c2209ec66442ad8d761794151c63b15510a7e4de81cd0d7618ec29f858f0a160a7c58c8925015200b4151833b0543179426a429f935611dc137c6d1007908ee11d824d87962b0a11dc7c10d7626f4116815f0eda1dbc29e8e72845b1f044e889a4839b34442c5856b187209f403f8faa82eb1164227882122c6039c856872e814724fc46280a30082073411689390bf21d5c49189030726395c5298e491de60c74273893b0e361bf45588ee90e961f544a487e90fae1a9c40d87f3105a20440ba814d053d06a647f81a9121908b602080070a5218f46a081eb942e111401e41cd9272001c020852903d607341b1855683d718f450b90830476303c5b041a98d4a18c439284d881ab18f48848ad8814724fc0518041000e14a446281eb19ba03540d4822c84631a9c35288a6845b145c4818939122a24ec455888f20d20e4c7248ef314ea3ca4668846a835309f43208243131606a434c8bbf046103560f586c9181e293406a896d0ba217943978795007a2d0438582ac83d7121485140d58d9225c2051c041000e028c2948cdd00421f0460780d5007a0abc84181eb0f1626e413e835d081d07ae3e080d5181e00f4157835903d60f1c3e0822d0a7a117414191470add08b6016822d1b3d03562f2837309821442051c041000e028c06a81cd00d2059c84888bc839b0adc3e0850681ab1b24110863d023611a415340a3856e1b241108cdd0696028c0b0815f1475028e3e089d11f661052020c93501aa010405188d11faa2442051c0a301aa19bc3ab85b702a242940d041038e5a012206ac041000e028c35d863b01aa23444888e19072623a46348c8481ab001c05180d50152010431d8e19049a231206ac04101aa0ccc06a804101462314081800705420734126c26f0939073635d863b141225fc4de8b0b1585040e57e843d0b8617ba06ac007014618ec68882a701aa234420486770002101c47e40d5800e028c688863b054e2cf402080d500c22d2206ac1670879026e1908e531a1d010649a83f3014619bc3ab824d008225ac0d08931039a)) (q (ReplayFast.packedGroup 6 0xfcc00a8085002e02b454d85b70f2202cc3fa80a2815b02cc3fa893f1952063c09b8a9713ae0b042ed85d9077a2d2c4c28703146d005e00a80850fea001c327804103de005c54d88c5015a25344a883f111be224c38082c1179a2d2c38187e90fca267c40b80d700b7067402d87d281af072459582ff011e1c52056c017118a2a6c0f78015010a1fd4003864f0b6e02cc43b800116b21c0c37b851f0e021fa401287d70fca267c40b8859101624e446d869f0e120b045958bcd183a067425e8d5b05c9006638f879f0ab1005e0f78015010a1fd402083f3127e005c2e2897b118e232c45d8fff1106233c3ca89d7077e0ef42ec87ed0fe21f6c4288ca302e6006450185ff05f202b200bc93f03de0fcc49a800116b202cc38189390d3e1c444eb80170e020ef40544085802a02140cb80d70417001c3c3804103a724f437b81d1943e24ea0cbc085118a00540b38787187a36545034085918a24fc0428ca9016624d41f982f7127204de34f871113ae1e542ed85d90e062d643808197144902160f7893f016624d40208f730e060fcc00082f716b224e400bcd470d3e1c4454b87010bb6328c4cf8a25109e09c45014015802a028402083f3010a2f9c00b87911536231409b894d12a20fc446f88af1e4a1c040ca82c1213200045a58bcd0fd2009417f884110a6047c41f83c30cf600cc59c848b08de06ee243875c826f24e41f98015010a028400b88c501662a6c2db879117ce028e3c787010e060e6c1c581510fd200944cf884110a61c2428f869f11b622ac16081c5213201d450183c316721a8200bcbe7008232a449f8017118e30ac4a6895107e2237c4578f250f2a275c1608195077a2d2c33d87011a31005e02080170b8a25ec46588bb119e227c3ca89d7038a176c2ec83bd0fe2261442887030e02028c501899f0a4a172410f878e802f2f9c00b8137031f238c45982c11c9e2d2c0ca8b5302eb351c09ec701134104de34f871113ae1e542ed85d916b21c0c38080a3032e320a051c5d90bb61c442c085fd1cc205cc3f88a25038a2144501401797ce01044af88e7116e1a9c16081c5213206545a583bf077a27643f88cab130a20a43ef899f03f2005c7374085802a021429483d3069a04b474883df164e079a042c935127e23140a88b5901420fcc00a80b30e0624e46a3869f0e222a5c38085db1156320c0128bfb0386214c2928a02802b24d429483630146231454d80850a42001c32781ef014201042db80b302a22d5c4dd878f0dee147c38080250fae1f94425885910161f7c00a80cd1246324402b8fe9122903362a385551f92156c6ad841f097902ce020893c814723141f9808500821f0c49f852106ae07bc0518c2b129a25441f888df13ae0b041de839f16961c0c0548733040d02a64cf8b3b03a1028e1f980a1010a24fc29080a316b202cc49185c30152236c3808de30e06393c64140b3810a010449f83f301421484051800703de324402b893d16b21c0c6a380b311c6393c5a98cab1cde2682059c9d7152e1c04651848911ad02a629085c30f1e0e646268de316b2001c327804112be239c09b839d14ba37aa051c00703de0fcc02085730aee16044918c7900ae246c48f871113ae1e542fe8172810b0d5c04288c50f0e0f4c73e8167025a3b147c48b950e9a1d1401e8649099a1baa042c8c5126a059c0a8836301120214020893f05ee07bc05083f30166015c2a580a90e1642dc7b980a304ea248c2e189da816705442418c91124606ec2e18041127a24e43c7813d05ba3a3a044c0411b6902160209009000e010449f81ef07e618f40b3808900ae02a4385808481533dcc3ca893d122a328c49a40a38c7a0f1c1bc82350146117426484e909dd028e5f48820811301040b381511ee60d8c31e82f707e6120c36580b31246395c49a85c3010a24f44ed870b0e061c04138899f109e24e4626869f1405021618688208083010478b8085008214845f58dd9011102160208f17010a010429087bd118a32d415b8e1e810b23140428041196a1d1c39e87c1056e148418d8317078e103a042c8c500820ce444780a3008232d478b85210eae02a404280cd02ea059c1e38923126a054449c85c30b460de43c7822305ba15742b1893b122a41a43bc8549087e09a43718e8916e10336020831b0a423c5c65a80a3010a02a42c881670c7a1b2415b83c716d62d8404b81550ebe0334100866682eb25844a989310e52063c4b24085808232d429080851e2e093c0e980a3093605d4120916302cd063e0dd89cc82eb32d40548cb50d9205443ab81671246168c0ba8ad8815315340b340a380823c5c290893f21b600040a883f305ee23c410c8433126901a66118b5103ad0106054806900821eec39a80070c761aec3c2820b18421ec2034c0411536004446280a300d2063c48183931926236c49d82c1139a3614495418f80d2028c0208011153604b415e809b9b0a0a8a034c0a900822a6c46280a3000e337404d801100d224ec0b3829d0f02240c0c786c90cce063455288da813702a405188c50136162c48188db058233fc65b40a98146087402040a58b6e249a051c0a300820b4c04d8041118a029449c8a9b1926388c008893a814b028c04d8041118a004454d800719ba029449d80a9031f24e41c38231122a236c44788ab0f3e0b0438f81c5139a) (q (ReplayFast.packedGroup 6 0x2cac40a8985033a07142798d2a80ff02dc03f85f9011a03ac04480a3011202dc046807f0bf203941c9801512de1c4434f870313ae02ac3ca878f075e172c2e687e5133e346440a84f50cea34ac2108d268147005448588d51202000408980a281d702dc046807f0bf21544044808f0156039618e88e281570e4c00a896f0e06275c3c783ad0e0202aa044c0b7002a25bc044808c816f02dc49f40cd94be2b1407f899e816f005478b80b705ee0394059807f0bf224e438187110d3e275c3ca808f0726294c72484e70156396409b8c1b09ea0332072c041002a25ec46588bf119e1714461870313ae0ebc3808e59033103363928d2b1eda349a05bc8c50aa20bdc03f85f9002a1d1c04780b30e06294c273893901570e4c7798df50e221a7c0fa80ab0b9e0a6c54740ab83ea173c5a5877b058a02dc3928e12811f0054481408d802a010446582851df1022600a80411e4e437203fc93f00ce2312038c94f0dee2542033c041127a0054381893512062d646fa8e6d02e900ce31e84c9142e2a2a00ac03301120b4c00a40458082077a019c8c50066148465a808f0029010e1dd8dbc806724fc4628045002a010c0338033167a0a9a019c06700660114020838716ae24f459987010e06267c44788ab122a004c075807080cf00540198045011a02cc03387a50082010c44788db1156166c49182c1169a01fc18f87010d7a299c08d4067816602242fc83f305ee1e94020874f111e248c09b80671cae203c066814f01ca02ac3cb81210e2d02360228033002a010c0208b3d09462e4c059807f870e1c0c44788db122a22ac1608d591c9e2d3409e40718e2e26143cb8ce919290116462893f00e202cc022808c80e3231449f8033008a02cc0b988db00e2236c010808902c20054021863b0b1615ac2b3827d00b201fc22e89e3005a063408f8c0f22ae044470e417381660114019801500862cf446d8071823e01047278e53002a010c31d80890bf2248c6b18137073e1c5c4c2879509e217448048071216213440b9411f80824192088cc370bca3552022c0410066022483281610bed00ce462893f008a00540208033011e023449e4033802a010c0f7808907e602cc6ec811102ce047c1c0860d0e0601045a68701133e00ca08fc0150086376446d4111802a022402180b303de17e41f98483167a1e943818923026e1c0472b880f05ce053c8bd888e808b231449f8015008602240b0811101660114046c11f11b501160598015008602240b083d7022207bc1f98041031e000402289230e0604dc72b808d0e021834019cf031ca6393c019404591da1acc022418f86ae1afc13e81a50562090a088c6bf0c761e240ed81110ebe467442b803c823f0b045a58703023d04f60098a370e2e261466f8794808b234c4778e531c9e2d3402241238eee00c208fce4f1ca6016a089cf6b026e393c729898481d7177c16140cd901e053c3ca87990156047c38b40ad9fd2211442587ed0ad20092054cb551a99022600a8089118a02a40758521019a14840218a9b00822cf42bc8001127a02b44498335124d03ae0548089118a00540758cb51b9a0c5a075cce3008502a60448015015203ac29080cc81d7005404488c507a603ac7268cb481d7005404480a9019b010449e8043016b1bdc13f893a815302244628a9b0082005405a852100862cf40a88001015202b449a40b58112231454d8041002a3ddc65a8043167a1af40a88001015202b44798f7d016a169401c80ea815b2d5c2db89bb0f1e1bdc28f8701004a1f8442c8805019a248a054c5a3125d022646280150112148465a808f9b9a059a044c8c5011e24d4020893f011224f2047c0151726010a044c8db1c9e394c3818b5902e9016e7b5813c808b1c0c09b870100671c5c0544015927223140198521002a059c022893f195e04b2022c0330a42059c0c78339196a02cc00a8089111e0bdc11c8b570e061bdc49d89150dfe1c441b1869f0bf20fcc3ca879710c2177c5128ce9040e1f8455188650226090c4914033918a24e429480070c9e02cc00a818f011e065c381869f0e022d5c4cf883d0fca0fcc2fc8363015a24fc46d82c116562f3460e89cd032a24ec3a2810f008a0714351867b078600cc59c848b0376048a022c7e50fa60b043eb87fd0fd2205c4cf883d1002067402d89e31ba632f40228c350785065e0c780150a520fcc2fc80b3000e193c1b180ad0e161c340cac93f12761efc1e68a14811f0fcc2fc80070c9e0d8c056808f127d048e4c282910a4d02b65ab869f0e021c0c37b871113ae3dac3ca8123133e1f843f487e5107a26144028855102e393c0e38271015a307405b819d0ef618cc17082e5097a06fa0c7ca9b127e02cc29486f70e22275c3ca839f0ba2070449d405b8582267c34f80d700b505ce59387b48147275c34f87110f2a048c38187011cae05cc1de88691436028a0b9c0e5026f1c0c3808e57133d0396091883d10ce29ac1e040ad8d3e1c444eb87950bbe0f0473081c301ca122c243867a81471a7c3888e4f0151023e65780b4811b0d5c54e40858ae6226c5cc858718f2247a02dc7e90fca205c02d40178f0e287c0964015802a01041f980850fea005c05188c7129a25441f888df115e3c9444982c10002065484c8b4b05fe023c046883f15262cac31987d30e021f92051c8c51272) (ReplayFast.packedGroup 6 0x236c0b48b1b008a30aa0b4c001015e1f0c4788023068a046c249811f0c7a045426486eb1f22197c5d79043061d047e49c893d0dee35c44a740d5800211742b78e2d0ace28441f184a718ba4362057c00111e2008c3278757172203540df80af192605a40e48b8d008633ec08f85b90b0636142ad838d09ca37ac39081208393008c06a81bf015e05a43e08cfb0e162e220b4c001037e1f044cc80d102d20004014802702be18920b4c001037e03445c68999068a1f040b490d50ba21e54385876d0cc60bc40e3c0590387360c49141698002124c0df80d113322e441f181691926435427785d1096a1e542cf85b920b905a60008999068a435427784c70a1e3ecc2cc8037013228ba068c00113320d145c886c7027a007406880291ad239ec2278fb308e612b2057c001004607043c58cfb0e1605a404180ae82d31f040e1845d20de05a20e1c00104521e0a0e0c0010f820d144cc8bd7092611741f1856f09de436425f8fb30822345c20741bf82a20fcc022893481ab00040118b9111e2035428b81bf0bf202240a780d0837f00040118b910a2e06fc0b38cb312721a9c3388ea1114106fe0008b910a2e1a6409c845b196624e456c86a7219906962fc8088833b0004086819d037615bc71681a48377000422a866315410696000866b0ade241486c853d098a21c2086c00102be020c086856f1c9632b20cec00113d225b43208e2d21ce15bc33089c481ab03543c5802311e232cc49c871b03a10356000802301aa1f044cc818f029e034486a85d10bca17a43ca8fb3007a1c2c1578a3905060a2a0a7c0010f820d14014815f1cf627447d940d180022e4409e801d029e1b1c4cc87c1092626745c48459055e0344277850d0ea9063e0008999068a2f5c249845d07c613bc57b856e81ab00041a28023172223c409c80d50616063c74f8197004e3c6c70784d100ed065e00081150925065600080cf0002124c1a28115099219347c840d58002008c09c8b9102ce23c406a818f924624d42e1893b03c624e20b9c001068a3a7c24780cf092619942298efe82cf1b1c09e8593003a14ec00086c7068a124c6b4863f1645053e00083450d8e3a7c31e80fb15b22c64016844f1ac904f600083450d8e123c4a3413980020d145eb849308ba15bc8a48e2d190d04de21788b682430e343f08deb0cfe37fa08fc92b1a16406208dc001068a009c08580bd09310456015863d09923c6a089c001005a06cc07d866d231e2c5a022c0070089019e5c88000804724fc011806712aa242447a90d301d7275c4f380eb139638ec034c4e71bd5019e49c80230d36414c38388f103da01a403340eb874e364a033c903126a0e141d38ef30dbd008e49b893f127203fc49c806701d60fcc01185f901f9008e34d870700460446034893480cf24e403380ff83da23c2033c0670bf203ac07ec8f10113039446d407f800216240c94067800203ac1f9808906a201fc49c8cb30e0e1e2c34d871b00ce01a44a740eb926e24e4075893e81f3000450b8fb3068a39ec00084c90c9a04e417840eb91e21a6c0f6870700d2436c49a80eb1b6a000486d8a17068a02cc73d82af09922a12075c39f1f661e642e8831281cb0edc1648aaf1a8627cc4e140db80021f0415b80b11b3602aa066c0071b0a20e46c140b7870a279c6c985cb0e0e288455e8ef313de0fea05ac57f0a8e16e46c18fc300ba3102059c00113321f041a28cb90157436c5b08772814723cc7e688eb04da3724531409b929a38248b94023800e3b4c47b88ef11e63f3447a826d0eae414c744878f0df2008c6f187ec811b414c38381f481133ce4046808912c223a44a989431172174c31482c90e0a308c3838a93135a267c77b40899e7202244aa88b115762382044c707011e253447184db0e0a308c5a882c90111023e3838069115e2aec46f408d80023b4c47b88d311fa228c47988f50eae0e74383870516a63a246fc87ed0b92216c3c7839701fa04044758a81110e161419280da80cf019c00040898bb2350c4d0407f800e3b4c47588f711a623f447988f50eae18a434d87050e0e1c945a98df90b921e3c86d86f901fa03e403f85d5039e154a03fc00106a2138c1768545099243fa033c4e30f0501162db88748083242c48488eb1222241c34d80158e0e01a2003c2d500032314020808f00ce02ac0468001072600543a3800700fe1e3c37b804515361e142dc809b125a1cfc06e8dc5011102360468d2c80cf011403f80b3002a1d1c0038b3d01690116055893e8003023c03f878900ce0004055804515e20f74096873f014501160008067011e0e4c04d400180fe00543a38007008202ac0008017192e41ca000c045015600543a3800700fe2cf400086f711fa09fc47c4045808a02ae03380ab0165011600a8747000e010402289668157023c1c980150e8e1e3c2df87031de602466fa805a80cf2a6c49f8167008201fc033852d201102265968bc5171e40f203fc939016601fc462808f07260054044896f000e193c54d869f0e021e3c2db85bf0e06267c066880f01222f341708a01053631d420081151e520532051c01500822cdc3d9408d9ace24ba044c07f002a23143a3820a808b005c022407f8082005405b896f000e193c03f88d112c2259c48888e90d3e0e4c16083ab0f1e32145a5870305f61c0406687e5133e))))) (q (q (q (ReplayFast.packedGroup 6 0x223c0548b91013e236c164893f126a24ec6598d591abe200a04fc6c10e5a31c461c8ad9030a376c4238491013d035e06b8dd902cd035e06b90da822f0cdc00040d780021b041a2869d0f12190c61784a5039a11d404c851a812b000c59e8095015f23c4054c93f126a24dc46d86cf0e0e2d443828c23076e350c4cf87ea812b000402786c1068a1a743c48b3d066e2b747b784a5036e097c093404f80020dc41c4403f800e36142dc82590a8e23ac8198e590aba1f5c01287fd10b21c4c03540238976093a001c0af0006025200cc99f1cd1000e0008117007e02bc0118a9b0f22035c0018fbb127a1ca449185b91b061bdc2ad8059086e3fe436a8ad91275000e00080d7022e193c01f8019015e008c54d8791090606e4054804f0c7a1ca43d281d30e06248c2dc855d0e0236142c1855b00b200943f2800305e6212c87f826f096a0b5c1b58f5e83a70fcc0e9404f8152008c0578019007e045c06b81b9153641fc38087030416151c2c186f70fca22644ae88e50592013c640420b800223645c88a3c837300043df834507a606e4507811b04f20bb42498a55197206c40bf84591e1200ec143848109561eda06bc001004600643df8117007e02bc54d879106a6058406b8b8d0e52248c2dc855d00b23fe471e41d38e0608e207bce050b720422075c8d90592315a06bc51d000100fe057803f012b025449e849f11e10256057811701ee008a01fc117003202bc01180eb127a23c449c8001015a015c04a870315361c0446d82c9179a223c80480670daa26bc07a80830fc2267c72580d712da00fc3e540eb8032337408b40ad9e7a0002054c0af1279025600087bf068a0f4c13c840e8033008c54d893501d602540578023153608a400c80a9129a25444798893122e249c38185b90a8e17b456085150c6a2f8a054c0af0452008c54d8019012a2e9408b864f07e616dc4e9820b04b208e461182310a3e1c044cf821f03a5006649a80010aa202541148ba5015e015c08b864f00462a6c2db89d304b209a400c851f0e02019c36a80a9135e03d410c88f081531c0437b85b7174a23e478188b5123a300c5768c230592004c0548075015a123200cc0af022e08a40118a9b00ae274c1348259012a2e94327895f11f6247c473889b18460b2400c8deb00ce138427284a9116d09a600080bd1ede383c36a81ab12da4362114c001022e02540578023153608a42bc8269129a25444798893124e1c0c1b287010dee151c2f68d8310aa1f9402c87131c1e455464042698002120c32783f3153616dc4e98259172208e4611820b04623364380884d133e1f94424826f0d3e09a2137c8e312560b242a3855b083e111a134c51f0e12280c89085470ab6346c4e784468463257c49788e70a8e156c16489cd0751082e1058a9a845324d40578117004603dc0008023153616dc05789d304b223740a888f1184624f4380851f0433267c0e9c8db1ff6401207bc78703a5025604a821881d716dc84b4095822e03ac05080af00462a6c1f982290daa08c42ba8095049e1c04381823904d21b14493863d0b72151c07b42698b6e308c28f82690a4a2b94136c6090bae2fba134c91b11ae229c164899f1989093e653892e847323ec4778701019902560008787012a283a118c001015e08a407586d506a6045c0008e9f12da2dd2115c0010f0e123c3c1422980020d4c0118a9b04c605440f3820b8002248c7188e0e83cf37bc00041d18002098c3c381b9172a436c1ef87450c16079c7c7864b178503ae00080af00462a6c1aa80eb043e088c0d885e305c615d43358437041636e40e842239c0a16dc64d421f80ce045e0578db481d700040578023153601cc60f89a91da638142dc81d0815f02bc07589390d4a2452057c0af0046004454d80eb127223c449d891512061e7c4f383850f421bf42de85bf022e2682075c0af043203ac66e80231536087647889230b72425210cc5e70045082e7e68cc311dd081e79581f7971a086a0e8c9010d1e249a0e2cb21000102be05781c50d4e24e20e2c00101d62e44455413d800204f4131418f8a8e2acc37e8be2815f24e400080eb17220fcc01180110eae02bc0c7852303a224ec47889150f3e223c46d871f200a22ac1da81c5002607da0e8c023031e148c0758011153633746498c651275071e653888c831f000405780eb1722008c00881c711e224d4611893b200a22ac46d81c5031d071e00087bd172200441a2878707a606e48c581bd174e20243858616815f00040118011038e2a0449d8631015d071e0008353014203ac01181c704c637bc01180110eae2a6c2ba81d10aea329c49688d9124e244c1648c230031074665388ee838f00041a98b91153606e42b2813d0e9218640f3817f1f2234940e341c99e560002075c063004502fe2f587bb045502be01185231536324c05f4023927e24e405780230c9e23c448183a701d5063e3f1911b1dee27aa057c0af127d05a60c78138815f05a405781a591e233d449e404788ba00ac31e804703910456014811482d323c40b481a5000202bc011834503a200a40138e0f1d3e078e4b4807703c6134432641e3844a398a0efc00109a20bd20e8c001004602bc0b484932012045631e81150992417c01c85e51cb60c3a0e7c00103621da20e4c001153e27a20b4c0af11e20fcc0a88f73076e) (ReplayFast.packedGroup 6 0x3d8458d893504ea06842db8e6d189a293a0ecc7570db2000c56981050811068e81988ed11de3af447a414593e61c1c0a240f18b6e2c12049c093011102de05b8db481c305441184095800619bc4b3809511f502de044800f016e2e346498923122a3aec49b40b7816e000c07887570db207c205bc003016e054400180f10eae0fcc044866f126a068449f40b780020d145eb872d0f822a044cc806d21963404707823f005a436426386ee815324c40d08926814b16e4052408981c22a6c00780a9000602240d188f1215e089c05b895921a6092a05bc6ff125e243c59f80b68347325c107408981c22a6c00780a91c0a000c0ec8f69041e068c2fc8ed301123a5a107c00109f62a6c3e282250a86083c79e893f1762174461f420f800224fc34091490e16260c23041d985020002054ca9b01c2000c04580a8812b025447340e180060764396864309f61bb474180e10b5a2a6c1378279041d03860008ab90dd6132437680e1005a08cc8c04279992e000a070cab901c23cdc35b420f8ba22c420ecc26f0006003c569840917621744396864309f61bac55c8ced16b6266c0ec820f007909be001875715361b6404581f1927e0416001866f11e2025446d40af8e5a2a4204ac2c9065d022e0008345020a13ec568400f8006003c04a80af167a022c54d81f1074a29b20f8c0010f0a2a6c35e863b0e7e03ec5b28efd0d1a316c23b84750de5022e007809510fa000c0578b3d001e0254045815712063bc4478408b8002000c05786bd01f6003c04a8c9708c609bc1388001000602bc35e863b03e2199c22c844f035600b403b86b7164a23c40458a7284e319a44be426f8002000c1f280ae84d3269c00141a38dfe3d5a04ac001015e000c00780950d7a2e44168842d201102be0078db4813b21b40004095801e000c04a80af04d21e9404e81570a8e16e486d855b086e07c204ec001015e025400181a304de18ec35e81f10cce116422781b3035600b403b86b7164a2ef404e803915d60c3a137c00f015308a405441a38002000c1a281a3015e436a134c0af001e000c616825f80021e241a28add0f0508c649f804511e633d44a840af815e003c0d2c1a5127d062e67a88f0815f00040c580030c86025405786bd03e2199c07d8459089e06ac01686b700ee2c945de85ac815f062c05782298bf223c4044893e835b06b401740a981523b4a112c643005610c20c5c001000602541a281050316068e23681f08317003c049410580020d143c484fb1f66146c5f290451b2a078401e8099026a3282036c78900d90256000800304c60d4c3c48371172a2b4404a810521b5055e478893119ea24ba082c0010d7a07c42be8666812b00ec0018789001e3ec47aa84fb012724f476986ff19ea256a028ca810001003e00180951432000c0c5810500a20254079800f0f4a024c0d18ab5086e324c541815c812700040288003001e055c0c5835f003a0254079853f0d82436c49f863b163208640498e9f176200b435b8224801f000c04a8051031603cc360800f21b60866000863b22ed003e00080950b1e000c028818b01e614fc36090db0c762c6455a8c390a1600b40d5800f041505762ad909e801f00040ae82150c3a086415c8771001e26f210cc03b006e1662105c6b7162d068e54190b88317000400183e50346436a063c0010a7e1b042c78355003626ac7f382a508ea062c10a80c6834704140ab8051012a14fc00186c108122ec42e8821d15f20acc396864309f61bac0c584c9148600b2082c001000602540288157034614fc36080ad003a0d7c08289d515ba115c105868b0ee1082e000820b000214fc360858917922cf4307420b84be3d320d1c003012a2cf402690da831726f47c5803c809b14fc3608589179201fc0008643167a07540d1804d031608cc30741578002014404a853f00061b043c482090416055c3d2801d043218ec39591771632024c0e684a5005a135401b82b9043e324c5418ab50ee210dc385855b1bba24c210fc5e90c7108660288003012a436c10487890c861cb418a420f8e8616b20abc001000601443c480950a7e1b041b8858f039a00dc0ab840516061872105c2090b12072400e82a50b121e2429f86c100fe191c0f08a4518862bd430e8c2107d5082600081db068e0c1a028c0010006025402882630a7e08245c8801d0126082a093c0010d8218ec8bb8b19005a057c3e08127141a27444de803d055e2ed2105c0010d8218ec8bb8b19005a35a40af8ba1187206ac175800e8413000c04a8ccb21b5074e3608ba0837300044d18a3f041d049e76a830280a30254001805101af00043e086890606013c1a2863b05422c645c340518f821a2418180010d820d1434e804f0f12014428c851a812b000400180950022035c25b90da81af000c1688094813f1cd46c840958002000c360809501ae118c09388f1037218ec1f291771632027c016893f120624ec07a89f3070a1f5446d8ef3063106e647884630f8e000c6c3872d0ede0a345ee8902824f035c4788003167a02a206bc001012a1f1c00186c10f12035c0938d870c7602f455a9177230a24fc24886810e160822093c6c10c861cb456985030ede21ec15c40d7812a1f1c0018b3d21b600043c486c10e5a218c61781e108ea1db486c8497092215b204ac0010006025406b826311e2)) (q (ReplayFast.packedGroup 6 0x27fc73787ed133e1c9c383895481bb22bc19588de81a704843c740c196e6030446f832d112503066118b51013e0cb4471821711c1027e5a88c23112e085c44a40958d8e2c8a038c8af0682224a021c5350e621dc201fc3e50001003e2a385770baa16d436d82028007000404a8003007e2a6c03880430c76003c16883e501ba3c0c0ec9075216a0e84164838513ce364c64e836d06de27e42ce82670efe1f843f9817a812b000c021803f00b7000416883e5096e1eec56b403f80e2016c04f809502ae36143b380010006003c021805b013e02540ab85b900e20f94102870114da1b646c2825919ea05cc01f409580b6027c038809514da41cc0ec90750f1a30042c190b5074e0fec779880707f90256001809f00e202542fc8c9701fa3a5a04ac0010db2010c00183e500b6027c038863b127e325c2318095057e0694138878d22262d4c38b89230532240a04fc003001e010c02d80c1013e2e340388ab5086e03940698c9302b903960018b930085027e021800f00b6000c0608071156a42145c98463013e23f44b28931122223a437e83850df60b24539836f0b06209204fca691761017e3e38a470a81016e03880e510fa1b6400080e5013e01c4021800307ca017c2318e97012a09c43cc87970e06393c2ef875b19ea01c44758d4b00b5017e00080e50086000c1f2809f00e23cac086878d04b2081402f876702e701c467a88eb114637d414d8d2902b32a3402d410d8002003c072804300060f942518f2b05ee027c038866f0f1e139c2df893d11e2223c3818cf50fca22e449089111036004c14d83a31809039600080030086344435d8219005a020c007807107ca2e4c5e387c70a81027e072809f00e221f2072c09f00e2000c64b84631d2e00040018043192e01c431d800f07ca089427d817308aa1e5c23d870b0dda061434886631e99027e00080030086003c35d82190182344401680830ade1154725820a80e301c4086809f0086003c0018159055600040038a9b05a2076483a8f0301ca0f9416483a50f1e09641c7818f0dee247445a892d0f521f942a38d8318a221543fd877f0ab61c4c0c6843902f10566086809f07e6003c0ac81dd02ae361412c81e503fe1b6437b8f0301ca063e0c7824e83ff0004003800f0086000c1f285830b72361412c8547012a1c043d48cf510aa1f9445c892111d21fec2bd8ac10592360c62884390a2a1c4c0c6817982f21f4a0f2d033047105e60bc8c7683bb0564114807082b3003c04f8003021a01d4045809f2011039625d86f7202501d60008157127e383c02c8d83097633d481940718002043404f83f30006010c31d800f0aea039454d80a50f1e0b4412c83e504720e3c0a9807103b23c0c164807502b2063c37b851f123a22d40ee892c831f247c4b1818f125d056601186f718060b1a0a9cc7f000103960ac809f127e0434021864f01ca317c0a981d920ea3c0c8448b51184617644c6812110be1c3a072c09f001e04342ba815907e608c449f8003008618ec36c8095034a1e34478800f19d62a9c5fe80e511bd06963c78fcd212626341db82c90e1632c20acc00f013e000c1f9810d0aea08c40459008821b056400182d3013e069408641bb80020f8c332866b0ade159c86c890505d6131c107410d800205640218003021a18ec4f481bb03ca00020ddc0010006010c31d8159021a27a404f83e5153617e40ff907303760f8c22e902f1e06039483a41bb800243640dd8c0718e6241417584c5041f105c43841ff800218ec4f482250c9a05cc01684d1037608cc5d686850831079672581bb0add076638086fb12c505660008003008618ec007809f07ca0564168900901bb037439f86ed030a07fa0acc159013e0fcc0704159801e027c021800320120004112815902e606ec4dc8e4b0d0a020c3d1841882e70004482856e82b3000431d866712da03ec0d590d922a63a2a0a2c9130d7222a2082c8b90d72248204fc0010006010c35d8c8f013e041208cc6bb0c76199484281d8813f019c35d863b0f0a1ef4215809f02890416001800f0086030408c86bb020a1d5c1f9863b0cde199421b81730f8228cc0ac81e501a62e34649823681a7139c2dc878d125a24c44778d0b11b21bf416480d283cb00041a2829e82e715d40528cc3015104660828003001e010c06086bb07e618ec3328437210a07640f281730f1e0e3c5c9893b11b624fc65987d5076e2ffc16486dd100a04620b9c6bb0c76199484281d91af241543c6817321260edc4c682c9211905ce00086bb0c761994842878902e6383c043830f23520f9c09ac1350a3505ce03380210d7616440b941e5801e15d447788f91f9a1bec37e819c83b31aec31d866504321f0451985e902b2087c276802c833b001c6eb878e828b1e9c0f241058006003c02180011a221aec10c802d0106392c8a981051466057c1f6410580021aec10c8d11005a020c74540c58002344435d8219005a020c725819d05de38d42b540c18d7608643968c7118722b6462d8ddb1f021a42021c04321b502de2a28000812700043e083530182058415782b513a2104401e81330bd2031486a807d210d02260008345133243542f485e51ee9010e1348093016e022410e8011127e02dc04481d90eae1b644789095020a010c2de81c9111e240c49b88ab074e0e140a241f182a2) (q (ReplayFast.packedGroup 6 0x34001831b00761e245688b9500fe058404580b500ea14bc35e847708b2030a05ac5e509820c3a045d0431d9e032203fc003063600ec56884f10072033c006893d001a24fc26b805107e6038447887030116248c2c18bf9189500ee49f8039019e00ec02880b5001a01fc0c58539022a42dc4f28d32819f0004249802722a500ee0008039091e003449f87c30236124c015893d007623c408f8cf5156d00ee051800d00760aec00687c3127e000c18d83691ee5025e04b85ac8197226c1a088b680ff003449e40518002028c001831b00a22f545eb80cb0926033c03f8b930002003422e86d5008e15bc71691ae80ff00047b3807e819f000406580030636028c0288bd517ae124c22e91490002032c00180a300a201dc0a8807106362f545eb849307e6011406a40cb8146000c028800d23260d0437040c19c1e000205ac00d00ea02c608a90088147019c01c409f91b60cb4447406d800202f401ccdb5001b000c01c8323001a00e47bf8002801b0034033806d015e436a036c00d00ce000c18d90db0e5a0004361809f00da11d4348820105d901b615b86c315e601b40338001035a0bb204fc0010d863fbc4d88c5b18e102667ae800081131cdc298877080db00040ea8b12809f114c55a4039800600e418d800d1e8e0004361820903b63ea47d38c0b1d6e04cc75783711e1500e6000800d0f1203043e08999014600e435d80d70eda435439b8135137900e6051800d00060c6c06080b1009e01b400e80db0072022411081a306821c1c05a88a8807300043c481d300720f4428d8e7b0132112c23a8dd0809f028c006800306360304050804f0442027a060c93f001a2e4c00680b102a20fcc00180c100e2011404590da8183028c006815107e61d5c001831b0142013c06e80c10f320004058804f004216440678ad10f122e540658a791cb616ba065c0010ba2033c3c48b9515a20394065874d1d9e132c18740e58002085482184cb0b5d0306000800306362b441b88789073e2f944ee81e101821d3206ecca701a3011449340c188f213c4265843508ce022c26b88f10cfe27b2058c6c3022d028e12f800c802b440c45a400d801a005404dc323000500560068003002a3d1a00fc33d11510056006801f0002026c0f78015001a1d5c001831b014209940e28187127207dc49f80a3126e001c72486290e0a23c41d383851442245449186df1cb2110408e817106dd028e05188fe815724042bf88888147001c4758909120218a44e387050e0e160c72881d70ea22fe4002816f0f320474167409b801a00540008f3d003f2c340014015801a005400f40418dd61bb402484c9099e0d9c7f5401f9e8e000a00ac00d00060c6c00a801f038a026c34d8142803f0004006809b1dda1a0400f871b0286287449d401f8c521c1c3828e710e4a044405140158002003400180bd03922c04020400d80021d5c001801f015600340588bd4801b02ac00f87570006003400a80d303ed0056060801f000601dc05580150382036c07f8938801b000c00f80c100ee007405580150eae034400687a5038e0d0445988b103da228a006c0010f8237ec03f800d177612548178e0e8183000405580a11502088421380148157000400f8015000602ac5ea82630042024e0008a81012502ae000801f002a000c18d8999013e01dc055851701ba030481a870b13ca435206ec0030636027c0e080db03820c6c04f80f9199902ae001831b002a034405580c10165036e458834111290306000809f029e0abc15a8097005a283401e84c118920c3a055c0010b1201fc2b3856b08ae40ba04fc00113321f040b08cbb0c42025e2f28b9c803f00040018b91012e007c04f8b73015603fc78a40b18142098c54081f68157225c19688e2803f000400a8b91013e000415b87c11daa007c05880db0bd202aa04fc01500060c6c5b74097802a00045c882b7016501de45c8341113900563ab8015013e01dc327815100062f5406e8fd901420fcc8af8b51184624e43938e89195639bc3c5831b03ce287c04b408f85de000203bc00100063f645ea82630a2e24e48af80770656023c470409f800200540f78b91013e24fc03bc0771269027e00180c1110e0cb44694077800e24e4744815107e6000c05088f118461c9c5a887ed195620c4737834319060b241db8c9c805f011449f4015927e06fc49f8001005e0fcc3ab8003063600543278139013e01c474f88f100ee24ec37d809701a70d044554077800218f40cb82ef03be01da04fc001005e005409c81670b22008432783f30eae028406781950926135c4788935012f05446118b51012e176487680d2812f0dd43ca85c320b9005601780031e72025c03888f1013e0d0445980151161025e001831b21b603f401584c901ca1e0437586f116c2316c04b81fc81cb00ac5ca8b6116ce062401d80e481fb000408684d105da069c8a940e580023ecc305851b194a1d32017c935127e00045c882b700060c6c07280fd21b600bc014802b0992042c3c087ad1e35042e1e781210e620622017c001021a13442678fb305de1034761810b0f9a00ba090c62704ba00041e786270772146a086c0010c9a0bba07ec00101fa165c5be914881fb00042a284570ade2b34262864c81cb001c0f782f702a20fcc00180a1068620c44198835102623c45a88c230296) (ReplayFast.packedGroup 6 0x32443ab80a10072003c0454041915e1a9c4a6400f8002006c6488003002a00e405287c7135200ac363875701421e3c12c8c6f051e003c63585c116ee2a341d685dd1c1a1e5c636870b18c6012201cc0010f8e26a401c863d00e62afc04a8041042a25045b04039800200e431f864110e61cbc8e29138807300043638b1922ee00b4073807d1c9644e2015c001091e2c643b0401b8eae02840018039005601fc00d892112622edc2bd8ca700d9006e03f8015003600ac0288979007217e43ab80a100ee023400a80a10b7216fc2f985bd125223643838a8d0fae1f841d68a2910221e5c0a6826a80ff02b401c405180561d5c02881c9014201fc046cb8d0b4101fe0e48a82805700e400d801500060d8c241802b00fe02d4046895b122224c42a385b90e0e396404f870504a625842e987d7109e18a440584f90efe108c025408d802a027c04640b5800200e42c78e1680ff00ac00d800300fe072449f808d802a023479c890312721e3c1cb8259151a075c49b408d8b7217cc2de8929011a24aa051c93b12721c944a4409f81e6436a028c051007101fe04f800080a3000c24290da807300543ab80a100061f1c03f8051014602942ba828f21b600e449840a380fe00543e3800301460cc486d40b1920e029e63e88de8147000400d807f0da600540e487c7000639fc7418379025e188c3724051803601fc31580150eae029c05180750eae006c03f862b014e0144051c0150142256c45c891115fe028a053c01b00fe00543e381c904ee000436987c722921e2c667878306e616c4712813107ce14244ca40a392a61c146bc8931014e1c1c3c78e5904a61f843ee885d182a19640c88c270ab5027e360878906e2073404dc3db0809024e60f8000803700ac049801b00023cf411d401b812624fc00086cd003614fc2c784b3135610a40638265002a0c8c4818bbb11b612c430e83ad0ee204ec0be4093800200ac1aa8757014201fc0498953124216dc2c0828f1bde24c2049c07f005601c42ba80a5002a1f1c3ab80a10006436c1478039866200e2045c931014e329a03fc0010056307c3ab80a112d6086a03cc9150d5a24da03bc00321b601b655f895703d500ae00a806d005501d686d80238006008c039cabf17b5008e0018abf06fe255c1bd839f13ea0fbc3cb830f02661c2c011407188be0002036c93f00a3436c01dc003157e304400f4039830e15d448089291226249c128892b0e0e1c147288e6d1ce237e46e487628057436c0018abf17b6009e0018abf06fe255c1bd89f507de0c3c09986e700471ba4268809914b5007e0018abf06f60e7c1ed8799007a174403c40158002000c1a9801522de1ebc4d482ef0052085400f8a9b0c0e27841e6800b06f2055430f840c803f00041a982ef00b22a04013802b0386000400180151352008c00080270056000c00a89a915020d4c1f980a1127e1f0c052801f198e152c250402b80020d4c001801505de1ebc10a802b02c2303c33e90830ae200f2015c00106a6000c00a82ef0f5e08548b784c5135200ac176818308a610d449f87c309323b7c0aa8f97007a103c23c86952269009e0008015150202843ab813d03ee000400a8003135204f41a9916f05de1ebc10a8453156a00ac17681830f061e2c00087af06a60bbc4d4916f00560bb40c1821508a6131421a9163159e11fa011c39104c6008a00fc00106a60f1c207861f22c500566da80010006005430387571502028400f8021004e00e410d809280731d5c1f990db001a329c06e8930804f0004011ca811719007e0008003002a0d4c13183c721b62d7c5938e66802b00040018a8106a602840398b6f002a0adc4f083cd0f7a3b3200ac9230aea1d5c86d8ca7001b000c55f837b127e0e7c2c68798800700040018015001a1a1c7bd80bd0071003600180151e8e00044d48015001a2a6c0018023004e00ec720801e8077000c0118015039225e2011c003002a008c013834f0dfe3da2011c0010142008c79e8051171a01b400a800d1536093c0d18e05007617ca036c001004602fc00640518002003401183051e7a005407b8a9a80773bc41094023802a003454d80270445005600180150046034c447402380460054006800304563dfa011c015001a000c0118377004e014437f82448047000401d80a1002a0fcc0068a9b000601b41318075004615d43ab8ca680db003401d80a1002a0fcc013802305a2074201dc0010006020418d82ee802b019c001803b002a3c5400686ff00c62cd201dc00100e6003401d806d00060c6c0d882e3171a2a6c6278c931b6e248a036c00100e601b4050803b07e6003403882d30047003454d85751da6029401181090dfe1c043818c9b12321494572858304d901c60008073007600540068a9b00060c6c0d18b8d192603ac2998d8280db000400680111722436a01dc001002a000c01c85e3013d00e66da802780c6003200ac001017a00347148db4801b000c00680151e8d007e00f8900802b0034036809a801b003400180a30076032c0138bd5192e1bdc00a4027800200ec00180a300fe01c418d80391d3e00340658bd500ee33d405880010926009c0f18e0e80ff000c4438341114501c6001800d014600ec065807700e20504478403b8146000c01d8f7e80eb1b5c454405191ce0cac45b403b8072033c01480510146)))) (q (q (ReplayFast.packedGroup 6 0x64586401b83de006449c8903127e00d449b4019a1b6000c06d8007011a0adc08880b70236050c0a0813108a2131c5b384350f162c2c41080b3002b2c7c065400f8006001c03680db16c62afc05b802d06f6020c77140078032003c04086ff0052001c49b801b2011001e01480810dfe008400c80070bf20054050893711b600fc7a089031156236c6fa829b075a1aa2014c00300321e240288135001e055409d8b97201100860408007015a003c00a8077004225e40018a9b003217e405087010e06248c0148911115a41cc72c829b09fa1f5c08780ed10220dec0a68aca805302040078015000e008400c85f90006240c80488db075a37d427e810f1ac5008600c8b930006038400cc019001e01ec3554019802a028403b808b00fa25e40488c930102008437b87010e0622ac3c780930052236c48189390af6396400c40938116248a048c07d1536020449f801511b63024481407d81160554001813b09ae01f40408703002e24fc4918081002a003c7b58f73182e240a03ec1550276001c0078015153600cc3e2907300fa163c22c853902ae13bc30d84c50b5203cc0b5408b80ee0554003800f19221b5404086f7127603ec121407780ee055203dc07700e3299409b406b951a024200cc019150d008600a8979000e17e400780a10b7216f42df85f30f1a24bc454870305361f5c40881f2800f00840038c9302a20294007806a8037054c49f4007810201c40a88015153624fc010807b00361e3c12c8e4f126a378c0ba8007072e2402040c00f127901c601090ec800f054403d80151206313400388da80430054007807b00e202040108ce3127e3d8458d84650eb23c9a038c003002a003c010807b00e22e6c3218dc502663a0c755812e8103000c04580810ad615bc22a81e7021a02ec499408b802a01ec038800301262a6c04081330ade3a0c667812f0c320dca03dc11f03920404052800300421e24028800f002a1f240ae893f02a2022c0478f61163601641cf870b0f26360c8228f5500f5047e0e4810119260294007801500061f240ae893f1aae326a080c0211726000c01080e18f12014400784fd173501461ed80e08043003c0a8805100420294649806b927a1e3c38086f70e06248c014c0a10aba040401287e510b21fec389806a804300840288151002a003c54d893f0036240c1d68f72804301440a88015001e1f24050800302ba24fc49a8021049e2c6c3ac8e9a8043005400780510116055409d80bd023e00a422984590042164436a8d3901ca03ca08fc00f002a000c3e4815d127e3dcc1cf8155017a04ec0ab9009023e022c6b68ab706221a543a6415d87ba1e1c34b8c5501c22e7a028c151002a003c0e4807100a2055449a8c91002a003c2db878f04b224f44818939132e1c045094155801e36d2028ca9b127e1e2c1d990d08037005400788d511be239c46c90931bc61c0c6fa8e5902e9001e0508327075a1e5c0038bf0801f003c00180510f7602b414e8781002a006c54d87570142086c0aa8b8c80a3003c54d87570142054410d8003003601dc0078011025a0204028842b1efa29ec05c4051927224d40078a9b000600440968015003601dc0a88c9111b624ec31885170b6e1bec3c786fd1156240c4fd805080032244000415787c600020aac2890001053e4a2800082972c54000414389c600020a0cacd000104f6555800082771d8400041398e92000209ac371000104ce73f800082633bec0004129943a0002003c00704e5048635a8000823f123c000411d8326000208dcbf50001045e0948000822b2f1c0004111904e0002086ce4b0001042e6b4800081ff3dbc00040fb81f6000207ece2d000103e64d7800081ef436400040f3842a000205ec0bd000103be5d1800080df001c03740eb93d20002072cc8f00010386202800081bb37cc00040db848e000206bcb2f000103567a6800081a7001c79a40cf97ae0002065c7f7000103261a280008107020c000408181020002063c2ed0001030e003819e817f001c0cd40b985e60002035c00700d502d61758000814706cc000409f8356000204dc1b1000102361a8800081170d2400040519fee2a4c38e844c8037018c007c93f0002003c001801b00ee00543ab80a100a21a6428b82190116026c6478b8d04362ad403689bf162d022e00d8077001e014428b863b0d3208640464051801e000c00d80150eae0284028808b013e07dc04dc001013602045e3409b80021aec31d83490f120bb404d8a40813f000400d808b0c761aec8bb800f00ee023600a805e8117006c03b808b0f16287c05c893a81170004028800f0eae028410340518002003c001801b00ee0054028863b0d7645dc61c8ab500be06ac056908500da2c5c19d82a880a3003c00d801500a217e403e878b1206287c03f407d800200542fc82f70ec200cc03e807f80fe1e5c834893880ff24e41d883af122a41a449d87950f3e21a203ec00306c606a4485405180360054028878b143e4342028c001001e006c03b8021002a0d243b0802909ae01440e485911a72016401d8151124624d42e1855d12761bf43bc80a280ef26a40004039800218f46a080fb131d00ae45486a71255003e49f80010006006c007853f1352005401586c70071014600a89028073236c48183ad0f2e1c2c3b8825b01dd003e00d80150006) (ReplayFast.packedGroup 6 0x2e40c680071112229447f8ac7037a03bc349919d041a15ba028c03300320fcc035807d004b014437b802480a301444974025800e000c1b18963113224b4380802480fb01ac00283f30066001c5dc875700fa248a035c005003e0064804800300ce0df2019c93f0066007c002801900d600145c9808a814317e4481893b1862001c44788db00fe0eb46b1408b800e0014001803f000101ae5c98a510073001c35d814f1a2208641af80cf005900ce0198019201100ce019801f000a001c01c8061824e046201cc01f00660fcc00c893b0df6001c0028bb900060d8c49190ed0dfa2ad421b819c8067007c0028019167a03148044019803224fa012cd85001a034a00cc005003e000c00c8025006601ac49e8c710d7604a43968061030a2b6401c83d90d2101ae48180459b820112030c0bd0f1218ec35d872d0e562b641ec868c8067001400f8019004a240c6e08033127a0116381806a8067325c35d806101f2020c08a4025800e2ee40018025172600fc1af8097008a00cc01680e70061011649e89031bea1c0c49a8d471cda0bf40a38174804b18ec35d812900da1f1c0814019800a007c001800717720d8c1f98025004e006449e8701008a022c4914045803e00640028003004a0fcc0038bb9008a24d4013893d1ed61c04033864f0aa22cf4050839f111e1e5c3cc87190bbe22ac48a87d90026212c3ac844881430de41bd80df164e019c31d81bb0dd611540748fb0804f019c31d8c710d761cb40c28ad915921bac3488b651306134a00fc01f2012001401390a28117361412c80cc80bb16e46c2822f198501460038b9900f9009e00f9009127e0014028802705ee007c49c89031cb2392449e87010e061c440cc89d6804f007c804893f124624e400f800500a2240c0018e4900ba009c6e0893d0e06056202ec05d0116024202ec005000e2eaa028c06700a9007e00f805100ba24fc481893b127230c472c863113961c941d887ee803f001449f801f214502260378d82803f0144003905b0112396400f85b91b0a24e44308a8d198609647248c18803f0014001863d1a82007a044c05d120501fe003813f00df016409e40698aa2001c055807c80a3248c002814f00a2017449f807f00d233740448dc1127201bc49d4069800e240c58d806901e2318203fc005029e014402e80a10bf2337403f80888143240c49c809102a2022e0458934812f028c0634093945624c2045ce491d12052473683008113000c1b181cb121501be7248ee880d3225c44c8b291125014600289232146001431e81290db201743ab864f0006321c09c89030112370449c808b0bf224fc4308a8d1c921f9c3fe80911156245400981af00de024c3cb83f50f1e014403440938126392433987930b660a541fc81f50b7a1e3a049c7950f3219cc1fb85b28123001c447408b8f8e137c3858b1b127d022655f806d0f8e137c1bd83db16c1018600187c700c2137c51888de8103000c0038165018101f6001836300f716e42a38d85194e330c2f6807789ca034a02ec00500ce0fcc02e893f00060d8c23e407582d21e2c3c1812101fa15ba02ec00500ce428c02ac003006a001c07f80c9078e20840bf8d950621012e003800306c6227444b8249113100362a3857f0b7500160068005134e436a018c957012d009e50b829703d5009600180070f120324505400d801a36d200ccac90005003686d80070db200643d28025004e0014001800d00da12ba013c00700321e9436c800d004a0014011c40915a6008a00cc003000a190c39691a3001a006464b800706be000c5e281b7018d0066006800f000a1b643ab866f000e07bc56984091ef624dc0f8804d1206236c48a8707075a01546c98c59102e0b2c1668705017e16aa007c003001e009a006d0db000e00c43d280030db20034012806c801b1b6401883f30032003201dc37b054a420a018c03121b5005600180070d8602dc15b8089022e420c3e0801506f500c600180050c861cb48d18163178a420c08d8083097100a606a8787029500166da806321b636d436c80050052001c3d28025804a248a014c00d127e00ec03a4019800e15e401280d1126100160018019000a009c00389390052240c00e80770f1e09641cb8031000e0e1c49f805d009613942708aee80ef000c00c8005004e24e448185bd00bb24fc72481f50e0e24da028c25504ae3a52025ca8d03ad00c62c4853f023a2f145b0812b096100a6003887f0be9009e55f837f06f63a0c06a80c70612052a00cc0050006006401a878b1752006c5b0803d178a03dc0a5808f02363a0c5af86ef0a0a334a00dcb8b079608f200cd1631d0603fa002d0db0032001454d86d90022006c01380258a8e16e4001836300521e3c2ad8397072a360c27280250fae21644058d5b083a048a013c007173215fc8c8401b803200140088108800b436c6da805100321b640f780030eae006c002807300ee009a002c0070f4a000c1b18903192616e46c18d851272071c72c83950ab601742728fc11bd600943eb800502ee194442c880b006213fc0254077807624fa00dc007111a24044988929003624aa025c4bd0095014686d800700321e9449183f3005200346da403587922cda014c5470b72000c1b1878f0ab60964010c4e5019900666d390db170a006449e401b867e00d200cc0070036)) (q (ReplayFast.packedGroup 6 0xe0008017000e1d5c0098009001e2ee4001836307e6005403d8018802f004c006814500090056001800f001200440138b6d07e6004c002869901ca0864003801b2272039c397804f0225000600b801500060044009800d000e000200bc0050d32003c00482190c762c6401680f507e6005c0098c93000e003c5dc800306c6248c2dc855b00ee361200dc0070eae004c004800f177219bc05289910151005e0028699001e002410c863b163200b40098007001a0074001801901ce164c01d40158022003c00680090006009c0174013801e003400480050d32001c59e84a3002e023c008801f06bd00460048b93001f00347a48004801b003c6da800d001f00fc004400d80c6436c008800f001200342048ad30eae001c3d289031246223c583800b0025004686d800f00460022007c00d0022023400780af00110046004800d07e6001c3d281b90022436c3ab8409001219bc0d089348023000c16d8008801f000c00380c710f2023a006c015001e436c006800700120824204804d1ec2004448183ad01e2221200ac0790009004e48180a712a5004600680090412102402680b0801f003400790da801b0054004c003001a0014003801300e20044096801b0002004c002801b000e000c0068071002204b40048699002e04f200dc00d000a01c400885170006002434c800713c20f343de83790036021c05c810d01ae060458482af07d22c7430c401b800e000c66e8b1f0049004e0068a9b0012001404d801b002625dc014802a8027002403380132011006e0068a9b003616e42a380090006019c0038011025a053c3d280368037000c00680110012053c003809b000a1a6401a80b9010e0dec81e873b0a6a25c43b882b3227100360048005001a006c0388977013600a4010802b8a8e16e44db80b88043003400d8009000a01c401080030136001c01880b880530014004800712721a7c04240218012001400d8071013600344bb8057000e0fc42bc85c3017203640e7401b80360034004864f000a1d5c0198517005629fc01485b9005e008401c878f072e017201cc0050056001c49c857f036900860108004805f001434c8007000618f407d8b19012a350433382b9005a027c02180e3021600f41bd83db06bd00a600d8005006600340158517000e0024001803900821e9401780288083000c00286990c7a03ec55f807300da2c6404a8d410f8e0dec01682b9009202645c08f0e8073000c002802b0a2e00242e1804100da00e405c810d104600bc3974039800e000c018c087006100de037855c806b0014644892a806700cc004809b000a1a6405c866d00b210dc01a80370a8e158201bc009017a006c094800d012500d6019800d150500ce004800d0252026c0028699000e02e43368087162d00867f089608037001c00680050012000c033851700e2008401987a5005616e42a3808100360fcc1b1855d0096019466180770f1d00ce0018007049a00cc04e802f0e5e00c2019c15f04590086004800d0102006c002800300ce00ac28b807107e6001c1b180410af2170c3c78259005e00cc0108cc28067000c014c029021a02e439780a3227100a60018007010e00a441180c6805f18fc04a4029800a1a6402c80b51d4a158a00dc0050012000c033851700e21a6431e803501f607a458c80dd012a00b4085801b01c600f41bd8403008500360068013201200240028699029e145c22d856f002f020c07e80ea802700240028699000e18f407c8083027a02f40388c870a2d0036004800507e6019c038851719ba01040a8802f00e9002e00280030db201b42dc8ca71986361400684e50cae09646f5400987060016009800519c6002c0048013153600140038017027a01643d281c2802f004c00280170005002e0148009201200140a78003000a004c096800706be025c54d813d01aa020c04f800b10460f84029400b95360de41bd824100a600dc00540298012004c0028007000618f400880331d5204f4041804701f200b40518235012e09841088028806700240098011000a18f4754893d00262a6c0a880071ef61c044818dc10e0602443f0800511b624d403f85b70292147c1494009800a000c0338013079a0de4004861f006604b40fd4033879a278431e878302c61d143ce812517e500260018013079a0de44f08005000e00443de8009010e043405c80d7161206043db8f590c32184c81f400980261ef40088003079a0de44f08a9b000a001c0128107024a2c7c004800b07aa0a0c12080f701ad00962098f59056a2cc40c080b901062f2a00fc00300ce009c1be4019800e0182009c013000a001c00f806700322e4c5ea401f800a001c34380bd1ef50066001831b000e019c0638bd5078e20848b180551b2a45140c04013803200cc009801f20e60114012401f802601440198019000e001400f8bb90c9e1d5c01c8dc100ba24c42dc899080bb01f402e892c807301a4480401380a200cc00c8007000a007c3278b3d007200fc85a8dc1008a227445c896712420a6c51387010e06004c0fc816d0fca205406140459b82011403e896280732cf431d800700061aec0a78d11007208640168789010602e40c6806b113a22e44908ac7037a137434989bd161626d2035c6bb0432344401680f5167a00e43c4814f0c7601ac49d807d82b61f52035c02d0106) (q (ReplayFast.packedGroup 1 0x400b80070022003c5dc8089000200140068105000e004400b800f1772000c3ab801300160282009c00d0012003c0018001000a1a6410c863b00bd) (ReplayFast.packedGroup 0 0x200342cd80048003003c004805b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437428 : (runProg 6 (evenMask 217) (s2437428,get4 s2437428 0) p2437428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h43 h54 h58 h59 h60 h61 h64 h89 h94 h105 h107 h110 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R (R (R (R (R Z3209 u94 94) u110 110) u118 118) u122 122) u125 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437428 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,Z980,(R (R Z1613 u64 64) u160 160),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z463,Z4015,Z463,Z463⟩,(R u71 Z1150 71),(R (R Z1798 u67 67) u107 107),Z2625⟩,⟨⟨(R u6 Z650 6),Z4091,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1977 7),(R u62 (R u54 Z2767 54) 62)⟩,⟨(R u65 Z824 65),(R (R Z1480 u89 89) u125 125),(R u60 Z2240 60),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3519,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1003,(R u1 Z1650 1),(R Z2485 u110 110)⟩,⟨⟨Z527,Z4033,Z527,Z527⟩,(R Z1187 u8 8),Z1839,Z2653⟩,⟨⟨(R u7 Z704 7),Z4112,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 Z1379 60),Z2022,Z2820⟩,⟨Z872,Z1535,(R (R Z2299 u61 61) u173 173),Z3244⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3611,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1053 u69 69),Z1707,(R u121 Z2523 121)⟩,⟨⟨Z568,Z4051,Z568,Z568⟩,(R u57 Z1220 57),Z1880,Z2679⟩,⟨⟨Z746,Z4132,Z746,Z746⟩,(R u60 Z1395 60),(R Z2059 u72 72),Z2844⟩,⟨Z902,Z1555,Z2340,Z3310⟩⟩,⟨⟨⟨Z431,Z3746,Z431,Z431⟩,(R (R Z1105 u94 94) u118 118),(R Z1742 u66 66),Z2577⟩,⟨⟨Z610,Z4070,Z610,Z610⟩,(R (R Z1291 u58 58) u154 154),(R u54 (R u6 Z1921 6) 54),(R u54 Z2707 54)⟩,⟨⟨Z784,Z4157,Z784,Z784⟩,(R Z1427 u124 124),(R (R Z2142 u58 58) u170 170),Z2891⟩,⟨Z939,Z1576,(R Z2404 u43 43),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,Z986,Z1621,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z472 u66 66),Z4019,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1156 71),(R Z1820 u164 164),Z2632⟩,⟨⟨(R u70 Z664 70),Z4095,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1355,(R u71 Z1993 71),(R u54 Z2776 54)⟩,⟨(R u65 Z837 65),Z1487,Z2260,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3545,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1025 u5 5),(R u65 Z1670 65),(R u57 Z2490 57)⟩,⟨⟨(R Z548 u140 140),Z4037,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1193,Z1846,Z2657⟩,⟨⟨(R u71 Z720 71),Z4116,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1383,(R Z2034 u8 8),Z2829⟩,⟨Z878,Z1539,Z2317,Z3254⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1057,(R Z1718 u2 2),(R u121 Z2531 121)⟩,⟨⟨Z576,Z4056,Z576,Z576⟩,(R u57 Z1229 57),Z1886,Z2686⟩,⟨⟨Z758,Z4139,Z758,Z758⟩,Z1404,(R u57 Z2072 57),Z2849⟩,⟨Z913,Z1562,(R u62 Z2345 62),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z440,Z3754,Z440,Z440⟩,(R u7 Z1118 7),Z1746,(R Z2591 u122 122)⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1935 70),Z2745⟩,⟨(R Z790 u72 72),Z1431,(R (R Z2165 u105 105) u110 110),Z2903⟩,⟨(R Z948 u67 67),Z1582,Z2412,Z3378⟩⟩⟩,⟨⟨⟨⟨Z141,Z3472,Z141,Z141⟩,Z995,(R Z1636 u94 94),Z2469⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4023,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1170,Z1826,Z2643⟩,⟨⟨(R u7 Z688 7),Z4101,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1369 u89 89),(R u71 Z2000 71),Z2811⟩,⟨Z849,Z1492,(R (R Z2270 u107 107) u124 124),Z3211⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3581,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1035,(R u65 Z1682 65),(R u57 Z2499 57)⟩,⟨⟨Z554,Z4041,Z554,Z554⟩,Z1200,Z1850,Z2663⟩,⟨⟨(R u71 Z727 71),Z4122,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1387,Z2040,Z2835⟩,⟨Z886,Z1544,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3645,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1069 6),Z1724,(R u54 Z2547 54)⟩,⟨⟨Z580,Z4062,Z580,Z580⟩,(R u57 Z1235 57),Z1895,(R Z2695 u124 124)⟩,⟨⟨Z766,Z4143,Z766,Z766⟩,Z1412,Z2117,Z2855⟩,⟨Z925,Z1566,Z2382,Z3320⟩⟩,⟨⟨⟨Z448,Z3816,Z448,Z448⟩,(R u7 Z1127 7),(R Z1769 u3 3),Z2601⟩,⟨⟨(R Z627 u69 69),(R (R Z4080 u43 43) u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1319 u89 89) u122 122),Z1958,(R (R Z2751 u118 118) u125 125)⟩,⟨(R u1 Z800 1),(R (R Z1452 u61 61) u157 157),(R (R Z2169 u110 110) u122 122),(R Z2908 u118 118)⟩,⟨Z957,Z1586,Z2424,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3500,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z999,Z1640,Z2479⟩,⟨⟨Z512,Z4027,Z512,Z512⟩,Z1178,Z1832,Z2647⟩,⟨⟨(R u7 Z697 7),Z4106,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1374 u89 89),Z2005,Z2815⟩,⟨Z863,(R u62 Z1499 62),Z2276,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3602,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1043,Z1695,(R u57 Z2506 57)⟩,⟨⟨Z562,Z4047,Z562,Z562⟩,(R Z1210 u72 72),Z1869,(R u60 Z2667 60)⟩,⟨⟨Z735,(R (R Z4126 u43 43) u107 107),Z735,Z735⟩,(R u60 Z1391 60),Z2048,Z2839⟩,⟨(R Z895 u66 66),Z1549,(R u62 Z2335 62),(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z421,Z3670,Z421,Z421⟩,(R u54 (R u6 Z1077 6) 54),Z1731,(R u54 Z2560 54)⟩,⟨⟨(R Z601 u5 5),Z4066,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1275,(R u6 Z1912 6),Z2700⟩,⟨⟨Z775,Z4149,Z775,Z775⟩,(R Z1423 u124 124),Z2135,(R u54 Z2862 54)⟩,⟨Z931,Z1571,Z2390,Z3328⟩⟩,⟨⟨⟨Z454,Z3824,Z454,Z454⟩,(R u71 Z1142 71),Z1784,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z4085,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1339,(R u7 Z1971 7),(R u62 (R u54 Z2758 54) 62)⟩,⟨(R u1 Z808 1),(R (R (R Z1476 u89 89) u94 94) u125 125),Z2236,(R u57 Z2926 57)⟩,⟨(R Z976 u148 148),Z1601,Z2435,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,Z981,Z1618,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,(R u71 Z1152 71),Z1799,Z2627⟩,⟨⟨(R u6 Z651 6),(R (R Z4092 u43 43) u107 107),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1978 7),(R u62 (R u54 Z2768 54) 62)⟩,⟨(R u65 Z828 65),Z1482,Z2241,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3521,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1004,(R u1 Z1653 1),Z2486⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,(R Z1189 u8 8),Z1840,Z2654⟩,⟨⟨(R u7 Z706 7),(R (R Z4113 u43 43) u107 107),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1380,Z2025,Z2821⟩,⟨Z873,Z1536,(R (R Z2300 u61 61) u173 173),Z3245⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3613,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1054 u69 69),Z1710,(R u121 Z2525 121)⟩,⟨⟨Z569,Z4052,Z569,Z569⟩,(R u57 Z1223 57),Z1881,Z2680⟩,⟨⟨Z749,Z4133,Z749,Z749⟩,Z1396,(R Z2060 u72 72),Z2845⟩,⟨Z905,Z1558,(R u62 Z2341 62),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z433,Z3749,Z433,Z433⟩,Z1110,(R Z1743 u66 66),Z2583⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1923 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z786 u72 72),Z4158,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1428,(R (R Z2143 u58 58) u170 170),Z2892⟩,⟨Z942,Z1578,(R Z2408 u43 43),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,Z987,Z1622,Z2466⟩,⟨⟨Z474,Z4020,Z474,Z474⟩,Z1158,(R Z1823 u164 164),Z2637⟩,⟨⟨(R u70 Z670 70),Z4096,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1358,(R u71 Z1994 71),Z2806⟩,⟨(R Z840 u89 89),(R u62 Z1488 62),Z2262,(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3546,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1027 u5 5),(R u65 Z1673 65),(R u57 Z2493 57)⟩,⟨⟨(R Z550 u140 140),(R (R Z4038 u43 43) u107 107),(R Z550 u140 140),(R Z550 u140 140)⟩,Z1194,Z1847,(R u60 Z2658 60)⟩,⟨⟨(R u71 Z721 71),Z4117,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1384 60),(R Z2035 u8 8),Z2830⟩,⟨Z880,Z1540,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3255⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3641,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1060 6),Z1720,(R u121 Z2532 121)⟩,⟨⟨Z577,Z4057,Z577,Z577⟩,(R u57 Z1231 57),Z1889,Z2689⟩,⟨⟨(R Z760 u8 8),Z4140,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1406,(R u57 Z2074 57),Z2850⟩,⟨Z916,Z1563,(R u62 Z2346 62),Z3317⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3756,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1120 7),Z1749,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z619,Z4077,Z619,Z619⟩,Z1309,(R u70 Z1938 70),(R (R Z2747 u118 118) u125 125)⟩,⟨Z792,Z1434,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2904⟩,⟨(R Z949 u67 67),Z1583,Z2416,Z3380⟩⟩⟩,⟨⟨⟨⟨Z161,Z3473,Z161,Z161⟩,Z996,(R Z1637 u94 94),Z2470⟩,⟨⟨Z501,Z4024,Z501,Z501⟩,Z1172,Z1827,Z2644⟩,⟨⟨(R u7 Z691 7),Z4102,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1370 u89 89),(R u71 Z2002 71),Z2812⟩,⟨Z854,(R u62 Z1494 62),(R (R Z2272 u107 107) u124 124),Z3231⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3582,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1037,(R u65 Z1685 65),(R u57 Z2502 57)⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,Z1202,Z1851,(R u60 Z2664 60)⟩,⟨⟨(R u71 Z729 71),(R (R Z4123 u43 43) u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u60 Z1388 60),Z2042,Z2836⟩,⟨Z889,Z1545,(R (R Z2328 u105 105) u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3651,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1071 6),Z1725,(R u54 Z2548 54)⟩,⟨⟨Z590,Z4063,Z590,Z590⟩,Z1237,(R Z1900 u69 69),(R Z2697 u124 124)⟩,⟨⟨Z768,Z4146,Z768,Z768⟩,Z1413,Z2122,Z2857⟩,⟨Z926,Z1567,Z2384,Z3321⟩⟩,⟨⟨⟨Z450,Z3817,Z450,Z450⟩,(R u7 Z1129 7),Z1773,Z2613⟩,⟨⟨(R Z628 u69 69),Z4082,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R u7 Z1965 7),(R Z2752 u125 125)⟩,⟨(R u1 Z802 1),(R (R Z1453 u61 61) u157 157),Z2223,(R Z2909 u118 118)⟩,⟨Z958,Z1587,(R Z2430 u107 107),Z3386⟩⟩⟩,⟨⟨⟨⟨Z187,Z3501,Z187,Z187⟩,Z1000,(R u1 Z1644 1),(R Z2482 u110 110)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4028,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1181,Z1833,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z700 7),Z4107,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1375,Z2011,Z2817⟩,⟨(R Z866 u2 2),(R u62 Z1500 62),Z2280,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1045,Z1696,(R u121 Z2516 121)⟩,⟨⟨Z563,Z4048,Z563,Z563⟩,(R Z1212 u72 72),(R Z1874 u5 5),Z2674⟩,⟨⟨Z739,(R (R Z4127 u43 43) u107 107),Z739,Z739⟩,Z1392,Z2049,Z2840⟩,⟨(R Z896 u66 66),Z1550,Z2336,Z3298⟩⟩,⟨⟨⟨Z424,Z3689,Z424,Z424⟩,(R u70 Z1086 70),Z1733,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),(R (R Z4067 u43 43) u107 107),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1277,(R u54 (R u6 Z1915 6) 54),(R u54 Z2703 54)⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,(R Z1424 u124 124),(R (R Z2138 u58 58) u170 170),(R u54 Z2863 54)⟩,⟨Z933,Z1572,Z2392,Z3351⟩⟩,⟨⟨⟨Z457,Z3854,Z457,Z457⟩,(R u71 Z1144 71),(R (R Z1794 u67 67) u107 107),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z4086,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1973 7),(R u62 (R u54 Z2761 54) 62)⟩,⟨(R u1 Z811 1),(R (R (R Z1477 u89 89) u94 94) u125 125),(R u60 Z2237 60),(R u57 Z2927 57)⟩,⟨(R Z977 u148 148),(R (R Z1609 u64 64) u160 160),Z2439,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,Z984,Z1619,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z468 u66 66),Z4017,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1153 71),Z1800,Z2629⟩,⟨⟨(R u6 Z653 6),Z4093,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1353,(R u71 Z1988 71),(R u62 (R u54 Z2770 54) 62)⟩,⟨(R u65 Z830 65),(R u62 Z1485 62),(R u60 Z2242 60),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3522,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1019,(R u1 Z1655 1),(R Z2487 u110 110)⟩,⟨⟨Z538,Z4035,Z538,Z538⟩,Z1190,Z1841,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z714 71),Z4114,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1381,Z2028,Z2823⟩,⟨Z875,Z1537,(R (R Z2301 u61 61) u173 173),Z3246⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1055 u69 69),(R Z1715 u2 2),(R u121 Z2528 121)⟩,⟨⟨Z574,(R (R Z4053 u43 43) u107 107),Z574,Z574⟩,(R u57 Z1225 57),Z1883,Z2683⟩,⟨⟨Z751,Z4135,Z751,Z751⟩,Z1402,(R Z2061 u72 72),Z2846⟩,⟨Z907,Z1559,Z2342,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨Z434,Z3750,Z434,Z434⟩,(R u7 Z1113 7),(R Z1744 u66 66),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,(R (R Z1293 u58 58) u154 154),(R u54 (R u6 Z1924 6) 54),Z2738⟩,⟨⟨(R Z787 u72 72),Z4161,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1429,Z2158,Z2895⟩,⟨(R Z945 u67 67),Z1579,Z2410,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,Z990,(R Z1634 u94 94),Z2467⟩,⟨⟨Z477,Z4021,Z477,Z477⟩,Z1163,(R Z1824 u164 164),Z2641⟩,⟨⟨(R (R Z682 u94 94) u110 110),Z4097,(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,Z1365,(R u71 Z1997 71),Z2807⟩,⟨Z845,(R u62 Z1490 62),Z2264,(R u62 (R u54 Z3178 54) 62)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3550,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1032,(R u65 Z1676 65),(R u57 Z2496 57)⟩,⟨⟨(R Z552 u140 140),Z4039,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1196,Z1848,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z723 71),Z4118,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 Z1385 60),Z2038,Z2833⟩,⟨Z882,Z1541,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3256⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3642,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1063 6),Z1721,Z2537⟩,⟨⟨Z578,Z4058,Z578,Z578⟩,(R u57 Z1232 57),Z1890,Z2692⟩,⟨⟨(R Z761 u8 8),Z4141,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1407,(R u57 Z2081 57),Z2853⟩,⟨(R Z919 u3 3),Z1564,(R u62 Z2348 62),Z3318⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3757,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1122 7),Z1752,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z622,Z4078,Z622,Z622⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),(R u70 Z1944 70),(R (R Z2748 u118 118) u125 125)⟩,⟨(R u1 Z795 1),(R (R Z1450 u61 61) u157 157),(R (R Z2167 u105 105) u122 122),(R Z2906 u118 118)⟩,⟨(R Z950 u67 67),Z1584,Z2418,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3491,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z997,Z1638,Z2471⟩,⟨⟨Z503,Z4025,Z503,Z503⟩,Z1174,Z1828,Z2645⟩,⟨⟨(R u7 Z694 7),(R (R Z4103 u43 43) u107 107),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1371 u89 89),(R u71 Z2003 71),Z2813⟩,⟨Z856,(R u62 Z1496 62),(R (R Z2273 u107 107) u124 124),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3586,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1039,(R Z1687 u105 105),(R u57 Z2503 57)⟩,⟨⟨Z559,Z4043,Z559,Z559⟩,Z1204,Z1852,(R u60 Z2665 60)⟩,⟨⟨(R u71 Z730 71),(R (R Z4124 u43 43) u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1389,Z2043,Z2837⟩,⟨(R Z892 u66 66),Z1546,Z2330,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u54 (R u6 Z1073 6) 54),Z1727,Z2551⟩,⟨⟨Z596,Z4064,Z596,Z596⟩,Z1269,(R Z1901 u69 69),(R Z2698 u124 124)⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1415,Z2124,Z2858⟩,⟨Z928,Z1569,Z2385,Z3323⟩⟩,⟨⟨⟨Z451,Z3818,Z451,Z451⟩,(R u7 Z1130 7),Z1775,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z633,Z4083,Z633,Z633⟩,(R (R Z1321 u94 94) u122 122),(R u7 Z1967 7),(R u54 Z2754 54)⟩,⟨(R u1 Z804 1),(R (R Z1454 u61 61) u157 157),Z2234,Z2910⟩,⟨(R Z973 u148 148),Z1590,(R Z2433 u107 107),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3505,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1001,(R u1 Z1647 1),(R Z2483 u110 110)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4031,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1184 u8 8),Z1836,Z2651⟩,⟨⟨(R u7 Z701 7),Z4108,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1376,Z2016,Z2818⟩,⟨(R Z868 u2 2),Z1502,Z2283,Z3242⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3608,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1048,Z1701,(R u121 Z2519 121)⟩,⟨⟨Z565,Z4049,Z565,Z565⟩,(R Z1213 u72 72),(R Z1875 u5 5),Z2676⟩,⟨⟨Z742,(R (R Z4128 u43 43) u107 107),Z742,Z742⟩,(R u60 Z1393 60),Z2051,Z2841⟩,⟨Z898,Z1552,(R u62 Z2337 62),Z3299⟩⟩,⟨⟨⟨Z425,Z3690,Z425,Z425⟩,(R u70 Z1089 70),Z1736,Z2570⟩,⟨⟨Z607,Z4068,Z607,Z607⟩,Z1281,(R u6 Z1918 6),(R u54 Z2704 54)⟩,⟨⟨Z778,Z4153,Z778,Z778⟩,(R Z1425 u124 124),(R (R Z2140 u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨Z935,Z1573,Z2396,Z3352⟩⟩,⟨⟨⟨Z459,Z3866,Z459,Z459⟩,(R u71 Z1146 71),(R (R Z1796 u67 67) u107 107),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z4089,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1974 7),(R u62 (R u54 Z2762 54) 62)⟩,⟨(R Z814 u145 145),(R (R Z1478 u94 94) u125 125),Z2238,(R u57 Z2928 57)⟩,⟨Z978,(R (R Z1610 u64 64) u160 160),Z2440,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3443,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z985,Z1620,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z469 u66 66),Z4018,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1155 71),Z1806,Z2630⟩,⟨⟨(R u70 Z661 70),Z4094,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1354,(R u71 Z1991 71),(R u62 (R u54 Z2771 54) 62)⟩,⟨(R u65 Z834 65),Z1486,(R u60 Z2243 60),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3524,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1022,(R u1 Z1656 1),Z2488⟩,⟨⟨Z540,Z4036,Z540,Z540⟩,Z1191,Z1842,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z717 71),Z4115,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1382 60),(R Z2033 u8 8),Z2824⟩,⟨Z876,Z1538,(R (R Z2302 u61 61) u173 173),Z3247⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1056 u69 69),(R Z1716 u2 2),(R u121 Z2529 121)⟩,⟨⟨Z575,Z4055,Z575,Z575⟩,(R u57 Z1226 57),Z1884,Z2685⟩,⟨⟨Z755,Z4136,Z755,Z755⟩,Z1403,(R u57 Z2070 57),Z2847⟩,⟨Z911,Z1561,(R u62 Z2343 62),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z437,Z3752,Z437,Z437⟩,(R u7 Z1116 7),(R Z1745 u66 66),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z616,Z4073,Z616,Z616⟩,(R (R Z1294 u58 58) u154 154),(R u54 (R u6 Z1925 6) 54),Z2742⟩,⟨⟨(R Z789 u72 72),Z4164,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1430,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2902⟩,⟨(R Z947 u67 67),Z1581,Z2411,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3470,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z992,(R Z1635 u94 94),Z2468⟩,⟨⟨Z480,(R (R Z4022 u43 43) u107 107),Z480,Z480⟩,Z1168,(R Z1825 u164 164),Z2642⟩,⟨⟨Z686,Z4098,Z686,Z686⟩,Z1366,(R u71 Z1999 71),Z2808⟩,⟨Z847,(R u62 Z1491 62),Z2267,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3553,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1034,(R u65 Z1679 65),(R u57 Z2497 57)⟩,⟨⟨(R Z553 u140 140),Z4040,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1198,Z1849,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z726 71),Z4119,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1386,Z2039,Z2834⟩,⟨Z884,Z1543,(R (R Z2326 u110 110) u125 125),Z3257⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3644,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u54 (R u6 Z1067 6) 54),Z1722,Z2541⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,(R u57 Z1234 57),Z1892,(R Z2694 u124 124)⟩,⟨⟨(R Z763 u8 8),Z4142,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1409,(R u57 Z2083 57),Z2854⟩,⟨(R Z924 u3 3),Z1565,Z2351,Z3319⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3810,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1124 7),(R (R Z1768 u3 3) u43 43),Z2594⟩,⟨⟨Z625,Z4079,Z625,Z625⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R (R Z1952 u110 110) u118 118),(R (R Z2750 u118 118) u125 125)⟩,⟨(R u1 Z798 1),(R (R Z1451 u61 61) u157 157),(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2907 u118 118)⟩,⟨Z951,Z1585,Z2422,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3495,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z998,(R Z1639 u94 94),Z2478⟩,⟨⟨Z506,Z4026,Z506,Z506⟩,Z1176,Z1830,Z2646⟩,⟨⟨(R u7 Z695 7),Z4105,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1372 u89 89),(R u71 Z2004 71),Z2814⟩,⟨Z860,(R u62 Z1497 62),(R (R Z2274 u107 107) u124 124),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1041,Z1693,(R u57 Z2505 57)⟩,⟨⟨Z560,Z4044,Z560,Z560⟩,Z1207,Z1860,Z2666⟩,⟨⟨(R u71 Z732 71),(R (R Z4125 u43 43) u107 107),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u60 Z1390 60),Z2045,Z2838⟩,⟨(R Z894 u66 66),Z1547,(R u62 Z2332 62),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3663,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u54 (R u6 Z1076 6) 54),Z1730,(R u54 Z2553 54)⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,Z1272,Z1905,(R Z2699 u124 124)⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1418,Z2126,Z2859⟩,⟨Z929,Z1570,Z2386,Z3325⟩⟩,⟨⟨⟨Z453,Z3823,Z453,Z453⟩,(R u71 Z1139 71),Z1778,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z4084,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1322,(R u7 Z1968 7),(R u62 (R u54 Z2755 54) 62)⟩,⟨(R u1 Z806 1),Z1468,(R u60 Z2235 60),(R Z2911 u118 118)⟩,⟨(R Z975 u148 148),Z1595,(R Z2434 u107 107),Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3517,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1002,(R u1 Z1649 1),(R Z2484 u110 110)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4032,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1186 u8 8),Z1837,(R u60 Z2652 60)⟩,⟨⟨(R u7 Z703 7),Z4109,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1378,Z2019,Z2819⟩,⟨(R Z870 u2 2),Z1534,(R (R Z2297 u61 61) u173 173),Z3243⟩⟩,⟨⟨⟨Z368,Z3610,Z368,Z368⟩,(R Z1051 u69 69),Z1704,(R u121 Z2522 121)⟩,⟨⟨Z566,Z4050,Z566,Z566⟩,(R Z1214 u72 72),Z1879,Z2677⟩,⟨⟨Z745,(R (R Z4131 u43 43) u107 107),Z745,Z745⟩,(R u60 Z1394 60),Z2054,Z2843⟩,⟨Z900,Z1553,(R u62 Z2339 62),Z3300⟩⟩,⟨⟨⟨Z428,Z3696,Z428,Z428⟩,(R u70 Z1095 70),(R Z1741 u66 66),Z2571⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,Z1286,(R u6 Z1920 6),(R u54 Z2706 54)⟩,⟨⟨Z781,Z4154,Z781,Z781⟩,(R Z1426 u124 124),(R (R Z2141 u58 58) u170 170),Z2890⟩,⟨Z937,Z1575,Z2398,Z3353⟩⟩,⟨⟨⟨Z460,Z3868,Z460,Z460⟩,(R u71 Z1148 71),(R (R Z1797 u67 67) u107 107),Z2624⟩,⟨⟨(R u6 Z648 6),Z4090,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1976 7),(R u62 (R u54 Z2764 54) 62)⟩,⟨(R u65 Z821 65),(R (R (R Z1479 u89 89) u94 94) u125 125),(R u60 Z2239 60),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z979,(R (R Z1612 u64 64) u160 160),Z2444,Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437428 ok2437428)
