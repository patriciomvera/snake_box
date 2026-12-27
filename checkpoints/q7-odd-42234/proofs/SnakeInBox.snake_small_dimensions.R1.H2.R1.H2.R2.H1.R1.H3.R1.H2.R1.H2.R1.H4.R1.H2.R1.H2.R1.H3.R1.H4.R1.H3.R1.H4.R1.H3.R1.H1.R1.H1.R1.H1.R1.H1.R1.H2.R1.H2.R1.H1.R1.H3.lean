import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2441008 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 210015244632126) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 125354526933016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12027664488512367419458) (lf 105784551419033653416149022)) (node (node (lf 117110136316053) (lf 3277077) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 138551887888456) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 1603340847750594628)) (node (node (lf 4093911069) (lf 3440961) (lf 4093911069) (lf 4093911069)) (lf 136351858360472) (lf 1794263) (lf 59930565189677)) (node (node (lf 3422871587) (lf 3457381) (lf 3422871587) (lf 3422871587)) (lf 139650796044462) (lf 14832853147) (lf 1144045712696787118))) (node (node (node (lf 13423149193) (lf 141304359002337) (lf 13423149193) (lf 13423149193)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (lf 110514274869385) (lf 9371954918371161194702)) (node (node (lf 18143619768341) (lf 3178785) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 136353804124246) (lf 132503030849709) (lf 132503030849709)) (lf 5436465223) (lf 196819964149830)) (node (node (lf 8117414157133615939732) (lf 3424585) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 119311307415701) (lf 132507057873069)) (node (node (lf 10773348923201055662114) (lf 3162479) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1441184869865881632) (lf 68725718605853) (lf 132507192074449))) (node (node (node (lf 13825851550) (lf 3219847) (lf 13825851550) (lf 13825851550)) (node (lf 7315267629) (lf 139650057355316) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769480) (lf 123710025212113)) (node (node (lf 101715631349897) (lf 3457321) (lf 101715631349897) (lf 101715631349897)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (lf 14966972615) (lf 1117024664621449416)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (lf 4094074925) (lf 123709622509769) (lf 9298240007368015970476)) (node (node (lf 1368103) (lf 3375481) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 139103053766869) (lf 25233924152))) (node (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 9445746397716005126304)) (node (node (lf 102814874558611) (lf 3227955) (lf 102814874558611) (lf 102814874558611)) (lf 3825639465) (lf 132505178595533) (lf 131407546245323)) (node (node (lf 6509830169) (lf 3277149) (lf 6509830169) (lf 6509830169)) (lf 1135011022429913260) (lf 9150593986187843240136) (lf 69826438324303)) (node (node (lf 10920724715757726105608) (lf 3359103) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125907840344261) (lf 53332690034775) (lf 208915598770236)))) (node (node (node (node (lf 1335443) (lf 1720444884026638398) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117661167575234) (lf 140202833862875)) (node (node (lf 954862087519248530) (lf 3277079) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 1603340847750348836)) (node (node (lf 6241624093) (lf 3457347) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 1794195) (lf 62129722662989)) (node (node (lf 11476967587) (lf 3408231) (lf 11476967587) (lf 11476967587)) (lf 4228358193) (lf 122610245001371) (lf 62129856716849))) (node (node (node (lf 147339658756124) (lf 141304224751857) (lf 147339658756124) (lf 147339658756124)) (node (lf 129205167055019) (lf 1474612) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035269) (lf 9371950412022486253726)) (node (node (lf 10330428900450345598996) (lf 3178789) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 131953275027628) (lf 125358956118106) (lf 131953275027628) (lf 131953275027628)) (lf 6375989323) (lf 196819963920422)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 52232641372183) (lf 139104127639757)) (node (node (lf 125905424130211) (lf 3408241) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 68725987057741) (lf 141303419314353))) (node (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 90673421238059478307651620) (lf 1753174) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979623499) (lf 123710025179297)) (node (node (lf 7969822190145161576584) (lf 3195179) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 139653278580836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 1117024664621220008)) (node (node (lf 12819095703) (lf 3539285) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 119311441666201) (lf 7584211051)) (node (node (lf 3154436131) (lf 3473785) (lf 3154436131) (lf 3154436131)) (lf 55531042021443) (lf 123709890928845) (lf 141303956185305))) (node (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 7181475939)) (node (node (lf 120407194820755) (lf 3473717) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 123709085556937) (lf 130857723322570)) (node (node (lf 123705863954585) (lf 3318163) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 9150593986187843141784) (lf 110621361578709332567638062)) (node (node (lf 128104447402149) (lf 3473791) (lf 128104447402149) (lf 128104447402149)) (lf 1026932878649893058) (lf 53332690001999) (lf 141304224653533)))) (node (node (node (node (lf 1122313) (lf 140203773386943) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 102265856147496) (lf 58827831894059) (lf 58827831894059)) (lf 40136939708425) (lf 123710025162911)) (node (node (lf 47830836371475) (lf 3490073) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719401) (lf 136353669906516) (lf 3288719401) (lf 3288719401)) (lf 14832771277) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3227973) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 186923151433796) (lf 68726792429645)) (node (node (lf 29139809902627) (lf 3359083) (lf 29139809902627) (lf 29139809902627)) (lf 4228259873) (lf 53332555817045) (lf 13577312605488510795824))) (node (node (node (lf 13691617436) (lf 1157564759124410608) (lf 13691617436) (lf 13691617436)) (node (lf 1053944579064430763) (lf 117659824472116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595131529) (lf 53332689952801)) (node (node (lf 119307280507029) (lf 3326245) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 138553095848026) (lf 3557187603) (lf 3557187603)) (lf 7449862223) (lf 132506789388457)) (node (node (lf 6375596059) (lf 3293515) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 1540282755446259734) (lf 132507057823917)) (node (node (lf 99517413531813) (lf 3506545) (lf 99517413531813) (lf 99517413531813)) (lf 11880144576919061954627) (lf 105180088500219139439820828) (lf 8892402629997261095088))) (node (node (node (lf 10109040946669330530323) (lf 3482023) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 15906218155) (lf 1917034) (lf 15906218155) (lf 15906218155)) (lf 12175328513094859710530) (lf 123709890961569)) (node (node (lf 32437673615379) (lf 3326251) (lf 32437673615379) (lf 32437673615379)) (node (lf 101716973625493) (lf 139653681234026) (lf 101716973625493) (lf 101716973625493)) (lf 53331750395977) (lf 59930565173291)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 123709622493337) (lf 8523751535)) (node (node (lf 11678318759) (lf 3219847) (lf 11678318759) (lf 11678318759)) (lf 55531042086981) (lf 139103322218653) (lf 140754200363224))) (node (node (node (lf 10182836931263069331474) (lf 3244303) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 811075)) (node (node (lf 981871590655615122) (lf 3391803) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 1008921229322191048) (lf 130857655943338)) (node (node (lf 123156108132504) (lf 3440993) (lf 123156108132504) (lf 123156108132504)) (lf 8523341871) (lf 51133398212635) (lf 140203907735759)) (node (node (lf 101716705222821) (lf 98966247473176) (lf 101716705222821) (lf 101716705222821)) (lf 1630279) (lf 69825498701855) (lf 140754468831452)))) (node (node (node (node (lf 145140367032329) (lf 1153061708313116862) (lf 145140367032329) (lf 145140367032329)) (node (lf 96218878664867) (lf 119858042454056) (lf 96218878664867) (lf 96218878664867)) (lf 1477220814650114056) (lf 140202699612367)) (node (node (lf 86871620378770) (lf 3244315) (lf 86871620378770) (lf 86871620378770)) (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (lf 15906611405) (lf 129757741613220)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 1531274456545656852) (lf 110016824868412175078228012)) (node (node (lf 55528357437477) (lf 3178861) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969646010416) (lf 51133398294605) (lf 132507192107241))) (node (node (node (lf 148439304618014) (lf 1157563659344281824) (lf 148439304618014) (lf 148439304618014)) (node (lf 4094009387) (lf 128654940913716) (lf 4094009387) (lf 4094009387)) (lf 8560262142083443769540) (lf 12986944728738600452128)) (node (node (lf 119307817394325) (lf 3326247) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 136905372803273)) (node (node (lf 86441664369572614550798358) (lf 3211601) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504349) (lf 123709622509781) (lf 139104127590573)) (node (node (lf 810742502202319010) (lf 3473779) (lf 810742502202319010) (lf 810742502202319010)) (lf 13624729795) (lf 123709890977997) (lf 811059))) (node (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 2080894) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 141302345375905)) (node (node (lf 10404368998033204142098) (lf 3260721) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101167217803412) (lf 138555109113976) (lf 101167217803412) (lf 101167217803412)) (lf 12396644407632502292552) (lf 109411845445267746617638954)) (node (node (lf 6509830175) (lf 3391835) (lf 6509830175) (lf 6509830175)) (lf 139100906021021) (lf 136904298930377) (lf 69826572574767)) (node (node (lf 31338833174565) (lf 3441021) (lf 31338833174565) (lf 31338833174565)) (lf 125907571876035) (lf 8265136760400524181660) (lf 1153058409375531192))) (node (node (node (lf 99516339626131) (lf 3522835) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 1876069)) (node (node (lf 1946378261) (lf 3277119) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 1761493) (lf 62129722712141)) (node (node (lf 2885984291) (lf 3539297) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832476190) (lf 1558297154224209946) (lf 1144046262788374734)) (node (node (lf 128104447385737) (lf 116558433779736) (lf 128104447385737) (lf 128104447385737)) (lf 5302198343) (lf 69825364451407) (lf 1153060608667254972))))) (node (node (node (node (node (lf 548883) (lf 210015244501054) (lf 548883) (lf 548883)) (node (lf 8560081976655523119240) (lf 128653061865496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118210990497987) (lf 105785658228184424664121374)) (node (node (lf 117110136348821) (lf 3326229) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 139651399532616) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 1603340847750594596)) (node (node (lf 6241394717) (lf 3522881) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 1761475) (lf 68726792478797)) (node (node (lf 3422904355) (lf 3506533) (lf 3422904355) (lf 3422904355)) (lf 139650796044446) (lf 121510733373595) (lf 1974385))) (node (node (node (lf 368669) (lf 141304358969585) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 128107132035271) (lf 8265145767599913156766)) (node (node (lf 13745439023113) (lf 3211553) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 138552827412566) (lf 132503030849705) (lf 132503030849705)) (lf 6376005711) (lf 196819964149798)) (node (node (lf 1302559) (lf 3457353) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 121510330671253) (lf 139104127639781)) (node (node (lf 10773348927599370608674) (lf 3285391) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1597507) (lf 53332555767885) (lf 141303419347177))) (node (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 1523770) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443753096) (lf 141302345490653)) (node (node (lf 6789122479188201341064) (lf 3506473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782372) (lf 131956697071716) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 1117024664621449384)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (lf 4094074909) (lf 136904298930391) (lf 9298226494919463764140)) (node (node (lf 25841275035683) (lf 3408249) (lf 25841275035683) (lf 25841275035683)) (lf 55530236715075) (lf 121510733455517) (lf 25233924152))) (node (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 3375413) (lf 120407060603027) (lf 120407060603027)) (lf 3825639449) (lf 123709085573321) (lf 131407546245291)) (node (node (lf 10625756950164884652056) (lf 3342685) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1135011022429913244) (lf 8265118743802991411352) (lf 69826438324271)) (node (node (lf 10920724719606218145800) (lf 3383707) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125908377215173) (lf 53332690034767) (lf 208915598639164)))) (node (node (node (node (lf 1597587) (lf 141304358887647) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 117661570228418) (lf 123710025195679)) (node (node (lf 1237015) (lf 3375385) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 125358553464916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738507) (lf 130307766132933)) (node (node (lf 85837127663781805736280084) (lf 3490115) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064487963) (lf 981902380739608722) (lf 62129722662957)) (node (node (lf 11476983971) (lf 3424615) (lf 11476983971) (lf 11476983971)) (lf 4228358177) (lf 14698504347) (lf 62129722499121))) (node (node (node (lf 1417373) (lf 141304224751841) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (lf 114912455598217) (lf 1843297)) (node (node (lf 10330428896601853558792) (lf 3195173) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131953275011240) (lf 128657491050586) (lf 131953275011240) (lf 131953275011240)) (lf 7449731147) (lf 1612349146315407398)) (node (node (lf 6375612447) (lf 3195211) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 188022797295686) (lf 139104127639725)) (node (node (lf 99517413499043) (lf 3441009) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 68725987057693) (lf 132506789224625))) (node (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 1785946) (lf 11879686315) (lf 11879686315)) (lf 58829979639883) (lf 141302345490641)) (node (node (lf 7969822190145161560200) (lf 3244331) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 131957099724906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412361) (lf 1925227)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 136903762043033) (lf 69826572574827)) (node (node (lf 1324083581899038754) (lf 3506553) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 46734412161093) (lf 139103322218709) (lf 141303956185273))) (node (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (lf 1053962173263995074) (lf 6778806339)) (node (node (lf 120409073901723) (lf 3506485) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 132505178579145) (lf 130857723322538)) (node (node (lf 123705863938201) (lf 3342687) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 1794139) (lf 140203907735787)) (node (node (lf 101716705222823) (lf 3506559) (lf 101716705222823) (lf 101716705222823)) (lf 1026937276696404162) (lf 69825498701911) (lf 141304224653501)))) (node (node (node (node (lf 40134926082057) (lf 140754603065566) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 109962437656616) (lf 58827831861283) (lf 58827831861283)) (lf 44535120453641) (lf 140202833862863)) (node (node (lf 1252017190694215698) (lf 3522841) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 62125695688745) (lf 138552693194836) (lf 62125695688745) (lf 62125695688745)) (lf 15906513101) (lf 129757943210180)) (node (node (lf 14832345243) (lf 3342661) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 186923151433748) (lf 68726792429613)) (node (node (lf 55528088969251) (lf 3391851) (lf 55528088969251) (lf 55528088969251)) (lf 4094107697) (lf 53332555817037) (lf 13577312605488510795824))) (node (node (node (lf 385055) (lf 1157564759124410592) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 119858847760436) (lf 1417261) (lf 1417261)) (lf 128107668971721) (lf 53332555735073)) (node (node (lf 101715631349911) (lf 3162407) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840803) (lf 139652607492186) (lf 3959840803) (lf 3959840803)) (lf 14027448523) (lf 136904835899593)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 1540282755446259734) (lf 139104396091597)) (node (node (lf 125905692598437) (lf 3359091) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 105181121531399715726917660) (lf 9445818464107209818288))) (node (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 1966192) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063703115) (lf 141302345474257)) (node (node (lf 50031738740763) (lf 3522861) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 136355548954736) (lf 103915996881045) (lf 103915996881045)) (lf 62127843418185) (lf 61030076801067)) (node (node (lf 2214846493) (lf 3490135) (lf 2214846493) (lf 2214846493)) (lf 103916399665309) (lf 136903762026697) (lf 7584211023)) (node (node (lf 11678310562) (lf 3375485) (lf 11678310562) (lf 11678310562)) (lf 11953868503918762827842) (lf 139103053717709) (lf 140754200363192))) (node (node (node (lf 10182981046451145187346) (lf 3260687) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 811043)) (node (node (lf 981886983818403986) (lf 3440955) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279021593) (lf 1080978823360118984) (lf 1941613)) (node (node (lf 123156108116120) (lf 3473761) (lf 123156108116120) (lf 123156108116120)) (lf 8523341855) (lf 1558297154291458122) (lf 140203907735727)) (node (node (lf 128104984289445) (lf 1245208) (lf 128104984289445) (lf 128104984289445)) (lf 47833655337027) (lf 52232909938767) (lf 140754468831420)))) (node (node (node (node (lf 110512261243017) (lf 140203706269886) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 123156577386536) (lf 102816082665643) (lf 102816082665643)) (lf 1477224663142154248) (lf 140202699612319)) (node (node (lf 117657945956498) (lf 3277083) (lf 117657945956498) (lf 117657945956498)) (node (lf 7583703085) (lf 125358687682646) (lf 7583703085) (lf 7583703085)) (lf 8707854109071898132676) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 14564368581) (lf 132507057873125)) (node (node (lf 55528894308389) (lf 3195245) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969646010400) (lf 68725718605909) (lf 141303419363565))) (node (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 131953475846196) (lf 7315234859) (lf 7315234859)) (lf 7969930299079227113608) (lf 1585320401457250336)) (node (node (lf 101715094446217) (lf 3375401) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579237) (lf 136354475212896) (lf 31339638579237) (lf 31339638579237)) (lf 13893198023) (lf 136905372803241)) (node (node (lf 10805829787) (lf 3244369) (lf 10805829787) (lf 10805829787)) (lf 68723570860085) (lf 119311441764553) (lf 9298240007368016167116)) (node (node (lf 1026915284316102818) (lf 3506547) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1630403) (lf 139103322218715) (lf 24831082546))) (node (node (node (lf 1237139) (lf 3211529) (lf 1237139) (lf 1237139)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 129206375243971) (lf 9445746397716005191888)) (node (node (lf 10404369013426501156891) (lf 3309873) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103366241058964) (lf 139654620758136) (lf 103366241058964) (lf 103366241058964)) (lf 12396716465226540220488) (lf 13355938164705535279146)) (node (node (lf 2214830105) (lf 3440987) (lf 2214830105) (lf 2214830105)) (lf 139100905971885) (lf 123709622395033) (lf 8523735147)) (node (node (lf 22542605918217) (lf 3473789) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 9298167940976811344028) (lf 2072701))) (node (node (node (lf 117110136283283) (lf 3178773) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 128656283091016) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 59930162520133)) (node (node (lf 4093878299) (lf 3350935) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 1794261) (lf 62129722712109)) (node (node (lf 3422855203) (lf 3375461) (lf 3422855203) (lf 3422855203)) (lf 140200551866543) (lf 122610379350219) (lf 1144046262788374702)) (node (node (lf 101716705222793) (lf 117657945423896) (lf 101716705222793) (lf 101716705222793)) (lf 5839069255) (lf 69825364451359) (lf 2089087))))) (node (node (node (node (node (lf 548899) (lf 1720444884026638398) (lf 548899) (lf 548899)) (node (lf 8560118005452542083208) (lf 131951596797976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 954848893111279762) (lf 3211543) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819226791) (lf 117661971955796) (lf 12819226791) (lf 12819226791)) (lf 100344827939109294114947140) (lf 1603336999258325028)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 1761427) (lf 68726792478765)) (node (node (lf 6644129827) (lf 3539301) (lf 6644129827) (lf 6644129827)) (lf 139650795946142) (lf 14967070923) (lf 62129856946257))) (node (node (node (lf 630813) (lf 141304358969569) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906183) (lf 9371954918371161194654)) (node (node (lf 18143619768329) (lf 3277089) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 139652339056726) (lf 132503030833321) (lf 132503030833321)) (lf 7449747535) (lf 1612349146315407398)) (node (node (lf 2214846491) (lf 3490121) (lf 2214846491) (lf 2214846491)) (lf 104466222637210) (lf 990910679573102740) (lf 130307900350669)) (node (node (lf 95119098552483) (lf 3309935) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 68725987057749) (lf 132507057856721))) (node (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 1638472) (lf 7315234853) (lf 7315234853)) (lf 1663051) (lf 123710025179345)) (node (node (lf 7969714099905612644488) (lf 3522857) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782356) (lf 136354743648356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040845519) (lf 1080992018976014504)) (node (node (lf 12819095707) (lf 3473749) (lf 12819095707) (lf 12819095707)) (lf 8389107765) (lf 123709622509721) (lf 9298240007367613317292)) (node (node (lf 2751782947) (lf 3424633) (lf 2751782947) (lf 2751782947)) (lf 46734412128323) (lf 139103053766861) (lf 25233924152))) (node (node (node (lf 46731190509587) (lf 3244301) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 9445746396616225063072)) (node (node (lf 120409073885339) (lf 3391797) (lf 120409073885339) (lf 120409073885339)) (lf 8120639541) (lf 132505178595529) (lf 130307900137643)) (node (node (lf 88521357631641) (lf 3162463) (lf 88521357631641) (lf 88521357631641)) (lf 1135011022429847708) (lf 9150593986187843240088) (lf 8523735119)) (node (node (lf 10920724719606218129416) (lf 3408255) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125908377247941) (lf 69825498701915) (lf 1711436585126035516)))) (node (node (node (node (lf 1597603) (lf 141304358887615) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 98967321215016) (lf 58827026571307) (lf 58827026571307)) (lf 1646665) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 130307766132901)) (node (node (lf 10805813403) (lf 3178821) (lf 10805813403) (lf 10805813403)) (lf 32439015923739) (lf 1744981) (lf 68727060930637)) (node (node (lf 93469629776035) (lf 3457383) (lf 93469629776035) (lf 93469629776035)) (lf 4228325425) (lf 999920078253801626) (lf 1657386792662171728))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 109963242962996) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906181) (lf 53332690051153)) (node (node (lf 10330428900450345598984) (lf 3227941) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959857203) (lf 131956025983066) (lf 3959857203) (lf 3959857203)) (lf 6375989319) (lf 136905372803301)) (node (node (lf 2080595991) (lf 3244363) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 188022797295638) (lf 139104396091621)) (node (node (lf 125905692565667) (lf 3457393) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 68725718556749) (lf 9445818464107210014928))) (node (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 1835104) (lf 11611234469) (lf 11611234469)) (lf 58829979607107) (lf 141302345490593)) (node (node (lf 1269787) (lf 3260715) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 136355146301546) (lf 103916265447589) (lf 103916265447589)) (lf 62127843434569) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 123709622493385) (lf 62129856929871)) (node (node (lf 96218610196643) (lf 3539321) (lf 96218610196643) (lf 96218610196643)) (lf 55530505183301) (lf 123709890928797) (lf 141303956054201))) (node (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 138550948364346) (lf 4228243499) (lf 4228243499)) (lf 1053962173398212802) (lf 6778806307)) (node (node (lf 120409073868947) (lf 3522869) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 132506252353741) (lf 1071986469458493610)) (node (node (lf 88521290514584) (lf 3375457) (lf 88521290514584) (lf 88521290514584)) (lf 4228341791) (lf 52233044189259) (lf 132507192090831)) (node (node (lf 128105521160359) (lf 3539327) (lf 128105521160359) (lf 128105521160359)) (lf 1026937276964839618) (lf 53332690001951) (lf 141304224522429)))) (node (node (node (node (lf 145138219417609) (lf 140754603065534) (lf 145138219417609) (lf 145138219417609)) (node (lf 10994520702001000833058) (lf 116559507521576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120437257) (lf 140202833862815)) (node (node (lf 1252047977422446610) (lf 3162395) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 7583703087) (lf 139652204838996) (lf 7583703087) (lf 7583703087)) (lf 14832738501) (lf 129757943210148)) (node (node (lf 10805813397) (lf 3162439) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 186922681532436) (lf 110016382146554406048989228)) (node (node (lf 55528894275619) (lf 3441003) (lf 55528894275619) (lf 55528894275619)) (lf 4094107681) (lf 68725987057755) (lf 1657386792661942320))) (node (node (node (lf 647199) (lf 1157564759124345056) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 123157382692916) (lf 3288703019) (lf 3288703019)) (lf 119311039013001) (lf 1585320401457348688)) (node (node (lf 88520954912905) (lf 3227943) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 125359358771296) (lf 3959840787) (lf 3959840787)) (lf 14027448519) (lf 136904835899561)) (node (node (lf 6375596055) (lf 3391821) (lf 6375596055) (lf 6375596055)) (lf 8389107771) (lf 14967054551) (lf 139104396091565)) (node (node (lf 125906229469349) (lf 3391859) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 105181121531399715324264476) (lf 9445818464106941382832))) (node (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 2031736) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 123709622460577)) (node (node (lf 50031738707987) (lf 3178801) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442524836) (lf 138554572243056) (lf 103366442524836) (lf 103366442524836)) (lf 62128917192781) (lf 13355938164705535475786)) (node (node (lf 2214846489) (lf 3539287) (lf 2214846489) (lf 2214846489)) (lf 139100906021045) (lf 119311307448473) (lf 7584210991)) (node (node (lf 1384489) (lf 3391869) (lf 1384489) (lf 1384489)) (lf 11953940561512800755778) (lf 139103053717661) (lf 140754200232120))) (node (node (node (lf 10182981059645553156114) (lf 3293455) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (lf 6241755211) (lf 7181459523)) (node (node (lf 1286173) (lf 3522875) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 1080987069898670284) (lf 62129722712165)) (node (node (lf 1335331) (lf 3490145) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 1558297154291458074) (lf 140203773485263)) (node (node (lf 101716168319113) (lf 102264782405656) (lf 101716168319113) (lf 101716168319113)) (lf 4899528771) (lf 69825364451415) (lf 140754468700348)))) (node (node (node (node (lf 11275534473) (lf 141304359002361) (lf 11275534473) (lf 11275534473)) (node (lf 129204361732267) (lf 125355600674856) (lf 129204361732267) (lf 129204361732267)) (lf 1477224663142137864) (lf 140202699579599)) (node (node (lf 117658348609682) (lf 3490077) (lf 117658348609682) (lf 117658348609682)) (node (lf 7583703081) (lf 128657222615126) (lf 7583703081) (lf 7583703081)) (lf 1695823) (lf 7449894983)) (node (node (lf 14832345237) (lf 3375433) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 14832804037) (lf 139104396091627)) (node (node (lf 55528894341157) (lf 3309933) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969645944864) (lf 51133398294557) (lf 132507192107217))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 136351522422836) (lf 3288703013) (lf 3288703013)) (lf 8560226109437932765320) (lf 1585320401323032608)) (node (node (lf 119307280490633) (lf 3408169) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834789) (lf 138553498501216) (lf 33538661834789) (lf 33538661834789)) (lf 14966972619) (lf 132506789159081)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 136903762043093) (lf 9298240007368016167084)) (node (node (lf 1026919682631049378) (lf 3539315) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1663171) (lf 123709890977949) (lf 2039929))) (node (node (node (lf 1269907) (lf 3227913) (lf 1269907) (lf 1269907)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 129207314784459) (lf 8302034753247350751392)) (node (node (lf 102815008792731) (lf 3162419) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 139654889193596) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396716473473078771788) (lf 13355929156955920744490)) (node (node (lf 53328528777241) (lf 3490139) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 136904298930329) (lf 7449960527)) (node (node (lf 31339370061863) (lf 3506557) (lf 31339370061863) (lf 31339370061863)) (lf 125908377182403) (lf 9298167940976408625308) (lf 68726792364093))) (node (node (node (lf 99516339658901) (lf 3195157) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 131954818023496) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 59930162520101)) (node (node (lf 6241361947) (lf 3375425) (lf 6241361947) (lf 6241361947)) (lf 101716906541208) (lf 1745091) (lf 68726792478821)) (node (node (lf 6644080675) (lf 3391845) (lf 6644080675) (lf 6644080675)) (lf 140200551866527) (lf 122610379350171) (lf 1080995317913600174)) (node (node (lf 128105521225897) (lf 119856968712216) (lf 128105521225897) (lf 128105521225897)) (lf 5839052867) (lf 69825364418639) (lf 69826438225983))))) (node (node (node (node (node (lf 141841429446674) (lf 1720444884026638398) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123400) (lf 136349643374616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113263121064130) (lf 123710025195727)) (node (node (lf 954862087250813074) (lf 3227927) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 13134568224772871192612)) (node (node (lf 6241361941) (lf 3391811) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 1794243) (lf 68727060930661)) (node (node (lf 11208532131) (lf 3359079) (lf 11208532131) (lf 11208532131)) (lf 4228358201) (lf 14967070875) (lf 62129856946225))) (node (node (node (lf 630829) (lf 141304358904033) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 139649252048936) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013061) (lf 9371954918370892693662)) (node (node (lf 18143619751945) (lf 3293473) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318457409704) (lf 123159932829786) (lf 97318457409704) (lf 97318457409704)) (lf 5302214727) (lf 196819158614054)) (node (node (lf 2214846487) (lf 3539273) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 1761367) (lf 130307900350637)) (node (node (lf 99517145063587) (lf 3375473) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 53332555767837) (lf 141303419314385))) (node (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 1736788) (lf 7315365933) (lf 7315365933)) (lf 43435877294147) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3162411) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 138553766936676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8781650092566125297862) (lf 1117020815994978472)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 136903762043081) (lf 1957999)) (node (node (lf 3154452519) (lf 3449251) (lf 3154452519) (lf 3154452519)) (lf 55530505150531) (lf 139103053766813) (lf 25233924152))) (node (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 128655343566906) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 827491)) (node (node (lf 102815008776339) (lf 3424565) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 132506252353743) (lf 131407411765419)) (node (node (lf 123705863954589) (lf 3211615) (lf 123705863954589) (lf 123705863954589)) (lf 1135011022027194524) (lf 9150562459341049888920) (lf 8523735087)) (node (node (lf 101716168335525) (lf 3441023) (lf 101716168335525) (lf 101716168335525)) (lf 954875284611965122) (lf 53332690034719) (lf 1711436585126035516)))) (node (node (node (node (lf 13020446866) (lf 141304358756543) (lf 13020446866) (lf 13020446866)) (node (lf 58827831877675) (lf 1376296) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 140202833862871)) (node (node (lf 47830836387863) (lf 3424537) (lf 47830836387863) (lf 47830836387863)) (node (lf 26941189365801) (lf 131955623329876) (lf 26941189365801) (lf 26941189365801)) (lf 14027432133) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3195205) (lf 10537361557) (lf 10537361557)) (lf 94902964506261946789871642) (lf 51132995510293) (lf 68727060930605)) (node (node (lf 1351717) (lf 3506535) (lf 1351717) (lf 1351717)) (lf 4228325409) (lf 1810525) (lf 1657386792662171696))) (node (node (node (lf 1679533) (lf 141303956250849) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 116560312827956) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502109321) (lf 53332690051105)) (node (node (lf 10330428900450345582600) (lf 3309861) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187619) (lf 136354072559706) (lf 3557187619) (lf 3557187619)) (lf 7449731143) (lf 132506789388489)) (node (node (lf 4228112411) (lf 3260747) (lf 4228112411) (lf 4228112411)) (lf 4094124085) (lf 188022327394326) (lf 132507057823949)) (node (node (lf 125906229436579) (lf 3482023) (lf 125906229436579) (lf 125906229436579)) (lf 6644392003) (lf 68725718556701) (lf 9445818464107210014896))) (node (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 1867876) (lf 12684992683) (lf 12684992683)) (lf 12175256455500821782594) (lf 123709890961617)) (node (node (lf 50031738724379) (lf 3309867) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447573) (lf 138554169589866) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192783) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714816837451367415836) (lf 136904298930389) (lf 62129856929839)) (node (node (lf 11275657378) (lf 3187075) (lf 11275657378) (lf 11275657378)) (lf 55531042054213) (lf 139103322218701) (lf 136904835801273))) (node (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 876643)) (node (node (lf 837756402579759250) (lf 3359035) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 132506252353737) (lf 129758144315562)) (node (node (lf 123156108132508) (lf 3408225) (lf 123156108132508) (lf 123156108132508)) (lf 8523341883) (lf 52233044189211) (lf 132507192090799)) (node (node (lf 128104447402121) (lf 92369177608216) (lf 128104447402121) (lf 128104447402121)) (lf 1026937276964864197) (lf 69825498701903) (lf 139104127525053)))) (node (node (node (node (lf 145140366901257) (lf 140754602934462) (lf 145140366901257) (lf 145140366901257)) (node (lf 10994736874783114616866) (lf 117659019165736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477224663142154308) (lf 140202699612375)) (node (node (lf 118207768879251) (lf 3195163) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288703017) (lf 119861129461846) (lf 3288703017) (lf 3288703017)) (lf 15906480325) (lf 127558718357668)) (node (node (lf 12684894365) (lf 3211591) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 1531274456545656852) (lf 110016824881924623630434348)) (node (node (lf 29140078370853) (lf 3457387) (lf 29140078370853) (lf 29140078370853)) (lf 4094042145) (lf 53332555816989) (lf 1657386792527724592))) (node (node (node (lf 647215) (lf 1157564758855909600) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 128107132035209) (lf 1585320401457348640)) (node (node (lf 101715631349909) (lf 3309863) (lf 101715631349909) (lf 101715631349909)) (node (lf 11289668610479358230546) (lf 128657893703776) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14966989007) (lf 128108474212521)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 999917878962077846) (lf 139104127590605)) (node (node (lf 125906229502117) (lf 3424627) (lf 125906229502117) (lf 125906229502117)) (lf 1614019) (lf 123709890978005) (lf 9445818463007429755056))) (node (node (node (lf 1220755) (lf 3383707) (lf 1220755) (lf 1220755)) (node (lf 15906250925) (lf 2064508) (lf 15906250925) (lf 15906250925)) (lf 129206509478091) (lf 141302345441441)) (node (node (lf 10404224882845128286226) (lf 3211569) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366442524820) (lf 139654083887216) (lf 103366442524820) (lf 103366442524820)) (lf 62128917192777) (lf 13355938164705535475754)) (node (node (lf 53328528793625) (lf 3359067) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 136903762026649) (lf 69826572574799)) (node (node (lf 26940786663461) (lf 3416479) (lf 26940786663461) (lf 26940786663461)) (lf 11953940565911115702338) (lf 9298167940976811344076) (lf 136904768684216))) (node (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 123158724870216) (lf 11879702699) (lf 11879702699)) (lf 7315497035) (lf 7181459491)) (node (node (lf 2214830107) (lf 3277117) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 1080987069898653896) (lf 68727060930667)) (node (node (lf 2617548835) (lf 3514795) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 1558296054712582170) (lf 140203773485231)) (node (node (lf 128105521160357) (lf 109961363914776) (lf 128105521160357) (lf 128105521160357)) (lf 47834058006599) (lf 52232909938719) (lf 139104060407996)))) (node (node (node (node (lf 13423018121) (lf 141304359002353) (lf 13423018121) (lf 13423018121)) (node (lf 102815948431523) (lf 128654135607336) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 140202699579551)) (node (node (lf 1253401) (lf 3522847) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 131955757547606) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 5436465227) (lf 7449665575)) (node (node (lf 14832607389) (lf 3408201) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 14832803989) (lf 132507057873101)) (node (node (lf 10773132750418941878306) (lf 3342701) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1441185969377509408) (lf 68725718605901) (lf 141303419363561))) (node (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 138550545711156) (lf 4094042157) (lf 4094042157)) (lf 8560262138234951729288) (lf 123710025212121)) (node (node (lf 119309428007061) (lf 3424553) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834773) (lf 139653010145376) (lf 33538661834773) (lf 33538661834773)) (lf 16040714443) (lf 136904835670185)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 119311441764505) (lf 8855504637150434525356)) (node (node (lf 1026919682631073957) (lf 3252619) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1613893) (lf 121510733455565) (lf 3080313))) (node (node (node (lf 1220629) (lf 3326217) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416439491) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 3195187) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 123709085573325) (lf 13355938164155175485482)) (node (node (lf 6509830173) (lf 3195229) (lf 6509830173) (lf 6509830173)) (lf 851282596235411612) (lf 136903761928345) (lf 7449960495)) (node (node (lf 10920724719606218145828) (lf 3539325) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 117111747322053) (lf 1826911) (lf 208915598770268))) (node (node (node (lf 117108525703317) (lf 3227925) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 136352864600136) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 59930162274341)) (node (node (lf 2214830101) (lf 3408193) (lf 2214830101) (lf 2214830101)) (lf 136351858458792) (lf 1745043) (lf 59930565189709)) (node (node (lf 2886000675) (lf 3424613) (lf 2886000675) (lf 2886000675)) (lf 105015844126878) (lf 14832853195) (lf 1144046262788145326)) (node (node (lf 6789194545579406164104) (lf 123155503644696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5839118407) (lf 69825364418591) (lf 210015244632158))))))
set_option maxRecDepth 524288 in
private def p2441008 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xcbc1614d03831e1bcc5b74d0190c200a267fc34505ca2fba67ecca30fc533ee5f687c295e32bc44e24cf980da144a67bc3cf0d0133d617587c299e70ac441e4b1397921a0241ec83d162533c642b894b19df0fec2954ced8dfa1f7a675caf11285339e3df806d19ce272a674c9dd19cf2f2c2894ce5868a1f8a671c06d0589338633486fd19bf0f3c66ec68119b72bc44bf4cd98dee335e3ef8ca39946275266ac3cf19a71a04668cbc70a21333e10782130aea15cc06780d5199b11342248b0a900b0dbc4024929939e24a21b1c3b509120fb21b0c36300560d82665c7f50fe6175460e4c4389da310a664c493091e1a4a663cb4908cd331624c80310ba21d0a661c49507cd33066608a770a8629ca660c5470ab22a6265fc49507d932f61738cbb802602ba592c5c7164932e625f84b30f6932de2ad8662996b270c659c2e50f8532c659f87be995f1edc656c27d0f5932ae426896f0c6d32a60e68204994f1454652c94119472134650c9c30f7d327e60a87be924726bc4914c9d8de61a4a64dc5e10c6d32661f18524992f2efc4e14c9584b200c2649c75118cd324617c87d4991f0be43e94c8d90ae252c2954c8b8fd61a52644c7df190f2eb44e94c858a961f5a5eec75117b9320e3b58b5499031bcc3c94c7f93b21f7a63ec85713c230d263dc345174531e62f58c3518ef2e242954c75938e253a639cb2f0a5531c64f1894a98df0a740f24c6d96ea25ea47cc873134623e2635c1b50d621a5258ecb1d12bd318e1ae835b18c531a63378c6787f61a82632c1b50d621c6c34a4c238946308a631c733006125964e7896498c325ac43bc039109621da62fc39f0f1218ea62ec33b0625316e4c389e3123931662f0857498af17ac6024c2b9856146262ac94113ae25ba629c0ed065531463978030918b215446248bf938e22fa627cbad12f531363b287fe989731043f14c4993c2215c4bd8684988f2f245b84c4587c61a4a621c72f0f6d30763998c1c98832bbc4734c3f95de250a61ec7511877199c3504c398cce1a9a61bc6670ea21a8a61ac5eb100530ce4008c3196062782617cbad12d92f5e40a8bd7102d30b614280409857250c31e8c29909e25c2594cb2913c1309e47288fe90a7214c4e587c2984b17bc31d8c23894a1ffa472c9d711c930865e787fe983f275c4be4c1d8e6a00c260dc9cb112325dc4484c19970e200260bc6b90fa11aae3ad86aa982b213c4e24895939e2252609c9c5138e2402608c6bf1779303e0a68384981b00e406c886f112f274444b4c0b8e0e2dba604cbfd11c5301e42b89e1180b1d443ff4c038f862ebc4014c018a5612bc3ff4bff8eae1ffa5fec85713c2200a5fdc35506492fe64f08857134e1e3a5fbc77109ce1eca5fac3e50061230619a87e290a321444604bf391c6278c4d94bf18e7200c25f7c7c50fc62fb64e18beb93ae27525f4c595109a27543f14be7975a238a5a5cb4b13c12f962a188250c1e198c29b8503096a1f44211840697c7151c3e84be1909a26225efc5e510052e4e5c981e097bb215c4f0880097b721bc3b3803897b321544764bd78c3e2f563b9804097a725044268bd193861f0a5e7cbaf0f852f363e289c313ae23941634bcb90a6251a5e4c515178f26044d78944978b251c5e1c97711d52f0648f8bbf93ae25025dec2f70fad2eee3428bb9966223a25dbc76510012ed60da820097671d443e38bb190022ebe4e08bad93c627825d5c7c717531a845d3cb7513812e964e289c713552e8e2ca87e297430fe43504b9f8cce1a125cec923135e27225cdc54f0fa122d64df88b497330c44477c85711dd2e5e42b8b9593821f125c9c8c110a227243e24b9193961064492c85312492e3e39187f2971b154c3e84b8b87fe14ac25886a09713253c5c3c9c713cd24664df8918970b19bc3dd4b838be62e061ff852a96ff0fc43504b7d8f8a2cf659e88e496f720bc3e84b79913623364d188cc96ef0ab419d82c296eb278c4c34b73892a00c25b8c3cf0d092dbe333868296db20942ae87d49693122c5a44b6b84c608525b4c3a708e6113c1ea8b679252273c4864b658d2e1a5424b873100612d8e34b8695092e0f9a5b0c4c316ad2d7e11586f096bb19a437a86d696b719a437e86d496b3274c4c8c9e313212d5e144804096ab208c4094b538cd21b7a5a8c48d04a200c25a7c1c103192d36112832a9697278c45d4b49891a1fc25a3c21b064d2d161be837b00812d0e3b88b41903e204a59fc97d167b275c4e14b3b93fe01b451a4b39935e263259bc05f0a252cd60c7869896671a04598c85113012cbe594894a965b186c30c8040965721344a085129653215c49f4b278d321a4c35a81b895fb215c57e4b09800e06745844b258b8a00c2591c35915f52c8637586f104ba12340184b1f831e063258ec9d111452c6e4378b19805221064208862962f1d243514b15907a019c589c83b000d2c4623286ee961f019c586c06f1617001c584c02910762c1e4e7886095ff2bfc4364b0592962c0e42b89c10f7d2c064948aff939e24da57ec9870d412bee395872900612be63838af7868a1f8257ac007007220fc4e8886e95e721bc01c4af18fbe2bbe42789d895db1eec3e089b313c62702575c5030a0a003a574c1a705b12b9e5708ae3036a2b961778a0e95c70b7c16a8ae185ca28a256fc10f0061) (ReplayFast.packedGroup 6 0x208c72987710ee62c7c2938d4b0e5a1e643e987d105be152c4764b1f855a38da476c7bd0fb62c7c3b5832d11da2804560806d0cde1eec5f9cbf3058938e63ce8e389ca7208c40988150c1e187430f8e530fa2151c1bf827b1cab1ebc3da873309e1394e41188151026187430f860f0d5a1ae435d8e3f065a0dfc13d87b30de613e47278e51855a290a727ca4f1c9b3924725c2e1177139263338a13142a39161e78b3396661eea71fc7a51c7313c424887f09c6f290c660c041168a187c40b48ed903e352c3cc87d305be1f443798667065a23b41e78681130226bc47482c500da27ca476cd4b0e660cb43b987710ed633044fb8c1d00da04441628e3f11da29d448285911292144a58fce37163e291c6a58e390f32390e3e8853d14912ee60cd8bb91b4138e627c8aa0963f1dac71c86670ee61dc43a38b1f151a01046a581230de61ccc60e80f506b2044452e82ad1c7e39245434e3f965a38ee2c683bd08d12c7e33384fb0e8e1dac3b88d4b1c761dcc721852509fa13fc725854f0aa609743798c1d06b208c458f8a611c7e0ab45f0c3fb0f762f843504b1f963e391c1fd8de50bc239145314b1f937226bc4c0898d0d4607040078b1f16dd392e3798acd155e010460e812301ea0d6453582ad1c931eec4dc89b5135e275c4cb894d0daa1b5c5c18449041e392a721c7470ed61dc46a587990de638dc3b983bf183a03d41ac8e431c921f445668aaf14d6010415681230f7626e44d78981132e1a1c36a86d7033a112c2248e4b84222c1a436c9cf10d939261df8e4916672ccc4dc4e499c8e154c7228a6a9c8f296c722c2ad0f752ee65dc82c29c870fec71e4e41876a11a271fcaaf0aa629d271ec6a118da1a0271dc11b183938e671b876b158a2b04545866f1a961e6460e87d106b214f42a9854f14ca2a6c53c8ab5055a0fec71c8cab8f7632ac2954e398bc213ec5544e37903e208c56c4e359072204a4d0c9cf134138ce01c809310e6268c444497d93ae25f2718c2ad058538be2888bc70d0938b61e7841717821442715c18f16dd38a638586829c4f20744094e2590461f42711c29d0f2d388616886969c3f1c1c70ec3cf1c371f7c70ccc3f0a21250e4e3894292ff271c4bf488f938e223a6f1cde313d124864e389209c2f040431b4e158cce1c1c67b4e138e8e1baa708c3691001383e59c8950972f2e5c4c34e0d975e1ffa5c3c7bb0ffe2e1c4db4e0b8bca3012703c8031c0e279a704c70719ad381e4e3898b187933ee67d88c09c0b0dbc4608bdd13a5380e14e87949c0327a46ffc795135b26bc4d64dfd87f637ee26b8416992f1efc64b85109bf317844a54df78d5e31126cec5e51b392f0e4a38bc3058937d61b788009be700e443789d10536218c0144df187f630ea6f7c6f51aa137b63a883fb1bd731dc3ff450b80120034285487190e200e25d4cba90f7d37a64b8894f938e253c6774de787f6379629589511bc726bc4c686a09bc31cb46a64ddf89ae37760b0863c9bb718dc61a838f871e1f1a6eccc2f0c6d375e3ad8d9c9bab18f44bac97712e9374e37b87de96b32d6436b4dd199f633926e7c7070d0137360c786829b970cec3f1484d909a27546724dc998e225b26e3c2df19f5371642689d50fbd370e4ef8bd9058537063a887ff0f1a27864f08dbf93c6269a6dec081019536ee64387e29b731f7c6dbcc870ffd36d657887c09b671d446ce4db18c6e1f8c6d7cbeb12dd25f64be8b6e9b5b1d2433786a09b570cb437987f29b530da43c78da78e8e20526d2c38b0c6d368e17f8081060136860cd8b6e9b3f152c6484d9d98621ffa427c98b109e366e4f387fe9b33363c603896c9b2f1dfc3744d958de61a026c9cb75127d36462a387d69b1f135c31a4be197c226d26c6c9e71b17271c4c54d8983360b0c5dc8b709b0f0cbc189494b87f6215e26b852b1296215c4b686349367215c4d987ba995725344eb89b4928332ac4a04d8587f60f3c597c52b165e1442614c2f1138b05843e18637185227126c1c32d0fc531ce63985129b03066c1654d7f853a078a6bec94b10ae25b431b4d7b80da144c4a0884d12de35e60b086369aef0bcc3e24d7598e227026b9cbd30a25214e42989529ae30a743c74d6f879e14426b6c6090cc135ae26b8d698bc218d26b3c74b0ffd35961f8843c9ac71d1c4094d6199622dc26afc5eb1aa5357617b87d29ab71d1c63348618052113c49488609ab332c43414d578f8e2cfc3414d558b761fd26a9c75b0ffd354633486829a9f0dbc5ef4d4d903e1fca6a5c81f0fe135265be82ca9a8f0bc43e24d4599ee0f3c5e4490393da0e6c42ac8551205350e4f0885712f61a0a6a0c75b0d4134fe3a58d3a9a7b2764427897f0d0534ee2f587fe9a7316942898c3f0fc934de5778d1e9a6b075c3c74aef95de25fa699c4d70f2d34c61fd86a69a5f1d6c3514d2d879a1a021f9c3c307e61062695c82d0fe134a62d287de9a4f1bcc3fb4d258cd21bfc1e886809a47017c16c4d2187f614ba68fc6fd0fc1347640e87f09a371fac1914d198cd2345e37a8680907f274441f4b1b82be2c1e58d803891a300a458388b290972344227884b12653456121823d0741344e62d841695fb0fec26b878d15fa269a688c6df0dae11dc2274d0f8dfa2bda686c0690589342e03685149a131a8c581cb03130d341e1728d05855a)) (q (ReplayFast.packedGroup 6 0x254c3ef499b855a0b844bbc19b058525a62a9895f8d661f5a4aec6e904a21bc24acc16105da0e824abc24d0371254e531859514c124d60cc8b6e91f709dc775402991f600a2003c8fb000d22c647d88b0917323ec45c485f91f6217a441c8fb110500e64b48038908f25a4423493192d224c2453c969114d219e4d188669093268c424484593462112497c9a3125d23664d188d890d726fc4354843937e210a456c9bf1159221e4df888690ff26fc43f485d937e217215bc9d1056d24ae4e8899a921727444af490993a224aa464c9d1119122ae4e888aa90fb274443e4873939e21ca463c9cf118d22ce4e788b2913f271c44f490793ae38e2242c9d7090921e64eb8878920b275c4ac48f193ae23c247ac9e312ad092648282488273241409c4051920a0142470c90511e9224e482889290eb25dc43a410b92ee042a46fc97712b923764bb8952876326bc1d847bb937a1eea469c9bb0f75227e4db87ba913b26e43dd4485926a12121d8c909076121e648383b090eb242c1d842b791be0ada439c8dd056d21ae47082b68493234c1244139913e04e2085c89d0215014643c8050807321d401c486790e600e2014c86b0051219643280289093219c01440079092001a423c847000d211642280069087210c0034e3d8cce38f272ac6671ca93bbe3a48c688d5719bc3554ea185f63a8274dc2fb1d3536463598d90837b09340de4b6b846a2daa720c4891c813bb635a87d69077199c3388673000e068441d89cf11513bae12582a89dd30584171839a9dcf047c2ee8ee5805e0d9a601c5e518052e164f08800936b275c4da8b849dc7118c3744ee18f5e12e43db4edf881e1e3276ec463098d265e4d7899693ab27543e14edb8bbe197275ec01b0195264e16188e7938e239a437c9d71325218e7608761007221bc4e888631d7a1c1438180289db30f8434d4ed78e4a1ba4244869293ab27544e14ed5828e0c92769c71f0e4200c2768cafb0fe53b3e11183229d9b041c3f1486d90da00e2765c251045d3b2630788169d8f31a45464ec589121a62761c41b083a0e941eb4ec18b563afe1a687e29d7b1f843ef834d069616a40144ebb8be2200a743ce870d353ae608382c490d300a44b488689d6f17d42954eb58de61a62759c6f70fc13ac62ca8a869d5f1ebc24987b49ce739cc3c64ead8b521f7a755c751151d3aa63338a8a91f323e401c4ea790b620fe41f8006908300a442088d6922326fc4884ea584520c8a751c939121f27444874ea18d7e157c3ec4e9f8dea2a320dec18903793a760c583229d37006c2af80c89d3316543ef498d83821efc4e489af131a30da74bcc870fc13a5619689d593ae27543f04e938abe1f5a748c24d06453a3e274865c9d1b17946a94e8b89b62bfe57f80389d1308ac1914e87831e0b0a742c28d038207fa741c3f11d03132421d4e7f8d6a1f4a73ec7071ce936fe3c689879b7e261a73dc6bf1b2139e635f87d69cef19bc5464e758f1e39ce3f08e7197d626a2737c3e10d2539b6195832302222c82628c03910da216239ec73118a11cee39d802f0e7924564e789149cd71a0c344866b07a535d6016802b0e7d0e0e5a4803087030e0c01d83808a630fec3df8d750a61385e4ec89710b56385c3f14e698bfe200a60cc7b91bc620024c5cc191315399e50d8ab9157e298c14e836f07313996141822e9cc717542e980309cc3173c2e880309cbf17a431d8e5d894214aa72dc02d005e0d7a72bc4d70e921bdc3c64e558f822e9c3534e3f85b20b5408d808499a70cd45334bd7892613c24a3c66719a923b635d8d5c8fdf334c4118bd71046305c66988ed0a02251c3b9827b1026183c72a8e591c7e1ecc5148c1d06ba1fd4665858f0fde291a71cc9b50f752f962078634928f334c4118c170082187c09f814910262f9471c8503080e14dc2a589471cae39663568a4e9caf208c4768e590fa60bf472b872d149d396635d87d305ee28dc575872d1ca706a434a4947904623b44a386bb13031f4c17b8a28928f334c020861f0292208c60b8503080e14dc2a584f9027e2f945a28a471046305c2808cd30082187c4098c83128e26040e886671c7239643cc8d4d023e17640178aeb0462394c0c64e5990461f4c17e87ef1caf35343db835b054d1fbe33387ef0e66176408e82db1ca7063c727ce2f1c6f0f3c52249479046251a4c0c8230b1e251e6a587f50f321f4c63182fc91db334c4118bd71c9e26046698823182e2d1471b88ed0a7a152c3fa8d4d0b1e1cb45608a651516280433782ad00da251c2894e4f99a6208c38e876b1a9a20545a28e529303334c41189810a7a391c71b498199a6208c60b89810de6353472388ec928f251c3dd89771375260666988231302391e6608bf38ee60dec40a49819046305c71b88ed1302152c3fa86bb0b1e1f4c16f8bf299a718745a14bf3948e199c7288cd3079e296c4fb832f00da2fcc7234e4d85461dcc3da49819c6e14f44118c1711da353439686f30fea163c4c04e498c3e18740204e379046305c4768d4d0e5a1bcc3fa858f0fa21aec66589819ca238dc3338e491c9a066c3418981135e25141978a5d1ade296a71bca65065e0ab47274c178a8e305a476c50111da047c4118e530ee21dcc71b802f0082187c40b813f02922f9427c85d89c6f23b408f82b906bd2c7e1e78e2e91db) (ReplayFast.packedGroup 6 0x6e27e2c72d0f593f0e66484f09f830a741cc4fbf866e3ef60cb82c29f7713e40504f85853a2562663c723198e3dee73187f09ef32b2c26b8a7a998f1ce43f98259049e1a6437586ef07ba12fc6634f4b88a231f64948d0081433cbc7c2867918fa02845498ab1157a28fc5518add0b220ab478489e713d6250c63a8f79113d028633c8f2f01423d2c56d8abf144e2a9454a8ab31ef629027a5c0a11e5e3d2c5508a171e6e28c27a5cf2f01423d2a7d8cc550a213e8e64689c09eef25d431a4f4b9e9628d451e8a331f46367451c874710ad3d2e1568fb11e963ddc55d4fb1955e3dde3df89c31382241c6388bad0a561a743ff4f4b855a19e478489e713d6250c63a8c15113e25d429587bf152216447bb48578e461ba43f887f316923d72050cf2f10ae2afc5528a95156629042c882ad1e963ec4568866f1956241c4d983f107f625344b7893f150614b431a86370a26144426480a1077e10e42af8a0a9f7323cc4ad8ccf0621215e7978857150a2a5c5188a99055a16447dc8fb1170e2a727dcc6ad0d662a7c6cc8a7290af19e479788571f623ee451c8a2f146a28cc2c88f0913ce27944f5894318ea24144ba85130a2214ac29685730aea18d431b8045074a1124067840f01420f54038888312253ee61568fb11e5e2e1c5284fb18e461fc43f98693092a3d7608f85d890af1ab43598f5d145e28d45198fb1147628b42c888569ebb1acc3568f5d14ea37b45564f5d8d661ab47ae8ab91f3737b453b4f5d855a1acc35686791eba3e6c2954fb780da16442894f9b87f629c453e85910ea21ffc4f389eb1286227c4ba8f7698fb3e1463e8f9b14ad3ed642a89ec9f373cbc7cd8abf154a29041568f4b1f6a2b443378cab07f62e345414fb58e461a543f887f304b2398a7d9c4cb160d3d2e35686b315ae2a0c1fd852b195631c4337896d15a2363c3918f4a9f373e6c5144fb18d660fec5164faf8cde379a7cdcf2f06063e6c50d836f065e0b8440189e713da239c42a8e311cce063c3968fad8d5a1a527d5c29d05c20e627cdcf2f14920ab42868f9b14320dbc170832f186a3ea64f389e513da239c47888551f4f0b141898ee9073603dc02381251f4b0364039887f11313e6e156836f065e30d44f389e513da31d444f88f110aa14ac296831106263ba41d6818501a603547bf4b878cde1d6c5c34f9593ca1ffa63ecf851e5e31f451f8ad91546289456e82ad05d21f0c4e189c1120e2eb47ca4c7d9f36290451a8a3d14623cc463e4fa38eb636727cdcf2f055a3e6c56d8a27154a0ba43e189c3138223944838c710a56341c0c7866f15a21c8c1fd869907c62a0a7d0c75b15393e6e7978f9b14463e7e6188f089f373cbc7c88f0913ce30547ce8f9b1f122aba7cecf8915753e6e4f688551eb223c447282ad0a1a0dbc170832f1dd20b1418983111c620e6406780d502f2065c148807310f6231c41e8675042d3e6637d8d009f2f1bec58c4f9585d21ffc3e189c118e21a742954f93920e32827c8c2ad120e3d627c2cf85149d3e3e3378ac09f1b1d6c5604f379e6e3e227c5c37706ea2c1a7c4c2e90f813e1e4cd8b3d196531f63e0836f18fa27027c2cf2f1eb53e0e42288809eb73d6c5144f8181aa2c2a7adc2ad1e9e3d6a7bfc83f110a024a7becab5153617845544f7b85d20ab42c887c3138627044e58bbf120e31c47bcc9750a563dde7af86349e932864557819b05d21f0c7a489c29eeb26cc4e08cb29ee70f5400389129ebf0eb4289851100ce103c23c8f5e9ee3199c4d94f6f91c6266a7a7c2ad0cce3d3a7b6c2ad120d3d4e7a989e69ed723d44c88ccf0dad3da679c80d69ecf14b4333812d120e035c7b2c2af108622627b1c127009603dc06b4f618e0224d27afc3d5121a19cc41e4f5d91ba27ac7844f5b944e3cec7acc9e51e113d5e48389e49eab1bcc3f84f538cce227a7a8c2ad1e9f1eec5ec899a9e9b001c48d4f4b8b1e1fc27a4c2ad177e239448382c71c6219ac336806f00ce0cdc41e8d011e8f168c7a2c3d10a213d0e3e18f3b13853d062f08a5e9e7f28cc2f08a309e7b2a2454385e115093cee333890698130dbc604899a9e73225c5794f3793823cd65d68f089e671f04798ca0f05d228a24cdc32f13353cbe7978f31154e17d454c4f318bca17ac54b4f2f957e2a942f08ab29e5b2aec2ca8aae9e5712dc26084409e5308ac7364f2789aa133c58347b1884e10b43d84f25941e0bcc4f94f2394a21bf45274f2185e6004c0f24f1f957e16545594f1d8e7a00c478dc3e50d313c66141828703193c5e1158ed30dd53c5676986e89e2700fc25e86f112ba08b2788c1610c713c3e260840a9a5f19bc6974f0d956e16545554f0b94863c261b788029dff3bfc783cad10dfa2b22782ca531ace2942781cad115ae3c063a486d49dff2b4477d8ac89dfb199c37e86809df719a434049d793ae2b2c37e8ac29df3135c009841a9def00ec3bf4ef5898a1dfc312c03b0c4d1886312803d0c413bce3cf87a30dd13bc61ef843a9dd7052c04e4e398e922ada4f1ca0f05da27ca4ebc6f70e0e2b024e8cab50b2a2aa24e7ca4f136e28a24a9c9530fbe1f8419d8a350b2a28ca4e3c24b0dd526be00489ae937f372c3ef8707146d26f619d8707136e26ee62087e093731bac34c89578312255a4dbc19b16ed26be03d89a385b20b5c12c81ba92a7))) (q (q (ReplayFast.packedGroup 6 0x41660378512a0af0ab480b82c500ce036282ac0670a25414e59c889c980317f46005051895e14aa63bc5fd18ee313280fc5ef203d02860508a28a09f28e43a58a3aa09b01ac0574fd78fe213247eb504b8ea228ea824c7f50fe61ce4592504790da2bcc7f98d730a220f441e48d0100ca20fa822c90915e5410e336866b107d41062f5852c81430284526503f85c20cbc1b782ad11c623ac47288ef175a2f2c47f831306222004401839b073204c413784b101ee0a5c43688a11a02058c036851308fe1452050c0a114ad40ee7f98cf89f530efc34b4bdb831608b219bcbdb1a0d02867d480a1066e296280dc32f2035409e2af90269a0b2f0c28943379a0a0cdc81d8f31144540f66188802a0770b8419b503984d209cc0ef43c58f86270c5df83c497b71f0c4e08bad100617bc2f888011386239480b88f1177e06441569039032e3fcc5ed5039a05a40e428883a9120d40e64228843113621c406c831984de0c62819c86d15e634047f983d10a310f16436887115e634047f983c5108640b60338d72878b0f142885013982a23ca19bc56b1a0a0cdc81685f10bde0dbc809880120662f644e690378f862952819c2ad06de0cbc2b59017058a019c52a87c3138623c41898ff5062140c61df8698a05b15ac8098f08a03f308c31a501393ce239c7df9017055a27b442a89e511e20dbc19788d907320c4c1888e31058a0a440bc901e866f0ab42b58a2306de0cbc19b87c31002200c4e185f10bde23944789017058a0c4c18880671fe9341650782e1141e404c8188d050bd61ff481690330de640be156832f177140b61818747055a1fcc3f8832d0b8e38c41af88e311ca095447f902f205a3dc4810502f87320a748174d05941e40c468289e71e1140d61e78688a06340640cd8f090bd617c48189033a0421c8c3968501153e1d2c54e503186061fcc3f885c706be1fcc12a832d0ffa17ac0cd87472062239447f839920420a74816902ea0631fcc12a832d032e06440cd8747055a15ac80b82c500ce4084816902f053a1d2c3ac839911fe23c4189831116f303645bc8216a05f140454f502d8d5a1eba810c501153540668108377203140ae561874b158140862b59020a05319a454e50278d661f42682c8e71a09404e6fa90270bde17c44f388e7202e15ac80950278ffe27b442a902706ee2362813c56b141e1ffc810c9e713ca23c44f68855204140962a38442a0471e3c3c682931e4d40864739017055a0dbc19783991c620b14189831105220a5c0c8901f80ce0364466c8991136233410b88430cea227a80ec9ad1289406e0368ee9184e0b12223c2210dd50cde4f6885513ca23c44f388e7065e0dbc2b58e3111b20cdc223501993da215446cc32f090b05641cd4337866e0ab411b836f0621111e4f388e7202e27b442a89e511e20ab41b7832f20260e6418983111c620b1401b804702f2036444c889b115a210c46c884903420f2414f85a3088e1c2426a84849f9b169c7e65017855a0ce480ac06f0589404e4f6885513ca23c44f388e7055a0dbc197831306220b141cc804701b2098c79c5011858a03e4189500f8026078a806c71b0d91402e36b84770dbd402644b88c9042e0c5c02380d8a00f1c9c34c500580261072801c70909aa1e32800c6690dfe1b5a7ffc9c3139a239447888551f770ab41b7832f1f753ff60cd86889ff7177c7844fa99f5202827fccfe915a93fde3a88ad49f4f27b442a89e511e2279c47382ad06de0cbc7d34fa99f5213ec54a4fa989f628547d485eb0a022a127fac26f18193eee162831307323ba41cd804701ee0a44039887f10e13ea6156856b06de0cbc1708fa910053e960238fa4814302845144f498bf617e47e98677107e2bcc1ba8f378ec62002050c0a11499238633789b290af23844f643af8ea22ae2050ca59055a3eec0508a0f075e0ba479b85e50be217bc5438ab11e922aa43e189c313822efc4728bad10ae2bcc43889071fe23fcc28885130752019c421817d1a0d3fce2d385a316313fc61748fbf855a3efa7a4c7bd1e913cde79b8a0e875f0ebc5498ab115b2179478485e50b22279c4f6894310aa33e4504854b18122b1c3e887d50d5a0b7c1b7832f07320a7456a43af875e3fbe7ea8f089fdb152c3e886ad155a3fa63a88df490af0dd440087470ec6215c555462f928614421d7c9e5120a279c15683030c5e2a4455785910bca227c2ba8573019e0354069844518122b141248acd10ae1c8c3f987f10dde047c12782830bb208b424a828f83121a62124c3af13ca24144f68ccf0cee112422586cf107e20f46808af3066e065c14782489f97127c228462f93d226b44f38fcb0bca2a1c7f48aa90c5e1ab43598aad14ea1d447f5c4d71c0518be44789430fa2152c2a389fd14ea01b465e862f19f13fa64f388e713353f2e7e58a4a9fcf168c7e44fcb9f9627b442a89e5120a23c44f388e7055a0dbc19782e1062638c41888399019e03540c881970522085c46788cb10d2164c2b9889f075e210a7e5c9ed10aa279c6c588e706de0cbc1708fca9fcb16446b74fe386de3f863ad88009fbf1c5c014899e9fbb085c46688809fb714f43e84fd98e9235c27ebc58f0c693f562f28a4a9fa719d44834fd1838e071457a4fcf865e0b127e6c15f0c6d3f2e1cc8e3103ae34ba7e4c4d10c693f1e34b869304b6) (ReplayFast.packedGroup 6 0x200c4008bb701f2064409885e50eb21d2c8048af296f30ab45478aad1f3a17942c8836f065e279460488f1120a2b0c1888ccf0ae6082c56584450e461bba466c56b16f2279c4f289ed11e2215485788e7055a2a3c1b7832f05c223641cc82c51c620c4c1888fbf0522011c0c888cd20ad2de62b582ad14a630142f8836f065e0b8414e880107321d643a5890111fe239c4788fbf058a38c41898311008e03e40c88b78a033135c3ca4f49855a143427d8f49156217941b7832f05c2200c4f389e513da239c47888551c620b147df8311062642cc1cc8191019e03541489018a15b23d44b64fef87f62a8a7a4c50d1e923fbc4f389e513da239c42a90aca15f0dbc7d5c32f1f5542b647882ad06de0cbc170839b07320b14718831306223efc0af8291008e064480cc07310f6231c41e8fd3042d3e766a78aac9e93028412490b505ce20a41b782ad100620045db85e50be22ab419790b31e921d64480886711ce226c68682c500c20362124c0a104921f6c41943198e361a4a124c31913ce30541248f9d1435092618c8c3114460b841244fdd8d323eee4ab86ee866f169c82c42499f76028418c8c3115222b6451189e5120a279c47382ad202e3f7419b8aaf0b22241c2b98575088a0354069824918122b3456287230dde1ba44ab86950f3e20da7eec3191f7630c4511901915213eee18c90ad215e288c55790b505c214344f6885513ca23c44f38d8b11ce0ab47df836f065e23647dd831306220e6471882c5006e033c06a819103ae01cc6978fdca13b165c84e50b593da2154859c36f21630cbc77450af98620c62856c319186214342b58a231f4f0b847d3431986322932855c4d30df21e32854c20b0621429e1968d26a13b033c2ba431986323c22849c9050af1423e3ad8ace9fff004c20c4ff190ce22927c4c63b08f618da7c3c4450dd10c6618c8a549e930ab41978ee9062623c447f43199e920c6219cc2ad06713d2650782e91f1217bc2f8850d1ffd0c6684e8abd15763c245448a1b055a429c55385f90bf63e1c55a90931fe23e247a489c30b3215bc4788b19211e2bcc18c88009e93286c17482ad1f1240b44e18bbf11ca241448385111e920efc55b87230d32063c4ab8e310dde1bac22287470aee0c1c40050a794360ba4544856b21263e244e188e511e20dbc4008bb7065e3fd615682c506260c4403381311fe9427684e8f09066f179450c8a87066e2aba75cc7230fed0ce619c8eb8a14b3fcc57950a389062c62850c8c9042d427e1dc84bb080d42765078a470ad6295419bc36f05d23e244e188e5066d426e0c882c69f9f0bac67a806d138623947e750998e461a62686c2ad0672343284bc2ad2035425610586eaa1270ba43e18b3d202d3fc61748ff0a1230cf43f0823b0621423e1bb837515e542361b7907681430284514508b86220c5415a80d8a113121c2785077866a05841cd507383321c4c5b74fed8b4a33ea606c9c317d62302050ca59181a02847f69072a0eb2fac6e54f359e6a274a7f6c2e11fd93ac62d28eb09fdb30340508fed20e7286c50c836f210d3fb67f68a4c92a72a9c156833b0606254c6e584830b42219427c8f2f1006279c4f2889f11e20c4c06a867110853fb660680a106de404484390730f822abc7f688e317b22eb44ef907510053fb68439011211214344db8aa91fda27f483b880313ca2fac83c4feda10e422c4e98bad186a3fb454b508ba10e143483c5089855a0cec1b79087150e16946e589d311de2eb4188880110062edc13785f120b9421e2ca85e51b96321c401508588e218d2841c12d00960362606cc0d14b1420626583f7083541ee09981290159416e09b85e915e5303682d856b014241ec50d836f05c20ab419d8b9913b2274c47388ef175a0b14189880110062edc07c80470ece04c46064b99855a0cec6e587e109062e6483f80fd020e0c4c16288e711e541fe2d889619092258283ec10716fb2df4162507ba0b602841b7907b09f6285283dc2e1202241ea83cd07920230ab419d9010a0f715ac156833b20f627644e988e711de2eb416283131006011c2f880d9113221fc83b8072a0f715ac83cc2ad0676372c3f085a9173241d440189e713ca27ac44788e711e225d471882c506260c4458c8d0110920644023905f1272231c4408033006a04b40928073042e1bdc31d80ad0026136a808cec113b2274c47388ef202141de2f785f1055a0cec83a89d913a6239c4778bad058a0c4c188880100c23fd283ac5ef0be20ab419d8dcb0fc216a45cc8b1910d22bcc4ce90751002279c4f288e711e2417c1895075855a0cec3b1826f0eb20c4438a88f311ce26da5ccc2ad173141ce156833b138627045f588e511e22eb46e58ec10626200c2d485f120bd41c64ee89750c6d3f262d48fc8a0df0114296506d8eb62b32835c66f113d41a63688216a0cf0f8c34d50659c623efc831c19116154186025852ca0bf0ab47df82c51092011c44d80d89fe32df47f8505b94b202841b7905b14991b4e15689d913a6239c44f88ef06260c440c286d3042e008c0cb80d900ce0b2282ec2ad0676219c436889b20ba372c3f085ad0b5e34045cccfbf04762e64471505d855a27644e988e711de415c189505b8b4a372c4e98bad100617bc2f8880106760ab4477831104de0c4c4ec89430ad64154433889b01b2)) (q (ReplayFast.packedGroup 6 0x1ffa6f5c5fd1bd5469e3048816a34b0cd43f051a399461f828d0c19d06820b0a8cfc2290dd546765f587df177e241c33d8510a3370ba40cd86691aad46660cd8d56a32f184c5a15195979e3c2a6a3c1610736240460a8d46a32719ac336883c978b066c5e25191935a1e3a5e2c3cf178a0b1a8c7c54b231b0bec3ea518b853a077a8c4c29d230f1d4473a51858cc21f2432e49bb93760b128c1c19b053a44ac4808398a303032c063813d02dd45fe6778f3b129945f64ee89751af145ee4d48beb0fcd45e682a819d032a45de037917587a20f2458551739ac61aa28b8c9b313a545be3378de48c9305cc0b68649027e205a8b6c5eb1e1545ae38983470fcd45a60ce8d50a2cf1c9c3928030a2cb0be48b1c08105ad4586016802b0e85457e19682da9c1f383c353515d98b6106a8adc6b9088545661dd84b50815455e1fe83ff15e945561ad835d00612dce3f987f106b60d745b94c958fe61fc434a811f1929454e1ab83591cc600c424b87f0a2a30cac191914384b2450a8a7c9d90fc145360368bc30a29452e2778440a2930ecc205514789de19928a2c7470f5d450e0888366a2830c94127832aa27f1e345d287c0a27b09ac0bf8214a2770c9419482811d9544e60da8694a26f0d14170819b225544d6334874b0d0244ce6b89131983e26a2870c66921c237ba897c34902b60e82896c7e10fbe0d241a3847b21a144ae4bf88e722531a0c893c7b90585449640289e11ae143a62e587f10fea097487480310926448e32d8665028205b2874c117023643a2890c47307a5447e393872505aa0b6408d8030a23b19b4157889e9613065458451198696445e38987e09a6b19b41578906879b1c1c33387511a6a20041e686a11312362c5f589ab0fc20e243c743cd8ea234d440091170ffe199c38383cd135626a44bf8beb16de1a043ef87e11dbf11fc084824322350f363a88d350ffe12b41e68801222e04dc33387070f1a21b443b893712363b7c3408b3113b61f7c23d862d09b13b7e25683a508f210042f584d89a6b1d44333870713ce27944f4897f1b162fac4d68b6f0d0230dc69a87df0fc2090c0bb847f021221a44578af7033d0f363a886670e0e0f343ff89e713d225fc4d68edf0d010f3688c87510cce1c1c4d589a9134e25fc5f58bad16de1a043ef87e11002090c1e68109222e446e58c910ea2331d4433387070f1a1e3c269840f0d0225ec5988bad13b620043ef87e1222e443c084823f1631445e3a8870704e2099c61b9115930e1e3a889c33b0b363412888c1430131443e256910d826e2bca885c06105620b12884c01b087d2c5e3378b16a20f17e462651058bea33ba881c5fd189944062fc87fea1ff26d45e850fda1f60c4259ec06d19ea2cf416250fb82f208dc10b50f9929e27626f5c75707ee37aa86fd0df13b543de0be81a0a1eb03f483f50f38e0e1e32878c9d311ea15ca877cfa30f8143b65ee8a0ea1d70a541cc4ce385c6338a874c82b0b961494332865f096e123c3e8842909e52f7652982e106de43145ee88fca1cf09741af4c6191d22cc46f7460198c218026f7c19b1bdd2f165e28514a1cb24dc26c50e39a32313c6b350e19662227286fc9ad0f1943761ba90db8eb220025f8c73717e143661e78d18a1af0f2c20b50d58b961fd2869c74b1001434626c90cf805224f2866c3d10e123ff2865c69d120d43262cc8510a18f2eb47f450c5865e3f02861c99b155143062d4870d0fbd42fe2d5833f0fc542f619e90bb8e1e1f8269acc370e0e34d45b750b984d209cc0f150b7848a1f8285ac7050fc142be0e381e2a1430bb40b0839ea10f1c2c3c750798ce607143514c07980e2702834c3b509120fa25cccb991451417e35983e30d2d41761fd8416a0af21744324c098a56302420b503f855a2382818c635025618f2811c4d509021e327dfc18f20612e660508a5892a70bfc06546d382be041c31b426fa00a0efc364869284931d2481140a1855a028412486d3143609bc55e833b20ba0dbc170895315122e644018bb710021d9c82b8fbf13b2274c4ef88e711de215480b8313073604c47f8cff102c53efe170833b0fc21bcc81f899b16ee2ad40c78fac97330b8419d82ad13ce27944f688e717d623c442a90171b960c4c1cd859b0b5a049482f4953a12e1434170836f1006279c4f288e717d62ddc7df8b99032215ac4a9505d8da60284124826f1069415e19d82ad05ce3e9c4718bd911de277c1898dcb0262166c82e4fa5830a41a2733c8e7058923362af895e84df286c156830310522ae41b7832f05c2399c48088ff11fa239c4788bad1f7e38c4189831110062edc4008191026209bc579874b21411b4e50788cd06760ab47d2836f210e291c2d28dcb13a623bc5d6831310062edc4008131055a274c477831104de00e443388cf11361b4a808c6950d321acc1f34c419882372a7d3c2e719c53e96466833b055a14347d385e50be20dbc82b82e1202241e44ec89d311ce23bc1628fa50625415e2f2850d05ce415c83c509789f213ec797505785ce277c42a90769bc71d941fc8de318993e9e286836f210e3e9c401500985321c3c3c74f9d9b9636bc31a4f498b2a372a604cc7112392de61719096919b283c12480a11e92295c1568829119a2de41b7832f05c20a741cc890111fe23f447388f1175a0b147188fbf0626) (ReplayFast.packedGroup 6 0x1bcc59a535582060e6a9a9c27315e54d46401934f826614b26e2cdc512994d361a4934b8b5e1f8a9a4c5ad079614429a3c0cd064937ce14a8df2a68b1c3c14d878ea6871a4c34c81f70d914d062b987df088a1bcc374533f85de1f128ced19d07a94cf61a3870f13a94cee03682caa673023c2ff852ca66f1c3c3f0823f0f1d41462589050980331c45d68c00a66b06bc16d533386e21d9c4004c6f80260bb46374c078f7e17d4603533193ce27944a18beb0a224cbe3ef932d877e3272995c06d26533394993cc3f23d94c9665191eea5eb4bd44e153238a0a021416d5321894612c43c6531f8cce33da6d4cda907314c7614e83a0a637082c98cc66f0dad4c5e3a88c329a4f0d546935315a3ea18ea989c78707394c461208398a61f20843fa530d8f7e2cfc342530b8e3a34aa984c3691dd14c1e0aa839a981b30343df530581da0ca2652cca50a254c0e37e8682a6030cec16252ff8e221f7a766c8e517d60d3476682ca95e3169457852fda19e136a97dc93909b54be62cd8dd299bb1c1c66e52f78b4a386e37b8e1aa5eb2fac979c59b0fbd4bc62ef8de6a5df1d4461e92ed8bd6213a975c32d05954ba62d28dd2a5cf395c2d292e593522fac6e952e389ae0f3c3c691310d01337e2d28cdea5c3307c4a652df9eae48620e1c2930386078a84dc2af21354b765d68bfea5b7032c064805301394b6626d863aa5af1a143dc82c6a5ab11048a48442a5a700e4968c8b703954b3e19a8a42a59b0d5419152cb8dea1b52964c9ed10aa0e62963c00b01094b1611586eea57b0b6416a811b25794b0e16a92c186a20d4c01852bf85b20b5434a86970236125c95ec25d00614aee114832305121baa95cc0eb0081436e13390daa56f1f7c3f1870d067e340295ac2f705f20072959c2b116154ac62b1801d08794abe14e87c1174a1e3a956c5092557141c00752a98932047c01852a7821a03c2952c9050ae615d440184ab025e011c07c827510ce21c4579889b1086410c06b82b3120d4a8e2f287bf138627044e58d9d192e24145d6897507a20f3c2ba8803203e18d409782751d154a8694e85d11cc2307494fc3570fe53da62bc8573025e03f47b4529d8fea1fc41ac8c1ca5372bec1ae87f4a53325fc47391270d094a5e277854d0cb534b63888d2c9f933f2431a863709960404583529590022edc907826915e54a4e014899f0e294a4633e9126a51f1f0459f8d18a51b01ec04180f0a51701bc7e68c550a2524be228892f11354a2626a85a324c145662219159087d021e02b8086a50f28b451d8a3107f63794942c74914714a0e1d2852aa07701b40b0923f015e40ec42d8018a2f345e42894b0396063bba940c49707d149fe3a48faea4fb17d43ff527b8cd23e4a93cc9c3183e47f293bc48908cd49d612a82a89a8f0bc46a35273822203ba938c5e5207949be1ad8e62a4db0934116526b879e325a706c5f51c1949a639a87f2a4cf044c078510d89464432932c2d705b60bdc0dd52638bfe0dcc40352618bd618d292fc8210fe149761a287e696130f441e48b08a3a309c48e8525b82da198243acb8b07fa114c43a52578cce494c928903924ad496629784ad0a5949465b7893524a1495e7e88af303be090458c5039838e40e43515255811e14b409580a8a4a70664928c1931615493e28a819b24960f2416382cb0f720ac48d686831086091c432524d8bea3012925c195055e0b1a924c6b924812f160368bc4a48f1aec5bd4c4198822dda922c81f1029490e0a180f0979317d46b3479d8f3a19825e2c3cf17922f12920c5590fa148fe1a0819d059548f61fd88f98bc214aa1bcc8f906f148ee047923a8273034c1b68138a47717dc296523987f60f3c7ff5237935a35c291ac5fb100501a61a68069059548ce2cd8c96978b066c5e287b916e148c61e1866b0d0948be2fa852ca45b0584054522b98461372914c5a519f13d562c78f54a44f0d0414a8f26a44b18dc911cdaf19c948862a788250fa9487e33386a2a43b0dc490dc373160d48662fa8802a42f178429652158b4a1442909c559087d48463ba86191035483e094812b1005483640d879f102d482e3a49209853a0d1473a520797d623fa902c2b1120d480e64f89aaa3ff09c48ff5201830205dc16148d191a2072a8ffc265073147f63338680a3f7128426e51f98c7a128c26d51f787822c2a8fac78b074147ce1aa82daa3e3163c32d51ef8b361f8a8f6c59b0a253ef61a08fbca3d70d0416191e9847a0e62028c06700a1479e2d28dcaa3cb1dac41c51e38b4a339282bd0570029478645681a0a3bf12b435051dd909a23fa8edc28907094766114837b0655475e3b38808a3ab0d141cc5063832e418a80ac3432029304e3e18c130735474e4018bb70c01474641f910ea39f0d1403685a52391473635d82fc978701b45e18cf8a3971f543e886b505f93d567aa8680a3930b1447391c793b233923b0c76110d947163888ffd238711fc3ef51c1808e035a85dc34b217523de42488f699e333c449f51bf8b5a1f7a135c26b10d946f625591bb874e113a8dccd830649444e0369112a36f177c40d48d986da236275dc3771d752cf61758b3ca36b1d5c2fe8806a3670e7c0808398a36311e423d8510a35f46b41cd810301fe144a8d6c109020a144a8d5c9cb12ea27244d68795072218f28d4c7570bde)))) (q (q (q (ReplayFast.packedGroup 6 0xb0a767c3571d9d4c3e2e5930ea993208476454c785e227caa62c2f11405530e6658c6324dd53062a986b91c4949be3f9926f0fe13ec62c883cf1f6235a2a5fc1a90d2d52f63ad884f1a5d52ee3a88a9ea9730a7485054b7834e0b52a5ac7f518c61fc2a59c1af0d3152c619a836f118246941cd83990b3e16849888b1925290c2618486d6a95f007421d4227844e0102a56c5cb24bd52ae0d5835b05b552a63378f749e3752a41ad835d1e3552a616d94a10a3e2fc43fb54a78f4e197aa52c329028a03c2a51c5df1aa5528604182daa93f1df440d549d914a058a28ec69907ca1474a4dc7f729330d641ab8030a92f1fd43f8835917e152562248b069e3700c45f88f1a9def00f477b5493903e5246a478ccb06ae398aa47c81f2539368e16a8da305b552363a48a9ea54320b4950548b8cd2347c37e8b58a91313e45245311848e4c428f4c24323d1521e0788031028a0d5c10f8322a90b1f04a41cbaf1be9520616f82d91e6151fe3b6876f008151f655d8591155d499e1948323028a499aa3dc19d16de091c16145c39e1229622dfc5c30b7e00c2a3cc11722c53dd61568f74a60719a49815477822203c2a3ac2e3221551ce8aa87f328e3096c16d546f8c360102a36c5df102d51ae41f8b19055e3ef2a34c1b522721a5c24b92bca8cf197c331849109e5108e3078ec910260a241bf93f1027e14dc2118662a8cb183c764881306fa2d8429b94638a0a0262a30cbcf243121f643e88a2a8bf18d436992fca8bb1694676507182b217b4838545b95f61baa3cec35906ae0c740188b2508ba16323cdc79b0f3935b62cd85a5143235b450d5459836a0b62a2bc7bf14a9515627c85050109514e1bd83230506206a76ac14d1da9132e1fc84cb08355146333930ca89f17242e68030a89b201c6c6921ea6e71d449b98c36845b1bbc37482830459421e14d9086a8970a0411654498b8a171ca23d1551da14a6e94d87f0a88b1cb47378c94a887096c0184c57967227a462b54418bd637b21dcc4bb0772119aa1fc00d08c208ba951cd9d0b221d44951543d822a05b2a1dc6f7147150e60728328a86b50d451d543780364b6aa1aca37079a28faa19c33523dd50c60cf81cb116622a2a17c347285b0a6c1cc542ba27a231c6805429887210f4a13c01b0ac947062bb857302624702a12c61328471dc44095421803610eaa0fc1c1243d507637984c90f59506e2d285eb1b0a279c4f289eb128631d45f589750a22144c29587df0fc649841e8810507fe1c4c97e5371a6e207ee0fd801ca83312cc844541789e6196aa0acb991455504e3d7941184960a9aa07c04f01ad50360ac8f26a81737d464391a49c7b0f3c71e42639b6e33b211bc5a519da276c4cb8b5d16b6274c47a89ad13b225fc4ee86fd0cd2337469286830f1a1e3c1e48179046e133c1318f2715e62324484883f16d6113c06a8065213a0cfc318810aa813096419154078306085aa02d401148114ce2ff8803026614caa01c75b1c7950063ad8a38a7ff3cd48d253fd97d646929fdc3cf27f30fec71e53f7a2e21f7a9faca65033628424e7c9cf141d4fce1708a0ea7e305241bf53ef805617729f6ca690e0e29924ddc06d13754fae38393e999ca28da6fdc3cf1bf54f9e51d8a2f1c2a28b29f2ca8f0cce3372942d28514754f8e7588a890b362a9a9f0c921082d4f7e2f68fd0a7bb12cc24384f4a7b7054474d522d80da0b8c91653d984161bc29ebc61d27ab1dd44094c0987f60f3c26b8c08a7a70a243be53d196f228229e7c27b040d4f364128812a7970efc21f4e4b95362a7c50b83450e0e392a991c28700814b2e89089f2a2d33ac43ef51358dea44d2050c2b90141271617789c48ef713e499147798e0245a22edc779007e1dea2ebc5d7005a176a7b3d0611ecd460e170918281431fec0505113855a444a8ccc2e92331473e33492caa05f0b84817512185c6473a7dec2e11f793c4e2628f129a8319bc6a04fa5874e448211dc23b1f492f6e13f8bdaa4db0624936511180b244429e4ce1f148926f617089bca78f16945f753c583721a629e1c9c1175a34fa9e0c32d00be0b5a9dfc009035e38fa9dec3b709f20f9a9ddc5eb07f6302258dc15916354ee685f8f8aa76f135c89f53b585860b2c158807280c3018416353b38e0a1c0c5835203a4061e329d8c01305da07929d7cc8f0ac536fe26b87491b7e3bba9d6c3bd08cd42963aa90a4a7574cc469d53a9963244329d3c5a51b6926ee19d89baa74b21344a653a381024e8617a82d8a73f17842b9539d86761f829cdcbeb15ed337e3338cdea733157c3625397831206ea47bc3550fed0d3e47b834e96ff2dfc21d4c5198a200529cac22b0dd54e4e19691a2a723020416d5137868a44dc8a7538f977e14429c6c00901114e2e8db8636a7130e6c1d08267053d4e1e1dd840aa70b0d1c3f053838cda05dc34153818dea1e3a9bfc6690dea35629bec5ef18994dee3b3880104e2487a88bc33d222d4de60c7897ca6ef063c6ac497d8f7e25f44e15279a4f21efa9bac52509fa0fa29b9cd8d100d4dc68ad914908814dbe1e88c96a6db090412383a0a6d7120c23e863ca6d308fc14f53678be24d961b98802a6c7216c00b5361837e06329afc6fd0cd2347c341935d865a063c16a535b8e1634025c2c74b170a35c29acc9d915ed4d5e38e87f0966b) (ReplayFast.packedGroup 6 0x46c51480c52a622efc47295a31522342c50355a39ca23cc416289f300da291aad0ca6b14ba2cf44fa554385120a043754bdd97ba28f26b6d2372b3a10a400683bf07da0d8cacd802d2b3200bc02082890dd235b41c05533866a3aca836ca2715ba2b245378ad115ae0a743a483351cf9313e7c78c4f261a41b2627cc4f15b541b68368ac89adb0024077858d008209ec1448369101e18243d9816f0fe235b40df86bf2a6535b60c781a70d864e647c78d6d158e2b5456786f52b4135b67c789d72a8656845608a8b0e9235b2ad0c681130a2154526959f941e52e44f9559d801a0fac1f3868f09125666acc959b829a05142c65599808230b4140818cab1f563c5cc959794de29941e68a68ab2b06ac0185593821e03baac8c02b0461563e5cc8a6cab1b2eb47f04d31954a34c45414c5d855a31724c3ceef130e395aac5ca3114723bbc5165237a46e562601f803d06fd561e14e87490dee39d2ac2c0c70192045404455838cde1a8aac0ca6914762ae45bc8a04aaff2a3c51d8d0b140955f634087df2a8b5514545557b8c321632abcc97f1b1655d4abbcf8f2ae155d65608a9b14f255ce1fd8d40aae31a1477e8a392adf066c50f556daada40f4627523789f648da627cacd158a2b647f08c4f1df955b656d8add2aa31efc59f8efea0db3e3cab68f8d261a41b2a97c8270cb554b656d8add152a554455f5237a46e54b4aa586af0c321dc4280952eaad355a4520552d801a48dc1b1952d2a9555b640089e712fe305434287bf158954b630c87712a5955ae9868ac8aad32b6c5138ac903364c32ab3c2a710661ecaa5bc2f7296d556e540955b15a9559617b82d4a807275c56b8acb15862a7caac9402aac72b7455185eb1579551eaa38a9aaac32b5c54f85eb1571557e1fd8a9caaaf555c552555d9f6a52e2aadcadd15462b3c55e8c571ddd45be54f8ad7159655643ad916eaab30fec53e555795062b5c93f8ad09f1f199c7c7555583a2063297bd2f715a54f0e9e187beaaa72afc90a8a94a5ef2b3454892f7157555462d28c96aa9f4b142ed84c6a46f48dcaa5554d954217ac55d554b807e00f41c25549906e1fc2aa3c5eb156955162d28ab4aa6f0b5416d82f5010954ae334930caa432a6c54f8d19153948de01f800d0c3254dca9592370d661a3c35a81d109f606341f383210912163291bc4fb001a1864a9b952b007e00f41b483bf07da0d8c1f5802d005e123c962858d2a5a10b435f8321101a54840e8816f031a063c0df939914ae275c3a395431ada2a2c4fc8a890cce285434094b910aa26126b6cd6d0a22386c4a29237143d35b62d28d6d156a35c48988b9eaa872b0c5478ab90cce1694717553f95322a1454f92f7153954dea9a8455293554d62c6831d0fed54ae27d952b0d1e186401f95372a6a1adc0e8818d0642163425f8812aa6b1a3c006836907ce1b24244848f258a16342808321063a06340f682d52a7e19840a895412a6a2b5456c8aa315022c0c567553594aa2b9ca9a5541946228f451d8a39160628b2a9fca5714aa1efc4e4953d935a54ee5228a5314a2395c52655398b4a3362a9bc68f0c3200fc1b4880d10721404a97842d08521adc1f0865d03a205440c6831b043e00c408a82db1452295c52a8f312a6b1f044e6885529e954be00683e70912123c20484c6aa571864a97831d2a561632a97c6190d8613eca9783bf06c64b14a99ca292a6254cca948ad8aa67275c9cd55319386515aa97c1a706c6163419082d503da0632a96c4fb07da0fac247841f098d54ae27d8362aa532b545678ac705ca4a3aa93c4fb07da1acca4d8830aa4b0d6401855238c1604fc32e552185122d5c32e865b027e203402085db08c64b12213c427091e0f9aa8fc0e502360ca278ac03108ba3c52a8ec6eb0e3e3b4ca1cd2c12871546e0a4814306555466142838480b3050c02c809caa2f0fec20b892511a554560658eed00412e5e5cb921eaa271b5c437898882af055c31b8135015954460e3950f8ebe1a8aa86c3cf271d49a61ad9268aa171ecc3d6827704961ac41535509807600f43be4cb789de32daa83c6b128d1541615a89b2aa0706a45b1532d935a248c3c6932d082d415e0af816120ad5036a06839e9f03033c7c04fc185de3f02a80c363087953fe40f94c2a9fb1bdc90454fb9bde1bd489954f9912a035aa7bc8db271153d61a2839aa9e7246443254f18cca183427954ef84f61eca5abc4c5029a2d5a826d1e9052e07920adc15b209953b63da87ad04ae0a9aa75c8ad10c953a6232822ca9cf0a7473a54e5822e05b28c8c9c90dee4642a71c59518510256022809486670ccc79354e19072205a5f4c33520ee2fa447f51fb883247ec20e54df840e081412982a8a9bb1dd440d54db805a0454279865c98372fac74c40ab85e6004c3e38c1b01552e4e1798013172553660d782d8a9af06dc95e8698a9ab101429b46578042031c06186570ac11d863b18760a1af46c486b54d38eb63ebaa68c07d05ad376e1aa88f705ae01f460e4da58bd616946ed87e329a21f0c4e089cb175a25d46d28c34a9a317ac1c383951bb230d26edc5a50bd627644e989dd182a2eb44ba8ddaa99f166c2bb54cd8b2235ca851c345120227644f391d507362bdc6728241252a040c85154cb86ae1fcc128926700ba0ca29cccc8f27323242613c399184e)) (q (ReplayFast.packedGroup 6 0x8c41df84fb197e0fb41f58363005e1af437486ef1de608b43b5876d0312089ca28860b2ce551463a394512a5a40de1b282db05aa017c16f903714d6329c52e50379bea40dc4f3568986760c5a029c053001d5a1e11386eaaceb088437740e981be03a4b3a5685973229ac53796839e623082b40c5eb184159d60188447001d564eac982daacb72a8c6778a80ac930c5c19a8a56aad739445144231877e596c27d85010a1232fc1f683eb06c600b4017846f0d7a3e3cb3a87f1105a08c42c685df2ad63c2c4f38c1528ad55ae5648a6f15b62afc5138a95154a548cab58c971386270448385a718e20ad4b3d9252846303bc01d800f04620744b24818cacff2a7455b9665186959f60cd8a0eacf70ff42955679877e59d2b3bc8030ffe1d6cb32567594aa59d43df55b9ab7228a2b3ac9c3183e59c452b5673885a10a432d5671949e29447918efaacdf299453393f50cd21a12b36c36f14c959ae59c8d2eacd3290c1b78a49186a3f8455b566786de29b2b32c36f14cd596e62783bf09f614049068cbf07da0fac30d86091a9600b421684310d7a05bc52b965b05be4b6c4f15663833628fab30c5c1197d59762db8cbea0271efc8098316acb75974b2d965f958a2a2caa28c96acbb2b3466993c7951a4f1c55b565b8dfa3bf459889c92b6a1efc5355659abfe1f8c6768cd2acab1d44b2a565794fa2a7c6348acaacab1d6c56556538c0e131ab28c80d098d593e140827b04bd5936afa964d15162a3c68c8a8cac9b57d4afb8c97159a3464569564b84461bbab24c18f14aa3e3cacc4dcf95922b5c6e78adcac8f2a742f58ab6a05340a454d56459e6627045d68fe114a13b7630c87751db9590eaf28328ac831dac375563faa86088c37586ef08c61dfab1ed62915b158ee962800eac73052402056378eb62942b1aca510dee294ab19cbeb2c633394b08562f964a0d5c824562d844615fc377562b94ae5804b14cacd14462b4c51e920b8dee482ab13c21f001d58965cc8a42aba7574c55256238af61ba4262877eac4334ec52f561f8dde0884007561d94d6372c51e561b94e22a246c78a8eac332afc54a8a411af6282ab0bc5bd0061584e37b9558ab93584cae487de989f141c6275615951a3f8454a56139b96584651d8dd31471583e64b8a92ac1b047408f82da989f13ec627560bab1628eab01cacf15022a8c7778ad4abe70a244094c4fabe61a3cb018c4eac13325c52e5607831a003ab02ca5d152a43b45175603892a40442c783bf14aa580664b8a4697a72f4c28854519732299453593f528a157fe4608a64a06f305481b54ef851253baafecd6d0fbe27644bf8681149d57ee06282fcabe713ecaf955ef9ada57baafcc7bf13862fac3f18abd1a8e2822af9d5f3189d57de5458c97158957d64c18b31179627243df8511152157ce2838cbeabe32a4c64b8ad8abdf307c5f587df1a2d57b61ec800eabd74b0416d55e98d721dfaaf3d5d92bce0f9aad6cac515b656b456c5531ab322b143428c1f2a61579e017822cabcb03b400755e39b1a3f8288ac29d0e921bdc88a5553aaa62b7267acad115062b5c5818aa497232b6c5418a2714822a9450583fb19ea004c5c855cf94f6287c54e95cf140557863f185a5151a3acc54755df95a22b7454a8a8315ae4b9c55f55dd9452576e8768a42aba32a4456695d115b154e656e8ad1152a2b6c56b9539157d2f765358adb17ba288a827d04f1481576624483b507cd575e5678ad915aa1efc5d38b16abab29b456e90ed147d574e52f90ed1461574653f8abb25ce2b4aae7c3fb1ffd3fb654a8a6f1fda2afaae6cadb159a29fc5508fe107f6572e6c68d40ab93299c37b8a68ab8f2b4437b8ad69b0f0ab46c355c5947628b451a8a3925ce28baae1cb9914dd57061da800ea7eb4fd451555bf92fe362c3409574ab7b01ec0075183868a460aaddc2f505ad56e61728a549dff2b4456b8eff154a2a0c4bd8b751ddd56de1fd8caa989f313c956559380aa564aadac9db234955f67c792f70f7e270c60f957ca5ef4bdc56c55b38a12003aabecbeb1a2e275cabe4d17958e2b3c68b8ad4ab63275c3f055af95de4692ad6c3cd15a53bfe77f8adcab5729b451f899b144956a6214848f07dd56669868a4e86cb00b40178364883f107c1d983eaab0f0d1451b4c4f89f6313a91bca4314a2283c19a95869adb275cacc8ac6989f48dc0068d6d189e1a3c5a295a7008203ac0a6858d1c82117411583e70dd61abc3bf55a7850a55b6112818ca6c30df40204c4f9ada48dc0068369077e0fb41b183eb005a00bc962842d0862313c0a68041185a08941bd956d0d7e1ae4ad388f726c1569e2ef8f8f14b2293c40189e712fe1a044eb9599959e1bd456a556d829a01041bd8225185a177c962800906d255b447b8089031a063c0df81f70a0202740638a592b32568e52a959da98e1f02acccf8f1386270460f8bad0d0a3e34403556da58a177c1b4956caa6b0b7c16a4c4fa58a0da4a9a858d01d60c840208c2d06f606340c78c4f0d722964ac6cf8f149e1a14acc897b2b1a2b3aaccc68512f62eb41e68fe11595548e99f8a269adb48dcace8429086210b41df8d6d0d1e1adc1f086b30d5e566472095430082548c0a695a30701569640188010ea25582ad1d543008204fc0a481d1031a08843738031102620e43fb9155065a) (ReplayFast.packedGroup 6 0x1fdc58e8bdd0d6259ca968cc670d523b6e01c867325a12f763f887f7163a1b244168ef309125a2a58ec32d0fb60efc2b5842d08520f8c35b83e10d5e455441b850117ba18acb028edb2dea1d44b7a8f310f82273442a89c1175a27244d689c3177e37d45088a5f1456325c68596b7053a498c70183a12362058c58e85b29db73cc43e089cd10aa270463889c311ca58145378ad7144e2a945208fab194e38c414e836d06d6019c0c883a122ae054476d852a859f1b9c1678a5514b25c5652897138eb61efcb88c9c1175a5c3e6fa8a42adcb2eb4528875b0ffe5b94526570d9fc6298a5d5c2e907f62eaa5d3c75b174e319ab85c36f14b55c2608183a081df163428480eea9a75c243df8acd14fe534c5505709938627045df8bad0ffe1d6cb83cacf156e485454653c7a78e2b3a678ca9515062a946788514ae0b2e7480257038bbe30c47825701abc23acc55c56ff9d66294ab7ec6f70f1d5bee41886050b1a196c2a29696adf3017c16d56f7acaa3082b7aca6921da28eab79ca6721da28e2a1dd43b14755bc64e48923167234bcae756ef95b62b443df866f13922ce469856ed8f7e2704b75cbad2dd358dc3ff56e794da298c2d28a5c8287052c0a156e58bd62922aa6d54d15b533d667a8ada8287050c2c656d9ad4e1ffab42ca570a024bdc3df952d2a7e2704b2a8bad2c4334ec52642cf89f60b3aaf3d62114c540de3cf87a10cc10b3e11882cf0d621abc373868f077e57641f395e70dd21bbc779848f0e8e1db411396e30a0254b481b8b992db25a12b71c60b0b1a04ec33042cf8dce0b3cb39c4fb2abd554e19d8a28859f08c41f186b70dce0efc1678a550a02554a167c6e7106259cc30586070b0a0b3ab70c22703195b6653196498bd6297aaafd5d907ce579c37486ef2d5200b400496ad007a1dfaaa9c7bf13862efcaa987bf13822eb4aaf95a505de0dbc508555f8f8e27045d695a506de29b45318a5d1b4a297aa4fca7b1ef2557c20b527f98ce29da373c2312c92497c6a587f7189e13ec28085090dce527c93996dd0bbe5b64b668acd14fe2a8493f8ad2adb30cb41df842d08621adc1f0915514aa3ccc4e189cd177e2154b6f809d145255ac17f95852afe5b6459e89f2adbf298c51a94a9156d5b7640d8e410b19527e118868f189e4844a4f86e90b0a206aa4fd6bf00811b9e118964924be14042848d4b189e0efc30d949f001e206c3738a550f7e2724491905d14a51b9e01d868f0dcd41963389064adb71e54120878cadb327e47c28a14ad872a2451a8d0b13fd5926118868f189e5b0c01d861b2da2527c27d85010a12206c00787472c921b9e35b83e10dce5552b6bc317062609b410b564984621a3c1df83e70d925764016836503aa1bbc2c695370416033452a956b0f7e2b9c4e188f12dae592453656d793922ce44d689c311e22394ab58a47194e5b5c529964914b628ac633806710770d149a2883b224d5b5e52f968914611b9e37382210b1a037c01856d589ae0fec90a8bc1082d344e53f8abb15422b4c26b83fb1a261aa2b69ca2f242a28d2a4fc61b007600f4a4f56d18c36313c90656c389f65b0ab67ca552d9b29145298a511606292282eca45149a292426b905cad9751ac57956c999de291282ed05d14895b0e118868f189e5b0c304850910365afcb64858d097e0102b64c0ef005a04341f3842d08521972b61c231189e1404284868f2d861864b64800f00823c6441c8814ad930efc35785df14ae29543df89c118e25b1464b96c78b4a2932b62ca8519de29c2b61c817241a20e2b60cb17156d5afe78c92acad7b01b465356b59532169454256af8eee0102167d6a9008108c611884fb06c60b3c01e803b2d6a1ba4b57877eab43568451556af859e5abc27d83632d6a1bbc284800f04165984ad483ed005a0fac21696b102ea11bc3fb832d04620efc30d858d0d86396c06681d5057229543df89c3183e5af480987b9148e294c52796b72d755af63df89c3183e29945318a5d14d2199cb0485a72d774c34340870b2d7353ac0cf56b7994e041c64b56b5ad5e598428484fb2b520d8c1f6802d07d610b416796b10462552401d803d189e186ca4f50e3853a2872167c4fb07da00bc01683630a125abcb3082cf0dd21bbcb56822c859f5abc27d83632cc214241f6802d01de16342ef8231077e0b3c30490e2859f5abc27d83632cc214241f6802d01de16342ef83eb086210b43fb832d0a0208c41df816f1cb62954b5a8085059e4b6ab5ac7bf138627044e589cd183e31c44ba88552a4214b404580c52d69170e52a85c3138256722e1cbad0b86290ab5acc1f298e294c5268a4f13e647f40b09314a1c7438c52c56b38602268a871ca4f14a2438c52956af8462313cb3c84fb0a1232fc1f683eb2b520d8c016802f085a1ba437796a9045a5ab4b5796b18c165a6ab57c03d0efe186ca7056ad81de089c262858cad572a2cb48d69115255aa637482830ddd5a9e3a88a52ad4b56e43e04dcf9592199c6e756a3952628fc6858a08ad4306940c6569f94da37d456e569d93862fac3f18a56ab6b2ce4ada569b8b1a197409d80eead3306c416a56979062198409d816cad2b0f34529569385ae07dc16d5691879a2a3aa28c3cd1571390625f8e40846308c4a2896612d195a3e478830ead1b13ec9ab83631de55a2e8aa9624a8a3))) (q (q (ReplayFast.packedGroup 6 0x894191832d2d620aacb2a828b03821a8c52b89892e632facad8567999e208c462783e92cf134de69b8efca78f2b3450f82ef278d59e6284800f11ee4b14b3c572f808255b478c82790f6557d6b2f8685261a57d45488ad90b4a2aeab2fd65f158d5c069bd8b06ade703ac305858cab8355b40e6804099e308c462783e90a1223dc1df868f19e21ab435a86b3202200b42478b1d065a5704b79963b2df71404aad953f2ab6577cb2a8a4d1a76321caf056f3ad5a4ab4b03d6d12c0e0632b68c31f044a5b74abd946eac0f07440c58f190656161c40d55c18a1223dcb1d850108120b3c2ed9653065a581c30595c1038255b49565607865a14242c6831f2b820704b0355c194a2294cae08a56ad632b7456b8a2715a2571cb35c74929cd55b6ab6804099e31a3c1188c4f07d223dc1df8cf10d5e0f9c237969b2cd65ab428082b9060615aca9694d32a9a1efc95689c3139227040ba8bbf10de2ce45d697071a5e35047f0875b0cde0704256813706e226cc0c68af30416242415b86df0006113ab56c5092c7559ae1188c4f07d233c4284868f0d5e0f9c016969b091e00bc1df96ad2cd6181c3059627001d59ae2c6966b00be29546538a46acd70b6c18f8a5914aa2944b3581c1031a4ab2b35c7bf2cd62722b56cf151de65aa43b696e300815a6eb688231189e4ab490686192c4f161c5a68040aa5f1824a9755398ed63c52678c23111ee1a3c62783e90a120efc5dd86c907ce00b42479537065a589c678963b0a025744a9c955b29a61efcab089c3177e2fac759970699e320c4b7d865b2246177c30393a100be33c4b3096550ffe279c4f28d8b17d6580caf48eb329f9598637496a90efd589e1188c4f07d2142447b8bbb0d921a3c1f3802d2a6e0cb4247802f077e1404b13963b2ba21efc4e189c9177e2fac49197072e0237f2b13cc4f07d21424364868f2a6e0cb447b83bf0c12163432e80eb063e05b440d86ef05ea4e84b5f805f016a0aa40ff81c129fa57a4afed5c115b2329c54955e995a6329c54755c19d6627646c58b16a9fb2b346538a8c97771a3c1f092c12bd60c8c192962715bd0fa6244836325821a3c19183252bd603b456f821f2b8108c61188bbb2abe53f4b3087f10fee20acaf48e5b07d21afcb1255e989f653f4aaf966104621fdc1ae915509120d6c3f8882917760efc1f586bf14b257a45278a0f14a244d4529558f97325bccb7a8a65142228ac3a594faab1b55842f58a9b142e44d454e4625807e1892a7ec4fb29f926f6aee8ac914de2b7456b8a27137a2902a7ed55f177608c41f586b90d7e5634a7e958eabd35aa4374822d0dde1424af4803d2d5953f6ac682312abe0fac35f86b9085a0fb4017802d06c656a465f8bbb29fa1ba411686ef0a125ac4b56558d8462557c1f586bf0d720fb45dd969b077e0d8c017802d06ca4f940c781bb03121bbc7c7906d14ae5634afe836f2dcd5a6e118955f07d61afc35c842d2b522eec6278cbf06c60fb4017802d06ca0aac9f281bb0312061c00486ef2d625a6c2ed860705160102aafc4fb2abd5cb652997259f56283aaafd72504621acc3568bbb077e330caaf87f11056140452c8a432caa37d4b95c9e72e5324846c58a4d293e3504b949559153d5ca6490905cae4f28a4aed95c2a9fb295c52c9727142229bc5348a2b14ce1d44a7e5727a1da28a2b92c4fb04621a3c5dd90110d1e00b435a86ad06ca4f94b8fd5dd14b14f962848b1c97772eec118881d09f61fc43f98495197e2c948d3c25920212eee27d8c4f04620efcb8f83ed07d60d8c35c86bf1776469cb928a8b27ca2a4ab92d721158e289451f8667033638bab90ce192c1d469e5dd802f0a12469c0c781bb03121bbc7c795fd158e38bc5494bbb859e5b9cb908bbb15162a4c5478a15137a28ba5ddd7192e4a16945638a25147e199c0cd8bbb13355c9655e8ab5143626f451a5721859e5b9c0178509234e063c0dd81890dde3e3cb908a8b15262a24342833515de5782b90cf8f1ada5c64b9085a5144a2b3c68b829d0e92307cb91c9a90f1d5c8655e8ab5143638e419a829d1cf95c7e1df8c4f04620b3c35686b30d1e40442808509234e5c7cb9056d594b629b45318a5d14d25b5452f5721ae4214445235721928a250c49189d92c1e37f2b8fcc4f04620b3cb8e56b5ad6a2a8ab8eca572e375b1c523571995aa169455c51a7805a0d9458ec2db05aa0be404242cf904a469a118c2cf04620efc52a85c116395c5e42a8faa9e6b3cd4460561d9182321c6fa4bab880e14da2eecc0d2c1116de53b8a99156e286c51a866f175508c652a82cf046216dc2ee85230b1e1a3cb0e568b950231a4567561d94ae1efc4e18beb1b060b6cb074dfd95462b5455e8dfd1501583e3f19601866a0d1451545dd892a163c34783bf0bba580456c8a910a22250c4ec960d2c3958062c796090f7e583c4e18bbf17d6372cb0696d28b6f0b3c1df96010b6e2a4456c8a6b0b1e386446056018b6e163c1df960097bb1f8c3ef8cd30dee23045344b1d8b1e5802373ccfd14ad0b3e52a86e717ba08c416787f10fee5a2c58e4fe38d62589258ecb1d14b214043df89c1175a31c4b3f970d1fc6296c52f96cd8bd633bab45c6e717ba08c416787f10fee2c7441685012d9959ce79896f50f82273442a8a4321da28341b78fc097bb08c437382cf0fe2) (ReplayFast.packedGroup 6 0x2d64aef955b10765954684866f18b603ac192858d06560cb42ef820b03e645ba684ca7b1596510455b4c5b97820cb427d85012ab6577cb2a866f18b6177c2c3916f0656082c0f94c5baa9e55b4b9481c113b252f4759956097830c9474e85872a9e55b25acd6f32ca655b41b38e9c83df13ec28480890d661ad4356868f0a020efc16796dd03d21f243e5836702de0c8c19295150416161c40d874703de2f045ac95c49783573c5e0970696b31ab4337834514a607ce37b8b591d6507be6fe8c5b2c0507a640b88150c323c643be41bd8a12140427d8231063e0efc0f783ed07d656a41b1841f005a00bc237842d0862528c3f887f7065a06f46a5968d0d7a4a843cf8f8f037e003c0ba81f30f7e270c4e08c1f18e207a4075858d0bbe293c5238a49261a1a04b5b8ca70a5614b4122804507fa2c2a0f4c4fb0a0207cc284808902de07a20f9cf8f2ad2288c5628a3d159a55340cd82e10eb64a646cd41e99f1e1404ab487bf13822eb40f48a351462500469d41e989f614043df89c91672270c5df89c11f1e07a4263931d011603145278a472b32342c0cd89ee83d33e3cab681c1149e5664697956e837b08c427d81ef06c61424b1d81ef0d8608c4a5184fb083e0d8cad48509063e313c0078d092a92176cb7996532b8201040de81f303d20a2a684c3bf0a1207bc11894a3001e3e3c3fb84fb06c6313cb68832b0b0e206c3a38d09031a063ca984d09838229547c78d08a94713ec0f783630a1208c4b1d8c4f046207bca6984fb07da00bc18f83eb0d7a06fc216802d083e0d8cad483bf2b66528c7c7965f2bea53f4abb897b130626cc5e597072da60af469b54fdacc62892a69c4fb03de0fac218841f06c656a4284831f0462313c1df86c329a6003cb1d85db2afa5bccb2980412b8208940e681f30515534e27d83630a1258ec27d83ed005e00b41df96dd2b66534cae0803f29fa2b645628a3d159a0d1469b54fd86ce0aa474e81ff05be1f0451489c32a52307cb3854d3837a0d9c1914bbb8ffa428a0f7c509001e08c418f868f03de10b427d84272bb214042b08bbb08120f9c017802d189e4b1428084fb0ac25bcc1b38e9d2ada594c3a38a550f7e272459c92f794a229246348a449777140420496f30a124a8492f92f6907754fc55145b7ae322a3a0f7c68f0a122eec0f785b7001e08c427d95d907ce123c017802d0a02102418f8c4f1076528e1b396f3064a3a742c3956d0cb61e7cb29483b89f6576411892c52de60c7c1f3848f005e00b42808409189e0efc36481d52b82594c3a383672a820c8c105883b15b229fc5508ad3159a19bc77786f72a25526e43786d690771efc4e189c911ca21bc4d68b392c06526c5468acb14f653f454e8c6700ce0b9441d549b8cde526c36b86f7153d527e1a28eb2a93719bc35096130dad16de284800f0a0213ec18f81ef1776576411883bf258a526c358969b2a5a534caa687bf138627045df8bad2e0e1d6c2db8d3b150a5ad464b549baba21efc4e189c9177e248cb838dfd2a7e526c5478b0314e1526e3df89c3177e325c90a9719160629da0f7c4fb17760f9c2478501081257643478509046207bc950925f2de64bde364963b0bb6594c5c8d5c1001d07be284800f0a0213ec11887f1063e2eec1f3802d091e576434783bf258a07bc6a586b10f3e2e442ef92f6a78f1d6c6f3531d8bbe2eb4638852d153a528c55252f794aa3ccc748c9c11c8331c4689d6c914912e46010850109f6142404484090b1a131c075956d02de070404e80c50a022e4452a96f11e6507be27d95d904624b1428087f7063e14241f3802d0112313c1df86c92a925b74b68816f065606342c381c103da07bc40d80cb0e8e344c3df89c313922efc4918b392d86560ca4f4bbb89f608c41f0949b0462313c35b86af1c82142400783bf1d222eec962968497770efca9684450b162eec192832b1e520cb410592f72caa1efc4e193c710de19bc36f4e91a9c216142c392c5064a5b441954e418a12003c35783e10d6e10a4347831f0462313c7208e910c0e182cb134e91885208c4a93865a9c83182432e881b02a21d1c5dd92c50b1a0394018821f0646063419681c12bae58a479887c11392273459c88552b0633c6565931d143d2eee720858b0c8f08ac19543e9a5823a44af5431f89f608c4627831f092a32fc66192c1064a03b45dd431f8462313c1f48cf1085a0fac280850907ce00b434788f7077e0c7c2b086ad0d6a2c74b56832d255a581cb7d431f99e210b41f5868f0a120c7c3e7855d1c7d0c7e627823107d21424678842d07d60f9c016868f084e0efcaf496ad2bfa003c28085672cf25bcc323831eacf30b6c05f82d4974f2b6456e8aa3159e2a043df866f174d191e30386472e5d0c7e280858d063e06340e096ef14aa1efc4e48b391a5e2942afec609241957a6280856711ee102428486c92a6e4e8402f963b001e5bccaf485db2ca65702af4c32d0c12163418f94fd2bd206340e095fc99e308c462783e90a1223dc1df8cf107da0facad4841f005a00bcb3c86b90d7e5ccc00792c52e6a0cb47c78d6d2bde1a045988c1f13b626a4ad88a2515aa3f6456757358646062458e57238b4a2a32af7cf8f1ada2b1c5618a1d158255143a4829d2bde5c8ab6ec0eb0c365b72b99c50911ee0b3cb79800f258a3e3c2ed96530082)) (q (ReplayFast.packedGroup 6 0x94e15581bd0d32094c2df81b7035e3844196858f0dce2952773cfef150116fe41386b112ae3c0c2df8ee70b020ca2781c82709f64fba129c1bd0d321ac41558253036e06bc70892c1092259e4ac7837b06fa0a9c78187b2ab1f0cac2be80eb10321dcc781c771008138462c0962a84a71ac4155895704a638442df8ee709c30ca419180e506f62d1401882a70ee213843d94e118d62255c12c81ad27de4c1427e800e97ef255c19142538d62255cb0b825304b20c8c1bd837d17ee0102155c1bd1e060aac34c8c5b08be384428392b9164a3ae41ac803108ba5ab295cc2592c7e563c75c4e118d621e7c4ab86ea88bf58bc3f842ab94b229540de86992e6a3c0c0de869918b6117cb2a85db0d92255cb2281ad030e2c94aa487f706b23cc415580310f8213a44e0849b175a115470892b8ac8b1a6462d81b904b220ee3fb90490b7620da3d4cf311075117e52c8a550d6206f4781869918b6255c950845f035a061c59287f10fee1e9c3cf87a906b200c424d845525720da42808f3313822ff65d68bfd1fc2591a95cc32b05164ae222fc6b11e0606f434c8c5b1e62255c0dc8259260a117c2ef883a98b723dc0db8b2488bf06f478186990d6206e412c90490f4e1e7c0078f3313922ce422f96450372094c4ab95ef01d6316a22fc45f098e0fc4b14cd4114a13c0e78196290a0e1424b1d84630b164ab411586470dd6550c3bf5151a58a08ac0c684630dd60a1c3bf4f03ac52454456e830315b65cdc52081bd0d3206d451387bf15a22b5c3a4866f2b8e270c4e48beb10de26b459c8dd31d663c0c36b90090d465ce6084847528555cde5688ad719422faca4f5685991220028a8d68522a25c8cb9ac1a925595cce5678dad15a95cbe0de81b30d315bee0729606a2a358a48a896fb2c794546b91895722a1450e8a1832aae57585cb835729ac7a5bec1915723837a1a62b83c6610866197ab7dc3692c2558a6b148a58ade3169487c87e2abdf255caf781b8ac5329540de96272c515b760d792acac5358a48cf96d30d6206f43df96dd0d315bbe3a38446adbb255c375874717620da402080eb0655467e3b7919eac2f16e4b0b5409a81206e2b69c4630eda1ba2b68c1591f9142d61a590b4ad871c14585562989f658a2b4dc75b1bc95a361fa8fd0a7df00bc9f7564586d25912b42c1bd2c4f1424b1356799cca542a6e8d6b51ba1598e10a8039119d592e67f8a40ac273cc479989c1182a2eb4b09562b864a0ca4140822eac53142435786b10a024bdc0de96278d3257d628393b3835e003a97bca5925ee2a4453f8ad9159a28f4ae68aa106e60dc4afa83fb13b231dc9a693b315ed4bde79989c1175a3cc460a961313922ce441d87fd25ed584e40094011fc2428c567560784b20d9aafec1b70d3157d660a95f51e660fec53f55f59b16305479995e915b557be12c8326abd33504566431f95062afc80c8ad6837b06f424a84fb063e141c1f655d7868a28f2aafc03d027a519a627c24f0fe51a3e1b78a588bbb1774af8431f863e141caaf431f8d1e13ec0de84952bae313c0de831f164a577e2c09140abaf141c80855d1a5822c7218fc1bd092a313c18f803101ca047c19255cf88ca003a18fcc4f037a5744ae783d92b1e0c7c35b84fb0b1e0efcb1555cf89f606f424a95ceaba313ec0de84950d5e573e28383e6ab7f339451c4dd19542374451855a9959a325c546559989ce594aac9c7bf13862facb2c8a56ab1f592c2c19140a29b28d48a689feab1b093c3774dff89ae0a746ff8972ab0b563cae1557f93ce55f663a8d12aadf05645794b4786ae2d1aab4cca32c1d556e6148a08837b141c0de554f905e5b8aa9fcd71144954eeaf08ab717ba3acc2db5531810a268aa96cf8f2b7d54a6303860b0081549e4d4953aaa2b16945235513ae462adaa53d4a71df628e2a69ca59297b293cb4a8a56a94f3bec7fe8a1ea753436c11f93a8a94749ccac9531da94e19728b7cabb1b37169479a4d1d945e066c50a4bf997f229ea62dc041039e0a2a5fcccef15392f0625b84c50f6520eeb1b8c20883f2a6c5618ac92aea315c55a43eb90462fca118c9e72dd107cea958efb0dfa53f20f7cd670e962fe20f4c21f031906f611884fb0a1207bc1b1963b03de13ec1f6802f063e06f41f586bf037e1ae4218842d005a0d8c2848501077e07a420f87f10f9620acad9883b028656140f9483b811205bc06581f394b2294452796551f1e20ec0e08a4d031a563410587ff13ce27944a1886f03e52d665298def141d20eea5e86a32b1a26245df96c2883f13ec0de81e903de0fb4017831f07d61afc0df86b9005a107c1b195a90a1208c4627800f06ce0c940758bc083d306f427d81ef07d61afc35c8431085a0fb4017802d04620c7c62783bf2dba34741678f8f037e13ec28480891ada003c0f487cb06ce57bc0b78323064a1a04065820b0b0e25ec4c1881b13222f2c3a3970703e72d74abf41ef89f606f428482310d665764b1d81bd09f61a3c808848f0a021acc20495d90d5a08c41df81ef0fe2207441595b303e629ec54e8ad1156e3de49dd41f383e603ac2c685df14b245bcb958d6683e72964b2a972913ce1ffc52985df2a9e55b40e08b17131e249482e41ef837a13ec3479011091e00bc01685010d661024aec86ad04620c7c62783bf2b6607bc2ed850109f6) (ReplayFast.packedGroup 6 0x1f044e18c1f0d0a0f2417487c113922ce435086a313822eb44e18c21100212b409b92051fa15ab609d9683821a05b2425c2ab09f63ccc4e48b391a5e27045d68fe104e21d6cb418d41095a270c43788e5183e3cc47c7856b149e212c5068a2f221e41e41b78d251192242448382b7856e000c22786d50dbe1c0489e484b84e204dc25687791096285443680391a4a340445b806f2496072a425c77904e212b41b791990336212ab4ed13d0dbd59ce014928312260f4ab09c7c113822eb44e48b3918421a84400910f074a243c1e95571857a241a425d10f0d0a1bfc4648909074a44f42278b528f530aac2b58f3313822eb44e48b39138621bc5f58c1f2c263e3c52787a906de294452b957126f64c0c3fe86fd1a5e35046768d1f074a11fc121817716b61b5c256884b0429539e6978acaa9af00bca6b53df8eb6299a7f1cc312b990aae1558a5893735a74b56483b87824f7a155c9b90d163f8c15594e70e46141c34c967315a61d44b7f8a2314d62b4c391883b1bea0dbcb4e89ed2e2e28f2b39c68b1372539c39186990a0e59ccb7fc1a92b6559ce34589b929ce1c8c34c8fe3055659cab56c1b7164a3ae2b39c72310760cb4b4e9672ad4b455c350569d84b21c8c0d7915508ba08b2b4bcb250fed59e66fa8a5cac7b30546c58cb32c15539e52a8fe305561efc4e08bad2b9a0dbc52153fd9ae2287a88fc03d0c1638ea155c9b905562fc41ac80e51fc61c8c52a8c312b9a0da41924fe393721a2c39682ab1fc6447c34c81b7035e2c941168eb908ba455288fca5513721cb415597149fc726e488f872d05563f8a88fc72d0b7634aa4dcc9b914b13fe664f89949fef16bc2d68d0097230cd4a7349b994aa3fdc5c889b90d164ff435b8a431ff21efa804c68d223d3fe6b1e89c1175a3fe4b5389c1175a272459c89ad13862fac40087ff141e294c1ba900920f259e43f087df0f1a4c8419f847b1f1559e652986f30e1a141c34c81b7035e08b4007845d008600c407a88652236210cb23c6710d4158f652b8a432c7a1efab22d321095a26ac6c58d40ac7b59544e189c913822fac43789ad175a3c14ae68a5114a658d43378eb326420c129fecff7172226e434586c914864ff4a41cad52cce4c5a9fec1b50d321efc37993fd1385402e3868af6966b23945f5939d166a2dda7fbc9b920162e44a41956b0f7e0dbc4e08bad1002412c7fb955393862fac60a833b273a1bcc70954839722290a805cb911372290c3df89c317d6295caa996ff14a126e652c868b1372402c38d9626937326e452a4edb90ee24f4a414e1391e6279c18888010416384a4dccb9120161c6c358868b13712ec61fd89c916722ec463386a906ea0ddc76d562186760ab418849b99e6627045d68a431bea1d1c4dc54838832106c23c84dca01729645c886af0d62520a182c33d067e0c148058f8aa90729543df89c31392270459c8bad1486283c5288d411a5e3f8452283f907ea0ddc7e882b513691a2e34581bca76f520c3df4e95975a37d25fecbcf1fc12e461558b910e4a459c5fe80e525824eda5fec2ab1722459c393872517fa3a5435b8a550de63ccc4e08bad2c42296407288312db2177c2c68fef0a021b8437281171cda5cac1b495a4ac433ccc4e18beb0b1e374274ace9514a94ede284850706524bde115800e9fdf163437283289d2b1bccadc87c113862fac74a8add15ee290274ac6f32b723fbc3e089c1175a20c407292f70dc21b9423184f32db2177c27d87c101ca39b41948369022e2ec43308e950ea216da97bc58d0bbe5b627f7c7c113862fac2c796171d2a2b7492e8a409d2b1f044e18beb0fbe2a0456a8abd0ea24eda708d2f70b192e467f78bfd05561a2c5c88a550de658f43a0802d091a126424984fb14ae2964b2a8e110bbe3c1461089e51d2a2b9a708ca592caa163497b85010f7e27047088bad2c425ad2b1ec02f29ae0d4412882df06460da4b18ca592c5f1f045d795cc97233fbc5fe82ab0d1a1a2c364962f0e82123424c849314aa58c42ed9703172158c62808cf4972314242c680eb0a0e140420484c7172158be017802b29ae0d4412895eb05ea4c1427d8084ab9b5954400558f9b163bbaaa0c9e713ca362c5f5960315ee582a7f7c2ab17fa3fbc35b86f32b1e295c2808af72a81563e4ec8c152d4a29527f7c6f30d922964b2a8fef0e8200b42468499092658f47988c210bbe163428092f71e621f0461089c317d65584ab1913f2c622bdc3168a34a5ef20c432d855b2d2d3fbe128825d2e5229625fec2ab0d1a1c6c35886af0e5e2ff439e4e1193862fac6e8c7df14ad2ff65fe8dd12bd64b0c03e83009ba3177c3798a551e621f043d489c315ba4e6c5204bfd81ca1e943d186f309f6374496095eb2c1a0c9408a83690cc21404ae68ba70f7e328c4e087df175a2ff4b0a85a5157d374627d850125ed195e17f8a8089c3278c3df89c118e2270c5f584e12d3a14acb5a44e19dce37443f183fb05ff29c42d28a7684a706f434c96dd037a1a6412986af0d620aac4ab8e11037200242708fef104e581c072951f06560df452b84fb05fe140404e865714aa1efc4e18bbf148e28a4526922913e53fbe4ab8f0306f60c745a282a72af61dc425987b29e075bec19544e1837a138419487a701ca00c42c5849a9c2306b495646e7968a0c8a2dfc6192845))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e3607296171fde5e2e08b8660af13117496257879d825c02bc2c7bf13822eb428397810dd61bbc3a3858b10020da419556a1a87211743775439a87200c2a0fc4472d421d1ca0f5783950249ac549575589da5d52bbfc351054a5dfabc0c22b2b655dfe11181b104bd5df68aa87f4aef73f34bbcc63516321284bbbc9392ed5590e11184471622590aaf4c91908013636566875b18fa1ffc6c695e8aeeb2764851977386e25cfabb8c8e721455dbe3b283ff0d4106660cc8a54aedb136c31a576b95e6136c0ac8638aecf41cc5778958a80f307c478907310d22c644678af302620c54a038312ae8b28ac8cc8a10938b005c0f242b7938627244e08beb23862ce45d6895926f62eea0ccc4fb0331090611186ea8333066415582b70d8e09044e28a4eae072e6453249c58e3a06f4b81840d0f064c2c4e28a150f7e270c4e089cb183e2eb44ba8a1b0cce1ffc62687672a4a163c2d185a72e865d145cc8233142200c41ac87f6938b4c2c38e81bd13895d96333919905de4cfc4e18c1f11ca0b0c7de8b9f068612047ef576389421a824e2ca4705de4cfc61089c3139227044e58767177e21445d6897513895c0e38e845d09d6171424d55258c6e18d4907886d126e136c1e8847d0d0127164018c4d0cce1c743ed86cb081a1e0c1b997032ec62714a92975d88ba13ac24d5525ae8628a2767d7671d9e5492ba1d1550fed2716436885905de163c5928637138a08cc1c88017208e064c0f2424185560904527556780da058a120ca0f0482066415582b70d8e10343c1933f138627244e089cb17d62ce45d689752ebe559c5498a8912b2470c626880306e62bcc43689372e85559e419933f05de1e0c610975d0e8e00bc38f845d09d6559c3d982770dd909061778240aebb199c4e18c1f13822eb436588032eca41ccbae424185560adc363819904815da69609767864a0c8c07297588483291c33387c11386307c27797610d961e0cbb390732eba0902bb3c7c109de5d843c1976593922ce4baf8667138627045d686cb189a200c439975daeba5c0c51f487397d6470cb9f419985560adc363909b10e6283c17787c10332291ab9dc9cb12ea270c60f816126d618f423c91fc83334c2c38e840d0f065cec4e18c1f126a199c4e48b39139a21544288bbf0fb61b2cb81931103325d8ebb18a34ae774c2cb9d576386d20dbc53188f71d9e2c92b9dc40d2e762932bb0c71f037a5d52439c873141d4e163e089c1175a272459c937b139a21544e191c317d64d344ac975310d22c645db88db15e60a7c095839e92b31c4c9c248738f7e21cc84d82ab12b21b1aba3c4db0c795cee4e48b392ebe199c4e18bbf0bd617bc2f8973b2e8e21c24acc9c91672199c4e18c1f139a21544e08bad10a22efc20697611526256455e57619386307c83991c313922ce4baf8beb149a2eee2f785f115e62c642d583490fc521ce3df82ab0d8e426c15b8bbb057221cc52b575f838e1d9c90f575d86d2599c96083231d120c9411181bb15be0b6a120c9cd10aa270c60f8240aeb72a4c1e895f12c27120c3404873948e270c8e189c1175a272459c937b183e41cc5f58bbf0c5615acba98bb72e7a584c90782ef1386272459c89cd10aa21cabacc223006121ce60f90730cce2fac5df840d269a0e7c1cd8b191a020cd448b9729120e21cc024800308021a9c0eb86830fba144ababcb11001d5d5638f845d0b72126a9aac9cd10aa270c5f5834926aa1f8a8e1cbeb183e1c448e191fc9777199c3658783177628fcb818a9297772eec2b5862b1386307c83997531e6230548518a28aea7199c4e18c1f2e2e27045d689c916724dec5f58bbf0ffa04dc35084ad2c275cf43004bbb93822eb44e48b3926f6270c60f8beb182a199c2068a2f1a3a0ba48e286851776584aba8c14500814c2e2dd930aae9f0dc4400574d88ba126aba5cbeb177e2a2cb9e85ad2bee5d2624087dea6970d349a5574792325ca297fc5a925fd5d160148b19127a2bcc26d920f0c7536561df8d9503795d0e58c84db0b56057c31c448596320d3c2428af2ae8309349cb573fa69a486a15bc2b714a1256617785f10bde17ac0cc88010ece21c448c9729208e0906988893483330bbc2f885ef0ffa0dc483c973b10e224d40cc8241048e21740f28959002d5cf62ff8af32e6e2c62b9dc5f1208d5cde2d791ad0fc55ca600281c508021a9ab8bc3d10e221a02b8ac15f0c791ea625491ba856f1ea4155909b056e283a63ec7ff13ca21bc5f589e712fe098c9818efd1a3e2d6c23f82430212129c63e91baa6bf1d6c3e08b97138627244e08b39175a35047f084ad06e204dc01c88b7039606044834edf938627244e08c1f17d62ce45d693031dfa33b468f8d4126f63b7c7f042b79f1e0bbc15b5001983e2fac9af42b78eb60ae42b587c1172e30844e189c913822ce45d68d411fc212b443781c5038e1d6c88788c91bea241c15b8027042a400215bc90911920ada84dc2ab149d212e24b81bc8f530aac7c787830f521f6c4258ac11472287c27d970315192666174871713322674434806f213633cc163570383360ba43e089c3183e1a141e491990902272459c88512072273442a89c1175a2394b8187652e2e0dccb8a571785d221b44cc8717004651ec1589256ae2b4c4438b8999133a21b4434920f06860e6ab81c19b05d2) (ReplayFast.packedGroup 6 0x1efc4e48b392c5145be081938898fb31f454e4edf94f631f63ad87ff18fa572a694c7131ab2090c3f04cb19e1228aa624c4fb0d96088415581990d7a15ac6588ac514fe2b6454886671bc6312451e8d29129a3b7a7accf0914d53b7e78a8a7e9a530f3c3338c1f17d62dc4b8b91192696065468088651252114c48382b110860fd443c4c4995b22a446948a6b1eb22a443338a6b0d7a29fc1e78c1f17d61a043798f0913ce31d46778aa122de18146248ede9a532b6435e8a7f1a52253478accef0a022a82694cbb10d7a29fc3338de3079e307c5df8beb16e25c5c340818f048a1bcc78a89e713d631d44ba8cef154234a455d85a50fc618dc28c832d00be0b740b082f5140d34a63028d289e2b1ffc40187672e7d32c611082ab03323c5435e8cb11f3f29e43df89c118e233bc8104cb18d961af43c186671f3e2a045498cb1147e0f3c6b0819d2f06120cbc34f9f8cce1af43c18f9f0f7e270c4e489c11396305460f8beb23862ce45d6897526f6313440191fb263e2a245178e172232486a98fcbad1006313498f51fba3f629c27cfc6bd03aa1e0c2b5862b0f7e270c4e489c1139a2fac8e18b39175a21549bd8c4d10063e7c98f8a2f22320d141728ce506e641fc01c810329ed4c7e60f86671ac233dc12288729f3f29c45168beb223221ca78ac2211e2a3e7c3df89c1175a599c4014f9f9e2a0884155931f1f3e299298fcf150442199caa98de32ae21efc4e189c913822fac8e18b39175a4dec401931f1512297488b93b8a63f200c60f8667263e33daab8d5531e2a0884a92969d006203d461886671bc61ffc40187672ae23c2452e55718cce1efc4e18c1f238633dc3898f8b2ae15a7661882330cce378c3ff88030ece3c24ab8ca5d0f7e21cc4e155539e2a08840cc86bd1f3e296aa92c4ed2ec13c560cc8bb104421efc4e08bad0ffe200c3a383692ed200b478a531f8e2621ca8fdc6572a4a29da81bc77915de446276fd4e92f2d08861108a54989308cc15c8a6b0d7a29fc54883cf03aa141c28491a5269a003c388886902ea111c4578747033e31246fa4d298a0e06f4baa961700621424072800f0c8e08aca0f813f206e1baa5d8c7212efd0696111930503490c164e189c9138221bc59c8bad1a5e35047f08271095a443c1fa813710e2242445a8d1102fe072a110c4fb04420aac7c781990d7a15ac5d88f8d14f22b045638a8b0f7e270c4e489c117d621bc59c8bad1a5e35046348fe104e212b41fa8137221e180446489090b4a34a43f187050e060c14227969c996332c4bc74bb184420aac7c781990d7a1efc4e189c913823b7c60f8b39175a2b3c5408a932f1e34bc6a08fe1079e34943808bb09dbf47ec98f82b71dbe2ada98fcedf1386307cb8b862b13822eb44e48b3917d62efc2b58a7b26f6358467b82452ea62edcb9e8501153947ee76f8a8c976309c4b5b911a95e334bc6a08fe104e212b409b86008a8b1f84ab8868287df1bf43888a7b151a0f3c2d78d0b1632216c49c801523f508862ef81990d7a0aac11086f30f461e943908ed307de13ec5638a8b0a8a1efc5788ab487df088438f8ed30e421e943d186f32f0a0aac0cc86bd09f603d42ef83ef0a8a1efc4e18c1f13822eb44e48b3917d65bbcbcd87e10fbe0cf432b8bb1263e2a225d8c5ef0be216a4b804545ac2e196c330816b0a02159a110c4fb2f0a0aacb698a65158e066435e8a79044206f42ef81d515161efc4e18beb2f3e28dc156833b1b962cf42c7954514025d54018816b263a151454d85fd2aa61ff45d8579fada65e1411085df03320aac3df89c317d62b1ca7497972a8a57fabcbc1bd2eaa585c01895b30d7a069ca0f8167263a1404bcb56d3844206f40cc86bd09f65b4cb775799855a26cab77ca931502199c6b087bf1386307cbc78245177e0f3c36587832dde2af47a39787ad6e3f7ab77ca931502199c6b082450d961e0cbaa97830062120c07a8fdeada71efcbc2822129d2066435e81d5138627244e08beb16722eb4b6997872dde5b9c28489c1175a272459c89c317d6003ca0f81232f3217bc85f85a50b5228bc9bd886d22323402bccc9c317d615ac544979f055a4464ba99552addf1f8c3ef82472ddd5e1ea7481bd2eaa00c428480f50c5627045d689c91672270cbcc85012f0e0ab47b8578797d62efc60f8a2d145e5e1c518579993822eb44e48b3913862fac2b58a5d1456003c88c91c326f6507c680975302462edc43656d384425e140cc97990a121af415c89c329d2075415b979ea83f5b4ca0f8040af3f307c53b8a89001e199c8e183cf02ea33dc5b88713033e22bcb5b8868af3b0474b0681f705ad53a600694e8af370adc53157998a12177cb0b8507037a5d5401886bd0a02003cbcc879f0f42196c330816b0acd5e66b6981a70d7a5a1c0b3931d2f2f159c03e93a0af0f0f3c33391c326f617f498691fd048a5cf2a0fc76f2d0d0886bc282ab04421efc4e08bad283e2992b77c7e30fbe1c44bc385ef0be25bbc19f9700af0f298c6e58a34addf5e1c515541f8a0e14246fa96ef001d0886a0f8198834b003c0d2822104bd507e3df89c91672141c284800f0442507abcac01508395e464608a5aaf0b177c15581990d7a5e143798ed309f603943df89c3183e2facbc89793af1e2b1abc8c6f30fbe1f842c7832d1fdd5e3e540931f1525)) (q (ReplayFast.packedGroup 6 0x13245bfc6670ea236545bf53858fb615ac51d866705ca1f044e189c1183e2efc47288f1175a263407a87f70de61a0c8fe819d270a29a41b7832f1bea3c245db8ff509f62a3a9c2c16b01ea18ac2b580e50242017c03f8a8f07a2258c289498d95f61fda425c5c3056e0aac0cc86c10d862c94425938506ae09544c682df0f8227045d695ad2e1d263600d81ff131a3dd2ad6c7511eeb28ec53486671ee94e160cc82b70b7620dc2e38ed09c270dbc19782ad1c25212e0cc82b70b7620dc59285c704b23b422e1ca55056e0aac0cc86c303aa14042e188371c223e3cb2a884b26be1efc4e08bad270a1fd41aa967f1d9e3012425ce1105ea212c3fa83550f7e27045d6967f2cee3b3e6fa96492e19212e2e28b2503621efc96197108b8713ec15b85bb0556066436187bf13822eb42e1965510960d54b87484bacaa3e3c3df89c1175a1fdc3798d751ab2063cb879537001203b489d45c3855614040cc86c30d820adc42587bf1386307c2dd95ad005a5d0c3798ecf1c56170c2ef81ed8a0e00b4ba1835d05aa0b6c0f68079021e4dde007858d0dca0632767c5bb005a5d0c1ae802b01ca3b3ca1c8fef050254a2425c2f51d7a56b47c7937722aa212c8aa84e90036156c2dd843b2b62126c3f595cb0a0e3c3aad8c45508b2102a9bbc5bb0fee1bcc9bb82d4ab5b16ec57d81bd2b5a1fda75ec55b05ea01f40b58ebcab5b16ec94d91550fd6547e274974ca893017ca3953859c2259542e28b2522aa1fcc128959d13822eb4ae6970f06d24b329afd655140a2b2c1789021a6be3082708d449253534a69af8d52856f0adc52c4d2397d61f849a68907068e21940bd88ad033d258e01485b392c616ca439c801120e09c40c092d28c0b08ac0c642b789f60aac0cc95ad0c0a0adc5618ac7156a55143a887bf138627244e08beb135a2eb43ef934510021ffc386837117750adeb488a57079a2ae43df89c313820adc5d68c4d10e5181627d8199055656b469185df0c0a34a45618ac715361d44ad84d298cce5a44ab887bf138627244e08b39175a5dbc439cbeb0cce1ffc40187510ece2b5469488729a470aac5278d2303325a4415581990c5656b436181d50ad656e43e089c1175a5b649c28a569a47066415595ad1a462b0c56387512b624082691c1992d22199ca8f862b10620aacad686c10d8615ac28095710f7e270c4e489c12c522efc5f58b39175a300469197072dde5a741b284e905aa38440c7845d1ada3562b4ed6ef2d22348cb4e96d300615bbe08a811705ad5b4e0d8969f8a1238fab4ec55b003605ac0b4865b0062138c11981b105aa0b6412a805f03fe144c28a81c1008211fc61b826115aa5cf47854d238b1e585c28981b11a4558a64e08bad03aa0b7c785938515aa1d44b4f5385879a4e12a8fc2ab2a3e293aad8c7bf138627244e089ad175a30049a287ff10020dc4ba5551f8cce0aac0cc95ad0d861b043df89c310de2fac5df96912c52547c19692c106a613a4708844508ba35b4b2a95b10daa2b3aa8fc5090f7e27045d6951f1ada57346ac8369031e0c940729536aa3f1424283800f034e08aca9b951f05b558a62c785b92c2e144c96081b12df1572e2dc84e90cb555c654f83cd154542263d990890dd94ee6a828d0090eb199c48382b3056a307cb8b85af1a0224a49dc883d1dfa21d2a82d5051079554e38f9788a9ef06ec0c496a0a7730f2448382b5056620f2985d30b0fe94c7e6808b1910da24e40ac9746a6171e8c3fb521b8562210a8fdc82d1aa93f9e47b87a325393e7e3338d011632495c48a883d12725dac2f697289eb31d7435084ad2ef506660cc8a589baf0ff443c4c7d8f4a5e2c60e430585020c92110c009010906660cc8a54834b231c89e4199834a066435e82ab04421efc4e48b390a0255d2110c2212e260694528422184420aac0cc86bd034a0c1463e84fb1bae3e3c3ed8783151a35843df89c31396307c4ba8cf7048a4a8455b8fe70e2e54344ce85a710d131f66eb8a7a860b088415581990d7a06947ac8f8f09f61af40ea87830ad63e7c95087bf060a270c60f87db156e2a346b08cf7048a31f42d385a31fbd3e7e7cf8501174d3e7e416929c9eb33e3c2c78b250b76170411987bf149e27045d681d50ad6270c63e8d5314f654345464c7d9386307c4e48b3913822eb463e926b151a0c163ad83049e2b216cbca4c7d94f629dc5388fe11a8234bc2f585ef0be23494138887710da340448d840107925ada427c2ad113d06960cc86bd18fa29fc4278221034a3d644f38c751e29069638e8507034a2c9428491fb001d31f6427822103321af41558c7d1f3d47ee3f8822b0f3e1baa63ec6bd09f64c2c63e4edf8582329a63ec7bf13822eb43ff874710060da476f8a470f7e27045d688030ffe1d9c62689cb12ea199c4e18c1f1e12296c67b8d61048a31f276fc5070a123636794800e98fb298c52e8fe71f9a486a427c84f14a90696152871d0a0e0d5c0d2484f855608844278a4e989f0cbc1728398909f1404333930b0f7e270c38e884f0fe21fdc483879f1de61bac22e824f2e8600c41ac8c490bd6297c1568a309893298c1568a34974f29cc2f58a76909f1c74592857f1de6313c3774221855615ac1108c49109e2b146c68ad8909f15ac15581990d7a08846248501174e31f47c6884f2ae931f676f8c7d07f6) (ReplayFast.packedGroup 6 0x1efc4e68855204214049568009034e507c30d8e3f241a0b7c1b4887515262a2452e907713f121d63df89c3139a21545df8c1f26be017c16d832d2bf2143cb2f91fd262221d29afc5130a2a195c1e79545158d408603e92ad034e4e822eed3b9154505960cc876b0dd62ec49bc802b29d24e5c0b285dd00120c0471f45dda70a003a0b2c6c7081a4de401581990ed61bac9cb8bb129d200b48108f4d23a21e0c03e92ad283e186c0b280e902420cb42809481241a0da45238a572e36295c3e089c317d64ee44e68855139625d44e08c7113922ce44288bbf183e1774aff87e70cfe199c389935ea7735ad44608a5ea70b01e4b595261a4c2066243ac7bf1396270463889c91672270cafc96b510ea295a9bcc1992a7249863b5844724c21ba243ad54510ea5b9a9afd5ff22162e2cb8b88c1235e4c7c81c8a10976306643b58bb1005a00aca1c86e90456498628495ce97630664a9c8bb1204206f40cc876b0d8e5d7401892c12c8540860cc902123a3207c708509b8b7e4d82810cf4d0332426c3639021023e5e7204bc097001d426e35e8f4d21360662885c8c114c5426e9f7876b2042047408f86eb272e0b6a818c077001d40869f795389e9b06643b586091d2b209c4094e13967226b43aa921f04ca1e3a694c3c92771339e3aa878520622bca459c2231eea5d5a439c8b31219170e0338b08833329640cc909a8b673d34200419983322952155c667055510ce57d85c7056f2c8c3fa42ab96de2c2434041998556066436186c1081a170c21988730de607542b582b72caa16cc8108e9509f6339a42fc85f1225339e3df96550cce07544e489c11a52384c4d68bad0f1a339c2d3862d1aa62a32810c19905561b042e184330d86103443982b72caa16cc37981d50c563a543df8e13938627247098c1f135a2ce40128b6f0f1e1e3461e8c37032a099425084d9126e22ce45981ca9d2b199c9af45b38cce498215bc2ab03321b0c360840d056e170c43986f303aa2bec07a8e950b661efc694c751138627247098c1f135a2ce45b791fd0f1e408c61b8195033a099446845b38b66066415586c3056e170c21988730cce34a48108b232c9116ce0cc82ab0d821b0c0ea82b70b8610cc43986f315f603d474a840d0c5616cc3df8e138ea2270c4e48c1f135a2ce45b791fd0f1a30f40ce84791c2516ce31587db0ad6281417587c11386307c5df8b6f23fa13ec0ce8a8f07a22c2401485b320a93a563338a3b20963a5451a87bf1ab2270c4e48c1f135a2ce43c79003186e08f49c196b89d2b10343158e9509f628ba74ac6670f7e35644e189c9183e26b459c91fd0f1e1e3461e83d1047a384e25090d09a531bcc2b5858f0b822c942dd872b1f1e339e0ea8ce72caa28ec51a8a39145e1efc4e189c91382307c437938f135a2ce45d68d25239e1e3c61e8f051fc246a48dd90db1212443a439c4330b860adc15581990d8607544398f8f1d2a595427d92610fee0cb4659935f138627244e08bbf11ca2ce45d68c3d186e384c1759201221634a468583c9180a4744ae65261947628e437a8d590f7e063c4e189c910de2ce4283850916ba30dc0078b4f84162d3a673c7bf13822eb470982eb19ce34a66948a8c9c27280c1728d2890e70aac0cc86c10d86075415b85c3037a3a5428088732a3e5522439d5490cce1efc4e189c91382305459c8bad0fee52647098751186e37d452f92632ede21ca709ce131475408651d8a0514d20bac7cac2ad15d93dd611193049d2b06642e182b70b8216ec41b8b7f1eea1d4421987f32b3a55ac19689c11d2a56825bfc5c529321fca425c27f0316074a2a4cf6d1f2910ce52a819916fe212c19682ab0d86075436085c308663e3c810965500364984379937912fa13ec0ca819d19660b944e189c913822734ad68b97227e2efc59c8bad10aa15248ff8c3d1a522a742508ab7151a498c823526183322dfc41b884b05561b0c36085c308663e3c15b81d5003659548109379196627045d68df50fe2171493094990dea299a9bcca390dea4de25bfc2ab03321b042ad884b0d8607542e184331f1e4084b2a801b056e56c437a8a391966270c4e489c1183e2ce45d68b7f1bea13a4a4c8a669097066415586c30d820adc2e184331f1e212c41b87f30de60754810965500361fd4930c58f0b822c94119937919660b944e089cb2b5a2eb44ba854924c14de651a8a390f7e2704ad68bad0a9234fc51852619a522adc5468a9d0bd649849318fcd100e0dc4793484b90961bcc15581990d8607542e184331f1e56c4810d65514762b2c1729020886710cc52a4d958b8a1fc2425c2b70b761fda219c2b7270a3654b14884b0de62c8c15581990d821b0c9bc87bf0ea2006c4e495ad135a2ce4219878f186e579c742484b833258a441b884b0fe20adaaf3c75100360b7c3e089c31392270460f8b39175a2dfc6fa85492bcd58a66ca9629055606643608d95270a212c15b81bd2a3e52647fdc7bf0ea25c426cad3851096170c15b82ab03321b0451d866705ca1f044e189c1182a307c5d68d951ff620dc3f88b231ee93fee2ad8e130fd62bec591816b14d23fec32f4e13aa3e52647098a68a70b212c15b8199270a592641b87f4a70b212c2e182b703324e143fb96298de656c615581990d82156c361801b0f7e56b63a889c31392307c4d68b390f1a))) (q (q (ReplayFast.packedGroup 6 0x1efc4e58975138231c44e48b3910a2270c5df8c1f133234942968513192e2e2c83783c91a1e28d469a87791619343e31b863501fe049c26d9257127228343bc8b1893332a245178d1d0c6e18d43bc8b9f02be11e4b394875950a2a6450b8d251f9a54447b08f59263d15ee79887bf139625d44e08c7113922ce442889c311ca2efc60f8f8f158228e455b8a8d143e2a74a86819b1f9a1f6cbb28b9f20722e2c7a382b10792493ca35850f2eed07e60cc93ef09f60fbc304861b0c32177c280816501d21b1ca408bd503f2523a1f7c19927de059407483ef0d7a3ccc4e18d0f10ea19242c7857b270921d60b283ef0d7a343c20684fb033214040748f8f0f0626640f9c87503e62b1a687d1bd033107ce79989cb12ea270463889c9167221444e188e5177e307c798887503e62a4c55e8a3f15462894bad83c90ef254449278b8b00ce143c0378f9e93333ccc4e188e5177e307c7c78783158228e455b8a8d143e54340cd91990fb6523c5cf8f47164a0f24119899887df13ec0cc850102ca03a47c787830ad61b1c0ea8d8d0c560fbc9808d0f149d4c062dd948e9a1f1efc4e18beb26022a046878a2ca6031efc4e18beb272e307c9808a932a3f5e4cbad83cf0e025adc4b153019a5a3bf468f9303079e04248e8c24320fd0fbe7c78ac114722a3453d8a9d0f7e35841e783fb138627240ce95a92d6e307c5df892319ee435c1f789629b1b06640b28d8d237b523c592873506ae35326c6c4fb0f7e270463889c91672270c60f850101d23e3c52891d10cae5ad46c689c9167213ec9f781992602358c6f84ced99da3bf468f86fd260611fc196810904860c8c680820b12521b5c8de86dca6bf4d7c53c48758f7e270c5f58c1f10ea4c063df89c32a8a4c02a86cacf14724ee442654818f7e270463889c323a2195c67796b4a7df03a427d87bf14a2293c0cc89c3103e4fbc52b541f8bda3f329f7cbeb0332209c9f4d71b19d921d637e930315ee3474a2e8a348af73ccc4e18beb10ea15ea6c6cd8d15794ee6a898acea72f33b45498a81079e57c28e8d30123a24e16567884d14714c06563884d146d47465f58ced152654345404f95938621d65f58ced14ad15ee9f48ac682cb066443a81650af618242dd87a68af7066443a816501d2474420686bd270a177c30b84fb1f1e1e0c9cb93011e623e5479887bf139625d44e08c7113922ce44e188e5177e307c7c78a6514ce298c52f8a5d0af62844515966f1f9a34945c587012a22493c287931ea72f13ec7c787830b1e2c9411992691e624e5c7cacf9514514e5e79887bf139625d44e08c7113922ce442889c3177e307c7c78a6514ce298c52f960914ba28445158fcd07a20f2482a8b8b2a223e7a9c2d1d10d7a066443a816501d23e3c3d38b2524d23cc481051d1833221d40b280e91f1e1b1c8e886190c362f540fc930121354d7e6778a9aa6175e6451653019a96318c985526194be33bc52d41f9964a1cd40fc51d1833221d40b280e91f1e1e9c5929269213756e4810d56b15d93d365428df114e11e9e40987991a95059643a80e903321e9c7a681650c9313bc30497072a5e156c2df8649005a043471d4f4d94ae13ec0cc88750f4e14043df89c317d61b1c30480e91f1e59642c78f4d2042163428388130b7e11a43d083652a5e19842b380b92b7540860cc88750f4e18242df8813241a1dccba84f4d938655ac48347a781d21e9a6c6ca9317162b1c6928a812f26596c1fd8c67079e1c042f686a704e65adc583487581d2066440f88270f4f13ec3df89c317d6295c298d6592dce5514a8986fd234905962c7959281d3066407487a302ca3b4c07291d90ed62cb4409421d86f636320b2c0e90f4606643b5853109f603a438e86f302ca1efc4e18beb043a5b9c8d28a568af729943339744843b087435e857a843b1efc4e18beb183e583cbc940e989f603a20fccb250b8a0a9427887b281d306643b580e910ea1af43d38edd0c32186c02082a30f664224278821d03f13b763b588128f4f06643b580e90a63182440940e98a6221d435e8199103e209c3df89c313822fac638937901d248342ef8617088f33bc2ee40e982ca21d435e8199104e1efc4e188e5177e14c440f83610f4e06f43b58edd2e9a141c956941f088e03a409f9539024256e4ab5805f26be2a4c517930114b93b763df89c317d6163c52b88c114852ec61bd909a90eb06649308875164a352a43ac1651e66270c5f5853103321dac5d888130c1221d25d8c19902ca14c4413857a90eb295c2c4d71b2c1d15ee52b971b1e66270c5f5960f14ad14c693081992a720394956941f06fa191a0fcc02d2a71059627d819923a23d343b581650f4621d43df89c317d6307c38f87211da61e943798bb10d7a1584810857b26f25e4c3f0832d03f200340d384091dba2054409861b185a5b820fcd38510ea177440a88132896177c30d8531011607e40b881210b121bc20fcc2f503f2031a9c2c07925554de654086572f2115ee39087a30ed6205440985bf0c3615ec3788227289507e60fc82dca0430394bb491d921352ec60cc91d11e9a1dac0b287a310ea1efc4e18beb0e3e1c8476987a50de61b1c956800d07da295c3f0832d176200742b2843b1e1e204a5d8c07d05b64e5c3788585102521d630b881282cb3d340cc91d10ad62ec49bc81650d7a) (ReplayFast.packedGroup 6 0x11f437d84a109b224dc49c886d16320db48d947a381d215ec0588b110f453ad628484bf255a16340d794a29b8f58d48d24b118f7e270c5298beb2a6629423d1ca691422299c3a487bf053a46422bdc57b01d202c435b8f5901d202c43d195090af61adc586868b0a122c440da8dc729465afc2c684bf0ef92c4628080df0a02141cad98b1103523ad23d1c57b0d6e02c407487a31eb32b545678a81160614045514dc78b1e585c7ca8dc729ad1e8e2bd86b701622c3434580e90332206c27d95890f46051428385010a12037c00781a90d321bcc5888f592b36123471d4f59ac2e16f412e9536962358f44ec91a48f4715ecac48c2d06fe0a0495681a90319109607496ce81bf29a452d8a5f1606299a058c19901be1ddc586857b01d22c44364842509f61a2c02085070a12003c3638699035e02c2363d1670dc216f49cb40b18a0e142400787770e8e1a640c7926d035a1bbcb0b845d0b1600c40b3972b101a3cc47998361029e270c4e4812111ca26b402f808701621974ab584c9058e28ec7018a0c81bf2c342bd8b1101be1e8c52b40df8d1600ec363868d22ce16f406f85070b1a14243729555001d1e8e0cc8b0d0af603a458886c9084a1a2c40d836913321e8c61686f30d1a16f42838f590a12528c9bb4f599e66270c4e68beb10aa46945348a1114560d147e044258eea118c7ac961708493b8e3ba8ee29623295c0cc8b0d0af61a2c84a86b72c2e141c07484fb162214249c287770082003c0d4869922ce1b849cbc0df0b194e160cc857b0d16206c4cc931f8de61efc980c9c317d638d68d28a429623141c345803d007e12743ba84630d8e142428086f10b1a03bc40d86f30d1a102410580cd01ea0da4a5184c709922c4453687bf147e0ab44e1832f2d1d2c463df89c3139227044e68bbf17d626b46388855234a29a452d8a5d14be498451587971a424d2409a82e5285e0a545834b0d81d22c3471a857b09f61efc4e18a57061321bc5f587470d164ab458885b72dce4ee4759866f136a1bdc1844b118fbe1bcc34c81af2b9115962b294ae961b295c27d857b26021adc71a81990eee1dd434587bf13862fac020919f0d3249b45888509001e06bc7988b0d2c1d4c062bd8e3514ae1a2c0cc87750eee03a436485070f7e270c5f58041233e5bfc34c519f8de6459c37087df01be163c2c650958366401a7f3c6710ce620fc8ab905b0a553e7eb1a87de9f2b1f7c3798699036a572271ac19901d238d2780c66f1e010926507824914a13d66231895c8f47459c4cc457b94ae03a43d18a5701d213ec3df971b0af53bf665191a49a47496430147a38d8607543d187be819304fc0a480c88f4718ac4e18a4f17d615ac6768beb09c229a457c87a299db294c4a9c70723491e8e3338beb183e29a49f68c0b0fc221d48fe457b93862fac270c7df0fc60cd49f6442589c600f4263957b01de1094086865c88bf562440d4447805a12640774253952633e451f40e994aa03a435886af00420664223845f0f46177c30c861b0c2e182427d85610af6094c397873d01ca01041bd8325065a4b0408b811b12a613822bdc57b0081117e396845e8f4703a4223819919da348c3d182530f322d1440c4d23833203a42238ced0b7e1e8e3d1825299db1dac38d85072f021baa22fc81f08bd111e07486af033233b430c861b0c12111c396881f1a96353459285c504aa13c45eacbd50f65111e0cc8ced0c1203a435786170bbe13ec3df89c313822fac638844726f133b6074868b033233b43968d4b1a9a2c9412c869899db0664676920c9a3b04ec0204c0d94ae5c6c6064ced94ae06640748ced1a3a3bf43458f591a46204a606cc0d14853d66b0b87312bf93bf634587bf1a1e55ac4e18d8d936a2942691c7a10ee6198468fc13f06fd347627d819919da03a43458d0f0a021abc3df89c317d64de42ee971b0f7e272459c89c317d61f8c6698d6318d1343e3b5871b133133b652b819901d21a2c3d188270f3e13ec35789991a1e0984b8d87bf13862fac9bc89c118e2272459c8bbf22161f8c3ef824719a61c0c3378cec9a1f13ec0cc80e90d161e8c413879f0d5e26643df89c317d64de428085dd2e361efc4e48b3913862fac5df87e30fbe091c66987031a1e31a2676c5010bba319c677875d0bda33b45234d0f8ebe1d741bf8a47024633b68d68b06961b5b9c59a8a2f0b4a28d24ccd5430d8f1bac93686988c932c9439a929e8af7467c76980e523b10fbe60f8beb10de33b20fcc81f1db907ce2d287e313b2250c6b74165866a2fac47891a506221bcc84a40e994aa293c0fc819902ca0fbc9f781f30af603a44cc86c70c92163c7ca87be933307e41f7862b02ca4fbc0f9857b09f60ae40748f8f0ad6075435e87bf13862fac9cb8c1f13322a4ca8f8a8093332fac60f8d1f0dfa4c0c77e887588fe090c0848d2320fd15ee9348b251fcd0fbe0fc84fb03324fbc0f9816507de293c3df89c314ae2fac9f443efa91e49a459241f981d229420f9c1990a0205940748f8f0f0613ec1f785df0c121efc4e189c91382272c5df88e5167231c44ba81f9081a1af42bd81f310ea287455a8a9b146e54442968b8b0a560ff44cc8a8b1f9a57dc82a86370c6a049c23c96ca90eb1e0c7c786090bbe15ec0f988751333163ca4748758f7e272c4ba89c91672270c60f88751e62)) (q (ReplayFast.packedGroup 6 0x53a63ee90a5ad2a29626fecabd1546199c56a8a81079e0fec26b8c091bfa38b42f485ed123e247460f8b7516e21a046f88245214949ce9398a56a9af337c52254af943638e45c852738fba02c493986bf295e297452d8a65079e5b52a57c2f7295e29e45618a8b156a551454d83fb09ae57fc4ec89dd1286248463a89750a26106c297863d00be004404580a302a2030c50054af85ee51ac74293d929471c1c8d289d912fe3854522546b953e2a645398a85285f1c1c66f53e9ab5e38529ecca7d0b6e0f3c70c84e09d0b2a245478a7109ae1c1c1fd91a513b2276c4bf89211b1626b4605841b187234cc0c780111d0949ce5218a4f0fba199c5238a530e0e0cd48d2819913b227744ef897f12ea21548f8d71714923dbe333897f0d020f2444f82b50566283c5269251107e0a747e6815f20b60e72493c92714f22b0c55a95452a8e252c54d49278ff655c4b4883cd2e3229f4ab08d848fbb02c49398c8314b2295c27d80b11cb202c435c927327b2140435686bb0cce249c3ee8a5f1422297452d8a2b27ea0fec1e7976705c20d147178c77253216b4bba47dd8cce1aec35c87dd14264c2c7b78a2c8fbb1aec9f483350cce20bc36583cf1b1255ac3ee889f2a2e15744ec84c923e2583a6c4ca1714620b841568d88a7d32854517899b05c20dbcbb84927948602c435d93d90d7214045228a49105e291ca038533941e0fec1b7866713e648e448f891d124e307c5df8bad16ea31c442a89e32ece34b48d7853327d1501e2ae8c908fbb199c35d83fb148e0f3c63b942f13661f7449f8d0b14191f761e786672472247c48e8c1f177e2dd46388d2d0d0214446f8975f19de16bc3ee87fd280d50be4f889ef055a066c4d9897b16e1311e1e782d705aa017c0c78c46830f061c00753efaa8e3cd29ecc0b10d724f6428093ef05fe07cc52642ff85fe2e9c79a41f3866a0dbc63c81f3150931e61fd8c78a7df297c52e8a5b14c65b9c9c253e98cce5d7c9f483f9160d4fa63508765160d4f6672c80b0a70b17ac6c2527389f649ca7e0cbbf1f821442939c0b10d5a49cc35c8501270a29229cbc3cf2aed4e167c7938514b258dc522966718ce262460f9671148e0f3c5274fc19f8214529c2cf8f14b258dc522898b18cd3e867d08aa4a7033e345645377951a1d6c54a527389f649ca809cd8b202549ce05888231026140435687470d7245ee52490c5948e295c5278a451e464fea81fc89d1672404e6338a449b2b1cdc6ca4fc1820e258a7cad17b1ae13ad642a87ba9cfb1b8c0c64bdb808a0cd43f189d91286274c1568cf9136623ce3398f7e8aff2c942bf872b2ce9170e03785c28d8722c40cf44259322269a0f6c5a527ed02c60588a5483330a543aa8e7c816303a405881ed0d861a2c0cc9509255a159459284251d6a06bcb5f877c884b02c407481ed0d861a2c0cc92ad0aca2c943a385010a0e1efc4e489c1135a4254016909b0b1a04443fb86f3084a49ca2b2c739035a1a620ccc50109f602c40cc80e903da2d3c361868b102623cc5ed8fc10d92589c5f8868d0e6e1fac7ca82db0b1a38ec03e93dd097615927e0c81317b6206c0da95890d321cdc3f58f951c752f6e59287e92bf923ce0cc881b06d2204c07480b103da1b0c34587bf139227044e689ad10aa23cc7988bdb1f821bcc809903f21523f64862501394d2299c3a491909f831fdc1969013207e3f048544bdb8a12141c59287e90d3206b400748f3833203a405881ed0a02206c1b486c30d161adc5ed88f3212a033401695891c7549ce8c890a91ae240fe565903f147546465348d711421431656590c5147142a650f866f2f32283284dc4bf08d13e563fb8bf10d1a3e5284acbf10fee1a6412c835ea02729a47e08a109f2b043c16d44258d6e109268ecab702c2280a479c7bf2c7a272406f88f31672361cb054bdb964a1ce4b974b4f904216ec0ff95090a12355440b927317b64f4a361c0e90d8607b45a74bdb897e16325a7c7bf13922ce44e1886f17b629445298a4f255a1d2458b8b5d034e2d3a5edcf8f21351b0651b9285270228ea0f6c0b101d207b436187230d161a640c789b91e66290c4e188e51a0e28a20f6c0b103da1a2c39190950d3253a4b7f41ed816203a40cc86c103da20842dd970703fe1dd43bb8d1d0b1a0c3e370925e83ff208440941ed83320c3c3bb87750e8e03a436080b10a0e13ec28085090f7e270c4e489c1177e23c44d68b3918e242a47ca8a430082048c0078175034e07b457d9537037a5d0c196835b24ea1174ba6858d0dde132421b80cd04162f6c0ff8a4d05be404c3dc831514a6291cb6d836b1492293c5c59046a15314242838b250afe1cacb0f4f95aad656e43d14f59948e28a467c89f2861f066405884fb0a0e1424409881b12ba0c3c2bd8afb001e069c0f6457bae861174374430f92ba1efc4e188f106d255acadc857b1eb21bcc57d87eb061d3d663fb86eb065a42a2694c47f2c250c3e07a87bf139a21544e18bbf183e270418787b905660ab46248a37145e1a0c3408f4723d234a2187c8f1120e0c3c586c667146d0c3e197839b16fa054402f8121019a162c9ec830e92bb2c942bf895c8f473d0c527457b9e862992058c0e9161a18ac058857b0d9210343d18ad514da289456787490cde0bbc14e87c1139227344d68b3910aa380c3c78dad2a22) (ReplayFast.packedGroup 6 0x38bc94583d1117722ec5dc8c270e16487245dc2b1055e1ffc42189e710ca1c2c895488785c217ac2c78b251c5e35ec945823307a2219442e8887002e079445e88bb177e2eb4638905524c6024c82051838f065812867ca9f2ac255646554fa79ef202c47d386b914d22b0c51d906d9e9e28827d3c26b01621b144148fa723f616ec63e87f09f4f02c413586c510523de47d39702a027284c8178a2c9f4f199cae18fa71732163c52f8a5b14c64d5c1fd85eb27be37927d3d5c31732297c52e8a5b270a298a7bcc26b0162111c7d38f790d7e140420fcc6320ba107a7d3c0b1202609aa223c82b0b7635543f89155091a124cb718446883f3e9c20f505da026384441590539f4e29e456495471bda2a6a7d3ca590ea2414c52f8a5b1f4e298a829c7511bea279c6c58f4d148a24841e7905ca027318c5294fe98bd630227f3d74d2e853e9e62b8df09ef302c41358c630d8a294c7bc850119bd3de641585591aaa572c8aa4f5194be29bc5328a1114c6299c2f5829d0dea07ba5c2c6f517093a164158ab899bf290c5268a0f19be29645248e758ea217ac8924cdf949e292438587090cce2964523875106de37d42f5944d1bca279c4f581c507fa31d444f8975208201347e68b0a98c720a49348b2529691f7663187f486131ad4876426b89f6295c3ee80b104d6337c1848e75104a2664058868b14861ad4167882510261dd451482890d660dfc363813f0d32519c0c789570aba1bbc22e84f30cc2163c5078c4105ce27ca73aca570fba02c413586b319be0c24ab586b514a628a4521833b0162293452385a51b9627644ee89df1286239c4ba8855148a135c31e8151141e3e9c4f980211cea1f2c3e48b37019539d640b83692e59337e28084fb016209ac35a83090fba575418480b104d61ad435987dd148e2964a9c95d32bb628ac520904b141a28b419a8fe906de502cb0e83fb13ce279460c870f0e1a16bc63a8d8b113e23c4432852f20f219c4189804b108509ae27d826a97b74294527426b8a0209aa493ca4f1452290c5ed8707234a27644bf8da1141d09ae184826b0fba249c52b8a4f01621afc5218f51148e337c40b881306d21d1c73a4cdf904a337a493c26b01621f742b5892715aa2b1c5498a81154637f431588251ac63f02493ca4f04d602c418487dd1d0a1c1c4938a5f14ba296c1e796d51ef24fe2493c927148d3a165478e8527b23de63a393cc9ceb3d443838e751422460c5154e75866a1c1c33391a51cea27644bf8d8b113e302c35182ad03ae28327a8c66714d228847a88a3a9d0b199c5348a9f14fa28ec6f882ad20a5392e7d588d906d63f9a66fc7070cce1afc8d289d913b627744bf897518161a04b8b83c91c96384c66f4e4b94620ab47254cdf9b16199c63a889f18920ad415682b3141a20fc5c59253283e2bca5edca69144216dc51d819b05c23102427c84f15862a2c5328a79146e2ad454d95452bfe0fec156894b13b217b44a18c75113e144c297867117b5213ea35884f27b21c1c4938a6319be296a493c7070cce46944ec89d312fe3854985484f9d0a2972135c0b11ef21afc18487dd0ad61404493862b2806565c42793e9151629e4564826b1535213eacb8a9f15ae2a3c5618a7d1476199c1e782ad1eda2ccc427951713ca1c4c23e85af219e48aa493d01320da195c2db89272a8a2a54a178abeaa735bd456b5533951e2b0c4a38a7caa4f0a140e9550d95aa1d4456e54af95861d44564540395aa2b1c5498a8115ba2a8c3a88fc0909f565cb0789d912fe213c9f3d3e7146d094e1298a08a76712643a25013a02641b65638dfd1525404e4938ad7152a2b2470f8a829ef30c243ee89bc97872a545e18a0a861313ec1844effa02629224ccd06d102d20eeb2a874915a10c2652b950d01623bfc3ee89990a02500c05886b50d661f7418487cb10750c2605886b30fba204c1849526930f2a344c38a70933354340588eff0d162664167882510261ddc283837f0d8e1a6428493b2933354343ee8eff13321d1c058868b14a61acc5238a4d1ef229124ccc0b110261f2c4cc4f7989ae169486f86f32c4d2666345881b2012266241dc02110763de43a486f7295e296c5c88a12a95f1bdc4c392e7295e298a4c3ca89130e2a127bcca7b151a2a7466993b9156e0fecaf08f7913b227744a18c7512ea144c297863d00be022c0a880c31a3920ee5348a9f15962a3c5108a7d0b6e556455c866f17ba27644a18c751b16227c90a8cef17161a9c15a883aa2bb4574350552f9a122a72a86ca570fba3bfc52c868b2c4e294c3798a4329d31d44a055273879e2a0a77fc5011dfe295a7e0c3cf1be24fe44c4870b0e123f0277fd2730fba53a46b6950d2b2e3bfc5649381281554360589403859e2094836c8132b124f4a77fd4e90fba02c483686bf1dfe0f34b488a7d079e500a77fca9515060f3c77f506d8fba53a4b4a906ca9d353a4527426b87f637b46f585ff0ea22994b368335281637d4b0e8c190e1e1c344f389e50b5e362c4788d010d5209ac18854e9a4e602c43ee94e90d7e543441288130e8e294c383951f2946297c9fd8a5aaa3f1c1c52e95b51e99543605894e90d7e1f74acb8a5327d31c1c1e68a9527d22a0aa74d2730fba02c4362855929d20b3c41288130e8e1ddc1bf813f2e0e198c2c784c914a61c1c86fd0df0fbd)))) (q (q (q (ReplayFast.packedGroup 6 0x21c00781a90d2a1a5c8b3919f077e04844ec858f0c5d38660588e250abe290c427c823102e14cc05887d316aa1dcc1bf813f028a291c4278cb7904602c45aa8773190623b40e885090a0e003c0d78b652b220632427c361066a0bf42848507010e003c0d48b650d2a1a5c09086f3077e163c70c87e48a67295c2808a4f196e14cc42780b1214a4fb4acb8a5f104a204c3a393fb14b615648ad9596a14b429465b85332946294a733c335055a399a8adc8250fa1429642785590a66456c41290a4a2b702c43e850c58e0e294a65bc533109e02c452e8a8b151e5a443338707152a0cd441288130fc21d1c4ec89db2a3e25fc6c589ad0ab21a04350878d077e2f161f884c9087114ce427882f016214cc4dec5430fa114ce5218a4f109e26f48628a490cce291c41780b10a660be4ab5890713122f1441784ef196e196c060915b08820eccb2e4533905e02c47128533105e13bc331865b0232585c0b6803d00764dc43db87b50e421e02862c84f137a291c0588a49105e15642ae90c50a6729648b8956b05ee14cc52250c599062d543a390c4a2e3199c4838989178b507452242e785ce2f124dec84f016226f2898c9f321eb0dbc73349bd905e1f4a4ddd09121ea0c4a427c84f14ad249e2a5855f1bf9213e5278a4d137a213c49382f70a02291c2d28a430cce291c2708a53066a27644ed89dd13be1c1c4bf897510aa384c8f84927949e213c05887d7137a249c5448a6315721c1c8d289d912fe38546058a77031e157cb4f4927937a291c2d284e113b2250c4bf884f0a26017c16c818f1816294a427c9bd109e291c49389bb1402299455a93ef146d26ee52382df2262298c55c8c49146a27fc38389ba924f26f442782fb124d44c6514956b0b4a44c489089f4a26355ac3338e4ba2e2372a427c501137a213c55a8ab9189228d4333917115f1213e4de80b128d61694b0789d913be250c63a885522621ee43338b0d1586299454d9121140241544278a1d05c2392a427ce93109d44c64de80b128d61694b0789dd12ea27646c58c75128625fc89893e714d229945158c0b0582144a9f3c5a5066a0ab415982b5147628dc9f38a310fae157c90a8199171627c41e48161107e18dc2f68af2a8d729745458a2f151e199c57c82ad22e144c62d29130937b295c4de8823102e02c43e982df06d2320ca3582f9149a14c44ef8855148641de83b89f2a8d726f46418f8f0a624fd6ab5917098fb2a2c5ad8a8c937b31f4a8a8a5728a2565ca3589bd05f655ac52988bb079a4fd2a35c2df05f251ac523551598fa20d405887d2a8a32af455a9451157d31f62808c7ca8d729642d288c113be215484689f298fb1e0c5268a572a2a31f2733c2e300da399c851544d879e34da9faca9527ea2902a0ec667113a2cc41e78df12a2e1a043a3941ca85f01540878084a83f0bec3eb5415966e0b5aa01d1570a5531f663e8a42a7b34f6456e8a0b14824fbe1569120a7b30bfc15693d885ff28c43d38a3e83e70bfc0f993eea7eb448450553e9987e48a29e8cadd2cce4f429ecd1312ac64e166bd8a08a26345c4b074d9394162de45204c7d94b2315c52b93ef1492506c8b64c5795262a5454287a78bd63cd2135ca59148a29249c28a4e816313ec13580b118ae1e9c3568c7d103a365482488171c4e1fc4283872317e2426c9e981112af531f605887a70d5a315c135881d20921a2c5928259200e26625d3ca5f150a2a645bc89fa8f4f02c41358c57103a44c43d385bb1aaa497c12e8c7d06be2d3c08886e08f4f09ac0588c571c4e207440b82890e8e1f6c2b587a70d7e1aec280899906fe0514370858f1b26293c5238ba714924f367168a449b272a7c53e8a8f15860f3c6f88d930a2138b61fd84d71c594eee5178a37128e28b23d3d13104d602c462b8e27103a205c14483690f4e1b14ab5899906fe051452986e10b8e3b4419693bb1452157c52189e32456285450d8b7913dd4eee13580b118ae1e9c40e8999102e389c144837f028a4eec370c81d1c4e1fc4370858ca77702c41358c57103a1f5416f91310f4e205c4cc83690b8e3b441968a2914a655ac507922b853a293c0cd8c26a43b1f3c21d51fb946e1bd451c51919ae228328c1d581151d1e9e898826b0162315c713881d102e0a2435c87ef00421e9c2e3837f27e204fc284808923061f3cafd51838faa030c2b1513184d602c462b881d18c6433e70889989fd31714592915504b61fca62bc0b104d6315c7f4882b0b7635546ca87f10e462fc4829c111022e38ec2c684b30cc13fa613580b118ae14047d3c6b51f4e58927e0cc8d134e1e527d3c6b30d5a1a2c7d38a591d9f5954a97866f1dfe279c7678f049f4f1c8cb134f79a09236548aa4c57816209ac7bc8c57105616ec6aa87f118fa097472d835f0e7e044408b858d0cc2118cb8384f298af14047bc80b118ae1afc35d956b20a6337e5618667219d315e66f8fa69177299451b8ac915162ad4500836f16f11526333875111762e9c62b8549079e135c9dd8a5f1e9b37d47b689e498af28c47f48a2c974f29dc7e08a988a93296c5d3854891772a145448c571e99221e3c18667230650545cc95c314be28449fa8a630ea217ac14e8de507fa0ffc44388bb065a1fdc37991912262368245dc29d05c217ac3a891fb0b4e168c45d51fb853a0b842f587510cce) (ReplayFast.packedGroup 6 0x293c5298a592caa2f0c4008df52e164b8c5314bc393ca38dc9c7499993323d445344999948e294c41d8a591bea279c4a194490a2515fe2c78f8f0dc207ec280857e8e671bd4971457faad6290c61a868f120e26cc4f2893f2b4a144c505806d148107ee00a80b103f610d641493570b762f0c21a855f0fa110d641493570e3a1fcc5928c630b762f0c12a87af0ede1edc12c87d30fa20bf421a82030afe074a0fdc01518c620a40fd85bb1aaa1fc472d8c1d022e044433084e71c7507ee00a8c6310521b8405881fb0e662f0c4cc8a428e6720a43f887f5183a1ccc28381110fa6163471d82fb213600fc25994ec978717142e38b25183a1fcc12a83ec93333a845cc41fb8a0207ea1f6c7b71dc213c20fdc01518c655ac37088290162290c347955518c620a40fd8999173107ee41487f10fea3074399850702221f4c3e883ed0b1a38ec2b18cb9097612cc0fd843c93333e3c2c785c7164a307415287f30f5e3b8419682590e8e1e04143820105be28a45e18f5710011b8600a881d2a7a433c00a80b1103a1f44a9e85010fa60b7c713881705120da44cc837f028a1b842c785c50b8e16ec7688afb065a325480d82fb0abe294c5148a472ad64f349158a16a79b48ac50e93cd14352e9e5d38a309333005440e89992a7b0054713881d102e0a241bf953d027e16ec3cd8d4aaa7b005463181f90fde02c440e87d10fa60b7c713881706d21d1caaa901b0abe54f2aaacd950e5a3252a9ecf8f2ad640fc524501baad6290c5238a29149a406c4f940158a020052846c8c1240e4232985c48d0d25360e6c19414a57f06bc95f4e1993fe3864501513194ce38662f58b86802b005452b46c7a616547a299c55d2a75005652180b10a66005470c86c722623bfc52c953d05be278c2ae87d6aa930ff4524553d866a0dbc5298a0f0ea20a749648df4a28b2964b2a9635281544c636380b1105e4f9c4238cb714860a3677f828d14b13bfe0da82f7257d0a364f1828d2a2e29443dc875b1dfd0a361b78335120227644f38399234a200414686f3228932de2ae82f90fb11b1e65b86c69f5301b44a188e71a163ea41654e199c3254f4b8f8015016244c42ae941eaa7b00542998e190d8d4fbe33096830b191b1e05888250fa215641678813051226641bf86c70d261a54aec93ee9c33005470c8532aa3f1c6c34986952bb23eea70cc0b11c32547aa9dc2fb0fb1399e1b78e66aa3f20bc3e8855d226355ac5218335148e29648988a28a7cf20bc9204e19905e02c471287d30ab2157417e85090a0e540c0074d0592863dfc62bcfa90a21162619782ad02c201b41718b7919c634141b6836b11c623ac4728c7112ea23fc72f83a115e60a6c7f9401594ae386400a858918ae298cb738a5f14de296c53485eb1295315e52685331c3200542c4953d18ad16262c480151c3214cc058884727ce298c52f8a6f0bd659a45c49260a7cf02c4299801518ae45b452648478e361a4c34a95d9036e06bc1164589802a162470c951f0a6602c42b58c572a764f9c04f8a4d066a1694b0789d913b6274c4ee8943124231d44ba88471491162670c80150a6602c42c4551f94c65b9c52f8a6f2c1e17ac4ec8c7524c116265218b990b124c2e38d86930d2a57640d981a904593dfe1fd88e718ea227c1648cef0a5e19c43398067026a3dfa423c6cb135a169433c9215077e1a4c379916701ea5524a8f8846a243388c890484791de1694516930b055a41543388673108a001c423889b1226233c1ea802708f25b5c7ce813101b1552690a85a5147629f4aac82ad20aa33bc1e0852f03da17b44794015802a290a427ce2510464eba00ac015148e3864299884f149a54f60588a490b4a23044ec89db13ba250c49089ad12ea48541df86930de62914529951f87f6135c9a4841b1c461e5c31e91218536415a427c0b11046323c42740159486291c70c85330162448404f951f149a29242d28a29148a294c26b8014aa770cd4a9d952faa7a276aa8fc3352ad602c46418b5510461dcc3b888170fa60dfc17d81450a12141c7e1800f16c606b415387b70de61cbc71d858f0fca2764a8bc89f2a2b19bc5285121a242291aa51c1af16c551aeaec941dad524fbe93686ee802b0fecb078f9d13b2276c4ef85e90bda2484996885508361d1c3aa881b10da0da442c8fab00294fb617d87d29c333864521516d8b4a23044ec93ef12861c6c9f686929c3338645238a4d0b4a23044e98bad149245b452c53ef93a62eb4b348a58a7cf1e9cab590f50b4a583c4ec894319f228a29eccbad1e151626ab5858920d727644e98bad2cd241ac5684c5795125c6c62b5371986a1e9c9b88c4921e94dc62d293710e361a4c1df9720a1eb0cd451a90f5157d4dc62d2960f27b2274c3378bad2cfe2b423d3c9ff13f6282c2d287a6986b2a245428a95145e27e41b790b31f6a30d273ec2f9119938665218e190a6602c45238e7d12be0b7c9f39371256a28a4b638c412e423ea60c78fa8a7db0efc28853e7999213d425c845ea6e3110422191490986117a73ec533148e39f42af87cd2242142428393bf001d44864f9956b1452448452651f1824204fc0b8519f99c628a2852c2fb119939f670c853301621f4c40b8813204e26641448a4706fe04fc0a290a505ee07442848507001e06bc73e8694a14b0d8417e85090a0e)) (q (ReplayFast.packedGroup 6 0x3a8452694db949e302452250d783b6291c52490d714a54f4617189f2a1af27cc2c48a4ca1532af45518ad50b12282273fc2fb1cfd404e3a48a8c83b7076c5214f55983e3d526c4c71b2a85076e44385df03b636227abcf9115b936261568a591eae3c2a5ead3d11579076e6c381db28e6295a0edc8871b0e291c15685df0572536c863951127da076c54d84f194e60cbc6c441db8bbe361c1568a470c32186ca8882ad065e13c455a935f14f22874945894d12a225541fd82e1177e23944918b3910aa0b0c7de90d70d4e236468091ff03b6132c43644f19046404c2e285c7164a13c460e8d4d04aa2f52809c2b90fe24d5c85486f312f6404c1e794a6aa232a8cadb8a80a1530ae43f893570de640bc85454db865e0ab4bcc88e319c627caa39c8290d5a55529f6c8290d764fb2863c6b90abe38926c3ca43148e392c526496b892613d24b3c7db2d6a3cd455247938d761eba34ec55b02d2197a301c6730ce219bc33390c70e1e0a6c85e89d913b6274c63a89ad11de1a74297852b0f2653a430147938962128c3c94603826a180c4b3896b112e21dc841836b1b0d1a7634e9344a18f0cbc15694db0b5a521ca3990c711c5536e19782ad19ca27644e9894318ea23bc82a88431132232cb6b908301b204c42965473865e0ab4a4388491a02238c473889b118e20f44778c7113b25b5c841906124b251caa43cd0110ca20f44568067058a0b2417081a0a8e70cbc3f088c109060ab4a39813106da361aa39c60312ce25ac58c887706d64242a35cf4728922c647f99058a8931c2c0ce8b6ea4570cbc91548638ec6218a95bd0bd256d51163fd95a481e7002407952af85de4aba874c82b21d150fe357944480a30ac4028483b8f0620ea663c4fb198d500e41692691cc252d281dc2e320753fd62588ff4a4570b8491544238a82108a9e6c02b2f1903cea4380f2a5bb17f496e50e98a9e43a263bc3ff18ed4e3e08e94daa5f700bca39528b8b4e4a2a0e4c67303910fa601783e8a5d719bca884d698b2235a210ec77704394ac61569688a553149ca4441ff8c1207fa3d4c4730f514a9e01f943ea37711cc8dd413b82764a9a93bc3b524ed475e12e92a8a3072c646808af3039220f2725c2ad0b4a392a8aecd01078a20f42f6967aa29b408c1ea50478e1600043df89cd10aa272c4ba89c118e227244d689c3177e41bc28785ed19ce411c1b582950f2a18c41cf513186da056460950cf8e461a5284dccb3138639dc7b6505d82b218c4a014ed98bda32e60ac863683931d540e486a2991f1d548ff86a297871d4c5794887802a2952370c37123ad111e02396d683f74fd4b0740efaad6227a00ac0b1002a07ec07784470a021b82223c82b0b76111c6aa87f11cb62bec08881170fa21634330855908c613ca370c1fb002a03bc3708cb9110e15ac05887db18a241745e18549991e1524aa38d939bda29e25e1cbc314753146391869328d61a52443c0b1110e3b64058801501de221c767840d19721b840fd8c5114860e763478a4714921d446fa89ed10aa27ac4ba89e713d2364c5268c750bd6410494485a70a560ff44f98161267202345278667113e0acc8ab8843052a384c43282470739314655c8a69151e2a7c50295611586199c0b08f0913ce27ac4a18c75113e25d47a3852b05660ad431d8e5f07fa20fc97d488799721b8400a80ef03f602c44438f5318a258927a9c7230d261a540c783bf20a6426c3a88f52a13729745318a5f13ea28ac2f5806d05c6342c6bd89490b1e2f649758eb89ea71c8c34983bf186a37d44f389431452342c4f94887881a1b8400a81fb01623d4c6289703110e54e27a9ccb90dc207ec45d956b14861a3c7a995a4a0a72e9c5344ed985f23a4a767c72313721a5265cc6e114b1314617d8e9281df1404077485786de37d442b8d86863f2a945688abf15ae2a0c3a4866f07f63bbc26b955722ba362c2f485ed13560c7c14e829518a115fe2838b6281df02c400a81fb0dc203bc415857f1d9e0054077882b0dc255ac52c8cb90dc207ec52c96551bea279cab595168aff14045218a490dc207ec00a80ef10561a3c52c95a513ce31d452989ed10aa414c058857f105629344f994b90bd6283cb6481b505ee0b543f58ed922a915fe52c96552a2a15fa829c501148607ec3708f8f14b259546fa89e713d2294c5248a4f1b1630f463a83ff07fa227c15982b513e6294441f93390dea384c5794cb994c644c452f457f997255ac2bf8a429d9f0be452c8e931d9d406e0db86949ea312ec2204d939bea27ac4ba8a4d0bd6337e31b816113e532e654a899914dd323e2a48a9a978729a41568cde974f0dbc8c14999954a282c5208abf0b122b5a2bfcf571be904b60d9869481df005407785bb088e35543f8825d1cb6414c1af40ef8dc207ec00a80b10afe1fd4280832d0fa603bc7bc92ad025a0becb93412d82ea55ac16f82fd148606a43478c350d2e2e9c1df914d1b2659546fa85eb13ce279463a88f1208214ac189831113e62944046812d0422455a077c01501621f443e987f10fea0974283850103f635d439f8b49092e124c077803d0816396c17c82f7256115fe00a80b10b8a171c2bf8bf1192915fe0fd86e1016215fc64793ed2b0915fe00a8b250b8a163c0fd86e1016215fc7f491552aca45543f986f31f1e291c4cc87d10a8e) (ReplayFast.packedGroup 6 0x39f4acf41998402076c00a8a470a621e9c07781990d1e3bd43128a4f14a6283c1ce857b0de6107a2bdce7514b1107eb11857a873b29645c28a508403076c00a8a470a621e9c0778199073a0bdc00a86251f4e06d495f81d3040249d416a439d83b6005452385310f4e03bc0cc8a53083e052c1ce8a5881df177c07747a78a6200542ef8199103a29245268a291c223de43d38a5314a2293c50786f50e9237946b883fd135626c44bf889f12ea349434182b51f9a494a3d3c2f70fa61afca6d8f548333005429885df03311b1e5df8beb1b0507ee2d288c113b227744a18c75113e25d490a851325060ad41598fcd0c6e20f40b0887b00e1066652b819903f62a64b5a8a73153e1774321cdaf1b1d07ee5268a532e36252c522419983f628a4b638a49149a294c32182f9119a293c38384e1066a33744ec89dd13be06641e8897510aa3dba0fdc1fb1822157c526971b0c8727cc8be88c083f707ec51a4531802a177c298864318c603be52080ef1961190e2ef8a5714b25c6c79a42ff948228d451f85a505fd14c62988c63145114c600a861b0c32190c29886c71cb2213a363c0151046431c35c87d305be295c30c861b10461b1c18f80408d8f0da45ab837f04f61b1c37987ae8a63208c2988a57149a16943d3876b102a0dfc13d828121121bcca6b47a794a2338452245319046431c35c87d305be14c43b5881506d20dfc13d87af0de6295c363d1a513be2154363453194ae19e429889df0082215418f83690d8f41dc5264643946a28fc0fdc5a503f5180e8e78d25089d076e52a80e3910e177c0ed860b0c0e18244cc87b901c60104333866f0ce219cc5328a670d8e29b45378a5d0572180c53487510ffe279c4f288e717d6190a363c5bb10561c8c3f84643868a2bdc9a68ce52176120ca434603986a190a071c6090c0e177c15c80e30b7620ac6aa87f1065a097472d835f022e26ec41587b90cce19bc32686c70f4e13cc332855d17aa26fc3918603159526fe3338d93158526eea3993571f1d1e9e326882b13761e9c3918a508f4f52bc40289e721da239c75087a68d8f39dc3918a8a8c9b2b243918ad083e721a4467823a81c715ac2ef862b0c12181c15c86670cde038c32181f31e1243b44df89e70d6a31d4b2d8f0913ca2fac8d286f30d265764b308acb153a180e6f68a7a83e707cc5528ad715ba2a0c6778603129a2fac9a646438c8626fc35686c72cca2a743268a7a937f59b454d8a790c9b200c5c48cee8c872b2456886ad0d8d038e333856b0bbe18ac30481f305720d843dc86070c1615646498a591e1243b44f389e50d7e239c5f588f1195e193432189bf01c60cbc6718a0905f650da071c33b234a1bcc349869507c20f640c781b303520b24018800f00be038c09049bf8ce619c433387b905722b1cb368ac3137e0cec9a590910b5a521a657c8e70d7e15643ec8ea105be32bc52b833b1a133ea44f94caf958e0cec3d34c938cde199c6498d89195e1bcc38d93ff159d32be45d8040992701045648ad1186b1c6c45d4be78d7654ea4ccc88703b61824303860b0bbe266452f804114de297415c856b17ce16ec41587f10fea09741af8117186a296c6778951167232bc6498a68995f1bcc52e94730e3a29949ef93fa986b1bcc4158a6f0ab226ec3328a69099237025f3c26114da2f9c52d83fb19de32ac63b894d18ea0abc1588bbf13ce4d244018d5306e621dc5798933107e114c1e0887897cf0ae45f38a690ea21ffc077c0ef13cd2f9e53682b911761bcc9fa8af697ab0ab45528a9f13f61d446718be7100926ee2ac91469333221c0ed86090bbe3e4452c48bb905e1ae42778cae8f4f338c500479385461e4a0f9c2ad152a2a4c1978f3506de4ffc784848313ca2fac47889ba83b7221c0f981da886b1d4450241f394863d5c312866f0cce177c15c81f31dea2e6421a896715362a7455186b50a931c8c867926d0dd510d67ab82b903e62e6461a866f0cce1ee42b584350fb61e9c0a585490d6a31446848ad08a932b242a48ac28f4f0ae45cc89991176414c35a8f53156e162470c443585722e6461a86670bbe10d40a5868f0f4e2ae47cd8abe8f4f199c74d8add18f22a0221ac7b9057242a43d38e9b21e907ce7ab866f0cce1ee415c81f328e63e3cb8186bb086907ce15c8c3517321aec5ea814b03e61b1c8358acf23ce2ada0f9cac7159255140f98ab497ab0ae445d937117a930d652e8a8515122a545cc8c3506de052c63c8a709eaf186c30c8f57103a19bc0208d8914a23e7639187772a8620527abca470bbe290c5248a570cce293474dc2b90b4a583c7ce89d9128631d47af852a97af1ed45eb87ae9b13199c5274d879b120c7a5d3ccf914150c7e41187731029076e521888703b6291c6c385df0572435c7ab8b99174e052c18f8f9115490c7e5d3809f1f222afc56b8a83063e30245648fa718a1052e2af801b0d7e3cac313814b02823a6a5d3c2b913322e9c3a88f4ca1af221c0ed8a471b0e177c30c861b21ae48ac52447338e921cca915d22b14ae20748138a53148a0fec6f287470e92205452887232a860dfa890ccef18ea25c44a88923135a0fec26b894b0b1e168c3f8841b0c761bcc8908d329eab2b0c53e83cf19de36147aa894ca457295c40e8a532a220ab40208a4f141e48ac81783690dea20543bb8a50aa23))) (q (q (ReplayFast.packedGroup 6 0xe941e9890d122621b441e802906e60ac41a18c268db344cc6d04249949e28a401b87bd01de207442384330de619242b58a4d049229222d3c943111e239c81d4249948e3e3c1818b7f120225c44ca89ab14a620746588887049231b426784d50c6618b42c785a70fea0cb444587490f1e379414d83fd005221a449988cf089e1b6489e86a31312307c14a821500020aaa445ca1f05c233c2124ced927e6222c1a08343049131b6711878d0e92287a445cda905360a5414e8db7143d221e40e88870b1e168c2d387f5065a222c53d8c6d1b271d246c1c2950f1d32c640e8d83224131b62d385a314f61d243c7878d0536133c3168c6c9117075420686bf1d421f4c16f8da905360a544f9806d02c23ba458c885b20b6006431d8a51015e32c4445808f18e214b2443ce2d1db2221c7508d9314f5221e76c8d9b128a2cc470994491b820584443863c9b83280c6dbc74919621e326cdccf91406364e3a4878f0f1a0a6c14a8cb09b07177c9fd87471c4d2dfe7c7897f1286239c19b881d0d020f3c3418b7f0b1e143c3fa832d148a360c15582b11b0f4fcc1624d838d7e1f4c16f82c505622c225bfd0551611221e0b08ed90c6e3c9c2ef83432612205a423cb7f0fe100de32487bd01de00dc5188a2f146a28dc51f8a3b079a29045ea8a3b0b4a28e4b08928520e208da01bc649006e51444238aa3152654344438ac693af33946438d3a806f19243de80ef060615ac01b8aa3157a2a4c5638ad50cce37f45ea8acf1ada275c3a489951356400c68bc78f0f1a0a6c14a84cf196217b49458c6d9bca21a401483fd119e24cc22786d9042a44f400086a318da0aaa658c4cf0e92199c5798f2711922424037928b066e2c4c3d4893f0db22dd489e8b16995f01041be8c3493af362c473888f128625fc2068ac715aa199c55e8acf1a2e37bc6d683bf144a40ec1f886bf1412249c88440378c921ef4077856b148e32bc54d8ab52a8a2b0c1a28bd513ae2b0492e8e1b13b200dc69c4bd596d226ea01bcac31582527c4ed89dd135a265c4ba8ed9006d26ee5a28c3500821f765ea80ed23b100de63a8f8f0fba227c01b85e9055e26ea657c649148e294c38393590e0e25fc33386811816250c44f85c305622c242d785129927157c63cc6bf283d30d607585090c8e4aaa5eac7770452087423286f096d3118c3ba89bf96be4ab2439c6670d4621cc4cc49bb8a5641bc8ab49998cce319c350900307fa0f4a443cad50cce2b74ab1928b1bca0ff444349678cce37941ff89711356279c94486e124c622ee43690871a01221e33387ff13ce25fc4a1911d113e51247a392b2908f514444396ab0b4a211caa394af1b6e3392423c8472ae1221ea288a9515922b5c2d283450e0e1f9c4ec897f1286373c8bc8c0a8fbb2b0c56089d71cae2da478046498f7a03bc3ee88290c924a723eeca2914ae292452387dd14b2221c55a95472a8a35ec6728a0113b227744a18c7512ea48549af852b0c6a0efc35c855f1789221e4238a4c909f200c3ff83690e8e3ca2423c5eb0b4a33944ec89d313ba250c63a911d175a25d482a86e10c6a417431b48098d723a4a3eec7bd01de18961f588230b7e51bc31247a788ca4bda312c82307d615ee9b08816883f156435987d8851b55c454d41f3ad562a520b2ca431452107c0b2882b1ef105963d3866f051a00542bd8a470c1219bc303862514ae1a3c2ef8f0913ca23c45f587b9212223048d28335269a05942d683110efe09840f94625a28a2b3a146c0150c12181c41786ad196e1894423828d159d1e9e3d380150bbe15ec3048607148e29243ee8f0913ce31d467789e517d6294c4838a57148a0ad415988c1234a4d3485e86b30b5a1bcc43286932cc2210c1df84451bad1f7678489e517d6371c52b47a7802a1824303882f0d5a32dc3128847051a295a312c82f0ab213bc3ec92b525a915ee00a860914b114c62ac895e883f28a400a86090bbe107c63185bb10561fc43fa929b0de635d48aa849709262964b2a8a490d1e20244f38c7514a633bc3478a4f148a381c892855907e2283ca109122883f292400a860929a6005430486070c16177c3478a591006279c0208a5718ea4ffc67786f31176291217fc5a5177e2fac997921484f306d495f81d2840b1c8c4dc97231d9d074e104820504f2074a100c6f50e922cc44cb8e13208a180a0edc81f24d22c940ccc7dd1a9503be0778a5482971284a2f40ef948603bc33786670f7200542ef81db033208040a582ff149e3e9c7678ad12cee545c4f342ff802a3bd42ef8a47083e19bc3dc868f0a622afc55b8abd1e1205944f2414b802a290451782ff17322c3451c8fa718a2052c7a94201802a177c30c861b040215ec40e8e111ef23e3a2bdc0150bbe29245238a4d0a63295c1cec6730ce2199c19a85a50fc627644ee894318ea25d490a851319de14b431a804523623dca100c66f146228bc51a8b0d147201041308201147e20747ce42018ce60cd42d287e313b227744a18c7512ea144c296852b1db201148ab4199802a177c0cc820118c60e74523441f92ce2a8a1cec667073a2934356916d14ad0e765638ac91b362ad2100ca2f05fe51cc5864199802a186430d866f1b1201046c38a5081df290c5248a4d0402076c00a8a470a621e9c077868f0bbe06645298a592db231e44f68855148a) (ReplayFast.packedGroup 6 0x18160d7860496ff1ef407780191b362dfc3568def1a0a00340d78b65005a58341a980e528720c941128385007a11a4acd4d059bde34146eb4def805606dc5b24dd7a58200c4072962a9a0b1cbc68286929bab0a740f74dc79a76169436389e49b3700645bf86ad0e365b7434a4d0587b656ca5bfc0190f7a03bc4eb8b7e997b0be462d4c818d6a3bfa62dd2c125860b5c0db807d00612dfe52b8a47149a296452985a50bd637b4b6c8a450d664cc258ac1af0456454439387252871275e7bc835516fe19344eb87e90b8e316c9f249d786aa23dc5f887370e720394a1c8bfb227608941c2814d007a38ea326c72318b61a640de8694803300645244633855e3dca01bc58f07320e7c196863319021fda00cca4d0f7a03bc01b80190c9a1d1c52389d714ae2c5465e86190c3601041f58a52997b2d545294b15945216948e38943242a48a482a83bf238e31d44a187530eaa2c54296852f0bda0fec8ab8f59148a05d435990a51f8d2c561a28e3302b23b64099896f12f22fac42a931324b9275e523801913ae29643b28767145217ac2d28ce51af627644ee894318ea25d482a90411db238ca4ebc7bd01de00dc00c8a570c9b1d1ca398b7f0c9a2b5cb2a872313ad19365bf94730e8e19e43a48751107619344ebc9d70dd21bacaec822304562c9a4ebc72316fe1acc867869307c24ae4a4c969680330064526488b85fa1f4a444d1e315b9217e1a28f8487531bcc4b889010b1e18cc049c7f7065a4c5200cca29006e291c00c89e713b21ef407780931a09078e26b8df30f29024e5bf91e314ad00665148a4d148e275c4458c75006e375442f86790032250c19b8d8b108a22fc507809305c20a7483c85a303c60ea458a8514908b0ff4b2343a990b2340400b819703c9078e6c588e70cf20ea41ea8dc712260ac47de80288127362c5079079053a0b8463a8943117e19e428890550752366c41e884502b2216444480170126078c92c8fd0803331d44a18d8b111e01b4171816119f248b468580af0b4602341d4801919de32f42f58a268033006483c8f729bab222c63a885f006e291c4458dd5192629126eac1d51b1631d444789430cf227cc03682e302c233e468580af0b460ea400c885f99de17ac52c40198032217c1ea488b911628a26e7c3fb1df1366e41e890d1ee6453426a8dd51361222e3de80ef006e2dfc52b89d7006e291c4458a4c9963482450d48f38de61bdc6588ab69117250c2d29055242a48a46c58d9b11160ea46e3840d11e5371e33c8f7320f2283a1d4c3fd07521a826cdc94320aa34c485288f398ea362cb648a450bda319c69083c111e534c64a18f5893af291c01b89d71a6228d451d8a410d5a51cc51f85a5275534c65268a4713ae00dc6988d9b14ad34c62d28d309b831ab418c4d31868a1f8c4e98bad1a0b34ec52c49d78f7a03bc69887bd01de00dc5bf89d71b16291c6828dc71b8229326e3cad50d5a431ca8f968a9b83250c90a83bf14a61ab441185bf0d2e1a4c4ab873d168a36de072832a9a0b1ef4077803716fe275c5238d05157227fc55e86ad05c60d147d44d0596fe295c6c589430b4a48a490a9055140a27bc1df86ad07d6208c83c83190b7e280c020866f25d6048cb5249d798ea291c01b8d0513ae28d451d8a4128e617ac51f8cef0b4a34ec51689eb214a25d46cacd7913e1275e6828037148e275c5268d951b3751cc5294d9594ae1ad46c589430b4a48541df90a51b2a0c649d58ad69b2b33944e98bad1a762a0c6348ad093af291c682803714a651cc526894314ae169491489d71415341652380370f7a03bc5bf8d051a63189451d4d178c360df440b4d058d6a362c68b809f214a39fc4118ad52e32556453e83450d421ee46824d1794ae29344a185a51eb132c63ee8ee3195d2dfe40e904911673654a4c488b8e1a13542d4878d10b739c492e4037945200dc527464990d234044ce883d0e320ac45c345a78bd6199c6f283fd07fe25fc4a18c751b165124866946b066e4104baf907910ca2bcc048884282bb057431b424993ce26ac4b882490c7500de01b8a488723056431d4249900e0e443ca4037949a19245238249006e1ef407785a710b617ac3a8928b1812222c4b3485b9a2e103442d488b941e0b8414e8b7e90b70c0c2b58a2705c20a745bf890112e226ac445885b0bd217b4459875515e632c4384870b0f0a3fcc679d715163132c614e82e10cce3684711897b130618b431889b317960e8415f851291670a7417086d90f2a1bcc31883a1073e0cb41b487f71d1222cc592485b85c20a745bf897103364a2c42d87550ea632c46d090cd28921e1458c956f0c7532c64bd898518e22314295869f03bd216e94582e1053a2dfc4d5819b0cce1b6480187951bca1c2c26783fd1632340442d8cb1117a25344c4903903ca14b4579808f002d32c64838d3519e52dfe0cd897f128622fc47390cd249e51ac0f2806d26c5169e52386490492169c6588b7f1a2f199c5418c0918da17a42f6891f123a307c5df8b7528d634c49a98df0996324845228c6d87f637ea2d3ca470c9209242d38a5916ff17ac3a88b7e911720ec44585eb16ff4a2c4b3488b935620ec80189950cce2b4437a8d168b4f103464981d50b4e27ca324c64914a5221e3a886d90e161c2414e82e10cce25fc45f8d8b0d0a40e461e976f20f2)) (q (ReplayFast.packedGroup 6 0x6442394d3028600641b39617162a0e1495681ad2b4d2c5600c83670b17577cb0b44879dde29121b3c019108e121c0a1850906ce0da495583852b4e06bc52c8a572c6a5954aa088008aff0fec60c43678a0e102428484870bb6050c00c8847001e2c54072858b06ce0c8c10f82250062010426f965286cf141c196857f06ce581c631802f202115fe64081af0afe1a2c34c86f32d62295c5299189141d2c562c6914106565764112818900821a6422a8740890f006424385bd2c2e459cb1644878a12141c24380e50b16459cb1d44878032080428383e70286211c2c6846309e6121c1b4951923b60e141149543255a0c140c691670352045c32e855d16292c9e907839a890f191cbb4914106561b9459341438032211c0a194d2851f03ac82d96f28287006442380eb02863b14824828f06d204fc52c96551002279c4f28d8b17d6580c835959b223e41742439184851f03ac284809b029e1944b79911f2bb21164246800f051e0caa824c019108e050c01e803b0efe03ac283904903a230d41b495b3162b278c52c822b162a1bac194818d0de60cb43468a571a131f844ec89d3175a20048258d09148d412628386b52dfe2d8a762c019108e050c075904914b259547628369027e20044f389e51b162facb01906b20b6566a835c58f0b7a585c67287e30a120214b05832d036e0b6a762c0eb0a12026c0a781670a0e0cac8a0800f2c2e00c40c496f3091a3b1282ec0eb2de6447caec930aa09300f401d877f040241240b39167048200c20a1c03d003215740b4904920a600840a180c902920be4062938f0a1202220a1c0190aba05a4075814f2282585c0a1905b8cba121c88f505385f63bb2824c03d00761dfc10084f30cba16f4b0b91670481211e41585bb1aaa211c1ac949909262d24330865b2de615740b64f9594ae294c507971b1f29389e6b68e271585410656b8707159140eea1a8a409fd300b401587449fcf26246a04fa98d763a6a7d3cb1d01ca0c1618283289f3b1edc3d6827d054d3e6e2d28f6e85cf2a4c5048a3f158e28941738a809f235bac4e94f798b4a27cc5148f6fa7d233927abc5a50fbe3394adf86fd146d3d564fb8a0319c228027a9c8011fc256fc8474f0799ca28a2247c441087e123c27a4eff8f1a135c5264ef9853a283a77ac2f919093b8e5318a8913fe28d41978ce29d9f1afc74dc2fb19093a4e3338b6f0d0a1bcc1df8fe69ceb1ad417b82789caf2ad455c8a7721b22ada00cc501003138fe7088a469c5b578c6a04e1b949e59545148a5114a653ec5074e119f1e29445278a4d14a61ccc5224e07a3f628ea6eaca4f14a21bd45294dcd8c7630bc6a94dc794a2294c6ea8a0e825b171c5928bf1025934ee6dd96d898fb09f41034c6384ba0d9a5c0c54716531afc3e849878866211a493d74106451a1e594851284030804956426381ca459a100c7252f1107b60da956483070da410592cc8033292452382010f7a03bc3128263130e00641008c630f06249c3de80ef060615ac52b8f8f149a060c17c8a4f0b4a1a1c0f687df13b2274c4bf8943175a48547a38513079201245c08a27141601ac9284b819abe2942343c6fd14a1098e4c380190402318c4938f8f1a862e045448a8b152a4ddc5468a930bd634ec37e826313ce27942d485ab12fe362c5f5886f1be21f844ac8c7d065a2194ab28911031e3e943434d43904623b25c0c0190402318c49382f7130e1e0c3de80ef060615ac52681839f1e350c0c18a570b4a1f7c4ec897f1286144c02f8dcd05b121ae22787a91701060e6a18183156e1bf455e41839a863e3c15c81831e0e1c4438985a50bd61b1c6c2941b129a25bc370977b0a55060e56e9563159e423c63b87ff170e1c0437f89e713ca27ac63a886f12ea41042958fcd009a0ff44328d0110d624a40c18d109a872ad45648ac72702371a100ca47124e261c3de80ef0032350c708856b149a294c5278d6d14ae381c52887491ba6386c86f89db13ba0f24267820112ea3b62678cd1d19e1389e50e8ac72cd62b0270cc74914a138461aa881d0fe61fd46ba8b251fd209449828b1c9a87249c4c38d431c2137f6a9f8ad49a874ab43de80ef00320d546fe8d4314b137f600485c7164a06ac58e4d43930e4ab400c87bd01de0d545268927149e00247c788f70de635d458e818f03124b341b48d431bf938466b6945103e6295c2d287df13a62eb452c85eb2db1381e2d28a569bfb17acb2a8806924f1ef40778019124e34e69568d0584562f54a8e876d008203ac194955325812f563b782292a39249e49387bd17aa03ba5bfd6d914b1249e4c387bd01de0064956800904562dfc41a8d0522a2063449381d1050a0a1c736492783e61bccab282f7065a0b6471f805f1922514469c8927158d34163de80ef0032261c9568b7f28a208ac0c781a7035653dca1c86f3276612345af87471dea163407591db1d120cb452b87e113b2274c4bf8bad1a762dbc5644b7f845600241aa92cd296e0ca40728afb163a58fca7b49878f7a03bc5bf8625130d275e3978e6e930f1ef4077801916fe34144eb8509255a06bc6fd86b30d161a6437989871b362c745268e071bf9366e0168d9a9c0f1694196952f0fcd37f656a8a811b7e2b3a6fdc6950d2e125cae88d9b80561d024c3ca8f130e2a4a682c7dd0a0e320428481d1001e) (ReplayFast.packedGroup 6 0x7ac0a18019254205941458a5714b2291452396e90542279a145c2290dd636dc7694241835607ac0a1801925420594417824106d2295c52c828b03e313240f8428b94b20da4a7786f30ca2291452382a10ed9090612081ab03d6050c00c92a102ca142410d87ab0546295c52c8a45148e0a844ec91090516073c74e832d1e461f82150c97f1b164e5caba421b807620bc3a1961704360a843d9828b23ae0d9a120c1ab03d6050c00c92a102ca296412084c90afe0da40f8ca2927e607c23b6c9e713b22bdca0288008b1700ec01f85070e42003c0df956c8aff006412084ed254220bc884879301ca00c415087af0516318c1b3ce9d039d0a8e79492aa848300ec41787b504f60a84b0b8742835707ac0b28143003220bca94857f048206ac3d082a3070a14243a185b90b7a4b0449395d085471e8401e82a30f0204fc68295250a0e4614960800f1eea585a0d5c019028605940f582412a5215fc0d584ed09ce1e9402092c101d6195419485bd2e824f920d5c82f03560e1428483670e861ecc2dc85bd2c2e160e12d95d0835720bc2c1813f230a198c2dc85bd2c2e15743e785092ba206aca98458381d60d9c192914106561ecc1a9961716a25bca120c019028654a42bf858304821e843cc8385007a04fc3c091852c5a585a120c5830032050c95081652a5215fc52b838501d604fc12091850b16585c12a824b065109060f581650286006495095290afe295c52c8583070a0da427687a50caa163cb0b8241148a291c52783cf2af227644f38f528cab03ac28496f3223e1e9c375458b803220bc8c287b30b1e1bcc5228a471c3a293a2c1c01902864a840b281eb2a5215fc41785830f420a8c3a1858f14ae01043b68a45148e293c1e78cd1272d160e00c8143254205940f58a590b160d9c2c1458b83d603ac2c582a704aa092c19345838032160c27380408b070064a94882f0f661bcc3288a45148e45846318655064e160c3a1d0d70aba196a2c1c583008256641f88a510eb638f452746559d962d44006804108125662328d3cd1da5162e0f58143003254a4284857f105e03ac61a858b05fa026c0a787d50caa1944aa787b3091a447a2c5c0190aba05a42c5931c8aff07ac0b2814300324a84417857f18860e1401e80eb0e8634e43c04743a9da13b4960832928260944b0b8fef0e85310e00c8143105e15fc65b81eb02ca4a84284836718860a8c02084e71dc21db486b91612c2e02141f44c439d5e1ebc96097690e86458412d8b1c8aff07ac0a18019105e15fc445473195462a4c56393fb150115fe0a1908700310d9e153824b04aa0c8a151c03d186a1e020f5c143003220bc35d8533003e07ac303860b00820a8c1b382f70fb2081c32282870f690d9e0a18019254220bc35d853303d6181c30580410546007c0b2857f05461aec950882f0fa219141b387b483d700640a1882f0d7614cc00f81eb05461cc417b8207039a4ab2398c14303d60a8c01d8019105e1aec299801f02ca4a84398857f86d2476ca8c87b5040e13242bf4731828607ac00c92a10f2603943988c6322120c8a398c2a3003220bc35d8533003e1cc23c9d10906551cc63c98367807600fc141932306560c8cb7d820283d700640a1882f11da00640a1882f0d7614cc95081eb070a010427390d70b7a585c1528ee104a2318c19141eb82861aec00c882f007a03ac1b3813f03d61e0492387310cc21eb43da82572c2d1cc6276864f223d07ae00c814306ce0da441786bb02ca4a840f58ed3279a13243e9857f85be29640f8ca4914ae291c5228a4f1452428c1fd83cf27c107ae00c814306ce141c00c8143105e1aec0b287d30afe0a940f881eb2c2e1424b7995b30f4e06322bfc01906d220bc3d7874714b220bc5248a47148a293c2bf917086cf03ac01e882f0d7614cc2848c3501361e040a787d10ca21954aa7911f091a1eb20b2c019028620bc35681650c0e182c1b38fa7008242a465691db04f60a0462187af0e6250e2656d07701ca50bc39e83e9006213b46568c42a0ef0c9419592c104ee310a7d3c0192112050a1b3c143003205943058607105e1ab4299801f00820a8c1b395192e6a080a1b3c1430032059441786ad0a66007c305860700820a8c621907701ca20bc02082a30fa219143da8283065505960a186ad003220bc0b28fa7007e139c1c285092242422486b85b90b7a585c1b3888aa243139c356882f0a66435c2de96170e7a0a9477050d78cc25ab40b6905d822e0c927d3c0190286059482e908921ae01047d390f58b7216f4b0b850906cd3e9e417850921ea57d47d351098a12089495550f5a5820d4c276925aa1af4224854c6ad105e222a844c6ad210f20bc2ae87d0a0bb006482e86ad105e14cc00f80410546310c83b85bd01ca38ea83bc2a30d5a1cf4018879303664c8c101505d905e3704aec850719860f9c276865b0aba4fba0b2c6ad003220bc01e803b0fa2059482e87810b7a193c39e87ac82cb37042838c352bb2330cacd414380321ef40a180e381c6059260ccc75183141c611191670ddd41ae2ae918d0d8a1f4282dd4d3209320ac4c34c1999de29ea0a1c0190286182c2ef8c192aae55fc7824ec5ac6a2bda459c82b11661fd260cc5070a12161c2c2800f16be476c3234b15940a0f3450042638a0e1424b1d82630b190d9e0db95d08287)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc1f789c28dcf010411286e696db0bd4a344b299aea439a57ed7311385261e8a987f4924f2b1c51f9199144913462688fb2916756ac56348478dea480a3f3ca35147634cc51646fd959a2b1437e8ad88f7b2b4c5618acb1476466c51047b598c2266a3d5c15f07351e9e8a4848e8f4b0b844f747998aae414a3c0c97f18151dbe020932318f91db6ac4837f185a4f3a3a2c707149d1d0e4ed8a45135a135c3a0ce23141d1cc62a98c108cb3372431d4655a18a293a328c3fb09ae3f02325d1a524ba28aa312c5572319182e57e8acb1b7e294a2c5ce1914a5160e2a98b288b031acc5c643e796c63f1c0dc802f07cd15fe41587d08a675bbc0b745319b761ffa22cd74106510b3e322864b0fa106fe0df8a8e85430f3c67c89f6851f2e9c54a428b84461c843754263a0562b22120c02d1dc908c610f83288403292452685eb1b8d06fe3a58a8c81c7038c0728bf10d261fdc0dec3e12931038e2c68e3b09124c2a064c3450401005606480190c120054167837d104a204c5b0884701c615643e887d50d661ae45a284e30eea196c331873b0b7a06f40b680c10875038e00c80c90c12005431280190192182400a884701c620944098747059e0df4280906b037e2d143ba84bf09723e3c6b693ef0e62163c2dc85bd2c2e54cc28495d1031e06c410d897f0d06293a10dc9ab13b235c46e98a1e840335b47c787e71a7a389a0dfc60910261d1c1be8b450eea12fc25c8d6d27de1cc42c793bb24ba27644a18a470a2601b47aa40e3803203243048015059e20940df8bb101c506fe06480190c120054167837d06f6209440981ad008212fc25c90f527dd06b617c8b6c81c700640648609002a211c167837d104a204c071855d168a1dd425f84b927de585c28392ad0b02330c0d6821f0d3207ac19440e38c120b3c1bd882510261f4435a81d1168a12e432d9617255a06b40f440c98a0200643de80c901c506ae58a8a0882cb04fc33141438d724f9a064c0190286156406486b916f5032600c80c902ca534c41585bb06aa1fd20b2c143019205940df8019209208040d5821b25821d140158f750b05086e2dc845d2de6476c1c282810de1080610081ab0e4e585ca1c82290dca5bcc1c241abaa8658fcb5083852c2e14243d396f282cb059406481ab04820d54a6941ab8192050c0d581be83e34c6456541bf8d66142400c81f1255a06bc6fd41ab84025da20b2c0c90032050c2ac8c1081db116424d40c9828600640768369043605940648263035608c452c41ab905616ec3fa81ab06ae06fcad392ac84c7006410d905a82cb086c0a181650031086e07683690032050c2ac86b303e2098c52b8a59051614ccae6858f13ca0a3c5f58385007e0a04b1a87e1065a4c1410d800d2b4e102c18281ad01ca00c427483e108710a2e1b4828b2a861bcc8b380e505420c12145c20106d20e1401e860b01d61dfc14586f30e4e585c7f782a1865a14c43f082df13a6277c5d688551002412c8ea8ef914a5098e00c81f1028603b41b4855914ae0a8452c85330b1e0a3c1318384851f182c09f828e8a675734b1989e48543098c100801901da0da40f881430192295c3598385007a182c075877f05161bcc39396171fde0cb429882df1a122962145d63f2c2e1952064c55900360bec0648385007e0a2a118cd6d2caa08c440089e513d22fac4d687e1068a464451d4231958e2b5451f86d9144903b60a1801901da0594076823129a50a2e2ac86bf003614cc17d92d50cb24b6a118c0ed0032050c41589871d42386c52c416582ca534a0d5d529108d05962ac882b0b761fd41ac949909d2448a076c01902861acc0f8823101da08c400c81f102861acc0b281d10a1206aa0b2c165003108c611882638a1200ec01f8507001e07340d4956c8463050c00c81f10d66059495682310352366c0f586971d3a0f840f480308463394c95641eb9b36318a0b2cc350082181c0f540ed82ca03b43c9416584360894191832b02ca03946318694843757b47e341f18b7622ca0f5c46304c616f48389616835707ac0f8821b07b20f8434881ab001d086e5fb869683e32fdc34a41eb83d61a5c3498d9b2c0d07ae1ec83e1001e059434a81ab83d21d020b2c9571e05050e00c87bd01c6050c00c92a1105e05940d5803b03e207ac3b7828305123e3c191832d258213b42dc87430bbe0a820f5c019028620bc0b281eb03e206ac13092a104360da413d828105162f5411884ed0f4a4b04a1c82332c9e063c52b8a591f1e293c5228a4716e225ec4c18b31175a2f2c4ed880314922edc2ff934d26922c1a118c14300324a840d581f102ca07ac417821b17aa53bc37991610afe177c52c8a4f148a291c1e7952d046115fe140857f260a0c1458e825b2c2e196c330855d2d5915fe960831d23ae12342c6428b9d5e1ebc9609439260a00ac2c1421b8032090419692c109da086c2ef828b1f1e0a86150857f152a2a0c564944d15a115fe5278a45148e0f3c52496e91a6e30644f342a195462b74540908f1bcd0906192832301ca03b4ba08b1c83e306ac0a18019254205940f887470ede45ea0f8c1ab03d6050c00c92a102ca20bc12085df05420da4142828114ae296440189e713ca25fc5f5857f03e253ba2bfc6f30fc20cb4ac393050b1629149cb8a4686cf0cb4151ce9710050a8612085df0356) (ReplayFast.packedGroup 6 0x270c4e089cb12ea19bc37e85dd18e214ac1ff8c1f04c228a47e6866f2f320e4453246fd946a5e6453145dd9f8a1cb47eb43ef81da103430b858701d213ec3c182610bbe1e4c1f78acd15762a845488ad90cde16942ee8a3d109a2b14a2e89d913ba250c63a89751e8e14ac31a8ed907fe3a2a2eec5a5154233944ec89dd18ea227c4ba86fd0a550fbe27d85870f260dec07680e90c2e15ac1f78a9d2d6a2a8c3378cff146221345b88a9a87df13ec2c3879301da103407487830bbe15ac2ee884d0f7e0dec4cc8f8f04c2270c4e089cb183e2fac63889750a56295c1ff83ef156e2b049dc8fcd2e2e45acbbc43ef97d62efc1f78ab52a8a2df69a692150fc63b646218aff868e2c1a4ccca8d1cee2a4c5b88a8a909b186c30c89d71bde33446eb45dd996e13ec2ef85870f061e4c0a580ed081a09844e189c113962efc63889750a5614b42ee884d0b4a485431a86371886128426d812715fd21362c3879314ad1bf61fe83ff05620abc8ab883d1db2056449b85a325b10e46692877900522c6449e8af309b60e422eecbeb156e28d455e83fd15ee26d49a587050e060ac41578b0a82972a245468e77145e2a4c1a282e5196627544e08c150e0a1c0c6388e171a0226cc29582b1055e0ff441e40ed89f6185c2c386fd03b603b4077814b0afb328c2ee414b89f6177c30b85870dfa076c07680ef02961efa0b7c66f03f5052e4e189c117d631c4677937881db161c37e81db0c2e09842ef887301da2aec5508a7f15b21694677894d18ea2fac4b887e31db20d1c7e440ed89f6161c37e81db0c2e09842ef80ed153229ccb5a8aa30f7e270c4e58beb12ea1f8c31b83472da103b643986fd06f613ec2c381db0c2e03a43c1861b0c32177c426814b0f860b7c95f816f18a60c8c195800f258215f47e1872f07b603b20b7c37b04fe09dcace8bb502dd052e4e189c113962efc5f58c7112ea2fe470d852b2cb6169490a87df0c6a144c6218be50e0a052a426c7bf138627045f58c7117f2386cb2d945d26bd1bf630b84fb0bbe1bf4077899916fa2e9c5ea884d0cae4ee42d283fb0cde31246554b7d8b0e03a43b98619103e2f5c13d924493332a145388b8d145d1bf62c386170bbe13ec52387930dfa2aec5508a7f15b2575cb78484d9462213465a46fd996e161c37e84fb0f26177c30b8a4701d2270c4e08c711332386a426ca312d6a213455149998c2e177c17f965a8dfb161c3c986170bbe266455086fd14fd266627d85870f26177c30b94808f270dec3c9948e8f6b270c4e08beb18e214ac2ee44f189e228c20b7c0210ac24b6c0b7810d20b9161e27d80150b0d1b0e5278a290f6a283a2c3ca550c2e161c5244589ad6a374c551458794a2294c337861710e6177c3df89c118e214b44e589750a561b0c33c858905720984b67840d149a3f3439985871485211e9748a568e670ff43a487bf138627244d68907056a0acc41e915710f624340478071229a329a361c61709f6177c7c787bf138627244e58c1f135a2ce44ba86c3150a2a6454e8a9f291a2a6ca9087331f9a36b442390030dea0f24267878f08020a6ca7946c394a2294c52784fb0f7e2704638858905721b0c4e18c1f1f1e15ac69286f51a320f242c3886b90de290c48382b50566001c499886b1e011b0e3df89c9167226b44e18c1f15122a345478a8b0dea4dfc68c8749162e26646b8878f2706244c14d86c291a31efc4e58975138231c44e48b39135a270c60f8e1926be2fe470e852b1f9a3494aac86f50e922c5c6b8878f27060a6c468458994aa294c30b85870b122a7452f94a9146116262c384fb1c4e5b7c2ef87bf138231c42958a290bbe31c429682611c72299c172832f07fe0ab42c4913116fa019c7194e398cde5e645214e27945e426c52e458786f6161a656c6f91f3121ce27d8a468d83098452985c38f7e272c4ba89c118e2272459c89ad1386307c7c785c3145e28e451a928523f628dc51886c10d46400c4228c8d1f9a0ffc296829b1be64e0c68086db812220f22e1c7bf138231c44e18bbf183e170c5468ab7153a2b0419b852b0a5a51241ff8f4707fa340458380911a6a20f22e1c7bf13922ce44d689c3183e3e3c4398a4f0f7e272c4ba89c91672270c60f8d190ef234941e485c3153252346d688471f9a133c68089150801170e9bf81950f7e270c60f86f51a4a1de468c8303138231c44e48b3910de2efc295852d0b862c0419b8b091a0202444638929206608543a686da960334641e48d251c722e2c301884716021362439ca89150a2a2c17286f51b424dfc9478749032a21ca5a3ca7d19ee2b0a594c7f516521fc236dc6db195a3bea3c9cb250afa2d1a2c3c5870f2538765428a8f1dde29c270dca7719de2a6270cce57151137ee2898a889bcf089c3784dc984ee1baa6e3c73d1bed306660c89c29b7f28943838a209b771c1c52b4db7a3ae51c269ecc3b158d34e60c795ea9a6f1adca5f4d09982a32da682c49b2581334696086e6996f2b843e04cad894e46ea63ed74322aa51c2631cf8f18c3063c6ac8a4e988711fc23c8634986b29b4bcc8a3e985b1d245614c1994ae293c1f78a5097ef06dc80342a5854a06c41044bd5aad22b3c51f94a914d9030e01080c297632fc401887f704b21a525d3caa3150228fc5c6c3fb1f4632ca37ec6fd15b228f487c8af696e3)) (q (ReplayFast.packedGroup 6 0x31c442a8a4d14a6290c52785c318da3d1c5228363025a2b94507801107220a7485742ff92ba566a11fc81b23ca205a074c09100a203a43ba8cae81d303b402887b50082118c4df409181222952071c1b50d35024627d809101c6294c0748873047e295c526971b19fe28a417f89c30f8656745b68ae4847f295c5268a51149e328ca2e40e389f602442b5823f0afa038c528423f89f602443df89c317d608fc2c48a9c847f13ec04887830ad608fc52887bf1386272459c89ad17d61d246d68b03108e0ffc55e88f3109b44b43c6423f951208fc54948478f7e270c5f588468e6746cca0646fd8036537a301c24d045d02460488a5483b706d417a82d481232944048860314a619bc0ed862d95c24082301c091237a294a048c09114a1170e1ff8732812313ec2b580911492038e52387bf138627244e08c1f10de2ce46388a4d0e9219bc4228b8b1486241c15a82b3108624b43018d110422038a048c0911491121614d86fb0f1d024604885c306aa2b9c27d87c71386272459c89c118e2291c52689cd10aa26b45df867905720c0c3ed87fb0e9219bc6348845171621ac8d784850066323c37e86c0890b1f1c4e18bbf139a21548d789c9135a272c4ba862d090a056443044859f120e7c14d84848b8702443c18f8f06aa170c5718dd518c1170e3df89c313922ce44d68c1f0f063e3c15c8749162e37545278d571c2635c43c79383053650c2048cae101da1f0c4e48b391382170c4398a4d18e219e44d6830300a21fec426849d0e9221ac51487c313862efc4e68855235e27244d6849d167219bc42280910d821be437d8df3230600dc81640918f86270c5df89cd10aa46bc24e89cb12ea270463880330bda05642968f89073e024414d915d11a305d4956486b9606211458b82710c5a14b4099837890c32bcc36086f91f2d1b063c7878d236237ca2e1c4fb148e13ec2b58749149e2b843e189c9135a270c60f87830dea43643c782950d82170a426c7830fbb1df402087b586fa206a3b6c6fb05321e3a399c5e90a551bf637c86fb069d186e0c7861780be47ca2c3c3cf194d014627d801500a10d8e1b193dd025a509c21c40518a0201421d4cfeb148901465248a55075213ec0288c0c875303b41bd83a90ee6206a294c7bf13862efc8d68d01048e090c6ac43a980a203b41bd94e0847f2a3454787bf0dee1d244e189c917d621bc4d68b391ba65784780878f0f1a21142d485ab047e127c430405181da014406dc7731681014606d83a900a2294a1d4c03b007e1ddc39196872559014627d852710e6014407780db149a19e41308a4314a2038e3df89c118e2272c4ba89c9167226b43378749160652a46d68b8b108a18b42968fcd0e65036e529826109f6149c439805101da02c407780db0eee293407187bf13862efc4e688551392248c01d83a90bda17a45218a4f1e8e31b4522881b06d20e4416f82ef298e283c00d876c8753098427d852710e603bc0768a4d0f7e270463889c3177e272c4ba89c9135a307c058852d0a563f341f883fd07fe293cb6486671e8e0ea45798df316321c2c34089350f2e0efc50784c928510ea60ac8ed9011e024431d858f13e61324749818f24a6283c17a801b1952074a1c8c58715e5038e3df89c3139a21544e08c7111ca293407185e90df9038e29583911485036e5298a5110e613ec293805101de15ac3df89c9167236b41fe8f8f138627046388c1f1baa293c3408d2510d5014652a861706f603b430d8283259a1d1c43987dd0606098401f856b0f7e270c4e489cd177e2ce41d488450f6a2ae45658a3b0bda17a4337958318d20cdc43386a114fa226c29480e301b601447e88a208f6b0dec96687dd01da29443df89c9135a2ce442289c118e2270c33c8261007e19bc6348b8b0f6a18b62f6887715e6244c8a68c970c5a5b6c7f947b598d219bc4228a3524fe241c07182af0562286c0038d711c0624f437c84d88f2742ac0f143a98fba2944529852710e61efc4e589750fba0dec4e48a4d1f9a03b430b861b0e8e00fc14192cd15c226b460a82612d9e038c5078d711c061bec1d48ed91e4d186e1bd881a8c2f21cc1bd87dd09f609842b58f8f0f7e270c4e489c1183e2efc59c8c710c361d1c14192cd0c2e2e2c3608ab715962b0451c85ed28d62bca360cf8f0f7e272459c89c118e2319c5c586c114a61bf62f687bf13862efc60f8af3149e51ac51446c18f7e270463889c91672270c4378c1f1f1e2ae45808ab48c370dec30cc0ed1035185e293826111a21034360412da7ba5402071c6b7025a038a2eec9c3139a2efc42a8f470b0f46bc6f98b1906620e622c2c29d138903b60768b2c87230ffc1c843ef8e465c8c86740ed81da1ddc30d8619255a089c2c286f0872314b4ab58ae114520cbc59e82c511b241bc719414ba34a2972076c4fb002a185c524861709f60fbc07785df01da052c52387bf0572270c4e089cb0f6a31c44ba852d07222adc5338acf073b0e740fd439187fa0ffc5df8beb04c219bc483804d0722295c2d28b7c8723298c55e910b234a0acc9a685ad2d85052e27d80ed0c2e0fbc07785df029632dc4e189c117d60e4455b8a671472479c56743918cde30d437e85a52c1d03b630b84fb07de03bc2c381db15c21f0c52884fb0bbe161c3b9861701d20fbc077881f03b6389c076840d0f06) (ReplayFast.packedGroup 6 0xc233acbeb177e47bc3ef8511048e04142408d01109200a44408913133e33246688071057e1fe433a890699a3000c024919c99932efc2888481120a0f3c1e087150ff201c40248047120e1b3ca6747f9977e144424090550ff220f265bc003008e533c2ba8cb589521142657c5eb0bc22964654c051149531b60af80fb0741318652289f3149a283c4f1869f18a71644627c4f9148d30d67058a5892cb25946e7469f853a135c00981610c7a25c44b988bf124226b46bf841b0d3e406260cc5f51bd930369768c6697f300545254bd795ba17945584bd59e3e2b725daca991546165454b41998b1e0144411819911610bae5258161169e0bac2f2863712e22e9e4a18b8d8a22134671b8a4e85d7289c5378a830122004c288894512922efc4288923112621544b7900502b60bac826815709a11166414929d06aa1fcc60e960d022611625bec66914a12dc69678a5696db0ca4191814523b52da61b48323169f1a3c5214b41a3da1454596ca81079e2b1a588c4ed1f392c064fd8d7915312b865268a5914ae27cc8468a42937b20bc4de49878b96261a4e3cfd514992716b2a970f13da21544dfca4d145227cc8598a4293771c249ad49998fea1cac7304965923a31c491e495d8a9e15fa49ac19b0e0e44aa1fcc3f507f22bd2479c43f088612d466484f482bb165c0ae48d9874a100211ecb6f0f1e4e0c11e81d72d71234655c8c05157d22c69f18ab1157a16445494875946e2aa455a85911af521ce30694d490d720ac430c7f30fe20d5c730484d91ca241c69a82cb056220f41a18d00908f163c2c88e850fe119d68c986750e291fe669a82af0e2a19dc48347dda3ae49ba3dac3f127951e768b280810fda45541ef85248dfb35c44f08df48d1700c45f88e6e8c4f2a44a3e85128c47188c02886268c5b2b4c58b8acc8c33144c9f1859115610a361468aa48c13002c04e42eb85220dac850406185d60ac403045dd8fe2124c33245c38972131433145bf835e162627e84ff001d032e3cc802101060be42ab9479019510764a28bbf124625bc20e90570c79152641587f30fe214262e7915488670b5c961808328850c3e286801485ff0d1414e91dd073108b68b38699036e06bc116848b006109ee00d86b704f1081610a86dc81b7014452c40d189b2067c458893c81232a549398ac880a313ec00a8a5501b6014430480d127aa036c068809100a2182476e8a5283ff2dbc52740b18e42271c3d7409181b6034428081ff1376014430480b109f615ac04841ff80a218242dd827b102e08141bf80510b7607fc187959a840b10cc3ce87f881a3036c0688b69007e00f41bf921081a3014441380db14a6014441089bb0c1202c427d856b0a020246365862b0ff6295c5248a43148e0cd43df89c3139227045f58b3918e2469485e809108be4d3437987071252293c06887b9056a0acc5c5883d08a60ff434983bf10f103464b288c7112a23c448386710ce620f4b6b908320c2034469140ed824a03dc7f840db94aa294407680db00a218240588a430cde18b49568efd0de60bfc79140db8a02294406d80ed040a142468b80410b7e294a294c7030e0a2192284c0510c56345c020849d0a522922102c50104090c7626c878c840b03b418e8051104e081218ec31d14a1117e38691be863b03b418e849d00a2209c27d87db0c5615ac2c48a85291a2a7c3df86f7138627245f589ad1672527c75985070a124ab422f878d065a2a6c896840d0a911626028882714a6014431580ed063a1274294457d8e9244fa2a4d58b035e2d8c16a868b0d924d0c6cd95368a531bdc3a48b030f7e270c4e48beb135a213222fcbeb293e374c75986f7183e19a49bf90d91df621d41c8d12d1c450c76028882701b618243ee40ed81da295c1c880db00a2182418e8b4f232e010218ec0510b7607fc18e948f0ef90c760288609102e16ec0ff84bf2af60c746aa439180a2182440b85bb028a566c5a4911e85ff06bc34a427b80a218240ff8289102d036e06d8a5481df57cc76440db80a2182407780db072202c43ed82ff0ee6206413d931f0f5d036e1c88a5700a2182406d8b4e872303bc028860906f6205a077ca5500a2208441380ef05ff295c102cb11148503be07780511042209c2b5820505fe2b843e189c317d628a47628a5685ff4ab40d796be840b0dec7c78c190f7d03be1bd80510c12206a076c0511042295a028c4fb002a0142074d60d1639014628084fb01d201440774091a17a3fdc95b405189f601440748c0c80a303b404880e900a207e63ba845e80a3292404880ed01d213ec05880510e46081486786932ad62b840c783bf0f86270c5df88e5148e14442c78eb9065a0b0c5144051812203b40fc82ff00a203a443987bf138231c44e48b3901621d1c5268a531486010452785c31be2487c0918667148a07041c8836b1c26072413281c7141e14a416f86fd298d14a64e68855189e1c2c4e18bbf1e8e199c4e48b39108a270463885c3135a307c2ee91af006e460cb5d90470a250e4652687bf13862efc5278f470246294c4e6885515e621c443688b50a52152417783908a9323440e54391853a4abc1d0870b06c7057c58c42ff81d2024402880ed0c32141c43980b10816152407480ed01620244028837f05fe048c1b481f909f61efc4e189c9138227345df88511246))) (q (q (ReplayFast.packedGroup 6 0x537c01d876ea06713fc27e800f07c634da5fac6950d2606dc5fa502b9cc2196c94d87f109261cfa320ccbf0c8210ea80cc5e51511404e5648ab50bca2aa2803ca4b200b16445264ff789f215a27f7c59b0a213f762cd8a949fab014454b485f95462ed44fd8a31142e3394903885e9d8b2ab454f8a3b140a2ae456a85e102c216549124e218ab6006c7624cd199a2196a6cbc8f513a509ee17a827a8d9f1b3c2b94d1f8d6e31125cdc4d70b2a437a4d7c0410c264f5220fca5914a61d444158c9514865c3c4f389e51b16347c3438a510cde2e6c5238f6d1452107c5228eef135e292220fc75110563254521841f05ee152450786f30df9347e4158c951486296452987512e1e27b442a8b4f0d6a283cb928e20935f20ac20685430fa21ab44d780ef992a532430780ef2b12347ca3349af8a86296441587d1135e293c35686b514a6283c3a88c951486365c710ca290dfa1bcc2a44d979056325452187d10d6a1ab48764c9590c22fc42e883590fe926be41587d10cf226bc95086bb1486283ca018f4f14512c762fa969a935f291452783cf0cce20ac3e887d520d61b144f982f7145209340368dd516251fa652c927d14911e9e52c8b71169e4b24b8746538d6625a41f18581256a110c3298e210a491a1e391860b8fe21a4c24a8c9489331e1c1d044258a8615fa126c82b04020cb44cc8e5119c60934471427f85fa1f52126ce511ee108063fa85d11da107c68618a1883db404c54741bbab122054262881681d3398c28f94aa80f705c4090402b80f613fc015807b00ae06ea03bc3cf13ed00ae042807b00121264414881d105601dc1aa81ed01d200740f88201060a0c940158eb90e46002c02b82d70f961f341c28693007a1e9c661420180ba01ea0f8c50500f500ae1aa83292c5600ac01782510bb223da0ddc08500f6002424c882b06aa4994017802b0bb231f2074c4ff00f5021627d801480f71264414881d105601dc1aa80e911ee01ec0f881bb05ae017c042942f1aea0ca4192822b001e0da400a85031492293452c8a47149616443439218837712640f8807b002a03a447b86f310522074415807706aa0ae417b92b50f961f340dd82db163a50bc07a8d7506520c941158369001e140c1db915914b23cbcb6c89e713d225fc4a18c75135a293c5298e1b2d8a4dcc7a38751047906ee1aa825b2e8206ec966832916da3f540068145005a35d41c286f1007e119a0f8c49906aa07c416b87cd040107c607488f70e460d540f6807b0de61264414881d00ee50bc194832504160da40f88ad715a2289c41d9319084a3f620f8d655100227944f4886f135a4c649fe81f0840301dc1aa81ed003a03a447b872300f6005437984991052207441582d723e61f2c0d78691001e140c1dd8f2f087e0804aab407b81d223dc24c835500f62fc439b8083086647cc3e682078d22149203dc24d01d223dc24c882906aa1fa4103827f00f600c439f80830456499203dc49900ee125c24984fb00f600744d787cb088509fe24c88f70de620a440e882b04fe13e427d8f2f2aae3e3cb2a8a49148a182c526427f95f61ca40419374840f126441488fb00ee0d543e687c90aa60b54219801f03125d04394822f04fe081a3f4c49901d223dc414881d10560d549668329028a1fa416b84fb25191fa61948145256a1f2c3e68385007e25ac27e84f909f64b5494692810a49093607488f70056094427d8fd481d3126403b83550fd23f7493380e91cc6093428f82da81d303a40c4824d001e365c08e8fd705ae1f2c1db86929b2f021401882d724ca12543e5869289330d543fa84991b2e3f762e0801489330d543f987f509323f040048fd71da200c489d805525f53f5e015811d24c9365e1aa87f30fea12647e0926704a2398c01880e9023a0624932407786aa0be48b182d505ae005403e80771faa09340188d970fe612643fa4d9786aa0be416b807d22c6005403b8fd505aa0624126881d1fae00ec1178afb001e00c401e882908b6365a7ebc0f1060a0e141924fd586aa3f524d7c35505aa0b5c4d7974101063f56a5292cc80f70d5417b94b72d320b5c219807b01061ca489d80f10076051411792cc9f933cac2474fc58b223f0e6c78c551add3f061aa87f30fea2e3c5f88739022658340d7962a9f7f29447dad0d9149d3ece3838e989f4f4ec47df90049f47183c0774f9994f21bd453d4e9f9d3e2a2a7cbc5ad0e061f7a7bac0131db53d563dc82af0562210c7e888710ece1a8a7a9c82124be14243f94f1f8e463f72781c8531a41095e12b82a8933326644304ef18aee11dc3ef4ee58bea3da429583ab08a13b8617290a29dbb166c5f74ec589de1af42204dab9b560b0a4cccb2313313abe4008fb523a93a7635a872310d6314274bc70908393a4e4b889431f6d14a61e088430a513a3e4d989d319c939de2ac8e769d0b172c9ab4e778d72452a72bc07f02d6031271ed30f0b96097492f4e3b89d23bc271cc72d1a9538de015822328b5389e1fd92ee8b9317247474e19952a169456e4657945a143431589f71b9e014440e8a751502195c6ebcfb7187e33926e7ca83145a14344fb801514ea16446cdc5e51af535fe95287fe9aab06d43488d23803a110a291c49505b6583429185d89a2f196c3318cd1823205b2664c44b0eba1b523fcd1d7023e1a6424a83b52b1a) (ReplayFast.packedGroup 6 0x1f4400c87351cc62c94305871d23ae30742c78fd70a8e58340c78f8f148e393c5274fd78a163f5a8a3c8d311ba344a8a2ca4f12ef251c52247b7aad6193e4698bcb1eb1124617b82d68187030c2b143ed948a37c452442559452293c4bb8a0e803320a43f887f3023e1f44248803104aa1edc32783ed0aa600647ae44919052047c01785cf0ba612447ce80a911da0d7a305c72d0d5a20a430551419af228d23f3c29d0f061f9a899d4fb145144c651690d9145d24c62548215119e24c401c85fb0f5137fea33802d0232505a4ebc6af13ad0c9e5f589050fc615d419680cd064d148e339890703021a9a03bc07713f10cce53e8a7b2e16434a198c36b06da0cc419943ef8e4642641f785229ad737fc6b54de986ba37a279fd29b0402475c2a440ef903a10942a186b301dd2d265188f3f0bd6014452047298e522d22468c8bf124226b4468512d8a86456a7e4c7d70fa6150c41a448f9f92123c29b803d28c543d600694a296e743d41ae8bf116e61a62630cc61149544962f28d98a24320ac2a490df223f0d745f851098d6a35727aec7f11eba1fca87cc36917f543d63f987f517e21a34b0650e7a1ce0d6c1ae8bf11f81439e41090de9f83398492f45238a461fda03cc07905b508b67e0872325362e3c5b9811f0459437e3f987f50e72398286bc079001d430e39c901aa137184c84d50b3903a42be40b88152a1242a626286229b9b17946e64fad9f5a01e407091f106493eb617c94d0885f1c6c7d642798d6a09e47768697085e007a5a4c723171e1fc408f803104b21fe480847298e521fc45a484951e3d4286359868aa1371854020508d8a9e2dea841c6930d2a50744ab8fc5a4ee12fc3754fc384561a4c617927725893d9e088864680eb02b4057804500e91e7e3d0879f0cca050432d4ecfa47e0b1c92582cb05620d0c8ba484d85c2066c3338c1f11ca3684342923f09020f244264ea190561fc274bd0f10fbd38463a997630f190f1e41f83c7163136569cd89e4985f1bac25f86ee897712ec01f822906460a245c3c5030a02123637586f1091a119a25dc4bb05aa0b5cba08b87065112ee25d822b15d512ee1918329070a051488880410c3a1dd49eb87cd0a6e12ec3784b87821e51524a5c3452675250629585e1149524b6a4c88290ba64a72063c55705f2020406348d1853a388c3798fa69197164455941ef8cce0f241e88d8b186e1d4461e889f0ffe06044f2890510de15d42b9804f094e210c465892d08a21bd40f78b5d199e2daa319c1810cce16642ce823d10ca45d445a86852d720af4319423da8921c2c11e463383025ae415d8c8f0395142694d8509040118be4b8896f12862fac5a093c123dd16ce53e8a81079a29e2054c0150bae00ac0548a28886b363c5168c931b29107673d801e8153293400a858f0bae00ac0548a47083a207452c89c7211910765238435002a175c054881d1052163c0ea82fb1d9e152c77685b3202618bc2f28aad14ea1d4426b83cf0cce4b8c3858709083a1442317cad7150602446b784d70cce38bc4a3819d1d2d16ce00a8a590b662ab453a8aa90ea2135c1e7862f049116ce29396d913ce250c2d98a7d1ade2b0a2d9c9e5120a15cc4f5897513ce362c6c78a790cce30f469a889f094e0eac15885b2886b00542eb80a9103a20a4015858f1e5e252cb0c8a29148e3cbc449843513fe33e449f8bad11a110d67508303086a279c4f289eb128631d4482897519f2415419b85110a5615d4502928318862f947b389410c662e1a21ad27d1af610d24a5c0150bae02a440e8f2f105200ac2c7894b147628d45198a31148230bc825927c985f279c4f58c7512ea14b46c7863701164f6c516494b9f8600542eb80a9103a20a42c78a4d19263cbc617894b14890e161948323028a0e12617c6cb1e5e2a645528a731e0a30bc7084fc3948e00542eb80a9103a3cbc414858f060629345298a4b1492296461a8941a516279c4f289eb128631d448289750a22415494185750ae64a24497ced90c6a035c24f892e8153293452380150b1e175c01580a912824232750cd7b13f5250600a85d727da02a400a85d70056163c5238ea1231e4234526451990ea14646e7487590ea280228cc51914763f145194519879e14647e18a048a3301b40b089410a313a865268a47015200542eb802b0b1e420c750908d93e635ec51450838152163c5228a491297252c5294e119b1e2a7a6f4cd750fe5224e5198aa71af627f23c9ca71150e2a245428de91ad502a600a85d70056163c2ef80a9145e2a2454385e30bca179c2f08a95150a204c40b8b451702463c3f793d70e8e0da453889f9151e2a346ef897312f226b442a879306863ba2054c5df002a175c015858f2106204c40b828906d20df40208b430eea426c5268f3f015227cc7508e7f1c2102a604f908d0d7e1f4c16f806d19f225245df8161112621544b78a53015204d4774863d073e0d0c913509b9702463c846cf59177e25bc52989f3149a377c5225089947627c451a8ddf1459420e8418a58a10f2afc6ef8ad6a10700544e34db98bca36e283bc02d0482490c192461998ea250c70d86192d8941c699392f2a0bb47b4288934900d6018c8fb505b84560ca21bac76706ea200282bc59521e23a62826c671120d4126413942481bf037c53545718dee3c042b887e4a08f)) (q (ReplayFast.packedGroup 6 0x377c5404187916255ac52b960f13b2274c4a188e71dc6238430540c989f21404282850315d6101c0f688171036207441188251162032429b80992222542432388cb14ad03263a388251046207400f87cd0f9203243be82e7208e061c0c5820904ae0aa4377802f08cd0b9e45889e305ce0c7c51d8a0d13e228d434f8a2c863f223c67240c98f921f34412881d11621d1c411801f00761ddc78c876f031e03244f182e681931f2445895c5149a291c32b8b1f00da0b8c5298411019107b657585350c3e010418f81ed102a1f443ea8f1903ee0bf20f6c60f09f2140430f85df103a202c45889c516e657145928a8f151229c45468a8703da1bdc5cd4b25964a29325b9ca09147e2af46bd8a92964b195c6bd8b1f940a4b9c50149c595d6089c5c349218eea5aba173cad5141228fc55e8a9305ce2a0403684109197583c447cd3113b1211e55a8ab70dea2ae23cdca3b226228da305c79b151913c600c84f10e6e1ce45f8860b0a0220a60f3868a8f6f232c54a468b98c2294a305c019105639843fa811729e2197a278caeb09f2182c28184f110563a843f985cf234e3982305d3bf035e1f2c5b944f189f2140421581e70032182c3f7868b09e227e2345c68b0f6d1fbe6e78a708f6f00645568a8f15ae28ec4238d9a8d17058441d84d70d1628645138dcd143d1a2e26b829d1fd626ac45f89211f4d182e2808c61157113c650289fd14161644892442b83ce006439184f9002a10ac394881d15d6140c28284f12bb242644ab8c2f0dd6119c3bf802d091600ec14480f10c8e4252278c50315d61c8c78f92c5277a330c72d8eb8885713e4215822d0f964efc575442b83ce13e43918693219e3144aec802b1f75079e28181e68823058426b8ddf185625c44b9888f265a104405741f586d251b20f3c1f50d6a10ac3fd860b170239ec0f384f107020a14a93818b19160e12278c1f51cf6079c5c086b515d6062c2788d1b0d29182e35a84f92a062baa215c1f509f21ad42358a59103a1f4c0f38b6283eb1ad42128a4d085613e400c80150d6a3a6c20e8c4f03ea294c52589f3145229146298fb70bb731546ef44f1883a13e435a8e9b084a06a486784f116c507d620e84f90032005435a8e9b084a39ec2a384f10e46433c34981f5283a0f841dc848e89e300644e2846a883b1ad474d8e7505ee1072235cb81103a2962215c02b09f2006400a86b51d361094282800f035206340f490cf0d2e2d8c34a820b11f608945c085470d160f8437987eb0406207452c846b084210ac2ed965509e2010426385df1e0a279c4f2894310de182c98c8ab70f37280c5558fb71471182e98c8a8c89e3037476a8325029214da22cd0890b2228ca175c44b292909fe00c90e883330fec7078cee815317d45254019815220a4a618019148d02a600c80a905d6291a054c79b163d0066286860b105202a43f78b25003206ec3db94030332331200cc4f101521fbc28680190d721aec3058829254211642b1827e89e302a43f780190d76182c66592a108b213c42ef920d16860df48a44ccb964a02a466587b696ab1fcc72d8f5c8f6f1fbc00c86bb0c1613c4ab585df16aa320c3a38f8f17c21eda665cb2501521fbc286860b105206b40cc81bb198b45244bb8747149e0f3c2888a49127e2dd46f84b2580321ae452240a980321ae452280a90e6b021452540a98e6a500c39a802b010a143459280190d721aec30589e301512c9639a8b1f0056021400c86b91052367ca018f2f14b22c9454c866707f6361458e858f25362ada592c5911ade24fc5d68c711a9e498258fc60b149d1cd630584f1149e006404286bb141e28a452c89c725421cd24dfd019150d24b65098cef142d13c630584f1149d1eee1278b2089e313c43f78a2900321aec35c8a450f763d6c52147bb80321aec507819b0cce20a494e82eb0b1e2c7c52344f18c16293c27882eb0f37006435d8a29141e1cd67a78a4289e3291c00c86b9148a182c527882909e24a742c780190d720f3c2888e41127d13c600c86b90d76182cab58a4f09e2297c8bf8a5a89e31cd43cd8a4f2ad6199c8bf84f08f6f2a6c52f8a311e9e285a3cdca79145a296c7a78a128e6b2a2c52e8a151e9e28ba175c829125a332a135c975160102a652589f3149a1644175401984d620a405494b50fa61f4480988290fa21f4c1358019015252d494e871d05fa15742a5956b0c161cd2327ca1f142655cc50b42cfa7a228a2135c019105202a43fa929d0e3a1f449f694b52ad60cb4305826b0a9e0b3c4718f8f13650b3eab5864f148d09ae00c882901524a74135871d27da52d43058f8f2ad6227c48089bf14b109ae41493ed015252d494e956b003230743fa81170e3a182c3f782cf04d6530439acf8f149a292452283fb195e32aa167c2cf0f362d52167d09b059e3932135c0510c163e3c1358a468c9f467c4f9426baad61eec5ec8ee30f6e164452540a980321c7439a8e630c16331413580a9164a55ac9f6858f1f1e193a4bbc815029a204a135cb2510521f4c1358977218e0bf28a4c0410c461dcc5aa497780321cd4731860b0b1e1bcc5278977148d222e089832484d7006438e860b164a20a43e887351cc633142c791491116152c523826b1499452641487d10fa6404e2af82fc90eb404c43a8a8a9faf29bc1568a409c9f053440a4b259052) (ReplayFast.packedGroup 6 0x109c0288a6f1dfa2b72213cca329061d4407a86f30fc2109c52e87bf08be27244e08db3135a2eb43c6878f27522002213c6f30fbe1d4485e842708f6480a213c75101ea1bcc58c87bf139227044d68bad0f1a43743ff910d10010d9e56c8adb29d229aa151c05114b20a8c8b380e5084e1c8c2ef836714ad109e956864716ae2d7a1b3c6f30dca0cac194836906cd0a8e8b380e500a21c8c37992ad0c8e416c1b4832d0a02109c1518a56884f459c07292ad20b6047c2c6846300a21c8c38d84fb002a1c944188117065a141c37993cd0cbe13cc213855b1a6e278c52b89d514a90a8e52c876f054521ce2a08872963b179478249358a4e18ac2f089352ac12ba608081090c6d27c63dc83fb129a26246778b830a5e319c35385f7009a09cc71949bf9d122baa4c9c65f0cca184c279494787f619bc58e493580a22ab2063c021018e0be42ab8dbd027a13fc27c809c91c316546dc48d180a2209455685951571232e01d8384912745dc165488f8aea15cc07c83a71615222e681818c911321d41ab8b231ef521d63fa85d51da120a662582c28fdf428c1a289928f6f164466a47a5921a244c463886d00522dac2f3909c8eff057c31d476f949a32bc524473995ee0d149e88dc28c87434cb3f4519805a35d4ba1450585ee2ba2278ce271491116608d825905a60d7a212cc9320d5107ea4b8e630e724a7a173c82b19290a1614281d081df1ab4712408781de021c1128a451452294c7d48a0f27e6293427c8a470a02292c52b859b068a26f43568a4f079e066c94c91c6844b006452940ef810e1e0c1128a4d141e0b9c41580ef083e41aa173c29d14520b842808a4b09f2291c043854b14ae166c17f836905ce209476442e789f2291c2808a4b14ae166c51483450f0629645a791871a761bccb1a85df08b108962a584f90a062bac8c680c9149a20ac41294d281df109400c80ef0d890866307881282770b8457c8345126a2762064c6b52a05021e043813b019213e457581750a02089451d89f1146628d45178a2d1482086426b85910a0a377c0f3897112e623445064225810e04ec06484f90a020b9c3f78519044a21d45238505079e2ab44fe84d702c201b428a8bbf12de271c31d42258a0213e4064813b010e0b9c3f7822503ce13c228cca951566282c3db8e93210d08964588519044a2a5228cc8b10a32190c2f28bd71ede27f2321cb731af633943218a048a3322c44df8a932446586a282c5910bca1462278c0870276140434542e7827629320f5d3e32651021e09d80c909f2021c57581750a02140c00c88b1043207ac4ff8a89154e4cac55e41eb82ea006410c88b103d627e454a89bf152645f467241eb82ea006410c88b1044a07ac5048bd71af508965058889187e33e20f5c175003208640f585e51f3627f20f5c0190fde05d410c88b1112608940f590550a220cdc67286ad2a062d8c1e089d313ba10ac0c7884311ea25d462088990aea18dc0ac80d6844b00642eb88b1127e2efc4a188f512de27642b985750c6e583c57b87e3088a03340a886f3065a4b1409083291eae06243568b64843322c44f88a33146a28bc5168a41147e17948a0897112de250c5f5905d068e1f8a0f5ccf90a2201dc500418b955a281451d911314d104ee2a1813b137a10943eb82fd09f2140c57595030efd04ee09d860d0c2201042a18aeb03161ad435d81cd0efe20ac3ea81f7031a570411382191cc22ca20c5c543031620bc173418b82761834308854301921b1427880c90082177c27c850115d6062c0f585010a0a2bac4e28b570c8e51dc74441eb831608940c58a5914ae5ba452589e517d624140f5832d065203342ba859b068a28ba0f5ca57030f47bc523413b8a86032427c85010a0a140c575876f030e0bf43ea882f10561b140c587a50a6e427c20384b5007a00fc261954b03a22d7c09d818d22860e1209dc95703d60c9409d80f1111619720f5c24103d51e9604c91110292546c192864720ee255c0f5c1eb2021061e3b785430a0a140c35a86bb0efe20ac0c385372abe02623bfc0c929a51dbe064854309f2140c57589bd084a1f5c17e950329a5195e57595cd100208ac3a38b872a9639b20f6c1ed0c3b170c25c8cd08c1707b429ac13f28cd06ae0d58a0a82b7056c2ce8b2b1119116628085050a062bac11592c50dd630bc84f84670efe0a2483b853688231c3c1a3918683175754b0284110316583c4ec89d312862eb467c8a411456412c6fa442b88561e944f8442b85c60bb4506441193e2282c87689f483db519c6ff816c8317166c5198ab31cce29820c3c407096a00f468b40c989f2140428180c903da061c2a18fa30c1e51949f895891755061e0c384f90a02006406481ed03162d149eb88291c7d062e27c8501030e006406481ed06d255acac48b550de610440c58a8913f228bc52e90b11b123ad20c5cd890315104600c850109f203240f6842b23964f4c29a8812831755ac20889b30c1625b4471818b08b23b8a305c9f71c8a2802208ca6114c6299452d8591128d062e5bc8a771c8a2ad20c3c50109f203240f6818b05522d1417385351906061a173c7d1239a1f52154c61d2845062e27c85010315095e6d791ee8413282467c8a92819313e428080c90c3a205c0f6c81d104620940c5c8b11a6222c44b889d92112339456a8a09157a)))) (q (q (q (ReplayFast.packedGroup 6 0x22c41688f58813b294c04e81191545027652988b1013a28d455e8a1b01961f7c170874713b20bfc63a8369236e386a04ec8b114ae02742f08e9913b2276c4ef894318ea26b442a892d2d8a1f9c14e82e10a220d146d483bf0f923f1a08cca99152e285c5398e99053a046204eca191466027453a41199ce234ca086c0dd0c8d032e55c8cb11469016606180790546459c392871b00b21acc4b4855307c60bf47e3869709f213f403f81890a4a475c089905b019610e41dc840b09861bc202cc4f9018601e415187230e361bcc529805915462a645188a17176a29cc04ec4d710b6388a02cc71b0e46459c15180790186081c03f80210de604340fc808b00b202741b08119024227642c7864b14ad027602c84ff09fa003c04e81490c8d046663a8a4d242e292a086c71b0e46459c15180790186081c2ab8a5300fe1bcc08c8117021a14941ee84ff001e416c52b96010fc227644ed8c75135a2914526923d09ae388c50c42078de6081c13c405b80b6026a13cca9f10be2a62103ca570ede294cb64894d12a22fac4d68af70fce28320fcc07f0aae031209ac58f0a49030e03c91670e4a1c6c41280c3244217342a7858105fa04760b589928187059c21388250546459c392871b0376030c0b5855d204e00846ff89930c1e426c30a8811023a0a0437880c50c12119a061c07902ce20948b380f50e461c6c37991cb0a8620942ac80c313b2276c4a18c75135a29245298a45148e0fec677852f0bbe4c8409a88130e8e1b02061ca5716e21f8203cc2070546459c39287230e361bcc64080c3003a01e4960816703f209e435983bd15d6162419085d71162204c7d6800f076e0eec8ac843d0f9a132416b805f09ea13dc26384c089ef2a8c54b8a8519d23a6227acabd19d637ea263c9350bc228645438e23203a144a260ca4d0c6a25c426089430a262a3a260c97112e6250c4d685131c4628521dec1af0c0a3ca4ad381d086431c949608ed50d660a8c8b3872315d6162431185d7098212dc7d695ed087909e603c82070e4a4b040fc81670186320415187270e461c6c3798279064a3a2440d8adf15d616242ef82d711620b7c52b8a4506422a7c54c89fb0d3e285a190cdc519dd09e613c87250e36081c03c816709ee4b040fc8c810546459c391828506fa0dec4078605008216242eb8fad001e0eec1de84c684f3081c03c81670e461c9496081f90186320415191670de62054409828506fa0dec2ef860502e201045758589097a175c45886f114ae0c84090822780be186463f41f98eee1dd4371804106fa0c8a0b3c825084e0df41bd89ae80f3320410391670e4a1c6c03c86b30d1a40243e787cb2c1a059c4c98117022a0b6a0b3c725054606ec9d687230de607e427a881510261bc40a6822680f30a8c8b387230de601e40b384f5035e43d4a5084f9065a295c13c914e89eb2bac2c488b114ae1f7c4ec827998ea29345228a4907f625020fcc2a30e461c6c37987470eee1b8c0e881f90b1222c45298a570fbe2c944ed41f9835e06320b3c07903f2030c1038c8105461c9c8b387250e461c6c379882522b606ec2a784f321ea4eb4213944b04f21bc42c7877710221b940b38040884f209440b88150eee426a13cc8250376512c52b86f10e8e1ddc40882790082063c0b3960d0dc909e613c8a43066a1f944ec88bf148a294c6378a0e84f327d45028b9113dd01e610380790ab2456a03cc1f905be3204061801d040e0a8c8b387250e461c6c37980cb04f20da4ac484270a8e154c2858a47116201e434893870879109e00e86f325aa110c27c83bf11620b442888a93150e29744fc8be915110b46458894313b2374213cc71b0e4a081c0fc80cb1902030c00e82a322ce1c8c379827905a21f34795842685a31f442c088150a8e291c2eb88b12152142c0a3814100f20b34168812080f31a5c1df83d90a22003c4a1807913b20cb43f08a56884f1f3440592d50c3e271213ccc8101860074103881729ba206c3e687770dc64b546aa81d1031a2baa0fccc810186007410387250e364af43eb92bf0fa61a4457588250b12158c065843d0776102c78781f8819713d425b81f88187081c64082a322ce1c8c38d86f3035a01f452982f91cfa4024b7787d7190a032c06188b100b6295c04e8eeb0fbe05244ed881b135a1d1c418420784f2320439292c10546459c391871b0de6141c5758427040e29645258621165717d452446e58cba1f34330462194a61d44b6c89e513d22fac4d68d71144a28549798a18840f020c2e6854f040e57aa213c2790e4a4b042838aeb0546459c391871b0de618841b48589084e295a310ca571e5e188437983250646038406e82290dca1b8c007804109fa0eec45884c70fbe13244ee8f771499109e2138a588a0f08ac0d78e892b4e0e1213cc5070546459c391871b14b21bcc5a78279106a160427c944514a627a43a88b25935a20c677f8a4484f32d3c52c80830de617342a782790a4a13e452b869129420cb43f089d3175a20c458fd2191491141e39182a30e361bcc2834a618b36291a283ca61106a44242834a618a0e09e617b81b504f215747764507969e296452b8507148e166c418caad143229843a886fc8a0f5a9cb424427a88a22c46444367a34a5b9a151c4fb0e36294c04280510e460a8c37983670e461c6c15191670de6) (ReplayFast.packedGroup 6 0x1f6c5f587df0fc2163c1968b7112821624824879f0dcd132e1fd8e2d06e227ba133c54f105e19a47ed8e25149229643ad97672816099c4c48b39183e21bc4f493030d021b5498c8d531fc2064c136893084cf1d6c6a08c6907e239dc5224045808a0b7c59289f314a2293c3c18f2303aa1aec17b8a2904ce42345264267868a19a40b0903715ee27644ed89df12fe239c895899710aa1a04a3a81951dd24e241d088d511ae099c463883d078e0e9c6868204808b293c5288669164a27cc79180450d76132c52687d70a7a154c5748a48899720bc2a787d8808b27cc4f18a0f14a22c9c5228013226e28a459d8a490a7a1f54411882f14b229340b09001111a247c4c489e5015a02bc2658d2f1a824d9c022968c96772914528866907f62ba4526922114b240047f34ae9948a29440b0869114962ba406d4b278d72154c3eb4b259e46293c593880905f6283c17c8b24964f29145278a510cd23c8c59d8823105e2964526875b181a29247d48b269677293c2ab8f2317ce2c9e0638a0f164b44dc5144ae98eb6303256fc3490b562fba139c6a704e61a824fec373164d27c641183eb055233024f7c3fb1a8238b44c78b3906e624944f491031ee90c2e2f08595138627044e58beb18e225d43f18247120a14b45748637120e15d4093804d1a020c2ca7c49af8e0a354c7f0911b1a8125aea2792969297168475f4941904e2fcc84d8812926b0f3c919492d9c1a1f1a453c595274a14aa43accbf0cb5217e44d91c090b7166c20748318bfe4d42405c7530f0a33cc67347e7989a1d948ef47dd905a3a1223dc027090611ec1e38ffd1e291f363df8bed26951f263b28ba08f7717ec9b247938cce307c5f5890718160af43f047438a26144482a91768e7315742bf47278bfa2ffa30fc5e51bb2187a33ad2eb0ce91b963568b7a8d3f25ac62246918b2a1a362f08d7d24791a2e43a87dd253519d61fd891f129a14bc5c1808f1db5195e2f589d913ce3b0488184c70dc22c1a325c82520d518862ab87d68c3f1794b6c46098d7a39322f6c2011f82093c37545e98ed64d5c2e88e610f760802258cd2926dd09a6258826910d917362c7929a89b70f5475184da806b15d42b98cb701ae00d422841b3836639822dfc5bf1e35158e7c78aec8a0f1f0c4e18beb0b5a5d245e944ffa69a3e5c68097730ec2200227bd1c32e0113d63858341033a44a2263c3731cd113063ac974e886b17c49078636881f2efc33a91ec880b0ac403382c6878f410c3418681032a0f1a1f3d16717e90ef63a49318877719dc36b43679e0215b43ef4361881e1442190c81d102906663338198863f405c7fa423d804e08f217fc7db06cd056e035815a85a30f34a0d42a38cce384213cc0192165087617082fe8193003406440e785c6252a070c66f1991003e070800e8113039c007405d80ba003a02bc057001d015602a800e8087010c007400b80160222078c00b01e1026e005809a8013002407840998012026210bc2ed23150826176869e840f28642cd8a14831706bc57541858b2232e2092c5990796325a04ec07f0b9a326203cc2a30e461c6c3798079013a046452b8a53145229643a88af713a62eb43f48a4a82331bcc38d872322ce03d4151807900b202a4365809d023218ac35a915b084e059c2ac855d059e0da4ab58a572c021f844ec89d313be250c473889f11de21545218a4706260c441cd83990316061409282950536085c46788a710d2058c9a48ce31459046652988b102322a4c5438a89150a1f7c2f089dd0f2625d48528d7913f1046652988b10d6a04640fc87df13b2276c5f58943135a081c04f90a50a220efc34b818f043a08245538a3514ee0d144f88f7e841317b42f085e9041229d210eca97153229cc2f385e304134d246f98d32840f144c59d8b4919f227ec5a48cf90bc227f20fccab1157a1784551411994a622c40fc87df147e046455e90a5270907e652988b113b2250c0fc8a3f0232429410441f9949a294c4ee89751162363c52290a5063e10d204ec72314ae1c8c15180a9013a22c402c86b51d3601e40dcc31f1451027602c86b51d36075403c91670e461c6c3798679225a3f2416f8a5915d605d452b8a29037208ac04e8d950cad06e6514956b169e58043f0873913b2274c4ef88e7175a21548f5839b0732068445592948153016481986b500f20a8c391871b0de613e427f84fd0f32003c0d486970a3602a48ad8a5714523b1457b89dd12ea29345258a4513e616546ef40a980b213e481982a30e36296452480a9021b5b644f38c752d91032e02f91ec80b31c6c02c872300f21bcc5298a57145229643a880c3a412283a04ec3691ece2da202cc0cb013a043403c87d701861c8c5148a572c021bcc151805911620b7c52382d12ad6315c41440cb8196043606182a30e461c6c37986b314a607e452640cb813a0164061807905461c8c37980cb021a1a5c1df8a4d148e292c52b8e9913b2250c90a410d85461c9c8b3871b0d2206e4285810d0eea10145af93dd08710436004800d043a01045a2810c81971c6c03c8a530e460a8c02c86f30196142c04381f99496295c3a18e9881970f9c1db8fc6813b0a8c061871b019602742a5868a813b032c02c80c300f20a8c391871b0de6142c04e411995622af45518df91501032e02c855f0e460a8c06180790de6)) (q (ReplayFast.packedGroup 6 0x2cc3ea41f18272028c412860f0faa07c410d803d09c621cc2e180b31a2d086e0f8860f225a209440b8b45084507c641280a3027244b40f887d50c561b1417b808683e3183c3b987710f420104331813f1d9104e64128219149e209405181f10436295c52481ad13e604e452287d505ee283c009915b0cea290c31586c510261e0c33383fb0bbe32ac2958de5056a0acc4a68951183e248c69683f3083620fc252893909b9086e41280a303e229240d689f302721f5417b8a4f0032152413f8f3f0de6086c5234139904a19d405181f122b61f5417b9249035a109452782df0642204c84d82610bbe4ad452180511496294c50789f31492295c333829d0a923cfc3798a510e9237941f88729056a0acc8ab81552476023c09c89548e53227c59989ab077e3a043c846e7831a1622212c8250cea108a190ca4306420da45298427246d0c86676833513be21545298ef9073107c652781f1104a028c8ad86e70cea0c8435d84250bda177c3078667228d17b640c95890c150c8652781f1104a028c3ea82df22b61b9c33a86670d8a006452b8a431366238c4e741f1904a028c8ad86e70cea290c02886b90a7a1ca4190881306d2177c2f68f8f1652163c4d9889f11c628a40f88a51065e3ee22f6c82501461f5429e872905be1b9c52782010bda0cb43798a0f177228a2394c53d0146456c35c86e7149e294c514877d1b7e199c394477d904a19d45218dbb205d1ca64d9897b13a61a0c57c94fc8dcf2094ab58675902a204c1bd909a8a53526429280b70bb9121e0158825014606ec2a480192136204c815872b0ef9086e0288a45149629445298a0f079e3efc00986691626260c4c2806b00c62f2c49288c50a220fcc2cc925318dd028e2a18a490436290c2a785590aba20940518529123e25344c496c90bbe121cb6485df00a2291c5228a4b13e60fec2fb85f30a5e023433a8a0f002610641e08fd122e519d60ea91090d6a0b3c3ec44878436121c2ac854f104a006440981bb0cea4f4a294c0a30436290c2a785590aba20940288beb148e291452589f30a522944a198a570ceb3a74265452980a2292c4da85292ad617368738a56899708b439440a3949e153c2ac8051014600642658bbf148a291c5258a57079e3fba265c01900a22534b6485df190629445228a4b148e132c52b40a38aba15642a7821b14a6209433a8667148e29144f983cf07f614bc2e6891f1312105c20c8df101461e146a245cd879e199c60f8bbf120e38547df85112ad6173452b46758cce153c2ac894d12a2307c4918b39148e29142b8c3cf07f637c420b87850d01086e0b385710436121c1be837b0082209484d88130ee21d1c2a785590cea293c373886b0de6235c52346e795262a046b68b2d27f115c610d82e714ad086e243837d06f60104412909b10261dc43a381670a86153c2ac8051043615c44c48beb14a621bc52886f71e02294c525856d1ba515c6243837d06f60104412909b10261dc452985430ae2292231fce1d151915c60b385711dde29422b8c5591489086e523821b14f629cc53e8a750dee5b242cd8dc4843718fc2b883452c16294c52386e71c3e2924b648a4f18ea4424b1a821a8c7f291c4c4898f17d62374b648a97153a4be454f4571948e18fc4c4898f17d6241443788dd2d922a5c54e8a9f0ae2166c2ba463f948e18fc373c59b152e31a4555463f8fc655f44ec4487904a01442138487102a0fac40b950921360a0c1958323022203c4004805c89a3205c2ef96c912a22ce44a68bbf148e18fcb05960313e6525c2688d0a8c7f5b244a68bbf148e014437389f319f2166c52544cb8b363382243c63f0996290c33a84270a9e15642ae882500a22234b6485df10321d1c52889e11312121a4f0c86f177e19bc37b89b50dae0acc1078a4b148a27cc52389818b364172446c9511672121c4a88b39129a2fac5df8aab14f62a34501859b07f6148c82e833d0e1e1f9231fca570cea109c2a78559104a0c8440b87470bbe18fc3f886f32d92291c4a6888d2242293c46bd3fb14892236ab58d8c8dcf28e433792868997290c265855914fa0144556854f151e109c5658675104a19bc373888d15aa35b42cd9532911b0c8440b874725e11b9e2138acb0cde19d42ac8a7d0aba28140288aad0a9e2a3c41286e7136a14a41568ad5224228ea373ca7d129a262467785df1ab62062294c59b177e2fac4da82b320ba0cf438287e48997109c52886750a9e15642ae88250c5619bc00c8a4300a2132c373852905be1f3c3ecca5713e6292c5238a0f22262602373d56b1a86283a294c8d311ba5b242ef88190e8e1f4c35d8be11425132e00c80510a52006452b8a4513e6292c523859b09962efc28883cf1cb21f4a294ca4300a20b7c52b8335148a27cc5258a470026132c2cd815b177e2fac4da85110fca0ad4159852887d720941f5909b102d19d62a18a488a7b156435f915a84cf35c44f0927c808b293c5288669164a27cc7918045003a099c52681610a7a291435c94c10aa6296433a8c1f09f21a041df91588a7b293429e867514b201445258691291119d64f284f91abe292229eca4d0cd22fac27c8e9914921dbc5258051278e2962133ca0f003a099a265c0130ce9099e2a789f304ce1ae452284f9002618ac3c18a49099629640288a4b0a7a19d64c486748a7b) (ReplayFast.packedGroup 6 0x183e01b848709a31acc02c8015091f1a54349895707c20f642bd40378d6600dc00a848f0c1e28a45078a53148e134452846298f2a441c26082a108fa439230ec76d0682065c4d588e70595183e867872312ae1a4c7e286ee8c1714441df8635178a14aa2f6c6b317c5123e359882b248100de04286b3006e00ac34a86f314b21744b2a970f13d226b45298a5108073f6450740378bda4484359802b0ba239f400e840314b259544f180368807151c201848e8bdb00ac35990c30ba206bc850835d1cfa435c16b82df035e2964b2a802b22422bac01bcb4f14a6190c52689e913d627b44d6897510aa291c2f68591006e0a7450c45ed9e5e337a2e8d0cf0e465074349927707c20f6401f926d0af5170e2e18fb28b9b066c170834519ca44dc41489d90e260ac415788e711264a622e1c78113b102b60b082ed015905160a280088b0316241158b2120b515ee37586ef097e119a2a4c3cd143914f65f58345030d14d61a2859b0bea14c2271c03f007618a2243c4870a1a138c5fc4529802a02ca243ca570a52121c5238a5112d20bec2af865314a6283c9058a28890f121c544452994b2294c2c5862b090e00545498a87151a1bdc47044e394ae166c529855f18f2028a268c0851496293452c86790fb6162c2c885e51e0a27944f489ed120a26b442a85750ae626d4224844d1ae20abc14e82e10eda31b432444b585ee3bb2243c8350b01111e047808d15e910fe0368d44884f20743e84425898e2e2499c442386e60554a7a440b85321c3c69943ed8a9e20ac3ea85cb130e4354294827e87d71b0c52843dd985a2b021d4c32f184d0dfe3a48a7a86af20ec56b434b90562662190ca531b5a2942175cb6708a10a463a591ce842b0d2c85b912683af0b8414883710ec63aba0c8c191032e0b8418181d70b3e16848318d01089a231c10a82a113ca27b443788550dbe1d841b9930685431eec43687612201075e0cb82e106061b2c67289d913a6277c6c58bad11ea21543dd82a1225e075ca7342a185d615dc2b980d70bf23ce2000c0730002111a141c5f30bee21c213ec3e30d66154c221843f096a1a7a10dc7570bf230820fbc3dd0d3107c61d48a0e83db00bc39b93c4835b204c40a837b1c91059e84d857a82cb29449058a0e827f3394103813f0b362ab49058aaa827f2a3c9058a8c82734b0425d40c1866a47bc52540b38182028e5078a512c6a4b947ec400b8c562094051800b22b61acc09c9407010e002c412813901461b94529940722b61acc524813f016655ac3a4866f207d02ce00582e7027e292405186e50272294c412940722b61ad43598165145a28340598a3e82cb002c051915b0d6a283c09f80a300161b941738a532416295a09fca5100162094051915b0d661b940b38427023206ecaa181648273002c051915b0d662094372813902ce109c08c95892a86426c30541398016028c8ad86b3104a1b9409c860f027e17b4a8481ec827f028c41294648273002c051915b0d6a283c524800b0146456c3598a4514a2002c05186e50272173441280a32396002a09cca530167445477740458eaa2f0a005c0b3104a028c3ea82f722b6002c09c8a4f0d8a00643b987710ed61e8484d80411f1e196c331858f027e0fac5218a571e46011419a87e513b225fc3408a45079e291a0b2d09b008200f429a40b38272028c412915b0166205c14481ad0ee21e840b28040835b2094051800b0272192c305803d0c3902ce09c909b10221ddc3b98287050606b4412800b0c963e3c0f881390e8e293c0fb8a470166290c13e8423043509f61e784d114e507de41280a30faa456c00586c503ee1b9a10dc68112f62dd41f641ad801604e484d87730c9607c441280a30faa456c36281f70eee0a0c13e88110e8e293c2c781ad1ada1cec52b821b289e097c19687e513b2362c1f6421b9f1e291ca9993bb15f233744ec8943054106b609c877705061dcc0058a4f04fe39840598a4306ae0c8a059ca471f1e0c0cab58a53113a2cc452290d914a1002e0598a290436209405187d505be14f409c800b21361ddc3b986130c2a07c452781ad256a0c8452b827f0a9237a40b6837f0fea398420592c71b6d0dfe8aa91d70bb9086e41280a30faa04e4005909b05062044309861503e2014410d837f035a4ad4191832b25820d4ca7280f109d21994205c40b0c810dfe0598a28843702cc09c800b21360a0c14388111452209405187d506460b3437340b380a2292c10d853d0272002c84d87770ee6293c0598a4320da0ab48708a508167086c05989950572209405187d505be14f409c800b21361ddc7c78773081a1d1c52782fd013e294c1bf84238de621846b6437f83361a0c5288985053a43848e788c503ca0ac4157844d1d4e005a10dc53d141d02ce527853d0272002c84d87770ee602ca060ca61149502ce4bf8b5914a1002e09c821b051202cc051882522b61f5429e80c1090e108c1bf82fd027e1a7433185d10b9610dc062800b271a015a211c21b027203040518825249201440b393d309c6196ca658e608183028c41292490faa086c09c8a4f0846059c5a2837d1f1e138c2e184c30cb6345c060858f14a610ec1df8cdd14ad108e41280a30faa0b7c29e9249149e0c8452b421b904a205a059c139104a02cc40b82892c7102ce09c80a3104a00f427185c31a2e))) (q (q (ReplayFast.packedGroup 6 0x1b843dd887712661edc639852b165e25341e48d7e8f6f199c2fa859b07fa05942288e970ae61c4c46f89dd2ee50bfe17f87de8f6b25fc5cf47ad95ca33ea195c7b329de0a9a0a3c8150656051c85447a79496293c52687b714891e4649c856e8f03205440995431c911a7e196869e8ee720bc03c8dc10f5a139c93b86e88edb165474c87e30ae615d4123847701f64a4a06ec37d064a03740288afb0fe620843b687730b1e3a245758325019a1efc4e18905149a292c3becc5914911dce06e898c8edb0df419280dd15f61fcc40e8a5488b708ac111808901ba116c01847638dce295a394d3eb0fbd075e00a81d68dcf4f2452746d18e0e2ad2361c5ad1e89059e413894117e61dc40b3469f836a0b5234ec00f006119f69d181a70b1119367878e3a8ba3433c32690c30e461a4ca0e85d10912576473197428c9b19344dc4677849e398233acadd211e34f22b7d1f90c6d0ce619c85a10b3e21a219cc7e30fbe0d24388886885770aec3e1431790561f4a147c695047706a42c4417dae0a35da07ec28f11e223945f5833b055a01442b7939d0fc6120c11d82e516ee0b1419c824510d222bc46780fd02fa3acc33a8047120e4194325417d955a47bc54740fd91ca2fac000823b05ca0cec3f18339273a120c5bb82450052267c315850d20fe05f418b80fd0e2905f65f5833b0fc6239411d82e506724e742418b77048a21a446788f11d6605f433ac33b055a0c4c958826d21f505f65f5939d11ca000411d82e516ee091419d87e306720ab4241850d0c5641fc483817d0ce23e022c2ca8f0e0e2a2a18bcbeb06764e743f1848306760ab418b89068adf08ec5f5833b0fc64e74241878311ca0ab417289070672085494889b525250c5e33b8705062d0eb63338a9a8477036452a4001855a26d411d805117d60cec3f189d1075a2a9c76080d91e5a1f6c458850d273a120c47888e5055a241c1728b77058a2cd410a8653077e0f8c4348865252629d4467887f0f82135cb828000875b014406c8beb06761f8c796823b13a21f6c45882e506762fac5d187e30b4214349ce848311e223941568b77058a09144348865119e21fc483865302fa2cd41df83e314ee1f044e48923062e0004b6b8013075a3e0218bc8f11fa61b4418b43ad875a106218bcf81062d08ee02880d917d60cec9ce87e31e5a03f6472833b055a0b9411d40d9851e03645f5939d1e46161400588f101fa1bcc164856f0e0e2ad47a48aa88ca70914a75864a8593002c4118c830ed620541b4814d2c42082c37684bd09f2452207ec58501fa2fac19d82c9156647bc54a42c98b0a2fac3ed800b0591161607e80da851f03f452c40d981fa036c525833b01fa0364147800b20ea13462ca8a4c851f2fac5df87db156613442a7855d152a166c147456f95723d2455640d991ca2fac06c87d705be4e745bb86f3031e1a5206cc0fd11e223945f5833b055a1ab435a8a5901b64e743f1800b0de6120c2b788d11d6642ec6c387e31e1a1f6c458858f09fa017c083852510d221241f28589119e226c2bd81752dae082c0238311149a04bc5d180d88adf03f406d87db14b2002c5f5833b0d5a1f8c458850d273a120c47888e5055a0ae43ea91cb05be294c04f82c506723acc85d88691092233c4408000859322c46e540fd81fa0ab479d423ba522241a07ecbeb15ee08ec3c182ad11e20dbc8488ce50906317407e8869133a1c54b1086d11ed908ee5f58ce511e20dbc62e80fd15ee120cb1082ad2122239419d82c9008e21a44328d01115e233c43f889514a62be42b78e3105c601cca1980d9006608ec483456f82f2068467280fd06de0ae418181d52dea527c7d590fb11fa00cc3ac8bad01b215bc40242c9858a0b24170817914a621a457c85848c9719f487b4135826a3392324c5a117dd190e3df89c3177e415464b833722e918a626785e30c6918763df8ba50f2d06162f381848c1f19b42f6c2b31365161645781a0856f0adc3f845359092219444d8843074e4702294c86510ba1612268cbd50fc62b72080c101020a02ba243cdf5169631ba215c00d0af5094e38189ae83af183c3ff4191aebe1d9c1b8898a82cb1c4466d9716827f534c059c0b309a200dc12985ed106a18ac05984870a8e10ac00e86b3081a2964b2a80150a5204fc5128ab115aa2a4c5048acf053a01b430e81911b160594b9992eb0b3a16641f88d0108820a842648e0083232b54512829d1356279c3148dfc82cb250c6c585170f6a5cca09fc42b02ca288450296f5151e2ab456581d700da166c1a2813f0cde47244ec82b111ce06440734529947e283451d8a2f146650ec51c92f31ce23f62129c4870166007401b86b314b214a4b2a801504a614d451d8a2f146228cca1d8a391792321c979425395622b545518acf1792279c4a18c7504a65a8c75b88b1077e0fc490945358c86059454785351559190e0b28a9e8a530054059848f8d66081e03c848e8167005410380370166190c52b8529155902ce52b80b3151d190e52b859b0146294a307cb2b1495081e02c86b30d2a1a4c0db81af0c1e0f8401883d92a96081c960800f0649081e2438037040d183e00a92772cc1081e521801514b2278c52b8a530c1e081c702460f853a1d443d34487806e1acc243860f00b2005434a869307c20f6465e857b283a1906936803f24ed) (ReplayFast.packedGroup 6 0x93415e86b90f0629642868015149617942d28207044a28a402e826b1e161ffc40196e90e8e0da46e08059203639b43d88229054d09ae2d289e513d625d431b816110b5017628686b914b2005452585e512be01744f582ed04d5017678588032dd2213c1b48dc1085e0f64166805d0649081e15e86b914b2143400a8a4b0bca16942af8e7d14920bb41034211949a093415e86b914b2143400a8a4b0bca08441738ef50612081e10396e8861316944f28beb1e0d0b9e1088d9105be1f6c5268a590a1a005452585e50b4a27cc5708d7912da2eb4b74884f15d50846526824d05ce0844526824d05ce278c52c850d002a292c2f287db0b4a27cc57081611af236c44b7832d17d612ec44642e7857a1ae477a8a4f0b4a28a42e68a0e857b14343ed813e849b0934649822484ff3e44446424d8a1a00545148a4d14b2292c12686bf177a151c52787d3149109365268a590a1a16948528225002a292c2f289f31452058417b869f1b61089615c82119ef229320f5c051091d079e3338707127e25144a189b31662276460582bd0fc9070e28681eb149505ce5df8beb120a4d2428887e31ba60f0408288651a02210c4948cb682b704540b940ed94ae15fc2ae82e701da089413f8a451452002c4158f3f010a292c00c858b14b2056c3ea854303ae279c63a8a490bea5b220adc00b10563cfc0428a4b0032162c52c8a4306de157416f82f714a2291c4f98a0f053a2e14009815b1bea1bf44f489ed0df61be44d6885510d22c643ca839f115e121c42884cd02aa068c0e18af281db0b9c52b857f00320934529800b14b2290c19782ad06de157431580190612079c36c8c51062e162c16f8df510ae279c4f289ed11ce23c442a8a4719c60c441cd89f7140627ec1088deb01d9079e0058a59148600640f390ec8613002c52c801906122572126c2e714ae15fc2ae827f149e290c0058a59003209342c58f8f1e990936523855d049a27ca112c22514ad0b9e52b857f0aba00ac1a5886b05ce0fb43798a511452293c4f98a45148e19a421f420f932226cc36a86d705661134224820f16151b661848a588abb1b64415855d001600648c6940714b23254aee46d990560064835457f94ae20ac00c85590afe1acc35f89cf280e294c5278a29141e002c52c801921da290c1a5886b0b161bcc36c49cf94ae002c41585590faa15fc35f86b314b2006417e802b1e7e294c5a78a4f14a22e1450742ed93ce0bb44f549b987a243224dbc7bb0dc22bca4d7cc231d1526762a98e788177154c05d448d80da38bc4a48bd91d9d06360288aeb001a08ac7948b5f091a1bac14284571fd256540c6498f95ca1f021dac3b50d25222e31883a0902f26b47ec43678dee26544ec83668c9b046434a44759be60e8212ec81710260df43b8862283831efc4e58975139249e47098c4307a611d4486411b9be20fec3a38c390dd6070444540b58fd6172c08d825d00621774249865b028213f4a72865b023600c405a864c8b832b24568928f15ad147e2b2805f0a3e1a643fb818f065a3522079c5d31cc61704a4c80f304611e9617487a493171f0459f8688930f2a8c54d8a9f051a3ecc7ea47a583362f3209ac3450596449c02f8685077e04d23a4c7491e024c64801878f0f4a3e924a7c34726da27522c0cbbf166d051627e850d065a0d1c1a48865122239ac0c782db010656f42c081451d1123be111926485930b840cd89b7188244dc4718eb10de623bc16448cb8cce311a087c2d705aa5d0419488cb285e043c00480f12061195e2f5894f0cad182e3ab8af28b4f162ca7d42ed928631d430540c98ea24a2c2d38966817b0bec310401f819206d425a82ed003e02f49d049858b1202a47e1465992ae5022176c1b50d6a0bdc0e942eb82c236c2134c65919dd02be3f887f3023e396c1af8f5d049e13f42bd40ad84d2340204ac16105da02b404a80ae84cb0e9c23982eb04c9260e014891292ef0f8c8ac495596be4b04932492585f22492399d3110e65250682284508e3321a44ce87188f3b1cc42a980190f3a4e6205dc3e312d21acc8ac8525206602ea13cc00b04f2207400c862327a625da49cc1f114a503a607485888d2f1a648068696924b0204a6c85888c47188c02095f3102d15962928e630aca162248fc08105ea516244ec3e5113903162a786e4817702ec00e4097812e031247ed4b30b112386a0e869891af21b487248d18d5e419a414d23b05e205846f9839f06620e8223ac6db10d90f5e2aa852484cb11cc1eb41dd83ba08e633787512c8a1ffc4f389e51b1621bc35084a71e0107766188d671ff2099498b813710e222d457987511e024c6411c89d913b6362c60a89ad1a5e1f043c7817f03ba072a11cc7e10fbe042411c847516310996337875104ca27a486990db04da20a4b7e42658ea226b459c878f04ca34ba462c751139227044d68bad21b61e3a44ec72f0d35224e5d78cb2911b3c8c3ef488195b62e5c56448738eaa360a381c7050e063402430cabb154255342f08051155d20a6a4d89a88c1725d43054825920a2fac4588dd30fbe1f8c2ba85730e1e1c3407d83ab094e3d2a3d5c3430f55206695d83849023199c96f4805943a0f3451047d994a6293c3338751249a279c4f4897f1b16227c88e89ad28922114158900316151f4e16887b798ee17d42cd88031aa6)) (q (ReplayFast.packedGroup 6 0xae41ce8a48801f03bc529800f0a1a1f6c027876f00a2292c52685a500a604bc0b94053948a003e07780c3009e1dbc0288a4b149a169400780531cfa1acc08785130a22017c1df807b011225345f58f9e811314342d287db14a605344b7882511f2292203dc01d256a5162029c0ef0b16013c0288a4b149a294c2d2888d13ba25d45278185046e2942007c05301de030c027876f00a2292c52685a50a1a1b2c285800f028e026c03d85130a22017c1df82d724ca0b6c95a802f0446096c37693dd07724874096407b81de013c0288a4b149a250c4ec8257149d003e286804f00a2030c28586cb00a61f6c3b785d71496293473e86b302323b5c04d901b0dd200c41da93ad00ae003c01e807a80a7030c027876f00a2292c526850d024e1b2c28587770eea01041be80531cfa1acc08c809b0d260c941db808880a7013c09387770eea01041be850d00a2030c28586cb0ede292c526814701363b54191805311dd026e18185a5065a4b043f1846f13b2274c4ee894318ea23d44ba85130a2215cc2ba8b010da641bc1d3892e80a7056ca17814f0136014a0a3c50d009e0144061850b0d9603bc2af8a5305f231e44d1805f20620e8c07787db009e0c0c3b78051149629342d28513127e2efc4a18c7111ea25bc4ec8e170ae615d44c3845f20c224ba093c0ef0fb6030c027876f00a2292c28685d7149a1694a8481270abe39f417c873b111a3c8c3eb853313b2415c96d8943088a10c421b849b25825052093c74701de030c3b78a4d0b4a043c289805f024e0bdc24882d9065a06d46d8816102b2347452982371401049e02780511496143452685a50186043c289805f0a220efc3a380ef0fb61dbc2eb801d024e20341f481470a163994193894d12de053631a8b01099235942954147821e03bc3b780c3009e01445258a4d0b4a1acc3e58f230d8e25bc4d48a53030a18a47e686c0824f5424857862316c212e425f843d08761acc3e7873b1a0a0b5a087c0ef0ede29342d28bbf128625bc4ec8a530c6e4ba468e40ef8186013c4118d4301de431c35c8c17003a049c12e8bf3021e3b540a692c106a220540a384eb1f3a1dac1178497001a3c3c21e41278186013c41180ef182e1dbc15c8a4d1486049c641876b104606ec7279148824f29440b78a48821f208c5f9825d0d72452485484e529d903be027882301861434087812701de1ab49d74127809e0144093810f0ede013c061882300a229342d2850d0fb6320c3b58815029a452425e81b90de61c8438f850b1e26089c4aa41b9990612dc25e88230ed620546a186ed1782092c19541279f1e3c8c3d3410f809e030c6a188231b3e278c4f88a4300a2292c52685a50fb627cc5b8816117d207d46d840c39452043c02780c3049a074a061c127021e013c0288a4b149a169406182070a96294c82981d31e0e283c52282b1055e0ab44ec89db13a6250c4d688f5066e070c2889349081614d2061c127009e29342d2850d0372294c85281eb0b1658d406141d3824e043c0278a4d0b4a4b2c783854b13b2276c4ee834501de414c4a188e7135a25d452993f3141e0b0c905829d032e29440f58a4503e24d244058d32824f293402780511496043c5148127149e16942868667044a09ac35f854705020ac452985c303ce33740c78f5916120bec00d80f503a64e348c04281949a169486293f684d716945d389d904af3ecc5294225809e01445258a4d14a659f42e141279452043c0278a4d0b4a0894093824d93e23942112c82300a2292c7c78c830ed6177c72481ad0f02205414096010de61bc43f2844521e1049e52685a51d1d043e0278051149629343b78a49145216948f189d913a627744a18c7511ea25d4289921520aa485c2ba86372506043c093889f1c963d9407b421188be15cc1d3898307a9081e51489f3009e01445258a4d0b4a375a0b9c5a504ae363a097cd8f12e225bc6c5861917d645a441282470a4605ca087c52b1ad2199c7af404793b2274c4ee894311ea25d428985751af23f34023807080db1d944db404f8a1a2fe452685a514b201b44f28beb0fbe1794482857308ee1f8c123857501f627ac4ba89e71b16013c33c810f074e00a448983d51b1e2f946a0876c821f01b44f38943242a2932036ca4d14b2179402785a500da14441df8b7f1b825ba207bc04701f2035a036ca590bca169449f894311ea27643ef87e300b3091c2ba80fb0ae611dc40187ff0dc204bc2558b06809f013c526850d17f2016452c85a50bca293c5228d6f177e250c4b789d90c6e1f8c1c5880280b30c3c52585a514b227945f5888d0d961f8c3ef824713d625d448285e50ae615d423b80fb00da3cd402c8a4280db29e46c7929280b31f6c28685a514b227945f585e50ad61f8c19689eb12ea279c4a18d6f0b660d146bc82d1145a27dc5398fa9021d013e5268a590b4a143400a8a4b0bca3cd402c8a4d049a0af43c18a590a1a005452585e5081a1694521806d13b2274c4ee8bad11ea25d43ff88030dc2293c2b98575095604bc3338af3113e225c02780d7004a03dc4d7863880db093415e850d002a292c8f7820700d9043e17c810e840f0d1451482f9101101b628680151496293452c91ef065a01642d2888d049a0af43c185e5044a09ac5148803109e0da45b48325044650bc932405d80da216a02cc211149a) (ReplayFast.packedGroup 6 0x296402980770a1a0054525809914a6003c005850d002a292c2cd805900a601dc00f8a59014601e47028a4280f301e404d4099949217d408640778a1a003c0058a59002a292c2cd80770dca1ab42a1933103ae1d1c3b996e90bea3e8203bc0990186003c00580590a86143400a8a4b0b3620bca0388ed00a629643ed80ef00ee1bcc0968119021e290c5958f34823300bc588410f91da143452c92c1070a5d0411195eb054e017c3d78b410e8e24fc5d681d68187014c02c800f105e23b4a0380c3099213b4087811912fe049c09781391f1e293c67b8a44825f003c2868059002a292c41780c309da1324087811912fe049c97989d31286501c47680531486291452789f3141e183c8398980824f0164007882f280e23b479181391e4604640078059105e501c09789d3024d04be4a1850d002a292c0298a43148a293c3078713130227ca093c059001e143400a8a4b105e501c47687db23de0cb425d8b7082330164007850d002a292c2cd882f280e23b44ec91ef111a0cb425d92ce821f0164007800b0a1a0054525882f280e23b40298a5900ee046409389e70ece075a061c099021e0164007882f0a1a0054525859b280e23b402980ef00ee1bcc061410f80b2003c005882f0fa2143400a940700a629643a387a1021e075c08c89e6821f043c01e86110cc604f42818baa821f01043068d1681330164007882f0a1a0054525859b280e002c52c803b01321d1ca3f888d13a62eb43ff927d0bbe29242a189bd0f42345a04cc50d00b2003c00a8a4b0b3620bca03805300162964087854315d600ec01f800d0132101c29b89c50bbe09fa087c10f00a6003c02c882f280e143400a800b09c6098401d8a4b11da01dc093812d0992345a093c00f0016014c28680151496166c52c811913b2279c8f781d7048e293c3888127079e14444a28923082e4d343dd84af160d04b6007800b00b2014c2868015149629643e7811913b2279c8f7832d149e232c093c7b714e50466525859b00a62e9a087c50d00b2003c00a8a4b0b3620bca0388ed00a603bc03b86f31b921eba03bc59b0a1a4bcc83889d912fe250c2888a4f00ee0f241e883cf00c601ac9288a1281df3c8c8a240c38dd650443d940878f3628e202cc053001e18ac043830f1496166c029800f0016296452485f52d92253463a8beb120a279c8f780590fbd03062fa8bad11ea30044db8575112e035a029c50d17f2003c005855900a61b9428680b319261f6c0608a2913e6166c99540538fb61434007800b0ab2050c06080151496166c0298a530e5227644a180ef18f2030c52540ef801e002c3ed903a8187166c007800b14b233e458a4053801e002c52c87db0a1a050c2ac80c1002a292c2cd840d00a50306608813e8113073c0e88285050e3ca2029c62b2076294c67289d3175a276c4d68549053a0f3410e94af06e60dc46b8910710da1e5438690e4801f03bc0078a52809f3e0c038400f801e29340618053009e10742d286e6809f003c027808900a6293406185a50a1a1f6c3b1811901362bac00681af202200b41b2877b05f20b5204dcaeb04561814375828703a1022652880ef00a62934a9792e880a7030c027800f0a8e304452680ef0b4a02243f189db13be26b442a80531cfa1acc4f1809b19e21bdc201409b83161932029ca4d0b4a02243f189d91286030c007854700a63044077851300be293c2d287e313b2276c4d6897f0e0e026c31880c105be38ac16c40c18b4a1f8c4ed89ad01361c1c4ef88550a1a1f6c1d087891f29026e38387408113030c0298a4d009e014452585e70bc60cb41a4834701123ecc4ec89db13be250c4d688550e0e169428986c300be34046f982d710da1e5c3c782df0c6209d41cf40898112030c4f982f9119a293a044c33514860cb4061800f0a8e304452680ef0b4a027c0b089e3011225245df894310aa25bc4ec863d0fbe1e2c1cf963506d226fa044c00f0a8e030c608804f013e00745268161068e0d2419a840d00a2292c02985e70bc61694289851100c60efc044890512de18f426490250d66293a044c5a50136276c4ee899712ea18f426a88490112217a04dc5a508be4ba44248d010a6a226c494800508a24702029ca4d009e014452585a500a6026c2068d7902c225c44b78db112862fac4828349068e14447d982108137293402980c30b4a35e40b089711b62250c196851300be1244507807b84122912029c9f30186014c526800f01de013c0288a4b0fb6152c17c807b0182026c7d9870713b626b45228c79021e35c4507410f8e8e06342c540c18b4a1f6c206862f1b1d026e527807b8186003c17c854b00a6013c52680511496107473e8cbd0a0600840169181206206bc16a832d02e62912029ca43149a03bc06182b9009e014452585a500a6363c31a862909aa01ec4ec89db13a6250c4cb88f50a2215cc2ba909d074e035406980890e0e03042c586cb08a2026c49940c18b4a274c47a857501aa15cc4ec89430a220e9c84e80c122ea340433689291ed61142060c5a513a623d42b989d9128614441d3833d013624cc2288ccf2915026e2d28883008d02261d383d51ee62434489892910da00a4228874f041a1c3c1dd407b9486013c02880c080a725c44b7894317d6241428887df17ba13842b983bf0de61114470400f949a030c3b7800f1486))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229a085ca4f002e155c6488a290c4a283c89b87110e2602f452680c98cae522205ec0170aae32440968a28802f291c0078a5701da00645268a53002e02f452780c90faa157c2a58a450ede302452440c9817a293c523800f14ae006452980ed149a207452c801501861d443338a4b200e271c5228c351926279c4f289e913da283c4bf8d8b03de24144d68855053a44d48fe8685186e30f42ba857320061e5438581d909420eac6368f4a817b005c523800f14ae233452280bd103a030e52c8a47001e295c00c8a5301da293400a9007138e366205ec017119a2914523800f14ae006407687d51cfe132c2a58a510b161dbc7d78a48802f291c0078a570032294c0768a4d05be0be417d8a29141e0a7400a8a4b200e02f440e8017149e409c2658a450b1624e44d589b1128622fc4ba90550a220cdc0c2862907960f048318fd103bd005e33c8a47001e295c05e881d05f6006400b8a450d8a032200bca47001e295c00c8a5305f6283c17c8a29033602f440e801501da401c16f8a4d013e103433380c31c5e066c14e83c907a2070c45e88ff03ca005c42c885d107a101403388e911d62cc4a24886518da057c1a1810a83870f441e48c1f109a512458740c38cce066c15781c5231622f460f88e51b561a0a05eca47002a292c00780ed200e295c00c8a5305f6283c14e82f914520b7c526809f14b2271c0e18a45006e293c0cd80bd01860c0c20281d106820d0c0e983d11a0214a444a88bd118624144ba8575030a035a0e9ca47001e295c00c82fb01da0be400a8a59138e070c5228037149e074c3368a0f1452066c0eb868483a70b7c17c8a2914b20bec5078a47001e295c00c80ed002a271c0e18a45006e293c0cd80c3200e292c52981d106820d0c0e982c7080a45d40eb90cd0d0a19ac58741d79496291c00780ed14ae00645298a4d12f62eb461a41d3880a0abc15f91750a2e2f1c96b41d19452283c523800f14ae006401b8a4f0336101452980ed149a095416582af186a066c4f389e512fe4a648958905219a1c2c44740c3948e003c076801514ae238c5d680c2817b28a45218b4f2ad60ea2059c4fb05f228a409682fb141e0be451480b314ae02f4529813b149e0a74525834505be29342ca87e313b2276c45f89ad03a209f4008905f031e07920e8ca0f14a60a7452281f11a66162c3798985210502ce27d87390aae109c52c89c70165073e52985a714a102ce2ab84f90165070e52c87db01da14340e18015200d070e206801914a61f6c0768a4d1b1e25cc4d687511271032617d8a0f0032294c3ed80ed149a135c3e885570a96291c52480151496401c7d88d6b149e1a1c2c540b380321f6c0768a4d0fae109c17c82fb14521cd45248a53141e0a7452c87510ca2291461a826713ce1bcc0598a4f0336032444340b3988a02ca061c01914a6292c7058a4c817b006452b800f148e02f45078557149618843e88e2505be0be44178a59145229344e385951e0e27644e988e7175a23d406181c30336293a0e1c18f085e5ba2061c34518820b2c2ba85730a6203e425580c2817b1aec05e41b98cf229140078a470fb61e0ca69805114963ecc4ec818d98ea062e91e948881c30144525800b149a293c0078a472982294c7d989df10aa27744ba89d311ea276c4cb89ad13b2362c4bf87070aa610344f9816110e6170c33391fd077e051450787310d7e28a41678345033a53d40ca836901c229440c587470eee1dd473980410992133c091843925a60fc435240e181c21d220c5c9f3001629340b08051149616549c5414580a2292c0058a4d001e291ca608a531f66277c42a89db135a27644bf8707081a1f6c09d8d711f0a388c51487470b162dc426a814482ef2fac482934082e70df41bd80410ee21c745a184bd0dda0c6c3f9416f912e03da0adc2a91c8d053638e876b0f01051e3ef87e3269a091c24092928287256c4ec8ef0827f1e1c0228129873204a41d0413da68a1a8c432817723c104e61a49708825f0bcc807412d80b203b2093c7771c9101fe5f8807f0ac9046635783e30a9a13bc8198d22821f526475c81b3219d04364e5897513822eb421a40efa62247a44be40d982be36c2061cce513a623d44018373068a26dc44b857501ee472415880d680ef296402c800f148e162427d9097149601dc521809913ca2fac054cc7b1499026642796e880ef296418180d913ca3c2a02cc05909f20164054854f09f6292c41787d505be030c04c8143001629641a28a4f141e291452486672ece44dc0c8819b0bea378c388807719ca1684680886d00f20dcc4f387ef12fe447415892311079030e02c854f248e02a60058bdb0133016404c80c30d6a02a414740c380b20314529800b14b20d1402c80c501321e64528866f05720b3c37b949f13b2276c4e989df13e6239c4cb8bad10aa51d421184fb1e023c142608a4b089a112c2b68af327ee0abc41f40a3868a27644f38ce50fc201e42d087028133016427d800b00b2031404c409b8bea522204cca5921da290c15c87db14a6283c3a8920b241229443798589045610ac375824116d901e63dd910710d901de170866713b2274c4bf88e71b162eb491882c30fce1eec7aa4059801e291a029c5f50cce2dd463888f5191a5d7cbb793390ae60ff44a0401f85361042007c00f001601dc5ed800f0016) (ReplayFast.packedGroup 6 0xfec5c18d211c26148c223400f801629540ea80511496003c293853f0a7614e44f98f25148a29340098d771386272c5f5889112ea00ac52b85951d321f8c0ab87130e22040458c8885012900ae40f814c801f07540288a4b00162954524800f0aaa153479287c51386239400c94ff103e2224514899b148500664e18beb149a295c74c80178e22199c185400f801e27cc2a880158ede3a44008c00b28ad003e5228a490f06002c52a80511496027c6bb8569139227043158923167231c491d8d130be6199c1fd82731ee9002e01b8a5900a2292c0058a4d0032295c2ca8015002e283c527800f002227cc0a28161148a1a34a444019801e13e401b8a59103a003c00c85530faa005c008881d05fa00ac34581bb04f1006600c8a53006e296440e800b149a01445258015001e005c507801113e6291436289651c8500de00b8a0f002a293c01b8a570032294c0768a4d0ff602145258c3513ce362cbaf89ed10aa27ac4ba89c7001e00444f980770b1e398c119805929723e14788802b06e63c9c1a18a2880ef00dc52b801914a603b452687fb010a292c61a89ed10aa27a44d68751002e283c00889f31ae2429c7c24037801e0214525809b002e283c00a8a4f032200dc3ed94bd0022003c4179249148a18ac1e6866713e6378c27c8a4907f61094646891d1ee900de00a800f149e005c507801113e62934bb3819102c213e4524876f018e199c31b8db112e225bc4b683491b162fac5d6976f25fe131c58340158022005c007801500ee29144f9807b1492295c01b8a53018a29340b08691017900de0088017001e00dc03b8a4500f6292452c8c19017901ee27c800e80ef0074359855309f225da01bc00f0022005c00e800b006e2914359855307c653044794037802a295c0058a4d00a2292c2ca8679001e143400b8a0f002227cc00980370d5a208c7ed8a490ede0fec91e894d12a22414491857321023ffc13283fb247a25345f5866f1bca1b3474c4037802e283c52b800b149a01445258595002227cc1048a52802b003c0088017003a283c4f987db003203b45298a4d006e291400a805114962594a4440378fb603b400c827c802b1f6c0768a450032294c52c800f09f229243b78dec801f01ec523801113e6003c0768a4d14ae00645298015200e005c5078209148a1acc01b84270a8e01da03dca47001e03b452b801914a6005403d80778ede01da03dc07b149e151c3338017141e291c0078a570032294c00889f301da293400a900714960584057802b0c3e296403b881d0bbe179c2f1946d1026358c1b4828927e252e429b890107e2250c6c585110a261a941e480631fa102be00b801113c6199c5078a47001e27cc0768015200e28a47ac819b091901ee523800f14ae0064529801501da401c5268017141e004403d89f280ef292c5268017141e00444f990071af635e4514896f12f200ac4828855148615d4a5c83071f09016652c8017141e00444f98a43169e55747844017815e005c52680ed0016153c92387db29a612d402c8a28802f02cc2c780af0022030c00b85830e6202ec51480c914ae038403b40c99452163c05d8a490032207452c80851496165c3ec4017802227cc061862b02c22914064801914a6135c00b40c9816602bc52b80c78b2a02f2059c0b3018713e405740b3802227cc0b080b314ae18ac057876f149218dc4b8896f18ea2facb6487311e0d02ce00889f3015e13e4524862b0ede006452981610c6e25c44b68c75175a5b242c1881d01b502be00889f3148e00540078a4b14ae03b45269007016629140578a291af61794235876e815f291c00a8a4b001e03b480380af149a00444f9816114ae00646ae881d0c3e2962059ca47002a003c0769007015e295c00c8a53149a00444f980c31bbe20744b88d5d1a6102be0078a570032294c0768a4d002227cc35a86bf148a176c5c64017949a1dbc1348a488023005c0088a28802f02bc05987cb002e020427d89251496293c06480c70d721e7452982d914ae534c0c7800b0b862932064c017010214142c44011815e02cc3e5801700221ad435d899d149e294c522812d149a06e452b881d09f213c452c4011815e02cc3e58017002225a43568a53025a2934064881d14b21d440f889a7175a036a064ca53148a293426b93f3141e295c41a834500a2292c2ca8ce513b6277c4d688551272102c7118499027e1c341b14011941e02cc0578017149e004452b913702761c4c3888a53104620bc35c8a59149a032452240b3802e155c05987d68023006436280af141e293c0cd801914a60a7440e8a59105629349f980170aae004406dcc35017b13ec52540118cce1d444f389e912fe22fc6c589ad0d0a079461e8795077e004474140af802e155c3128c910fa2283c51480db148a1ae48138a53149e073c09d8a571112005c2ab84fb01b629148138a4f192228a43128a0f0fa21ae452980bd14860fac81786f3015d036e05e8a4d002e155c31287d101b6295c27d8a4b0032294c20686c5198e162c0f8818d1355036e20680bd149a005c2ab8c91145218943e8810b0d5a294c06d94412911036e3568a53141e296406d8a4b0b2a339410e89db06d226b46d389388217103405e8a4d002e155c3e88c91145218945078a4f0d8a2c940858a5900a20b246418a4b1486177c0ad8a4907f6)) (q (ReplayFast.packedGroup 6 0xa140288e4910360a1c93b8d0e850f1dac40d871b2b120a169ca8aea828f051c288428180160144525886115b23cb42b9427f8016295213ec71b2c8109e60288a4b116215d2137c6eb01da1ba2135c5110a2601ac8ba42678de62b745138ad12a4630744e4881715ad09967cc8a7c84bb062430141a5834a1aaa12dc8cf227909561d38473125d093626284b90cb9092e49091da84834b04219423b9d321f841a28a3480db01b43ff423785ca4682113c19b23321e9416181051375089631a877f1a523402062cde1018a1ac41968e86843b3ca4736871b029a1ba4076832483c30d141728cff0f8627542d585a9138230543828bad21462c649b3837103c1084638d86eb1bee083e37494192a15083690291568413199c172947b01de067415887fd261a20fc1d28c3a82ff072c0bf80051a21081e43682071c2e3e24680420797764dac75641f586de4a541cb8897163208d4845409b90ca45d443f809a83e30204add41ef98860f4a0f5c7f70646088c73141738ed6207c0b9881483cf09144e188e5138240547b88718827b194c09e41e183c217bc57941e1938627045f58bad10c61ffa0ecc705067a2752079c5d501e5075e57d87eb2941074e17287c1139a21544e188e500460d0c80a806f1a920abc1588ca71ae60f3c1e08103107a0e84454829d034107463a887b9055e0ac426083f90d41073e17287c11392248c4e188e5183e13d41e796bd194e325c033847b12c506e61118e60831b063c0d886831cc2349a0c5c3d123f905164e08bad13922ce40a2415dad6e01bc33f8ece82af144c91f851508fe0f246808843056240520a6d2c107ca23f20a2c7510e4e0fec9684143814e3b0a09dc2e5176504b60cd813482175d642bd40ed8452088c22d804108ae4a9c34e40e18e222c6206dcebb0193199c3f384f6818b207c3968d4d253a1254a4c40c38f2a1e3c122847d163102ee46a829e8167270463889c9135a41449908e5d227d02be55480511591026e28a96b700e1023e3e189c11802141c5834037aad629545238a2913e63f3c5214015952633fc548400f801e00542aa854d0a76004600c89c1002100663b78a4d14a2006452980511492292c528800b14aa023c01b8a56811f294c4f9800b14aa01445258c712476264452887fb05e256740b08c29139627342c785970b2625d442a8e5f0c7637cc414839f07420cb43fb86f306f21d3c13693188033006452b881f005626cc334943f149d00665268a49001629540288a4b11ea1dbc2ca8573089200643df401580a2292c0078a510016295452280150c56154429c89f3149201dc3c1808f013631c491d866f0ebe31c48288b7507f61a9c4d9818125a635dc5ce8f74811f005429c8a490aa229140078a51011e026e4e080958016568a047cb7518d1021648382b5041d01de00a8539001e002cb6740378b2a336200ac00b1fee14fc00a402ba9fe207ca48956a8033270c4828beb0b2a3a64367830a801f002c52a800f0aa2155429f8036801f002c03b8ff700ee003c507853b0ede01445248a4d13e6292c0058a550022270c4e489c11396273460f8beb167231c44ba8855242e23e491d8b8302ba02341fe801905e2058464d8f890b1e00ac52780850fee352c196847514a5021633386f30e3a2dbc5298d15230500ae0158d1e8033293452489c317d6295c00c8e99149e1bcc68f407793e6002c52a82f100ee295ca56882113321c8c345807baad61e8a03bc5391492153452283fb13e6002c52a800f05e201445078a4b2b3a3c0c4e189c9138227340478beb12462ce463888550a465b245c185df00b2293c03b8a2915ee1bcc28d823b0d3101de0058a5505e21534522800f141e01dc52981b500f644e434c83bf0a42105c20c9693014a0cb48fa87e080f71bcc8b389d50106457a03bc76b1d2901663338c3904e64b4a016c59f0285003e0078a4f005a1dac38d86eb1bee291427c8a4900b21dbc67788dd1396004202cc82710261914a85402d801e293c0288a4b00162954529802d00b21bcc3918a570f7e270c4e489c117d621444918b3918e23a6452685510a7227cc524800b14aa48ec522801303aa0fec5c18d211ffe106c04683bf0d2e063c5c98f211fa21e24422405980a2292c0078a4f14a600b4522800b14aa075402c85510a7227cc7928a490f86272449186c907f61a4c1df8ffe80b30144525800f149e294c0168a45001629540ea8a4d09ae005429f89f31e4a1f144e4892304dd00de3b78b051a2500b60058a5503aa15541f1854d0a7627cc7928a4d14921dbc3e389c3139227044e58beb10a231c44ba923b242e23e40ae808d00561a640c78b8307fa3f440ef81e105260a640528f270c7500ae37987231d32295a007c1d500a2292c0058a55001e294c0158ae50f82270c4e489c11396273460f88e5135a31c44ba8855006e15542a6853b13e60c045268a490ede3e140b094b924760574614832d0c760cc42c7898d14861fdc01686f3086635c4514827509ea3c9a01bc00b14aa003c52981d500562b943e089c118e201445258a45006e1bcca56818b149900de0058a5503aa2b943e089c9135a270c60f829d1a6636845268a2910421a2a015c00f14a6002c52a80511496295c70487070f7e16544e189c9138229344918c710aa2153429c89f3148a292400983f31672) (ReplayFast.packedGroup 6 0x22c467e834706921efc4e18beb11821f7c48287110cce34047c988951f0e035e2b985770262503a000c4fd000100ce00586e908c21114006805115b20a041548f2d11be09bc5a289dd23710006005828504fa05cc04a80570ed61e0c01980d714aa014452586cb0f7e270c4e58c1f120a0af44ba8303272a010c0008115157a2b1c55181f929fa18dc33385730aea1a140af8254822b270c5f5823b0fc63394ac38a31146a2c3408a40018f7e270463889c91672270c0288a4b0d962ed40cc8b83000204ca06bc03300a2292c02b809502e60a14286827d0ed61fec3c1814102ee1efc4e189c913822fac59c8c7114ae035c5da81991706000206bcce501ad05de0058abb15b22184aeb8a071e5a0baa0a0c27f006601445258057012a05cc142827d0ed61e0c3df89c31392270459c8c7102ee2ed45c181990002050455e400180a2292c5f587fb0d9616842cf89d1000244643338d35272a21946808043108626840764199947e165451a417780660144525809502e60a1413e876b02ee1af400d855522b21ba41ef846709663d420bbc19919fe28c451a923d145900ce02b809502e60a1413e876b0f0600cc33e817683333b9c10e417780a2292c3b5809502e6015c13e82850f0609fc15c850d0ff6035c2688a5681af035c55e81f92ab5035e3658177156a2a644ff86670f7e0bc467e89c31392270467d8db506920d1c4828b3918e2298c3888d01171648ec9ca88951252268402180d701da11442bb417782ee2a6c1d689fb0f7e0bc40b08c2919fa27244e5973b0bce178c1a48347167222444ba88651a0218f443f886d25fa01d4209827282ef17846148a010cce012e3df82c913860c2c60d403380160144525850d00662aec56c8ac5154221845118f2d0cce0664025817712990666164828701b2340444a819907fa23e44a68c7517d624144b888c10aea3b6406b419990ca24449298843038a06641e98289173e4b845c140d986920362164c7111836415c4b790848513494c43292fd122218d41e987b512e10a1e8b58aef20e5012e296804d20c2234c46f85748067014452587fb0d961efc4e189c91382307c5f58851167231c40258bb5170604cc2ca85a10b3e274450d866705de41cc7c9833910ca26940768033056a010c9ca8a6281db0ff407688448067210c92b907900661da2099c7bf138231c45c189cd10aa272459c88511386307c55e8ac7144a165c2c988f9242e199c17783fd1f26013492b925102664c447ef404b8f7e270c60f89cb12ea270463889c916722144482805114960a1c55e8ac7154607e451286370cce23e45c592171db218d4177815f0ae615d41fe804b08e2495a143c00b00a2292c67e832d050e0a249ca95bd2d650a263df89c317d6442c14482c8850f4e44ba086ea850b0a1c3b5827d050902a65e8805114962fac0548a28850f02541438a4d02e609fc0288a4b0f7e270c5f58b7117450b266148f25141233ec4fa42bd91ca22cc000cbeb00a2292cb008ba314c6000451a42a98016014456c8a6b1e5a0a046cb88c084fb002c13e86f302e6025452a80511496295c149cca3234a3a64531428782e6295a13ec27f012a3b4c38f86f302e6015c0288a4b14ae1efc4e18c1f17d61f7c11d88b113a2020c3338d390d05087655e8aa3160a23e210cce49101e3a920b9c71d1a9a207c9ab821902e61dac08f835f049e516a10cc71d103e1dac3f9929b22aa122c37441418282293a0b8d2fd0c69050633387bf13862fac52b8a491d320456388830a81db09cc3b440958ed602544138814812b002c52a9049168a290c3c1876b00ae209c1b49049168a17a404a821900a2292c0b8858f043a03b42a68a470b36295a076c00b014a13bc41386650cb6448c0a094e52136045430494ef06021bcc52787c1138603b460f8e2b05b9087627788270ab6199432d816b21363b4ca77417189de295c5b88bef0f5a0294090c6bd0036156c96a40958432014452581210016025404f8a4f14aa2dc45218a451492199c3e28c1307f62bb44e68e911e06395409582b510aa17cc8ff8e328243002c0288a4b012a027cadc8a5714aa2b943df89c310b6042e33e8a46812b0254052c00b298e295204ac00b1492293c52a8b71148627cc52280950cce304c1fd89c913823a445768f030256029472a89231672183c2f982b500b20fcc7e840ed938655ac79d8a4e80af015c413876b0e3609f4a8584e70dd2014427693ac80af0a4c02b809f02e609f43b5871b272a09fc14386e9088a0144525878301da0c6c573858911621f0c4e189050ae607e42078f3c81db002c149805704fa1dac38d93950dd203b4143810b06321a6435786b1004257bc19282cd06a60b4c8c0821d0ac1042e3b5871b0dd2014493b84bd29b9015e3b5871b05264e542c4876b0e361ba4149817304fa4e54076822900a2175c154881b06fa0c6c020817108c2115c02b812102150aa6149817300a222c413f876b0e361ba42228a4b0bbe15cc64f895a853f2914526923d14910a4e3b5871b0dd209f402882930d5e1a54320831885271dac38d86e9050e506413f844504fa542c40f829300a2292c3df89c313822414638857300a2292c5da965b0b2a33bc53b429380a2292c0fc87bf13862fac2688289a21623047a042878ed60a1c01f803b13890a1e3b5871b0dd2))) (q (q (ReplayFast.packedGroup 6 0xcb413f83f301d2102c6a3840281d30fcc13f801106aa4554217846f065a1f0c4e6885513822eb44e188f1169e2934074811b9a8e282a074d6e9100217c49ef83990736057c0fa403da2aa174c1ae83df0a9a13a42c480bd224600343f5849b061e12f401e816d050d00460748011010216fc08d82db031e155413f83f30fee149437983bf0633262c527401181d200420d3c0dd124238da008c1a70236103ca7f85bf002203a404083d70fee0c6439f401189f200421eecac3143a0f746b84011881e4c3c008811a881f03a4207441d86d24b345a74411883a5c3455b43a3882217d41b483a283af2a640eb8b00885f10bc5a7827f280610c6218959c88672d3cb18443193822eb4ae68a58885f09fc95080bd291256744e08bad0826296211ac235033d10aeb7b85c088471f1c4e08bad0845046e074811a884b0df4078442388222962205c40b157d075e2f085e51549046e212930f1952108c75c87f70de61a2c13f83f325521f1c4e189c91382307c59c8c710b1252240eb8189031e046c4be8426823729dc08d8ab4884f29e491e8a9a884b108c75c87f70d161c740b883b7034f069c2c44423881e4c3c654827f07e61f1c4e08c71291229342f096c8883b1794b3b441b8f8e27045d6841988262922207c40f09f209fc1f99403083229621dbc0810aa20edc29244198f8e27045d68a49017a104e2fa8f0488232f7c90c8a98881f16fc3fb87f502e23074379827f18c65282205ca4d169e300a203d27915910f5e04083d6876f0edc94041a7931a020c16d82d7034e0662201c9ff24e2282a1ebc3df07ad0fce052867d06550aee4bf8c15113e0aec34143ed826e4d3a1f5c5e51841038e35880e286170b9c37742eb81ca0bac78b830a85d70bac374422984521ddc37543e9a58a0b8a1e5c7590c150eee88c8ec109ed0ee62c88ca4876b163c289435f93b2279c1af43a98bda54121d1d3470ae90e7637082a0872f110426192d4872b03c402a438b85f623da1b6c2d705b606d40cc4365a92e1fcc183949884db09b4b3143638b1e14421afd7731fc10d4e13c833184f60caa0fbc1f72b790976194830504b90c5657989090cd22d4c68883ab1a810c4e54f8a9d0dee2a8a186ca9d0dea2a6a141ce9f151d08d645488ad10da0a0c29692830db508962c98330842721bc48287b90dba0c342bb41ef8eaa1d4c022886d121e07bc8fe870b0f0a0892032c7c1139625d44e48b39299a164464b83c9030a10040a9891b122a019443b89bb1c25054e2008917123620fc0e4887682570db4069831506260e641cd823504260ad40a9812b199a15e21a8c66f23fe543a08cc66f0eba2e8204ec119013a371a042c9c3010a27021a5c34716310cf634986990d6e255a19cd2f50f7d0cc62cb8df286572b9413f43278f7e270c5df91b085fb1e3c23e879482d705ac17e865c85b317ac16c423d804608f218dd403205509f613e8cf081b316ac06c40b5816a52b218cc02f18f9077637b81dc862f15ac2ec40098ad60022078c56b01e10c462b58466861f15ac236430babca292a184c5c7149503960728a4a81d703ac52543078b8a292a180c60714950bf62de8a4a85f716ec52542f98b72292a17bc46314950bb622a8a4a85d7119452542e788ba292a171d2ad14950b862808a4a806b166c01a42d98ea2259a05ac0b5261d0b4e3a5913285a3166c65b42cf85c6108a166c2e509e90b262e785dc857b249c09842a988f2136a144c2f3197502762aa809c850f15342e442858aa2395a140c2450c9509f6a628146802b1634525400b8016005201bc00b006d09e600595b884df002c44042558016218206fc00b01bd08fe005862c8477002c11f421d80161ef20fdc00b2c9907e60058da2838b002c67a419980160c020bbc00b144505ce0058aba82e3002c41b414780162b320a0c00b15a504ce00588328263002c56c4115801620e206bc00b14fd02560058aa080af002c2b3405180162a42025c00b1479011e00586c88067002c562400180161b2c3c1805114961dac02b809502e609f41428001116200cc0238abb15b22b145508861152204c46c280d905920efc08a8510808f01444588a4b0f06295c0238f3d15122a14754804b1515011e0238ab515321efc3338cfd192e3e4c4e189c913820cd41a4834707920f444828b3918e234045c588951252114406b4047808e3df42f1926b0f7e33f464b89c313960d241a383d1081e25d497e8ddc808f33fc614885b12de270c31b86350f860e543f189d913a6011c4a188f510f614442b9892918860e9c7e54131801601444588a4b0f062aec56c8ac51542218454882c901b2361453f86bd022a14441e4813112e225bc63a8beb120a2e0c8b58f4b050104c600586351af21324503885b0036253421e83f111f1045649f8bbf128631c44b789d9170618d48b592fc8067002c02888b114961b2c08a8abb15b22b14550886100662a4451182c90cce03646c285cd050e340443281fb112a24a443f8a43272a010c098893f177e2dd4638896f171605c2098c00b1522218455d86270a2201c41e48d79215a00d208ac05114961efc4e189c91382272c60f8bbf120a214459c8c7112ea045455e8ac7154607e45498279144a061447c8b8313723f3483082ef07fa495a08ac7bf13862fac5df88b10d9604540a38a8a822b) (ReplayFast.packedGroup 6 0x18fc0e29575010e063c8f9805f076a0062043c6831ac2099202bc27f0f7e270c60f808705ca015c4e08bad11ca2efc05f80a1007e024c3dc9029137217d460089b7046e405458c40938f7e27045d689c9135a270c4378c1f01263e4c1328d610582161a050c7bf1386307c04382e5014219a453d8acb151a074c0e740bf84fe1efc4e18c1f010e0b9402b89c1175a27244d68ac114f22a6c5618a8b04c642ac2638c01016f13040e98485160d02863df89c1175a27244d689c310de239460f809304ca0a0c6b083cf048a07ec241815d12c5024e341819d032a024c01e8a7b19ee2a3201ecd6721a61d2c99081370079024e5a38a8e80af02442e0403f951a2a3c5e48a8480570884a17913a8033293c5be800f0f7e27045d68a4f06aa1fdc37989c3183e1a043418091031e106416a91f300320c3c28c83550fee003c01580b70cba124c279873f007e0b8c10f8384805708841714019817e015a008d0790419003e13f8011014228a43fd802b04f2024c007801907c603cc0d487232132347c19e818f0dd61f043a38921138627244e6812311ca26b442888551a0e298c5348a11053a35c470181df099e071c1bc87328353024c008802b04f20284514800f003203cc81983e30f86270c4e688e510aa290c156832f058a017c2b2855521fe09f2079ce391bc21cb4731825911a101fe0008a52803313e41f9400f802202845148279012603cc1f180190e46003c28f4019812603cc1f180a1002228a40158279003213e4659851f0352270200cc093014203cc008802b04f213e43e189c100320f8c2aa807e8353155400c40f38126107c00880a1145232a41ef80f30e4606a44068589291208ac37786471966178422280cd2126270a0d4c723272a1622079c3df0142524c0088279012607ac2c4851d01e606a43fb804729320f9434941eba9260c0c51481ef0f8652244e08c7103d507be3798a7d14f632cc1bf866f0afa270c4e484d510de26b459c848503762c5a0f5d23d195106ee3798bf10dae03d4a1540a183760f5c0498287002200ac05e80a114de570c7eb86b10f7e270c4728d07031e433c4da8ad08143004413c8b95002200ac04980a10bca4f62050c2791892298c19780a10f821ac44e189c111ca2eb41618411031e433a0ddca590022024c13c8287017a0f7c3e089c1175a1cb42f288030ffe07bc1b4874703d6213c145949906b206ea0f7c3df017a07067468a5083773c7476b86b10cb105ce157921a8127024c13f415986d643aa049ca4f01260044ab582791e85024e13f8a4f037600aca44801104f21f0c4e08c711952024c47c8a4c812700442c4802b037605cca448279292628a46548a530f86273442a89cb12ea270463889c9167226b44e188e5183e103407981750a1a0b3452685e1242e199c5c1815907fa400c0e086f301261fdc58d832d191d05ce27c817281271bcc04941598f862704638852b07fa273442a89cb12ea270c60f81ef07da056462f4255868626ea0b9c1bb292600445148ca900560fcc06b803302e602540a0825509ae48f41fd86671bf209a44a68de50b26307c3aa875328922c6a1f9c01104f20fcc74887c087e700ac3b741bb94b20fcc008802b017a13e40dd909704f246521f9ca590056425c181801104fe02f42c4817504f252243e189c3138224145d68c7118021b8440187ff10623adc2968af3059220fc02690ca83d7200c1b481ea87bf00ac52642eb9a6a0832164c00307563da2137c27104dd0a7e2f28a4c8377012c04a803314860ab41b7881081d70bac075947e82d31f0c4e08bad2cee17d452f8fa11be904760728bf081d32ecc07440b59462290451c8bc9147500ae13f829f09f202d43ee80110b9638e401582790ac502d614f88210b96497c71e930f195204742a68589016a149400683e307be454c0dd80310e7e0c4408b865f0c2a24846f3411d84fe172c14f925f00224c3c13c811d0e462c8c03d411d853e20842e5925f07e615440b48bf10e6e04720b4c5890aa220842e5925f1c7a32a4008873f165235d424982c90cb605a4309909b00122d145a643f3853e172c92f930f10420fcc5f88737022e003c4c943f3853e20842e5925f1c7a1cfc6ba8493001e448a1ebc01114510ede13c962e86bb1d1c5e7970e861f177c782429f853e4a8427c827f169e004413c87c313822eb452c8b1f01790a7e13f828789f2004405e8a5904f21f0c4e08bad049b29242fa96d8807b09b45ae401184fe0fcc00891550ba616fc01e83d7049a4aa403b83b71ea509360088355169e09fc954824d07e6108c05e424d802245542e9827f007a0f5c04085bf06aa0cb41f98551017a0edc29294891a560efc8348b4f050e1ba43a3966114b20934b87815112050a1e2e085f50855089656b836f14d1037e0e2836f01bd07d6a738ad682371f1c4e08c7104362a0c55283f70be614aa074cad724322a7a01ec011065a09fc1f980e9195253fc01e84f9149a27cc529959d02c227044e589cd18e225d442a83a10ede2924614923b1cbe089203bc7c7138231c414f8ca8807b03a4a7f801122aa174c1ae88211ea61a2c249803d00ee448a074c0e900220d545a7832d04fe02f40fa811b157d07d65a7959d13822eb45ef8a4c81d3004407487dd06aa09fc1f98b4f02db294c5d98a5881d310bc0088355169e)) (q (ReplayFast.packedGroup 6 0xac04a8125016a2b4456b86f5159104961868a9e816b00ac3ed800f0c56006404a827f1c0e0b94141840d0f86270c4e489c1177e23944d68b39175a02d4092870902ba3e3cb2a976f24c6060a092c27f0f8627045d689c9135a270c4728bbf1582098c37d86f924c630042608b0715e621b48d6901500de22ac49b82cb055e136470181a0816b09fc3e189c3177e27045d688e515962b0c38086ff1a6a1d0c0ae8d0112c617d41ce4095860610347c780b5028e29640a080510b1600cc04a804b05a608e40bf89e713ca27a44bf8125135a349449d831c82ff051c0a0858b047249f493184c115e600e44388909116e04944c4823f25a605fc88e8994824b307c4838efb079205ca05aca59024a2a7454f8a9b016a28c2092d6551f1e06a43df89c31392270447289ad16722eb43c78125158228dc6c9926321a62ea435182e5041a0e2490041a9acaa3e3c5658ac3147631dc17282bb15da25f4610899513ce0abc0ce85ff263209b47f04125824a02fc3df89c3139227045df886f135a2eb43c7878d24c60a5414d91b102ae28e417281a882af4dfc93d817b007902fe05f8a8c824b06fc82782e50f7e270c60f88e5059a27045d68bbf0eb21d5c69a84c7079621c4436815700de019c1e3402b84fe3e3c15c800f005623dc1c5858f1cc208cc0928ad1152a2b5c5648aa510761efc64b86f5255e4dfc5d4927b139227040bd83ff1c2631c411a4125acaa292470687be80570d5400787db1aea04945688ad71592099c9bf818f23e60b5417a802a824b0064007840d14a62924b2a8d750de618ac092836906e60dc49668251006211bc3df89c9135a1e343c7838d035302cc46b4125acaa18ac52387bf138627244e08bbf135a2eb43c6878f24c646d48d8829511ad047649b811c81870d5447b81b91031006600c827e80af199c2b8401994b206a45a7801903761c8c0d48a53007e1d441b883730c56003c5238a450f7e270c4e08bbf175a1ffc2fc886715e621b445280c300ae23da061c7bf139a21544e489ad024a09e451481d31a0237cc06183410742559c6a441bb8352294cb5381bb01421efc4e189c913822efc4d68b39175a149c1b883730c56293c52283cf03a21ffc30086670f9106ee1b883730f7e272459c8751037629144e089c3177e27244d681ce83a326e43ff96b70bf222ea0e7ca4f14920f3c96e96b710da07164dd86c08377003c5388a8b1be22a120d4d6a71865060e3608df30e1605168688794824718ac8e9411d937603ce26c8df30f2d037e06f82e7293200c417180e520b5037e5af82e2807f1c8c04983e905ce526200cc019007e051c56880b7acca3f8a01fc03f14b1024e17d87f6807f024c00c803f04fe02dc6188332816f003c05b40d78232180205bc74b016e1efc4e08bad0ffe13043df89c1175a434c09b89c91672149c315866f0f9203cc30040b7986259e2049c019007e024c06b80950e96290c6fa958f13cd024e00c803f0f7e27045d680df21a500fe1128ad71fc6050200cc27f003218ac007803f01262b4453d8a8d0f7e270c4e489c1139a2efc4d68bad10aa02dc56082e1024a1eec260811d14720b940e9821b10ce21c46f98b07114a0d041d081632d7a2cf41e08172823b0b843dd805711ee1bcc5f89655180a03d43c785f91be502de0078093151a00fc53d87bf13822eb44e188e5183e2b4431587db016e28e417281d3059a073c09287bb04362c642608af2816f003c0498a8d14f61efc4e18c1f24d6161c2c7805f11ee47cc379818f2069024e01f8019001e024c05b8a41152a2a0c0e987bf138627244d68b3905c2049441d848510ca36b44da83f502e502de01f80930032003c52380b71489046e26c8e02816f02dc17040f38f7e270c5df89c1175a359c2fc90d3026e1d2c4e489ad21562ce424284c105423404ac18dad136a16740c092d306c2380a05bc7bf13822eb46b385f90e9627244d690ab016e28a205fce9f151628bc05ac66905ca1f046ab89c3139227040ce819510de26b45d6803c812700fc181800f012602d405f8a9515061efc09289c313922efc43789ad1672015c47b883b090a19bc0dd9582817f02843a587bf138627045df886f175a015c86988f706d21bcc98d92cc816b00fc0508a450f7e270c60f8fb48143003c523409385c2006201fc01915ae0b8401f8ad7147629f417287c313822eb43dd89c91672270c56594e7136a3504999818105620fe201fc00f151e2b2c01f87bf138627045df886f175a015c47b86f32caa57340c19318807f29f456183cf0b0e186ca95401984fe07140078093003232543df89c9138226b459c8bad007e0bec31f960b2caa0b94b2b80a114e62a74855866f0f9202da050c7bf13922ce431f89c1175a595493189c91672595c4d689c311ca5734260872706d202843fb949908de02d453d81d303a203cc0a240b58e4e498c260887115e6121458c9015108a05ca01fc7bf13822eb44e489ad016a00fc17280bf0236104c5398a9d024a02da079cfbd160d02fe5d68413153d02de6b390d3026e1d2c05b40a197e21fac0728324812700640498a59012a035c0a3894707f6021c87c8e2c8127071400c87bf13822eb41aa95cd06d20c9420c8087823a0e2a02bce61076a06dc30b4019860618ac00787db04fe1efc4e189c9183e2efc59c80571f1e) (ReplayFast.packedGroup 6 0x2d3c52c832b2c5d00fe00c8027000a2d3c13d8430800b016c0138019000a1c8c06180f31dee092c05b803f137e52641ac83e103da002432340058032016c2a08027000a09e4067832a800b29640028019081a18ac52996550f8227244e089ad16722eb47828a51141e0c8497590d31c060a74256837305fa235a002ca5914a6075404387c11392270459c8bad1e0a29441908b1721a612b4260837325a6001405a410f8fee06cc34a40878032016c2938027081a0d540438a592caa294c3e08bb31386272410d8a5116d20dcc1b8886f167219bc6d6820b10e21b7c1d595e8819f0d5400786b704f606d41b6942f17f60ca4182954b181e23ec42580410406052429b84211a6e44ec34d40b78e461adc737810e812746c4868405b804e006402d82790662029202dc27f14b22f3c0678381169e009c05b80192e1e3c2c3a385df01d21c8c37586e901260b9c17b824f22aa00c4171833d022e0444b438189029e433c02d8429085a05aa067c0cf14b103ce3918e370dd6398419e81bd1d71033e05b8027007e294c6038a48816f10cc52c8027016e106c04340b7acaa294c3e089c913822ce45d68a4924c63c1442285fd016b1f044e08bad09822944514887102e643fa043c2fb06aa021c1c58325060a44ec39b8c0f2a960034234801480571eec88384c125a5009e13f802705de00ac05a8a4f05be294c00c8527081a18ac0078a5904f20cac52380b715f60b843a8866701e65c3c52189e713ca27a44f6897f1b16227c48289ad10aa30f461b82b50c6608f40bf80cf0bf6034c2ba417f8bf2129c2b940cf856a0acc9698153052a0eac0a280cf0aed03ce1aa88f701e60b5206fc8d9192d009e52c80b505c20064529840d0c56293c00787c113822eb44e18c1f0982086c3dd886d126e21c445a89c9167226b43a88a470cce30dc01380df120d05de0b1936c828f0e7c9b4839a8237128425190ee804f21b40c08027023903ce0d88e60816b296405a827e816f029475e832a816b02dc015801902ee051c36580b501e64edc52f40f3881a003c618862b2cf2131c93e84c10e4e1efc579803910da270c4e4866702fe22ac45b8937183e26b459c86a3120e03cc06fc0df004a046a0bbd4af016e00aca5d87bf13822eb40078eab0f7e270c4e086cb098e5b642fa85fd0ea229a430787670cce2bcc4838909056a455c41f83c910f205dc93c40f390da24dc4dd80f307a20c9c34486810cda05020a2c2fd02890606579886d163226ec0c5417f95e624244388667183e34d4483820d02e60f2443c868102ef11dc22940b7816e09fa068c371052a323c8d982fd069d02de01586cb0fb6294cb5380d1016e05dc54d8a3705ca05e63e189c9167221144e08bad24c626b44e188e5177e30042608af310e205cc7c990150ce61b0441f840520aa120c0f34177816e0344b538a530f7e270c4e489c1135a2ce45d6817714620b9460f8801098234d41b983ad172e1f9c969819b03862e7a0bbc019081a18ac5d69263177e3004260803910da22dc49b81c5004a5adc26c878d1c0619ec4838c3701bf06040e540b7ad4e00ac61887e9016d0346b538a53001e2a2c54280d1145e0b943e089c31392270459c8bad24c63aa406f86a082771f044e188e5183e21b411392d32706095490040df89820baa068c00f150a2a2cb53802b06aa02dc93e85f50cce279c610897f05be0bbc16a818d142902de1aa82fb071602dc4c686e301ca0ca205bc38b0e56037a015c00f003200ac13f8a59016e0344561966d027628da068ca472caa05dc51c80d114cd05de0bc840d0dea05da0bcca3b14d25954068c2e5290902de527840d0c56291c52980b705721d2c37a815d13ce27944f4897f182a21bc4d68d251aa24cfc1488b5d0f1a121424f817901a105763a5970e828f4edc53241418c3a388c14d819e816b4edc534403387922bd2015ca5900321034315800f016a3e3cb2a802b04fe0a0c70382e5006629443e089c313822eb44e48b39135a20040ae84c106e6075435187e710e24b4c4da800502e500ce13f87c113822eb44e48b39138659547c78ac3028e07d44008d35266607543f3837325a500ae0078019005602d4181840d028209fc01981d52caa3e3c29380bf02fe2b0451c82e51966355c5cb89c31392065460f89ad1672384c3408c3d05460f2420081cb1172246a0bfd6551f1e05dc51b82e5196644fc6108bb313862724462910d10de26b459c88c90dae121489e86a282ef18ac0bb8d0913cd05deb2a880109820dcc13c913f251e308c1e888d682830c0cb2a8f8f02822b2c5618a3b05ca30843e089c31382307c4378d35175a49e43bc86d70daa4ccc498415d8e961bd437c90d30982438c1b987951846235a0a3c8e5183e2b2c5618a210e0219a40cd8d35080a1a148ba806f1d9d00ce10e815d028e00cc169817682bb3ccc79880bf138627244e08c1f11ca26b45d6815d158228e450f94a7059a46640cd90cd07921ee43368b0f058d0576437874b23221e3c14d90e31a6a00f205acdd5003200acb2a8a5304fe3e3c293840d0c56003c05a8a8d15821efc4e189c9183e26b459c86810f1a30f415183d111b2136448c893a816b293c1aa809521a6279c4bf8c150d061f040c79534812b0d541b492cd04164c644ca897f182a2dbc3e0818f15c500ae00c862b001e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c4e089cd0c1e21541d08a5314a20a7414d96b926fd00667a9882119520d543fa8e6104a236dc966832906fa00241ca400584fe296400c8037000a003c13c87c313822eb45238a4d1a9e01b200cc27f14b2006401b80050d1e02da00cc02b003200f4632832b006e001400787c313822eb4523806d149900f613f8a59006e00140078a47149e4a8c5264037801e00ac00c871d006e02d401e800514862e643588e5305c500f638e822d0ba21abc77982e72bb25d0c5fb803c806f00dc13f40b58056006438e80b5003200ac38e80eb2932416c17140b585ce0fa201ec309006100de52c80190d96001405a803d169e09e452687c313822eb44e188f111ca5c3c9b38bb70ece2bcc52188c9006e28a201ec0190056003c00280b504f21f0c4e08bad13862efc5269367148e02fc1b88a2926fa21c452783370cce34d41e28907033a00f40b940bf8e3a20043a3939505c502d60158019016a1efc4e08bad1e16001452685eb05c2292205ac71d01d60d5447b832906120c1cbac4019803209fa043c9050ae6021c2268173113101b62c885e517be01b43dd8897010e25bc4e1838f0c6d021e5df8086803302d4002801914b22d3c05bd2711499006652c80b5003202dc4e08bad000a070452640b780561cb43e1959d05be09e41958ddb18b6125407140b594b2001400c82e10ede5ba44f38c75182a1f0cace83531a25006600c827e812b307c3bc8bbf0cd234d448382b122ea1454160952a8033006452c4087920a144c07b857480b7272c4ba89c3177e16447f2976c807b0f249864019adda001414f805b0be217bc007803d04f2006452787c3139a21544e08bad13922ce44e1808701e628a2043c7c3139a21544e180c32809006613c8a8d15164ddc00c8a2f172e0c0c3e089c3139230cc60f886f16720dc43bc803904b60c5201ec05b0be217bcb1b8c3314a20dc420e8a4f0f7e082c4e189c910de2ce418a402b84fe00140b8803d005602543a3822d04f21f044e08bad14b229341f58086812b1c8c3f88b8f023e1bac374824f070500ae01e86cb000a296400787db012a09e401580df021e291c05a8a3718421f042f885ef13862efc19b89cd10aa27045d689c9135a200499980b70b4613548d540b7960e37ccb6d8341111502d63ed800f000a296401e86cb012a09e401580df021e291c3e089cb12ea27045d689c9135a305480180b50a4e033c3e089c313822eb405b85f10bde1f044e489ad200627045d68df51386307c4e68855139625d459c8b0d172e30f411e80d103022bcc43b80bf1236135c46c96b6821f00ac3e089c3139a21544e08bad13922ce45478ac314763084079c667175223945df8c1f1a6a2004999910f04120cdc7a3911a81bf29643a88095000a2964825800f1d561f6c01e86cb04f200ac3e089c3139a21544e08bad02e22b0c95180c31e1229a415b8309060e526476840c38ece1d942f887fd1a6a1eac07783c480571f044e18c1f13822eb44e48b3915122ae41d78ab5146a130469a8667172e2ecc3f387ff02f251241b98601030200ac037884c812b00f4002817114b2003c04a805b01863aac6ce40c3a536163c3df89c113962eb44ba901f0185033e40382491f9a0dcc1b884cf117502d601e800502e229643df8d9d182a025413c80cf0f7e27244d69003139625d405a88071f9a0dcc1b888ba816b1efc05a89c2819f17bc267824881871efc4e18905253602542c793671a9e17941dc857502de26da05fcb1b1fe618f205ac0b71691025694d8309060e511a01ec27f0f7e27045d6803d000a2964b2a817100b62c74043c0872e1d016e0028a4c807b1efc4e08bad14b259546fa8a53007a0574533403d800a2964b2a8a5300b6149c01e89c1175a37d404a8a5113822eb44e48b39135a20042429367098246a457988771fe6246c8d584d701be36b204aca592caa003c5468a8b1d3e585404a80b4807b59544e08bad1bea272459c89ad138621bc60f8ab7156a211cb6084850079016e0028a5914a6272c4ba89c1175a27244d68c152caa016c05f80cf100234fc0618125071a1e3a067ca9d158217ac7e682d8818759544e08bad1bea272459c89ad138621bc60f8f8f1842121469f9547024a1a8c01ed383007902fe4e08bad1bea27244d689c310de2adc55a8847090a055a05bcc1f11ca0b345df84c126ce46a469a8337078902d605f8a8e812f0d543f94087a92e0d941848bf080b7001452c800f151a2a2454793c3150900fe1f6837904ea09ba01bc2ad065e43f468340278b3a416200cca2f26ee224cb3c400584fe0014013801905c2016ca01871d105a4a845c787f1006e396c01f8e6080b70014a0192a12ad6016c7b88a4e80b709e45ca4037905a4d5c33b8200803329640028019169e00dc5fe8a50807f096461786ef0ff20c42013c005004e500c13c87c1003229640028b4f13822eb458f882d05f64d5a013c005006e009c52c4037a80609e2013c00525422d3c00787c31386270447288f1175a5854401970f27be500c0b49405065e0c7a00cd2a1000b09fc0028b4f010e0064a9c8a5904f22eca00cc087000a0064013805b007e1c8c2a0800f0d6e394c08790cf0d0e1a4c72d87ed08b20f645d88117006e006c04b40878032009c002803f169e174435b832b02d900fe0028b4f010e00fc1db8a58810f) (ReplayFast.packedGroup 6 0xb2c1d082b102c621f403940498f8227045d687bb139a21544e1890511ca307c043809706864a446c082c30d0a012407c80ff055e15dc1cd8575074e0dc42fc8af4812f1eec7ef8d010ec25d3c1504087810e025608381090595021e4b085b4810b04243418d2923a101ee57983cb184643ca020c04104fd01be2d6816480db0d342d7806f239101a66a08d2f1fc209c48ab40658f7e272449189c31f2634d4158806480cf252c17040658052340449e883d09ba0f0c1fa841680830104523405b869a41f45f740598f7e272459c89c1175a4dec3f389c317d6446463888e51f2634d441882b122ae13dc29780591c66066c1748068809f039476980ea8083293c51480410087001452b40418f7e270c69a86670f7e270c5f591190f9a3e4c15891751dbe4c32013c0270f7d00f683d903c806f1f0c4e08c71175a20c4047402b8f86009e42d89c28033109c55a400f94ca297467b8a5a800f09c4097400584fe001c01380051bc238e408f858f065a1cb4000801914520b94654800f007a18ac18b87c308de396c4e189c113960c0c0158bbf11ca31c44ba8a47066e06148168037136a0b0c0628a9d143e23e41fe9062806f29443b78086800f001400c8a29006e0b9401e80271952028433c87c313862efc2c88511299a019c4e58975030a0cdc4e489ad14a618a40038906806f00640028a2905ca00f43e189cd10aa272c4ba89c91672270c5df8ca90ff61ee415682af01420cdca6682bf030a16445298629191e00da01eca4d01420014013882121be0cb464a80192ad628a417287c313862efc47289070586063c3378a510e46426492f83bf06c500de1e283792859009e013827e800f19c4339883f000e0114489902303c60f52013c019006e00140078027000209e45148ca9149e291c3e189c311ca307c69a8a4d14a616441668642804f001465480191452028413c87c313862efc01387c31386293c04a8a50806f09fc00c800514520b9401b807b1042266201bcf8f0032001451482e51952003c01b92a1204100de7c782e50f8a270c4e08c1f177e291c01389b3149e0ac46ea82aa8057207c0ad401984fe001400c8ca9014200ac01e85910772013c64b402b800a32a4050801900561c8c87380370f7e270c4828a4d0b22325c1df88e1088a4e7c5244037800a32a4050801900561c8c87382b906060d5447b8229034e037457383ef0b1e248402087c3035e35cc374846108ae270c021805f088a00c4482836d01ea027c038887b112a4702015c7bf006e0284015801913862efc2888513009f0efc02f8aeb266a447ca594037809e00f40028ca9014200ac00c90e70cf21efc4e189c113962efc63889750a220efc01b87830e5a038c1958a490bc223e46b48be52506046c154403793862efc28889cb12ea270463889c9135a29445298a430ede292433789b5006e3f3494183a91959013e01e80a1005600640028ca906aa2b9ca6687c300be270c8f9890504ba03343be403d800a00648738a4c8057001400c90e700c90066527805b003200ac15c800f007a291c0028001195249ac52687bf138627244e089cb177e2ce463889750a22144c0c283c914a6290c314860f009e149c3338907056a20fc0a980451875013e3b78a4918523f34837804e80cb32a40079005148d016e52780a1003200140158001195200f4935835501ba248402d8527035a0864a29881b00820da43df8c97093a270c4e589cd07a22efc4ba88550a26017c8f982d7031e0b7c5268a5300ca199c4be80ef10162ea202dc0a1003200140158001195200f402d87bf138627244e089cb183e2efc59c8c7112ea26e42888513030a0f2402f91f3031e294c3b78a490c523f3483786671c52460a02dc019149900f605080050032401465440378b2218a415a82130566113401b402b949e0014015881f007a294400c8005103e52d42c782b901420014654926b0cd2207c3c18a430f7e270c4e089cb177e241c02d860f12ea26e428882b50e020f24526826b013620fc0af879080b732a45df8669120e0ad428883c90566210c49d8213089629344dc926b1396016c4ba85df0ade204c0af8747010900f6a5a8355012e3074b06811304b900ae5278019000a32a452987bf139625d44e089c9135a0284015860f149a29442c88c97079218a437a927b056a00de4218036805729440158a42806f364c0c28870805700640028ca914a602849bf818f06aa47cc571805f299a293200cc00510421424527800519520284a0188211bd200645218f530de618ac0158037007a294c528832b014a4dfc3df818f138616049d0403da4d61f0c6b989c3139227045df890514a626b43078511137215d41e480f901aa034c7c0883d0536047430e84a50f1d00de0028ca90142500c4108de90032290c7a986f30c560ae42ce859914a6294433487bf010a270c4e489c10e9a307c4d690d91a320f2401b402b800a32a40509403104237a400c8a431ea61bcc31582b90bbe00ac935803d14a62944052937f148a063c2ad8ae306b60c6a01ed26b0f86270c4e489c1177e26b428889b90792294c9908a51006f183c334937f075222a449b84d9028100ae0028ca90142500c4108de90032290c7a982b90b1e16742cc977d0fea00bc249832d063619840a8802b14a6294419580a526fe02e40c793a08057)) (q (ReplayFast.packedGroup 6 0x273460a805d0b3e16844728923175a2154883933300f2028c48689371a02008c26e824526da0374539405d938627044e68beb175a21544a58ce515ee1eec99980790b3e22840bb8d0080573b74523400b94b228a4069804b0022010c31581150cf21e0c01584f90f86270c4e489c1139a2fac4728923175a2154883805d13f229c400582cf068a2bdc999859f10da02c44868937129e091426e80dd82860b2a015c783013e13e40158a4681a728a408a80110096027402187c30a7a270a063cf750026071c85c86a880bb2efc02e91ec817702e405d80c390a64412036cbeb175a215406391a4809709fc52c8a29017a004408a806d0096030c05c80dd0f8619bc4e489c115da2ce45d682af0562131c03440c38c5619e43c180c30f820d144e189c9138227345f588e516722eb442a934b15ee339499989fd0906094c54e929301a630044a7809f1fe1030e3158a85151a1f0c1a289c3139227045f588e516722eb457b8ce5216a131c241907f020e0b1415782b100d1012e021801100da012c18180bd148e1f0c293862b0185034e5019293048a039a061c9c317d64d2c4e6885513822eb44e48b3910de5ba41a28af7266627f48e9860114a21ff425484ad0cde42d438181a50dbd01b602580430f82013c60a8ee106d2191c171405189de0482025ca59017a004431580c30096014452180d301fa279447f833b055a01b4733836f1bea27f41cd8bb70ece3fc2061c0bd022a19e43c180432c02030c5178a2b06de1f0c9aa8cfb138227344ea85ad175a2154063d3111fc24a4a061c0430f82270c07e8a428047008c4e1401184fe004406180bf157e03fcb2540c3949a1e0c08a80110cf2030c02187c3139625d44e08bad13862fac5df81150cf21e0c2d293a7021a1f8c80f8247269a13fc94984810a21030e3e189cd10aa27045d689c311ca2fac51780c500162bdc760937d068a078499993670b5221b4949887b129e09140b093b4802309fc52c80c71732143408a86790f06290c27c87c3138627244e08beb16722eb40718a3501862a6450d9333098e008c337875b00223502071cbad022e038c08d811d18e229ecb668a9c82370f8c357811b023b357c0f08a30823728e464e8af6822f162484b884e818f045406a84f9018e290451a8a312d021d1c1089400818f1f0c4e18beb022e02fc55f80c719c9045e0218115149a045c0f08a5081c7038c6a980dc822f1ac438d828e81eb4f5c0d68b45024e03d208ac04104fd00160028312801700140054113800a261a088c0050355043e0028b7081ff001470c40f9800a0a3207bc0052e3903d6002823a81e70014a6940ed800a07ca075c00528a1038e002956281c300142db40df800a599a06ec005159d0356002813281a7001409840d1800a0452067c005141103160028a928187001455e40bf800a2b7205dc005150102e60028aa2816f001456340b5800a289204ac00514d9019e38980e080c3485c64d8f6318b1008e5f58ce515ee120c07e890511ca27044e68c15175a31c442a8ee12206131c9998af310da2424485892b11421c54011936d048a16c40b180611dc9010652780430082019c04a8a29016e02d455c40b799521f044e18beb04ad019e0338095800a025402087c1138627045d689c9167240eca288a590cce1f9c9b38a5717d60eea04ac04114b200143e089c1175a272459c89c317d6307c3338095147e28d402c936715be032204ac0430f0602dc3e089c311ca0d345f780650336025205bc7c113862fac3338c1f00b227045d689c91672305406483731dc1021e4838b8b01da05ca020ca2900821f044e18043010e294a020c04100cf00040218f2314522f443338c1f17d61512020c005008207540218067207602d40328ad6816b1f044e180878e0e1e4a033c043008229643c181d500cb1f044e08bad13922ce49bd89c32386199c60f8beb00b2273442a8065241e0dcc9aa8841028d019633387e726f6032401c834911b645bc5f740598e261f84121868280931f044e08bad13922ce44e18049067e1922024cbeb222e199c3f391c309ee3e2c91a40419452012431580410a1a1f044e189c1183e2fac4728c71223201645138667033647146058ce5026a025429c854d20fe2a945418b8300c901660248a290f82270c5f5911913822eb44e48b3911ca18ac020850d00b20f349bd91c31442066c67280b1010d01663e089c317d644644e6885513822eb44e48b3900820164033834513fa032202cc6670fce4dec3c18beb223202dc0cd80b50aa23b340648059059e27ea02cc66700b102de5f59119142e131c67284f710da02ec09c40b591ca2fac60f812c81631f044e08bad00f23404053c3490c91028615a883122ae21dc5798eb7126620fc22983b080e7340466688c704090126002866715ba53f45128a3f0c56010428687c1057a270c4e489c1139a307c472885116722eb442a8b9f26f61f9c024807315aa543461d8bb3186e30841d281371eaa04ea039c0050d962894a7e8b9f0902199c3f3937b147e18ac286878300e6131ca44407390ee267c38b8341052e4db491f8073014e0792024c005183e2e7c240866715ba1f9c9bd908f0cea2b3c610880120f23d8437a8137041a0124300409b8e1a167c6da40978dd602c43d78277054d021e04a907e80e7008c0cb82971f7a) (ReplayFast.packedGroup 6 0x328c020405b807a0004050803d1952010c791829280971efc4e18beb007a32a4054804b2866016a05fcf23003f007c3df40bb8016468c9ae8d58807b296401e8ffb14a5005617c830105da005205ac095016a2c541798804816b02d417980ce807b004416f8ae514b202ec05f80970f7e290c5248a4f148e270c4e489c10cce00f205fc00b014a19f457240bb80222b94052804301720bc43c187bf148e270c42d82e0817319f4005409d85de2852007c00f1941025651382f31415021675480848117022c005404180821f7a045c081266a1622043c7bb00b9003e7918c1f17d61f84669833514ca19a4007405b92a62a2a025ca5b14ba24d453240478b36012a020c59b0295004600880428043216c5474011812a01040088ca901761f044e189c9138227345f58b3918e221540108a53013613e452190bd148a33ec8d2833500b605644f98a4918ce34844228b830ce6111a010c00b008202ec3e089c118e202e4043891f008e008452292a9149202746908a5101160a141f340bb81721f04521800b13862fac1f191a50de623f205cc0410f82270c5f58a4f14a61c1c71a40b795fa1f02043c087008502b600583e301021554292858911fa475c99a40a9804e2a3a051c6d1157100663e089c118e2270c5f58019014629344e08c7113862fac91e8112814729f47d98a768143002c17a882709de1af42ad8e210036182422183b3054a426c4b588748083010c0088001195201043e289c3139227344788905167221545218a51148a046467d833506a207642cf85a102562c1a036c3fb170601b204ec09f002232a43378a430f8a27244e08b3918e2292452283fb170633bc5768d2104e617dc15a8e32812f541c00540418082021c04e8095802232a43e289c317d6043c0c34087802232a43e089c317d629340878ba280db48ec0634069804e291a020c7c100220004791930080731f1400fc9c317d6028a008c04314b20044521801f0f81004652c8041169e004433c8bb3007229a2020ca59008202f4008835d00161c6c37482e3035e52cc34a86af2bb10126433949d129d01063e089c1175a272459c89c310de2fac5df80410c5602f4008867900d20124b3b91030eb619bc6978fe10bfe59e4422827110ee3e5cb9b893304a6113c36a4069802219e43e089c913822ce45d6967715e20126b32803914cd010605e8fed002202f406a8b4f0f82270c4e08beb175a0bfcb878fe10de61d1c0208a4d148e169467e8cd3041e1baa020c011017a03543e089c1175a5c3c3a389c317d60bfc3798b4f1fc21abc0208a4d148e169467e809719a5010600580110cf231943e089c317d60bfc4e08bad13922ce40208a6714ba4ccc9a6825280830dbc01c40338166024a015c00b07ca1c9447e40238ea24cda008c02b0046025405f80b70172199c3e089c31392270460f8bad18e2004405e80c500662bb2011ca5900462994b36803997661f0467d89c3138227340348beb175a21548d28fe12622120c94940238f8227045d6866713922ce49bd89c3183e2fac02c89cd10aa00ac52180490046010401c80c900d30dbc9aa404195320cd41b789fd024500f660f8907175a31c4019c60f0cce2ce4bb782b5106212c41ba806900660282015c4f900862d3c0158ac9007a2992015ca590086290c5a784f90056291a01eca8b17661f0467d89c3138227349aa85ad00d900ae19a87c119f6270c4e089cd26aa16b45f58bad10aa445c7848df513fa02b41cc401f939a21544e08bad13862faca5840138572002e13f8043002628a41a2800b04f200ac654400b8086002c0098a29068a09e40208679195232cc04d8bef138627244e685950b422fac47289ad1672215485d8af71632219402d88a309f2007c82682c3027a0a7483183a1025251d40b1401f8f7205ccaa486a0802709fc52c800b008628a4009862b068a09e43a88cb3003e2ecc01e8c2117de270c4e483710b5a16bc5f588e5135a2ce44328b1922362bdc456910d0d42380c1409126807b0d1413c8cb3003e2fbc4e189c9138227345f58b39175a2154805803c80b7126409f8103163100f61a289fd09821d44058803d20fe0a7409c403d816241fc02d87b9055e1a8c3f392d2802709fc5268a5904f228a402180130017002c5294007a67a0a74003912f0289004e5d98db3026e1f0c4e18beb13822eb42608086800f1f1c4e58891139221444e18beb0176004c00381010fc6040c0838288800f27045d68727002602a401e8b1913822eb44e4885107962bcc40090db000d00f63e189cb112217fc01e40bb8e1e0a643f082431e4102a638684d31b6a11fc0be4035996a00d2051ce990fbe166c5444087a1763b0403cd1a915e6430458c405d8436026c58340398bfe0ddc401400b84f2002a011cbeb217e036a005c27f0072002c0008a5102ce008a01cc0390085012e2ca8a88807302a40054023aad643fa008c0df243202e2005c27f0096004431581150cf21e0c00580d300ba01e401c8cff0b36008c54a4079948228b40618a3080bb02ec05f40398cf21e0c02e8aa515060d141fd87bf17de27544e189c9138227342cf85a117d6239459c8c7110aa2e0c67785f700f221c4579803910da2c644d28703042a021a03cc34506a209cc10a929280bb143431586790f06008e1a287c319fe27544e189c91382))) (q (q (ReplayFast.packedGroup 6 0x4600d80b90072004400d8048802332a401380190172075400d80150c56004407c80ed0f7e468c4e189c9183e2efc4d68923167246b401f805d015e015c15183470726024c3cb405d8f7e270c5f5845f0036468c5df91ad138231c45d68c011062130457f403f802232a400a80f90f7e270c5f5845f0036468c5df91ad139a21544e08c71183e003c18180b300ba02bc01f8667181603bc576817b01ad017600d91a30f7e270c5df91ad138231c45d6883109820d1c0474027803600540088ad7153e1efc8d189c313922704196834706922ce45d68101098e0324561401b80de0174572898f1386241403a801b14c21bdc386870f17de009c02e8a4680eb0174037898f15ca32a4038870f14b2008600a89c3177e27045d68beb00225b645238a492e6e17fc010405d80de017400780710dee014452840718022294a037c05d0de60054008800f010a039c04880fd01c6034c34c805f077e0f6caec87bf00ea270c4e492c5177e2ce428a863e80bb004432a40218982023a00ac02109f200545728db514c20b8200ac021002a01269c981008043027c00882e109f202a438686f700422b943e089c3120a29845f782470091011e3e089c1175a021a010c00f0022005437982e109f2027c0428091020203f407180d3065a02a434c86f707b6576403a92c5264a2a3200ac021002a13e401cca6119ad008627c80150022027c3a280a8803f2b946da40198022027c00c805d008e007c572898f0072270c5f5890500421f8c38686f70e1e01265238027813e35cc082802910ca24cc43f82d100e1007e00f80190091007e00c805d004e00443df801f138627044e580a317d62414638897500dd017600c8ca914b201746548077004e2964007808501220404071832d23461efc17186f313821a64b728489258901de0088a590032009c07680eb1b4a03e200cc0b915ca02f400c8a4d0f86270c5f580810b2a1f8c19680e50b110066008802701722b943e189c1017a272c4ba8c7113922ce44d689c3120a2fac00c840d00de2ad450d8ab901460a8c1c8406f8022003c181859502263a6462c80610fc6178407d889b048e15cc23b8848804f0044068800f09f2009c03b8ae500de296407a9635007101be0138ae500dd0176572805c80ef009c5728ca914b201be27c805d8f8227045d689c317d600445268a53148e03dc086933d09824d3403c402789f2009c024c011001e0214080809101fa038c19680d3234633f437980e10d321bdcaec83db2a264b1403a40278022034400784f9002a009c07a80be804f011c008809f14b203ac2f287bf207a03640548cfd021a007c1b883870e1e017200ac011195203ca008c0430022003c0b38011009201bc5728ca90f06027c3e189c3002a0124056806f00222b940138076801752cc005411598d6002a087c8fd0015042e1b6800a820f4e44005410398ca002a080c1db001503fe0a6800a81fb09ec00540e7923e002a072d3350015038e62d800a81bf0f9c00540ddab7a002a03ad0310015004e009807481b7090400540d780265ae206ac6050015034e9d0800a819f57ac00540c783f2002a062d2c10015030e961800a8107020c00540818102002a050c0130345027616d800a80e3004c0384099836e002a04bc1af001502460da800a810b0bd40054027802232a427c802680fb29846da40498022003c0b38043001600440008f23195202fc0248ae50f8236d44ea89c30b2a0cb460f8ab51c564e42024c00b272607c2008c04314b20124007801100de1e0c57287c113822eb400d84f900a22cacb74405180160224302858880930144007801100de027c170807d0c5602f43df89c1175a01045288fe10f7e272459c864f05de0dcc1b887bf1386273442a89c916722fac4e08085269a01245398fa1153a035c610408594e22a149bb8ec680fb0b8400787bf13820104b72406f80160bd404b40499802012401b4051802202b400780270082002c35789d71bde4b0401880e500fa4cd4b15401180860044028806f14b22b943e08069138627244e08db516722eb45278ae517de091c025c7bb009501be008805114b22b943e089c1175a003c2c494890bea0262034c59b0b3e2854545809d2ece0644058405180222964027c0bd15ca1f0c4e18beb001e013c020888c809f2b943e189c3183e27045d689c916722fac60a800f0082293c7c78a471a52016452887e706bd012e1a480c88023004402140278f06006e04f8068802b216c5234011802a1e0c04f802700210056021800b001e012c33e80150082006c04895508037002c00780410cfa18ac0ea82e100dd0056007804b002a29647918f8f0d7a006c2ad84ef08860efc71083f10f7e270c60f86811f1a2ea200ac00b0d7a0bd400d82a51d7a00c4170804f002a0142037c0131e46468c3df89c317d6223408489c91672307c7c79575010a01bc6ac805919ee5ae453d817b1369012e05c805b0f7e270c5f5804a80b7003c020c2e30016013c020404bae362232020c22b20b64b0438f830a8023042c005400f8022003c052403d83ee002a007c01115ca010c005800f123e06d4523800b007a32a42cd801105be33f43df832d13860b745df80ca801f0044572809f0086010400780b90095003e0208043007a000405c800e8083010c01e8ca900b6294c52787070172) (ReplayFast.packedGroup 6 0x272c4ba89c118e2270c4828c1509f202946548a53014e4cf404d8a491092226c00380170bc20d9c55b4013801e0004009801b002b003c00080030022066400a8ca90216031c0418097003a09742128054803b32a41918325045e015401d80f08037000400780c507ca1cbc08740198002004400780190216020c01580df22ce00c404c8223002a097c0fe80c6803300ac0624017800632a4a718a4c800f0044007830313f627fc2ca80608007010c00d8003000e005c00380030f82272459c89ad138621bc5f5800f0606571c5688ad706ae36d43f08b1726323c0499b9738802f29440ee8a52800f296400187c113822eb4000800f002e093417180d5045602240e68007018a0e1200bc2e100061f044e08bad139226b44e18beb14a6029c2608023008d001e392830a8007001c00b8a5914a21f044e08bad0006270c5f5934d13922ce43378fe10fce0dcc00c4017800e00443e089c317d62efc000800f002e010200cc86d15e61c0c6da89d50b5a0d2a00bd1ef065a032c0854007948e313c0038a4914b21f044e08bad2dd217d405e4015805e0264061401381221ac408a889d0e7a020c06740078f8227046388bad13862414000800f0206313c028871b0022003c54a89f9150a4ccc8818041001e0c0c4969461245e17d43a3808d1f0e3da2001c3711e6d00060218003195200540088001000e3c8c7c78f25016e1f046da832d138627242cd8c1f135a291c063818f0d060f72003c001000632a400a80110d96001c79287c1138627244e58c1f17d626b459c8891002e36d43f08e990b3e16842cd8a8f13f22a2c50a8347054647f47118e13163221941c8841515e621fc0aa8012802f009c2c24007802a1efc4e18c1f17d6001c3f0832d018e063c0ff4007802a004479287bf139a21544e08c7113922ce44288001000632a427c8007140228745618a9b21c64cf404d923b170644bc58388650392071c45680a1042d001e862800180060004791801500223e3c0cc80bb149d000e00a80071e463e3c001801f002e02dc6da87c10212270c4e489c1183e2fac43789ad16722eb402c86811a522c6468089290032595478295cd00521ea41b9837116b601ec5654019944e2b5c7ec8ad0802f004405a4003800e3c8c00a8011002e000c79280191b69000e00b80071f1e3c8c00a8011001e0c0c2868f25149e1f146da89d51ab2270c4e489c10b3e16841968347031e307c4378b39175a219404e86811222017c0148a2714162b440c992eb00e6158c001804d01560f4a00bc0071f1e3c8c00a8011017a3c943e28db523460d1c4e489c11396042459c8c7111220b8400b8a95144e282c2038ad1154a16b4975850f17162c6492a8af2802f005402740078d96005c003801d004e03b200ec0070022005c08886cb002a3c943e089c3139227044e68c1f120a26b4638885509f203e491d801d144e2b248208ad7053a41cc6b8809b008a44bc58c401d98e248ec5d6800f060603a491785f51d6e30041b8808d136e0b247b4890908a200942cf80c0800f004400b8111002a0b8407c87bf138627244e089cb139a305460f8bbf17d626b44918bad12ea215405e80ed2e6e3c9400e862b000e289c564904115ae41cc91c80331c45001e0088111002a1efc4e18bbf17d65cdc4e08bad2666001c4ac8036800f1efc4e08bad2206273442a89c9135a287456194af000d0076008811101d629640b09367129e30949998206802f1b2c00a8011002e007402d80210f7e009c4e189c113f22a2c50a8a852386006402940218022005454a8a271592282c04a8aa50b362f4c6b987c50cce0f441e4806b00c6270c4e489c124a6307c4288b3918e21a0c81c923b1706019c579401d802e1b2c00a80111e4a1f044e189c913822ce45d682e1003236d45f78247004e2a540258a8a803301a47ee40178f06003c0088015003a3c943e089c3139227045f5885112462ce45d68c7109f202f400b862b033200642c7859f006a008438f80da806b00d499980b112b22a6c8828a78806b00445138a0b154a01b454140298f760322010c54d09de16249ca947f0f3e0e5a00bc01500223c943e089c3139625d44e08bad13922ce4482800f004236d45f781d7065a0e8c5648017157d008660f85950b422a6455a8a1b157e131c83980c8803300540088f25001e36d45f786f3065a4aec1c29741018d00560088019002a32a40108f23014a01f2010c01519521b2c01080278b36003c18187bf19fa325c4e18349068e2efc5f5890523da1f7c2408029109224cc44d91c1074e00d2010ca4700330054654801903aa00440108f8f014a56746da89c31382307c5f58a4f0b42167c341805901ae05ec4d94021802a32a427c801903aa0044000959d014a27244e08db5135a31c42cf85a1004228045618a9b24764cf44398b83160d0086008959d1386307c0528beb0cce32a46da85a10b3e1a0c02c80d702ea162200ac0f303aa00443c180a50029007e5618ac903ba2b0200cc7451e4601fc00880a50031006e00880a48033075400aca5900ca293a008c043002a291c008801b067100466548a59002a00444c7807115ca4cf401040158022006c00c800f0102154400a8ae51b6a163c045852507ca031200ac0190aa20204008801b003e2b942c787c10a4a270c1df8beb0fc20cb4083818f0631)) (q (ReplayFast.packedGroup 3 0xc008959d13862fac0028ca9065a061a002c007001e000c00c80112b3a270c5f584f91952000400b810b002a020c0489033000a0df41bd8b45287a426c009800d001210241188329289e00c41f284df001619845a896508027020c01e80dd01e244ea002c0190026003c00184f900020044ace89c317d6005c00a9033003632a405289c9014e02440858083138231c44d6886f182a0c8c192820b1096033400296c92476294c01685f3267a2c645798261003a07a401883e500161bcc439401d9d9600f2002ca9f153a00141de401b8022280c50289fb160627da00bc32d0fc21bcc07f40078006006400880132b3a) (ReplayFast.packedGroup 0 0x9fc0218005000632a400080112b3a270c5df80070216017c8f68a46800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441008 : (runProg 6 (evenMask 217) (s2441008,get4 s2441008 0) p2441008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h52 h58 h59 h61 h64 h91 h105 h115 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2441008 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,Z4025,Z999,Z999⟩,(R Z1768 u3 3),Z2404⟩,⟨⟨Z463,Z3417,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4111,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3616,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1426 u91 91) u96 96),(R u121 (R u105 Z2102 105) 121),Z2760⟩,⟨⟨(R u1 Z806 1),Z3780,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1582 u91 91) u96 96),(R u105 Z2309 105),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3293,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1037,Z4044,Z1037,Z1037⟩,Z1829,Z2429⟩,⟨⟨Z528,Z3469,Z528,Z528⟩,⟨Z1193,Z4129,Z1193,Z1193⟩,(R u7 Z1965 7),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z682,Z3654,Z682,Z682⟩,Z1468,Z2158,Z2783⟩,⟨⟨(R Z868 u2 2),Z3818,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R u32 Z1613 32) u64 64),Z2339,Z2891⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3320,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1073 6),Z4062,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1850,Z2463⟩,⟨⟨Z570,Z3512,Z570,Z570⟩,⟨Z1277,Z4148,Z1277,Z1277⟩,(R u71 Z2002 71),(R Z2694 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3708,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1492 32),Z2254,Z2803⟩,⟨⟨Z898,Z3858,Z898,Z898⟩,Z1695,Z2361,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z424,Z3372,Z424,Z424⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,Z1890,Z2485⟩,⟨⟨Z612,Z3557,Z612,Z612⟩,(R u32 Z1386 32),Z2040,Z2729⟩,⟨⟨(R u32 Z758 32),Z3746,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1529 u96 96),Z2270,Z2820⟩,⟨⟨(R Z975 u52 52),Z3880,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1731,Z2383,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3237 u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z4030,Z1003,Z1003⟩,(R (R Z1796 u67 67) u115 115),Z2411⟩,⟨⟨(R Z472 u66 66),Z3427,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1156 71),Z4115,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3627,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,(R u121 (R u105 Z2109 105) 121),Z2765⟩,⟨⟨(R u65 Z824 65),Z3786,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1589 32),Z2317,Z2869⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3301,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1045,(R (R Z4048 u27 27) u91 91),Z1045,Z1045⟩,Z1837,Z2434⟩,⟨⟨(R Z550 u44 44),Z3488,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1213 u72 72) u96 96),Z4133,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u7 Z1973 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1479 u89 89) u125 125),Z2188,Z2787⟩,⟨⟨Z875,Z3827,Z875,Z875⟩,(R u1 Z1650 1),Z2343,Z2903⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1079,(R (R Z4067 u27 27) u91 91),Z1079,Z1079⟩,Z1860,Z2468⟩,⟨⟨Z578,Z3519,Z578,Z578⟩,⟨(R Z1294 u58 58),Z4152,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,(R Z2698 u115 115)⟩,⟨⟨(R u71 Z729 71),Z3715,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1497 32),Z2258,(R u51 Z2807 51)⟩,⟨⟨(R u51 Z911 51),Z3862,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1701,Z2366,Z3095⟩⟩,⟨⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4086,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z619,Z3568,Z619,Z619⟩,Z1390,Z2048,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z772,Z3756,Z772,Z772⟩,Z1534,Z2274,Z2830⟩,⟨⟨Z981,Z3884,Z981,Z981⟩,(R Z1742 u66 66),Z2387,Z3198⟩⟩⟩,⟨⟨⟨⟨Z141,Z3257,Z141,Z141⟩,⟨Z1019,Z4034,Z1019,Z1019⟩,Z1803,Z2415⟩,⟨⟨Z487,Z3437,Z487,Z487⟩,⟨(R u32 Z1168 32),Z4120,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1946 70),Z2586⟩,⟨⟨(R u70 Z667 70),Z3635,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2770⟩,⟨⟨Z847,Z3801,Z847,Z847⟩,(R u32 Z1595 32),Z2330,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3312 u96 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1054 u69 69),Z4053,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1841,Z2444⟩,⟨⟨Z557,Z3496,Z557,Z557⟩,⟨(R u57 Z1226 57),Z4138,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1978 7),Z2686⟩,⟨⟨(R u7 Z701 7),Z3668,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1483 32),(R (R Z2195 u44 44) u59 59),Z2792⟩,⟨⟨Z882,Z3831,Z882,Z882⟩,(R Z1661 u41 41),Z2351,Z2908⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3335,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1093 70),(R (R Z4072 u27 27) u91 91),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1875 u5 5),Z2474⟩,⟨⟨Z592,Z3525,Z592,Z592⟩,⟨Z1309,Z4161,Z1309,Z1309⟩,Z2022,Z2707⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,Z1512,Z2262,(R u51 Z2811 51)⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z3868,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,Z1710,Z2371,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3385,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1127 7),Z4102,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z628 u69 69),Z3591,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1394 32),(R Z2059 u72 72),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3760,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u32 Z1543 32),Z2285,Z2840⟩,⟨⟨Z988,Z4016,Z988,Z988⟩,Z1746,Z2392,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z3261 u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1031,Z4039,Z1031,Z1031⟩,(R (R Z1823 u44 44) u52 52),Z2422⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3445,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1176,Z4124,Z1176,Z1176⟩,(R u70 Z1951 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),(R (R Z2143 u44 44) u58 58),Z2778⟩,⟨⟨Z858,Z3810,Z858,Z858⟩,(R (R u32 Z1609 32) u64 64),Z2334,Z2886⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z3316 u96 96),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1065 6),Z4058,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1846,(R Z2459 u64 64)⟩,⟨⟨Z566,Z3506,Z566,Z566⟩,⟨Z1269,Z4143,Z1269,Z1269⟩,(R u71 Z1994 71),Z2690⟩,⟨⟨Z709,Z3690,Z709,Z709⟩,Z1487,Z2250,Z2797⟩,⟨⟨(R Z892 u66 66),Z3839,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1679 65),Z2357,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),(R (R Z4076 u27 27) u91 91),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,Z2481⟩,⟨⟨(R Z602 u5 5),Z3548,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4165,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z2033 u8 8),Z2723⟩,⟨⟨(R u32 Z749 32),Z3735,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1517,Z2266,Z2815⟩,⟨⟨Z953,Z3876,Z953,Z953⟩,Z1722,Z2377,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z453,Z3410,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4106,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),Z2541⟩,⟨⟨(R u6 Z638 6),Z3610,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,(R u121 (R u105 Z2093 105) 121),Z2756⟩,⟨⟨(R u1 Z798 1),Z3764,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1560 u27 27),(R (R Z2302 u41 41) u61 61),(R Z2853 u115 115)⟩,⟨⟨Z993,Z4021,Z993,Z993⟩,(R u51 Z1752 51),Z2396,(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z4027,Z1000,Z1000⟩,Z1774,Z2406⟩,⟨⟨Z466,Z3420,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4112,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3619,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R u121 (R u105 Z2104 105) 121),Z2761⟩,⟨⟨(R u1 Z809 1),Z3782,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1583 u91 91) u96 96),Z2311,Z2859⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3295,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,Z1831,Z2430⟩,⟨⟨Z529,Z3470,Z529,Z529⟩,⟨Z1196,Z4130,Z1196,Z1196⟩,(R u7 Z1967 7),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z686,Z3656,Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),Z2161,Z2784⟩,⟨⟨(R Z870 u2 2),Z3823,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1640,Z2340,Z2896⟩⟩,⟨⟨⟨Z368,Z3321,Z368,Z368⟩,⟨(R u6 Z1074 6),(R (R Z4063 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1851,Z2464⟩,⟨⟨Z574,Z3514,Z574,Z574⟩,⟨(R Z1291 u58 58),Z4149,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1493 32),Z2255,Z2804⟩,⟨⟨Z899,Z3859,Z899,Z899⟩,Z1696,Z2362,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z425,Z3373,Z425,Z425⟩,⟨(R u7 Z1113 7),Z4082,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,Z2486⟩,⟨⟨Z613,Z3563,Z613,Z613⟩,(R u32 Z1387 32),Z2042,Z2730⟩,⟨⟨(R Z761 u8 8),Z3749,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1530 u96 96),Z2271,Z2821⟩,⟨⟨(R Z976 u52 52),Z3881,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1733,Z2384,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,(R (R Z1798 u67 67) u115 115),Z2412⟩,⟨⟨Z474,Z3432,Z474,Z474⟩,⟨Z1158,Z4116,Z1158,Z1158⟩,(R u70 Z1940 70),Z2579⟩,⟨⟨Z656,Z3629,Z656,Z656⟩,Z1434,(R u105 Z2112 105),Z2766⟩,⟨⟨(R u65 Z830 65),Z3787,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1590 32),(R u105 Z2320 105),Z2875⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3302,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4049,Z1048,Z1048⟩,Z1838,Z2435⟩,⟨⟨(R Z551 u44 44),Z3489,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1215 u72 72) u96 96),Z4135,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u7 Z1974 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3663,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2788⟩,⟨⟨Z876,Z3828,Z876,Z876⟩,(R u1 Z1653 1),Z2345,Z2904⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),(R (R Z4068 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1866,Z2469⟩,⟨⟨Z579,Z3521,Z579,Z579⟩,⟨(R Z1295 u58 58),Z4158,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2016,Z2700⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,Z2259,Z2808⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3863,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1704,Z2367,Z3096⟩⟩,⟨⟨⟨Z434,Z3380,Z434,Z434⟩,⟨(R u7 Z1122 7),Z4087,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1903 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z622,Z3569,Z622,Z622⟩,Z1391,Z2049,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z778,Z3757,Z778,Z778⟩,(R u32 Z1536 32),Z2276,Z2834⟩,⟨⟨Z982,Z3885,Z982,Z982⟩,(R Z1743 u66 66),Z2388,Z3199⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z3258 u123 123) u125 125),Z161,Z161⟩,⟨Z1022,Z4036,Z1022,Z1022⟩,Z1806,Z2416⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3439,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1170,Z4121,Z1170,Z1170⟩,(R u70 Z1947 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3641,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2771⟩,⟨⟨Z849,Z3803,Z849,Z849⟩,(R u32 Z1598 32),Z2331,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3313 u96 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4054,Z1057,Z1057⟩,Z1842,Z2450⟩,⟨⟨Z559,Z3498,Z559,Z559⟩,⟨(R u57 Z1234 57),Z4139,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1988 71),Z2687⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1484 32),(R (R Z2196 u41 41) u59 59),Z2793⟩,⟨⟨Z884,Z3833,Z884,Z884⟩,(R u65 Z1670 65),Z2353,Z2909⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3337,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),(R (R Z4073 u27 27) u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1876 u5 5),Z2475⟩,⟨⟨Z596,Z3534,Z596,Z596⟩,⟨Z1312,Z4162,Z1312,Z1312⟩,Z2023,Z2713⟩,⟨⟨(R u32 Z742 32),Z3722,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1513,Z2263,(R u51 Z2812 51)⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z3873,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,(R Z1715 u2 2),Z2372,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3386,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1129 7),Z4103,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z631 u69 69),Z3593,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1395,(R Z2060 u72 72),Z2753⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3761,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R u32 Z1544 32),(R (R Z2297 u41 41) u61 61),Z2841⟩,⟨⟨Z990,(R (R Z4017 u27 27) u91 91),Z990,Z990⟩,Z1748,Z2393,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3263 u123 123) u125 125),Z187,Z187⟩,⟨Z1032,Z4040,Z1032,Z1032⟩,(R (R Z1824 u44 44) u52 52),Z2424⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3446,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u32 Z1178 32),Z4125,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1952,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R u105 Z2145 105),Z2780⟩,⟨⟨Z860,Z3811,Z860,Z860⟩,(R (R u32 Z1610 32) u64 64),Z2335,Z2887⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4059,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1847,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z567,Z3508,Z567,Z567⟩,⟨Z1271,Z4144,Z1271,Z1271⟩,(R u71 Z1997 71),Z2691⟩,⟨⟨(R u71 Z714 71),Z3691,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1488,Z2251,Z2800⟩,⟨⟨(R Z894 u66 66),Z3840,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u105 (R u65 Z1681 65) 105),Z2358,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3352,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1884,Z2482⟩,⟨⟨(R Z604 u5 5),Z3550,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4166,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z2034 u8 8),(R Z2724 u61 61)⟩,⟨⟨(R u32 Z751 32),Z3737,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1525,Z2267,(R u51 Z2817 51)⟩,⟨⟨Z954,Z3877,Z954,Z954⟩,Z1725,Z2378,Z3158⟩⟩,⟨⟨⟨Z457,Z3412,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4108,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),Z2547⟩,⟨⟨(R u6 Z641 6),Z3613,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,(R u121 (R u105 Z2096 105) 121),Z2757⟩,⟨⟨(R u1 Z800 1),Z3775,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1575,Z2304,(R Z2854 u115 115)⟩,⟨⟨Z994,Z4022,Z994,Z994⟩,(R u51 Z1754 51),Z2398,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3235 u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1001,Z4028,Z1001,Z1001⟩,Z1777,Z2409⟩,⟨⟨(R Z469 u66 66),Z3424,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1153 71),Z4113,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1926,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3620,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R u121 (R u105 Z2106 105) 121),Z2762⟩,⟨⟨(R u1 Z811 1),Z3783,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1585 u91 91) u96 96),(R u105 Z2313 105),Z2862⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3296,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,Z1833,Z2431⟩,⟨⟨Z532,Z3472,Z532,Z532⟩,⟨Z1202,Z4131,Z1202,Z1202⟩,(R u7 Z1968 7),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u7 Z688 7),Z3658,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2169 u122 122),Z2785⟩,⟨⟨Z872,Z3824,Z872,Z872⟩,(R u1 Z1644 1),Z2341,Z2897⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),(R (R Z4065 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1852,Z2466⟩,⟨⟨Z575,Z3515,Z575,Z575⟩,⟨(R Z1292 u58 58),Z4150,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2004 71),(R Z2696 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3712,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1494 32),Z2256,Z2805⟩,⟨⟨(R u51 Z902 51),Z3860,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1698,Z2363,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z428,Z3375,Z428,Z428⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,Z2487⟩,⟨⟨Z616,Z3564,Z616,Z616⟩,(R u32 Z1388 32),Z2043,Z2736⟩,⟨⟨Z766,Z3750,Z766,Z766⟩,(R Z1531 u96 96),Z2272,(R u51 Z2823 51)⟩,⟨⟨(R Z977 u52 52),Z3882,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1736,Z2385,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1008,Z4032,Z1008,Z1008⟩,Z1799,Z2413⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,(R u70 Z1941 70),Z2580⟩,⟨⟨(R u70 Z661 70),Z3632,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1445,Z2117,Z2767⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3789,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1592 32),(R Z2326 u125 125),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4051,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1839,Z2437⟩,⟨⟨(R Z552 u44 44),Z3491,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1223 57),Z4136,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1976 7),Z2684⟩,⟨⟨(R u7 Z697 7),Z3665,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2790⟩,⟨⟨Z878,Z3829,Z878,Z878⟩,(R u1 Z1656 1),Z2346,Z2906⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3331,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),(R (R Z4069 u27 27) u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1869,Z2471⟩,⟨⟨Z580,Z3522,Z580,Z580⟩,⟨Z1306,Z4159,Z1306,Z1306⟩,Z2017,Z2703⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,Z2260,Z2809⟩,⟨⟨Z925,Z3864,Z925,Z925⟩,Z1705,Z2368,Z3097⟩⟩,⟨⟨⟨Z437,Z3382,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4088,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1904 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z625,Z3570,Z625,Z625⟩,(R u32 Z1392 32),Z2051,(R Z2750 u125 125)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3758,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u32 Z1537 32),Z2278,Z2835⟩,⟨⟨Z986,Z3886,Z986,Z986⟩,(R Z1744 u66 66),Z2389,Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z3259 u123 123) u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z1025 u5 5),Z4037,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1812,Z2418⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3441,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u32 Z1172 32),Z4122,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1949 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3642,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2776⟩,⟨⟨Z854,Z3805,Z854,Z854⟩,(R u32 Z1599 32),Z2332,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3314 u96 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z4055,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1843,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z564,Z3501,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4140,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1991 71),Z2688⟩,⟨⟨(R u7 Z704 7),Z3672,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1485 32),(R u105 Z2197 105),Z2794⟩,⟨⟨Z886,Z3835,Z886,Z886⟩,(R u65 Z1673 65),Z2355,Z2910⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),(R (R Z4074 u27 27) u91 91),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,Z2479⟩,⟨⟨Z599,Z3545,Z599,Z599⟩,⟨(R (R Z1317 u89 89) u122 122),Z4163,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2025,(R Z2721 u61 61)⟩,⟨⟨(R u32 Z745 32),Z3724,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1514,Z2264,(R u51 Z2813 51)⟩,⟨⟨Z951,Z3874,Z951,Z951⟩,(R Z1716 u2 2),Z2374,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3388,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1130 7),Z4104,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1914 6),(R u57 Z2505 57)⟩,⟨⟨Z633,Z3596,Z633,Z633⟩,Z1415,(R Z2061 u72 72),Z2754⟩,⟨⟨Z792,Z3762,Z792,Z792⟩,Z1549,(R (R Z2299 u41 41) u61 61),Z2846⟩,⟨⟨Z991,Z4018,Z991,Z991⟩,(R u51 Z1749 51),Z2394,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3291,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1034,Z4041,Z1034,Z1034⟩,(R (R Z1825 u44 44) u52 52),Z2425⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3456,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u32 Z1181 32),Z4127,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1958,(R u51 Z2606 51)⟩,⟨⟨(R u70 Z677 70),Z3652,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R u105 Z2148 105),Z2781⟩,⟨⟨Z863,Z3816,Z863,Z863⟩,(R (R u32 Z1611 32) u64 64),Z2336,Z2888⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4060,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1848,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z568,Z3509,Z568,Z568⟩,⟨Z1274,Z4145,Z1274,Z1274⟩,(R u71 Z1999 71),Z2692⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1490,Z2252,Z2801⟩,⟨⟨(R Z896 u66 66),Z3841,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u105 (R u65 Z1684 65) 105),Z2359,Z3052⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3353,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1886,Z2483⟩,⟨⟨Z609,Z3553,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4167,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2035 u8 8),(R Z2725 u61 61)⟩,⟨⟨Z752,Z3739,Z752,Z752⟩,Z1526,Z2268,(R u51 Z2818 51)⟩,⟨⟨Z956,Z3878,Z956,Z956⟩,Z1727,Z2381,Z3178⟩⟩,⟨⟨⟨Z459,Z3413,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4109,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1921 6),Z2548⟩,⟨⟨(R u6 Z642 6),Z3614,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1422 u91 91) u96 96),(R u121 (R u105 Z2098 105) 121),Z2758⟩,⟨⟨(R u1 Z802 1),Z3776,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1576,Z2306,(R Z2855 u115 115)⟩,⟨⟨Z995,Z4023,Z995,Z995⟩,(R u51 Z1760 51),Z2399,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3236 u59 59) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1002,Z4029,Z1002,Z1002⟩,(R (R Z1795 u67 67) u115 115),Z2410⟩,⟨⟨(R Z471 u66 66),Z3425,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1155 71),Z4114,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3623,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,(R u121 (R u105 Z2107 105) 121),Z2764⟩,⟨⟨(R u65 Z821 65),Z3784,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1588 32),(R u105 Z2315 105),Z2863⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3298,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4047,Z1043,Z1043⟩,Z1836,Z2433⟩,⟨⟨Z538,Z3473,Z538,Z538⟩,⟨(R (R Z1210 u72 72) u96 96),Z4132,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u7 Z1971 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3660,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2170,Z2786⟩,⟨⟨Z873,Z3826,Z873,Z873⟩,(R u1 Z1647 1),Z2342,Z2902⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3325,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),(R (R Z4066 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1853,Z2467⟩,⟨⟨Z577,Z3517,Z577,Z577⟩,⟨(R Z1293 u58 58),Z4151,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2005,(R Z2697 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1496 32),Z2257,Z2806⟩,⟨⟨(R u51 Z905 51),Z3861,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1699,Z2365,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4085,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z618,Z3566,Z618,Z618⟩,Z1389,Z2045,Z2742⟩,⟨⟨Z769,Z3752,Z769,Z769⟩,(R Z1533 u96 96),Z2273,(R u51 Z2824 51)⟩,⟨⟨Z979,Z3883,Z979,Z979⟩,(R Z1741 u66 66),Z2386,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3247,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1013,(R (R Z4033 u27 27) u91 91),Z1013,Z1013⟩,Z1800,Z2414⟩,⟨⟨Z481,Z3434,Z481,Z481⟩,⟨Z1164,Z4119,Z1164,Z1164⟩,(R u70 Z1944 70),Z2583⟩,⟨⟨(R u70 Z664 70),Z3633,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1449,Z2135,Z2768⟩,⟨⟨Z845,Z3791,Z845,Z845⟩,(R u32 Z1593 32),Z2329,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3307,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4052,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1840,Z2439⟩,⟨⟨(R Z553 u44 44),Z3495,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1225 57),Z4137,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1977 7),Z2685⟩,⟨⟨(R u7 Z700 7),Z3666,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1482 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2791⟩,⟨⟨Z880,Z3830,Z880,Z880⟩,(R u1 Z1659 1),Z2348,Z2907⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3333,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),(R (R Z4070 u27 27) u91 91),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1874 u5 5),Z2472⟩,⟨⟨Z590,Z3524,Z590,Z590⟩,⟨Z1307,Z4160,Z1307,Z1307⟩,Z2019,Z2706⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,Z1506,Z2261,Z2810⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z3866,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,Z1707,Z2369,Z3098⟩⟩,⟨⟨⟨Z440,Z3384,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z627 u69 69),Z3589,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1393 32),Z2054,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3759,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u32 Z1538 32),Z2280,Z2836⟩,⟨⟨Z987,Z4015,Z987,Z987⟩,(R Z1745 u66 66),Z2390,Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3260 u123 123) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z1027 u5 5),Z4038,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1820 u44 44) u52 52),Z2420⟩,⟨⟨Z504,Z3443,Z504,Z504⟩,⟨(R u32 Z1174 32),Z4123,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1950 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3644,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),(R (R Z2142 u41 41) u58 58),Z2777⟩,⟨⟨Z856,Z3806,Z856,Z856⟩,(R u32 Z1601 32),Z2333,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3315 u96 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1844,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z565,Z3505,Z565,Z565⟩,⟨(R Z1237 u27 27),Z4142,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u71 Z1993 71),Z2689⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R Z2221 u123 123),Z2796⟩,⟨⟨Z889,Z3837,Z889,Z889⟩,(R u105 (R u65 Z1675 65) 105),Z2356,Z2911⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3341,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1099 70),(R (R Z4075 u27 27) u91 91),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1881,Z2480⟩,⟨⟨(R Z601 u5 5),Z3546,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4164,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2028,(R Z2722 u61 61)⟩,⟨⟨Z746,Z3733,Z746,Z746⟩,Z1516,Z2265,Z2814⟩,⟨⟨Z952,Z3875,Z952,Z952⟩,(R Z1718 u2 2),Z2376,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z450,Z3390,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4105,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1915 6),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3602,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,(R Z2063 u72 72),Z2755⟩,⟨⟨(R u1 Z795 1),Z3763,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,(R (R Z2301 u41 41) u61 61),Z2847⟩,⟨⟨Z992,Z4020,Z992,Z992⟩,Z1751,Z2395,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3292,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,Z1828,Z2427⟩,⟨⟨Z527,Z3467,Z527,Z527⟩,⟨(R Z1186 u8 8),Z4128,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u7 Z1962 7),(R u51 Z2613 51)⟩,⟨⟨(R u70 Z679 70),Z3653,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,(R u105 Z2150 105),Z2782⟩,⟨⟨(R Z866 u2 2),Z3817,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R u32 Z1612 32) u64 64),Z2337,Z2890⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z4061,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1849,Z2462⟩,⟨⟨Z569,Z3510,Z569,Z569⟩,⟨Z1275,Z4146,Z1275,Z1275⟩,(R u71 Z2000 71),Z2693⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,Z2253,Z2802⟩,⟨⟨(R Z897 u66 66),Z3854,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1693,Z2360,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z421,Z3359,Z421,Z421⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,Z1889,Z2484⟩,⟨⟨Z610,Z3555,Z610,Z610⟩,Z1375,Z2039,(R Z2726 u61 61)⟩,⟨⟨(R u32 Z755 32),Z3743,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1528 u96 96),Z2269,(R u51 Z2819 51)⟩,⟨⟨(R Z973 u52 52),Z3879,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1730,Z2382,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z460,Z3415,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4110,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),Z2560⟩,⟨⟨(R u6 Z644 6),Z3615,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1423 u91 91) u96 96),(R u121 (R u105 Z2100 105) 121),Z2759⟩,⟨⟨(R u1 Z804 1),Z3778,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1581 u91 91) u96 96),(R u105 Z2307 105),(R Z2857 u115 115)⟩,⟨⟨Z998,Z4024,Z998,Z998⟩,(R u51 Z1763 51),Z2401,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441008 ok2441008)
