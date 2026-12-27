import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3162371) (lf 548869) (lf 548869)) (node (lf 8486322024707362447494) (lf 14630469649) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8412670172895966150788) (lf 140202699579551)) (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (lf 129207314768067) (lf 131407277777123)) (node (node (lf 7896026202252887867526) (lf 3391851) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855784546461073558) (lf 138554169589866) (lf 855784546461073558) (lf 855784546461073558)) (lf 5839151123) (lf 62129722712165)) (node (node (lf 12819095703) (lf 15301640197) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 12765570287955625001034) (lf 140203773452463))) (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 92369177608216) (lf 58827831861283) (lf 58827831861283)) (lf 118211393167559) (lf 1859683)) (node (node (lf 3422724115) (lf 3375433) (lf 3422724115) (lf 3422724115)) (node (lf 97318524526761) (lf 139650460008506) (lf 97318524526761) (lf 97318524526761)) (lf 14832738507) (lf 136905372803303)) (node (node (lf 32437673615379) (lf 3424627) (lf 32437673615379) (lf 32437673615379)) (lf 8120606745) (lf 990910679573102740) (lf 110016382146554406048989228)) (node (node (lf 3422871587) (lf 1187975) (lf 3422871587) (lf 3422871587)) (lf 140200551866527) (lf 51133398294557) (lf 16175177961))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064422562) (lf 100066832859176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477220814650114056) (lf 15504007363)) (node (node (lf 46731190509587) (lf 3473749) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959840803) (lf 131955623329876) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 981886983818403986) (lf 3441021) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559963) (lf 122060287959190) (lf 8855504637150434525356)) (node (node (lf 55528357437477) (lf 14630469639) (lf 55528357437477) (lf 55528357437477)) (lf 6644359235) (lf 14832804045) (lf 68726792364093))) (node (node (node (lf 1679505) (lf 3211559) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 14227767348) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 130307766132933)) (node (node (lf 47830433718291) (lf 3318163) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557072917) (lf 136354072559706) (lf 3557072917) (lf 3557072917)) (lf 12396576851988690042896) (lf 13355938164155175485482)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 14564368537) (lf 69826438291503)) (node (node (lf 56628540137507) (lf 10200743953) (lf 56628540137507) (lf 56628540137507)) (lf 55531042054213) (lf 12913288357382577569822) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 15435874321) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 1827025)) (node (node (lf 1187857) (lf 3522881) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 138550679928886) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 131407277777063)) (node (node (lf 1677910037) (lf 3244397) (lf 1677910037) (lf 1677910037)) (node (lf 8120623157) (lf 139654083887216) (lf 8120623157) (lf 8120623157)) (lf 51132995625029) (lf 68726792478821)) (node (node (lf 2214830105) (lf 15704342533) (lf 2214830105) (lf 2214830105)) (lf 8523341883) (lf 122610379350219) (lf 9372026984762365821102))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 109961363914776) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 5570224147) (lf 3162443) (lf 5570224147) (lf 5570224147)) (node (lf 797232803100295312) (lf 125357748158536) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480325) (lf 136904835915945)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120508441) (lf 990910679573102740) (lf 132507057873069)) (node (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 1144019321196298414) (lf 68725718556701) (lf 8892402629997261095088))) (node (node (node (lf 7379382255801213173892) (lf 3162395) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094009387) (lf 117659019165736) (lf 4094009387) (lf 4094009387)) (lf 114912455614601) (lf 8634112179769926238370)) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (lf 16040730831) (lf 9150666052579047833768)) (node (node (lf 6241361947) (lf 3359103) (lf 6241361947) (lf 6241361947)) (lf 105015911276715) (lf 14564384981) (lf 62129856929895)) (node (node (lf 88255274378863047984037892) (lf 15435874311) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15235326147) (lf 16980353181) (lf 1711436585126035516))) (node (node (node (lf 918828892453732484) (lf 3162411) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 15435874356) (lf 15906349229) (lf 15906349229)) (lf 12175256455500821782594) (lf 1062977070778040516)) (node (node (lf 47832447049751) (lf 3375461) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405335) (lf 128658162139236) (lf 3691405335) (lf 3691405335)) (lf 14027448521) (lf 130307900334251)) (node (node (lf 2214846491) (lf 12214255621) (lf 2214846491) (lf 2214846491)) (lf 8389107765) (lf 16711885001) (lf 132507192090831)) (node (node (lf 100616656707747) (lf 426001) (lf 100616656707747) (lf 100616656707747)) (lf 117111478853827) (lf 14967070879) (lf 140203773386943)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 16107044881) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 56630687883331) (lf 14832836769)) (node (node (lf 663569) (lf 3424579) (lf 663569) (lf 663569)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 1071984270166999206)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691323417) (lf 1531274456545771540) (lf 68726792478765)) (node (node (lf 10805813401) (lf 16643981317) (lf 10805813401) (lf 10805813401)) (lf 69823216705591) (lf 999920078253801626) (lf 1657386792662171728))) (node (node (node (lf 73735) (lf 3162383) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 125354526933016) (lf 129205167038635) (lf 129205167038635)) (lf 8486430125394151096454) (lf 7181459523)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (lf 5436465227) (lf 132506789388457)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487979) (lf 1540282755446358086) (lf 139104127639757)) (node (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (lf 4228358193) (lf 14832853197) (lf 203416228479026))) (node (node (node (lf 630801) (lf 3490077) (lf 630801) (lf 630801)) (node (lf 4094009381) (lf 128654135607336) (lf 4094009381) (lf 4094009381)) (lf 128107668906181) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 3391835) (lf 117108257235091) (lf 117108257235091)) (node (lf 837769598262853778) (lf 131955757547606) (lf 837769598262853778) (lf 837769598262853778)) (lf 14966972615) (lf 61030211084363)) (node (node (lf 85837127663781805736280084) (lf 3473791) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844221098) (lf 14564384969) (lf 62129856897071)) (node (node (lf 125905692598437) (lf 16107044871) (lf 125905692598437) (lf 125905692598437)) (lf 1017924579749298371) (lf 1826911) (lf 139104060407996))) (node (node (node (lf 385055) (lf 3457327) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 16912449588) (lf 3288719399) (lf 3288719399)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 100615985504407) (lf 3506533) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (lf 16174948553) (lf 131407411765419)) (node (node (lf 4228112407) (lf 13422362629) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 9150562459341049888920) (lf 132507192058031)) (node (node (lf 127005875314855) (lf 12482723857) (lf 127005875314855) (lf 127005875314855)) (lf 125908377182403) (lf 17114587343) (lf 2089213)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 16912449553) (lf 1400875) (lf 1400875)) (lf 98531217821735768159698950) (lf 1777873)) (node (node (lf 1712273) (lf 3162439) (lf 1712273) (lf 1712273)) (node (lf 62125695688745) (lf 128655343566906) (lf 62125695688745) (lf 62125695688745)) (lf 7315497029) (lf 132506789404901)) (node (node (lf 972865490711117960) (lf 3457393) (lf 972865490711117960) (lf 972865490711117960)) (lf 434201) (lf 121510599237829) (lf 68727060930637)) (node (node (lf 2885984291) (lf 17046683653) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 122060489179290) (lf 16175194349))) (node (node (node (lf 1122439) (lf 3293455) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 136349643374616) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 15772459235)) (node (node (lf 801725406134829203) (lf 3342673) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3557187603) (lf 119860995244116) (lf 3557187603) (lf 3557187603)) (lf 5302214727) (lf 136905372803273)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 139104127590605)) (node (node (lf 8338730055520019054755) (lf 14227767303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4765294659) (lf 139103053766869) (lf 3080313))) (node (node (node (lf 630829) (lf 3227941) (lf 630829) (lf 630829)) (node (lf 11611234469) (lf 139649252048936) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 1603340847750348836)) (node (node (lf 7822122132367603810436) (lf 3342685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661834789) (lf 125358956118106) (lf 33538661834789) (lf 33538661834789)) (lf 1712209) (lf 61030076801099)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 855786745484361882) (lf 119311441666201) (lf 61030076833871)) (node (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 46734412128323) (lf 69825364451359) (lf 210015244632126))) (node (node (node (lf 1695889) (lf 3424565) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 1612349146651181094)) (node (node (lf 118209782145171) (lf 3424615) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465887019174) (lf 138553901154406) (lf 104465887019174) (lf 104465887019174)) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 14362001413) (lf 12819112095) (lf 12819112095)) (lf 138551150198956) (lf 51133398278171) (lf 131407411994799)) (node (node (lf 127005875364007) (lf 14227767313) (lf 127005875364007) (lf 127005875364007)) (lf 125908377247941) (lf 122610245099679) (lf 2072825))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 14630920282) (lf 1384489) (lf 1384489)) (lf 8412670172896167501956) (lf 9371950412022486253726)) (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (lf 981897982156300482) (lf 128108608643271)) (node (node (lf 7896026205551489900678) (lf 3441003) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 450613) (lf 139653681234026) (lf 450613) (lf 450613)) (lf 6107586627) (lf 68727060930667)) (node (node (lf 14966579351) (lf 15301910628) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 12765570287955625000986) (lf 9372026984762366017742))) (node (node (node (lf 172037) (lf 3227913) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 10200973336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 6913040483)) (node (node (lf 5570207763) (lf 3408201) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 116561655005256) (lf 132503030849709) (lf 132503030849709)) (lf 15906480331) (lf 132506789404873)) (node (node (lf 50031738740763) (lf 3473779) (lf 50031738740763) (lf 50031738740763)) (lf 335897) (lf 120960776315028) (lf 110016824881924623630434348)) (node (node (lf 3422904355) (lf 10200743943) (lf 3422904355) (lf 3422904355)) (lf 140200551833775) (lf 68725718605901) (lf 16175145169))) (node (node (node (lf 79790579942186610048679940) (lf 3211543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 1477224663142154248) (lf 15504007331)) (node (node (lf 46732801122323) (lf 3490133) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 136353669906516) (lf 3959840787) (lf 3959840787)) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 118761685827734) (lf 9298240007368015970476)) (node (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (lf 97322144410151951708749891) (lf 16980353237) (lf 208915598770268))) (node (node (node (lf 1417373) (lf 3227943) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 14362001460) (lf 15906250925) (lf 15906250925)) (lf 58829979623499) (lf 130307766132901)) (node (node (lf 47830836387863) (lf 3342687) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (lf 12396716465226540220432) (lf 131407546245347)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 68723570860085) (lf 136903762026697) (lf 110620845065368920025317422)) (node (node (lf 56628540203047) (lf 10201735192) (lf 56628540203047) (lf 56628540203047)) (lf 55531042086981) (lf 14967070935) (lf 17114718431)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 15436226662) (lf 128104447402121) (lf 128104447402121)) (lf 47834058006599) (lf 1826977)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 1677910025) (lf 3309933) (lf 1677910025) (lf 1677910025)) (node (lf 450601) (lf 138555109113976) (lf 450601) (lf 450601)) (lf 51132995624981) (lf 59930565189709)) (node (node (lf 10625473221738958618640) (lf 15704563818) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8523341879) (lf 121510733373595) (lf 9372026984762097385646))) (node (node (node (lf 1220741) (lf 3260685) (lf 1220741) (lf 1220741)) (node (lf 129204361732267) (lf 116558433779736) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 7181492323)) (node (node (lf 3422773267) (lf 3195211) (lf 3422773267) (lf 3422773267)) (node (lf 1080961229026328720) (lf 126457259802696) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906611405) (lf 128108608430249)) (node (node (lf 102815008792731) (lf 3375481) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 1761367) (lf 139104127639781)) (node (node (lf 12013838499) (lf 425991) (lf 12013838499) (lf 12013838499)) (lf 1144019321196298398) (lf 12839352759550854397980) (lf 811091))) (node (node (node (lf 7379454313395251101828) (lf 3195163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315234859) (lf 119858042454056) (lf 7315234859) (lf 7315234859)) (lf 128107668906183) (lf 1876069)) (node (node (lf 83417800140907063963435012) (lf 3473751) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (lf 13893198023) (lf 9150666052578913616040)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 119311441764553) (lf 69826572574827)) (node (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (lf 13624729795) (lf 139103053717709) (lf 16980484317))) (node (node (node (lf 253969) (lf 3195179) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 15704342580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328513094859710530) (lf 1062977070778040484)) (node (node (lf 84022336846697872777953286) (lf 3391845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309031) (lf 131956697071716) (lf 4228309031) (lf 4228309031)) (lf 16174948559) (lf 130307900137643)) (node (node (lf 2080595991) (lf 12214902838) (lf 2080595991) (lf 2080595991)) (lf 8389107757) (lf 14564270233) (lf 132507192090799)) (node (node (lf 127004935774371) (lf 1187892) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 14967038159) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 16107315312) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 56630687948871) (lf 1810641)) (node (node (lf 1187977) (lf 3195205) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (lf 6241787981) (lf 1044962122311188646)) (node (node (lf 972865490711134356) (lf 3375473) (lf 972865490711134356) (lf 972865490711134356)) (lf 8120623145) (lf 1531270608053633044) (lf 68727060930661)) (node (node (lf 725166411895472272) (lf 16644087928) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705583) (lf 122060556427418) (lf 1657386792662171696))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 126454038577176) (lf 102816082649251) (lf 102816082649251)) (lf 8486466154191170060422) (lf 7181459491)) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 138551887888456) (lf 3691421747) (lf 3691421747)) (lf 5436465223) (lf 136904835899593)) (node (node (lf 120409073885339) (lf 3473785) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 12617996332616565440534) (lf 139104127639725)) (node (node (lf 15235080355) (lf 12483354682) (lf 15235080355) (lf 15235080355)) (lf 516145) (lf 16980353243) (lf 1859763))) (node (node (node (lf 368645) (lf 3178785) (lf 368645) (lf 368645)) (node (lf 7315234853) (lf 131952670539816) (lf 7315234853) (lf 7315234853)) (lf 128106595131529) (lf 1603340847750594628)) (node (node (lf 117108525670547) (lf 3490139) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074931) (lf 136353804124246) (lf 4094074931) (lf 4094074931)) (lf 16040714439) (lf 61030211084331)) (node (node (lf 10805813403) (lf 3506559) (lf 10805813403) (lf 10805813403)) (lf 855787295844221082) (lf 16711885015) (lf 69826572574799)) (node (node (lf 774711505958748292) (lf 16107233392) (lf 774711505958748292) (lf 774711505958748292)) (lf 1613893) (lf 52232909938767) (lf 2089087))) (node (node (node (lf 9961593105864873607174) (lf 3277107) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 17046683700) (lf 4228259887) (lf 4228259887)) (lf 129206509478091) (lf 1892455)) (node (node (lf 118208171548823) (lf 3539301) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841255) (lf 128658296356966) (lf 105015642841255) (lf 105015642841255)) (lf 8855378520966094717072) (lf 129207851638955)) (node (node (lf 6375596055) (lf 13422862408) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 1794139) (lf 140203907735727)) (node (node (lf 100617059360931) (lf 12483436602) (lf 100617059360931) (lf 100617059360931)) (lf 117111747322053) (lf 17114587295) (lf 17114800369)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 16912621692) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 1777825)) (node (node (lf 1204243) (lf 3211591) (lf 1204243) (lf 1204243)) (node (lf 7583703087) (lf 131953878499386) (lf 7583703087) (lf 7583703087)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 991285) (lf 119311307415701) (lf 68727060930605)) (node (node (lf 3422855203) (lf 17046741118) (lf 3422855203) (lf 3422855203)) (lf 105015911309471) (lf 1810525) (lf 16175194345))) (node (node (node (lf 1237127) (lf 3326223) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 138548666662936) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 15369789635)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 125358553464916) (lf 3959873587) (lf 3959873587)) (lf 6375989323) (lf 136905372803241)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 139104127590573)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 121510733455517) (lf 16712016089))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992683) (lf 12214255668) (lf 12684992683) (lf 12684992683)) (lf 8560262138234951729288) (lf 130307766132963)) (node (node (lf 954848892909928580) (lf 3162463) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661834773) (lf 126458467762266) (lf 33538661834773) (lf 33538661834773)) (lf 62127843434573) (lf 61030076801067)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 136903762043033) (lf 69826438324303)) (node (node (lf 56627600613411) (lf 16912539772) (lf 56627600613411) (lf 56627600613411)) (lf 55531042021443) (lf 69825364418639) (lf 210015244501054))) (node (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 117659958689846) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 1612345298024710182)) (node (node (lf 118209782210711) (lf 3457383) (lf 118209782210711) (lf 118209782210711)) (node (lf 104465887019158) (lf 139653412798566) (lf 104465887019158) (lf 104465887019158)) (lf 5704933395) (lf 1062978719843958954)) (node (node (lf 10671579287) (lf 14362386518) (lf 10671579287) (lf 10671579287)) (lf 138551150198940) (lf 52232909905995) (lf 140203773485263)) (node (node (lf 6715398561535624495238) (lf 14228267092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7822338331541218279556) (lf 140202699612367) (lf 2072817))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 15301640209) (lf 26940786663461) (lf 26940786663461)) (lf 1630279) (lf 1827037)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (lf 1053955576194228418) (lf 128108608643239)) (node (node (lf 7896026205551422750854) (lf 3457387) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421737) (lf 136355548954736) (lf 3691421737) (lf 3691421737)) (lf 6107586579) (lf 62129722712141)) (node (node (lf 14966841503) (lf 15435874309) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 12765561280206010400794) (lf 9372026984762366017710))) (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 100065759117336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 7181475939)) (node (node (lf 1812127763) (lf 3457353) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 117661166649416) (lf 132503030849705) (lf 132503030849705)) (lf 14027432133) (lf 132506789404841)) (node (node (lf 50031738707987) (lf 3506547) (lf 50031738707987) (lf 50031738707987)) (lf 991273) (lf 118761551593620) (lf 132507057873125)) (node (node (lf 6644129827) (lf 10201653272) (lf 6644129827) (lf 6644129827)) (lf 140200551833759) (lf 68725718605853) (lf 16175145137))) (node (node (node (lf 110512261243017) (lf 3227927) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 109962437656616) (lf 3288703019) (lf 3288703019)) (lf 1477224663142137864) (lf 15772442819)) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (node (lf 92484965266054652776169490) (lf 138552693194836) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 2214830107) (lf 3506557) (lf 2214830107) (lf 2214830107)) (lf 103916399648923) (lf 999917878962077846) (lf 9298240007367613317292)) (node (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 14832803997) (lf 208915598770236))) (node (node (node (lf 1679517) (lf 3309863) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 14630469684) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464594523139899412) (lf 139652607492186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 425989) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 119311307448473) (lf 132507192090855)) (node (node (lf 88858040197222780681601030) (lf 11274616849) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926090784102505085681668) (lf 14967070927) (lf 17114718399)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 15704342545) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 14832836817)) (node (node (lf 270353) (lf 3359043) (lf 270353) (lf 270353)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (lf 6241755211) (lf 131407143297191)) (node (node (lf 119307280507017) (lf 3342701) (lf 119307280507017) (lf 119307280507017)) (node (lf 450585) (lf 139654620758136) (lf 450585) (lf 450585)) (lf 51132995510293) (lf 59930565189677)) (node (node (lf 10805829789) (lf 16107044869) (lf 10805829789) (lf 10805829789)) (lf 8523341871) (lf 122610245001371) (lf 1974385))) (node (node (node (lf 1351813) (lf 3293453) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 5570256915) (lf 3244363) (lf 5570256915) (lf 5570256915)) (node (lf 1080961229026295952) (lf 128656283091016) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 120407194837147) (lf 3408249) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399027) (lf 52232641470535) (lf 130307900350669)) (node (node (lf 15235063971) (lf 1105972) (lf 15235063971) (lf 15235063971)) (lf 1144019321196232862) (lf 12839492372788972978204) (lf 811059))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 128106595147913) (lf 59930162520133)) (node (node (lf 83418980732527781374738436) (lf 3490135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (lf 14966972619) (lf 1925227)) (node (node (lf 6241361941) (lf 3408255) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 136903762043093) (lf 69826572574823)) (node (node (lf 125905424130211) (lf 15704342535) (lf 125905424130211) (lf 125905424130211)) (lf 15235342531) (lf 139103053717661) (lf 16980484285))) (node (node (node (lf 385041) (lf 3244331) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 16107044916) (lf 1433647) (lf 1433647)) (lf 12175328519692063703115) (lf 1044961022799544484)) (node (node (lf 100615582834835) (lf 3424613) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680295) (lf 136354743648356) (lf 34638307680295) (lf 34638307680295)) (lf 14027432137) (lf 131407411962059)) (node (node (lf 4228112411) (lf 12482723845) (lf 4228112411) (lf 4228112411)) (lf 8389107741) (lf 16711884953) (lf 140203907735783)) (node (node (lf 100617059377319) (lf 12214255633) (lf 100617059377319) (lf 100617059377319)) (lf 117111747289283) (lf 17114587351) (lf 17114833145)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957384) (lf 16643981329) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 98530627489893313900199942) (lf 14832771233)) (node (node (lf 1319057) (lf 3227973) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 972861642219094152) (lf 3408241) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120623129) (lf 12544200348022960848916) (lf 62129722662989)) (node (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 999920078253801626) (lf 13577312605488510795824))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 128653061865496) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489772093574) (lf 106993846205060452603936802)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 139651399532616) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 136904835899561)) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 132507057823949)) (node (node (lf 12013887651) (lf 13422362631) (lf 12013887651) (lf 12013887651)) (lf 1441185969645944864) (lf 14832853149) (lf 1851570))) (node (node (node (lf 368669) (lf 3277089) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 136350717116456) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769540) (lf 1603340847750594596)) (node (node (lf 117108525703317) (lf 3195229) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187621) (lf 138552827412566) (lf 3557187621) (lf 3557187621)) (lf 16040845519) (lf 59930565173323)) (node (node (lf 10537361557) (lf 3539327) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 14564384921) (lf 69826572574767)) (node (node (lf 1026913085091496068) (lf 16643981319) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 46734143692867) (lf 69825364451415) (lf 69826438225983))) (node (node (node (lf 1302673) (lf 3375413) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 118209782161559) (lf 3359079) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 131956831289446) (lf 105015642841239) (lf 105015642841239)) (lf 5839167571) (lf 1071986469458690250)) (node (node (lf 6375858207) (lf 14227767301) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 52233044189259) (lf 140203773485287)) (node (node (lf 127005338427555) (lf 13422362641) (lf 127005338427555) (lf 127005338427555)) (lf 125907840344261) (lf 122610245099727) (lf 2089209)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 32438747488291) (lf 17046683665) (lf 32438747488291) (lf 32438747488291)) (lf 118210990497987) (lf 1712289)) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (node (lf 7583703085) (lf 136351925076026) (lf 7583703085) (lf 7583703085)) (lf 14027432139) (lf 128108608659657)) (node (node (lf 32437673631771) (lf 3359091) (lf 32437673631771) (lf 32437673631771)) (lf 3557105689) (lf 121510330671253) (lf 68726792429645)) (node (node (lf 6644080675) (lf 1187847) (lf 6644080675) (lf 6644080675)) (lf 140200551866551) (lf 51133398294605) (lf 132507192074417))) (node (node (node (lf 1368199) (lf 3178773) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438178) (lf 139648178307096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 15369789603)) (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691405347) (lf 126458065109076) (lf 3691405347) (lf 3691405347)) (lf 6375989319) (lf 132506789159081)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 122609976533143) (lf 9298240007368016167116)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 5570601027) (lf 139103053766861) (lf 16712007896))) (node (node (node (lf 1286289) (lf 3326245) (lf 1286289) (lf 1286289)) (node (lf 15906218155) (lf 12482723892) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769480) (lf 128108474425541)) (node (node (lf 954848893111279748) (lf 3211615) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 29140480991253) (lf 128657491050586) (lf 29140480991253) (lf 29140480991253)) (lf 62127843434569) (lf 13355938164705535475786)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 4094124085) (lf 14564368585) (lf 69826438324271)) (node (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 69825364418591) (lf 1720444884026638398))) (node (node (node (lf 1433735) (lf 3359035) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 119858981978166) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 1612349146650951718)) (node (node (lf 6715326495144419672198) (lf 3506535) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617260679318) (lf 131957099724906) (lf 100617260679318) (lf 100617260679318)) (lf 6107619411) (lf 1071985919098699946)) (node (node (lf 12819095707) (lf 14630469637) (lf 12819095707) (lf 12819095707)) (lf 1135011022429847708) (lf 52232909840411) (lf 140203773485231)) (node (node (lf 8486285992611741450374) (lf 14362001425) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412634141899923931268) (lf 140202699612319) (lf 2040049))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 15302008932) (lf 3288670247) (lf 3288670247)) (lf 47833655337027) (lf 1827033)) (node (node (lf 927837191354318982) (lf 3375425) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (lf 1053962173398212802) (lf 131407277777095)) (node (node (lf 1253401) (lf 3178861) (lf 1253401) (lf 1253401)) (node (lf 3691421721) (lf 138554572243056) (lf 3691421721) (lf 3691421721)) (lf 1744981) (lf 62129722712109)) (node (node (lf 8191210140627843104918) (lf 15436128358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 12765570287405265141786) (lf 8855513644349823500462))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 96218878664867) (lf 102264782405656) (lf 96218878664867) (lf 96218878664867)) (lf 118211393151171) (lf 6778806339)) (node (node (lf 3422740499) (lf 3490121) (lf 3422740499) (lf 3422740499)) (node (lf 132503030833321) (lf 119860189937736) (lf 132503030833321) (lf 132503030833321)) (lf 14832738501) (lf 136904835915977)) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 991257) (lf 120960574849172) (lf 132507057873101)) (node (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 860289795624386718) (lf 68725718556749) (lf 132506789224625))) (node (node (node (lf 6198790635083801870468) (lf 3277079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020251173) (lf 116559507521576) (lf 3020251173) (lf 3020251173)) (lf 128106595147973) (lf 15772442787)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 139652204838996) (lf 12550856883) (lf 12550856883)) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 122060220711062) (lf 1957999)) (node (node (lf 88253503491431971867082756) (lf 15301927012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13624713411) (lf 16980353229) (lf 208915598639164))) (node (node (node (lf 1679533) (lf 3326247) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 15301640244) (lf 15906218149) (lf 15906218149)) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 47832446984211) (lf 3228003) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (lf 14027448525) (lf 131407546245291)) (node (node (lf 1302559) (lf 1089588) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 136903762026649) (lf 140203907735787)) (node (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 17114587355) (lf 17114587327)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 15704662122) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630687899719) (lf 1810649)) (node (node (lf 401425) (lf 3391811) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (lf 7315497035) (lf 1071984270166999238)) (node (node (lf 88520954912905) (lf 3162479) (lf 88520954912905) (lf 88520954912905)) (node (lf 991287) (lf 139654889193596) (lf 991287) (lf 991287)) (lf 1531274456545771588) (lf 68726792478797)) (node (node (lf 10805829785) (lf 16107217008) (lf 10805829785) (lf 10805829785)) (lf 8523341855) (lf 122060556427466) (lf 62129856946257))) (node (node (node (lf 1613957) (lf 3326221) (lf 1613957) (lf 1613957)) (node (lf 129204227498147) (lf 119856968712216) (lf 129204227498147) (lf 129204227498147)) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (node (lf 1080961228892078224) (lf 131954818023496) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1695823) (lf 132506789388489)) (node (node (lf 102814874558611) (lf 3424633) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399019) (lf 47834326425623) (lf 130307900350637)) (node (node (lf 11476983971) (lf 12214919222) (lf 11476983971) (lf 11476983971)) (lf 1144019320927797406) (lf 14832853205) (lf 679987))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 59930162520101)) (node (node (lf 86321931657363) (lf 3359067) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824083) (lf 128657222615126) (lf 12550824083) (lf 12550824083)) (lf 16040714443) (lf 61030211084387)) (node (node (lf 6241624093) (lf 3441023) (lf 6241624093) (lf 6241624093)) (lf 102816351084699) (lf 119311441764505) (lf 62129856897103)) (node (node (lf 125905692565667) (lf 15704580202) (lf 125905692565667) (lf 125905692565667)) (lf 15235375299) (lf 9298154428528259072156) (lf 16980353213))) (node (node (node (lf 647185) (lf 3309867) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 16643981364) (lf 3288719403) (lf 3288719403)) (lf 113813212455107) (lf 1062975421309026468)) (node (node (lf 118207768879251) (lf 3457381) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307680279) (lf 138553766936676) (lf 34638307680279) (lf 34638307680279)) (lf 16174948557) (lf 131407411962027)) (node (node (lf 6375596059) (lf 12483338298) (lf 6375596059) (lf 6375596059)) (lf 68723570810925) (lf 136903761928345) (lf 132507192058063)) (node (node (lf 127005338443943) (lf 12215001142) (lf 127005338443943) (lf 127005338443943)) (lf 125907840311491) (lf 14967038111) (lf 17114833137)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1044931881915941000) (lf 16644186232) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 98531217785703672605851654) (lf 1810593)) (node (node (lf 1450129) (lf 3342661) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (lf 6241755205) (lf 1071983720075411622)) (node (node (lf 972865490711134344) (lf 3441009) (lf 972865490711134344) (lf 972865490711134344)) (lf 434217) (lf 1531274456545656852) (lf 62129722662957)) (node (node (lf 2617548835) (lf 16912523388) (lf 2617548835) (lf 2617548835)) (lf 69823216672815) (lf 120960977551514) (lf 1657386792661942320))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 131951596797976) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 15504023779)) (node (node (lf 12013756563) (lf 3244369) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 117661971955796) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 128108474212521)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 132507057823917)) (node (node (lf 15235113123) (lf 13422878792) (lf 15235113123) (lf 15235113123)) (lf 1597507) (lf 121510733455565) (lf 2039929))) (node (node (node (lf 630813) (lf 3178789) (lf 630813) (lf 630813)) (node (lf 11879686315) (lf 138549740404776) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 1603336999258325028)) (node (node (lf 702645114753925252) (lf 3277149) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3557187605) (lf 139652339056726) (lf 3557187605) (lf 3557187605)) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 12684861595) (lf 1105925) (lf 12684861595) (lf 12684861595)) (lf 846779546229620890) (lf 136903762043081) (lf 69826438324327)) (node (node (lf 1026915284114751620) (lf 16644104312) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530236715075) (lf 69825364451407) (lf 210015244632158))) (node (node (node (lf 1433745) (lf 3391797) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 1612349146651181126)) (node (node (lf 100615985488019) (lf 3408231) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 136354877866086) (lf 105015642742935) (lf 105015642742935)) (lf 6107603027) (lf 1071986469458690218)) (node (node (lf 10805829787) (lf 14228168788) (lf 10805829787) (lf 10805829787)) (lf 103916332482716) (lf 52233044189211) (lf 131407411994831)) (node (node (lf 127005875298467) (lf 13422960712) (lf 127005875298467) (lf 127005875298467)) (lf 125908377215173) (lf 140202699612375) (lf 2089201)))) (node (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 17046839422) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 999920078052524192)) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (node (lf 7583703081) (lf 138550948364346) (lf 7583703081) (lf 7583703081)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 50031738724379) (lf 3391859) (lf 50031738724379) (lf 50031738724379)) (lf 8120606761) (lf 120960776315076) (lf 68726792429613)) (node (node (lf 2886000675) (lf 1105937) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 68725718605909) (lf 16175194321))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 11274715176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 15772475619)) (node (node (lf 46730922074131) (lf 3424597) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691405331) (lf 128657088397396) (lf 3691405331) (lf 3691405331)) (lf 7449731143) (lf 136904835670185)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 122060287959238) (lf 9298240007368016167084)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 5033746499) (lf 139103053766813) (lf 2072701))) (node (node (node (lf 1417361) (lf 3162407) (lf 1417361) (lf 1417361)) (node (lf 11879686309) (lf 13422362676) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443753096) (lf 130307497681093)) (node (node (lf 1237015) (lf 3277151) (lf 1237015) (lf 1237015)) (node (lf 4094074917) (lf 131956025983066) (lf 4094074917) (lf 4094074917)) (lf 62127843418185) (lf 13355938164705535475754)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 16711885013) (lf 69826438291535)) (node (node (lf 56628540153895) (lf 17046757502) (lf 56628540153895) (lf 56628540153895)) (lf 55530505183301) (lf 12913148743045081579550) (lf 1720444884026638398))) (node (node (node (lf 1695879) (lf 3391803) (lf 1695879) (lf 1695879)) (node (lf 91277957943850287122169894) (lf 125356540198966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 7895918115861830975622) (lf 3359083) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104465886920854) (lf 136355146301546) (lf 104465886920854) (lf 104465886920854)) (lf 5839151171) (lf 1941613)) (node (node (lf 14966579355) (lf 14630821978) (lf 14966579355) (lf 14966579355)) (lf 138551150084252) (lf 50033349713947) (lf 140203773452495)) (node (node (lf 8486322021408760414342) (lf 14362484822) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8412670170696942895236) (lf 140202699579599) (lf 139654890193136))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30143eb4cef8c4a1952676c69f0cd120d641a807299d7103c29b4ce98d3219a2673c6b113cd0c56194831513cd339638187c299c7006409d8c7099c3115c4fb4cdd96ca1b7a409c81319b9337e2408b43069e166266ec93d0f85336e2cd87c699b30d8c3e34cd796f624ea66ac79119a72524668c94b1225333e3c586f4999b27bc50f8c071997252440ec81d127633263e3836913d5331e60687c6998b30343eb4cc38e9a330661287d6997f31ec3a68a0f1696282a64ac0950126325265ec749197718ac33b4c7f880a31fa65cc09501260c3c19389ef13c603d42a78116996f323c3da4cb583862dda377c6ef06b12ede40e8381176d2f7e4f98bdf13dd32ce1a989f299631d1c3eb4caf8e9a1f5a40ac8f9102a253c3eb4cad840a1e4a655c69b0f1532a637f8652994f2dec45d4ca5903a25246034ca3884a1a9c2ab845c9943155c3de4c9f83be19e25d1c1df0f6219e45d1891e993b253c64dc93111f11b66467891d129216043d887d708c2188436c87470dea283a64cca0b141e325e31f86f4992b03d408b40d980ba257407a80f901b1324e18789ee99230d7419b4c8f802e00643244c8d918e24fc48f4b5f934225743208b5e9917025404983271913045c4f14c87980624aa642c81d118a14d2641c29f0f25320627a850e98ff1d1c33b4c7d812e024c61a4c7b8e961f5a63cc5b90b1d31de6168b78989713d42884315812e024c18a8c4a98eb30b432a4c7383ee1a5a638c4850b31222662283e11735206e40d888898df103c636c7570ced2c6658c88ec98d7103c33d4c698eae19e2633c3df0ca531960e189ea98c70ca44f14c618ff6284a62fc7090f8931760ef867a8e17189438583e30ca5316e3128c598e02194a62bc00910c2201649c8804904f209c0394c5581ca14da629c1d9041d314637086df091e11a2627c75718292ec60638bb0989b1c046224825904a016a625c21503e227ba624c4f5188f031c2884c4587c2194a621c3e1185a194a620c813127a2c9a5a2cb9b0ca5200e4018b44987f103c2984c3d928a20642884c3b86d21f1a61cc703186f1f0c614cc2912792e661f086531732143a3eec3890fb922a649b88a886f70f1c24f840086f30dec0318378986b07c410a4c338ee207d43484c1d885a307247fc4a707f51f2625384008b7b16fc2de457b8f9224ec40e88ff123a1b742bd87b09863108c3474c2f8a9e150a616c1e30f7130ae0f482fc917b25d45da88bd1853204c613c92d0f7130964a78c2397861ee2452c91b114930865ca87b8983f24cc3dc4c1d8ede1a3a60dc6ff0cd130661fb8528982f2e5c4964c1587161f62609c63f0d1d30460ec82fc981f1f0c606cb911275302e2ad87bc91871d344614c09822e182c2a04c0787161f6a602cb830a61232649888c89807252c4624c018ada1ef25ffcb7b11d123be5ff8984902f23bc3ec881712a12ffe5f1898097fb18ac5fdc40f0ced2fe631c87b4979b12d45e648db926e236a41dc8e3102301cc408883a97ef0d8c19b4bf597ca1f5a5f9c7b30ded2fc609d859897df0c644b24bed878a10c25f5c75f0fad2fa609d835897cf1cd40344be5972223a25f1c027004a2e1a5f0c3f70cd12f7e163835297bb2c6445f4bdb8e9a2f66311867697af188c33d4bd58c461d3433c4bd383e21a425e8c4250d1d2f3e1478086979b12dc3eb4877927e21da5e5c5e30a8123ae49f88ea97931d343ec4bc78eae19fa5e2c3f30a3d2f0e40a892e909324dc4244bc18d7e1ef25dfc7db09821f62425c93910952ef63898b76977714c425f87d697731d4c3eb4bb792921f6a5dac02700462ec25d9c93311f619e25d8c4f50a252ebe1af87c6975b17d423f85989757178c2c9473b8e7601a25d4c5d10fad2e9e49f893c96fb009c0118b7c974b154c3de4ba3902623da5d0c5f90a8d2e7e2d7859290f7206c43d48c3903a25243ec48199032230a5cec6571737144c5ccc8ef123623025cbc93f11792e563ec8b9392562e464a58948971f19dc5c6cb7b12552e2e2fb85469713103433b4b878c46195a431c92910c521f640e887c970b0fdc22f48a79032229a5c1c8c91262253a5c0c4250d252276494889c96ff101433b4b7d89ee144a5bdc94b11e92de61f0865696ef188c32a4b758a9a1502137c26f04452dce336866b09521cdc0344b718cda19ac25483fa96c3134c5b04b6f8f02134c0434b6d84721bf25b5c6250e021b7a5b4c1eb0d521a4a5b3c6250e121b725b2c93b16c7252c47f4b618526021a5afc64300392d76251825d00d12d6e251859696b30d142c94b578c7a1ed20f1c8eb127e24b2074c0e901ce078a47dc91b11f52d561d086010fd52d4e1a981850b252d4609d8592969f101426b4b4d902e23ba5a5c63f0f692ce600481c5167116f62de806896930dd459948338dee1bf413484a300d1209e419880780b6201c4134b478e9219e25a2c80100112d0e32284810df52d06322864700392cfe0618b3d81922cee0048b3980b6200449b8824966f231440e8b3592561ee2599c7330e6201a2598c47f165f17ec2c74b2d8f662c4a595c3910fb12ca63898b2786d21f12592c4250a7d2c8e20d8b2188f60f420f1c1e103c62c7e0048073100a24e44194b1d906601ca58dc7c3163320544a04b1787920f1c37a4b1581ea150a589c1f10d252c46187831b14b5) (ReplayFast.packedGroup 6 0x74a6b4c02b1ad1323624f8c8c86f700bc1bd4d9f8d6a1ef2400c6230c5a18bc00481c9100224dc42b425784ae0aaa6cec2c71a91366e033837e9b3311fc2c74d9788fe1bea6caccd30fb1364e23f86f49b2310ec3c84d8f88fe18fc3bb86f49b1b011422e4d8b88fe135a482c91b120936262e8861e9b0f154429f4d85808a046243cc93110f1360e27e8c049b03175455c4901927e24026bfc229052935f6393872900d135ee1188350906320c40394d7988e61bd26bbc4a70cdd20b602d88e1105935d62ea84fd0a6135ce3d586529ae3058430f4d6f8e061f126b6c4050a7d352e6a58790900b20140044d6b880a1f5c2e8854697e72fcc1a8489592522252449c939112535a6058815501b5359e0d481d69acb06c40d783509ac7334c3c94d6181ca28aa6afcc0d0f8924f61ad893f127a1f120f0c1e10c5e19e26aec7570fad356e11c83509ab317446604d5787d619a26aac5f70fd5354e5c687b89a9f353c33b4cd18e261f1247accd111e9354627e8ab89a9f1eac29b4d4d8f26352e3e28ba712292f9e1fa866890670d641a8815710651cfe39b8be68e7b1cf4033873e913324dc44c4d4983e20be26a3c1f70601351603280630e810eae0c0818516e90ea61d580810751350e20787b9190e14e26a0c5dd0fb534fe3d68d130fb1345633e88f99a2a23e22e6c5cd0b9601a22e4c5c70b9201a269ec06500ce0dda69dc185075934e61af8a9896e32dc4017866c9733188c5cc491f923e1ec269bc1cd0cd52f3e01e8bce9a6b0ad41598a749a5b15342914d1f93ae021a664c1810a8d324e311862515e520c649b8830991b0f1c2424bff8cee2ffc32942f18f62323429840d994160ccc50d82f1142e281c64980d90b3616bc4fd84f50f7233fc49683e1127e27dc49e87c30e26284c3518cc8921f24dc4874ce180e603ac41b8911108d2c6e1ce830085e30ccc17849498e121f0a476c6ff0f850bc606c85af05e123163298b1b11d9207604c8093080a103c67042f1943627ec6498d2d141614ac04c8093134201e42cd860f0fea1ff450f8a1305e227dc40e8a070c461c4c68f87c3080a250422b893107a623b4329481d8d66117c22e83eb086d0bc66968a0b143e284c3a68c9309ea166c207881d118a23d44a485370cfa1f6406f81d905e20e041c489ef13e60b1c1804d338ad21ef2696cd2d1a63183c3de4d2b8e2634aa45fc931117d34be1a787b49a5b0364649859b0d361a843538a07142627dc1998a1b0e2616bc4fd84f51a570f84694c50f163622fa409c79110262452693c2c70f69349649888ec9a27344c4a84c958de61662649cc9313de0c0c4f54c9393fe324c50b8553192a348e4f1831913d5347e3898bdb19ae1f0a649c9ff1a3e324a690c54b1649347e302860f0a8203d468ec32713c52d0603b805f12ba26845a04d1b8b5e036268cc62b0eae327a68bc60f0a813456498894f0fb1344e47d867698e3006405a8c709a231bcc1ac4b41836e2d0411e4d0f816e04f2686c07500ba0b1c165813c9a17006421580fd0a8d342631187131889322e3a386f6925f0f8428b437d8f7224bc498894f18290cce2d980d9812a024c02e80610b36280c307837d0b9e1fc43fc87cf0f96287c50b833313fe0c9c4f1830f1916046406c89ee86fb170c1be4d07881e341629886771a0723ec4654cfd8132024c4d0807908ba117c1f4843699332e4c3eb437d86fa281c3078a030c0a166c50d8cfd14261c4c3e18941126223e46818a170fea326450f89ff0a7e1ef42028bdb14161aa44f3831713d5340e1be8a0719fa284c50d859b0e2630da67ec7fd18c1333608889e29993026404b86ff0e121ea43b28a0e993313f450d8a0700be01843fe87f514261d1450f87130baa1f0c49d894b119e25242c087d718f611843a3874d19311b660f5869086fb017403086d90b9e0df46648a1f0fea3332664c60f0db2017403085cf14360df4302859b1992333665c8a1699931ff429f84051991332e3a387d89993284c66689f31992284c49d894b129233f41c58cca99fb284c4f782c719f6282c67e8bf9141d33f63a68941126223e465d4cfb858e33e631b87b4999b0e245d7893b12962524665c7d90e9a282c65fc69b0f790df61be8cb3943e1fd4630ccfb142d0df650186d90b3631841ad89ff0baa1f4c50d805f00ba1f1c4a0893b1262252c49789490fae1ee450b87fd14260df466682c7197d31864ff8a030baa1b6450d859b199631825efc38107160e245ef4c6180ee01d402f805d0fb6301c1c0838913de27cc163835106a604fc00b8bf904791b6636c8c6086671ee42ea84fd125a24bc495893f1262252c468894f06651b663f887f9142e1f2c3e78cf90c1e280c302859b143e170c4fd84f70f7224b4497892b127e24c44a588d1129e0ccc2ea89ff19661f641c086d8996701e4030874b0e9a283c50586390dea120c215853e8db301d402e838b071227bc4f982c706a604fc05a854086671b642c187db0562046c1c0833319652e1604c80931709246648d891899f333e43fc8a1699f31fec67e87cb19f1340608c89e299fb01dc03c86390c6e1e1a67cca030b3633e450585c313f613dc67e83d319ff1ee460b850e99fb19a434f832513cd33ee18d89ea99f31fec03b80790ce61fc43c54cf787121f6267ac70119dd33ce3a6840f19e3)) (q (ReplayFast.packedGroup 6 0x2a40754e3596321f12719c09d0a0214d2718c75715ed38be07a82fb185e0bfc16482cb0a3e0f1401e4e2d8dae0892715c3f70ce138a61fb851e9c4f140405285349c4b0fc428f4e2381860b92710c0c905c9387e27d80c30a21387647d88389777176c5dd4e1b897e14c270cc5db180a2faa1ecc83107b22c7270bc62514d53856536874d14d1384e535874b14d90f6641283d91009384631486271009383e27c84fb1009383631c866a9c1706bc11d4e0989ea2b5a703c3831515381616482cb1235380e2ac84250a85380608d859287b313e41ec850e9bff030c2894dfd87c219626fdcaeb0e962ba26fcc647045e1bda6fbc4f50a6937d627a88709be70054008803c9be318e4397866e9bdf18dc34c866a9bdb070c32c4deb960e1d3457c4de9899a32326f3cde1066d379613281d29bc7189c2354db58b3a36d26f0c88312a9377e27c84fb1005141628288089bbb28244e488269bb7153c6ecc0f50a81375e0ee81db163d3756336866904ce074a6e9c0f505f5374614f87969b9f22a44124b7183f6006c0d38b709b9b2e0c3eb4dcb8c56341a6e4c62b0eae23344a687d69b8f134c2174dc581aa14a26e1c3f107a1370631b866885330a643cb4dbf872a0e4c4134dbd8f660bea501c1251675221650180150022004c4424dbb856a23326d9cdb3024d36e616481fc9b6f23344a64db587c6143a6d9c84b163936c6192831b147d36be6d78313063e296a6d7ca3f061229026d6c22b0df136ae2ff8601002936a626384d108b9369e11c88329b4b2a0c3848a7e9b471cfc03483f90cdd368614682910371359e0fa86969a8f08e46be86f69a1735f437a4c69810a133437e89290475277e01f803b0a85276e268843493af18ac63449b39366274e1c487da937f26fc4e7cb030e122bc24e5cb0316122bec4e3c7490db9270e0bf813c937f2c0c4d68af09377324c4dbc7090ca526ce6038a74935f244446a89ad8c4a194a4c7c98f15fa1c2457549a987221f6a4d2c79b0f421bd24d0c6450f69267e1f48456932f1904347404b8126012a4c9c99314820c34510499386460c2c512498f8e061c4c574498b827a165a4c3c6450c8e00720b0c52502c2147a4bfc0f905f525ee1e383ed12b925de66c87c30e26299a4b9c2d1007600f417f496f80ca04f24b5c03f007a1a5a4aec6f512521d124adc66f124f06a449349578c721bdc33581b5124d252e2b1893f8d4e1ef249cc48107a124de2b189318d661ef2494c6f504ba1bf2493c25903a500764c7801c924b25ec49b492392ee24c2490c96b1251247e4cb8926923b264c492491b9336248a488c98b124123fe4b9891e91cf259c48e48e592be246a470c987122123564c188e691a7258c47248d192de2382442c97f11a9095e4ae88d28073256c4684029805200e200fc01f110900b601688fe810f0a0412b404b8052012a023c029008d012601480488043022c0188020802b005404340138026021a008c011010d00764e9801c926f26fc00e493193760072494c9af0039249e4ed801c924b275c00e492393be0072490c9cf0039247e4db801c923b26b400e491b934a0072488c9cb0039239e4e3801c91cb26a400e48e19366007246ac9c30039234e4d0801c91a3267c00e407d80fa007203dc07b003900fe01f801c807b00f400e403980720072442c957003901fe03f801c807700ec00e405b910a016a004c88500112176442885c90cf2214433407391c201ca406c8e1101922be47088ae90572444415480f9222203a405c911101518d64948634901324a4404485992522162422c929108920fe494883e904724a441148cf92722352455c939115521ae49c886a90d324dc434485f926e217a438c93110e120de4988836919b24fc48f43c3927e0f0a448c93f11a121fe49f887e90a3252c428482f929620ba445c94b119d220e445888282a323940a8488f91ca234a446c8e5119909fe48d827e8f63249c3d84873924a1ec2438c9210f61214648e87b09073248c3d8463591ce18d21e1c88f078520de44883c2905f22341e142c590e60b1213fc87104fd0546428815080e720e4039482b906e01ca02dc82f00b520a6414805a901f20ac02d4009901e0022406c80d0011202e4058008901320240044b6d8c8e2db25ffc62317fd03a601980e8996f02dc65b4c7d802a342a400c025100130ce3a48bfc978f18ac5e34bed8592351a5b7c64318652da601f8b6e831702340c540cd804603320e3c025038d072601281c881d700cc07541e5806a079220ac0370829106601b8418882f00dc20b43e7804e0f9a1f2c02707c9138604884e08087190c5b440218042010a271c09109c5032e01180ca91ff09646b34257812e095a3e4c03f17d900be01788fe89e71aa463e4437805e1f2221ac03f086d10be01f842e886700fc2194431807e10d21ffc03f08610abe01783fe809700e402540d7813213ca015c02b01ad036e01580da8553025c15442ad812e0ab2137c097055d064e04a8192808f00e4023404980720122122c24504dd2d8601f8b6081fb00ec07e40ff807603fa081c03b0205040601d8100840300f410041fb807a07ea082c03b02090fee01783fa81bb00ac06e42ab812e0aaa0ffc03d03fd07f601e81fc880300bc20043fd805e0ff2201c02f0805075e01681d683ab00b40ea41d3805a) (q (ReplayFast.packedGroup 6 0x224e75e86528a5b18a415b8870882b06fc59c43e586de0ee638f87c4876318a415b88cc85db1c4c311874d195a1f64176867711ee326c5d389170f8a0ec43c942ed8e9a32b43ec8eef07021f5c3118713006e364425e8ef1122e24546928c9b174e2ddc3298be317aa1f0c3e283b903b2125c0a782511dea0f9444d84150a5a0bb21f2c49703b2065c1c08893100a0f9427d82ed90e20ac417682f913d93bd601b8ef69de31d3465687d7097a364401b87d91dde05d431187131d761e4441888b31de2194c5a689430f86124c2704ef1897a12442704cad8e9a188c389894f129a25446928c9b174e24645bb865317c62f5465687c30f8a3aec1288197092e053c416885b164e071a6c8c74d0c461c4c77887d7129e254469289191b22194a778c40f0e9a3bd43a687131df21e4c7788be311d22d345c889430fb20ec43e24ef9806e1d343118713122e24544898d25174e2e445bb865317c61f0c3e287d904a20f7c0a78eef1def201c7724ef58c461c4c75d89fd122e24546928ba70ca634243e183d313f2166c779c5490a3d3bc601b874d0c461c4c3c8879309be10ec32988e9169a2e444a187d90f861f147778ee5029e093c4034eef8e9a1c4c13c827317aa3bb647a87929dd717fc3bf87ea9dd305ec07e4ee78c82190c4884ee5897a05d458e4ee383e2084a770c6b7008a116a5a3c62b168d198e331866509593b7e0098015007539ae203840b1cd53b762eb8bea9db71d943484ed98a8613443e44ed787a6147a761c091011611144fa4c278bae1f5a4aac5d515950f0627b8582843b02bc01541a5856a3b0c1b1831713ca25844d38a53071206941e089550f722954613856d0aa615a43ed8eb90fb22efc5108a49148a17742ea874b018e01cc10e886f128224ec43c887d05ca3a164ab833492ab0d8c15a892d12562f0c5d38b9119b23a743ed85a70b52201c4aa43c1948e15842af8a21064229520d2c9a712c227941b182b5034a36c452a8c270fb63ae43ec8bbf0e8e1d2c3a68a51149e0f044a0893b10f221f419a833702de20ac0398b1d109e21bc4ab82e506c2030c09484f710e2384465f8a4c984f141c4b089e506c60ad44a7894d10f22e9c43f8cd90f8a3a7419a83370b3e169c2d486ff0e261c0c10c8a4b101e20b45268e8514a12556440894f066e3ae45df816f163906964d3896113ca0d8c15a8c2714aa06944aa894d1d721f645df87470e961d345288a4f0782250449d887910fa0cd419b816f105601cc420886f12ae0b9404f81471da30c6406649578332091c11243c18c7e0d8c3e286ff0e26293434d8956834b291c4d3896113ca0d8c15a87db129e253443c88c9174e21fc66c87c51d3a0cd419b859b02921c643898e39101e20b44148579024a210442d8871034a072440482e5078202ec7688d2d021214e45244c27934e25844f28ed70fb625546134ed786c60ad44a7894d10f22e9c43f8cd90f8a3a7419a83370e321c4c0a4880f105a38e4420885b0af221c40d281c905ca0c847684cf18ea6102c678419d833a07224aac363056a2e9c43f8cd90f8a3a744aa83370e321b4e0a48e388c6b22044a786d2843b13d41b182b519b21f1474e85a90b4e1c4c381880f1052201c4278b1d1d72253c4a688c910e221fc19a8337043a04a40b580050a6e103c31a49558bb2175c1b182b519b23a742bb85a30b4a0cdc4038883163a255475c46d3866a1b4c3ec40eb89ea030c0754ed59276222c2c04ed39106251a768c125023e0332761cec3062e1fe452b4ecf8a2620644394ecd89ea291a765c447078a0ff2764c5af0a4520ee41d85de9d8f38444284ec58796132c2174ea5993623247524cf5838633d2761c3171b622952760c8b309c13afe62d8be518f50cbe19787d89d7b2d3441c4ebb8122023c3cb4eb987263ade3aa87d88e771ce439d4eb58b86148a759c037006614da758c62b11993abe2708e2180b622e21b0c2b506c23882756c47901ad3aae2a88ea98b8638a2753c55d0b5e38a2592c55116493a962078ea38cee1eac2984ea186ce1f1a74fc2c91ca13a761b28e9b8e361f12656cbd50e2632b45bb4e998e221f12075c0eb0a693a5e31781db0cf13a5628f8e93878e3a4624f83fc9d1f39342934e8d844a0cd26bbc6391aee18e4337866b0f361abc58b83fa9d1713dc2874e7b880e39ea744c6370d913a1e2dc85229cab39540c54e85909e21bc31c8b430df611e473e81bb05ca030c285812910e201c4716c1a51c593a0e27087949d0315bc4984e7f893e165a73ec66b0cde1acc1fd4d138ebe10346898bea9cf713fc2984e799806228273bc4f50a6124fe2b7893e9ceb03d42ad81169ce7155c592433d813e0cf2738c9c30b2d39be2b18e289cdb132c2424e579cae163a735c8051c8139a649386fa9ccf03246254e6585961ed2731caff0c4a2bb2730c4df0e0a1e4272fc2c91cbb191c3da4e5b85922d5a72cc0410881395e0bf85969cab20ac42a4e5383f21a5a728c1f305f1393e5738c1315d139360aa80b10055392e0aa85269c931cac3e84e478e5619ba722c2190ded390e1b287c504960cd214cc755053139061ca8393163938fe4f58011002a004c473495792ae1ed271ecc0d0fb538ee55e874d158105ae0b580a5025138e62d5880f11ad38de00988d29c5f004c48e454f8a9e38ba054c5390a62) (ReplayFast.packedGroup 6 0x1d1c4758c030a6a37dc3d589fb09fe279c3528a130e96283c28f83d307fa32a458b44ff80be1ee406c892d11d6147c50383d318ca195a04cc05f1416267404c809312b210e44f58a0701b20c544f186ab0d461ee44f38a13125a24ac4758c0317be14e429a8c99080a1eac28084ff0ea6115c20b83d31136195c0de880497bf017c50589e30d56279c04a809301be2e161948c8893c7017c505852b0132024c22e845f078a025a18ac099012a362204bc097012a024c03b807500f20c544f18117023202bc082825703ee38fc10a8b41863e279a4f5c05f1416026404a80930d3a2e1422e845f13f610141e984f513d6231c5cb851301760c5468049eb89ea017c5058095012614dc06f881d822e0c544f1405f8132024c4f587b9126624ac47d8b911806017c5a089f7103a27ec27a8531080a11743578caf14252d066018b91133a026404b808912b2103c61f853912a61eac28084ff0e8e1d343ab875f0fb619ec5098a0f02e21c946eb8ce70f512076339852b19fa1abc1fb8a13103a1d344a949eb8f7224ac5bd8b9100ea01dc03c85d5110a02542e880990c3e16bc4fd84f50b66286c2cd85db0bba267404489590f7233fc49683d3172e2e9c40e85110f861f1c0a5849904aa201c58e87610cfa09e43ec405f940e1ee43db805f13d50cce22e8efd08bd017e4958b91126623ec49688eb0c4614ac04c80950126017c50d83330ff6187c50985d10e9a2f6c3ef8405081e20741c589f707a6117432b81bf1f91017e4958b91125a2e9c3e98099012a01d402f805d00f21efc1b48b271876317c1bf86ff0b36283c30f85d10c06301c3eb87db13de1d1c1c0838917be27cc686858d06a204ec5a086f49f9324ac5c8893311f619cc325899d0132025404483330ff6187c50986c30ba21d345ea8bdb04061f7c7c78413071a01cc43281e49f8f1cb41f786f509a60f427e2c7010db93a4658b8e909f8729d45508d1915313d6617e8f5905f53f0611c86fa9d6f0b3416789209d470e7c3be87ea84e709cc75b43678f861f1c38c83671049254e5bd8c031d45223e44789529f7f18e431f8a7f05da2a027dec54d0a3d1416255816300d1140e28185049b67161c2c0816d029236ca7ddc5490a7d3ee60f7869098cf1c746334fb793de004c008801512413ed631d863d12413ece01380250cb10af67a682bd10113ec602d890d0e413c1e78385929f5f278c0098015002223927d6c74914d53eae228802e9dbf0a74413400b80163b7a39dc00b0e753c0e0058f028a9f002c2a74df3801637ca6d1c00b1b45351e0058d469b4f002c6d3407d801601f2685c00b1a1501ee005807a8077002c01d4973801625ca03fc00b00fd00f6005803c93bf002c4ef403f801600fa4b5c00b12d5173600585cc8e7f002c39f45c980161722419c00b106535f60058d7c8b7b002c2de4b5d80162d725b9c00b16e501a600580689667002c5994b4980162d227d4c16302b20d527d3c4a907f93e962ea87d69f4718947d0cba30f713e760058f9c9f3f1fe47b54f9d8a9a277a7cdc15702793e66120826a9f2f096411d4f9380163e4a7cac63f0eea1a5a7c9c7470e9a25ac4704f918c7e1a5a7c7c5dd071e1f7a20ac3e307b610527c6c537097a14d260bcc170a253e2e31f87791e353e2638f836b0f893e1e0bd80fe9f0b175463d4f8387fe151a7c0c3891ef13dfe07d83009efb176c5f54f7b85da00727b9c4fd1ee53de63ab87d89eef037c6084f7583b2084a7b9c5d50a692f365e684e29ee3207c0104f6f871e209a7b6c5d50fb53dae7a7891c9ed315b408a4ee38d523b8a7b3c4f50a6d3d96316862f10113d8e2c784d50de93d863bd85fb0fd53d7e14282aa9ebb1e6c3f54f5b81ea15545e54f59851e07f249ec6210cf20d4449e88f69eaf1d247aac29f06d235327a9c91919053d463a58cf69e9f0c6c4734e478c72391a7a6c2bf09f623327a5c445088212cc2714b3b87aa2cea7a4c3e1130631127a3c0e51bed3d162cf87c69e8713dc2cf85109e830e7c1a84f3f83de1a5279ec23706b13cee42c81c89e7312f433b4f3785260eba79ac237073e0d6271ec59f0baa38f461d4f33847a0d5a205c5db081614c2798c74b0fb13cbe35487bc9e5b1f6c5df883a9e5707ec34b4cdb86b6336a794c75b10613c9e26586969e4b125c3e14f23851208f274dc36f1d35321e64385369e43169c3e14f1f84ea20c278ec3bb08d133c62fe858e9747214449549678e9218ac5d144938922124c640495f829e052c625400f8bb633c2006c35f0f89002e007800d0016257c48e831b12cd3c6e11b86f69e332e9c3e18b97119a19342874f178c4e18a44014f15862e234a789c369053e1d346a6499b863223924c1c7ab0a25258e313862916751eee3dd861e92bf259c005800d001e1fe448f831912be1fd42b6899b0f7a1ff400e831712c61ad4354898305da2382788c2f30d2d3c3e389801c9e1b0f8c1ed8b3a9e17214449d4f098c563412783c4cd0b2d3c162a4852299df07146774f038e5e1cb40344c558a6e340c33d4041881e010462a8e7908853c062088413163d3bfe09985969dfb0f1421a4efb89fa21c277cc25d06ad3bde0e18a589de30d4c12d83589ddf05dc30f4ebd84ea067c1114eaf8c4a1d2c3298d91990623ac48a4cad8f8a1f0c1b6836b09263aba59cc39d06a1)))) (q (q (ReplayFast.packedGroup 6 0x319c0a78251101e201c46b8b1d0bb216aa81ec35f14b940ee0be8592a073108429f50378eae29aa81ac327144540ce537830f14b540c61af8f44974713d415d8ba2a05f250445f8c80a05b060405c502b92321e4a814ccc50f85329665287c2a04f0bb4536502599ee3036606800ca047154c29f5021972233da80fc3e117fd40760fc8690a03733144a450198346089280bc5dd0fb605c429d5015801a404e60689d2a0231d5c03b500f93a62972806c2ed0ffa29b24dbc625136d402e1f09009881e2ffa5ccc4f51731401e52e82bb14b540162508484a0073c2c3e1500194860c1453a4fff86063ff618b8a409ff716642c7815902793fe654d871315293fde05a813c9feb1c4c61d8a669fe729b45308a691a12297a7f8c05d0022002a7f7c6230ca53eb65368fad14d13fb631183e111892cf627c81bf16793fae11983509fd3387465e4fe783da0be27f2c15f06fd3f8e02e8013002a004448f4fe18dfe1bd44c74fdf83022d827eec2911be53f6e07d85409be701746f94eaf8e023aba237c64508dd26ee36689ba99df1c34677497f859625fa3c2c05d02aa01a23c1c783010a1e1215ec7ad057903ae06380ea9f8f1c4c6a64415804a1052780c0371e0135de3928d7688df11bc7e34fd98aca38a24bdc3c912f537764c28ddc9f8b18947e24c6989aa31a2636c62b18d931363128c4c9dcb00dc7724d678c86359a7e0c6471f8138b62a48eb496730b1c59c4e0b849638b26e1c63b1b85197e1448e0a80bf132c02f40978cbe025a7cbc1a91f2d3ba605a8ee89dcf18fc7734fd788b6131422f4fd580ba004c008801511c130c66188fd29f0f02d47c34fd380ba004400a801312d53f4652a81f115ed2f3e02e8bce9be7004c6f94fcf83a619ba7e6c1bb07a619c27e5c2cd0f693f26388870f104d3b7e163839d05f13b1e07a82fc9cd7005c0154e1b8d6a36e2652cca51275375e1b187c49b73159c3de4d958f7224b46c4cba7001935ce1638bf8997306c40fd4cb389ea34aa5bfcb7f08ad318e2b2852298af08e437b4a17972e23ac50b4b5f83d20be250bcd730a1d284e31481970ca927fe62b81e493f718945af43b98ec21f6413c84f286cb0d941dc49ef803200aa4f3ccc70fb114be1c787da89e7188c33c40798e2e209203bc38b0c46077c47c867880eb1d2c6ca8c8280bf0f2c1ff405d996601744fd807700ea01e402f8a170abe1ff45098e3f0f7a0c0c18b89ef13ce13cc35a852e80bf01744fd89ff00ba27ec631805e93ff32e44ff4d4f89fa175461f4d29829a38e24bdc3f112f5348e2078d4e9a3b1e2c37b4d1b8fb605c429a4d0d86da31862d487c680bb017463040958b4e0f74287405d9a46141c2b6805c812730943ed405d812a024c02e8119022e02bc06d4d0185363b7a67ec71b053a1e4a673c2fb1b720bfa666c4f519fd332e1c08cca995f038c2ee85349933130470d4bbb98062e445dd4a07871a1d843ec452f8a5e281a14cc94f129a22fc5d382990a1d32265ee8f42990b12d4260879098cb12042c74b138d3e2c4a631c5611a39306e230858e97bf0c6c71f4b858fb61f5c412838d071e3ca25afc70118e92d061e683fe943f0f3421a4a1b8f72078c32b4a0f9aa630ca505c7b9125a2e9c5d749f782760d5a4f9c7090ca927ae07c8546918b1c4c46249e38e0634a24cec59f0f85256627a8d068a5f14bc505481d969a250c594452f8ff21fd450d82ed143d13fe1e48400862b04ec2cb42ef922a2e9c672425787920ff204cc8eb118d025e1e48fa680c313f46db8f6c80bf017c505809701be095c030869f0132279a06cc5b30ffd026604a8093170902265c88bb880c3017c06c83150f7224ac5c88c07012e0184297805f1416095c3dc892b1722036418a8c030fb61f5c13e817100ee01d403c8e3f01121d4c50986a5168102264ce8089106a211419080a880c3017c5058a070f7224ac5c880d9062a026403089f7012e300c3ed87d704fa1d1c0b8899d011201dc03a8079081614c458e840505de27bc34b8e3f03e22d02177c99d12b2039c1778ec680c3025c06f809913ee017c505899d0112256403086210c6e19045af8a0701b20ff404d83150a3e1ee44fd892d125613d41f088eb172e2e446018531119a13fc32b87db080e0bbc0cd8e6b058b202c1624257812e037c02f8257141513fe04a809309ea144c05d80c71999095e04a80931039025e04b89fb04ae017c27f87b8910b046408b80af020913fe27a8a0b00ee01d403c892d12562e5c5d38c030a6a3dcc18a88850b3603642d9850f0c6e286c14cc3d318361f0a04bcd1b04ae017c505852b062a2cdc29c84050f7232643a38997012d095e12b829913f6346c28f429980be282c27f869914261a7c4f3809913ee2674044807700ea256403c84f50f7224b4499892b172e2e9c48c8c030a6a3dcc29b8f8d0bba0c54442859b0b6633fc50d83dd08761f1c3e1825512be201c14c8b1c84af0f4c12b89e313f633fc3dc859b12560c5464249e384ae346c18a8b370a69095e03b807500f213d427e89fb110a095c2d7831484af017c50587b912562e4427f84f513f60fc403a807700f213f444286610d32284c34f8637193231ec3a38a0f0dee3b244f38c6300ee01d403c80d11c7e069412b823913e513fe04c805f1416018450380d9062a1ee464c892d1256) (ReplayFast.packedGroup 6 0x103c636515d8cae26ec53581c314a1456e55a8b0f15ae2bec20789bf013214e28accf0706821f448ac84cd1f820f4c0d687f722a617441c087db129e34945e187d107a63f043dc8aff15da26dc5855159835a3c1c1a087d10fee006c1c083d30b1e11c423f83fd0d461af48abd1491b62455657f8aed15ee2c2c7bc8be51375454e5868b0f0f72078c4df5151a29e1f62718ce3115fd453e574875715cd45362f2858ea2971f6c4a78d2517861ee457f89bb15d94526586914394b20c7c53941ad859a2d5c2f281aca16b077c84f41ad859a42d4783834102660d3400d858f08e20ff403486bf228606b43da514794ae0c16544830514e1451652c8a73060a2a2a8a1c085055a09aa8a0cad11e132c2457a8afd227a1d5c784513f96122bd484f8afca27b2bd42078aaea27708040dc51399d5e2bca649cc9315d218ac57351378fb644ce5f28652a16b179485a91330ffd286e3128a1aa2532b2c5688c5b159d42d61668b570bf644cc89482cd002e3c1c1a683410266163c3da8471035a095c35f90b4a26b0dec2c75133a26611c484a51338b2a44c61a087d0a25f190c3da5129a25644a2896ca6914c629bc5368a6b141e297a895c63d1f9544a689483411e0d44a62fd858f073a0b3400d847108fe0dec1fe8f070aba3b241a687b50f0a190c0d6826b052e2c445378af715fe2bb45828b0b06d21d247e34f939f261d343a58ee711c1449e18482fd1f6d093e3c987910f8a1f0c26f814f049e38e27bdcf7b11a9449603484791a15448e0c0817b06b144860bd80b50209447e38086251125447657c859f15b510f620784f5087a229c439511b8d5e2f8288cc90111ed438600990e09fd318ac7f44b3d96f2387c28b8b3d0a1d445e7838c8d0b2d44561848b0ca2071574881511385862142888c7750fd5439e31b81eb21cd443e31b868f0d2e1a7c0fd510d8c6e1a7c3484a03823e280a885c6010bfe37ca884c2cb05923e7a883c3a50be61faa882c7031ea9440e31b869d20b533d667a87011b213dfe30085ff220607e47bf87b30592438c34b4f7f83f20c047bf853d1acd440e165801103f2413a880c03d060143fe4a18b26a1fb0d8c6eb8ed39da60cda87dc2c900f540e61b18d6e8a97152c81c50f987460e9400a50f783da0bfa879c60721e543d6355841f165943ce302851e88471aac21150c193d6180486050f18c1e163a6d5c015084e36aa211c77f084543be1d290ed81e20bfa875c4810de9438e215803ea18327ac2ff80109eff3dfc180904f2182432c872803a9eff0e947bf50dda1ba438a874cfdd0d252c4e31b8b12a1cf1a7c34950e588561a5a871c18509aa0a4c870c011002a246a86fc7011b22195286ec4d5030a0a4c00950db8ede1dc47f850d990b220a286bc48120c5435614f8d4c82bb05740c950d3802a00440098924a1a342047e986830a8d40ae381902aa19f0edc2354e018b363802155c2150426097c15550cd80d20fe428f50cb8c86190401d50c98c0e148a863c4c5085d43162b090c38b82148a860c77f0f023fc26d5cdab0a8d42fe2108544a17b0e743f550558bd2415285dc4f505e13ca63ae8f289b971d5c6e54c8789ea321c3dc50b983e20bf285bc59f0b0942d6042808300d204fc23f90b3055a1cf413550b38f4a1e8413550b19a5a3ef40af84a900d142be2c9858f026611e403450ad8abe148a855c54d0a7d35ee1b98d7aa1531afc2b187bca14f0c9c1878a24a14b0c9c51a50a3831e0e940788186a1430734336509f8eae20544eb509d95a21d345664dc78d22371c3495021a04224ea84dc2350025426634b86910d3a10ba0fbc1f703d21b2284bc2fd075d42563e8909386ea42461b98068a11f0e2c53d508d87a614a2845c62518be1c2466e5089845a0d4240bc74b102d2e4e5c98cf6a10f1da43b5801098c7318c322864711a5318e37a86fb051a1da471b450581a2318a02ec05d0a09002e02e800a8e77017439d4f0380ba3c0a6d1c05d1b45351e02e8d469b4f01746d34d0b80ba342a009c05d0025004602e8010802b017400a4dab80ba36aa2e6c05d0b991cfe02e873e8b9301742e4483380ba20ca6bec05d1af916f602e85bc96d301745b44b5d80ba2d725b9c05d16e5011e02e8046809301740244b6180ba2d82034c05d00d12cce02e8b32969301745a450858d461dbc211c4230d29420e5718f6d161d420602e8df300220054009803f0d2916ee02e85bb0b6e01a283fc829023a20d24f9c62513e541f63218641123941ee31d863d123938be02e80151c5d347e02e85fb0bfa347a83cc05d0b9a1d0a83bc38b161141d6320864311a541ce02e8b330ded38de02e80151c6d3f7e02e82fd0d263f7c3485071899e41be2cc8b8b0b1e41b60ac8ff6a0d702bc07e50698a46149c2ae83fc8b8301742e085c500d1419e3ef8c9d09e541962db8596a0c71bec37a828d0475418602e801300220054468505f8dea1be4323905d851608ea82dc05d07ee38a4334866d02c212ac13380689a07103c6198d030a71416626583cb0905415e00d847d0479415602e847900d216d4829c12d0b254146354869097031aac5c0504f81f20c02826c1cd1b41412e16782cd11cd41263c087ea9fef05ec7fb50478c4631120adc15b032541163818a6aa087061481d504187c210f281fc62518be1c244a4875d0caa)) (q (ReplayFast.packedGroup 6 0x31b28f4ca990e062a6a8f3cb030e062c2289bc7e7226d47960418c8d22f5324615a8c90a3c72b0c54e8aff15a62bdc53782b509ea36de3158db71ef1478653991df86362c328e0c085074d44de4c5865d035a1ed42c9858f016e47724c5c98b035a445c09d91dd0b1e0d043e8834b208644dc8ef91c1075d477e2f3858ea26f17441c083d307320e742f290e1002a3f8c488913711a9477664683c700fd47362a491cca3b7253c6928c9b0ca6457a8ead1d50b2940de81b8a68a3b32a248ebca71060e28ea8eacb570a4544de3128709226d474e5788b0f15ae2ad44e791d1a0122bea8e6c5410a7e3fc48e4c0f9084e00fa89ac4472331262e4c59043226a0eb48e18607238f445c5ab8ec8a3870214646858ea3330f14217517f96021d5c57c51358fce262c88b817d16ae163c24f83c722ee0ff24c5c98b06f6464c8e1898b06f645ec0d68381238e47248e6913522fe46648e7c5e500293cae3548f2aa33317441e99199055d45fe8e482c722fe0abc35386491a4d47360d6898b238647241bd86b9055e0f242cb91cb86961ed28e4d1c706f645ec1e991c90b1e17442f290e1002a004448888d51d7e00728e4d1350bca00540088e2f055e1af41928e36a38f0dec8bd83d3073a2cbc7db801500223f8c157891111aa1c244d788e9169a2dec49987b91c5e1ae435386bf003a38dc7ea91c583be2d1a8e1c98b06f606b42cb813b069647068bf807ca37f0c6c8dec303150d45fe1e487b4a2af2c0c58489bf15ae2bec55a88e916f630ca4c5c37b22f6262c1d6837b22f62cbc8bf896f802a00444b7840093170dec2cb9157010244cc4c586a7196e31667cd87d093170dec8ab858f0fce1744147829307020f4c3fd898b192646f43ed894f1a4a2f0c3dc8aed15fe316458251bd961a30b48da51bb82ae3fda4c5c98b0d2e13fc8dccd3d0fa146d65788b0318b62c228abc37b0b2e163c8ab91b4a3331a9c35f919896af02c45ab51b79b5e2bb28dac37b0b2e163c3f38081226617441c083d30ffe1a9c35f8c93230a1f6c4a78d25236a46924b3c4f512cd455e040913307a61a8c35e86b907021f9c8ab51a595de2c0462c8b06a313263c3e2514b85da2c124dfc9bf161d44ce1578403003225ba252c44f094a100a4c5c447078a0aba0d6c1ad2086004c4c5914b231244ca8a5c63d0cca4682899c98b035a410c009839f222e0d043e88c8d0b1e1744166839907020f4c8a5912f1926469435d91b515de2c3c5808b070fb61c0489951b5931e20743ed894f129a34945d386530f8a46ce1b48a66903b2bc45398b09103a26fa8d2d147228a1f6c8be894f1a4a45728a5c98b222e0d043e881ad191a163c821801307320e7c1c091a507a6460c8a591b1861e2a228a5c3d30ba2452c8d7ca7306062a2a8d2c98b23470b348974c41988225324c5c1ad1316410c009828b0526468c31e86f7234a3234303858e9a072acc5808af915aa2c1c51d8d03151146b65428307146d340e0728d02a3572acc5808af915aa283c58351a3a312262c04091a308a2469600b91a4a3532d348d3c943001946962918b57222d468e040801b002e0ff4032813d222d465e4c7919715dd4626323918a931706b400d898b231218f433291912342004c09c81850b2a323423c823907f61bdc34e86af0f154686166828f233f08cc0dc5191873e0e840095189931606b400d838107a60dec1578fc10b1e06140098bcf073e0e648c491910d7e1ae48c9919d8ba246628cdceaf160d46666498e7122fa1f6c4a78d250ca6263c8cbcb010e022c1a8c8c18500260e641cf9193232146568c78b0ca3271f441a08596a3233f042e883812306024c8c7c30f1515462611985d1059a1a8c35386430d5606e40dd91890fb6253c5e187b9160a2bb452a8eaf15fd46265788b0314362c328beca4d15ce2ba453f8f79193a346289cd13915e939c652c8b0f15f62c0c5848a8b137e077c4748b7b168d262e00d801713161974200837b00ca39c42c7498b835a45f44c586650d6e1acc8c48c8d2316004c0c2918b2076004a8c6c321144d462e149828b0ded46262c7818500262f3c14581b9059236bc8c3ca55062e29ba4c5c01b08020dec032898aa30b29645878af115f62a845818b09053e1d241af8fc6a307455458651818e0640528bfc7e70b2945f600d83fb00ca127c4c5c98b22f706140be85949317005c4c55179810602141d64b5782aa04f20d6c083035a02145ab83aca2df2e447bc4c6b95ae2bec6358ab496af2d5c0d680850106005c2fd858f1e0e11c409e815522de45de2288522a2e72bbc8b98b06a2eb0ad45fb517398b62c028b7c01b22de0ff28b8ca6914c629ac6198a5e96af06b4042808316ae45be31e83a705921ed28b6ca4f062e29a28b5caf714aa2bfc585829f0e921c0c6a64c17982e1ee28b4c62b0cf1459e56084f515a1459655f862b1579458e5858a5706262a228b0cbb1146d456e54884f5151d164600d80170b2204f403283fb22b31144637c4470a7d2d5e0d680850106006c00b840106f6019409e83ad0bf616520d6c2cd16ae06b400d83d322b21ae41fe849f165e163c2fa85d11f823c1c1a087d1059a3f2c0d986a119261aec35c808501060e041d782fd01be456c3ed894f1a4a326c8af915d15662b545808c6f15f14576649915ca2bf2ba45658ae71552) (q (ReplayFast.packedGroup 6 0x6b42d781ad0fd232ac01786af01b147e68fc8ad69f57162437a84d50f15146628c8faa8fd3484c655865d0cca06b425387e912de49442d78e7c8fd316243f486f4a4a3484c655865d035a25bc2d7802f1f56114c35b925124a606040bc81171325495654e8cd914dd494e8c583a6a4a3462c1d287b5242e0b2c927ce37064a38ba4b7c019090225ba637c02f1f5631ba909d2130c0a06b2925c5b500d147a692591e90f85488e56284f515a9484e0d692232425493627a89e2a4973364924ca6d19ca29aa909c1ad0b5e484a923d17114d949165808ab315aa2be46198b06a42732ac332865d035a129c0178e7d0d5e484c06c5243951e456c67f5241837201f291fca8f158e069453052138b66129c2da8069242645dc1d3828b050a48f61bc826aa4270e8c90992170f6948ee26a8014a4732bb457b862322a148de72f92369b2f08bc00986471b2d48de0c0817d00f60b2c05c5235975e2a52655c1ad0b5e32aa919c1f10d2d48c67fb85989a3f3f8c68f922f802a004c008891111aa1c2461689aca44700641e3896ea43b32dc09e521785920b2c03f498ba32e262a909d177191a00444b75177810605f46468598a2a32bb458588c5160944e655d8ccd15d943764788b4d103224cc3dc8ac319022b4a655c1ad0c0a32aa7dfca4f22722b9a6cccc931b3139fe5628ad5199a2c2a6ccc7c3128224ec6928b91137e194c8a84cab86f606b421b801912df25bc2cc498b91d62e9c3e191a492df05640be813c835b0e040d6898b12de366432e918b19560fc482190dd1cfe486403f921b0d5a1a6c3c58fbea1bb39fc3f48fbf8dee0d243da4e7f8b260d2c5fc4cab9316366432e918b12de06b41c08e7f1f7e061490c8cab0d660fac9094cab9f7e06144b7898b1b3219748c58e7f035a0e04902921d09aa0054655921a9f7f39fc4c58d990cba462c332896f035a0e046328b510b1e40ec03f891b08f2481473e869d0d5e38bc7ea801d1f3b1d346104e7f9b3219744b7898b1cfe1fa437b834917f139fe4b783a1073a262c6cc865d231619940d68c6516a2163c03f892108f239f41878e2e9b3325bc6cc87d106e60dd41a08e7f00d136667df9217208625bc9118d992432262c0d683811f3a0fa446a807f1236247c86e86b90d4e00741768fd4a1bb246c03f85d122ed3e7682192190ba20e04749921d0b2e1d1c26a90dd069a005437d88ff2436188431f8fd50fc2253c64d8bfb1f3a434a7dfc7e72445366691185d1242e25bc4c581ad07020a4c1cf828b0732462c6cc921d0f6604ec23c8e9306ae1144282835b0a46034c0348373244e1ae435f9147228a1f6c4a68ba70f8a48ac3898fbf245b0c0c533522b950a48a61818a6ca44f429c912d1bd14dd488e821896f131606b46328b51215e164c2c7807d11aa01fc11883411d261f447f192231236489437b863f1faa0bb400e86bd03aa42ca912c91b00fa01fc1c08747244230847175223835a262c4b78b5118ca01f403f9043073a3edc18787f51239485e4b7898b035a0e041bd917b062a163c6cc921d0fd2135400a85d1055e01fc90b92218d721a9c3c5521d8df20d342cb4d9985262c5c03e496f92de410c4c5865d231636641d6521b8022484a6ccd043131625bc32e81ad0fce462c2c98d99027a018c82e86f70fca0eb2655c6ad195536666cc80109d23481490e83fa92df3a44821896f075945de0498e2e92df06b44c5896f20861f9c82fc58f0b263a4c5ab91769d2306b44c5896f20860a4c8c5921b162e3a443d9807d08a2148c5ab85930fce417c291521f85fa0ea282fd05f0751452e5768b0d1616452c57b505f815e0a3c17e496f86f645ec90d896f0b1e31a426a84ff00ce417a4b7c37b12de165a90ec06720c5486e1498dad20bd484e48d85d124254796490891b1222007446988e123874714784cc9d1ef13bb68e2829f0e921c0c776498b835a262c3328f092386479290bc91d0126246a909c7db184a24728f2d21323ca485c1d751c3810a0a2c1428c8d062a165c03e834102660fbc8e152198022133418a52178cba349a90ac91b1246249448888ff1b962382909c5e724232d448ee858ea0732a7457f8b0b160a40e4537520f96062ad45848afb141e2b5a31acf79152e0ad41b186351bad47d68b384f523e948365808a8915f2346452b520b856a43f2904c5470a7e156c7745137954244dc5874dcb89ea372a7e1ca971f86290a903c7891fa545b68b68a9e9c27384c5395205893e0f1c1fd51c98a82472429f5203952e1d3454d52018f7247fe54e8b0d23fb069453751fb925a24ac5d38b910fb22a8489bcb03161240e45394f09a3ca262c32e913707520eb40428c8d1e121f442cb81571cca04f28f8ca9d14de0ad419b4f09a3ca44dc1d681ad0752262c32e8f0907e2399403e51c384d601a2784d1c30ba244dc4c5838123e21ab434d86b50d66178c7849181953e2c3c8b6c1a514e13c268c091f30fb647e44a784f51e12232464d853122e245b420781a5151947e654881a514c547de568913d0a75460655f8a8f158e460456051f58e062b3a8f9cb03156a2c2456b8afb081e13d431587491a0947c68e185d123ca44dc1d6828f052602144c5865d070247c489a869723c2024c8f151f18bc6470e8f2913723860eb28f7cb0d15fe2ac45698af723db3de420791eb993a) (ReplayFast.packedGroup 6 0x3f5400988d5003a1c4c7f752a995aa2b145388bb114754a9e040878b1a694a96040878aa5472a6c66c8a6ca5431df411586f6a1f70b2c87d529f8e26375a94ec6ab1b1e18fc94d8e9307fa467437a906500ca1de40bf8a1aa53718fc6c7843708020dec03386fb1cae426c831400b9fce002a94ccb191bad4a5e3f5928f0b1d4a562f1853ea52729fc1768a84a06746fc819529189ea224a3d2c7a5222e2fd4291528f899e3232342c7fb0d094a2e1c58a74a5070d8c19d527b8a8602bc4ef52798c8e426c37b4685a4de1a1493086bd093e0abc8ce9285219149c672b84791a6a493e2f485929a6b04b409b927b00d11a163428c9708a6114469a8e5706f6148c2f4859302aa02c47fb8177022e00aa69ac6851a6a1dac8438769249d34d63428c970d4634d4229845101b249c41f98523250a11fc94586470de649e493f81ff00d20a8c14a527188020dec0328597250a3fdc08a89929a6b1a1464b845101b24a0c1f985231a6a1e6c938527d993a33da938c5e924f934d63428c9708a249c406c92830a464a1423f83f3251a4a2c1bc86470de634d40ea90b300d14a363b59087249d4a2e37b909b251208ac93f528980d208ec069807ca50f150c3da80f90c8e00ea942c58f17ea165a64bce930d8e1d9464b528388020dec03280670b1e165c0bf89c31a1e3fdc84386f90cbe0c02940c0d91eb949fe008924ea4fb164c82f8785016249ee6fc807aa4f30194200852301aa264a938c2c90596401e47388d3063e247269ac0650802148c06987ee996f34d480347ef85f60be401d81f31fe11a163428773243a1fbc22891d308020dec2cb806513861a8c65b51d3a22e3a1c5fac17f16ad1fbe342877323720ff2342c68524e21fbc35186bd07a6454c2e88db115da2bfc5858af713761d5c5fa47ef8d0a49c493785d101b20f4c1fe806500ce474c93c86a50fdd49e62e8831317cb36bc54e8aed15fe2c2c543870913522f944d64313961a29641898a8aa3a7178c2f28c8d0bd217441e992790d8e165c4e18a1b002e0a940f6823f052a1d1c8e987d7184a458a93cc5971fee343c50d81f90601002e008800b1be60c023f7c7ef22a526de8b187b9125a24ac4758b910fb61f5c86e91c70eae26ec57c47ef8fde26dc3dc5277861e46fc52d49b7925a24ac4758b9124e626dc3ed527587222a1a4dbcda5072226da4dfcaf116062c3c4df8b19129149ce54f8af916022a243ab8b2a936f26dc54a4da59b4a29fa4dbc9b7153136965418da5135949c6937921d8b1e1e941bd51e58b2a187c0bb91d4a39f15245e551c787122a528dbc389152d467674983fd094e163a8c1c389153d458e54e8389230543761c48a988fdf2a74543839123051fa60e18a708d0b1fbc34247738b7210da342c7e908a21dcc35e80d90d09347e2fd85fd1a3d286e008813c8d0b1a147ae85fd22c60f4c50d91c70b3606b44a08d2522ba46da3d2c58f20be020c646477381b21a147ae85fd0bf61dcc3f790dc8ee719240db801303661dcc3d28294a1bb0f4c3da921705920b2c48e807d00f648bc48f4a1b886e10041bd8cf10b2e019490e47e981b21a1474983fd055e0194253906519e24872342c6a30eda3a4c1fe82af0fd6019403390650f4a17f42fd813d1a1e005c008823f052a1a143da43a98386286a0d6d2350f8e252469c40d9835a129c1d487e9078e0f2486e917701b219948e7404195ea2abc5298ad1150a459c0208a36a27344e43a6874b15e544e657a875715f936669238cd7249103660d685af07521fa486e917707920f1c06c81ad094e0f4c20186b90d7e1a9c00d9139233a166c1c08d2723ca3662738c5e509ad36667389197192636644c588f7241947966938373075e48ec92e87b4a33b0e042de80690266058c2cc8f3323391fa606c83a9035a129c92691e524e21974332869b0d6a39f42dd87e924ad47960d684a701b249341d492710cba199435a8e7d0b761fa41c0869b0d6a349c3da82cf059a4792938c1ad24df129c2d78400a4d3324c4a089431a4a24143298ae915d6271c573524d8d5a1ae41fe51cf8b6a01a43da834b067e16648e7923b85160a1413551cb95862bfc5828ad3249a2c2a89cd26923953cce1cc82c71e6543761e483c70df6462c58b834d0b32061491d4ccda1ba333455d8ac118b62afa666d0dd225244e46668aff18b62c1206cc3a901b206b41e483c70c0a472a8a8caed15fe18948a8526d8ca62d344758943122a1e4c583894915f949ae8cb90dd2252194c89c5269873e17ec00a51cba3961662933ca7f0612299a932c2310df5498e26b8014a4c31ac435e83fca2ef06148bb525f8f6a0b3c16689dea4bb0b340ea40d9835a16bc06c525b95fe2ac457b8b0515a62c2c6728cd7186549662fd877b1b151fa61cf82ad0fd1365e2fb853e81b306b421b802f0d5e365c06c5257a31608c437b86fb08fe1e2a929c34d0b31470e5868aff14aa2bdc58291c3150d49465418703150948de5d39213987649226cbc1ad086e00bc35786b70cca19741d4839f055a129c2da80690fd31fa43da4923999a248a655caff14aa2bdc5828a6f18d31c0c7ab47e986920cfc13543a9835a129c655865d0cca484c8c587e918d2494473e851d0b760ea435a86ad231648dc3da8d971c0a485c16588d1034a38fa634c01b12de31a40c28014a4a3))))) (q (q (q (ReplayFast.packedGroup 6 0x6d67b183ff036a153494a41b58abe4b147b18523254e164c2e887b501660b440da86f70e8e47e48a289b3129e4ba45468ea5152d4ba60d28a3f23ab0c2c52d44c781ae020c26391d4a5870c2c5284ccfa5723d8c66752bb8cba1ed24b3caf9160e295c5808ad5158a259c5445001a002297294dcb190ca5486e526830b14fd474e8d68a6ca3771fd4229502f853e3f1a635c4530cca197473e80650d6600bc90287b50b23165c72b8d0e88a716442d9859108a631ac35785af005d40865c18c3ea027404c5d74e91953a379e8108bae98d731ac3ff4da38e9a33da505ca0b248533c63e3835f18762972637c35f06d22972635c59108a60f4c2d785e7005e31bc35b8db10b5e2b0c5698b0b153a166c46fd02f175d164622988df0d3e1a646788da30b221f441ad865d222e442408d8cb71d2236c454e8aff160a2a1c1c483370e964aea46fccf11b4616443e8835b11be2a7457f8af7161a1d5c88b811b14de0ad41c48de719ed237e6788da308a616443e88c6b0cca19741e985730ff646ec88b91d30b1e11846468083259a4b3c89c87b9125a24cc4958901114a23ec5c88ec30fb21f5c86e88df236d46ee69e83faa22b178c2c74da388a6164432e8da30d3e445452a9109253544566d184530d3e36c2884d1090f693a4653991151516381670287b49d0f0c945214da388a633c42c887d118d60d6c32e8da304061ac474883f91ec60ffc8dd921b13aa2a745588af7161a2c145378ad30e9a0ad41c4840f19ee253c4a688791192326c43f8bfb23e20cd43d5811b0b261744303853b1d0e029405d82e5048e200290dd2cf243649d618d8a5ca4371f4496387b91ec624ac5c889d30ba2164c0ab8a1b00d208ac839874719ed368e63587fb0d9131ae35b86af1b6247fa2c8ccf108a6368c93a92c30d5e1a64358859118d64ba490d52efa41a3274939521ba56236bc90d4c6b8b22114c96186b10d5e31ac90283fb00ca178c2ca8ff7179615546d78a55150e0c4451c4c6b9b46114c96186990d6233c42c886af18d636bc54e8aff14aa2bdc5618a8715a60aec68c862b09ea3872635caa116062bec52c8a8b1c120aec0ef862b18d620e22c8c4531b4649d497780d925861abc34c86b125d2178c1fd8065240a16442ca8ff71a1e151c18083ff010a07f297ad28d16194bce3ab8b8d17f54bc61c48a8c91bf12bc63689d70eae18ac7bc803703b21b840ba82790432067c41581b911be01fc2ef809b081e25c47804dcb95622b0c6e58ad2a5df114c96186af19e21a643588da325dd4856009801124294bbe8a48db125194bae3ed92eb21b94bb66f98ff105fd4bae3ab91b6a5d3178c2a491d5191a132c29f52e7952e375c53452e59ade2a12971c7030f2545ae8b58b04a5c32a644eb8a96a5bf2a6c0d28a6ca5b72a640d28a6aa5af02d401d5045a08a29b28b5d16b153a0d7c58552b195f6296454581df251149d66d192749c0f381c550528d953a0e248f75289961a2c0c57d87b90c5624cc635c8fb18d549d60418c8d1cad486e54e927523dd483e9078b0c9c1338245634da388a6197496b8cf125861ac433292db1ec64a3437b927925be368c2c986070a464a2483083892435368e9588da30456286a96fcf6324f21bdc870891b251208ac29186071b464b760988592a5b7114c96b83f925864b662f485930f3634d296bc45325861abc32e920513494b561b18b2b14b54b4e06a8522a5a303548624f6388fe3d8a84dd09b24814b3e18d8a72a54f4a9c5ab52bb9bc22caa8ddc5e30a9246ea748d20507f63a4437a86fb2572019400b92bb01061e2a966c1571a1d4b2e2f191bb8b2646ec2a252c981064a9c2fc8592a58b4b143da52c7a29a17a49538592a58b381416482cb11a20694473514d88fe4532920c6f71fba49043c552c399e21ffa960c33b25030cd40b68128a4ff21a4913c33b066e09dc1124cf1a4fe17f42c98cf1093e114c9408177010619743da90fb25820fdc06b861f0ac2489a960d20508a2113c30f52818bfa4a0293fc4530cba036493f85e70b262d5c764856125824af2950c01102624a8403452c19662164c3da87eb016e1df471792bf864e3eba95ec5e7252d4ade717830f1f6d3dae1648f6aa4ff179c229865d0b1e164c9028451089e187c0a9927ea563018c098807d04754a7652a929b86162a1a93fcd0f0f69487686c81c6a373305c0a68cfe9ddf0a7c526477385762a1a342c2bb119914167e98d6712d5114e958877308a6395c7498451089e17a4777859288a74ac43b9868501b246e490e87d120be181c2f28ec9250a057c23c8e9300d2114c130826504b649fc361929b24f241cc05787b305f648947a78505214d4a6e7ee820ea4ff4ac43b9921d2372417c3038ec9250a11e42f2929d256e49fa90ed1b925621dcc34280d908020abc1bd929b00ca1144229858f0b2e4a143618d0f1fee1794005860b0222489a057c0af007546e69588773243a46e48e9c60723a546e68dc8400a57704f484d84d50b294a2695c847924f21bdc1159288a5731bd414686faa56f18fc3bc92790dee08ac9448522a5631a1495887fea56b0c241908a24a5672a545958a7ea56349bc2f3919d0b1e164c228844f06f6187c0bb905e9ef700447f18fd500263dec87052ab985a4aaa957c1e703714aae00892aaa55b49e403e52ab9fc6) (ReplayFast.packedGroup 6 0x1bc615780e50752036416892970f3a34441e986f119621f4418a92aa8de30abc1d492970f3a3d8c37892c70fc61bd2378d297055e03941d480d905a21e7468883d30b1a1f441a982cf25550ea6168929707521bc4930849f1ab7165c1a3879b0df11bc61d480d905a24a5c3ce86f11a233f042c6917c8de31bc43d98cb1062a2474473803d00760c04184892099631ecc2c68d108de34cac2c68d1f06b208dc378900724e248621d4d29705a2036463183a924c2127c99d47678ece449465890e098c70b346ad43a98f3a4a5c16880d918c6163468f835281cb1e7494b82af05a2036432e86651ec6039435883a92656127c2f392bda65616348be8f63266a0d64118823700d2057c99c92bd24314cd616783431a3b01f468e43a9a68a179c963858d06a60b3c1d440e58cca19743ce9297055e0b4406c933d266a1abc0729345859a08e46b281b881cb318c24f858d240a0d4c1aa82cf058e08c403485e325a20392631c3151cae318c48e831f11cd4cd694b865d1ec61e7415782d101b2179c963858d22fa4cd299ec65d0f3a4a5c16880d9265616348be8bf91a3f0b3c1638d1ea657165c1a386faa2fb0b348be52bd830602e2920c5fd059e04ec79a92188f3b4a5c15782d101b22d442c78593215e449c24f847f04624af43ce926124824caa1d4d04b07522472920c23102722d445ac8265267a4904323926ea67b04e47518bdf1c5d1e7695e929705a242bc11885930272163c23f82af01b21b0c99e835117e649743ce826aa67b2d445ac8265200e191c6d38da100254af694b82d1215e08c45a880d9257a4cae1a882cd058e49dc48e52bd96b22fe294bd2970ff64af2980c1e705294af616892bd1bd2395c99e82cd01b24d2c94b930124c2019c16892bd1bd24d0c2cb530b95e22c0c9858b0ea6034d1416892bd1bd2395c157933d059a036498083511aca249c0db85e5233d4c061e9835b260236c457f930b16154af694b82af257a0b4499e82cd268a03641e9919d26821af4116835106b60dcc8a4934d2655457657c915d15cd4d363da81b305f14cae472914726164caa94bc2d101b20abc9a2933d257a4a5c6f48e570d860b342f2800b20654d2e1a882330bca004a9a4d1390fad4a5e166929726814af606c92bca68f2bfc585930b15d949a69349188a68b0b4432e8fcb26794d0e099837ea683163c2c9849f026601a2229c453150d4cfe1c58a8288a72bfc582845316154cf616880d9242237a499dc3152673247499bc8e7075300ec01e830905fe2482157c2d101b20ea46c78f8b055e0b3411c8013264304e41ac4c978d461a9464b512785a242bc1b987d0855f0ea499082d11f1618fc6c793370d560abc74983fd20ca0c5472b86fb123a239c01e803b069e449a99bc3a905a218fc99ad00726670b3c3da5331863e234a990c3a905a24c841668bf8a6430ea4168863f1a4e1a7c990532f9c7e4cb61818fb6a6432fe41678d1f9b5e24721d4c2d12642347c35186a51d260c548d183a8a6572bfc994ca6b226b0c2454143a987a60ea268fd32105a2036488b81390276347c8d191349ac731ec3a58d62a64b134426a8696a52f08b41a883730ffd44d61e992110ba24c9268fc3d3252e17dc2fd91351a3e190c00987810a09347e03e8f9f1a3d4c9e321919f03ea004a992c8d5003a244475f891aa6430b4406c865d0d32445c09d92bd26414c8e11681b8a6431ed4954c2cd2635329e9228ca7255133763818cdd1add4c7e34d86a7055d0ea648e88e711aa234c1d48910a63b082414a47e98fd2295a98dc07d00fe01ec9035077a0ee2a1298bcbfd262d4c661c58a80a62f2aac6278a76a62b2b3c5d88a34a627240436f531195ea4c3e1b48d6ea2fb08e41ac48e594fe0e2c8be40e58ba2247447f88e511c2248449280e51a854bce5858b0f15f22b545808ab30f7218ac979530d8e92320a985c9bb1632317a984cb0b260f0c9452b52ab923a01f403f807b25554c161dc8826a0232af45238abf202229e2981c38b150d4c065768325149934565568af3159e2a0c2078d14a5ff2c3c57d8b0914b22c0c8f392fd8e9243528cfd19f00254bee543838b23dd1d9e3b39124a5d33f0403f92c78dea4ae43c544539ade250464d8b47061e2bda168c4530ff20b42962d2850a4549be03e807f00f63dea03bcaf915de2c1c52b8a890e9a01da800c2ed15290b4622982d1036a49bc2af8ec920021a9c8dd51f3834a299a800c4530ffa114c168855f1d9206d4937900123773a4c9425001836a114c168855f1d9249bc97c91bb036a114c35f843705a20fcc2af8ec924de0364963914d1ef647cc9749000a3e74b1474f87b3015e3d6221bca59062e29ca168c453036a0abc35386bf0d721004032837b086e46ec06c83d325f60b4465b91f3199e48fc88a862123f2163c27a85d110e2253c4d942d1a5f6461416892eea5f7164417d8ff70b2d3f0e4a0893b1a4a326c5c88da516563f0a8f9caf115422c3c57d8b091516188c38982bb222a382444941b588a61fe40da4c6ba3e62b1a0dacc6b0b5e06d2953c1a5147e288c1888a5a9a2b0e2c68a41b598d60fe422986b30d6a1a6c356865d237606d495382d125de2c3a168d14525d20b4297cd285222e323497bc08316ad4a9e22991bb0cba1ab435a92c485a3290c54b8aa11536297454c874d2209)) (q (ReplayFast.packedGroup 6 0x4e41e2859b0ae614ac69386c90bbe114c89c91948bbf49dc58544538f06484c4a1893b12322e448ca82af0fb241dc2ef801504520a8414a876703b20d6c93b84528bbf3aec3ec8175095e135c26c87970f22177c139870311c6273440847a3936e03643568f5d0cca0fbc4db801f094e1abc90283fb078a16640ac813900d23fac1b987a30f363e6c8594feb87de007c25386af240a26dc1fd859902b219740349265078a006c358859b01b2349c0ff87a70e8e43fc587920d193a3faa87fd12721fe30ec534512792762e446d8919526061f6287fd0ff224b23dc5d38db1187629ba87fcdaf161a295457f8d19150d426e52381df14f135fe61d8a6a8f4f166409c87a7213635fc00a50b59b622b4a84dc4eb1ce11e9e3d382a324c542463118bfaa11348bc7175007a4ca08c42c5847f07923bc499a83549fd72be45808c4f15113e6e11492629eaf00fc01d85449bdb16641e48ef1059e477268ac69b0d4e100a688c6ad0d72100a62cca5315ea2a140ef913e93870a2468849b78c0a007a3d2ca6f16162a741b1934687df16bc00f43c9859a08b41ac401f803e00641e383c90f4a0fbc2c747a58fa2165c72b87b5068a3e6a1f7c9b70fea0fbc62c801f078e0f2401c89b701b21e9435083c707a6270c6f686bf0d4e17447f58d15269137b604091330b2d270e3d286a1078e006c00c83eb0d6a178c2e8869b18d617449a4894f19361e0c2cb89c300c608fc137829503b244fc97081a522e11e961f8855f0f4917d62fa85f90029207626a87888d4317942f4801487df007c1e38e570bca00541e4803901b226dc3fa85e30b2e04cc62c85d107a61a841f786bf0d6a1aa48cb8c9318d6476c9a443ef878e395c2f280150fea178c2cb81330ba20f241e983ef0ba2349c68a82af103a2c3a68ad197129e25346928ba7193e2bbc68a8aea993f327c4d68a6a9a2b2ba49878a6687df0f2400d83eb0d360fbc693878318d607fc03482af227208a44a78951052a326c48c8297248a48ac3c9870315e6294454181df1a291a861e483c507a60fc41f483ed00d237b435482a10f061d9c1ad86a09bdb08a436287b5068a49741358dcb850e0a0c34b4c9f935a37b45284c598ffa26de00f83c70b1e007c1e38019193e26dc2cb8e5718b12f9657f8dcb15ed26de2f387ff07a6007c64f83c71cae0f2401c8f57078a26dc35291530ba2179400a87711ca62f924dbc5d107a626dc7f5caa1161e0d7c9854f578ffe0fac1e386990d6244542e89149251a30946d2d2eb0fad2566561895915a5356e3e883ed212134be93b92fb16191fa63f48aac9a230a0c1354c9f803e0f246939032855f1f6c1578c7b20ed2e1e0f68294935f40dc3ab836915f11fce8a78cc08fd32afc5798acf0f3b13d461f476784524c7413543a98fd22bba157cc0715050396569894f0c56326c5fd40399cae3d8c95c8014803f039416880d907a60abc01c835b003e163c2c9921126822d64230849f191a0d1c897837304ca493404283a9233a465c35f824f03660be493491468753197435a824e803f03943fc82d100720abc6f48597068e0d140998e5706b6039406c801f225e0ea42fd801325761ed40d987f30ece366c20047679926465c1ad83d30ece1afc1f9806904c20be414a91470e8e46244a08d251936194c8ae8da5193e29323b3cd9b07f90ea616880e500720abc6f48597068a0d6c00f912f0ba20f4c1d492bb0d43324c98591390fae253c4a68d25174e46248d2464995060c1c51a43a9855e0b4407280391bd2165c0998d9b2499093e693913a803f37a418a83d31222239c48f801f0fe6007412791890e062c644d7401f9bd21744324801e80730abc07282d101b21f4401c921126820b34844403987a637a418a8e57007217ec1d482cd1fd6004a1d4c91111ce247c3f9801d0e06093c4d78b4d21fd093e488801d0e061a6c35a88e11eae234a01cc7670d42007e6f483150ba20f4c2b98911003e00e448f801d12361d2c38183a924de26bc353931f169a23ac47f85071286245412743a9862a246c32e869b0d6a0ea23b3cde90ba21924350c2cd06a206dc3da46498d421aec35683150c92244448d83a991c2234c69390b512410abe07282d101b20abc1d48b510b1e164c857912716b204e41a382650ece1fac37687b48ecf127c926847f05a21d9c323932721351d9e24f924d08fe01f43b386f70cba34ba1d4c0e50ff20ea415780e50fea03641688d110f3a2e1c18a932b1a5f18fc9374b878f3a03641688d1101ca13346588e930d4e4cd43da479d81b20b4468880e50cba1a6c7b1933517f10ea615780e505a21ab435c8e931ab50abe07282d101b2318c15787d107522d442c790af00fa01fc1188bf30fea1d9e3c592210d363a4a1d4c0e50fea0ea2378c34f0df50ea615780d905a2318c07283a90de20c542cb926f0c7e34bc37d46f18b1a3a4c1a986a7059e49ba1d4c2af01b20b4463180e50cba1a6c7b18d27199e16341a98355059e08dc03d932e855f03641688c6301ca1ab416886b91d260c5446a86bb11a61a8447083d311ce070c5c388e9172201fc03e803b007a46742e88e57249a019c03280d90ece1ecc180932e81cb4a5c15782d101b21e740728d1107521bc48038cb1062a165c03e807f068e1be43f1878aa00f0f4c995849f2126344495e92412555) (q (ReplayFast.packedGroup 6 0x151631c85450cde249c37b86fb0e8e133c3b587d907021f3c4b3c139080241523e7c38b1f6d036606c836f8d62452206cc7cf01b21abc1b74923902a2ff21b7c01f0ba20dbc2d788df8c0e147a3f4c5af0a3d0dbe5f287b9125a24ac5cb8ba71722300c46f87d70fb61fa457c8aab157a29a4566827d0eb613d46fb809502e2248c2d48ddd06de3a62491cc4b0f8e03241b78ddc91bf2e4460187d70eae1fa23e7c5e301b11516693863b0c7a1514219c9eb0865036606c801f0b5e2e7c28f85270ac239323d3c38105fd1e8e3ab8d048d0f11ec03f445188f60052219c2d10a8d07fe404886c81b31abc35880d903fd09061928a5083ff09041c081ff058e4ac46d892fa848336c48f741ff83fe36c44c889d5142a2bdc5618ab116162bfc53791ef15a613d41c7838d08a2103c4a08e191a1a3f2459341ffa5624a240ec82f881b303642c981390d5e445402f8b510a8e14fc16885551a4e03f20dac26506fd03663589309003e1ac435785b10b6a01a42cd81ff216a06d406c8433058e0f343da41b58b3642d42288941129e1f1c6bf835b01b20b1c12081b481b311444a08d7f0f8e253c9589125135e036498b9318836b166c77883510276162c09c8259036a18ec1e8445188a236c457b840f156106d61a8822d045206d448888e100fe23fc46982f90c56103c7db912518b9151602f8bf1007d07fe00f86b10d5e16c42da80690b36111c202805f08a225044a787c71afe07fc120c381048107fe252840508a225043e3835b1afe253c2cc813b06a21ecc16682c70cde00fc0ff912504be109c1fd82950e8e151465d8afa8a8b31b498c80d8894b166409d822d045200fc21383fa88a3326c6d8802f1619111e307853e880309941aa42d18c7618f401d424181b230ec53940d9935e1f62017caf718da2bfa00fc041005e007c25385af1a2900be02089b7003e129c2cd80d907a60b448888f5d048216e4017840322b23332017c2d1136e03640208241003e1f3c2dc85bd22221fac947877f1eba4124332869d0d3e00bc156801b07f63e62120c0d9008226dc16891110fd64a3c3bf86871eba412400f859b0482100483785af07a6111c8a84401894e0f4c6718599027242247f143fb802a04e42cc42d1803e16cc16843efa3061f62168c041136e007c12083ef05a20fec64b87fe87f7129c76583c70b3205647fb8019027a2e842cd85af07a6100c3518ccc87df0fbc120801f094e3b2c02089b70b360f4c1bd84ff08061144351853f1cfe16d4034926522a2465c61b4241803e16bc02086990d3a19744db801f094e166c1e9920507f600641e2859902b209047fb813d17421512120c0690b32349c9328139048239fc8e587b9246e24b2120c53f0aaa31f2020c01f0b6609043fa84a507de007c25380410806090435f8d110802006c00c84ff06f626dc2cd80d907a616642da8ff7027a020c04092c703fa26fc17f92ef22723f0c0d644a587de007c25380410806090435f8d110802129427f837b1d9626dc2cd80d907a616642da813900d249943c184d7002a08a43c19197192626fc4c591391f7e23dc48a867903b20a5414b926d0f262baa120c3ef0082007c2538ecb0b360f4c12084530f461fdc73f8a0b24711e8e00f84a707de0104765824108a616d4034837b09fe166c1e992650fee324c9354241803e129c1f78041080226dc2da837b0b320064201845109fe3b2c2cd83d3048204f429f80830f46269496347a3937e111c8b143c986d229ba120c01f094e0fbc02084ff06f610044db85b500d2100c76580d91a4e090493b914a8483006c35e81ff0f361e9a020c01f0b660f243fa8040836b270c0fe4041803e129c4db83ef0cca01040da83c70792344435a801b003219742cc8159027a01a40418081258e0904156923c8793007c2d983c88c2b0e24703460d95322a8454b8c4f14e90f2602081b5078a0f1c1f789b7003e166c1e4906f07a6151673f8a0b15862a7446f8ad28a331f1c73f4447941639fa1e4c041036a0f1c4db85990032007c0ac813d01060fbc1f583c50cba166c1e98447258e0f24907925b1cfe44e46f39242888f01040da83c7136e007c1f783eb078a19946bb85990b360f4c1e48e7f14164bd21e4c1591fee183c2a2404180821fd41e485b3003d0f2602087a30cba0fbc4db801f094e03641e9851908a2111c22783eb0d6e365c30692591d46166c2da806924ca162c1e48ef1059e248a306c59b1955146602087a30cba0fbc4db801f094e166c1e9920507f60f142cc815900d249946f684538c1e365a020c7a30cca19741f789b7003e129c06c83d308a61ad43598e7d240a0f14693859902b204e403492650b660564034902322421e0c00d81ff0032166c06d804109ae0054114829504c20d4415889671ffe3662020c04b0b3613643068615022201046538d992426250c49d891917220da497f91390fb21e441c587031505114e00f85b307de26dc00f84a70b3603641e9845300d204cc0b18fa906a60b34167859923ba120423f82370a32277c491c07b1245114e06c801f0cba1e8c22983eb200e1adc1f789b70b360f4c8ac8cab995639fa491ce2f0026248c8694cab9b6232aa229c3ef003e1e8c32e859b07a6481493284531bdb472c3b3c31b2259114e06c801f136e0fbc253920507f61e8c32e92651bda) (ReplayFast.packedGroup 6 0x275c5378a1513aa264415a8c9106ba0c5c19a8a5504ea067c10d86b703ca2ac44318e61081a41fa4acccf7151d1836611894f0c1a36c232dccf714b9183606c836f189643748db862b0d6e4bc46d291390ae6307c0ba891911f62fec33b8679006e103413c883b1d7628422dfd22506de03643dc892b1722312c1c4860c81b3089406c873b0b7e04cc1b7872b0cb6256435b8d2717ca2eac97d4be5984a1fbc9a44959844a036439d837502660dbc39591390dfe36c457b8aff0c562564163835706a608641c086df1ef225ce482895092b31a1c8e147ef8ba2164a1b7c7fb044b25641b78225161a1fbc5398973161e30a431c8aa1192e375c37f8be51c0925ce112919491a3308c48147ef985244da184c5a90b4e2092112c30919761adc55888d115ee0dbc582874d12b21fbc569840f196e253c4a688c919362e9c43f8bfb0cfa18bc0ec822507020bfc06f8d228fdf23441848a6f191618e44ac8a9d16160dbc64b8cb7129a2e9c6eb92550dfe166c5f28ccf1ec611e4964854523163a7c4bf89730fdd32ee184836f12b247f454e4cb786120dbc4ac8a9d15ee368c5824c8b86120dbc4ac857319161adc5588aff15ee2c143a68a9d142a275481c89411276326c5c8802f18664d243ec8eb9081a0e5441d4c8b86de0c245858959153a29545828aff0e062bdc3a688ed86be4352468c30915ee0dbc582874d12b22a7454383911656253c4a68c9b174e21fc0f08225953a2c2c5828a15132240e453792551d3a1b3431c8dd722ea32ac24d86ff0292086437b86fb105a11fc437878b04da089245cc0ed00750fbe583874d07dd18d631686768897321425e8917193631b2194c54708961502184c7b912b20dbc1948309117218e41c4892b17221f6431a82b51c2922e631c8c97153e1ee454d8a970e9a24b44958ba717221f5c2e887b505920b2c4688c6517ca166c476430986de0ca44ac8309196e18e43dc83890c6b24ac5c887d91c2a37ac4968ba717860d8c6eb86ff12b50c264ac830886530ca4196c31b14e10ca64ac836f06521adc19686350f7244e41c491fa8c6b2a3454b8a9b153229745078a9106423d6c513432d86121ee489c892d12562e9c5c8927325aa2cac9728a82861329741848a74865344e436492df25b636bc74381a514d228fc753832d1eb60ca2196d23f230247e490084f5125a47ec7588ba7065a35ba1b7c36f0d6218d48c344e3902222e4271495b9102253c19a87d90432322a31ac9590c6a1c943588c971d0e1ee431c895a99570d8c15a833492b724ac5c8895a86530c7c1948a2292b733dc3a3895b0ded138e22084430922138a653c8ab1c81325e33080408c6b256435886af22924c2464b863515ee2bfc5378a9d07120d8c8f78f790bc625342c9887f023647c231ac63514ba40dc5c9cb930f7118d63dc892d12562f0c5d38b91194e18d418f8f8114a1329e18f8a428c6b18d45794c97a2924c242cd8db115ee2bfc92a8a9d12760e248b74635871218d2627c7db0fae41dc3a69318989744e43ec4c1b929e253464d8ba7248a2cbe593924692b31ffc3d080d88d0f4c0c58643418b76164a19fd21916a10c4e3438b2e81cb2acc2078ad481b3007c06c80e50c7219bc1898be5067e16f4724837500d211e418a92e8867f18e41329257200e3922189c6390d621e6c49386f681cb036400f8c4f01ca0cfc31d863d12360c4c35b85b316a217442f190f318d50c4e19f863d01ca18ec48d813b0f6603642d987d116a20dcc2f285e90626306c625433f81ca2c345398d2706122a2a072cc4f01b244e419f834115ee2c1457f907b230e1adc0728ab08cc7118437040e58b662d442e885e301ca31ea1a0cdb10d6e0cfc31d80d9003e16cc3e8837506e601a433183412326410c2c984710ba2178c8799215073234ba331c6b70c7a1ecc331813b16a20d642f1823d1fce34ba331c63d0c764cda19fcc4f2272036400f866f067e2bdc57f862b192e1adc0e681d1156216f43e8837500d2198c48e8b5121e617442f18958992f461c19fc0d9003e19bc62791391b6207340e882090b7a1f441ba80690cc6325c19f8d5916a240ec03e803b212d325e99b8d5916a1198e4e184750c12198a62ec5b30fa1313e3fd80d898970d6479182f898370e648704bf1859a0d6414a8139002527de16789f697cb12041e886f509a64b1a5d0cc0f0fb12e56457886e964710741e849678c7a18ec168807f11c2244401f807b00fa23fc00e854712cd282e20086dc9387164c2c7813308ea01a24b3ca0f21a510062cd8c1a83bf04ec5a88ef1135d058e591807e81b31ffc358914901b218e44db87cf0d62007c0b181df0a8a04e40c2917d030a19bc493840103a5077e0b180d90d62007c31c89b70f9e256c5a186fb0b1a077c0c2917d1a3e0d620efc01300224cc471f416381b21ac400f81df0c721f3c4db85450cde04e431c892716861bec4b38479215e249c4b381d300d20b340b1835692cf09940e78357059e24722a2c0111c5d077e06c8639136e1f3c35786b1003e151431c87b90cde24cc47d892716861bdc37d8747172a0e044938967124e3f54009801121a6074c46988ff081e099433e835103be26fe1638eb6936f1dac78d49af8b62492a2a2c6af0d62007c3dc892b172215124d2c05f0a8d262e00a8ff11f051f3e23f87690de9)))) (q (q (ReplayFast.packedGroup 6 0x1fba417ccef16320f923f7c7091d7a422c36f8371120620946928c66846b2bdc57f875715da2c2c3848a1513aa0f8480f91551376402425e817511d220ec5bd827913ad08ae0cb8b0b0ba23a641158a6f105e2a7415a87ef0b760d04632858f023611e423f8069025a04c42a2891d0ed60a9411a93011a160e0437f90fc8fdf03642e887ee905f29bc2e88e2f0e523a848df47ef8e52286a115c197161603645768af70c463a6435e8ab115860f843f78a6f04560f9438f929a845726444ea8a15153a0ad4311822b1282349445f887118ce2de427d84f9037e202441485a9019224ba115ca9d056a0d8c1f086230f8e169c115865711d223cc428887b0a160b92115ca1518c22644412886910920ad41b183e10d9a188c4ea8573045606fc45d8ddf10e22204913816f1bfe04a2410cff713491fbe0cb8ac3161617443d087ef1e351e6e3cd86f68fdf29bc74c86bd1562036457683e115ee188c50a89d51322090c3f78c3b1282349445f8c6716791fbe792859b16a234bc48e422b87c2188c63081bf104a377c45488510572200c204882f097611b20cbc0d91d321af410185730456324c0cb8a05138a2b9c8a78aa915d21ee449689331256240447d8b9113ae31b47bc8279097a3b942048175106a22ac4318c51033e0bac0f24197845603646498e990d7a080c2b9819713b2286457c8b01156645fc3dc892d126624ac475890111f62e444eb8c6d1ef209e425e8ee5081205d441a886b1156218c628819f03ca0e4475e870d048e19520cbc19704563a643dc86bd125a145c3adcba711d6141c2e887090b7e3ecc3ab875b1412272481f8aaa8a2f0c6c53541978456036474c86bd0ae6065c50289c515ce453c5548ae90f7224cc49588fb1722275c6368bfd0fdd0b8e6168f22832f08ac06c8c931d321af4101878d0f7224b4499892b05c623ac47d8b91132a276450c8af916022acc5628f2313ae31b47bc8c7707c21c2c386819685c724b449988eb174e229441082e3116a2ab45358c4507ca145a45ac7091f6631144fa8be51555208655e8abf13f225d45f2419784f2065c77a8ee51c1e46e23f7cf7904f21fba28bc7090e3a28344c48aad157e0f842d48321100e208445a80211e950b8e4758b97174e25243e38aad157e29ac5bc83e105c6145a7a7c07f090908ae3d0822a8a3316ec1a0858f08f21e14293422b8a3208ac7a74f8387ca20927a7cf6f003e174427789af00d24b742e88f4f20a6342e32387cf1a16004a7c0d1b910593dbe00d864521ad342e3b59278845714642e880d904562bbc54a8a051302090c366878d14362aec3dc892d174e299c66c8dd718c2169c7d8422b8a32174406c8a1b045531fe322848107a231fc6854a1b80ce16bc5cf8c6525b22d5c83449099bbe241a115c9090a323a6415380630ba23dbc2c9914d1fee04dc05b8a1b210e08ac1bc826b0412487c14a4f6f8ba2319415383791e9e072c117826a9a5f1e6c6fc4909848614643668e990d7a080c3c6859b103e30a47b7481f932a276457c8ab3158a29c431183e118ee1ee467f81bf125a24cc27d84f91012377c5cb8a17114a242440f85170e46031c6974f6f8b3633c27b1c645090224a228cc7a10a313d7637f87c30b3642ba791caf91566411c562451981b214642e887b914ce24b45d38aef1e4a30ec2cd8b510b26453446a81391e45146628c85d11e4a16bc5cf914d16a204e47918f4e83bf0b3c0ef902d00213c9632284810f9e26dc1fd4f238c8e26dc0094d2f8042125422244ef89de34ba28cc5d11d321af43cd85191e3726bc85745198ba208c46fc8b430dee1be43d9851916a23d3a28cc05f0ba2166c307858b0a7e0d5c1ad87b9125a2e9c3e3851915660f845624ecb95ee2bfc3ab8a151322307c3eb8c9d005d3a861638ea11cfe3a8c3b4876b0a8a3ade09c8ef106813a8e6d3891d0c8a43aa750c39b0732151423f876924a61be25d6c01f0fd117e609d82cf03be2eb41ac85f9046e00426d3c647059a369a74ccdb1230d39fe16781de99770e3465d4e7d8ebe104c33b4e3787360e642a24e2f8b7642ba591c64509022c8a702c2c31e0137b60088e369bd72fac6df87da9b9f36fc2d48ea09ab30d4c1a881331ab136be5d38d23197524e6322893883bb07743b084f29b4b2b141f18e7f1aef126c3294d59846201a2697c72708f216c42564d23974e23ac38e8f251fdd347e01b80350cf534561c687d89a2311e42564c6186e231823f4c55d0fd132a61e98ca9008132ee6868f6e92bf16a44af87c6996f0f8c38e8652991712ec78e4c1f8fae25344808ba7129e349480d89f31376317c5b3849704a2053c25c8dcf1e392f964968933125623ac5d388fb172227cc4dd894918be31b41dc8f7904a2125c0a78ef4975705dc0a981928fdf12f40ba883a8b7f24045d3894908022d9a1b7c0f9083a00fa112ccf7053e40ac4a8421b9bae491a06cd1e1044a325c1b780d9043618e4395866f0b7e2bdc5828a9d0e9a461c35b81cd03a22ac483185bd08f23924034815f02ae33dc2938593129e2b0c2e885e311921e7456945bf992e089410d872b0c7219bc1b780d91b6207340e890630b7a11e4724806902ae30942df860d863638522dfc7ef0fad086e3068aff01b22a741b78b0515ee16fc1739139071233dc4a7894d12a2326c43f8919005e) (q (ReplayFast.packedGroup 6 0x211e18d8a6c905f2ccc3e84821863629a240fc38906ba0ad44ad47f38b661c723f7c47108ea10d23d3c4ed1a211e961938a368f4324a4717479b974e1f1468688cd06d620a40cd8859038d1d6e02d88d90b591c8e11c81b88e3b00bc3ff4589944e2ebc51d444395820bb456243df95a20bb456a402f8ff6162401783df0d7a2ad457d85e315ae2c342e880d915e2188c22187b9125a24ac4758c03195230fc46f8e088b1300bc8a444438bca17a4870859b0b1216d44d784430eb516462c888210b2514664128ddf2226200a1efc7fb005e036457887a512820f7c28c83788d8f0b3499145198a321e84587835b18be2c0c6328b51123608e4323879a8a33336c58743df8f4a25040178b0f01b21c8c550800d0dfe273c1ef801f143614621efc0d9005e2bc458787a512822a84006871f0e3a0d7c4408afb0c462c344ee8999143a15cc5638d0d104a20a442488590f4e1b1c55a820307c231dc3dc892d12562e5c3f783df038d1fbe00182c103324b023d3c6bd22851c8e06c802f0f4a250439187a701b200bc3d28941161e273c5938a728f4f2d44632891b04720b34631835702fa04cc6be8d0a8e472c3c2cd875b175e1c8c55047a5805e1d8e6118b0c8eb72c3c58689cf186d1c8e2da89af1afa1c8c1188f250ed21dac4fb90e1123604e4393c2cd06ad1c8e1188f251bf227dc48d45f985160d4a2fac2b510a114e64758ca8897f13d453c44b788c2086437044439afa1dac6d64365991e4cca0cbcb931529010675e8c50805f1fec06c8573005e01040cb8aed1d962c2a0cbc57301b23a6435e802f0082065c9798365229e20548af43659926110c50489c9130a2aac57987b9125a24ac4758ba71722319c1b2894918be053c5c24443992612fc68984b7081e350c3dc80df125a24cc49588eb114a23ec5c88c0317c6110c6368bd70fb639ec07481d907020bfc54144b7959e25e44fe84b6897f25c44fa8aad096f1d5c3eb8c1f23d5065e020802f1d321af406c819701b212da1b2c71f18ea08d612887c4832f1fcc11a8c93032e2aac5798abd0e12310a11ad17f1981065e6128c930fae1f6c5f587570ec228344e68989155a2afc3dc892d11d6065a085c2c916bd010674c86bd02162ac40178b0b15ee036457686231a2628544c882350a0e15cc25b8ad3081e010454e89d3129e253469288c919362e9c43f8c6717ae07641b28c3f1cf614e453792550f5e037c0748e39150e05243d38bf680833a6435e810b01b208d42d7804114de16bc28f856104570c6451c410b81b208ac0178e990d7a1e3411a8aa915ce27145028981096e2b2c2078d430f7224cc49588a511f62e4460189530fb62fac61f8e7b0ec205c427187ab105619ec42380e9021602a2115cc25045600bc18d900e896f16bc88a8e930be908ae25b8235005e036474c8c250d7a16bc020822b097d17d62d78ef2897f29c42d7851f0ac20c8451d422b8d7a16bc020851f0a9215843dc892d1266229447d822b14d20c84519422b974e23ac3eb87db04fa1e343118beb1a462f8c22184bf07ca08aa221c091011627f4207844284570e042d7914d0456141c2b992b5058e35641ad87c50f8e1bfc71c814318fe4b6400544bf8c46347c4f48a631446103c6a181710216138a020c0411d263bfc6be44b79d321af4171c31b14bd08d6366802f01b23a6435e8573046a26444ea8a1515ee2bb45588b0b1586188c6898a6f05c6231c4a687d70fb61d1c25b89d3153912de1c08ac315621e7456985f90f423a8a171c3e10c4623ac5d38b79196e0f9463081bf104a20a44548ddf08da233415c880908120f0a11ac6cd005e036474c86bd04061e3425b823505c62aa455d8a9514ce1ee4190892b14622e4460189a90f3a29fc7ad8aca85c71b3425b8623097e26544ec8ab3158a0b8c54f8a7118ee094c15a87b9037e207c496849b119a242439144bf8c461b3425f8d130bea26e44fc8975151e29843dc82b506c624b44958ba710ee21fc6918b9119b20d943ed8e411b7e21ac0a6814905ca06fc91345f58c46344c1f08c770f7200944968933125623ac5cb8ba71a46229447d8b91188a3b0c68f87db0e3e0f7c6e78a5c897f25c44da89f5151a2a8c52f87b9125a24ac5d38d2317220d946308dea896f28244c28aab15ce2af457c8a690f7224b4499892b11d62e5c5d388a517220f9463087d70fb609f425e8825121e1d8c25f84b7208112f663387ab012908d635e823515522bbc55d87b9125a24ac5d38b9118061f5c3ed87470702369c3ce8acb0bf22354322848112521bd437e82370bea3d7211ac6cd0d7a080c3c68623046a26544ec8a1915662b141718a7107c231dc0e281bf103e126c39189071216377c7c042358c461af43dc892d126624ac45288fb17220ee45f587db046a347c25e84ef8636298225ec8eb17c6188c1f08c77188a3b0c1298dae87bf31840df88251bbe214416ec2dd0a2508d65518a5f13ea26d44b88ba707ca36ba0cbc197188908ae393801f09dd065e38f8dae805f036474c86bd0ae6065c4ea8a1515ee2bb45588b0b0c4608ac57f87090eae08d45618a6f0eb62a743d28dd707be0f5c4a089431276326c4828b91005e1b743ec84bd194e11a23adcaff105e2bdc3ab8623156228544ea899106561d6c47b894d005e275c3ec84bd04f205d4039883110de) (ReplayFast.packedGroup 6 0x1d243158ab3153e1fac1c08a0f0f722b54496893310fe23ec33b84051b2e183c2c9811b192229c2697c5af1631262e49787eb131624bc08883810d6e14245d18b5f1b0d343e0e681b89317044435b892f1a5e364c1c0850917461ed44c583a31b0e26964d285b50c1e343c6cb805f0b3126962c7859300be269405b8d971b4b155407e498b870241844c588809b2704441c085091746259c5a08c710a8e361a697c92f02220e0435b85091746020c04283a71a5e020c04283a707021ed490b82f51b56361a697c92f02221adc2848ba30c7a259c6978d879ab22206611912d06be22044a087c71c0245d26acca9715362a345488a0f153134be04290c12392017c8784d1f8e5e3302688c9af0b2514262848db09a171dec23f8929925226bc2c74cdb8c1e2f2a653c77b1b2514260888c97125e310c4d7914d194e14243be8fe3198326bc82a858e996f064430f4ca7925e044464b8c43135e45342c7859308f241540348131194e1df47ee87e51fe20bfc95b4ca78fd61ee44968ba717ca1bfc0069274992b18ac2fa4c7f89a641c2638c0b518e21664250859298ef163c2cd91e898a709645a14c4383a237c261bc461138d2f8e2108d96975b49e4950807c938f18ac4e3492988fe24a2505ca0b0f85148623f895c8223044419645098fd646c488383a31fc504465d18509022230da284caf515ce2a5c3898d94822324bc290811117461b043618bad0fca1ee43be874704061f4c2b9892d126624ac4758ba711f6300c5f18509188626045028aeb152a2b2c55d92351d3a13d468685a70b36016c63288e318a6059c87d82fb01be37dc63acf8d0bc1310e3be87470c4613cc654867703b2101449c8c5321f60be25f1c93311f624b45d391590aa22c8c1948d9718a603ec2028bd924cd1426933892d174e23ac3118be30a112eb6497852102222e8c36182030fd6310c5d687b898cf05e40c08116975b1fac4968ba7175a48d4187859b14fe319488383a318a52eb65d388eb0ae6188c5f18bad0b36319463a8c53074614266338ba7175a2a6c594850898eb2e9c5d6859b2075319e3428c5d8e260032284c623174e23ac54d89f11ff22ef43e285091fdd314e8308b4f0019310e5d186c1125e2d7c1948ff1074649da5d6c7c30f8e0d7c7fc4b4f8022004c78788d48d0b459c3428a8490cf1e1c3f5452197461b042d78b9f0aba14822c4c5af0b1e1b945d645218a4205dc30f844f0fd114862d781ada0be2c62088cba30d86080c3608573095e044464991970a4230440d687470f7224b4499892b11d6240447d8b4f160e2be45778b010b1245cc5a38b6b12e236947e282e71e3a067c0f2886711612d3e5d18111186d06b65d186c109d204448cb8c93035a2c1c57c8aef16021ee43a4892d1266240447d8fc5197a11845a74c37a32e324c0d6c1ad0b1e11843dc892d174e4b9c616cba712021f1469c86dd0e92003454d41ad8b3630a40d64c118842361a2c4ca9f158a2b5454484f505762142290cba302221cf400f80830d8216bc5cf855d04772d5c2904111925e11fc3bd8ba3022211344ae859902361fac1c086ff0d8213a492c841b04762be4534920b152d1136255858e8477021404183a7242e101423f8621166216642da8ff70f7224cc47d8c110cf504465d18c2d08fe24bc3bd808501061b0437a86f90c8e08ec598859900c6166c3098ff716ae39c430786170652113408887b9125a2e5c5d38589186e4a8c4bb88b4986f2b1456a8c4914e130b649785af1661307e1d08e7f00f51f3e31c87ce97ef11c40344beb8b26149c0be8b5696332c642c94be58c72462c37b8f970cdd1e8623f87a097471fdc4974b93874615123cdcabf159e1ee454c8ba31505142624b8251029e38e4284879a970b004c00a88d496ff003454a4b5f8bee06040be8599134b0ca44d24b3d873e369c03e4b1996ae149a50dc231137500e632284810071273e09d8c9513ed26ee37b87b306b126a6077803a92e323ec48c875109e609c43c9441581861052497c02f23c103669428526805f00bc06c8aed120f0c6c533422b845629ba479c62316ee1054329402f91e629bc017822a91e700bc46cc31b206922d68c68a5c8fdf08c44fb47a7993a2f6a38ec13b00fd00be01788d9160a1e9c57f870115ee44e406c86c10d86011438e85b30ad622d467b8f79153a0e043438f5b058e23cc1a8909309da1f3400f84ad0fde115a479c219010e00b45b5820f1206076464d89d691b3208401787a7108e236438085168fe707a410747a78e3a036401786c10fe62bdc5828a6f11e615ac3e685b30e9a188c00f87a70fd2424c5618a9d056a33dc4a78c9b10e22f6c27a840525962b4a479c7f3005e2c1457b874d01b21b0436180450e3a16cc2b588f30dfe2ccc3998907153a33dc45ac94f12a2349464d89191169241e0c88133215e05942f285e9019e151411b8357059a165c240807c91e7317438e47f3925e23cc06c802f0d8215ac49789070fe61b0c022871d003e1e9c849882112e20ddc0c8815f023125c63dc826104ca24cc47d8c5317a924be0178846921f11e484949098c4631d2483c7f30e3a00bc42387d111e71bfc41088d981b200bc360856b0d86011446c87b891bf035476448d98e9a24b449988eb123223ec45ac79109b2188c3a68ca916fd21ee67b8c1514e9))) (q (ReplayFast.packedGroup 6 0x16a47108bcc984731942c787b500be191c2a389eb00751bb63ab918118861bb421b4757a5be2c22150c2a10ead2e665688ac115d62e6455749679a6a2bc23abc59b16ca465c64981110ae6339c35f85bd0eae04746218d99056a259a08ec99514322c1c5778ab315aa37ac08e49679886400c4b38c2299cf461496f916d18861bb617691f28543339c150857316ca166c08886bf0b7a1bb467886231bd6310c6089077179137ae583874d161d33c6575874d15e11bb63768c4319e224ec5c88deb19ee30445844dff8ada185c08949678c4630448b390028de7020c95246ed932a28645838aef158a2acc08e8ad48543044467386bf0b362d942b989af0b7a16d44b38df90f6a1884323926f1bfe0374700847f0b161bb437980b901ee3dec0f682a1052a0e045e48e05932a28645838aef158a2acc5878ad50e9a04725e4cc4319e2250449d8d25172237d415a887122ce2f247044e018a32166417d82fd026e07b41d64dff81da15b417e86170416045a6fcc2c9059649ba6facff314cd37c6255874499cf2d94673914525be451c176921a99cf2d9436281110ad216c43098ce70f6619143238f5924de03b428c804708fe115c07c843499cf1ed416482cb24de25bc240851912ba0bfc1488ce692cf24e44b384309bd74acc5784dcfa2721d245814dbf8e7a36be00f8dad8b5e36ae2af851e893b130c24e80d6865f18ac61988f711f62e9c48089511ade0cbc36f4d978e9a40926c9c3e11569047627a83e12122402447b87170e2a04726bbc7f5022134d65638ab507c2455a685c40f19bb33cc00785dd0e9a2a5450289c51302471c1af902519ee379c69f871b0e32253c4a685a9193621fc412867d1e3e0cd2608c71305da2b1c6088ab499b711e42d8858e98872e4c5504b8580222e12608d1a91a112e8e1858a849727400454d4b658ffa0442591cecd1491217657491c71ef104765cb811d19011d5e5628a8f157e2aec56383310e124092360c01901f9047608e85128b7b154c2c8cbcb0a7e017c28c4415a06e29ca198cabf0eae2b1a17acb65001904760a6875a82232e8c088811d05ea2c1454e8aff0b22105435b8ab106622c1457f8b0b0e062bdc3a4862b153a00344a189050dba11842c4d1150a32336a198cb0b0e062bdc3a4862b15a62ff420788f7174e240436e86df08c20cc42d7858e86632c2c56184f51ade0cc47f445198b1e41b42cc441582222e8c17a859122d50bd608e8c97022224bc31c82f50e56329c33785bd14aa249c1858b430dee2a1c3be85190a890bd608e8c97022224bc20a877b0efa151417a8c650b26163c09b812d08f2247403481cf1be10bd6088811d192e0bd48c34519a1f61ed220ac1111616047431c8a9d125e10546328b310b26163c1de811b08f22a1c4c586ff1725105608e8c9705ea044408e8639125e4a7468583bc85eb310c4d741ff8582381208ecba30d86080c0888a9d160a24bc2b9811d0b22044417a86cd15ee2bb43118ba30d822a745828b0b0e2600341af89411276361c692887d177a194c0ff8589125e1df43bd8545074a2bdc57686231a4a32a454e8cc100c614645618af715da188c53782b50f6a0ca459190fa8777032420a42f5925e2e8c0888a9d0ae62c14361820305ea04763f88aed15fe1c0457b87490c4628544ea8991161600341af8fc71282250c9a38cdd1b0e0a746928919120a08845de8791138e12441dd84b11e3a22c442e805b102200240e38387023a0ae487e4b939a6a2eb42a242f58b220bd23b9c3bd0ee621c217ac11115da2e8c5828b0b0e262a7449782f51662164c08d83bd150e262e15d835f001a0e0c76943bda20e2e4c3f542f582222e8c54e859b05ea48e20ffc9d513222a1c15d8383066e0cd4438819912ae0ef405681fe85eb2c2c5768af717462c14389859b0f8625046928bbd127621f41e986230d8224bc53782b5037e1fa456183db065230444c5854504da35dc17a43299bea2b4a17ac92f1aaa0ca43da82f52379361e14d87511f8d35de36689d51322191c32287eb123a0e0404d8cab101221b44ab4d59899e1212697ca850616294a63bc26506ed308e27a8aca96bf020c8e049a587461faa4c5cb5f1aa9259e041801908f604f42cc48819c92164c132815700d116f662185bd1c920ddc0ab8592822304442c8c7f1125d14663d986ed24620bea24bc4971aed1426533862314d1086e15a8eb0822336c44978111192e2e8c284898b0d0a34bc3a386b704362c1c4ca89d914322be454f8ab316022b14507862b0f722b5449689331256240448c88fb1cc232f420284090a8e41bc22984610b26271c3708ff70e0e08840a185188437086c2c8476789a6133c1e8807e8b232e8c28481110d6e1d9a10dc92f174614244c5868504361ed41588111192e34bc35b89a505963d6c7b587b9076e24b44958ba710fe24048f4859b0b1e164c2c884610236050c440835f001a0cec24d824b214a35bc36b8221142226344e885191581220654b8a9b15321e6e38189c68d0b020c040878684372e8c28481110d6e24bc4c589671b0e35643108c971a5e22043cd87b9125a24cc5d3868511f61c0c10d4881925e04445d185090d6e262c4b38d871ab21ecc611888112820e0463b82fb099e31c26c3cc7f18e22d042a3498b82221adc2848ba3125e262c5838af91602) (q (ReplayFast.packedGroup 6 0x207c45f88790f9e0f6406485a90a210f661ae82b50cfe169c6f38e1f20261d842ee83d88f9f1c9412380a5063228e43e78243062e3dbc52a8435106e1ec62b584f11b1919fe41288291006216406182e5062e0722075c24715862a7458582b515a613d446688c7107223ec3d8888310a224ec438835d15ee275450a89910ae61f145d78d0d0dfe126c4ad878d261e2ca474d903915da201c4078825105218e4421884f10d2225440f80eb070e104c2608f8d0cfe05ac77a819f244d03ae15a84f5119a231c61f80ea870f0d743e28baf09360ad47c0816f05e30e1c64840eb856a13d446688c70f62220c42888bb05e237dc208816b07ce32442898387070603aa4adc247153a0d745618ad309ea0ad4428893b0f8a2ebc24d86ff1a1a21c44a78af7160a3dfc5768f97161a0e248f1863912b53e5e3fb8b049f03178446e88e3100e20441c28e429eff275450a89910e3e201c3fb8b0d19ee274c3b085dd1c322c727bdc717038a2dda7bacb0b1a162bb2127c2cd049d0d9e74e8366844b1d2c1124f4b859e3d2a791c3a31e453dae27b90b69b9f1e346e74ed380ba3b4a7aec2cb209d24f63d9893c849f44bc1274cad812232b2157c7d3055d077e09d81de8113176c0444e19882638627a5c7b325513c9600a8f7a9e471e047bf4f1f9fe243425a7c015169d147628e92f89e3b0b348cf4f0f8bee41ba46fc56111bd2cf63be8b3c9b9f19cc6e74ef5856a4a0a779c549252925be4b78c649dcb17cc8514ed384d242c2639c64318e53b3625590789d9718f48264d478c8e351a30ac32b0c29322e2458c8a9d87021482b4e9989163c7273dc34525990176134805c9c1b1cac7064e698e9e2c7270ec38d0ec21f7a3e7c7250f9d378604f92269a1718e439586691a1619aa123c7f9048d35de1c48cf71bc232426b0cc9311990dbe2ab854106de14fa64acd61156d091e0528ba5048d266e2538668848f091c0528a7118020c6451d48379aee3872198c5691781091e0528c01048e289c18c8a5c848f1fd405282471d32300471787fd066218e4732899b14d229b45308965135627a45398a230e9a13d467b90251bce253c37f87190e36166c2d488bf0cd219ac4128c6507a6239c2898195035202fc40186fb082218b42308836933718e47328c010f7a1ed430782c918ca266a21ec31914790cc61988e7b1cd210f48b38e0923ea373c812443d856a39ec64a913919ee1ef44a6856d1d6210f2751c30315013a866008a3c9d3302946008e0e9cd329b45398fad1cd229aa73dcafb15e62bd489c8e68992b44dc5818c9512750cc655e8ac715822afc1988e698e064092717ca631c430c645164e1d8c721c94334866b240a39a2707ce0114b6381618c8a249c030c0c1868a229bf329d41868a269b470c0c53c4d778c721c94334866b240a07440e690629a6b18ac7854d0ba40a339e95c8f970df533765af87ea887b0c6451a4247848e10f43fa9023080a2bbc57c8a9f0ffa308e5878b071bd649f45ed443d848e2b1457c80a50ae61fd43fe8d330239091e12385531845091e3fe8443048e2b9c5758acb09ea308c2b48aa9081e1fd466e8af0848f1ff41238a970fea310a123c4430ffa339c21e8af5159a2aac389835f09ea0f84659800d0b52169c4a0893b1a4a2e4443e8dfd0ca61eb43fa8afb001e46dc75c9015066a17741238ddc887b339c3fe87f50879339e2b48c23814a1ef2221c7fd157a2aec22187f5158d194632882e4982306ec7ba46d39c861b4c19b4bc988862aea5ccc4f516cb274c591cdbb1299258e13280688eaf2e6457a45bd9596298c5248cf5159d131e533870114d504466418a3e814b04443fc80a4835b0a7c3808d6280eb1c0403a40a5835a04440528c971b5906b65b280a5022216bc2af8dad035a3a4c00f84a9098e4792052cd77014a2af45348b65014a2bec54b81110b7a2b9c35a81a48b7b029457c8a9716ca2bd450489c9130a04443898dd71282349445f81a50d7e2aac2de83e11bfa2b3432981c509ea32cc04a85130b52030c4b140a582221fd405242a196462914524875714a10296052811105421acc2de40a582220a8464b8dad02220a8435a8b6523022d9408880a505411d5e315844e814b1acc35a923f0eae47e4052849510bb1ad40d286ed862e296224ac3171485029627a8a5d14e6385451f8a5f12ca26ac4f4835f1b460e248128de7081e253c4a68d3f0e361c642d488c9193621c443f88290a6e3a5c3168337014a2022227ce1d17f50a8608882a1092a06b62d787e9089e1eec5cf81770359125615081110b5e36b40d68e931cad0a866bb82a0865f0cbc1768dcf158e407c55a432f96122b045579139203d0a8619781110dda1afc24a85b105410cbe08886ed0d7e2d942b98bc91926465c1979023080a21745778ac5156637ac80f485d988600344a0893b1a4a2e44608885d15e13046608865315820f84557432f9c0a310c8cb896722722f345748aeb15520cbc5654bcd87be0bb42218aaf227a407a5e4c1110dda1afc5e48cdb0543100c15046ed96ca1bb224acb65022215cc24a85930b1e017c9044bc998ca044435f8b650ae637e461184959c0a10f6621843d18222aec5548af1159613d4685443d98862b44584898d14222b048b38aeb155e29b431183e107120ad46dd8893179210f44a6871f092a) (ReplayFast.packedGroup 6 0xfc01d85469fe7155c5e04d9781ea365c6e94feb875a4bb27eac2a503da08527e6caf915de188c5bc4c0b8d76302a2fcc5f906ad277e2a0853f01de10741688fcb13bd3bf61e783cd1df93f263848a6a9f8f03ec7f84efda412166272ec2cd1cb93ba629f85411dfa10847744fc38d7e302a7dfca711f6b0c5c52b4ee99dd23eae2cc90050b253e6e5808a71160e33d452b4f9987163c227c6cafb15e22c2452c8b031b9e33d45394f81858e0e647f34f099e1231b27bfc303061628fa7bac7d1095a424a263c4c714d93cd60af80dc9e2b0b3c1668f1520953bf629f854107963ba42cc4eed87320e6c7924e8d8a7e017c2c74df184d20dfa5adc26916b530ae07a8c2a9b2f2f3c17e4d91807600f417e4ccf8c72333c64785969b1b0e048334cb5917e3122647c1331e05307e5738a4d15de4bf45744bc9873a042a504ca0915f52e6655d8ac1158e2afc03a8a469727239457847dfa2721f7a33fc67f15792d9603b8b0e96b71d146f88b5a91a718f431d8fb5003a244448f88d31dda238259ec06500c61d0a58dc315123528265878b0916062a2c52c91e71b9e471447a8c8288df18e4396847925724b1c6678fab08de166409d92e893e319bc00f866a937f37cc00a8ff11f6e26fc58d49db81da0b4469349b19de208f24bcc2c705f118d6208863492ef04cc1ac495b858e0bf2471cd91196923766478e6491870a6c3c9489587422252421c843059e04ec79a4895827245f44404883862e293a440c0810bfa216460f456f8ade2f0242cc48107f5210e3be8237167a19143eec4810df91f3e3ed87d707021d1c6d343df87be2b2a38dd293151119fe5e48ac681d7091c2f385d101d62a4454b8a8f154219fc3fe8a9b0e9a1f5c4a788c90f3a12d4546467f848e179c33ac7f9152e2a7c3fe8c4289f715b46cf44b58ad224c21ecc7fd15e907fe3cb871509c103ae12385e70bca17a42e8896513d229a45308e3f14e609b41c480eb0f5a18ac31787f90ffa29c45368e1506be404c80a87dd0e36169c2d4894d104a21fc4348e8c81d7091c2f38a730bd2179471f826d14c629a42e881ff14c213d44f48965201e253c464879d14be3a040758a2283ff091c2f38a7314d2299c80687f914e103ae46488710a6232bc0ff402f805203ac2f38b0d005e2a7415a8ac315a613d457b85d106ba12d431086230c5618b43178aed15fe13ec3df85b30ff61cac7ba803913b6181c30481a5103e117445f8879008a0f6451c44fb961a0e241ae82b513aa28544c88b0b202a404c4e9849b0b52253c4a68879174e21fc721867e896b2d94586402981d617442f384b50f5a00a454b86230c5a18bc3fc8a9f15422a3c4f8896d13621ff454d874d0fae253c4a68879174e0da45938d0d18763a6c24d867e870b188c3d58acb15d633cc55440298ff21eb42f385e50bd217442b98675005226145048fd515f62be413691b7202640543ed85a70b5225345d3887f1c8632ac416886f1c1500a62b985d10bce19d43d586210bca188c315802909f60e144e981a51086253c35a88c90f9e2b543ce8ab28f9f274c4a68ba7001a1bfc3349205258e2bf45678cf315590e1633a8ad713ba2c244cc8a1d161e2ad43ce8385118e2e9c68644fb89f6210c356883721ba2b3c3e78aac9087471c5658aa90f9f1f6c369cb830f3913ee5788b030d5a20da014c6230ae617442f3867506f21eb431085e50ad21ff43e789d3034a253c4a686bf10f22e9c43f860b0c0a182427d802906323a0451d402986c6003437f86690cd60fd477e83eb037607440e6845d05ca01a401480bb0262059227dc62f0c5a188c3d68aef238e28144e2898115d625dc1b18c611c86169c33f44f98c16221225ac0eb0bce174425a8abd159a2a5c5cc8afa896b03ac2f385e50bd2174425a8a9122b641845508a8f0ae61fe413689f112da26c454f84f9151a103c3ce90bb1c32231c46482b705722e5c4a780950fb635741c78811163a22c4402846d07aa0f0a27cca9f0ad21ff44988b92896b1fe407585e70ba20ad42b98675096a27f456b8979137a2b54809838906ba169c2d489d3129e253443c8871174e21fc27d84f90a16390c19a82e51052066440444b589ea0ad425a887310a22334446893b129a1e7400686d30ffa2d9458487130f9f0c645788e8114791b4e4e98ab48ceb0ad44fc8975158e2b141ae9013071240544e9849b129a2e9c43f86d28bc332d452944c1989228f225acad517322c3a1ecc0c717623f3417240eb848e2bdc05280eb0b660f64311862b15da2bfc7068e491a7a22021ecc0eb048e2a745698ac309ea2bdc3fd8b050fe22c346dd874d070f253467b40eb848e03ac585824715ee18ac57f862f0c5a188c3108a9d15a62b0c27a89d5142a26442b983d9160a0e1406485a9187a34321c2c62f0c5a18ac31184f5070e1c6c14e8e9d1282250c49d88c9123221f433a85370a6212d46cb8384896b130425a8794870b05cc2f088dd11c6212c408816b070a324233ac67519f90e1e1ae82b50f9e169c33f838710ea0e2446147cf86ba0ad427a8c3b128224ec45f88c910fa387c404884d10da489c0b5812902de14d21c3c35d056a13d433f880f104a21d443c884f10d2200c43e8c031282489c0b58e271f1a0e1a1ecc24715da2a745698ac309ea2bdc4ea8a1513221c943fb8b0d1c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80449080eb0bca39fc0da4977a03626ec73f85e500211d0e274861e8863238431c8d270861079e0f3863b0c7a01f20f3c081010a1d0c03e81e7039a3c723a1c57307d619a408086ff135e270c3a185d109120dfc62791d9129e25344648ba70f8a1f0c0a7897712ea27e41b58e3892ef2c9c52d8a631e8e288a4b3ca6926222bca4adc76700f924e6198800a82c7058c1f5807e924317a481b443191fe03ac2f2843091ff17a481d48e19d02002a336c9af090a2382119c8d30d8e0b34119835106b2239c0998df10cd5199e0428639046e199c148866d0d8e1d9e1678be88cdb19b463146c79baa0fac03e4667846e18e441982cf0ccd19b616688e71e39199e11b86391b4e1bf46ea83c700f910c623f84310b6a04644d741b591a606d447f866d07d60fd433386c700fd19b63368dd5124e1d9a47fc6690cd60fac4938f1506a106d647f866d0cd22cf40da48ff87d60fd478a807f11ce19ac363c6c70e85239e49389770369002e3fe800a91c30d1c2cb4767859a0d42324cd5f0fb513e613381d6870b006c6ea437f951629cc1838a3c85432d441198229138601f2075cfb7061a3eba04cce7f1375002e3db800b005300a4075400b8132181400541198c7208c478186fa8133002c2e882a106fe1fe42b9867f02320e1457d8ad71c122ad45848af1187e02646844385823a19fc62783df129e253427a8d25174e37d41598871070a2b9c5948af486ff0a8400585d10ae60dfc63587f90cfe465c3b38118879f0b1c4ad8bcf05f50dfe16382a1001617944d087f91dda349c6588647062a49ba150c7f90016174427c837f054231ac9a4894d174e340c1e78767208a1f048d68d6f0c911d9e9a4894f129a326c5d38b2e86ff002c3fc8d730ece13e42f485e5058e44ac3da8f590c763e1c7f88597073217e42428ef106fd1d9e3038d9e89f3002c2f4856d1b3e012c27c856d0c16276c08b42a197f2397466782cf09020a823abc1010cd2128c03444bf897e29ea38dd1190db90f7e1ef8acc88df28cc51b82ed146110c66328b510c724ba46478594879f0f3c60d8c4b263241dc99f871b19c90f3e56a8af9161e2acc5808c1515110a864738303124103762408c65135e0174932400b8ff20a84005811d01ba465c4b3838b11fd037608e85730cfe046472e80dd059e2d443da859b08de273a06ed26f0c8a120463285b10806257449c87670861002e47087f90542259c8cb800b070223fa005cd2711c20a841b287f912ce1e0c16385730cfe046406e800b24de06cc4bc400ba272465c1e683cf0b1e166c3ab87c31282250c64d89190016320c8af8bcd149d002e00586131ce123863fc82a10f151eee3ec894f129a34945d38b271be91e2e16389a11cba49bc09d8e7f0b3211fc77642a18f7616c43c580dd13c6272c1d7808519c60e044d7859b0ff244ac470863b0f6a0ac41a582a10b321ad490281009397278c1c087bb0b361fe43c5912b1a4e188431d88e1027616642308c1b18962bec56b8ab516122c0c58791e7139644646194c1b929e253464d8ba7207e49124f1c7bb135e166c3c587f91cfe44ac4dd8d1d0c761ed415882a10d6a0744080866b07a61bfc60d8ac71c122c2458189e3161d306e89c88ff263241dc99f862b18361f0c38dc9410e36326c53d8c3314ed306e56a8ac5156613d422742a1941244e47df8d9918364c6483b933f220a0a8260dcfbf11fe4944915871b0e0635fa492d31920ee4cfc66b8ce491ff44e460d87d88f772d443c5912b0f76349c4dd863b0702238648888ff11c224948f6891a8f771e2c89592110b2604cc2c78b5101ba041468e863b08f611d44e180d702021ad43dd8d6900963da40c94d1d922223fc47089251236248460ac40f1f3126ee89582c71a4e18ec16891008f1718e460a85b5135e3c0c932823124ae44ac23f858b090226ec73f807d0f1530566328b510c7245342c990af22562fe41a7872f1a39040633682670cd103763fc901b027215cc080867f023a046406e898f12ce1c6c3e18a1b8b36164a38dc93b1722184689c8c1483bf04e492740dd8202020c04087f9205a184450d85b51cba49bc06e81de8c231fe481d902d0ae6040433f8119203604742b686110b3626bc72e823124de27dc237c35b08dd18460bc808322f63ab430f446f8f8e250469283031be90476545871b1501046608e8af882031fe480d8139023211bc8258101070218448a291392081184609c80830d6a286c2d889af03a2409a080c1391cfe04040c386110b25412e8168e5d00f6411e1678bf8a07740b409c8e7f22fa01ea816c08101062162237c7f92036046409c846f205a451489c903b070241063ec894f129a326c5d39245249e166c81fcc3b248d40ee80d9037827239fc08081870c2e164a816c13901061ad450d86170b6226bc67181d10202061c813c59922ee121431d866c943704e42c9446f810602043c5813908de409c0c681791e06286c03441198ada367c0258c67023140ae5a885b119c504660c781391cfe15b46cf804b0b2616d406d8118a04f020c040878b027218e423780d70c3e16d44d78f030462495c4dd501b82720b1c1cd8ef1135e493a1bfc06506fd307e8cb8c1f15d540365348a7314e2409c533500780ca018c3a24cd799ae31b24e6c989139a28344135005930227145028826a003) (ReplayFast.packedGroup 6 0x4043fc873d00521a4414389af0452238c1a8826b058e07548908dff11cf012410a48e38102238a141c22901020a0c0f78dd50e7a075413588e39cf61ed2470c7ef193e22145cc83e1156a237655788d38e962ab2442d077110a2b1c7048d2b156922163ea82ae8fdf37ec57847bb871603aa3c5c78b14e61eec533478b8f161bb43ddc7d9129a48ac5d38cd08f170c0c53f409981320986166912f0051026601482610d361aa43fc80991e361e2c3dd8b510fde004402e8f8a8f771eec3a387791c7e3f8c00a8ded169e3d5400e47bb92d612044ae42618ff200a404c8f1b0f16187473f8261007a1cbc24080150ef225723c5d02d266601ea363c0651b351afe26784cb18e5199e11683568c3b06cc5e78b610d2114161498788894b1d2c380862508631b744b987d8807b00f401f8692879f163c2c9813903660f2c01f437f88522c821b2c01500264002197cdfd1559098673f903b1f160054009803f04c10b46349868f05221e22156c6a903de1a4a130d0e90a09093e3c48f2a848f1a440fa81af264242020d9c6931fba1a3a021c6a9085e010c0d94233899e132c34742018d22134c34941e79e961ed20d9c42f007a1a4a014c7f5005103f67008e0481bb3e047f883ce8133019c2d890ae80531ff400585e3048e1fe42a98541204600a480680dd084210740f3878306ca00fc16687b5036e06cc8918ff104020e041cc80fd1f860262100c2cd17e20d441ac82612685079e3c580ff8606047206ec00b0bc6091c3fc80290cfe408c20285531d1a166c0f3919701ba0e0407f8431049d037600585e3048e1fe481184050052154c746859b03ce08cc163919700be166409d89af094a403410083511f1a0d6c89c8c1f01ba0cbc4414233a32e19fc08e80ff0466093e57d832f15e108ce1c5843081ff2c3c8bf80fe84030b1c693810b079a36420f3c00b0bc6091c811805f0b3204ec2a98e8d135e12943fc80290cfe101472e878b24de047477e8b430dfa1bfc3a380ff03ce2bec55a901f15e1079e1c587ba81ff2acc57c901f15dd00a62f190230aa644ac01489df083a0dbc7749047007d00a689585e30ff2408c20285530a823a3402f859b0b6a26bc08c859902763d5c16883c51a4e040435a80ff14122494218400b8f6e002c01441df88de28ea005c7fd001506d612e89f6820718ac36f40ff95f22c3c5838a5715122c043088c9d238903ae5878aef160e295c03a8b00813308048a2400b8016026411980ff036a040c3fc811d228e45141c081df01d60c0c70a41dfa45a1c4c91440ff820608cc07f4103846602641c0800b0ad21acc3fc8103228e46bc0f384311896166c4a681df174e0ebc042828b049e1f141ad89f711a61b1c00d91a1086a106c0e7813300d213b41fa8454849f4944181904483cf18e41c081e705260a2c8c586fd0dfe1cbc7818481135e04cc20d835b0c92174485741e78c72093a081c7f900161acc1198099070206d48ec82ad06fe10c42cd81df075e040c14581e7059e04ec4fb8f35017110c6625923712990ab604c838104661fe400581b523b218e415682930516462c37e86ff0e5e3c0c24089af0266164c2e8841b06b619241bf441b8bf227dc166807c855b18e404c8233049f0ebc2f48d1f24ae26bc0ef41b58ad2011463383af010a06d2119c0990702002c2b4839b07322f043fc824f00160ab43fc85691782011c04c839907360e043598d730862106c57d8b0914e629648f382328837011c625894d174e18743e1859b067e106c2f284e908ba187c2658bab0b29106e00a841a8c3b25345d3894f117e411430e84e908be0f4c3338703158245845684667a62a2afa30ec0150026004400e930f122110c657c8b0f16023f8c274845d080a3c2220dce3f002637b400e8f931ea90ab60058569178202641cc839b07023a043fc824f9e4a17943c5919704022bec5848b0f14e62964119cdcf1ea908068cb913901ba03ae3ec894d12a22e9c48c87c506d2044453640dd95f22bbc5838a7111c6295a04cc09901d6037407fc7f91c02047206ec0dd01020214075809900161fe433f811d036a2d948a2838b07be13d411985d1040203fa119c11d16ca0e2c915922d0e260bb4324836914d1080611b8e7f0402318c1a8926f0f6612046328cdf0dfa166c37f87471741080673f8237040201745a1824e840339fc6328b5900fa239c3238da11b4d06d62b486bf008a0ccc30e888481bb03ac04c800b01ba1fe408e81b50d7e2d948a2830d08dd06d6699800a81bb03ac04c800b0ff219fc08e856f04022d948a2838b07be13d406e80ff9926465c89c8c4b129e2544915887112320acc08840dd855a23fc79285e51cfe03741668c630472191c47381b881bb13a42f2926f03aa106c3228c651b1603742cd89af0e8e08c413587d90dfe303a075c099001615a45e080eb010208cc3fc84311f1a44e40da88dd01fd06d621891970ad22f0416383011a4e0764144835106b606d460f4431858e08dc4d083590276093e72e807c84670b1c3fc82f905f63a7c0ec828901da49bc1a889a11a4e0d6c8cb8c1f25fe44e40dacf9b127a2bd45348f55149d03ae2b48bc1058e0be40fe81a7035e06cc1274099801615a435987f911c224e402380eb010a020433383330c2618245a88099046503ae49c88e10ff2002c359843112ee)) (q (ReplayFast.packedGroup 6 0x1db43f584a30d220bcc26145fb8c6e08cc6468669167a1d5a2dbcc8314a9130e3f589770986190430e44c38fd60e9c4bb828f085e1a52251c08313611146320864300f500ae2d7824705ea18dc3da85e70202164c05b8b190a4e147c096802a87f72c1c6418a5685eb198400f42478fee16bc3fa85e70202163c2308e930fe2465c123874707f624b43dc8aff160a2bb45858a9d05ea3f121fdd197174e240418a91891a722d9c5bf4315960e2c047e28aee848f2fac3f541b599222a7a080c8590fee179c0808637225616bc3da82cf2422164c293851f026600ae2b0802a8203179c08081b5003e3a4c63c873c836b04043fa86cb0bce273c2de85af173e163c5a8813908a206d4123907d0a3e1584853424788a21184123876703d61dfc7934247862624444b58747138506d60da87b50c861a047a787eb094644c20dac2cd1f3d040608083151d26091c2fd85fd036a16348cc876d036642044cb825700fa04ec83243158c6e0fc489589bb0f69091e2de919d1d260fea0dac1010bf617f46f48247233206cc32086370b6e0c5403e866c8203179c2de89cf02021db43f583a1210206b40da81fb8b1e2d4449441b5a10216ec8d1807f0276166426184cb0d2a07ec15387a904d206d20d6c641035904062f381011395273e2de82e7217a0e74163877f1d6e26fa4e5c5bd0fea16bc5cf858f16a204e423084511252091c84089110e8e1fc44e1cb850a8a3f8c4688b66820318dc895866902021ed476689c313770b3c01e49298466190c189470995fe2bb43848b0a83df07bc88645198a3212147d580651fed21665a587750c7e397442182cf124225ac494885887f719040d683fa8b6f16dc2dc82570e7a007c0d949b18fd605f47d5859912f30f2c4cb49778efe33724b9c00d261e29724adc2c9225d1afe35f8ffa927b07c415546bf88a21afc7a7488185ce0e744218e5d1ec2220249cc31714410f463d983d0925317ec2fe8014924b46cc60f49218bf61dec23f87a10b32191438e4881910226fa48dc63920b523fe0688524812f3a4c37c8e93012e1bf2471c097003d238613082330b3123563bc8fb88a431ddc29048d3885e06ca442c1f11fbe35223f1c233079606ca3ddc6a903e2414401e869316c20f2c17f81d50a311e2e3bc86fc8ecf006c009842f0f02359a123c643059a004c8c88781048d19b63f190808b7b0e7c82441ad8efe10a434740db8fea0076014809901b61904321863f003a04e40c285be803b1ff401480db0f161aa431f86410f6602642e885e5035a007409d80110bf204ec00887f907321b1c3b38ef10cd906b604c85e500521e2c35386a901b61ecc2e8801d027600442fc80990052036c31b863f0ba20d6c3fc91970b79007631b86430c823b9c83a801d123606b446a478b8052036c31f86430c8202642f185e51a6610bc3c58bcf0a0a1a523c5c78b21021a5403e82890ecd1e2e40e828d12b516fe040807b059e0f3a2c6cb6f0025106e66387d68807129c20142af8dfe37ba141c38b1511036e3fe80da84c3134426a868e81b71fe401491a30052098434d86a901b6026414182af1f161de411b86fd0b1a12045ad841a855f17a435080111c7e3f4c7f18ded003a1d1c5a78f548507026401482610d4e1a6c35485d11a4e0a0c1579189236616fc5368a7314d6296c51f838b00e916fe14182af232e2c9a2dec283055e1f121e7c9b106b10abe4a0893b1a4a2e4415783a9958e2c245818af1189a2ad2197c289051a1a42130c09903ab181c3de40db813200a4042932509a2135434786a90f6a349c65c40998ffa00a404c863f0c6e1fe48cb86430c82036c8158ee700fa01ec00e891f123623543c48f93210216fc3548915190637b206dc7f90052026431f8637232e190c320807f1cfe2d441c0859b1a621aa435380db04c207543e183a884c3036c70987ef065e3bda0eac93b1722250c48c919703a902663fe809881b703ac1e78e130dda0f3c709919704c22c9c4a08d2501b50f3e1e784c19f362bba1e7d197079e2c245398f5514b10f3e3ec894f129a34945d39189236609844f98a6a84d716f45684261a32e31020f3ca37063a294a04cc261013104162169022813300a404c826b0ff2041434d873d003e0dfc0f3432f8fde2e648cb80eb0f86250449d8d251722327c06d83e1038629120eac7d9065d04160148099010a020c10082330b1e16642d889af027635a403f81d508520f440828d2703f504160f881051bfe34cc024840303a219ac1318216865f2c246418a58852f2b1c2608ad684d711fc3bb892881331ff404c424f84621ca437b40999f96026206dcb990fb21fbc4f9832e81330264014902b01b60756871902281b71fe4014809920564c6c06d86a90d36075439e91970d4e0f3c3da82c70506093c09c834f240e1e2c2cd89af04d60a5c69787c312762e444a18919128234943c987ef193e22145cc83e111a62ad23c5c9c30b1e09ac1e58dca849f40ac98d86a90d3607543fc873d0b32164c1e589af049e08a491d8354879f1fe401480990d36465c35386a906b61ed4163834516b216642cd846105061f1c4a089431276349448c8905172223843c590770f263bbc5b3933f16050a0e58787bb1511036e04c87f900520b4481590e3007e0f3c1e283cb083e16d44d783fb0b32036c040861d0506) (q (ReplayFast.packedGroup 6 0x76448c896b125a2b5456289bb13b226542b9832b00823b7c54440418c5619e4208841309ea240446682bd10da22b402041b58fe20a3c2f384a3153e0a9c223810102363f8c3dc836702f604dc4968b8b10fe438c5f68a89070606d2153c7f1153e46c415382b514e10a9e0158ac515aa13d44bb930712520a9a251c28f0f361fc42f390bd058e1dfc7f18139094634423cdc7f1236116f62f387f10fee10062fd859885231c0c2f38ba71202339420089c6851f02042f387f70fe20a3c3cd8aff16162c143818447023616f454e800d1316250c543890507462694824829115ee3d744e384611ff516f614787f10f362c2c3fb8b0515fe1c0c2f3839f0b7a1e946aa8af71282250c3a3862b1936241436e8461222a114c2028cbc888f179c2c98519088d1e961e48d6e8f370a3c3f887f70102179c5888f5b0746269482482911eba277c7fd84610f4a278c3dc892d174e24044b3879b0a2d278e7ad82a693bf2c442f389de8543179c5c58da50a7d0a3e01587f10fee0a3c15089e3005f00bc53749e3865a211c28b89738e061ee44968ba712e50a862f382a113bf26941488ede85430a3c01587f10fee2c445618aff15a62a1c57b8b0b160a13d4315870305422a7415d85219e160032150c28f16222bdc57f87f7160a1fc4585862b150e00ac56185210542250419487a1856629ba290caf70c560ac41948a6f12824c3a150c5e719ca35bc2cd835b05410a3e01587f10fee020404285e70b7a1e0482489a5051e1e843b391970a422b0c57f8ad3150e2a745858aed09ea0aec00686251e1514868cb830f1512365453a444d8c7e26c423f8d8f089a1482217c3cb085d276e4468536939f1cdc3d44101810610b408084711e1d272e31b86990d1d270e63f8b5f1aa926fe5a087c90cd126ee5c787b886cf06040be851917150d96008836486133a741848366936344443ba863f074a3f4a4bbc4591f4125be094833a90c304cc5fb421f995a1e42004c85105860b04402800910c222c4628821f064a07924b5c29d0e0e1e4a249cebb176a1e4c3c884931a0124a658981f1124243bc5b4492183e2443248fc03700663d9c4de442383e2108a488c0370066321c4de48958c8607ac100485987c2305a3f4cab107c22bb23d0c0190c821a5c1e58ffa8ecf18dc84c46bf8d3618dc0d9468180663382299c0df0a6518763558f3e8a3b2abc6228aea80571fdc01545198a32166209ec3a10fd500fe1528b868057179c0158b9f0aba00fc0588ec8807f18742f38b9f00563a9c3f885af1662319409e87f50a3a0f4c01f807b208644443f8861d0b5e2cc444a802b0fea3a9c35f8e5f162100fe6f98013007e3e54955413d81021df409e807d0c8e1a0238dc04506651afe5828aed16161c4c5378a9d15da2c2c57b92991fdd1a165778bd915f104f6040884302791a06032806312ba1d1424092ac8cdb1adc850461d805616bc2f3855d173e3a9c3f8858f0e7a1474646801f010613a4265861f08ba054c0c9810f1d9114763f4802a8a33132c1e58faa89871a1428c42a185423d02251c3a102723bc222ccb010c4a2bba132c04708b10846320864300f905de5358a6d1ade29c2096c6ab042100ae3fb85af0056179c26180a502ee09943fa861d025a179c13284c30b5e2cc430e87f502ee00ac2518ad30fe22c2c5588af7160a2a74576851d0e261d1c8d388fb2121187613285e70986336c2d78b310fea05dc3f88b0b173e046c6328a9d0a8a1df41de8a870a3a18e45d686ff131514763fa817704ca16bc59885e70fe20ef45438b0b173e046c58284c3153a2bb4389898a825b31942c7859308f204b409b80691e06073c48e44c382ee09943fa884309860bd644a854482ef1fdc0bb82650bce16bc6328b9f00560bd4052851d198204dc39781cf00f514762f382f504ca16bc5988b9f16ae3b242b0851d0efa4afa28ec5e70b5e163c17a8b9f16ae3b242b081770fe20994598847918ca147495f87b9125a2e9c31c8bad0dfe17f600688b48a3b18e451d8fe3175a3c0c098891f061a396c54442f58bce09942d78b31173e210c09c85f682ef179c13285af1662163c23c80d7173e14740bb861f0ac231948ce82f48a3b179c13285af1662147442185f7861e26fa28ecc65233a2c6228cc17d0fd5130e3bd847f16da2482251cc650b260ffc0bd8b8a85eb3a3c2c9428185021ea2132c5e7005616bc2c7805f1de6179c2d7858f08c21fc401587f504ca2ac457f8af716162b4c7cb862b0e921c0c38d8c3285e70c9c51442658fee179c3f882650b5e163c230802b05e6158485291ab104218ac3dc892d185a0c6c82242f38b5e3b2428e851e854f0c9c51d42658bce16bc5cf858f02722c4416390bd073a133c7ee82f8836b06d4538424797661ee20e7c63d039e19aa11dc73b00d21f44132866a842f0d1c5ae87d083c71ee40f18fee816b0a9c10b82670f5100ae01580b5048e17dc11d85af222218fc598859317d605f417a861c847702d401585f72222091c4b7919d0b5e473c5cf8549030208ea123c7750c7e17dc2de87a116aa3c7a080c5f7010a10b44bb89eb0d7d02d601585f7239e2e7c77980b502f610b42158b69007e14648c88d54805700ac2d785e7173e2cc4632911102fa10bc5e78f94805704042f3802b048e18dc3da82f30b5e1fc42fd858e85e7) (ReplayFast.packedGroup 6 0x2bc445f8d25143a27744cc8b090ff22c3c25e87130ca619643d586290c4e071459f851286cb15bc51e424d8812103458f420596ee1e4c509824d040a487219fc5eb217d0cb678b86310e410c4e1d882b70e4218cc466430b976e24ea17ac63f0d522212153c23309090a86408889f09ea37dc2988ce1000a105a148c0690e762f9a147c7b9171a2f5a123cb0515ee2d1c57f422b801224ba0fdc4f709ea2b220dac3df15ad06c647589f3037e33bc5d386251292317c24b82d906e2233441485031c7106b631b869d0cd105ae031855f218505a6797802882c718dc34d82010ecd04f63d99232824306c43d982010d221de43728e57002504066298f6e80832b1c6c98af0805f1fa456140098fea0022015c00d11da25045288a4d148a3494626400980560024020810108fe058c09e802f0012010408081630ef61fc42f380850fd6020c1d387f7089a24848c34101808205a401580090bce05ac0908101005d05ae020922482d30104004884305e904f62f3858880830024020813d02d21ee44968ba7175e166c5984169801201040b187f7027a1ee44968ba714ba2c9c37f8ff90c72329a0b1c47f0ef6179c5b68f1b0b323d8c38e40418fee211c0048b11008204062f381370242040407d83648083179c0048b11026e220493a813d02c6010415887ad056a38fc88383a50e8e0be40ec8246808305a448886cd0fa615cc18d8a6306be1ee4496892b174e300c68689e9174e3a745cb84f5176a01041844169805613ba0b1c5e70242208209ec7f1065904de3be89a4824344441d189b08203179c5e58b8b0aa2183c63283fe8083236c434884910fe2334316862f1006489c0b58e27024231d2004c13700122bfc3fb87f1160a2c2c381813d02c6010454e8101001a2bdc2c889430c1e241461b911482c704f4223800915fe1fc458587f7160a04dc04185e7138604ec1508453080a2bdc14888f7197904f60048aff0fe22c2c3fb8b050e0605a457b8749035a2a1c09e8a55053e320c4768d4d122a2a741ad890116720864081413d801200ac0b4802f001200ac5618aff026e1fdc58287f116162b4c0b48af7027a1c0c3a481ad150e06d44a189050206068c10c8941193630cc55889c71a4a0ac425785e70ae60cac1ce8e7f03f62bb483d816303d2343a0fdc9191fde25c467e8e99172a088a0dac0090fe22c2c57f87f7160a1c0c09b8083051e3394006859b153a0cfc5e48312835b00240158ac315fe1fdc58287f116162b4c0b48af70f4204f63a4862b09ea1c0c4388903128204f20b4c00915fe1fc458587f7160a1c0c01581371586179c3bf87eb035a0e7454e800d128234948c3877f084624842fe414582d2051472a41ad826e08ac0d6889500124a720d6c137035a179c3bf87eb16be00243f88b0b00561fdc5828aff15860a3c48e81b503f604ec033859b0c1e184c28c88e119ca443c27f894115da115469285f684570024543822b06162952115c009150e00ac5618ad309ea2bfc3f88b0b0fee2c14381869f0d562bb43f486250f42224a09bc28f0012151457f85e70fee1fc45828b0b0e0608ac22383670236130c0bd813702722e2c54e90e313162fb4543422b80122bfc3f88b0b0fee2c14381802b15860a3c2f38ad309ea0a9c54e800d128208ac57b87870c561dca115c0090fe22c2c57f87f7160a1c0c1538a9d001a250c48c828f0a8a179c20083bd0e8e16dc0f890ef0455100600487f116162bfc3fb8b050e0600ac006893b10fa25041af8ac315a613d42f38a8705760e0c4c58871066a046c31286db15da19e420042a7805600245618ad309ea0a9c14780090a8a0e843fb85e710cd0a9e00487f1161600ac14785450fee2c1457f82a7128624144a085e7074204e43818ac30fd61d1c33c85bd15da18945b5887104320ac41ac4679928624644a08d251906295434f86ab0bfb2bb42fbcc4d156106d62f381b489471c3c3888828827b179c5054009851e179c3fb813d088e002425185f709860d944e18f5b214917de2f3810106ca0c3c1b3817b026e2a0c5c58bed21c5128e22385e702720d940209328801304f4004828f0946111c08d87f70bce17dc261836518fe270c6aa8f5b07021ee44968ba710fe17f454d8c9114d917f638185fc8b23179c5f185908bef111c2f3810106ca0d9c0bd813717962e2c2aa90e317da429a251c13d0bce0a3c223813906ca04ec02080090fee128c42340418bce0102251c2a1099644542cd8c3888a710b4775839d054104f609e8516857b13843c8413d8fee211c09e8973001104f609e8516843f1c64790413d80120af43fb813d159a2b443dc8291125904f63fb8847001204f425782bd061e087c1ce8edf1852179c73f8ce51ade166c1ad8d650625087e3818a8112d21d2450787b9125a24cc5d38919043d0af62f3813d0efe42f4588413d8fee0a3c2f382bd0f0e04f42fb42bd851e17dc2f383a11cfe11446938009051e17dc99487f7061e2a1461482a78272179c50d8ce4836b26bc2c788610b25002614785e70fee1fc40da8009088e130c7f182a713c6270a153c5e72362010685e84cf09a6114c88a4009960e2c0457c87490c5627644ca802b158a15cc56a87b909ea26ec49689331256104c208890111f619e40208a9f061e0022020cb0716022be43a4862b00561ee449988fb0cf2)))) (q (q (ReplayFast.packedGroup 6 0x14f40c286910f66365a29ec97f0a791a462ad8b15085a37640c28d9716c20b2416586da8a7b438c29e8bec88071a9c650437f8ffa010c3fc873d1b5e0dfa15dcd5d057631b21bfc0430abe1ef215dc5d1080a42aa156c55f1e5d0a9e71a865881fb1aa407e4211871629ca0ebc5671e5d010e021802902d315b4797414b82962f42082c6a91fe6256c02480fd9dc630d412f81d680871ff40b480430ff2465c004801d01fa041418c8a37147a09848128a26820b384c539902514b903f68cb8aef08b22b1451d922314e2125c0638b448087010c01485530bc62f2c0828c708087010c00d87bb0ff24764004801d0086006c01482110d221eec3548997083e0aec3fc919701fa130c4a48df881fb010c004801b0f7603f47094211801200a4021869100361eec00e82a70ff2465c3a38211055a107c15d887b129a2e9c8ec9189164e40f2108c0290d5208441538009003a1a843c4808306fe34cc20191330b291eee01482a70d52002400e87bb17a6020c04087888d23006c15386a921c61f8c156869303e22072021c029054e1aa4004807b112a07ac3488789050e00a403d81eb054e1aa40218b8111cd010e01486a9054e01ec44a804302d315a40b44211801211d410844518ad2012215dcb031542114c54582bb16122bc4020911e854f1904321807a842308444bc8451054d1f8e21589968423133c3c48d59010208443f14b1982be31da33cc6790b05286e50d8a3a95e729b481e8a3f205e299a0efc1df147924e653a8939144529d618c8323147d286e538831d14ad284e3bd877d0a89282e5368a0b14cd283e0f58b80903b20743c4808318f92076885881c93ef18fc1458e53085e1e2a4aacad709fa2b9205cc0b900f5119670b8a6681ef2a8415a8a72807703dc01d41c1959a175456d41bd92aa2b620a5c5570d4e109473984d5029501d63808c83122e2f0c3dc8cf514de297403a8a65141e0f4c757407599ea01d41c6838f135627a43808c83122a24045b58fc508ca2c7443589f7038206f41114a0f8fa636b400e4a0b94be313453044bb8976088c43788af00e6176464549f78c4a437a4f9cba711221f1c2c1835b02360d524f5c85111d222ec5bc89e385c2144a4efc62f119a068433d49db96122a6c56f8ad10baa274a4e1ca5314863d4452849bb955e2ab49788f30936334ec1d6861f0106035a447c88f0b01269631b8ce889f317c427c48738ada32fa2f9c5690fea154c5518ac700262ada27cc5f30a890b3e167807a854b276c439412d83e21a946a490b903023f7c86d90cb0c861a5407c80ed025a431c02480b503ae084a096c1f10d4a1a548428545054a3f54096844909f21ea24c0ca730ffa477a3b5c55f1b3d0e1610086931b8e46641c247698ed21dac2a249779daa1f0a4b9c6ab1a6516f604185bc92e329945398a5b14c629842ea859f1949259e1b38ab4929330343ec492f87323cf248ec1a10c4616742d082051e1a247432b42059ef61c5c102491d83420b5490e4911955e2acc55482ed15552436799835291ff0e046ce43af86ae0d440be83ae91db2e0c6a748e18e9a3e92300c6010a89236e2af88430a463894069c0d300f522b66328b5100f5227e176913d17ad225e3fe9349058e26843ed87cf0702364407682fa910335a422340bf9912267204ac4f71e86143c04a80c5017e2cea393c2390e4d219e5858e9116192186320842b0a7e17ac0a5c543029614fa421c5c12199098651e874b146906ce13081b28f4b3ecc4c046dba1c61a5c36d8bce8f471a4410087888db70614664407f8e962c1203ec4fd0db501ee03d807f00fa15123c3c1f10d4a1e1a3d0cac30b3e2b823b8c7710ede15123cdc5d515c51e1e31f8eda8ee72c2c20d8b0c821b043402447678ad601142c647638ac23ad23acc4f720051c767b68b831ee51b6e2ea8c051ed919e6445893a8ccf248401e81f116262d840c082fd085643ea319c0090c661bdc37a905d00ce4162319c0090e5a1cbc82c905d0df918c62ea8d8281b316ec06c427d8fae09f43ed46158d6e2f822fec4f70baa341a2fbc5d50f45179e1d285448b7b02141d745b78a3e148c25487848b33169c38787c28b2313f42ea8db30a620efc235458d89e21af422e454580222f7c2a240119c7e4cb43fa8010802b3dcc2ea8dcc802713f42ea8cf28023005400980111b220b1c7f544a78aba3aa224cc063046241ca1f3c525094e34b2043c5611c4900b60168087041d0cb624b8e8b15c50c4e07980ef0b1a00ea16dcbdd1875052e29e8183036500f6589842b03e21a7c31b820112423d7401e82c917da3b2c7e340cb88ca1d6436e40a180722c6a02dca0100122872002cba7172e13dc7a287c30a1e09540a58499104a203c02d8841112e24342c8800501960b6c189832d1199001600280a11e320f9a2c8cb9709ee143c24c889107c20f5439083130196028404f88cd0daa3daa189cb970a1e126470f83131005162625385228a33157c76444ffa10a3fc2228c64308a2084403f908088a7382400481fb88a607ec55b44c39c0e185494544bd9e86144c24bcab307c22bba242c38b14f9114e0fd8d50889b1aec3de44479de23f941a9442386062a12206c59b1f79102616686668803153476c8b74877b159c47f43a79df62b921b3c3670ec501e638a807886cf1ff421c8041158e) (q (ReplayFast.packedGroup 6 0x2ee224ac67500522a4c54784950b3e24ba24ac675151e00a454984f714ba1fe454f8c3b128222fc6238a2712e6125233ac675130f290c18b8a5c8ed704bc3da46758ed61fd433a497f99ce27c24bcc6b50cd525ce54b87f5125e1ff42b68d9f188525860978bf8929307c40a08300925f1fe454f492583a217222cccd0d0b32209465d8f290fb1237e6919304904f225c413889f871e350244bc7551a2900165cb80051e851a0e3418b40839f3ad42e180d51c4a1cec42181cf01a1207e2b085231c4a034221dc5551bb1081621d850e80b3016410245f78c5617da050c009014120763df89248f0b04bc94340cb8c56032a396c2c9185516fe09a85be8017002400542cb858e24ba0a0d0f5025f0b240a0407b825e01ea09ac13500f503e607c807a819f033c03d40d181a201ea09dc13b00f502de05b807a816702cc03d40b1816201ea0a0c2cb00f5026e04d807a803300640a0413f803204fa00bc017027d0fee525859f148d0fbe5878deb05061f621eec4f70b3a0f7467f429981aa171460c40bf82421cac39286ff0c720fbc1fd872d0fea02fc57c8ae3158a2b545878deb0baa3e944a788c90f3a0a6455940bf8d6a300405f82998ad2367a05fc6b51b3e02fc5608abd0be62ae205fc785017e1e2c51e8a291466004c51740bf8f0a07ec14c859f017e1f0c5398941117e0a5a14cc31914c902fe2cf85d5017e0a640638e150fad1e165318ac90f0a28b2396c3ef09231ad45d243fb8ed60fbe392872b0fea182c36986ff0c72349c2488af91bd60fbc66983fa892318e43928f0302421fd430584911a4e1b4c37f872d23f220742ea8a65034a2a4a40ecc6f1abe1cbe3eb89d324051cb62a681610cc21ef2248c60b0e561fd439286390922349c8c044918da6048439286ff092229b45328e15147e29844ce8f5312851246369860b02421c9437f872d1d021cbc40e8491146e1e1456f481d949e0c74519449182423c0c0a187250dfe18e40d2881d0e9a3a0459383691eaa250449d8d4d1a9627944b089a71496288445f8b910b3e031c28a8edd0fb212441c78d00903b13dc6938a928f0b031c05f472f8da61c9437f872e8e5b1b4c39286ff0e5a1cbe5608abd1e26291a396c72500961b4c30581211e061bfc31c872f0e5a26744a088c90f0a06943c58f131a4e290a3c5c0a5146d1e16519856d032239d408b881d15991cbe37f872502421b4c06380bf0e5b2b7c5258f1315b51b4e3fa84368d43157c0b04691814a24e2305cf7f1ffe296a141c283161d177e1088a5a8b7702945368319146d16262ea908e86f32c1c5878ad515f22b8c0098ab2865f447455e41659cca397c03d416392fe042c03d4131839a4aba090c72b0e4a002404c87fe81b312041f880d881331cbc4d780991e061cac31c81210262164c3da80b30c160de40b241218e5e26bc31c812100f6319424086a111b600a434d832f0f1504860b1872f135e1cb431c87850a3200a434d81210f69058e39789af1e06165c2c9914d20aa1b942f185451cb6058c01488df1c1d058e00d81f502c5026604c858901b5026604c8f030266002439789af0bd217942a2859709020b3c4979195013217a42f28f0302661cbc4d785450b2e1204167892f0e5617442ef86ff09021bac167835906ae0e041ad86488b133c0c099872f0b76165c2408341859e2fe204ccf030266002439587250e5e0d0404c87fe884713d45dd42cf859a0b3a19fc551067d10062e89348877b439c88740a58ada1fe43fa80a514d903b62ea86d31ed90296584801d014a00a456f8ac1160e167c27b881f187625044648303150a03b41c0838915360b1c17d8dd301be2b442ea91f681db2c1c58480a5158200740148adf0b3e30ec1818a8512762e4471e87db15a217446ec40a594da108c052856701da252456840ed8fea2c2440f8aaf003a2bd4207852b014a0ef42b387bd0ff236b456f85d501da253c64d8c6d15fa25cc34886b525bd03b6584801d112e276a052c7f50ace1ef40528a6d003a207c2008ad1192e2b7c27e86b5161217540d28a9b058e03b43489140814b1fe43fa8aeb003a207c2008ad107a62abc57a8b09014a465c89c9008814b207c00e85670f7a2c245838e9315d6100456885891a4e0292200c0f50801029644f85d10baa02922c4c98704ae03442c4489f955e2bd42078a9b0712404c44f859b258a2b7a44fc4fd0c463db4030894f0562232464d853b1eee227a4b9c01d0fea2c24583856715ea36b41de8adf130e252456885d50a3e166c8098d27188525268798dd891cf3a4c4bd8fa70de922564f9894c903f15bc3f1ca53062e29b23ddc7f5161102960528ade81db005c0768f588d230b1c4c387b4803b1a4445f87f9160e1eec56089410fea2c245368b2706d21bfc7a28adf003a1f8c54d898f0c7e207a3ddc7bb14d91a463488a6c903b037c7b946918d2221cc57547e38fea2c2400e84fb25bd1a463488ac10f77075c18b8a528db718fc69346918fea2c2436d8ad10ce6041c50889d10a0e1a441f08aaf0ff22c1c3dd8adf003a25cc96f47bb86d213d42ea8e3d1e8a0e2c1c7838d128224ec4648bbb05411a4636d8ad109ea143c34885070fea2c242cf8adf0ada007479792de8f131a9c701814b01df03bc86546db8ab63cbc529853d17451a463fc8b068a7b156c6ec8b15085a) (ReplayFast.packedGroup 6 0x10f43694297811e1b4c3fa8b9715ca157c2a9856d158e167c14b46d38f7a023c35a86d28b5701c409441c3974e30ec43f838922ea0524593849b056a23342bc85aa811f1ff45d38c3b10fe0e248ba8149164e126c65582b51c86023443b8363011e008c04f882d10522094437883f10920c6406690310a1604a40388e0b1199023e1728317063200940cc878b105a2ca45b8408d90ee2e9c1b182b5011a023c0e189f9063628545c28b27071230ec5c186ff076a166c508888716524c3c5c88a05141a278431c80bb05ca0c5c0dd897913c92e163fa8a1c97070c6c5b3c7fd1429278669689fd1eda146450041c3974e336428388770b3e280402d831b142a00a40e180c713c215b45b38a050ffa367c0d24b67974e1ff462e801c8387141c014806f00da01ac028804d009e0d8c15a82e5063227842b68cbf200a070c4f2837f14660c0c4f64a338c7e28ca0cec64f0339162e16385b5135e0464118858b08fe2d9c1ac4b81a42237a42cb4b7f8c520b044284b7190b60722487c0f5060207e42a285550e1123e6068852483bb04ec2cb890f166907060ee8761071a23e20dec1b5037a07042ea858985da2b8a245c5830e261f0c49d8b91128222fc3eb87db04fa1d4c0b68b1d1156162424583db08d516264628515013e3842242c58909092dbe27683f508bd2db66c08ab696cf0b2c1cd85448417148c28f80d51666356a0c1c54d2156150c0c1820a96cb1ff45844b5381a2148a5a8c3f1068129661e9864b156a08dc04b87470ef247423c4c59f0ddb175420d436786a20e6c1cc854486cb1fe45398b511282326c5818b090f122b5c52c836506ce30cc57d8cbf087b15b421e4365956a29cc3768a7306320d9252cca730abe296455a8bc10dd929663c48ad716122c0c5a88941193630cc57d855f161e1c0c4a189190f762d4c7978a588f132c0c3c4805f16c91e265848a73161e10f42b7878914b231a457d4b65887a29ca5a9cc8316112d463fc8b0f16062c249878a7281c7038c0708b1e8f771fd413087bb060629ca3ddc7f504c22a2c3dd8b530e8e30043de856900922cfc5a84b6184c21fd43fc8b0e967f3b8c59f81f1186a1ecc17c825f1ebd2d7e3028f0496bb031c4444b5b89ee3ac2130c2610f161f4c18c8e1296b30c643c5426184c22d4c6004b57913e2e0c65742618fa6384c3e9831904c12d562028d7496a71eec35486910f761fd43548b550e962d4a5aaca51062e29aa3ddc7bb16ae44e45aa4b578fea373a3ddd1390f752d563fa8afa96a72c246e78afb0d521bb47094b51947a0c8c52c4b4f8abe36bc3de4a83858e26845414a859bd62be2541cd271cbe22b409d82cb0b2e3c1c2a2904319612a065428a83197a2a02360c5532046150c2f786c0968f1a6c6e041058cce041259acb350bf2164c2cb84cd0a892cd609c8b5295bb1d2c7e24a41966e30fa504c6ab1869259e29788311e52309a001c0cd0006378247ac8e1193a2f523efc6ab17a51ce62078953166918461678cf88c170fc4337440d80ce1ce47e743fd8fe229c21fdc2cf0f690cbe3de87fd0d89077e02f87f90aa61fd40ef87bc85df0bb444141df92721aa4806831903bd082e83586c107fa149207fc611081a253206eca09227203741fd832f053e03fc2cf916514f2426c55f838b213e1c0c2ba843081ff29f456e92e311ea346206ec0dd14822a04541925105de4c3206ec38b22722e8438192c280832c3c5788afb00822b94311859f1189017e3fc804b0fea2e9430586a9201a017c07f85530e1210ec2f580dc80bf012c3fa8ba50c161aa4806849500be2bbc57c8c23080a2a8407f405f892a012c3fa8ba50c161aa480685530606047438480f5154210ec604805f0ba217ac10587c90d06151417f90f307022d841458fe10dfa00346c48941129a1f7c4b3460b974a012c362853d0c152d0631f925e91a7057c1aa404b8aa6367c0258c0901ea182a35fc31714a10e163a88e6883eb0e145a08085010207d446986bf078a37525a0cb71070902562cf809495e708641ab4a7594ea36c45374a75947e47543e9900d0a7a24e2429d2df092a1f4c8c091f30e26003424a92df034a298c51f89e9135624ec4a38b9110fa206c75c8c6f15e60e2414f889f0ea60ed44188b1d14ea0514112885310d60cdc19c818b00aa406259fc6a917a52ce66418cd31f4910364758ba70ca61f0c1e9840c931f291418b8a5e8a9717ac2a547098bde3f6a13dc67b04f619da300c0d1022917fe2ff860085ef31cc07c82f70c821a5a368c5eb0bde151234ac6a503e21a52351c7b31e2106ce4c787fd0f7e06cc384444983e242140a086a31a9242e40c085450ee20a147ea861d08921ea20d9c31b167100162cf800481e71b442c040ef8a8614fc07980ef03650c4e215842d06252cf62ee8d1a96771c243fe919696733f24533417b967205ec00b4b39a5ae05ec09f4b318a9210b429f4b2f904a01e40e2865896433f7c17c4b1b8d3e08aa550c55516292a4e3af8b888a5f176429742d98c4623ac5d388cd177a0b643e24a4386d23d12080c121144e04043354a338d5222144b98c010592012407e4a278c7e05924edc12f19f1265e2b389ee930f069c0e9414b8d4e052a4b9c14105e924be3538d32904f250c4a88f89104d125624a892f0d52261a497ca5d18020c6451346758bb6))) (q (ReplayFast.packedGroup 6 0x27940458091081e10fc45188eb1b3e1ef48028623195102f6035806d009e01bc0268051033a37740e789fd029228543fa8a1d038615a44fa8013017908860a48b668387052450a87f5143a02b450c806b00da013c037804d00a206746ee80cd13ca367c80287fd0385073e0a48a1500d601b4027806f009a01440ce8ddd019a27943fa87f90ffa154c50e8a191422367c1769004839340140e1c2ed142106764f480cd13ca052450a86a9060627b479781f10ada15a43fe8049186a067415540ad829202b20cec287167d06662b081ce82db01ec034416584ba16da0a4c31b13d104a609780d987d2147a066c31713d102f63fe8a10815b1fe450a40a195c635d456a409980d217045e24041886e0cc45398041086e1ad418c8ea080832d9404c8a3d086e01043c6836514660c345454099886e05a4020c7fd161202640148ac70ff2010204cc55f0f7a1fe458780990ffa2c2455a84370d6a1aa457881df15f61c4c56b895514e6188c2078437040626644ee87f9161e0b64593836911ee25046c38bd71a4a0e9c296865305660ae41eb89fe8133028457880ad013202f2056c4370b5e02b418480bd8ffa0d92056c1cd03a2236a050cdad0b5e157c21b864b06fe3a4c8a692c51cae44540088ad714b21bfc7e080a081471204167408d8e7e1cdc96840038706000c04791de80070c6c5d3808f1bae0d8c3e3849b0006094c01280ad011a21fc15a89d5071232ac8ba8199029220b440788251216235c05188cd1bbe070a051c2530c9e1b5c390400390ee0ad41b182e5004602b4046887f174e375c3e3849b029a000c32580a3017a203c7d8884f1082033419088cd0dae0cd419d816d013e072409440cd811a02b45d383630f8e375c24d8877056a0b9401180030c96053405e8fb101460e0c047887f161a036454388cd0722033206cc383011e2c344ea808d015a2e9c1b187c71bae126c43b82b505ca008c001864b029a02f47d8882501461bfc0ce887f07120c5c65591751b6e2954110809f15ee3f4435888030892199c31b83b71b8d033636b8caa817b0c6c15a887f174e390c1c1808f07122c32051c00310ee0ad41b182e5174e1f1c0a68dd7011e023443f832b0a16028c05e82430e22092c721833b02da15e4094884d107e0334190830715fe2b0c5708a870c7203640b240bd8146142c0a6849b0046203c4208ed0800721dc15a836305ca2e9c3e3814d0046000c28580a31da22e9c1b187c71bae126c1c1808d10fe0ad441e88411092203c1f2824b1c862bc419d83950af204a2001c877056a0d8c1728ba70f8e05346eb849b0046023c04688cd00060c8405e89d515da3c5c7c14003856a23345d38dd703661b3443b836305ca1f1c0a6849b033a008c0568383011e023443f800315da27145788fb124ce092c7218db10f0e0cec573809f0c5e18b4405880d109e2104437839303933d140664003974e0d8c3e3814d1bae126c011808d10fe0ad41f283b1101e20b4427884110de000c913859f0b550676056808f06362c12056c383011e023443f8877174e0d8c3df82b506561e346eb87c71ade3a6c37f849b0e2602b428381c90ae616940ce82e5004602ec403880f105a210443780030642042418e89d5161a40e45768a550c7218544bc8ab115a613f40078e410e3906760e4887f174e0d8c6b78e9b0f8e375c24d808d0b4a0094416886f0a9e15e442d82b5119a0c5c0ce41c983920a5a184c63913e10a5e19587bf174e023c1c1878d1bae1bfc38983630f8e02b4283849b1d36023443b82b513222b8481c8aed23fe18e458d866b037634a417240ad974e0234047829713220e0c561830910d221246308b0d0a060d8c3e38dd710fe21dc15a8317015a0b9428580c30b5623341c98336852f140c0e4cba71bae1c4c74d83631ade1f1c43f877b062e02b40a48ef50a9e066479d886c815b00945d38dd70e260d8c3e3849b1d3635bc046887f056a203c4168297109e216c43788cd0392153c0568199250116ae5d38c6106c61f1c6eb887f056a142c06188cd025205b42d5477b974e0d8c1c187bf0f1a1f1c2cd8dd709361bfc74d8d6f011a21fc43b82b506560b941908023029a36c4407882d1052213c420886f0006142c06188cd0b560e041c989dd226e2b948c78039025e35247b28afa87270e4c1ca8e0b12dd16ae65591750b56382a281cba706c6023c3e38dd709363a6c6b7808d10fe21dc15a85731e8a16943d089751372203c4168829108221bc18b850305ca0c840014503974e0d8c3e385a51bae126c046887f056a140c3be438386360e0a2a7c363056a0cdc77a827712ad0e0e3bd8381011e1dec1c18a87174e0d8c3fb87c700122b842d28dd7093602344c88b051d3620b4437880f10824c3c7a287a10b3621fc43b82b5062e0c6451c80030a9e0b94443877d852e23323bdcba70fee1efc0478dd7160a1c4c576832b207218e437f887f195645d410c811b0dee1dec3be8545063246fc7728a3892f3166c78287a0910f0024047831b15c213f4569478b9576167c56c46d393aa264458f45038af2140c0cc8ef4811f1fd4047429784a643640ce408f852e023c5d38af11bae1c4c5b2443d887a023c5d383630fea2b947a28ac6899b133437c443d852e023c5d380090da610f457846d38012260221ed29f16110a5e14b8009011e) (q (ReplayFast.packedGroup 6 0x1ff42af8d9f230120d63fa8b0f0016460c25a882d15f22b545598ac5005203b40374831960212d441680e50fea3c24587400b905a1fd40058b0f00d620c2005c0291b5a002c1f88a831cb62032418c2c715f21fd45878831129e35745fc8b00906320b425a8c9b0ffa2fe4922482d8ffa154c6cf84b500be286a342c4830df107f647b8684834f069c0fe44c18f761302415c63b078e19a239ac735133520a6090897e904f0f845cd8dfc904b21ac162481182ae05ea300c1d901be3152051c5b9105e04cc77f80a31669164670a8fa4817702ec84640ad87ee02b488d44e591720bf212fc8450555085602284e500d23f5c1f4821303d222e430042138426097c10a44e587e6139422f406f94ca01bc18b8a4a8b131d4c16241fb92b603f2037c7f915c6203c56c87fd15be1c4c41388250fea204456d8041157216a42d3897d0b123cbc2a98569159207ec5538049001e16445a68dfd03763b8c03748118fea0104571880f15b20bb44084827901e2b643fa855f00821ff43fc882715bd20963fe88251572203c56c8adf0fea157c3fc8041104f2b8c1768f2f15b516263fe8adf0fea01042b6880f15b23cbc3fc858915b52096412882706622a9a413c811104e203c56c855319662b22413c80f15b211347978adf1fda2b6a412c7f915c51f2e1e587ca902b0fc41fd48118ffa2b7a407c80f14960c5c532480f94ca13ec18c8a2e8f97109c963427f87a20b3a0d1c1a1034609fa3d5c2ab10c60792262c9171226326c5c882ba88b70fdc22d845f098a287c82d46719672298a2f3c3811e110c260908308891b1f2c9698b3288d30cd410c86fa8897018c4e7825f16e50e8e1d185e685d719bc744867084e330743b8901d0a8909263578e2a840f403c53940018002053e315874d08961f5c4a7894d1936240433b84b9138d00066128c7b11a209c47ce81750556218c14788b1058a1d344e38103000225044a18c9b1232275c3c982eb033e081c0f240018f8a1f0c0a78249091a15d4132800108d109c6315874d04e22544798827304ee1eac97142718e9a246447d879304e2275a406c13b170101fe3dd807e90171d1c4909138901306cc3e1407f80fe2bfa2dfd12b068216fa403c3f10682445a402c2fd05f607646c648038ea2230a400c7110e1e094a3d5d31312291e864d485408f370c1c155478b94c613f4532477da54e12523bdccb315cd1d6e3fe900c8e430b6412946d7992a1c72285c50b17a91b4e30a8cf28d0323dc47d8ba712a23434297829704a519ee57c8ad505062b8c55980ed1589199e5248a4b149e294c0098a448c9f293c1768a4c8c2b06d42ea81bd15bd013657c806b150a039440a86848063013436940058062013400240e3806201340714603809a2cba2d5c031009a3cb22ccc031009a259a1c2c031009a0e122c8c031009a209a2acc04d0062237a2a7c031009a166225dc031009a12ea02cc04d00b1142e018804d123901e60268078849b00c4026824c812b00c402680948a0701340188590854300c402682a089c700c40268f0c8363013401881b0828b00c402681448947013490e44938062124a24dc04d0945122e0268680889300c40268d008777013401883ba887f01343ad4437809a00c447943e5809a00c441d43af8062013465d43a7809a00c4271439580620134501439380623c5a1c8c031009a3ca21c1c031009a36ca1b2c04d1e010d8e0188e10867700c4406431d80622012183c03110110b660188802858b00c40268b1c855700c40268834852f01340188830851f00c40268810850f00c4026882a80e700c4026807284cb01344034253809a2092125c031100103a602680e884731354301400b8b5e002a110ca63039f0c5c52441c994ce0c5c52641c380620b120cec56b04c905260bd8542819b2b7c2cf8ac0806f0134018859f09ee1c4c4bb87c312762e444458c7b091500c601889d5063626aa019c6ab084a1564077403180662724018892f136900d62cd8e6e806300dc4d18031006627240eb8034806f00c401989c90abe3cbc19189a6806305244de8031006e26e40ce80cd1389067601989c9033a21cc4d1419d863226aa066c3e10882228460180cc829300cc4e487fd0aa605244d387bd0d4e017c19189a2829300cc79789c8817b17ac21d4033935600cc18d89d4806700cc4e287f513ba1ff44e882ed0ff22762019c033006b26ac18b89a6806700cc24889bc806706744e084fd006a00cc01b80bd13aa052429d88cb11f619f43fa89dd0e9a1ff44e840bd817a06760ce89d5006600dc0e489b50386321c4dc41c9806a00cc01b87b9126624ac47d8c030cf61eac67541c3833a275401a80371d4e0a3c4e2419d801227743398035006200dc014855f1b5a16bc1e987fd13a21d3433e88fd114e1fe44ec82ed138a38a422089b4829317543fa8040819b14ac48f40bd938213f459b8eb2815b18f431d88f8812345e41d6829313ed022e11c8231026a04ac23b8068810302040418367075d01be2cf8a7d061a28ba036d05912b901ae3cd8ad480b70144594878a80a33fd43e1404f808242a4488404d809e0134028806b00da01bc0a48a15033a37740568a19017a280402d8029011627d475382210391022e05e8a01029228540ce80291b5a0f4c2af81cf13fa01ac036804f00de01340288ddd019a) (ReplayFast.packedGroup 6 0x3942c1884b024d07262cf84f71486250449d88bf11922e442978c470b3e13dc5168a291c7a102c7b98e1f071a122a0e1c6370d3607d2050c7fd0a0e036c637849501fa02843fa80410f760e1c28387bf174e10f40bb40fd8ad224c407e4147828e288c1868a5a828f051c5168a25071638f20a3c59f14860c0c4a08cb514f503f63fe87f501fa12540208147066206920a3c1c30f7e1fd42b48041028e29d20e1c7bf0fea15a407e8bc10347214c02040fd8ad22f0407e41479e5e4032073cad114da02940738a3681fb051c49c4051858e1fd4020850701b601bc2cf84f70f7e014449d8b91111608842ea8f6d1f4a03f42c0858307021d1c31f846102361bd41a990071be1051e3fa80410a0e068c3fe80db00de029401bc59f09ee01444a088bf028e08840e485d5006d068e3fe85691782100c3df87f5008240345ac83170c9d051e01380230a29043644583c082133c8c2ff4105885a0bdc2a34101872a070a050c0290c6e036c050409f813e051c09340fd8f76331440440e785b63122050c121105248145a3407786222942035c7f90015013615a8cf71aee253c4a68871120213dc2bf8add157d002e3fe80770016155c5e08fbe8017013400580db0fea4604198807680171fd4587806b15aa02843fa806f161e01dc0058c0713a63e943ed8a89153e1d1c5428b6107020b1c3e786a70c7e042480e841f00da30c4363813506a5028656a8b070fea002c587894f129a25444648901123202840738753082612cc25c8af9062a03f46e88a5681fb01dc4b9856f23b1039e0058aef009a2b1456a87f500de253c45f80fd24462c3c03580eb1192028420289511232349458380770872265407382650e2e0a740808af90d4e041420b889911663a0c084c74718262d82082cd25009a2b14005810515dd039e0058aef009a2b1456a87f500de253c45f80fd24462c3c03580eb119202844a889191a4a2c1c03b84391136039c38b8101082e04161ed86270ca504065838b0f132a37ac02c88f481fb0f8c2ce8c8081d72534448894f117e168428881470b05039e56a87f500de2c3c4a788c91ee6037c4a8806b009a488c5838ac500162bbc4ca825301fa28ec0758a8901ce0e4c174887081fb094c45f8b5701c2112416283930eaa0e3443881a309c6042428940eb8fea0134911807700162bbc075893f15f103ae58786231bd621c4158880481cb14bc13e82c480ef1ff4559804d158a01dc56a80fd01d61fd4080806f09ee03940058b0f160e28cc3698af880ef03f403b8c0b00bd03f607280fd058e130207eca711f6a039403b80eb0fea04040378ab3009a2b140058aef161e0bd457c86230ffa2a142fe805f15a901de075804d158a040403784f701ca002c24b8ab3147601245388a1b018e144c4608b4d01fa01dc16a8fcc81fb0bd416480fc81d703ac52b8b0100160134562849715de1fd458787fd233503ae07280eb153e0b1c00581051e5e42e4897810d01f9041607280eb153e0b1c00584590fea04040378ab3009a2b145778b0f15f245fc2fe8ad5020a156c07a8dd90ba22012082cab300162bbc57c87f5161e45fc5388459009a2b14080806f09ee125c51d8049018e2d7428991971176230435d8b7b169a13cc6088fcc81d7002c5808101009a2b1424b8aef0fea2c3c075806b0ffa3afc58340eb81d6295c0268ac50fea040403784f701ca002c5878a71056a041429e855b162a45fc6b0840503f90416072800b009a2b1424b8a3b020a031c03b40eb84060cac00587f5161e460c3fe80ea8203002c02680e51f7e010e0148a33008503968ec856d01ca0c147978a5681cb04040728a568203080c005832e81cb11340268ac50fea00a403784f700162bbc57c8623161e2a244ca8b07150a0fbc4a7894d12a2349445f8c9b10e23d3448c850b065901de0268ac500162bbc57c80290c4601bc27b8ece809b1ff403b80e50a9a3cbc0728077009a011c08081c19a42182465141018016077a072c0e500ee0404544804d23ad03962af8f2f00ef039400587f500ee10e41bc40778a72295c3fa800b15de2c3c57c80e5038201bc3118a85009a28ec4ca84d917b23a5c03b8ad51cfa18d4071801489b32c3c57c81c1160e0a7c54288fb1936254448b8edd0a5e320c3cb82970e2a3b0203bc7f5161e002c4888563009a14e452b8b07053e01dc0238a85080a14fc2e887d712a224646418797232e13644cf87848a731fd40058539009f10e4027453981ca002c3fa837983be0de2072c00b01ca1cf45a740e58fea2c3c00580e5122242a42d791811506451a072c00b15de2be43fa8a850872077c6d680e507a617ec5ff404d80162bbc7df81d715f2188c3fa8db90d762a142b78ab3161e017c56a804d212236b429c88f68cf7376458a85d1080a1e9c3eb45fb8dfe2d3a260c7f50ffa4602141c185179d040600587f5161e214c36d84c08017002c08081d58abe32fa080c00b0c6e1a6c3fe828301b619ec51d882d020217ec1918a571e5e0754878482da3b219ee439800a8507002c141887323b10a0e4168ad5158a1fd4587806b0506420c4a788c91cee1014005869b18022c4c50d4283801618dc3fa8b0f2306349c141400b8fea2be4005828310621fd40058b0f105a12d441a80290cf520d605f8b4f096a1ff43fa882d06f1002e3fa800b106a))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc761816c80df01bc0c98ae0839f09e43d541c38caa0b7c3e241bd8da210ea0d1c6b71235064e18d8a64828f0b3439141458df61bdc37984cf1fb904760d28a3e81a7147c29183f301a601a201cc5b900720b3c0ee41178c462f5c13d87aa8147051408b8992807316e405187cd0071045e08b806b00560ab453c4117822e01ac3fa855f0ffa1efc6cf811c828b296c08b85671ffa3cbc066411794f203f6015806a81cf3894291851f01a203541fc863d047502b62b280ac81cb2d6c56140dd8b4a168c470874d129e25344a88c9b174e21fc44889190c6a3a5c74e8253072a21a445482d90b0e0b0c6e4922708d61f042588790819b00a403540c98d5e0fdc2ae84f1017e117c0e88046817f15742e08e28811f424c72489251c1901de231859d0b0100a60668ea300b6033457380290abe1fd402080771782032203bc0cd00b601dc3fa8041005202fc03780dd092a46dc047894d1eda2b343fe81de81bb00a402d8077017e01bc066898515ce0da43fa80410f7e0cac16389a10ffa2bd40ef8713165206f41ef89411276192427e88c90a5a2e444458381071a1f3c3eb82fb01361d4c06f838301ca14ec1df831c819b1ff40668fff005201dc3fa8041019a069424a82c713421efc02d80dd07be157c72e80e7028a174408b80fd122202fc291840f00de111c1c086310fb505163fa80290abe016c02080cd034a125403b80dd058e268472e80e70f7e0f7c0a28b9f12221b140378615081e300407e846f0cce147c1e98d751cf23962073c0410f7e0f7c09d861501cd051616387bf173e0b2c30a80fd0a4603440698447073615140c98742822f397416389a10fea01041b4855f0f7e174407382cb01fa148c28f8a8301a6111c1f98381073601a43248545047208c437f84cc81fb166c2e08c3b06163bc2073c11b027602c4037852309fa166c33c8c3a81bb1fd402081a5092a157c0ef854b1cba3ffc163870906de15146cb82cb1c9a2d7a066c0290abe2f0401487fd0fea010403b805b0f7e24440ef83df081e0c0c08e80bf00de185427e80cd058e03747b688e107022bac17d82f90c46180206ec8ed00dd033624a872f011e253205fc5af1b5a146454191ba80ef016c01487bf03662c9c49d8b91017e1ff41bf87f500824d2403b8614817f02fc3fa804100b606cc59389411a4a1ff440e82ed0bc102fe3fa804100b62b9c05f80c985de0f6205fc05b00521ff41bf806f0fea01040d98b2712762e443df82611f4a06d403bd0a903bd016e014855f1b3e00a43fe87f500823ffc44181a5092a01444078d7304c2016c35f930f18d2250449d8c9b17223e9415d8a4880b71ff434840518abe16bc6d688071c4a44ac09d4029805600a455e805100b6368c03b802b019200ac52387f50f1a31a491f8d73157d01de0158ab90ffa03342f98d9e80b700ac3df844280a31fd401587bf00a200ac55d805b096a2a8a02dc02b1576016c3fa8041187624ec5c88abd00522ae421c87fd15821d3447087031bce2adc55f849500be35cc05f405b987624ec5c88943123200ac0148ab9157a016c55d807701931ff4560407780561fd4020874d11c2320c55b8491148d016e3fa802b0f7e014632587fd0cfd010e119842e806f063c078811680571ff401b807701fa1fd402085070f7e010c064805101b6125442992df0aa6178c29f842b144e06cc130802a80a303f4021898f00de167c27b804300a201dc02d859f09ee299c6958a6c80b7141c0f3805b1a56250451888bf188d0326028807701fa1fd402085070f7e00a4064404381fa0144024803700ee1fd402085070f7e010c0fd80c980de11bc80684f70b3e031c16d84bc80a300dc03b80fd0f7e141c3fa80410ada1ff4052805f00a2010c797806f12220f7c2cf80130ef5014607e80370ffa017c0528c0100ee1fd402087bf0d8a014442940378ffa032403b80fd0f7e141c3fa80410b76383c2b6805f01ba036c037805b006e24ec5c88f2f0c2a313a06ec0fd00ee0324707805f0ada1efc28387f5008212540d1843d129a3cbc4d980290c290326707807714ce1fd428387fd0b761c4c0208a5b0bbe03f452f8965020e017c531897109ea32cc00780db0b52169c24a8c6f001a409480a898b128e1d542ee8145103611241da40a1941629aa03bc0e70aa6367c0738553197e03f407387fd00be0324050806f0b3e1fd4020877d017e01dc2ec85d701ba25044a78f450f864924625825506e249441cb8297028e26344008afc828f087c67289cc81bb03f407387f500821efc28380a100de03243fe805f0efa02fc03b85d12046101464d8a8101ba28dc1888a5280ef167c9a48c59129a2e9c3e18ce524a201dc51a40bf8ffa1fd431c80bf07f61f2c36040e78ffa0324050806f028e039c11041478fea010427d814681cf032405080fd0a0e070c07380a523a5039e07e806f0fea01040738ea30026263a073c1cf14bd0326050806f01fa1fd402080e70d361ab40fe80c914be298c53681cf802629a2064c7f501ce07f435a86ad014201bc2cf804110ba290c4a0893b117e2e4429784f70a22387c06481f5039d07f607386b50d5a03f40e4c05f1271039e5d28c0105ce028403780fd0fea010449c81c90b3e1ff407380fd0fea010452f8a630026175453490130c6e2214163849483eb17545c8888b1776) (ReplayFast.packedGroup 6 0x7c37f80510c6e012440a8b4680a3007c00881b300d5007e0288637003a012402e801f0ffa252c0ef40518092157c65f805d003a017c00fc993002201743fa806b0ffa010400f806f0f7609ac08880a4803f01243fe87f90fea00442d78dad00a2468c908880d0e7a179432083c5003e0b4202ec2ad009303f403587f5003a028c02080db00de01243fe801d01460e2c0088abf0f762b043ec870312a224647978c83148d01263fa8041071601ac01585530091016e035802b04f5004600e80a300d600ac008830314c101262b686d7156d00e63da87b304c1004601c8e5d009200441a083fb026a18fc50987f900b500460248011134219141a7805d0df60f1c0328fa91c95019602489a1069e191402e86fb078e157c06b852480bb01244d0834f00ca00e43a38011003a1bfc02e8fa9166601b4005859b0fea14640209029090a2e82036c011009226841a7805d1f52035a02ec9a100ba157c06b852280bb01241a780110abe01b2024c039002205f402486e706aa09a402e8b4901a60fb41f887990e89034e293851f02be265a024c011007205f44d080d3029201241f6817900d10526008803902fa034c06bc9ef0ff21fd42b3801d01463dfc18187fd03ae367c80640d3803a05ac06a8e0e81631354264861e80cb00e4008801d1cba02c4032807b02f901962a6816100c601941f483f1078a4b440c140b181a6397401c801101ae01a40ea80b1029205f616786ef07f5052606b806907da17047de40b18162268432284770de1035e0698e5d0a9a004411881490a3e34b406b81798f660b3c1e39264829300442a680d302923bc43d982cf24ca0f2c302853e829300442a680d302920dcc72e8039068a26845fc8b41026a284c02d414984620d441aa87b3059e49945a183cb0291034e2a680390022007405186e30dce1b9476987b507f60d540368b331afa3c0c069827f08561fd4181900c81a70fa40ef406d80c63ea42db4039807201b416787b30462034c37a8b1708ee1a8403440d380da0b3c06983c502f236aa069c0390dd601b416787b31b860f441f4806b0f7e1ff4473406d8022369c01c82310f6a2fe4036835302f2157c28f80d304ae1fe43634179807208c42e0406d807208c42e080111b4e268405890ac807300446d3803900da1ecc3ee82ce80db268409d8358807300446d3803900da035e4d080b106b101b6036803900221ecc16786fd078e147c2b389ef1c9a234a036c03900220074051859b1f5205e403480d704d22ccc6be8f0306a20d543d9817b1c9a1fd437e806d185e0104181821104f1035e6d38bf30dee424c3d986450162111a01cc0d7007205e625584a10df100e600880d71f5200e206bc5230a4e158c5a88096807301a401c83fb20e6093c4bd80498abe149201cc01100d21ecc31f86391af61fd402d4011803a00e41a5834d02fa268472e813b016201ec5fc804901ae00443f68b330b9616f43424011803a00443fa85bc81af148c2938563012d004601c834b0f6a18fc5fc801100b500e600e8221134219141a480390756012437e83c707963ef430290aa80731fe411089a1069219141c0801d001600e437e86fb0e8e012437f8799010605e40c283a10082157c5d0859b0a3e0fa41f680d7038100e611080390702007405183c708fa0044020855f0a3e166c13cc46100de0c0c531878b0baa223c7b6401187420e7c00842218ff21fd41fd863f0682016a0eac54d07cd07062af861e8093284c79b40399cba00e400580090b5e165c240834107f618fc014875a803b012400e81c10b5e2a0a0e0c01d0ff201240e089370ac61ef435c8dbe8383012400e82c70f6a157c6d688e30f7900763fa801c835f06bc0ee8d64803b007403541478c8e051a0a5c4d70a890076020806f00921edc2af801d02963cbc3fe81d505762934575894b03be2b2c0e08b3883ab0754024414b8092157c020806f0052052c6cf87fd14d238545368a3f1ae60a7c8228a6b0f261314338414b80520074533405f8ffa052c0ef401d8f7e017c11082790ffa007449c42bb8db606ca13cc7bf0c96016a110c64b0092157c797805b8ffa016a02fc64b0092157c3df878d00be3cbc02d405f80821e3402f864b0f7e016c389878d00de1edc110811103831b6c03f41119f4a25344a88ba712322c9c088405f8c9601243df82c70ffa070402480a503be42a402f41c18abe1c2432587bf0f1a077c854854b1b2e017e02381c100b7033480640498092016c005802b058e29845a580cc80931fd4024805b001600ac52382790ffa017c25a84030cfd09ee0148a6080bf00ac02f8323145509e606d804900b6002c015804116da2afc52387fd15820a7c3818d6284cb35e403442618c8a1ba403d83568093012402dc7bf00d501263fe8049001600ac7c087f50cfe3cbc354893d18021142024cf81001600ac53086b51b3e30042b487fd00b6012449e4255892a2a72126c041161908ee23384630e4108e62e680d2833f191c62b419386ca0ae40c9400783ca067c0038c50846718ec305421f85720c1a0fec74d0f5a0adc15c8897049a19da0fdc92b172224cc47d874d0cea103c5fd867d0c5e1eaa06cc2971ee20e9a069c0d901a507d611b86391065079e2ae86051c510776408835883271404466416d8526061426a8544811708dc118808b0a8a)) (q (ReplayFast.packedGroup 6 0x11fc03742df88e201ba16dc48100dd016623c806e80a7014c02c40758e9601d2075c4f701d508562b2821485a318e431942cd89fa17da04cc55d013101de27b8076859304bc272419d833a1152071cbef01c50afe3a68738857724841de4027804e138a012c02509450ab63dc8100853f1b448e64299858e0d9a145c565053104c631e8130850718f4336427f8c7e235213dc643141d09e645e816884d720840694269a6520582130d2cf0499097e8528160848f36c40b5416d808a15ac01b816c847b1dc4096416d83e201140b6415381ea054a090c0450d560482109cdd305063b1a0ebc59500dd05b60a086ab217204847ea84fe82a707c485c82ff0f6604bc21590e502da151a004c52b1b6208945c88c03001214c429a840501be0bfc85c82c7025e1a8c103877f21f100266d882250f160024967820711fe1f6a054c7b9081e24ac601895301521d7c3b0825e824307c40a08a0904263d7c6a44019803208946d88327144600040358a6304762084004806f0fee13e485e878b14da1fac637838102a615ac090415398de29745368a5f0f7229044968ba710fe1f1c62e800d0aee299c37f83390c723912090cc2914ba1f1c8188c5d0b3629847148a668033006461281208033000411d832714460894004806f14260e940788ee505f60b1c0978a5d0032018c0aa90c50f7229844968ba7206104863a382251b620c9c511800100d6298c96787d90fae33dc7d283810ba22974037903b1c7e1da423f900d0242162c7e088ac80d703d421d8aa10da207b487b8ec705160a4c3d9812f07961bf2000c23b064e288c4108db1044a29ac000806f02a603d421d85d10bda1b44967841503da43dc7c087d71d8e0e0452e8c6f129a0ac46f3887f00d636da0a9c00103ae10543fb8fac800329ac11d88210012054c00092ce83af298c11d8327144620846d8822500de1e2c0eb8a7300ca31bc1938a2303ae29cc3fb8c2902ed075e535862b1f4a17544a78d071192297c022856b1aea10142c6800194da4114000415394d608ec1938a23104236c41128009259e105411e8a6302a6297c6a98bfc82a7075c02287b109e215ac199845f0bca132c26983d3016a26bc2ca861f02a601a41fa81b303c6299a11ec0f50f7224cc49588fb172235ac636412d8d4a07c434a910d17a60f343d9812c847729c418d811c845718ec31e80f88017002c71840e580160392112c00b2065088600582ea8063002c01842118016398a0fbc00b10cd07d6005877283cf002c123402f801600ba0f0c00b0fd1077e0058e3683bb002c19441d7801608aa0eac00b0d0d072600583c88383002c8df41b5801633320d7c00b229506ae00591f0834b002c81c418580164a720c1c00b23fd05f6005920e82f7002c0fb417980163f420b5c00b14a905a6005899082c3002c57f414980162a1a09ac00b160904760058b0a8223002c558410180162b4a07fc00b0ae103f60058ac281bb002c53740db801628e206bc00b0d91034e0058af6819b002c57640af80161b2a052c00b0d85010e021868e81470f8467f408b8d7a1c6a036c6bd008a15ac199406b8af20cda032c2c7073a0bec1ce82c7001201940ee835080cb0b1c004839d00ca01ac1448ede80d70f3c11e806302f501961638009073a06bc76f405f8dee022c37a405d858e0e740fa805b89f21faa028c4f9222100fe11b8399007d013e055846708c60402025c56508b501260f881410c6e2c82020c00b0ffd00ae3a68ea480530024037401f93a6000c4a640118c463c2c62e400b80d600ac0058a61002201ac015800b019a0c640b48a2a802301ac015800b148e0c5c530400b8ffa0044005855f00d61efc3fa8f2f2152367c0ef81b4801700442af800b2152367c014800b092a01ac3fa80410abe00446cf8f2f215201bc1c48f6d129a2e9c4a788c90f7e244403e8d4f227a317457340118abe01ac3fa80410016125400f8011034a4b7c08e822514d618e40248ec90b5e0c2471287b5035602ca024c9650fea0104295800b092a01ac037878b0baa32fc70a8a6901ba379a008c01f002228fc0248303014501262af8a49147e033434d80358c6e21843b5401180220c5c0e48a6280533b242d791bb1b59007e008800b00d61fd402081df0f7e214a008c9371296004200ec8250445002e005801f0ffa192c008c7f500d61fe4014900c80171edc00587f50499002e035801d0146002c18180110ffa4112005c01d01460e2c024894d174e253c64d802b003e002c008804b006a036c55c8975157e2af455b91650f861f1403081e1086216941b582bf047500d6008801d01460e2c024894f1936002c00f803511ca42a48af4035803a028c1c58049129a00445d38b270096253c64d801f00161ff492380351741012e00887b70ffa01fa024c01f00221ff4625400b8ffa012c024801f0022002c649801d01461fd40358041172606cc07f404b8092002c00f8011003a1fd40358041172600ac80840498016012400f87f90fea1ff402781de8093002c00f80fd0fea01ac2a987bf089a19fa005c00b003e016a005c00b003618ec1f880491c363754359804a8093153400583f10a4a05844f7400ba2560124057854d0a46166c00f8011003a028c3fc800b00521fd43fe8415042201048228ba08093153400f8b750a8613440f383fe803f) (q (ReplayFast.packedGroup 6 0x372114c62b0cee3c2416688f7070224041a884b7065107e609d831482cf095431581690cee3c2447b88fb19360e341c7890112a23df47d28143058a0ca418a80fd10d611840ab86e10446065409d830b12c608ca0a8c7fb167605440b381d103ef05ac0c6c31701b9059e37f82250ff62cec31b869902a226940b38b13130e1a4a0b3c3c50ed505463fd82af167503ce0018386817f053421f40958ff60252055c4f707121f844a6889100ee02fa04ac0ab09d6089437f8b3b01e6181404a40f3810a1dbc31b869912421ea422582a8812b1fdc59d824d01560214041822501a6002c307861702a2025417580f31cb60a7a04ac161044a02ac3fb80d3049a183c30b8151022218ac08e870f0e2212bc042816901fa050c45f88c91936059c27b8871031204040c6809503db06f406d418d834235b45e341898baa1e720b3c16902c202ac25787f7049a0474388870f01a603f40a188bf0b36002c08e824d02d203740e481f513ce0e341c783e5052e399c400415182c2034c31587f7049a002c08e870f0e222cec05584af0b3608940b4805d01fa07dc0a182c7117e054406e81c903ea279c1c0838f110205641c683e51b0a312406d4159862e05aa0a8c59b01fa12bc27b8871023a09346f380dd039230ec15c82b703ea279c4a185d9071a241400e803108ce1b820a1c941129e07b2079c111020202b627e8fa50baa4082055c60506720bd405687fb023a040407e859b044a058405582ed069e08940b0811d015603cc2ed85dd0fa613d44a0893b117e050c12a81f70d9e17d406e414382d20b1c0ef8ef10272151413682971002399c06e40f3823a1f4c8098255058e077c77881390a8a08a4151829906b607d43a3800b03f20a52055c4f502d217548098255058e077c079836d100221240a1894d112227cc2c185810daa2334055812702ce151414482f8828709f42cc40f38baa1bb43e380f3127502b605680c58ff62cea056c7fb044a0bd42cd8161023a0d5417680ad0a8a09c43fb80d3049a002c0fb81df1a2e03d406d860f0a7e1014309862b04da1c3c38880fd02d21bfc0a180c5051a0a02062cde70c5613dc387871102b22f1c06288950fad031638885d70bb201cc14b886f10023af41b68d0d018a06244a1894502a224142be86e082b313dc47b86810bae27ca0a1c1690d5e19dc08886810bae344a056c2250b3603ec05687f7049a002c0fb82c703be0bea056c22501f6059c17a811d0b3605840b48331028606340ac8801030e0e040ef80ad04aa09341af839113cd0cc634c863706aa0bb439a833086ab166c033806306620d54307870886ab00a4126811d0a5605842a2826d04e2034c005862b03ee0b1c0ef822906a20d6c20d89e70f8e0e3c4a083e519363ce2138c63704e10bd62cd82250dfe0bac2e185c51676017417a8ddb0a9215047dd870904560d54138c69904e10d561ff87c913de149217ac05d05ea040408e87f7049a17543eb894d174e0d3e61d80dc85eb1d1c17a800b06710bd64d2919913950bb617682f500d10d3609c830906290d2e1e58e6c86930bdc2a043398fee093201dc6370d3e0a2c49081f1162619a43bf83c516d20e8c097803b06010b460f887a2851718f469b401d84ee0072124c63b07e219a20f7c22b060107b61d78f7883d70acc12a80650291068e383870504a503ce44580f2821b043445d417786522fd403741379bd2323497b83148213190c32080d0820b15945e240c981ba070418b812d02d502fe44880bf08ce160205fc891119a0f041608394815b0e8c3bf8109020901460b081350e020332023c1610e0604d2006c0ad0032037402387810efe1514006868d017d003600c800d0c82032402886928193006402387810efe151406e8689017f08948779034808f00640068641008e1a5c028c1f10449011e00c800d0c8203743f88a710f7224b45d3804717a60892023c0190fee29b434f868b14ce31741128edf14b9003600687f714d9003600c800d14ce02b434f80470eea01440f7910d03d618441684047817e24b45d3878d001a299c3f88a710032011c0bb40bf8f720372028c27f00a102b66d880dc808f1844637400d808e037400c87b9125a2e9c1128db103e23b7c52e87f1001a29c2023c71307f900663f880dd015a1fdc53680470a12299c0148a710e2608946d88137003217b43f38f8103da298c17c8a5d09fa0ac429040ad81ba1fc4000405d80ba0a2c39f80ac80bb032405f87370491011e06e87f1000208940238a5d073a0b1c02e8a13134216fa023c7f114e20374014835f008e29846148f44808f1fc41a48a6b026e1fc41a48a6b01ba29a401485d10bda17c430386050c12298c7128339086a297c1fb81a308ae3f64023434981ba1b34000413781ba089409b8018868319a433786b7124d0ce627e8a40866f13dc7858f4485772f6c64e88e080ab15ac02284571dc213b4274802d21260a62029c05500a5017e0cf805e83df07bc15d43338bd62cc208cc06302310cc62b985ce802f15cc00b413f8ae604fa197c57309050cb62b9848680df165c03743298b1e01ba18ac59300dd04ee09d806e862311ec0374133826601ba09cc13900dd0c362dc806e861711d403743098bd201ba182c5e500dd0bde2f1806e85eb16d403742ef8b6601ba176c5b100dd0bae2d7806e85d3) (ReplayFast.packedGroup 6 0x13a42b58d851b5235c2055c13306290216176807185d201461828328809715544304047826601ba01dc31901b5006e35b9103008a012a00ac6ff044a00540288047023a006c07e85c30fe209343e8803b00e202ac75585491c5a1c2472d8e25053e49ec04283fe8157034c03f81610b860404253811117fa103c47d8f0912a20e249a48fa504aa1744163909306ea0ca418a82df061604e410b813b02621512038c6ff044a00540288047023a006c07e803b02d6129c06b8199015900ee3f885c30fa201c4199803b009d01c688186370ce601c40b581790d3e080408f40718fa2080c027c6372212396c6f2823280772484282803c8037089400a8047023a058409a804f007601c43f8824d0036077c055825480371bfc112801500a2011c08e8161026a013c08084f5007601c43f8824d0f06034c3a4862b05ce006c17787d101560954849837301ba050c0888c33081e003c053ccf311ee3c2422780a70bba2e5c1c682b705722ec41ea803082870fd427684ad08c20c2c093821906821b8431e890503f225442004127858e0d6409c813b0a8a0a0c0f9826f052902ae06987490c56050a00dc6ff002a0144023811d02c204d4383804f020213d401d80710fe2093406987490c5605a42ea8fa51b92253c4a682b11192326c448879d0222049c3e8801b04aa02ac16182c10b4209c40d1401ba1260fd427684ad065a006c31d882b0d6e1032093c1690b36171c05583c104aa046c849835280e30054023811d0fe201c208fc63716261a7c8cc866880e3005437f80510c6e01c4334869f03ed01c600a804f0dfe0894028803b00e218dc8cc8b1301fd031617780fb00de1ed43e883091cf501c631b81ad07d61daa01dc01500a2089437f8085023e00ec00a811f049a01fc0b0804f018a04d40288047023a034c3c1815109d2040427a80710b360bbc30285d51f4a253c4a688c9112216042308b5509ad01c612a862b09ea1c1c0b486ff0fa2424c06e83f51eea118416f85d51f4a37244a682b70572224448085810b0e1b842d081a3109221a40938071044505460b080d30c56005408f824d00fe013c0a1c10109ea33dc4a68dbb01b9047e00a80470fe20472062c015008e04743f886ff044a00540288047023a013c062410d8b42047c086850e818b04d404282e7018a00ee01d863701ff349c0c140fb85de0ca201dc63700761a7c16840c582020444257808309ea141c0b080d30c561d24619840f11fa23ec682888d12a217443f8824d1a9e029c17781070fa203fc0ae8cf70c3e09542739092814f1d24315840f1a0a30cc47e888d0a6e05cc47d89511fd2029c44b848a809f141c00a8051008e047409a822502c21bfc02785eb018a10cc07d8b1301a61d2404a8d270a7e151c12a87f1049a050c902866f039a037407c82b5062203941c34143802a1e0c30c84d6812b154404a40fb82c2089400a8051008e047402780c50bd605ac2a380f501590316202842d0842109c06987f1049a179c08880d3049a31b447e88a7025e021437f816302d6035c05e80db1cb20f4c1108669034e07ba027c01500a2011c08e82250dfe1fc402780c50286054434181670f060ffc3e480d7003619bc106820903a2349c17f823f01f60a542a2416788561a2c09782f882a326fc01e842b02d604bc48780ac828710143f8824d026a05842128551083a034c097814304560c042a081d90ba2079c64e8c7a8287093478483891a4e0952062c0c50449013e00a8225008e04740b08051009e0316550805c815b0c8c06d40958d6e0a2c2a1822b1aae03e2027c3810fe209342028f0901a610ac4ed401582a2089404a80c50ff600540b0811d0e22013c21d805d81b60c6406e404f8ff6047406982e702c205a42e885ed05ee09340058d5d129e253464d8ba71122017407e80e509ee167c52183c10b02013c0d0916880bb17ac02e85491e0a147c71287c91cb649ea00ac151018a02b400a80fd06720404069805d022217440b0800b124500563fb824d020213d411281510ff6047405685d102c21c3c38880d305ce05a40058dc9055235744a68ba712023434400849b10be22a40c681010c5605a44eb8e7d0c6a06840f2830704ea029c00a8c50815b05440b086ff044a025406287fb023a1c3c38880d30fee093400580ad050209541638167028603f20b3c25502020174088840f02ce08a20a1c24d02020474387871101a618ac0b482a902862fec0884143823a09340b5828104aa0404387871101a618ac0b484f10d5e076c2028411082606740a183d307d622fc0ee82891ef225345d38d0d09360a8c18382b901b90a8e27a819503f2167c287428984aa093408e870f0e2205a41c6838f075e0a5c49d880117220a247d2819503f1076e0b480d3023a1c443878101049a0aa45e381db05463c22154c8fb193625447be8142854709341c7838d09ea0474388862b02d20a244008e19052d0a26126838f023a16a41b68d0d0dda07d44a185db120a0ca400e866285030404069862b02d233dc4a7894d19362e9c5fd811100ba03f40ee8d0d05860b0440082718c6a0b62056c24d023a1bfc056805d01fa0a04138825485031ac408081c90f120ca4145882b03f102b608e827104aa1ac4080811d051607240568249105603f43c48328815b044408080ad03f109c667b894d0006)))) (q (q (ReplayFast.packedGroup 6 0x22242ee814d103224542494067856e087a031c12305e1017609080da80a30034112831702f23b7a027c64508ee1bd201cc1c302721da200bc7f10ff6089400b802b01ea170c2a4851f162a0f140978709017a151471680d103e60bf2015c8d900b9005e2e18225005615740948eb50a3e0fa400b80390306017406a80d1008a02640e581808073089401580170b86157428f83e91d6a129c0948261007203540688099009e2d2c4178b330c8e08bc58c81450371013e01585c30aba147c11284a7002e0f4c1308051026d00e62e1851f07a6013c0288b4b1c5e175401c4051847e253c692831b14ce29ac26389ac809f3ad472685c3045a0c545a585d10073309439740178b86157428f83e907e63ad4253812921261f4401c810501aa03440588239041a019c00b826704c613a418283290c3e0d2c087845d0fe6029201cc51f07d20fcc0318e4d047100ae01c824d044a170c028808104aa0e2408080dd026a0444015801300fa0c5c0698405162605aa015c255071203741ae8101026a0444027894f129a21fc0d58317023605ac03783151d8a1744589802b01a5013e1c4813519ee1f6c03f874d0ba21cac72480d303de047c027408184aa0e2406e835d056a04042e1805d0ac21d8c28f80d51d2605dc7b68061129a1884108887f166611a2028c101026a093408885c300a233ec069809700260242028c101026a093408885c3019a01442b087630a3e035405883d301a61d34804840f0dfe005415d87d11ab608848494051819a040406e8135049a044406d80510026175427e80d3001e1b6c5ab8d27002a0584321864118f63afc6b1809b129e0f5c14d852d006101462e18223027e1f446a28050807300e411285c3010223642b080870ec6039c28f812f01a20354332865d07f205ec42181b9044e0be41d6818f1361038e67b826f03f62a42040c0390b86020404bc56105090206112803919f6170c04880810e5639241b9909306ea0fe442180970a4d0206040894f193602e618d9246810302040be91391f4a3882048c5c3044639243e8827302661cea041c0f1012100e601c85610b861d8c28f80d51d26020c0bb825d166620bc69e837704b6095a041c5c30072158428f8e930ec6020c05c848d04160a2205ccc25042d02c60848d268107170c01c85610a3e08941638e930ec60a540378309060a15141cc806721260fb472880d080cf1f440b282988073098401c8e2f00ce020c3dc892b18062e444968f6d1aea02c4978840f236d02c66018b91044a2d2c31f910905620edc71784fd1eda35d42ea8fa51ee62eec46691c7080a081c13e87470c520c7c071813d1441020e2e18083016234f41bb8b3304b6095c29390f304e102c60af81570a4e3a4c03740838b86020c74981550501020e0bb90c9065100e6033813f0f7224ac5c882250b861b6c10480390fa20dd40a583810172393410e82cb012e147c749808302b615140588dbd0de9020e1c080831b7a4b1a04bc5c30c361864303809681730894033813f0db6170c01c87d104c20dd42938d5b1d263f043dc892b172208241638c0302960e040c380b901be3dcc71041879d263e1c1a38dbd0df5052e1908250812f1f441ba90931c9a146c10e82cb1eea11cc2a2839b030d00e603382250db60b1c3dc892b1722170c37f873316662d2439880391c9a04ac293906907a63a4c1e28233012e16dc37382370c32181c0a54097812e332c1a84039858e1c9c01c420994e61644531413f8b86088c141882e80cf1ee44958c03172224b42e18067045a020476b813e80cf019c104825d8f7224ac5c8823f04c108262e18607041209ca033c7b912562e442e180670fa2088c10bc31b010104fe47591b5225217547d28f731aea13f413e87ef11ba326420383b101c6085a040ca6314e629ac7c28a6c80cf351411285c30f9a0146163805100ce12a42938e4d1cd62432028c2c700d209741ab829901023934834813f00a10416082848d21290a7e641816a84af3a4c12b86fa852b3a54194422180b20884144cfc101a10a1628f80e707f2198484a4239a1260b3c1068ef90fa1018e726806302be0dcc735823880c720bc3938063047108b62e1851f1d6a39341164209865239341044283808e04cc7498281a1e60c52139c315045a43ca111c5c30446424a138ce4d0629007600e8b6a81c30384281426f96120e2454d4251945a3db451e4137826e148a116c06f1bd20c5200bc22d0812020400b413782ee04dc28f423f847e2b3c5688f51152108fe2ea8f6d13a643747c28a9a80a30c44028423395e2078c57d420f87121c720c0c1e902160bf41078181050a0eb2115c00b2122034a07bc0f71f4508a6311874f1711088e1108e4d00de0c5424f90f28443148c2938607093e0ca210bca3718b628d2106c74100d21734291815f0fa10556186882f1c920554104ce930a4d07be174832883b7167c3ac41c38266070c6a3813a83870b6c32286f4837f190c36c41a78c6e33b2025c5550da2012c3d041a3a57215141848328833b0ba408c808483331d542c441738dea016403440258ca6196431482510049059e4758b9713c637f20b1c4dd0ea6335433a415d856623344288839112624544a688e9120a1e4c63d8b2b0caa33bc36f8add04e606fc25d415191d62e9c0e1414385b601ba056c0450d6e) (q (ReplayFast.packedGroup 6 0xe2c042874d0ea6066404b87d5013e026453b86db1555027e53f86db15cd02663dc892d11222e5c47588ab10960e341c7829707120e0436683e1014a0b1c6bd809909ee2df4082807990b246e404f80790b0e378c6224097951e29e436d8abc810b0e2c1c68389071e0e0400b87b9125a24cc4958b97123223ec5c88c030182043c0428a95152225b404b8a8c810b005c171892b125a23ac5cb8933123202145c888fb02520b1c6bd85c901562b2c7d2802315ce07ec18b8a6680471de43bb80e5004502ae5c883e102621f5c2e8805911de025c1f282291599025e1f084f5024502165c88da702362a9453b8fa5058e02ac6bd8645012e021409d8309027b0b2c2a2411b972204a41638d7b026e2b2c0448fa5052e02ac04b811b0ba20afa09bc3e102622ea404b413189ee2df408287d72372175c14b844900f21e4a094ca7f14f625a425f83e1024702248dc8297023f01e4249410f802e2a8c55d8ab712b242447d2810f157a01643bc877701cb0c242a240c18f7224ac601892d11222e5c47583810e8e1d343a987d503320a5c42588ab021e047c08d80c1152a2a444b68a8d22b6039208dc6210c7e23bc5738acd15560f8462284f5237201e2060c3810d9a02ac0608aa9154a038608282a101c237da060c4f7058e369c1ee811b0dea118476285870182027c42c411b8d9a2ccc5a48353023601ec8678586823f29fc53d8a7712d212fc072c3e110b246e4719807901c9043e55b8a8f14f22af4163863f01563dcc06f82fa804300f400b8021184218e439587470dea1bdc9028e4704b206a430681a703a500860108c2080b30bbc31f80230932025a011c7790eee151409c81d700b21b9484a4021908e00f400b84ef0042008c084c325064e0c3c5268a3100d629fa011c7b912562e44011852f05ee089421d88d880471d543a9828710aa0a5c2958b11064a0c9c18d85ab00460bcc0358a44804713dc3dc83e107ba216449689352372008c475881b00f2062c22480250769041627b8db4804300f4423874d0e8e1ee44958b91044a00845738acb0c7e3db40558a9513a617440608ec501f5030657386cd1c9e3e440f880ae8043211c00b84ef00421ee44958b91020900863dc892b172224cc452892d172e23ac3aa87530e9a1efc0cc82ab119e208c44e8325064e0c6c0108a5f07c21114220878f09be1e946228f49142e189c1b180c10b5a3db420c4105913e039e18d8a6281cb0d8c62240d5966605ca055c499058e025c18483050a8a08dc1cc883281330bdc04bc2ef01f6016416d909300d207e40998726810318e4395819d05de02440d18059212500f600b8081007a05845818aad15fa2a6455f90dd0f7224ac5c887d91896025c134880b0481025e0b087b912562e44496887f11d62624574809704d20904567815304bd025e1f08bbf112e13d444f91b9182e01cc162829700f221bc6fe8c4512ae1eb419e8362807b00f4130409185de1f4201ec0990102024404b874b002e02ac12a8cf7129a254448c8255002a320c0b58225007a034c05e82b501b900f631b869f124200f414982d0817b240407289c70163118405340ab815630944dd40ab802e1d2c05887b912562e443eb887b112e02ac19289c281571ee44958b911e6205d41c0893311f61d2c1be852b007a46dc3158a9301560f92058cc2512b102660408091012e1d2c04c801504aa33dc4a88919053e0444080874b04aa33dc4a78c9b1866034c464801701fa0e241128b13080a3b1473b807d0ba203ea04cc0810122025c3dc892b17223cc41c49274812f09bc58481350f7224ac5c887d918961d1c915892125bd024604080170122025c00a824d04aa03f40f080cd0712205c4d640978f7224b447583a912562e4449688eb13761d2c79891c7189a2562048c081002e1efc09a8b09131a2abc54d8ac104de2bac3dc809307c21894496892b11d621fc5c880910e1633dc386875d012e026427b85992372094a04cc52b19ee16ac0b78c911c25025e560898d026a08fc8b381b5237210fa040c0170102025c058809901ba05841268135022205a411282c7017a245c48a891319362e442978cf901a607f407240bd80fe04d400a8c8302d60c6405ccf8103d902c604b824d00fe005c07e813502c20054040832b03c2033410889ad11d223ac5b1891515ba25ac23080dd014e13dc4d688eb122a23a45b18b9111260adc00e40a785ee03ea04bc517012e098204cc2f70131025e4238097002e13bc17180170f7224ac5c88c7b0ba2026405382e719f602ae3dc892d172e2df44958b9118f6175c27b8f3102ea1d2c49989191cc223ec4b5889706361664534825322d232f475885a103421eac1028dd0814f1ee44958b910155026617780a10fa20ca418a909306ea0d141a3920502720b7c1858cf90a8a07e431e813101ae1d5a04bc017012d02061128099049a04d40888101002e03f40b084f5001e1d2c06e82e70102034c3158bfd081e029a040ccfb0101026613087b9126623ec05c8081013229ac67d913481331ee44958b910132020467d80ab9e62029618d85de814302ac39d4099810233ec9154081802e020404bc7b9125a23ac18d80a0803b31ec798874b190a05d400e40918a3a2b02040c0cd002a0584088824d0422040409a80fd005e313403f816309ea3afc0da88f111d6) (ReplayFast.packedGroup 6 0x5c02188f717b22f5420281d90f5601540ca837b01f601bc023830502762ccc32292c680873e3c7d286cd00850136177826d1c3a15142e881ee8087225c16288ab0556188c27a88eb076223340c9806707b60f0c329803d891e11b2019c013004304d4003800f0e8e1d34069863f01ba070418b87df02d50076090816a8027241c04b8013108e001c3dc892d126624ac48c88fb01ce2e440078439002e09e47d2802317223e3c27a8b9708461f6444b838b00e60a5c15588651166047c02b91b909c20f6c3c88dd10c9a233400e806717aa29a200ec1a103c9004e4238007001e025c48387b912562e443a6826b0eaa1d4c3a6832b0d9a10e4011852f033222ac073852f0f723db42ea892d12560e2c5cb889118060382003c00f002e001c009801d02c2093409a807f019a084412a80dd0712129402680b0803b098448388470aa236c4021803311b1004e0038017002609345818af108a603da009c01301fa01fc108810101ba095467b84f51645004e00987ef032d004e28b88470e020c6c0098a6114c625941c484f50c4a1ee40498fa1125a24ac2ee85db05820b0c4758b910ca633dc1ed875d0f35001e130800f000e00742a8832b004200f402780dd063202e40e0404f920e010e89c88d904d619ec112403d908e04d200ec32b003a00863f18db102c2033403a816a803b10942a88b2504f61aac2f786d110c2150c30e82cf25ae03e41468f3706b1001e00b800f000e005418d84c6800f0cac21c801d1926004c0b48161049a04d407e807f019a040406980dd00ea053c27a8007129e25344a88d250042246438588b70579001e0b084f5026a01fc0ae80d3029e05a47d28f8f112e0b1403982ab1156219401088f703ce1eac003852d1205008647588cd135a0f6c033401d8656004c0b0824d026a01fc066821101ba01d40b5810101fa13d409a816902ba052409080db16ae031c5a283db003a253c4a6895110e214b4480891900ce2dac3c9886d0489007633984391e62225c33a83810556252444e806701be105c152401384c2039c4238907002613bc27a87b9125a24cc495890112322e443c9829d0a2e27ec7d1819b0039004e18d8e12801f005c01e8021049a010c03c800f0202004c685804f01ad004e010803d0086037431c83031a4e0522007c13501a61d34088872b01fa05a427a8013081e02040488d0b04aa0d6c0078cf301ae0e2467b85dd040634fc4a7894d089e232464d887f13be18b429b867d066a03a413a87aa80f300f40218017004201e400b807d240a01ea03ec6390e561bec08c85c919f20d0c724407b8e56069c0fb40799a161a7c0c140438086008401e805981ba0c5c18c816b01b601ac1818148809f0374112806b0075010e01080cd002e03f40f08135049a04440b4803d020213d4027838103aa0e3c1c4838d04aa037402180d30e9a188c84888f711d62e5c46682dd16f1010e27a863f00461754007829700f201ec7d287470dea0164021407b929e03ac69288bf020a180a03cc63f058e2ccc5a48c6306a60d44095807b0dce08dc2a284290d1e01666ce80ae809f005c01080fd0222040427a80cd03c204d412681690f7e013c069874d01da424480588f70e2e1c545cb8c81017e144a027c017004203f4088810109ea03340f08135049a05a401e805904aa01e47b6820f0baa01f44a7810d080e349445f8513020a027406e852d009d01e60108017007a0444126813501fa0784066810100b218fc06e818300f20704041812f05b6031203cc079002e044412680fd0202016406e82ef1666055c1128083028604ba03cc0170222093407e810100b201e404840838632070485c8d490106036a03cc25501ba0ad427a81690d9a1bfc44986290c4e01e46fe882711d2030c5c8831d0fb2227c0cc407989ea095406e82b506ba059c170894d0a261f6444f88971176066443e886b1d09016627a816901ba008c7b685d500fa253c07584071a4a22fc464852d0a260414719804f85b2180a011c63f05de01640118309060a126406a854506ea04cc11b85f90dfa0b6c1674021a59e00f400b8021071201e402780851a16130c04c867301ae01ac45a409b814e0b6c4b04085807a01e431c8d270449013e01e807900420e2c1c68389071e211c00b87b9125a24ac4488b911806013c6858a8d010a026433980e30406035a04cca970d3e3a1a042c6390e561d1c3a686f50dee2a5c9028ec50d2e391c12c865e809f005c1c68389071e02040278fa501cd013e04086390e560e0436687470e9a1d4c0cc8da70dea126445592050b92391c3348e4903a6424c34f8489009e2b3404d850280f300841c68389071e211c01e8017010a14ac03c8099151e2a5454684c30f720f84496893312562e5c48c88fb172202ac098809f152d02661c0838f071a021404b87b9125a24cc4958b97123223ec5c88099014a0b8a055c3e1045204c41f287d6814b0b1c6bd87b912562e444998919125a2e5c09b8108813314ac1c5838d071e29fc53b83e102620bdc02c87d726320f943118a92812f005c2774079807a211c010808507160e341c4838f0d9a005c3a687530faa066414b884b1156025c04c8a9512da2a3454b84c30f720f8449688eb1122027c27b83dd00f1027e17b82ef014e0c5472f8b4b05b602da04cc017007a211c010838f0712))) (q (ReplayFast.packedGroup 6 0x166c2e087c700a61ca4118894112761d1c3af87610df221c45c8888b08c20ae41c187da805f0b1c00b802f073603c40c78dbd0226013c0bf805f0f3e187a017c769005e067c2a2805d0dea01647498dc480bb19145a94059849e099202bc4f10d7a011404582151b5232da02ac2eb069a00d4038813c800f001c11d4053800e07d2027c007088d013600381a48097001c4ae4041800e0102024c007023900fe0038a70807b0bac1944033873a3f9a017c769007d00ae7628f90804f03442944017800e009c00b80cd005606bc09a8007023a03f4014859f01a6188c38980dd118a1f0c4a08d25117e2ef41dd8007023a00a47a180fc8057001c00b80cd023a009c09a871301fa03740e4801d165200bc4a082a71a4a22fc17089830ca50096108803910a1005e2778907004e005c012800706364032012c31b0019005e18d8007004e29c45368713044a23646d8832502da054c52f87b9002e0f84051892d2372169c4758ba70049009e01980cd0056034c31180fd01ba009c088802f007a08944f584f509ee040417b8047887600ea01ec62301fa1ebc16a82d7173900e615a81ea804f00ac01980d301fa03740668225004e00e427a84f70202154417b8dd9007500e6003811d01fa188c4288875127623a406e80391d9e072432887c48073001c311811d05c2195c2868c3a804f034c00382d305ae0b5415c82b70f5e188c07e811d173a00e4013871f1c6a10da01cc0070f5e0b5c08e8c610b5230f201bc5dd012605c46a1403389de1fdc0194035826635f401c40338636299c539802b14d200cc11280210003001c0004033800e29c44b28a63002e1ee470c892d126624ac5cb8ba711f62e44601895f167a156438f8235121100ae003803701fa037408e802b0066155401a81490566012435280ef008e0c4c00a8211007901260c2803582a60562019c03701ba00cc112878702b100ce01b80fd020213d406e80cd0056005410882250092044401a8032809305b40ac40378fee00dc27740478eca1a9413f81bf009500de01b8db10f0e0892012c0250f8900f60ed8348806f0c6c53987b9125a23ac5d3803714c6005c0038a7114d6299c4b2892d12562e9c5c88c0308462cf47c4854e806f001c53881b3006e267452f82f7164900de0038a6714e206cc2328c44806b0b5c4444033819a03f40179290804707bc18a81390a89005e53084f514c5001e3f88006802724044758c5b1d322b72003c7fb000d003e46c8db1217203c411e4007802e003c0038013007a093409a8225006a18e407f872b0c72026c35b8033004500d601a80d301ba011c01b8254808f0e2415a8046806f00dc01d4047802a058479880bd129900f601e8db0806b154434e8034807b0894009803d001d008e70680950046339c20e84211a7a0cba021c2f7087500f62a888d901ea1cb40228aa10876045419f841d0166084a01bc2c71ba60e640de40238fa224943354013800e003c1128013007a1cac31c80230306037435b83190516383433480db03a20fac2b58045052222e406781148047003c0038225002600f401182610636385401b403d802e010c12680fd0202058403f825509ea33dc4a6803d01ba086c06940438086098418d9139006f309432d4013800e003c0098033048e36c40c6401386560894003800f0872005c0238169049a04d407e8101002a058403f84f519f61e0c06980dd06320c5c06d816b0ad6011435b8b6f2126004c47085d5129a25446e488911202246415b8077138e040c0658467006d004e16380130122253439d890102662bcc0814047844a001c00780430f0609ac18d8a6d14c61ee44958b9104c2330c2ea801280871a740248db0807b03740c1831900b900de15c82d9067622cc43784e1048a1e52019c6390e561adc5f3808e80471cac0d683eb144d004e67d82ef2692312c2e88381014202441b9909309da0fd4256830b05be07e409381b70681001e003801300460162016c319062e036c035816a8047004c0038225004323640358db080270984003800f002e004c01180fd0202095427a8021044a060c173813519ee254448c894f193634944a680cd02d210e4101802d01a6188c5ea863500a639f44668dbb05820b0c16c833b10ae22cc43281c703ca2ddc14d81fe805b18fc35581f102822c82010c0210047004c0078023032e005c0168a9119ee253c5e182ac805b309421c895919ee227c3eb87d9153625b42ed838d052e1ee4459892d12662e5c48c811f00ae13841d987968047001c007802319e22b9c31f874715ce0c9452687df24cd008e0098007004642743dc892b1722005c71d87b9125a24ac13c86cd113e1cbc2ea85db005a1d34135402d89ea2a6c57a8b7f0ec2188c16288cd11560b0c1b2831d07b60f0c01e81e28047003c46c8225024236c2009c007001e004c09a80cd020200cc06e8023129e349464d803701a6188c5ec8bd5080a0764181814901ba033400b8319062e036c0b5804500aa00b41e9837b0cae194c0dd86ff028e1bec32282c8806f004c06e800f003b0c640e08317003a036a011c0dd002e03f427a80cd026a05a4003800f1f4a008c06986230632070418b80db02d615ac0228037008612bc2ed8e7d0826077c2a288fd21ee22342994043801e001c7d281c10ad6011401b804d062e0c0c01182ef1f1e) (q (ReplayFast.packedGroup 5 0x5ac01786cd0052008408084fd01a6000409a8049039205a412a82b50006004448a80cd0036044401a8941127621c443e888b0c5a18bc031800f19fa00b40038395244e160c2c2886f0ba622bc235400f84aa000409a804903921d443a78385006221ac09292270356090c1c085c1001d00d600a800b00320c6406d80210202012412a80d300520c5c0b58001026a13f415a8011019a006c2b0802f0c722c9c61d86ff0b36021c40f800f025e07a40e687e70fca2f940dc86f507f208bc24e8cb700d100be0058029002a008408084fd01a6006400081610072019469a804c805b168c2d28253072a49fa013c0490e9e0e14018886b024a255c77a4021802a002c00c85ed008d0056005831b0031003e085881e8017000402040078e32137c4094005848607142e082e501761962000c225000219cc003800501ba032418b83190e8e1d943b6877102f2036c00a824d21da0e6c8128254800b001c11280010636003c6d888d9001a1ecc0a082c70d4a07c43c3812d02a6098452e8b2d04021d1c81291990dfe26940d940018fee008406e803b0002008408080d3049a0374024822505ce0c5c0e4816b004e0114088840f001603f427a8e19000a058400a862b164e250449d88c9193607745c89017178e0adc0e78f78800b03f408886b1000a231c0c48035106d00160b480490f1a000c002803504a9002e016800b05d60162016c6b10e4a18e412480530cd603440e890c4804f008406e831702d60004080824d02d201241128017019a141c0168111004e058411581b111ed009e01080d30002040411280dd062e05ac00b802d0222103c06686230ac201240e4824d05ce009c12a805509fa17540278d13005e1bfc59381510c92250447b838d071e14b43d58bd6804f188c2b08389056a000c00f806111ee17442ee85db05d600f408b8e9305b60654013402191b20c6c539800114c629a411282e70f1a041c6d883250086011452f840f0f7200dc01089331256176c4528b91140e0362021c3251b62041c18d8a730002298c534822505ce1e3400b8a67005a297c3dc840f006e0084499892b0bb6229447d8b9107720362016c56100ba1af410a85c500ad008601b80a880030894000804901ba09340e4802d0632002c02180da80030894010831b0001002e06981690092058400a800b0c562c9c4a1893b120a2e4408180cb0dba14bc6ae8f7904ee119c2ba82ab00ce15ea022c6af09e215ac02e8767008a134c5b780b500d206440564035858e18e43928035033a26dc0ef85451de20bb41a6405d89e201b202cc08d103e014e358828a800b2e5c2cf8c490009013e12a824d0092) (ReplayFast.packedGroup 4 0x80070ce6002402480dd039204d41128317063205ac06d81530202000c0288d9d049a0e040ef800b002e03343898b290c9224ec2ea8b9105d61f64038807e8007002412a8001000e002406e801d000600a418b816b044a0c6406d8153009204d449480cd0e26005c15a8b29128221e469281c90ac2001449d887d020213f4339817902d221c429680250c42189c3ba8f951d8a012c37e848904320e5477a4003801203740248003129a0c5c0b58225000e0c6406d8153020219cc0bc8001003a09340058389003e33dc00b8f6d0ba21d1c03f802b0079002e00480070c6e1a7c5e98747001633ec12a400b8012037407980488013001c000831b007e00345368a73044a36c446c81f102a6298c3dc892d12562e9c5c880890012225c44f800b0ba21754147801714ce22c41758c5d002629745358f810045002e18d800d14e6001c490874719f6196a003c2250016006400a802f062e05ac18c80db001e095415a86cd01a6000409a8049039200a400380fd066e290c2cf862d0c5e250449d88bf10f221f403180111c3e012400081350006245467e862f0c5a05a416c824b06c2094c38c88031026136c0184011856a1d443a780271c4600c2007c39d058e00cc17d805b01e2284a003c0150016006418c80db062e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h61 h90 h105 h112 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z949,Z3997,Z949,Z949⟩,Z1744,Z2427⟩,⟨⟨(R u71 Z311 71),Z3593,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1139 71),Z4071,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1895,Z2621⟩,⟨⟨Z524,Z3803,Z524,Z524⟩,⟨(R Z1374 u123 123),Z4160,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2080 57),Z2754⟩,⟨⟨(R u71 Z729 71),Z3925,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,(R Z2297 u61 61),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3352,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z4015,Z1022,Z1022⟩,Z1777,Z2488⟩,⟨⟨(R u1 Z376 1),Z3652,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1190,Z4089,Z1190,Z1190⟩,(R u70 Z1940 70),Z2678⟩,⟨⟨Z592,Z3837,Z592,Z592⟩,(R u28 Z1391 28),(R Z2165 u105 105),Z2776⟩,⟨⟨(R u1 Z806 1),Z3942,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1576,Z2336,(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z161,Z3417,Z161,Z161⟩,⟨(R Z1056 u69 69),Z4033,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2528 121)⟩,⟨⟨Z428,Z3712,Z428,Z428⟩,⟨(R u57 Z1234 57),Z4119,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),Z2694⟩,⟨⟨(R Z631 u69 69),Z3876,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1457,(R (R Z2219 u105 105) u123 123),Z2802⟩,⟨⟨Z858,Z3961,Z858,Z858⟩,(R u1 Z1656 1),(R u112 Z2366 112),Z3178⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3500,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),(R Z4052 u90 90),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2579⟩,⟨⟨Z478,Z3756,Z478,Z478⟩,⟨(R u28 Z1283 28),Z4137,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R Z2033 u48 48),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,(R u112 Z2262 112),Z2824⟩,⟨⟨Z913,Z3979,Z913,Z913⟩,Z1707,(R Z2406 u48 48),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,Z4003,Z981,Z981⟩,Z1749,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z315,Z3619,Z315,Z315⟩,⟨(R u71 Z1148 71),Z4075,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,Z2627⟩,⟨⟨(R u28 Z530 28),Z3813,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R u28 Z1379 28),Z4164,(R u28 Z1379 28),(R u28 Z1379 28)⟩,Z2122,Z2758⟩,⟨⟨(R u32 Z751 32),Z3929,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1538 32),Z2304,Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3375,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1032,Z4020,Z1032,Z1032⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z383 1),Z3661,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1210 u96 96),Z4106,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1950 70),Z2682⟩,⟨⟨(R Z602 u5 5),Z3854,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u28 Z1395 28),(R Z2169 u122 122),Z2783⟩,⟨⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1582 u96 96),Z2348,Z2908⟩⟩,⟨⟨⟨Z189,Z3441,Z189,Z189⟩,⟨(R u6 Z1065 6),Z4038,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1832,Z2537⟩,⟨⟨Z440,Z3719,Z440,Z440⟩,⟨(R u121 Z1257 121),Z4123,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z1994 71),Z2698⟩,⟨⟨(R u6 Z642 6),Z3880,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1465,(R u112 Z2250 112),Z2807⟩,⟨⟨Z868,Z3967,Z868,Z868⟩,(R u65 Z1676 65),(R u112 Z2371 112),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3517,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),(R Z4057 u90 90),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1874 u5 5),(R Z2588 u122 122)⟩,⟨⟨Z493,Z3775,Z493,Z493⟩,⟨(R u28 Z1325 28),Z4148,(R u28 Z1325 28),(R u28 Z1325 28)⟩,(R u112 Z2042 112),Z2733⟩,⟨⟨(R u7 Z688 7),Z3909,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1494 32),(R u112 Z2266 112),Z2835⟩,⟨⟨Z926,(R Z3983 u90 90),Z926,Z926⟩,Z1721,(R u112 Z2412 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z999 u92 92),Z4007,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1760,(R u112 Z2474 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3625,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1155 71),Z4080,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1918 6),(R Z2642 u123 123)⟩,⟨⟨Z575,Z3823,Z575,Z575⟩,(R u28 Z1383 28),(R (R Z2140 u44 44) u58 58),Z2762⟩,⟨⟨(R u112 Z778 112),Z3933,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1547,(R Z2324 u105 105),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1039,Z4025,Z1039,Z1039⟩,Z1795,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1216,Z4110,Z1216,Z1216⟩,(R u7 Z1962 7),Z2686⟩,⟨⟨Z613,Z3861,Z613,Z613⟩,Z1433,(R (R Z2191 u44 44) u59 59),Z2787⟩,⟨⟨(R u65 Z832 65),Z3951,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1589 32),(R u112 Z2357 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3456,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1074 6),Z4043,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1839,Z2560⟩,⟨⟨Z451,Z3735,Z451,Z451⟩,⟨(R Z1263 u90 90),Z4128,(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R u71 Z2002 71),Z2703⟩,⟨⟨Z656,Z3884,Z656,Z656⟩,(R Z1476 u125 125),(R u112 Z2254 112),Z2813⟩,⟨⟨Z884,Z3971,Z884,Z884⟩,(R Z1687 u105 105),Z2382,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3540,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1116 7),(R Z4061 u90 90),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z506,Z3782,Z506,Z506⟩,⟨Z1339,Z4152,Z1339,Z1339⟩,(R u112 Z2054 112),Z2742⟩,⟨⟨(R u7 Z703 7),Z3915,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,Z2273,Z2839⟩,⟨⟨Z933,Z3987,Z933,Z933⟩,Z1727,(R u112 Z2416 112),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4011,Z1004,Z1004⟩,Z1772,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3642,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1170,Z4085,Z1170,Z1170⟩,(R u6 Z1924 6),Z2674⟩,⟨⟨(R Z579 u92 92),Z3829,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 (R u28 Z1387 28) 32),Z2154,Z2767⟩,⟨⟨(R u1 Z798 1),Z3937,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,(R (R Z2328 u105 105) u125 125),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3388,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,Z4029,Z1048,Z1048⟩,Z1799,(R u121 Z2519 121)⟩,⟨⟨(R Z417 u105 105),Z3696,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u57 Z1226 57),Z4114,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1971 7),Z2690⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,(R Z1452 u61 61),(R (R Z2195 u44 44) u59 59),Z2796⟩,⟨⟨Z840,Z3957,Z840,Z840⟩,(R u1 Z1644 1),Z2361,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3491,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1089 70),Z4047,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z469,Z3749,Z469,Z469⟩,⟨Z1274,Z4133,Z1274,Z1274⟩,Z2011,Z2712⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1480 u125 125),Z2258,Z2818⟩,⟨⟨Z898,Z3975,Z898,Z898⟩,Z1698,Z2398,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3566,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1127 7),Z4066,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z516,Z3787,Z516,Z516⟩,⟨(R (R Z1370 u92 92) u123 123),Z4156,(R (R Z1370 u92 92) u123 123),(R (R Z1370 u92 92) u123 123)⟩,(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3919,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1529 u90 90) u96 96),Z2283,Z2845⟩,⟨⟨Z942,Z3993,Z942,Z942⟩,Z1736,Z2421,(R u128 (R u112 Z3302 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z3998,Z951,Z951⟩,Z1745,Z2434⟩,⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1142 71),Z4072,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1900 u69 69),Z2623⟩,⟨⟨Z525,Z3805,Z525,Z525⟩,⟨(R u32 (R u28 Z1376 28) 32),Z4161,(R u32 (R u28 Z1376 28) 32),(R u32 (R u28 Z1376 28) 32)⟩,(R u57 Z2081 57),Z2755⟩,⟨⟨(R u71 Z730 71),Z3926,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1535 32),(R Z2299 u61 61),Z2853⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3353,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),(R Z4016 u90 90),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z377 1),Z3653,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1193,Z4102,Z1193,Z1193⟩,(R u70 Z1941 70),Z2679⟩,⟨⟨Z596,Z3839,Z596,Z596⟩,(R u32 (R u28 Z1392 28) 32),(R (R Z2166 u105 105) u122 122),Z2777⟩,⟨⟨(R u1 Z809 1),Z3943,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1578,Z2337,(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z162,Z3424,Z162,Z162⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2529 121)⟩,⟨⟨Z431,Z3713,Z431,Z431⟩,⟨(R u57 Z1235 57),Z4120,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1988 71),Z2695⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,Z1459,(R (R Z2220 u105 105) u123 123),Z2803⟩,⟨⟨Z860,Z3962,Z860,Z860⟩,Z1661,(R u112 Z2367 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3501,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),(R Z4053 u90 90),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1860,Z2580⟩,⟨⟨Z481,Z3757,Z481,Z481⟩,⟨Z1286,Z4138,Z1286,Z1286⟩,(R Z2035 u48 48),Z2727⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1488,Z2263,Z2829⟩,⟨⟨Z916,Z3980,Z916,Z916⟩,Z1710,(R u112 Z2409 112),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,Z4004,Z987,Z987⟩,Z1751,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3620,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1150 71),Z4076,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨(R u28 Z535 28),Z3816,(R u28 Z535 28),(R u28 Z535 28)⟩,⟨(R u32 (R u28 Z1380 28) 32),Z4165,(R u32 (R u28 Z1380 28) 32),(R u32 (R u28 Z1380 28) 32)⟩,Z2124,Z2759⟩,⟨⟨(R Z761 u48 48),Z3930,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1541 32),Z2311,Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3376,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,Z4021,Z1034,Z1034⟩,Z1786,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z385 1),Z3663,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1213 u96 96),Z4107,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1951 70),Z2683⟩,⟨⟨Z609,Z3858,Z609,Z609⟩,Z1428,Z2170,Z2784⟩,⟨⟨(R u65 Z826 65),(R Z3947 u90 90),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1583 u96 96),(R Z2351 u48 48),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z190,Z3443,Z190,Z190⟩,⟨(R u6 Z1067 6),Z4039,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1833,Z2541⟩,⟨⟨Z442,Z3721,Z442,Z442⟩,⟨(R u121 Z1258 121),Z4125,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1997 71),Z2699⟩,⟨⟨(R u6 Z650 6),Z3881,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,Z2251,Z2808⟩,⟨⟨Z872,Z3968,Z872,Z872⟩,(R u65 Z1679 65),Z2372,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3519,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1105,(R Z4058 u90 90),Z1105,Z1105⟩,(R Z1875 u5 5),(R Z2589 u122 122)⟩,⟨⟨Z495,Z3776,Z495,Z495⟩,⟨(R u28 Z1327 28),Z4149,(R u28 Z1327 28),(R u28 Z1327 28)⟩,(R u112 Z2045 112),Z2736⟩,⟨⟨(R u7 Z697 7),Z3910,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1496 32),(R u112 Z2267 112),Z2836⟩,⟨⟨Z928,(R Z3984 u90 90),Z928,Z928⟩,Z1722,(R u112 Z2413 112),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1001 u92 92),Z4008,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1763,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3633,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1156 71),Z4081,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1920 6),(R Z2644 u123 123)⟩,⟨⟨(R Z576 u92 92),Z3826,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u28 Z1384 28),(R (R Z2141 u44 44) u58 58),Z2764⟩,⟨⟨(R Z786 u96 96),Z3934,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1549,(R (R Z2325 u105 105) u125 125),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z4026,Z1041,Z1041⟩,Z1796,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z402 65),Z3689,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1220 57),Z4111,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1965 7),Z2687⟩,⟨⟨Z616,Z3862,Z616,Z616⟩,Z1440,(R Z2192 u44 44),Z2788⟩,⟨⟨(R u65 Z834 65),Z3952,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 (R u28 Z1592 28) 32),(R u112 Z2358 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3469,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1076 6),Z4044,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1841,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z454,Z3739,Z454,Z454⟩,⟨(R u28 Z1270 28),Z4129,(R u28 Z1270 28),(R u28 Z1270 28)⟩,(R u71 Z2003 71),Z2704⟩,⟨⟨(R u70 Z661 70),Z3885,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1477 u125 125),(R u112 Z2255 112),Z2814⟩,⟨⟨(R Z892 u90 90),Z3972,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1693,Z2393,Z3211⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3559,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),(R Z4062 u90 90),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1881,Z2594⟩,⟨⟨Z507,Z3783,Z507,Z507⟩,⟨Z1359,Z4153,Z1359,Z1359⟩,Z2060,Z2745⟩,⟨⟨(R u7 Z704 7),Z3916,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,Z2276,Z2841⟩,⟨⟨Z935,Z3988,Z935,Z935⟩,Z1730,(R u112 Z2418 112),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z4012,Z1013,Z1013⟩,Z1773,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨Z368,Z3644,Z368,Z368⟩,⟨(R u32 Z1172 32),Z4086,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,(R u32 (R u28 Z1388 28) 32),Z2158,Z2768⟩,⟨⟨(R u1 Z800 1),Z3938,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1572,Z2329,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),Z4030,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1800,(R u121 Z2522 121)⟩,⟨⟨Z421,Z3707,Z421,Z421⟩,⟨(R u57 Z1229 57),Z4116,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1973 7),Z2691⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,(R Z1453 u61 61),(R Z2196 u59 59),Z2797⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,(R u1 Z1647 1),Z2362,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1091 70),(R Z4048 u90 90),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1849,Z2568⟩,⟨⟨(R Z472 u90 90),Z3750,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1275,Z4134,Z1275,Z1275⟩,Z2014,Z2713⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2259,Z2820⟩,⟨⟨Z902,Z3976,Z902,Z902⟩,Z1701,Z2399,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3570,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1129 7),Z4067,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z519,Z3789,Z519,Z519⟩,⟨(R (R Z1371 u92 92) u123 123),Z4157,(R (R Z1371 u92 92) u123 123),(R (R Z1371 u92 92) u123 123)⟩,(R u57 Z2074 57),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3920,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1530 u90 90) u96 96),Z2287,Z2846⟩,⟨⟨Z945,Z3994,Z945,Z945⟩,Z1741,Z2422,(R u128 (R u112 Z3304 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z4001,Z952,Z952⟩,Z1746,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u71 Z313 71),Z3613,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1144 71),Z4073,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1901 u69 69),Z2624⟩,⟨⟨Z526,Z3806,Z526,Z526⟩,⟨(R u28 Z1377 28),Z4162,(R u28 Z1377 28),(R u28 Z1377 28)⟩,(R u57 Z2083 57),Z2756⟩,⟨⟨(R u71 Z732 71),Z3927,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1536 32),(R Z2301 u61 61),Z2854⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3372,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),Z4017,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z379 1),Z3656,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1196,Z4103,Z1196,Z1196⟩,(R u70 Z1944 70),Z2680⟩,⟨⟨Z599,Z3840,Z599,Z599⟩,(R u32 (R u28 Z1393 28) 32),(R (R Z2167 u105 105) u122 122),Z2780⟩,⟨⟨(R u1 Z811 1),Z3944,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1579,Z2339,(R u128 Z2903 128)⟩⟩,⟨⟨⟨Z187,Z3425,Z187,Z187⟩,⟨(R u6 Z1060 6),Z4036,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2531 121)⟩,⟨⟨Z434,Z3716,Z434,Z434⟩,⟨Z1237,Z4121,Z1237,Z1237⟩,(R u71 Z1991 71),Z2696⟩,⟨⟨(R u6 Z635 6),Z3878,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1460,(R Z2221 u123 123),Z2805⟩,⟨⟨Z863,Z3965,Z863,Z863⟩,(R u65 Z1670 65),(R u112 Z2368 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3505,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),(R Z4054 u90 90),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,Z2583⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,⟨(R Z1294 u58 58),Z4139,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2038,Z2729⟩,⟨⟨Z682,(R Z3907 u90 90),Z682,Z682⟩,Z1490,Z2264,Z2833⟩,⟨⟨Z919,Z3981,Z919,Z919⟩,Z1715,(R u112 Z2410 112),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,Z4005,Z990,Z990⟩,Z1752,(R u112 Z2472 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3621,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1152 71),Z4078,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1914 6),Z2639⟩,⟨⟨Z562,Z3817,Z562,Z562⟩,⟨(R u32 (R u28 Z1381 28) 32),Z4166,(R u32 (R u28 Z1381 28) 32),(R u32 (R u28 Z1381 28) 32)⟩,Z2135,Z2760⟩,⟨⟨(R u112 Z769 112),Z3931,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1543 32),Z2317,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3378,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z4022,Z1035,Z1035⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z386 1),Z3665,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1214 u96 96),Z4108,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1952,Z2684⟩,⟨⟨Z610,Z3859,Z610,Z610⟩,Z1429,Z2181,Z2785⟩,⟨⟨(R u65 Z828 65),(R Z3948 u90 90),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1584 u96 96),(R Z2353 u48 48),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1835,Z2547⟩,⟨⟨Z443,Z3722,Z443,Z443⟩,⟨(R u121 Z1260 121),Z4126,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1999 71),Z2700⟩,⟨⟨(R u6 Z651 6),Z3882,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,Z2252,Z2811⟩,⟨⟨Z875,Z3969,Z875,Z875⟩,(R u65 Z1682 65),Z2374,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3521,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1110,(R Z4059 u90 90),Z1110,Z1110⟩,(R Z1876 u5 5),(R Z2591 u122 122)⟩,⟨⟨Z503,Z3778,Z503,Z503⟩,⟨Z1333,Z4150,Z1333,Z1333⟩,(R u112 Z2048 112),Z2738⟩,⟨⟨(R u7 Z700 7),Z3911,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1497 32),(R u112 Z2268 112),Z2837⟩,⟨⟨Z929,Z3985,Z929,Z929⟩,Z1724,(R u112 Z2414 112),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1002 u92 92),Z4009,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1768,(R u112 Z2476 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3635,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,(R u6 Z1921 6),(R Z2645 u123 123)⟩,⟨⟨(R Z577 u92 92),Z3827,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u28 Z1385 28),(R Z2142 u58 58),Z2765⟩,⟨⟨Z792,Z3935,Z792,Z792⟩,Z1550,(R Z2326 u125 125),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1043,Z4027,Z1043,Z1043⟩,Z1797,Z2511⟩,⟨⟨(R u65 Z405 65),Z3690,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1223 57),Z4112,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),Z2688⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),Z2791⟩,⟨⟨(R u65 Z835 65),Z3955,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2359 112),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3472,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4045,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1846,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z460,Z3743,Z460,Z460⟩,⟨(R u28 Z1271 28),Z4130,(R u28 Z1271 28),(R u28 Z1271 28)⟩,(R u71 Z2004 71),Z2706⟩,⟨⟨(R u70 Z664 70),Z3886,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),(R u112 Z2256 112),Z2815⟩,⟨⟨(R Z895 u90 90),Z3973,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1695,Z2394,Z3231⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3563,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1122 7),Z4063,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,Z2606⟩,⟨⟨Z510,Z3784,Z510,Z510⟩,⟨Z1360,Z4154,Z1360,Z1360⟩,(R u57 Z2067 57),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3917,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,Z2278,Z2843⟩,⟨⟨Z937,Z3991,Z937,Z937⟩,Z1731,Z2419,(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1015,Z4013,Z1015,Z1015⟩,Z1774,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u1 Z370 1),Z3645,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u32 Z1178 32),Z4087,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1935 70),Z2676⟩,⟨⟨Z583,Z3833,Z583,Z583⟩,(R u28 Z1389 28),Z2161,Z2770⟩,⟨⟨(R u1 Z802 1),Z3940,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1573,Z2334,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3412,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1053 u69 69),Z4031,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2523 121)⟩,⟨⟨Z424,Z3708,Z424,Z424⟩,⟨(R u57 Z1231 57),Z4117,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1976 7),Z2692⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1454 u61 61),Z2214,Z2800⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,(R u1 Z1649 1),Z2363,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3496,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1093 70),(R Z4049 u90 90),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1850,Z2570⟩,⟨⟨(R Z473 u90 90),Z3752,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1277,Z4135,Z1277,Z1277⟩,Z2017,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1482 32),(R u112 Z2260 112),Z2821⟩,⟨⟨Z905,Z3977,Z905,Z905⟩,Z1704,Z2401,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3589,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1130 7),Z4068,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z521,Z3791,Z521,Z521⟩,⟨(R (R Z1372 u92 92) u123 123),Z4158,(R (R Z1372 u92 92) u123 123),(R (R Z1372 u92 92) u123 123)⟩,(R u57 Z2076 57),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3921,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1531 u96 96),Z2291,Z2847⟩,⟨⟨Z947,Z3995,Z947,Z947⟩,Z1742,Z2424,(R u128 (R u112 Z3307 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z956 28),Z4002,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1748,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3614,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1146 71),Z4074,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1904 u69 69),Z2626⟩,⟨⟨Z527,Z3810,Z527,Z527⟩,⟨(R u28 Z1378 28),Z4163,(R u28 Z1378 28),(R u28 Z1378 28)⟩,Z2117,Z2757⟩,⟨⟨Z735,Z3928,Z735,Z735⟩,(R u32 Z1537 32),(R Z2302 u61 61),Z2855⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3373,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1031,Z4018,Z1031,Z1031⟩,Z1783,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z382 1),Z3658,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1202,Z4104,Z1202,Z1202⟩,(R u70 Z1949 70),Z2681⟩,⟨⟨(R Z601 u5 5),Z3841,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u28 Z1394 28) 32),(R (R Z2168 u105 105) u122 122),Z2782⟩,⟨⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1581 u96 96),Z2346,Z2904⟩⟩,⟨⟨⟨Z188,Z3427,Z188,Z188⟩,⟨(R u6 Z1063 6),Z4037,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1828,(R u121 Z2532 121)⟩,⟨⟨Z437,Z3718,Z437,Z437⟩,⟨(R u121 Z1255 121),Z4122,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1993 71),Z2697⟩,⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,(R (R Z2222 u105 105) u123 123),Z2806⟩,⟨⟨Z866,Z3966,Z866,Z866⟩,(R u65 Z1673 65),(R u112 Z2369 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3506,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),(R Z4056 u90 90),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1869,Z2586⟩,⟨⟨Z490,Z3769,Z490,Z490⟩,⟨Z1322,Z4147,Z1322,Z1322⟩,(R u112 Z2039 112),Z2730⟩,⟨⟨Z686,(R Z3908 u90 90),Z686,Z686⟩,Z1491,Z2265,Z2834⟩,⟨⟨Z925,Z3982,Z925,Z925⟩,Z1716,(R u112 Z2411 112),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z998 u92 92),Z4006,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1754,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3623,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1153 71),Z4079,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1915 6),(R Z2641 u123 123)⟩,⟨⟨Z564,Z3818,Z564,Z564⟩,⟨(R u32 (R u28 Z1382 28) 32),Z4167,(R u32 (R u28 Z1382 28) 32),(R u32 (R u28 Z1382 28) 32)⟩,(R (R Z2138 u44 44) u58 58),Z2761⟩,⟨⟨(R u112 Z772 112),Z3932,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1544 32),(R (R Z2323 u105 105) u125 125),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3380,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,Z4023,Z1037,Z1037⟩,Z1794,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z396 65),Z3668,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1215 u96 96),Z4109,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1958,Z2685⟩,⟨⟨Z612,Z3860,Z612,Z612⟩,Z1430,Z2185,Z2786⟩,⟨⟨(R u65 Z830 65),Z3950,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1585 u96 96),(R u112 Z2356 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2548⟩,⟨⟨Z448,Z3733,Z448,Z448⟩,⟨(R u121 Z1261 121),Z4127,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2000 71),Z2701⟩,⟨⟨(R u6 Z653 6),Z3883,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1471,Z2253,Z2812⟩,⟨⟨Z878,Z3970,Z878,Z878⟩,(R u65 Z1685 65),Z2380,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3524,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1113 7),(R Z4060 u90 90),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1879,(R Z2592 u122 122)⟩,⟨⟨Z504,Z3780,Z504,Z504⟩,⟨Z1334,Z4151,Z1334,Z1334⟩,(R u112 Z2051 112),Z2739⟩,⟨⟨(R u7 Z701 7),Z3912,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1499,Z2269,Z2838⟩,⟨⟨Z931,Z3986,Z931,Z931⟩,Z1725,(R u112 Z2415 112),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1003 u92 92),Z4010,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1769,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3641,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1163,Z4084,Z1163,Z1163⟩,(R u6 Z1923 6),(R Z2646 u123 123)⟩,⟨⟨(R Z578 u92 92),Z3828,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 (R u28 Z1386 28) 32),(R (R Z2143 u44 44) u58 58),Z2766⟩,⟨⟨(R u1 Z795 1),Z3936,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1552,(R (R Z2327 u105 105) u125 125),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,Z4028,Z1045,Z1045⟩,Z1798,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z411 65),Z3691,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1225 57),Z4113,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),Z2689⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),Z2792⟩,⟨⟨(R u65 Z837 65),Z3956,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1640,Z2360,Z3052⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3488,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1086 70),Z4046,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z468 u90 90),Z3746,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u28 Z1272 28),Z4131,(R u28 Z1272 28),(R u28 Z1272 28)⟩,Z2005,Z2707⟩,⟨⟨(R u70 Z667 70),Z3896,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1479 u125 125),Z2257,Z2817⟩,⟨⟨(R Z896 u90 90),Z3974,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1696,Z2396,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3564,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1124 7),Z4065,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z512,Z3786,Z512,Z512⟩,⟨Z1365,Z4155,Z1365,Z1365⟩,(R u57 Z2070 57),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3918,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1528 u90 90) u96 96),Z2280,Z2844⟩,⟨⟨Z939,Z3992,Z939,Z939⟩,Z1733,Z2420,(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z1019,Z4014,Z1019,Z1019⟩,Z1775,(R u112 Z2483 112)⟩,⟨⟨(R u1 Z373 1),Z3651,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u32 Z1181 32),Z4088,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨Z590,Z3835,Z590,Z590⟩,(R u28 Z1390 28),(R (R Z2164 u105 105) u122 122),Z2771⟩,⟨⟨(R u1 Z804 1),Z3941,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,Z2335,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1055 u69 69),(R Z4032 u90 90),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1821 u44 44),(R u121 Z2525 121)⟩,⟨⟨Z425,Z3710,Z425,Z425⟩,⟨(R u57 Z1232 57),Z4118,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1977 7),Z2693⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,(R (R Z2217 u105 105) u123 123),Z2801⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,(R u1 Z1653 1),Z2365,Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3498,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1095 70),(R Z4051 u90 90),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1851,Z2573⟩,⟨⟨Z474,Z3754,Z474,Z474⟩,⟨(R u28 Z1280 28),Z4136,(R u28 Z1280 28),(R u28 Z1280 28)⟩,Z2023,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),(R u112 Z2261 112),Z2823⟩,⟨⟨Z907,Z3978,Z907,Z907⟩,Z1705,(R Z2404 u48 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3591,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1132,Z4070,Z1132,Z1132⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨Z522,Z3801,Z522,Z522⟩,⟨(R (R Z1373 u92 92) u123 123),Z4159,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R u57 Z2078 57),Z2753⟩,⟨⟨(R u71 Z727 71),Z3922,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1533 u90 90) u96 96),Z2294,Z2849⟩,⟨⟨Z948,Z3996,Z948,Z948⟩,Z1743,Z2425,(R u128 (R Z3312 u96 96) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
